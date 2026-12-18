"""Validate the five library locks and their flattened Lake resolution."""
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

if not __debug__:
    raise SystemExit("Python assertions must be enabled")

compiler = '8ace68f13a4e75a6379035dc8cb6366221ca8c1d'
root = Path.cwd()
packages = root / '.lake/packages'
project = 'unified-proof-environment'
edges = {project: {'lean-gmir', 'lean-rj-llvm-tv'},
         'lean-rj-llvm-tv': {'lean-rj-isa', 'lean-nano-llvm'},
         'lean-rj-isa': {'lean-rj-arith'}, 'lean-rj-arith': set(),
         'lean-nano-llvm': set(), 'lean-gmir': set()}


def run(*args, cwd=root):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def closure(name):
    return edges[name].union(*(closure(n) for n in edges[name]))


def lock(path, name):
    manifest = json.loads((path / 'lake-manifest.json').read_bytes())
    assert manifest['name'].strip('«»') == name
    assert manifest['packagesDir'] == '.lake/packages'
    deps = manifest['packages']
    by_name = {p['name'].strip('«»'): p for p in deps}
    assert len(deps) == len(by_name) and set(by_name) == closure(name), name
    return by_name


pins = lock(root, project)
assert len(pins) == 5
assert {p.name for p in packages.iterdir() if p.is_dir()} == set(pins)
for name in edges:
    path = root if name == project else packages / name
    tc = (path / 'lean-toolchain').read_text().strip()
    assert tc == 'leanprover/lean4:v4.37.0' and run('lean', '--githash', cwd=path) == compiler
    print(name, tc, compiler)
    if name != project:
        def git(*args):
            return run('git', *args, cwd=path)

        p = pins[name]
        sha = p['rev']
        url = p['url']
        assert re.fullmatch('[0-9a-f]{40}', sha)
        assert url in (f'https://github.com/lialan/{name}.git', f'git@github.com:lialan/{name}.git')
        assert git('config', 'remote.origin.url') == url
        assert git('rev-parse', 'HEAD') == sha and not git('status', '--porcelain')
        assert not (path / '.lake/packages').exists(), 'nested Lake cache'
        if '--latest' in sys.argv:
            git('fetch', '--quiet', url.replace('git@github.com:', 'https://github.com/'), 'refs/heads/main')
            git('merge-base', '--is-ancestor', sha, 'FETCH_HEAD')
            assert git('rev-parse', 'FETCH_HEAD') == sha, name + ' main moved'
        print('  checkout', sha, url)
    config = tomllib.loads((path / 'lakefile.toml').read_text())
    assert config['name'] == name
    direct = config.get('require', [])
    assert len(direct) == len(edges[name]) and {d['name'] for d in direct} == edges[name]
    deps = lock(path, name)
    for n, dep in deps.items():
        assert dep['type'] == 'git' and dep['subDir'] is None
        assert dep['rev'] == dep['inputRev'] == pins[n]['rev']
        assert dep['url'] == pins[n]['url'] and dep['inherited'] == (n not in edges[name])
        print('  inherited' if dep['inherited'] else '  direct', n, dep['rev'])
    for req in direct:
        dep = deps[req['name']]
        assert req['git'] == dep['url'] and req['rev'] == dep['rev']

assert run('lake', 'env', 'lean', '--githash') == compiler
paths = list(map(Path, run('lake', 'env', 'printenv', 'LEAN_PATH').split(':')))
expected = {p / '.lake/build/lib/lean' for p in [root] + [packages / n for n in pins]}
expected.add(Path(run('lean', '--print-libdir')))
assert len(paths) == len(expected) and set(paths) == expected, paths
if '--built' in sys.argv:
    modules = {}
    for path in paths:
        for olean in path.rglob('*.olean'):
            key = olean.relative_to(path)
            assert key not in modules, (key, path, modules[key])
            modules[key] = path
    for mod in ('GMIR', 'RjIsa', 'RjArith', 'LeanNanoLlvm', 'RjLLVM', 'UnifiedSmoke'):
        print(mod, modules[Path(mod + '.olean')])
    print(len(modules), 'unique olean paths, including Lean')


def check_headers(folder):
    # Lean 4.37 release olean headers include both a version and a full git hash.
    count = 0
    for obj in (folder / '.lake/build/lib/lean').rglob('*.olean'):
        with obj.open('rb') as f:
            header = f.read(80)
        assert header.startswith(b'olean\x04\x014.37.0\0'), obj
        assert header[40:80] == compiler.encode(), obj
        count += 1
    assert count, folder
    print(folder, count, 'olean headers match', compiler)


if '--built' in sys.argv:
    for folder in [root] + [packages / n for n in pins]:
        check_headers(folder)
