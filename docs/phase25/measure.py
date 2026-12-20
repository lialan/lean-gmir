import os,sys,subprocess,time,json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,str(Path.cwd()/'tests'))
import region_fixtures as fx
from test_regions import cases,chain
from test_region_compose import diamonds
out=Path(sys.argv[1]).resolve()
out.mkdir()
def run(label,args,env={}):
    start=time.monotonic()
    p=subprocess.run(['.lake/build/bin/gmir',*args],env={**os.environ,**env},text=True,capture_output=True)
    (out/(label+'.log')).write_text(p.stdout+p.stderr)
    info=dict(seconds=round(time.monotonic()-start,2),code=p.returncode)
    if (out/label/'report.json').exists():
        r=json.loads((out/label/'report.json').read_text())
        info['counts']=r.get('counts',r.get('status'))
    print(label,info,flush=True)
    return info
def compare(name,src,env={}):
    return run(name,['diff',src/'before.mir',src/'after.mir','--forward','--output',out/name],env)
if len(sys.argv)>2:
    def corpus(d):
        return d.name,compare(d.name,d)
    with ThreadPoolExecutor(5) as pool:
        data=dict(pool.map(corpus,sorted(p.parent for p in Path(sys.argv[2]).glob('*/before.mir'))))
else:
    pairs=cases()
    jobs={'small':{'f':pairs['two_adjacent']},'many':{n:pairs[n] for n in ['two_sequential','two_adjacent','drop_nuw','add_nuw','two_consumers_wrong']},'branch':{'f':(diamonds(2,False),diamonds(2,True))},'loop':{'f':pairs['count_mask']},'chain':{'f':chain(512,lambda k:15)}}
    data={}
    for name,group in jobs.items():
        d=out/(name+'-input')
        d.mkdir()
        for i,side in enumerate(['before','after']):
            (d/(side+'.mir')).write_text(fx.module({n:p[i] for n,p in group.items()}))
        data[name]=compare(name,d)
    env={'GMIR_CHUNK_CACHE':str(out/'chunks'),'GMIR_CACHE':str(out/'cache')}
    for name in ('cold','warm'):
        data[name]=compare(name,d,env)
    data['replay']=run('replay',['replay','--evidence',out/'warm','--strict'])
    data['examples']=run('examples',['verify',*sorted(Path('examples').glob('*.mir')),'--output',out/'examples'])
(out/'timings.json').write_text(json.dumps(data,indent=2))
