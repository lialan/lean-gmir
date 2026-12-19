import os,re,sys,collections
root=sys.argv[1]; starts=sys.argv[2].split(',');start=sys.argv[2]
roots=[root, os.path.join(root,'../third_party/iris-lean-675fa39d')]
imp=re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)',re.M)
def find(m):
    rel=m.replace('.','/')+'.lean'
    for r in roots:
        p=os.path.join(r,rel)
        if os.path.exists(p): return p
    return None
seen={};ext=collections.Counter();todo=list(starts)
while todo:
    m=todo.pop()
    if m in seen: continue
    p=find(m)
    if p is None:
        top=m.split('.')[0]; ext[top]+=1; seen[m]=None; continue
    seen[m]=p
    src=open(p,encoding='utf-8').read()
    for x in imp.findall(src): todo.append(x)
files={m:p for m,p in seen.items() if p}
tot=sum(sum(1 for _ in open(p,encoding='utf-8')) for p in files.values())
print('start',start); print('files',len(files),'lines',tot)
print('unresolved (toolchain) tops',dict(ext))
by=collections.Counter(); byl=collections.Counter()
for m,p in files.items():
    parts=m.split('.'); k='.'.join(parts[:2]) if parts[0] in('ProofLib','Arm64','Equivalence','AsmCore') else parts[0]
    if m.startswith('ProofLib.Core') or m.startswith('ProofLib.Arm64'): k='.'.join(parts[:3]) if len(parts)>2 else k
    by[k]+=1; byl[k]+=sum(1 for _ in open(p,encoding='utf-8'))
for k,v in sorted(by.items()): print(f'  {k}: {v} files, {byl[k]} lines')
arm=[m for m in files if m.startswith('Arm64') or '.Arm64' in m or 'Linux' in m or 'Elf' in m or 'ELF' in m]
print('arm64/linux-named modules',len(arm))
if len(sys.argv)>3:
  for m in sorted(files): print('M',m)
