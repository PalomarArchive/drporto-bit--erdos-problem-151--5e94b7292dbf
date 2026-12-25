"""Second, independently written search for the same residual configurations (labelled copies, adjacency matrix, no shared code)."""
import itertools as I, sys
sys.setrecursionlimit(10000)
L={'K4':(4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
 'prism':(6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]),
 'K33':(6,[(i,j) for i in range(3) for j in range(3,6)]),
 'V8':(8,[(i,(i+1)%8) for i in range(8)]+[(i,i+4) for i in range(4)]),
 'E8':(8,[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)])}
def frees(m,E):
    N=[0]*m
    for a,b in E: N[a]|=1<<b; N[b]|=1<<a
    cl=[]
    for S in range(1,1<<m):
        v=[i for i in range(m) if S>>i&1]
        if len(v)>1 and all((N[i]|1<<i)&S==S for i in v):
            c=(1<<m)-1
            for i in v: c&=N[i]
            if not c: cl.append(S)
    for k in range(m,0,-1):
        f=[S for S in range(1<<m) if bin(S).count('1')==k and not any(c&S==c for c in cl)]
        if f: return k,f
FR={k:frees(*v) for k,v in L.items()}
print({k:v[0] for k,v in FR.items()})
copies={}
for k,(m,E) in L.items():
    copies[k]=list({frozenset((min(p[a],p[b]),max(p[a],p[b])) for a,b in E):p for p in I.permutations(range(m))}.items())
print({k:len(v) for k,v in copies.items()})
nodes=0; closed=[]
def run(n,adj,done):   # adj: dict pair->0/1 ; done: u->(type,[freesets as frozensets])
    global nodes; nodes+=1
    if n>40: return
    nb=lambda u:[v for v in range(n) if v!=u and adj.get((min(u,v),max(u,v)))==1]
    todo=[u for u in range(n) if u not in done]
    if not todo: closed.append((n,sum(adj.values()),[done[u][0] for u in done])); return
    u=max(todo,key=lambda u:(len(nb(u)),u)); K=nb(u)
    pool=[v for v in todo if v!=u and v not in K and (min(u,v),max(u,v)) not in adj]
    states={}
    for ty,(m,_) in L.items():
        for r in range(0,m-len(K)+1):
            for ex in I.combinations(pool,r):
                new=list(range(n,n+m-len(K)-r)); N=K+list(ex)+new; pos={i:N[i] for i in range(m)}
                for es,p in (copies[ty] if done else copies[ty][:1]):
                    bad=False
                    old=len(K)+r
                    for i in range(old):
                        for j in range(i+1,old):
                            a,b=N[i],N[j]; x=adj.get((min(a,b),max(a,b)))
                            if x is not None and x!=((i,j) in es): bad=True;break
                        if bad:break
                    if bad: continue
                    # canonical: new vertices sorted by adjacency to old ones
                    sig=[tuple((i,j) in es for i in range(old)) for j in range(old,m)]
                    if sig!=sorted(sig): continue
                    q=m-old; me=[(i,j) in es for i in range(old,m) for j in range(i+1,m)]
                    if any([sig[t] for t in pi]==sig and [(min(old+pi[i],old+pi[j]),max(old+pi[i],old+pi[j])) in es for i in range(q) for j in range(i+1,q)]<me for pi in I.permutations(range(q))) and done: continue
                    A=dict(adj); n2=n+len(new)
                    for i in range(m):
                        for j in range(i+1,m):
                            a,b=N[i],N[j]; A[(min(a,b),max(a,b))]=int((i,j) in es)
                    for v in range(n2):
                        if v!=u: A[(min(u,v),max(u,v))]=int(v in N)
                    for v in new:
                        for d in done: A[(min(d,v),max(d,v))]=0
                    D=dict(done); D[u]=(ty,[frozenset(N[p[i]] for i in range(m) if S>>i&1) for S in FR[ty][1]])
                    nbu=set(N); ok=True
                    for z in done:
                        if z in nbu: continue
                        C=nbu&{v for v in range(n2) if v!=z and A.get((min(z,v),max(z,v)))==1}
                        if not C: continue
                        e=[D[u][0],D[z][0]].count('E8')
                        if e==2 or any(len(C-f-g)>1-e for f in D[u][1] for g in D[z][1]): ok=False;break
                    if ok: states[(n2,tuple(sorted(A.items())))]=(n2,A,D)
    if len(done)<2: print('depth',len(done),'children',len(states),'nodes',nodes,flush=True)
    for s in states.values(): run(*s)
run(1,{},{})
print('nodes',nodes,'closed',{(n,m,tuple(sorted(set(t)))) for n,m,t in closed})
