"""Exhaustive search for the residual configurations W (n=40 case).
W: connected graph, every vertex u has W-link L(u) in TYPES; type E8 = exceptional (t=5), others t=6.
Pair constraint for nonadjacent u,z:  |D_u ∩ D_z| <= slack, slack = 1 (6,6), 0 (5,6); two t=5 vertices are adjacent.
D_u = N(u) minus a max free set.  Prints every closed W, and whether its edges 2-colour with no mono triangle."""
import networkx as nx, itertools as I, sys
from links import cubic, maxfree
from pysat.solvers import Cadical153
T={}
for n in (4,6,8):
    for i,G in enumerate(cubic(n)):
        b,F=maxfree(G); T[(n,i)]=(G,b,F)
names={(4,0):'K4',(6,0):'prism',(6,1):'K33',(8,4):'V8',(8,2):'E8'}
types=[k for k in names]
stats={'nodes':0,'maxv':0}; found=[]
def good(edges):
    ed={frozenset(e):i+1 for i,e in enumerate(edges)}; G=nx.Graph(edges)
    s=Cadical153()
    for a,b,c in (t for t in nx.enumerate_all_cliques(G) if len(t)==3):
        t=[ed[frozenset(p)] for p in ((a,b),(a,c),(b,c))]; s.add_clause(t); s.add_clause([-x for x in t])
    return s.solve()
class St:
    def __init__(s): s.n=0; s.e={}; s.done={}   # e[(a,b)] True/False ; done[u]=(type, set of max free sets)
    def copy(s):
        r=St(); r.n=s.n; r.e=dict(s.e); r.done=dict(s.done); return r
    def g(s,a,b): return s.e.get((a,b) if a<b else (b,a))
    def put(s,a,b,v):
        k=(a,b) if a<b else (b,a)
        if k in s.e: return s.e[k]==v
        s.e[k]=v; return True
    def nb(s,u): return {v for v in range(s.n) if v!=u and s.g(u,v)}
def pair_ok(s,u,z):
    if s.g(u,z): return True
    tu,Fu=s.done[u]; tz,Fz=s.done[z]
    if tu==(8,2) and tz==(8,2): return False
    C=s.nb(u)&s.nb(z)
    if not C: return True
    sl=0 if (8,2) in (tu,tz) else 1
    return all(len(C-f-g)<=sl for f in Fu for g in Fz)
def complete(s,u,ty):
    """yield states where the link of u is completed to type ty"""
    Q,_,F=T[ty]; known=sorted(s.nb(u)); m=len(Q)
    if len(known)>m: return
    cand=[v for v in range(s.n) if v!=u and v not in s.done and s.g(u,v) is None]
    seen=set()
    def rec(i,mp,used,cur):
        # assign known neighbours to Q-vertices injectively
        if i==len(known):
            rest=[q for q in Q if q not in used]
            yield from rest_assign(rest,0,mp,cur); return
        v=known[i]
        for q in Q:
            if q in used: continue
            if all((cur.g(v,w) is None or cur.g(v,w)==Q.has_edge(q,mp[w])) for w in mp):
                mp[v]=q; yield from rec(i+1,mp,used|{q},cur); del mp[v]
    def rest_assign(rest,j,mp,cur):
        if j==len(rest): yield dict(mp); return
        q=rest[j]
        for v in cand:
            if v in mp: continue
            if all((cur.g(v,w) is None or cur.g(v,w)==Q.has_edge(q,mp[w])) for w in mp if w>=0):
                mp[v]=q; yield from rest_assign(rest,j+1,mp,cur); del mp[v]
        mp[-1-j]=q; yield from rest_assign(rest,j+1,mp,cur); del mp[-1-j]
    for mp in rec(0,{},frozenset(),s):
        r=s.copy(); ren={}
        for k,q in mp.items():
            if k<0:
                ren[q]=r.n
                r.n+=1
            else: ren[q]=k
        # new vertices are nonadjacent to every finished vertex
        ok=True
        for v in range(s.n,r.n):
            for d in r.done: ok=ok and r.put(v,d,False)
        for a,b in I.combinations(Q,2): ok=ok and r.put(ren[a],ren[b],Q.has_edge(a,b))
        if not ok: continue
        # signature of real (existing) decisions, new vertices in canonical order by adjacency only
        N=set(ren.values())
        for v in range(r.n):
            if v!=u: ok=ok and r.put(u,v,v in N)
        if not ok: continue
        key=(r.n,frozenset(k for k,v in r.e.items() if v),frozenset(k for k,v in r.e.items() if not v))
        if key in seen: continue
        # identify states that differ by permuting the new vertices
        new=list(range(s.n,r.n)); alt=False
        for p in I.permutations(new):
            pm=dict(zip(new,p)); f=lambda x:pm.get(x,x)
            k2=(r.n,frozenset(tuple(sorted((f(a),f(b)))) for a,b in key[1]),frozenset(tuple(sorted((f(a),f(b)))) for a,b in key[2]))
            if k2 in seen: alt=True;break
        if alt: continue
        seen.add(key)
        r.done[u]=(ty,{frozenset(ren[q] for q in f) for f in F}); yield r
def search(s):
    stats['nodes']+=1; stats['maxv']=max(stats['maxv'],s.n)
    if stats['nodes']%2000==0: print(' ..',stats,flush=True)
    if s.n>40: return
    todo=[v for v in range(s.n) if v not in s.done]
    if not todo:
        E=[k for k,v in s.e.items() if v]
        G=nx.Graph(E)
        if not any(nx.is_isomorphic(G,H) for H,_ in found):
            found.append((G,good(E))); print('CLOSED n=%d m=%d links=%s 2-colourable=%s'%(s.n,len(E),sorted(names[t] for t,_ in s.done.values()),found[-1][1]),flush=True)
        return
    # vertex with most determined neighbours first
    u=max(todo,key=lambda v:(len(s.nb(v)),-v))
    for ty in types:
        for r in complete(s,u,ty):
            if all(pair_ok(r,a,b) for a,b in I.combinations(r.done,2)): search(r)
for ty in types:
    s=St(); s.n=1; print('start',names[ty],flush=True)
    for r in complete(s,0,ty): search(r)
print('DONE',stats,'closed graphs:',len(found),'bad:',[i for i,(g,ok) in enumerate(found) if not ok])
