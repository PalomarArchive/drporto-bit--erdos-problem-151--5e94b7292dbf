import networkx as nx, random, itertools as I
from links import maxfree, cliques
from pysat.solvers import Cadical153
random.seed(151)
def beta(G): return maxfree(G)[0] if len(G) else 0
def link(G,v):
    P=G.subgraph(G[v]).copy(); P.remove_nodes_from([w for w in list(P) if P.degree(w)==0]); return P
def tfree_cover(G):
    """spanning triangle-free subgraph with an edge in every maximal clique?"""
    ed={frozenset(e):i+1 for i,e in enumerate(G.edges)}; s=Cadical153()
    for c in cliques(G): s.add_clause([ed[frozenset(p)] for p in I.combinations(c,2)])
    for t in nx.enumerate_all_cliques(G):
        if len(t)==3: s.add_clause([-ed[frozenset(p)] for p in I.combinations(t,2)])
    return s.solve()
a=b=c=0
for it in range(6000):
    n=random.randint(5,11); G=nx.gnp_random_graph(n,random.uniform(.2,.8),seed=random.randrange(10**9))
    bg=beta(G)
    # Lemma A: independent set S, any choice of max free sets in links
    S=[]
    for v in random.sample(range(n),n):
        if len(S)<3 and not any(G.has_edge(v,s) for s in S): S.append(v)
        D=set()
        for s in S:
            P=link(G,s); F=random.choice(maxfree(P)[1]) if len(P) else frozenset(); D|=set(G[s])-F
        H=G.subgraph(set(G)-set(S)-D)
        assert bg>=len(S)+beta(H); a+=1
    # Lemma B: x such that every edge not inside N[x] is in <=2 triangles  => triangle-free cover
    cod={frozenset(e):len(set(G[e[0]])&set(G[e[1]])) for e in G.edges}
    for x in G:
        N=set(G[x])|{x}
        if all(k<=2 for e,k in cod.items() if not e<=N):
            assert tfree_cover(G); b+=1
            if any(k>2 for k in cod.values()): c+=1
print('Lemma A checks',a,' Lemma B checks',b,'of which nontrivial',c)
# Lemma C: x, A inside a max free set of P_x (A = intersection of all of them). Hypotheses:
#  edges outside N[x] and from A outwards in <=3 triangles; from N(x)-A outwards <=2; edges ab, a in A, b in N(x): <=3.
c0=c1=0
for it in range(60000):
    n=random.randint(7,14); G=nx.gnp_random_graph(n,random.uniform(.25,.6),seed=random.randrange(10**9))
    if it%2:   # bias toward dense local structure: random regular graphs
        d=random.choice([4,5,6]); n+=n%2; G=nx.random_regular_graph(d,n,seed=random.randrange(10**9))
    cod={frozenset(e):len(set(G[e[0]])&set(G[e[1]])) for e in G.edges}
    if max(cod.values(),default=0)<3: continue
    x=random.randrange(n); P=link(G,x); Nx=set(G[x])
    A=frozenset.intersection(*maxfree(P)[1]) if len(P) else frozenset()
    ok=True
    for e,k in cod.items():
        if x in e: continue
        i=e&Nx
        if len(i)==2: ok=ok and (not(e&A) or k<=3)
        elif len(i)==1: ok=ok and k<=(3 if i<=A else 2)
        else: ok=ok and k<=3
        if not ok: break
    if ok:
        c0+=1; c1+=any(k==3 for e,k in cod.items() if not e<=Nx|{x}); assert tfree_cover(G)
print('Lemma C checks',c0,'with a 3-triangle edge beyond N[x]:',c1)
