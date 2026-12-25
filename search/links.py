"""All connected cubic graphs on <=8 vertices: beta, intersection A of all max free sets,
and, for each ordered edge (w,c), whether some max free set avoids both w and c."""
import networkx as nx, itertools as I
def cliques(G): return [frozenset(c) for c in nx.find_cliques(G) if len(c)>1]
def maxfree(G):
    C=cliques(G); V=list(G)
    for k in range(len(V),-1,-1):
        F=[frozenset(s) for s in I.combinations(V,k) if not any(c<=set(s) for c in C)]
        if F: return k,F
def cubic(n):
    out=[]
    def rec(adj,deg):
        v=next((i for i in range(n) if deg[i]<3),None)
        if v is None:
            G=nx.Graph(adj)
            if nx.is_connected(G) and not any(nx.is_isomorphic(G,H) for H in out): out.append(G)
            return
        for s in I.combinations([u for u in range(v+1,n) if deg[u]<3],3-deg[v]):
            d=deg[:]; d[v]=3
            for u in s: d[u]+=1
            rec(adj+[(v,u) for u in s],d)
    rec([],[0]*n); return out
if __name__=="__main__":
    for n in (4,6,8):
        for i,G in enumerate(cubic(n)):
            b,F=maxfree(G); A=frozenset.intersection(*F)
            bad=[(w,c) for w,c in G.edges if not any(w not in f and c not in f for f in F)]
            print(n,i,"triangles",sum(nx.triangles(G).values())//3,"beta",b,"A",set(A),"edges not avoidable",len(bad),bad, sorted(G.edges))
