# Erdős problem 151 for all graphs on at most 46 vertices

**Status: checked in Lean 4 (see `Erdos151/`), assuming only published Ramsey numbers. Written with an AI system (Claude). Not yet read by a human referee.**

A *clique* below is an inclusion-maximal clique with at least 2 vertices. τ(G) is the least number of vertices meeting every clique of G. H(n) = max{k : R(3,k) ≤ n}. Erdős and Gallai asked whether τ(G) ≤ n − H(n) for every graph G on n vertices.

**Theorem.** This holds for every graph on n ≤ 46 vertices.

**Inputs.** The published values R(3,k) = 3, 6, 9, 14, 18, 23, 28, 36 for k = 2, …, 9, and the lower bounds R(3,10) ≥ 40 and R(3,11) ≥ 47 (Exoo). The Lean proof takes exactly these as hypotheses. The bound R(3,10) ≤ 41 (Angeltveit) is used below only to shorten the exposition; the Lean proof runs the same argument for every n ≥ 40 and does not need it. The case n ≤ 39 is quoted here and proved in Lean (`step_small`), with the same colouring lemma.

**Credit.** The case n ≤ 39 is due to D. Veljjanoski (github.com/veljjanoski/erdos151), using a reduction posted by AlyciaBHZ (the-omega-institute/trureturing#9934). Section 1 follows those sources. Overlap arguments with several deleted vertices also appear in work on the K4-free case (e.g. SanskarX10/erdos151-k4free-lean), which goes to larger n than this note but only for K4-free graphs. For all graphs, twinkevangelism/erdos-research (`problem151/order50/PROOF.md`, 12 December 2026) gives a written proof for n ≤ 52 by a different method, building on that K4-free theorem; its authors list expert review as pending. So 46 is not the largest order claimed.

## 1. Setup

A vertex set is *free* if it contains no clique; β(G) is the largest size of a free set. Then β(G) = n − τ(G), so the claim is β(G) ≥ H(n). For a vertex v, P_v is the graph induced on N(v) with its isolated vertices removed (β of the empty graph is 0). The *codegree* of an edge is the number of triangles containing it. Known facts:

- (F1) N(v) is free, so Δ(G) ≤ β(G).
- (F2) β(G − v) ≤ β(G). So a counterexample with fewest vertices has n = R(3,k), with k = H(n) and β(G) ≤ k − 1.
- (F3) If G has a triangle-free spanning subgraph containing an edge of every clique, then β(G) ≥ H(n): an independent set of the subgraph is free in G.

Since all n ≤ 39 are done and R(3,11) ≥ 47, a counterexample with n ≤ 46 gives a smallest one, G, with **n = R(3,10) ∈ {40, 41}, β(G) ≤ 9, and Δ(G) ≤ 9**.

Put **t(v) = d(v) − β(P_v)**. For a maximum free set F of P_v let D = N(v) \ F, so |D| = t(v); call any such D a *D-set* of v. Isolated vertices of G[N(v)] lie in every D-set.

**Lemma 1.** Let S be an independent set and D_s a D-set for each s ∈ S. Then β(G) ≥ |S| + β(G − S − ⋃D_s).

*Proof.* Let U' be free in G' = G − S − ⋃D_s and suppose U' ∪ S contains a clique C of G. If C misses S, it is a clique of G' inside U', impossible. Otherwise C contains exactly one s ∈ S, and C − s ⊆ U' is a nonempty maximal clique of G[N(s)]. It is an isolated vertex or a clique of P_s, so it meets D_s, impossible. ∎

By minimality of G, a graph on fewer than n vertices satisfies the claim. Taking |S| = 1, 2:

- (1) t(v) ≥ n − 36 for every v (otherwise at least 36 vertices remain and β(G) ≥ 1 + 9).
- (2) **|D_u ∪ D_v| ≥ n − 29 for nonadjacent u, v and all choices of D-sets** (otherwise at least 28 remain and β(G) ≥ 2 + 8).

So t(u) + t(v) ≥ n − 29 ≥ 11 for nonadjacent u, v, and the vertices with t ≤ 5 are pairwise adjacent. An edge vw has codegree at most Δ(P_v) ≤ β(P_v) = d(v) − t(v) ≤ 9 − t(v). Hence:

- (3) an edge at a vertex with t ≥ 6 has codegree ≤ 3; at a vertex with t ≥ 7, codegree ≤ 2.
- (4) If t(v) ≥ 6 and vw has codegree 3, then d(v) = 9, t(v) = 6, β(P_v) = 3, and the 3 neighbours of w in P_v form a maximum free set of P_v that omits w. So **some D-set of v contains w**.

We build the subgraph in (F3), which contradicts β(G) ≤ 9. We colour edges red/blue; the red edges form the subgraph. We need: no red triangle, and a red edge in every clique.

**Lemma 2 (Seymour).** Take a finite hypergraph with hyperedges of size ≥ 2 in which every vertex lies in some hyperedge. If it is not 2-colourable but every proper subfamily is, then it has at least as many hyperedges as vertices.

*Proof.* Otherwise there is a nonzero real x on the vertices with Σ_{e∈T} x_e = 0 for every hyperedge T. Colour the support of x by sign: every hyperedge meeting the support gets both colours. The hyperedges missing the support form a proper subfamily, so the other vertices can be coloured to handle them. ∎

## 2. The constraint hypergraph

**Case I: t ≥ 6 everywhere.** The variables are all edges of G and the constraints are its triangles (each must get both colours). Edges in no triangle are red. A 2-colouring gives what we need.

**Case II: some x has t(x) ≤ 5.** Choose x with t(x) smallest. Let A be the intersection of all maximum free sets of P_x and F one maximum free set, so A ⊆ F. Colour xw blue for w ∈ F and red for w ∈ N(x) \ F. Colour edges inside N(x) with no endpoint in A blue. All other edges are variables. Constraints:

- every triangle not containing x whose three edges are variables;
- for v ∉ N[x] and adjacent b, b' ∈ N(x) \ A joined to v: the pair {vb, vb'}.

Variables in no triangle are red. *Any* 2-colouring works, and more: for the pairs it suffices that vb, vb' are not both blue. Indeed:

- A clique inside N[x] contains x and is x + C, where C is a clique of P_x or a single isolated vertex. C ⊄ F, so it has a red edge at x.
- Any other clique of size ≥ 3 contains a triangle with a vertex outside N[x]; that triangle is a constraint triangle or comes from a pair, so it has a red edge.
- A triangle xww' is not red: if neither w nor w' is in F, then neither is in A and ww' is blue. A triangle with a fixed blue edge is not red.

**Difference from the Lean proof.** Lean takes A to be the set of w ∈ N(x) having a neighbour v ∉ N[x] with vw of codegree at least 3. This is a subset of the A used here, and it treats the case A = ∅ below uniformly. Both choices work.

**Codegrees in Case II.** Let deg(e) be the number of constraints containing e. Then:

- edges with no end in N[x] have deg ≤ 3 (their ends have t ≥ 6 by (2));
- edges vw with v ∉ N[x], w ∈ N(x) have deg ≤ 3, and **deg ≤ 2 if w ∉ A**. In fact the codegree is ≤ 2: if it were 3, (4) gives a D-set of v containing w, and w ∉ A gives a D-set of x containing w, so the union has at most t(x) + t(v) − 1 = t(x) + 5 ≤ 10 vertices, contradicting (2);
- edges ab inside N(x) with a ∈ A lose the triangle xab. If a or b has t ≥ 6, deg ≤ 2. If t(a), t(b) ≤ 5, see below: deg ≤ 3.

If (n, t(x)) = (40, 4) or (41, 5), every v ∉ N[x] has t(v) ≥ 7 by (2), so all edges leaving N(x) or outside N[x] have codegree ≤ 2. In these cases replace A by ∅ throughout (then there are no variables inside N(x)); the check above is unchanged. In the remaining case **n = 40, t(x) = 5, and all t ≥ 5**, so codegrees are ≤ 9 − 5 = 4 and the last bound deg ≤ 4 − 1 = 3 holds.

## 3. Critical families

Suppose the constraints are not 2-colourable. Take a minimal non-2-colourable family T' with variable set E', c₃ triples and c₂ pairs. By Lemma 2, c₃ + c₂ ≥ |E'|. With deg' the degree in T' and def = Σ_{E'} (3 − deg') ≥ 0,

3c₃ + 2c₂ = 3|E'| − def ≤ 3c₃ + 3c₂ − def, so **def ≤ c₂**.

Pairs only use variables vb with b ∉ A, which have deg' ≤ 2. If such a variable is in j pairs, then 3 − deg' ≥ 1 ≥ j/2. Summing, def ≥ c₂. So equality holds everywhere: each such variable in E' has deg' = 2 and lies in two pairs, and every other variable in E' has deg' = 3. As T' is connected, either

- (a) T' consists of pairs only: an odd cycle at one vertex v. Its variables have deg = 2, so T' is a whole component of the constraints. Colour all of it red. This is allowed, since pairs only forbid blue–blue. Remove these components; or
- (b) T' consists of triangles only, and every variable in E' has deg = deg' = 3. So *every constraint on a variable of E' is in T'*.

(In Case I only (b) can occur, since c₂ = 0. In the cases with A = ∅ and all codegrees ≤ 2, (b) cannot occur, so those are finished.)

It remains to exclude (b), in Case I or in Case II with n = 40 and all t ≥ 5.

**No variable inside N(x) is in E'.** Let ab ∈ E' with a ∈ A, b ∈ N(x). Then ab has codegree 4 (x and three more), so t(a) = t(b) = 5, d(a) = d(b) = 9, and the 4 neighbours of b in P_a form a maximum free set omitting b: some D-set of a contains b. Let z be joined to b by a variable of E' and suppose z is not adjacent to a. Then t(z) ≥ 6, bz has codegree 3, and by (4) some D-set of z contains b. By (4), t(z) = 6, so the union has at most 5 + 6 − 1 = 10 vertices, contradicting (2). So all T'-neighbours of b are a or common neighbours of a and b other than x, of which there are three: c, d, e. Symmetrically for a. The triangles of T' at b form a cubic graph on {a, c, d, e}, so a K4; the same holds at a. So c, d, e are pairwise adjacent, all edges on {a,b,c,d,e} are in E', and T' contains all ten triangles (cde too: its edges are variables in E', so it is a constraint on them and lies in T'). Every edge then has its three constraints, so T' is the set of triangles of a K5. That is 2-colourable (two 5-cycles), a contradiction.

**Hot edges.** Call an edge *hot* if it is in E'. Every triangle of G containing a hot edge is now in T', so:

- (5) a hot edge uw has exactly 3 common neighbours z, and then uz and wz are hot.

Let Q(w) be the set of hot neighbours of w. By (5), G[Q(w)] is cubic.

**Key observation.** *If u, z are nonadjacent, a and b are common neighbours of u and z, and ua and zb are hot, then a = b or a and b are adjacent.* Otherwise take F_u = N(u) ∩ N(a) and F_z = N(z) ∩ N(b). Each has 3 elements and {u} ∪ F_u, {z} ∪ F_z are free, so N(u) \ F_u and N(z) \ F_z have at most 6 elements each. Both contain a and b, so their union has at most 10 elements, contradicting (2) (whose proof works for any such sets).

**Some G[Q(w)] is a K4.** Vertices with t ≤ 5 are pairwise adjacent. If all hot vertices have t ≤ 5, then Q(w) is a clique, and being cubic it is a K4. Otherwise pick a hot vertex w with t(w) ≥ 6, so β(P_w) ≤ 3. In the cubic graph Q = G[Q(w)], which has at most 9 vertices:

- (i) *Q has diameter at most 2.* If y is not adjacent to q or to any neighbour of q, then N_Q(q) ∪ {y} is a free set of P_w with 4 elements.
- (ii) *Common neighbours in Q of nonadjacent vertices are adjacent*, by the key observation.

Suppose no neighbourhood in Q is a clique.

1. *Every N_Q(q) contains an edge.* Otherwise the 6 edges leaving N_Q(q) away from q end in distinct vertices by (ii), so Q has at least 10 vertices.
2. *N_Q(q) = {a, b, c} contains exactly one edge.* Suppose a ~ b ~ c and a ≁ c. Let a', c' be the third neighbours of a and c. By (ii) a' ≠ c', and by (i) the only possible neighbours of a' are a and c', too few.
3. So N_Q(q) = {a, b, c} with a ~ b only. Let a', b' be the third neighbours of a, b, and c₁, c₂ the other neighbours of c. Then a' ≠ b' by step 2, c₁ ~ c₂ by step 1, and c ≁ a' and c ≁ b' by (ii), so b' is not c₁ or c₂. By (i) the other two neighbours of a' lie in {b', c₁, c₂}, and by step 1 they are adjacent. If they are c₁ and c₂, then N_Q(c₁) = {c, c₂, a'} has two edges. If they are b' and cᵢ, then cᵢ has four neighbours. Both are impossible.

So some N_Q(q) is a clique and Q ⊇ K4 on q and its neighbours.

**Conclusion.** With w this gives a K5 all of whose ten triangles are in T'. By 3-regularity no other triangle of T' uses its edges. By minimality the rest of T' is colourable, and K5 is too (two 5-cycles), so T' is colourable, a contradiction. So G is not a counterexample, and the theorem holds for n ≤ 46. ∎

An earlier version of this step used a computer search over local configurations. It is no longer needed; the code is kept in `search/` as an independent check.

## 4. Where it stops

The next possible minimum counterexample has n = R(3,11), which is between 47 and 50. The gaps R(3,11) − R(3,10) and R(3,11) − R(3,9) then control the argument, and links may have larger β.
