# Erdős problem 151: all graphs on at most 46 vertices

[Erdős problem 151](https://www.erdosproblems.com/151) asks whether every graph on n vertices has a set of at most n − H(n) vertices meeting every maximal clique (with at least 2 vertices), where H(n) is the independence number guaranteed in triangle-free graphs on n vertices. **The full problem is open.**

This repository proves it for every graph with **n ≤ 46**, checked in Lean 4. **This is not the largest order claimed.** [twinkevangelism/erdos-research](https://github.com/twinkevangelism/erdos-research/blob/main/problem151/order50/PROOF.md) has a written proof for all graphs with n ≤ 52 (12 December 2026, expert review pending), by a different method that builds on a K4-free theorem of SanskarX10 and contributors. What this repository adds is a complete Lean proof for all graphs with n ≤ 46, from Ramsey bounds alone, by another argument. We know of no earlier end-to-end Lean proof for all graphs in this range, but the search was not exhaustive. The case n ≤ 39 is due to [veljjanoski/erdos151](https://github.com/veljjanoski/erdos151).

## What is and is not verified

- `lean/Erdos151/Main.lean`, theorem `erdos_151_le_46`, has no `sorry` and uses only the axioms `propext`, `Classical.choice`, `Quot.sound`. It was also accepted by `leanchecker` and by the external checker `nanoda`.
- It **assumes** published bounds on the Ramsey numbers R(3,k) for k ≤ 11, listed in the structure `RamseyFacts`. They are not proved here. No upper bound on R(3,10) is needed.
- `lean/Erdos151/Sanity.lean` proves that the definitions of maximal clique, τ and H mean what they should.
- The mathematics and the code were written with an AI system (Claude). A separate AI reviewer rebuilt and tested the proof and found no error in it. No human referee has read it yet.

## Files

| path | contents |
|---|---|
| `PROOF.md` | the proof in words |
| `lean/` | the Lean proof (Lean 4.36.0, Mathlib v4.36.0) |
| `search/` | an older computer search for one step, no longer needed |

To check the proof: `cd lean && lake exe cache get && lake build`.

| Lean file | step |
|---|---|
| `Coloring.lean` | weak 2-colourings of hypergraphs with small degrees |
| `Cubic.lean` | the local structure argument |
| `Graph.lean` | free sets, vertex deletion, 3-regular triangle families |
| `Core.lean`, `CaseLow.lean` | the colouring argument in both cases |
| `Main.lean` | induction on n and the final theorem |
