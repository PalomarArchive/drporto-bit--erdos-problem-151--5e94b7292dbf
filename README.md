# Erdős problem 151: all graphs on at most 46 vertices

[Erdős problem 151](https://www.erdosproblems.com/151) asks whether every graph on n vertices has a set of at most n − H(n) vertices meeting every maximal clique (with at least 2 vertices), where H(n) is the independence number guaranteed in triangle-free graphs on n vertices. **The full problem is open.**

This repository proves it for every graph with **n ≤ 46**, checked in Lean 4. The previous bound for all graphs that we found was n ≤ 39 ([veljjanoski/erdos151](https://github.com/veljjanoski/erdos151)). For K4-free graphs others have gone further.

## What is and is not verified

- `lean/Erdos151/Main.lean`, theorem `erdos_151_le_46`, has no `sorry` and uses only the axioms `propext`, `Classical.choice`, `Quot.sound`. It was also accepted by `leanchecker` and by the external checker `nanoda`.
- It **assumes** published bounds on the Ramsey numbers R(3,k) for k ≤ 11, listed in the structure `RamseyFacts`. They are not proved here. The deepest is R(3,10) ≤ 41 (Angeltveit).
- `lean/Erdos151/Sanity.lean` proves that the definitions of maximal clique, τ and H mean what they should.
- The mathematics and the code were written with an AI system (Claude). No human referee has read them yet.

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
