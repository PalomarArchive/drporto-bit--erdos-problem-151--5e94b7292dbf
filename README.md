# Erdős problem 151: all graphs on at most 46 vertices

[Erdős problem 151](https://www.erdosproblems.com/151) asks whether every graph on n vertices has a set of at most n − H(n) vertices meeting every maximal clique (with at least 2 vertices), where H(n) is the independence number guaranteed in triangle-free graphs on n vertices. **The full problem is open.**

This repository proves it for every graph with **n ≤ 46**, checked in Lean 4. **This is not the largest order claimed.** [twinkevangelism/erdos-research](https://github.com/twinkevangelism/erdos-research/blob/main/problem151/order50/PROOF.md) has a written proof for all graphs with n ≤ 52 (12 December 2026, expert review pending), by a different method that builds on a K4-free theorem of SanskarX10 and contributors. What this repository adds is a complete Lean proof for all graphs with n ≤ 46, from Ramsey bounds alone, by another argument. We know of no earlier end-to-end Lean proof for all graphs in this range, but the search was not exhaustive. The case n ≤ 39 is due to [veljjanoski/erdos151](https://github.com/veljjanoski/erdos151).

## What is and is not verified

- [`Challenge.lean`](Challenge.lean) is the statement to read. It contains the definitions and the theorem `erdos_151_le_46`, and nothing else.
- The proof has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It is accepted by Lean's kernel and by the external checker `nanoda`.
- The theorem is **conditional** on published facts about the Ramsey numbers R(3,k), listed in the structure `RamseyFacts`: the values for k = 2, …, 9, and R(3,10) ≥ 40, R(3,11) ≥ 47. They are not proved here. No upper bound on R(3,10) is needed.
- `Erdos151/Sanity.lean` proves that the definitions of maximal clique, τ and H mean what they should.

## How it was made

The argument, the prose and the Lean code were written by an AI system (Claude), working as an agent at the direction of Dennis Porto, who is responsible for this repository. A separate AI agent rebuilt and tested the proof and found no error in it. **No human mathematician has reviewed it.**

## Files

| path | contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement, and the module that proves it |
| `PROOF.md` | the proof in words |
| `Erdos151/Coloring.lean` | weak 2-colourings of hypergraphs with small degrees |
| `Erdos151/Cubic.lean` | the local structure argument |
| `Erdos151/Graph.lean` | free sets, vertex deletion, 3-regular triangle families |
| `Erdos151/Core.lean`, `Erdos151/CaseLow.lean` | the colouring argument in both cases |
| `Erdos151/Main.lean` | induction on n and the final theorem |
| `search/` | an older computer search for one step, no longer needed |

To check it: `lake exe cache get && lake build`. Lean 4.36.0, Mathlib v4.36.0.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
