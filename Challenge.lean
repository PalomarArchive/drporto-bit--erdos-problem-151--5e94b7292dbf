module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős problem 151 for graphs on at most 46 vertices

For a finite graph `G`, let `τ(G)` be the least number of vertices meeting every inclusion-maximal
clique of `G` with at least two vertices. Let `H(n)` be the largest `k` such that every triangle-free
graph on `n` vertices has an independent set of size `k`. Erdős and Gallai asked whether
`τ(G) ≤ n - H(n)` for every graph `G` on `n` vertices
([Erdős problem 151](https://www.erdosproblems.com/151)). The problem is open.

This file states the inequality for all graphs with `n ≤ 46`, **conditionally** on the published
values and bounds for the Ramsey numbers `R(3,k)` collected in `RamseyFacts`. Those facts are a
hypothesis of the theorem and are not proved in this repository.
-/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- `K` is an inclusion-maximal clique of `G` with at least two vertices. -/
def MC (K : Finset V) : Prop :=
  2 ≤ K.card ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) ∧ ∀ v, v ∉ K → ∃ c ∈ K, ¬ G.Adj v c

/-- Every triangle-free graph on `n` vertices has an independent set of size at least `k`.
In terms of Ramsey numbers this says `R(3,k) ≤ n`. -/
def TF (n k : ℕ) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
  (∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False) →
  ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ k ≤ I.card

/-- Published facts about Ramsey numbers, used as a hypothesis: `R(3,k) = 3, 6, 9, 14, 18, 23, 28, 36`
for `k = 2, …, 9` (fields `u` are upper bounds, fields `l` lower bounds), `R(3,10) ≥ 40` and
`R(3,11) ≥ 47`. See Radziszowski, *Small Ramsey Numbers*, Electron. J. Combin. DS1. -/
structure RamseyFacts : Prop where
  u2 : TF 3 2
  u3 : TF 6 3
  u4 : TF 9 4
  u5 : TF 14 5
  u6 : TF 18 6
  u7 : TF 23 7
  u8 : TF 28 8
  u9 : TF 36 9
  l2 : ¬ TF 2 2
  l3 : ¬ TF 5 3
  l4 : ¬ TF 8 4
  l5 : ¬ TF 13 5
  l6 : ¬ TF 17 6
  l7 : ¬ TF 22 7
  l8 : ¬ TF 27 8
  l9 : ¬ TF 35 9
  l10 : ¬ TF 39 10
  l11 : ¬ TF 46 11

variable {G}

/-- The clique transversal number `τ(G)`: the least size of a vertex set meeting every maximal
clique with at least two vertices. The set of such sizes is nonempty, since all of `V` qualifies. -/
noncomputable def tau (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ S : Finset V, (∀ K, MC G K → ∃ v ∈ K, v ∈ S) ∧ S.card = m}

/-- `H(n)`: the largest `k` such that every triangle-free graph on `n` vertices has an independent
set of size `k`. The set of such `k` contains `0` and is bounded by `n`. -/
noncomputable def H (n : ℕ) : ℕ := sSup {k | TF n k}

/-- **Erdős problem 151 for `n ≤ 46`**, conditional on the published Ramsey numbers `RamseyFacts`:
every graph `G` on `n ≤ 46` vertices satisfies `τ(G) ≤ n - H(n)`. (Always `H(n) ≤ n`, so the
subtraction does not truncate.) -/
theorem erdos_151_le_46 (R : RamseyFacts) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 46) : tau G ≤ Fintype.card V - H (Fintype.card V) := by
  sorry

end Erdos151
