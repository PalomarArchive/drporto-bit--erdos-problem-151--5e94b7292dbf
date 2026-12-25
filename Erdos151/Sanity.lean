module

public import Erdos151.Main

/-! Checks that the definitions mean what they should. -/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

/-- `tau` is attained by an actual transversal (the infimum is not over an empty set). -/
theorem tau_attained {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, (∀ K, MC G K → ∃ v ∈ K, v ∈ S) ∧ S.card = tau G := by
  refine Nat.sInf_mem (s := {m | ∃ S : Finset V, (∀ K, MC G K → ∃ v ∈ K, v ∈ S) ∧ S.card = m})
    ⟨_, univ, fun K hK => ?_, rfl⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by have := hK.1; omega : 0 < K.card)
  exact ⟨v, hv, mem_univ v⟩

/-- `MC` is: an inclusion-maximal clique, with at least two vertices. -/
theorem mc_iff {V : Type} [Fintype V] (G : SimpleGraph V) (K : Finset V) :
    MC G K ↔ 2 ≤ K.card ∧ Maximal (fun S : Finset V => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) K := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun S hS hKS v hv => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
  · by_contra hvK
    obtain ⟨c, hc, hn⟩ := h3 v hvK
    exact hn (hS v hv c (hKS hc) fun h => hvK (h ▸ hc))
  · intro v hv
    by_contra hcon
    push Not at hcon
    refine hv (h3 (y := insert v K) ?_ (Finset.subset_insert v K) (Finset.mem_insert_self v K))
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with ea | ha' <;> rcases Finset.mem_insert.1 hb with eb | hb'
    · exact absurd (ea.trans eb.symm) hab
    · rw [ea]; exact hcon b hb'
    · rw [eb]; exact (hcon a ha').symm
    · exact h2 a ha' b hb' hab

/-- `H n` is the largest `k` with `TF n k`. -/
theorem le_H_iff (n k : ℕ) : k ≤ H n ↔ TF n k :=
  ⟨fun h => (TF_H n).mono_right h, fun h => le_csSup ⟨n, fun _ h => h.le⟩ h⟩

end Erdos151
