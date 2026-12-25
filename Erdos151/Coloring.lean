module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset

/-! # Weak 2-colourings of hypergraphs with small degrees (abstract part of the argument) -/

@[expose] public section

namespace Erdos151
open Finset

variable {ι E : Type} [DecidableEq ι] [DecidableEq E]

/-- `c` (true = red) gives every member of `T` a red element, and every 3-element member also a blue one. -/
def WC (vs : ι → Finset E) (T : Finset ι) (c : E → Bool) : Prop :=
  ∀ t ∈ T, (∃ e ∈ vs t, c e = true) ∧ ((vs t).card = 3 → ∃ e ∈ vs t, c e = false)

/-- Fewer equations than unknowns: a nonzero solution. -/
theorem exists_kernel (vs : ι → Finset E) (T : Finset ι) (S : Finset E) (h : T.card < S.card) :
    ∃ x : E → ℚ, (∃ e ∈ S, x e ≠ 0) ∧ ∀ t ∈ T, ∑ e ∈ S.filter (· ∈ vs t), x e = 0 := by
  classical
  let f : (S → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun x t => ∑ e : S, if (e : E) ∈ vs t then x e else 0
      map_add' := by
        intro x y; ext t; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := by
        intro a x; ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp }
  have hlt : Module.finrank ℚ (T → ℚ) < Module.finrank ℚ (S → ℚ) := by
    simpa using h
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hx' : f x = 0 := hx
  refine ⟨fun e => if h : e ∈ S then x ⟨e, h⟩ else 0, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hx0
    ext e
    have := hcon e.1 e.2
    simpa using this
  · intro t ht
    have h1 := congrFun hx' ⟨t, ht⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    rw [Finset.sum_filter, ← Finset.sum_attach S]
    refine Eq.trans ?_ h1
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp

/-- Seymour's inequality for minimal families without a weak colouring. -/
theorem card_le_of_minimal (vs : ι → Finset E) (T : Finset ι)
    (hne : ∀ t ∈ T, (vs t).Nonempty)
    (hbad : ¬ ∃ c, WC vs T c) (hmin : ∀ S, S ⊂ T → ∃ c, WC vs S c) :
    (T.biUnion vs).card ≤ T.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, ⟨e0, he0, hx0⟩, hx⟩ := exists_kernel vs T _ hlt
  obtain ⟨t0, ht0, het0⟩ := Finset.mem_biUnion.1 he0
  let S := T.filter (fun t => ∀ e ∈ vs t, x e = 0)
  have hS : S ⊂ T := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have : t0 ∈ S := h ▸ ht0
    exact hx0 ((Finset.mem_filter.1 this).2 e0 het0)
  obtain ⟨c, hc⟩ := hmin S hS
  apply hbad
  refine ⟨fun e => if x e = 0 then c e else decide (0 < x e), fun t ht => ?_⟩
  by_cases hz : ∀ e ∈ vs t, x e = 0
  · obtain ⟨⟨e, he, h1⟩, h2⟩ := hc t (Finset.mem_filter.2 ⟨ht, hz⟩)
    refine ⟨⟨e, he, by simp [hz e he, h1]⟩, fun h3 => ?_⟩
    obtain ⟨e, he, h1⟩ := h2 h3
    exact ⟨e, he, by simp [hz e he, h1]⟩
  · push Not at hz
    obtain ⟨e1, he1, hxe1⟩ := hz
    have hf : (T.biUnion vs).filter (· ∈ vs t) = vs t := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨t, ht, h⟩, h⟩⟩
    have hsum := hx t ht
    rw [hf] at hsum
    constructor
    · obtain ⟨e, he, hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum ⟨e1, he1, hxe1⟩
      exact ⟨e, he, by simp [hpos.ne', hpos]⟩
    · intro _
      have hsum' : ∑ e ∈ vs t, (-x e) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
      obtain ⟨e, he, hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum'
        ⟨e1, he1, neg_ne_zero.2 hxe1⟩
      have hneg : x e < 0 := by linarith
      exact ⟨e, he, by simp [hneg.ne, hneg.le]⟩

/-- Either there is a weak colouring, or a minimal bad subfamily consists of triples and is 3-regular. -/
theorem weak_coloring_or_regular (vs : ι → Finset E) (T : Finset ι)
    (h23 : ∀ t ∈ T, (vs t).card = 2 ∨ (vs t).card = 3)
    (hdeg : ∀ e, (T.filter (e ∈ vs ·)).card ≤ 3)
    (hdeg2 : ∀ t ∈ T, (vs t).card = 2 → ∀ e ∈ vs t, (T.filter (e ∈ vs ·)).card ≤ 2) :
    (∃ c, WC vs T c) ∨
    ∃ T' ⊆ T, T'.Nonempty ∧ (¬ ∃ c, WC vs T' c) ∧ (∀ S, S ⊂ T' → ∃ c, WC vs S c) ∧
      (∀ t ∈ T', (vs t).card = 3) ∧
      ∀ t ∈ T', ∀ e ∈ vs t, (T'.filter (e ∈ vs ·)).card = 3 := by
  classical
  by_cases hbad : ∃ c, WC vs T c
  · exact Or.inl hbad
  right
  obtain ⟨T', hT'm, hle⟩ := Finset.exists_min_image
    (T.powerset.filter fun S => ¬ ∃ c, WC vs S c) Finset.card
    ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset_self T, hbad⟩⟩
  have hT' : T' ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 hT'm).1
  have hbad' := (Finset.mem_filter.1 hT'm).2
  have hmin : ∀ S, S ⊂ T' → ∃ c, WC vs S c := by
    intro S hS
    by_contra h
    have h1 := hle S (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS.1.trans hT'), h⟩)
    have h2 := Finset.card_lt_card hS
    omega
  have hneT : T'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hbad' ⟨fun _ => true, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  have hne : ∀ t ∈ T', (vs t).Nonempty := fun t ht => by
    rw [← Finset.card_pos]; rcases h23 t (hT' ht) with h | h <;> omega
  have hcard := card_le_of_minimal vs T' hne hbad' hmin
  set X := T'.biUnion vs with hX
  let d : E → ℕ := fun e => (T'.filter (e ∈ vs ·)).card
  let d2 : E → ℕ := fun e => ((T'.filter (fun t => (vs t).card = 2)).filter (e ∈ vs ·)).card
  have hdle : ∀ e, d e ≤ (T.filter (e ∈ vs ·)).card := fun e =>
    Finset.card_le_card (Finset.filter_subset_filter _ hT')
  have hd2d : ∀ e, d2 e ≤ d e := fun e =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  -- double counting
  have dc : ∀ R ⊆ T', ∑ e ∈ X, (R.filter (e ∈ vs ·)).card = ∑ t ∈ R, (vs t).card := by
    intro R hR
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, hX, Finset.mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨t, hR ht, h⟩, h⟩⟩
  have s1 : ∑ e ∈ X, d e = ∑ t ∈ T', (vs t).card := dc T' (Finset.Subset.refl _)
  have s2 : ∑ e ∈ X, d2 e = ∑ t ∈ T'.filter (fun t => (vs t).card = 2), (vs t).card :=
    dc _ (Finset.filter_subset _ _)
  have s2' : ∑ e ∈ X, d2 e = 2 * (T'.filter (fun t => (vs t).card = 2)).card := by
    rw [s2, Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.1 ht).2)]
    simp [mul_comm]
  have s1' : ∑ t ∈ T', (vs t).card + (T'.filter (fun t => (vs t).card = 2)).card = 3 * T'.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 3)]
    · simp [mul_comm]
    · intro t ht
      rcases h23 t (hT' ht) with h | h <;> simp [h]
  -- pointwise bound
  have hpt : ∀ e ∈ X, 2 * d e + d2 e ≤ 6 := by
    intro e _
    by_cases h0 : d2 e = 0
    · have := hdle e; have := hdeg e; omega
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      simp only [Finset.mem_filter] at ht
      have h1 := hdeg2 t (hT' ht.1.1) ht.1.2 e ht.2
      have := hdle e; have := hd2d e; omega
  have hsum : ∑ e ∈ X, (2 * d e + d2 e) = 6 * T'.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2']; omega
  have hsum6 : ∑ e ∈ X, (2 * d e + d2 e) = ∑ _e ∈ X, 6 := by
    apply le_antisymm (Finset.sum_le_sum hpt)
    rw [hsum]; simp only [Finset.sum_const, smul_eq_mul]; omega
  have heq : ∀ e ∈ X, 2 * d e + d2 e = 6 := (Finset.sum_eq_sum_iff_of_le hpt).1 hsum6
  -- no pairs
  have hpair : T'.filter (fun t => (vs t).card = 2) = ∅ := by
    by_contra hP
    set P := T'.filter (fun t => (vs t).card = 2) with hPdef
    set R := T'.filter (fun t => ¬ (vs t).card = 2) with hRdef
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hP
    have hR : R ⊂ T' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have h1 := (Finset.mem_filter.1 hp)
      have : p ∈ R := h ▸ h1.1
      exact (Finset.mem_filter.1 this).2 h1.2
    obtain ⟨c, hc⟩ := hmin R hR
    apply hbad'
    refine ⟨fun e => if d2 e = 0 then c e else true, fun t ht => ?_⟩
    have hXt : ∀ e ∈ vs t, e ∈ X := fun e he => Finset.mem_biUnion.2 ⟨t, ht, he⟩
    by_cases h2 : (vs t).card = 2
    · obtain ⟨e, he⟩ := hne t ht
      refine ⟨⟨e, he, ?_⟩, fun h3 => by omega⟩
      have : 0 < d2 e := Finset.card_pos.2 ⟨t, by simp [ht, h2, he]⟩
      simp [this.ne']
    · have hz : ∀ e ∈ vs t, d2 e = 0 := by
        intro e he
        by_contra h0
        have h6 := heq e (hXt e he)
        have hdd := hd2d e
        have hlt : d2 e < d e := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.filter_subset_filter _ (Finset.filter_subset _ _), fun h => ?_⟩)
          have hm : t ∈ T'.filter (e ∈ vs ·) := Finset.mem_filter.2 ⟨ht, he⟩
          rw [← h] at hm
          exact h2 (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2
        obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
        simp only [Finset.mem_filter] at hs
        have h1 := hdeg2 s (hT' hs.1.1) hs.1.2 e hs.2
        have := hdle e
        omega
      obtain ⟨⟨e, he, h1⟩, h3⟩ := hc t (Finset.mem_filter.2 ⟨ht, h2⟩)
      refine ⟨⟨e, he, by simp [hz e he, h1]⟩, fun hh => ?_⟩
      obtain ⟨e, he, h1⟩ := h3 hh
      exact ⟨e, he, by simp [hz e he, h1]⟩
  refine ⟨T', hT', hneT, hbad', hmin, fun t ht => ?_, fun t ht e he => ?_⟩
  · rcases h23 t (hT' ht) with h | h
    · exact absurd (Finset.mem_filter.2 ⟨ht, h⟩) (by rw [hpair]; exact Finset.notMem_empty t)
    · exact h
  · have h6 := heq e (Finset.mem_biUnion.2 ⟨t, ht, he⟩)
    have h0 : d2 e = 0 := by simp only [d2, hpair]; simp
    change d e = 3
    omega

end Erdos151
