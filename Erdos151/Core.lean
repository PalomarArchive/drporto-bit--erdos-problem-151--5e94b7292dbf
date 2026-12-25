module

public import Erdos151.Coloring
public import Erdos151.Graph
public import Mathlib.Data.Fintype.EquivFin

/-! # The colouring argument for a tight graph -/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- `K₅` has a 2-colouring of its edges without monochromatic triangles. -/
theorem five_cycle : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    ((b = a + 1 ∨ a = b + 1) ∨ (c = a + 1 ∨ a = c + 1) ∨ (c = b + 1 ∨ b = c + 1)) ∧
    (¬(b = a + 1 ∨ a = b + 1) ∨ ¬(c = a + 1 ∨ a = c + 1) ∨ ¬(c = b + 1 ∨ b = c + 1)) := by decide

theorem pair_mem_powersetCard {t : Finset V} {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    ({a, b} : Finset V) ∈ t.powersetCard 2 := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun y hy => ?_, Finset.card_pair h⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact ha
  · rw [Finset.mem_singleton.1 hy]; exact hb

theorem triple_eq {t : Finset V} (ht : t.card = 3) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    ∃ z ∈ t, z ≠ a ∧ z ≠ b ∧ t = {a, b, z} := by
  have h1 : ({a, b} : Finset V) ⊆ t := (Finset.mem_powersetCard.1 (pair_mem_powersetCard ha hb h)).1
  have h2 : (t \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h1, Finset.card_pair h, ht]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h2
  have hz' : z ∈ t \ {a, b} := by rw [hz]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  refine ⟨z, hz'.1, hz'.2.1, hz'.2.2, ?_⟩
  rw [← Finset.sdiff_union_of_subset h1, hz]
  ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto

/-- Triples through a pair, all of whose third vertices lie in `M`. -/
theorem filter_subset_image (T : Finset (Finset V)) (h3 : ∀ t ∈ T, t.card = 3) {a b : V} (hab : a ≠ b)
    (M : Finset V) (hM : ∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset V) ∈ T → z ∈ M) :
    T.filter (fun t => ({a, b} : Finset V) ∈ t.powersetCard 2) ⊆
      M.image (fun z => ({a, b, z} : Finset V)) := by
  intro t ht
  obtain ⟨ht, h⟩ := Finset.mem_filter.1 ht
  have hs := (Finset.mem_powersetCard.1 h).1
  obtain ⟨z, _, h1, h2, rfl⟩ := triple_eq (h3 t ht) (hs (by simp : a ∈ ({a, b} : Finset V)))
    (hs (by simp : b ∈ ({a, b} : Finset V))) hab
  exact Finset.mem_image.2 ⟨z, hM z h1 h2 ht, rfl⟩

theorem filter_full (T : Finset (Finset V)) (h3 : ∀ t ∈ T, t.card = 3) {a b : V} (hab : a ≠ b)
    (M : Finset V) (hM : ∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset V) ∈ T → z ∈ M)
    (hc : M.card ≤ (T.filter (fun t => ({a, b} : Finset V) ∈ t.powersetCard 2)).card) :
    M.card = (T.filter (fun t => ({a, b} : Finset V) ∈ t.powersetCard 2)).card ∧
      ∀ z ∈ M, ({a, b, z} : Finset V) ∈ T := by
  have hs := filter_subset_image T h3 hab M hM
  have h1 := Finset.card_le_card hs
  have h2 : (M.image (fun z => ({a, b, z} : Finset V))).card ≤ M.card := Finset.card_image_le
  have he := Finset.eq_of_subset_of_card_le hs (by omega)
  refine ⟨by omega, fun z hz => ?_⟩
  have : ({a, b, z} : Finset V) ∈ T.filter (fun t => ({a, b} : Finset V) ∈ t.powersetCard 2) := by
    rw [he]; exact Finset.mem_image.2 ⟨z, hz, rfl⟩
  exact (Finset.mem_filter.1 this).1

/-- A minimal bad family cannot contain all triangles of a 5-set. -/
theorem no_K5 (vs : Finset V → Finset (Finset V)) (T' : Finset (Finset V))
    (h3 : ∀ t ∈ T', t.card = 3) (hvs : ∀ t ∈ T', vs t = t.powersetCard 2)
    (hbad : ¬ ∃ c, WC vs T' c) (hmin : ∀ S, S ⊂ T' → ∃ c, WC vs S c)
    (hreg : ∀ t ∈ T', ∀ e ∈ vs t, (T'.filter (e ∈ vs ·)).card = 3)
    (S : Finset V) (hS : S.card = 5) (hall : ∀ t ⊆ S, t.card = 3 → t ∈ T') : False := by
  let S3 := S.powersetCard 3
  have hS3 : ∀ t, t ∈ S3 ↔ t ⊆ S ∧ t.card = 3 := fun t => Finset.mem_powersetCard
  have hsub : S3 ⊆ T' := fun t ht => hall t ((hS3 t).1 ht).1 ((hS3 t).1 ht).2
  have hneS : S3.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, hS]; decide
  obtain ⟨c, hc⟩ := hmin (T' \ S3) (Finset.sdiff_ssubset hsub hneS)
  let φ := S.equivFinOfCardEq hS
  let h : V → Fin 5 := fun v => if hv : v ∈ S then φ ⟨v, hv⟩ else 0
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → h a ≠ h b := by
    intro a ha b hb hab he
    simp only [h, ha, hb, dif_pos] at he
    exact hab (congrArg Subtype.val (φ.injective he))
  let g : Finset V → Bool := fun e => decide (∃ a ∈ e, ∃ b ∈ e, h b = h a + 1)
  have hg : ∀ a b, g {a, b} = true ↔ (h b = h a + 1 ∨ h a = h b + 1) := by
    intro a b
    have hn : ∀ i : Fin 5, i ≠ i + 1 := by decide
    simp only [g, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, y, rfl | rfl, hxy⟩
      · exact absurd hxy (hn _)
      · exact Or.inl hxy
      · exact Or.inr hxy
      · exact absurd hxy (hn _)
    · rintro (hh | hh)
      · exact ⟨a, Or.inl rfl, b, Or.inr rfl, hh⟩
      · exact ⟨b, Or.inr rfl, a, Or.inl rfl, hh⟩
  -- triangles through an edge inside S lie inside S
  have hin : ∀ t ∈ T', ∀ e ∈ vs t, e ⊆ S → t ∈ S3 := by
    intro t ht e he heS
    have he' := he
    rw [hvs t ht, Finset.mem_powersetCard] at he'
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he'.2
    have ha : a ∈ S := heS (by simp)
    have hb : b ∈ S := heS (by simp)
    have hr := hreg t ht _ he
    let M := (S.erase a).erase b
    have hM : M.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha, hS]
    have himg : M.image (fun z => ({a, b, z} : Finset V)) ⊆ T'.filter (({a, b} : Finset V) ∈ vs ·) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
      simp only [M, Finset.mem_erase] at hz
      have hT : ({a, b, z} : Finset V) ∈ T' := by
        apply hall
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hz.2.2
        · exact Finset.card_eq_three.2 ⟨a, b, z, hab, hz.2.1.symm, hz.1.symm, rfl⟩
      refine Finset.mem_filter.2 ⟨hT, ?_⟩
      rw [hvs _ hT]
      exact pair_mem_powersetCard (by simp) (by simp) hab
    have hicard : (M.image (fun z => ({a, b, z} : Finset V))).card = 3 := by
      rw [Finset.card_image_of_injOn, hM]
      intro y hy z hz hyz
      simp only [M, Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff, Finset.mem_coe] at hy hz
      have : y ∈ ({a, b, z} : Finset V) := by
        have h1 : y ∈ ({a, b, y} : Finset V) := by simp
        simp only at hyz
        rw [hyz] at h1; exact h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    have heq := Finset.eq_of_subset_of_card_le himg (by rw [hr, hicard])
    have hm : t ∈ T'.filter (({a, b} : Finset V) ∈ vs ·) := Finset.mem_filter.2 ⟨ht, he⟩
    rw [← heq] at hm
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hm
    simp only [M, Finset.mem_erase] at hz
    rw [hS3]
    refine ⟨?_, h3 _ ht⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hz.2.2
  apply hbad
  refine ⟨fun e => if e ⊆ S then g e else c e, fun t ht => ?_⟩
  by_cases htS : t ∈ S3
  · have ht' := (hS3 t).1 htS
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht'.2
    have hp : p ∈ S := ht'.1 (by simp)
    have hq : q ∈ S := ht'.1 (by simp)
    have hr : r ∈ S := ht'.1 (by simp)
    have m1 : ({p, q} : Finset V) ∈ vs {p, q, r} := by
      rw [hvs _ ht]; exact pair_mem_powersetCard (by simp) (by simp) hpq
    have m2 : ({p, r} : Finset V) ∈ vs {p, q, r} := by
      rw [hvs _ ht]; exact pair_mem_powersetCard (by simp) (by simp) hpr
    have m3 : ({q, r} : Finset V) ∈ vs {p, q, r} := by
      rw [hvs _ ht]; exact pair_mem_powersetCard (by simp) (by simp) hqr
    have i1 : ({p, q} : Finset V) ⊆ S := by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    have i2 : ({p, r} : Finset V) ⊆ S := by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    have i3 : ({q, r} : Finset V) ⊆ S := by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    obtain ⟨f1, f2⟩ := five_cycle (h p) (h q) (h r) (hinj p hp q hq hpq) (hinj p hp r hr hpr)
      (hinj q hq r hr hqr)
    rw [← hg, ← hg, ← hg] at f1 f2
    constructor
    · rcases f1 with f | f | f
      · exact ⟨_, m1, by simp only [i1, if_true]; exact f⟩
      · exact ⟨_, m2, by simp only [i2, if_true]; exact f⟩
      · exact ⟨_, m3, by simp only [i3, if_true]; exact f⟩
    · intro _
      rcases f2 with f | f | f
      · exact ⟨_, m1, by simp only [i1, if_true]; exact Bool.eq_false_iff.2 f⟩
      · exact ⟨_, m2, by simp only [i2, if_true]; exact Bool.eq_false_iff.2 f⟩
      · exact ⟨_, m3, by simp only [i3, if_true]; exact Bool.eq_false_iff.2 f⟩
  · have hnot : ∀ e ∈ vs t, ¬ e ⊆ S := fun e he h => htS (hin t ht e he h)
    obtain ⟨⟨e, he, h1⟩, h2⟩ := hc t (Finset.mem_sdiff.2 ⟨ht, htS⟩)
    refine ⟨⟨e, he, by simp only [hnot e he, if_false]; exact h1⟩, fun hh => ?_⟩
    obtain ⟨e, he, h1⟩ := h2 hh
    exact ⟨e, he, by simp only [hnot e he, if_false]; exact h1⟩

/-- 3-cliques of `G`. -/
def Tri (G : SimpleGraph V) (t : Finset V) : Prop :=
  t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b

theorem tri_mk {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) :
    Tri G ({a, b, c} : Finset V) := by
  refine ⟨Finset.card_eq_three.2 ⟨a, b, c, h1.ne, h2.ne, h3.ne, rfl⟩, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | (apply SimpleGraph.Adj.symm; assumption)

theorem tri_cn {a b z : V} (hab : a ≠ b) (ha : z ≠ a) (hb : z ≠ b)
    (h : Tri G ({a, b, z} : Finset V)) : z ∈ cn G a b :=
  (mem_cn G).2 ⟨h.2 a (by simp) z (by simp) ha.symm, h.2 b (by simp) z (by simp) hb.symm⟩

/-- Case I: every edge is in at most three triangles (and the graph is tight), or at most two. -/
theorem case_all {k : ℕ} (hTF : TF (Fintype.card V) k)
    (hcod : ∀ a b, G.Adj a b → (cn G a b).card ≤ 3)
    (hT : Tight G ∨ ∀ a b, G.Adj a b → (cn G a b).card ≤ 2) : HasFree G k := by
  let T : Finset (Finset V) := univ.filter (Tri G)
  let vs : Finset V → Finset (Finset V) := fun t => t.powersetCard 2
  have hTm : ∀ t, t ∈ T ↔ Tri G t := by simp [T]
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht => ((hTm t).1 ht).1
  have hv3 : ∀ t ∈ T, (vs t).card = 3 := fun t ht => by
    simp only [vs, Finset.card_powersetCard, h3 t ht]; decide
  have hsub : ∀ R ⊆ T, ∀ a b, a ≠ b →
      R.filter (fun t => ({a, b} : Finset V) ∈ vs t) ⊆ (cn G a b).image (fun z => {a, b, z}) :=
    fun R hR a b hab => filter_subset_image R (fun t ht => h3 t (hR ht)) hab _
      fun z h1 h2 h => tri_cn hab h1 h2 ((hTm _).1 (hR h))
  have hdeg : ∀ e, (T.filter (e ∈ vs ·)).card ≤ 3 := by
    intro e
    rcases Finset.eq_empty_or_nonempty (T.filter (e ∈ vs ·)) with h | ⟨t, ht0⟩
    · rw [h]; simp
    · obtain ⟨ht, he⟩ := Finset.mem_filter.1 ht0
      obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      have hadj := ((hTm t).1 ht).2 a (hs (by simp)) b (hs (by simp)) hab
      exact (Finset.card_le_card (hsub T (Finset.Subset.refl _) a b hab)).trans
        (Finset.card_image_le.trans (hcod a b hadj))
  rcases weak_coloring_or_regular vs T (fun t ht => Or.inr (hv3 t ht)) hdeg
      (fun t ht h2 => by have := hv3 t ht; omega) with ⟨c, hc⟩ | ⟨T', hT', hne, hbad, hmin, _, hreg⟩
  · refine hasFree_of_red G hTF
      (fun a b => G.Adj a b ∧ (cn G a b = ∅ ∨ c {a, b} = true)) ?_ (fun a b h => h.1) ?_ ?_
    · rintro a b ⟨h1, h2⟩
      refine ⟨h1.symm, ?_⟩
      rw [Finset.pair_comm b a, show cn G b a = cn G a b from Finset.inter_comm _ _]; exact h2
    · rintro p q r ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
      have ht : ({p, q, r} : Finset V) ∈ T := (hTm _).2 (tri_mk a1 a3 a2)
      have e1 : c {p, q} = true := b1.resolve_left fun h => by
        have : r ∈ cn G p q := (mem_cn G).2 ⟨a3, a2⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      have e2 : c {q, r} = true := b2.resolve_left fun h => by
        have : p ∈ cn G q r := (mem_cn G).2 ⟨a1.symm, a3.symm⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      have e3 : c {p, r} = true := b3.resolve_left fun h => by
        have : q ∈ cn G p r := (mem_cn G).2 ⟨a1, a2.symm⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      obtain ⟨e, he, hf⟩ := (hc _ ht).2 (hv3 _ ht)
      obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      have ha := hs (show a ∈ ({a, b} : Finset V) by simp)
      have hb := hs (show b ∈ ({a, b} : Finset V) by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | simp_all [Finset.pair_comm]
    · intro K hK
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hK.1
      have hadj := hK.2.1 a ha b hb hab
      by_cases h : cn G a b = ∅
      · exact ⟨a, ha, b, hb, hadj, Or.inl h⟩
      · -- K has a third vertex
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 h
        have hz' := (mem_cn G).1 hz
        have : ∃ r ∈ K, r ≠ a ∧ r ≠ b := by
          by_contra hcon
          push Not at hcon
          have hKab : ∀ y ∈ K, y = a ∨ y = b := fun y hy => by
            by_cases h1 : y = a
            · exact Or.inl h1
            · exact Or.inr (hcon y hy h1)
          obtain ⟨w, hw, hn⟩ := hK.2.2 z (fun h => by
            rcases hKab z h with rfl | rfl
            · exact G.irrefl hz'.1
            · exact G.irrefl hz'.2)
          rcases hKab w hw with rfl | rfl
          · exact hn hz'.1.symm
          · exact hn hz'.2.symm
        obtain ⟨r, hr, hra, hrb⟩ := this
        have ht : ({a, b, r} : Finset V) ∈ T :=
          (hTm _).2 (tri_mk hadj (hK.2.1 a ha r hr hra.symm) (hK.2.1 b hb r hr hrb.symm))
        obtain ⟨e, he, hf⟩ := (hc _ ht).1
        obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 he
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
        have hKs : ({a, b, r} : Finset V) ⊆ K := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have hp := hKs (hs (show p ∈ ({p, q} : Finset V) by simp))
        have hq := hKs (hs (show q ∈ ({p, q} : Finset V) by simp))
        exact ⟨p, hp, q, hq, hK.2.1 p hp q hq hpq, Or.inr hf⟩
  · exfalso
    have h3' : ∀ t ∈ T', t.card = 3 := fun t ht => h3 t (hT' ht)
    have hfull : ∀ t ∈ T', ∀ u ∈ t, ∀ w ∈ t, u ≠ w →
        (cn G u w).card = 3 ∧ ∀ z ∈ cn G u w, ({u, w, z} : Finset V) ∈ T' := by
      intro t ht u hu w hw huw
      have hr := hreg t ht _ (pair_mem_powersetCard hu hw huw)
      have hadj := ((hTm t).1 (hT' ht)).2 u hu w hw huw
      have := filter_full T' h3' huw (cn G u w)
        (fun z h1 h2 h => tri_cn huw h1 h2 ((hTm _).1 (hT' h)))
        (by have := hcod u w hadj; simp only [vs] at hr; omega)
      simp only [vs] at hr
      exact ⟨by omega, this.2⟩
    rcases hT with hT | hT
    · exact no_regular hT T' hne h3' (fun t ht => ((hTm t).1 (hT' ht)).2) hfull
        (no_K5 vs T' h3' (fun _ _ => rfl) hbad hmin hreg)
    · obtain ⟨t, ht⟩ := hne
      obtain ⟨a, b, c, hab, _, _, e⟩ := Finset.card_eq_three.1 (h3' t ht)
      have ha : a ∈ t := by simp [e]
      have hb : b ∈ t := by simp [e]
      have h1 := (hfull t ht a ha b hb hab).1
      have h2 := hT a b (((hTm t).1 (hT' ht)).2 a ha b hb hab)
      omega

end Erdos151
