module

public import Erdos151.Core

/-! # Case II: some vertex `x` has a small set `N(x) \ F` -/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem case_low {k : ℕ} (hTF : TF (Fintype.card V) k) (hT : Tight G)
    (x : V) (F : Finset V) (hF : Free G (insert x F)) (hx5 : (nb G x \ F).card ≤ 5)
    (hmin : ∀ v F', Free G (insert v F') → (nb G x \ F).card ≤ (nb G v \ F').card) :
    HasFree G k := by
  let N := nb G x
  have hN : ∀ v, v ∈ N ↔ G.Adj x v := fun v => mem_nb G
  have hxN : x ∉ N := fun h => G.irrefl ((hN x).1 h)
  have hcard : ∀ v w, (nb G v \ cn G v w).card + (cn G v w).card ≤ 9 := fun v w => by
    rw [card_sdiff_cn]; exact hT.deg v
  let A : Finset V := N.filter fun w => ∃ v, v ≠ x ∧ ¬ G.Adj x v ∧ G.Adj v w ∧ 3 ≤ (cn G v w).card
  have hAN : ∀ a ∈ A, a ∈ N := fun a ha => (Finset.mem_filter.1 ha).1
  have cnsymm : ∀ a b, cn G a b = cn G b a := fun a b => Finset.inter_comm _ _
  -- edges leaving N[x]
  have B1 : ∀ v w, v ≠ x → ¬ G.Adj x v → G.Adj v w → (cn G v w).card ≤ 3 := by
    intro v w h1 h2 h3
    have h := hT.pair x v h1.symm h2 F (cn G v w) hF (free_cn G h3)
    have := Finset.card_union_le (nb G x \ F) (nb G v \ cn G v w)
    have := hcard v w
    omega
  have B2 : ∀ a ∈ A, a ∈ F ∧ (nb G x \ F).card = 5 := by
    intro a ha
    obtain ⟨haN, v, h1, h2, h3, h4⟩ := Finset.mem_filter.1 ha
    have h := hT.pair x v h1.symm h2 F (cn G v a) hF (free_cn G h3)
    have hu := Finset.card_union_add_card_inter (nb G x \ F) (nb G v \ cn G v a)
    have hc := hcard v a
    refine ⟨?_, by omega⟩
    by_contra haF
    have : 0 < ((nb G x \ F) ∩ (nb G v \ cn G v a)).card :=
      Finset.card_pos.2 ⟨a, by simp [haF, h3, (hN a).1 haN]⟩
    omega
  have B3 : A.Nonempty → ∀ a b, G.Adj a b → (cn G a b).card ≤ 4 := by
    rintro ⟨w, hw⟩ a b hab
    have := (B2 w hw).2
    have := hmin a (cn G a b) (free_cn G hab)
    have := hcard a b
    omega
  let Fixed : Finset V → Prop := fun e => e ⊆ N ∧ ∀ a ∈ e, a ∉ A
  let T : Finset (Finset V) := univ.filter fun t =>
    Tri G t ∧ x ∉ t ∧ (t ⊆ N → ∀ e ∈ t.powersetCard 2, ¬ Fixed e)
  let vs : Finset V → Finset (Finset V) := fun t => (t.powersetCard 2).filter fun e => ¬ Fixed e
  have hTm : ∀ t, t ∈ T ↔ Tri G t ∧ x ∉ t ∧ (t ⊆ N → ∀ e ∈ t.powersetCard 2, ¬ Fixed e) := by
    simp [T]
  have hvm : ∀ t e, e ∈ vs t ↔ e ∈ t.powersetCard 2 ∧ ¬ Fixed e := fun t e => Finset.mem_filter
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht => ((hTm t).1 ht).1.1
  have hp3 : ∀ t ∈ T, (t.powersetCard 2).card = 3 := fun t ht => by
    rw [Finset.card_powersetCard, h3 t ht]; decide
  have hle3 : ∀ t ∈ T, (vs t).card ≤ 3 := fun t ht =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (hp3 t ht).le
  have nfix : ∀ v w, v ∉ N → ¬ Fixed {v, w} := fun v w hv h => hv (h.1 (by simp))
  have nfix' : ∀ v w, v ∉ N → ¬ Fixed {w, v} := fun v w hv h => hv (h.1 (by simp))
  -- crossing/outside triangles have at least two variables
  have hge2 : ∀ t ∈ T, (vs t).card = 2 ∨ (vs t).card = 3 := by
    intro t ht
    have hle := hle3 t ht
    by_cases htN : t ⊆ N
    · right
      have : vs t = t.powersetCard 2 := Finset.filter_true_of_mem (((hTm t).1 ht).2.2 htN)
      rw [this, hp3 t ht]
    · obtain ⟨v, hv, hvN⟩ := Finset.not_subset.1 htN
      have h2 : 1 < (t.erase v).card := by rw [Finset.card_erase_of_mem hv, h3 t ht]; norm_num
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
      have hp' := Finset.mem_erase.1 hp
      have hq' := Finset.mem_erase.1 hq
      have m1 : ({v, p} : Finset V) ∈ vs t :=
        (hvm _ _).2 ⟨pair_mem_powersetCard hv hp'.2 hp'.1.symm, nfix v p hvN⟩
      have m2 : ({v, q} : Finset V) ∈ vs t :=
        (hvm _ _).2 ⟨pair_mem_powersetCard hv hq'.2 hq'.1.symm, nfix v q hvN⟩
      have hne : ({v, p} : Finset V) ≠ {v, q} := by
        intro h
        have : p ∈ ({v, q} : Finset V) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hp'.1 h
        · exact hpq h
      have : 1 < (vs t).card := Finset.one_lt_card.2 ⟨_, m1, _, m2, hne⟩
      omega
  have hsubf : ∀ R ⊆ T, ∀ a b, R.filter (fun t => ({a, b} : Finset V) ∈ vs t) ⊆
      R.filter (fun t => ({a, b} : Finset V) ∈ t.powersetCard 2) := by
    intro R _ a b t ht
    have := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨this.1, ((hvm _ _).1 this.2).1⟩
  have hthird : ∀ R ⊆ T, ∀ a b, a ≠ b → ∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset V) ∈ R →
      z ∈ (cn G a b).erase x := by
    intro R hR a b hab z h1 h2 h
    have h' := (hTm _).1 (hR h)
    refine Finset.mem_erase.2 ⟨?_, tri_cn hab h1 h2 h'.1⟩
    rintro rfl
    exact h'.2.1 (by simp)
  have hcount : ∀ a b, a ≠ b → (T.filter (fun t => ({a, b} : Finset V) ∈ vs t)).card ≤
      ((cn G a b).erase x).card := by
    intro a b hab
    refine (Finset.card_le_card (hsubf T (Finset.Subset.refl _) a b)).trans ?_
    refine (Finset.card_le_card (filter_subset_image T h3 hab _
      (hthird T (Finset.Subset.refl _) a b hab))).trans Finset.card_image_le
  -- at most three constraints per variable
  have hcodx : ∀ a b, G.Adj a b → a ≠ x → b ≠ x → ¬ Fixed {a, b} → ((cn G a b).erase x).card ≤ 3 := by
    intro a b hab hax hbx hfix
    have hle : ((cn G a b).erase x).card ≤ (cn G a b).card := Finset.card_le_card (Finset.erase_subset _ _)
    by_cases ha : a ∈ N
    · by_cases hb : b ∈ N
      · have hA : A.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          apply hfix
          refine ⟨?_, fun y _ => by rw [h]; exact Finset.notMem_empty y⟩
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h4 := B3 hA a b hab
        have hxm : x ∈ cn G a b := (mem_cn G).2 ⟨((hN a).1 ha).symm, ((hN b).1 hb).symm⟩
        rw [Finset.card_erase_of_mem hxm]; omega
      · have := B1 b a hbx (fun h => hb ((hN b).2 h)) hab.symm
        rw [cnsymm] at this; omega
    · have := B1 a b hax (fun h => ha ((hN a).2 h)) hab
      omega
  have hedge : ∀ t ∈ T, ∀ e ∈ vs t, ∃ a b, a ≠ b ∧ e = {a, b} ∧ a ∈ t ∧ b ∈ t ∧ G.Adj a b ∧ a ≠ x ∧
      b ≠ x ∧ ¬ Fixed {a, b} := by
    intro t ht e he
    obtain ⟨he, hf⟩ := (hvm _ _).1 he
    obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    have ha := hs (show a ∈ ({a, b} : Finset V) by simp)
    have hb := hs (show b ∈ ({a, b} : Finset V) by simp)
    have ht' := (hTm t).1 ht
    exact ⟨a, b, hab, rfl, ha, hb, ht'.1.2 a ha b hb hab, fun h => ht'.2.1 (h ▸ ha),
      fun h => ht'.2.1 (h ▸ hb), hf⟩
  have hdeg : ∀ e, (T.filter (e ∈ vs ·)).card ≤ 3 := by
    intro e
    rcases Finset.eq_empty_or_nonempty (T.filter (e ∈ vs ·)) with h | ⟨t, ht0⟩
    · rw [h]; simp
    · obtain ⟨ht, he⟩ := Finset.mem_filter.1 ht0
      obtain ⟨a, b, hab, rfl, _, _, hadj, hax, hbx, hf⟩ := hedge t ht e he
      exact (hcount a b hab).trans (hcodx a b hadj hax hbx hf)
  have hdeg2 : ∀ t ∈ T, (vs t).card = 2 → ∀ e ∈ vs t, (T.filter (e ∈ vs ·)).card ≤ 2 := by
    intro t ht h2 e he
    obtain ⟨a, b, hab, rfl, ha, hb, hadj, hax, hbx, hf⟩ := hedge t ht e he
    -- some edge of t is fixed
    obtain ⟨f, hft, hfix⟩ : ∃ f ∈ t.powersetCard 2, Fixed f := by
      by_contra h
      push Not at h
      have : vs t = t.powersetCard 2 := Finset.filter_true_of_mem h
      rw [this, hp3 t ht] at h2; omega
    have htN : ¬ t ⊆ N := fun h => ((hTm t).1 ht).2.2 h f hft hfix
    obtain ⟨v, hv, hvN⟩ := Finset.not_subset.1 htN
    have hf' := Finset.mem_powersetCard.1 hft
    have hvf : v ∉ f := fun h => hvN (hfix.1 h)
    have hfe : f = t.erase v := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2
        ⟨fun h => hvf (h ▸ hy), hf'.1 hy⟩) ?_
      rw [Finset.card_erase_of_mem hv, h3 t ht, hf'.2]
    have hother : ∀ w ∈ t, w ≠ v → w ∈ N ∧ w ∉ A := fun w hw hwv => by
      have : w ∈ f := by rw [hfe]; exact Finset.mem_erase.2 ⟨hwv, hw⟩
      exact ⟨hfix.1 this, hfix.2 w this⟩
    have hvx : v ≠ x := fun h => ((hTm t).1 ht).2.1 (h ▸ hv)
    have hsmall : ∀ w ∈ t, w ≠ v → G.Adj v w → (cn G v w).card ≤ 2 := by
      intro w hw hwv had
      obtain ⟨h5, h6⟩ := hother w hw hwv
      by_contra hcon
      exact h6 (Finset.mem_filter.2 ⟨h5, v, hvx, fun h => hvN ((hN v).2 h), had, by omega⟩)
    have hle : ((cn G a b).erase x).card ≤ (cn G a b).card := Finset.card_le_card (Finset.erase_subset _ _)
    refine (hcount a b hab).trans (hle.trans ?_)
    by_cases hav : a = v
    · subst hav; exact hsmall b hb hab.symm hadj
    · by_cases hbv : b = v
      · subst hbv; rw [cnsymm]; exact hsmall a ha hab hadj.symm
      · exfalso
        apply hf
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (hother _ ha hav).1
          · exact (hother _ hb hbv).1
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (hother _ ha hav).2
          · exact (hother _ hb hbv).2
  rcases weak_coloring_or_regular vs T hge2 hdeg hdeg2 with
    ⟨c, hc⟩ | ⟨T', hT', hne, hbad, hminT, hv3, hreg⟩
  · -- the red subgraph
    let Red : V → V → Prop := fun a b => G.Adj a b ∧
      (a = x → b ∉ F) ∧ (b = x → a ∉ F) ∧
      (a ≠ x → b ≠ x → ¬ Fixed {a, b} ∧ (cn G a b = ∅ ∨ c {a, b} = true))
    have rsymm : ∀ a b, Red a b → Red b a := by
      rintro a b ⟨h1, h2, h3, h4⟩
      refine ⟨h1.symm, h3, h2, fun h5 h6 => ?_⟩
      rw [Finset.pair_comm b a, cnsymm b a]; exact h4 h6 h5
    have noxtri : ∀ p q, Red x p → Red x q → Red p q → False := by
      rintro p q ⟨a1, b1, _, _⟩ ⟨a2, b2, _, _⟩ ⟨_, _, _, b3⟩
      have hp : p ∉ F := b1 rfl
      have hq : q ∉ F := b2 rfl
      apply (b3 a1.ne' a2.ne').1
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hN _).2 a1
        · exact (hN _).2 a2
      · intro y hy hyA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hp (B2 _ hyA).1
        · exact hq (B2 _ hyA).1
    refine hasFree_of_red G hTF Red rsymm (fun a b h => h.1) ?_ ?_
    · intro p q r h1 h2 h3'
      by_cases hp : p = x
      · subst hp; exact noxtri q r h1 h3' h2
      by_cases hq : q = x
      · subst hq; exact noxtri p r (rsymm _ _ h1) h2 h3'
      by_cases hr : r = x
      · subst hr; exact noxtri p q (rsymm _ _ h3') (rsymm _ _ h2) h1
      obtain ⟨n1, e1⟩ := h1.2.2.2 hp hq
      obtain ⟨n2, e2⟩ := h2.2.2.2 hq hr
      obtain ⟨n3, e3⟩ := h3'.2.2.2 hp hr
      have hall : ∀ e ∈ ({p, q, r} : Finset V).powersetCard 2, e = {p, q} ∨ e = {q, r} ∨ e = {p, r} := by
        intro e he
        obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
        have ha := hs (show a ∈ ({a, b} : Finset V) by simp)
        have hb := hs (show b ∈ ({a, b} : Finset V) by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hab
          | simp [Finset.pair_comm]
      have hnf : ∀ e ∈ ({p, q, r} : Finset V).powersetCard 2, ¬ Fixed e := by
        intro e he
        rcases hall e he with rfl | rfl | rfl <;> assumption
      have ht : ({p, q, r} : Finset V) ∈ T := by
        refine (hTm _).2 ⟨tri_mk h1.1 h3'.1 h2.1, ?_, fun _ => hnf⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hp, Ne.symm hq, Ne.symm hr⟩
      have f1 : c {p, q} = true := e1.resolve_left fun h => by
        have : r ∈ cn G p q := (mem_cn G).2 ⟨h3'.1, h2.1⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      have f2 : c {q, r} = true := e2.resolve_left fun h => by
        have : p ∈ cn G q r := (mem_cn G).2 ⟨h1.1.symm, h3'.1.symm⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      have f3 : c {p, r} = true := e3.resolve_left fun h => by
        have : q ∈ cn G p r := (mem_cn G).2 ⟨h1.1, h2.1.symm⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      have hv : vs {p, q, r} = ({p, q, r} : Finset V).powersetCard 2 := Finset.filter_true_of_mem hnf
      obtain ⟨e, he, hf⟩ := (hc _ ht).2 (by rw [hv, hp3 _ ht])
      rw [hv] at he
      rcases hall e he with rfl | rfl | rfl
      · rw [f1] at hf; exact Bool.noConfusion hf
      · rw [f2] at hf; exact Bool.noConfusion hf
      · rw [f3] at hf; exact Bool.noConfusion hf
    · intro K hK
      by_cases hxK : x ∈ K
      · obtain ⟨w, hw, hwF⟩ := Finset.not_subset.1 (hF K hK)
        have hwx : w ≠ x := fun h => hwF (by simp [h])
        refine ⟨x, hxK, w, hw, hK.2.1 x hxK w hw hwx.symm, fun _ h => hwF (Finset.mem_insert_of_mem h),
          fun h => absurd h hwx, fun h => absurd rfl h⟩
      · obtain ⟨v, hv, hnv⟩ := hK.2.2 x hxK
        have hvx : v ≠ x := fun h => hxK (h ▸ hv)
        have hvN : v ∉ N := fun h => hnv ((hN v).1 h)
        have h1 : 0 < (K.erase v).card := by rw [Finset.card_erase_of_mem hv]; have := hK.1; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.1 h1
        have hp' := Finset.mem_erase.1 hp
        have hpx : p ≠ x := fun h => hxK (h ▸ hp'.2)
        have hvp := hK.2.1 v hv p hp'.2 hp'.1.symm
        by_cases h : cn G v p = ∅
        · exact ⟨v, hv, p, hp'.2, hvp, fun h => absurd h hvx, fun h => absurd h hpx,
            fun _ _ => ⟨nfix v p hvN, Or.inl h⟩⟩
        · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 h
          have hz' := (mem_cn G).1 hz
          have : ∃ r ∈ K, r ≠ v ∧ r ≠ p := by
            by_contra hcon
            push Not at hcon
            have hKab : ∀ y ∈ K, y = v ∨ y = p := fun y hy => by
              by_cases h1 : y = v
              · exact Or.inl h1
              · exact Or.inr (hcon y hy h1)
            obtain ⟨w, hw, hn⟩ := hK.2.2 z (fun h => by
              rcases hKab z h with rfl | rfl
              · exact G.irrefl hz'.1
              · exact G.irrefl hz'.2)
            rcases hKab w hw with rfl | rfl
            · exact hn hz'.1.symm
            · exact hn hz'.2.symm
          obtain ⟨r, hr, hrv, hrp⟩ := this
          have hKs : ({v, p, r} : Finset V) ⊆ K := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hv
            · exact hp'.2
            · exact hr
          have ht : ({v, p, r} : Finset V) ∈ T := by
            refine (hTm _).2 ⟨tri_mk hvp (hK.2.1 v hv r hr hrv.symm) (hK.2.1 p hp'.2 r hr hrp.symm),
              fun h => hxK (hKs h), fun h => absurd (h (by simp)) hvN⟩
          obtain ⟨e, he, hf⟩ := (hc _ ht).1
          obtain ⟨a, b, hab, rfl, ha, hb, hadj, hax, hbx, hfx⟩ := hedge _ ht e he
          exact ⟨a, hKs ha, b, hKs hb, hadj, fun h => absurd h hax, fun h => absurd h hbx,
            fun _ _ => ⟨hfx, Or.inr hf⟩⟩
  · exfalso
    have h3' : ∀ t ∈ T', t.card = 3 := fun t ht => h3 t (hT' ht)
    have hvs : ∀ t ∈ T', vs t = t.powersetCard 2 := fun t ht =>
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hv3 t ht, hp3 t (hT' ht)])
    have hnf : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ Fixed {a, b} := fun t ht a ha b hb hab => by
      have : ({a, b} : Finset V) ∈ vs t := by rw [hvs t ht]; exact pair_mem_powersetCard ha hb hab
      exact ((hvm _ _).1 this).2
    have hclq : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b := fun t ht =>
      ((hTm t).1 (hT' ht)).1.2
    have hxt : ∀ t ∈ T', x ∉ t := fun t ht => ((hTm t).1 (hT' ht)).2.1
    -- the three triangles of T' at an edge
    have hr3 : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
        (T'.filter (fun s => ({a, b} : Finset V) ∈ s.powersetCard 2)).card = 3 := by
      intro t ht a ha b hb hab
      have h1 := hreg t ht {a, b} (by rw [hvs t ht]; exact pair_mem_powersetCard ha hb hab)
      rw [← h1]
      congr 1
      refine Finset.filter_congr fun s hs => ?_
      rw [hvs s hs]
    have hfullM : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ∀ M : Finset V,
        (∀ z, z ≠ a → z ≠ b → ({a, b, z} : Finset V) ∈ T' → z ∈ M) → M.card ≤ 3 →
        M.card = 3 ∧ ∀ z ∈ M, ({a, b, z} : Finset V) ∈ T' := by
      intro t ht a ha b hb hab M hM hc
      have h1 := hr3 t ht a ha b hb hab
      have := filter_full T' h3' hab M hM (by omega)
      exact ⟨by omega, this.2⟩
    have hK5 := no_K5 vs T' h3' hvs hbad hminT hreg
    -- no edge of T' inside N
    have hout : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a ∈ N → b ∈ N → False := by
      intro t ht a ha b hb hab haN hbN
      have hadj := hclq t ht a ha b hb hab
      have hA : A.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hnf t ht a ha b hb hab
        refine ⟨?_, fun y _ => by rw [h]; exact Finset.notMem_empty y⟩
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hB3 := B3 hA
      have hxm : x ∈ cn G a b := (mem_cn G).2 ⟨((hN a).1 haN).symm, ((hN b).1 hbN).symm⟩
      set C := (cn G a b).erase x with hC
      have hCc : C.card = (cn G a b).card - 1 := Finset.card_erase_of_mem hxm
      obtain ⟨hC3, hCT⟩ := hfullM t ht a ha b hb hab C (hthird T' hT' a b hab)
        (by have := hB3 a b hadj; omega)
      have hcn4 : (cn G a b).card = 4 := by
        have := Finset.card_pos.2 ⟨x, hxm⟩; omega
      have hCm : ∀ z, z ∈ C ↔ z ≠ x ∧ G.Adj a z ∧ G.Adj b z := by
        intro z; rw [hC, Finset.mem_erase, mem_cn]
      -- neighbours in T' of an endpoint are adjacent to the other endpoint
      have hnear : ∀ a b, G.Adj a b → (cn G a b).card = 4 → ∀ s ∈ T', b ∈ s → ∀ z ∈ s, z ≠ b → z ≠ a →
          G.Adj a z := by
        intro a b hadj hcn4 s hs hbs z hzs hzb hza
        by_contra hn
        have hzb' := hclq s hs z hzs b hbs hzb
        have h3z : 3 ≤ (cn G z b).card := by
          have h1 := hr3 s hs z hzs b hbs hzb
          have h2 := Finset.card_le_card (filter_subset_image T' h3' hzb _ (hthird T' hT' z b hzb))
          have h4 : ((cn G z b).erase x).card ≤ (cn G z b).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          have h5 : (((cn G z b).erase x).image (fun y => ({z, b, y} : Finset V))).card ≤
            ((cn G z b).erase x).card := Finset.card_image_le
          omega
        have hp := hT.pair a z hza.symm hn (cn G a b) (cn G z b) (free_cn G hadj) (free_cn G hzb')
        have hu := Finset.card_union_add_card_inter (nb G a \ cn G a b) (nb G z \ cn G z b)
        have h1 := hcard a b
        have h2 := hcard z b
        have : 0 < ((nb G a \ cn G a b) ∩ (nb G z \ cn G z b)).card :=
          Finset.card_pos.2 ⟨b, by simp [hadj, hzb']⟩
        omega
      have habC : ∀ z ∈ C, z ≠ a ∧ z ≠ b := fun z hz =>
        ⟨((hCm z).1 hz).2.1.ne', ((hCm z).1 hz).2.2.ne'⟩
      -- all triangles b c d and a c d
      have hside : ∀ a b, G.Adj a b → (cn G a b).card = 4 → x ∈ cn G a b →
          (∀ z ∈ (cn G a b).erase x, ({a, b, z} : Finset V) ∈ T') →
          ∀ c ∈ (cn G a b).erase x, ∀ d ∈ (cn G a b).erase x, c ≠ d → ({b, c, d} : Finset V) ∈ T' := by
        intro a b hadj hcn4 hxm hCT c hc d hd hcd
        have hc' := hCT c hc
        have hcm := (mem_cn G).1 (Finset.mem_erase.1 hc).2
        have hdm := (mem_cn G).1 (Finset.mem_erase.1 hd).2
        have hM : (insert a (((cn G a b).erase x).erase c)).card ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hxm, hcn4]
        refine (hfullM _ hc' b (by simp) c (by simp) hcm.2.ne _ ?_ hM).2 d
          (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcd.symm, hd⟩))
        intro z hzb hzc hz
        by_cases hza : z = a
        · subst hza; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzc, Finset.mem_erase.2 ⟨?_, ?_⟩⟩)
          · rintro rfl; exact hxt _ hz (by simp)
          · exact (mem_cn G).2 ⟨hnear a b hadj hcn4 _ hz (by simp) z (by simp) hzb hza,
              hclq _ hz b (by simp) z (by simp) hzb.symm⟩
      have hbcd := hside a b hadj hcn4 hxm hCT
      have hacd := hside b a hadj.symm (by rw [cnsymm]; exact hcn4) (by rw [cnsymm]; exact hxm)
        (fun z hz => by
          rw [cnsymm b a] at hz
          have := hCT z hz
          rwa [Finset.insert_comm] at this)
      rw [cnsymm b a] at hacd
      have hcde : ∀ c ∈ C, ∀ d ∈ C, ∀ e ∈ C, c ≠ d → c ≠ e → d ≠ e → ({c, d, e} : Finset V) ∈ T' := by
        intro c hc d hd e he hcd hce hde
        have t1 := hbcd c hc d hd hcd
        have t2 := hbcd c hc e he hce
        have t3 := hbcd d hd e he hde
        have a1 := hclq _ t1 c (by simp) d (by simp) hcd
        have a2 := hclq _ t2 c (by simp) e (by simp) hce
        have a3 := hclq _ t3 d (by simp) e (by simp) hde
        have n1 := hnf _ t1 c (by simp) d (by simp) hcd
        have n2 := hnf _ t2 c (by simp) e (by simp) hce
        have n3 := hnf _ t3 d (by simp) e (by simp) hde
        have hnfx : ∀ f ∈ ({c, d, e} : Finset V).powersetCard 2, ¬ Fixed f := by
          intro f hf
          obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 hf
          obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
          have hp := hs (show p ∈ ({p, q} : Finset V) by simp)
          have hq := hs (show q ∈ ({p, q} : Finset V) by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hpq
            | assumption
            | (rw [Finset.pair_comm]; assumption)
        have hmT : ({c, d, e} : Finset V) ∈ T := by
          refine (hTm _).2 ⟨tri_mk a1 a2 a3, ?_, fun _ => hnfx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨((hCm c).1 hc).1.symm, ((hCm d).1 hd).1.symm, ((hCm e).1 he).1.symm⟩
        -- closure: a member of T through a variable of T' is in T'
        have hev : ({c, d} : Finset V) ∈ vs {b, c, d} := by
          rw [hvs _ t1]; exact pair_mem_powersetCard (by simp) (by simp) hcd
        have heq := Finset.eq_of_subset_of_card_le
          (Finset.filter_subset_filter (fun s => ({c, d} : Finset V) ∈ vs s) hT')
          (by rw [hreg _ t1 _ hev]; exact hdeg _)
        have : ({c, d, e} : Finset V) ∈ T.filter (fun s => ({c, d} : Finset V) ∈ vs s) :=
          Finset.mem_filter.2 ⟨hmT, (hvm _ _).2 ⟨pair_mem_powersetCard (by simp) (by simp) hcd, n1⟩⟩
        rw [← heq] at this
        exact (Finset.mem_filter.1 this).1
      have hbC : b ∉ C := fun h => (habC b h).2 rfl
      have haC : a ∉ insert b C := by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hab h
        · exact (habC a h).1 rfl
      apply hK5 (insert a (insert b C))
      · rw [Finset.card_insert_of_notMem haC, Finset.card_insert_of_notMem hbC, hC3]
      · intro s hs hs3
        by_cases has : a ∈ s
        · by_cases hbs : b ∈ s
          · obtain ⟨z, hz, hza, hzb, rfl⟩ := triple_eq hs3 has hbs hab
            have := hs hz
            simp only [Finset.mem_insert, hza, hzb, false_or] at this
            exact hCT z this
          · have : 1 < (s.erase a).card := by rw [Finset.card_erase_of_mem has, hs3]; norm_num
            obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 this
            have hp' := Finset.mem_erase.1 hp
            have hq' := Finset.mem_erase.1 hq
            obtain ⟨z, hz, h1, h2, he⟩ := triple_eq hs3 has hp'.2 hp'.1.symm
            have hqz : q = z := by
              have := hq'.2; rw [he] at this
              simp only [Finset.mem_insert, Finset.mem_singleton, hq'.1, false_or] at this
              exact this.resolve_left hpq.symm
            subst hqz
            have hpC := hs hp'.2
            have hqC := hs hq'.2
            simp only [Finset.mem_insert, hp'.1, hq'.1, false_or] at hpC hqC
            rw [he]
            exact hacd p (hpC.resolve_left fun h => hbs (h ▸ hp'.2)) q
              (hqC.resolve_left fun h => hbs (h ▸ hq'.2)) hpq
        · by_cases hbs : b ∈ s
          · have : 1 < (s.erase b).card := by rw [Finset.card_erase_of_mem hbs, hs3]; norm_num
            obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 this
            have hp' := Finset.mem_erase.1 hp
            have hq' := Finset.mem_erase.1 hq
            obtain ⟨z, hz, h1, h2, he⟩ := triple_eq hs3 hbs hp'.2 hp'.1.symm
            have hqz : q = z := by
              have := hq'.2; rw [he] at this
              simp only [Finset.mem_insert, Finset.mem_singleton, hq'.1, false_or] at this
              exact this.resolve_left hpq.symm
            subst hqz
            have hpC := hs hp'.2
            have hqC := hs hq'.2
            simp only [Finset.mem_insert] at hpC hqC
            rw [he]
            exact hbcd p ((hpC.resolve_left fun h => has (h ▸ hp'.2)).resolve_left hp'.1) q
              ((hqC.resolve_left fun h => has (h ▸ hq'.2)).resolve_left hq'.1) hpq
          · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 hs3
            have hm : ∀ y ∈ ({p, q, r} : Finset V), y ∈ C := fun y hy => by
              have := hs hy
              simp only [Finset.mem_insert] at this
              exact (this.resolve_left fun h => has (h ▸ hy)).resolve_left fun h => hbs (h ▸ hy)
            exact hcde p (hm p (by simp)) q (hm q (by simp)) r (hm r (by simp)) hpq hpr hqr
    refine no_regular hT T' hne h3' hclq ?_ hK5
    intro t ht u hu w hw huw
    have hadj := hclq t ht u hu w hw huw
    have hc3 : (cn G u w).card ≤ 3 := by
      by_cases huN : u ∈ N
      · have hwN : w ∉ N := fun h => hout t ht u hu w hw huw huN h
        rw [cnsymm]
        exact B1 w u (fun h => hxt t ht (h ▸ hw)) (fun h => hwN ((hN w).2 h)) hadj.symm
      · exact B1 u w (fun h => hxt t ht (h ▸ hu)) (fun h => huN ((hN u).2 h)) hadj
    exact hfullM t ht u hu w hw huw (cn G u w)
      (fun z h1 h2 h => (Finset.mem_erase.1 (hthird T' hT' u w huw z h1 h2 h)).2) hc3

/-- A tight graph is not a counterexample. -/
theorem tight_hasFree {k : ℕ} (hTF : TF (Fintype.card V) k) (hT : Tight G) : HasFree G k := by
  by_cases h : ∃ m, ∃ v F, Free G (insert v F) ∧ (nb G v \ F).card = m
  · obtain ⟨x, F, hF, hm⟩ := Nat.find_spec h
    have hmin : ∀ v F', Free G (insert v F') → (nb G x \ F).card ≤ (nb G v \ F').card :=
      fun v F' h' => hm.le.trans (Nat.find_min' h ⟨v, F', h', rfl⟩)
    by_cases h5 : (nb G x \ F).card ≤ 5
    · exact case_low hTF hT x F hF h5 hmin
    · refine case_all hTF (fun a b hab => ?_) (Or.inl hT)
      have h1 := hmin a (cn G a b) (free_cn G hab)
      have h2 := card_sdiff_cn (G := G) (u := a) (w := b)
      have h3 := hT.deg a
      omega
  · refine case_all hTF (fun a b hab => ?_) (Or.inl hT)
    exact absurd ⟨_, a, cn G a b, free_cn G hab, rfl⟩ h

end Erdos151
