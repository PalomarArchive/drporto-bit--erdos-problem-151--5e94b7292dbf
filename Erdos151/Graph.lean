module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Erdos151.Cubic

/-! # Free sets, vertex deletion, and the elimination of 3-regular triangle families -/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Inclusion-maximal clique with at least two vertices. -/
def MC (K : Finset V) : Prop :=
  2 ≤ K.card ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) ∧ ∀ v, v ∉ K → ∃ c ∈ K, ¬ G.Adj v c

/-- A set containing no maximal clique; the complements are the clique transversals. -/
def Free (U : Finset V) : Prop := ∀ K, MC G K → ¬ K ⊆ U

def HasFree (k : ℕ) : Prop := ∃ U, Free G U ∧ k ≤ U.card

/-- Maximal cliques of the subgraph induced on `W`. -/
def MCW (W K : Finset V) : Prop :=
  K ⊆ W ∧ 2 ≤ K.card ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) ∧ ∀ v ∈ W, v ∉ K → ∃ c ∈ K, ¬ G.Adj v c

def HasFreeW (W : Finset V) (k : ℕ) : Prop := ∃ U ⊆ W, (∀ K, MCW G W K → ¬ K ⊆ U) ∧ k ≤ U.card

/-- Every triangle-free graph on `n` vertices has an independent set of size `k`; i.e. `R(3,k) ≤ n`. -/
def TF (n k : ℕ) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
  (∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False) →
  ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ k ≤ I.card

noncomputable def nb (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] theorem mem_nb {v w : V} : w ∈ nb G v ↔ G.Adj v w := by simp [nb]

/-- Deleting an independent set together with suitable parts of the neighbourhoods. -/
theorem deletion (S : Finset V) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (F : V → Finset V)
    (hF : ∀ s ∈ S, Free G (insert s (F s))) (k : ℕ)
    (hk : HasFreeW G (univ \ (S ∪ S.biUnion fun s => nb G s \ F s)) k) :
    HasFree G (S.card + k) := by
  obtain ⟨U, hUW, hU, hUk⟩ := hk
  have hd : Disjoint S U := by
    rw [Finset.disjoint_left]; intro a ha ha'
    have := hUW ha'
    simp [ha] at this
  refine ⟨S ∪ U, fun K hK hKs => ?_, by rw [Finset.card_union_of_disjoint hd]; omega⟩
  by_cases h : ∃ s ∈ S, s ∈ K
  · obtain ⟨s, hs, hsK⟩ := h
    apply hF s hs K hK
    intro y hy
    by_cases hys : y = s
    · simp [hys]
    · have hadj : G.Adj s y := hK.2.1 s hsK y hy (Ne.symm hys)
      rcases Finset.mem_union.1 (hKs hy) with h1 | h1
      · exact absurd hadj (hS s hs y h1)
      · have h2 := hUW h1
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_biUnion, mem_nb, not_or, not_exists, not_and, not_not] at h2
        exact Finset.mem_insert_of_mem (h2.2 s hs hadj)
  · push Not at h
    have hKU : K ⊆ U := fun y hy => (Finset.mem_union.1 (hKs hy)).resolve_left fun h1 => h y h1 hy
    exact hU K ⟨hKU.trans hUW, hK.1, hK.2.1, fun v _ hv => hK.2.2 v hv⟩ hKU

theorem free_of_common (U : Finset V) (z : V) (hz : ∀ a ∈ U, G.Adj z a) : Free G U := by
  intro K hK hKU
  obtain ⟨c, hc, hn⟩ := hK.2.2 z fun h => G.irrefl (hz z (hKU h))
  exact hn (hz c (hKU hc))

theorem free_nb (v : V) : Free G (nb G v) := free_of_common G _ v fun a ha => (mem_nb G).1 ha

/-- Common neighbours. -/
noncomputable def cn (u w : V) : Finset V := nb G u ∩ nb G w

@[simp] theorem mem_cn {u w z : V} : z ∈ cn G u w ↔ G.Adj u z ∧ G.Adj w z := by simp [cn]

theorem free_cn {u w : V} (h : G.Adj u w) : Free G (insert u (cn G u w)) := by
  refine free_of_common G _ w fun a ha => ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact h.symm
  · exact ((mem_cn G).1 ha).2

/-- A triangle-free spanning subgraph touching every maximal clique gives a large free set. -/
theorem hasFree_of_red {k : ℕ} (hTF : TF (Fintype.card V) k) (R : V → V → Prop)
    (hsymm : ∀ a b, R a b → R b a) (hR : ∀ a b, R a b → G.Adj a b)
    (htri : ∀ a b c, R a b → R b c → R a c → False)
    (hK : ∀ K, MC G K → ∃ a ∈ K, ∃ b ∈ K, R a b) : HasFree G k := by
  let H : SimpleGraph V :=
    { Adj := R, symm := ⟨fun a b h => hsymm a b h⟩, loopless := ⟨fun a h => G.irrefl (hR a a h)⟩ }
  obtain ⟨I, hI, hIk⟩ := hTF V H rfl htri
  refine ⟨I, fun K hKm hKI => ?_, hIk⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hK K hKm
  exact hI a (hKI ha) b (hKI hb) hab

/-- The numerical facts about a putative counterexample on at least 40 vertices that the proof uses. -/
structure Tight : Prop where
  deg : ∀ v, (nb G v).card ≤ 9
  pair : ∀ u v, u ≠ v → ¬ G.Adj u v → ∀ Fu Fv, Free G (insert u Fu) → Free G (insert v Fv) →
    11 ≤ ((nb G u \ Fu) ∪ (nb G v \ Fv)).card

variable {G}

theorem card_sdiff_cn {u w : V} : (nb G u \ cn G u w).card + (cn G u w).card = (nb G u).card := by
  have : cn G u w ⊆ nb G u := Finset.inter_subset_left
  rw [Finset.card_sdiff_of_subset this]
  have := Finset.card_le_card this
  omega

/-- No nonempty family of triangles is "closed and 3-regular" without containing a full `K₅`. -/
theorem no_regular (hT : Tight G) (T' : Finset (Finset V)) (hne : T'.Nonempty)
    (h3c : ∀ t ∈ T', t.card = 3)
    (hcl : ∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b)
    (hreg : ∀ t ∈ T', ∀ u ∈ t, ∀ w ∈ t, u ≠ w → (cn G u w).card = 3 ∧ ∀ z ∈ cn G u w, {u, w, z} ∈ T')
    (hK5 : ∀ S : Finset V, S.card = 5 → (∀ t ⊆ S, t.card = 3 → t ∈ T') → False) : False := by
  let Hot : V → V → Prop := fun u w => ∃ t ∈ T', u ∈ t ∧ w ∈ t ∧ u ≠ w
  have hsymm : ∀ u w, Hot u w → Hot w u := fun u w ⟨t, h1, h2, h3, h4⟩ => ⟨t, h1, h3, h2, h4.symm⟩
  have hadj : ∀ u w, Hot u w → G.Adj u w := fun u w ⟨t, h1, h2, h3, h4⟩ => hcl t h1 u h2 w h3 h4
  have h3 : ∀ u w, Hot u w → (cn G u w).card = 3 := fun u w ⟨t, h1, h2, h3, h4⟩ =>
    (hreg t h1 u h2 w h3 h4).1
  have hin : ∀ u w z, Hot u w → G.Adj u z → G.Adj w z → ({u, w, z} : Finset V) ∈ T' :=
    fun u w z ⟨t, h1, h2, h3, h4⟩ a b => (hreg t h1 u h2 w h3 h4).2 z ((mem_cn G).2 ⟨a, b⟩)
  have hprop : ∀ u w z, Hot u w → G.Adj u z → G.Adj w z → Hot u z := fun u w z h a b =>
    ⟨_, hin u w z h a b, by simp, by simp, a.ne⟩
  -- a hot edge whose common neighbours form a clique
  have hfin : ∀ w q, Hot w q → (∀ a ∈ cn G w q, ∀ b ∈ cn G w q, a ≠ b → G.Adj a b) → False := by
    intro w q hwq hc
    have hw : w ∉ insert q (cn G w q) := by simp [(hadj w q hwq).ne]
    have hq : q ∉ cn G w q := by simp
    apply hK5 (insert w (insert q (cn G w q)))
    · rw [Finset.card_insert_of_notMem hw, Finset.card_insert_of_notMem hq, h3 w q hwq]
    · have hA : ∀ a ∈ insert w (insert q (cn G w q)), ∀ b ∈ insert w (insert q (cn G w q)),
          a ≠ b → G.Adj a b := by
        intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
        · exact absurd rfl hab
        · exact hadj _ _ hwq
        · exact ((mem_cn G).1 hb).1
        · exact (hadj _ _ hwq).symm
        · exact absurd rfl hab
        · exact ((mem_cn G).1 hb).2
        · exact ((mem_cn G).1 ha).1.symm
        · exact ((mem_cn G).1 ha).2.symm
        · exact hc a ha b hb hab
      have hwa : ∀ a ∈ insert w (insert q (cn G w q)), w ≠ a → Hot w a := by
        intro a ha hne
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact absurd rfl hne
        · exact hwq
        · exact hprop w q a hwq ((mem_cn G).1 ha).1 ((mem_cn G).1 ha).2
      have hH : ∀ a ∈ insert w (insert q (cn G w q)), ∀ b ∈ insert w (insert q (cn G w q)),
          a ≠ b → Hot a b := by
        intro a ha b hb hab
        by_cases h1 : w = a
        · subst h1; exact hwa b hb hab
        by_cases h2 : w = b
        · subst h2; exact hsymm _ _ (hwa a ha h1)
        exact hprop a w b (hsymm _ _ (hwa a ha h1)) (hA a ha b hb hab)
          (hA w (Finset.mem_insert_self _ _) b hb h2)
      intro t ht ht3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
      have ma := ht (show a ∈ ({a, b, c} : Finset V) by simp)
      have mb := ht (show b ∈ ({a, b, c} : Finset V) by simp)
      have mc := ht (show c ∈ ({a, b, c} : Finset V) by simp)
      exact hin a b c (hH a ma b mb hab) (hA a ma c mc hac) (hA b mb c mc hbc)
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨w0, q0, z0, hwq0, _, _, e0⟩ := Finset.card_eq_three.1 (h3c t0 ht0)
  have hot0 : Hot w0 q0 := ⟨t0, ht0, by simp [e0], by simp [e0], hwq0⟩
  by_cases hB : ∀ w q, Hot w q → ∃ F, Free G (insert w F) ∧ (nb G w \ F).card ≤ 5
  · -- all hot vertices are pairwise adjacent
    refine hfin w0 q0 hot0 fun a ha b hb hab => ?_
    by_contra hn
    have ha' := (mem_cn G).1 ha
    have hb' := (mem_cn G).1 hb
    obtain ⟨Fa, h1, h2⟩ := hB a w0 (hsymm _ _ (hprop w0 q0 a hot0 ha'.1 ha'.2))
    obtain ⟨Fb, h3, h4⟩ := hB b w0 (hsymm _ _ (hprop w0 q0 b hot0 hb'.1 hb'.2))
    have := hT.pair a b hab hn Fa Fb h1 h3
    have := Finset.card_union_le (nb G a \ Fa) (nb G b \ Fb)
    omega
  · push Not at hB
    obtain ⟨w, q, hwq, hF⟩ := hB
    let Q := univ.filter (Hot w)
    have hQ : ∀ a, a ∈ Q ↔ Hot w a := by simp [Q]
    have hQcn : ∀ a, Hot w a → Q.filter (G.Adj a) = cn G w a := by
      intro a ha
      ext z
      simp only [Finset.mem_filter, hQ, mem_cn]
      exact ⟨fun h => ⟨hadj _ _ h.1, h.2⟩, fun h => ⟨hprop w a z ha h.1 h.2, h.2⟩⟩
    have hsub : Q ⊆ nb G w := fun a ha => (mem_nb G).2 (hadj _ _ ((hQ a).1 ha))
    obtain ⟨p, hp, hp'⟩ := cubic_has_K4 Q G.Adj (fun a b h => h.symm) (fun a => G.irrefl)
      ⟨q, (hQ q).2 hwq⟩
      (fun a ha => by rw [hQcn a ((hQ a).1 ha)]; exact h3 w a ((hQ a).1 ha))
      (by
        intro r hr y hy hyr hn
        by_contra hcon
        push Not at hcon
        have hr' := (hQ r).1 hr
        have hy' := (hQ y).1 hy
        have hfree : Free G (insert w (insert y (cn G w r))) := by
          intro K hK hKs
          by_cases hyK : y ∈ K
          · obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [h3 w y hy']; norm_num : 0 < (cn G w y).card)
            have hz' := (mem_cn G).1 hz
            have hKwy : ∀ a ∈ K, a = w ∨ a = y := by
              intro a ha
              by_contra h
              push Not at h
              have h1 := hKs ha
              simp only [Finset.mem_insert, h.1, h.2, false_or] at h1
              have h2 := (mem_cn G).1 h1
              exact hcon a ((hQ a).2 (hprop w r a hr' h2.1 h2.2)) h2.2 (hK.2.1 a ha y hyK h.2)
            obtain ⟨c, hc, hnc⟩ := hK.2.2 z (by
              intro h
              rcases hKwy z h with rfl | rfl
              · exact G.irrefl hz'.1
              · exact G.irrefl hz'.2)
            rcases hKwy c hc with rfl | rfl
            · exact hnc hz'.1.symm
            · exact hnc hz'.2.symm
          · refine free_cn G (hadj w r hr') K hK fun a ha => ?_
            have := hKs ha
            simp only [Finset.mem_insert] at this ⊢
            rcases this with h | h | h
            · exact Or.inl h
            · exact absurd (h ▸ ha) hyK
            · exact Or.inr h
        have hsize := hF _ hfree
        have hyn : y ∉ cn G w r := by simp [hn]
        have hs : insert y (cn G w r) ⊆ nb G w := by
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact hsub hy
          · exact (mem_nb G).2 ((mem_cn G).1 ha).1
        rw [Finset.card_sdiff_of_subset hs, Finset.card_insert_of_notMem hyn, h3 w r hr'] at hsize
        have := hT.deg w
        omega)
      (by
        intro u hu z hz huz hn a ha b hb hua hza hub hzb hab
        by_contra hnab
        have hu' := (hQ u).1 hu
        have hz' := (hQ z).1 hz
        have ha' := (hQ a).1 ha
        have hb' := (hQ b).1 hb
        have hot1 : Hot u a := hprop u w a (hsymm _ _ hu') hua (hadj _ _ ha')
        have hot2 : Hot z b := hprop z w b (hsymm _ _ hz') hzb (hadj _ _ hb')
        have hp := hT.pair u z huz hn (cn G u a) (cn G z b) (free_cn G hua) (free_cn G hzb)
        have c1 := card_sdiff_cn (G := G) (u := u) (w := a)
        have c2 := card_sdiff_cn (G := G) (u := z) (w := b)
        rw [h3 u a hot1] at c1
        rw [h3 z b hot2] at c2
        have d1 := hT.deg u
        have d2 := hT.deg z
        have hi : 2 ≤ ((nb G u \ cn G u a) ∩ (nb G z \ cn G z b)).card := by
          rw [← Finset.card_pair hab]
          apply Finset.card_le_card
          intro y hy
          have hnba : ¬ G.Adj b a := fun h => hnab h.symm
          rcases Finset.mem_insert.1 hy with rfl | hy
          · simp [hua, hza, hnba]
          · rw [Finset.mem_singleton] at hy; subst hy
            simp [hub, hzb, hnab]
        have := Finset.card_union_add_card_inter (nb G u \ cn G u a) (nb G z \ cn G z b)
        omega)
      ((Finset.card_le_card hsub).trans (hT.deg w))
    refine hfin w p ((hQ p).1 hp) fun a ha b hb hab => ?_
    have ha' := (mem_cn G).1 ha
    have hb' := (mem_cn G).1 hb
    have hot := (hQ p).1 hp
    exact hp' a ((hQ a).2 (hprop w p a hot ha'.1 ha'.2)) b ((hQ b).2 (hprop w p b hot hb'.1 hb'.2))
      ha'.2 hb'.2 hab

end Erdos151
