module

public import Erdos151.CaseLow
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Erdős problem 151 for all graphs on at most 46 vertices, from published Ramsey numbers -/

@[expose] public section

namespace Erdos151
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem hasFreeW_of_induced (W : Finset V) (k : ℕ)
    (h : HasFree (G.comap (Subtype.val : {a // a ∈ W} → V)) k) : HasFreeW G W k := by
  obtain ⟨U, hU, hk⟩ := h
  refine ⟨U.map (Function.Embedding.subtype _), ?_, ?_, by rw [Finset.card_map]; exact hk⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  · intro K hK hKU
    have hKe : (K.subtype (· ∈ W)).map (Function.Embedding.subtype _) = K :=
      Finset.subtype_map_of_mem fun x hx => hK.1 hx
    refine hU (K.subtype (· ∈ W)) ⟨?_, ?_, ?_⟩ ?_
    · rw [← Finset.card_map (Function.Embedding.subtype _), hKe]; exact hK.2.1
    · intro a ha b hb hab
      rw [Finset.mem_subtype] at ha hb
      exact hK.2.2.1 a ha b hb fun h => hab (Subtype.ext h)
    · intro v hv
      rw [Finset.mem_subtype] at hv
      obtain ⟨c, hc, hn⟩ := hK.2.2.2 v v.2 hv
      exact ⟨⟨c, hK.1 hc⟩, Finset.mem_subtype.2 hc, hn⟩
    · intro a ha
      rw [Finset.mem_subtype] at ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 (hKU ha)
      have : b = a := Subtype.ext hba
      exact this ▸ hb

theorem hasFree_of_hasFreeW (W : Finset V) (k : ℕ) (h : HasFreeW G W k) : HasFree G k := by
  obtain ⟨U, hUW, hU, hk⟩ := h
  exact ⟨U, fun K hK hKU => hU K ⟨hKU.trans hUW, hK.1, hK.2.1, fun v _ hv => hK.2.2 v hv⟩ hKU, hk⟩

theorem TF.mono_left {m n k : ℕ} (h : TF m k) (hmn : m ≤ n) : TF n k := by
  intro V _ G hV htri
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := m)
    (by rw [Finset.card_univ, hV]; exact hmn)
  obtain ⟨I, hI, hk⟩ := h {a // a ∈ W} (G.comap Subtype.val) (by simp [hW])
    (fun a b c h1 h2 h3 => htri a b c h1 h2 h3)
  refine ⟨I.map (Function.Embedding.subtype _), ?_, by rw [Finset.card_map]; exact hk⟩
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
  exact hI a' ha' b' hb'

theorem TF.mono_right {n j k : ℕ} (h : TF n k) (hjk : j ≤ k) : TF n j := by
  intro V _ G hV htri
  obtain ⟨I, hI, hk⟩ := h V G hV htri
  exact ⟨I, hI, hjk.trans hk⟩

theorem TF.le {n k : ℕ} (h : TF n k) : k ≤ n := by
  obtain ⟨I, _, hk⟩ := h (Fin n) ⊥ (by simp) (fun a b c h1 _ _ => h1)
  have := Finset.card_le_univ I
  simp at this; omega

theorem TF_one : TF 1 1 := by
  intro V _ G hV _
  refine ⟨univ, fun a _ b _ h => ?_, by rw [Finset.card_univ, hV]⟩
  exact h.ne (Fintype.card_le_one_iff.1 hV.le a b)

/-- Published values and bounds: `R(3,k) = 3, 6, 9, 14, 18, 23, 28, 36` for `k = 2, …, 9`,
`R(3,10) ≥ 40` and `R(3,11) ≥ 47`. No upper bound on `R(3,10)` is needed. `TF n k` says `R(3,k) ≤ n`. -/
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

/-- The statement for one order. -/
def Holds (n : ℕ) : Prop := ∀ k, TF n k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  Fintype.card V = n → HasFree G k

variable {G}

theorem ind_W {n j r : ℕ} (hV : Fintype.card V = n) (ih : ∀ m < n, Holds m) (hr : TF r j)
    (W : Finset V) (h1 : W.card < n) (h2 : r ≤ W.card) : HasFreeW G W j :=
  hasFreeW_of_induced G W j (ih W.card h1 j (hr.mono_left h2) _ _ (by simp))

/-- The step for `R(3,k)` with `k ≤ 9`: every edge lies in at most two triangles. -/
theorem step_small {n j r : ℕ} (hV : Fintype.card V = n) (ih : ∀ m < n, Holds m)
    (hTF : TF n (j + 1)) (hr : TF r j) (hrn : r < n) (hgap : j ≤ (n - r) + 2) : HasFree G (j + 1) := by
  by_contra hno
  have hdeg : ∀ v, (nb G v).card ≤ j := fun v => by
    by_contra h
    exact hno ⟨_, free_nb G v, by omega⟩
  have hcod : ∀ a b, G.Adj a b → (cn G a b).card ≤ 2 := by
    intro a b hab
    have hsd := card_sdiff_cn (G := G) (u := a) (w := b)
    have hda := hdeg a
    by_contra hcon
    set D := nb G a \ cn G a b with hD
    set W : Finset V := univ \ ({a} ∪ ({a} : Finset V).biUnion fun s => nb G s \ cn G s b) with hW
    have hWc : W.card = n - (1 + D.card) := by
      rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
        Finset.singleton_biUnion, Finset.card_union_of_disjoint, Finset.card_singleton]
      simp
    have := deletion G {a} (by simp) (fun s => cn G s b)
      (by intro s hs; rw [Finset.mem_singleton.1 hs]; exact free_cn G hab) j
      (ind_W hV ih hr W (by omega) (by omega))
    rw [Finset.card_singleton, add_comm] at this
    exact hno this
  exact hno (case_all (by rw [hV]; exact hTF) (fun a b h => (hcod a b h).trans (by norm_num)) (Or.inr hcod))

/-- The step for `R(3,10)`; it works for every `n ≥ 40`. -/
theorem step_ten {n : ℕ} (hn : 40 ≤ n) (hV : Fintype.card V = n) (ih : ∀ m < n, Holds m)
    (hTF : TF n 10) (h8 : TF 28 8) : HasFree G 10 := by
  by_contra hno
  refine hno (tight_hasFree (by rw [hV]; exact hTF) ⟨fun v => ?_, ?_⟩)
  · by_contra h
    exact hno ⟨_, free_nb G v, by omega⟩
  · intro u v huv hadj Fu Fv hu hv
    by_contra hcon
    let F : V → Finset V := fun s => if s = u then Fu else Fv
    have hFu : F u = Fu := by simp [F]
    have hFv : F v = Fv := by simp [F, huv.symm]
    set W : Finset V := univ \ (({u, v} : Finset V) ∪ ({u, v} : Finset V).biUnion fun s => nb G s \ F s)
      with hW
    have hB : (({u, v} : Finset V).biUnion fun s => nb G s \ F s) = (nb G u \ Fu) ∪ (nb G v \ Fv) := by
      rw [Finset.biUnion_insert, Finset.singleton_biUnion, hFu, hFv]
    have hWc : W.card = n - (({u, v} : Finset V) ∪ ((nb G u \ Fu) ∪ (nb G v \ Fv))).card := by
      rw [hW, hB, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
    have hU := Finset.card_union_le ({u, v} : Finset V) ((nb G u \ Fu) ∪ (nb G v \ Fv))
    have h2 := Finset.card_pair huv
    have hpos : 2 ≤ (({u, v} : Finset V) ∪ ((nb G u \ Fu) ∪ (nb G v \ Fv))).card := by
      rw [← h2]; exact Finset.card_le_card Finset.subset_union_left
    have := deletion G {u, v}
      (by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.irrefl hab
        · exact hadj hab
        · exact hadj hab.symm
        · exact G.irrefl hab)
      F
      (by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rw [hFu]; exact hu
        · rw [hFv]; exact hv)
      8 (ind_W hV ih h8 W (by omega) (by omega))
    rw [h2] at this
    exact hno this

theorem holds_le_46 (R : RamseyFacts) : ∀ n ≤ 46, Holds n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih' =>
    intro hn k hk V _ G hV
    have ih : ∀ m < n, Holds m := fun m hm => ih' m hm (by omega)
    rcases Nat.lt_or_ge k 1 with h0 | h1
    · refine ⟨∅, fun K hK hs => ?_, by omega⟩
      have := hK.1; rw [Finset.subset_empty.1 hs] at this; simp at this
    have hkn := hk.le
    by_cases hprev : TF (n - 1) k
    · have : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 this
      have hc : ((univ : Finset V).erase v).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV]
      exact hasFree_of_hasFreeW G _ k (ind_W hV ih hprev (univ.erase v) (by omega) (by omega))
    have hk10 : k ≤ 10 := by
      by_contra h
      exact R.l11 ((hk.mono_right (by omega : 11 ≤ k)).mono_left hn)
    -- lower and upper bounds pin down n
    have lo : ∀ m, ¬ TF m k → m < n := fun m hm => by
      by_contra h; exact hm (hk.mono_left (by omega))
    have up : ∀ m, TF m k → n ≤ m := fun m hm => by
      by_contra h; exact hprev (hm.mono_left (by omega))
    interval_cases k
    · have hn1 : n = 1 := by have := up 1 TF_one; omega
      have : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 this
      refine ⟨{v}, fun K hK hs => ?_, by simp⟩
      have h1 := hK.1; have h2 := Finset.card_le_card hs; simp at h2; omega
    · have h1 := lo _ R.l2; have h2 := up _ R.u2
      exact step_small hV ih hk TF_one (by omega) (by omega)
    · have h1 := lo _ R.l3; have h2 := up _ R.u3
      exact step_small hV ih hk R.u2 (by omega) (by omega)
    · have h1 := lo _ R.l4; have h2 := up _ R.u4
      exact step_small hV ih hk R.u3 (by omega) (by omega)
    · have h1 := lo _ R.l5; have h2 := up _ R.u5
      exact step_small hV ih hk R.u4 (by omega) (by omega)
    · have h1 := lo _ R.l6; have h2 := up _ R.u6
      exact step_small hV ih hk R.u5 (by omega) (by omega)
    · have h1 := lo _ R.l7; have h2 := up _ R.u7
      exact step_small hV ih hk R.u6 (by omega) (by omega)
    · have h1 := lo _ R.l8; have h2 := up _ R.u8
      exact step_small hV ih hk R.u7 (by omega) (by omega)
    · have h1 := lo _ R.l9; have h2 := up _ R.u9
      exact step_small hV ih hk R.u8 (by omega) (by omega)
    · have h1 := lo _ R.l10
      exact step_ten (by omega) hV ih hk R.u8

/-- Clique transversal number: least size of a set meeting every maximal clique with ≥ 2 vertices. -/
noncomputable def tau (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ S : Finset V, (∀ K, MC G K → ∃ v ∈ K, v ∈ S) ∧ S.card = m}

/-- `H n`: the largest `k` such that every triangle-free graph on `n` vertices has an independent
set of size `k`. -/
noncomputable def H (n : ℕ) : ℕ := sSup {k | TF n k}

theorem TF_H (n : ℕ) : TF n (H n) :=
  Nat.sSup_mem (s := {k | TF n k}) ⟨0, fun V _ G _ _ => ⟨∅, by simp, by simp⟩⟩ ⟨n, fun _ h => h.le⟩

/-- **Erdős problem 151 for `n ≤ 46`**, given the published Ramsey numbers. -/
theorem erdos_151_le_46 (R : RamseyFacts) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 46) : tau G ≤ Fintype.card V - H (Fintype.card V) := by
  obtain ⟨U, hU, hk⟩ := holds_le_46 R _ hV _ (TF_H _) V G rfl
  have h1 : tau G ≤ (univ \ U).card := by
    refine Nat.sInf_le ⟨univ \ U, fun K hK => ?_, rfl⟩
    obtain ⟨v, hv, hvU⟩ := Finset.not_subset.1 (hU K hK)
    exact ⟨v, hv, by simp [hvU]⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
  omega

end Erdos151
