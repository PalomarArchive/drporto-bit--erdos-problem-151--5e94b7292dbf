module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # A cubic graph on at most 9 vertices, of diameter at most 2, in which common neighbours of
nonadjacent vertices are adjacent, has a vertex whose neighbourhood is a clique. -/

@[expose] public section

namespace Erdos151
open Finset

theorem cubic_has_K4 {V : Type} [DecidableEq V] (Q : Finset V) (R : V → V → Prop) [DecidableRel R]
    (symm : ∀ a b, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (hQne : Q.Nonempty)
    (h3 : ∀ q ∈ Q, (Q.filter (R q)).card = 3)
    (diam : ∀ q ∈ Q, ∀ y ∈ Q, y ≠ q → ¬ R q y → ∃ a ∈ Q, R q a ∧ R a y)
    (comm : ∀ u ∈ Q, ∀ z ∈ Q, u ≠ z → ¬ R u z → ∀ a ∈ Q, ∀ b ∈ Q, R u a → R z a → R u b → R z b →
      a ≠ b → R a b)
    (hQ : Q.card ≤ 9) :
    ∃ q ∈ Q, ∀ a ∈ Q, ∀ b ∈ Q, R q a → R q b → a ≠ b → R a b := by
  classical
  by_contra hno
  push Not at hno
  -- explicit neighbourhoods
  have nb : ∀ q ∈ Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ R q a ∧ R q b ∧ R q c ∧
      ∀ y ∈ Q, R q y → y = a ∨ y = b ∨ y = c := by
    intro q hq
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.1 (h3 q hq)
    have m : ∀ y, y ∈ Q.filter (R q) ↔ y = a ∨ y = b ∨ y = c := by intro y; rw [he]; simp
    have ha := Finset.mem_filter.1 ((m a).2 (by simp))
    have hb := Finset.mem_filter.1 ((m b).2 (by simp))
    have hc := Finset.mem_filter.1 ((m c).2 (by simp))
    exact ⟨a, b, c, hab, hac, hbc, ha.1, hb.1, hc.1, ha.2, hb.2, hc.2,
      fun y hy hr => (m y).1 (Finset.mem_filter.2 ⟨hy, hr⟩)⟩
  -- given two known neighbours, the third
  have third : ∀ q ∈ Q, ∀ a ∈ Q, ∀ b ∈ Q, R q a → R q b → a ≠ b →
      ∃ c ∈ Q, R q c ∧ c ≠ a ∧ c ≠ b ∧ ∀ y ∈ Q, R q y → y = a ∨ y = b ∨ y = c := by
    intro q hq a ha b hb ra rb hab
    obtain ⟨x, y, z, h1, h2, h3', hx, hy, hz, rx, ry, rz, hall⟩ := nb q hq
    have e1 := hall a ha ra
    have e2 := hall b hb rb
    rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact ⟨z, hz, rz, by tauto, by tauto, fun w hw hr => by have := hall w hw hr; tauto⟩
      | exact ⟨y, hy, ry, by tauto, by tauto, fun w hw hr => by have := hall w hw hr; tauto⟩
      | exact ⟨x, hx, rx, by tauto, by tauto, fun w hw hr => by have := hall w hw hr; tauto⟩
  have two : ∀ q ∈ Q, ∀ a ∈ Q, R q a →
      ∃ b ∈ Q, ∃ c ∈ Q, R q b ∧ R q c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
        ∀ y ∈ Q, R q y → y = a ∨ y = b ∨ y = c := by
    intro q hq a ha ra
    obtain ⟨x, y, z, h1, h2, h3', hx, hy, hz, rx, ry, rz, hall⟩ := nb q hq
    rcases hall a ha ra with rfl | rfl | rfl
    · exact ⟨y, hy, z, hz, ry, rz, h1.symm, h2.symm, h3', hall⟩
    · exact ⟨x, hx, z, hz, rx, rz, h1, h3'.symm, h2, fun w hw hr => by have := hall w hw hr; tauto⟩
    · exact ⟨x, hx, y, hy, rx, ry, h2, h3', h1, fun w hw hr => by have := hall w hw hr; tauto⟩
  -- Step 2: no neighbourhood contains a path a - b - c
  have step2 : ∀ q ∈ Q, ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, R q a → R q b → R q c → a ≠ c → R a b → R b c →
      False := by
    intro q hq a ha b hb c hc ra rb rc hac rab rbc
    have hab : a ≠ b := fun h => irr a (h ▸ rab)
    have hbc : b ≠ c := fun h => irr b (h ▸ rbc)
    have hqa : q ≠ a := fun h => irr a (h ▸ ra)
    have hqb : q ≠ b := fun h => irr b (h ▸ rb)
    have hqc : q ≠ c := fun h => irr c (h ▸ rc)
    have Nq : ∀ y ∈ Q, R q y → y = a ∨ y = b ∨ y = c := by
      obtain ⟨d, hd, _, h1, h2, hall⟩ := third q hq a ha b hb ra rb hab
      have := hall c hc rc
      intro y hy hr
      have := hall y hy hr
      grind
    have Nb : ∀ y ∈ Q, R b y → y = q ∨ y = a ∨ y = c := by
      obtain ⟨d, hd, _, h1, h2, hall⟩ := third b hb q hq a ha (symm _ _ rb) (symm _ _ rab) hqa
      have := hall c hc rbc
      intro y hy hr
      have := hall y hy hr
      grind
    by_cases rac : R a c
    · -- K4
      obtain ⟨u, hu, v, hv, h1, h2, h3', h4⟩ := hno q hq
      rcases Nq u hu h1 with rfl | rfl | rfl <;> rcases Nq v hv h2 with rfl | rfl | rfl <;>
        first
        | exact h3' rfl
        | exact h4 rab
        | exact h4 rbc
        | exact h4 rac
        | exact h4 (symm _ _ rab)
        | exact h4 (symm _ _ rbc)
        | exact h4 (symm _ _ rac)
    · obtain ⟨a', ha', ra', h1, h2, Na⟩ := third a ha q hq b hb (symm _ _ ra) rab hqb
      obtain ⟨c', hc', rc', h3', h4, Nc⟩ := third c hc q hq b hb (symm _ _ rc) (symm _ _ rbc) hqb
      have naq : ¬ R q a' := by
        intro h
        rcases Nq a' ha' h with rfl | rfl | rfl
        · exact irr _ ra'
        · exact h2 rfl
        · exact rac ra'
      have hne : a' ≠ c' := by
        rintro rfl
        exact naq (comm a ha c hc hac rac q hq a' ha' (symm _ _ ra) (symm _ _ rc) ra' rc' (Ne.symm h1))
      obtain ⟨y, hy, z, hz, ry, rz, hya, hza, hyz, _⟩ := two a' ha' a ha (symm _ _ ra')
      have key : ∀ y ∈ Q, R a' y → y ≠ a → y = c' := by
        intro y hy ry hya
        by_cases hyq : y = q
        · subst hyq; exact absurd (symm _ _ ry) naq
        by_cases hr : R q y
        · rcases Nq y hy hr with rfl | rfl | rfl
          · exact absurd rfl hya
          · rcases Nb a' ha' (symm _ _ ry) with h | h | h
            · exact absurd h h1
            · subst h; exact absurd ra' (irr _)
            · subst h; exact absurd ra' rac
          · rcases Nc a' ha' (symm _ _ ry) with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h hne
        · obtain ⟨w, hw, rqw, rwy⟩ := diam q hq y hy hyq hr
          rcases Nq w hw rqw with rfl | rfl | rfl
          · rcases Na y hy rwy with h | h | h
            · exact absurd h hyq
            · subst h; exact absurd rb hr
            · subst h; exact absurd ry (irr _)
          · rcases Nb y hy rwy with h | h | h
            · exact absurd h hyq
            · exact absurd h hya
            · subst h; exact absurd rc hr
          · rcases Nc y hy rwy with h | h | h
            · exact absurd h hyq
            · subst h; exact absurd rb hr
            · exact h
      exact hyz ((key y hy ry hya).trans (key z hz rz hza).symm)
  -- Step 1: every neighbourhood contains an edge
  have step1 : ∀ q ∈ Q, ∃ a ∈ Q, ∃ b ∈ Q, R q a ∧ R q b ∧ R a b := by
    intro q hq
    by_contra hcon
    push Not at hcon
    let N := Q.filter (R q)
    let L := fun a => (Q.filter (R a)).erase q
    have hL : ∀ a ∈ N, (L a).card = 2 := by
      intro a ha
      have ha' := Finset.mem_filter.1 ha
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hq, symm _ _ ha'.2⟩), h3 a ha'.1]
    have hdis : (N : Set V).PairwiseDisjoint L := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      simp only [L, Finset.mem_erase, Finset.mem_filter] at hy1 hy2
      have h1 : ¬ R a b := hcon a ha'.1 b hb'.1 ha'.2 hb'.2
      have := comm a ha'.1 b hb'.1 hab h1 q hq y hy1.2.1 (symm _ _ ha'.2) (symm _ _ hb'.2)
        hy1.2.2 hy2.2.2 (Ne.symm hy1.1)
      exact hcon a ha'.1 y hy1.2.1 ha'.2 this hy1.2.2
    have hbU : (N.biUnion L).card = 6 := by
      rw [Finset.card_biUnion hdis, Finset.sum_congr rfl hL]
      simp [N, h3 q hq]
    have hd2 : Disjoint (insert q N) (N.biUnion L) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy2
      have ha' := Finset.mem_filter.1 ha
      simp only [L, Finset.mem_erase, Finset.mem_filter] at hya
      rcases Finset.mem_insert.1 hy1 with h | h
      · exact hya.1 h
      · exact hcon a ha'.1 y hya.2.1 ha'.2 (Finset.mem_filter.1 h).2 hya.2.2
    have hsub : insert q N ∪ N.biUnion L ⊆ Q := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact hq
        · exact (Finset.mem_filter.1 h).1
      · obtain ⟨a, _, hya⟩ := Finset.mem_biUnion.1 h
        exact (Finset.mem_filter.1 (Finset.mem_erase.1 hya).2).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, hbU, Finset.card_insert_of_notMem
      (by simp only [N, Finset.mem_filter, not_and]; exact fun _ => irr q)] at this
    have h3q : N.card = 3 := h3 q hq
    omega
  -- shape of neighbourhoods: exactly one edge
  have shape : ∀ q ∈ Q, ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, R q a ∧ R q b ∧ R q c ∧ R a b ∧ ¬ R a c ∧ ¬ R b c ∧
      c ≠ a ∧ c ≠ b ∧ ∀ y ∈ Q, R q y → y = a ∨ y = b ∨ y = c := by
    intro q hq
    obtain ⟨a, ha, b, hb, ra, rb, rab⟩ := step1 q hq
    have hab : a ≠ b := fun h => irr a (h ▸ rab)
    obtain ⟨c, hc, rc, h1, h2, hall⟩ := third q hq a ha b hb ra rb hab
    exact ⟨a, ha, b, hb, c, hc, ra, rb, rc, rab,
      fun h => step2 q hq b hb a ha c hc rb ra rc (Ne.symm h2) (symm _ _ rab) h,
      fun h => step2 q hq a ha b hb c hc ra rb rc (Ne.symm h1) rab h, h1, h2, hall⟩
  obtain ⟨q, hq⟩ := hQne
  obtain ⟨a, ha, b, hb, c, hc, ra, rb, rc, rab, nac, nbc, hca, hcb, Nq⟩ := shape q hq
  have hqa : q ≠ a := fun h => irr a (h ▸ ra)
  have hqb : q ≠ b := fun h => irr b (h ▸ rb)
  obtain ⟨a', ha', ra', h1, h2, Na⟩ := third a ha q hq b hb (symm _ _ ra) rab hqb
  obtain ⟨b', hb', rb', h3', h4, Nb⟩ := third b hb q hq a ha (symm _ _ rb) (symm _ _ rab) hqa
  obtain ⟨c1, hc1, c2, hc2, rc1, rc2, h5, h6, h12, Nc⟩ := two c hc q hq (symm _ _ rc)
  have nqa' : ¬ R q a' := by
    intro h; rcases Nq a' ha' h with rfl | rfl | rfl
    · exact irr _ ra'
    · exact h2 rfl
    · exact nac ra'
  have nqb' : ¬ R q b' := by
    intro h; rcases Nq b' hb' h with rfl | rfl | rfl
    · exact h4 rfl
    · exact irr _ rb'
    · exact nbc rb'
  have nqc : ∀ y ∈ Q, R c y → ¬ R q y := by
    intro y hy hr h; rcases Nq y hy h with rfl | rfl | rfl
    · exact nac (symm _ _ hr)
    · exact nbc (symm _ _ hr)
    · exact irr _ hr
  have hab' : a' ≠ b' := by
    rintro rfl
    exact step2 a ha q hq b hb a' ha' (symm _ _ ra) rab ra' (Ne.symm h1) rb rb'
  have nca' : ¬ R c a' := by
    intro h
    exact nac (comm q hq a' ha' (Ne.symm h1) nqa' a ha c hc ra (symm _ _ ra') rc (symm _ _ h) (Ne.symm hca))
  have r12 : R c1 c2 := by
    obtain ⟨u, hu, v, hv, h7, h8, h9⟩ := step1 c hc
    rcases Nc u hu h7 with rfl | rfl | rfl <;> rcases Nc v hv h8 with rfl | rfl | rfl <;>
      first
      | exact absurd h9 (irr _)
      | exact h9
      | exact symm _ _ h9
      | exact absurd h9 (nqc _ (by assumption) (by assumption))
      | exact absurd (symm _ _ h9) (nqc _ (by assumption) (by assumption))
  have nba' : ¬ R b a' := by
    intro h; rcases Nb a' ha' h with h | h | h
    · exact h1 h
    · subst h; exact irr _ ra'
    · exact hab' h
  -- neighbours of a'
  have key : ∀ y ∈ Q, R a' y → y ≠ a → y = b' ∨ y = c1 ∨ y = c2 := by
    intro y hy ry hya
    by_cases hyq : y = q
    · subst hyq; exact absurd (symm _ _ ry) nqa'
    by_cases hr : R q y
    · rcases Nq y hy hr with rfl | rfl | rfl
      · exact absurd rfl hya
      · exact absurd (symm _ _ ry) nba'
      · exact absurd (symm _ _ ry) nca'
    · obtain ⟨w, hw, rqw, rwy⟩ := diam q hq y hy hyq hr
      rcases Nq w hw rqw with rfl | rfl | rfl
      · rcases Na y hy rwy with h | h | h
        · exact absurd h hyq
        · subst h; exact absurd rb hr
        · subst h; exact absurd ry (irr _)
      · rcases Nb y hy rwy with h | h | h
        · exact absurd h hyq
        · exact absurd h hya
        · exact Or.inl h
      · rcases Nc y hy rwy with h | h | h
        · exact absurd h hyq
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  obtain ⟨y, hy, z, hz, ry, rz, hya, hza, hyz, Na'⟩ := two a' ha' a ha (symm _ _ ra')
  have nay : ∀ y ∈ Q, R a' y → ¬ R a y := by
    intro y hy hr h
    rcases Na y hy h with rfl | rfl | rfl
    · exact nqa' (symm _ _ hr)
    · exact nba' (symm _ _ hr)
    · exact irr _ hr
  have ryz : R y z := by
    obtain ⟨u, hu, v, hv, h7, h8, h9⟩ := step1 a' ha'
    rcases Na' u hu h7 with rfl | rfl | rfl <;> rcases Na' v hv h8 with rfl | rfl | rfl <;>
      first
      | exact absurd h9 (irr _)
      | exact h9
      | exact symm _ _ h9
      | exact absurd h9 (nay _ (by assumption) (by assumption))
      | exact absurd (symm _ _ h9) (nay _ (by assumption) (by assumption))
  have ca' : c ≠ a' := fun h => nac (h ▸ ra')
  -- a' is adjacent to c1 or c2; a vertex ci adjacent to a' has neighbours c, cj, a' and nothing else
  have fin : ∀ d ∈ Q, ∀ e ∈ Q, R c d → R c e → R d e → R a' d → R a' e → False := by
    intro d hd e he rcd rce rde rad rae
    exact step2 d hd c hc e he a' ha' (symm _ _ rcd) rde (symm _ _ rad) ca' rce (symm _ _ rae)
  have fin2 : ∀ d ∈ Q, ∀ e ∈ Q, R c d → R c e → R d e → R a' d → R d b' → b' ≠ e → False := by
    intro d hd e he rcd rce rde rad rdb hbe
    have hce : c ≠ e := fun h => irr e (h ▸ rce)
    obtain ⟨f, hf, _, _, _, hall⟩ := third d hd c hc e he (symm _ _ rcd) rde hce
    have e1 := hall a' ha' (symm _ _ rad)
    have e2 := hall b' hb' rdb
    have hae : a' ≠ e := fun h => nca' (h ▸ rce)
    have hcb' : c ≠ b' := fun h => nbc (h ▸ rb')
    grind
  have nb'c : ¬ R c b' := by
    intro h
    exact nbc (comm q hq b' hb' (Ne.symm h3') nqb' b hb c hc rb (symm _ _ rb') rc (symm _ _ h) (Ne.symm hcb))
  have b1 : b' ≠ c1 := fun h => nb'c (h ▸ rc1)
  have b2 : b' ≠ c2 := fun h => nb'c (h ▸ rc2)
  rcases key y hy ry hya with rfl | rfl | rfl <;> rcases key z hz rz hza with rfl | rfl | rfl <;>
    first
    | exact hyz rfl
    | exact fin _ hc1 _ hc2 rc1 rc2 r12 (by assumption) (by assumption)
    | exact fin2 _ hc1 _ hc2 rc1 rc2 r12 (by assumption) (by first | assumption | exact symm _ _ ryz) b2
    | exact fin2 _ hc2 _ hc1 rc2 rc1 (symm _ _ r12) (by assumption) (by first | assumption | exact symm _ _ ryz) b1

end Erdos151
