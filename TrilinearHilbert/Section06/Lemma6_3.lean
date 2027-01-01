/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section06.Lemma6_2_and_6_4

/-!
# Lemma 6.3

## Contents

1. Lemma 6.3 of the manuscript, deterministic part (pp. 41-43): the colour budget
2. Lemma 6.3 of the manuscript, probabilistic part (p. 43)
3. Lemma 6.3 (pp. 41-43): the construction only sees the past
-/

/-!
# Lemma 6.3 of the manuscript, deterministic part (pp. 41-43): the colour budget

For a fixed vertex `v` on a spatial path the file defines the selected data exactly as
in Section 6.2 (first marked primary round, cohort, least `l`, high round) and proves

* `data_changes`: they change at most `d₀^8` times along the path;
* `colour_antitone`, `colour_lt`: counter and metadata give a nonincreasing colour below
  `L = d₀^30`;
* `central_of_data`: when both markings succeed, `v` is a central vertex of a group in
  the sense of `Mask.Central`, so Lemma 6.4 applies to the constructed groups.

The probabilistic part is in `Section06/Lemma6_3.lean`.
-/

namespace TrilinearHilbert.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-- Membership in a filtered set, for any decidability instance. -/
theorem mem_filter_dec {β : Type*} {q : β → Prop} {h : DecidablePred q} {s : Finset β} {x : β} :
    x ∈ @Finset.filter β q h s ↔ x ∈ s ∧ q x := Finset.mem_filter

/-! ### Counting changes along a path -/

section Changes

variable {α β γ : Type*}

/-- Number of changes of `F` between the times `a` and `b`. -/
def ch (F : ℕ → α) (a b : ℕ) : ℕ := ((Ico a b).filter fun s => F s ≠ F (s + 1)).card

theorem ch_split (F : ℕ → α) {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    ch F a b = ch F a m + ch F m b := by
  unfold ch
  rw [card_filter, card_filter, card_filter]
  exact (sum_Ico_consecutive _ h1 h2).symm

theorem ch_succ_le (F : ℕ → α) (a : ℕ) : ch F a (a + 1) ≤ 1 := by
  unfold ch
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  omega

theorem ch_eq_zero {F : ℕ → α} {a b : ℕ} (h : ∀ s, a ≤ s → s < b → F s = F (s + 1)) :
    ch F a b = 0 := by
  unfold ch
  rw [card_eq_zero]
  refine filter_eq_empty_iff.mpr fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hs
  exact not_not.mpr (h s h1 h2)

theorem no_change {F : ℕ → α} {a b : ℕ} (h : ch F a b = 0) {s : ℕ} (h1 : a ≤ s)
    (h2 : s < b) : F s = F (s + 1) := by
  by_contra hne
  unfold ch at h
  rw [card_eq_zero] at h
  have hm : s ∈ (Ico a b).filter fun s => F s ≠ F (s + 1) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, hne⟩
  rw [h] at hm
  exact notMem_empty _ hm

theorem const_of_ch {F : ℕ → α} {a b : ℕ} (h : ch F a b = 0) (s : ℕ) (h1 : a ≤ s) :
    s ≤ b → F s = F a := by
  induction s, h1 using Nat.le_induction with
  | base => intro _; rfl
  | succ s hs ih =>
    intro h2
    rw [← no_change h hs (by omega)]
    exact ih (by omega)

/-- **Nested change count.**  If `F` changes at most `A` times and `G` changes at most `B`
times on every interval where `F` is constant, then the pair changes at most
`(A+1)(B+1) - 1` times. -/
theorem ch_pair (F : ℕ → α) (G : ℕ → β) (a B : ℕ) : ∀ (A b : ℕ), a ≤ b → ch F a b ≤ A →
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u, s ≤ u → u ≤ t → F u = F s) → ch G s t ≤ B) →
    ch (fun s => (F s, G s)) a b + 1 ≤ (A + 1) * (B + 1) := by
  -- a constant stretch of `F`
  have hconst : ∀ s t, ch F s t = 0 → (∀ u, s ≤ u → u ≤ t → F u = F s) →
      ch G s t ≤ B → ch (fun s => (F s, G s)) s t ≤ B := by
    intro s t h0 _ hG
    refine le_trans ?_ hG
    unfold ch
    refine card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_filter_dec.mp hu
    refine mem_filter_dec.mpr ⟨h1, fun he => h2 ?_⟩
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    exact Prod.ext (no_change h0 h3 h4) he
  intro A
  induction A with
  | zero =>
    intro b hab hF hG
    have h0 : ch F a b = 0 := by omega
    have hc := const_of_ch h0
    have h := hconst a b h0 (fun u h1 h2 => hc u h1 h2)
      (hG a b le_rfl hab le_rfl fun u h1 h2 => hc u h1 h2)
    omega
  | succ A ih =>
    intro b hab hF hG
    by_cases h0 : ch F a b = 0
    · have hc := const_of_ch h0
      have h := hconst a b h0 (fun u h1 h2 => hc u h1 h2)
        (hG a b le_rfl hab le_rfl fun u h1 h2 => hc u h1 h2)
      have h1 : 1 * (B + 1) ≤ (A + 1 + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · -- split at the last change
      have hne : ((Ico a b).filter fun s => F s ≠ F (s + 1)).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        apply h0
        unfold ch
        rw [he, card_empty]
      obtain ⟨t, ht, hmax⟩ := exists_max_image _ (fun s => s) hne
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hat, htb⟩ := mem_Ico.mp ht1
      have hlast : ch F (t + 1) b = 0 := by
        refine ch_eq_zero fun s h1 h2 => ?_
        by_contra hs
        have h3 : s ≤ t := hmax s (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, h2⟩, hs⟩)
        omega
      have hone : ch F t (t + 1) = 1 := by
        have h1 := ch_succ_le F t
        have h2 : ch F t (t + 1) ≠ 0 := fun h => ht2 (no_change h le_rfl (Nat.lt_succ_self t))
        omega
      have e1 := ch_split F hat htb.le
      have e2 := ch_split F (m := t + 1) (Nat.le_succ t) htb
      have hbefore := ih t hat (by omega) fun s u h1 h2 h3 h4 => hG s u h1 h2 (by omega) h4
      have hc := const_of_ch hlast
      have hafter := hconst (t + 1) b hlast (fun u h1 h2 => hc u h1 h2)
        (hG (t + 1) b (by omega) htb le_rfl fun u h1 h2 => hc u h1 h2)
      have p1 := ch_split (fun s => (F s, G s)) hat htb.le
      have p2 := ch_split (fun s => (F s, G s)) (m := t + 1) (Nat.le_succ t) htb
      have p3 := ch_succ_le (fun s => (F s, G s)) t
      have e3 : (A + 1 + 1) * (B + 1) = (A + 1) * (B + 1) + (B + 1) := by ring
      omega

/-- A nondecreasing natural number that stays below `Λ` changes at most `Λ` times. -/
theorem ch_mono_bound {k : ℕ → ℕ} {a b Λ : ℕ} (hab : a ≤ b)
    (hk : ∀ s, a ≤ s → s < b → k s ≤ k (s + 1)) (hΛ : k b ≤ Λ) : ch k a b ≤ Λ := by
  have key : ∀ c, a ≤ c → c ≤ b → ch k a c + k a ≤ k c := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro _
      have h : ch k a a = 0 := ch_eq_zero fun s h1 h2 => by omega
      omega
    | succ c hc ih =>
      intro hcb
      have h1 := ih (by omega)
      have h2 := ch_split k hc (Nat.le_succ c)
      have h3 := ch_succ_le k c
      have h4 := hk c hc (by omega)
      by_cases h5 : k c = k (c + 1)
      · have h6 : ch k c (c + 1) = 0 := ch_eq_zero fun s h7 h8 => by
          have : s = c := by omega
          rw [this]
          exact h5
        have h7 : ch k a (c + 1) = ch k a c + ch k c (c + 1) := h2
        omega
      · have h7 : ch k a (c + 1) = ch k a c + ch k c (c + 1) := h2
        omega
  have h := key b hab le_rfl
  omega

/-- A quantity determined by finitely many others changes only when one of them does. -/
theorem ch_family {ι : Type*} (I : Finset ι) (k : ι → ℕ → β) (F : ℕ → α) {a b B : ℕ}
    (hdet : ∀ s, a ≤ s → s < b → (∀ i ∈ I, k i s = k i (s + 1)) → F s = F (s + 1))
    (hB : ∀ i ∈ I, ch (k i) a b ≤ B) : ch F a b ≤ I.card * B := by
  have hsub : ((Ico a b).filter fun s => F s ≠ F (s + 1)) ⊆
      I.biUnion fun i => (Ico a b).filter fun s => k i s ≠ k i (s + 1) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    by_contra hno
    apply h2
    refine hdet s h3 h4 fun i hi => ?_
    by_contra hne
    exact hno (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨h1, hne⟩⟩)
  calc ch F a b ≤ (I.biUnion fun i => (Ico a b).filter fun s => k i s ≠ k i (s + 1)).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ I, ((Ico a b).filter fun s => k i s ≠ k i (s + 1)).card := card_biUnion_le
    _ ≤ I.card * B := by
        have h := sum_le_card_nsmul I
          (fun i => ((Ico a b).filter fun s => k i s ≠ k i (s + 1)).card) B hB
        rwa [smul_eq_mul] at h

end Changes

/-! ### Marked rounds -/

section Marked

/-- `w` wins round `ρ` at time `s` with score `g` and gap at least five. -/
def Win (P : ℕ → Finset ℕ) (sc : ℕ → ℕ → ℕ → ℤ) (ρ : ℕ) (g : ℤ) (w s : ℕ) : Prop :=
  w ∈ P s ∧ sc ρ s w = g ∧ ∀ x ∈ P s, x ≠ w → sc ρ s x ≤ g - 5

variable {P : ℕ → Finset ℕ} {sc : ℕ → ℕ → ℕ → ℤ} {a b : ℕ}

/-- A marked round with a fixed top score is one episode with one winner: once a rival has
destroyed the gap its score cannot decrease. -/
theorem win_persist (hP : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P s ⊆ P t)
    (hsc : ∀ ρ s t w, a ≤ s → s ≤ t → t ≤ b → w ∈ P s → sc ρ s w ≤ sc ρ t w)
    {ρ : ℕ} {g : ℤ} {w w' s u t : ℕ} (h1 : a ≤ s) (h2 : s ≤ u) (h3 : u ≤ t) (h4 : t ≤ b)
    (hs : Win P sc ρ g w s) (ht : Win P sc ρ g w' t) : w = w' ∧ Win P sc ρ g w u := by
  obtain ⟨s1, s2, _⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  have hwt : w ∈ P t := hP s t h1 (h2.trans h3) h4 s1
  have hmono := hsc ρ s t w h1 (h2.trans h3) h4 s1
  have e : w = w' := by
    by_contra hne
    have := t3 w hwt hne
    omega
  subst e
  have hwu : w ∈ P u := hP s u h1 h2 (h3.trans h4) s1
  have k1 := hsc ρ s u w h1 h2 (h3.trans h4) s1
  have k2 := hsc ρ u t w (h1.trans h2) h3 h4 hwu
  refine ⟨rfl, hwu, by omega, fun x hx hxw => ?_⟩
  have k3 := hsc ρ u t x (h1.trans h2) h3 h4 hx
  have k4 := t3 x (hP u t (h1.trans h2) h3 h4 hx) hxw
  omega

/-- The marking table at time `s`, over the first `R` rounds. -/
def table (P : ℕ → Finset ℕ) (sc : ℕ → ℕ → ℕ → ℤ) (R s : ℕ) : ℕ → ℤ → ℕ → Prop :=
  fun ρ g w => ρ < R ∧ Win P sc ρ g w s

/-- Anything computed from the marking table changes at most `2 R (N+1)` times, if the
top scores lie in `[0,N]`. -/
theorem ch_table {γ : Type*} (S : (ℕ → ℤ → ℕ → Prop) → γ) (R N : ℕ)
    (hP : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P s ⊆ P t)
    (hsc : ∀ ρ s t w, a ≤ s → s ≤ t → t ≤ b → w ∈ P s → sc ρ s w ≤ sc ρ t w)
    (hrange : ∀ ρ g w s, a ≤ s → s ≤ b → Win P sc ρ g w s → 0 ≤ g ∧ g ≤ N) :
    ch (fun s => S (table P sc R s)) a b ≤ (R * (N + 1)) * 2 := by
  -- ends and beginnings of episodes
  let Ed : ℕ × ℕ → Finset ℕ := fun i => (Ico a b).filter fun s =>
    ∃ w, Win P sc i.1 (i.2 : ℤ) w s ∧ ¬ Win P sc i.1 (i.2 : ℤ) w (s + 1)
  let St : ℕ × ℕ → Finset ℕ := fun i => (Ico a b).filter fun s =>
    ∃ w, ¬ Win P sc i.1 (i.2 : ℤ) w s ∧ Win P sc i.1 (i.2 : ℤ) w (s + 1)
  have hEd : ∀ i, (Ed i).card ≤ 1 := by
    intro i
    have key : ∀ s ∈ Ed i, ∀ t ∈ Ed i, ¬ s < t := by
      intro s hs t ht hst
      obtain ⟨hs1, w, hw1, hw2⟩ := mem_filter.mp hs
      obtain ⟨ht1, w', hw1', _⟩ := mem_filter.mp ht
      have hsI := mem_Ico.mp hs1
      have htI := mem_Ico.mp ht1
      exact hw2 (win_persist hP hsc hsI.1 (Nat.le_succ s) hst htI.2.le hw1 hw1').2
    refine card_le_one.mpr fun s hs t ht => ?_
    have h1 := key s hs t ht
    have h2 := key t ht s hs
    omega
  have hSt : ∀ i, (St i).card ≤ 1 := by
    intro i
    have key : ∀ s ∈ St i, ∀ t ∈ St i, ¬ s < t := by
      intro s hs t ht hst
      obtain ⟨hs1, w, _, hw2⟩ := mem_filter.mp hs
      obtain ⟨ht1, w', hw1', hw2'⟩ := mem_filter.mp ht
      have hsI := mem_Ico.mp hs1
      have htI := mem_Ico.mp ht1
      have h := win_persist hP hsc (hsI.1.trans (Nat.le_succ s)) hst (Nat.le_succ t) htI.2
        hw2 hw2'
      apply hw1'
      rw [← h.1]
      exact h.2
    refine card_le_one.mpr fun s hs t ht => ?_
    have h1 := key s hs t ht
    have h2 := key t ht s hs
    omega
  have hsub : ((Ico a b).filter fun s => S (table P sc R s) ≠ S (table P sc R (s + 1))) ⊆
      (range R ×ˢ range (N + 1)).biUnion fun i => Ed i ∪ St i := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    by_contra hno
    apply h2
    congr 1
    funext ρ g w
    refine propext ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · by_contra hw
      obtain ⟨g1, g2⟩ := hrange ρ g w s h3 h4.le h.2
      lift g to ℕ using g1
      refine hno (mem_biUnion.mpr ⟨(ρ, g), mem_product.mpr ⟨mem_range.mpr h.1,
        mem_range.mpr (by omega)⟩, mem_union_left _ (mem_filter.mpr ⟨h1, w, h.2, hw⟩)⟩)
    · by_contra hw
      obtain ⟨g1, g2⟩ := hrange ρ g w (s + 1) (by omega) h4 h.2
      lift g to ℕ using g1
      refine hno (mem_biUnion.mpr ⟨(ρ, g), mem_product.mpr ⟨mem_range.mpr h.1,
        mem_range.mpr (by omega)⟩, mem_union_right _ (mem_filter.mpr ⟨h1, w, hw, h.2⟩)⟩)
  calc ch (fun s => S (table P sc R s)) a b
      ≤ ((range R ×ˢ range (N + 1)).biUnion fun i => Ed i ∪ St i).card := card_le_card hsub
    _ ≤ ∑ i ∈ range R ×ˢ range (N + 1), (Ed i ∪ St i).card := card_biUnion_le
    _ ≤ (range R ×ˢ range (N + 1)).card * 2 := by
        have h := sum_le_card_nsmul (range R ×ˢ range (N + 1)) (fun i => (Ed i ∪ St i).card) 2
          fun i _ => (card_union_le _ _).trans (Nat.add_le_add (hEd i) (hSt i))
        rwa [smul_eq_mul] at h
    _ = (R * (N + 1)) * 2 := by rw [card_product, card_range, card_range]

/-- The first marked round, its score and its winner. -/
def pickFirst (W : ℕ → ℤ → ℕ → Prop) : Option (ℕ × ℤ × ℕ) :=
  if h : ∃ ρ, ∃ g w, W ρ g w then
    some (Nat.find h, (Nat.find_spec h).choose, (Nat.find_spec h).choose_spec.choose)
  else none

theorem pickFirst_spec {W : ℕ → ℤ → ℕ → Prop} {ρ : ℕ} {g : ℤ} {w : ℕ}
    (h : pickFirst W = some (ρ, g, w)) : W ρ g w := by
  unfold pickFirst at h
  split_ifs at h with hex
  have h1 := Option.some.inj h
  have e1 : Nat.find hex = ρ := congrArg Prod.fst h1
  have e2 : (Nat.find_spec hex).choose = g := congrArg (fun x => x.2.1) h1
  have e3 : (Nat.find_spec hex).choose_spec.choose = w := congrArg (fun x => x.2.2) h1
  have h2 := (Nat.find_spec hex).choose_spec.choose_spec
  rw [e3, e2, e1] at h2
  exact h2

end Marked

/-! ### Cohorts -/

section Cohorts

/-- The least `c` for which `i` and `j` lie in one dyadic block of length `2^c`. -/
def cohCode (i j : ℕ) : ℕ := sInf {c | i / 2 ^ c = j / 2 ^ c}

theorem cohCode_mem {i j N : ℕ} (hi : i < 2 ^ N) (hj : j < 2 ^ N) :
    cohCode i j ≤ N ∧ i / 2 ^ cohCode i j = j / 2 ^ cohCode i j := by
  have hN : N ∈ {c | i / 2 ^ c = j / 2 ^ c} := by
    show i / 2 ^ N = j / 2 ^ N
    rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  exact ⟨Nat.sInf_le hN, Nat.sInf_mem ⟨N, hN⟩⟩

/-- For a fixed winner the block only grows with the list. -/
theorem cohCode_mono {i j j' N : ℕ} (hij : i ≤ j) (hj : j ≤ j') (hN : j' < 2 ^ N) :
    cohCode i j ≤ cohCode i j' := by
  have h := (cohCode_mem (i := i) (N := N) (by omega) hN).2
  refine Nat.sInf_le ?_
  show i / 2 ^ cohCode i j' = j / 2 ^ cohCode i j'
  have h1 : i / 2 ^ cohCode i j' ≤ j / 2 ^ cohCode i j' := Nat.div_le_div_right hij
  have h2 : j / 2 ^ cohCode i j' ≤ j' / 2 ^ cohCode i j' := Nat.div_le_div_right hj
  omega

theorem cohCode_zero {i j N : ℕ} (hi : i < 2 ^ N) (hj : j < 2 ^ N) (h : cohCode i j = 0) :
    j = i := by
  have h1 := (cohCode_mem hi hj).2
  rw [h, pow_zero, Nat.div_one, Nat.div_one] at h1
  exact h1.symm

/-- The defining property of the cohort block: `i` in the lower and `j` in the upper half. -/
theorem cohCode_succ {i j N e : ℕ} (hij : i ≤ j) (hj : j < 2 ^ N) (h : cohCode i j = e + 1) :
    i / 2 ^ e = 2 * (i / 2 ^ (e + 1)) ∧ j / 2 ^ e = 2 * (i / 2 ^ (e + 1)) + 1 := by
  have h1 := (cohCode_mem (i := i) (N := N) (by omega) hj).2
  rw [h] at h1
  have hne : i / 2 ^ e ≠ j / 2 ^ e := by
    intro he
    have h2 : cohCode i j ≤ e := Nat.sInf_le he
    omega
  have hle : i / 2 ^ e ≤ j / 2 ^ e := Nat.div_le_div_right hij
  have e1 : i / 2 ^ (e + 1) = i / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : j / 2 ^ (e + 1) = j / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [e1, e2] at h1
  rw [e1]
  omega

end Cohorts

/-! ### Floor logarithm to base `3/2` -/

section BallLogs

def flog32 (c : ℕ) : ℕ := ⌊Real.logb (3 / 2) (c : ℝ)⌋₊

theorem flog32_mono {c c' : ℕ} (h : c ≤ c') : flog32 c ≤ flog32 c' := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · have : flog32 c = 0 := by
      rw [h0]
      simp [flog32]
    omega
  · have hc : (0 : ℝ) < c := by exact_mod_cast h0
    exact Nat.floor_le_floor
      (Real.logb_le_logb_of_le (by norm_num) hc (by exact_mod_cast h))

theorem flog32_lt {c N : ℕ} (hc : 1 ≤ c) (h : (c : ℝ) < (3 / 2 : ℝ) ^ N) : flog32 c < N := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : Real.logb (3 / 2) (c : ℝ) < N := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hc', Real.rpow_natCast]
    exact h
  exact (Nat.floor_lt (Real.logb_nonneg (by norm_num) hc1)).mpr h1

theorem flog32_spec {c : ℕ} (hc : 1 ≤ c) :
    (3 / 2 : ℝ) ^ flog32 c ≤ c ∧ (c : ℝ) < (3 / 2 : ℝ) ^ (flog32 c + 1) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h0 : 0 ≤ Real.logb (3 / 2) (c : ℝ) := Real.logb_nonneg (by norm_num) hc1
  constructor
  · have h1 : ((flog32 c : ℕ) : ℝ) ≤ Real.logb (3 / 2) (c : ℝ) := Nat.floor_le h0
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc', Real.rpow_natCast] at h1
    exact h1
  · have h1 : Real.logb (3 / 2) (c : ℝ) < ((flog32 c + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hc', Real.rpow_natCast] at h1
    exact h1

/-- A nondecreasing sequence below `N - 1` repeats a value before `N`. -/
theorem exists_repeat {k : ℕ → ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hk : ∀ l, 1 ≤ l → l < N → k l ≤ k (l + 1)) (hb : k N < N - 1) :
    ∃ l, 1 ≤ l ∧ l < N ∧ k l = k (l + 1) := by
  by_contra hno
  have key : ∀ l, 1 ≤ l → l ≤ N → l - 1 ≤ k l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; omega
    | succ l hl ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hk l hl (by omega)
      have h3 : k l ≠ k (l + 1) := fun he => hno ⟨l, hl, by omega, he⟩
      omega
  have h := key N (by omega) le_rfl
  omega

end BallLogs

/-! ### The selected data of one vertex -/

section Data

variable {τ : Type*} (p : PathData τ) (v : ℕ) (s0 : ℤ)

/-- Present vertices at time `n`, i.e. at depth `s₀ + n`. -/
def pres (n : ℕ) : Finset ℕ := Icc 1 (p.size (s0 + n))

/-- Primary scores. -/
def score1 (ρ n w : ℕ) : ℤ := (p.D ρ w : ℤ) - ⌊p.d (s0 + n) (p.tag w) (p.tag v) / p.b1⌋

/-- First marked primary round, score, winner. -/
def prim (n : ℕ) : Option (ℕ × ℤ × ℕ) :=
  pickFirst (table (pres p s0) (score1 p v s0) p.d0 n)

/-- The cohort code for the current primary winner. -/
def coh (n : ℕ) : ℕ :=
  match prim p v s0 n with
  | none => 0
  | some x => cohCode x.2.2 (p.size (s0 + n))

/-- The frozen context determined by primary data and cohort; the entries `n`, `hround`,
`g2`, `a` are not used by the profiles and metrics. -/
def ctx (x : Option (ℕ × ℤ × ℕ)) (c l : ℕ) : GroupData :=
  let y : ℕ × ℤ × ℕ := x.getD (0, 0, 0)
  { col := { round := y.1, g := y.2.1, level := if c = 0 then none else some (c - 1),
             l := l, n := 0, hround := 0, g2 := 0 }
    z := y.2.2
    a := 0
    block := if c = 0 then 0 else y.2.2 / 2 ^ c }

/-- Floor logarithms of the ball cardinalities in a context. -/
def ballLog (x : Option (ℕ × ℤ × ℕ)) (c n l : ℕ) : ℕ :=
  flog32 (ball p (ctx x c 0) l (p.R l) v (s0 + n)).card

/-- The least `l < d₀` with equal logarithms, and the common value. -/
def leastL (N : ℕ) (k : ℕ → ℕ) : ℕ × ℕ :=
  if h : ∃ l, 1 ≤ l ∧ l < N ∧ k l = k (l + 1) then (Nat.find h, k (Nat.find h)) else (1, 0)

def selL (n : ℕ) : ℕ × ℕ := leastL p.d0 (ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n)

/-- High scores in a context with selected `l`. -/
def score2 (x : Option (ℕ × ℤ × ℕ)) (c l : ℕ) (ρ _n w : ℕ) : ℤ :=
  (p.E ρ w : ℤ) - ⌊dm p (ctx x c 0) (l + 1) (p.tag w) (p.tag v) / p.b2⌋

/-- First marked high round, score, winner. -/
def high (n : ℕ) : Option (ℕ × ℤ × ℕ) :=
  pickFirst (table (pres p s0)
    (score2 p v (prim p v s0 n) (coh p v s0 n) (selL p v s0 n).1) p.d0 n)

/-- All selected data. -/
def data (n : ℕ) :
    ((Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ)) × Option (ℕ × ℤ × ℕ) :=
  (((prim p v s0 n, coh p v s0 n), selL p v s0 n), high p v s0 n)

variable {p v s0}

theorem pres_mono {s t : ℕ} (h : s ≤ t) : pres p s0 s ⊆ pres p s0 t := by
  have h1 : s0 + (s : ℤ) ≤ s0 + (t : ℤ) := by
    have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast h
    linarith
  intro w hw
  unfold pres at hw ⊢
  exact mem_of_le h1 hw

theorem leastL_lt {N : ℕ} (hN : 2 ≤ N) (k : ℕ → ℕ) :
    1 ≤ (leastL N k).1 ∧ (leastL N k).1 < N := by
  unfold leastL
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1⟩
  · exact ⟨le_rfl, by show 1 < N; omega⟩

/-- The range of a marked score: the vertex itself is a competitor. -/
theorem win_range {sc : ℕ → ℕ → ℕ → ℤ} {P : ℕ → Finset ℕ} {N : ℕ} {ρ : ℕ} {g : ℤ} {w s : ℕ}
    (hv : v ∈ P s) (h0 : 0 ≤ sc ρ s v) (hle : ∀ x, sc ρ s x ≤ N) (h : Win P sc ρ g w s) :
    0 ≤ g ∧ g ≤ N := by
  obtain ⟨_, h2, h3⟩ := h
  refine ⟨?_, h2 ▸ hle w⟩
  by_cases e : v = w
  · rw [e, h2] at h0
    exact h0
  · have := h3 v hv e
    omega

theorem score1_mono (ρ : ℕ) {s t : ℕ} (h : s ≤ t) (w : ℕ) :
    score1 p v s0 ρ s w ≤ score1 p v s0 ρ t w := by
  have h1 : s0 + (s : ℤ) ≤ s0 + (t : ℤ) := by
    have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast h
    linarith
  have h2 := div_le_div_of_nonneg_right (p.d_anti _ _ (p.tag w) (p.tag v) h1) (b1_pos (p := p)).le
  have h3 := Int.floor_le_floor h2
  unfold score1
  linarith

theorem score1_self (ρ n : ℕ) : 0 ≤ score1 p v s0 ρ n v := by
  unfold score1
  rw [p.d_self, zero_div, Int.floor_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem score1_le (ρ n x : ℕ) : score1 p v s0 ρ n x ≤ (p.d0 : ℤ) := by
  have h1 : 0 ≤ ⌊p.d (s0 + n) (p.tag x) (p.tag v) / p.b1⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (p.d_nonneg _ _ _) b1_pos.le)
  have h2 : (p.D ρ x : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.D_le ρ x
  unfold score1
  linarith

theorem score2_self (x : Option (ℕ × ℤ × ℕ)) (c l ρ n : ℕ) : 0 ≤ score2 p v x c l ρ n v := by
  unfold score2
  rw [dm_self, zero_div, Int.floor_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem score2_le (x : Option (ℕ × ℤ × ℕ)) (c : ℕ) {l : ℕ} (hl : l + 1 ≤ p.d0) (ρ n y : ℕ) :
    score2 p v x c l ρ n y ≤ (p.d0 : ℤ) := by
  have h1 : 0 ≤ ⌊dm p (ctx x c 0) (l + 1) (p.tag y) (p.tag v) / p.b2⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (dm_nonneg hl _ _) b2_pos.le)
  have h2 : (p.E ρ y : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.E_le ρ y
  unfold score2
  linarith

variable (hv : v ∈ pres p s0 0)
  -- `d₀` exceeds the range of the ball logarithms; it follows from `d₀ ≥ 1000 log(2D)`
  (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2))

include hsize in
theorem size_lt_two_pow (s : ℤ) : p.size s < 2 ^ p.d0 := by
  have h1 : (3 / 2 : ℝ) ^ (p.d0 - 2) ≤ 2 ^ (p.d0 - 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (2 : ℝ) ^ (p.d0 - 2) ≤ 2 ^ p.d0 := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h3 := (hsize s).trans_le (h1.trans h2)
  exact_mod_cast h3

include hv in
/-- Primary data: at most `2 d₀ (d₀+1)` changes. -/
theorem prim_changes (b : ℕ) : ch (prim p v s0) 0 b ≤ (p.d0 * (p.d0 + 1)) * 2 :=
  ch_table pickFirst p.d0 p.d0 (fun _ _ _ h _ => pres_mono h)
    (fun ρ _ _ w _ h _ _ => score1_mono ρ h w)
    (fun ρ _ _ s _ _ hw => win_range (pres_mono (Nat.zero_le s) hv) (score1_self ρ s)
      (score1_le ρ s) hw)

include hsize in
/-- Within one primary episode there are at most `d₀` cohort changes. -/
theorem coh_changes {s t : ℕ} (hst : s ≤ t)
    (hc : ∀ u, s ≤ u → u ≤ t → prim p v s0 u = prim p v s0 s) :
    ch (coh p v s0) s t ≤ p.d0 := by
  have hval : ∀ u, s ≤ u → u ≤ t → ∀ ρ g z, prim p v s0 s = some (ρ, g, z) →
      coh p v s0 u = cohCode z (p.size (s0 + u)) ∧ z ≤ p.size (s0 + u) := by
    intro u h1 h2 ρ g z hz
    have hu := (hc u h1 h2).trans hz
    refine ⟨by unfold coh; simp only [hu], ?_⟩
    have hw := (pickFirst_spec hu).2.1
    exact (mem_Icc.mp hw).2
  rcases hprim : prim p v s0 s with _ | ⟨ρ, g, z⟩
  · have h : ch (coh p v s0) s t = 0 := by
      refine ch_eq_zero fun u h1 h2 => ?_
      have e1 := (hc u h1 h2.le).trans hprim
      have e2 := (hc (u + 1) (by omega) h2).trans hprim
      unfold coh
      simp only [e1, e2]
    omega
  · refine ch_mono_bound hst (fun u h1 h2 => ?_) ?_
    · obtain ⟨e1, z1⟩ := hval u h1 h2.le ρ g z hprim
      obtain ⟨e2, _⟩ := hval (u + 1) (by omega) h2 ρ g z hprim
      rw [e1, e2]
      refine cohCode_mono z1 (p.size_mono ?_) (size_lt_two_pow hsize _)
      push_cast
      linarith
    · obtain ⟨e1, z1⟩ := hval t hst le_rfl ρ g z hprim
      rw [e1]
      have h := size_lt_two_pow hsize (s0 + t)
      exact (cohCode_mem (lt_of_le_of_lt z1 h) h).1

theorem ball_mono (G : GroupData) (l : ℕ) (r : ℝ) {s t : ℤ} (h : s ≤ t) :
    ball p G l r v s ⊆ ball p G l r v t := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_of_le h h1, h2⟩

include hv hsize in
/-- Every ball contains `v`, so its cardinality is in the range of the logarithm. -/
theorem ball_card (G : GroupData) (l : ℕ) (n : ℕ) :
    1 ≤ (ball p G l (p.R l) v (s0 + n)).card ∧
      ((ball p G l (p.R l) v (s0 + n)).card : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2) := by
  constructor
  · refine card_pos.mpr ⟨v, mem_filter.mpr ⟨pres_mono (Nat.zero_le n) hv, ?_⟩⟩
    rw [dm_self]
    have h0 := d0_pos (p := p)
    have hb := b2_pos (p := p)
    unfold PathData.R
    positivity
  · refine lt_of_le_of_lt ?_ (hsize (s0 + n))
    have h1 : (ball p G l (p.R l) v (s0 + n)).card ≤ p.size (s0 + n) := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h1

include hv hsize in
/-- Within one cohort the selected `(l,n)` changes at most `d₀²` times. -/
theorem selL_changes {s t : ℕ} (hst : s ≤ t)
    (hc : ∀ u, s ≤ u → u ≤ t → (prim p v s0 u, coh p v s0 u) = (prim p v s0 s, coh p v s0 s)) :
    ch (selL p v s0) s t ≤ p.d0 * p.d0 := by
  set x := prim p v s0 s
  set c := coh p v s0 s
  have hsel : ∀ u, s ≤ u → u ≤ t → selL p v s0 u = leastL p.d0 (ballLog p v s0 x c u) := by
    intro u h1 h2
    have h := hc u h1 h2
    have e1 : prim p v s0 u = x := congrArg Prod.fst h
    have e2 : coh p v s0 u = c := congrArg Prod.snd h
    unfold selL
    rw [e1, e2]
  suffices hmain : (∀ u, s ≤ u → u < t → (∀ l ∈ Icc 1 p.d0,
      ballLog p v s0 x c u l = ballLog p v s0 x c (u + 1) l) →
        selL p v s0 u = selL p v s0 (u + 1)) ∧
      ∀ l ∈ Icc 1 p.d0, ch (fun u => ballLog p v s0 x c u l) s t ≤ p.d0 by
    have h := ch_family (Icc 1 p.d0) (fun l u => ballLog p v s0 x c u l) (selL p v s0)
      (a := s) (b := t) (B := p.d0) hmain.1 hmain.2
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  constructor
  · intro u h1 h2 hall
    rw [hsel u h1 h2.le, hsel (u + 1) (by omega) h2]
    -- `leastL` only looks at the indices `1, ..., d₀`
    have heq : ∀ l, 1 ≤ l → l ≤ p.d0 → ballLog p v s0 x c u l = ballLog p v s0 x c (u + 1) l :=
      fun l h3 h4 => hall l (mem_Icc.mpr ⟨h3, h4⟩)
    have hpred : (fun l => 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c u l = ballLog p v s0 x c u (l + 1)) =
        fun l => 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
      funext l
      refine propext ⟨fun h3 => ⟨h3.1, h3.2.1, ?_⟩, fun h3 => ⟨h3.1, h3.2.1, ?_⟩⟩
      · rw [← heq l h3.1 h3.2.1.le, ← heq (l + 1) (by omega) h3.2.1]
        exact h3.2.2
      · rw [heq l h3.1 h3.2.1.le, heq (l + 1) (by omega) h3.2.1]
        exact h3.2.2
    unfold leastL
    by_cases hex : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c u l = ballLog p v s0 x c u (l + 1)
    · have hex' : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
          ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
        obtain ⟨l, hl⟩ := hex
        exact ⟨l, (congrFun hpred l).mp hl⟩
      have efind : Nat.find hex = Nat.find hex' := by
        refine le_antisymm ?_ ?_
        · exact Nat.find_min' hex ((congrFun hpred _).mpr (Nat.find_spec hex'))
        · exact Nat.find_min' hex' ((congrFun hpred _).mp (Nat.find_spec hex))
      rw [dif_pos hex, dif_pos hex', ← efind,
        heq (Nat.find hex) (Nat.find_spec hex).1 (Nat.find_spec hex).2.1.le]
    · have hex' : ¬ ∃ l, 1 ≤ l ∧ l < p.d0 ∧
          ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
        rintro ⟨l, hl⟩
        exact hex ⟨l, (congrFun hpred l).mpr hl⟩
      rw [dif_neg hex, dif_neg hex']
  · intro l _
    refine ch_mono_bound hst (fun u _ _ => ?_) ?_
    · refine flog32_mono (card_le_card (ball_mono _ _ _ ?_))
      push_cast
      linarith
    · obtain ⟨h1, h2⟩ := ball_card hv hsize (ctx x c 0) l t
      have h3 := flog32_lt h1 h2
      show flog32 _ ≤ p.d0
      omega

include hv in
/-- Within one ball epoch the high metric is fixed; at most `2 d₀ (d₀+1)` changes. -/
theorem high_changes {s t : ℕ}
    (hc : ∀ u, s ≤ u → u ≤ t →
      ((prim p v s0 u, coh p v s0 u), selL p v s0 u) =
        ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) :
    ch (high p v s0) s t ≤ (p.d0 * (p.d0 + 1)) * 2 := by
  set x := prim p v s0 s
  set c := coh p v s0 s
  set l := (selL p v s0 s).1 with hl
  have hd : 2 ≤ p.d0 := le_trans (by norm_num) p.d0_large
  have hl1 : l + 1 ≤ p.d0 := (leastL_lt hd _).2
  have hval : ∀ u, s ≤ u → u ≤ t →
      high p v s0 u = pickFirst (table (pres p s0) (score2 p v x c l) p.d0 u) := by
    intro u h1 h2
    have h := hc u h1 h2
    have e1 : prim p v s0 u = x := congrArg (fun y => y.1.1) h
    have e2 : coh p v s0 u = c := congrArg (fun y => y.1.2) h
    have e3 : (selL p v s0 u).1 = l := congrArg (fun y => y.2.1) h
    unfold high
    rw [e1, e2, e3]
  have hbound := ch_table (P := pres p s0) (sc := score2 p v x c l) (a := s) (b := t)
    pickFirst p.d0 p.d0 (fun _ _ _ h _ => pres_mono h) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun ρ _ _ u _ _ hw => win_range (pres_mono (Nat.zero_le u) hv) (score2_self x c l ρ u)
      (score2_le x c hl1 ρ u) hw)
  refine le_trans (le_of_eq ?_) hbound
  unfold ch
  congr 1
  ext u
  refine mem_filter_dec.trans (Iff.trans ?_ mem_filter_dec.symm)
  refine and_congr_right fun hu => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hu
  rw [hval u h1 h2.le, hval (u + 1) (by omega) h2]

/-- The arithmetic behind `d₀^8`. -/
theorem budget_arith {d : ℕ} (hd : 36 ≤ d) :
    ((((d * (d + 1)) * 2 + 1) * (d + 1)) * (d * d + 1)) * ((d * (d + 1)) * 2 + 1) ≤ d ^ 8 := by
  have h1 : (d * (d + 1)) * 2 + 1 ≤ 3 * (d * d) := by nlinarith
  have h2 : d + 1 ≤ 2 * d := by omega
  have h3 : d * d + 1 ≤ 2 * (d * d) := by nlinarith
  calc ((((d * (d + 1)) * 2 + 1) * (d + 1)) * (d * d + 1)) * ((d * (d + 1)) * 2 + 1)
      ≤ (((3 * (d * d)) * (2 * d)) * (2 * (d * d))) * (3 * (d * d)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h1
    _ = 36 * d ^ 7 := by ring
    _ ≤ d * d ^ 7 := Nat.mul_le_mul_right _ hd
    _ = d ^ 8 := by ring

include hv hsize in
/-- **Lemma 6.3, change bound.**  All selected data of a vertex, both winning identities
included, change at most `d₀^8` times on a path. -/
theorem data_changes (hd : 36 ≤ p.d0) (b : ℕ) : ch (data p v s0) 0 b + 1 ≤ p.d0 ^ 8 := by
  have c1 : ch (fun s => (prim p v s0 s, coh p v s0 s)) 0 b + 1 ≤
      ((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) :=
    ch_pair (prim p v s0) (coh p v s0) 0 p.d0 _ b (Nat.zero_le b) (prim_changes hv b)
      fun s t _ hst _ hc => coh_changes hsize hst hc
  obtain ⟨X, hX⟩ : ∃ X, X + 1 = ((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) :=
    ⟨((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) - 1,
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have c2 : ch (fun s => ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) 0 b + 1 ≤
      (X + 1) * (p.d0 * p.d0 + 1) :=
    ch_pair (fun s => (prim p v s0 s, coh p v s0 s)) (selL p v s0) 0 (p.d0 * p.d0) X b
      (Nat.zero_le b) (by omega) fun s t _ hst _ hc => selL_changes hv hsize hst hc
  obtain ⟨Y, hY⟩ : ∃ Y, Y + 1 = (X + 1) * (p.d0 * p.d0 + 1) :=
    ⟨(X + 1) * (p.d0 * p.d0 + 1) - 1,
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have c3 : ch (data p v s0) 0 b + 1 ≤ (Y + 1) * ((p.d0 * (p.d0 + 1)) * 2 + 1) :=
    ch_pair (fun s => ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) (high p v s0) 0
      ((p.d0 * (p.d0 + 1)) * 2) Y b (Nat.zero_le b) (by omega)
      fun s t _ _ _ hc => high_changes hv hc
  rw [hY, hX] at c3
  exact c3.trans (budget_arith hd)

/-! ### Colours -/

variable (p v s0)

/-- One metadata digit in base `d₀ + 2`; the value `d₀ + 1` is the placeholder. -/
def digit (y : ℕ) : ℕ := min y (p.d0 + 1)

/-- The seven metadata coordinates: primary round and score, cohort level, `l`, `n`,
high round and high score. -/
def metaDigits (n : ℕ) : List ℕ :=
  [match prim p v s0 n with | none => p.d0 + 1 | some x => digit p x.1,
   match prim p v s0 n with | none => p.d0 + 1 | some x => digit p x.2.1.toNat,
   digit p (coh p v s0 n), digit p (selL p v s0 n).1, digit p (selL p v s0 n).2,
   match high p v s0 n with | none => p.d0 + 1 | some x => digit p x.1,
   match high p v s0 n with | none => p.d0 + 1 | some x => digit p x.2.1.toNat]

def metaCode (n : ℕ) : ℕ := Nat.ofDigits (p.d0 + 2) (metaDigits p v s0 n)

/-- The change counter comes first, the metadata second. -/
def colour (n : ℕ) : ℕ :=
  (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 + metaCode p v s0 n

variable {p v s0}

theorem digit_lt (y : ℕ) : digit p y < p.d0 + 2 := by
  unfold digit
  omega

theorem metaDigits_lt (n : ℕ) : ∀ y ∈ metaDigits p v s0 n, y < p.d0 + 2 := by
  have hp : p.d0 + 1 < p.d0 + 2 := Nat.lt_succ_self _
  intro y hy
  unfold metaDigits at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · split
    · exact hp
    · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _
  · exact digit_lt _
  · exact digit_lt _
  · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _

theorem metaCode_lt (n : ℕ) : metaCode p v s0 n < (p.d0 + 2) ^ 7 :=
  Nat.ofDigits_lt_base_pow_length (by omega) (metaDigits_lt n)

/-- The metadata are a function of the data. -/
theorem metaCode_congr {n n' : ℕ} (h : data p v s0 n = data p v s0 n') :
    metaCode p v s0 n = metaCode p v s0 n' := by
  have e1 : prim p v s0 n = prim p v s0 n' := congrArg (fun y => y.1.1.1) h
  have e2 : coh p v s0 n = coh p v s0 n' := congrArg (fun y => y.1.1.2) h
  have e3 : selL p v s0 n = selL p v s0 n' := congrArg (fun y => y.1.2) h
  have e4 : high p v s0 n = high p v s0 n' := congrArg (fun y => y.2) h
  unfold metaCode metaDigits
  rw [e1, e2, e3, e4]

include hv hsize in
/-- **Lemma 6.3, monotonicity.**  The colour of a vertex is nonincreasing along a path. -/
theorem colour_antitone (hd : 36 ≤ p.d0) : Antitone (colour p v s0) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := ch_split (data p v s0) (Nat.zero_le n) (Nat.le_succ n)
  have h2 := data_changes hv hsize hd (n + 1)
  have h1' : ch (data p v s0) 0 (n + 1) =
      ch (data p v s0) 0 n + ch (data p v s0) n (n + 1) := h1
  unfold colour
  by_cases h : data p v s0 n = data p v s0 (n + 1)
  · have h3 : ch (data p v s0) n (n + 1) = 0 := ch_eq_zero fun s h4 h5 => by
      have e : s = n := by omega
      rw [e]
      exact h
    rw [h1', h3, add_zero, metaCode_congr h]
  · have h3 : ch (data p v s0) n (n + 1) ≠ 0 := fun h0 =>
      h (no_change h0 le_rfl (Nat.lt_succ_self n))
    have h4 := ch_succ_le (data p v s0) n
    have h5 : ch (data p v s0) 0 (n + 1) = ch (data p v s0) 0 n + 1 := by omega
    obtain ⟨u, hu⟩ : ∃ u, p.d0 ^ 8 - ch (data p v s0) 0 n = u + 1 :=
      ⟨p.d0 ^ 8 - ch (data p v s0) 0 n - 1, by omega⟩
    have hu' : p.d0 ^ 8 - ch (data p v s0) 0 (n + 1) = u := by omega
    have h6 := metaCode_lt (p := p) (v := v) (s0 := s0) (n + 1)
    rw [hu, hu', Nat.add_mul, Nat.one_mul]
    omega

/-- **Lemma 6.3, number of colours.**  All colours are below `L = d₀^30`. -/
theorem colour_lt (hd : 36 ≤ p.d0) (n : ℕ) : colour p v s0 n < p.d0 ^ 30 := by
  have h1 := metaCode_lt (p := p) (v := v) (s0 := s0) n
  have h2 : (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 ≤ p.d0 ^ 8 * (p.d0 + 2) ^ 7 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h3 : p.d0 + 2 ≤ p.d0 * p.d0 := by nlinarith
  have h4 : (p.d0 + 2) ^ 7 ≤ (p.d0 * p.d0) ^ 7 := Nat.pow_le_pow_left h3 7
  have h5 : 1 ≤ p.d0 ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h6 : p.d0 ^ 8 + 1 ≤ p.d0 * p.d0 ^ 8 := by
    have h7 := Nat.mul_le_mul_right (p.d0 ^ 8) hd
    omega
  unfold colour
  calc (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 + metaCode p v s0 n
      < p.d0 ^ 8 * (p.d0 + 2) ^ 7 + (p.d0 + 2) ^ 7 := by omega
    _ = (p.d0 ^ 8 + 1) * (p.d0 + 2) ^ 7 := by ring
    _ ≤ (p.d0 * p.d0 ^ 8) * (p.d0 * p.d0) ^ 7 := Nat.mul_le_mul h6 h4
    _ = p.d0 ^ 23 := by ring
    _ ≤ p.d0 ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Equal colours have equal metadata, for any two vertices and times. -/
theorem colour_metadata {v' : ℕ} {s0' : ℤ} {n n' : ℕ}
    (h : colour p v s0 n = colour p v' s0' n') :
    metaDigits p v s0 n = metaDigits p v' s0' n' := by
  have h1 := metaCode_lt (p := p) (v := v) (s0 := s0) n
  have h2 := metaCode_lt (p := p) (v := v') (s0 := s0') n'
  have h3 : colour p v s0 n % (p.d0 + 2) ^ 7 = metaCode p v s0 n := by
    unfold colour
    rw [Nat.mul_add_mod_of_lt h1]
  have h4 : colour p v' s0' n' % (p.d0 + 2) ^ 7 = metaCode p v' s0' n' := by
    unfold colour
    rw [Nat.mul_add_mod_of_lt h2]
  have h5 : metaCode p v s0 n = metaCode p v' s0' n' := by rw [← h3, ← h4, h]
  exact Nat.ofDigits_inj_of_len_eq (by omega) rfl (metaDigits_lt n) (metaDigits_lt n') h5

/-! ### The groups produced by the construction -/

variable (p v s0)

/-- The group assigned to `v` when both markings succeed. -/
def groupOf (n : ℕ) : GroupData :=
  let x := prim p v s0 n
  let c := coh p v s0 n
  let y : ℕ × ℤ × ℕ := (high p v s0 n).getD (0, 0, 0)
  { col := { round := (ctx x c 0).col.round, g := (ctx x c 0).col.g,
             level := (ctx x c 0).col.level, l := (selL p v s0 n).1, n := (selL p v s0 n).2,
             hround := y.1, g2 := y.2.1 }
    z := (ctx x c 0).z
    a := y.2.2
    block := (ctx x c 0).block }

variable {p v s0}

/-- The metrics only depend on the frozen context. -/
theorem dm_groupOf (n : ℕ) :
    dm p (groupOf p v s0 n) = dm p (ctx (prim p v s0 n) (coh p v s0 n) 0) := rfl

theorem ball_groupOf (n l : ℕ) (r : ℝ) (u : ℕ) (s : ℤ) :
    ball p (groupOf p v s0 n) l r u s =
      ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) l r u s := by
  unfold ball
  rw [dm_groupOf]

include hv hsize in
/-- A least `l` exists: the paper's pigeonhole for the nested balls. -/
theorem selL_spec (n : ℕ) :
    1 ≤ (selL p v s0 n).1 ∧ (selL p v s0 n).1 < p.d0 ∧
      ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n (selL p v s0 n).1 = (selL p v s0 n).2 ∧
      ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n ((selL p v s0 n).1 + 1) =
        (selL p v s0 n).2 := by
  set x := prim p v s0 n
  set c := coh p v s0 n
  have hd : 10 ≤ p.d0 := p.d0_large
  have hex : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
      ballLog p v s0 x c n l = ballLog p v s0 x c n (l + 1) := by
    refine exists_repeat (k := ballLog p v s0 x c n) (by omega) (fun l _ hl => ?_) ?_
    · refine flog32_mono (card_le_card fun w hw => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨h1, (dm_succ_le hl _ _).trans (h2.trans ?_)⟩
      have h3 : 0 ≤ 10 * ((p.d0 : ℝ) + 1) * p.b2 := by
        have h4 := b2_pos (p := p)
        positivity
      rw [R_succ]
      linarith
    · obtain ⟨h1, h2⟩ := ball_card hv hsize (ctx x c 0) p.d0 n
      have h3 := flog32_lt h1 h2
      show flog32 _ < p.d0 - 1
      omega
  have e : selL p v s0 n = (Nat.find hex, ballLog p v s0 x c n (Nat.find hex)) := by
    unfold selL leastL
    exact dif_pos hex
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  rw [e]
  exact ⟨h1, h2, rfl, h3.symm⟩

include hv hsize in
/-- **The construction of Section 6.2 yields central vertices.**  Whenever a primary and a
high round are marked, `v` is an actual use of `groupOf`; hence `mask_inclusion`,
`mask_neighbor_closure` and `mask_separation` (Lemma 6.4) apply to these groups. -/
theorem central_of_data {n : ℕ} (h1 : prim p v s0 n ≠ none) (h2 : high p v s0 n ≠ none) :
    Central p (groupOf p v s0 n) (s0 + n) v := by
  obtain ⟨⟨ρ, g, z⟩, hx⟩ := Option.ne_none_iff_exists'.mp h1
  obtain ⟨⟨ρ', g', a⟩, hy⟩ := Option.ne_none_iff_exists'.mp h2
  obtain ⟨_, x1, x2, x3⟩ := pickFirst_spec hx
  obtain ⟨_, y1, y2, y3⟩ := pickFirst_spec hy
  have hvn := pres_mono (p := p) (s0 := s0) (Nat.zero_le n) hv
  obtain ⟨l1, l2, l3, l4⟩ := selL_spec hv hsize n
  have hcoh : coh p v s0 n = cohCode z (p.size (s0 + n)) := by
    unfold coh
    simp only [hx]
  have hzle : z ≤ p.size (s0 + n) := (mem_Icc.mp x1).2
  have hsz := size_lt_two_pow hsize (s0 + n)
  have hz : (groupOf p v s0 n).z = z := by
    show ((prim p v s0 n).getD (0, 0, 0)).2.2 = z
    simp only [hx, Option.getD_some]
  have hround : (groupOf p v s0 n).col.round = ρ := by
    show ((prim p v s0 n).getD (0, 0, 0)).1 = ρ
    simp only [hx, Option.getD_some]
  have hgg : (groupOf p v s0 n).col.g = g := by
    show ((prim p v s0 n).getD (0, 0, 0)).2.1 = g
    simp only [hx, Option.getD_some]
  have ha : (groupOf p v s0 n).a = a := by
    show ((high p v s0 n).getD (0, 0, 0)).2.2 = a
    simp only [hy, Option.getD_some]
  have hhr : (groupOf p v s0 n).col.hround = ρ' := by
    show ((high p v s0 n).getD (0, 0, 0)).1 = ρ'
    simp only [hy, Option.getD_some]
  have hg2 : (groupOf p v s0 n).col.g2 = g' := by
    show ((high p v s0 n).getD (0, 0, 0)).2.1 = g'
    simp only [hy, Option.getD_some]
  have hblock : (groupOf p v s0 n).block =
      if coh p v s0 n = 0 then 0 else z / 2 ^ coh p v s0 n := by
    show (if coh p v s0 n = 0 then 0 else
      ((prim p v s0 n).getD (0, 0, 0)).2.2 / 2 ^ coh p v s0 n) = _
    simp only [hx, Option.getD_some]
  have hlevel : (groupOf p v s0 n).col.level =
      if coh p v s0 n = 0 then none else some (coh p v s0 n - 1) := rfl
  obtain ⟨b1, _⟩ := ball_card hv hsize (ctx (prim p v s0 n) (coh p v s0 n) 0) (selL p v s0 n).1 n
  obtain ⟨b2, _⟩ :=
    ball_card hv hsize (ctx (prim p v s0 n) (coh p v s0 n) 0) ((selL p v s0 n).1 + 1) n
  refine
    { v_mem := hvn
      z_mem := by rw [hz]; exact x1
      a_mem := by rw [ha]; exact y1
      z_score := by rw [hz, hround, hgg]; exact x2
      z_gap := fun w hw hwz => by
        rw [hz] at hwz
        rw [hround, hgg]
        exact x3 w hw hwz
      cohort := ?_
      l_pos := l1
      l_lt := l2
      low_ge := ?_
      high_lt := ?_
      a_score := by rw [ha, hhr, hg2, dm_groupOf]; exact y2
      a_gap := fun w hw hwa => by
        rw [ha] at hwa
        rw [hhr, hg2, dm_groupOf]
        exact y3 w hw hwa }
  · by_cases h0 : coh p v s0 n = 0
    · rw [hlevel, if_pos h0]
      show p.size (s0 + n) = (groupOf p v s0 n).z ∧ (groupOf p v s0 n).block = 0
      rw [hz, hblock, if_pos h0]
      exact ⟨cohCode_zero (by omega) hsz (hcoh.symm.trans h0), rfl⟩
    · obtain ⟨e, he⟩ : ∃ e, coh p v s0 n = e + 1 := ⟨coh p v s0 n - 1, by omega⟩
      rw [hlevel, if_neg h0, he, Nat.add_sub_cancel]
      show (groupOf p v s0 n).z / 2 ^ e = 2 * (groupOf p v s0 n).block ∧
        p.size (s0 + n) / 2 ^ e = 2 * (groupOf p v s0 n).block + 1
      rw [hz, hblock, if_neg h0, he]
      exact cohCode_succ hzle hsz (hcoh.symm.trans he)
  · have h := (flog32_spec b1).1
    have e : flog32 (ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) (selL p v s0 n).1
        (p.R (selL p v s0 n).1) v (s0 + n)).card = (selL p v s0 n).2 := l3
    rw [e] at h
    rw [ball_groupOf]
    exact h
  · have h := (flog32_spec b2).2
    have e : flog32 (ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) ((selL p v s0 n).1 + 1)
        (p.R ((selL p v s0 n).1 + 1)) v (s0 + n)).card = (selL p v s0 n).2 := l4
    rw [e] at h
    rw [ball_groupOf]
    exact h

end Data

end

end TrilinearHilbert.Manuscript.Mask

/-!
# Lemma 6.3 of the manuscript, probabilistic part (p. 43)

Everything takes place on finite weighted sample spaces, so no abstract probability is used.

* `wt d` is the law of a geometric delay truncated to `[0,d]`.
* `marked_prob`: a fixed situation is marked with probability at least `1/64`
  (raise the delay of a canonical winner by five).
* `rounds_fail`: `r` independent rounds all fail with probability at most `(63/64)^r`.
* `ch_image`: a path meets at most (number of changes)+1 different situations.
* `vertex_fail`, `path_fail`: the union bound along one spatial path.
* `epsD_small`: the resulting bound tends to zero with `D`, for `d₀ ≥ 1000 log (2D)`.
* `exists_good_arrays`: averaging over the root gives fixed arrays with small failure set.
* `first_failure_length`: disjoint first-failure cells have small total length.
-/

namespace TrilinearHilbert.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-! ### Weighted finite probability -/

section Weighted

variable {α β ι : Type*}

/-- Weight of an event. -/
def pr (Om : Finset α) (W : α → ℝ) (E : α → Prop) : ℝ := ∑ x ∈ Om.filter E, W x

/-- `pr` does not depend on the decidability instance used for the event. -/
theorem pr_dec (Om : Finset α) (W : α → ℝ) (E : α → Prop) [h : DecidablePred E] :
    pr Om W E = ∑ x ∈ @Finset.filter α E h Om, W x := by
  unfold pr
  congr!

theorem pr_mono {Om : Finset α} {W : α → ℝ} (hW : ∀ x ∈ Om, 0 ≤ W x) {E F : α → Prop}
    (h : ∀ x ∈ Om, E x → F x) : pr Om W E ≤ pr Om W F := by
  unfold pr
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h x h1 h2⟩
  · exact hW x (mem_filter.mp hx).1

theorem pr_union {Om : Finset α} {W : α → ℝ} (hW : ∀ x ∈ Om, 0 ≤ W x) (I : Finset ι)
    (E : ι → α → Prop) : pr Om W (fun x => ∃ i ∈ I, E i x) ≤ ∑ i ∈ I, pr Om W (E i) := by
  have h1 : ∀ F : α → Prop, pr Om W F = ∑ x ∈ Om, if F x then W x else 0 := fun F => by
    unfold pr
    exact sum_filter F W
  have h2 : ∑ i ∈ I, pr Om W (E i) = ∑ x ∈ Om, ∑ i ∈ I, if E i x then W x else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => h1 (E i)
  rw [h1, h2]
  refine sum_le_sum fun x hx => ?_
  have hnn : ∀ i ∈ I, (0 : ℝ) ≤ if E i x then W x else 0 := by
    intro i _
    split_ifs
    · exact hW x hx
    · exact le_rfl
  by_cases h : ∃ i ∈ I, E i x
  · rw [if_pos h]
    obtain ⟨i, hi, hE⟩ := h
    have h3 := single_le_sum (f := fun i => if E i x then W x else 0) hnn hi
    have h4 : (if E i x then W x else 0) = W x := if_pos hE
    calc W x = (if E i x then W x else 0) := h4.symm
      _ ≤ _ := h3
  · rw [if_neg h]
    exact sum_nonneg hnn

theorem pr_compl {Om : Finset α} {W : α → ℝ} (h1 : ∑ x ∈ Om, W x = 1) (E : α → Prop) :
    pr Om W (fun x => ¬ E x) = 1 - pr Om W E := by
  have h := sum_filter_add_sum_filter_not Om E W
  rw [pr_dec Om W (fun x => ¬ E x), pr_dec Om W E]
  linarith

/-- Fubini for an event whose slices are all small. -/
theorem pr_prod_le {Om : Finset α} {Om' : Finset β} {W : α → ℝ} {W' : β → ℝ} {e : ℝ}
    (hW : ∀ x ∈ Om, 0 ≤ W x) (h1 : ∑ x ∈ Om, W x = 1) (B : α → β → Prop)
    (h : ∀ x ∈ Om, pr Om' W' (B x) ≤ e) :
    pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => B z.1 z.2) ≤ e := by
  have e1 : pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => B z.1 z.2) =
      ∑ x ∈ Om, W x * pr Om' W' (B x) := by
    unfold pr
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    show (if B x y then W x * W' y else 0) = W x * (if B x y then W' y else 0)
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [e1]
  calc ∑ x ∈ Om, W x * pr Om' W' (B x) ≤ ∑ x ∈ Om, W x * e :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hW x hx)
    _ = e := by rw [← sum_mul, h1, one_mul]

/-- An event of the first factor has its own weight. -/
theorem pr_prod_fst {Om : Finset α} {Om' : Finset β} {W : α → ℝ} {W' : β → ℝ}
    (h1 : ∑ y ∈ Om', W' y = 1) (A : α → Prop) :
    pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => A z.1) = pr Om W A := by
  unfold pr
  rw [sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  show ∑ y ∈ Om', (if A x then W x * W' y else 0) = if A x then W x else 0
  split_ifs
  · rw [← mul_sum, h1, mul_one]
  · exact sum_const_zero

end Weighted

/-! ### Truncated geometric delays -/

section Delays

/-- Law of `min(G,d)` for a geometric `G` with `P(G ≥ n) = 2^{-n}`. -/
def wt (d n : ℕ) : ℝ := if n < d then (1 / 2 : ℝ) ^ (n + 1) else (1 / 2 : ℝ) ^ d

theorem wt_pos (d n : ℕ) : 0 < wt d n := by
  unfold wt
  split_ifs <;> positivity

theorem half_sum (m : ℕ) : ∑ n ∈ range m, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => rw [range_zero, sum_empty, pow_zero, sub_self]
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem wt_sum_below {d m : ℕ} (h : m ≤ d) :
    ∑ n ∈ range m, wt d n = 1 - (1 / 2 : ℝ) ^ m := by
  rw [← half_sum m]
  refine sum_congr rfl fun n hn => ?_
  unfold wt
  exact if_pos (lt_of_lt_of_le (mem_range.mp hn) h)

theorem wt_sum (d : ℕ) : ∑ n ∈ range (d + 1), wt d n = 1 := by
  have h : wt d d = (1 / 2 : ℝ) ^ d := if_neg (lt_irrefl d)
  rw [sum_range_succ, wt_sum_below le_rfl, h]
  ring

/-- `P(delay ≥ m) = 2^{-m}` for `m ≤ d`. -/
theorem wt_tail {d m : ℕ} (h : m ≤ d) :
    ∑ n ∈ (range (d + 1)).filter (fun n => m ≤ n), wt d n = (1 / 2 : ℝ) ^ m := by
  have h1 := sum_filter_add_sum_filter_not (range (d + 1)) (fun n => m ≤ n) (wt d)
  have h2 : (range (d + 1)).filter (fun n => ¬ m ≤ n) = range m := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [h2, wt_sum_below h, wt_sum] at h1
  linarith

/-- Raising a delay by five costs a factor at most `2^5`. -/
theorem wt_raise {d n : ℕ} (h : n + 5 ≤ d) : wt d n / 32 ≤ wt d (n + 5) := by
  have h1 : wt d n = (1 / 2 : ℝ) ^ (n + 1) := if_pos (by omega)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  rcases Nat.lt_or_ge (n + 5) d with h2 | h2
  · have h3 : wt d (n + 5) = (1 / 2 : ℝ) ^ (n + 5 + 1) := if_pos h2
    have h4 : (1 / 2 : ℝ) ^ (n + 5 + 1) = (1 / 2) ^ (n + 1) / 32 := by ring
    rw [h1, h3, h4]
  · have h3 : wt d (n + 5) = (1 / 2 : ℝ) ^ d := if_neg (by omega)
    have h5 : d = n + 1 + 4 := by omega
    have h4 : (1 / 2 : ℝ) ^ (n + 1 + 4) = (1 / 2) ^ (n + 1) / 16 := by ring
    rw [h1, h3, h5, h4]
    linarith

variable {V : Type*} [Fintype V]

/-- All delay arrays of one round. -/
def Om1 (V : Type*) [Fintype V] (d : ℕ) : Finset (V → ℕ) :=
  Fintype.piFinset fun _ => range (d + 1)

/-- Independent delays. -/
def W1 (d : ℕ) (x : V → ℕ) : ℝ := ∏ v, wt d (x v)

theorem W1_nonneg (d : ℕ) (x : V → ℕ) : 0 ≤ W1 d x :=
  prod_nonneg fun v _ => (wt_pos d (x v)).le

theorem W1_sum (d : ℕ) : ∑ x ∈ Om1 V d, W1 d x = 1 := by
  have h : ∏ _v : V, ∑ n ∈ range (d + 1), wt d n =
      ∑ x ∈ Fintype.piFinset (fun _ : V => range (d + 1)), ∏ v, wt d (x v) := prod_univ_sum _ _
  unfold Om1 W1
  rw [← h]
  exact prod_eq_one fun _ _ => wt_sum d

theorem le_of_mem_Om1 {d : ℕ} {x : V → ℕ} (hx : x ∈ Om1 V d) (v : V) : x v ≤ d := by
  have h := mem_range.mp (Fintype.mem_piFinset.mp hx v)
  omega

/-- Marginal tail of one coordinate. -/
theorem tail_prob {d m : ℕ} (h : m ≤ d) (v : V) :
    pr (Om1 V d) (W1 d) (fun x => m ≤ x v) = (1 / 2 : ℝ) ^ m := by
  have e : (Om1 V d).filter (fun x => m ≤ x v) =
      Fintype.piFinset fun u : V =>
        if u = v then (range (d + 1)).filter (fun n => m ≤ n) else range (d + 1) := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ u
      have h3 := Fintype.mem_piFinset.mp h1 u
      by_cases hu : u = v
      · rw [if_pos hu]
        rw [hu] at h3 ⊢
        exact mem_filter.mpr ⟨h3, h2⟩
      · rw [if_neg hu]
        exact h3
    · intro h1
      refine ⟨Fintype.mem_piFinset.mpr fun u => ?_, ?_⟩
      · have h2 := h1 u
        by_cases hu : u = v
        · rw [if_pos hu] at h2
          exact (mem_filter.mp h2).1
        · rw [if_neg hu] at h2
          exact h2
      · have h2 := h1 v
        rw [if_pos rfl] at h2
        exact (mem_filter.mp h2).2
  have h2 : ∏ u : V, ∑ n ∈ (if u = v then (range (d + 1)).filter (fun n => m ≤ n)
        else range (d + 1)), wt d n =
      ∑ x ∈ Fintype.piFinset (fun u : V => if u = v then
        (range (d + 1)).filter (fun n => m ≤ n) else range (d + 1)), ∏ u, wt d (x u) :=
    prod_univ_sum _ _
  rw [pr_dec]
  unfold W1
  rw [e, ← h2, prod_eq_single v]
  · rw [if_pos rfl]
    exact wt_tail h
  · intro u _ hu
    rw [if_neg hu]
    exact wt_sum d
  · intro hv
    exact absurd (mem_univ v) hv

/-! ### One round -/

variable {κ : Type*} (io : κ → V) (Q : Finset κ) (c : κ → ℤ)

/-- The round `x` is marked for competitors `Q` (sent to vertices by `io`) and penalties `c`. -/
def Marked (x : V → ℕ) : Prop :=
  ∃ i ∈ Q, ∀ j ∈ Q, j ≠ i → (x (io j) : ℤ) - c j ≤ (x (io i) : ℤ) - c i - 5

variable {Q}

/-- The canonical winner. -/
def top (hQ : Q.Nonempty) (x : V → ℕ) : κ :=
  (exists_max_image Q (fun i => (x (io i) : ℤ) - c i) hQ).choose

theorem top_spec (hQ : Q.Nonempty) (x : V → ℕ) : top io c hQ x ∈ Q ∧
    ∀ j ∈ Q, (x (io j) : ℤ) - c j ≤ (x (io (top io c hQ x)) : ℤ) - c (top io c hQ x) :=
  (exists_max_image Q (fun i => (x (io i) : ℤ) - c i) hQ).choose_spec

/-- Raise the delay of the canonical winner by five. -/
def raise (hQ : Q.Nonempty) (x : V → ℕ) : V → ℕ :=
  Function.update x (io (top io c hQ x)) (x (io (top io c hQ x)) + 5)

theorem raise_gap (hio : Set.InjOn io Q) (hQ : Q.Nonempty) (x : V → ℕ) :
    ∀ j ∈ Q, j ≠ top io c hQ x → (raise io c hQ x (io j) : ℤ) - c j ≤
      (raise io c hQ x (io (top io c hQ x)) : ℤ) - c (top io c hQ x) - 5 := by
  intro j hj hne
  obtain ⟨h1, h2⟩ := top_spec io c hQ x
  have h3 : io j ≠ io (top io c hQ x) := fun h => hne (hio hj h1 h)
  have e1 : raise io c hQ x (io j) = x (io j) := Function.update_of_ne h3 _ _
  have e2 : raise io c hQ x (io (top io c hQ x)) = x (io (top io c hQ x)) + 5 :=
    Function.update_self _ _ _
  have h4 := h2 j hj
  rw [e1, e2]
  push_cast
  linarith

theorem raise_inj (hio : Set.InjOn io Q) (hQ : Q.Nonempty) :
    Function.Injective (raise io c hQ) := by
  intro x y hxy
  have h1 := raise_gap io c hio hQ x
  have h2 := raise_gap io c hio hQ y
  have hx := (top_spec io c hQ x).1
  have hy := (top_spec io c hQ y).1
  have e : top io c hQ x = top io c hQ y := by
    by_contra hne
    have h3 := h1 _ hy (fun h => hne h.symm)
    have h4 := h2 _ hx hne
    rw [hxy] at h3
    linarith
  funext v
  have h5 := congrFun hxy v
  unfold raise at h5
  rw [← e] at h5
  by_cases hv : v = io (top io c hQ x)
  · subst hv
    rw [Function.update_self, Function.update_self] at h5
    omega
  · rw [Function.update_of_ne hv, Function.update_of_ne hv] at h5
    exact h5

theorem raise_weight (hQ : Q.Nonempty) {d : ℕ} {x : V → ℕ}
    (hx : x (io (top io c hQ x)) + 5 ≤ d) : W1 d x / 32 ≤ W1 d (raise io c hQ x) := by
  set v := io (top io c hQ x) with hv
  have e1 : W1 d x = wt d (x v) * ∏ u ∈ univ.erase v, wt d (x u) :=
    (mul_prod_erase univ (fun u => wt d (x u)) (mem_univ v)).symm
  have e2 : W1 d (raise io c hQ x) =
      wt d (x v + 5) * ∏ u ∈ univ.erase v, wt d (x u) := by
    have h := (mul_prod_erase univ (fun u => wt d (raise io c hQ x u)) (mem_univ v)).symm
    have h1 : raise io c hQ x v = x v + 5 := Function.update_self _ _ _
    have h2 : ∏ u ∈ univ.erase v, wt d (raise io c hQ x u) =
        ∏ u ∈ univ.erase v, wt d (x u) := by
      refine prod_congr rfl fun u hu => ?_
      have h3 : raise io c hQ x u = x u := Function.update_of_ne (ne_of_mem_erase hu) _ _
      rw [h3]
    have h4 : W1 d (raise io c hQ x) = wt d (raise io c hQ x v) *
      ∏ u ∈ univ.erase v, wt d (raise io c hQ x u) := h
    rw [h4, h1, h2]
  have h1 : 0 ≤ ∏ u ∈ univ.erase v, wt d (x u) := prod_nonneg fun u _ => (wt_pos d (x u)).le
  have h2 := mul_le_mul_of_nonneg_right (wt_raise hx) h1
  rw [e1, e2]
  linarith

/-- **A fixed situation is marked with probability at least `1/64`.** -/
theorem marked_prob (hio : Set.InjOn io Q) (hQ : Q.Nonempty) {d : ℕ} (hd : 4 ≤ d)
    (hsmall : (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2) :
    1 / 64 ≤ pr (Om1 V d) (W1 d) (Marked io Q c) := by
  have hW : ∀ x ∈ Om1 V d, 0 ≤ W1 d x := fun x _ => W1_nonneg d x
  let Good : (V → ℕ) → Prop := fun x => x (io (top io c hQ x)) + 5 ≤ d
  -- a bad outcome has a large delay at one competitor
  have hbad : pr (Om1 V d) (W1 d) (fun x => ¬ Good x) ≤ 1 / 2 := by
    have h1 : pr (Om1 V d) (W1 d) (fun x => ¬ Good x) ≤
        pr (Om1 V d) (W1 d) (fun x => ∃ i ∈ Q, d - 4 ≤ x (io i)) := by
      refine pr_mono hW fun x _ hx => ⟨top io c hQ x, (top_spec io c hQ x).1, ?_⟩
      have h2 : ¬ x (io (top io c hQ x)) + 5 ≤ d := hx
      omega
    have h2 := pr_union hW Q (fun i (x : V → ℕ) => d - 4 ≤ x (io i))
    have h3 : ∑ i ∈ Q, pr (Om1 V d) (W1 d) (fun x => d - 4 ≤ x (io i)) =
        (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) := by
      rw [sum_congr rfl fun i _ => tail_prob (Nat.sub_le d 4) (io i), sum_const, nsmul_eq_mul]
    rw [h3] at h2
    linarith
  have hgood : 1 / 2 ≤ pr (Om1 V d) (W1 d) Good := by
    have h := pr_compl (W1_sum (V := V) d) Good
    linarith
  -- the raised outcomes are marked and distinct
  have himg : ((Om1 V d).filter Good).image (raise io c hQ) ⊆
      (Om1 V d).filter (Marked io Q c) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun u => mem_range.mpr ?_,
      top io c hQ x, (top_spec io c hQ x).1, raise_gap io c hio hQ x⟩
    have h3 := le_of_mem_Om1 h1 u
    have h4 : x (io (top io c hQ x)) + 5 ≤ d := h2
    by_cases hu : u = io (top io c hQ x)
    · have e : raise io c hQ x u = x (io (top io c hQ x)) + 5 := by
        rw [hu]
        exact Function.update_self _ _ _
      omega
    · have e : raise io c hQ x u = x u := Function.update_of_ne hu _ _
      omega
  have h1 : pr (Om1 V d) (W1 d) Good / 32 ≤
      ∑ x ∈ (Om1 V d).filter Good, W1 d (raise io c hQ x) := by
    rw [pr_dec, sum_div]
    refine sum_le_sum fun x hx => ?_
    exact raise_weight io c hQ (mem_filter.mp hx).2
  have h2 : ∑ y ∈ ((Om1 V d).filter Good).image (raise io c hQ), W1 d y =
      ∑ x ∈ (Om1 V d).filter Good, W1 d (raise io c hQ x) :=
    sum_image fun x _ y _ h => raise_inj io c hio hQ h
  have h3 : ∑ y ∈ ((Om1 V d).filter Good).image (raise io c hQ), W1 d y ≤
      pr (Om1 V d) (W1 d) (Marked io Q c) :=
    sum_le_sum_of_subset_of_nonneg himg fun y _ _ => W1_nonneg d y
  linarith

/-! ### Independent rounds -/

/-- `r` independent rounds. -/
def Omr (V : Type*) [Fintype V] (r d : ℕ) : Finset (Fin r → V → ℕ) :=
  Fintype.piFinset fun _ => Om1 V d

def Wr {r : ℕ} (d : ℕ) (X : Fin r → V → ℕ) : ℝ := ∏ ρ, W1 d (X ρ)

theorem Wr_nonneg {r : ℕ} (d : ℕ) (X : Fin r → V → ℕ) : 0 ≤ Wr d X :=
  prod_nonneg fun ρ _ => W1_nonneg d (X ρ)

theorem Wr_sum (r d : ℕ) : ∑ X ∈ Omr V r d, Wr d X = 1 := by
  have h : ∏ _ρ : Fin r, ∑ x ∈ Om1 V d, W1 d x =
      ∑ X ∈ Fintype.piFinset (fun _ : Fin r => Om1 V d), ∏ ρ, W1 d (X ρ) := prod_univ_sum _ _
  unfold Omr Wr
  rw [← h]
  exact prod_eq_one fun _ _ => W1_sum d

/-- **All `r` rounds fail with probability at most `(63/64)^r`.** -/
theorem rounds_fail (hio : Set.InjOn io Q) (hQ : Q.Nonempty) {d : ℕ} (hd : 4 ≤ d)
    (hsmall : (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2) (r : ℕ) :
    pr (Omr V r d) (Wr d) (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) ≤ (63 / 64 : ℝ) ^ r := by
  have e : (Omr V r d).filter (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) =
      Fintype.piFinset fun _ : Fin r => (Om1 V d).filter fun x => ¬ Marked io Q c x := by
    ext X
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ ρ
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp h1 ρ, h2 ρ⟩
    · intro h
      exact ⟨Fintype.mem_piFinset.mpr fun ρ => (mem_filter.mp (h ρ)).1,
        fun ρ => (mem_filter.mp (h ρ)).2⟩
  have h2 : ∏ _ρ : Fin r, ∑ x ∈ (Om1 V d).filter (fun x => ¬ Marked io Q c x), W1 d x =
      ∑ X ∈ Fintype.piFinset (fun _ : Fin r => (Om1 V d).filter fun x => ¬ Marked io Q c x),
        ∏ ρ, W1 d (X ρ) := prod_univ_sum _ _
  have h3 : pr (Omr V r d) (Wr d) (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) =
      (pr (Om1 V d) (W1 d) fun x => ¬ Marked io Q c x) ^ r := by
    rw [pr_dec, pr_dec]
    unfold Wr
    rw [e, ← h2, prod_const, card_univ, Fintype.card_fin]
  have h4 := marked_prob io c hio hQ hd hsmall
  have h5 := pr_compl (W1_sum (V := V) d) (Marked io Q c)
  have h6 : 0 ≤ pr (Om1 V d) (W1 d) fun x => ¬ Marked io Q c x :=
    sum_nonneg fun x _ => W1_nonneg d x
  rw [h3]
  exact pow_le_pow_left₀ h6 (by linarith) r

end Delays

/-! ### Counting situations -/

section Situations

variable {α β : Type*}

/-- A path meets at most (number of changes) + 1 values. -/
theorem ch_image [DecidableEq α] (F : ℕ → α) (b : ℕ) : ((range (b + 1)).image F).card ≤ ch F 0 b + 1 := by
  induction b with
  | zero =>
    refine card_image_le.trans ?_
    rw [card_range]
    omega
  | succ b ih =>
    have h1 := ch_split F (Nat.zero_le b) (Nat.le_succ b)
    have h1' : ch F 0 (b + 1) = ch F 0 b + ch F b (b + 1) := h1
    rw [range_add_one, image_insert]
    by_cases h : F b = F (b + 1)
    · have h2 : F (b + 1) ∈ (range (b + 1)).image F :=
        mem_image.mpr ⟨b, mem_range.mpr (Nat.lt_succ_self b), h⟩
      rw [insert_eq_of_mem h2]
      omega
    · have h3 : ch F b (b + 1) ≠ 0 := fun h0 =>
        h (no_change h0 le_rfl (Nat.lt_succ_self b))
      have h4 := card_insert_le (F (b + 1)) ((range (b + 1)).image F)
      omega

/-- A function of the data changes no more often than the data. -/
theorem ch_comp (g : α → β) (F : ℕ → α) (a b : ℕ) : ch (fun s => g (F s)) a b ≤ ch F a b := by
  unfold ch
  refine card_le_card fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h1, fun h => h2 (congrArg g h)⟩

theorem pickFirst_none {W : ℕ → ℤ → ℕ → Prop} (h : pickFirst W = none) (ρ : ℕ) (g : ℤ)
    (w : ℕ) : ¬ W ρ g w := by
  intro hW
  have hex : ∃ ρ, ∃ g w, W ρ g w := ⟨ρ, g, w, hW⟩
  unfold pickFirst at h
  rw [dif_pos hex] at h
  exact Option.some_ne_none _ h

end Situations

/-! ### Random arrays on a path -/

section Path

variable {τ V : Type*} [Fintype V] (p : PathData τ) (io : ℕ → V)

/-- Read one array through the identification `io` of admission indices with vertices. -/
def arr (d : ℕ) (x : Fin d → V → ℕ) (ρ i : ℕ) : ℕ :=
  if h : ρ < d then min (x ⟨ρ, h⟩ (io i)) d else 0

theorem arr_le (d : ℕ) (x : Fin d → V → ℕ) (ρ i : ℕ) : arr io d x ρ i ≤ d := by
  unfold arr
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem arr_eq {d : ℕ} {x : Fin d → V → ℕ} (hx : x ∈ Omr V d d) (ρ : Fin d) (i : ℕ) :
    arr io d x ρ i = x ρ (io i) := by
  have h := le_of_mem_Om1 (Fintype.mem_piFinset.mp hx ρ) (io i)
  unfold arr
  rw [dif_pos ρ.isLt]
  exact min_eq_left h

/-- The path data with the random primary array `x` and high array `y`. -/
def withD (x y : Fin p.d0 → V → ℕ) : PathData τ :=
  { p with
    D := arr io p.d0 x
    D_le := arr_le io p.d0 x
    E := arr io p.d0 y
    E_le := arr_le io p.d0 y }

/-- Primary data, cohorts, ball logarithms and high metrics do not see the high arrays. -/
theorem prim_indep (x y y' : Fin p.d0 → V → ℕ) (v : ℕ) (s0 : ℤ) :
    prim (withD p io x y) v s0 = prim (withD p io x y') v s0 := rfl

variable (v : ℕ) (s0 : ℤ)

/-- The primary, cohort and ball data, as a function of the primary arrays only. -/
def low (x : Fin p.d0 → V → ℕ) (n : ℕ) : (Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ) :=
  let q := withD p io x x
  ((prim q v s0 n, coh q v s0 n), selL q v s0 n)

theorem low_eq (x y : Fin p.d0 → V → ℕ) (n : ℕ) :
    low p io v s0 x n = ((prim (withD p io x y) v s0 n, coh (withD p io x y) v s0 n),
      selL (withD p io x y) v s0 n) := rfl

/-- Primary penalty. -/
def pen1 (n i : ℕ) : ℤ := ⌊p.d (s0 + n) (p.tag i) (p.tag v) / p.b1⌋

/-- The primary penalty capped at `d₀ + 5`. -/
def cap1 (n i : ℕ) : ℕ := min (pen1 p v s0 n i).toNat (p.d0 + 5)

/-- High penalty in a frozen context. -/
def pen2 (x : Fin p.d0 → V → ℕ) (t : (Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ)) (i : ℕ) : ℤ :=
  ⌊dm (withD p io x x) (ctx t.1.1 t.1.2 0) (t.2.1 + 1) (p.tag i) (p.tag v) / p.b2⌋

/-- One primary situation: list size and capped penalties of the first `Dm` vertices. -/
def sit (Dm n : ℕ) : ℕ × (ℕ → ℕ) :=
  (p.size (s0 + n), fun i => if i ∈ Icc 1 Dm then cap1 p v s0 n i else 0)

variable {p io v s0}

theorem pen1_nonneg (n i : ℕ) : 0 ≤ pen1 p v s0 n i :=
  Int.floor_nonneg.mpr (div_nonneg (p.d_nonneg _ _ _) b1_pos.le)

theorem pen1_self (n : ℕ) : pen1 p v s0 n v = 0 := by
  unfold pen1
  rw [p.d_self, zero_div, Int.floor_zero]

/-- The number of primary situations on a path. -/
theorem sit_count {Dm : ℕ} (hD : ∀ s, p.size s ≤ Dm) (b : ℕ) :
    ((range (b + 1)).image (sit p v s0 Dm)).card ≤ (Dm + 1) * (Dm + p.d0 + 5) + 1 := by
  -- monotone coordinates: the size, and `d₀ + 5` minus the capped penalties
  let k : ℕ → ℕ → ℕ := fun i n =>
    if i = 0 then p.size (s0 + n) else p.d0 + 5 - cap1 p v s0 n i
  have hstep : ∀ n : ℕ, s0 + (n : ℤ) ≤ s0 + ((n + 1 : ℕ) : ℤ) := fun n => by
    push_cast
    linarith
  have hcap : ∀ n i, cap1 p v s0 n i ≤ p.d0 + 5 := fun n i => min_le_right _ _
  have hmain : (∀ s, 0 ≤ s → s < b → (∀ i ∈ range (Dm + 1), k i s = k i (s + 1)) →
      sit p v s0 Dm s = sit p v s0 Dm (s + 1)) ∧
      ∀ i ∈ range (Dm + 1), ch (k i) 0 b ≤ Dm + p.d0 + 5 := by
    constructor
    · intro s _ _ h
      refine Prod.ext ?_ ?_
      · exact h 0 (mem_range.mpr (Nat.succ_pos _))
      · funext i
        show (if i ∈ Icc 1 Dm then cap1 p v s0 s i else 0) =
          if i ∈ Icc 1 Dm then cap1 p v s0 (s + 1) i else 0
        by_cases hi : i ∈ Icc 1 Dm
        · rw [if_pos hi, if_pos hi]
          obtain ⟨h1, h2⟩ := mem_Icc.mp hi
          have h3 := h i (mem_range.mpr (by omega))
          have h0 : i ≠ 0 := by omega
          have h4 : p.d0 + 5 - cap1 p v s0 s i = p.d0 + 5 - cap1 p v s0 (s + 1) i := by
            have e1 : k i s = p.d0 + 5 - cap1 p v s0 s i := if_neg h0
            have e2 : k i (s + 1) = p.d0 + 5 - cap1 p v s0 (s + 1) i := if_neg h0
            rw [← e1, ← e2]
            exact h3
          have h5 := hcap s i
          have h6 := hcap (s + 1) i
          omega
        · rw [if_neg hi, if_neg hi]
    · intro i _
      by_cases h0 : i = 0
      · have e : k i = fun n : ℕ => p.size (s0 + (n : ℤ)) := by
          funext n
          exact if_pos h0
        rw [e]
        refine ch_mono_bound (Nat.zero_le b) (fun n _ _ => p.size_mono (hstep n)) ?_
        have h := hD (s0 + b)
        show p.size (s0 + b) ≤ Dm + p.d0 + 5
        omega
      · have e : k i = fun n => p.d0 + 5 - cap1 p v s0 n i := by
          funext n
          exact if_neg h0
        rw [e]
        refine ch_mono_bound (Nat.zero_le b) (fun n _ _ => ?_) ?_
        · have h1 := div_le_div_of_nonneg_right
            (p.d_anti _ _ (p.tag i) (p.tag v) (hstep n)) (b1_pos (p := p)).le
          have h2 : pen1 p v s0 (n + 1) i ≤ pen1 p v s0 n i := Int.floor_le_floor h1
          have h3 : cap1 p v s0 (n + 1) i ≤ cap1 p v s0 n i :=
            min_le_min_right _ (by omega)
          show p.d0 + 5 - cap1 p v s0 n i ≤ p.d0 + 5 - cap1 p v s0 (n + 1) i
          omega
        · show p.d0 + 5 - cap1 p v s0 b i ≤ Dm + p.d0 + 5
          omega
  have h := ch_family (range (Dm + 1)) k (sit p v s0 Dm) (a := 0) (b := b)
    (B := Dm + p.d0 + 5) hmain.1 hmain.2
  rw [card_range] at h
  exact (ch_image _ b).trans (Nat.add_le_add_right h 1)

/-- Capping does not affect marking: a capped competitor has a negative score, while the
vertex itself has a nonnegative one. -/
theorem marked_of_capped {Dm n : ℕ} (hD : ∀ s, p.size s ≤ Dm) (hv : v ∈ pres p s0 n)
    {x : V → ℕ} (hx : ∀ u, x u ≤ p.d0)
    (h : Marked io (pres p s0 n) (fun i => ((sit p v s0 Dm n).2 i : ℤ)) x) :
    Marked io (pres p s0 n) (pen1 p v s0 n) x := by
  have hval : ∀ i ∈ pres p s0 n, (sit p v s0 Dm n).2 i = cap1 p v s0 n i := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    exact if_pos (mem_Icc.mpr ⟨h1, h2.trans (hD _)⟩)
  have hle : ∀ i, ((cap1 p v s0 n i : ℕ) : ℤ) ≤ pen1 p v s0 n i := by
    intro i
    have h1 : cap1 p v s0 n i ≤ (pen1 p v s0 n i).toNat := min_le_left _ _
    have h2 := Int.toNat_of_nonneg (pen1_nonneg (p := p) (v := v) (s0 := s0) n i)
    omega
  obtain ⟨i, hi, hgap⟩ := h
  -- the winner is not capped
  have hself : (cap1 p v s0 n v : ℤ) = 0 := by
    have h1 := hle v
    rw [pen1_self] at h1
    have h2 : (0 : ℤ) ≤ (cap1 p v s0 n v : ℤ) := Int.natCast_nonneg _
    omega
  have hpos : (0 : ℤ) ≤ (x (io i) : ℤ) - (cap1 p v s0 n i : ℤ) := by
    have hxv : (0 : ℤ) ≤ (x (io v) : ℤ) := Int.natCast_nonneg _
    by_cases e : v = i
    · rw [← e, hself]
      omega
    · have h1 := hgap v hv e
      beta_reduce at h1
      rw [hval v hv, hval i hi, hself] at h1
      omega
  have hreal : (cap1 p v s0 n i : ℤ) = pen1 p v s0 n i := by
    have h1 := hx (io i)
    have h2 := Int.toNat_of_nonneg (pen1_nonneg (p := p) (v := v) (s0 := s0) n i)
    have h3 : cap1 p v s0 n i = min (pen1 p v s0 n i).toNat (p.d0 + 5) := rfl
    omega
  refine ⟨i, hi, fun j hj hne => ?_⟩
  have h1 := hgap j hj hne
  beta_reduce at h1
  rw [hval j hj, hval i hi, hreal] at h1
  have h2 := hle j
  omega

/-- If no primary round is marked at time `n`, all rounds fail in the primary situation. -/
theorem prim_none {x y : Fin p.d0 → V → ℕ} (hx : x ∈ Omr V p.d0 p.d0) {n : ℕ}
    (h : prim (withD p io x y) v s0 n = none) (ρ : Fin p.d0) :
    ¬ Marked io (pres p s0 n) (pen1 p v s0 n) (x ρ) := by
  rintro ⟨i, hi, hgap⟩
  have e : ∀ j, score1 (withD p io x y) v s0 ρ n j = (x ρ (io j) : ℤ) - pen1 p v s0 n j := by
    intro j
    show ((arr io p.d0 x ρ j : ℕ) : ℤ) - pen1 p v s0 n j = _
    rw [arr_eq io hx ρ j]
  refine pickFirst_none h ρ (score1 (withD p io x y) v s0 ρ n i) i ⟨ρ.isLt, hi, rfl, ?_⟩
  intro j hj hne
  rw [e, e]
  exact hgap j hj hne

/-- The same for the high rounds in the frozen context reached at time `n`. -/
theorem high_none {x y : Fin p.d0 → V → ℕ} (hy : y ∈ Omr V p.d0 p.d0) {n : ℕ}
    (h : high (withD p io x y) v s0 n = none) (ρ : Fin p.d0) :
    ¬ Marked io (pres p s0 n) (pen2 p io v x (low p io v s0 x n)) (y ρ) := by
  rintro ⟨i, hi, hgap⟩
  have e : ∀ j, score2 (withD p io x y) v (prim (withD p io x y) v s0 n)
      (coh (withD p io x y) v s0 n) (selL (withD p io x y) v s0 n).1 ρ n j =
        (y ρ (io j) : ℤ) - pen2 p io v x (low p io v s0 x n) j := by
    intro j
    show ((arr io p.d0 y ρ j : ℕ) : ℤ) - pen2 p io v x (low p io v s0 x n) j = _
    rw [arr_eq io hy ρ j]
  refine pickFirst_none h ρ (score2 (withD p io x y) v (prim (withD p io x y) v s0 n)
      (coh (withD p io x y) v s0 n) (selL (withD p io x y) v s0 n).1 ρ n i) i
    ⟨ρ.isLt, hi, rfl, ?_⟩
  intro j hj hne
  rw [e, e]
  exact hgap j hj hne

/-- Failure bound for one vertex from its admission on. -/
def epsV (Dm d : ℕ) : ℝ :=
  ((((Dm + 1) * (Dm + d + 5) + 1 : ℕ) : ℝ) + ((d ^ 8 * (Dm + 1) : ℕ) : ℝ)) * (63 / 64 : ℝ) ^ d

/-- The marking of `v` fails at some time up to `b`. -/
def Fails (p : PathData τ) (io : ℕ → V) (v : ℕ) (s0 : ℤ) (b : ℕ)
    (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) : Prop :=
  ∃ n ≤ b, prim (withD p io z.1 z.2) v s0 n = none ∨ high (withD p io z.1 z.2) v s0 n = none

/-- The joint law of the primary and high arrays. -/
def W2 (d : ℕ) (z : (Fin d → V → ℕ) × (Fin d → V → ℕ)) : ℝ := Wr d z.1 * Wr d z.2

variable {Dm : ℕ} (hio : Set.InjOn io ((Icc 1 Dm : Finset ℕ) : Set ℕ)) (hD : ∀ s, p.size s ≤ Dm)
  (hd : 36 ≤ p.d0) (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2))
  (hsmall : (Dm : ℝ) * (1 / 2 : ℝ) ^ (p.d0 - 4) ≤ 1 / 2)

include hio hD hsmall hd in
/-- All rounds fail in one fixed situation with probability at most `(63/64)^d₀`. -/
theorem situation_fail {q : ℕ} (hq : 1 ≤ q) (hqD : q ≤ Dm) (c : ℕ → ℤ) :
    pr (Omr V p.d0 p.d0) (Wr p.d0) (fun X => ∀ ρ, ¬ Marked io (Icc 1 q) c (X ρ)) ≤
      (63 / 64 : ℝ) ^ p.d0 := by
  have h1 : Set.InjOn io ((Icc 1 q : Finset ℕ) : Set ℕ) := by
    refine hio.mono fun i hi => ?_
    obtain ⟨h2, h3⟩ := mem_Icc.mp (mem_coe.mp hi)
    exact mem_coe.mpr (mem_Icc.mpr ⟨h2, h3.trans hqD⟩)
  refine rounds_fail io c h1 ⟨1, mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (by omega) ?_ p.d0
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsmall
  exact_mod_cast hqD

include hio hD hd hsize hsmall in
/-- **Union bound for one vertex.** -/
theorem vertex_fail (hv : v ∈ pres p s0 0) (b : ℕ) :
    pr (Omr V p.d0 p.d0 ×ˢ Omr V p.d0 p.d0) (W2 p.d0) (Fails p io v s0 b) ≤ epsV Dm p.d0 := by
  set Om := Omr V p.d0 p.d0
  have hW : ∀ x ∈ Om, 0 ≤ Wr p.d0 x := fun x _ => Wr_nonneg _ x
  have hW2 : ∀ z ∈ Om ×ˢ Om, 0 ≤ W2 p.d0 z :=
    fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)
  have hone : ∑ x ∈ Om, Wr p.d0 x = 1 := Wr_sum p.d0 p.d0
  have hvn : ∀ n, v ∈ pres p s0 n := fun n => pres_mono (Nat.zero_le n) hv
  have hq : ∀ n : ℕ, 1 ≤ p.size (s0 + n) := fun n => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hvn n)
    exact h1.trans h2
  -- primary failures
  let A : (Fin p.d0 → V → ℕ) → Prop := fun x => ∃ σ ∈ (range (b + 1)).image (sit p v s0 Dm),
    (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)
  have hA : pr Om (Wr p.d0) A ≤ (((Dm + 1) * (Dm + p.d0 + 5) + 1 : ℕ) : ℝ) *
      (63 / 64 : ℝ) ^ p.d0 := by
    have h1 := pr_union hW ((range (b + 1)).image (sit p v s0 Dm)) (fun σ x =>
      (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ))
    refine h1.trans ?_
    have h2 := sum_le_card_nsmul ((range (b + 1)).image (sit p v s0 Dm))
      (fun σ => pr Om (Wr p.d0) fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
        ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) ((63 / 64 : ℝ) ^ p.d0) ?_
    · refine h2.trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sit_count hD b
    · intro σ _
      by_cases h3 : 1 ≤ σ.1 ∧ σ.1 ≤ Dm
      · exact (pr_mono hW fun x _ h => h.2).trans
          (situation_fail hio hD hd hsmall h3.1 h3.2 fun i => (σ.2 i : ℤ))
      · have h4 : pr Om (Wr p.d0) (fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) = 0 := by
          rw [pr_dec]
          refine sum_eq_zero fun x hx => ?_
          exact absurd (mem_filter.mp hx).2.1 h3
        show pr Om (Wr p.d0) (fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) ≤ _
        rw [h4]
        positivity
  -- high failures, conditional on the primary arrays
  let B : (Fin p.d0 → V → ℕ) → (Fin p.d0 → V → ℕ) → Prop := fun x y =>
    ∃ σ ∈ (range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1),
      1 ≤ σ.2 ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)
  have hB : ∀ x ∈ Om, pr Om (Wr p.d0) (B x) ≤ ((p.d0 ^ 8 * (Dm + 1) : ℕ) : ℝ) *
      (63 / 64 : ℝ) ^ p.d0 := by
    intro x _
    have h1 := pr_union hW ((range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1))
      (fun σ y => 1 ≤ σ.2 ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ))
    refine h1.trans ?_
    have h2 := sum_le_card_nsmul ((range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1))
      (fun σ => pr Om (Wr p.d0) fun y => 1 ≤ σ.2 ∧
        ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) ((63 / 64 : ℝ) ^ p.d0) ?_
    · refine h2.trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : ((range (b + 1)).image (low p io v s0 x)).card ≤ p.d0 ^ 8 := by
        have k1 := ch_image (low p io v s0 x) b
        have k2 : ch (low p io v s0 x) 0 b ≤ ch (data (withD p io x x) v s0) 0 b :=
          ch_comp (fun y => y.1) (data (withD p io x x) v s0) 0 b
        have k3 : ch (data (withD p io x x) v s0) 0 b + 1 ≤ p.d0 ^ 8 :=
          data_changes (p := withD p io x x) hv hsize hd b
        omega
      have h4 : (((range (b + 1)).image (low p io v s0 x)) ×ˢ range (Dm + 1)).card ≤
          p.d0 ^ 8 * (Dm + 1) := by
        rw [card_product, card_range]
        exact Nat.mul_le_mul_right _ h3
      exact_mod_cast h4
    · intro σ hσ
      have h5 : σ.2 ≤ Dm := by
        have h6 := mem_range.mp (mem_product.mp hσ).2
        omega
      by_cases h3 : 1 ≤ σ.2
      · exact (pr_mono hW fun y _ h => h.2).trans
          (situation_fail hio hD hd hsmall h3 h5 (pen2 p io v x σ.1))
      · have h4 : pr Om (Wr p.d0) (fun y => 1 ≤ σ.2 ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) = 0 := by
          rw [pr_dec]
          refine sum_eq_zero fun y hy => ?_
          exact absurd (mem_filter.mp hy).2.1 h3
        show pr Om (Wr p.d0) (fun y => 1 ≤ σ.2 ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) ≤ _
        rw [h4]
        positivity
  -- every failure is one of these
  have hcover : pr (Om ×ˢ Om) (W2 p.d0) (Fails p io v s0 b) ≤
      pr (Om ×ˢ Om) (W2 p.d0) (fun z => ∃ i ∈ (univ : Finset Bool),
        (fun (i : Bool) (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) =>
          if i then A z.1 else B z.1 z.2) i z) := by
    refine pr_mono hW2 fun z hz h => ?_
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    obtain ⟨n, hn, h1 | h1⟩ := h
    · refine ⟨true, mem_univ _, ?_⟩
      show if (true = true) then A z.1 else B z.1 z.2
      rw [if_pos rfl]
      refine ⟨sit p v s0 Dm n, mem_image_of_mem _ (mem_range.mpr (by omega)),
        ⟨hq n, hD _⟩, fun ρ hm => ?_⟩
      exact prim_none hz1 h1 ρ (marked_of_capped hD (hvn n)
        (fun u => le_of_mem_Om1 (Fintype.mem_piFinset.mp hz1 ρ) u) hm)
    · refine ⟨false, mem_univ _, ?_⟩
      show if (false = true) then A z.1 else B z.1 z.2
      rw [if_neg Bool.false_ne_true]
      refine ⟨(low p io v s0 z.1 n, p.size (s0 + n)), mem_product.mpr
        ⟨mem_image_of_mem _ (mem_range.mpr (by omega)), mem_range.mpr ?_⟩, hq n, fun ρ hm => ?_⟩
      · exact Nat.lt_succ_of_le (hD _)
      · exact high_none hz2 h1 ρ hm
  have hsum := pr_union hW2 (univ : Finset Bool)
    (fun (i : Bool) (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) =>
      if i then A z.1 else B z.1 z.2)
  rw [Fintype.sum_bool] at hsum
  have e1 : pr (Om ×ˢ Om) (W2 p.d0) (fun z => if (true = true) then A z.1 else B z.1 z.2) =
      pr Om (Wr p.d0) A := by
    have h := pr_prod_fst (Om := Om) (W := Wr p.d0) hone A
    rw [← h]
    unfold W2
    congr 1
  have e2 : pr (Om ×ˢ Om) (W2 p.d0) (fun z => if (false = true) then A z.1 else B z.1 z.2) ≤
      ((p.d0 ^ 8 * (Dm + 1) : ℕ) : ℝ) * (63 / 64 : ℝ) ^ p.d0 := by
    have h := pr_prod_le (Om' := Om) (W' := Wr p.d0) hW hone B hB
    refine le_trans (le_of_eq ?_) h
    unfold W2
    congr 1
  have h3 := hcover.trans hsum
  have e1' := e1.le.trans hA
  unfold epsV
  rw [add_mul]
  exact h3.trans (add_le_add e1' e2)

/-! ### All vertices of a path -/

theorem time_shift (m k : ℕ) : s0 + ((m + k : ℕ) : ℤ) = s0 + (m : ℤ) + (k : ℤ) := by
  push_cast
  ring

/-- The construction only depends on absolute depth. -/
theorem prim_shift (q : PathData τ) (m k : ℕ) :
    prim q v s0 (m + k) = prim q v (s0 + m) k := by
  unfold prim table Win pres score1
  simp only [time_shift]

theorem coh_shift (q : PathData τ) (m k : ℕ) :
    coh q v s0 (m + k) = coh q v (s0 + m) k := by
  unfold coh
  rw [prim_shift, time_shift]

theorem selL_shift (q : PathData τ) (m k : ℕ) :
    selL q v s0 (m + k) = selL q v (s0 + m) k := by
  unfold selL
  rw [prim_shift, coh_shift]
  congr 1
  funext l
  unfold ballLog
  rw [time_shift]

theorem high_shift (q : PathData τ) (m k : ℕ) :
    high q v s0 (m + k) = high q v (s0 + m) k := by
  unfold high
  rw [prim_shift, coh_shift, selL_shift]
  have hP : pres q s0 (m + k) = pres q (s0 + m) k := by
    unfold pres
    rw [time_shift]
  congr 1
  funext ρ g w
  show (ρ < q.d0 ∧ w ∈ pres q s0 (m + k) ∧ _ ∧ ∀ x ∈ pres q s0 (m + k), _) = _
  rw [hP]
  rfl

/-- Some needed marking fails somewhere on the path of length `b` below depth `s₀`. -/
def PathFails (p : PathData τ) (io : ℕ → V) (s0 : ℤ) (b : ℕ)
    (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) : Prop :=
  ∃ n ≤ b, ∃ v ∈ pres p s0 n,
    prim (withD p io z.1 z.2) v s0 n = none ∨ high (withD p io z.1 z.2) v s0 n = none

include hio hD hd hsize hsmall in
/-- **The pathwise failure bound of Lemma 6.3**, uniform in the length of the path. -/
theorem path_fail (s0 : ℤ) (b : ℕ) :
    pr (Omr V p.d0 p.d0 ×ˢ Omr V p.d0 p.d0) (W2 p.d0) (PathFails p io s0 b) ≤
      (Dm : ℝ) * epsV Dm p.d0 := by
  set Om := Omr V p.d0 p.d0
  have hW2 : ∀ z ∈ Om ×ˢ Om, 0 ≤ W2 p.d0 z :=
    fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)
  have heps : 0 ≤ epsV Dm p.d0 := by
    unfold epsV
    positivity
  -- failures of `v`, counted from its admission
  let F : ℕ → (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ) → Prop := fun v z =>
    ∃ m : ℕ, v ∈ pres p (s0 + (m : ℤ)) 0 ∧ (∀ m' < m, v ∉ pres p s0 m') ∧
      Fails p io v (s0 + m) b z
  have hpres : ∀ m : ℕ, pres p (s0 + (m : ℤ)) 0 = pres p s0 m := by
    intro m
    unfold pres
    rw [Nat.cast_zero, add_zero]
  have h1 : pr (Om ×ˢ Om) (W2 p.d0) (PathFails p io s0 b) ≤
      pr (Om ×ˢ Om) (W2 p.d0) (fun z => ∃ v ∈ Icc 1 Dm, F v z) := by
    refine pr_mono hW2 fun z _ h => ?_
    obtain ⟨n, hn, v, hv, hf⟩ := h
    obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
    refine ⟨v, mem_Icc.mpr ⟨hv1, hv2.trans (hD _)⟩, ?_⟩
    have hex : ∃ m, v ∈ pres p s0 m := ⟨n, hv⟩
    have hmn : Nat.find hex ≤ n := Nat.find_min' hex hv
    refine ⟨Nat.find hex, ?_, fun m' hm' => Nat.find_min hex hm', n - Nat.find hex, by omega, ?_⟩
    · rw [hpres]
      exact Nat.find_spec hex
    · have e : n = Nat.find hex + (n - Nat.find hex) := by omega
      rw [e, prim_shift, high_shift] at hf
      exact hf
  refine h1.trans ((pr_union hW2 (Icc 1 Dm) F).trans ?_)
  have h2 := sum_le_card_nsmul (Icc 1 Dm) (fun v => pr (Om ×ˢ Om) (W2 p.d0) (F v))
    (epsV Dm p.d0) ?_
  · rwa [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
  · intro v _
    by_cases hex : ∃ m, v ∈ pres p s0 m
    · -- the admission time is unique
      have h3 : pr (Om ×ˢ Om) (W2 p.d0) (F v) ≤
          pr (Om ×ˢ Om) (W2 p.d0) (Fails p io v (s0 + (Nat.find hex : ℕ)) b) := by
        refine pr_mono hW2 fun z _ h => ?_
        obtain ⟨m, k1, k2, k3⟩ := h
        rw [hpres] at k1
        have e : Nat.find hex = m := by
          refine le_antisymm (Nat.find_min' hex k1) ?_
          by_contra hlt
          exact k2 _ (not_le.mp hlt) (Nat.find_spec hex)
        rw [e]
        exact k3
      refine h3.trans (vertex_fail hio hD hd hsize hsmall ?_ b)
      rw [hpres]
      exact Nat.find_spec hex
    · have h3 : pr (Om ×ˢ Om) (W2 p.d0) (F v) = 0 := by
        unfold pr
        refine sum_eq_zero fun z hz => ?_
        obtain ⟨m, k1, _⟩ := (mem_filter.mp hz).2
        rw [hpres] at k1
        exact absurd ⟨m, k1⟩ hex
      show pr (Om ×ˢ Om) (W2 p.d0) (F v) ≤ _
      rw [h3]
      exact heps

end Path

/-! ### Smallness -/

section Smallness

open Filter Topology

/-- `Dm · epsV` is dominated by an exponentially small quantity in `d₀`. -/
theorem epsD_le {Dm d : ℕ} (hd : 1 ≤ d) (hlog : (Dm : ℝ) ≤ Real.exp (d / 1000)) :
    (Dm : ℝ) * epsV Dm d ≤ 17 * 100 ^ 8 * (((d : ℝ) / 100) ^ 8 * Real.exp (-((d : ℝ) / 100))) := by
  set E := Real.exp ((d : ℝ) / 1000) with hE
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) ≤ Dm := Nat.cast_nonneg _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hd8 : (d : ℝ) ≤ (d : ℝ) ^ 8 := le_self_pow₀ hd1 (by norm_num)
  have hd8' : (1 : ℝ) ≤ (d : ℝ) ^ 8 := one_le_pow₀ hd1
  -- the polynomial factor
  have h1 : ((((Dm + 1) * (Dm + d + 5) + 1 : ℕ) : ℝ) + ((d ^ 8 * (Dm + 1) : ℕ) : ℝ)) ≤
      E ^ 2 * (17 * (d : ℝ) ^ 8) := by
    push_cast
    have a1 : (Dm : ℝ) + 1 ≤ 2 * E := by linarith
    have a2 : (Dm : ℝ) + d + 5 ≤ E * (d + 6) := by
      have k := mul_nonneg (sub_nonneg.mpr hE1) (by linarith : (0 : ℝ) ≤ (d : ℝ) + 5)
      nlinarith
    have a3 : ((Dm : ℝ) + 1) * (Dm + d + 5) ≤ (2 * E) * (E * (d + 6)) :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    have a4 : (d : ℝ) ^ 8 * (Dm + 1) ≤ (d : ℝ) ^ 8 * (2 * E) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have a5 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by norm_num)
    have a6 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE1
    have a7 : (d : ℝ) ^ 8 * (2 * E) ≤ (d : ℝ) ^ 8 * (2 * E ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a8 : E ^ 2 * (2 * (d + 6) + 1) ≤ E ^ 2 * (15 * (d : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a9 : (2 * E) * (E * (d + 6)) + 1 ≤ E ^ 2 * (2 * (d + 6) + 1) := by
      have e : (2 * E) * (E * (d + 6)) = E ^ 2 * (2 * (d + 6)) := by ring
      rw [e, mul_add]
      linarith
    have a10 : E ^ 2 * (17 * (d : ℝ) ^ 8) =
        E ^ 2 * (15 * (d : ℝ) ^ 8) + (d : ℝ) ^ 8 * (2 * E ^ 2) := by ring
    rw [a10]
    linarith
  -- the failure factor
  have h2 : (63 / 64 : ℝ) ^ d ≤ Real.exp (-((d : ℝ) / 64)) := by
    have k1 : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64)) := by
      have k2 := Real.add_one_le_exp (-(1 / 64 : ℝ))
      linarith
    calc (63 / 64 : ℝ) ^ d ≤ Real.exp (-(1 / 64)) ^ d := pow_le_pow_left₀ (by norm_num) k1 d
      _ = Real.exp ((d : ℝ) * (-(1 / 64))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (-((d : ℝ) / 64)) := by
          congr 1
          ring
  have h3 : E ^ 3 * Real.exp (-((d : ℝ) / 64)) ≤ Real.exp (-((d : ℝ) / 100)) := by
    have k1 : E ^ 3 = Real.exp ((3 : ℕ) * ((d : ℝ) / 1000)) := (Real.exp_nat_mul _ 3).symm
    rw [k1, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith
  have hE3 : (0 : ℝ) ≤ E ^ 2 * (17 * (d : ℝ) ^ 8) := by positivity
  calc (Dm : ℝ) * epsV Dm d
      ≤ E * ((E ^ 2 * (17 * (d : ℝ) ^ 8)) * Real.exp (-((d : ℝ) / 64))) := by
        unfold epsV
        refine mul_le_mul hlog (mul_le_mul h1 h2 (by positivity) hE3) (by positivity)
          (by positivity)
    _ = 17 * (d : ℝ) ^ 8 * (E ^ 3 * Real.exp (-((d : ℝ) / 64))) := by ring
    _ ≤ 17 * (d : ℝ) ^ 8 * Real.exp (-((d : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 17 * 100 ^ 8 * (((d : ℝ) / 100) ^ 8 * Real.exp (-((d : ℝ) / 100))) := by ring

/-- **The union bound tends to zero.**  For every `ε` there is a threshold for `d₀` past
which every `Dm` with `1000 log Dm ≤ d₀` has failure probability at most `ε`. -/
theorem epsD_small {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ d Dm : ℕ, d1 ≤ d →
    (Dm : ℝ) ≤ Real.exp (d / 1000) → (Dm : ℝ) * epsV Dm d ≤ e := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
  have h2 : Tendsto (fun d : ℕ => (d : ℝ) / 100) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h3 := (h1.comp h2).const_mul (17 * 100 ^ 8 : ℝ)
  rw [mul_zero] at h3
  obtain ⟨d1, hd1⟩ := eventually_atTop.mp (h3.eventually_lt_const he)
  refine ⟨max d1 1, fun d Dm hd hlog => ?_⟩
  have h4 := hd1 d ((le_max_left _ _).trans hd)
  have h5 := epsD_le ((le_max_right _ _).trans hd) hlog
  exact h5.trans h4.le

/-- With `d₀ = ⌈1000 log (2 Dm)⌉` the hypotheses of `path_fail` on the sizes hold. -/
theorem size_hyp {Dm d : ℕ} (hD : 1 ≤ Dm) (hd : 1000 * Real.log (2 * Dm) ≤ d) :
    (Dm : ℝ) ≤ Real.exp (d / 1000) ∧ (Dm : ℝ) < (3 / 2 : ℝ) ^ (d - 2) ∧
      (Dm : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2 := by
  have hD1 : (1 : ℝ) ≤ Dm := by exact_mod_cast hD
  have h0 : 2 * (Dm : ℝ) ≤ Real.exp (d / 1000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  -- `d ≥ 1000 log 2 > 600`
  have hbig : 600 ≤ d := by
    have k1 : Real.log 2 ≤ Real.log (2 * Dm) := Real.log_le_log (by norm_num) (by linarith)
    have k2 := Real.log_two_gt_d9
    have k3 : (600 : ℝ) ≤ d := by linarith
    exact_mod_cast k3
  have hbase : Real.exp ((d : ℝ) / 1000) ≤ (3 / 2 : ℝ) ^ (d - 4) := by
    have k1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have hm3 : 596 ≤ m := by omega
    have hm3' : (596 : ℝ) ≤ m := by exact_mod_cast hm3
    have k2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have k3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      by_contra hlt
      have k4 : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 :=
        pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num)
      rw [k3] at k4
      norm_num at k4
      linarith
    have k5 : d - 4 = m := by omega
    rw [k5]
    calc Real.exp ((d : ℝ) / 1000) ≤ Real.exp ((m : ℝ) * (1 / 3)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hm]
          push_cast
          linarith
      _ = Real.exp (1 / 3) ^ m := Real.exp_nat_mul _ m
      _ ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le k2 m
  have h1 : (3 / 2 : ℝ) ^ (d - 4) ≤ (3 / 2 : ℝ) ^ (d - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (3 / 2 : ℝ) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : (0 : ℝ) < (1 / 2) ^ (d - 4) := by positivity
  have h4 : (2 : ℝ) ^ (d - 4) * (1 / 2 : ℝ) ^ (d - 4) = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : (Dm : ℝ) ≤ (2 : ℝ) ^ (d - 4) / 2 := by linarith
  calc (Dm : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) / 2 * (1 / 2 : ℝ) ^ (d - 4) :=
        mul_le_mul_of_nonneg_right h5 h3.le
    _ = (2 : ℝ) ^ (d - 4) * (1 / 2 : ℝ) ^ (d - 4) / 2 := by ring
    _ = 1 / 2 := by rw [h4]

end Smallness

/-! ### Averaging over the root -/

section Averaging

open MeasureTheory

variable {X α ι : Type*} [MeasurableSpace X]

/-- **Fixed delay arrays with a small failure set.**  If at almost every spatial point the
arrays fail with probability at most `e`, some realization fails on a set of measure at most
`e` times the total. -/
theorem exists_good_arrays (nu : Measure X) [IsFiniteMeasure nu] (Om : Finset α) (W : α → ℝ)
    (hW : ∀ w ∈ Om, 0 ≤ W w) (h1 : ∑ w ∈ Om, W w = 1) (F : α → Set X)
    (hF : ∀ w ∈ Om, MeasurableSet (F w)) {e : ℝ}
    (h : ∀ᵐ t ∂nu, pr Om W (fun w => t ∈ F w) ≤ e) :
    ∃ w ∈ Om, nu.real (F w) ≤ e * nu.real Set.univ := by
  have hne : Om.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨w0, hw0, hmin⟩ := exists_min_image Om (fun w => nu.real (F w)) hne
  refine ⟨w0, hw0, ?_⟩
  have hint : ∀ w ∈ Om, Integrable (fun t => W w * (F w).indicator (1 : X → ℝ) t) nu :=
    fun w hw => ((integrable_const (1 : ℝ)).indicator (hF w hw)).const_mul (W w)
  have e1 : ∑ w ∈ Om, W w * nu.real (F w) =
      ∫ t, ∑ w ∈ Om, W w * (F w).indicator (1 : X → ℝ) t ∂nu := by
    rw [integral_finsetSum Om hint]
    refine sum_congr rfl fun w hw => ?_
    rw [integral_const_mul, integral_indicator_one (hF w hw)]
  have e2 : ∫ t, ∑ w ∈ Om, W w * (F w).indicator (1 : X → ℝ) t ∂nu ≤ ∫ _t, e ∂nu := by
    refine integral_mono_ae (integrable_finsetSum Om hint) (integrable_const e) ?_
    filter_upwards [h] with t ht
    refine le_trans (le_of_eq ?_) ht
    unfold pr
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hm : t ∈ F w
    · rw [if_pos hm, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
    · rw [if_neg hm, Set.indicator_of_notMem hm, mul_zero]
  rw [integral_const, smul_eq_mul] at e2
  calc nu.real (F w0) = ∑ w ∈ Om, W w * nu.real (F w0) := by rw [← sum_mul, h1, one_mul]
    _ ≤ ∑ w ∈ Om, W w * nu.real (F w) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hmin w hw) (hW w hw)
    _ ≤ nu.real Set.univ * e := by
        rw [e1]
        exact e2
    _ = e * nu.real Set.univ := mul_comm _ _

/-- **Exceptional roots.**  The first cells where a marking fails are disjoint and contained
in the failure set, so their total length is at most its measure. -/
theorem first_failure_length (nu : Measure X) [IsFiniteMeasure nu] (I : Finset ι)
    (cell : ι → Set X) (F : Set X) (hd : Set.PairwiseDisjoint (I : Set ι) cell)
    (hm : ∀ i ∈ I, MeasurableSet (cell i)) (hF : ∀ i ∈ I, cell i ⊆ F) :
    ∑ i ∈ I, nu.real (cell i) ≤ nu.real F := by
  rw [← measureReal_biUnion_finset hd hm]
  exact measureReal_mono (Set.iUnion₂_subset hF)

end Averaging

/-! ### Lemma 6.3 assembled -/

section Final

open MeasureTheory

variable {X τ V : Type*} [MeasurableSpace X] [Fintype V]

/-- **Lemma 6.3, exceptional roots.**  Attach to every spatial point `t` of the root its
path: tags, distances and list sizes `P t`, and an injective identification `io t` of its
admission indices with the vertices of the whole tree.  For every `ε` and all sufficiently
large `d₀ ≥ 1000 log (2 Dm)`, one realization of the delay arrays makes the failure set
have measure at most `ε |R|`; no bound on the number of vertices or on the depth enters. -/
theorem exceptional_roots {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ (d Dm : ℕ), d1 ≤ d → 1 ≤ Dm →
    1000 * Real.log (2 * Dm) ≤ d →
    ∀ (nu : Measure X) [IsFiniteMeasure nu] (P : X → PathData τ) (hP : ∀ t, (P t).d0 = d)
      (io : X → ℕ → V) (s0 : ℤ) (b : ℕ),
      (∀ t, Set.InjOn (io t) ((Icc 1 Dm : Finset ℕ) : Set ℕ)) → (∀ t s, (P t).size s ≤ Dm) →
      (∀ x y : Fin d → V → ℕ, MeasurableSet {t | PathFails (P t) (io t) s0 b
        (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))}) →
      ∃ x ∈ Omr V d d, ∃ y ∈ Omr V d d,
        nu.real {t | PathFails (P t) (io t) s0 b
          (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))} ≤
            e * nu.real Set.univ := by
  obtain ⟨d1, hd1⟩ := epsD_small he
  refine ⟨max d1 36, fun d Dm hd hDm hlog nu _ P hP io s0 b hio hD hmeas => ?_⟩
  obtain ⟨k1, k2, k3⟩ := size_hyp hDm hlog
  have hd36 : 36 ≤ d := (le_max_right _ _).trans hd
  have hsmall := hd1 d Dm ((le_max_left _ _).trans hd) k1
  -- one path; the equality `(P t).d0 = d` is eliminated by substitution
  have key : ∀ (q : PathData τ) (hq : q.d0 = d) (j : ℕ → V), Set.InjOn j ((Icc 1 Dm : Finset ℕ) : Set ℕ) →
      (∀ s, q.size s ≤ Dm) →
      pr (Omr V d d ×ˢ Omr V d d) (W2 d) (fun z => PathFails q j s0 b
        (fun ρ => z.1 (Fin.cast hq ρ), fun ρ => z.2 (Fin.cast hq ρ))) ≤ e := by
    intro q hq j hj hsz
    subst hq
    refine le_trans ?_ hsmall
    refine path_fail (p := q) (io := j) hj hsz hd36 (fun s => ?_) k3 s0 b
    refine lt_of_le_of_lt ?_ k2
    exact_mod_cast hsz s
  have hsum : ∑ z ∈ Omr V d d ×ˢ Omr V d d, W2 d z = 1 := by
    rw [sum_product]
    show ∑ x ∈ Omr V d d, ∑ y ∈ Omr V d d, Wr d x * Wr d y = 1
    rw [← sum_mul_sum, Wr_sum, one_mul]
  obtain ⟨z, hz, hle⟩ := exists_good_arrays nu (Omr V d d ×ˢ Omr V d d) (W2 d)
    (fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)) hsum
    (fun z => {t | PathFails (P t) (io t) s0 b
      (fun ρ => z.1 (Fin.cast (hP t) ρ), fun ρ => z.2 (Fin.cast (hP t) ρ))})
    (fun z _ => hmeas z.1 z.2)
    (Filter.Eventually.of_forall fun t => key (P t) (hP t) (io t) (hio t) (hD t))
  obtain ⟨hz1, hz2⟩ := mem_product.mp hz
  exact ⟨z.1, hz1, z.2, hz2, hle⟩

end Final

end

end TrilinearHilbert.Manuscript.Mask

/-!
# Lemma 6.3 (pp. 41-43): the construction only sees the past

The colours and the groups at a cell are defined along a path.  To use them on a tree one needs that they depend only on the path down
to the cell.

* `structure Agree` — two path data which agree down to the depth `S`: sizes, tags and delays of the vertices admitted there;
* `Agree.prim_eq`, `Agree.high_eq`, `Agree.data_eq`, **`Agree.colour_eq`**, **`Agree.groupOf_eq`** — the selected data agree;
* **`Agree.central`**, **`Agree.inMask`** — so do the central vertices and the masks;
* `groupOf_shift` — the groups depend only on the absolute depth; `mark_rng` — the ranges of the selected data;
  `colour_metadata2`, **`groupOf_col2`**, `groupOf_col` — equal colours have equal group colours, also on two different paths.
-/

namespace TrilinearHilbert.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

section Local

variable {τ : Type*}

/-- **Two path data which agree down to the depth `S`.** -/
structure Agree (p p' : PathData τ) (S : ℤ) : Prop where
  d0 : p'.d0 = p.d0
  H : p'.Hmax = p.Hmax
  d : p'.d = p.d
  size : ∀ s ≤ S, p'.size s = p.size s
  tag : ∀ i ∈ Icc 1 (p.size S), p'.tag i = p.tag i
  D : ∀ ρ, ∀ i ∈ Icc 1 (p.size S), p'.D ρ i = p.D ρ i
  E : ∀ ρ, ∀ i ∈ Icc 1 (p.size S), p'.E ρ i = p.E ρ i

variable {p p' : PathData τ} {S : ℤ}

theorem Agree.symm (h : Agree p p' S) : Agree p' p S := by
  have e := h.size S le_rfl
  refine ⟨h.d0.symm, h.H.symm, h.d.symm, fun s hs => (h.size s hs).symm, fun i hi => ?_, fun ρ i hi => ?_, fun ρ i hi => ?_⟩
  all_goals rw [e] at hi
  · exact (h.tag i hi).symm
  · exact (h.D ρ i hi).symm
  · exact (h.E ρ i hi).symm

theorem Agree.b2_eq (h : Agree p p' S) : p'.b2 = p.b2 := by
  unfold PathData.b2
  rw [h.H]

theorem Agree.b1_eq (h : Agree p p' S) : p'.b1 = p.b1 := by
  unfold PathData.b1
  rw [h.b2_eq, h.d0, h.H]

theorem Agree.R_eq (h : Agree p p' S) (l : ℕ) : p'.R l = p.R l := by
  unfold PathData.R
  rw [h.b2_eq, h.d0]

theorem Agree.step_eq (h : Agree p p' S) : p'.step = p.step := by
  unfold PathData.step
  rw [h.b1_eq, h.d0]

/-- The frozen metrics agree when the frozen prefix is present. -/
theorem Agree.dm_eq (h : Agree p p' S) {G : GroupData} (hG : G.W ⊆ Icc 1 (p.size S)) (l : ℕ) (x y : τ) :
    dm p' G l x y = dm p G l x y := by
  have key : ∀ {A B : Finset ℝ} (_ : A = B) (hA : A.Nonempty) (hB : B.Nonempty), A.max' hA = B.max' hB := by
    intro A B e hA hB
    subst e
    rfl
  have h1 : ∀ (z : τ) (s : ℤ), prof p' G z s = prof p G z s := by
    intro z s
    have h2 : profSet p' G z s = profSet p G z s := by
      have h3 : ((G.W.erase G.z).image fun w => p'.b1 * (p'.D G.col.round w : ℝ) - p'.d s (p'.tag w) z) =
          (G.W.erase G.z).image fun w => p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) z := by
        refine image_congr fun w hw => ?_
        have hw' := hG (mem_of_mem_erase (mem_coe.1 hw))
        show p'.b1 * (p'.D G.col.round w : ℝ) - p'.d s (p'.tag w) z = p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) z
        rw [h.b1_eq, h.D _ w hw', h.d, h.tag w hw']
      unfold profSet
      rw [h3, h.b1_eq]
    exact key h2 _ _
  have h4 : ∀ (z : τ) (s : ℤ), cprof p' G l z s = cprof p G l z s := by
    intro z s
    unfold cprof T U
    rw [h.b1_eq, h.step_eq, h1]
  unfold dm
  exact iSup_congr fun s => by rw [h4, h4]

/-! ### The frozen prefix of the current context -/

theorem W_none {G : GroupData} (h : G.col.level = none) : G.W = Icc 1 G.z := by
  unfold GroupData.W
  simp only [h]

theorem W_some {G : GroupData} {e : ℕ} (h : G.col.level = some e) : G.W = Icc 1 ((2 * G.block + 1) * 2 ^ e - 1) := by
  unfold GroupData.W
  simp only [h]

/-- The frozen prefix of the current context consists of present vertices. -/
theorem ctx_W (p : PathData τ) (v : ℕ) (s0 : ℤ) (n l : ℕ) :
    (ctx (prim p v s0 n) (coh p v s0 n) l).W ⊆ Icc 1 (p.size (s0 + n)) := by
  have hlev : ∀ (x : Option (ℕ × ℤ × ℕ)) (c : ℕ), (ctx x c l).col.level = if c = 0 then none else some (c - 1) := fun _ _ => rfl
  have hblk : ∀ (x : Option (ℕ × ℤ × ℕ)) (c : ℕ), (ctx x c l).block = if c = 0 then 0 else (x.getD (0, 0, 0)).2.2 / 2 ^ c :=
    fun _ _ => rfl
  have hz : ∀ (x : Option (ℕ × ℤ × ℕ)) (c : ℕ), (ctx x c l).z = (x.getD (0, 0, 0)).2.2 := fun _ _ => rfl
  intro w hw
  cases hx : prim p v s0 n with
  | none =>
    have hc : coh p v s0 n = 0 := by
      unfold coh
      simp only [hx]
    rw [hx, hc, W_none (G := ctx none 0 l) (by rw [hlev, if_pos rfl]), hz, Option.getD_none] at hw
    have h1 := mem_Icc.1 hw
    have h2 : w ≤ 0 := h1.2
    omega
  | some x =>
    obtain ⟨ρ, g, z⟩ := x
    obtain ⟨_, h1, _, _⟩ := pickFirst_spec hx
    have hz1 : z ≤ p.size (s0 + n) := (mem_Icc.1 h1).2
    have hc : coh p v s0 n = cohCode z (p.size (s0 + n)) := by
      unfold coh
      simp only [hx]
    rw [hx] at hw
    by_cases h0 : coh p v s0 n = 0
    · rw [h0, W_none (G := ctx (some (ρ, g, z)) 0 l) (by rw [hlev, if_pos rfl]), hz, Option.getD_some] at hw
      have h2 := mem_Icc.1 hw
      have h3 : w ≤ z := h2.2
      exact mem_Icc.2 ⟨h2.1, h3.trans hz1⟩
    · obtain ⟨e, he⟩ : ∃ e, coh p v s0 n = e + 1 := ⟨coh p v s0 n - 1, by omega⟩
      have h4 : (ctx (some (ρ, g, z)) (e + 1) l).col.level = some e := by
        rw [hlev, if_neg (Nat.succ_ne_zero e), Nat.add_sub_cancel]
      have h5 : (ctx (some (ρ, g, z)) (e + 1) l).block = z / 2 ^ (e + 1) := by
        rw [hblk, if_neg (Nat.succ_ne_zero e), Option.getD_some]
      rw [he, W_some h4, h5] at hw
      have hsz : p.size (s0 + n) < 2 ^ p.size (s0 + n) := Nat.lt_two_pow_self
      obtain ⟨_, h6⟩ := cohCode_succ hz1 hsz (hc.symm.trans he)
      have h7 : (2 * (z / 2 ^ (e + 1)) + 1) * 2 ^ e ≤ p.size (s0 + n) := by
        rw [← h6]
        exact Nat.div_mul_le_self _ _
      have h8 := mem_Icc.1 hw
      exact mem_Icc.2 ⟨h8.1, (h8.2.trans (Nat.sub_le _ _)).trans h7⟩

/-! ### The selected data -/

theorem table_congr {P P' : ℕ → Finset ℕ} {sc sc' : ℕ → ℕ → ℕ → ℤ} {R R' n : ℕ} (hR : R' = R) (hP : P' n = P n)
    (hs : ∀ ρ, ∀ w ∈ P n, sc' ρ n w = sc ρ n w) : table P' sc' R' n = table P sc R n := by
  funext ρ g w
  show (ρ < R' ∧ w ∈ P' n ∧ sc' ρ n w = g ∧ ∀ x ∈ P' n, x ≠ w → sc' ρ n x ≤ g - 5) =
    (ρ < R ∧ w ∈ P n ∧ sc ρ n w = g ∧ ∀ x ∈ P n, x ≠ w → sc ρ n x ≤ g - 5)
  rw [hR, hP]
  refine propext (and_congr_right fun _ => and_congr_right fun hw => ?_)
  rw [hs ρ w hw]
  refine and_congr_right fun _ => ?_
  exact forall₂_congr fun x hx => by rw [hs ρ x hx]

theorem Agree.pres_eq (h : Agree p p' S) {s0 : ℤ} {n : ℕ} (hn : s0 + n ≤ S) : pres p' s0 n = pres p s0 n := by
  unfold pres
  rw [h.size _ hn]

variable {v : ℕ} {s0 : ℤ} {n : ℕ}

theorem Agree.prim_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : prim p' v s0 n = prim p v s0 n := by
  have h1 : table (pres p' s0) (score1 p' v s0) p'.d0 n = table (pres p s0) (score1 p v s0) p.d0 n := by
    refine table_congr h.d0 (h.pres_eq hn) fun ρ w hw => ?_
    have hw' := mem_of_le hn hw
    unfold score1
    rw [h.D ρ w hw', h.d, h.tag w hw', h.tag v hv, h.b1_eq]
  unfold prim
  rw [h1]

theorem Agree.coh_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : coh p' v s0 n = coh p v s0 n := by
  unfold coh
  rw [h.prim_eq hv hn, h.size _ hn]

theorem Agree.ball_eq (h : Agree p p' S) {G : GroupData} (hG : G.W ⊆ Icc 1 (p.size S)) (hv : v ∈ Icc 1 (p.size S)) {s : ℤ}
    (hs : s ≤ S) (l : ℕ) (r : ℝ) : ball p' G l r v s = ball p G l r v s := by
  unfold ball
  rw [h.size s hs]
  refine filter_congr fun w hw => ?_
  rw [h.dm_eq hG, h.tag v hv, h.tag w (mem_of_le hs hw)]

theorem Agree.selL_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : selL p' v s0 n = selL p v s0 n := by
  have h1 : ballLog p' v s0 (prim p v s0 n) (coh p v s0 n) n = ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n := by
    funext l
    unfold ballLog
    rw [h.R_eq, h.ball_eq (fun w hw => mem_of_le hn (ctx_W p v s0 n 0 hw)) hv hn]
  unfold selL
  rw [h.d0, h.prim_eq hv hn, h.coh_eq hv hn, h1]

theorem Agree.high_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : high p' v s0 n = high p v s0 n := by
  have h1 : table (pres p' s0) (score2 p' v (prim p v s0 n) (coh p v s0 n) (selL p v s0 n).1) p'.d0 n =
      table (pres p s0) (score2 p v (prim p v s0 n) (coh p v s0 n) (selL p v s0 n).1) p.d0 n := by
    refine table_congr h.d0 (h.pres_eq hn) fun ρ w hw => ?_
    have hw' := mem_of_le hn hw
    unfold score2
    rw [h.E ρ w hw', h.dm_eq (fun u hu => mem_of_le hn (ctx_W p v s0 n 0 hu)), h.tag w hw', h.tag v hv, h.b2_eq]
  unfold high
  rw [h.prim_eq hv hn, h.coh_eq hv hn, h.selL_eq hv hn, h1]

theorem Agree.data_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : data p' v s0 n = data p v s0 n := by
  unfold data
  rw [h.prim_eq hv hn, h.coh_eq hv hn, h.selL_eq hv hn, h.high_eq hv hn]

/-- **The colours agree.** -/
theorem Agree.colour_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) : colour p' v s0 n = colour p v s0 n := by
  have hd : ∀ m ≤ n, data p' v s0 m = data p v s0 m := by
    intro m hm
    have h1 : (m : ℤ) ≤ n := by exact_mod_cast hm
    exact h.data_eq hv (by linarith)
  have h1 : ch (data p' v s0) 0 n = ch (data p v s0) 0 n := by
    unfold ch
    refine congrArg card (filter_congr fun s hs => ?_)
    have h2 := (mem_Ico.1 hs).2
    rw [hd s h2.le, hd (s + 1) h2]
  have h3 : metaCode p' v s0 n = metaCode p v s0 n := by
    unfold metaCode metaDigits digit
    rw [h.d0, h.prim_eq hv hn, h.coh_eq hv hn, h.selL_eq hv hn, h.high_eq hv hn]
  unfold colour
  rw [h1, h3, h.d0]

/-- **The groups agree.** -/
theorem Agree.groupOf_eq (h : Agree p p' S) (hv : v ∈ Icc 1 (p.size S)) (hn : s0 + n ≤ S) :
    groupOf p' v s0 n = groupOf p v s0 n := by
  unfold groupOf
  rw [h.prim_eq hv hn, h.coh_eq hv hn, h.selL_eq hv hn, h.high_eq hv hn]

/-- **The central vertices agree.** -/
theorem Agree.central (h : Agree p p' S) {G : GroupData} {s : ℤ} (hs : s ≤ S) (hc : Central p G s v) : Central p' G s v := by
  have hW : G.W ⊆ Icc 1 (p.size S) := fun w hw => mem_of_le hs (W_subset hc hw)
  have hv := mem_of_le hs hc.v_mem
  have hz := mem_of_le hs hc.z_mem
  have ha := mem_of_le hs hc.a_mem
  have hsz := h.size s hs
  refine
    { v_mem := by rw [hsz]; exact hc.v_mem
      z_mem := by rw [hsz]; exact hc.z_mem
      a_mem := by rw [hsz]; exact hc.a_mem
      z_score := ?_
      z_gap := fun w hw hne => ?_
      cohort := by rw [hsz]; exact hc.cohort
      l_pos := hc.l_pos
      l_lt := by rw [h.d0]; exact hc.l_lt
      low_ge := ?_
      high_lt := ?_
      a_score := ?_
      a_gap := fun w hw hne => ?_ }
  · rw [h.D _ _ hz, h.d, h.tag _ hz, h.tag _ hv, h.b1_eq]
    exact hc.z_score
  · rw [hsz] at hw
    have hw' := mem_of_le hs hw
    rw [h.D _ _ hw', h.d, h.tag _ hw', h.tag _ hv, h.b1_eq]
    exact hc.z_gap w hw hne
  · rw [h.R_eq, h.ball_eq hW hv hs]
    exact hc.low_ge
  · rw [h.R_eq, h.ball_eq hW hv hs]
    exact hc.high_lt
  · rw [h.E _ _ ha, h.dm_eq hW, h.tag _ ha, h.tag _ hv, h.b2_eq]
    exact hc.a_score
  · rw [hsz] at hw
    have hw' := mem_of_le hs hw
    rw [h.E _ _ hw', h.dm_eq hW, h.tag _ hw', h.tag _ hv, h.b2_eq]
    exact hc.a_gap w hw hne

/-- **The masks agree.** -/
theorem Agree.inMask (h : Agree p p' S) {G : GroupData} {pad : ℝ} {s : ℤ} (hs : s ≤ S) (hb : InMask p G pad s v) :
    InMask p' G pad s v := by
  obtain ⟨h1, s1, hs1, v0, hc, h2, h3, h4⟩ := hb
  have hs2 := hs1.trans hs
  have hW : G.W ⊆ Icc 1 (p.size S) := fun w hw => mem_of_le hs2 (W_subset hc hw)
  have hv := mem_of_le hs h1
  have hz := mem_of_le hs2 hc.z_mem
  have hv0 := mem_of_le hs2 hc.v_mem
  refine ⟨by rw [h.size s hs]; exact h1, s1, hs1, v0, h.central hs2 hc, ?_, ?_, ?_⟩
  · rw [h.b1_eq, h.D _ _ hz, h.d, h.tag _ hz, h.tag _ hv]
    exact h2
  · rw [h.dm_eq hW, h.tag _ hv, h.tag _ hv0]
    exact h3
  · rw [h.dm_eq hW, h.tag _ hv, h.tag _ hv0, h.R_eq]
    exact h4

/-! ### Groups and colours -/

/-- The groups depend only on the absolute depth. -/
theorem groupOf_shift (q : PathData τ) (v : ℕ) (s0 : ℤ) (m k : ℕ) : groupOf q v s0 (m + k) = groupOf q v (s0 + m) k := by
  unfold groupOf
  rw [prim_shift, coh_shift, selL_shift, high_shift]

theorem digit_inj {y y' : ℕ} (hy : y ≤ p.d0 + 1) (hy' : y' ≤ p.d0 + 1) (h : digit p y = digit p y') : y = y' := by
  unfold digit at h
  omega

/-- **The ranges of the selected data** of a marked vertex. -/
theorem mark_rng {q : PathData τ} (hs : ∀ s, (q.size s : ℝ) < (3 / 2 : ℝ) ^ (q.d0 - 2)) {u : ℕ} {t : ℤ} {m : ℕ} (hu : u ∈ pres q t 0)
    (q1 : prim q u t m ≠ none) (q2 : high q u t m ≠ none) : ∃ ρ g z ρ' g' a, prim q u t m = some (ρ, g, z) ∧
      high q u t m = some (ρ', g', a) ∧ ρ ≤ q.d0 + 1 ∧ 0 ≤ g ∧ g.toNat ≤ q.d0 + 1 ∧ coh q u t m ≤ q.d0 + 1 ∧ (selL q u t m).1 ≤ q.d0 + 1 ∧
        (selL q u t m).2 ≤ q.d0 + 1 ∧ ρ' ≤ q.d0 + 1 ∧ 0 ≤ g' ∧ g'.toNat ≤ q.d0 + 1 := by
  have hc := central_of_data hu hs q1 q2
  obtain ⟨⟨ρ, g, z⟩, hx⟩ := Option.ne_none_iff_exists'.mp q1
  obtain ⟨⟨ρ', g', a⟩, hy⟩ := Option.ne_none_iff_exists'.mp q2
  obtain ⟨x0, _, _, _⟩ := pickFirst_spec hx
  obtain ⟨y0, _, _, _⟩ := pickFirst_spec hy
  have eg : (groupOf q u t m).col.g = g := by
    show ((prim q u t m).getD (0, 0, 0)).2.1 = g
    rw [hx, Option.getD_some]
  have eg' : (groupOf q u t m).col.g2 = g' := by
    show ((high q u t m).getD (0, 0, 0)).2.1 = g'
    rw [hy, Option.getD_some]
  have g0 := g_nonneg hc
  have g0' := g2_nonneg hc
  have s1 := hc.z_score
  have s2 := hc.a_score
  have f1 : 0 ≤ ⌊q.d (t + m) (q.tag (groupOf q u t m).z) (q.tag u) / q.b1⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (q.d_nonneg _ _ _) b1_pos.le)
  have hl : (selL q u t m).1 < q.d0 := hc.l_lt
  have f2 : 0 ≤ ⌊dm q (groupOf q u t m) ((groupOf q u t m).col.l + 1) (q.tag (groupOf q u t m).a) (q.tag u) / q.b2⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (dm_nonneg hc.l_lt _ _) b2_pos.le)
  have d1 : (q.D (groupOf q u t m).col.round (groupOf q u t m).z : ℤ) ≤ q.d0 := by exact_mod_cast q.D_le _ _
  have d2 : (q.E (groupOf q u t m).col.hround (groupOf q u t m).a : ℤ) ≤ q.d0 := by exact_mod_cast q.E_le _ _
  rw [eg] at g0 s1
  rw [eg'] at g0' s2
  have hcoh : coh q u t m ≤ q.d0 := by
    have e : coh q u t m = cohCode z (q.size (t + m)) := by
      unfold coh
      simp only [hx]
    obtain ⟨_, x1, _, _⟩ := pickFirst_spec hx
    have hsz := size_lt_two_pow hs (t + m)
    have hz1 : z ≤ q.size (t + m) := (mem_Icc.1 x1).2
    rw [e]
    exact (cohCode_mem (lt_of_le_of_lt hz1 hsz) hsz).1
  have hn : (selL q u t m).2 ≤ q.d0 + 1 := by
    have e1 : (3 / 2 : ℝ) ^ (selL q u t m).2 ≤ ((ball q (groupOf q u t m) (groupOf q u t m).col.l
      (q.R (groupOf q u t m).col.l) u (t + m)).card : ℝ) := hc.low_ge
    have e2 : ((ball q (groupOf q u t m) (groupOf q u t m).col.l (q.R (groupOf q u t m).col.l) u (t + m)).card : ℝ) ≤
        q.size (t + m) := by
      have e3 := card_filter_le (Icc 1 (q.size (t + m)))
        fun w => dm q (groupOf q u t m) (groupOf q u t m).col.l (q.tag u) (q.tag w) ≤ q.R (groupOf q u t m).col.l
      rw [Nat.card_Icc, Nat.add_sub_cancel] at e3
      exact_mod_cast e3
    have e4 := (e1.trans e2).trans_lt (hs (t + m))
    have e5 : (selL q u t m).2 < q.d0 - 2 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3 / 2)).1 e4
    omega
  exact ⟨ρ, g, z, ρ', g', a, hx, hy, by omega, g0, by omega, by omega, by omega, hn, by omega, g0', by omega⟩

/-- The metadata are determined by the colour, for the data on two paths. -/
theorem colour_metadata2 (h0 : p'.d0 = p.d0) {v v' : ℕ} {s0 s0' : ℤ} {n n' : ℕ} (h : colour p v s0 n = colour p' v' s0' n') :
    metaDigits p v s0 n = metaDigits p' v' s0' n' := by
  have h1 := metaCode_lt (p := p) (v := v) (s0 := s0) n
  have h2 := metaCode_lt (p := p') (v := v') (s0 := s0') n'
  have h3 : colour p v s0 n % (p.d0 + 2) ^ 7 = metaCode p v s0 n := by
    unfold colour
    rw [Nat.mul_add_mod_of_lt h1]
  have h4 : colour p' v' s0' n' % (p.d0 + 2) ^ 7 = metaCode p' v' s0' n' := by
    rw [← h0]
    unfold colour
    rw [Nat.mul_add_mod_of_lt h2]
  have h5 : metaCode p v s0 n = metaCode p' v' s0' n' := by rw [← h3, ← h4, h]
  unfold metaCode at h5
  rw [h0] at h5
  have h6 : ∀ y ∈ metaDigits p' v' s0' n', y < p.d0 + 2 := by
    rw [← h0]
    exact metaDigits_lt n'
  exact Nat.ofDigits_inj_of_len_eq (by omega) rfl (metaDigits_lt n) h6 h5

/-- **Equal metadata give equal group colours**, for two marked vertices on two paths. -/
theorem groupOf_col2 (h0 : p'.d0 = p.d0) (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2))
    (hsize' : ∀ s, (p'.size s : ℝ) < (3 / 2 : ℝ) ^ (p'.d0 - 2)) {v v' : ℕ} {s0 s0' : ℤ} {n n' : ℕ}
    (hv : v ∈ pres p s0 0) (hv' : v' ∈ pres p' s0' 0) (h1 : prim p v s0 n ≠ none) (h2 : high p v s0 n ≠ none)
    (h1' : prim p' v' s0' n' ≠ none) (h2' : high p' v' s0' n' ≠ none) (h : metaDigits p v s0 n = metaDigits p' v' s0' n') :
    (groupOf p v s0 n).col = (groupOf p' v' s0' n').col := by
  obtain ⟨ρ, g, z, ρ', g', a, hx, hy, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := mark_rng hsize hv h1 h2
  obtain ⟨σ, f, z', σ', f', a', hx', hy', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := mark_rng hsize' hv' h1' h2'
  have hd : ∀ y, digit p' y = digit p y := fun y => by
    unfold digit
    rw [h0]
  rw [h0] at b1 b3 b4 b5 b6 b7 b9
  unfold metaDigits at h
  rw [hx, hx', hy, hy'] at h
  simp only [hd, List.cons.injEq, and_true] at h
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := h
  have e1 : ρ = σ := digit_inj a1 b1 m1
  have e2 : g = f := by
    have h3 := digit_inj a3 b3 m2
    omega
  have e3 := digit_inj a4 b4 m3
  have e4 := digit_inj a5 b5 m4
  have e5 := digit_inj a6 b6 m5
  have e6 : ρ' = σ' := digit_inj a7 b7 m6
  have e7 : g' = f' := by
    have h3 := digit_inj a9 b9 m7
    omega
  unfold groupOf ctx
  rw [hx, hx', hy, hy', e3, e4, e5, e1, e2, e6, e7] <;> rfl

/-- **Equal metadata give equal group colours**, for two marked vertices. -/
theorem groupOf_col (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2)) {v v' : ℕ} {s0 s0' : ℤ} {n n' : ℕ}
    (hv : v ∈ pres p s0 0) (hv' : v' ∈ pres p s0' 0) (h1 : prim p v s0 n ≠ none) (h2 : high p v s0 n ≠ none)
    (h1' : prim p v' s0' n' ≠ none) (h2' : high p v' s0' n' ≠ none) (h : metaDigits p v s0 n = metaDigits p v' s0' n') :
    (groupOf p v s0 n).col = (groupOf p v' s0' n').col := groupOf_col2 rfl hsize hsize hv hv' h1 h2 h1' h2' h

end Local

end

end TrilinearHilbert.Manuscript.Mask
