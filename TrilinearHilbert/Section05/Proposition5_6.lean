/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_6
import TrilinearHilbert.Section05.Corollary5_2
import TrilinearHilbert.Section05.Lemma5_3
import TrilinearHilbert.Section05.Lemma5_4
import TrilinearHilbert.Section05.Lemma5_5

/-!
# Proposition 5.6 (pp. 35–36): truncating the two high positions

## Contents

1. Proposition 5.6 (pp. 35–36): the delayed high fits
2. Proposition 5.6 (pp. 35–36): the pair estimates for the arguments (9)
3. Proposition 5.6 (p. 35): one pair of low labels
4. Atom complexity of the predictor columns (pp. 32, 35, 38)
5. Proposition 5.6 (p. 35): the sum over pair-birth roots
6. Proposition 5.6 (p. 35): the number of predictors
7. Proposition 5.6: list fits are the projections of the column spaces
8. Proposition 5.6: from inherited lists on words to families of labelled columns
9. Proposition 5.6 (p. 35): one pair of low atoms, for trees of lists
10. Proposition 5.6 (p. 35): the sum over all pairs of low labels
11. Proposition 5.6 (pp. 35–36): the lists of columns
12. Proposition 5.6 (p. 35): the choice of the parameters
13. Proposition 5.6 (p. 35): one pair of low columns, with the parameters chosen
14. Proposition 5.6 (p. 35): the error on one segment
15. Proposition 5.6 (pp. 35–36): truncating the two high positions
16. Proposition 5.6: the older families
17. Proposition 5.6 for the tuples of Lemma 5.5 (pp. 33–37)
-/

/-!
# Proposition 5.6 (pp. 35–36): the delayed high fits

At projection depth `h = s + K` a residual is tested on the coarse cell of depth `s`.  On a coarse cell
`w` the approximant is the function `dly` whose restriction to each descendant `v ++ w`, `|v| = K`, is the
physical part of the projection on the columns available there: the predetermined predictor columns
`pre (v ++ w)` and the common extra columns of `w`.

Predictor columns with private weight `√ε` have the same span as the columns `ψ̄/√ε` with private weight
one, so all private weights are one here and predictor columns are bounded by a constant `B`.

* `defect_sublist` — more columns, smaller distance;
* `av K w F` — the mean of `F` over the descendants of `w` of relative depth `K`;
* `dly`, `dly_two`, `dly_res_two`, `dly_sup` — the delayed approximant and its bounds;
* `DD` — the mean squared distance; `DD_split`, **`DD_gain`** (the joint gain, p. 36);
* **`delayed_fits`** — the greedy construction with coarse stopping cells: it is the tree of
  `Section05/Lemma5_4.lean` for the distance `DD`.
-/

namespace TrilinearHilbert.Manuscript.Ridge

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem syn_cons (x : E) (l : List E) (c : ℕ → ℂ) :
    syn (x :: l) c = syn l (fun v => c (v + 1)) + c 0 • x := by
  unfold syn
  rw [List.length_cons, sum_range_succ']
  rfl

theorem coef_cons (x : E) (l : List E) (c : ℕ → ℂ) :
    coef (x :: l) c = coef l (fun v => c (v + 1)) + ‖c 0‖ ^ 2 := by
  unfold coef
  rw [List.length_cons, sum_range_succ']

/-- Prepend a coefficient. -/
def pcons (z : ℂ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => z
  | v + 1 => c v

/-- Combinations of some of the columns are combinations of all of them. -/
theorem sub_lift {l₁ l₂ : List E} (h : List.Sublist l₁ l₂) :
    ∀ c : ℕ → ℂ, ∃ c', syn l₂ c' = syn l₁ c ∧ coef l₂ c' = coef l₁ c := by
  induction h with
  | slnil => exact fun c => ⟨c, rfl, rfl⟩
  | cons x _ ih =>
    intro c
    obtain ⟨c', h1, h2⟩ := ih c
    refine ⟨pcons 0 c', ?_, ?_⟩
    · rw [syn_cons]
      show syn _ c' + (0 : ℂ) • x = _
      rw [zero_smul, add_zero, h1]
    · rw [coef_cons]
      show coef _ c' + ‖(0 : ℂ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, h2]
  | cons_cons x _ ih =>
    intro c
    obtain ⟨c', h1, h2⟩ := ih fun v => c (v + 1)
    refine ⟨pcons (c 0) c', ?_, ?_⟩
    · rw [syn_cons, syn_cons]
      show syn _ c' + c 0 • x = _
      rw [h1]
    · rw [coef_cons, coef_cons]
      show coef _ c' + ‖c 0‖ ^ 2 = _
      rw [h2]

/-- **More columns, smaller distance.** -/
theorem defect_sublist (x : E) {l₁ l₂ : List E} (h : List.Sublist l₁ l₂) : defect x l₂ ≤ defect x l₁ := by
  obtain ⟨c', h1, h2⟩ := sub_lift h (fit x l₁)
  refine (defect_le x l₂ c').trans (le_of_eq ?_)
  show ‖x - syn l₂ c'‖ ^ 2 + coef l₂ c' = ‖x - syn l₁ (fit x l₁)‖ ^ 2 + coef l₁ (fit x l₁)
  rw [h1, h2]

end

end TrilinearHilbert.Manuscript.Ridge

namespace TrilinearHilbert.Manuscript.TreeFit

open Finset

noncomputable section

variable {E : Type*} [AddCommMonoid E]

theorem lev_cons (n : ℕ) (F : List Bool → E) :
    ∑ w ∈ lev (n + 1), F w = ∑ w ∈ lev n, (F (false :: w) + F (true :: w)) := by
  have hinj : ∀ b : Bool, Function.Injective (List.cons b) := fun b u v h => (List.cons.inj h).2
  have hdis : Disjoint ((lev n).image (List.cons false)) ((lev n).image (List.cons true)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.1 h1
    obtain ⟨v, _, h⟩ := mem_image.1 h2
    exact Bool.noConfusion (List.cons.inj h).1
  have h : lev (n + 1) = (lev n).image (List.cons false) ∪ (lev n).image (List.cons true) := rfl
  rw [h, sum_union hdis, sum_image fun u _ v _ e => hinj false e,
    sum_image fun u _ v _ e => hinj true e, sum_add_distrib]

theorem lev_snoc (F : List Bool → E) (n : ℕ) :
    ∑ w ∈ lev (n + 1), F w = ∑ w ∈ lev n, (F (w ++ [false]) + F (w ++ [true])) := by
  induction n generalizing F with
  | zero =>
    have h : lev 0 = {[]} := rfl
    rw [lev_cons, h, sum_singleton, sum_singleton, List.nil_append, List.nil_append]
  | succ n ih =>
    rw [lev_cons (n + 1) F, ih fun w => F (false :: w) + F (true :: w),
      lev_cons n fun w => F (w ++ [false]) + F (w ++ [true])]
    refine sum_congr rfl fun w _ => ?_
    show (F (false :: (w ++ [false])) + F (true :: (w ++ [false]))) +
        (F (false :: (w ++ [true])) + F (true :: (w ++ [true]))) =
      (F (false :: (w ++ [false])) + F (false :: (w ++ [true]))) +
        (F (true :: (w ++ [false])) + F (true :: (w ++ [true])))
    exact add_add_add_comm _ _ _ _

theorem lev_card (n : ℕ) : ((lev n).card : ℝ) = 2 ^ n := by
  induction n with
  | zero =>
    have h : lev 0 = {[]} := rfl
    rw [h, card_singleton, Nat.cast_one, pow_zero]
  | succ n ih =>
    have h1 : ∀ s : Finset (List Bool), ((s.card : ℕ) : ℝ) = ∑ _w ∈ s, (1 : ℝ) := fun s => by
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [h1, lev_cons n fun _ => (1 : ℝ), sum_add_distrib, ← h1, ih, pow_succ]
    ring

end

end TrilinearHilbert.Manuscript.TreeFit

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Ridge
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Means over descendants -/

section Av

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean over the descendants** of relative depth `K`. -/
def av (K : ℕ) (w : List Bool) (F : List Bool → E) : E :=
  ((1 / 2 : ℝ) ^ K) • ∑ v ∈ TreeFit.lev K, F (v ++ w)

theorem av_congr {K : ℕ} {w : List Bool} {F G : List Bool → E} (h : ∀ v ∈ TreeFit.lev K, F (v ++ w) = G (v ++ w)) :
    av K w F = av K w G := by
  unfold av
  rw [Finset.sum_congr rfl h]

/-- The last generation. -/
theorem av_succ (K : ℕ) (w : List Bool) (F : List Bool → E) :
    av (K + 1) w F = av K w fun u => (1 / 2 : ℝ) • (F (false :: u) + F (true :: u)) := by
  unfold av
  rw [TreeFit.lev_cons K fun v => F (v ++ w), ← Finset.smul_sum, smul_smul, pow_succ]
  rfl

/-- The first generation. -/
theorem av_top (K : ℕ) (w : List Bool) (F : List Bool → E) :
    av (K + 1) w F = (1 / 2 : ℝ) • (av K (false :: w) F + av K (true :: w) F) := by
  have e : ∑ u ∈ TreeFit.lev (K + 1), F (u ++ w) =
      ∑ v ∈ TreeFit.lev K, F (v ++ (false :: w)) + ∑ v ∈ TreeFit.lev K, F (v ++ (true :: w)) := by
    rw [TreeFit.lev_snoc (fun v => F (v ++ w)) K, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    show F ((v ++ [false]) ++ w) + F ((v ++ [true]) ++ w) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  unfold av
  rw [e, ← smul_add, smul_smul]
  congr 1
  rw [pow_succ]
  ring

theorem av_zero (w : List Bool) (F : List Bool → E) : av 0 w F = F w := by
  have h : TreeFit.lev 0 = {[]} := rfl
  unfold av
  rw [h, Finset.sum_singleton, pow_zero, one_smul, List.nil_append]

/-- Martingales have constant means. -/
theorem av_fix {w : List Bool} {F : List Bool → E}
    (h : ∀ v, F (false :: (v ++ w)) + F (true :: (v ++ w)) = (2 : ℝ) • F (v ++ w)) :
    ∀ K, av K w F = F w
  | 0 => av_zero w F
  | K + 1 => by
    rw [av_succ]
    refine (av_congr fun v _ => ?_).trans (av_fix h K)
    show (1 / 2 : ℝ) • (F (false :: (v ++ w)) + F (true :: (v ++ w))) = F (v ++ w)
    rw [h v, smul_smul]
    norm_num

end Av

theorem av_mono {K : ℕ} {w : List Bool} {F G : List Bool → ℝ}
    (h : ∀ v ∈ TreeFit.lev K, F (v ++ w) ≤ G (v ++ w)) : av K w F ≤ av K w G := by
  unfold av
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem av_nonneg {K : ℕ} {w : List Bool} {F : List Bool → ℝ} (h : ∀ u, 0 ≤ F u) : 0 ≤ av K w F := by
  unfold av
  rw [smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => h _)

/-- One term of a mean of nonnegative numbers. -/
theorem av_single {K : ℕ} {w : List Bool} {F : List Bool → ℝ} (h : ∀ u, 0 ≤ F u) {v : List Bool}
    (hv : v ∈ TreeFit.lev K) : F (v ++ w) ≤ 2 ^ K * av K w F := by
  have h1 := Finset.single_le_sum (f := fun v => F (v ++ w)) (fun v _ => h (v ++ w)) hv
  have e : (2 : ℝ) ^ K * av K w F = ∑ v ∈ TreeFit.lev K, F (v ++ w) := by
    unfold av
    rw [smul_eq_mul, ← mul_assoc, ← mul_pow]
    norm_num
  rw [e]
  exact h1

/-- **Cauchy–Schwarz for means.** -/
theorem av_norm_sq (K : ℕ) (w : List Bool) (F : List Bool → ℂ) :
    ‖av K w F‖ ^ 2 ≤ av K w fun u => ‖F u‖ ^ 2 := by
  unfold av
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  have h1 : ‖((1 / 2 : ℝ) ^ K) • ∑ v ∈ TreeFit.lev K, F (v ++ w)‖ ≤
      (1 / 2 : ℝ) ^ K * ∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) h0
  have h2 : (∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖) ^ 2 ≤
      ((TreeFit.lev K).card : ℝ) * ∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [TreeFit.lev_card] at h2
  have e : (1 / 2 : ℝ) ^ K * 2 ^ K = 1 := by
    rw [← mul_pow]
    norm_num
  rw [smul_eq_mul]
  calc _ ≤ ((1 / 2 : ℝ) ^ K * ∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ((1 / 2 : ℝ) ^ K) ^ 2 * (∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖) ^ 2 := mul_pow _ _ 2
    _ ≤ ((1 / 2 : ℝ) ^ K) ^ 2 * (2 ^ K * ∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((1 / 2 : ℝ) ^ K * 2 ^ K) * ((1 / 2 : ℝ) ^ K * ∑ v ∈ TreeFit.lev K, ‖F (v ++ w)‖ ^ 2) := by ring
    _ = _ := by rw [e, one_mul]

/-! ### Means of integrals -/

/-- The restriction of a function to a cell, normalized. -/
abbrev nw (a r : ℝ) (u : List Bool) (G : ℝ → ℂ) : ℝ → ℂ := nrm (ca a r u) (cr r u) G

variable {a r : ℝ}

theorem ii_iff {G : ℝ → ℂ} : IntervalIntegrable G volume 0 1 ↔ Integrable G ν0 :=
  intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one

theorem int_child {G : ℝ → ℂ} {u : List Bool} (h : Integrable (nw a r u G) ν0) (b : Bool) :
    Integrable (nw a r (b :: u) G) ν0 := by
  refine ii_iff.1 ?_
  have h1 := ii_iff.2 h
  cases b with
  | false =>
    show IntervalIntegrable (nrm (ca a r (false :: u)) (cr r (false :: u)) G) volume 0 1
    rw [nrm_false]
    exact half_int h1 le_rfl (by norm_num)
  | true =>
    show IntervalIntegrable (nrm (ca a r (true :: u)) (cr r (true :: u)) G) volume 0 1
    rw [nrm_true]
    exact half_int h1 (by norm_num) le_rfl

theorem half_avg_c {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 1) :
    (∫ y in (0 : ℝ)..1, g (1 / 2 * y + 0)) + ∫ y in (0 : ℝ)..1, g (1 / 2 * y + 1 / 2) =
      (2 : ℝ) • ∫ y in (0 : ℝ)..1, g y := by
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have i1 : IntervalIntegrable g volume 0 (1 / 2) := by
    refine hg.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have i2 : IntervalIntegrable g volume (1 / 2) 1 := by
    refine hg.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  rw [intervalIntegral.integral_comp_mul_add g h12 0,
    intervalIntegral.integral_comp_mul_add g h12 (1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : (1 / 2 : ℝ) * 0 + 0 = 0 := by norm_num
  have e2 : (1 / 2 : ℝ) * 1 + 0 = 1 / 2 := by norm_num
  have e3 : (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 := by norm_num
  have e4 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
  have e5 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [e1, e2, e3, e4, e5, ← smul_add]

/-- **The integral over a cell is the mean of the integrals over its descendants.** -/
theorem int_av {G : ℝ → ℂ} {w : List Bool} (h : Integrable (nw a r w G) ν0) (K : ℕ) :
    av K w (fun u => ∫ y, nw a r u G y ∂ν0) = ∫ y, nw a r w G y ∂ν0 := by
  have hv : ∀ v : List Bool, Integrable (nw a r (v ++ w) G) ν0 := by
    intro v
    induction v with
    | nil => exact h
    | cons b v ih => exact int_child ih b
  refine av_fix (F := fun u => ∫ y, nw a r u G y ∂ν0) (fun v => ?_) K
  show (∫ y, nrm (ca a r (false :: (v ++ w))) (cr r (false :: (v ++ w))) G y ∂ν0) +
    ∫ y, nrm (ca a r (true :: (v ++ w))) (cr r (true :: (v ++ w))) G y ∂ν0 =
      (2 : ℝ) • ∫ y, nrm (ca a r (v ++ w)) (cr r (v ++ w)) G y ∂ν0
  rw [nu_int, nu_int, nu_int, nrm_false, nrm_true]
  exact half_avg_c (ii_iff.2 (hv v))

theorem mem_desc {G : ℝ → ℂ} (mG : Measurable G) {w : List Bool} (h : MemLp (nw a r w G) 2 ν0) :
    ∀ v : List Bool, MemLp (nw a r (v ++ w) G) 2 ν0
  | [] => h
  | b :: v => mem_child mG (mem_desc mG h v) b

/-- The same for squares. -/
theorem sq_av {G : ℝ → ℂ} (mG : Measurable G) {w : List Bool} (h : MemLp (nw a r w G) 2 ν0) (K : ℕ) :
    av K w (fun u => ∫ y, ‖nw a r u G y‖ ^ 2 ∂ν0) = ∫ y, ‖nw a r w G y‖ ^ 2 ∂ν0 := by
  refine av_fix (F := fun u => ∫ y, ‖nw a r u G y‖ ^ 2 ∂ν0) (fun v => ?_) K
  rw [smul_eq_mul]
  exact child_avg mG (mem_desc mG h v)

/-! ### Disjoint cells -/

/-- The cell of a word. -/
def CC (a r : ℝ) (u : List Bool) : Set ℝ := Ico (ca a r u) (ca a r u + cr r u)

theorem cc_child (hr : 0 < r) (b : Bool) (u : List Bool) : CC a r (b :: u) ⊆ CC a r u := by
  intro x hx
  have hp := cr_pos hr u
  have h1 : ca a r (b :: u) ≤ x := hx.1
  have h2 : x < ca a r (b :: u) + cr r (b :: u) := hx.2
  rw [cr_cons] at h2
  cases b with
  | false =>
    have e : ca a r (false :: u) = ca a r u := rfl
    rw [e] at h1 h2
    exact ⟨h1, by linarith⟩
  | true =>
    have e : ca a r (true :: u) = ca a r u + cr r u / 2 := rfl
    rw [e] at h1 h2
    exact ⟨by linarith, by linarith⟩

theorem cc_disj (hr : 0 < r) (w : List Bool) {x : ℝ} : ∀ {v v' : List Bool}, v.length = v'.length →
    x ∈ CC a r (v ++ w) → x ∈ CC a r (v' ++ w) → v = v'
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h, _, _ => absurd h (Nat.succ_ne_zero _)
  | b :: v, b' :: v', h, h1, h2 => by
    have ih := cc_disj hr w (Nat.succ.inj h) (cc_child hr b (v ++ w) h1) (cc_child hr b' (v' ++ w) h2)
    subst ih
    have f1 : ∀ {b : Bool}, x ∈ CC a r (b :: (v ++ w)) →
        (b = true ↔ ca a r (v ++ w) + cr r (v ++ w) / 2 ≤ x) := by
      intro b hb
      have k1 : ca a r (b :: (v ++ w)) ≤ x := hb.1
      have k2 : x < ca a r (b :: (v ++ w)) + cr r (b :: (v ++ w)) := hb.2
      rw [cr_cons] at k2
      cases b with
      | false =>
        have e : ca a r (false :: (v ++ w)) = ca a r (v ++ w) := rfl
        rw [e] at k2
        exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (not_le.2 k2)⟩
      | true => exact ⟨fun _ => k1, fun _ => rfl⟩
    have hb : b = b' := Bool.eq_iff_iff.2 ((f1 h1).trans (f1 h2).symm)
    rw [hb]

/-! ### The delayed approximant -/

variable {f : ℝ → ℂ} {pre : List Bool → List (ℝ → ℂ)} {B : ℝ} {K : ℕ}

/-- The physical part of the projection on the cell `u`, for the columns `pre u ++ l`. -/
def lphys (a r : ℝ) (f : ℝ → ℂ) (pre : List Bool → List (ℝ → ℂ)) (l : List (ℝ → ℂ)) (u : List Bool) :
    ℝ → ℂ := phys (pre u ++ l) (cf a r f u (pre u ++ l))

/-- **The delayed approximant** on the coarse cell `w`. -/
def dly (a r : ℝ) (f : ℝ → ℂ) (pre : List Bool → List (ℝ → ℂ)) (K : ℕ) (l : List (ℝ → ℂ))
    (w : List Bool) : ℝ → ℂ :=
  fun y => ∑ v ∈ TreeFit.lev K, (CC a r (v ++ w)).indicator (lphys a r f pre l (v ++ w)) y

theorem dly_on (hr : 0 < r) (l : List (ℝ → ℂ)) (w : List Bool) {v : List Bool} (hv : v ∈ TreeFit.lev K)
    {x : ℝ} (hx : x ∈ CC a r (v ++ w)) : dly a r f pre K l w x = lphys a r f pre l (v ++ w) x := by
  unfold dly
  rw [Finset.sum_eq_single v, indicator_of_mem hx]
  · intro v' hv' hne
    refine indicator_of_notMem (fun hx' => hne ?_) _
    exact cc_disj hr w ((TreeFit.mem_lev.1 hv').trans (TreeFit.mem_lev.1 hv).symm) hx' hx
  · exact fun h => absurd hv h

/-- On a descendant, the approximant is the local projection. -/
theorem dly_nw (hr : 0 < r) (l : List (ℝ → ℂ)) (w : List Bool) {v : List Bool}
    (hv : v ∈ TreeFit.lev K) : ∀ᵐ y ∂ν0,
      nw a r (v ++ w) (dly a r f pre K l w) y = nw a r (v ++ w) (lphys a r f pre l (v ++ w)) y := by
  filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1))] with y hy
  have hp := cr_pos hr (v ++ w)
  refine dly_on hr l w hv (x := ca a r (v ++ w) + cr r (v ++ w) * y) ⟨?_, ?_⟩
  · have := mul_nonneg hp.le hy.1
    linarith
  · have := mul_lt_mul_of_pos_left hy.2 hp
    linarith

theorem colB_mono {B B' : ℝ} (h : B ≤ B') {φ : ℝ → ℂ} (hφ : φ ∈ ColB B) : φ ∈ ColB B' :=
  ⟨hφ.1, fun y => (hφ.2 y).trans h⟩

theorem app_col (hB : 1 ≤ B) (hpre : ∀ u, ∀ φ ∈ pre u, φ ∈ ColB B) {l : List (ℝ → ℂ)}
    (hl : ∀ φ ∈ l, φ ∈ Col) (u : List Bool) : ∀ φ ∈ pre u ++ l, φ ∈ ColB B := by
  intro φ hφ
  rcases List.mem_append.1 hφ with h | h
  · exact hpre u φ h
  · exact colB_mono hB (hl φ h)

/-- A bound for a combination of columns. -/
theorem phys_sup {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ ColB B) {c : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hc : ∀ v < l.length, ‖c v‖ ≤ M) (y : ℝ) : ‖phys l c y‖ ≤ l.length * (M * B) := by
  have h1 : ∀ v ∈ Finset.range l.length, ‖c v * (l.getD v 0) y‖ ≤ M * B := by
    intro v hv
    have hv' := Finset.mem_range.1 hv
    rw [norm_mul]
    exact mul_le_mul (hc v hv') ((hl _ (getD_mem hv')).2 y) (norm_nonneg _) hM
  have h2 := norm_sum_le_of_le _ h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  exact h2

/-- The coefficients on a descendant of a cell with normalized input. -/
theorem cf_bound (mf : Measurable f) {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1)
    {v : List Bool} (hv : v ∈ TreeFit.lev K) (l : List (ℝ → ℂ)) :
    ∀ j < l.length, ‖cf a r f (v ++ w) l j‖ ≤ 2 ^ K := by
  intro j hj
  have h0 := mem_of_two h1
  have hsq : ‖cls (nw a r (v ++ w) f)‖ ^ 2 ≤ 2 ^ K := by
    rw [cls_norm_sq (mem_desc mf h0 v)]
    have h2 := av_single (K := K) (w := w) (F := fun u => ∫ y, ‖nw a r u f y‖ ^ 2 ∂ν0)
      (fun u => integral_nonneg fun y => sq_nonneg _) hv
    rw [sq_av mf h0 K, ← cls_norm_sq h0] at h2
    have h3 : ‖cls (nw a r w f)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (cls_norm_le h0 h1)
    have h4 : (0 : ℝ) ≤ 2 ^ K := by positivity
    calc _ ≤ (2 : ℝ) ^ K * ‖cls (nw a r w f)‖ ^ 2 := h2
      _ ≤ 2 ^ K * 1 := mul_le_mul_of_nonneg_left h3 h4
      _ = 2 ^ K := mul_one _
  have h5 := (fit_coef_le (fit_isFit (cls (nw a r (v ++ w) f))
    (vec (ca a r (v ++ w)) (cr r (v ++ w)) l))).trans hsq
  unfold coef at h5
  rw [vec_length] at h5
  have h6 : ‖cf a r f (v ++ w) l j‖ ^ 2 ≤ 2 ^ K :=
    (Finset.single_le_sum (f := fun j => ‖cf a r f (v ++ w) l j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 hj)).trans h5
  have h7 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ one_le_two
  by_contra h8
  have h9 := not_le.1 h8
  linarith [sq_nonneg (‖cf a r f (v ++ w) l j‖ - 1),
    sub_sq ‖cf a r f (v ++ w) l j‖ 1]

section Bounds

variable (hB : 1 ≤ B) (hpre : ∀ u, ∀ φ ∈ pre u, φ ∈ ColB B)
include hB hpre

theorem dly_meas {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col) (w : List Bool) :
    Measurable (dly a r f pre K l w) :=
  Finset.measurable_fun_sum _ fun v _ =>
    (phys_meas (fun φ h => (app_col hB hpre hl (v ++ w) φ h).1) _).indicator measurableSet_Ico

/-- **The physical supremum bound**: `2^K` times the number and the size of the columns. -/
theorem dly_sup (hr : 0 < r) (mf : Measurable f) {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col)
    {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) {P : ℕ} (hP : ∀ u, (pre u).length ≤ P)
    (y : ℝ) : ‖dly a r f pre K l w y‖ ≤ (P + l.length) * (2 ^ K * B) := by
  have hB0 : 0 ≤ B := by linarith
  have hpos : 0 ≤ ((P : ℝ) + l.length) * (2 ^ K * B) := by positivity
  by_cases h : ∃ v ∈ TreeFit.lev K, y ∈ CC a r (v ++ w)
  · obtain ⟨v, hv, hy⟩ := h
    rw [dly_on hr l w hv hy]
    refine (phys_sup (app_col hB hpre hl (v ++ w)) (by positivity)
      (cf_bound mf h1 hv _) y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [List.length_append]
    push_cast
    have h2 : ((pre (v ++ w)).length : ℝ) ≤ P := by exact_mod_cast hP _
    linarith
  · have e : dly a r f pre K l w y = 0 := by
      unfold dly
      refine Finset.sum_eq_zero fun v hv => indicator_of_notMem (fun hy => h ⟨v, hv, hy⟩) _
    rw [e, norm_zero]
    exact hpos

theorem dly_mem {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col) (w : List Bool) :
    MemLp (nw a r w (dly a r f pre K l w)) 2 ν0 := by
  -- finitely many bounded functions
  refine MemLp.of_bound (nrm_meas (dly_meas hB hpre hl w) _ _).aestronglyMeasurable
    (∑ v ∈ TreeFit.lev K, (pre (v ++ w) ++ l).length *
      ((∑ j ∈ Finset.range (pre (v ++ w) ++ l).length, ‖cf a r f (v ++ w) (pre (v ++ w) ++ l) j‖) * B))
    (ae_of_all _ fun y => ?_)
  show ‖∑ v ∈ TreeFit.lev K, (CC a r (v ++ w)).indicator (lphys a r f pre l (v ++ w))
    (ca a r w + cr r w * y)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (norm_indicator_le_norm_self _ _).trans ?_
  exact phys_sup (app_col hB hpre hl (v ++ w))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun j hj => Finset.single_le_sum
      (f := fun j => ‖cf a r f (v ++ w) (pre (v ++ w) ++ l) j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hj)) _

omit hB hpre in
/-- From a mean square to a norm. -/
theorem two_of_sq {G : ℝ → ℂ} (h : MemLp G 2 ν0) (h1 : ∫ y, ‖G y‖ ^ 2 ∂ν0 ≤ 1) : eLpNorm G 2 ν0 ≤ 1 := by
  rw [cls_norm h, ENNReal.ofReal_le_one]
  rw [← cls_norm_sq h] at h1
  by_contra h2
  have h3 := not_le.1 h2
  nlinarith

omit hB hpre in
theorem sq_of_two {G : ℝ → ℂ} (h1 : eLpNorm G 2 ν0 ≤ 1) : ∫ y, ‖G y‖ ^ 2 ∂ν0 ≤ 1 := by
  rw [← cls_norm_sq (mem_of_two h1)]
  exact pow_le_one₀ (norm_nonneg _) (cls_norm_le (mem_of_two h1) h1)

/-- **Contraction on the fine partition**: the approximant has normalized `L²` norm at most one. -/
theorem dly_two (hr : 0 < r) (mf : Measurable f) {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col)
    {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) :
    eLpNorm (nw a r w (dly a r f pre K l w)) 2 ν0 ≤ 1 := by
  have h0 := mem_of_two h1
  have hm := dly_mem (a := a) (r := r) (f := f) (K := K) hB hpre hl w
  refine two_of_sq hm (le_trans ?_ (sq_of_two h1))
  rw [← sq_av (dly_meas hB hpre hl w) hm K, ← sq_av mf h0 K]
  refine av_mono fun v hv => ?_
  show ∫ y, ‖nw a r (v ++ w) (dly a r f pre K l w) y‖ ^ 2 ∂ν0 ≤ ∫ y, ‖nw a r (v ++ w) f y‖ ^ 2 ∂ν0
  have e : ∫ y, ‖nw a r (v ++ w) (dly a r f pre K l w) y‖ ^ 2 ∂ν0 =
      ∫ y, ‖nw a r (v ++ w) (phys (pre (v ++ w) ++ l) (cf a r f (v ++ w) (pre (v ++ w) ++ l))) y‖ ^ 2
        ∂ν0 := by
    refine integral_congr_ae ?_
    filter_upwards [dly_nw (f := f) (pre := pre) hr l w hv] with y hy
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hy
  have hc := app_col hB hpre hl (v ++ w)
  rw [e, ← cls_norm_sq (phys_mem hc _ _ _), ← cls_norm_sq (mem_desc mf h0 v), ← syn_vec hc]
  exact pow_le_pow_left₀ (norm_nonneg _) (fit_syn_le (fit_isFit _ _)) 2

omit hB hpre in
/-- The residual on a descendant. -/
theorem res_nw (hr : 0 < r) (l : List (ℝ → ℂ)) (w : List Bool) {v : List Bool}
    (hv : v ∈ TreeFit.lev K) : ∀ᵐ y ∂ν0, nw a r (v ++ w) (fun y => f y - dly a r f pre K l w y) y =
      nw a r (v ++ w) (resid f (pre (v ++ w) ++ l) (cf a r f (v ++ w) (pre (v ++ w) ++ l))) y := by
  filter_upwards [dly_nw (f := f) (pre := pre) hr l w hv] with y hy
  show nw a r (v ++ w) f y - nw a r (v ++ w) (dly a r f pre K l w) y = _
  rw [hy]
  rfl

/-- The residual has normalized `L²` norm at most one. -/
theorem dly_res_two (hr : 0 < r) (mf : Measurable f) {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col)
    {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) :
    eLpNorm (nw a r w fun y => f y - dly a r f pre K l w y) 2 ν0 ≤ 1 := by
  have h0 := mem_of_two h1
  have hm : MemLp (nw a r w fun y => f y - dly a r f pre K l w y) 2 ν0 :=
    h0.sub (dly_mem hB hpre hl w)
  have hme : Measurable fun y => f y - dly a r f pre K l w y := mf.sub (dly_meas hB hpre hl w)
  refine two_of_sq hm (le_trans ?_ (sq_of_two h1))
  rw [← sq_av hme hm K, ← sq_av mf h0 K]
  refine av_mono fun v hv => ?_
  show ∫ y, ‖nw a r (v ++ w) (fun y => f y - dly a r f pre K l w y) y‖ ^ 2 ∂ν0 ≤
    ∫ y, ‖nw a r (v ++ w) f y‖ ^ 2 ∂ν0
  have hc := app_col hB hpre hl (v ++ w)
  have e : ∫ y, ‖nw a r (v ++ w) (fun y => f y - dly a r f pre K l w y) y‖ ^ 2 ∂ν0 =
      ∫ y, ‖nw a r (v ++ w) (resid f (pre (v ++ w) ++ l)
        (cf a r f (v ++ w) (pre (v ++ w) ++ l))) y‖ ^ 2 ∂ν0 := by
    refine integral_congr_ae ?_
    filter_upwards [res_nw (f := f) (pre := pre) hr l w hv] with y hy
    rw [hy]
  rw [e, ← cls_norm_sq (resid_mem (mem_desc mf h0 v) hc _), ← cls_norm_sq (mem_desc mf h0 v),
    ← res_vec (mem_desc mf h0 v) hc]
  exact pow_le_pow_left₀ (norm_nonneg _) (fit_res_le (fit_isFit _ _)) 2

end Bounds

/-! ### The mean distance -/

/-- **The mean squared distance** over the descendants, with the predictor columns and the extra columns
`l`. -/
def DD (a r : ℝ) (f : ℝ → ℂ) (pre : List Bool → List (ℝ → ℂ)) (K : ℕ) (w : List Bool)
    (l : List (ℝ → ℂ)) : ℝ := av K w fun u => dfc a r f u (pre u ++ l)

theorem DD_nonneg (a r : ℝ) (f : ℝ → ℂ) (pre : List Bool → List (ℝ → ℂ)) (K : ℕ) (w : List Bool)
    (l : List (ℝ → ℂ)) : 0 ≤ DD a r f pre K w l :=
  av_nonneg fun _ => defect_nonneg _ _

theorem dfc_sub (a r : ℝ) (f : ℝ → ℂ) (u : List Bool) {l₁ l₂ : List (ℝ → ℂ)}
    (h : List.Sublist l₁ l₂) : dfc a r f u l₂ ≤ dfc a r f u l₁ :=
  defect_sublist _ (h.map _)

theorem DD_nil (mf : Measurable f) {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) :
    DD a r f pre K w [] ≤ 1 := by
  have h0 := mem_of_two h1
  refine le_trans (av_mono (G := fun u => ∫ y, ‖nw a r u f y‖ ^ 2 ∂ν0) fun v _ => ?_) ?_
  · show dfc a r f (v ++ w) (pre (v ++ w) ++ []) ≤ ∫ y, ‖nw a r (v ++ w) f y‖ ^ 2 ∂ν0
    refine (dfc_sub a r f (v ++ w) (List.nil_sublist _)).trans (le_of_eq ?_)
    rw [← cls_norm_sq (mem_desc mf h0 v)]
    exact defect_nil _
  · rw [sq_av mf h0 K]
    exact sq_of_two h1

/-- **Refining does not increase the mean distance**, and neither do the predictors admitted at the new
depth. -/
theorem DD_split (mf : Measurable f) (hB : 1 ≤ B) (hpre : ∀ u, ∀ φ ∈ pre u, φ ∈ ColB B)
    (hin : ∀ b u, pre u <+: pre (b :: u)) {w : List Bool} (h0 : MemLp (nw a r w f) 2 ν0)
    {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col) :
    DD a r f pre K (false :: w) l + DD a r f pre K (true :: w) l ≤ 2 * DD a r f pre K w l := by
  have h1 : av K w (fun u => (1 / 2 : ℝ) • (dfc a r f (false :: u) (pre (false :: u) ++ l) +
      dfc a r f (true :: u) (pre (true :: u) ++ l))) =
      1 / 2 * (av K (false :: w) (fun u => dfc a r f u (pre u ++ l)) +
        av K (true :: w) fun u => dfc a r f u (pre u ++ l)) :=
    (av_succ K w fun u => dfc a r f u (pre u ++ l)).symm.trans
      (av_top K w fun u => dfc a r f u (pre u ++ l))
  have h2 : av K w (fun u => (1 / 2 : ℝ) • (dfc a r f (false :: u) (pre (false :: u) ++ l) +
      dfc a r f (true :: u) (pre (true :: u) ++ l))) ≤ av K w fun u => dfc a r f u (pre u ++ l) := by
    refine av_mono fun v _ => ?_
    show (1 / 2 : ℝ) • (dfc a r f (false :: (v ++ w)) (pre (false :: (v ++ w)) ++ l) +
      dfc a r f (true :: (v ++ w)) (pre (true :: (v ++ w)) ++ l)) ≤
        dfc a r f (v ++ w) (pre (v ++ w) ++ l)
    have k : ∀ b, dfc a r f (b :: (v ++ w)) (pre (b :: (v ++ w)) ++ l) ≤
        dfc a r f (b :: (v ++ w)) (pre (v ++ w) ++ l) := fun b =>
      dfc_sub a r f _ ((hin b (v ++ w)).sublist.append (List.Sublist.refl l))
    have k1 := dfc_split mf (mem_desc mf h0 v) (app_col hB hpre hl (v ++ w))
    rw [smul_eq_mul]
    linarith [k false, k true]
  unfold DD
  linarith

/-- **The joint gain** (p. 36).  If the coarse residual has moment at least `ρ` against `ψ`, then one new
common column on all descendants lowers the mean distance by at least `ρ²/2`: the sum of the gains is
bounded below by Cauchy–Schwarz. -/
theorem DD_gain (hr : 0 < r) (mf : Measurable f) (hB : 1 ≤ B) (hpre : ∀ u, ∀ φ ∈ pre u, φ ∈ ColB B)
    {w : List Bool} (h0 : MemLp (nw a r w f) 2 ν0) {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, φ ∈ Col)
    {ψ : ℝ → ℂ} (hψ : ψ ∈ Col) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : ρ ≤ ‖∫ y, nw a r w (fun y => f y - dly a r f pre K l w y) y * conj (nw a r w ψ y) ∂ν0‖) :
    DD a r f pre K w (l ++ [ψ]) + ρ ^ 2 / 2 ≤ DD a r f pre K w l := by
  set R : ℝ → ℂ := fun y => f y - dly a r f pre K l w y with hR
  set G : ℝ → ℂ := fun y => R y * conj (ψ y) with hG
  have mR : Measurable R := mf.sub (dly_meas hB hpre hl w)
  have mG : Measurable G := mR.mul (Complex.continuous_conj.measurable.comp hψ.1)
  have hRm : MemLp (nw a r w R) 2 ν0 := h0.sub (dly_mem hB hpre hl w)
  have hGm : MemLp (nw a r w G) 2 ν0 := by
    refine hRm.of_le (nrm_meas mG _ _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    show ‖R _ * conj (ψ _)‖ ≤ ‖R _‖
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ.2 _)
  have hGi : Integrable (nw a r w G) ν0 := hGm.integrable one_le_two
  -- the coarse moment is the mean of the fine moments
  have e1 := int_av hGi K
  have h2 : ρ ^ 2 ≤ av K w fun u => ‖∫ y, nw a r u G y ∂ν0‖ ^ 2 := by
    refine le_trans ?_ (av_norm_sq K w fun u => ∫ y, nw a r u G y ∂ν0)
    rw [e1]
    exact pow_le_pow_left₀ hρ hm 2
  -- the gain on each descendant
  have h3 : av K w (fun u => dfc a r f u (pre u ++ (l ++ [ψ])) + ‖∫ y, nw a r u G y ∂ν0‖ ^ 2 / 2) ≤
      av K w fun u => dfc a r f u (pre u ++ l) := by
    refine av_mono fun v hv => ?_
    show dfc a r f (v ++ w) (pre (v ++ w) ++ (l ++ [ψ])) + ‖∫ y, nw a r (v ++ w) G y ∂ν0‖ ^ 2 / 2 ≤
      dfc a r f (v ++ w) (pre (v ++ w) ++ l)
    rw [← List.append_assoc]
    refine dfc_gain (mem_desc mf h0 v) (app_col hB hpre hl (v ++ w)) hψ (norm_nonneg _) (le_of_eq ?_)
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [res_nw (f := f) (pre := pre) hr l w hv] with y hy
    show nw a r (v ++ w) R y * conj (nw a r (v ++ w) ψ y) = _
    rw [hR, hy]
  have h4 : av K w (fun u => dfc a r f u (pre u ++ (l ++ [ψ])) + ‖∫ y, nw a r u G y ∂ν0‖ ^ 2 / 2) =
      DD a r f pre K w (l ++ [ψ]) + (av K w fun u => ‖∫ y, nw a r u G y ∂ν0‖ ^ 2) / 2 := by
    unfold DD av
    rw [Finset.sum_add_distrib, ← Finset.sum_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h4] at h3
  unfold DD at h3 ⊢
  linarith

/-! ### The construction -/

/-- The output: extra columns on the coarse cells of the subtree `T`, common to all descendants of
relative depth `K`, such that the coarse residual of the delayed approximant is small. -/
structure Delayed (g H N : ℕ) (q D₀ ε a r B : ℝ) (K P : ℕ) (T : Set (List Bool)) (f : ℝ → ℂ)
    (pre : List Bool → List (ℝ → ℂ)) where
  /-- The extra columns of a coarse cell. -/
  col : List Bool → List (ℝ → ℂ)
  /-- The coarse stopping cells, at which a fresh attempt starts. -/
  Rst : Set (List Bool)
  top_not : [] ∉ Rst
  packing : ∀ F : Finset (List Bool), (∀ w ∈ F, w ∈ T ∧ w ∈ Rst) → ∑ w ∈ F, cr r w ≤ r
  inherit : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → b :: w ∉ Rst → col w <+: col (b :: w)
  origin : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → ∀ φ ∈ col (b :: w),
    (b :: w ∉ Rst ∧ φ ∈ col w) ∨ φ ∈ Born g H (ca a r (b :: w)) (cr r (b :: w))
  origin_top : [] ∈ T → ∀ φ ∈ col [], φ ∈ Born g H a r
  count : ∀ {w}, w ∈ T → (col w).length ≤ N
  bdd : ∀ {w}, w ∈ T → ∀ φ ∈ col w, φ ∈ Col
  meas : ∀ {w}, w ∈ T → Measurable (dly a r f pre K (col w) w)
  small : ∀ {w}, w ∈ T → Small (ca a r w) (cr r w) q D₀ ε fun y => f y - dly a r f pre K (col w) w y
  two : ∀ {w}, w ∈ T → eLpNorm (nw a r w (dly a r f pre K (col w) w)) 2 ν0 ≤ 1
  sup : ∀ {w}, w ∈ T → ∀ y, ‖dly a r f pre K (col w) w y‖ ≤ (P + N) * (2 ^ K * B)

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **The delayed high fits of Proposition 5.6.**  Let predictor columns `pre u`, bounded by `B` and at
most `P` on each cell, be given in advance and retained on descendants.  For every delay `K` there are
extra columns with the properties `Delayed`, with accuracy `e^{-k}` and at most `exp(k^C)` of them on a
cell; `C` depends only on the Gevrey order, and the number does not depend on `K`, `P`, `B`. -/
theorem delayed_fits (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ (q D₀ : ℝ), 2 < q → 1 ≤ D₀ → ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ k : ℝ, k₀ ≤ k →
      ∃ N : ℕ, (N : ℝ) ≤ Real.exp (k ^ C) ∧
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {f : ℝ → ℂ}, Measurable f →
      (∀ w ∈ T, eLpNorm (nrm (ca a r w) (cr r w) f) (ENNReal.ofReal q) ν0 ≤ 1) →
      ∀ {B : ℝ}, 1 ≤ B → ∀ {pre : List Bool → List (ℝ → ℂ)}, (∀ u, ∀ φ ∈ pre u, φ ∈ ColB B) →
      (∀ b u, pre u <+: pre (b :: u)) → ∀ {P : ℕ}, (∀ u, (pre u).length ≤ P) → ∀ K : ℕ,
      Nonempty (Delayed g N N q D₀ (Real.exp (-k)) a r B K P T f pre) := by
  obtain ⟨C, hdet⟩ := detect_col hLSS hg
  refine ⟨C + 1, fun q D₀ hq hD => ?_⟩
  obtain ⟨Cq, hCq, hdet⟩ := hdet q D₀ hq hD
  have hpos : 0 ≤ 2 * Cq * 2 ^ C := by positivity
  refine ⟨3 + 2 * Cq * 2 ^ C, by linarith, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by linarith
  set H := HH Cq k C with hHdef
  have hH1 : 1 ≤ H := HH_pos _ _ _
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  refine ⟨4 * H ^ 2, count_bound hCq C hk1 hk, ?_⟩
  intro a r hr T hT f hf hfq B hB pre hpre hin P hP K
  have hB0 : 0 ≤ B := by linarith
  have hf2 : ∀ {w}, w ∈ T → eLpNorm (nw a r w f) 2 ν0 ≤ 1 := fun {w} hw => two_of_q hq (hfq w hw)
  have hHN : H ≤ 4 * H ^ 2 := by nlinarith [hH1]
  let S : TreeFit.Setup (ℝ → ℂ) :=
    { T := T
      D := DD a r f pre K
      good := fun w l => Small (ca a r w) (cr r w) q D₀ (Real.exp (-k)) fun y =>
        f y - dly a r f pre K l w y
      A := fun w => Born g H (ca a r w) (cr r w)
      V := Col
      κ := (1 / (H : ℝ)) ^ 2 / 2
      M := 4 * H ^ 2
      hκ := by positivity
      hM := by
        have e : (1 / (H : ℝ)) ^ 2 / 2 * ((4 * H ^ 2 : ℕ) : ℝ) = 2 := by
          push_cast
          first
            | (field_simp; done)
            | (field_simp; norm_num)
        exact e.ge
      parent := fun h => hT h
      A_sub := fun w ψ h => h.1
      D_nonneg := fun w l => DD_nonneg _ _ _ _ _ _ _
      D_nil := fun hw => DD_nil hf (hf2 hw)
      D_split := by
        intro w hw l hl
        exact DD_split hf hB hpre hin (mem_of_two (hf2 hw)) hl
      detect := by
        intro w hw l hl hbad
        obtain ⟨ψ, hψ, hm⟩ := hdet (by linarith) (cr_pos hr w)
          (R := fun y => f y - dly a r f pre K l w y) (hf.sub (dly_meas hB hpre hl w))
          (dly_res_two hB hpre hr hf hl (hf2 hw)) hbad
        exact ⟨ψ, hψ, DD_gain hr hf hB hpre (mem_of_two (hf2 hw)) hl hψ.1 (by positivity) hm⟩ }
  have hval : ∀ {w}, w ∈ T → ∀ φ ∈ TreeFit.cols S w, φ ∈ Col := fun hw =>
    TreeFit.cols_valid S hw
  have hborn : ∀ {a' r' : ℝ} {φ : ℝ → ℂ}, φ ∈ Born g H a' r' → φ ∈ Born g (4 * H ^ 2) a' r' :=
    fun h => ⟨h.1, atoms_mono hHN h.2⟩
  have hlen : ∀ {w}, w ∈ T → (TreeFit.cols S w).length ≤ 4 * H ^ 2 := fun hw =>
    TreeFit.cols_length S hw
  refine ⟨{
    col := TreeFit.cols S
    Rst := {w | TreeFit.Reset S w}
    top_not := fun h => h
    packing := fun F hF => ?_
    inherit := fun hw hn => TreeFit.cols_inherit S hw hn
    origin := fun hw φ hφ => (TreeFit.cols_origin S hw φ hφ).imp_right hborn
    origin_top := fun hw φ hφ => ?_
    count := hlen
    bdd := hval
    meas := fun hw => dly_meas hB hpre (hval hw) _
    small := fun hw => TreeFit.cols_good S hw
    two := fun hw => dly_two hB hpre hr hf (hval hw) (hf2 hw)
    sup := fun hw y => ?_ }⟩
  · have h1 := TreeFit.reset_packing S F hF
    have h2 : (2 : ℝ) ≤ S.κ * S.M := S.hM
    have h3 : 1 / (S.κ * S.M - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc ∑ w ∈ F, cr r w = r * ∑ w ∈ F, (1 / 2 : ℝ) ^ w.length := by
          rw [Finset.mul_sum]
          rfl
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (h1.trans h3) hr.le
      _ = r := mul_one r
  · have h1 : φ ∈ Born g H (ca a r []) (cr r []) := TreeFit.cols_origin_nil S hw φ hφ
    have e1 : ca a r [] = a := rfl
    have e2 : cr r [] = r := by
      unfold cr
      rw [List.length_nil, pow_zero, mul_one]
    rw [e1, e2] at h1
    exact hborn h1
  · refine (dly_sup hB hpre hr hf (hval hw) (hf2 hw) hP y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : ∀ n : ℕ, n ≤ 4 * H ^ 2 → (n : ℝ) ≤ ((4 * H ^ 2 : ℕ) : ℝ) := fun n hn => Nat.cast_le.2 hn
    linarith [h1 _ (hlen hw)]

end

end TrilinearHilbert.Manuscript.LocalFit

/-!
# Proposition 5.6 (pp. 35–36): the pair estimates for the arguments (9)

The two high arguments `X_e = F_e - g_{e,prev}` are replaced by `Y_e = P_e - g_{e,prev}`, where `P_e` is the
new approximant on the coarse cell.  Since `Y_e = X_e - (F_e - P_e)` and the residual `F_e - P_e` is small
against inputs with bounded `L^q` norm, the estimates of Lemma 5.5 carry over.  The second new
approximant has to be more accurate than the first by its supremum bound, as in the paper.

* `lq_sub`, `gz_lq`, `inc_lq`, `rsd_lq` — `L^q` bounds of the old arguments;
* `new_one`, `new_two` — one or two new arguments in a form;
* **`prop_5_6_pairs`** — every pair of the four arguments (9) has form norm at most `exp(-k_t^θ)`;
* `new_size` — the new arguments have normalized `L²` size at most two;
* `Delayed.isApp` — the delayed fits of `Section05/Proposition5_6.lean` supply the new approximants.
-/

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Detect
open scoped ENNReal

noncomputable section

variable {a r q D₀ : ℝ} {w : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}

theorem one_le_q (hq : 2 < q) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem lq_sub (hq : 2 < q) {P Q : ℝ → ℂ} {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hP : eLpNorm (nrm a r P) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M)
    (hQ : eLpNorm (nrm a r Q) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M') :
    eLpNorm (nrm a r fun y => P y - Q y) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal (M + M') := by
  have h : eLpNorm (nrm a r P - nrm a r Q) (ENNReal.ofReal q) ν0 ≤
      eLpNorm (nrm a r P) (ENNReal.ofReal q) ν0 + eLpNorm (nrm a r Q) (ENNReal.ofReal q) ν0 :=
    eLpNorm_sub_le (one_le_q hq)
  rw [ENNReal.ofReal_add hM hM']
  exact h.trans (add_le_add hP hQ)

/-- **One new argument.** -/
theorem new_one (hq : 2 < q) (hO : Opp a r D₀ w u v) {F P g X : ℝ → ℂ} {ε M M₀ : ℝ}
    (aF : Act a r q F) (hP : IsApp a r q D₀ F P ε M) (lg : L2 a r g) (lX : L2 a r X) (hM₀ : 0 < M₀)
    (hX : eLpNorm (nrm a r X) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M₀) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ X (fun y => P y - g y) u v‖ ≤ ‖FF r w σ X (fun y => F y - g y) u v‖ + ε * M₀ := by
  have lF : L2 a r F := L2.of_le aF.meas (aF.two hq)
  have lP : L2 a r P := L2.of_le hP.meas hP.two
  have h1 := FF_sub_right hO.hr hO.hw σ lX lP lg hO.lu hO.lv
  have h2 := FF_sub_right hO.hr hO.hw σ lX lF lg hO.lu hO.lv
  have h3 := FF_sub_right hO.hr hO.hw σ lX lF lP hO.lu hO.lv
  have h4 : ‖FF r w σ X (fun y => F y - P y) u v‖ ≤ ε * M₀ := by
    rw [FF_swap]
    exact small_mul hO hP.small (aF.meas.sub hP.meas) lX.1 hM₀ hX _
  have e : FF r w σ X (fun y => P y - g y) u v =
      FF r w σ X (fun y => F y - g y) u v - FF r w σ X (fun y => F y - P y) u v := by
    rw [h1, h2, h3]
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Two new arguments**, the second replaced against the first. -/
theorem new_two (hq : 2 < q) (hO : Opp a r D₀ w u v) {F P g F' P' g' : ℝ → ℂ} {ε M ε' M' M₀ : ℝ}
    (aF : Act a r q F) (hP : IsApp a r q D₀ F P ε M) (lg : L2 a r g) (aF' : Act a r q F')
    (hP' : IsApp a r q D₀ F' P' ε' M') (lg' : L2 a r g') (hM₀ : 0 < M₀)
    (hg : eLpNorm (nrm a r g) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M₀)
    (hX' : eLpNorm (nrm a r fun y => F' y - g' y) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M₀)
    (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ (fun y => P y - g y) (fun y => P' y - g' y) u v‖ ≤
      ‖FF r w σ (fun y => F y - g y) (fun y => F' y - g' y) u v‖ + ε * M₀ + ε' * (M + M₀) := by
  have lF' : L2 a r F' := L2.of_le aF'.meas (aF'.two hq)
  have lP : L2 a r P := L2.of_le hP.meas hP.two
  have hM : 0 < M := by linarith [hP.one]
  have h1 := new_one hq hO aF' hP' lg' (lP.sub lg) (by linarith : 0 < M + M₀)
    (lq_sub hq hM.le hM₀.le hP.bd hg) σ
  have h2 := new_one hq hO aF hP lg (lF'.sub lg') hM₀ hX' (sw σ)
  rw [← FF_swap r w σ, ← FF_swap r w σ] at h2
  linarith

/-! ### The old arguments -/

section Levels

variable {K : ℝ} {C : ℕ} {F : Fin 4 → ℝ → ℂ} {G : ℕ → ℝ → ℂ}

theorem gz_lq (hL : Levels a r q D₀ K C F G) {m t : ℕ} (hm : m ≤ t) :
    eLpNorm (nrm a r (gz G m)) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal (Real.exp (kk K (C + 1) t ^ C)) := by
  unfold gz
  split_ifs with h
  · refine (hL.app m h).bd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hK1 : (1 : ℝ) ≤ K := by linarith [hL.hK]
    have hA : 1 ≤ C + 1 := Nat.succ_le_succ (Nat.zero_le C)
    exact pow_le_pow_left₀ (by linarith [kk_ge hK1 hA m]) (kk_mono hK1 hA hm) C
  · have e : nrm a r (fun _ => (0 : ℂ)) = 0 := rfl
    rw [e, eLpNorm_zero]
    exact zero_le

/-- The `L^q` bound of the old arguments. -/
def Mold (K : ℝ) (C t : ℕ) : ℝ := 2 * Real.exp (kk K (C + 1) t ^ C)

theorem Mold_pos (K : ℝ) (C t : ℕ) : 0 < Mold K C t := by
  unfold Mold
  positivity

theorem exp_kk_ge (hL : Levels a r q D₀ K C F G) (t : ℕ) : 1 ≤ Real.exp (kk K (C + 1) t ^ C) := by
  have hK1 : (1 : ℝ) ≤ K := by linarith [hL.hK]
  have h := kk_ge hK1 (Nat.succ_le_succ (Nat.zero_le C) : 1 ≤ C + 1) t
  exact Real.one_le_exp (pow_nonneg (by linarith) C)

theorem inc_lq (hL : Levels a r q D₀ K C F G) {m t : ℕ} (hm : m ≤ t) :
    eLpNorm (nrm a r (inc G m)) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal (Mold K C t) := by
  have h := lq_sub hL.hq (Real.exp_pos _).le (Real.exp_pos _).le (gz_lq hL hm)
    (gz_lq hL ((Nat.sub_le m 4).trans hm))
  unfold Mold
  rw [two_mul]
  exact h

theorem rsd_lq (hL : Levels a r q D₀ K C F G) {m t : ℕ} (hm : m ≤ t) :
    eLpNorm (nrm a r (rsd F G m)) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal (Mold K C t) := by
  have h1 : eLpNorm (nrm a r (F (slotOf m))) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (hL.act _).nq
  have h := lq_sub hL.hq zero_le_one (Real.exp_pos _).le h1 (gz_lq hL hm)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold Mold
  linarith [exp_kk_ge hL t]

/-- `k_t^θ ≥ 3`. -/
theorem rate_ge {K : ℝ} (hK : 9 ≤ K) {A : ℕ} (hA : 1 ≤ A) {t : ℕ} (ht : 7 ≤ t) :
    3 ≤ kk K A t ^ (1 / (2 * (A : ℝ) ^ 7)) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  set x := kk K A (t - 7) with hx
  have hx9 : 9 ≤ x := hK.trans (kk_ge (by linarith) hA _)
  have hx0 : 0 ≤ x := by linarith
  have e1 : kk K A t = x ^ (A ^ 7) := by
    rw [hx]
    unfold kk
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel ht]
  have e3 : ((A ^ 7 : ℕ) : ℝ) * (1 / (2 * (A : ℝ) ^ 7)) = 1 / 2 := by
    push_cast
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e1, ← Real.rpow_natCast x (A ^ 7), ← Real.rpow_mul hx0, e3, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The new argument in the position of the old level `s`. -/
def nwa (G : ℕ → ℝ → ℂ) (s : ℕ) (P : ℝ → ℂ) : ℝ → ℂ := fun y => P y - gz G s y

/-- **Proposition 5.6, the pair estimates.**  Let `s₀ < t` be the two earliest increment levels, `t ≥ 12`,
and let `sa, sb` be the last updates before `t` in the two complementary positions.  Let `Pa`, `Pb` be new
approximants there, the first accurate enough for the old arguments and the second for the old
arguments and `Pa`.  Then every pair of the arguments (9) has form norm at most `exp(-k_t^θ)` against
normalized `L²` opponents; the permutation `σ` lists the positions. -/
theorem prop_5_6_pairs (hL : Levels a r q D₀ K C F G) (hK9 : 9 ≤ K) (hO : Opp a r D₀ w u v)
    {s₀ t sa sb : ℕ} (hs : 1 ≤ s₀) (hst : s₀ < t) (ht : 12 ≤ t) (hne : slotOf s₀ ≠ slotOf t)
    (ha1 : t - 3 ≤ sa) (ha2 : sa < t) (hb1 : t - 3 ≤ sb) (hb2 : sb < t)
    (hna : slotOf s₀ ≠ slotOf sa) (hnb : slotOf s₀ ≠ slotOf sb) (hab : slotOf sa ≠ slotOf sb)
    {Pa Pb : ℝ → ℂ} {εa εb Ma Mb : ℝ} (hPa : IsApp a r q D₀ (F (slotOf sa)) Pa εa Ma)
    (hPb : IsApp a r q D₀ (F (slotOf sb)) Pb εb Mb) (hεb : 0 ≤ εb)
    (hA : εa * Mold K C t ≤ Real.exp (-(2 * kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))))
    (hB : εb * (Ma + Mold K C t) ≤
      Real.exp (-(2 * kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))))
    (σ : Equiv.Perm (Fin 4)) :
    let η := Real.exp (-(kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))
    ‖FF r w σ (inc G s₀) (inc G t) u v‖ ≤ η ∧ ‖FF r w σ (inc G s₀) (nwa G sa Pa) u v‖ ≤ η ∧
      ‖FF r w σ (inc G s₀) (nwa G sb Pb) u v‖ ≤ η ∧ ‖FF r w σ (inc G t) (nwa G sa Pa) u v‖ ≤ η ∧
      ‖FF r w σ (inc G t) (nwa G sb Pb) u v‖ ≤ η ∧ ‖FF r w σ (nwa G sa Pa) (nwa G sb Pb) u v‖ ≤ η := by
  intro η
  set x := kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)) with hx
  set E := Real.exp (-(2 * x)) with hE
  obtain ⟨p1, p2⟩ := lemma_5_5_pairs hL hK9 hO hs hst ht hne σ
  have hM0 := Mold_pos K C t
  have hMa : 1 ≤ Ma := hPa.one
  -- the arguments of the old tuple
  have tt : TArg F G t (slotOf t) (inc G t) := Or.inl ⟨rfl, rfl⟩
  have ta : TArg F G t (slotOf sa) (rsd F G sa) := Or.inr ⟨sa, ha1, ha2, rfl, rfl⟩
  have tb : TArg F G t (slotOf sb) (rsd F G sb) := Or.inr ⟨sb, hb1, hb2, rfl, rfl⟩
  have nta : slotOf t ≠ slotOf sa := (slotOf_ne ha2 (by omega)).symm
  have ntb : slotOf t ≠ slotOf sb := (slotOf_ne hb2 (by omega)).symm
  have o1 : ‖FF r w σ (inc G s₀) (inc G t) u v‖ ≤ E := p1 _ _ tt hne
  have o2 : ‖FF r w σ (inc G s₀) (rsd F G sa) u v‖ ≤ E := p1 _ _ ta hna
  have o3 : ‖FF r w σ (inc G s₀) (rsd F G sb) u v‖ ≤ E := p1 _ _ tb hnb
  have o4 : ‖FF r w σ (inc G t) (rsd F G sa) u v‖ ≤ E := p2 _ _ _ _ tt ta nta
  have o5 : ‖FF r w σ (inc G t) (rsd F G sb) u v‖ ≤ E := p2 _ _ _ _ tt tb ntb
  have o6 : ‖FF r w σ (rsd F G sa) (rsd F G sb) u v‖ ≤ E := p2 _ _ _ _ ta tb hab
  -- the new residuals
  have hB' : εb * Mold K C t ≤ E := by
    refine le_trans ?_ hB
    exact mul_le_mul_of_nonneg_left (by linarith) hεb
  have li : ∀ m, L2 a r (inc G m) := fun m => (gz_l2 hL m).sub (gz_l2 hL (m - 4))
  have n2 : ‖FF r w σ (inc G s₀) (nwa G sa Pa) u v‖ ≤
      ‖FF r w σ (inc G s₀) (rsd F G sa) u v‖ + εa * Mold K C t :=
    new_one hL.hq hO (hL.act _) hPa (gz_l2 hL sa) (li s₀) hM0 (inc_lq hL hst.le) σ
  have n3 : ‖FF r w σ (inc G s₀) (nwa G sb Pb) u v‖ ≤
      ‖FF r w σ (inc G s₀) (rsd F G sb) u v‖ + εb * Mold K C t :=
    new_one hL.hq hO (hL.act _) hPb (gz_l2 hL sb) (li s₀) hM0 (inc_lq hL hst.le) σ
  have n4 : ‖FF r w σ (inc G t) (nwa G sa Pa) u v‖ ≤
      ‖FF r w σ (inc G t) (rsd F G sa) u v‖ + εa * Mold K C t :=
    new_one hL.hq hO (hL.act _) hPa (gz_l2 hL sa) (li t) hM0 (inc_lq hL le_rfl) σ
  have n5 : ‖FF r w σ (inc G t) (nwa G sb Pb) u v‖ ≤
      ‖FF r w σ (inc G t) (rsd F G sb) u v‖ + εb * Mold K C t :=
    new_one hL.hq hO (hL.act _) hPb (gz_l2 hL sb) (li t) hM0 (inc_lq hL le_rfl) σ
  have hgz : eLpNorm (nrm a r (gz G sa)) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal (Mold K C t) := by
    refine (gz_lq hL ha2.le).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold Mold
    linarith [Real.exp_pos (kk K (C + 1) t ^ C)]
  have n6 : ‖FF r w σ (nwa G sa Pa) (nwa G sb Pb) u v‖ ≤
      ‖FF r w σ (rsd F G sa) (rsd F G sb) u v‖ + εa * Mold K C t + εb * (Ma + Mold K C t) :=
    new_two hL.hq hO (hL.act _) hPa (gz_l2 hL sa) (hL.act _) hPb (gz_l2 hL sb) hM0 hgz
      (rsd_lq hL hb2.le) σ
  -- three small terms
  have hx3 : 3 ≤ x := rate_ge hK9 (Nat.succ_le_succ (Nat.zero_le C)) (by omega)
  have hE0 : 0 < E := Real.exp_pos _
  have hη : 3 * E ≤ η := by
    have h1 : (3 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : η = Real.exp x * E := by
      show Real.exp (-x) = Real.exp x * Real.exp (-(2 * x))
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 hE0.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The new arguments have normalized `L²` size at most two. -/
theorem new_size (hL : Levels a r q D₀ K C F G) (s : ℕ) {F' P : ℝ → ℂ} {ε M : ℝ}
    (hP : IsApp a r q D₀ F' P ε M) : eLpNorm (nrm a r (nwa G s P)) 2 ν0 ≤ 2 :=
  diff_two hP.two (gz_two hL s)

end Levels

/-- **The delayed fits supply the new approximants.** -/
theorem Delayed.isApp {g H N : ℕ} {ε B : ℝ} {K P : ℕ} {T : Set (List Bool)} {f : ℝ → ℂ}
    {pre : List Bool → List (ℝ → ℂ)} (𝒢 : Delayed g H N q D₀ ε a r B K P T f pre) {c : List Bool}
    (hc : c ∈ T) {M : ℝ} (hM : 1 ≤ M) (hN : ((P : ℝ) + N) * (2 ^ K * B) ≤ M) :
    IsApp (ca a r c) (cr r c) q D₀ f (dly a r f pre K (𝒢.col c) c) ε M where
  meas := 𝒢.meas hc
  two := 𝒢.two hc
  bd := by
    have m1 := nrm_meas (𝒢.meas hc) (ca a r c) (cr r c)
    refine (eLpNorm_le_of_ae_bound (C := M) m1.aestronglyMeasurable
      (ae_of_all _ fun y => (𝒢.sup hc _).trans hN)).trans (le_of_eq ?_)
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  one := hM
  small := 𝒢.small hc

end

end TrilinearHilbert.Manuscript.LocalFit

/-!
# Proposition 5.6 (p. 35): one pair of low labels

For a fixed pair of low atoms, apply Corollary 5.2 "on both sides of each replacement, and then
Lemma 5.3 to each retained term".

* `chm A κ` — the multiplier `A(y) e(κ y)`; `ret_term` — a retained term of Corollary 5.2 is a finite sum
  of forms with kernel `w e(λ t²)`, after the modulation `e(γ t)` is distributed between the two
  positions;
* `Ker.cut` — a form does not change if its inputs are cut to the interval;
* `Cells.mono`, `InRoot.mono` — fewer scales;
* `Preds` — the families in the two high positions contain all predictor columns of the finite list;
* **`low_pair`** — the length-weighted error of replacing both high inputs by their delayed projections.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction Chart Quasi
open ScaleSum (mw mw_nonneg)

noncomputable section

/-! ### Distributing the modulation -/

/-- An atom with a modulation. -/
def chm {ι : Type} [Fintype ι] (A : Atom ι) (κ₀ : ℝ) : ℝ → ℂ := fun y => A.eval y * ee (κ₀ * y)

theorem chm_mult {ι : Type} [Fintype ι] {g H : ℕ} {A : Atom ι} (hA : Cx g H A) (h1 : ∀ y, ‖A.eval y‖ ≤ 1)
    (κ₀ : ℝ) : Mult (chm A κ₀) where
  meas := (Detect.cx_measurable hA).mul (ee_continuous.comp (continuous_const.mul continuous_id)).measurable
  le_one := fun y => by
    show ‖A.eval y * ee (κ₀ * y)‖ ≤ 1
    rw [norm_mul, ee_norm, mul_one]
    exact h1 y

/-- The difference of two slots. -/
def slo (i j : Fin 4) : ℝ := ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)

theorem slo_ne {i j : Fin 4} (h : i ≠ j) : slo i j ≠ 0 := by
  intro h0
  have h1 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := sub_eq_zero.1 h0
  exact h (Fin.ext (by exact_mod_cast h1))

/-- `e(γ t) = e(γ (x + i t)/(i - j)) e(-γ (x + j t)/(i - j))`. -/
theorem split_mod {i j : Fin 4} (h : i ≠ j) (γ x t : ℝ) :
    ee (γ * t) = ee (γ / slo i j * (x + ((i : ℕ) : ℝ) * t)) *
      ee (-(γ / slo i j) * (x + ((j : ℕ) : ℝ) * t)) := by
  rw [← ee_add]
  congr 1
  have h0 := slo_ne h
  have h1 : γ / slo i j * (x + ((i : ℕ) : ℝ) * t) + -(γ / slo i j) * (x + ((j : ℕ) : ℝ) * t) =
      γ / slo i j * slo i j * t := by
    unfold slo
    ring
  rw [h1, div_mul_cancel₀ _ h0]

/-- **A retained term** as a finite sum of forms with a quadratic phase. -/
theorem ret_term {ι : Type} [Fintype ι] {g H : ℕ} {A A' : Atom ι} (hA : Cx g H A) (hA' : Cx g H A')
    (h1 : ∀ y, ‖A.eval y‖ ≤ 1) (h1' : ∀ y, ‖A'.eval y‖ ≤ 1) {a r c D : ℝ} {w : ℝ → ℝ → ℂ}
    (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c) {i j : Fin 4} (hij : i ≠ j) (T : Finset (ℝ × ℝ))
    (z : ℝ × ℝ → ℂ) (F G : V2) :
    LocalForm.HI r (fun x t => w x t * (A.eval (x + ((i : ℕ) : ℝ) * t) * A'.eval (x + ((j : ℕ) : ℝ) * t) *
        expS T z t)) (two i j (fun y => F y) fun y => G y) =
      ∑ P ∈ T, z P * LocalForm.HI r (fun x t => w x t * ee (P.1 * t ^ 2))
        (two i j (fun y => mulL (chm_mult hA h1 (P.2 / slo i j)) F y)
          fun y => mulL (chm_mult hA' h1' (-(P.2 / slo i j))) G y) := by
  -- the kernel of one frequency
  have hker : ∀ P : ℝ × ℝ, Ker a r (D * 1) fun x t => w x t * (ee (P.1 * t ^ 2) *
      (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
        chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t))) := by
    intro P
    have m1 := chm_mult hA h1 (P.2 / slo i j)
    have m2 := chm_mult hA' h1' (-(P.2 / slo i j))
    refine hw.ker2 hr hc (V := fun x t => ee (P.1 * t ^ 2) *
      (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
        chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t))) ?_ fun x t => ?_
    · have q1 : Measurable fun p : ℝ × ℝ => ee (P.1 * p.2 ^ 2) :=
        (ee_continuous.comp (continuous_const.mul (continuous_snd.pow 2))).measurable
      have q2 : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => p.1 + s * p.2 := fun s =>
        measurable_fst.add (measurable_const.mul measurable_snd)
      exact q1.mul ((m1.meas.comp (q2 _)).mul (m2.meas.comp (q2 _)))
    · show ‖ee (P.1 * t ^ 2) * (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
        chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t))‖ ≤ 1
      rw [norm_mul, ee_norm, one_mul, norm_mul]
      exact mul_le_one₀ (m1.le_one _) (norm_nonneg _) (m2.le_one _)
  have e1 : (fun x t => w x t * (A.eval (x + ((i : ℕ) : ℝ) * t) * A'.eval (x + ((j : ℕ) : ℝ) * t) *
      expS T z t)) = fun x t => ∑ P ∈ T, z P * (w x t * (ee (P.1 * t ^ 2) *
        (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
          chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t)))) := by
    funext x t
    unfold expS
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    show w x t * (A.eval (x + ((i : ℕ) : ℝ) * t) * A'.eval (x + ((j : ℕ) : ℝ) * t) *
        (z P * (ee (P.1 * t ^ 2) * ee (P.2 * t)))) =
      z P * (w x t * (ee (P.1 * t ^ 2) * (A.eval (x + ((i : ℕ) : ℝ) * t) *
        ee (P.2 / slo i j * (x + ((i : ℕ) : ℝ) * t)) * (A'.eval (x + ((j : ℕ) : ℝ) * t) *
          ee (-(P.2 / slo i j) * (x + ((j : ℕ) : ℝ) * t))))))
    rw [split_mod hij P.2 x t]
    ring
  rw [e1, form_sum T z (E := fun _ => D * 1) (fun P _ => hker P) hij (lp_meas F) (lp_meas G) (Lp.memLp F)
    (Lp.memLp G)]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  have e2 : (fun x t => w x t * (ee (P.1 * t ^ 2) * (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
      chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t)))) =
      fun x t => w x t * ee (P.1 * t ^ 2) * (chm A (P.2 / slo i j) (x + ((i : ℕ) : ℝ) * t) *
        chm A' (-(P.2 / slo i j)) (x + ((j : ℕ) : ℝ) * t)) := by
    funext x t
    ring
  refine (congrArg (fun W => LocalForm.HI r W (two i j (fun y => F y) fun y => G y)) e2).trans ?_
  exact form_mul (quad_ker hw hr hc P.1) hij (chm_mult hA h1 (P.2 / slo i j))
    (chm_mult hA' h1' (-(P.2 / slo i j))) F G

/-! ### Cutting the inputs, dropping scales -/

/-- The form does not change if both inputs are cut to the interval. -/
theorem Ker.cut {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (hij : i ≠ j) (F G : V2) :
    LocalForm.HI r W (two i j (fun y => F y) fun y => G y) =
      LocalForm.HI r W (two i j (fun y => Xc a r F y) fun y => Xc a r G y) := by
  have h : ∀ X : V2, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a r → X y = Xc a r X y := by
    intro X
    filter_upwards [Xc_ae a r X] with y hy hyC
    rw [hy, Set.indicator_of_mem hyC]
  rw [form_loc hW hij G (h F), two_swap hij, form_loc hW hij.symm (Xc a r F) (h G), two_swap hij.symm]

variable {κ : Type*} {N N' : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ} {l₀ w₀ : ℝ}

theorem Cells.mono (h : N' ⊆ N) (hC : Cells l₀ w₀ N J q a dp m) : Cells l₀ w₀ N' J q a dp m where
  size := fun n hn => hC.size n (h hn)
  pos := fun n hn => hC.pos n (h hn)
  inj := fun n hn n' hn' => hC.inj n (h hn) n' (h hn')
  disj := hC.disj

theorem InRoot.mono (h : N' ⊆ N) (hR : InRoot N J dp m) : InRoot N' J dp m := fun n hn => hR n (h hn)

/-- **All predictors of the list are present**: for every frequency `P` of the term `l` the family
contains a column `(ψ̄, √ε e_p)` on every cell, and the input has no component in the direction `p`. -/
def Preds {𝓛 : Type} (l₀ w₀ : ℝ) (𝒯 : 𝓛 → Finset (ℝ × ℝ)) (ψ : 𝓛 → ℝ × ℝ → ℝ → ℂ) (ε : ℝ) {d : ℕ}
    (mask : ℕ → ℤ → Finset (Fin d)) (birth : Fin d → Set ℝ) (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ)
    (F : LV d l₀ w₀) : Prop :=
  ∀ l, ∀ P ∈ 𝒯 l, ∃ p : Fin d, PCol l₀ w₀ (birthColumn birth φ α) p (ψ l P) ε ∧
    (∀ h k, p ∈ mask h k) ∧ cooL l₀ w₀ d p.succ F = 0

/-! ### Fewer scales -/

open Classical in
theorem sum_ext (h : N' ⊆ N) (f : ℤ → κ → ℝ) :
    ∑ n ∈ N, ∑ k ∈ (if n ∈ N' then J n else ∅), f n k = ∑ n ∈ N', ∑ k ∈ J n, f n k := by
  symm
  refine (Finset.sum_congr rfl fun n hn => ?_).trans (Finset.sum_subset h fun n _ hn => ?_)
  · rw [if_pos hn]
  · rw [if_neg hn, Finset.sum_empty]

open Classical in
/-- An input class at some of the scales, with no intervals at the other ones. -/
theorem inp_ext {X₀ : ℝ} {Fs : ℤ → κ → V2} (h : N' ⊆ N) (hF : Inp N' q J a X₀ Fs) :
    Inp N q (fun n => if n ∈ N' then J n else ∅) a X₀ Fs := by
  intro ψ hψ
  obtain ⟨h1, h2⟩ := hF hψ
  refine ⟨?_, ?_⟩
  · intro C B hB hm A hA Ω hΩ
    have hm' : ∀ ξ, ∑ n ∈ N', ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B := fun ξ =>
      (Finset.sum_le_sum_of_subset_of_nonneg h fun n _ _ =>
        Finset.sum_nonneg fun ν _ => mw_nonneg _).trans (hm ξ)
    obtain ⟨g1, g2⟩ := h1 C B hB hm' hA hΩ
    have e : ∀ f : ℤ → ℝ → κ → ℝ, ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ (if n ∈ N' then J n else ∅), f n ν k =
        ∑ n ∈ N', ∑ ν ∈ C n, ∑ k ∈ J n, f n ν k := by
      intro f
      symm
      refine (Finset.sum_congr rfl fun n hn => ?_).trans (Finset.sum_subset h fun n _ hn => ?_)
      · rw [if_pos hn]
      · rw [if_neg hn]
        exact Finset.sum_eq_zero fun ν _ => Finset.sum_empty
    exact ⟨(e _).trans_le g1, (e _).trans_le g2⟩
  · intro n _
    by_cases hn : n ∈ N'
    · show ∑ k ∈ (if n ∈ N' then J n else ∅), _ ≤ _
      rw [if_pos hn]
      exact h2 n hn
    · show ∑ k ∈ (if n ∈ N' then J n else ∅), _ ≤ _
      rw [if_neg hn, Finset.sum_empty]
      exact sq_nonneg _

/-! ### Subtracting older projections -/

theorem inp_neg {X₀ : ℝ} {Fs : ℤ → κ → V2} (hF : Inp N q J a X₀ Fs) : Inp N q J a X₀ fun n k => -Fs n k := by
  intro ψ h
  have h' : Mult fun y => -ψ y := ⟨h.meas.neg, fun y => by
    rw [norm_neg]
    exact h.le_one y⟩
  have e : (fun n k => mulL h (-Fs n k)) = fun n k => mulL h' (Fs n k) := by
    funext n k
    rw [map_neg]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_neg (mulL h (Fs n k)), mulL_ae h (Fs n k), mulL_ae h' (Fs n k)] with y a1 a2 a3
    rw [a1, Pi.neg_apply, a2, a3, neg_mul]
  rw [e]
  exact hF h'

theorem inp_sub {X₀ X₁ : ℝ} {Fs Gs : ℤ → κ → V2} (hq : ∀ n, 0 < q n) (hX : 0 ≤ X₀) (hY : 0 ≤ X₁) (hF : Inp N q J a X₀ Fs)
    (hG : Inp N q J a X₁ Gs) : Inp N q J a (2 * (X₀ + X₁)) fun n k => Fs n k - Gs n k := by
  have h : Inp N q J a (2 * (X₀ + X₁)) fun n k => Fs n k + -Gs n k := inp_add hq hX hY hF (inp_neg hG)
  have e : (fun n k => Fs n k - Gs n k) = fun n k => Fs n k + -Gs n k := by
    funext n k
    exact sub_eq_add_neg _ _
  rw [e]
  intro ψ hh
  exact h hh

/-- The form is linear in the second input. -/
theorem form_sub' {a₀ r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a₀ r E W) {i j : Fin 4} (hij : i ≠ j)
    (g u v : V2) : LocalForm.HI r W (two i j (fun y => g y) fun y => u y) -
      LocalForm.HI r W (two i j (fun y => g y) fun y => v y) =
        LocalForm.HI r W (two i j (fun y => g y) fun y => (u - v) y) := by
  rw [two_swap hij, two_swap hij, two_swap hij]
  exact form_sub hW hij.symm u v g

/-- The change of a form when both inputs change, with fixed functions subtracted. -/
theorem form_tri {a₀ r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a₀ r E W) {i j : Fin 4} (hij : i ≠ j)
    (A₀ A₁ g B₀ B₁ h : V2) :
    LocalForm.HI r W (two i j (fun y => (A₀ - g) y) fun y => (B₀ - h) y) -
      LocalForm.HI r W (two i j (fun y => (A₁ - g) y) fun y => (B₁ - h) y) =
    (LocalForm.HI r W (two i j (fun y => A₀ y) fun y => B₀ y) -
      LocalForm.HI r W (two i j (fun y => A₁ y) fun y => B₁ y)) -
    (LocalForm.HI r W (two i j (fun y => A₀ y) fun y => h y) -
      LocalForm.HI r W (two i j (fun y => A₁ y) fun y => h y)) -
    (LocalForm.HI r W (two i j (fun y => g y) fun y => B₀ y) -
      LocalForm.HI r W (two i j (fun y => g y) fun y => B₁ y)) := by
  rw [← form_sub hW hij A₀ g (B₀ - h), ← form_sub hW hij A₁ g (B₁ - h), ← form_sub' hW hij A₀ B₀ h,
    ← form_sub' hW hij g B₀ h, ← form_sub' hW hij A₁ B₁ h, ← form_sub' hW hij g B₁ h]
  ring

/-- Cutting the replaced inputs to the interval. -/
theorem Ker.cut_sub {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (hij : i ≠ j)
    (F G A B : V2) : LocalForm.HI r W (two i j (fun y => (F - A) y) fun y => (G - B) y) =
      LocalForm.HI r W (two i j (fun y => (Xc a r F - A) y) fun y => (Xc a r G - B) y) := by
  have h : ∀ X Z : V2, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a r → (X - Z) y = (Xc a r X - Z) y := by
    intro X Z
    filter_upwards [Xc_ae a r X, Lp.coeFn_sub X Z, Lp.coeFn_sub (Xc a r X) Z] with y hy h1 h2 hyC
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, hy, Set.indicator_of_mem hyC]
  rw [form_loc hW hij (G - B) (h F A), two_swap hij, form_loc hW hij.symm (Xc a r F - A) (h G B),
    two_swap hij.symm]

/-! ### The replacement for one pair -/

set_option maxHeartbeats 2000000 in
/-- **Replacing both high inputs against one pair of low atoms** (Proposition 5.6, p. 35), with admissible
sequences `Ga`, `Gb` subtracted: in (9) these are the older projections `g_{e,prev}`.  The finite list of
predictors depends only on the atoms, the slots and the scales `N`; the estimate holds for all sets
`N' ⊆ N` of scales.  If the families in the two high
positions contain them, then the error consists of twice the error of Corollary 5.2 and the errors of
Lemma 5.3 for the retained terms. -/
theorem low_pair [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ (C₀ K₁ : ℕ) (C : ℝ) (p₀ : ℕ), 0 ≤ C ∧
    ∀ {ι κ' : Type} [Fintype ι] [Fintype κ'] {H : ℕ} (M : ℕ) {φ₁ : Atom ι} {φ₂ : Atom κ'},
      Cx g H φ₁ → Cx g H φ₂ → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ (𝓛 : Type) (_ : Fintype 𝓛) (H₁ : ℕ) (Ai Aj Q : 𝓛 → Atom (ι ⊕ κ')) (b : 𝓛 → ℂ)
        (𝒯 : 𝓛 → Finset (ℝ × ℝ)),
      (H₁ : ℝ) ≤ qp C₀ (Real.log H) * 4 ^ M + Detect.LZ ∧ ∑ l, ‖b l‖ ≤ C * qp C₀ (Real.log H) ∧
      Fintype.card 𝓛 ≤ LN M H (Fintype.card ι + Fintype.card κ') ∧
      (∀ l, Cx g H₁ (Ai l) ∧ Cx g H₁ (Aj l) ∧ (∀ y, ‖(Ai l).eval y‖ ≤ 1) ∧ ∀ y, ‖(Aj l).eval y‖ ≤ 1) ∧
      (∀ l, ∀ P ∈ 𝒯 l,
        (∃ β, Cramer.VH (hgtL K₁ H₁ M M) β ∧ P.1 = Tiny.ev (ThQ (Q l)) β) ∧
          ∃ β, Cramer.VH (hgtL K₁ H₁ M M) β ∧ P.2 = Tiny.ev (ThL (Q l)) β) ∧
      ∀ {N' : Finset ℤ}, N' ⊆ N →
      ∀ {l₀ w₀ : ℝ} {J : ℤ → Finset κ} {a : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < w₀ →
      Cells l₀ w₀ N' J q a dp m → InRoot N' J dp m →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ → (∀ n k, SK (a n k) (q n) c D₀ (kr n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D₀ (kr n k)) → ∀ {D : ℝ} (hD : 2 ≤ D) {ε ε' : ℝ},
      0 ≤ ε → ε ≤ 1 → 0 ≤ ε' → ε' ≤ 1 →
      ∀ {d : ℕ} {mask : ℕ → ℤ → Finset (Fin d)} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ}
        {α : Fin d → ℝ} (hA : Fam l₀ w₀ D mask birth φ α) (F : LV d l₀ w₀),
      Preds l₀ w₀ 𝒯 (fun l P => chm (Ai l) (P.2 / slo i j)) ε mask birth φ α F →
      ∀ {d' : ℕ} {mask' : ℕ → ℤ → Finset (Fin d')} {birth' : Fin d' → Set ℝ} {φ' : ℝ → Fin d' → ℂ}
        {α' : Fin d' → ℝ} (hB : Fam l₀ w₀ D mask' birth' φ' α') (G : LV d' l₀ w₀),
      Preds l₀ w₀ 𝒯 (fun l P => chm (Aj l) (-(P.2 / slo i j))) ε' mask' birth' φ' α' G →
      ∀ {Ga Gb : ℤ → κ → V2} {Ya Yb : ℝ}, 0 ≤ Ya → 0 ≤ Yb → Inp N' q J a Ya Ga → Inp N' q J a Yb Gb →
      ∀ K : ℕ,
        ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => (cooL l₀ w₀ d 0 F - Ga n k) y)
              fun y => (cooL l₀ w₀ d' 0 G - Gb n k) y) -
          LocalForm.HI (q n) (fun x t => kr n k x t *
              (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => (cooL l₀ w₀ d 0 (PP (hA.mem hD) mask (dp n + K) F) - Ga n k) y)
              fun y => (cooL l₀ w₀ d' 0 (PP (hB.mem hD) mask' (dp n + K) G) - Gb n k) y)‖ ≤
          (C * D₀ * (qp C₀ (Real.log H) *
              (1 + Real.log (qp C₀ (Real.log H) + Detect.LZ) + M) ^ p₀ * (1 / 2) ^ M) *
              (8 * (1 + 2 * (CD D + K)) ^ 2) +
            (∑ l, ‖b l‖ * (𝒯 l).card) * (4 * (hgtL K₁ H₁ M M : ℝ)) *
              (C * D₀ * (1 + hgtL K₁ H₁ M M) * (1 + CD D + K) *
                ((1 / 2) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε')))) *
            ((‖F‖ + Ya) * (‖G‖ + Yb)) := by
  classical
  obtain ⟨C₀, K₁, C₁, p₀, hC₁, h52⟩ := corollary_5_2 (κ := κ) hg hc hc2
  obtain ⟨C₂, hC₂, h53⟩ := replace_two (κ := κ) hc hc2
  obtain ⟨C₃, hC₃, h531⟩ := replace_one (κ := κ) hc hc2
  refine ⟨C₀, K₁, C₁ + (C₂ + 4 * C₃), p₀, by positivity, ?_⟩
  intro ι κ' _ _ H M φ₁ φ₂ hφ₁ hφ₂ i₁ i₂ i j hij N q hq0 hq
  obtain ⟨𝓛, inst, H₁, Ai, Aj, Q, b, T, z, hH₁, hb, hnum, hAA, hT, hmain⟩ :=
    h52 M hφ₁ hφ₂ i₁ i₂ hij (N := N) hq0 hq
  have hE0 : 0 ≤ qp C₀ (Real.log H) :=
    le_trans zero_le_one (one_le_qp C₀ (Real.log_natCast_nonneg H))
  refine ⟨𝓛, inst, H₁, Ai, Aj, Q, b, fun l => N.biUnion (T l), hH₁, ?_, hnum, hAA, ?_, ?_⟩
  · exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)
  · intro l P hP
    obtain ⟨n, hn, hP⟩ := Finset.mem_biUnion.1 hP
    exact ⟨((hT l n hn).1 P hP).1, ((hT l n hn).1 P hP).2.1⟩
  intro N' hNN l₀ w₀ J a dp m hw₀ hCe hR D₀ kr hD₀ hkr hadm D hD ε ε' hε hε1 hε' hε1' d mask birth φ α hA F hF
    d' mask' birth' φ' α' hB G hG Ga Gb Ya Yb hYa hYb hGa hGb K
  set 𝒯 : 𝓛 → Finset (ℝ × ℝ) := fun l => N.biUnion (T l) with h𝒯
  set hh : ℝ := (hgtL K₁ H₁ M M : ℝ) with hhh
  have hh0 : 0 ≤ hh := Nat.cast_nonneg _
  have hcd := CD_nonneg hD
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  -- names for the inputs
  set F₀ : V2 := cooL l₀ w₀ d 0 F with hF₀
  set G₀ : V2 := cooL l₀ w₀ d' 0 G with hG₀
  set F₁ : ℤ → V2 := fun n => cooL l₀ w₀ d 0 (PP (hA.mem hD) mask (dp n + K) F) with hF₁
  set G₁ : ℤ → V2 := fun n => cooL l₀ w₀ d' 0 (PP (hB.mem hD) mask' (dp n + K) G) with hG₁
  -- the kernels
  set Wφ : ℤ → κ → ℝ → ℝ → ℂ := fun n k x t => kr n k x t *
    (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)) with hWφ
  set Wl : 𝓛 → ℤ → κ → ℝ → ℝ → ℂ := fun l n k x t => kr n k x t *
    ((Ai l).eval (x + ((i : ℕ) : ℝ) * t) * (Aj l).eval (x + ((j : ℕ) : ℝ) * t) *
      expS (T l n) (z l n) t) with hWl
  have mline : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => p.1 + s * p.2 := fun s =>
    measurable_fst.add (measurable_const.mul measurable_snd)
  have kφ : ∃ E : ℝ, ∀ n k, Ker (a n k) (q n) E (Wφ n k) := by
    refine ⟨D₀ * (((2 * (H : ℝ) + 1) ^ Fintype.card ι * (H : ℝ) ^ g) *
      ((2 * (H : ℝ) + 1) ^ Fintype.card κ' * (H : ℝ) ^ g)), fun n k => (hkr n k).ker2 (hq0 n) hc
      (V := fun x t => φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t))
      (((Detect.cx_measurable hφ₁).comp (mline _)).mul ((Detect.cx_measurable hφ₂).comp (mline _)))
      fun x t => ?_⟩
    show ‖φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hφ₁.eval_bound _) (hφ₂.eval_bound _) (norm_nonneg _)
      ((norm_nonneg _).trans (hφ₁.eval_bound 0))
  obtain ⟨Eφ, kφ⟩ := kφ
  have kl : ∀ l n k, Ker (a n k) (q n) (D₀ * ∑ P ∈ T l n, ‖z l n P‖) (Wl l n k) := by
    intro l n k
    obtain ⟨a1, a2, a3, a4⟩ := hAA l
    refine (hkr n k).ker2 (hq0 n) hc
      (V := fun x t => (Ai l).eval (x + ((i : ℕ) : ℝ) * t) * (Aj l).eval (x + ((j : ℕ) : ℝ) * t) *
        expS (T l n) (z l n) t)
      ((((Detect.cx_measurable a1).comp (mline _)).mul ((Detect.cx_measurable a2).comp (mline _))).mul
        ((expS_cont _ _).measurable.comp measurable_snd)) fun x t => ?_
    show ‖(Ai l).eval (x + ((i : ℕ) : ℝ) * t) * (Aj l).eval (x + ((j : ℕ) : ℝ) * t) *
      expS (T l n) (z l n) t‖ ≤ _
    rw [norm_mul, norm_mul]
    have h1 : ‖(Ai l).eval (x + ((i : ℕ) : ℝ) * t)‖ * ‖(Aj l).eval (x + ((j : ℕ) : ℝ) * t)‖ ≤ 1 :=
      mul_le_one₀ (a3 _) (norm_nonneg _) (a4 _)
    calc _ ≤ 1 * ∑ P ∈ T l n, ‖z l n P‖ :=
          mul_le_mul h1 (expS_le _ _ t) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hmain' := fun {F' G' : ℤ → κ → V2} {X' Y' : ℝ} (hX' : 0 ≤ X') (hY' : 0 ≤ Y')
      (hF' : Inp N' q J a X' F') (hG' : Inp N' q J a Y' G') =>
    hmain (J := fun n => if n ∈ N' then J n else ∅) hCe.disj hD₀ hkr hadm hX' hY' (inp_ext hNN hF')
      (inp_ext hNN hG')
  simp only [sum_ext hNN] at hmain'
  -- the two applications of Corollary 5.2
  set X₁ : ℝ := 2 * (CD D * ‖F‖ + K * ‖F‖) with hX₁
  set Y₁ : ℝ := 2 * (CD D * ‖G‖ + K * ‖G‖) with hY₁
  have hX₁0 : 0 ≤ X₁ := by
    show 0 ≤ 2 * (CD D * ‖F‖ + K * ‖F‖)
    positivity
  have hY₁0 : 0 ≤ Y₁ := by
    show 0 ≤ 2 * (CD D * ‖G‖ + K * ‖G‖)
    positivity
  have s0 := hmain' (mul_nonneg zero_le_two (add_nonneg (norm_nonneg F₀) hYa))
    (mul_nonneg zero_le_two (add_nonneg (norm_nonneg G₀) hYb))
    (inp_sub hq0 (norm_nonneg F₀) hYa (inp_fixed hq0 J hCe.disj F₀) hGa)
    (inp_sub hq0 (norm_nonneg G₀) hYb (inp_fixed hq0 J hCe.disj G₀) hGb)
  have s1 := hmain' (mul_nonneg zero_le_two (add_nonneg hX₁0 hYa))
    (mul_nonneg zero_le_two (add_nonneg hY₁0 hYb))
    (inp_sub hq0 hX₁0 hYa (cur_inp hw₀ hCe hR hq0 hD hA F K) hGa)
    (inp_sub hq0 hY₁0 hYb (cur_inp hw₀ hCe hR hq0 hD hB G K) hGb)
  set ER : ℝ := qp C₀ (Real.log H) *
    (1 + Real.log (qp C₀ (Real.log H) + Detect.LZ) + M) ^ p₀ * (1 / 2) ^ M with hER
  -- the retained terms
  set R : ℤ → κ → V2 → V2 → ℂ := fun n k U V => ∑ l, b l * LocalForm.HI (q n) (Wl l n k)
    (two i j (fun y => U y) fun y => V y) with hR'
  have mA : ∀ (l : 𝓛) (P : ℝ × ℝ), Mult (chm (Ai l) (P.2 / slo i j)) := fun l P =>
    chm_mult (hAA l).1 (hAA l).2.2.1 (P.2 / slo i j)
  have mB : ∀ (l : 𝓛) (P : ℝ × ℝ), Mult (chm (Aj l) (-(P.2 / slo i j))) := fun l P =>
    chm_mult (hAA l).2.1 (hAA l).2.2.2 (-(P.2 / slo i j))
  set Δ : 𝓛 → ℝ × ℝ → ℤ → κ → ℝ := fun l P n k =>
    ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (P.1 * t ^ 2))
        (two i j (fun y => mulL (mA l P) (F₀ - Ga n k) y) fun y => mulL (mB l P) (G₀ - Gb n k) y) -
      LocalForm.HI (q n) (fun x t => kr n k x t * ee (P.1 * t ^ 2))
        (two i j (fun y => mulL (mA l P) (F₁ n - Ga n k) y)
          fun y => mulL (mB l P) (G₁ n - Gb n k) y)‖ with hΔ
  have hret : ∀ n ∈ N', ∀ k, ‖R n k (F₀ - Ga n k) (G₀ - Gb n k) - R n k (F₁ n - Ga n k) (G₁ n - Gb n k)‖ ≤
      ∑ l, ‖b l‖ * ∑ P ∈ 𝒯 l, if P ∈ T l n then 4 * hh * Δ l P n k else 0 := by
    intro n hn k
    show ‖∑ l, b l * LocalForm.HI (q n) (Wl l n k)
        (two i j (fun y => (F₀ - Ga n k) y) fun y => (G₀ - Gb n k) y) -
      ∑ l, b l * LocalForm.HI (q n) (Wl l n k)
        (two i j (fun y => (F₁ n - Ga n k) y) fun y => (G₁ n - Gb n k) y)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨a1, a2, a3, a4⟩ := hAA l
    have hsub : T l n ⊆ 𝒯 l := Finset.subset_biUnion_of_mem (T l) (hNN hn)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
    have r0 := ret_term a1 a2 a3 a4 (hkr n k) (hq0 n) hc hij (T l n) (z l n) (F₀ - Ga n k) (G₀ - Gb n k)
    have r1 := ret_term a1 a2 a3 a4 (hkr n k) (hq0 n) hc hij (T l n) (z l n) (F₁ n - Ga n k)
      (G₁ n - Gb n k)
    show ‖LocalForm.HI (q n) (fun x t => kr n k x t * ((Ai l).eval (x + ((i : ℕ) : ℝ) * t) *
        (Aj l).eval (x + ((j : ℕ) : ℝ) * t) * expS (T l n) (z l n) t))
          (two i j (fun y => (F₀ - Ga n k) y) fun y => (G₀ - Gb n k) y) -
      LocalForm.HI (q n) (fun x t => kr n k x t * ((Ai l).eval (x + ((i : ℕ) : ℝ) * t) *
        (Aj l).eval (x + ((j : ℕ) : ℝ) * t) * expS (T l n) (z l n) t))
          (two i j (fun y => (F₁ n - Ga n k) y) fun y => (G₁ n - Gb n k) y)‖ ≤ _
    rw [r0, r1, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun P => ‖z l n P‖) (fun _ _ => norm_nonneg _) hP).trans
      (hT l n (hNN hn)).2
  have nF := norm_nonneg F
  have nG := norm_nonneg G
  -- Lemma 5.3 for each retained term
  set θ : ℝ := (1 / 2 : ℝ) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε') with hθ'
  have hsε := Real.sqrt_nonneg ε
  have hsε' := Real.sqrt_nonneg ε'
  have hθ : 0 ≤ θ := by
    show 0 ≤ (1 / 2 : ℝ) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε')
    positivity
  have hθa : (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε ≤ θ := by
    show _ ≤ (1 / 2 : ℝ) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε')
    have h1 : 0 ≤ (1 + (K : ℝ)) * Real.sqrt ε' := by positivity
    linarith [mul_add (1 + (K : ℝ)) (Real.sqrt ε) (Real.sqrt ε')]
  have hθb : (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε' ≤ θ := by
    show _ ≤ (1 / 2 : ℝ) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε')
    have h1 : 0 ≤ (1 + (K : ℝ)) * Real.sqrt ε := by positivity
    linarith [mul_add (1 + (K : ℝ)) (Real.sqrt ε) (Real.sqrt ε')]
  set W : ℝ := (‖F‖ + Ya) * (‖G‖ + Yb) with hW
  have hW0 : 0 ≤ W := mul_nonneg (by linarith) (by linarith)
  have w1 : ‖F‖ * ‖G‖ ≤ W := mul_le_mul (by linarith) (by linarith) nG (by linarith)
  have w2 : ‖F‖ * Yb ≤ W := mul_le_mul (by linarith) (by linarith) hYb (by linarith)
  have w3 : ‖G‖ * Ya ≤ W := by
    have h1 : Ya * ‖G‖ ≤ W := mul_le_mul (by linarith) (by linarith) nG (by linarith)
    linarith [mul_comm Ya ‖G‖]
  set B₃ : ℝ := (C₂ + 4 * C₃) * D₀ * (1 + hh) * (1 + CD D + K) * θ with hB₃
  have h3 : ∀ l, ∀ P ∈ 𝒯 l, ∑ n ∈ N'.filter (fun n => P ∈ T l n), ∑ k ∈ J n, q n * Δ l P n k ≤
      B₃ * W := by
    intro l P hP
    obtain ⟨p, hp1, hp2, hp3⟩ := hF l P hP
    obtain ⟨p', hp1', hp2', hp3'⟩ := hG l P hP
    have hsub : N'.filter (fun n => P ∈ T l n) ⊆ N' := Finset.filter_subset _ _
    have hlam : ∀ n ∈ N'.filter (fun n => P ∈ T l n), |P.1| * q n ^ 2 ≤ hh := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      exact ((hT l n (hNN hn1)).1 P hn2).2.2
    have u1 := h53 hw₀ (hCe.mono hsub) (hR.mono hsub) hq0 hq hD₀ hkr hij hD hA hp1 hp2 (mA l P) hε hε1 F
      hp3 hB hp1' hp2' (mB l P) hε' hε1' G hp3' K P.1 hh0 hlam
    have u2 := h531 hw₀ (hCe.mono hsub) hq0 hq hD₀ hkr hij (hA.mem hD) hA.inh hp1 hp2 (mA l P) hε hε1 F
      hp3 hYb (adm_subset hsub (hGb (mB l P)).1) (fun n hn => (hGb (mB l P)).2 n (hsub hn)) K P.1 hh0 hlam
    have u3 := h531 hw₀ (hCe.mono hsub) hq0 hq hD₀ hkr hij.symm (hB.mem hD) hB.inh hp1' hp2' (mB l P) hε'
      hε1' G hp3' hYa (adm_subset hsub (hGa (mA l P)).1) (fun n hn => (hGa (mA l P)).2 n (hsub hn)) K P.1
      hh0 hlam
    have hpt : ∑ n ∈ N'.filter (fun n => P ∈ T l n), ∑ k ∈ J n, q n * Δ l P n k ≤
        C₂ * D₀ * (1 + hh) * (1 + CD D + K) * θ * (‖F‖ * ‖G‖) +
          C₃ * D₀ * (1 + hh) * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε) * (2 * ‖F‖ * Yb) +
          C₃ * D₀ * (1 + hh) * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε') * (2 * ‖G‖ * Ya) := by
      refine le_trans ?_ (add_le_add (add_le_add u1 u2) u3)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hq0 n).le
      show ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (P.1 * t ^ 2))
          (two i j (fun y => mulL (mA l P) (F₀ - Ga n k) y) fun y => mulL (mB l P) (G₀ - Gb n k) y) -
        LocalForm.HI (q n) (fun x t => kr n k x t * ee (P.1 * t ^ 2))
          (two i j (fun y => mulL (mA l P) (F₁ n - Ga n k) y)
            fun y => mulL (mB l P) (G₁ n - Gb n k) y)‖ ≤ _
      rw [map_sub, map_sub, map_sub, map_sub,
        form_tri (quad_ker (hkr n k) (hq0 n) hc P.1) hij (mulL (mA l P) F₀) (mulL (mA l P) (F₁ n))
          (mulL (mA l P) (Ga n k)) (mulL (mB l P) G₀) (mulL (mB l P) (G₁ n)) (mulL (mB l P) (Gb n k)),
        two_swap hij (fun y => mulL (mA l P) (Ga n k) y) fun y => mulL (mB l P) G₀ y,
        two_swap hij (fun y => mulL (mA l P) (Ga n k) y) fun y => mulL (mB l P) (G₁ n) y]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    refine hpt.trans ?_
    have hc0 : 1 ≤ 1 + CD D + K := by linarith
    have k1 : C₂ * D₀ * (1 + hh) * (1 + CD D + K) * θ * (‖F‖ * ‖G‖) ≤
        C₂ * D₀ * (1 + hh) * (1 + CD D + K) * θ * W := mul_le_mul_of_nonneg_left w1 (by positivity)
    have k2 : ∀ {t Z : ℝ}, 0 ≤ t → t ≤ θ → 0 ≤ Z → Z ≤ W →
        C₃ * D₀ * (1 + hh) * t * (2 * Z) ≤ 2 * (C₃ * D₀ * (1 + hh) * (1 + CD D + K) * θ * W) := by
      intro t Z _ htθ hZ0 hZW
      have g1 : t * Z ≤ θ * W := mul_le_mul htθ hZW hZ0 hθ
      have g2 : θ * W ≤ (1 + CD D + K) * (θ * W) := le_mul_of_one_le_left (mul_nonneg hθ hW0) hc0
      calc C₃ * D₀ * (1 + hh) * t * (2 * Z) = C₃ * D₀ * (1 + hh) * 2 * (t * Z) := by ring
        _ ≤ C₃ * D₀ * (1 + hh) * 2 * ((1 + CD D + K) * (θ * W)) :=
            mul_le_mul_of_nonneg_left (g1.trans g2) (by positivity)
        _ = _ := by ring
    have k3 := k2 (t := (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε) (by positivity) hθa
      (mul_nonneg nF hYb) w2
    have k4 := k2 (t := (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε') (by positivity) hθb
      (mul_nonneg nG hYa) w3
    have e1 : B₃ * W = C₂ * D₀ * (1 + hh) * (1 + CD D + K) * θ * W +
        2 * (C₃ * D₀ * (1 + hh) * (1 + CD D + K) * θ * W) +
        2 * (C₃ * D₀ * (1 + hh) * (1 + CD D + K) * θ * W) := by
      rw [hB₃]
      ring
    rw [e1, mul_assoc 2 ‖F‖ Yb, mul_assoc 2 ‖G‖ Ya]
    exact add_le_add (add_le_add k1 k3) k4
  have h4 : ∑ n ∈ N', ∑ k ∈ J n,
      q n * ‖R n k (F₀ - Ga n k) (G₀ - Gb n k) - R n k (F₁ n - Ga n k) (G₁ n - Gb n k)‖ ≤
      (∑ l, ‖b l‖ * (𝒯 l).card) * (4 * hh) * (B₃ * W) := by
    calc _ ≤ ∑ n ∈ N', ∑ k ∈ J n, ∑ l, ∑ P ∈ 𝒯 l,
          ‖b l‖ * (4 * hh) * (if P ∈ T l n then q n * Δ l P n k else 0) := by
          refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k _ => ?_
          refine (mul_le_mul_of_nonneg_left (hret n hn k) (hq0 n).le).trans (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          by_cases h : P ∈ T l n
          · rw [if_pos h, if_pos h]
            ring
          · rw [if_neg h, if_neg h, mul_zero, mul_zero, mul_zero]
      _ = ∑ l, ∑ P ∈ 𝒯 l, ‖b l‖ * (4 * hh) *
          ∑ n ∈ N'.filter (fun n => P ∈ T l n), ∑ k ∈ J n, q n * Δ l P n k := by
          have e1 : ∀ n ∈ N', ∑ k ∈ J n, ∑ l, ∑ P ∈ 𝒯 l,
              ‖b l‖ * (4 * hh) * (if P ∈ T l n then q n * Δ l P n k else 0) =
              ∑ l, ∑ P ∈ 𝒯 l, ‖b l‖ * (4 * hh) *
                (if P ∈ T l n then ∑ k ∈ J n, q n * Δ l P n k else 0) := by
            intro n _
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [← Finset.mul_sum]
            by_cases h : P ∈ T l n
            · rw [if_pos h]
              congr 1
              exact Finset.sum_congr rfl fun k _ => if_pos h
            · rw [if_neg h]
              congr 1
              exact Finset.sum_eq_zero fun k _ => if_neg h
          rw [Finset.sum_congr rfl e1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ ≤ ∑ l, ∑ P ∈ 𝒯 l, ‖b l‖ * (4 * hh) * (B₃ * W) := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun P hP => ?_
          exact mul_le_mul_of_nonneg_left (h3 l P hP) (by positivity)
      _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  -- the triangle inequality at each interval
  have h5 : ∀ n ∈ N', ∀ k ∈ J n,
      q n * ‖LocalForm.HI (q n) (Wφ n k)
          (two i j (fun y => (F₀ - Ga n k) y) fun y => (G₀ - Gb n k) y) -
        LocalForm.HI (q n) (Wφ n k)
          (two i j (fun y => (F₁ n - Ga n k) y) fun y => (G₁ n - Gb n k) y)‖ ≤
      q n * ‖LocalForm.HI (q n) (Wφ n k)
          (two i j (fun y => (F₀ - Ga n k) y) fun y => (G₀ - Gb n k) y) -
            R n k (F₀ - Ga n k) (G₀ - Gb n k)‖ +
        q n * ‖LocalForm.HI (q n) (Wφ n k)
            (two i j (fun y => (Xc (a n k) (q n) (F₁ n) - Ga n k) y)
              fun y => (Xc (a n k) (q n) (G₁ n) - Gb n k) y) -
          R n k (Xc (a n k) (q n) (F₁ n) - Ga n k) (Xc (a n k) (q n) (G₁ n) - Gb n k)‖ +
        q n * ‖R n k (F₀ - Ga n k) (G₀ - Gb n k) - R n k (F₁ n - Ga n k) (G₁ n - Gb n k)‖ := by
    intro n _ k _
    have c1 : R n k (Xc (a n k) (q n) (F₁ n) - Ga n k) (Xc (a n k) (q n) (G₁ n) - Gb n k) =
        R n k (F₁ n - Ga n k) (G₁ n - Gb n k) := by
      show ∑ l, b l * LocalForm.HI (q n) (Wl l n k)
          (two i j (fun y => (Xc (a n k) (q n) (F₁ n) - Ga n k) y)
            fun y => (Xc (a n k) (q n) (G₁ n) - Gb n k) y) =
        ∑ l, b l * LocalForm.HI (q n) (Wl l n k)
          (two i j (fun y => (F₁ n - Ga n k) y) fun y => (G₁ n - Gb n k) y)
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(kl l n k).cut_sub hij (F₁ n) (G₁ n) (Ga n k) (Gb n k)]
    rw [← (kφ n k).cut_sub hij (F₁ n) (G₁ n) (Ga n k) (Gb n k), c1, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hq0 n).le
    set x := LocalForm.HI (q n) (Wφ n k) (two i j (fun y => (F₀ - Ga n k) y) fun y => (G₀ - Gb n k) y)
    set y := LocalForm.HI (q n) (Wφ n k)
      (two i j (fun y => (F₁ n - Ga n k) y) fun y => (G₁ n - Gb n k) y)
    set u := R n k (F₀ - Ga n k) (G₀ - Gb n k)
    set v := R n k (F₁ n - Ga n k) (G₁ n - Gb n k)
    have e : x - y = (x - u) - (y - v) + (u - v) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h6 := Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k hk => h5 n hn k hk
  simp only [Finset.sum_add_distrib] at h6
  have h7 := h6.trans (add_le_add (add_le_add s0 s1) h4)
  refine h7.trans ?_
  -- arithmetic
  have hF₀1 : ‖F₀‖ ≤ ‖F‖ := cooL_norm 0 F
  have hG₀1 : ‖G₀‖ ≤ ‖G‖ := cooL_norm 0 G
  have hER0 : 0 ≤ ER := by
    have h1 : 0 ≤ Real.log (qp C₀ (Real.log H) + Detect.LZ) := by
      refine Real.log_nonneg ?_
      have h2 := one_le_qp C₀ (Real.log_natCast_nonneg H)
      have h3 : (0 : ℝ) ≤ Detect.LZ := Nat.cast_nonneg _
      linarith
    have h4 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    exact mul_nonneg (mul_nonneg hE0 (pow_nonneg (by linarith) _)) (by positivity)
  set Tt : ℝ := 1 + 2 * (CD D + K) with hTt
  have hTt1 : 1 ≤ Tt := by rw [hTt]; linarith
  have hTt0 : 0 ≤ Tt := by linarith
  have hTT : 1 ≤ Tt ^ 2 := one_le_pow₀ hTt1
  have z1 : (2 * (‖F₀‖ + Ya)) * (2 * (‖G₀‖ + Yb)) ≤ 4 * Tt ^ 2 * W := by
    have g1 : (‖F₀‖ + Ya) * (‖G₀‖ + Yb) ≤ W :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg (norm_nonneg _) hYb) (by linarith)
    have g2 : W ≤ Tt ^ 2 * W := le_mul_of_one_le_left hW0 hTT
    calc _ = 4 * ((‖F₀‖ + Ya) * (‖G₀‖ + Yb)) := by ring
      _ ≤ 4 * (Tt ^ 2 * W) := by linarith
      _ = _ := by ring
  have z2 : (2 * (X₁ + Ya)) * (2 * (Y₁ + Yb)) ≤ 4 * Tt ^ 2 * W := by
    have g1 : X₁ + Ya ≤ Tt * (‖F‖ + Ya) := by
      have g3 : Ya ≤ Tt * Ya := le_mul_of_one_le_left hYa hTt1
      have g4 : X₁ ≤ Tt * ‖F‖ := by
        rw [hX₁, hTt]
        linarith [mul_comm (CD D) ‖F‖]
      linarith [mul_add Tt ‖F‖ Ya]
    have g2 : Y₁ + Yb ≤ Tt * (‖G‖ + Yb) := by
      have g3 : Yb ≤ Tt * Yb := le_mul_of_one_le_left hYb hTt1
      have g4 : Y₁ ≤ Tt * ‖G‖ := by
        rw [hY₁, hTt]
        linarith [mul_comm (CD D) ‖G‖]
      linarith [mul_add Tt ‖G‖ Yb]
    have g5 := mul_le_mul g1 g2 (add_nonneg hY₁0 hYb) (mul_nonneg hTt0 (by linarith))
    calc _ = 4 * ((X₁ + Ya) * (Y₁ + Yb)) := by ring
      _ ≤ 4 * (Tt * (‖F‖ + Ya) * (Tt * (‖G‖ + Yb))) := by linarith
      _ = 4 * Tt ^ 2 * W := by
        rw [hW]
        ring
  have hCE : 0 ≤ C₁ * D₀ * ER := by positivity
  have t1 := mul_le_mul_of_nonneg_left z1 hCE
  have t2 := mul_le_mul_of_nonneg_left z2 hCE
  set Sb : ℝ := (∑ l, ‖b l‖ * (𝒯 l).card) * (4 * hh) with hSb
  have hSb0 : 0 ≤ Sb := mul_nonneg (Finset.sum_nonneg fun l _ => by positivity) (by positivity)
  have t4 : B₃ ≤ (C₁ + (C₂ + 4 * C₃)) * D₀ * (1 + hh) * (1 + CD D + K) * θ := by
    have h1 : 0 ≤ C₁ * D₀ * (1 + hh) * (1 + CD D + K) * θ := by positivity
    have h2 : (C₁ + (C₂ + 4 * C₃)) * D₀ * (1 + hh) * (1 + CD D + K) * θ =
        C₁ * D₀ * (1 + hh) * (1 + CD D + K) * θ + B₃ := by
      rw [hB₃]
      ring
    linarith
  have t5 : C₁ * D₀ * ER * (8 * Tt ^ 2) ≤ (C₁ + (C₂ + 4 * C₃)) * D₀ * ER * (8 * Tt ^ 2) := by
    have h1 : 0 ≤ (C₂ + 4 * C₃) * D₀ * ER * (8 * Tt ^ 2) := by positivity
    have h2 : (C₁ + (C₂ + 4 * C₃)) * D₀ * ER * (8 * Tt ^ 2) =
        C₁ * D₀ * ER * (8 * Tt ^ 2) + (C₂ + 4 * C₃) * D₀ * ER * (8 * Tt ^ 2) := by ring
    linarith
  have t6 := mul_le_mul_of_nonneg_right t5 hW0
  have t7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t4 hSb0) hW0
  show C₁ * D₀ * ER * ((2 * (‖F₀‖ + Ya)) * (2 * (‖G₀‖ + Yb))) +
      C₁ * D₀ * ER * ((2 * (X₁ + Ya)) * (2 * (Y₁ + Yb))) + Sb * (B₃ * W) ≤
    ((C₁ + (C₂ + 4 * C₃)) * D₀ * ER * (8 * Tt ^ 2) +
      Sb * ((C₁ + (C₂ + 4 * C₃)) * D₀ * (1 + hh) * (1 + CD D + K) * θ)) * W
  have e1 : C₁ * D₀ * ER * (4 * Tt ^ 2 * W) + C₁ * D₀ * ER * (4 * Tt ^ 2 * W) =
      C₁ * D₀ * ER * (8 * Tt ^ 2) * W := by ring
  rw [add_mul, ← mul_assoc Sb B₃ W]
  linarith

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Atom complexity of the predictor columns (pp. 32, 35, 38)

Proposition 5.6 bounds "atom complexities" as well as counts and supremum bounds, and Proposition 5.8 uses this
for the base columns.  The class `Mult` of `Section05/Corollary5_2.lean` records only measurability and the bound one.
Here the complexity is recorded too.

* `ACol g H` — chart atoms of complexity at most `H`, over any finite index set;
* `acol_conj`, `acol_chm` — conjugates and modulations;
* `Nice g H Z` — scalar multiples, by at most `Z`, of such atoms;
* `MultA g H` — bounded multipliers which are atoms of complexity at most `H`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open Chart (Atom Cx)
open scoped ComplexConjugate

noncomputable section

/-- Scalar columns: chart atoms of complexity at most `H`, over any finite index set. -/
def ACol (g H : ℕ) : Set (ℝ → ℂ) := {f | ∃ (ι : Type) (_ : Fintype ι) (b : Atom ι), Cx g H b ∧ f = b.eval}

theorem ACol.mono {g H H' : ℕ} (h : H ≤ H') {φ : ℝ → ℂ} (hφ : φ ∈ ACol g H) : φ ∈ ACol g H' := by
  obtain ⟨ι, hι, b, hb, he⟩ := hφ
  exact ⟨ι, hι, b, hb.mono h, he⟩

/-- Conjugates. -/
theorem acol_conj {g H : ℕ} {φ : ℝ → ℂ} (hφ : φ ∈ ACol g H) : (fun y => conj (φ y)) ∈ ACol g H := by
  obtain ⟨ι, hι, b, hb, rfl⟩ := hφ
  exact ⟨ι, hι, b.conj, hb.conj, funext fun y => Chart.eval_conj b y⟩

/-- A linear modulation does not change the complexity. -/
theorem acol_chm {ι : Type} [Fintype ι] {g H : ℕ} {A : Atom ι} (hA : Cx g H A) (κ₀ : ℝ) :
    MeanZero.chm A κ₀ ∈ ACol g H :=
  ⟨ι, inferInstance, Weyl.modAtom A κ₀, Weyl.modAtom_cx hA κ₀,
    funext fun y => (Weyl.modAtom_eval A κ₀ y).symm⟩

/-- A scalar multiple, by at most `Z`, of an atom of complexity at most `H`. -/
def Nice (g H : ℕ) (Z : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ∃ (s : ℂ) (φ : ℝ → ℂ), ‖s‖ ≤ Z ∧ φ ∈ ACol g H ∧ ψ = fun y => s * φ y

theorem Nice.mono {g H H' : ℕ} {Z Z' : ℝ} {ψ : ℝ → ℂ} (h : Nice g H Z ψ) (hH : H ≤ H') (hZ : Z ≤ Z') :
    Nice g H' Z' ψ := by
  obtain ⟨s, φ, h1, h2, h3⟩ := h
  exact ⟨s, φ, h1.trans hZ, ACol.mono hH h2, h3⟩

/-- Atoms themselves. -/
theorem nice_atom {g H : ℕ} {Z : ℝ} (hZ : 1 ≤ Z) {φ : ℝ → ℂ} (h : φ ∈ ACol g H) : Nice g H Z φ :=
  ⟨1, φ, by rw [norm_one]; exact hZ, h, funext fun _ => (one_mul _).symm⟩

end

end TrilinearHilbert.Manuscript.Bands

namespace TrilinearHilbert.Manuscript.MeanZero

open Bands (ACol)

/-- A multiplier bounded by one which is an atom of complexity at most `H`. -/
structure MultA (g H : ℕ) (ψ : ℝ → ℂ) : Prop where
  mult : Mult ψ
  atom : ψ ∈ ACol g H

theorem MultA.mono {g H H' : ℕ} {ψ : ℝ → ℂ} (h : MultA g H ψ) (hH : H ≤ H') : MultA g H' ψ :=
  ⟨h.mult, ACol.mono hH h.atom⟩

/-- The largest complexity `⌊e^K⌋` of the predictor columns. -/
noncomputable def eHt (K : ℕ) : ℕ := ⌊Real.exp (K : ℝ)⌋₊

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): the sum over pair-birth roots

"Cauchy–Schwarz bounds this sum by the product of the square roots of the corresponding two sums of
squared masses, and the path multiplicity bounds each by `D ‖1_R F_e‖²`."

* `mult_energy` — sets with at most `D` of them through each point have total mass at most `D ∫ |F|²`;
* **`birth_sum`** — `∑_J ‖1_J F‖ ‖1_J G‖ ≤ D ‖1_R F‖ ‖1_R G‖`.
-/

namespace TrilinearHilbert.Manuscript.Births

open MeasureTheory

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The root mean mass on a set. -/
def mas (μ : Measure Ω) (S : Set Ω) (F : Ω → ℂ) : ℝ := Real.sqrt (∫ x in S, ‖F x‖ ^ 2 ∂μ)

theorem mas_nonneg (S : Set Ω) (F : Ω → ℂ) : 0 ≤ mas μ S F := Real.sqrt_nonneg _

theorem mas_sq (S : Set Ω) (F : Ω → ℂ) : mas μ S F ^ 2 = ∫ x in S, ‖F x‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- **Bounded path multiplicity.** -/
theorem mult_energy (T : Finset ι) {S : ι → Set Ω} (hS : ∀ i ∈ T, MeasurableSet (S i)) {R : Set Ω}
    (hR : MeasurableSet R) (hSR : ∀ i ∈ T, S i ⊆ R) {D : ℝ}
    (hD : ∀ x ∈ R, ∑ i ∈ T, (S i).indicator (fun _ => (1 : ℝ)) x ≤ D) {F : Ω → ℂ}
    (hF : IntegrableOn (fun x => ‖F x‖ ^ 2) R μ) :
    ∑ i ∈ T, mas μ (S i) F ^ 2 ≤ D * mas μ R F ^ 2 := by
  have h1 : ∀ i ∈ T, mas μ (S i) F ^ 2 =
      ∫ x in R, (S i).indicator (fun x => ‖F x‖ ^ 2) x ∂μ := by
    intro i hi
    rw [mas_sq, setIntegral_indicator (hS i hi), Set.inter_eq_self_of_subset_right (hSR i hi)]
  have hi : ∀ i ∈ T, Integrable (fun x => (S i).indicator (fun x => ‖F x‖ ^ 2) x) (μ.restrict R) :=
    fun i hi => Integrable.indicator hF (hS i hi)
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum T hi, mas_sq, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum T hi) (Integrable.const_mul hF D) hR fun x hx => ?_
  have e : ∑ i ∈ T, (S i).indicator (fun x => ‖F x‖ ^ 2) x =
      (∑ i ∈ T, (S i).indicator (fun _ => (1 : ℝ)) x) * ‖F x‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ S i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  show ∑ i ∈ T, (S i).indicator (fun x => ‖F x‖ ^ 2) x ≤ D * ‖F x‖ ^ 2
  rw [e]
  exact mul_le_mul_of_nonneg_right (hD x hx) (sq_nonneg _)

/-- **The sum over pair-birth roots.** -/
theorem birth_sum (T : Finset ι) {S : ι → Set Ω} (hS : ∀ i ∈ T, MeasurableSet (S i)) {R : Set Ω}
    (hR : MeasurableSet R) (hSR : ∀ i ∈ T, S i ⊆ R) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ R, ∑ i ∈ T, (S i).indicator (fun _ => (1 : ℝ)) x ≤ D) {F G : Ω → ℂ}
    (hF : IntegrableOn (fun x => ‖F x‖ ^ 2) R μ) (hG : IntegrableOn (fun x => ‖G x‖ ^ 2) R μ) :
    ∑ i ∈ T, mas μ (S i) F * mas μ (S i) G ≤ D * (mas μ R F * mas μ R G) := by
  have h1 := mult_energy T hS hR hSR hD hF
  have h2 := mult_energy T hS hR hSR hD hG
  have h3 : (∑ i ∈ T, mas μ (S i) F * mas μ (S i) G) ^ 2 ≤
      (∑ i ∈ T, mas μ (S i) F ^ 2) * ∑ i ∈ T, mas μ (S i) G ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq T _ _
  have h4 : (∑ i ∈ T, mas μ (S i) F ^ 2) * ∑ i ∈ T, mas μ (S i) G ^ 2 ≤
      (D * mas μ R F ^ 2) * (D * mas μ R G ^ 2) :=
    mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hD0 (sq_nonneg _))
  refine le_of_sq_le_sq ?_ (mul_nonneg hD0 (mul_nonneg (mas_nonneg _ _) (mas_nonneg _ _)))
  calc _ ≤ _ := h3.trans h4
    _ = (D * (mas μ R F * mas μ R G)) ^ 2 := by ring

end

end TrilinearHilbert.Manuscript.Births

/-!
# Proposition 5.6 (p. 35): the number of predictors

The frequencies in the list of `low_pair` are values of fixed parameter vectors at rational coefficient
vectors of bounded height, so their number is at most `((2h+1) h)^m`, where `m` is polynomial in the
dimension.  Its logarithm is polynomial in the logarithm of the complexity.

* `rats h` — the fractions of height at most `h`; `rats_card`;
* `vals_card` — the values `ev Θ β` for `β` of height at most `h`;
* **`freq_card`** — the number of frequencies of one term.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open Finset
open Chart (Atom)

noncomputable section

/-- Fractions of height at most `h`. -/
def rats (h : ℕ) : Finset ℚ :=
  (Finset.Icc (-(h : ℤ)) h ×ˢ Finset.Icc 1 h).image fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)

theorem mem_rats {h : ℕ} {x : ℚ} (hx : Cramer.BH h x) : x ∈ rats h := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := hx
  have h5 := abs_le.1 h3
  exact mem_image.2 ⟨(p, q), mem_product.2 ⟨mem_Icc.2 h5, mem_Icc.2 ⟨h1, h2⟩⟩, h4.symm⟩

theorem rats_card (h : ℕ) : (rats h).card ≤ (2 * h + 1) * h := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, Int.card_Icc, Nat.card_Icc]
  congr 1 <;> omega

/-- The values of a parameter vector. -/
def vals {I : Type} [Fintype I] (Θ : I → ℝ) (h : ℕ) : Finset ℝ :=
  by classical exact (Fintype.piFinset fun _ : I => rats h).image (Tiny.ev Θ)

theorem mem_vals {I : Type} [Fintype I] {Θ : I → ℝ} {h : ℕ} {β : I → ℚ} (hβ : Cramer.VH h β) :
    Tiny.ev Θ β ∈ vals Θ h := by
  classical
  unfold vals
  exact mem_image.2 ⟨β, Fintype.mem_piFinset.2 fun i => mem_rats (hβ i), rfl⟩

theorem vals_card {I : Type} [Fintype I] (Θ : I → ℝ) (h : ℕ) :
    (vals Θ h).card ≤ ((2 * h + 1) * h) ^ Fintype.card I := by
  classical
  unfold vals
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ _ fun _ _ => rats_card h).trans (le_of_eq ?_)
  rw [card_univ]

/-- **The number of frequencies of one term.** -/
theorem freq_card {ι : Type} [Fintype ι] (Q : Atom ι) (h : ℕ) (𝒯 : Finset (ℝ × ℝ))
    (h𝒯 : ∀ P ∈ 𝒯, (∃ β, Cramer.VH h β ∧ P.1 = Tiny.ev (ThQ Q) β) ∧
      ∃ β, Cramer.VH h β ∧ P.2 = Tiny.ev (ThL Q) β) :
    𝒯.card ≤ ((2 * h + 1) * h) ^ (Fintype.card ι ^ 2 + Fintype.card ι + 2) := by
  have hsub : 𝒯 ⊆ vals (ThQ Q) h ×ˢ vals (ThL Q) h := by
    intro P hP
    obtain ⟨⟨β, h1, h2⟩, β', h3, h4⟩ := h𝒯 P hP
    refine mem_product.2 ⟨?_, ?_⟩
    · rw [h2]
      exact mem_vals h1
    · rw [h4]
      exact mem_vals h3
  refine (card_le_card hsub).trans ?_
  rw [card_product]
  refine (Nat.mul_le_mul (vals_card _ h) (vals_card _ h)).trans (le_of_eq ?_)
  rw [← pow_add, Fintype.card_option, Fintype.card_option, Fintype.card_prod]
  congr 1
  ring

/-- In logarithms. -/
theorem freq_log {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    ((((2 * h + 1) * h) ^ (n ^ 2 + n + 2) : ℕ) : ℝ) ≤
      Real.exp ((n ^ 2 + n + 2) * (2 + 2 * Real.log h)) := by
  have h0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0 : ℝ) < h := by linarith
  have h1 : (((2 * h + 1) * h : ℕ) : ℝ) ≤ Real.exp (2 + 2 * Real.log h) := by
    have e : Real.exp (2 + 2 * Real.log h) = Real.exp 2 * (h * h) := by
      rw [Real.exp_add, two_mul (Real.log h), Real.exp_add, Real.exp_log hpos]
    have e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [e]
    push_cast
    have h2 : (2 * (h : ℝ) + 1) * h ≤ 3 * (h * h) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right e2 (by positivity))
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6: list fits are the projections of the column spaces

`Section05/Lemma5_4.lean` and `Section05/Proposition5_6.lean` describe fits on words by lists of columns with private weight
one; `Section05/Lemma5_3.lean` uses labelled columns `(φ_i, α_i e_i)` on grid cells.  On a cell where the labels
correspond to the positions in the list, and `φ_i = α_i ψ_j`, both give the same physical part, because
the orthogonality relations determine the projection.

* `emb f` — the vector `(f, 0)`; `emb_phys`, `emb_priv`, `emb_sq`;
* `loc_col` — the project's local columns on a cell;
* **`fit_bridge`** — the comparison, from the orthogonality relations on the cell;
* `lIdx`, `cc_iff` — cells of words and cells of the grid; `cell_int` — rescaling;
* `fit_rel` — the relations hold for the coefficients `cf` of `Section05/Lemma5_4.lean`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction
open scoped ComplexConjugate

noncomputable section

/-! ### Functions with zero private part -/

/-- The physical unit vector. -/
def e0 (d : ℕ) : ColumnValue d := WithLp.toLp 2 (Fin.cases (1 : ℂ) fun _ => 0)

theorem e0_zero (d : ℕ) : e0 d 0 = 1 := rfl

theorem e0_succ (d : ℕ) (j : Fin d) : e0 d j.succ = 0 := rfl

/-- `z ↦ (z, 0)`. -/
def embL (d : ℕ) : ℂ →L[ℂ] ColumnValue d := (ContinuousLinearMap.id ℂ ℂ).smulRight (e0 d)

theorem embL_apply (d : ℕ) (z : ℂ) (k : Fin (d + 1)) : embL d z k = z * e0 d k := rfl

variable {d : ℕ} {l w : ℝ} {f : ℝ → ℂ}

theorem emb_mem (d : ℕ) (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    MemLp (fun x => embL d (f x)) 2 ((volume : Measure ℝ).restrict (Ro l w)) :=
  ContinuousLinearMap.comp_memLp' (embL d) hf

/-- **The vector `(f, 0)`.** -/
def emb (d : ℕ) (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) : LV d l w :=
  (emb_mem d hf).toLp (fun x => embL d (f x))

theorem emb_ae (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), emb d hf x = embL d (f x) :=
  (emb_mem d hf).coeFn_toLp

theorem emb_phys (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    ∀ᵐ x ∂(volume : Measure ℝ), cooL l w d 0 (emb d hf) x = (Ro l w).indicator f x := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [cooL_ae 0 (emb d hf), (ae_restrict_iff' hI).1 (emb_ae (d := d) hf)] with x a1 a2
  rw [a1]
  by_cases hx : x ∈ Ro l w
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a2 hx, embL_apply, e0_zero, mul_one]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

theorem emb_priv (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) (p : Fin d) :
    cooL l w d p.succ (emb d hf) = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [cooL_ae p.succ (emb d hf), (ae_restrict_iff' hI).1 (emb_ae (d := d) hf),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x a1 a2 a3
  rw [a1, a3]
  by_cases hx : x ∈ Ro l w
  · rw [Set.indicator_of_mem hx, a2 hx, embL_apply, e0_succ, mul_zero]
    rfl
  · rw [Set.indicator_of_notMem hx]
    rfl

theorem embL_norm_sq (d : ℕ) (z : ℂ) : ‖embL d z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, embL_apply, e0_zero, mul_one,
    Finset.sum_eq_zero, add_zero]
  intro j _
  rw [embL_apply, e0_succ, mul_zero, norm_zero, zero_pow two_ne_zero]

theorem emb_sq (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    ‖emb d hf‖ ^ 2 = ∫ x in Ro l w, ‖f x‖ ^ 2 := by
  rw [L2_norm_sq_integral]
  refine integral_congr_ae ?_
  filter_upwards [emb_ae (d := d) hf] with x hx
  rw [hx, embL_norm_sq]

/-! ### The comparison -/

section Bridge

variable {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {mask : ℕ → ℤ → Finset (Fin d)}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- The project's local columns on a cell. -/
theorem loc_col (h : ℕ) (m : ℤ) (i : Fin d) :
    localColumns ((volume : Measure ℝ).restrict (Ro l w)) (cS l w h m) (cS_meas l w h m)
      (fun _ => mask h m) (birthColumn birth φ α) hΦ 0 i =
        if i ∈ mask h m then gen hΦ h m i else 0 := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
      localColumns ((volume : Measure ℝ).restrict (Ro l w)) (cS l w h m) (cS_meas l w h m)
        (fun _ => mask h m) (birthColumn birth φ α) hΦ 0 i x =
      stageMasked (cS l w h m) (mask h m) (birthColumn birth φ α) i x :=
    (masked_memLp ((volume : Measure ℝ).restrict (Ro l w)) (cS l w h m) (cS_meas l w h m)
      (mask h m) (birthColumn birth φ α) hΦ i).coeFn_toLp
  filter_upwards [h1, gen_ae hΦ h m i,
    Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3
  rw [a1]
  unfold stageMasked
  by_cases hi : i ∈ mask h m
  · rw [if_pos hi, if_pos hi, a2]
  · rw [if_neg hi, if_neg hi, a3]

/-- **The two descriptions of the projection agree.**  `lam` lists the labels available on the cell, in the
order of the list `ls`; `c` satisfies the orthogonality relations of the list fit. -/
theorem fit_bridge {h : ℕ} {m : ℤ} {ls : List (ℝ → ℂ)} (lam : Fin ls.length → Fin d)
    (hinj : Function.Injective lam) (hmask : ∀ i, i ∈ mask h m ↔ ∃ j, lam j = i)
    (hb : ∀ i ∈ mask h m, ∀ x ∈ Ro l w, gi l w h x = m → x ∈ birth i) (hα : ∀ j, α (lam j) ≠ 0)
    (hφ : ∀ j, ∀ x ∈ Ro l w, gi l w h x = m →
      φ x (lam j) = (α (lam j) : ℂ) * ls.getD (j : ℕ) 0 x)
    (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) (c : ℕ → ℂ)
    (hfit : ∀ j : Fin ls.length, ∫ x in cS l w h m, ((f x - LocalFit.phys ls c x) *
      conj (ls.getD (j : ℕ) 0 x) - c j) ∂((volume : Measure ℝ).restrict (Ro l w)) = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ro l w → gi l w h x = m →
      cooL l w d 0 (PP hΦ mask h (emb d hf)) x = LocalFit.phys ls c x := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have hS := cS_meas l w h m
  have hαc : ∀ j, (α (lam j) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hα j)
  set F := emb d hf with hF
  set G : LV d l w := ∑ j : Fin ls.length, (c j / (α (lam j) : ℂ)) • gen hΦ h m (lam j) with hG
  -- the columns on the cell
  have hcol : ∀ j, ∀ x ∈ Ro l w, gi l w h x = m →
      (cS l w h m).indicator (birthColumn birth φ α (lam j)) x = privateColumn φ α (lam j) x := by
    intro j x hx hxm
    have h1 : x ∈ cS l w h m := hxm
    rw [Set.indicator_of_mem h1, birth_column_on birth φ α (lam j) x
      (hb _ ((hmask _).2 ⟨j, rfl⟩) x hx hxm)]
  -- the values of `G` on the cell
  have hGae : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), gi l w h x = m →
      G x 0 = LocalFit.phys ls c x ∧ ∀ j : Fin ls.length, G x (lam j).succ = c j := by
    have h1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ∀ j : Fin ls.length,
        ((c j / (α (lam j) : ℂ)) • gen hΦ h m (lam j) : LV d l w) x =
          (c j / (α (lam j) : ℂ)) • (cS l w h m).indicator (birthColumn birth φ α (lam j)) x := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [Lp.coeFn_smul (c j / (α (lam j) : ℂ)) (gen hΦ h m (lam j)),
        gen_ae hΦ h m (lam j)] with x a1 a2
      rw [a1, Pi.smul_apply, a2]
    filter_upwards [h1, Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin ls.length))
      (fun j => (c j / (α (lam j) : ℂ)) • gen hΦ h m (lam j)), ae_restrict_mem hI] with x a1 a2 a3 hxm
    have e : ∀ k : Fin (d + 1), G x k = ∑ j : Fin ls.length,
        c j / (α (lam j) : ℂ) * privateColumn φ α (lam j) x k := by
      intro k
      have e1 : G x = ∑ j : Fin ls.length,
          (c j / (α (lam j) : ℂ)) • privateColumn φ α (lam j) x := by
        refine a2.trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [a1 j, hcol j x a3 hxm]
      rw [e1]
      exact map_sum (prj d k) _ _
    constructor
    · rw [e 0]
      unfold LocalFit.phys
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      show c j / (α (lam j) : ℂ) * φ x (lam j) = c j * ls.getD (j : ℕ) 0 x
      rw [hφ j x a3 hxm, ← mul_assoc, div_mul_cancel₀ _ (hαc j)]
    · intro j₀
      rw [e, Finset.sum_eq_single j₀]
      · show c j₀ / (α (lam j₀) : ℂ) * (if lam j₀ = lam j₀ then (α (lam j₀) : ℂ) else 0) = c j₀
        rw [if_pos rfl, div_mul_cancel₀ _ (hαc j₀)]
      · intro j _ hj
        show c j / (α (lam j) : ℂ) * (if lam j₀ = lam j then (α (lam j) : ℂ) else 0) = 0
        rw [if_neg fun e => hj (hinj e).symm, mul_zero]
      · exact fun h2 => absurd (Finset.mem_univ j₀) h2
  -- orthogonality
  have horth : ∀ j₀, (inner ℂ (F - G) (gen hΦ h m (lam j₀)) : ℂ) = 0 := by
    intro j₀
    have e1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
        (inner ℂ ((F - G) x) (gen hΦ h m (lam j₀) x) : ℂ) =
          (cS l w h m).indicator (fun x => (α (lam j₀) : ℂ) * conj ((f x - LocalFit.phys ls c x) *
            conj (ls.getD (j₀ : ℕ) 0 x) - c j₀)) x := by
      filter_upwards [hGae, emb_ae (d := d) hf, Lp.coeFn_sub F G, gen_ae hΦ h m (lam j₀),
        ae_restrict_mem hI] with x a1 a2 a3 a4 a5
      rw [a3, Pi.sub_apply, a4]
      by_cases hxm : gi l w h x = m
      · have h1 : x ∈ cS l w h m := hxm
        obtain ⟨g1, g2⟩ := a1 hxm
        rw [hcol j₀ x a5 hxm, Set.indicator_of_mem h1, PiLp.inner_apply, Fin.sum_univ_succ,
          Finset.sum_eq_single (lam j₀)]
        · show inner ℂ (F x 0 - G x 0) (φ x (lam j₀)) + inner ℂ (F x (lam j₀).succ - G x (lam j₀).succ)
            (if lam j₀ = lam j₀ then (α (lam j₀) : ℂ) else 0) = _
          rw [if_pos rfl, g1, g2 j₀, a2, embL_apply, embL_apply, e0_zero, e0_succ, hφ j₀ x a5 hxm]
          simp only [RCLike.inner_apply, map_sub, map_mul, Complex.conj_conj, map_one, map_zero]
          ring
        · intro k _ hk
          show inner ℂ (F x k.succ - G x k.succ) (if k = lam j₀ then (α (lam j₀) : ℂ) else 0) = 0
          rw [if_neg hk, inner_zero_right]
        · exact fun h2 => absurd (Finset.mem_univ _) h2
      · have h1 : x ∉ cS l w h m := hxm
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, inner_zero_right]
    rw [MeasureTheory.L2.inner_def, integral_congr_ae e1, integral_indicator hS, integral_const_mul,
      integral_conj, hfit j₀, map_zero, mul_zero]
  -- the local projection
  have hloc : RR hS (PP hΦ mask h F) = G := by
    have hAm : ∀ x ∈ Ro l w, x ∈ cS l w h m ↔ gi l w h x = m := fun _ _ => Iff.rfl
    rw [← local_proj hΦ hS hAm (fun _ => mask h m) 0 rfl F]
    unfold columnProjection
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam j, ?_⟩)
      rw [loc_col, if_pos ((hmask _).2 ⟨j, rfl⟩)]
    · refine Submodule.span_induction (p := fun y _ => (inner ℂ (F - G) y : ℂ) = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        rw [loc_col]
        by_cases hi : i ∈ mask h m
        · obtain ⟨j, rfl⟩ := (hmask i).1 hi
          rw [if_pos hi]
          exact horth j
        · rw [if_neg hi, inner_zero_right]
      · exact inner_zero_right _
      · intro y z _ _ h1 h2
        rw [inner_add_right, h1, h2, add_zero]
      · intro s y _ h1
        rw [inner_smul_right, h1, mul_zero]
  filter_upwards [cooL_ae 0 (PP hΦ mask h F), (ae_restrict_iff' hI).1 (RR_ae hS (PP hΦ mask h F)),
    (ae_restrict_iff' hI).1 hGae] with x a1 a2 a3 hx hxm
  have h1 : x ∈ cS l w h m := hxm
  have h2 := a2 hx
  rw [hloc, Set.indicator_of_mem h1] at h2
  rw [a1, Set.indicator_of_mem hx, ← h2]
  exact (a3 hx hxm).1

end Bridge

/-! ### Cells of words -/

open LocalFit

/-- The grid index of the cell of a word, most recent choice first. -/
def lIdx : List Bool → ℤ
  | [] => 0
  | b :: u => 2 * lIdx u + if b = true then 1 else 0

variable {a r : ℝ}

theorem cr_gs (r : ℝ) (u : List Bool) : cr r u = gs r u.length := by
  unfold cr gs
  rw [one_div, inv_pow]
  rfl

theorem ca_idx (a r : ℝ) : ∀ u : List Bool, ca a r u = a + (lIdx u : ℝ) * gs r u.length
  | [] => by
    show a = a + ((0 : ℤ) : ℝ) * gs r 0
    rw [Int.cast_zero, zero_mul, add_zero]
  | false :: u => by
    show ca a r u = a + ((2 * lIdx u + if false = true then 1 else 0 : ℤ) : ℝ) * gs r (u.length + 1)
    rw [ca_idx a r u, gs_succ r u.length, if_neg Bool.false_ne_true]
    push_cast
    ring
  | true :: u => by
    show ca a r u + cr r u / 2 =
      a + ((2 * lIdx u + if true = true then 1 else 0 : ℤ) : ℝ) * gs r (u.length + 1)
    rw [ca_idx a r u, cr_gs, gs_succ r u.length, if_pos rfl]
    push_cast
    ring

/-- **The cells of words are the cells of the grid.** -/
theorem cc_iff (hr : 0 < r) (u : List Bool) (x : ℝ) : x ∈ CC a r u ↔ gi a r u.length x = lIdx u := by
  rw [gi_iff hr]
  unfold CC
  rw [ca_idx, cr_gs]

theorem cc_root (a r : ℝ) : CC a r [] = Ro a r := by
  have e : cr r [] = r := by
    unfold cr
    rw [List.length_nil, pow_zero, mul_one]
  show Set.Ico a (a + cr r []) = Set.Ico a (a + r)
  rw [e]

theorem cc_suffix (hr : 0 < r) {v : List Bool} : ∀ {u : List Bool}, v <:+ u → CC a r u ⊆ CC a r v
  | [], h => by rw [List.suffix_nil.1 h]
  | b :: u, h => by
    rcases List.suffix_cons_iff.1 h with rfl | h1
    · exact fun _ hx => hx
    · exact (cc_child hr b u).trans (cc_suffix hr h1)

theorem cc_sub_root (hr : 0 < r) (u : List Bool) : CC a r u ⊆ Ro a r := by
  rw [← cc_root]
  exact cc_suffix hr List.nil_suffix

/-- The word of a grid cell. -/
def wd : ℕ → ℤ → List Bool
  | 0, _ => []
  | h + 1, m => decide (m % 2 = 1) :: wd h (m / 2)

theorem wd_length : ∀ (h : ℕ) (m : ℤ), (wd h m).length = h
  | 0, _ => rfl
  | h + 1, m => by
    show (wd h (m / 2)).length + 1 = h + 1
    rw [wd_length h (m / 2)]

theorem lIdx_wd : ∀ (h : ℕ) {m : ℤ}, 0 ≤ m → m < 2 ^ h → lIdx (wd h m) = m
  | 0, m, h0, h1 => by
    show (0 : ℤ) = m
    rw [pow_zero] at h1
    omega
  | h + 1, m, h0, h1 => by
    rw [pow_succ] at h1
    show 2 * lIdx (wd h (m / 2)) + (if decide (m % 2 = 1) = true then 1 else 0) = m
    rw [lIdx_wd h (by omega) (by omega)]
    by_cases h2 : m % 2 = 1
    · rw [if_pos (decide_eq_true h2)]
      omega
    · rw [if_neg fun h3 => h2 (of_decide_eq_true h3)]
      omega

theorem wd_lIdx : ∀ u : List Bool, wd u.length (lIdx u) = u
  | [] => rfl
  | false :: u => by
    show decide ((2 * lIdx u + if false = true then 1 else 0) % 2 = 1) ::
      wd u.length ((2 * lIdx u + if false = true then 1 else 0) / 2) = false :: u
    rw [if_neg Bool.false_ne_true]
    have e1 : (2 * lIdx u + 0) / 2 = lIdx u := by omega
    have e2 : ¬ (2 * lIdx u + 0) % 2 = 1 := by omega
    rw [e1, wd_lIdx u, decide_eq_false e2]
  | true :: u => by
    show decide ((2 * lIdx u + if true = true then 1 else 0) % 2 = 1) ::
      wd u.length ((2 * lIdx u + if true = true then 1 else 0) / 2) = true :: u
    rw [if_pos rfl]
    have e1 : (2 * lIdx u + 1) / 2 = lIdx u := by omega
    have e2 : (2 * lIdx u + 1) % 2 = 1 := by omega
    rw [e1, wd_lIdx u, decide_eq_true e2]

/-- A point of the root lies in the cell of the word of its grid cell. -/
theorem mem_wd (hr : 0 < r) (h : ℕ) {x : ℝ} (hx : x ∈ Ro a r) : x ∈ CC a r (wd h (gi a r h x)) := by
  have h1 := Finset.mem_Ico.1 (root_index hr h hx)
  rw [cc_iff hr, wd_length, lIdx_wd h h1.1 h1.2]

/-! ### Rescaling the relations -/

/-- An integral over a cell vanishes if it vanishes after normalization. -/
theorem cell_int (hr : 0 < r) (u : List Bool) {g : ℝ → ℂ}
    (h0 : ∫ y, g (ca a r u + cr r u * y) ∂Decomposition.ν0 = 0) :
    ∫ x in cS a r u.length (lIdx u), g x ∂((volume : Measure ℝ).restrict (Ro a r)) = 0 := by
  have hp := cr_pos hr u
  have hset : cS a r u.length (lIdx u) ∩ Ro a r = Set.Ico (ca a r u) (ca a r u + cr r u) := by
    ext x
    constructor
    · rintro ⟨h1, _⟩
      exact (cc_iff hr u x).2 h1
    · intro h1
      exact ⟨(cc_iff hr u x).1 h1, cc_sub_root hr u h1⟩
  rw [Measure.restrict_restrict (cS_meas a r u.length (lIdx u)), hset]
  have h1 : ∫ y in (0 : ℝ)..1, g (cr r u * y + ca a r u) = 0 := by
    rw [← nu_int]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h0
    show g (cr r u * y + ca a r u) = g (ca a r u + cr r u * y)
    rw [add_comm]
  rw [intervalIntegral.integral_comp_mul_add g hp.ne' (ca a r u), mul_zero, zero_add, mul_one,
    add_comm (cr r u)] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hp.ne')
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo] at h2
  exact h2

/-- **The relations of the list fit on a cell.** -/
theorem fit_rel (hr : 0 < r) {B : ℝ} (u : List Bool) {ls : List (ℝ → ℂ)}
    (hls : ∀ ψ ∈ ls, ψ ∈ ColB B) (h : MemLp (nw a r u f) 2 Decomposition.ν0)
    (j : Fin ls.length) :
    ∫ x in cS a r u.length (lIdx u), ((f x - LocalFit.phys ls (cf a r f u ls) x) *
      conj (ls.getD (j : ℕ) 0 x) - cf a r f u ls j) ∂((volume : Measure ℝ).restrict (Ro a r)) = 0 := by
  refine cell_int hr u (g := fun x => (f x - LocalFit.phys ls (cf a r f u ls) x) *
    conj (ls.getD (j : ℕ) 0 x) - cf a r f u ls j) ?_
  have hj := hls _ (getD_mem j.isLt)
  have hR := resid_mem h hls (cf a r f u ls)
  -- the moment
  have h2 := Ridge.fit_isFit (cls (nw a r u f)) (vec (ca a r u) (cr r u) ls) (j : ℕ)
    (by rw [vec_length]; exact j.isLt)
  rw [vec_getD _ _ _ j.isLt] at h2
  have h3 : cls (nw a r u f) - Ridge.syn (vec (ca a r u) (cr r u) ls) (cf a r f u ls) =
      cls (VonNeumann.nrm (ca a r u) (cr r u) (resid f ls (cf a r f u ls))) := res_vec h hls _
  have h4 : ∫ y, nw a r u (resid f ls (cf a r f u ls)) y * conj (nw a r u (ls.getD (j : ℕ) 0) y)
      ∂Decomposition.ν0 = cf a r f u ls j := by
    rw [← cls_inner (col_mem hj _ _) hR, ← h3]
    exact h2
  -- integrability
  have hRi : Integrable (nw a r u (resid f ls (cf a r f u ls))) Decomposition.ν0 := hR.integrable one_le_two
  have hi : Integrable (fun y => nw a r u (resid f ls (cf a r f u ls)) y *
      conj (nw a r u (ls.getD (j : ℕ) 0) y)) Decomposition.ν0 := by
    refine Integrable.mono' (hRi.norm.mul_const B) (hR.aestronglyMeasurable.mul
      (Complex.continuous_conj.measurable.comp (nrm_meas hj.1 _ _)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hj.2 _) (norm_nonneg _)
  show ∫ y, (nw a r u (resid f ls (cf a r f u ls)) y * conj (nw a r u (ls.getD (j : ℕ) 0) y) -
    cf a r f u ls j) ∂Decomposition.ν0 = 0
  rw [integral_sub hi (integrable_const _), h4, integral_const, probReal_univ, one_smul, sub_self]

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6: from inherited lists on words to families of labelled columns

A column is born at the first cell of a path whose list is long enough to contain it.  Its label consists of
its kind (predictor or extra column), its birth cell and its position in the list.  In a tree of depth `Z`
with lists of bounded length there are finitely many labels, and at most `2Q` of them are born at a point.

* `isB`, `bw`, `bw_spec`, `bw_unique` — the birth cell of a position;
* `lamT` — the labels available on a cell, in the order of the list `L true u ++ L false u`;
* **`tree_fam`** — the family of columns: it satisfies `Fam`; the columns `ψ̄/s` in the list of the root
  become predictor columns `(ψ̄, s e_p)` present on all cells; and on every cell of depth at most `Z` the
  projection `PP` has the same physical part as the list fit.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit
open scoped ComplexConjugate

noncomputable section

/-! ### Birth cells -/

/-- The position `j` is born at the cell `u`. -/
def isB (l : List Bool → List (ℝ → ℂ)) (u : List Bool) (j : ℕ) : Prop :=
  j < (l u).length ∧ ∀ b v, u = b :: v → (l v).length ≤ j

/-- The birth cell of the position `j` on the path to `u`. -/
def bw (l : List Bool → List (ℝ → ℂ)) (j : ℕ) : List Bool → List Bool
  | [] => []
  | b :: u => if j < (l u).length then bw l j u else b :: u

section Births

variable {l : List Bool → List (ℝ → ℂ)} (hin : ∀ b u, l u <+: l (b :: u))
include hin

theorem len_mono {v : List Bool} : ∀ {u : List Bool}, v <:+ u → (l v).length ≤ (l u).length
  | [], h => by rw [List.suffix_nil.1 h]
  | b :: u, h => by
    rcases List.suffix_cons_iff.1 h with rfl | h1
    · exact le_rfl
    · exact (len_mono h1).trans (hin b u).length_le

theorem bw_spec (j : ℕ) : ∀ u : List Bool, j < (l u).length →
    bw l j u <:+ u ∧ isB l (bw l j u) j ∧ (l (bw l j u)).getD j 0 = (l u).getD j 0
  | [], h => ⟨List.suffix_refl _, ⟨h, fun _ _ e => nomatch e⟩, rfl⟩
  | b :: u, h => by
    by_cases h1 : j < (l u).length
    · have e : bw l j (b :: u) = bw l j u := if_pos h1
      obtain ⟨k1, k2, k3⟩ := bw_spec j u h1
      rw [e]
      refine ⟨k1.trans (List.suffix_cons b u), k2, k3.trans ?_⟩
      obtain ⟨t, ht⟩ := hin b u
      rw [← ht, List.getD_append _ _ _ _ h1]
    · have e : bw l j (b :: u) = b :: u := if_neg h1
      rw [e]
      refine ⟨List.suffix_refl _, ⟨h, fun b' v e' => ?_⟩, rfl⟩
      rw [← (List.cons.inj e').2]
      exact not_lt.1 h1

theorem bw_unique {j : ℕ} {v : List Bool} (hv : isB l v j) :
    ∀ {u : List Bool}, v <:+ u → v = bw l j u
  | [], h => List.suffix_nil.1 h
  | b :: u, h => by
    rcases List.suffix_cons_iff.1 h with h0 | h1
    · have h2 : ¬ j < (l u).length := not_lt.2 (hv.2 b u h0)
      have e : bw l j (b :: u) = b :: u := if_neg h2
      rw [e]
      exact h0
    · have h2 : j < (l u).length := hv.1.trans_le (len_mono hin h1)
      have e : bw l j (b :: u) = bw l j u := if_pos h2
      rw [e]
      exact bw_unique hv h1

end Births

/-! ### Two lists -/

/-- The label at the position `j` of the list `L true u ++ L false u`. -/
def lamT (L : Bool → List Bool → List (ℝ → ℂ)) (u : List Bool) (j : ℕ) : Bool × List Bool × ℕ :=
  if j < (L true u).length then (true, bw (L true) j u, j)
  else (false, bw (L false) (j - (L true u).length) u, j - (L true u).length)

section Two

variable {L : Bool → List Bool → List (ℝ → ℂ)} (hin : ∀ t b u, L t u <+: L t (b :: u))
include hin

theorem lamT_spec (u : List Bool) {j : ℕ} (hj : j < (L true u ++ L false u).length) :
    (lamT L u j).2.1 <:+ u ∧ isB (L (lamT L u j).1) (lamT L u j).2.1 (lamT L u j).2.2 ∧
      (L (lamT L u j).1 (lamT L u j).2.1).getD (lamT L u j).2.2 0 =
        (L true u ++ L false u).getD j 0 := by
  by_cases h : j < (L true u).length
  · have e : lamT L u j = (true, bw (L true) j u, j) := if_pos h
    obtain ⟨k1, k2, k3⟩ := bw_spec (hin true) j u h
    rw [e]
    refine ⟨k1, k2, k3.trans ?_⟩
    rw [List.getD_append _ _ _ _ h]
  · have e : lamT L u j = (false, bw (L false) (j - (L true u).length) u, j - (L true u).length) :=
      if_neg h
    rw [List.length_append] at hj
    obtain ⟨k1, k2, k3⟩ := bw_spec (hin false) (j - (L true u).length) u (by omega)
    rw [e]
    refine ⟨k1, k2, k3.trans ?_⟩
    rw [List.getD_append_right _ _ _ _ (not_lt.1 h)]

omit hin in
theorem lamT_inj (u : List Bool) {j j' : ℕ} (h : lamT L u j = lamT L u j') : j = j' := by
  unfold lamT at h
  by_cases h1 : j < (L true u).length
  · by_cases h2 : j' < (L true u).length
    · rw [if_pos h1, if_pos h2] at h
      exact congrArg (fun q : Bool × List Bool × ℕ => q.2.2) h
    · rw [if_pos h1, if_neg h2] at h
      exact absurd (congrArg (fun q : Bool × List Bool × ℕ => q.1) h) (by simp)
  · by_cases h2 : j' < (L true u).length
    · rw [if_neg h1, if_pos h2] at h
      exact absurd (congrArg (fun q : Bool × List Bool × ℕ => q.1) h) (by simp)
    · rw [if_neg h1, if_neg h2] at h
      have h3 : j - (L true u).length = j' - (L true u).length :=
        congrArg (fun q : Bool × List Bool × ℕ => q.2.2) h
      omega

theorem lamT_surj (u : List Bool) {t : Bool} {v : List Bool} {j : ℕ} (hv : v <:+ u)
    (hB : isB (L t) v j) : ∃ i, i < (L true u ++ L false u).length ∧ lamT L u i = (t, v, j) := by
  have h1 : j < (L t u).length := hB.1.trans_le (len_mono (hin t) hv)
  have h2 := bw_unique (hin t) hB hv
  cases t with
  | true =>
    refine ⟨j, by rw [List.length_append]; omega, ?_⟩
    have e : lamT L u j = (true, bw (L true) j u, j) := if_pos h1
    rw [e, ← h2]
  | false =>
    refine ⟨(L true u).length + j, by rw [List.length_append]; omega, ?_⟩
    have e : lamT L u ((L true u).length + j) = (false,
        bw (L false) ((L true u).length + j - (L true u).length) u,
          (L true u).length + j - (L true u).length) := if_neg (by omega)
    rw [e, Nat.add_sub_cancel_left, ← h2]

end Two

/-! ### The labels -/

open Classical in
/-- All labels in a tree of depth `Z` with lists of length at most `Q`. -/
def labs (L : Bool → List Bool → List (ℝ → ℂ)) (Z Q : ℕ) : Finset (Bool × List Bool × ℕ) :=
  ((Finset.univ : Finset Bool) ×ˢ (((Finset.range (Z + 1)).biUnion TreeFit.lev) ×ˢ Finset.range Q)).filter
    fun q => isB (L q.1) q.2.1 q.2.2

theorem mem_labs {L : Bool → List Bool → List (ℝ → ℂ)} {Z Q : ℕ} {q : Bool × List Bool × ℕ} :
    q ∈ labs L Z Q ↔ q.2.1.length ≤ Z ∧ q.2.2 < Q ∧ isB (L q.1) q.2.1 q.2.2 := by
  classical
  unfold labs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ⟨n, hn, h1⟩, h2⟩, h3⟩
    have h4 := Finset.mem_range.1 hn
    rw [TreeFit.mem_lev.1 h1]
    exact ⟨Nat.lt_succ_iff.1 h4, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨Finset.mem_univ _, ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le h1), TreeFit.mem_lev.2 rfl⟩, h2⟩, h3⟩

variable {a r : ℝ}

/-- Two cells with a common point are nested. -/
theorem cc_nested (hr : 0 < r) {u v : List Bool} {x : ℝ} (hu : x ∈ CC a r u) (hv : x ∈ CC a r v)
    (h : u.length ≤ v.length) : u <:+ v := by
  have h1 := cc_suffix (a := a) hr (List.drop_suffix (v.length - u.length) v) hv
  have h2 : u.length = (v.drop (v.length - u.length)).length := by
    rw [List.length_drop]
    omega
  have h3 : u = v.drop (v.length - u.length) := by
    refine cc_disj (a := a) hr [] (x := x) h2 ?_ ?_
    · rw [List.append_nil]
      exact hu
    · rw [List.append_nil]
      exact h1
  rw [h3]
  exact List.drop_suffix _ _

/-- One label of each kind and position is born at a point. -/
theorem birth_inj (hr : 0 < r) {l : List Bool → List (ℝ → ℂ)} (hin : ∀ b u, l u <+: l (b :: u))
    {u v : List Bool} {j : ℕ} {x : ℝ} (hu : x ∈ CC a r u) (hv : x ∈ CC a r v) (h1 : isB l u j)
    (h2 : isB l v j) : u = v := by
  rcases le_total u.length v.length with h | h
  · exact (bw_unique hin h1 (cc_nested hr hu hv h)).trans
      (bw_unique hin h2 (List.suffix_refl v)).symm
  · exact (bw_unique hin h1 (List.suffix_refl u)).trans
      (bw_unique hin h2 (cc_nested hr hv hu h)).symm

/-! ### Private columns -/

/-- The private part of a column. -/
def pvt {d : ℕ} (α : Fin d → ℝ) (i : Fin d) : ColumnValue d :=
  WithLp.toLp 2 (Fin.cases (0 : ℂ) fun j => if j = i then (α i : ℂ) else 0)

theorem col_split {d : ℕ} (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (i : Fin d) (x : ℝ) :
    privateColumn φ α i x = φ x i • e0 d + pvt α i := by
  refine PiLp.ext fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · show φ x i = φ x i * 1 + 0
    rw [mul_one, add_zero]
  · show (if j = i then (α i : ℂ) else 0) = φ x i * 0 + (if j = i then (α i : ℂ) else 0)
    rw [mul_zero, zero_add]

theorem col_norm_sq {d : ℕ} (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (i : Fin d) (x : ℝ) :
    ‖privateColumn φ α i x‖ ^ 2 = ‖φ x i‖ ^ 2 + α i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Finset.sum_eq_single i]
  · show ‖φ x i‖ ^ 2 + ‖(if i = i then (α i : ℂ) else 0)‖ ^ 2 = _
    rw [if_pos rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j _ hj
    show ‖(if j = i then (α i : ℂ) else 0)‖ ^ 2 = 0
    rw [if_neg hj, norm_zero, zero_pow two_ne_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-! ### The family -/

/-- **The family of columns of a tree of inherited lists.**  `L true` are the predictor columns, divided
by the private weight `s`, and `L false` the extra columns. -/
theorem tree_fam (hr : 0 < r) {D s B : ℝ} (hD : 2 ≤ D) (hs0 : 0 < s) (hs : 1 / D ≤ s) (hs1 : s ≤ 1)
    (hsB : s * B ≤ 1) (hB1 : 1 ≤ B) {L : Bool → List Bool → List (ℝ → ℂ)}
    (hin : ∀ t b u, L t u <+: L t (b :: u)) (hL1 : ∀ u, ∀ ψ ∈ L true u, ψ ∈ ColB B)
    (hL2 : ∀ u, ∀ ψ ∈ L false u, ψ ∈ Col) {Q : ℕ} (hQ : ∀ t u, (L t u).length ≤ Q)
    (hQD : 2 * (Q : ℝ) ≤ D) (Z : ℕ) :
    ∃ (d : ℕ) (mask : ℕ → ℤ → Finset (Fin d)) (birth : Fin d → Set ℝ) (φ : ℝ → Fin d → ℂ)
      (α : Fin d → ℝ) (hF : Fam a r D mask birth φ α),
      (∀ ψ : ℝ → ℂ, (fun y => conj (ψ y) / (s : ℂ)) ∈ L true [] →
        ∃ p, PCol a r (birthColumn birth φ α) p ψ (s ^ 2) ∧ ∀ h m, p ∈ mask h m) ∧
      ∀ {f : ℝ → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))), Measurable f →
        MemLp (nw a r [] f) 2 Decomposition.ν0 → ∀ u : List Bool, u.length ≤ Z →
        ∀ᵐ x ∂(volume : Measure ℝ), x ∈ CC a r u →
          cooL a r d 0 (PP (hF.mem hD) mask u.length (emb d hf)) x =
            LocalFit.phys (L true u ++ L false u) (cf a r f u (L true u ++ L false u)) x := by
  classical
  set Λ := labs L Z Q with hΛ
  set d := Λ.card with hd
  set e : Fin d ≃ Λ := Λ.equivFin.symm with he
  set lb : Fin d → Bool × List Bool × ℕ := fun i => (e i).1 with hlb
  have hlbm : ∀ i, (lb i).2.1.length ≤ Z ∧ (lb i).2.2 < Q ∧ isB (L (lb i).1) (lb i).2.1 (lb i).2.2 :=
    fun i => mem_labs.1 (e i).2
  have hsymm : ∀ (q : Bool × List Bool × ℕ) (hq : q ∈ Λ), lb (e.symm ⟨q, hq⟩) = q := fun q hq =>
    congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  have hlbinj : ∀ i i', lb i = lb i' → i = i' := fun i i' h => e.injective (Subtype.ext h)
  -- the columns
  set col : Fin d → ℝ → ℂ := fun i => (L (lb i).1 (lb i).2.1).getD (lb i).2.2 0 with hcol
  set α : Fin d → ℝ := fun i => if (lb i).1 = true then s else 1 with hα
  set φ : ℝ → Fin d → ℂ := fun x i => (α i : ℂ) * col i x with hφ
  set birth : Fin d → Set ℝ := fun i => CC a r (lb i).2.1 with hbirth
  set mask : ℕ → ℤ → Finset (Fin d) := fun h m =>
    Finset.univ.filter fun i => (lb i).2.1 <:+ wd h m with hmask
  have hαpos : ∀ i, 0 < α i ∧ 1 / D ≤ α i ∧ α i ≤ 1 := by
    intro i
    show 0 < (if (lb i).1 = true then s else 1) ∧ 1 / D ≤ (if (lb i).1 = true then s else 1) ∧
      (if (lb i).1 = true then s else 1) ≤ 1
    by_cases h : (lb i).1 = true
    · rw [if_pos h]
      exact ⟨hs0, hs, hs1⟩
    · rw [if_neg h]
      exact ⟨one_pos, hs.trans hs1, le_rfl⟩
  have hcolm : ∀ i, Measurable (col i) ∧ ∀ x, ‖φ x i‖ ≤ 1 := by
    intro i
    have h1 : col i ∈ L (lb i).1 (lb i).2.1 := getD_mem (hlbm i).2.2.1
    have hval : ∀ x, ‖φ x i‖ = α i * ‖col i x‖ := fun x => by
      show ‖(α i : ℂ) * col i x‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hαpos i).1.le]
    by_cases h : (lb i).1 = true
    · have h2 : col i ∈ ColB B := hL1 (lb i).2.1 _ (by rw [← h]; exact h1)
      refine ⟨h2.1, fun x => ?_⟩
      have e1 : α i = s := if_pos h
      rw [hval, e1]
      exact (mul_le_mul_of_nonneg_left (h2.2 x) hs0.le).trans hsB
    · have h0 : (lb i).1 = false := Bool.eq_false_iff.2 h
      have h2 : col i ∈ Col := hL2 (lb i).2.1 _ (by rw [← h0]; exact h1)
      refine ⟨h2.1, fun x => ?_⟩
      have e1 : α i = 1 := if_neg h
      rw [hval, e1, one_mul]
      exact h2.2 x
  -- the hypotheses of the compression lemma
  have hF : Fam a r D mask birth φ α := by
    refine ⟨fun i => measurableSet_Ico, fun i => ?_, fun i => (hαpos i).2.1, ?_, ?_, ?_, fun i => ?_⟩
    · have h1 : birthColumn birth φ α i =
          (birth i).indicator fun x => φ x i • e0 d + pvt α i := by
        unfold birthColumn
        congr 1
        funext x
        exact col_split φ α i x
      have h2 : Measurable fun x => φ x i := measurable_const.mul (hcolm i).1
      have hm : MeasurableSet (birth i) := measurableSet_Ico
      rw [h1]
      exact ((h2.aestronglyMeasurable.smul_const (e0 d)).add aestronglyMeasurable_const).indicator hm
    · intro h m i hi x hx hxm
      have h1 : (lb i).2.1 <:+ wd h m := (Finset.mem_filter.1 hi).2
      have h2 := mem_wd hr h hx
      rw [hxm] at h2
      exact cc_suffix hr h1 h2
    · intro h m i hi
      have h1 : (lb i).2.1 <:+ wd h (m / 2) := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h1.trans
        (List.suffix_cons (decide (m % 2 = 1)) _ : wd h (m / 2) <:+ wd (h + 1) m)⟩
    · refine ae_of_all _ fun x => ?_
      have hcard : ∀ S : Finset (Fin d), (∀ i ∈ S, x ∈ birth i) → S.card ≤ 2 * Q := by
        intro S hS
        have h1 : S.card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range Q).card := by
          refine Finset.card_le_card_of_injOn (fun i => ((lb i).1, (lb i).2.2)) (fun i _ => ?_) ?_
          · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
              Finset.mem_range.2 (hlbm i).2.1⟩)
          · intro i hi i' hi' hii
            have k1 : (lb i).1 = (lb i').1 := (Prod.ext_iff.1 hii).1
            have k2 : (lb i).2.2 = (lb i').2.2 := (Prod.ext_iff.1 hii).2
            have b1 := (hlbm i).2.2
            have b2 := (hlbm i').2.2
            rw [← k1, ← k2] at b2
            have k3 := birth_inj (a := a) hr (hin (lb i).1) (hS i hi) (hS i' hi') b1 b2
            exact hlbinj i i' (Prod.ext k1 (Prod.ext k3 k2))
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range] at h1
        exact h1
      refine le_trans (Nat.cast_le.2 (hcard _ fun i hi => (Finset.mem_filter.1 hi).2)) ?_
      push_cast
      exact hQD
    · refine ae_of_all _ fun x _ => ?_
      have h1 := col_norm_sq φ α i x
      have h2 : ‖φ x i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((hcolm i).2 x)
      have h3 : α i ^ 2 ≤ 1 := pow_le_one₀ (hαpos i).1.le (hαpos i).2.2
      refine le_trans (le_of_sq_le_sq ?_ zero_le_two) hD
      rw [h1]
      linarith
  refine ⟨d, mask, birth, φ, α, hF, ?_, ?_⟩
  · -- predictors
    intro ψ hψ
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hψ
    have hq : ((true, [], j) : Bool × List Bool × ℕ) ∈ Λ :=
      mem_labs.2 ⟨Nat.zero_le _, hj.trans_le (hQ true []), hj, fun _ _ e => nomatch e⟩
    have hp := hsymm _ hq
    set p := e.symm ⟨(true, [], j), hq⟩ with hpdef
    have hp1 : (lb p).1 = true := by rw [hp]
    have hp2 : (lb p).2.1 = [] := by rw [hp]
    have e1 : α p = s := if_pos hp1
    have e2 : col p = fun y => conj (ψ y) / (s : ℂ) := by
      show (L (lb p).1 (lb p).2.1).getD (lb p).2.2 0 = _
      rw [hp, ← hje]
      exact List.getD_eq_getElem _ _ hj
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    refine ⟨p, pcol_birth ?_ (fun x _ => ?_) ?_, fun h m => ?_⟩
    · show Ro a r ⊆ CC a r (lb p).2.1
      rw [hp2, cc_root]
    · show (α p : ℂ) * col p x = conj (ψ x)
      rw [e1, e2]
      exact mul_div_cancel₀ _ hsc
    · rw [e1, Real.sqrt_sq hs0.le]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩
      rw [hp2]
      exact List.nil_suffix
  · -- the fits
    intro f hf mf h0 u hu
    set ls := L true u ++ L false u with hls
    have hlam : ∀ j : Fin ls.length, lamT L u j ∈ Λ := by
      intro j
      obtain ⟨k1, k2, _⟩ := lamT_spec hin u j.isLt
      exact mem_labs.2 ⟨k1.length_le.trans hu, k2.1.trans_le (hQ _ _), k2⟩
    have hu' : wd u.length (lIdx u) = u := wd_lIdx u
    have hlam' : ∀ j : Fin ls.length, lb (e.symm ⟨lamT L u j, hlam j⟩) = lamT L u j := fun j =>
      hsymm _ (hlam j)
    have hmem : MemLp (nw a r u f) 2 Decomposition.ν0 := by
      have h1 := mem_desc mf h0 u
      rwa [List.append_nil] at h1
    have hlsB : ∀ ψ ∈ ls, ψ ∈ ColB B := by
      intro ψ hψ
      rcases List.mem_append.1 hψ with h1 | h1
      · exact hL1 u ψ h1
      · exact colB_mono hB1 (hL2 u ψ h1)
    have key := fit_bridge (hF.mem hD) (mask := mask) (h := u.length) (m := lIdx u) (ls := ls)
      (fun j => e.symm ⟨lamT L u j, hlam j⟩)
      (fun j j' h => by
        have h1 : lamT L u j = lamT L u j' := by
          rw [← hlam' j, ← hlam' j']
          exact congrArg lb h
        exact Fin.ext (lamT_inj u h1))
      (fun i => by
        constructor
        · intro hi
          have h1 : (lb i).2.1 <:+ wd u.length (lIdx u) := (Finset.mem_filter.1 hi).2
          rw [hu'] at h1
          obtain ⟨j, hj, hji⟩ := lamT_surj hin u h1 (hlbm i).2.2
          refine ⟨⟨j, hj⟩, hlbinj _ _ ?_⟩
          exact (hlam' ⟨j, hj⟩).trans hji
        · rintro ⟨j, rfl⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [hlam' j, hu']
          exact (lamT_spec hin u j.isLt).1)
      (fun i hi => hF.born u.length (lIdx u) i hi) (fun j => (hαpos _).1.ne')
      (fun j x _ _ => by
        show (α _ : ℂ) * (L (lb (e.symm ⟨lamT L u j, hlam j⟩)).1
          (lb (e.symm ⟨lamT L u j, hlam j⟩)).2.1).getD (lb (e.symm ⟨lamT L u j, hlam j⟩)).2.2 0 x = _
        rw [hlam' j, (lamT_spec hin u j.isLt).2.2])
      hf (cf a r f u ls) (fun j => fit_rel hr u hlsB hmem j)
    filter_upwards [key] with x hx hxu
    exact hx (cc_sub_root hr u hxu) ((cc_iff hr u x).1 hxu)

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): one pair of low atoms, for trees of lists

`low_pair` is stated for families of labelled columns.  Here the families come from inherited lists on
the cells of a root interval, by `tree_fam`, and the inputs are functions on the line.

* `dlL` — the delayed approximant on a coarse cell, for lists which may change below the cell;
  `dlL_dly` — it is the approximant `dly` of `Section05/Proposition5_6.lean` if the extra columns are common;
* `form_ae` — forms with a.e. equal inputs on the interval;
* **`pair_error`** — the length-weighted error of replacing both high inputs by their delayed
  approximants, in terms of the masses of the inputs on the root.  Older projections are subtracted from
  both, as in (9).
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open Chart (Atom)
open scoped ComplexConjugate

noncomputable section

/-! ### Delayed approximants for lists -/

/-- The list on a cell: predictors first. -/
def lst (L : Bool → List Bool → List (ℝ → ℂ)) (u : List Bool) : List (ℝ → ℂ) := L true u ++ L false u

/-- **The delayed approximant** on the coarse cell `c`. -/
def dlL (a r : ℝ) (f : ℝ → ℂ) (L : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (c : List Bool) : ℝ → ℂ :=
  fun y => ∑ v ∈ TreeFit.lev K, (CC a r (v ++ c)).indicator
    (LocalFit.phys (lst L (v ++ c)) (cf a r f (v ++ c) (lst L (v ++ c)))) y

variable {a r : ℝ} {f : ℝ → ℂ} {L : Bool → List Bool → List (ℝ → ℂ)} {K : ℕ}

/-- With common extra columns this is the approximant of `delayed_fits`. -/
theorem dlL_dly {l : List (ℝ → ℂ)} {c : List Bool} (h : ∀ v ∈ TreeFit.lev K, L false (v ++ c) = l) :
    dlL a r f L K c = dly a r f (L true) K l c := by
  funext y
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold lphys lst
  rw [h v hv]

theorem dlL_on (hr : 0 < r) {c v : List Bool} (hv : v ∈ TreeFit.lev K) {x : ℝ}
    (hx : x ∈ CC a r (v ++ c)) : dlL a r f L K c x =
      LocalFit.phys (lst L (v ++ c)) (cf a r f (v ++ c) (lst L (v ++ c))) x := by
  unfold dlL
  rw [Finset.sum_eq_single v, Set.indicator_of_mem hx]
  · intro v' hv' hne
    refine Set.indicator_of_notMem (fun hx' => hne ?_) _
    exact cc_disj hr c ((TreeFit.mem_lev.1 hv').trans (TreeFit.mem_lev.1 hv).symm) hx' hx
  · exact fun h => absurd hv h

theorem dlL_meas (hL : ∀ t u, ∀ ψ ∈ L t u, Measurable ψ) (c : List Bool) :
    Measurable (dlL a r f L K c) :=
  Finset.measurable_fun_sum _ fun v _ => by
    have h1 : ∀ ψ ∈ lst L (v ++ c), Measurable ψ := by
      intro ψ hψ
      rcases List.mem_append.1 hψ with h | h
      · exact hL true _ ψ h
      · exact hL false _ ψ h
    exact (phys_meas h1 _).indicator measurableSet_Ico

/-- A cell is covered by its descendants. -/
theorem exists_desc (hr : 0 < r) {c : List Bool} {x : ℝ} (hx : x ∈ CC a r c) :
    ∀ K : ℕ, ∃ v ∈ TreeFit.lev K, x ∈ CC a r (v ++ c)
  | 0 => ⟨[], TreeFit.mem_lev.2 rfl, hx⟩
  | K + 1 => by
    obtain ⟨v, hv, h⟩ := exists_desc hr hx K
    have hp := cr_pos hr (v ++ c)
    have h1 : ca a r (v ++ c) ≤ x := h.1
    have h2 : x < ca a r (v ++ c) + cr r (v ++ c) := h.2
    by_cases h3 : x < ca a r (v ++ c) + cr r (v ++ c) / 2
    · refine ⟨false :: v, TreeFit.mem_lev.2 (by rw [List.length_cons, TreeFit.mem_lev.1 hv]), ?_⟩
      show ca a r (v ++ c) ≤ x ∧ x < ca a r (v ++ c) + cr r (false :: (v ++ c))
      rw [cr_cons]
      exact ⟨h1, h3⟩
    · refine ⟨true :: v, TreeFit.mem_lev.2 (by rw [List.length_cons, TreeFit.mem_lev.1 hv]), ?_⟩
      show ca a r (v ++ c) + cr r (v ++ c) / 2 ≤ x ∧
        x < ca a r (v ++ c) + cr r (v ++ c) / 2 + cr r (true :: (v ++ c))
      rw [cr_cons]
      exact ⟨not_lt.1 h3, by linarith⟩

/-! ### Inputs on the line -/

/-- Square integrability on the root, normalized. -/
theorem mem_nrm (hr : 0 < r) (mf : Measurable f) (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))) :
    MemLp (nw a r [] f) 2 Decomposition.ν0 := by
  have e : cr r [] = r := by
    unfold cr
    rw [List.length_nil, pow_zero, mul_one]
  have h1 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Ico a (a + r)) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume a (a + r) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).2 h1
  have h3 := (h2.comp_add_right a).comp_mul_left (c := r)
  rw [sub_self, zero_div, add_sub_cancel_left, div_self hr.ne'] at h3
  refine (sq_ii (nrm_meas mf _ _)).2 ?_
  have e2 : (fun y => ‖nw a r [] f y‖ ^ 2) = fun x => ‖f (r * x + a)‖ ^ 2 := by
    funext y
    show ‖f (a + cr r [] * y)‖ ^ 2 = _
    rw [e, add_comm]
  show IntervalIntegrable (fun y => ‖nw a r [] f y‖ ^ 2) volume 0 1
  rw [e2]
  exact h3

theorem emb_norm {d : ℕ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))) :
    ‖emb d hf‖ = Births.mas volume (Ro a r) f := by
  unfold Births.mas
  rw [← emb_sq (d := d) hf, Real.sqrt_sq (norm_nonneg _)]

/-- **Forms with inputs which agree a.e. on the interval.** -/
theorem form_ae {a₀ r₀ E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a₀ r₀ E W) {i j : Fin 4} (hij : i ≠ j)
    {u u' g g' : ℝ → ℂ} (mu : Measurable u) (mu' : Measurable u') (mg : Measurable g)
    (mg' : Measurable g') (hu : MemLp u 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ))
    (e1 : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a₀ r₀ → u y = u' y)
    (e2 : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a₀ r₀ → g y = g' y) :
    LocalForm.HI r₀ W (two i j u g) = LocalForm.HI r₀ W (two i j u' g') := by
  have hm : MeasurableSet (Cl a₀ r₀) := measurableSet_Ioo
  have h : ∀ {p p' : ℝ → ℂ}, (∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a₀ r₀ → p y = p' y) →
      (Cl a₀ r₀).indicator p =ᵐ[volume] (Cl a₀ r₀).indicator p' := by
    intro p p' hp
    filter_upwards [hp] with y hy
    by_cases h1 : y ∈ Cl a₀ r₀
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, hy h1]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]
  rw [form_cut hW.supp hij u g, form_cut hW.supp hij u' g']
  exact form_congr hW hij (mu.indicator hm) (mu'.indicator hm) (mg.indicator hm) (mg'.indicator hm)
    (hu.indicator hm.nullMeasurableSet) (hg.indicator hm.nullMeasurableSet) (h e1) (h e2)

/-- The kernel with two atoms. -/
theorem pair_ker {ι κ' : Type} [Fintype ι] [Fintype κ'] {g H : ℕ} {φ₁ : Atom ι} {φ₂ : Atom κ'}
    (h1 : Chart.Cx g H φ₁) (h2 : Chart.Cx g H φ₂) {a₀ r₀ c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a₀ r₀ c D w)
    (hr : 0 < r₀) (hc : 0 < c) (i₁ i₂ : Fin 4) : ∃ E : ℝ, Ker a₀ r₀ E fun x t => w x t *
      (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)) := by
  have mline : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => p.1 + s * p.2 := fun s =>
    measurable_fst.add (measurable_const.mul measurable_snd)
  refine ⟨D * (((2 * (H : ℝ) + 1) ^ Fintype.card ι * (H : ℝ) ^ g) *
    ((2 * (H : ℝ) + 1) ^ Fintype.card κ' * (H : ℝ) ^ g)), hw.ker2 hr hc
      (V := fun x t => φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t))
      (((Detect.cx_measurable h1).comp (mline _)).mul ((Detect.cx_measurable h2).comp (mline _)))
      fun x t => ?_⟩
  show ‖φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (h1.eval_bound _) (h2.eval_bound _) (norm_nonneg _)
    ((norm_nonneg _).trans (h1.eval_bound 0))

/-! ### The error for one pair -/

/-- The conditions on the lists of one position: they are inherited, predictor columns are bounded by
`B`, extra columns by one, and there are at most `Q` of each on a cell. -/
structure Lists (L : Bool → List Bool → List (ℝ → ℂ)) (B : ℝ) (Q : ℕ) : Prop where
  inh : ∀ t b u, L t u <+: L t (b :: u)
  pre : ∀ u, ∀ ψ ∈ L true u, ψ ∈ ColB B
  ext : ∀ u, ∀ ψ ∈ L false u, ψ ∈ Col
  num : ∀ t u, (L t u).length ≤ Q

theorem Lists.meas {B : ℝ} {Q : ℕ} (h : Lists L B Q) : ∀ t u, ∀ ψ ∈ L t u, Measurable ψ
  | true, u, ψ, hψ => (h.pre u ψ hψ).1
  | false, u, ψ, hψ => (h.ext u ψ hψ).1

/-- **The error for one pair of low atoms, for trees of lists.**  If the lists at the root contain the
predictor columns `ψ̄/s` of the finite list, then the length-weighted error of replacing both high
inputs on every use interval by their delayed approximants is at most the bound of `low_pair`, times the
masses of the inputs on the root.  In both positions the projection of an older family of lists, at the depth
of the use interval, may be subtracted. -/
theorem pair_error {κ : Type*} [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ (C₀ K₁ : ℕ) (C : ℝ) (p₀ : ℕ), 0 ≤ C ∧
    ∀ {ι κ' : Type} [Fintype ι] [Fintype κ'] {H : ℕ} (M : ℕ) {φ₁ : Atom ι} {φ₂ : Atom κ'},
      Chart.Cx g H φ₁ → Chart.Cx g H φ₂ → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ (𝓛 : Type) (_ : Fintype 𝓛) (H₁ : ℕ) (Ai Aj : 𝓛 → Atom (ι ⊕ κ')) (b : 𝓛 → ℂ)
        (𝒯 : 𝓛 → Finset (ℝ × ℝ)),
      (H₁ : ℝ) ≤ qp C₀ (Real.log H) * 4 ^ M + Detect.LZ ∧ ∑ l, ‖b l‖ ≤ C * qp C₀ (Real.log H) ∧
      Fintype.card 𝓛 ≤ LN M H (Fintype.card ι + Fintype.card κ') ∧
      (∀ l, (𝒯 l).card ≤ ((2 * hgtL K₁ H₁ M M + 1) * hgtL K₁ H₁ M M) ^
        ((Fintype.card ι + Fintype.card κ') ^ 2 + (Fintype.card ι + Fintype.card κ') + 2)) ∧
      (∀ l κ₀, MultA g H₁ (chm (Ai l) κ₀) ∧ MultA g H₁ (chm (Aj l) κ₀)) ∧
      ∀ {N' : Finset ℤ}, N' ⊆ N →
      ∀ {a r : ℝ} {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < r →
      Cells a r N' J q A dp m → InRoot N' J dp m →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ → (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
      ∀ {D s B : ℝ}, 2 ≤ D → 0 < s → 1 / D ≤ s → s ≤ 1 → s * B ≤ 1 → 1 ≤ B →
      ∀ {Q : ℕ}, 2 * (Q : ℝ) ≤ D → ∀ {La Lb Oa Ob : Bool → List Bool → List (ℝ → ℂ)},
      Lists La B Q → Lists Lb B Q → Lists Oa B Q → Lists Ob B Q →
      (∀ l, ∀ P ∈ 𝒯 l, (fun y => conj (chm (Ai l) (P.2 / slo i j) y) / (s : ℂ)) ∈ La true []) →
      (∀ l, ∀ P ∈ 𝒯 l, (fun y => conj (chm (Aj l) (-(P.2 / slo i j)) y) / (s : ℂ)) ∈ Lb true []) →
      ∀ {fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) → ∀ K : ℕ,
        ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => fa y - dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => fb y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y) -
          LocalForm.HI (q n) (fun x t => kr n k x t *
              (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => dlL a r fa La K (wd (dp n) (m n k)) y -
                dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => dlL a r fb Lb K (wd (dp n) (m n k)) y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y)‖ ≤
          (C * D₀ * (qp C₀ (Real.log H) *
              (1 + Real.log (qp C₀ (Real.log H) + Detect.LZ) + M) ^ p₀ * (1 / 2) ^ M) *
              (8 * (1 + 2 * (CD D + K)) ^ 2) +
            (∑ l, ‖b l‖ * (𝒯 l).card) * (4 * (hgtL K₁ H₁ M M : ℝ)) *
              (C * D₀ * (1 + hgtL K₁ H₁ M M) * (1 + CD D + K) *
                ((1 / 2) ^ K + (1 + K) * (s + s)))) * (1 + 2 * CD D) ^ 2 *
            (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb) := by
  obtain ⟨C₀, K₁, C, p₀, hC, hlow⟩ := low_pair (κ := κ) hg hc hc2
  refine ⟨C₀, K₁, C, p₀, hC, ?_⟩
  intro ι κ' _ _ H M φ₁ φ₂ hφ₁ hφ₂ i₁ i₂ i j hij N q hq0 hq
  obtain ⟨𝓛, inst, H₁, Ai, Aj, Qt, b, 𝒯, h1, h2, hnum, h3, h4, hmain⟩ :=
    hlow M hφ₁ hφ₂ i₁ i₂ hij (N := N) hq0 hq
  refine ⟨𝓛, inst, H₁, Ai, Aj, b, 𝒯, h1, h2, hnum, fun l => ?_, fun l κ₀ => ?_, ?_⟩
  · have h5 := freq_card (Qt l) (hgtL K₁ H₁ M M) (𝒯 l) (h4 l)
    rwa [Fintype.card_sum] at h5
  · exact ⟨⟨chm_mult (h3 l).1 (h3 l).2.2.1 κ₀, Bands.acol_chm (h3 l).1 κ₀⟩,
      ⟨chm_mult (h3 l).2.1 (h3 l).2.2.2 κ₀, Bands.acol_chm (h3 l).2.1 κ₀⟩⟩
  intro N' hNN a r J A dp m hr hCe hR D₀ kr hD₀ hkr hadm D s B hD hs0 hs hs1 hsB hB1 Q hQD La Lb Oa Ob hLa hLb hOa
    hOb hPa hPb fa fb ma mb hfa hfb K
  -- the families of columns
  set Z := N'.sup dp + K with hZ
  obtain ⟨d, mask, birth, φ, α, hA, pA, qA⟩ := tree_fam (a := a) hr hD hs0 hs hs1 hsB hB1 hLa.inh hLa.pre
    hLa.ext hLa.num hQD Z
  obtain ⟨d', mask', birth', φ', α', hB, pB, qB⟩ := tree_fam (a := a) hr hD hs0 hs hs1 hsB hB1 hLb.inh
    hLb.pre hLb.ext hLb.num hQD Z
  obtain ⟨e₁, mo, bo, φo, αo, hO, _, qO⟩ := tree_fam (a := a) hr hD hs0 hs hs1 hsB hB1 hOa.inh
    hOa.pre hOa.ext hOa.num hQD Z
  obtain ⟨e₂, mo', bo', φo', αo', hO', _, qO'⟩ := tree_fam (a := a) hr hD hs0 hs hs1 hsB hB1 hOb.inh
    hOb.pre hOb.ext hOb.num hQD Z
  have hs2 : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
  have hs3 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hcd := CD_nonneg hD
  -- the older projections
  set Ga : ℤ → κ → V2 := fun n k =>
    Xc (A n k) (q n) (cooL a r e₁ 0 (PP (hO.mem hD) mo (dp n + 0) (emb e₁ hfa))) with hGa
  set Gb : ℤ → κ → V2 := fun n k =>
    Xc (A n k) (q n) (cooL a r e₂ 0 (PP (hO'.mem hD) mo' (dp n + 0) (emb e₂ hfb))) with hGb
  have iA : Inp N' q J A (2 * (CD D * ‖emb e₁ hfa‖ + ((0 : ℕ) : ℝ) * ‖emb e₁ hfa‖)) Ga :=
    cur_inp hr hCe hR hq0 hD hO (emb e₁ hfa) 0
  have iB : Inp N' q J A (2 * (CD D * ‖emb e₂ hfb‖ + ((0 : ℕ) : ℝ) * ‖emb e₂ hfb‖)) Gb :=
    cur_inp hr hCe hR hq0 hD hO' (emb e₂ hfb) 0
  have key := hmain hNN hr hCe hR hD₀ hkr hadm hD hs2 hs3 hs2 hs3 hA (emb d hfa)
    (fun l P hP => by
      obtain ⟨p, k1, k2⟩ := pA (chm (Ai l) (P.2 / slo i j)) (hPa l P hP)
      exact ⟨p, k1, k2, emb_priv hfa p⟩) hB (emb d' hfb)
    (fun l P hP => by
      obtain ⟨p, k1, k2⟩ := pB (chm (Aj l) (-(P.2 / slo i j))) (hPb l P hP)
      exact ⟨p, k1, k2, emb_priv hfb p⟩) (by positivity) (by positivity) iA iB K
  rw [Real.sqrt_sq hs0.le, emb_norm hfa, emb_norm hfb, emb_norm hfa, emb_norm hfb] at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  swap
  · rw [Nat.cast_zero]
    ring
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨E, hE⟩ := pair_ker hφ₁ hφ₂ (hkr n k) (hq0 n) hc i₁ i₂
  set w := wd (dp n) (m n k) with hw
  have hwl : w.length = dp n := wd_length _ _
  have hwi : lIdx w = m n k := lIdx_wd (dp n) (hR n hn k hk).1 (hR n hn k hk).2
  -- the points of the interval
  have hcell : ∀ y ∈ Cl (A n k) (q n), y ∈ Ro a r ∧ y ∈ CC a r w := by
    intro y hy
    obtain ⟨x1, x2⟩ := cell_root hr hCe hR hn hk hy
    refine ⟨x1, (cc_iff hr w y).2 ?_⟩
    rw [hwl, hwi]
    exact x2
  -- the inputs
  have inp : ∀ (d₀ : ℕ) {f₀ : ℝ → ℂ} (h₀ : MemLp f₀ 2 ((volume : Measure ℝ).restrict (Ro a r))),
      ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl (A n k) (q n) → cooL a r d₀ 0 (emb d₀ h₀) y = f₀ y := by
    intro d₀ f₀ h₀
    filter_upwards [emb_phys (d := d₀) h₀] with y hy hyC
    rw [hy, Set.indicator_of_mem (hcell y hyC).1]
  -- the delayed projections
  have hdep : ∀ K', K' ≤ K → dp n + K' ≤ Z := fun K' hK' =>
    add_le_add (Finset.le_sup (f := dp) hn) hK'
  have del : ∀ (K' : ℕ), K' ≤ K → ∀ {f₀ : ℝ → ℂ} {L₀ : Bool → List Bool → List (ℝ → ℂ)} {X : ℕ → V2},
      (∀ u : List Bool, u.length ≤ Z → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ CC a r u →
        X u.length x = LocalFit.phys (L₀ true u ++ L₀ false u)
          (cf a r f₀ u (L₀ true u ++ L₀ false u)) x) →
      ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl (A n k) (q n) →
        X (dp n + K') y = dlL a r f₀ L₀ K' w y := by
    intro K' hK' f₀ L₀ X hX
    have hall : ∀ᵐ y ∂(volume : Measure ℝ), ∀ v : List Bool, v.length = K' → y ∈ CC a r (v ++ w) →
        X (dp n + K') y = LocalFit.phys (L₀ true (v ++ w) ++ L₀ false (v ++ w))
          (cf a r f₀ (v ++ w) (L₀ true (v ++ w) ++ L₀ false (v ++ w))) y := by
      refine ae_all_iff.2 fun v => ?_
      by_cases hv : v.length = K'
      · have hl : (v ++ w).length = dp n + K' := by
          rw [List.length_append, hv, hwl, add_comm]
        have h5 := hX (v ++ w) (by rw [hl]; exact hdep K' hK')
        rw [hl] at h5
        filter_upwards [h5] with y hy _ hyC
        exact hy hyC
      · exact ae_of_all _ fun y h => absurd h hv
    filter_upwards [hall] with y hy hyC
    obtain ⟨v, hv, hyv⟩ := exists_desc hr (hcell y hyC).2 K'
    rw [dlL_on hr hv hyv]
    exact hy v (TreeFit.mem_lev.1 hv) hyv
  have ea := del K le_rfl (X := fun h => cooL a r d 0 (PP (hA.mem hD) mask h (emb d hfa)))
    (qA hfa ma (mem_nrm hr ma hfa))
  have eb := del K le_rfl (X := fun h => cooL a r d' 0 (PP (hB.mem hD) mask' h (emb d' hfb)))
    (qB hfb mb (mem_nrm hr mb hfb))
  have oa := del 0 (Nat.zero_le K) (X := fun h => cooL a r e₁ 0 (PP (hO.mem hD) mo h (emb e₁ hfa)))
    (qO hfa ma (mem_nrm hr ma hfa))
  have ob := del 0 (Nat.zero_le K) (X := fun h => cooL a r e₂ 0 (PP (hO'.mem hD) mo' h (emb e₂ hfb)))
    (qO' hfb mb (mem_nrm hr mb hfb))
  -- a difference of classes, on the interval
  have dif : ∀ {U V : V2} {u v : ℝ → ℂ},
      (∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl (A n k) (q n) → U y = u y) →
      (∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl (A n k) (q n) → V y = v y) →
      ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl (A n k) (q n) →
        (U - Xc (A n k) (q n) V) y = u y - v y := by
    intro U V u v h1 h2
    filter_upwards [h1, h2, Lp.coeFn_sub U (Xc (A n k) (q n) V), Xc_ae (A n k) (q n) V]
      with y b1 b2 b3 b4 hy
    rw [b3, Pi.sub_apply, b4, Set.indicator_of_mem hy, b1 hy, b2 hy]
  have mOa := dlL_meas (a := a) (r := r) (f := fa) (K := 0) hOa.meas w
  have mOb := dlL_meas (a := a) (r := r) (f := fb) (K := 0) hOb.meas w
  have x1 := form_ae hE hij (lp_meas _) (ma.sub mOa) (lp_meas _) (mb.sub mOb) (Lp.memLp _) (Lp.memLp _)
    (dif (inp d hfa) oa) (dif (inp d' hfb) ob)
  have x2 := form_ae hE hij (lp_meas _)
    ((dlL_meas (a := a) (r := r) (f := fa) (K := K) hLa.meas w).sub mOa) (lp_meas _)
    ((dlL_meas (a := a) (r := r) (f := fb) (K := K) hLb.meas w).sub mOb) (Lp.memLp _) (Lp.memLp _)
    (dif ea oa) (dif eb ob)
  exact congrArg (fun z : ℂ => q n * ‖z‖) (congrArg₂ (fun p s : ℂ => p - s) x1 x2).symm

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): the sum over all pairs of low labels

"A fixed pair is available on the subtree rooted at its deeper birth cell.  Its coefficients on a use cell are
constant and bounded.  The number of such pair-birth roots on a path is also bounded."

* `lIdx_app`, `ca_app`, `cr_app`, `cells_sub`, `root_sub` — the use intervals in the cell of a word `u`,
  as cells of that root;
* `dlL_sub` — the delayed approximants of the restricted lists are the restrictions;
* `born_atom` — a column born at a cell is an atom on the line;
* `form_four`, `form_low` — the form with two low combinations as a sum over pairs of low labels;
* **`low_sum`** — the total error: coefficient bound times multiplicity times the error for one pair.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Chart
open scoped ComplexConjugate

noncomputable section

/-! ### The subtree of a word -/

theorem lIdx_app (u : List Bool) : ∀ v : List Bool, lIdx (v ++ u) = lIdx v + lIdx u * 2 ^ v.length
  | [] => by
    show lIdx u = 0 + lIdx u * 2 ^ 0
    rw [pow_zero, mul_one, zero_add]
  | b :: v => by
    show 2 * lIdx (v ++ u) + (if b = true then 1 else 0) =
      (2 * lIdx v + if b = true then 1 else 0) + lIdx u * 2 ^ (v.length + 1)
    rw [lIdx_app u v, pow_succ]
    ring

theorem lIdx_bounds : ∀ v : List Bool, 0 ≤ lIdx v ∧ lIdx v < 2 ^ v.length
  | [] => ⟨le_rfl, by
      show (0 : ℤ) < 2 ^ 0
      norm_num⟩
  | b :: v => by
    obtain ⟨h1, h2⟩ := lIdx_bounds v
    have e : lIdx (b :: v) = 2 * lIdx v + if b = true then 1 else 0 := rfl
    have e2 : (2 : ℤ) ^ (b :: v).length = 2 ^ v.length * 2 := by
      rw [List.length_cons, pow_succ]
    rw [e, e2]
    split_ifs
    · constructor <;> linarith
    · constructor <;> linarith

variable {a r : ℝ}

theorem cr_app (r : ℝ) (u v : List Bool) : cr (cr r u) v = cr r (v ++ u) := by
  unfold cr
  rw [List.length_append, pow_add]
  ring

theorem ca_app (a r : ℝ) (u : List Bool) : ∀ v : List Bool, ca (ca a r u) (cr r u) v = ca a r (v ++ u)
  | [] => rfl
  | false :: v => ca_app a r u v
  | true :: v => by
    show ca (ca a r u) (cr r u) v + cr (cr r u) v / 2 = ca a r (v ++ u) + cr r (v ++ u) / 2
    rw [ca_app a r u v, cr_app]

theorem cc_app (a r : ℝ) (u v : List Bool) : CC (ca a r u) (cr r u) v = CC a r (v ++ u) := by
  unfold CC
  rw [ca_app, cr_app]

theorem gs_split (r : ℝ) (i e : ℕ) : gs r i = 2 ^ e * gs r (i + e) := by
  unfold gs
  have h1 : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℝ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [pow_add]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem gs_sub (r : ℝ) (u : List Bool) (e : ℕ) : gs (cr r u) e = gs r (u.length + e) := by
  rw [cr_gs]
  unfold gs
  rw [pow_add, div_div]

variable {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ}

/-- The scales which occur below the cell `u`. -/
def Ns (N : Finset ℤ) (dp : ℤ → ℕ) (u : List Bool) : Finset ℤ := N.filter fun n => u.length ≤ dp n

open Classical in
/-- The use intervals below the cell `u`. -/
def Js (J : ℤ → Finset κ) (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) (u : List Bool) (n : ℤ) : Finset κ :=
  (J n).filter fun k => u <:+ wd (dp n) (m n k)

/-- Depths and indices relative to `u`. -/
def ds (dp : ℤ → ℕ) (u : List Bool) (n : ℤ) : ℕ := dp n - u.length

/-- Relative indices. -/
def ms (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) (u : List Bool) (n : ℤ) (k : κ) : ℤ :=
  m n k - lIdx u * 2 ^ (dp n - u.length)

theorem cells_sub (hC : Cells a r N J q A dp m) (u : List Bool) :
    Cells (ca a r u) (cr r u) (Ns N dp u) (Js J dp m u) q A (ds dp u) (ms dp m u) where
  size := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    rw [gs_sub, hC.size n h1]
    congr 1
    show dp n = u.length + (dp n - u.length)
    omega
  pos := fun n hn k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    have h3 : u.length + (dp n - u.length) = dp n := by omega
    have h4 := gs_split r u.length (dp n - u.length)
    rw [h3] at h4
    have h5 : gs (cr r u) (ds dp u n) = gs r (dp n) := by
      rw [gs_sub]
      exact congrArg (gs r) h3
    rw [h5, hC.pos n h1 k (Finset.mem_filter.1 hk).1, ca_idx, h4]
    unfold ms
    push_cast
    ring
  inj := fun n hn n' hn' h => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hn'
    have h3 : dp n - u.length = dp n' - u.length := h
    exact hC.inj n h1 n' h1' (by omega)
  disj := hC.disj

/-- The word of a use interval below `u`. -/
theorem wd_sub (hR : InRoot N J dp m) {u : List Bool} {n : ℤ} (hn : n ∈ Ns N dp u) {k : κ}
    (hk : k ∈ Js J dp m u n) : wd (dp n) (m n k) = wd (ds dp u n) (ms dp m u n k) ++ u ∧
      0 ≤ ms dp m u n k ∧ ms dp m u n k < 2 ^ ds dp u n := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
  obtain ⟨v, hv⟩ := h4
  have hm := hR n h1 k h3
  have hl : v.length = dp n - u.length := by
    have h5 := congrArg List.length hv
    rw [List.length_append, wd_length] at h5
    omega
  have hi : ms dp m u n k = lIdx v := by
    have h5 := congrArg lIdx hv
    rw [lIdx_app, lIdx_wd (dp n) hm.1 hm.2, hl] at h5
    unfold ms
    linarith
  have hb := lIdx_bounds v
  rw [hi]
  refine ⟨?_, hb.1, ?_⟩
  · rw [← hv]
    congr 1
    have h6 : ds dp u n = v.length := hl.symm
    rw [h6, wd_lIdx]
  · have h6 : ds dp u n = v.length := hl.symm
    rw [h6]
    exact hb.2

theorem root_sub (hR : InRoot N J dp m) (u : List Bool) :
    InRoot (Ns N dp u) (Js J dp m u) (ds dp u) (ms dp m u) :=
  fun _ hn _ hk => (wd_sub hR hn hk).2

/-- The lists below `u`. -/
def Lsub (L : Bool → List Bool → List (ℝ → ℂ)) (u : List Bool) : Bool → List Bool → List (ℝ → ℂ) :=
  fun t v => L t (v ++ u)

theorem Lists.sub {L : Bool → List Bool → List (ℝ → ℂ)} {B : ℝ} {Q : ℕ} (h : Lists L B Q)
    (u : List Bool) : Lists (Lsub L u) B Q where
  inh := fun t b v => h.inh t b (v ++ u)
  pre := fun v => h.pre (v ++ u)
  ext := fun v => h.ext (v ++ u)
  num := fun t v => h.num t (v ++ u)

/-- **Restricted lists give restricted approximants.** -/
theorem dlL_sub (a r : ℝ) (f : ℝ → ℂ) (L : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (u v : List Bool) :
    dlL (ca a r u) (cr r u) f (Lsub L u) K v = dlL a r f L K (v ++ u) := by
  funext y
  refine Finset.sum_congr rfl fun v' _ => ?_
  have e1 : cf (ca a r u) (cr r u) f (v' ++ v) (lst (Lsub L u) (v' ++ v)) =
      cf a r f ((v' ++ v) ++ u) (lst L ((v' ++ v) ++ u)) := by
    unfold cf
    rw [ca_app, cr_app]
    rfl
  have e2 : lst (Lsub L u) (v' ++ v) = lst L ((v' ++ v) ++ u) := rfl
  rw [e1, e2, cc_app, List.append_assoc]

/-! ### Low columns -/

/-- A bound for the complexity of translated atoms. -/
def trH (H : ℕ) : ℕ := (Finset.range (⌊Real.log H⌋₊ + 1)).sup fun n =>
  transH n (H ^ Fintype.card (Fin n × Fin n)) H

/-- **A column born at a cell is an atom on the line.** -/
theorem born_atom {g H : ℕ} (hg : 1 ≤ g) (hr : 0 < r) {ψ : ℝ → ℂ} (h : ψ ∈ Born g H a r) :
    ∃ (n : ℕ) (b : Atom (Fin n)), (n : ℝ) ≤ Real.log H ∧ Cx g (trH H) b ∧ ψ = b.eval := by
  obtain ⟨n, A₀, hA, _, he⟩ := h.2
  obtain ⟨b, _, _, _, hb, hbx⟩ := translate_exists hg (hA.scale r⁻¹) (-a)
  have hn : (n : ℝ) ≤ Real.log H := by
    have h1 := hA.dim
    rwa [Fintype.card_fin] at h1
  have hnH : n ≤ ⌊Real.log H⌋₊ := Nat.le_floor hn
  refine ⟨n, b, hn, hbx.mono ?_, ?_⟩
  · rw [Fintype.card_fin]
    exact Finset.le_sup (f := fun n => transH n (H ^ Fintype.card (Fin n × Fin n)) H)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnH))
  · funext y
    rw [← hb y, eval_scale]
    have h1 := congrFun he (r⁻¹ * (y + -a))
    rw [← h1]
    show ψ y = ψ (a + r * (r⁻¹ * (y + -a)))
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    ring

theorem transH_le {n P H : ℕ} (hn : n ≤ H) (hP : 1 ≤ P) (hH : 1 ≤ H) :
    transH n P H ≤ 57 * (H ^ 4 * P) := by
  unfold transH
  have h1 : n ^ 2 * P * H ≤ H ^ 2 * P * H :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
  have h2 : 1 ≤ H ^ 2 * P * H :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hH) hP) hH
  have h3 : 28 * H * (1 + n ^ 2 * P * H) ≤ 28 * H * (2 * (H ^ 2 * P * H)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : P ≤ H ^ 4 * P := Nat.le_mul_of_pos_left _ (Nat.pow_pos hH)
  have e : 28 * H * (2 * (H ^ 2 * P * H)) = 56 * (H ^ 4 * P) := by ring
  rw [e] at h3
  omega

/-- **The complexity of translated atoms is quasi-polynomial.** -/
theorem trH_log (H : ℕ) : Real.log (trH H) ≤ 5 + Real.log H * (4 + Real.log H ^ 2) := by
  have hl : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have h0 : 0 ≤ 5 + Real.log H * (4 + Real.log H ^ 2) := by positivity
  obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup (Finset.range (⌊Real.log H⌋₊ + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun n => transH n (H ^ Fintype.card (Fin n × Fin n)) H
  have he' : trH H = transH n (H ^ Fintype.card (Fin n × Fin n)) H := he
  rcases Nat.eq_zero_or_pos H with hz | hH
  · have h1 : trH H ≤ 1 := by
      rw [he', hz]
      unfold transH
      have h2 : (0 : ℕ) ^ Fintype.card (Fin n × Fin n) ≤ 1 := by
        rcases Nat.eq_zero_or_pos (Fintype.card (Fin n × Fin n)) with h | h
        · rw [h, pow_zero]
        · rw [Nat.zero_pow h]
          exact Nat.zero_le _
      omega
    refine (Real.log_nonpos (Nat.cast_nonneg _) ?_).trans h0
    exact_mod_cast h1
  have hn1 : (n : ℝ) ≤ Real.log H :=
    (Nat.le_floor_iff hl).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hnH : n ≤ H := by
    have h1 : (n : ℝ) ≤ H := hn1.trans ((Real.log_le_sub_one_of_pos hHr).trans (by linarith))
    exact_mod_cast h1
  have h2 := transH_le (P := H ^ Fintype.card (Fin n × Fin n)) hnH (Nat.pow_pos hH) hH
  have h3 : (trH H : ℝ) ≤ 57 * (H : ℝ) ^ (4 + n * n) := by
    rw [he']
    refine (Nat.cast_le.2 h2).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [pow_add]
  have h57 : (57 : ℝ) ≤ Real.exp 5 := by
    have e1 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have e2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [e1]
    calc (57 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) e2 5
  have h4 : (H : ℝ) ^ (4 + n * n) ≤ Real.exp (Real.log H * (4 + Real.log H ^ 2)) := by
    have e1 : (H : ℝ) ^ (4 + n * n) = Real.exp (((4 + n * n : ℕ) : ℝ) * Real.log H) := by
      rw [Real.exp_nat_mul, Real.exp_log hHr]
    rw [e1]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm _ (Real.log (H : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ hl
    push_cast
    have h5 : (n : ℝ) * n ≤ Real.log H * Real.log H := mul_le_mul hn1 hn1 (Nat.cast_nonneg _) hl
    rw [sq]
    linarith
  have h5 : (trH H : ℝ) ≤ Real.exp (5 + Real.log H * (4 + Real.log H ^ 2)) := by
    rw [Real.exp_add]
    exact h3.trans (mul_le_mul h57 h4 (by positivity) (Real.exp_pos _).le)
  rcases Nat.eq_zero_or_pos (trH H) with hz | hpos
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact h0
  · have h6 := Real.log_le_log (by exact_mod_cast hpos) h5
    rwa [Real.log_exp] at h6

/-! ### Two low combinations -/

theorem prod_four {i₁ i₂ i j : Fin 4} (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ i) (h3 : i₁ ≠ j) (h4 : i₂ ≠ i)
    (h5 : i₂ ≠ j) (h6 : i ≠ j) (f : Fin 4 → ℂ) : ∏ k, f k = f i₁ * f i₂ * (f i * f j) := by
  have hu : (Finset.univ : Finset (Fin 4)) = {i₁, i₂, i, j} := by
    revert i₁ i₂ i j
    decide
  rw [hu, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
  · ring
  · rw [Finset.mem_singleton]
    exact h6
  · rw [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h4 h5
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h1 fun h => h.elim h2 h3

/-- Two inputs of the four-linear form move to the kernel. -/
theorem form_four {i₁ i₂ i j : Fin 4} (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ i) (h3 : i₁ ≠ j) (h4 : i₂ ≠ i)
    (h5 : i₂ ≠ j) (h6 : i ≠ j) (r₀ : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r₀ w z = LocalForm.HI r₀ (fun x t => w x t * (z i₁ (x + ((i₁ : ℕ) : ℝ) * t) *
      z i₂ (x + ((i₂ : ℕ) : ℝ) * t))) (two i j (z i) (z j)) := by
  rw [form_two h6]
  unfold LocalForm.HI
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show w x t * ∏ k : Fin 4, z k (x + ((k : ℕ) : ℝ) * t) = w x t * (z i₁ (x + ((i₁ : ℕ) : ℝ) * t) *
    z i₂ (x + ((i₂ : ℕ) : ℝ) * t)) * (z i (x + ((i : ℕ) : ℝ) * t) * z j (x + ((j : ℕ) : ℝ) * t))
  rw [prod_four h1 h2 h3 h4 h5 h6 fun k => z k (x + ((k : ℕ) : ℝ) * t)]
  ring

/-- **The form with two low combinations** as a sum over pairs of low labels. -/
theorem form_low {𝒱 : Type*} (S : Finset 𝒱) (c₁ : 𝒱 → ℂ) (φ₁ φ₂ : 𝒱 → ℝ → ℂ) {a₀ r₀ : ℝ}
    {w : ℝ → ℝ → ℂ} (i₁ i₂ : Fin 4) {E : 𝒱 → ℝ}
    (hK : ∀ v ∈ S, Ker a₀ r₀ (E v) fun x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) {i j : Fin 4} (hij : i ≠ j) {f g : ℝ → ℂ} (mf : Measurable f)
    (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    LocalForm.HI r₀ (fun x t => w x t * ∑ v ∈ S, c₁ v * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) (two i j f g) =
    ∑ v ∈ S, c₁ v * LocalForm.HI r₀ (fun x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) (two i j f g) := by
  have e : (fun x t => w x t * ∑ v ∈ S, c₁ v * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) = fun x t => ∑ v ∈ S, c₁ v * (w x t *
        (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) * φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) := by
    funext x t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  refine (congrArg (fun W => LocalForm.HI r₀ W (two i j f g)) e).trans ?_
  exact form_sum S c₁ (W := fun v x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
    φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) (E := E) hK hij mf mg hf hg

/-! ### The total error -/

/-- **The sum over all pairs of low labels.**  Each pair `p` has a birth word `u p`; its coefficient on a use
interval is at most `M₀`, and vanishes unless the interval lies below `u p`.  `Δ p n k` is the difference of
the forms of the pair; by `pair_error` its length-weighted sum below `u p` is at most `E` times the masses
on the birth cell.  At most `D₂` birth cells contain a given point. -/
theorem low_sum {Pr : Type*} (S : Finset Pr) (u : Pr → List Bool) (hr : 0 < r) (hq0 : ∀ n, 0 < q n)
    (hR : InRoot N J dp m) {co : Pr → ℤ → κ → ℂ} {Δ : Pr → ℤ → κ → ℂ} {M₀ E D₂ : ℝ} (hM₀ : 0 ≤ M₀)
    (hE : 0 ≤ E) (hD₂ : 0 ≤ D₂) (h1 : ∀ p ∈ S, ∀ n k, ‖co p n k‖ ≤ M₀)
    (h2 : ∀ p ∈ S, ∀ n ∈ N, ∀ k ∈ J n, ¬ u p <:+ wd (dp n) (m n k) → co p n k = 0)
    {fa fb : ℝ → ℂ}
    (h3 : ∀ p ∈ S, ∑ n ∈ Ns N dp (u p), ∑ k ∈ Js J dp m (u p) n, q n * ‖Δ p n k‖ ≤
      E * (Births.mas volume (CC a r (u p)) fa * Births.mas volume (CC a r (u p)) fb))
    (h4 : ∀ x ∈ Ro a r, ∑ p ∈ S, (CC a r (u p)).indicator (fun _ => (1 : ℝ)) x ≤ D₂)
    (hfa : IntegrableOn (fun x => ‖fa x‖ ^ 2) (Ro a r) volume)
    (hfb : IntegrableOn (fun x => ‖fb x‖ ^ 2) (Ro a r) volume) :
    ∑ n ∈ N, ∑ k ∈ J n, q n * ‖∑ p ∈ S, co p n k * Δ p n k‖ ≤
      M₀ * E * D₂ * (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb) := by
  classical
  -- only pairs born above the interval
  have hpt : ∀ n ∈ N, ∀ k ∈ J n, q n * ‖∑ p ∈ S, co p n k * Δ p n k‖ ≤
      ∑ p ∈ S, M₀ * (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) := by
    intro n hn k hk
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hq0 n).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases h : u p <:+ wd (dp n) (m n k)
    · rw [if_pos h, norm_mul]
      have h5 := mul_le_mul_of_nonneg_right (h1 p hp n k) (mul_nonneg (hq0 n).le (norm_nonneg (Δ p n k)))
      linarith [mul_left_comm (q n) ‖co p n k‖ ‖Δ p n k‖]
    · rw [if_neg h, h2 p hp n hn k hk h, zero_mul, norm_zero, mul_zero, mul_zero]
  -- the sums below one birth cell
  have hsub : ∀ p ∈ S, ∑ n ∈ N, ∑ k ∈ J n,
      (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) =
        ∑ n ∈ Ns N dp (u p), ∑ k ∈ Js J dp m (u p) n, q n * ‖Δ p n k‖ := by
    intro p _
    unfold Ns
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : (u p).length ≤ dp n
    · rw [if_pos h]
      unfold Js
      rw [Finset.sum_filter]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k _ => if_neg fun h5 => h ?_
      have h6 := h5.length_le
      rwa [wd_length] at h6
  have hbirth := Births.birth_sum (μ := (volume : Measure ℝ)) S (S := fun p => CC a r (u p))
    (fun _ _ => measurableSet_Ico) (R := Ro a r) measurableSet_Ico (fun p _ => cc_sub_root hr (u p)) hD₂
    h4 hfa hfb
  calc _ ≤ ∑ n ∈ N, ∑ k ∈ J n, ∑ p ∈ S,
        M₀ * (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k hk => hpt n hn k hk
    _ = ∑ p ∈ S, M₀ * ∑ n ∈ N, ∑ k ∈ J n,
        (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) := by
        have e1 : ∀ n ∈ N, ∑ k ∈ J n, ∑ p ∈ S,
            M₀ * (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) =
            ∑ p ∈ S, M₀ * ∑ k ∈ J n,
              (if u p <:+ wd (dp n) (m n k) then q n * ‖Δ p n k‖ else 0) := by
          intro n _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl e1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p ∈ S, M₀ * (E * (Births.mas volume (CC a r (u p)) fa *
        Births.mas volume (CC a r (u p)) fb)) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ hM₀
        rw [hsub p hp]
        exact h3 p hp
    _ = M₀ * E * ∑ p ∈ S, Births.mas volume (CC a r (u p)) fa *
        Births.mas volume (CC a r (u p)) fb := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ M₀ * E * (D₂ * (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb)) :=
        mul_le_mul_of_nonneg_left hbirth (mul_nonneg hM₀ hE)
    _ = _ := by ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (pp. 35–36): the lists of columns

* `frz` — "continue the stopped estimator on the cut subtree by inheritance": a family of lists which is
  inherited on a set of cells is continued unchanged below it;
* `shf` — extra columns of the coarse cell of depth `h - K` are used at depth `h`;
* `acc` — accumulated lists without repetitions: the predictor columns are inserted when they are first
  needed and retained, and there are never more of them than are needed on the cell.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

noncomputable section

/-! ### Freezing -/

open Classical in
/-- The lists `col` on the cells of `G`, continued by inheritance below `G`. -/
def frz {α : Type*} (G : Set (List Bool)) (col : List Bool → List α) : List Bool → List α
  | [] => col []
  | b :: w => if b :: w ∈ G then col (b :: w) else frz G col w

section Freeze

variable {α : Type*} {G : Set (List Bool)} {col : List Bool → List α}

theorem frz_on : ∀ {w : List Bool}, w ∈ G → frz G col w = col w
  | [], _ => rfl
  | _ :: _, h => if_pos h

theorem frz_inh (hG : ∀ {b : Bool} {w : List Bool}, b :: w ∈ G → w ∈ G)
    (hc : ∀ {b : Bool} {w : List Bool}, b :: w ∈ G → col w <+: col (b :: w)) (b : Bool) (w : List Bool) :
    frz G col w <+: frz G col (b :: w) := by
  by_cases h : b :: w ∈ G
  · rw [frz_on h, frz_on (hG h)]
    exact hc h
  · have e : frz G col (b :: w) = frz G col w := if_neg h
    rw [e]

theorem frz_prop {p : List α → Prop} (h0 : p (col [])) (h : ∀ w ∈ G, p (col w)) :
    ∀ w : List Bool, p (frz G col w)
  | [] => h0
  | b :: w => by
    by_cases hw : b :: w ∈ G
    · rw [frz_on hw]
      exact h _ hw
    · have e : frz G col (b :: w) = frz G col w := if_neg hw
      rw [e]
      exact frz_prop h0 h w

end Freeze

/-! ### The delay -/

/-- The list of the ancestor `K` generations above. -/
def shf {α : Type*} (K : ℕ) (E : List Bool → List α) (u : List Bool) : List α :=
  if K ≤ u.length then E (u.drop K) else []

section Shift

variable {α : Type*} {K : ℕ} {E : List Bool → List α}

theorem shf_app {v : List Bool} (hv : v.length = K) (c : List Bool) : shf K E (v ++ c) = E c := by
  unfold shf
  rw [if_pos (by rw [List.length_append, hv]; omega), ← hv, List.drop_left]

theorem shf_inh (hE : ∀ b w, E w <+: E (b :: w)) (b : Bool) (u : List Bool) :
    shf K E u <+: shf K E (b :: u) := by
  unfold shf
  by_cases h : K ≤ u.length
  · have h1 : K ≤ (b :: u).length := by
      rw [List.length_cons]
      omega
    rw [if_pos h, if_pos h1]
    cases K with
    | zero => exact hE b u
    | succ k =>
      have h2 : k < u.length := h
      have e : (b :: u).drop (k + 1) = u[k] :: u.drop (k + 1) := by
        rw [List.drop_succ_cons]
        exact List.drop_eq_getElem_cons h2
      rw [e]
      exact hE _ _
  · rw [if_neg h]
    exact List.nil_prefix

theorem shf_prop {p : List α → Prop} (h0 : p []) (h : ∀ w, p (E w)) (u : List Bool) :
    p (shf K E u) := by
  unfold shf
  split_ifs
  · exact h _
  · exact h0

end Shift

/-! ### Accumulating -/

open Classical in
/-- Accumulated lists without repetitions. -/
def acc {α : Type*} (P : List Bool → List α) : List Bool → List α
  | [] => (P []).dedup
  | b :: u => acc P u ++ (P (b :: u)).dedup.filter fun x => x ∉ acc P u

section Acc

variable {α : Type*} {P : List Bool → List α}

theorem acc_inh (b : Bool) (u : List Bool) : acc P u <+: acc P (b :: u) :=
  List.prefix_append _ _

theorem acc_mem (hP : ∀ b u, P u ⊆ P (b :: u)) : ∀ (u : List Bool) (x : α), x ∈ acc P u ↔ x ∈ P u
  | [], x => by
    classical
    unfold acc
    exact List.mem_dedup
  | b :: u, x => by
    classical
    unfold acc
    rw [List.mem_append, List.mem_filter, List.mem_dedup]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hP b u ((acc_mem hP u x).1 h)
      · exact h
    · intro h
      by_cases h1 : x ∈ acc P u
      · exact Or.inl h1
      · exact Or.inr ⟨h, decide_eq_true h1⟩

theorem acc_nodup : ∀ u : List Bool, (acc P u).Nodup
  | [] => by
    classical
    unfold acc
    exact List.nodup_dedup _
  | b :: u => by
    classical
    unfold acc
    refine List.Nodup.append (acc_nodup u) ((List.nodup_dedup _).filter _) ?_
    intro x h1 h2
    exact of_decide_eq_true (List.mem_filter.1 h2).2 h1

/-- There are never more columns than are needed on the cell. -/
theorem acc_length (hP : ∀ b u, P u ⊆ P (b :: u)) (u : List Bool) : (acc P u).length ≤ (P u).length :=
  (acc_nodup u).length_le_of_subset fun x hx => (acc_mem hP u x).1 hx

end Acc

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): the choice of the parameters

"Choose `K₀` and `log(1/ε)` to be sufficiently large fixed polynomials in `k`, after `D_pred` and the original
low coefficient/count bounds have been fixed."

`X` bounds the precision and the logarithms of the complexity, the counts and the kernel constant.  The
precision `M` of Corollary 5.2 is a power of `X`, the delay is `K₀ = M^β`, the private weight is
`√ε = e^{-K₀}`, and the budget `D` may be as large as `2 e^{K₀^c}` for a fixed `c`: "the choices remain
valid under any later fixed-polynomial growth of that log catalog bound".

* `poly_exp` — a polynomial against an exponential;
* **`choose_params`** — with these choices the bound of `pair_error` is at most `e^{-X}`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open Quasi

noncomputable section

theorem poly_exp (c : ℝ) (a : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y, Y₀ ≤ Y → c * Y ^ a * Real.exp (-(t * Y)) ≤ 1 / 2 := by
  have h1 : Filter.Tendsto (fun Y : ℝ => t * Y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ht Filter.tendsto_id
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp h1).const_mul (c / t ^ a)
  have h3 : c / t ^ a * 0 < 1 / 2 := by
    rw [mul_zero]
    norm_num
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 (h2.eventually (Iio_mem_nhds h3))
  refine ⟨max 1 Y₀, le_max_left _ _, fun Y hY => ?_⟩
  have h4 : c / t ^ a * ((t * Y) ^ a * Real.exp (-(t * Y))) < 1 / 2 :=
    hY₀ Y ((le_max_right _ _).trans hY)
  have h5 : t ^ a ≠ 0 := pow_ne_zero _ ht.ne'
  have e : c / t ^ a * ((t * Y) ^ a * Real.exp (-(t * Y))) = c * Y ^ a * Real.exp (-(t * Y)) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ h5]
  rw [e] at h4
  exact h4.le

theorem half_pow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ Real.exp (-(1 / 2 * n)) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
  refine (pow_le_pow_left₀ (by norm_num) h1 n).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem four_pow (n : ℕ) : (4 : ℝ) ^ n ≤ Real.exp (3 / 2 * n) := by
  have h1 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
    have e : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [e]
    calc (4 : ℝ) ≤ 2.7 * 1.5 := by norm_num
      _ ≤ _ := mul_le_mul h2 h3 (by norm_num) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (by norm_num) h1 n).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The constant of the compression lemma for a budget up to `2 e^Z`. -/
theorem CD_exp {D Z : ℝ} (hZ : 1 ≤ Z) (hD : 2 ≤ D) (hDZ : D ≤ 2 * Real.exp Z) :
    CD D ≤ 49152 ^ 4 * Z ^ 4 := by
  have hlog : Real.log (2 * D) ≤ 3 * Z := by
    refine (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_left hDZ zero_le_two)).trans ?_
    have e : 2 * (2 * Real.exp Z) = 4 * Real.exp Z := by ring
    rw [e, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h1 : Real.log 4 ≤ 3 / 2 := by
      have h2 := four_pow 1
      rw [pow_one, Nat.cast_one, mul_one] at h2
      have h3 := Real.log_le_log (by norm_num) h2
      rwa [Real.log_exp] at h3
    linarith
  have hlog0 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
  have e : CD D = (2048 * (((1 : ℕ) : ℝ) + 1) ^ 3 * Real.log (2 * D)) ^ 4 :=
    rfl
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  rw [Nat.cast_one]
  linarith

set_option maxHeartbeats 2000000 in
/-- **The choice of the parameters.**  The first conclusion is the bound of `pair_error`; the second bounds
the number of predictor columns for one pair. -/
theorem choose_params {C : ℝ} (hC : 0 ≤ C) (C₀ K₁ p₀ c : ℕ) : ∃ (e : ℕ) (X₀ : ℝ), 1 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ M K : ℕ, (M : ℝ) ≤ X ^ e ∧ (K : ℝ) ≤ X ^ e ∧ X ≤ K ∧
      ∀ {H H₁ n : ℕ}, Real.log H ≤ X → (n : ℝ) ≤ 2 * X →
      (H₁ : ℝ) ≤ qp C₀ (Real.log H) * 4 ^ M + Detect.LZ →
      ((LN M H n * ((2 * hgtL K₁ H₁ M M + 1) * hgtL K₁ H₁ M M) ^ (n ^ 2 + n + 2) : ℕ) : ℝ) ≤
        Real.exp K ∧ (H₁ : ℝ) ≤ Real.exp K ∧
      ∀ {D₀ Sb D : ℝ}, 0 ≤ D₀ → D₀ ≤ Real.exp X → 0 ≤ Sb →
      Sb ≤ C * qp C₀ (Real.log H) *
        ((((2 * hgtL K₁ H₁ M M + 1) * hgtL K₁ H₁ M M) ^ (n ^ 2 + n + 2) : ℕ) : ℝ) →
      2 ≤ D → D ≤ 2 * Real.exp ((K : ℝ) ^ (c + 1)) →
        (C * D₀ * (qp C₀ (Real.log H) *
              (1 + Real.log (qp C₀ (Real.log H) + Detect.LZ) + M) ^ p₀ * (1 / 2) ^ M) *
            (8 * (1 + 2 * (CD D + K)) ^ 2) +
          Sb * (4 * (hgtL K₁ H₁ M M : ℝ)) * (C * D₀ * (1 + hgtL K₁ H₁ M M) * (1 + CD D + K) *
              ((1 / 2) ^ K + (1 + K) * (Real.exp (-(K : ℝ)) + Real.exp (-(K : ℝ)))))) *
          (1 + 2 * CD D) ^ 2 ≤ Real.exp (-X) := by
  set b := K₁ + 1 with hb
  set c₇ : ℝ := 2 + 49152 ^ 4 with hc₇
  set c₈ : ℝ := 128 * c₇ ^ 4 with hc₈
  set lz : ℝ := (Detect.LZ : ℝ) with hlz
  have hlz0 : 0 ≤ lz := Nat.cast_nonneg _
  set lam := Real.log (1 + lz) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  obtain ⟨Y₁, hY₁1, hY₁⟩ := poly_exp (C * 3 ^ p₀ * c₈) (p₀ + (b + 5) * ((c + 1) * 16)) (t := 1 / 8) (by norm_num)
  obtain ⟨Y₂, hY₂1, hY₂⟩ := poly_exp (160 * C ^ 2 * c₇ ^ 3) ((c + 1) * 12 + 1) (t := 1 / 8) (by norm_num)
  set T₀ : ℝ := 16 * (C₀ * 2 ^ C₀) with hT₀
  have hT₀0 : 0 ≤ T₀ := by
    rw [hT₀]
    positivity
  set T₁ : ℝ := K₁ * 7 ^ K₁ with hT₁
  have hT₁0 : 0 ≤ T₁ := by
    rw [hT₁]
    positivity
  set X₀ : ℝ := 32 + T₀ + T₁ + 2 * lam + Y₁ + Y₂ with hX₀
  refine ⟨(C₀ + 3) * (b + 5), X₀, by rw [hX₀]; linarith, fun X hX => ?_⟩
  have hX32 : 32 ≤ X := by rw [hX₀] at hX; linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  -- the precision
  set M := ⌈X ^ (C₀ + 2)⌉₊ with hM
  set Y : ℝ := (M : ℝ) with hY
  have hYl : X ^ (C₀ + 2) ≤ Y := Nat.le_ceil _
  have hYu : Y ≤ X ^ (C₀ + 2) + 1 := (Nat.ceil_lt_add_one (pow_nonneg hX0 _)).le
  have hXp : 1 ≤ X ^ C₀ := one_le_pow₀ hX1
  have hXY : X * X ≤ Y := by
    refine le_trans ?_ hYl
    rw [pow_add]
    calc X * X = 1 * X ^ 2 := by ring
      _ ≤ X ^ C₀ * X ^ 2 := mul_le_mul_of_nonneg_right hXp (sq_nonneg X)
  have h16 : 32 * X ≤ Y := (mul_le_mul_of_nonneg_right hX32 hX0).trans hXY
  have hYX : X ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hYbig : X₀ ≤ Y := hX.trans hYX
  have hYT : T₁ + 16 ≤ Y ∧ 2 * lam ≤ Y ∧ Y₁ ≤ Y ∧ Y₂ ≤ Y ∧ 32 ≤ Y := by
    rw [hX₀] at hYbig
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨y1, y2, y3, y4, y5⟩ := hYT
  -- the delay
  set K := M ^ (b + 5) with hK
  set Z : ℝ := (K : ℝ) with hZ
  have hZY : Z = Y ^ (b + 5) := by
    rw [hZ, hK, Nat.cast_pow]
  have hYZ : Y ≤ Z := by
    rw [hZY]
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ (b + 5) := pow_le_pow_right₀ hY1 (by omega)
  have hZ1 : 1 ≤ Z := hY1.trans hYZ
  have hZ0 : 0 ≤ Z := by linarith
  have hYe : Y ≤ X ^ (C₀ + 3) := by
    refine hYu.trans ?_
    have h1 : 1 ≤ X ^ (C₀ + 2) := one_le_pow₀ hX1
    have h2 : X ^ (C₀ + 3) = X ^ (C₀ + 2) * X := pow_succ X (C₀ + 2)
    rw [h2]
    have h3 : X ^ (C₀ + 2) * 2 ≤ X ^ (C₀ + 2) * X :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hZe : Z ≤ X ^ ((C₀ + 3) * (b + 5)) := by
    rw [hZY, pow_mul]
    exact pow_le_pow_left₀ hY0 hYe _
  refine ⟨M, K, hYZ.trans hZe, hZe, hYX.trans hYZ, ?_⟩
  intro H H₁ n hLX hn hH₁b
  set L : ℝ := Real.log H with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg H
  -- the complexity
  set E := qp C₀ L with hE
  have hE1 : 1 ≤ E := one_le_qp C₀ hL0
  have hEY : E ≤ Real.exp (Y / 16) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (1 + L) ^ C₀ ≤ 2 ^ C₀ * X ^ C₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) C₀
    have h2 : T₀ * X ^ C₀ ≤ X ^ 2 * X ^ C₀ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h3 : T₀ ≤ X := by rw [hX₀] at hX; linarith
      calc T₀ ≤ X * 1 := by linarith
        _ ≤ X * X := mul_le_mul_of_nonneg_left hX1 hX0
        _ = X ^ 2 := (sq X).symm
    have h4 : X ^ 2 * X ^ C₀ = X ^ (C₀ + 2) := by rw [pow_add]; ring
    have h5 : (C₀ : ℝ) * (1 + L) ^ C₀ ≤ C₀ * (2 ^ C₀ * X ^ C₀) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h6 : (C₀ : ℝ) * (2 ^ C₀ * X ^ C₀) = T₀ * X ^ C₀ / 16 := by rw [hT₀]; ring
    rw [h4] at h2
    linarith
  have hElz : E + lz ≤ Real.exp (Y / 16 + lam) := by
    rw [Real.exp_add, hlam, Real.exp_log (by linarith)]
    have h1 : E + lz ≤ E * (1 + lz) := by
      rw [mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_right hE1 hlz0]
    exact h1.trans (mul_le_mul_of_nonneg_right hEY (by linarith))
  have hlogE : Real.log (E + lz) ≤ Y := by
    have h1 := Real.log_le_log (by linarith) hElz
    rw [Real.log_exp] at h1
    linarith
  have hlogE0 : 0 ≤ Real.log (E + lz) := Real.log_nonneg (by linarith)
  have hlogH : Real.log H₁ ≤ 2 * Y + Y / 16 := by
    rcases Nat.eq_zero_or_pos H₁ with hz | hH₁
    · rw [hz, Nat.cast_zero, Real.log_zero]
      linarith
    have h0 : (0 : ℝ) < H₁ := by exact_mod_cast hH₁
    have h1 : (1 : ℝ) ≤ 4 ^ M := one_le_pow₀ (by norm_num)
    have h2 : (H₁ : ℝ) ≤ (E + lz) * 4 ^ M := by
      refine hH₁b.trans ?_
      rw [add_mul]
      linarith [mul_le_mul_of_nonneg_left h1 hlz0]
    have h3 : (H₁ : ℝ) ≤ Real.exp (Y / 16 + lam + 3 / 2 * M) := by
      rw [Real.exp_add]
      exact h2.trans (mul_le_mul hElz (four_pow M) (by positivity) (Real.exp_pos _).le)
    have h4 := Real.log_le_log h0 h3
    rw [Real.log_exp] at h4
    have h5 : (M : ℝ) = Y := rfl
    rw [h5] at h4
    linarith
  have hlogH0 : 0 ≤ Real.log H₁ := Real.log_natCast_nonneg _
  -- the heights
  set h := hgtL K₁ H₁ M M with hh
  set ℓ : ℝ := Y ^ b with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hY1
  have hh1 : 1 ≤ h := Nat.ceil_pos.2 (Real.exp_pos _)
  have hhℓ : (h : ℝ) ≤ Real.exp ℓ := by
    set x : ℝ := Real.log H₁ + ((M : ℝ) + 1) + ((M : ℝ) + M) with hx
    have h5 : (M : ℝ) = Y := rfl
    have hx1 : 1 + x ≤ 7 * Y := by
      rw [hx, h5]
      linarith
    have hx0 : 0 ≤ x := by
      rw [hx, h5]
      linarith
    have h1 : (h : ℝ) ≤ qp K₁ x + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have h2 : qp K₁ x ≤ Real.exp (T₁ * Y ^ K₁) := by
      refine Real.exp_le_exp.2 ?_
      have h3 := pow_le_pow_left₀ (by linarith) hx1 K₁
      rw [mul_pow] at h3
      calc (K₁ : ℝ) * (1 + x) ^ K₁ ≤ K₁ * (7 ^ K₁ * Y ^ K₁) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = T₁ * Y ^ K₁ := by rw [hT₁]; ring
    have hYK : 1 ≤ Y ^ K₁ := one_le_pow₀ hY1
    have h4 : 1 + T₁ * Y ^ K₁ ≤ ℓ := by
      have e : ℓ = Y * Y ^ K₁ := by rw [hℓ, hb, pow_succ]; ring
      rw [e]
      have h6 : (T₁ + 1) * Y ^ K₁ ≤ Y * Y ^ K₁ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have h7 : 1 ≤ Real.exp (T₁ * Y ^ K₁) := Real.one_le_exp (by positivity)
    have h8 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (h : ℝ) ≤ 2 * Real.exp (T₁ * Y ^ K₁) := by linarith
      _ ≤ Real.exp 1 * Real.exp (T₁ * Y ^ K₁) := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (1 + T₁ * Y ^ K₁) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ℓ := Real.exp_le_exp.2 h4
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hlogh : Real.log h ≤ ℓ := by
    have h1 := Real.log_le_log hh0 hhℓ
    rwa [Real.log_exp] at h1
  have hlogh0 : 0 ≤ Real.log h := Real.log_natCast_nonneg _
  -- the number of predictors
  set P : ℝ := Y ^ (b + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hY1
  have hPℓ : P = Y * (Y * Y) * ℓ := by rw [hP, hℓ, pow_add]; ring
  have hcount : ((((2 * h + 1) * h) ^ (n ^ 2 + n + 2) : ℕ) : ℝ) ≤ Real.exp P := by
    refine (freq_log hh1 n).trans (Real.exp_le_exp.2 ?_)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnY : (n : ℝ) ≤ Y := by linarith
    have h1 : (n : ℝ) ^ 2 + n + 2 ≤ 4 * (Y * Y) := by
      have k1 := mul_le_mul hnY hnY hn0 hY0
      have k2 := mul_le_mul_of_nonneg_right hY1 hY0
      rw [sq]
      linarith
    have h2 : 2 + 2 * Real.log h ≤ 4 * ℓ := by linarith
    calc ((n : ℝ) ^ 2 + n + 2) * (2 + 2 * Real.log h) ≤ (4 * (Y * Y)) * (4 * ℓ) :=
          mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = 16 * ((Y * Y) * ℓ) := by ring
      _ ≤ Y * ((Y * Y) * ℓ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = P := by rw [hPℓ]; ring
  have hP3 : Y * (Y * Y) ≤ P := by
    rw [hPℓ]
    exact le_mul_of_one_le_right (by positivity) hℓ1
  have hPZ : 32 * P ≤ Z := by
    have e : Z = Y * Y * P := by
      rw [hZY, hP, ← pow_two, ← pow_add]
      congr 1
      omega
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc (32 : ℝ) ≤ Y * 1 := by linarith
      _ ≤ Y * Y := mul_le_mul_of_nonneg_left hY1 hY0
  have hLN : ((LN M H n : ℕ) : ℝ) ≤ Real.exp P := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hHX : (H : ℝ) ≤ Real.exp X := by
      rcases Nat.eq_zero_or_pos H with hz | hz
      · rw [hz, Nat.cast_zero]
        exact (Real.exp_pos _).le
      · have h0 : (0 : ℝ) < H := by exact_mod_cast hz
        rw [← Real.exp_log h0]
        exact Real.exp_le_exp.2 hLX
    have hX1' : 1 ≤ Real.exp X := Real.one_le_exp hX0
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h13 : (13 : ℝ) ≤ Real.exp 3 := by
      have e1 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [e1]
      calc (13 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
    have h1 : (2 * (H : ℝ) + 11) ≤ Real.exp (X + 3) := by
      rw [Real.exp_add]
      calc 2 * (H : ℝ) + 11 ≤ Real.exp X * 13 := by linarith
        _ ≤ Real.exp X * Real.exp 3 := mul_le_mul_of_nonneg_left h13 (Real.exp_pos _).le
    have h2 : (2 : ℝ) ^ (M + 1) + 1 ≤ Real.exp (Y + 2) := by
      have k1 : (2 : ℝ) ^ (M + 1) ≤ Real.exp (Y + 1) := by
        have k2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
        refine (pow_le_pow_left₀ (by norm_num) k2 (M + 1)).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have k3 : 1 ≤ Real.exp (Y + 1) := Real.one_le_exp (by linarith)
      have k4 : Real.exp (Y + 2) = Real.exp (Y + 1) * Real.exp 1 := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [k4]
      have k5 : Real.exp (Y + 1) * 2 ≤ Real.exp (Y + 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      linarith
    have h3 : ((LN M H n : ℕ) : ℝ) = (2 ^ (M + 1) + 1) ^ (3 * n + 2) * (2 * (H : ℝ) + 11) ^ (2 * n) := by
      unfold LN
      push_cast
      ring
    have h4 : (Real.exp (Y + 2)) ^ (3 * n + 2) * (Real.exp (X + 3)) ^ (2 * n) =
        Real.exp ((3 * n + 2) * (Y + 2) + 2 * n * (X + 3)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _) (pow_le_pow_left₀ (by positivity) h1 _)
      (by positivity) (by positivity)).trans ?_
    rw [h4]
    refine Real.exp_le_exp.2 (le_trans ?_ hP3)
    have j1 : (3 * (n : ℝ) + 2) * (Y + 2) ≤ Y * (2 * Y) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hY0
    have j2 : 2 * (n : ℝ) * (X + 3) ≤ Y * Y := mul_le_mul (by linarith) (by linarith) (by linarith) hY0
    have j3 : 32 * (Y * Y) ≤ Y * (Y * Y) := mul_le_mul_of_nonneg_right y5 (by positivity)
    have j4 : 0 ≤ Y * Y := by positivity
    linarith
  have hH₁Z : (H₁ : ℝ) ≤ Real.exp Z := by
    rcases Nat.eq_zero_or_pos H₁ with hz | hz
    · rw [hz, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · have h0 : (0 : ℝ) < H₁ := by exact_mod_cast hz
      rw [← Real.exp_log h0]
      refine Real.exp_le_exp.2 ?_
      have j5 : 1 ≤ Y * Y := one_le_mul_of_one_le_of_one_le hY1 hY1
      have j6 : Y * 1 ≤ Y * (Y * Y) := mul_le_mul_of_nonneg_left j5 hY0
      linarith
  refine ⟨?_, hH₁Z, ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul hLN hcount (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  intro D₀ Sb D hD0 hDX hSb0 hSb hD2 hDb
  have hDY : D₀ ≤ Real.exp (Y / 16) := hDX.trans (Real.exp_le_exp.2 (by linarith))
  have hSbP : Sb ≤ C * Real.exp (Y / 16) * Real.exp P := by
    refine hSb.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hEY hC) hcount (Nat.cast_nonneg _) (by positivity)
  -- the compression constant
  have hcd0 : 0 ≤ CD D := CD_nonneg hD2
  set V : ℝ := Z ^ (c + 1) with hV
  have hV1 : 1 ≤ V := one_le_pow₀ hZ1
  have hZV : Z ≤ V := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ V := pow_le_pow_right₀ hZ1 (by omega)
  have hV4 : V ≤ V ^ 4 := by
    calc V = V ^ 1 := (pow_one V).symm
      _ ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
  have hc1 : 1 + CD D + Z ≤ c₇ * V ^ 4 := by
    have h1 := CD_exp hV1 hD2 hDb
    rw [hc₇, add_mul]
    linarith
  have hc₇0 : 0 ≤ c₇ := by
    rw [hc₇]
    positivity
  have hc₈0 : 0 ≤ c₈ := by
    rw [hc₈]
    positivity
  have hc3 : 1 + 2 * (CD D + Z) ≤ 2 * (c₇ * V ^ 4) := by linarith
  have hc4 : (1 + 2 * CD D) ^ 2 ≤ (2 * (c₇ * V ^ 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hc40 : 0 ≤ (1 + 2 * CD D) ^ 2 := sq_nonneg _
  have hc2 : 8 * (1 + 2 * (CD D + Z)) ^ 2 * (1 + 2 * CD D) ^ 2 ≤ c₈ * Y ^ ((b + 5) * ((c + 1) * 16)) := by
    have h1 : (1 + 2 * (CD D + Z)) ^ 2 ≤ (2 * (c₇ * V ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hc3 2
    have e2 : Y ^ ((b + 5) * ((c + 1) * 16)) = V ^ 16 := by
      rw [hV, hZY, ← pow_mul, ← pow_mul]
    rw [e2, hc₈]
    calc 8 * (1 + 2 * (CD D + Z)) ^ 2 * (1 + 2 * CD D) ^ 2 ≤
          8 * (2 * (c₇ * V ^ 4)) ^ 2 * (2 * (c₇ * V ^ 4)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hc4 hc40 (by positivity)
      _ = 128 * c₇ ^ 4 * V ^ 16 := by ring
  have hc5 : (1 + CD D + Z) * (1 + 2 * CD D) ^ 2 ≤ 4 * c₇ ^ 3 * Z ^ ((c + 1) * 12) := by
    have e2 : Z ^ ((c + 1) * 12) = V ^ 12 := by rw [hV, ← pow_mul]
    rw [e2]
    calc (1 + CD D + Z) * (1 + 2 * CD D) ^ 2 ≤ c₇ * V ^ 4 * (2 * (c₇ * V ^ 4)) ^ 2 :=
          mul_le_mul hc1 hc4 hc40 (by positivity)
      _ = _ := by ring
  -- the first term
  have hexpX : ∀ {W : ℝ}, 4 * X ≤ W → Real.exp (-(1 / 4 * W)) ≤ Real.exp (-X) := fun hW =>
    Real.exp_le_exp.2 (by linarith)
  have t1 : C * D₀ * (E * (1 + Real.log (E + lz) + Y) ^ p₀ * (1 / 2) ^ M) *
      (8 * (1 + 2 * (CD D + Z)) ^ 2 * (1 + 2 * CD D) ^ 2) ≤ 1 / 2 * Real.exp (-X) := by
    have h1 : (1 + Real.log (E + lz) + Y) ^ p₀ ≤ 3 ^ p₀ * Y ^ p₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) p₀
    have h2 : C * D₀ ≤ C * Real.exp (Y / 16) := mul_le_mul_of_nonneg_left hDY hC
    have h3 : E * (1 + Real.log (E + lz) + Y) ^ p₀ ≤ Real.exp (Y / 16) * (3 ^ p₀ * Y ^ p₀) :=
      mul_le_mul hEY h1 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    have h4 : E * (1 + Real.log (E + lz) + Y) ^ p₀ * (1 / 2) ^ M ≤
        Real.exp (Y / 16) * (3 ^ p₀ * Y ^ p₀) * Real.exp (-(1 / 2 * Y)) :=
      mul_le_mul h3 (half_pow M) (by positivity) (by positivity)
    have h40 : 0 ≤ E * (1 + Real.log (E + lz) + Y) ^ p₀ * (1 / 2) ^ M :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (by positivity)
    have h5 := mul_le_mul h2 h4 h40 (by positivity)
    have h6 := mul_le_mul h5 hc2 (by positivity) (by positivity)
    refine h6.trans ?_
    have e1 : Real.exp (Y / 16) * Real.exp (Y / 16) * Real.exp (-(1 / 2 * Y)) =
        Real.exp (-(1 / 8 * Y)) * Real.exp (-(1 / 4 * Y)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e2 : C * Real.exp (Y / 16) * (Real.exp (Y / 16) * (3 ^ p₀ * Y ^ p₀) * Real.exp (-(1 / 2 * Y))) *
        (c₈ * Y ^ ((b + 5) * ((c + 1) * 16))) =
        C * 3 ^ p₀ * c₈ * (Y ^ p₀ * Y ^ ((b + 5) * ((c + 1) * 16))) *
          (Real.exp (Y / 16) * Real.exp (Y / 16) * Real.exp (-(1 / 2 * Y))) := by ring
    rw [e2, e1, ← pow_add, ← mul_assoc]
    exact mul_le_mul (hY₁ Y y3) (hexpX (by linarith)) (Real.exp_pos _).le (by norm_num)
  -- the second term
  have t2 : Sb * (4 * (h : ℝ)) * (C * D₀ * (1 + h) * ((1 + CD D + Z) * (1 + 2 * CD D) ^ 2) *
      ((1 / 2) ^ K + (1 + Z) * (Real.exp (-Z) + Real.exp (-Z)))) ≤ 1 / 2 * Real.exp (-X) := by
    have h1 : (1 / 2 : ℝ) ^ K + (1 + Z) * (Real.exp (-Z) + Real.exp (-Z)) ≤
        5 * Z * Real.exp (-(1 / 2 * Z)) := by
      have k1 : (1 / 2 : ℝ) ^ K ≤ Real.exp (-(1 / 2 * Z)) := half_pow K
      have k2 : Real.exp (-Z) ≤ Real.exp (-(1 / 2 * Z)) := Real.exp_le_exp.2 (by linarith)
      set x := Real.exp (-(1 / 2 * Z)) with hx
      have k0 : 0 < x := Real.exp_pos _
      have k3 : (1 + Z) * (Real.exp (-Z) + Real.exp (-Z)) ≤ (2 * Z) * (x + x) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have k4 : x ≤ Z * x := by linarith [mul_le_mul_of_nonneg_right hZ1 k0.le]
      linarith
    have h2 : (1 : ℝ) + h ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ ℓ)]
    have h3 : Sb * (4 * (h : ℝ)) ≤ C * Real.exp (Y / 16) * Real.exp P * (4 * Real.exp ℓ) :=
      mul_le_mul hSbP (by linarith) (by positivity) (by positivity)
    have h4 : C * D₀ * (1 + h) ≤ C * Real.exp (Y / 16) * (2 * Real.exp ℓ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDY hC) h2 (by positivity) (by positivity)
    have h50 : 0 ≤ (1 + CD D + Z) * (1 + 2 * CD D) ^ 2 := mul_nonneg (by linarith) hc40
    have h5 : C * D₀ * (1 + h) * ((1 + CD D + Z) * (1 + 2 * CD D) ^ 2) ≤
        C * Real.exp (Y / 16) * (2 * Real.exp ℓ) * (4 * c₇ ^ 3 * Z ^ ((c + 1) * 12)) :=
      mul_le_mul h4 hc5 h50 (by positivity)
    have h6 : C * D₀ * (1 + h) * ((1 + CD D + Z) * (1 + 2 * CD D) ^ 2) *
        ((1 / 2) ^ K + (1 + Z) * (Real.exp (-Z) + Real.exp (-Z))) ≤
          C * Real.exp (Y / 16) * (2 * Real.exp ℓ) * (4 * c₇ ^ 3 * Z ^ ((c + 1) * 12)) *
            (5 * Z * Real.exp (-(1 / 2 * Z))) :=
      mul_le_mul h5 h1 (by positivity) (by positivity)
    have h60 : 0 ≤ C * D₀ * (1 + h) * ((1 + CD D + Z) * (1 + 2 * CD D) ^ 2) *
        ((1 / 2) ^ K + (1 + Z) * (Real.exp (-Z) + Real.exp (-Z))) :=
      mul_nonneg (mul_nonneg (by positivity) h50) (by positivity)
    refine (mul_le_mul h3 h6 h60 (by positivity)).trans ?_
    have e1 : C * Real.exp (Y / 16) * Real.exp P * (4 * Real.exp ℓ) *
        (C * Real.exp (Y / 16) * (2 * Real.exp ℓ) * (4 * c₇ ^ 3 * Z ^ ((c + 1) * 12)) *
          (5 * Z * Real.exp (-(1 / 2 * Z)))) =
        160 * C ^ 2 * c₇ ^ 3 * Z ^ ((c + 1) * 12 + 1) * (Real.exp (Y / 16) * Real.exp P * Real.exp ℓ *
          Real.exp (Y / 16) * Real.exp ℓ * Real.exp (-(1 / 2 * Z))) := by
      rw [pow_succ Z ((c + 1) * 12)]
      ring
    have hℓP : ℓ ≤ P := pow_le_pow_right₀ hY1 (by omega)
    have hYP : Y ≤ P := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ P := pow_le_pow_right₀ hY1 (by omega)
    have e2 : Real.exp (Y / 16) * Real.exp P * Real.exp ℓ * Real.exp (Y / 16) * Real.exp ℓ *
        Real.exp (-(1 / 2 * Z)) ≤ Real.exp (-(1 / 8 * Z)) * Real.exp (-(1 / 4 * Z)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [e1]
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (hY₂ Z (y4.trans hYZ)) (hexpX (by linarith)) (Real.exp_pos _).le (by norm_num)
  have t3 := add_le_add t1 t2
  have e3 : ∀ x : ℝ, 1 / 2 * x + 1 / 2 * x = x := fun x => by ring
  rw [e3] at t3
  refine le_trans (le_of_eq ?_) t3
  show (C * D₀ * (E * (1 + Real.log (E + lz) + Y) ^ p₀ * (1 / 2) ^ M) *
      (8 * (1 + 2 * (CD D + Z)) ^ 2) + Sb * (4 * (h : ℝ)) * (C * D₀ * (1 + h) * (1 + CD D + Z) *
        ((1 / 2) ^ K + (1 + Z) * (Real.exp (-Z) + Real.exp (-Z))))) * (1 + 2 * CD D) ^ 2 = _
  ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): one pair of low columns, with the parameters chosen

* `LowCol g H` — functions which are atoms of complexity at most `H` on the line;
* `prd s ψ = ψ̄/s` — the predictor column of a multiplier; `prd_nice` — its complexity;
* `Pre` — the properties of a list of predictor columns;
* **`pair_final`** — for every pair of low columns there are two lists of at most `e^{K₀}` multipliers, such
  that the error of replacing both high inputs is at most `e^{-X}` times their masses, once the
  predictor columns of the lists are present at the root.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open Chart (Atom)
open scoped ComplexConjugate

noncomputable section

/-- Atoms of complexity at most `H` on the line. -/
def LowCol (g H : ℕ) : Set (ℝ → ℂ) :=
  {f | ∃ (n : ℕ) (b : Atom (Fin n)), (n : ℝ) ≤ Real.log H ∧ Chart.Cx g H b ∧ f = b.eval}

/-- The predictor column of a multiplier, divided by its private weight. -/
def prd (s : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun y => conj (ψ y) / (s : ℂ)

theorem prd_col {s B : ℝ} (hs : 0 < s) (hB : 1 ≤ s * B) {ψ : ℝ → ℂ} (h : Mult ψ) : prd s ψ ∈ ColB B := by
  refine ⟨(Complex.continuous_conj.measurable.comp h.meas).div_const _, fun y => ?_⟩
  show ‖conj (ψ y) / (s : ℂ)‖ ≤ B
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  linarith [h.le_one y, mul_comm s B]

/-- The predictor column is a multiple, by at most `e^K`, of an atom. -/
theorem prd_nice {g H K : ℕ} {ψ : ℝ → ℂ} (h : MultA g H ψ) :
    Bands.Nice g H (Real.exp K) (prd (Real.exp (-(K : ℝ))) ψ) := by
  refine ⟨((Real.exp K : ℝ) : ℂ), fun y => conj (ψ y), ?_, Bands.acol_conj h.atom, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  · funext y
    show conj (ψ y) / ((Real.exp (-(K : ℝ)) : ℝ) : ℂ) = ((Real.exp K : ℝ) : ℂ) * conj (ψ y)
    rw [Real.exp_neg, Complex.ofReal_inv, div_inv_eq_mul, mul_comm]

/-- **The predictor lists**: inherited, at most `P` columns on a cell, bounded by `e^K`, and multiples of atoms of
complexity at most `e^K`. -/
structure Pre (g K P : ℕ) (p : List Bool → List (ℝ → ℂ)) : Prop where
  inh : ∀ b u, p u <+: p (b :: u)
  len : ∀ u, (p u).length ≤ P
  bdd : ∀ u, ∀ φ ∈ p u, φ ∈ ColB (Real.exp K)
  nice : ∀ u, ∀ φ ∈ p u, Bands.Nice g (eHt K) (Real.exp K) φ

/-- **One pair of low columns.**  `c₀` limits the later growth of the catalog: the budget `D` may be as
large as `2 exp(K₀^(c₀+1))`. -/
theorem pair_final {κ : Type*} [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) (c₀ : ℕ) : ∃ (e : ℕ) (X₀ : ℝ), 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ K : ℕ, (K : ℝ) ≤ X ^ e ∧ X ≤ K ∧
      ∀ {H : ℕ}, Real.log H ≤ X → ∀ {f₁ f₂ : ℝ → ℂ}, f₁ ∈ LowCol g H → f₂ ∈ LowCol g H →
      ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ RA RB : List (ℝ → ℂ), (∀ ψ ∈ RA, MultA g (eHt K) ψ) ∧ (∀ ψ ∈ RB, MultA g (eHt K) ψ) ∧
        (RA.length : ℝ) ≤ Real.exp K ∧ (RB.length : ℝ) ≤ Real.exp K ∧
      ∀ {N' : Finset ℤ}, N' ⊆ N →
      ∀ {a r : ℝ} {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < r →
      Cells a r N' J q A dp m → InRoot N' J dp m →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ → D₀ ≤ Real.exp X →
      (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
      ∀ {D : ℝ}, 2 ≤ D → Real.exp K ≤ D → D ≤ 2 * Real.exp ((K : ℝ) ^ (c₀ + 1)) →
      ∀ {Q : ℕ}, 2 * (Q : ℝ) ≤ D → ∀ {La Lb Oa Ob : Bool → List Bool → List (ℝ → ℂ)},
      Lists La (Real.exp K) Q → Lists Lb (Real.exp K) Q → Lists Oa (Real.exp K) Q →
      Lists Ob (Real.exp K) Q →
      (∀ ψ ∈ RA, prd (Real.exp (-(K : ℝ))) ψ ∈ La true []) →
      (∀ ψ ∈ RB, prd (Real.exp (-(K : ℝ))) ψ ∈ Lb true []) →
      ∀ {fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) →
        ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (f₁ (x + ((i₁ : ℕ) : ℝ) * t) * f₂ (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => fa y - dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => fb y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y) -
          LocalForm.HI (q n) (fun x t => kr n k x t *
              (f₁ (x + ((i₁ : ℕ) : ℝ) * t) * f₂ (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => dlL a r fa La K (wd (dp n) (m n k)) y -
                dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => dlL a r fb Lb K (wd (dp n) (m n k)) y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y)‖ ≤
          Real.exp (-X) * (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb) := by
  obtain ⟨C₀, K₁, C, p₀, hC, hpair⟩ := pair_error (κ := κ) hg hc hc2
  obtain ⟨e, X₀, hX₀, hpar⟩ := choose_params hC C₀ K₁ p₀ c₀
  refine ⟨e, X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨M, K, _, hKe, hXK, hbd⟩ := hpar X hX
  refine ⟨K, hKe, hXK, ?_⟩
  intro H hH f₁ f₂ hf₁ hf₂ i₁ i₂ i j hij N q hq0 hq
  obtain ⟨n₁, φ₁, hn₁, hφ₁, rfl⟩ := hf₁
  obtain ⟨n₂, φ₂, hn₂, hφ₂, rfl⟩ := hf₂
  obtain ⟨𝓛, inst, H₁, Ai, Aj, b, 𝒯, hH₁, hb, hnum, hcard, hmul, hmain⟩ :=
    hpair M hφ₁ hφ₂ i₁ i₂ hij (N := N) hq0 hq
  rw [Fintype.card_fin, Fintype.card_fin] at hnum hcard
  have hn : (((n₁ + n₂ : ℕ)) : ℝ) ≤ 2 * X := by
    push_cast
    linarith
  set cnt : ℕ := ((2 * hgtL K₁ H₁ M M + 1) * hgtL K₁ H₁ M M) ^ ((n₁ + n₂) ^ 2 + (n₁ + n₂) + 2) with hcnt
  obtain ⟨hnb, hHb, hbd⟩ := hbd hH hn hH₁
  have hHe : H₁ ≤ eHt K := Nat.le_floor hHb
  -- the lists
  set RA : List (ℝ → ℂ) := (Finset.univ : Finset 𝓛).toList.flatMap fun l =>
    (𝒯 l).toList.map fun P => chm (Ai l) (P.2 / slo i j) with hRA
  set RB : List (ℝ → ℂ) := (Finset.univ : Finset 𝓛).toList.flatMap fun l =>
    (𝒯 l).toList.map fun P => chm (Aj l) (-(P.2 / slo i j)) with hRB
  have hlen : ∀ f : 𝓛 → ℝ × ℝ → ℝ → ℂ, (((Finset.univ : Finset 𝓛).toList.flatMap fun l =>
      (𝒯 l).toList.map (f l)).length : ℝ) ≤ Real.exp K := by
    intro f
    refine le_trans (Nat.cast_le.2 ?_) hnb
    have h1 : ∀ s : List 𝓛, (s.flatMap fun l => (𝒯 l).toList.map (f l)).length ≤ s.length * cnt := by
      intro s
      induction s with
      | nil => exact Nat.zero_le _
      | cons l s ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, Finset.length_toList, List.length_cons,
          Nat.succ_mul]
        have h2 : (𝒯 l).card ≤ cnt := hcard l
        omega
    refine (h1 _).trans ?_
    rw [Finset.length_toList, Finset.card_univ]
    exact Nat.mul_le_mul_right _ hnum
  have hmemA : ∀ l, ∀ P ∈ 𝒯 l, chm (Ai l) (P.2 / slo i j) ∈ RA := fun l P hP =>
    List.mem_flatMap.2 ⟨l, Finset.mem_toList.2 (Finset.mem_univ l),
      List.mem_map.2 ⟨P, Finset.mem_toList.2 hP, rfl⟩⟩
  have hmemB : ∀ l, ∀ P ∈ 𝒯 l, chm (Aj l) (-(P.2 / slo i j)) ∈ RB := fun l P hP =>
    List.mem_flatMap.2 ⟨l, Finset.mem_toList.2 (Finset.mem_univ l),
      List.mem_map.2 ⟨P, Finset.mem_toList.2 hP, rfl⟩⟩
  refine ⟨RA, RB, fun ψ hψ => ?_, fun ψ hψ => ?_, hlen _, hlen _, ?_⟩
  · obtain ⟨l, _, h1⟩ := List.mem_flatMap.1 hψ
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 h1
    exact (hmul l _).1.mono hHe
  · obtain ⟨l, _, h1⟩ := List.mem_flatMap.1 hψ
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 h1
    exact (hmul l _).2.mono hHe
  intro N' hNN a r J A dp m hr hCe hR D₀ kr hD₀ hDX hkr hadm D hD hKD hDb Q hQD La Lb Oa Ob hLa hLb hOa hOb hPa
    hPb fa fb ma mb hfa hfb
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hs0 : 0 < Real.exp (-(K : ℝ)) := Real.exp_pos _
  have hsB : Real.exp (-(K : ℝ)) * Real.exp K = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs1 : Real.exp (-(K : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsD : 1 / D ≤ Real.exp (-(K : ℝ)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hKD
  have key := hmain hNN hr hCe hR hD₀ hkr hadm hD hs0 hsD hs1 hsB.le (Real.one_le_exp hK0) hQD hLa hLb hOa hOb
    (fun l P hP => hPa _ (hmemA l P hP)) (fun l P hP => hPb _ (hmemB l P hP)) ma mb hfa hfb K
  refine key.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (Births.mas_nonneg _ _) (Births.mas_nonneg _ _)))
  refine hbd hD₀ hDX (Finset.sum_nonneg fun l _ => by positivity) ?_ hD hDb
  calc ∑ l, ‖b l‖ * ((𝒯 l).card : ℝ) ≤ ∑ l, ‖b l‖ * (cnt : ℝ) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hcard l)) (norm_nonneg _)
    _ = (∑ l, ‖b l‖) * (cnt : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (p. 35): the error on one segment

The two low arguments are combinations of inherited lists of atoms, with coefficients depending on the use
interval.  Expanding both and using `pair_final` for every pair of low columns, below the deeper of the two
birth cells, `low_sum` gives the total error on a segment.

* `lab_sum`, `phys_lab` — a combination over the positions of a list is a sum over the labels available;
* `prs`, `ub`, `cpr`, `prod_lab` — the pairs of labels, their birth cell and coefficient;
* **`seg_error`** — the length-weighted error on one segment.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open scoped ComplexConjugate

noncomputable section

/-! ### Labels and positions -/

section Labels

variable {L : Bool → List Bool → List (ℝ → ℂ)} {Z Q : ℕ}

theorem suffix_pre (hin : ∀ t b u, L t u <+: L t (b :: u)) (t : Bool) {v : List Bool} :
    ∀ {u : List Bool}, v <:+ u → L t v <+: L t u
  | [], h => by rw [List.suffix_nil.1 h]
  | b :: u, h => by
    rcases List.suffix_cons_iff.1 h with rfl | h1
    · exact List.prefix_rfl
    · exact (suffix_pre hin t h1).trans (hin t b u)

open Classical in
/-- The labels available on the cell `c`. -/
def avl (L : Bool → List Bool → List (ℝ → ℂ)) (Z Q : ℕ) (c : List Bool) :
    Finset (Bool × List Bool × ℕ) := (labs L Z Q).filter fun q => q.2.1 <:+ c

theorem mem_avl {c : List Bool} {q : Bool × List Bool × ℕ} :
    q ∈ avl L Z Q c ↔ q ∈ labs L Z Q ∧ q.2.1 <:+ c := by
  unfold avl
  exact Finset.mem_filter

/-- **Positions and labels.** -/
theorem lab_sum (hin : ∀ t b u, L t u <+: L t (b :: u)) (hQ : ∀ t u, (L t u).length ≤ Q) {c : List Bool}
    (hc : c.length ≤ Z) (g : Bool × List Bool × ℕ → ℂ) :
    ∑ q ∈ avl L Z Q c, g q = ∑ j ∈ Finset.range (lst L c).length, g (lamT L c j) := by
  symm
  refine Finset.sum_bij (fun j _ => lamT L c j) (fun j hj => ?_) (fun j _ j' _ h => lamT_inj c h)
    (fun q hq => ?_) fun _ _ => rfl
  · obtain ⟨k1, k2, _⟩ := lamT_spec hin c (Finset.mem_range.1 hj)
    exact mem_avl.2 ⟨mem_labs.2 ⟨k1.length_le.trans hc, k2.1.trans_le (hQ _ _), k2⟩, k1⟩
  · obtain ⟨h1, h2⟩ := mem_avl.1 hq
    obtain ⟨t, v, j⟩ := q
    obtain ⟨i, hi, he⟩ := lamT_surj hin c h2 (mem_labs.1 h1).2.2
    exact ⟨i, Finset.mem_range.2 hi, he⟩

/-- The column of a label. -/
def colq (L : Bool → List Bool → List (ℝ → ℂ)) (q : Bool × List Bool × ℕ) : ℝ → ℂ :=
  (L q.1 q.2.1).getD q.2.2 0

/-- The position of a label in the list of the cell `c`. -/
def posq (L : Bool → List Bool → List (ℝ → ℂ)) (c : List Bool) (q : Bool × List Bool × ℕ) : ℕ :=
  if q.1 = true then q.2.2 else (L true c).length + q.2.2

theorem posq_lamT (c : List Bool) (j : ℕ) : posq L c (lamT L c j) = j := by
  by_cases h : j < (L true c).length
  · have e : lamT L c j = (true, bw (L true) j c, j) := if_pos h
    rw [e]
    exact if_pos rfl
  · have e : lamT L c j = (false, bw (L false) (j - (L true c).length) c, j - (L true c).length) :=
      if_neg h
    rw [e]
    refine (if_neg Bool.false_ne_true).trans ?_
    show (L true c).length + (j - (L true c).length) = j
    omega

theorem phys_lab (hin : ∀ t b u, L t u <+: L t (b :: u)) (hQ : ∀ t u, (L t u).length ≤ Q) {c : List Bool}
    (hc : c.length ≤ Z) (co : ℕ → ℂ) (y : ℝ) :
    LocalFit.phys (lst L c) co y = ∑ q ∈ avl L Z Q c, co (posq L c q) * colq L q y := by
  rw [lab_sum hin hQ hc fun q => co (posq L c q) * colq L q y]
  unfold LocalFit.phys
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [posq_lamT]
  unfold colq
  rw [(lamT_spec hin c (Finset.mem_range.1 hj)).2.2]
  rfl

/-- The column of an available label is in the list of the cell. -/
theorem colq_mem (hin : ∀ t b u, L t u <+: L t (b :: u)) {q : Bool × List Bool × ℕ}
    (hq : q ∈ labs L Z Q) {c : List Bool} (hc : q.2.1 <:+ c) : colq L q ∈ lst L c := by
  have h1 : colq L q ∈ L q.1 q.2.1 := getD_mem (mem_labs.1 hq).2.2.1
  have h2 : colq L q ∈ L q.1 c := (suffix_pre hin q.1 hc).subset h1
  unfold lst
  cases h : q.1 with
  | true =>
    rw [h] at h2
    exact List.mem_append_left _ h2
  | false =>
    rw [h] at h2
    exact List.mem_append_right _ h2

end Labels

/-! ### Pairs of labels -/

/-- Pairs of labels. -/
abbrev PL : Type := (Bool × List Bool × ℕ) × (Bool × List Bool × ℕ)

section Pairs

variable {L₁ L₂ : Bool → List Bool → List (ℝ → ℂ)} {Z Q : ℕ}

open Classical in
/-- Pairs of labels with nested birth cells. -/
def prs (L₁ L₂ : Bool → List Bool → List (ℝ → ℂ)) (Z Q : ℕ) : Finset PL :=
  (labs L₁ Z Q ×ˢ labs L₂ Z Q).filter fun p => p.1.2.1 <:+ p.2.2.1 ∨ p.2.2.1 <:+ p.1.2.1

/-- The deeper birth cell. -/
def ub (p : PL) : List Bool := if p.1.2.1.length ≤ p.2.2.1.length then p.2.2.1 else p.1.2.1

theorem mem_prs {p : PL} : p ∈ prs L₁ L₂ Z Q ↔
    (p.1 ∈ labs L₁ Z Q ∧ p.2 ∈ labs L₂ Z Q) ∧ (p.1.2.1 <:+ p.2.2.1 ∨ p.2.2.1 <:+ p.1.2.1) := by
  unfold prs
  rw [Finset.mem_filter, Finset.mem_product]

theorem ub_spec {p : PL} (h : p.1.2.1 <:+ p.2.2.1 ∨ p.2.2.1 <:+ p.1.2.1) :
    p.1.2.1 <:+ ub p ∧ p.2.2.1 <:+ ub p := by
  unfold ub
  split_ifs with h1
  · refine ⟨?_, List.suffix_rfl⟩
    rcases h with h | h
    · exact h
    · have h2 := h.eq_of_length (le_antisymm h.length_le h1)
      rw [h2]
  · refine ⟨List.suffix_rfl, ?_⟩
    rcases h with h | h
    · exact absurd h.length_le h1
    · exact h

theorem ub_of {p : PL} {c : List Bool} (h1 : p.1.2.1 <:+ c) (h2 : p.2.2.1 <:+ c) : ub p <:+ c := by
  unfold ub
  split_ifs
  · exact h2
  · exact h1

open Classical in
/-- The coefficient of a pair on the cell `c`. -/
def cpr (L₁ L₂ : Bool → List Bool → List (ℝ → ℂ)) (c : List Bool) (co₁ co₂ : ℕ → ℂ) (p : PL) : ℂ :=
  if p.1.2.1 <:+ c ∧ p.2.2.1 <:+ c then co₁ (posq L₁ c p.1) * co₂ (posq L₂ c p.2) else 0

theorem cpr_le {c : List Bool} {co₁ co₂ : ℕ → ℂ} (h1 : ∀ j, ‖co₁ j‖ ≤ 1) (h2 : ∀ j, ‖co₂ j‖ ≤ 1) (p : PL) :
    ‖cpr L₁ L₂ c co₁ co₂ p‖ ≤ 1 := by
  unfold cpr
  split_ifs
  · rw [norm_mul]
    exact mul_le_one₀ (h1 _) (norm_nonneg _) (h2 _)
  · rw [norm_zero]
    exact zero_le_one

theorem cpr_zero {c : List Bool} {co₁ co₂ : ℕ → ℂ} {p : PL} (h : ¬ ub p <:+ c) :
    cpr L₁ L₂ c co₁ co₂ p = 0 := if_neg fun h1 => h (ub_of h1.1 h1.2)

/-- **The product of two low combinations.** -/
theorem prod_lab (h1 : ∀ t b u, L₁ t u <+: L₁ t (b :: u)) (h2 : ∀ t b u, L₂ t u <+: L₂ t (b :: u))
    (q1 : ∀ t u, (L₁ t u).length ≤ Q) (q2 : ∀ t u, (L₂ t u).length ≤ Q) {c : List Bool}
    (hc : c.length ≤ Z) (co₁ co₂ : ℕ → ℂ) (y y' : ℝ) :
    LocalFit.phys (lst L₁ c) co₁ y * LocalFit.phys (lst L₂ c) co₂ y' =
      ∑ p ∈ prs L₁ L₂ Z Q, cpr L₁ L₂ c co₁ co₂ p * (colq L₁ p.1 y * colq L₂ p.2 y') := by
  classical
  have hsub : avl L₁ Z Q c ×ˢ avl L₂ Z Q c ⊆ prs L₁ L₂ Z Q := by
    intro p hp
    obtain ⟨k1, k2⟩ := Finset.mem_product.1 hp
    obtain ⟨a1, a2⟩ := mem_avl.1 k1
    obtain ⟨b1, b2⟩ := mem_avl.1 k2
    exact mem_prs.2 ⟨⟨a1, b1⟩, List.suffix_or_suffix_of_suffix a2 b2⟩
  rw [phys_lab h1 q1 hc, phys_lab h2 q2 hc, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_congr rfl fun p hp => ?_).trans (Finset.sum_subset hsub fun p hp hn => ?_)
  · obtain ⟨k1, k2⟩ := Finset.mem_product.1 hp
    have e : cpr L₁ L₂ c co₁ co₂ p = co₁ (posq L₁ c p.1) * co₂ (posq L₂ c p.2) :=
      if_pos ⟨(mem_avl.1 k1).2, (mem_avl.1 k2).2⟩
    rw [e]
    ring
  · have e : cpr L₁ L₂ c co₁ co₂ p = 0 := by
      refine if_neg fun h => hn ?_
      have h3 := (mem_prs.1 hp).1
      exact Finset.mem_product.2 ⟨mem_avl.2 ⟨h3.1, h.1⟩, mem_avl.2 ⟨h3.2, h.2⟩⟩
    rw [e, zero_mul]

/-- At most `(2Q)²` pairs are born above a point. -/
theorem prs_mult {a r : ℝ} (hr : 0 < r) (h1 : ∀ t b u, L₁ t u <+: L₁ t (b :: u))
    (h2 : ∀ t b u, L₂ t u <+: L₂ t (b :: u)) (x : ℝ) :
    ∑ p ∈ prs L₁ L₂ Z Q, (CC a r (ub p)).indicator (fun _ => (1 : ℝ)) x ≤ (2 * (Q : ℝ)) ^ 2 := by
  classical
  have e : ∑ p ∈ prs L₁ L₂ Z Q, (CC a r (ub p)).indicator (fun _ => (1 : ℝ)) x =
      (((prs L₁ L₂ Z Q).filter fun p => x ∈ CC a r (ub p)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : x ∈ CC a r (ub p)
    · rw [Set.indicator_of_mem h, if_pos h, Nat.cast_one]
    · rw [Set.indicator_of_notMem h, if_neg h, Nat.cast_zero]
  rw [e]
  set T : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ Finset.range Q with hT
  have h3 : ((prs L₁ L₂ Z Q).filter fun p => x ∈ CC a r (ub p)).card ≤ (T ×ˢ T).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => ((p.1.1, p.1.2.2), (p.2.1, p.2.2.2))) (fun p hp => ?_) ?_
    · have h4 := (mem_prs.1 (Finset.mem_filter.1 hp).1).1
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (mem_labs.1 h4.1).2.1⟩, Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_range.2 (mem_labs.1 h4.2).2.1⟩⟩)
    · intro p hp p' hp' hpp
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hp
      obtain ⟨k1', k2'⟩ := Finset.mem_filter.1 hp'
      obtain ⟨⟨a1, a2⟩, a3⟩ := mem_prs.1 k1
      obtain ⟨⟨a1', a2'⟩, a3'⟩ := mem_prs.1 k1'
      have b1 := ub_spec a3
      have b2 := ub_spec a3'
      have one : ∀ {L : Bool → List Bool → List (ℝ → ℂ)} (_ : ∀ t b u, L t u <+: L t (b :: u))
          {q q' : Bool × List Bool × ℕ}, q ∈ labs L Z Q → q' ∈ labs L Z Q → x ∈ CC a r q.2.1 →
          x ∈ CC a r q'.2.1 → q.1 = q'.1 → q.2.2 = q'.2.2 → q = q' := by
        intro L hL q q' c1 c2 c3 c4 c5 c6
        have d1 := (mem_labs.1 c1).2.2
        have d2 := (mem_labs.1 c2).2.2
        rw [← c5, ← c6] at d2
        exact Prod.ext c5 (Prod.ext (birth_inj hr (hL q.1) c3 c4 d1 d2) c6)
      have e1 : (p.1.1, p.1.2.2) = (p'.1.1, p'.1.2.2) := congrArg Prod.fst hpp
      have e2 : (p.2.1, p.2.2.2) = (p'.2.1, p'.2.2.2) := congrArg Prod.snd hpp
      exact Prod.ext
        (one h1 a1 a1' (cc_suffix hr b1.1 k2) (cc_suffix hr b2.1 k2') (Prod.ext_iff.1 e1).1
          (Prod.ext_iff.1 e1).2)
        (one h2 a2 a2' (cc_suffix hr b1.2 k2) (cc_suffix hr b2.2 k2') (Prod.ext_iff.1 e2).1
          (Prod.ext_iff.1 e2).2)
  have h4 : (T ×ˢ T).card = (2 * Q) ^ 2 := by
    rw [Finset.card_product, hT, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_range, sq]
  rw [h4] at h3
  exact_mod_cast h3

end Pairs

/-! ### Inputs on an interval -/

variable {a r : ℝ}

/-- The delayed approximants are bounded. -/
theorem dlL_bdd {f : ℝ → ℂ} {L : Bool → List Bool → List (ℝ → ℂ)} {B : ℝ} {Q : ℕ} (hB : 1 ≤ B)
    (hL : Lists L B Q) (K : ℕ) (c : List Bool) : ∃ C : ℝ, ∀ y, ‖dlL a r f L K c y‖ ≤ C := by
  have h1 : ∀ v : List Bool, ∀ ψ ∈ lst L (v ++ c), ψ ∈ ColB B := by
    intro v ψ hψ
    rcases List.mem_append.1 hψ with h | h
    · exact hL.pre _ ψ h
    · exact colB_mono hB (hL.ext _ ψ h)
  refine ⟨∑ v ∈ TreeFit.lev K, (lst L (v ++ c)).length *
    ((∑ j ∈ Finset.range (lst L (v ++ c)).length, ‖cf a r f (v ++ c) (lst L (v ++ c)) j‖) * B),
      fun y => ?_⟩
  show ‖∑ v ∈ TreeFit.lev K, (CC a r (v ++ c)).indicator
    (LocalFit.phys (lst L (v ++ c)) (cf a r f (v ++ c) (lst L (v ++ c)))) y‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (norm_indicator_le_norm_self _ _).trans ?_
  exact phys_sup (h1 v) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun j hj => Finset.single_le_sum
      (f := fun j => ‖cf a r f (v ++ c) (lst L (v ++ c)) j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hj)) _

/-- The kernel vanishes off the interval. -/
theorem sk_supp {a₀ r₀ c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a₀ r₀ c D w) (hr : 0 < r₀) (hc : 0 < c)
    (V : ℝ → ℝ → ℂ) : ∀ x t, w x t * V x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Cl a₀ r₀ := by
  intro x t h j
  have h1 := hw.supp x t (left_ne_zero_of_mul h) j
  have := mul_pos hc hr
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The expansion of the form over pairs of low columns, for inputs which are square integrable on the
interval only. -/
theorem form_exp {𝒱 : Type*} (S : Finset 𝒱) (c₁ : 𝒱 → ℂ) (φ₁ φ₂ : 𝒱 → ℝ → ℂ) {a₀ r₀ c D : ℝ}
    {w : ℝ → ℝ → ℂ} (hw : SK a₀ r₀ c D w) (hr : 0 < r₀) (hc : 0 < c) (i₁ i₂ : Fin 4)
    (hK : ∀ v ∈ S, ∃ E : ℝ, Ker a₀ r₀ E fun x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) {i j : Fin 4} (hij : i ≠ j) {f g : ℝ → ℂ} (mf : Measurable f)
    (mg : Measurable g) (hf : MemLp ((Cl a₀ r₀).indicator f) 2 (volume : Measure ℝ))
    (hg : MemLp ((Cl a₀ r₀).indicator g) 2 (volume : Measure ℝ)) :
    LocalForm.HI r₀ (fun x t => w x t * ∑ v ∈ S, c₁ v * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) (two i j f g) =
    ∑ v ∈ S, c₁ v * LocalForm.HI r₀ (fun x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) (two i j f g) := by
  classical
  have hm : MeasurableSet (Cl a₀ r₀) := measurableSet_Ioo
  have hE : ∀ v, ∃ E : ℝ, v ∈ S → Ker a₀ r₀ E fun x t => w x t * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂ v (x + ((i₂ : ℕ) : ℝ) * t)) := by
    intro v
    by_cases h : v ∈ S
    · obtain ⟨E, h1⟩ := hK v h
      exact ⟨E, fun _ => h1⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose E hE using hE
  rw [form_cut (sk_supp hw hr hc fun x t => ∑ v ∈ S, c₁ v * (φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
    φ₂ v (x + ((i₂ : ℕ) : ℝ) * t))) hij f g]
  rw [form_low S c₁ φ₁ φ₂ i₁ i₂ hE hij (mf.indicator hm) (mg.indicator hm) hf hg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← form_cut (sk_supp hw hr hc fun x t => φ₁ v (x + ((i₁ : ℕ) : ℝ) * t) *
    φ₂ v (x + ((i₂ : ℕ) : ℝ) * t)) hij f g]

/-! ### One segment -/

/-- **The error on one segment** (Proposition 5.6).  For every pair of low columns there are two lists `RA`,
`RB` of at most `e^{K₀}` multipliers.  Suppose that on every cell the lists of the high positions contain the
predictor columns of all pairs of low columns on this cell.  Then the length-weighted error of replacing both
high arguments of (9) is at most `(2Q₀)² e^{-X}` times their masses; `Q₀` bounds the number of low columns. -/
theorem seg_error {κ : Type*} [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) (c₀ : ℕ) : ∃ (e : ℕ) (X₀ : ℝ), 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ K : ℕ, (K : ℝ) ≤ X ^ e ∧ X ≤ K ∧
      ∀ {H : ℕ}, Real.log H ≤ X → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ RA RB : (ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ),
        (∀ f₁ f₂, (∀ ψ ∈ RA f₁ f₂, MultA g (eHt K) ψ) ∧ (∀ ψ ∈ RB f₁ f₂, MultA g (eHt K) ψ) ∧
          ((RA f₁ f₂).length : ℝ) ≤ Real.exp K ∧ ((RB f₁ f₂).length : ℝ) ≤ Real.exp K) ∧
      ∀ {N' : Finset ℤ}, N' ⊆ N →
      ∀ {a r : ℝ} {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < r →
      Cells a r N' J q A dp m → InRoot N' J dp m →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ → D₀ ≤ Real.exp X →
      (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
      ∀ {D : ℝ}, 2 ≤ D → Real.exp K ≤ D → D ≤ 2 * Real.exp ((K : ℝ) ^ (c₀ + 1)) →
      ∀ {Q : ℕ}, 2 * (Q : ℝ) ≤ D → ∀ {La Lb Oa Ob : Bool → List Bool → List (ℝ → ℂ)},
      Lists La (Real.exp K) Q → Lists Lb (Real.exp K) Q → Lists Oa (Real.exp K) Q →
      Lists Ob (Real.exp K) Q →
      -- the low columns
      ∀ {Q₀ : ℕ} {L₁ L₂ : Bool → List Bool → List (ℝ → ℂ)}, (∀ t b u, L₁ t u <+: L₁ t (b :: u)) →
      (∀ t b u, L₂ t u <+: L₂ t (b :: u)) → (∀ t u, (L₁ t u).length ≤ Q₀) →
      (∀ t u, (L₂ t u).length ≤ Q₀) → (∀ u, ∀ φ ∈ lst L₁ u, φ ∈ LowCol g H) →
      (∀ u, ∀ φ ∈ lst L₂ u, φ ∈ LowCol g H) →
      -- the predictors
      (∀ u, ∀ f₁ ∈ lst L₁ u, ∀ f₂ ∈ lst L₂ u, ∀ ψ ∈ RA f₁ f₂,
        prd (Real.exp (-(K : ℝ))) ψ ∈ La true u) →
      (∀ u, ∀ f₁ ∈ lst L₁ u, ∀ f₂ ∈ lst L₂ u, ∀ ψ ∈ RB f₁ f₂,
        prd (Real.exp (-(K : ℝ))) ψ ∈ Lb true u) →
      ∀ {co₁ co₂ : List Bool → ℕ → ℂ}, (∀ u j, ‖co₁ u j‖ ≤ 1) → (∀ u j, ‖co₂ u j‖ ≤ 1) →
      ∀ {fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) →
        ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (LocalFit.phys (lst L₁ (wd (dp n) (m n k))) (co₁ (wd (dp n) (m n k)))
                  (x + ((i₁ : ℕ) : ℝ) * t) *
                LocalFit.phys (lst L₂ (wd (dp n) (m n k))) (co₂ (wd (dp n) (m n k)))
                  (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => fa y - dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => fb y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y) -
          LocalForm.HI (q n) (fun x t => kr n k x t *
              (LocalFit.phys (lst L₁ (wd (dp n) (m n k))) (co₁ (wd (dp n) (m n k)))
                  (x + ((i₁ : ℕ) : ℝ) * t) *
                LocalFit.phys (lst L₂ (wd (dp n) (m n k))) (co₂ (wd (dp n) (m n k)))
                  (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => dlL a r fa La K (wd (dp n) (m n k)) y -
                dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => dlL a r fb Lb K (wd (dp n) (m n k)) y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y)‖ ≤
          (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-X) *
            (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb) := by
  classical
  obtain ⟨e, X₀, hX₀, hfin⟩ := pair_final (κ := κ) hg hc hc2 c₀
  refine ⟨e, X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨K, hKe, hXK, hpr⟩ := hfin X hX
  refine ⟨K, hKe, hXK, ?_⟩
  intro H hH i₁ i₂ i j hij N q hq0 hq
  have hex : ∀ f₁ f₂ : ℝ → ℂ, ∃ P : List (ℝ → ℂ) × List (ℝ → ℂ), (∀ ψ ∈ P.1, MultA g (eHt K) ψ) ∧
      (∀ ψ ∈ P.2, MultA g (eHt K) ψ) ∧ (P.1.length : ℝ) ≤ Real.exp K ∧ (P.2.length : ℝ) ≤ Real.exp K ∧
      (f₁ ∈ LowCol g H → f₂ ∈ LowCol g H →
      ∀ {N' : Finset ℤ}, N' ⊆ N →
      ∀ {a r : ℝ} {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < r →
      Cells a r N' J q A dp m → InRoot N' J dp m →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ → D₀ ≤ Real.exp X →
      (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
      ∀ {D : ℝ}, 2 ≤ D → Real.exp K ≤ D → D ≤ 2 * Real.exp ((K : ℝ) ^ (c₀ + 1)) →
      ∀ {Q : ℕ}, 2 * (Q : ℝ) ≤ D → ∀ {La Lb Oa Ob : Bool → List Bool → List (ℝ → ℂ)},
      Lists La (Real.exp K) Q → Lists Lb (Real.exp K) Q → Lists Oa (Real.exp K) Q →
      Lists Ob (Real.exp K) Q →
      (∀ ψ ∈ P.1, prd (Real.exp (-(K : ℝ))) ψ ∈ La true []) →
      (∀ ψ ∈ P.2, prd (Real.exp (-(K : ℝ))) ψ ∈ Lb true []) →
      ∀ {fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) →
        ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (f₁ (x + ((i₁ : ℕ) : ℝ) * t) * f₂ (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => fa y - dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => fb y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y) -
          LocalForm.HI (q n) (fun x t => kr n k x t *
              (f₁ (x + ((i₁ : ℕ) : ℝ) * t) * f₂ (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => dlL a r fa La K (wd (dp n) (m n k)) y -
                dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
              fun y => dlL a r fb Lb K (wd (dp n) (m n k)) y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y)‖ ≤
          Real.exp (-X) * (Births.mas volume (Ro a r) fa * Births.mas volume (Ro a r) fb)) := by
    intro f₁ f₂
    by_cases h : f₁ ∈ LowCol g H ∧ f₂ ∈ LowCol g H
    · obtain ⟨RA, RB, h1, h2, h3, h4, h5⟩ := hpr hH h.1 h.2 i₁ i₂ hij (N := N) hq0 hq
      exact ⟨(RA, RB), h1, h2, h3, h4, fun _ _ => h5⟩
    · refine ⟨([], []), fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        ?_, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      · show ((0 : ℕ) : ℝ) ≤ _
        rw [Nat.cast_zero]
        exact (Real.exp_pos _).le
      · show ((0 : ℕ) : ℝ) ≤ _
        rw [Nat.cast_zero]
        exact (Real.exp_pos _).le
  choose P hP1 hP2 hP3 hP4 hP5 using hex
  refine ⟨fun f₁ f₂ => (P f₁ f₂).1, fun f₁ f₂ => (P f₁ f₂).2,
    fun f₁ f₂ => ⟨hP1 f₁ f₂, hP2 f₁ f₂, hP3 f₁ f₂, hP4 f₁ f₂⟩, ?_⟩
  intro N' hNN a r J A dp m hr hCe hR D₀ kr hD₀ hDX hkr hadm D hD hKD hDb Q hQD La Lb Oa Ob hLa hLb hOa
    hOb Q₀ L₁ L₂ in₁ in₂ q₁ q₂ lo₁ lo₂ prA prB co₁ co₂ hco₁ hco₂ fa fb ma mb hfa hfb
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  set Z := N'.sup dp with hZ
  set c' : ℤ → κ → List Bool := fun n k => wd (dp n) (m n k) with hc'
  have hcl : ∀ n ∈ N', ∀ k, (c' n k).length ≤ Z := fun n hn k => by
    show (wd (dp n) (m n k)).length ≤ Z
    rw [wd_length]
    exact Finset.le_sup (f := dp) hn
  -- the inputs
  set U₀ : ℤ → κ → ℝ → ℂ := fun n k y => fa y - dlL a r fa Oa 0 (c' n k) y with hU₀
  set V₀ : ℤ → κ → ℝ → ℂ := fun n k y => fb y - dlL a r fb Ob 0 (c' n k) y with hV₀
  set U₁ : ℤ → κ → ℝ → ℂ := fun n k y => dlL a r fa La K (c' n k) y - dlL a r fa Oa 0 (c' n k) y with hU₁
  set V₁ : ℤ → κ → ℝ → ℂ := fun n k y => dlL a r fb Lb K (c' n k) y - dlL a r fb Ob 0 (c' n k) y with hV₁
  have hbm : ∀ {f : ℝ → ℂ} {L : Bool → List Bool → List (ℝ → ℂ)}, Lists L (Real.exp K) Q →
      ∀ (K' : ℕ) (u : List Bool), MemLp (dlL a r f L K' u) 2 ((volume : Measure ℝ).restrict (Ro a r)) := by
    intro f L hL K' u
    obtain ⟨C, hC⟩ := dlL_bdd (a := a) (r := r) (f := f) hK1 hL K' u
    exact MemLp.of_bound (dlL_meas hL.meas u).aestronglyMeasurable C (ae_of_all _ hC)
  have hcut : ∀ n ∈ N', ∀ k ∈ J n, ∀ {f : ℝ → ℂ}, MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp ((Cl (A n k) (q n)).indicator f) 2 (volume : Measure ℝ) := by
    intro n hn k hk f hf
    have hm : MeasurableSet (Cl (A n k) (q n)) := measurableSet_Ioo
    refine (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (hf.mono_measure (Measure.restrict_mono ?_ le_rfl))
    exact fun y hy => (cell_root hr hCe hR hn hk hy).1
  have mU₀ : ∀ n k, Measurable (U₀ n k) := fun n k => ma.sub (dlL_meas hOa.meas _)
  have mV₀ : ∀ n k, Measurable (V₀ n k) := fun n k => mb.sub (dlL_meas hOb.meas _)
  have mU₁ : ∀ n k, Measurable (U₁ n k) := fun n k => (dlL_meas hLa.meas _).sub (dlL_meas hOa.meas _)
  have mV₁ : ∀ n k, Measurable (V₁ n k) := fun n k => (dlL_meas hLb.meas _).sub (dlL_meas hOb.meas _)
  have lU₀ : ∀ n k, MemLp (U₀ n k) 2 ((volume : Measure ℝ).restrict (Ro a r)) := fun n k =>
    hfa.sub (hbm hOa 0 _)
  have lV₀ : ∀ n k, MemLp (V₀ n k) 2 ((volume : Measure ℝ).restrict (Ro a r)) := fun n k =>
    hfb.sub (hbm hOb 0 _)
  have lU₁ : ∀ n k, MemLp (U₁ n k) 2 ((volume : Measure ℝ).restrict (Ro a r)) := fun n k =>
    (hbm hLa K _).sub (hbm hOa 0 _)
  have lV₁ : ∀ n k, MemLp (V₁ n k) 2 ((volume : Measure ℝ).restrict (Ro a r)) := fun n k =>
    (hbm hLb K _).sub (hbm hOb 0 _)
  -- the pairs
  set S := prs L₁ L₂ Z Q₀ with hS
  set G : PL → ℤ → κ → (ℝ → ℂ) → (ℝ → ℂ) → ℂ := fun p n k U V => LocalForm.HI (q n)
    (fun x t => kr n k x t * (colq L₁ p.1 (x + ((i₁ : ℕ) : ℝ) * t) *
      colq L₂ p.2 (x + ((i₂ : ℕ) : ℝ) * t))) (two i j U V) with hG
  have hlow₁ : ∀ p ∈ S, colq L₁ p.1 ∈ lst L₁ (ub p) ∧ colq L₂ p.2 ∈ lst L₂ (ub p) := by
    intro p hp
    obtain ⟨⟨a1, a2⟩, a3⟩ := mem_prs.1 hp
    obtain ⟨b1, b2⟩ := ub_spec a3
    exact ⟨colq_mem in₁ a1 b1, colq_mem in₂ a2 b2⟩
  have hker : ∀ n k, ∀ p ∈ S, ∃ E : ℝ, Ker (A n k) (q n) E fun x t => kr n k x t *
      (colq L₁ p.1 (x + ((i₁ : ℕ) : ℝ) * t) * colq L₂ p.2 (x + ((i₂ : ℕ) : ℝ) * t)) := by
    intro n k p hp
    obtain ⟨n₁, φ₁, _, h1, e1⟩ := lo₁ _ _ (hlow₁ p hp).1
    obtain ⟨n₂, φ₂, _, h2, e2⟩ := lo₂ _ _ (hlow₁ p hp).2
    rw [e1, e2]
    exact pair_ker h1 h2 (hkr n k) (hq0 n) hc i₁ i₂
  -- the expansion of a form
  have hexp : ∀ n ∈ N', ∀ k ∈ J n, ∀ {U V : ℝ → ℂ}, Measurable U → Measurable V →
      MemLp U 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp V 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      LocalForm.HI (q n) (fun x t => kr n k x t *
        (LocalFit.phys (lst L₁ (c' n k)) (co₁ (c' n k)) (x + ((i₁ : ℕ) : ℝ) * t) *
          LocalFit.phys (lst L₂ (c' n k)) (co₂ (c' n k)) (x + ((i₂ : ℕ) : ℝ) * t))) (two i j U V) =
        ∑ p ∈ S, cpr L₁ L₂ (c' n k) (co₁ (c' n k)) (co₂ (c' n k)) p * G p n k U V := by
    intro n hn k hk U V mU mV lU lV
    have e1 : (fun x t => kr n k x t *
        (LocalFit.phys (lst L₁ (c' n k)) (co₁ (c' n k)) (x + ((i₁ : ℕ) : ℝ) * t) *
          LocalFit.phys (lst L₂ (c' n k)) (co₂ (c' n k)) (x + ((i₂ : ℕ) : ℝ) * t))) =
        fun x t => kr n k x t * ∑ p ∈ S, cpr L₁ L₂ (c' n k) (co₁ (c' n k)) (co₂ (c' n k)) p *
          (colq L₁ p.1 (x + ((i₁ : ℕ) : ℝ) * t) * colq L₂ p.2 (x + ((i₂ : ℕ) : ℝ) * t)) := by
      funext x t
      rw [prod_lab in₁ in₂ q₁ q₂ (hcl n hn k)]
    refine (congrArg (fun W => LocalForm.HI (q n) W (two i j U V)) e1).trans ?_
    exact form_exp S (cpr L₁ L₂ (c' n k) (co₁ (c' n k)) (co₂ (c' n k))) (fun p => colq L₁ p.1)
      (fun p => colq L₂ p.2) (hkr n k) (hq0 n) hc i₁ i₂ (hker n k) hij mU mV (hcut n hn k hk lU)
      (hcut n hn k hk lV)
  -- the error of one pair, below its birth cell
  set Δ : PL → ℤ → κ → ℂ := fun p n k => G p n k (U₀ n k) (V₀ n k) - G p n k (U₁ n k) (V₁ n k) with hΔ
  have hone : ∀ p ∈ S, ∑ n ∈ Ns N' dp (ub p), ∑ k ∈ Js J dp m (ub p) n, q n * ‖Δ p n k‖ ≤
      Real.exp (-X) * (Births.mas volume (CC a r (ub p)) fa * Births.mas volume (CC a r (ub p)) fb) := by
    intro p hp
    obtain ⟨l1, l2⟩ := hlow₁ p hp
    have hsub : Ns N' dp (ub p) ⊆ N' := Finset.filter_subset _ _
    have hroot : Ro (ca a r (ub p)) (cr r (ub p)) ⊆ Ro a r := cc_sub_root hr (ub p)
    have h := hP5 (colq L₁ p.1) (colq L₂ p.2) (lo₁ _ _ l1) (lo₂ _ _ l2) (hsub.trans hNN)
      (cr_pos hr (ub p)) (cells_sub hCe (ub p)) (root_sub hR (ub p)) hD₀ hDX hkr hadm hD hKD hDb hQD
      (hLa.sub (ub p)) (hLb.sub (ub p)) (hOa.sub (ub p)) (hOb.sub (ub p))
      (fun ψ hψ => prA (ub p) _ l1 _ l2 ψ hψ) (fun ψ hψ => prB (ub p) _ l1 _ l2 ψ hψ) ma mb
      (hfa.mono_measure (Measure.restrict_mono hroot le_rfl))
      (hfb.mono_measure (Measure.restrict_mono hroot le_rfl))
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    have e1 := (wd_sub hR hn hk).1
    have e2 : ∀ (f : ℝ → ℂ) (L : Bool → List Bool → List (ℝ → ℂ)) (K' : ℕ),
        dlL (ca a r (ub p)) (cr r (ub p)) f (Lsub L (ub p)) K'
          (wd (ds dp (ub p) n) (ms dp m (ub p) n k)) = dlL a r f L K' (c' n k) := by
      intro f L K'
      rw [dlL_sub]
      exact congrArg (dlL a r f L K') e1.symm
    first
      | (rw [e2 fa Oa 0, e2 fb Ob 0, e2 fa La K, e2 fb Lb K]; done)
      | (rw [e2 fa Oa 0, e2 fb Ob 0, e2 fa La K, e2 fb Lb K]; rfl)
  -- the sum over all pairs
  have hint : ∀ {f : ℝ → ℂ}, MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      IntegrableOn (fun x => ‖f x‖ ^ 2) (Ro a r) volume := fun hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hsum := low_sum S ub hr hq0 hR (Δ := Δ)
    (co := fun p n k => cpr L₁ L₂ (c' n k) (co₁ (c' n k)) (co₂ (c' n k)) p) zero_le_one
    (Real.exp_pos (-X)).le (sq_nonneg (2 * (Q₀ : ℝ))) (fun p _ n k => cpr_le (hco₁ _) (hco₂ _) p)
    (fun p _ n _ k _ h => cpr_zero h) hone (fun x _ => prs_mult hr in₁ in₂ x) (hint hfa) (hint hfb)
  refine le_trans (le_of_eq ?_) (hsum.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    have x1 := hexp n hn k hk (mU₀ n k) (mV₀ n k) (lU₀ n k) (lV₀ n k)
    have x2 := hexp n hn k hk (mU₁ n k) (mV₁ n k) (lU₁ n k) (lV₁ n k)
    refine congrArg (fun z : ℂ => q n * ‖z‖) ?_
    refine (congrArg₂ (fun p s : ℂ => p - s) x1 x2).trans ?_
    show _ - _ = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  · ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 (pp. 35–36): truncating the two high positions

The root here is the root of a common segment of the older lists, continued by inheritance.  The predictor
columns of all pairs of low columns are accumulated in lists `pa`, `pb`; on top of them `delayed_fits` gives
the extra columns, first in position `a` and then, with a precision which defeats the supremum bound of the
first approximant, in position `b`.  The cells at which one of the two constructions restarts are the roots of
the new segments; on each of them `seg_error` applies, and their total length is at most `3r`.

* `sr`, `Gs` — the segment root of a cell and the cells of a segment;
* `dly_sub`, `seg_lists` — the lists of a segment give the delayed approximants of the construction;
* `mas_cell` — the mass of a normalized input on a cell;
* `numerics` — the accuracy order;
* **`prop_5_6`** — the statement.  The pair estimates for the new arguments follow from it by
  `prop_5_6_pairs`, whose hypotheses on the accuracies are among the conclusions.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open VonNeumann (T16 hm)
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ### Segments -/

open Classical in
/-- The segment root of a cell. -/
def sr (Rs : Set (List Bool)) : List Bool → List Bool
  | [] => []
  | b :: w => if b :: w ∈ Rs then b :: w else sr Rs w

section Segments

variable {Rs T : Set (List Bool)}

theorem sr_suffix : ∀ c : List Bool, sr Rs c <:+ c
  | [] => List.suffix_rfl
  | b :: w => by
    by_cases h : b :: w ∈ Rs
    · have e : sr Rs (b :: w) = b :: w := if_pos h
      rw [e]
    · have e : sr Rs (b :: w) = sr Rs w := if_neg h
      rw [e]
      exact (sr_suffix w).trans (List.suffix_cons b w)

theorem sr_mem : ∀ c : List Bool, sr Rs c = [] ∨ sr Rs c ∈ Rs
  | [] => Or.inl rfl
  | b :: w => by
    by_cases h : b :: w ∈ Rs
    · have e : sr Rs (b :: w) = b :: w := if_pos h
      rw [e]
      exact Or.inr h
    · have e : sr Rs (b :: w) = sr Rs w := if_neg h
      rw [e]
      exact sr_mem w

/-- The cells of the segment with root `v`, relative to `v`. -/
def Gs (Rs T : Set (List Bool)) (v : List Bool) : Set (List Bool) :=
  {w | sr Rs (w ++ v) = v ∧ w ++ v ∈ T}

theorem gs_step {v w : List Bool} {b : Bool} (h : b :: w ∈ Gs Rs T v) :
    b :: (w ++ v) ∉ Rs ∧ sr Rs (w ++ v) = v := by
  have h1 : sr Rs (b :: (w ++ v)) = v := h.1
  have h2 : b :: (w ++ v) ∉ Rs := by
    intro h3
    have e : sr Rs (b :: (w ++ v)) = b :: (w ++ v) := if_pos h3
    rw [e] at h1
    have h4 := congrArg List.length h1
    rw [List.length_cons, List.length_append] at h4
    omega
  have e : sr Rs (b :: (w ++ v)) = sr Rs (w ++ v) := if_neg h2
  exact ⟨h2, e.symm.trans h1⟩

theorem gs_parent (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) (v : List Bool) {b : Bool}
    {w : List Bool} (h : b :: w ∈ Gs Rs T v) : w ∈ Gs Rs T v :=
  ⟨(gs_step h).2, hT (show b :: (w ++ v) ∈ T from h.2)⟩

theorem suffix_mem (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {v : List Bool} :
    ∀ {c : List Bool}, v <:+ c → c ∈ T → v ∈ T
  | [], h, hc => by
    rw [List.suffix_nil.1 h]
    exact hc
  | b :: w, h, hc => by
    rcases List.suffix_cons_iff.1 h with rfl | h1
    · exact hc
    · exact suffix_mem hT h1 (hT hc)

end Segments

/-! ### The lists of a segment -/

variable {a r : ℝ} {f : ℝ → ℂ} {K : ℕ}

theorem dly_sub (pre : List Bool → List (ℝ → ℂ)) (l : List (ℝ → ℂ)) (u v : List Bool) :
    dly (ca a r u) (cr r u) f (fun w => pre (w ++ u)) K l v = dly a r f pre K l (v ++ u) := by
  funext y
  refine Finset.sum_congr rfl fun v' _ => ?_
  have e1 : lphys (ca a r u) (cr r u) f (fun w => pre (w ++ u)) l (v' ++ v) =
      lphys a r f pre l (v' ++ (v ++ u)) := by
    unfold lphys cf
    simp only [ca_app, cr_app, List.append_assoc]
  rw [e1, cc_app, List.append_assoc]

/-- The lists of the segment with root `v`: predictors, and the extra columns `col`, continued below the
segment and delayed by `K` generations. -/
def segL (Rs T : Set (List Bool)) (pre col : List Bool → List (ℝ → ℂ)) (K : ℕ) (v : List Bool) :
    Bool → List Bool → List (ℝ → ℂ)
  | true => fun w => pre (w ++ v)
  | false => shf K (frz (Gs Rs T v) fun w => col (w ++ v))

section SegLists

variable {Rs T : Set (List Bool)} {pre col : List Bool → List (ℝ → ℂ)} {B : ℝ} {Q : ℕ}

theorem seg_lists (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T)
    (hpre : ∀ u, ∀ φ ∈ pre u, φ ∈ ColB B) (hin : ∀ b u, pre u <+: pre (b :: u))
    (hpn : ∀ u, (pre u).length ≤ Q)
    (hcin : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → b :: w ∉ Rs → col w <+: col (b :: w))
    (hcol : ∀ w ∈ T, ∀ φ ∈ col w, φ ∈ Col) (hcn : ∀ w ∈ T, (col w).length ≤ Q) {v : List Bool}
    (hv : v ∈ T) : Lists (segL Rs T pre col K v) B Q where
  inh := fun t b u => match t with
    | true => hin b (u ++ v)
    | false => shf_inh (fun b w => frz_inh (gs_parent hT v)
        (fun {b w} h => hcin (show b :: (w ++ v) ∈ T from h.2) (gs_step h).1) b w) b u
  pre := fun u => hpre (u ++ v)
  ext := fun u => shf_prop (p := fun l => ∀ φ ∈ l, φ ∈ Col) (fun _ h => absurd h List.not_mem_nil)
    (frz_prop (G := Gs Rs T v) (p := fun l => ∀ φ ∈ l, φ ∈ Col) (hcol v hv) fun w hw => hcol _ hw.2) u
  num := fun t u => match t with
    | true => hpn (u ++ v)
    | false => shf_prop (p := fun l => l.length ≤ Q) (Nat.zero_le _)
        (frz_prop (G := Gs Rs T v) (p := fun l => l.length ≤ Q) (hcn v hv) fun w hw => hcn _ hw.2) u

/-- **On the cells of the segment** the lists give the delayed approximants of the construction. -/
theorem seg_dly {v w : List Bool} (hw : w ∈ Gs Rs T v) :
    dlL (ca a r v) (cr r v) f (segL Rs T pre col K v) K w = dly a r f pre K (col (w ++ v)) (w ++ v) := by
  rw [← dly_sub]
  refine dlL_dly (L := segL Rs T pre col K v) fun v' hv' => ?_
  show shf K (frz (Gs Rs T v) fun w => col (w ++ v)) (v' ++ w) = col (w ++ v)
  rw [shf_app (TreeFit.mem_lev.1 hv'), frz_on hw]

end SegLists

/-! ### Masses -/

/-- **The mass of a normalized input on a cell.** -/
theorem mas_cell (hr : 0 < r) {u : List Bool} (h : eLpNorm (nw a r u f) 2 Decomposition.ν0 ≤ 1) :
    Births.mas volume (CC a r u) f ≤ Real.sqrt (cr r u) := by
  have hp := cr_pos hr u
  refine Real.sqrt_le_sqrt ?_
  have h1 := sq_of_two h
  have e : ∫ x in CC a r u, ‖f x‖ ^ 2 = cr r u * ∫ y, ‖nw a r u f y‖ ^ 2 ∂Decomposition.ν0 := by
    have h2 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun x => ‖f x‖ ^ 2) hp.ne'
      (ca a r u)
    rw [mul_zero, zero_add, mul_one, smul_eq_mul, add_comm (cr r u),
      intervalIntegral.integral_of_le (by linarith : ca a r u ≤ ca a r u + cr r u),
      integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo] at h2
    have h3 : ∫ y, ‖nw a r u f y‖ ^ 2 ∂Decomposition.ν0 =
        ∫ y in (0 : ℝ)..1, ‖f (cr r u * y + ca a r u)‖ ^ 2 := by
      rw [nu_int]
      refine intervalIntegral.integral_congr fun y _ => ?_
      show ‖f (ca a r u + cr r u * y)‖ ^ 2 = ‖f (cr r u * y + ca a r u)‖ ^ 2
      rw [add_comm]
    rw [h3, h2, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    rfl
  rw [e]
  calc cr r u * ∫ y, ‖nw a r u f y‖ ^ 2 ∂Decomposition.ν0 ≤ cr r u * 1 :=
        mul_le_mul_of_nonneg_left h1 hp.le
    _ = cr r u := mul_one _

/-! ### Numerics -/

theorem flat_len {α β : Type*} (s : List α) (F : α → List β) {n : ℕ} (h : ∀ x, (F x).length ≤ n) :
    (s.flatMap F).length ≤ s.length * n := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons x s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

/-- **The accuracy order.**  `Pn` counts the predictors, `Na` and `Nb` the extra columns. -/
theorem numerics {X K : ℝ} (C : ℕ) (hX : 4 ≤ X) (hXK : 4 * X ≤ K) {Pn Na Nb Q₀ F : ℝ} (hP0 : 0 ≤ Pn)
    (hN0 : 0 ≤ Na) (hNb0 : 0 ≤ Nb) (hQ0 : 0 ≤ Q₀) (hQ : Q₀ ≤ Real.exp X) (hF0 : 0 ≤ F)
    (hF : F ≤ Real.exp K) (hP : Pn = (2 * Q₀) ^ 2 * F) (hNa : Na ≤ Real.exp ((2 * X) ^ C))
    (hNb : Nb ≤ Real.exp ((K ^ (C + 3)) ^ C)) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.exp K) :
    let c₀ := (C + 3) * C + 2
    Pn ≤ Real.exp (K ^ (c₀ + 1)) ∧ Na ≤ Real.exp (K ^ (c₀ + 1)) ∧ Nb ≤ Real.exp (K ^ (c₀ + 1)) ∧
      Q₀ ≤ Real.exp (K ^ (c₀ + 1)) ∧
      Real.exp (-(K ^ (C + 3))) * (1 + (Pn + Na) * (t * Real.exp K) + Real.exp X) ≤ Real.exp (-X) ∧
      1 + (Pn + Na) * (t * Real.exp K) ≤ Real.exp (K ^ (c₀ + 2)) ∧
      1 + (Pn + Nb) * (t * Real.exp K) ≤ Real.exp (K ^ (c₀ + 2)) := by
  intro c₀
  have hc₀ : c₀ = (C + 3) * C + 2 := rfl
  have hK : 16 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have pw : ∀ {m n : ℕ}, m ≤ n → K ^ m ≤ K ^ n := fun h => pow_le_pow_right₀ hK1 h
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ _ := mul_le_mul h1 h1 zero_le_two (Real.exp_pos _).le
  -- the predictors
  have hPe : Pn ≤ Real.exp (2 + 2 * X + K) := by
    have e : Real.exp (2 + 2 * X + K) = Real.exp 2 * (Real.exp X * Real.exp X) * Real.exp K := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 : Q₀ * Q₀ ≤ Real.exp X * Real.exp X := mul_le_mul hQ hQ hQ0 (Real.exp_pos _).le
    have h2 : (2 * Q₀) ^ 2 ≤ Real.exp 2 * (Real.exp X * Real.exp X) := by
      calc (2 * Q₀) ^ 2 = 4 * (Q₀ * Q₀) := by ring
        _ ≤ _ := mul_le_mul h4 h1 (mul_nonneg hQ0 hQ0) (Real.exp_pos _).le
    rw [hP, e]
    exact mul_le_mul h2 hF hF0 (by positivity)
  have hKK : 16 * K ≤ K * K := mul_le_mul_of_nonneg_right hK hK0
  have hc2 : K * K ≤ K ^ (c₀ + 1) := by
    calc K * K = K ^ 2 := (sq K).symm
      _ ≤ _ := pw (by omega)
  have hPc : 2 + 2 * X + K ≤ 2 * K := by linarith
  have a1 : Pn ≤ Real.exp (K ^ (c₀ + 1)) := hPe.trans (Real.exp_le_exp.2 (by linarith))
  have hNa' : Na ≤ Real.exp (K ^ C) :=
    hNa.trans (Real.exp_le_exp.2 (pow_le_pow_left₀ (by linarith) (by linarith) C))
  have a2 : Na ≤ Real.exp (K ^ (c₀ + 1)) := by
    refine hNa'.trans (Real.exp_le_exp.2 (pw ?_))
    show C ≤ (C + 3) * C + 2 + 1
    nlinarith
  have a3 : Nb ≤ Real.exp (K ^ (c₀ + 1)) := by
    refine hNb.trans (Real.exp_le_exp.2 ?_)
    rw [← pow_mul]
    exact pw (by omega)
  have a4 : Q₀ ≤ Real.exp (K ^ (c₀ + 1)) := hQ.trans (Real.exp_le_exp.2 (by linarith))
  -- a sum of two terms against the size of the fine cells
  have size : ∀ {n₀ E : ℝ}, 0 ≤ n₀ → n₀ ≤ Real.exp E → 2 * K ≤ E →
      1 + (Pn + n₀) * (t * Real.exp K) ≤ Real.exp (2 + 2 * K + E) := by
    intro n₀ E hn0 hn hE
    have hE0 : 0 ≤ E := by linarith
    have h1 : Pn + n₀ ≤ 2 * Real.exp E := by
      have := hPe.trans (Real.exp_le_exp.2 (hPc.trans hE))
      linarith
    have h2 : t * Real.exp K ≤ Real.exp (2 * K) := by
      have e : Real.exp (2 * K) = Real.exp K * Real.exp K := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    have h3 : (Pn + n₀) * (t * Real.exp K) ≤ 2 * Real.exp E * Real.exp (2 * K) :=
      mul_le_mul h1 h2 (mul_nonneg ht0 (Real.exp_pos _).le) (by positivity)
    have h5 : 1 ≤ Real.exp E * Real.exp (2 * K) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have e : Real.exp (2 + 2 * K + E) = Real.exp 2 * (Real.exp E * Real.exp (2 * K)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h6 : 4 * (Real.exp E * Real.exp (2 * K)) ≤ Real.exp 2 * (Real.exp E * Real.exp (2 * K)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    rw [e]
    linarith [mul_assoc 2 (Real.exp E) (Real.exp (2 * K))]
  have hV : 2 * K ≤ K ^ (c₀ + 1) := by linarith
  have hVK : 2 + 2 * K + K ^ (c₀ + 1) ≤ K ^ (c₀ + 2) := by
    have e : K ^ (c₀ + 2) = K ^ (c₀ + 1) * K := pow_succ K (c₀ + 1)
    rw [e]
    have h1 : K ^ (c₀ + 1) * 16 ≤ K ^ (c₀ + 1) * K := mul_le_mul_of_nonneg_left hK (by positivity)
    linarith
  refine ⟨a1, a2, a3, a4, ?_, (size hN0 a2 hV).trans (Real.exp_le_exp.2 hVK),
    (size hNb0 a3 hV).trans (Real.exp_le_exp.2 hVK)⟩
  -- the second precision defeats the first supremum bound
  have hKC : 1 ≤ K ^ C := one_le_pow₀ hK1
  have h1 := size (E := 2 * K + K ^ C) hN0
    (hNa'.trans (Real.exp_le_exp.2 (by linarith))) (by linarith)
  have h2 : Real.exp X ≤ Real.exp (2 + 2 * K + (2 * K + K ^ C)) := Real.exp_le_exp.2 (by linarith)
  have h3 : 1 + (Pn + Na) * (t * Real.exp K) + Real.exp X ≤ Real.exp (4 + 4 * K + K ^ C) := by
    have e : Real.exp (4 + 4 * K + K ^ C) = Real.exp 2 * Real.exp (2 + 2 * K + (2 * K + K ^ C)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (2 + 2 * K + (2 * K + K ^ C))).le
    linarith [Real.exp_pos (2 + 2 * K + (2 * K + K ^ C))]
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : K ^ (C + 3) = K ^ C * (K * K * K) := by rw [pow_add]; ring
  have h6 : 16 * (16 * K) ≤ K * K * K := by
    have h7 : 16 * K * 16 ≤ K * K * K := mul_le_mul hKK hK (by norm_num) (by positivity)
    linarith
  have h8 : K ^ C * (256 * K) ≤ K ^ C * (K * K * K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h9 : 1 * (255 * K) ≤ K ^ C * (255 * K) := mul_le_mul_of_nonneg_right hKC (by linarith)
  have h10 : K ^ C * 1 ≤ K ^ C * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
  rw [e]
  have h11 : K ^ C * (256 * K) = K ^ C * (255 * K) + K ^ C * K := by ring
  linarith

/-! ### The proposition -/

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **Proposition 5.6 (truncating the two high positions).**

`X` bounds the logarithms of the complexity, the path counts and the kernel constant of the older data, and
is the requested accuracy.  `L₁, L₂` are the lists of the two low arguments, with coefficients `co₁, co₂` on the
use cells; `Oa, Ob` are the lists of the older projections `g_{e,prev}`; `fa, fb` are the inputs in the high
positions, normalized in `L^q` on the cells of the tree `T`.

There are a delay `K`, polynomial in `X`, predictor lists `pa, pb`, and extra columns `𝒢a, 𝒢b` with coarse
stopping cells of total length at most `r` each, such that:
* the delayed approximants approximate the inputs on every cell of `T`, the first with accuracy `e^{-2X}`, the
  second with an accuracy which defeats the supremum bound `Ma` of the first;
* all counts and supremum bounds are at most `exp(K^c₁)`;
* the length-weighted error of the replacement (9) over all use intervals is at most `e^{-X} r`. -/
theorem prop_5_6 {κ : Type*} (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ c₁ e : ℕ, ∀ (q₀ D₀ : ℝ), 2 < q₀ → 1 ≤ D₀ → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ (K : ℕ) (Pn Na Nb : ℕ) (εb Ma Mb : ℝ), (K : ℝ) ≤ X ^ e ∧ X ≤ K ∧ 1 ≤ Ma ∧ 1 ≤ Mb ∧
      0 < εb ∧ εb * (Ma + Real.exp X) ≤ Real.exp (-X) ∧
      Ma ≤ Real.exp ((K : ℝ) ^ c₁) ∧ Mb ≤ Real.exp ((K : ℝ) ^ c₁) ∧ (Pn : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
      (Na : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧ (Nb : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
      ∀ {H Q₀ : ℕ}, Real.log H ≤ X → (Q₀ : ℝ) ≤ Real.exp X → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), [] ∈ T →
      (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      -- the older data
      ∀ {L₁ L₂ Oa Ob : Bool → List Bool → List (ℝ → ℂ)}, (∀ t b u, L₁ t u <+: L₁ t (b :: u)) →
      (∀ t b u, L₂ t u <+: L₂ t (b :: u)) → (∀ t u, (L₁ t u).length ≤ Q₀) →
      (∀ t u, (L₂ t u).length ≤ Q₀) → (∀ u, ∀ φ ∈ lst L₁ u, φ ∈ LowCol g H) →
      (∀ u, ∀ φ ∈ lst L₂ u, φ ∈ LowCol g H) → Lists Oa 1 Q₀ → Lists Ob 1 Q₀ →
      ∀ {co₁ co₂ : List Bool → ℕ → ℂ}, (∀ u j, ‖co₁ u j‖ ≤ 1) → (∀ u j, ‖co₂ u j‖ ≤ 1) →
      -- the inputs
      ∀ {fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      (∀ w ∈ T, eLpNorm (nw a r w fa) (ENNReal.ofReal q₀) Decomposition.ν0 ≤ 1) →
      (∀ w ∈ T, eLpNorm (nw a r w fb) (ENNReal.ofReal q₀) Decomposition.ν0 ≤ 1) →
      ∃ (pa pb : List Bool → List (ℝ → ℂ))
        (𝒢a : Delayed g Na Na q₀ D₀ (Real.exp (-(2 * X))) a r (Real.exp K) K Pn T fa pa)
        (𝒢b : Delayed g Nb Nb q₀ D₀ εb a r (Real.exp K) K Pn T fb pb),
        (Pre g K Pn pa ∧ Pre g K Pn pb) ∧
        (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ fa (dly a r fa pa K (𝒢a.col w) w)
          (Real.exp (-(2 * X))) Ma) ∧
        (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ fb (dly a r fb pb K (𝒢b.col w) w) εb Mb) ∧
        -- the use intervals
        ∀ {N' : Finset ℤ}, N' ⊆ N →
        ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N' J q A dp m →
        InRoot N' J dp m → (∀ n ∈ N', ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
        ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, D₀ ≤ Real.exp X → (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
        (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
          ∑ n ∈ N', ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
              (LocalFit.phys (lst L₁ (wd (dp n) (m n k))) (co₁ (wd (dp n) (m n k)))
                  (x + ((i₁ : ℕ) : ℝ) * t) *
                LocalFit.phys (lst L₂ (wd (dp n) (m n k))) (co₂ (wd (dp n) (m n k)))
                  (x + ((i₂ : ℕ) : ℝ) * t)))
              (two i j (fun y => fa y - dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
                fun y => fb y - dlL a r fb Ob 0 (wd (dp n) (m n k)) y) -
            LocalForm.HI (q n) (fun x t => kr n k x t *
              (LocalFit.phys (lst L₁ (wd (dp n) (m n k))) (co₁ (wd (dp n) (m n k)))
                  (x + ((i₁ : ℕ) : ℝ) * t) *
                LocalFit.phys (lst L₂ (wd (dp n) (m n k))) (co₂ (wd (dp n) (m n k)))
                  (x + ((i₂ : ℕ) : ℝ) * t)))
              (two i j (fun y => dly a r fa pa K (𝒢a.col (wd (dp n) (m n k))) (wd (dp n) (m n k)) y -
                  dlL a r fa Oa 0 (wd (dp n) (m n k)) y)
                fun y => dly a r fb pb K (𝒢b.col (wd (dp n) (m n k))) (wd (dp n) (m n k)) y -
                  dlL a r fb Ob 0 (wd (dp n) (m n k)) y)‖ ≤ Real.exp (-X) * r := by
  classical
  obtain ⟨C, hfit⟩ := delayed_fits hLSS hg
  set c₀ := (C + 3) * C + 2 with hc₀
  obtain ⟨e, X₁, hX₁, hseg⟩ := seg_error (κ := κ) hg hc hc2 c₀
  refine ⟨c₀ + 2, 2 * e, fun q₀ D₀ hq₀ hD₀ => ?_⟩
  obtain ⟨k₀, hk₀, hfit⟩ := hfit q₀ D₀ hq₀ hD₀
  refine ⟨X₁ + k₀ + 4, by linarith, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := by linarith
  have hXk : k₀ ≤ X := by linarith
  obtain ⟨K, hKe, hXK, hseg⟩ := hseg (4 * X) (by linarith)
  have hKr : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hB1 : 1 ≤ Real.exp K := Real.one_le_exp hK0
  -- the two precisions
  obtain ⟨Na, hNa, fitA⟩ := hfit (2 * X) (by linarith)
  have hkb : k₀ ≤ (K : ℝ) ^ (C + 3) := by
    calc k₀ ≤ K := by linarith
      _ = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hKr (by omega)
  obtain ⟨Nb, hNb, fitB⟩ := hfit ((K : ℝ) ^ (C + 3)) hkb
  have h2K : (2 : ℝ) ^ K ≤ Real.exp K := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ zero_le_two h1 K).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_one]
  set Fl : ℕ := ⌊Real.exp K⌋₊ with hFl
  have hFl1 : (Fl : ℝ) ≤ Real.exp K := Nat.floor_le (Real.exp_pos _).le
  -- the largest path count allowed
  set Qm : ℕ := ⌊Real.exp X⌋₊ with hQm
  have hQm1 : (Qm : ℝ) ≤ Real.exp X := Nat.floor_le (Real.exp_pos _).le
  set Pn : ℕ := (2 * Qm) ^ 2 * Fl with hPn
  have hPnr : (Pn : ℝ) = (2 * (Qm : ℝ)) ^ 2 * (Fl : ℝ) := by
    rw [hPn]
    push_cast
    ring
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := numerics C hX4 hXK (Nat.cast_nonneg Pn) (Nat.cast_nonneg Na)
    (Nat.cast_nonneg Nb) (Nat.cast_nonneg Qm) hQm1 (Nat.cast_nonneg Fl) hFl1 hPnr hNa hNb
    (t := (2 : ℝ) ^ K) (by positivity) h2K
  have hpos : ∀ n₀ : ℕ, 0 ≤ ((Pn : ℝ) + n₀) * ((2 : ℝ) ^ K * Real.exp K) := fun n₀ => by positivity
  have hlift : Real.exp ((K : ℝ) ^ (c₀ + 1)) ≤ Real.exp ((K : ℝ) ^ (c₀ + 2)) :=
    Real.exp_le_exp.2 (pow_le_pow_right₀ hKr (by omega))
  refine ⟨K, Pn, Na, Nb, Real.exp (-((K : ℝ) ^ (C + 3))),
    1 + ((Pn : ℝ) + Na) * ((2 : ℝ) ^ K * Real.exp K), 1 + ((Pn : ℝ) + Nb) * ((2 : ℝ) ^ K * Real.exp K),
    ?_, by linarith, by linarith [hpos Na], by linarith [hpos Nb], Real.exp_pos _, n5, n6, n7,
    n1.trans hlift, n2.trans hlift, n3.trans hlift, ?_⟩
  · -- the delay is polynomial
    refine hKe.trans ?_
    have h1 : 4 * X ≤ X ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hX4 (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h1 e
  intro H Q₀ hH hQ₀ i₁ i₂ i j hij N q hq0 hq a r hr T hT0 hT L₁ L₂ Oa Ob in₁ in₂ l₁ l₂ lo₁ lo₂ hOa hOb co₁
    co₂ hco₁ hco₂ fa fb ma mb hfa hfb nfa nfb
  have hQQ : Q₀ ≤ Qm := Nat.le_floor hQ₀
  obtain ⟨RA, RB, hRR, hseg⟩ := hseg (H := H) (by linarith) i₁ i₂ hij (N := N) hq0 hq
  set s : ℝ := Real.exp (-(K : ℝ)) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hsB : s * Real.exp K = 1 := by
    rw [hs, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the predictor lists
  set need : ((ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ)) → List Bool → List (ℝ → ℂ) := fun R u =>
    (lst L₁ u).flatMap fun f₁ => (lst L₂ u).flatMap fun f₂ => (R f₁ f₂).map (prd s) with hneed
  have lin : ∀ {L : Bool → List Bool → List (ℝ → ℂ)}, (∀ t b u, L t u <+: L t (b :: u)) → ∀ b u,
      lst L u ⊆ lst L (b :: u) := by
    intro L hL b u φ hφ
    rcases List.mem_append.1 hφ with h | h
    · exact List.mem_append_left _ ((hL true b u).subset h)
    · exact List.mem_append_right _ ((hL false b u).subset h)
  have needin : ∀ R b u, need R u ⊆ need R (b :: u) := by
    intro R b u φ hφ
    obtain ⟨f₁, h1, h2⟩ := List.mem_flatMap.1 hφ
    obtain ⟨f₂, h3, h4⟩ := List.mem_flatMap.1 h2
    exact List.mem_flatMap.2 ⟨f₁, lin in₁ b u h1, List.mem_flatMap.2 ⟨f₂, lin in₂ b u h3, h4⟩⟩
  have hlst : ∀ {L : Bool → List Bool → List (ℝ → ℂ)}, (∀ t u, (L t u).length ≤ Q₀) → ∀ u,
      (lst L u).length ≤ 2 * Qm := by
    intro L hL u
    have h1 := hL true u
    have h2 := hL false u
    show (L true u ++ L false u).length ≤ 2 * Qm
    rw [List.length_append]
    omega
  have needlen : ∀ R : (ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ),
      (∀ f₁ f₂, ((R f₁ f₂).length : ℝ) ≤ Real.exp K) → ∀ u, (acc (need R) u).length ≤ Pn := by
    intro R hR u
    refine (acc_length (needin R) u).trans ?_
    have h1 : ∀ f₁, ((lst L₂ u).flatMap fun f₂ => (R f₁ f₂).map (prd s)).length ≤ 2 * Qm * Fl := by
      intro f₁
      refine (flat_len _ _ (n := Fl) fun f₂ => ?_).trans (Nat.mul_le_mul_right _ (hlst l₂ u))
      rw [List.length_map]
      exact Nat.le_floor (hR f₁ f₂)
    refine (flat_len _ _ h1).trans ((Nat.mul_le_mul_right _ (hlst l₁ u)).trans (le_of_eq ?_))
    rw [hPn]
    ring
  have needcol : ∀ R : (ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ), (∀ f₁ f₂, ∀ ψ ∈ R f₁ f₂, Mult ψ) →
      ∀ u, ∀ φ ∈ acc (need R) u, φ ∈ ColB (Real.exp K) := by
    intro R hR u φ hφ
    obtain ⟨f₁, _, h2⟩ := List.mem_flatMap.1 ((acc_mem (needin R) u φ).1 hφ)
    obtain ⟨f₂, _, h4⟩ := List.mem_flatMap.1 h2
    obtain ⟨ψ, h5, rfl⟩ := List.mem_map.1 h4
    exact prd_col hs0 hsB.ge (hR f₁ f₂ ψ h5)
  have needmem : ∀ R : (ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ), ∀ u, ∀ f₁ ∈ lst L₁ u, ∀ f₂ ∈ lst L₂ u,
      ∀ ψ ∈ R f₁ f₂, prd s ψ ∈ acc (need R) u := by
    intro R u f₁ h1 f₂ h2 ψ h3
    exact (acc_mem (needin R) u _).2 (List.mem_flatMap.2 ⟨f₁, h1, List.mem_flatMap.2 ⟨f₂, h2,
      List.mem_map.2 ⟨ψ, h3, rfl⟩⟩⟩)
  set pa := acc (need RA) with hpa
  set pb := acc (need RB) with hpb
  have neednice : ∀ R : (ℝ → ℂ) → (ℝ → ℂ) → List (ℝ → ℂ), (∀ f₁ f₂, ∀ ψ ∈ R f₁ f₂, MultA g (eHt K) ψ) →
      ∀ u, ∀ φ ∈ acc (need R) u, Bands.Nice g (eHt K) (Real.exp K) φ := by
    intro R hR u φ hφ
    obtain ⟨f₁, _, h2⟩ := List.mem_flatMap.1 ((acc_mem (needin R) u φ).1 hφ)
    obtain ⟨f₂, _, h4⟩ := List.mem_flatMap.1 h2
    obtain ⟨ψ, h5, rfl⟩ := List.mem_map.1 h4
    exact prd_nice (hR f₁ f₂ ψ h5)
  have pa1 := needcol RA fun f₁ f₂ ψ hψ => ((hRR f₁ f₂).1 ψ hψ).mult
  have pb1 := needcol RB fun f₁ f₂ ψ hψ => ((hRR f₁ f₂).2.1 ψ hψ).mult
  have pa2 := needlen RA fun f₁ f₂ => (hRR f₁ f₂).2.2.1
  have pb2 := needlen RB fun f₁ f₂ => (hRR f₁ f₂).2.2.2
  -- the delayed fits
  obtain ⟨𝒢a⟩ := fitA (a := a) hr T hT ma nfa hB1 pa1 (fun b u => acc_inh b u) pa2 K
  obtain ⟨𝒢b⟩ := fitB (a := a) hr T hT mb nfb hB1 pb1 (fun b u => acc_inh b u) pb2 K
  have qa : Pre g K Pn pa := ⟨fun b u => acc_inh b u, pa2, pa1, neednice RA fun f₁ f₂ => (hRR f₁ f₂).1⟩
  have qb : Pre g K Pn pb := ⟨fun b u => acc_inh b u, pb2, pb1, neednice RB fun f₁ f₂ => (hRR f₁ f₂).2.1⟩
  refine ⟨pa, pb, 𝒢a, 𝒢b, ⟨qa, qb⟩, fun w hw => 𝒢a.isApp hw (by linarith [hpos Na]) (by linarith),
    fun w hw => 𝒢b.isApp hw (by linarith [hpos Nb]) (by linarith), ?_⟩
  intro N' hNN J A dp m hCe hR hJT kr hDX hkr hadm
  -- the common refinement of the segments
  set Rs : Set (List Bool) := 𝒢a.Rst ∪ 𝒢b.Rst with hRs
  set cw : ℤ → κ → List Bool := fun n k => wd (dp n) (m n k) with hcw
  set Vs : Finset (List Bool) := N'.biUnion fun n => (J n).image fun k => sr Rs (cw n k) with hVs
  have hVT : ∀ v ∈ Vs, v ∈ T := by
    intro v hv
    obtain ⟨n, hn, h1⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    exact suffix_mem hT (sr_suffix _) (hJT n hn k hk)
  -- the terms
  set tm : ℤ → κ → ℝ := fun n k => q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t *
      (LocalFit.phys (lst L₁ (cw n k)) (co₁ (cw n k)) (x + ((i₁ : ℕ) : ℝ) * t) *
        LocalFit.phys (lst L₂ (cw n k)) (co₂ (cw n k)) (x + ((i₂ : ℕ) : ℝ) * t)))
      (two i j (fun y => fa y - dlL a r fa Oa 0 (cw n k) y) fun y => fb y - dlL a r fb Ob 0 (cw n k) y) -
    LocalForm.HI (q n) (fun x t => kr n k x t *
      (LocalFit.phys (lst L₁ (cw n k)) (co₁ (cw n k)) (x + ((i₁ : ℕ) : ℝ) * t) *
        LocalFit.phys (lst L₂ (cw n k)) (co₂ (cw n k)) (x + ((i₂ : ℕ) : ℝ) * t)))
      (two i j (fun y => dly a r fa pa K (𝒢a.col (cw n k)) (cw n k) y - dlL a r fa Oa 0 (cw n k) y)
        fun y => dly a r fb pb K (𝒢b.col (cw n k)) (cw n k) y - dlL a r fb Ob 0 (cw n k) y)‖ with htm
  -- the use intervals of one segment
  set Jv : List Bool → ℤ → Finset κ := fun v n => (Js J dp m v n).filter fun k => sr Rs (cw n k) = v
    with hJv
  have hpart : ∑ n ∈ N', ∑ k ∈ J n, tm n k = ∑ v ∈ Vs, ∑ n ∈ Ns N' dp v, ∑ k ∈ Jv v n, tm n k := by
    have h1 : ∀ v, ∑ n ∈ Ns N' dp v, ∑ k ∈ Jv v n, tm n k =
        ∑ n ∈ N', ∑ k ∈ J n, if sr Rs (cw n k) = v then tm n k else 0 := by
      intro v
      unfold Ns
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hsuf : ∀ k, sr Rs (cw n k) = v → v <:+ wd (dp n) (m n k) := fun k hk => by
        rw [← hk]
        exact sr_suffix _
      by_cases h : v.length ≤ dp n
      · rw [if_pos h]
        show ∑ k ∈ (Js J dp m v n).filter (fun k => sr Rs (cw n k) = v), tm n k = _
        rw [Finset.sum_filter]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hn => if_neg fun h2 => hn ?_
        exact Finset.mem_filter.2 ⟨hk, hsuf k h2⟩
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun k _ => if_neg fun h2 => h ?_
        have h3 := (hsuf k h2).length_le
        rwa [wd_length] at h3
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩
  -- the budget
  set D : ℝ := 2 * Real.exp ((K : ℝ) ^ (c₀ + 1)) with hD
  have hKc : (K : ℝ) ≤ (K : ℝ) ^ (c₀ + 1) := by
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hKr (by omega)
  have hD2 : 2 ≤ D := by
    have := Real.one_le_exp (hK0.trans hKc)
    rw [hD]
    linarith
  have hKD : Real.exp K ≤ D := by
    have := Real.exp_le_exp.2 hKc
    rw [hD]
    linarith [Real.exp_pos ((K : ℝ) ^ (c₀ + 1))]
  set Q : ℕ := ⌊Real.exp ((K : ℝ) ^ (c₀ + 1))⌋₊ with hQdef
  have hQD : 2 * (Q : ℝ) ≤ D := by
    have := Nat.floor_le (Real.exp_pos ((K : ℝ) ^ (c₀ + 1))).le
    rw [hD]
    linarith
  have hOl : ∀ {O : Bool → List Bool → List (ℝ → ℂ)}, Lists O 1 Q₀ → Lists O (Real.exp K) Q := fun hO =>
    ⟨hO.inh, fun u ψ hψ => colB_mono hB1 (hO.pre u ψ hψ), hO.ext, fun t u =>
      (hO.num t u).trans (hQQ.trans (Nat.le_floor n4))⟩
  -- the error on one segment
  have hone : ∀ v ∈ Vs, ∑ n ∈ Ns N' dp v, ∑ k ∈ Jv v n, tm n k ≤
      (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-(4 * X)) * cr r v := by
    intro v hv
    have hvT := hVT v hv
    have hJJ : ∀ n, Jv v n ⊆ Js J dp m v n := fun n => Finset.filter_subset _ _
    have hC0 := cells_sub hCe v
    have hCv : Cells (ca a r v) (cr r v) (Ns N' dp v) (Jv v) q A (ds dp v) (ms dp m v) :=
      ⟨hC0.size, fun n hn k hk => hC0.pos n hn k (hJJ n hk), hC0.inj, hC0.disj⟩
    have hRv : InRoot (Ns N' dp v) (Jv v) (ds dp v) (ms dp m v) := fun n hn k hk =>
      root_sub hR v n hn k (hJJ n hk)
    have hroot : Ro (ca a r v) (cr r v) ⊆ Ro a r := cc_sub_root hr v
    have LA : Lists (segL Rs T pa 𝒢a.col K v) (Real.exp K) Q :=
      seg_lists hT pa1 (fun b u => acc_inh b u) (fun u => (pa2 u).trans (Nat.le_floor n1))
        (fun h1 h2 => 𝒢a.inherit h1 fun h3 => h2 (Or.inl h3)) (fun w hw => 𝒢a.bdd hw)
        (fun w hw => (𝒢a.count hw).trans (Nat.le_floor n2)) hvT
    have LB : Lists (segL Rs T pb 𝒢b.col K v) (Real.exp K) Q :=
      seg_lists hT pb1 (fun b u => acc_inh b u) (fun u => (pb2 u).trans (Nat.le_floor n1))
        (fun h1 h2 => 𝒢b.inherit h1 fun h3 => h2 (Or.inr h3)) (fun w hw => 𝒢b.bdd hw)
        (fun w hw => (𝒢b.count hw).trans (Nat.le_floor n3)) hvT
    have h := hseg (N' := Ns N' dp v) ((Finset.filter_subset _ _).trans hNN) (cr_pos hr v) hCv hRv
      (by linarith) (hDX.trans (Real.exp_le_exp.2 (by linarith))) hkr hadm hD2 hKD le_rfl hQD LA LB
      ((hOl hOa).sub v) ((hOl hOb).sub v) (L₁ := Lsub L₁ v) (L₂ := Lsub L₂ v)
      (fun t b u => in₁ t b (u ++ v)) (fun t b u => in₂ t b (u ++ v)) (fun t u => l₁ t (u ++ v))
      (fun t u => l₂ t (u ++ v)) (fun u => lo₁ (u ++ v)) (fun u => lo₂ (u ++ v))
      (fun u => needmem RA (u ++ v)) (fun u => needmem RB (u ++ v))
      (co₁ := fun u => co₁ (u ++ v)) (co₂ := fun u => co₂ (u ++ v)) (fun u => hco₁ (u ++ v))
      (fun u => hco₂ (u ++ v)) ma mb (hfa.mono_measure (Measure.restrict_mono hroot le_rfl))
      (hfb.mono_measure (Measure.restrict_mono hroot le_rfl))
    have hmas : Births.mas volume (Ro (ca a r v) (cr r v)) fa *
        Births.mas volume (Ro (ca a r v) (cr r v)) fb ≤ cr r v := by
      have g1 : Births.mas volume (CC a r v) fa ≤ Real.sqrt (cr r v) :=
        mas_cell hr (two_of_q hq₀ (nfa v hvT))
      have g2 : Births.mas volume (CC a r v) fb ≤ Real.sqrt (cr r v) :=
        mas_cell hr (two_of_q hq₀ (nfb v hvT))
      calc _ ≤ Real.sqrt (cr r v) * Real.sqrt (cr r v) :=
            mul_le_mul g1 g2 (Births.mas_nonneg _ _) (Real.sqrt_nonneg _)
        _ = cr r v := Real.mul_self_sqrt (cr_pos hr v).le
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hmas (by positivity)))
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    -- the cell relative to the segment root
    set w := wd (ds dp v n) (ms dp m v n k) with hw
    have e1 : cw n k = w ++ v := (wd_sub hR hn (hJJ n hk)).1
    have hwG : w ∈ Gs Rs T v := by
      refine ⟨?_, ?_⟩
      · rw [← e1]
        exact (Finset.mem_filter.1 hk).2
      · rw [← e1]
        exact hJT n (Finset.mem_filter.1 hn).1 k (Finset.mem_filter.1 (hJJ n hk)).1
    have x1 : dlL (ca a r v) (cr r v) fa (Lsub Oa v) 0 w = dlL a r fa Oa 0 (cw n k) := by
      rw [dlL_sub, e1]
    have x2 : dlL (ca a r v) (cr r v) fb (Lsub Ob v) 0 w = dlL a r fb Ob 0 (cw n k) := by
      rw [dlL_sub, e1]
    have x3 : dlL (ca a r v) (cr r v) fa (segL Rs T pa 𝒢a.col K v) K w =
        dly a r fa pa K (𝒢a.col (cw n k)) (cw n k) := by
      rw [seg_dly hwG, e1]
    have x4 : dlL (ca a r v) (cr r v) fb (segL Rs T pb 𝒢b.col K v) K w =
        dly a r fb pb K (𝒢b.col (cw n k)) (cw n k) := by
      rw [seg_dly hwG, e1]
    have x5 : LocalFit.phys (lst (Lsub L₁ v) w) (co₁ (w ++ v)) =
        LocalFit.phys (lst L₁ (cw n k)) (co₁ (cw n k)) := by
      rw [e1]
      rfl
    have x6 : LocalFit.phys (lst (Lsub L₂ v) w) (co₂ (w ++ v)) =
        LocalFit.phys (lst L₂ (cw n k)) (co₂ (cw n k)) := by
      rw [e1]
      rfl
    first
      | (rw [x1, x2, x3, x4, x5, x6]; done)
      | (rw [x1, x2, x3, x4, x5, x6]; rfl)
  -- the total length of the segment roots
  have hlen : ∑ v ∈ Vs, cr r v ≤ 3 * r := by
    have h1 : Vs ⊆ {[]} ∪ (Vs.filter (· ∈ 𝒢a.Rst) ∪ Vs.filter (· ∈ 𝒢b.Rst)) := by
      intro v hv
      obtain ⟨n, _, h2⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨k, _, h3⟩ := Finset.mem_image.1 h2
      rcases sr_mem (Rs := Rs) (cw n k) with h4 | h4
      · refine Finset.mem_union_left _ (Finset.mem_singleton.2 ?_)
        rw [← h3]
        exact h4
      · rw [h3] at h4
        refine Finset.mem_union_right _ ?_
        rcases h4 with h4 | h4
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h4⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, h4⟩)
    have hn0 : ∀ v, 0 ≤ cr r v := fun v => (cr_pos hr v).le
    have h5 : ∀ s t : Finset (List Bool), ∑ v ∈ s ∪ t, cr r v ≤ ∑ v ∈ s, cr r v + ∑ v ∈ t, cr r v := by
      intro s t
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hn0 v)
    have h6 := 𝒢a.packing (Vs.filter (· ∈ 𝒢a.Rst)) fun v hv =>
      ⟨hVT v (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
    have h7 := 𝒢b.packing (Vs.filter (· ∈ 𝒢b.Rst)) fun v hv =>
      ⟨hVT v (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
    have h8 : ∑ v ∈ ({[]} : Finset (List Bool)), cr r v = r := by
      rw [Finset.sum_singleton]
      unfold cr
      rw [List.length_nil, pow_zero, mul_one]
    have h9 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => hn0 v
    have h10 := h5 {[]} (Vs.filter (· ∈ 𝒢a.Rst) ∪ Vs.filter (· ∈ 𝒢b.Rst))
    have h11 := h5 (Vs.filter (· ∈ 𝒢a.Rst)) (Vs.filter (· ∈ 𝒢b.Rst))
    linarith
  -- the total error
  show ∑ n ∈ N', ∑ k ∈ J n, tm n k ≤ Real.exp (-X) * r
  rw [hpart]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  have hcoef : (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-(4 * X)) * 3 ≤ Real.exp (-X) := by
    have hQ0 : (0 : ℝ) ≤ Q₀ := Nat.cast_nonneg _
    have g1 : (Q₀ : ℝ) * Q₀ ≤ Real.exp X * Real.exp X := mul_le_mul hQ₀ hQ₀ hQ0 (Real.exp_pos _).le
    have g2 : (12 : ℝ) ≤ Real.exp X := by
      have g3 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ X)
      have g4 : 4 * 4 ≤ X * X := mul_le_mul hX4 hX4 (by norm_num) (by linarith)
      rw [sq] at g3
      linarith
    have e1 : Real.exp (-X) = Real.exp X * (Real.exp X * Real.exp X) * Real.exp (-(4 * X)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e1]
    calc (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-(4 * X)) * 3 = 12 * ((Q₀ : ℝ) * Q₀) * Real.exp (-(4 * X)) := by ring
      _ ≤ Real.exp X * (Real.exp X * Real.exp X) * Real.exp (-(4 * X)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul g2 g1 (mul_nonneg hQ0 hQ0) (Real.exp_pos _).le)
            (Real.exp_pos _).le
  calc _ ≤ (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-(4 * X)) * (3 * r) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (2 * (Q₀ : ℝ)) ^ 2 * Real.exp (-(4 * X)) * 3 * r := by ring
    _ ≤ Real.exp (-X) * r := mul_le_mul_of_nonneg_right hcoef hr.le

end Main

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6: the older families

"The columns for a fixed level are inherited except at the sparse resets.  When finitely many levels are
under discussion, intersect their segments."  Here six older families occur: two levels in each low position
and the last update in each high position.

* `Old` — an adaptive family as an older family; `Old.val` — its projection on a cell; `Old.ofAdaptive`,
  `Old.zero`, `Old.mono`;
* `dco` — the coefficients of a difference of two projections; `phys_diff`;
* `trm` — the replacement error on one use interval; `trm_congr`;
* `sum_seg` — a sum over use intervals by segments;
* **`prop_5_6_old`** — Proposition 5.6 for the older families: on every segment of their common refinement the
  new approximants come from `prop_5_6`, and the total error is at most `7 e^{-X} r`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open VonNeumann (T16 hm)
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ### Older families -/

/-- An older family: inherited columns with resets of bounded total length. -/
structure Old (g H N : ℕ) (a r : ℝ) (T : Set (List Bool)) where
  col : List Bool → List (ℝ → ℂ)
  Rst : Set (List Bool)
  packing : ∀ F : Finset (List Bool), (∀ w ∈ F, w ∈ T ∧ w ∈ Rst) → ∑ w ∈ F, cr r w ≤ r
  inherit : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → b :: w ∉ Rst → col w <+: col (b :: w)
  low : ∀ w ∈ T, ∀ φ ∈ col w, φ ∈ LowCol g H
  bdd : ∀ w ∈ T, ∀ φ ∈ col w, φ ∈ Col
  count : ∀ w ∈ T, (col w).length ≤ N

variable {g H N : ℕ} {a r : ℝ} {T : Set (List Bool)}

/-- The projection of `(f, 0)` on a cell. -/
def Old.val (𝒪 : Old g H N a r T) (f : ℝ → ℂ) (w : List Bool) : ℝ → ℂ :=
  LocalFit.phys (𝒪.col w) (cf a r f w (𝒪.col w))

theorem lowCol_mono {H' : ℕ} (h : H ≤ H') {φ : ℝ → ℂ} (hφ : φ ∈ LowCol g H) : φ ∈ LowCol g H' := by
  obtain ⟨n, b, _, h2, h3⟩ := hφ
  have h4 := h2.mono h
  refine ⟨n, b, ?_, h4, h3⟩
  have h5 := h4.dim
  rwa [Fintype.card_fin] at h5

/-- Weaker bounds. -/
def Old.mono (𝒪 : Old g H N a r T) {H' N' : ℕ} (h : H ≤ H') (h' : N ≤ N') : Old g H' N' a r T where
  col := 𝒪.col
  Rst := 𝒪.Rst
  packing := 𝒪.packing
  inherit := 𝒪.inherit
  low := fun w hw φ hφ => lowCol_mono h (𝒪.low w hw φ hφ)
  bdd := 𝒪.bdd
  count := fun w hw => (𝒪.count w hw).trans h'

/-- No columns. -/
def Old.zero (g H N : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) (T : Set (List Bool)) : Old g H N a r T where
  col := fun _ => []
  Rst := ∅
  packing := fun F hF => by
    have h : F = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => (hF w hw).2
    rw [h, Finset.sum_empty]
    exact hr.le
  inherit := fun _ _ => List.prefix_rfl
  low := fun _ _ _ h => absurd h List.not_mem_nil
  bdd := fun _ _ _ h => absurd h List.not_mem_nil
  count := fun _ _ => Nat.zero_le _

theorem Old.zero_val (hr : 0 < r) (f : ℝ → ℂ) (w : List Bool) :
    (Old.zero g H N a hr T).val f w = fun _ => 0 := by
  funext y
  show LocalFit.phys [] _ y = 0
  unfold LocalFit.phys
  simp

section Adaptive

variable {q D₀ ε : ℝ} {f : ℝ → ℂ}

theorem adaptive_low (hg : 1 ≤ g) (hr : 0 < r) (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T)
    (𝒜 : Adaptive g H N q D₀ ε a r T f) : ∀ w ∈ T, ∀ φ ∈ 𝒜.col w, φ ∈ LowCol g (trH H) := by
  have hb : ∀ {a' r' : ℝ} {φ : ℝ → ℂ}, 0 < r' → φ ∈ Born g H a' r' → φ ∈ LowCol g (trH H) := by
    intro a' r' φ hr' hφ
    obtain ⟨n, b, _, h2, h3⟩ := born_atom hg hr' hφ
    have h5 := h2.dim
    rw [Fintype.card_fin] at h5
    exact ⟨n, b, h5, h2, h3⟩
  intro w
  induction w with
  | nil => exact fun hw φ hφ => hb hr (𝒜.origin_top hw φ hφ)
  | cons b w ih =>
    intro hw φ hφ
    rcases 𝒜.origin hw φ hφ with ⟨_, h⟩ | h
    · exact ih (hT hw) φ h
    · exact hb (cr_pos hr _) h

/-- **An adaptive family is an older family.** -/
def Old.ofAdaptive (hg : 1 ≤ g) (hr : 0 < r) (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T)
    (𝒜 : Adaptive g H N q D₀ ε a r T f) : Old g (trH H) N a r T where
  col := 𝒜.col
  Rst := 𝒜.Rst
  packing := 𝒜.packing
  inherit := 𝒜.inherit
  low := adaptive_low hg hr hT 𝒜
  bdd := fun _ hw => 𝒜.bdd hw
  count := fun _ hw => 𝒜.count hw

/-- The coefficients of an adaptive family are those of the fit. -/
theorem adaptive_val (𝒜 : Adaptive g H N q D₀ ε a r T f) {w : List Bool} (hw : w ∈ T)
    (h1 : eLpNorm (nw a r w f) 2 Decomposition.ν0 ≤ 1) :
    LocalFit.phys (𝒜.col w) (𝒜.c w) = LocalFit.phys (𝒜.col w) (cf a r f w (𝒜.col w)) := by
  have h := mem_of_two h1
  have hl : ∀ φ ∈ 𝒜.col w, φ ∈ Col := 𝒜.bdd hw
  have hfit : Ridge.IsFit (cls (nw a r w f)) (vec (ca a r w) (cr r w) (𝒜.col w)) (𝒜.c w) := by
    intro v hv
    have hv' : v < (𝒜.col w).length := by rwa [vec_length] at hv
    have h3 : cls (nw a r w f) - Ridge.syn (vec (ca a r w) (cr r w) (𝒜.col w)) (𝒜.c w) =
        cls (VonNeumann.nrm (ca a r w) (cr r w) (resid f (𝒜.col w) (𝒜.c w))) := res_vec h hl _
    rw [h3, vec_getD _ _ _ hv', cls_inner (col_mem (hl _ (getD_mem hv')) _ _) (resid_mem h hl _), nu_int]
    exact 𝒜.proj hw v hv'
  funext y
  unfold LocalFit.phys
  refine Finset.sum_congr rfl fun v hv => ?_
  have h2 := Ridge.fit_unique (Ridge.fit_isFit (cls (nw a r w f))
    (vec (ca a r w) (cr r w) (𝒜.col w))) hfit v (by rw [vec_length]; exact Finset.mem_range.1 hv)
  exact congrArg (fun z => z * ((𝒜.col w).getD v 0) y) h2

end Adaptive

/-! ### Differences of two projections -/

open Classical in
/-- The coefficients of `P f - P' f` on the concatenated list; zero off the tree. -/
def dco (U U' : Old g H N a r T) (f : ℝ → ℂ) (w : List Bool) (j : ℕ) : ℂ :=
  if w ∈ T then
    if j < (U.col w).length then cf a r f w (U.col w) j
    else if j - (U.col w).length < (U'.col w).length then -cf a r f w (U'.col w) (j - (U.col w).length)
    else 0
  else 0

theorem cf_le_one {f : ℝ → ℂ} {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 Decomposition.ν0 ≤ 1)
    (l : List (ℝ → ℂ)) {j : ℕ} (hj : j < l.length) : ‖cf a r f w l j‖ ≤ 1 := by
  have h2 := fit_cf_le h1 l
  have h3 : ‖cf a r f w l j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun v => ‖cf a r f w l v‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 hj)).trans h2
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3

theorem dco_le (U U' : Old g H N a r T) {f : ℝ → ℂ}
    (h1 : ∀ w ∈ T, eLpNorm (nw a r w f) 2 Decomposition.ν0 ≤ 1) (w : List Bool) (j : ℕ) :
    ‖dco U U' f w j‖ ≤ 1 := by
  unfold dco
  split_ifs with h2 h3 h4
  · exact cf_le_one (h1 w h2) _ h3
  · rw [norm_neg]
    exact cf_le_one (h1 w h2) _ h4
  · rw [norm_zero]
    exact zero_le_one
  · rw [norm_zero]
    exact zero_le_one

theorem phys_diff (U U' : Old g H N a r T) (f : ℝ → ℂ) {w : List Bool} (hw : w ∈ T) (y : ℝ) :
    LocalFit.phys (U.col w ++ U'.col w) (dco U U' f w) y = U.val f w y - U'.val f w y := by
  unfold Old.val LocalFit.phys
  rw [List.length_append, Finset.sum_range_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Finset.mem_range.1 hj
    have e : dco U U' f w j = cf a r f w (U.col w) j := by
      unfold dco
      rw [if_pos hw, if_pos h1]
    rw [e, List.getD_append _ _ _ _ h1]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Finset.mem_range.1 hj
    have h2 : (U.col w).length + j - (U.col w).length = j := Nat.add_sub_cancel_left _ _
    have e : dco U U' f w ((U.col w).length + j) = -cf a r f w (U'.col w) j := by
      unfold dco
      rw [if_pos hw, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), h2, if_pos h1]
    rw [e, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), h2, neg_mul]

/-! ### The error on one use interval -/

/-- The length-weighted change of the form when the two high arguments `A, B` are replaced by `A', B'`. -/
def trm (q₀ : ℝ) (w : ℝ → ℝ → ℂ) (i₁ i₂ i j : Fin 4) (X₁ X₂ A B A' B' : ℝ → ℂ) : ℝ :=
  q₀ * ‖LocalForm.HI q₀ (fun x t => w x t * (X₁ (x + ((i₁ : ℕ) : ℝ) * t) *
      X₂ (x + ((i₂ : ℕ) : ℝ) * t))) (two i j A B) -
    LocalForm.HI q₀ (fun x t => w x t * (X₁ (x + ((i₁ : ℕ) : ℝ) * t) *
      X₂ (x + ((i₂ : ℕ) : ℝ) * t))) (two i j A' B')‖

/-- It only depends on the values on the interval. -/
theorem trm_congr {a₀ q₀ c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a₀ q₀ c D w) (hq : 0 < q₀) (hc : 0 < c)
    (i₁ i₂ : Fin 4) {i j : Fin 4} (hij : i ≠ j) {X₁ X₂ A B A' B' Y₁ Y₂ E F E' F' : ℝ → ℂ}
    (h1 : ∀ y ∈ Cl a₀ q₀, X₁ y = Y₁ y) (h2 : ∀ y ∈ Cl a₀ q₀, X₂ y = Y₂ y)
    (h3 : ∀ y ∈ Cl a₀ q₀, A y = E y) (h4 : ∀ y ∈ Cl a₀ q₀, B y = F y)
    (h5 : ∀ y ∈ Cl a₀ q₀, A' y = E' y) (h6 : ∀ y ∈ Cl a₀ q₀, B' y = F' y) :
    trm q₀ w i₁ i₂ i j X₁ X₂ A B A' B' = trm q₀ w i₁ i₂ i j Y₁ Y₂ E F E' F' := by
  have hs : ∀ x t, w x t ≠ 0 → ∀ k : Fin 4, x + ((k : ℕ) : ℝ) * t ∈ Cl a₀ q₀ := by
    intro x t h k
    have g1 := hw.supp x t h k
    have := mul_pos hc hq
    exact ⟨by linarith [g1.1], by linarith [g1.2]⟩
  have key : ∀ {P Q P' Q' : ℝ → ℂ}, (∀ y ∈ Cl a₀ q₀, P y = P' y) → (∀ y ∈ Cl a₀ q₀, Q y = Q' y) →
      LocalForm.HI q₀ (fun x t => w x t * (X₁ (x + ((i₁ : ℕ) : ℝ) * t) *
        X₂ (x + ((i₂ : ℕ) : ℝ) * t))) (two i j P Q) =
      LocalForm.HI q₀ (fun x t => w x t * (Y₁ (x + ((i₁ : ℕ) : ℝ) * t) *
        Y₂ (x + ((i₂ : ℕ) : ℝ) * t))) (two i j P' Q') := by
    intro P Q P' Q' g1 g2
    rw [form_two hij, form_two hij]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show w x t * (X₁ _ * X₂ _) * (P _ * Q _) = w x t * (Y₁ _ * Y₂ _) * (P' _ * Q' _)
    by_cases h0 : w x t = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, zero_mul]
    · rw [h1 _ (hs x t h0 i₁), h2 _ (hs x t h0 i₂), g1 _ (hs x t h0 i), g2 _ (hs x t h0 j)]
  unfold trm
  rw [key h3 h4, key h5 h6]

/-! ### Sums over segments -/

variable {κ : Type*} {Ns₀ : Finset ℤ} {J : ℤ → Finset κ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}

open Classical in
/-- The use intervals below `v` whose segment root is `v`. -/
def Jseg (Rs : Set (List Bool)) (J : ℤ → Finset κ) (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) (v : List Bool) (n : ℤ) :
    Finset κ := (Js J dp m v n).filter fun k => sr Rs (wd (dp n) (m n k)) = v

open Classical in
/-- The segment roots which occur. -/
def Vseg (Rs : Set (List Bool)) (Ns₀ : Finset ℤ) (J : ℤ → Finset κ) (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) :
    Finset (List Bool) := Ns₀.biUnion fun n => (J n).image fun k => sr Rs (wd (dp n) (m n k))

theorem mem_jseg {Rs : Set (List Bool)} {v : List Bool} {n : ℤ} {k : κ} :
    k ∈ Jseg Rs J dp m v n ↔ k ∈ Js J dp m v n ∧ sr Rs (wd (dp n) (m n k)) = v := by
  unfold Jseg
  exact Finset.mem_filter

/-- **A sum over the use intervals, by segments.** -/
theorem sum_seg (Rs : Set (List Bool)) (f : ℤ → κ → ℝ) : ∑ n ∈ Ns₀, ∑ k ∈ J n, f n k =
    ∑ v ∈ Vseg Rs Ns₀ J dp m, ∑ n ∈ Ns Ns₀ dp v, ∑ k ∈ Jseg Rs J dp m v n, f n k := by
  classical
  have h1 : ∀ v, ∑ n ∈ Ns Ns₀ dp v, ∑ k ∈ Jseg Rs J dp m v n, f n k =
      ∑ n ∈ Ns₀, ∑ k ∈ J n, if sr Rs (wd (dp n) (m n k)) = v then f n k else 0 := by
    intro v
    have hsuf : ∀ n k, sr Rs (wd (dp n) (m n k)) = v → v <:+ wd (dp n) (m n k) := fun n k hk => by
      rw [← hk]
      exact sr_suffix _
    unfold Ns
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : v.length ≤ dp n
    · rw [if_pos h, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      rw [mem_jseg, Finset.mem_filter]
      constructor
      · rintro ⟨g1, g2⟩
        exact ⟨(Finset.mem_filter.1 g1).1, g2⟩
      · rintro ⟨g1, g2⟩
        exact ⟨Finset.mem_filter.2 ⟨g1, hsuf n k g2⟩, g2⟩
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun k _ => if_neg fun h2 => h ?_
      have h3 := (hsuf n k h2).length_le
      rwa [wd_length] at h3
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩

/-- The segment root of a segment root. -/
theorem sr_sr (Rs : Set (List Bool)) : ∀ c : List Bool, sr Rs (sr Rs c) = sr Rs c
  | [] => rfl
  | b :: w => by
    by_cases h : b :: w ∈ Rs
    · have e : sr Rs (b :: w) = b :: w := if_pos h
      rw [e, e]
    · have e : sr Rs (b :: w) = sr Rs w := if_neg h
      rw [e]
      exact sr_sr Rs w

/-- The word relative to a suffix. -/
def rel (v c : List Bool) : List Bool := c.take (c.length - v.length)

theorem rel_app (w v : List Bool) : rel v (w ++ v) = w := by
  unfold rel
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

/-! ### The proposition for older families -/

/-- The continued lists of an older family below a segment root. -/
def oL (𝒪 : Old g H N a r T) (Rs : Set (List Bool)) (v : List Bool) : List Bool → List (ℝ → ℂ) :=
  frz (Gs Rs T v) fun w => 𝒪.col (w ++ v)

theorem oL_on (𝒪 : Old g H N a r T) {Rs : Set (List Bool)} {v w : List Bool} (h : w ∈ Gs Rs T v) :
    oL 𝒪 Rs v w = 𝒪.col (w ++ v) := frz_on h

theorem oL_inh (𝒪 : Old g H N a r T) {Rs : Set (List Bool)} (hRs : 𝒪.Rst ⊆ Rs)
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) (v : List Bool) (b : Bool) (u : List Bool) :
    oL 𝒪 Rs v u <+: oL 𝒪 Rs v (b :: u) :=
  frz_inh (gs_parent hT v)
    (fun {b w} h => 𝒪.inherit (show b :: (w ++ v) ∈ T from h.2) fun h3 => (gs_step h).1 (hRs h3)) b u

theorem oL_prop (𝒪 : Old g H N a r T) {Rs : Set (List Bool)} {p : List (ℝ → ℂ) → Prop} {v : List Bool}
    (hv : v ∈ T) (h : ∀ w ∈ T, p (𝒪.col w)) (u : List Bool) : p (oL 𝒪 Rs v u) :=
  frz_prop (G := Gs Rs T v) (h v hv) (fun w hw => h _ hw.2) u

/-- Two lists as one family. -/
def pairL (A B : List Bool → List (ℝ → ℂ)) : Bool → List Bool → List (ℝ → ℂ)
  | true => A
  | false => B

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **Proposition 5.6 for the older families.**  In the low positions the arguments are
`U.val f₁ - U'.val f₁` and `V.val f₂ - V'.val f₂`; in the high positions `Oa`, `Ob` are the last updates.  The
new approximants `Pa c`, `Pb c` are defined on all cells of the tree.  On each segment of the common
refinement `Rs` of the older segments they are the delayed approximants of `prop_5_6`. -/
theorem prop_5_6_old {κ : Type*} (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ c₁ e : ℕ, ∀ (q₀ D₀ : ℝ), 2 < q₀ → 1 ≤ D₀ → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ (K : ℕ) (Pn Na Nb : ℕ) (εb Ma Mb : ℝ), (K : ℝ) ≤ X ^ e ∧ X ≤ K ∧ 1 ≤ Ma ∧ 1 ≤ Mb ∧
      0 < εb ∧ εb * (Ma + Real.exp X) ≤ Real.exp (-X) ∧
      Ma ≤ Real.exp ((K : ℝ) ^ c₁) ∧ Mb ≤ Real.exp ((K : ℝ) ^ c₁) ∧ (Pn : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
      (Na : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧ (Nb : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
      ∀ {H Q₀ : ℕ}, Real.log H ≤ X → (Q₀ : ℝ) ≤ Real.exp X → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ (U U' V V' Oa Ob : Old g H Q₀ a r T) {f₁ f₂ fa fb : ℝ → ℂ}, Measurable fa → Measurable fb →
      MemLp fa 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      MemLp fb 2 ((volume : Measure ℝ).restrict (Ro a r)) →
      (∀ w ∈ T, eLpNorm (nw a r w f₁) 2 Decomposition.ν0 ≤ 1) →
      (∀ w ∈ T, eLpNorm (nw a r w f₂) 2 Decomposition.ν0 ≤ 1) →
      (∀ w ∈ T, eLpNorm (nw a r w fa) (ENNReal.ofReal q₀) Decomposition.ν0 ≤ 1) →
      (∀ w ∈ T, eLpNorm (nw a r w fb) (ENNReal.ofReal q₀) Decomposition.ν0 ≤ 1) →
      ∃ (Rs : Set (List Bool)) (Pa Pb : List Bool → ℝ → ℂ),
        (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ fa (Pa w) (Real.exp (-(2 * X))) Ma) ∧
        (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ fb (Pb w) εb Mb) ∧
        (U.Rst ⊆ Rs ∧ U'.Rst ⊆ Rs ∧ V.Rst ⊆ Rs ∧ V'.Rst ⊆ Rs ∧ Oa.Rst ⊆ Rs ∧ Ob.Rst ⊆ Rs) ∧
        (∀ F : Finset (List Bool), (∀ v ∈ F, v ∈ T ∧ sr Rs v = v) → ∑ v ∈ F, cr r v ≤ 7 * r) ∧
        (∀ v ∈ T, sr Rs v = v → ∃ (pa pb : List Bool → List (ℝ → ℂ))
          (𝒢a : Delayed g Na Na q₀ D₀ (Real.exp (-(2 * X))) (ca a r v) (cr r v) (Real.exp K) K Pn
            (Gs Rs T v) fa pa)
          (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v) (cr r v) (Real.exp K) K Pn (Gs Rs T v) fb pb),
          (Pre g K Pn pa ∧ Pre g K Pn pb) ∧ ∀ w ∈ Gs Rs T v, Pa (w ++ v) = dly (ca a r v) (cr r v) fa pa K (𝒢a.col w) w ∧
            Pb (w ++ v) = dly (ca a r v) (cr r v) fb pb K (𝒢b.col w) w) ∧
        ∀ {N' : Finset ℤ}, N' ⊆ N →
        ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N' J q A dp m →
        InRoot N' J dp m → (∀ n ∈ N', ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
        ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, D₀ ≤ Real.exp X → (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
        (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
          ∑ n ∈ N', ∑ k ∈ J n, trm (q n) (kr n k) i₁ i₂ i j
            (fun y => U.val f₁ (wd (dp n) (m n k)) y - U'.val f₁ (wd (dp n) (m n k)) y)
            (fun y => V.val f₂ (wd (dp n) (m n k)) y - V'.val f₂ (wd (dp n) (m n k)) y)
            (fun y => fa y - Oa.val fa (wd (dp n) (m n k)) y)
            (fun y => fb y - Ob.val fb (wd (dp n) (m n k)) y)
            (fun y => Pa (wd (dp n) (m n k)) y - Oa.val fa (wd (dp n) (m n k)) y)
            (fun y => Pb (wd (dp n) (m n k)) y - Ob.val fb (wd (dp n) (m n k)) y) ≤
          7 * (Real.exp (-X) * r) := by
  classical
  obtain ⟨c₁, e, h56⟩ := prop_5_6 (κ := κ) hLSS hg hc hc2
  refine ⟨c₁, e, fun q₀ D₀ hq₀ hD₀ => ?_⟩
  obtain ⟨X₀, hX₀, h56⟩ := h56 q₀ D₀ hq₀ hD₀
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨K, Pn, Na, Nb, εb, Ma, Mb, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, h56⟩ := h56 X hX
  refine ⟨K, Pn, Na, Nb, εb, Ma, Mb, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, ?_⟩
  intro H Q₀ hH hQ₀ i₁ i₂ i j hij N q hq0 hq a r hr T hT U U' V V' Oa Ob f₁ f₂ fa fb ma mb hfa hfb n₁ n₂
    nfa nfb
  obtain ⟨Rs, hRs⟩ : ∃ Rs : Set (List Bool),
      Rs = U.Rst ∪ (U'.Rst ∪ (V.Rst ∪ (V'.Rst ∪ (Oa.Rst ∪ Ob.Rst)))) := ⟨_, rfl⟩
  have sU : U.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inl h
  have sU' : U'.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inr (Or.inl h)
  have sV : V.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inr (Or.inr (Or.inl h))
  have sV' : V'.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  have sOa : Oa.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have sOb : Ob.Rst ⊆ Rs := by
    rw [hRs]
    exact fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- each segment
  have hseg : ∀ v : List Bool, ∃ P : (List Bool → ℝ → ℂ) × (List Bool → ℝ → ℂ), v ∈ T → sr Rs v = v →
      (∀ w ∈ Gs Rs T v, IsApp (ca a r (w ++ v)) (cr r (w ++ v)) q₀ D₀ fa (P.1 w)
        (Real.exp (-(2 * X))) Ma) ∧
      (∀ w ∈ Gs Rs T v, IsApp (ca a r (w ++ v)) (cr r (w ++ v)) q₀ D₀ fb (P.2 w) εb Mb) ∧
      (∃ (pa pb : List Bool → List (ℝ → ℂ))
        (𝒢a : Delayed g Na Na q₀ D₀ (Real.exp (-(2 * X))) (ca a r v) (cr r v) (Real.exp K) K Pn
          (Gs Rs T v) fa pa)
        (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v) (cr r v) (Real.exp K) K Pn (Gs Rs T v) fb pb),
        (Pre g K Pn pa ∧ Pre g K Pn pb) ∧ ∀ w, P.1 w = dly (ca a r v) (cr r v) fa pa K (𝒢a.col w) w ∧
          P.2 w = dly (ca a r v) (cr r v) fb pb K (𝒢b.col w) w) ∧
      ∀ {N' : Finset ℤ}, N' ⊆ N →
        ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N' J q A dp m →
        InRoot N' J dp m → (∀ n ∈ N', ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
        ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, D₀ ≤ Real.exp X → (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
        (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
          ∑ n ∈ Ns N' dp v, ∑ k ∈ Jseg Rs J dp m v n, trm (q n) (kr n k) i₁ i₂ i j
            (fun y => U.val f₁ (wd (dp n) (m n k)) y - U'.val f₁ (wd (dp n) (m n k)) y)
            (fun y => V.val f₂ (wd (dp n) (m n k)) y - V'.val f₂ (wd (dp n) (m n k)) y)
            (fun y => fa y - Oa.val fa (wd (dp n) (m n k)) y)
            (fun y => fb y - Ob.val fb (wd (dp n) (m n k)) y)
            (fun y => P.1 (rel v (wd (dp n) (m n k))) y - Oa.val fa (wd (dp n) (m n k)) y)
            (fun y => P.2 (rel v (wd (dp n) (m n k))) y - Ob.val fb (wd (dp n) (m n k)) y) ≤
          Real.exp (-X) * cr r v := by
    intro v
    by_cases hvv : v ∈ T ∧ sr Rs v = v
    swap
    · exact ⟨(fun _ _ => 0, fun _ _ => 0), fun h1 h2 => absurd ⟨h1, h2⟩ hvv⟩
    obtain ⟨hvT, hvs⟩ := hvv
    have hroot : Ro (ca a r v) (cr r v) ⊆ Ro a r := cc_sub_root hr v
    have hG0 : [] ∈ Gs Rs T v := ⟨hvs, hvT⟩
    have hnw : ∀ (f : ℝ → ℂ) (w : List Bool), nw (ca a r v) (cr r v) w f = nw a r (w ++ v) f := by
      intro f w
      show VonNeumann.nrm (ca (ca a r v) (cr r v) w) (cr (cr r v) w) f =
        VonNeumann.nrm (ca a r (w ++ v)) (cr r (w ++ v)) f
      rw [ca_app, cr_app]
    have hlow : ∀ (A B : Old g H Q₀ a r T) (u : List Bool),
        ∀ φ ∈ lst (pairL (oL A Rs v) (oL B Rs v)) u, φ ∈ LowCol g H := by
      intro A B u φ hφ
      rcases List.mem_append.1 hφ with h | h
      · exact oL_prop A (p := fun l => ∀ φ ∈ l, φ ∈ LowCol g H) hvT A.low u φ h
      · exact oL_prop B (p := fun l => ∀ φ ∈ l, φ ∈ LowCol g H) hvT B.low u φ h
    have hinh : ∀ (A B : Old g H Q₀ a r T), A.Rst ⊆ Rs → B.Rst ⊆ Rs → ∀ t b u,
        pairL (oL A Rs v) (oL B Rs v) t u <+: pairL (oL A Rs v) (oL B Rs v) t (b :: u) := by
      intro A B hA hB t b u
      cases t with
      | true => exact oL_inh A hA hT v b u
      | false => exact oL_inh B hB hT v b u
    have hnum : ∀ (A B : Old g H Q₀ a r T), ∀ t u,
        (pairL (oL A Rs v) (oL B Rs v) t u).length ≤ Q₀ := by
      intro A B t u
      cases t with
      | true => exact oL_prop A (p := fun l => l.length ≤ Q₀) hvT A.count u
      | false => exact oL_prop B (p := fun l => l.length ≤ Q₀) hvT B.count u
    have hold : ∀ O : Old g H Q₀ a r T, O.Rst ⊆ Rs → Lists (pairL (fun _ => []) (oL O Rs v)) 1 Q₀ := by
      intro O hO
      refine ⟨fun t b u => ?_, fun u ψ h => absurd h List.not_mem_nil, fun u =>
        oL_prop O (p := fun l => ∀ φ ∈ l, φ ∈ Col) hvT O.bdd u, fun t u => ?_⟩
      · cases t with
        | true => exact List.prefix_rfl
        | false => exact oL_inh O hO hT v b u
      · cases t with
        | true => exact Nat.zero_le _
        | false => exact oL_prop O (p := fun l => l.length ≤ Q₀) hvT O.count u
    obtain ⟨pa, pb, 𝒢a, 𝒢b, g0, g1, g2, g3⟩ := h56 hH hQ₀ i₁ i₂ hij (N := N) hq0 hq (cr_pos hr v) (Gs Rs T v)
      hG0 (gs_parent hT v) (hinh U U' sU sU') (hinh V V' sV sV') (hnum U U') (hnum V V') (hlow U U')
      (hlow V V') (hold Oa sOa) (hold Ob sOb) (co₁ := fun u => dco U U' f₁ (u ++ v))
      (co₂ := fun u => dco V V' f₂ (u ++ v)) (fun u j => dco_le U U' n₁ (u ++ v) j)
      (fun u j => dco_le V V' n₂ (u ++ v) j) ma mb
      (hfa.mono_measure (Measure.restrict_mono hroot le_rfl))
      (hfb.mono_measure (Measure.restrict_mono hroot le_rfl))
      (fun w hw => by rw [hnw]; exact nfa _ hw.2) (fun w hw => by rw [hnw]; exact nfb _ hw.2)
    refine ⟨(fun w => dly (ca a r v) (cr r v) fa pa K (𝒢a.col w) w,
      fun w => dly (ca a r v) (cr r v) fb pb K (𝒢b.col w) w), fun _ _ => ⟨fun w hw => ?_, fun w hw => ?_,
        ⟨pa, pb, 𝒢a, 𝒢b, g0, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩⟩
    · have h1 := g1 w hw
      rwa [ca_app, cr_app] at h1
    · have h1 := g2 w hw
      rwa [ca_app, cr_app] at h1
    intro N' hNN J A dp m hCe hR hJT kr hDX hkr hadm
    have hJJ : ∀ n, Jseg Rs J dp m v n ⊆ Js J dp m v n := fun n k hk => (mem_jseg.1 hk).1
    have hC0 := cells_sub hCe v
    have hCv : Cells (ca a r v) (cr r v) (Ns N' dp v) (Jseg Rs J dp m v) q A (ds dp v) (ms dp m v) :=
      ⟨hC0.size, fun n hn k hk => hC0.pos n hn k (hJJ n hk), hC0.inj, hC0.disj⟩
    have hRv : InRoot (Ns N' dp v) (Jseg Rs J dp m v) (ds dp v) (ms dp m v) := fun n hn k hk =>
      root_sub hR v n hn k (hJJ n hk)
    have hword : ∀ n ∈ Ns N' dp v, ∀ k ∈ Jseg Rs J dp m v n,
        wd (dp n) (m n k) = wd (ds dp v n) (ms dp m v n k) ++ v := fun n hn k hk =>
      (wd_sub hR hn (hJJ n hk)).1
    have hGw : ∀ n ∈ Ns N' dp v, ∀ k ∈ Jseg Rs J dp m v n,
        wd (ds dp v n) (ms dp m v n k) ∈ Gs Rs T v := by
      intro n hn k hk
      refine ⟨?_, ?_⟩
      · rw [← hword n hn k hk]
        exact (mem_jseg.1 hk).2
      · rw [← hword n hn k hk]
        exact hJT n (Finset.mem_filter.1 hn).1 k (Finset.mem_filter.1 (hJJ n hk)).1
    have h := g3 ((Finset.filter_subset _ _).trans hNN) hCv hRv hGw hDX hkr hadm
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    -- the cell relative to the segment root
    have e1 := hword n hn k hk
    have hwG := hGw n hn k hk
    set w := wd (ds dp v n) (ms dp m v n k) with hw
    have hpts : ∀ y ∈ Cl (A n k) (q n), y ∈ CC (ca a r v) (cr r v) w := by
      intro y hy
      obtain ⟨_, x2⟩ := cell_root (cr_pos hr v) hCv hRv hn hk hy
      refine (cc_iff (cr_pos hr v) w y).2 ?_
      rw [hw, wd_length, lIdx_wd _ (hRv n hn k hk).1 (hRv n hn k hk).2]
      exact x2
    have d1 : ∀ (A B : Old g H Q₀ a r T) (f : ℝ → ℂ) (y : ℝ),
        A.val f (wd (dp n) (m n k)) y - B.val f (wd (dp n) (m n k)) y =
          LocalFit.phys (lst (pairL (oL A Rs v) (oL B Rs v)) w) (dco A B f (w ++ v)) y := by
      intro A B f y
      have e2 : lst (pairL (oL A Rs v) (oL B Rs v)) w = A.col (w ++ v) ++ B.col (w ++ v) := by
        show oL A Rs v w ++ oL B Rs v w = _
        rw [oL_on A hwG, oL_on B hwG]
      rw [e1, e2, phys_diff A B f hwG.2 y]
    have d2 : ∀ (O : Old g H Q₀ a r T) (f : ℝ → ℂ), ∀ y ∈ Cl (A n k) (q n),
        O.val f (wd (dp n) (m n k)) y =
          dlL (ca a r v) (cr r v) f (pairL (fun _ => []) (oL O Rs v)) 0 w y := by
      intro O f y hy
      have e2 : lst (pairL (fun _ => []) (oL O Rs v)) w = O.col (w ++ v) := by
        show [] ++ oL O Rs v w = _
        rw [List.nil_append, oL_on O hwG]
      have h1 := dlL_on (f := f) (L := pairL (fun _ => []) (oL O Rs v)) (K := 0) (cr_pos hr v) (c := w)
        (v := []) (TreeFit.mem_lev.2 rfl) (hpts y hy)
      rw [List.nil_append, e2] at h1
      rw [h1, e1]
      show LocalFit.phys (O.col (w ++ v)) (cf a r f (w ++ v) (O.col (w ++ v))) y = _
      unfold LocalFit.cf
      rw [ca_app, cr_app]
    have d3 : rel v (wd (dp n) (m n k)) = w := by rw [e1, rel_app]
    have d4 : ∀ (O : Old g H Q₀ a r T) (f : ℝ → ℂ), ∀ y ∈ Cl (A n k) (q n),
        f y - O.val f (wd (dp n) (m n k)) y =
          f y - dlL (ca a r v) (cr r v) f (pairL (fun _ => []) (oL O Rs v)) 0 w y := fun O f y hy => by
      rw [d2 O f y hy]
    have d5 : ∀ (O : Old g H Q₀ a r T) (f : ℝ → ℂ) (W : List Bool → ℝ → ℂ), ∀ y ∈ Cl (A n k) (q n),
        W (rel v (wd (dp n) (m n k))) y - O.val f (wd (dp n) (m n k)) y =
          W w y - dlL (ca a r v) (cr r v) f (pairL (fun _ => []) (oL O Rs v)) 0 w y := fun O f W y hy => by
      rw [d2 O f y hy, d3]
    have key := trm_congr (hkr n k) (hq0 n) hc i₁ i₂ hij (fun y _ => d1 U U' f₁ y) (fun y _ => d1 V V' f₂ y)
      (A := fun y => fa y - Oa.val fa (wd (dp n) (m n k)) y)
      (B := fun y => fb y - Ob.val fb (wd (dp n) (m n k)) y)
      (A' := fun y => dly (ca a r v) (cr r v) fa pa K (𝒢a.col (rel v (wd (dp n) (m n k))))
        (rel v (wd (dp n) (m n k))) y - Oa.val fa (wd (dp n) (m n k)) y)
      (B' := fun y => dly (ca a r v) (cr r v) fb pb K (𝒢b.col (rel v (wd (dp n) (m n k))))
        (rel v (wd (dp n) (m n k))) y - Ob.val fb (wd (dp n) (m n k)) y)
      (E := fun y => fa y - dlL (ca a r v) (cr r v) fa (pairL (fun _ => []) (oL Oa Rs v)) 0 w y)
      (F := fun y => fb y - dlL (ca a r v) (cr r v) fb (pairL (fun _ => []) (oL Ob Rs v)) 0 w y)
      (E' := fun y => dly (ca a r v) (cr r v) fa pa K (𝒢a.col w) w y -
        dlL (ca a r v) (cr r v) fa (pairL (fun _ => []) (oL Oa Rs v)) 0 w y)
      (F' := fun y => dly (ca a r v) (cr r v) fb pb K (𝒢b.col w) w y -
        dlL (ca a r v) (cr r v) fb (pairL (fun _ => []) (oL Ob Rs v)) 0 w y)
      (d4 Oa fa) (d4 Ob fb) (d5 Oa fa fun u => dly (ca a r v) (cr r v) fa pa K (𝒢a.col u) u)
      (d5 Ob fb fun u => dly (ca a r v) (cr r v) fb pb K (𝒢b.col u) u)
    exact key
  choose P hP using hseg
  -- the approximants on all cells
  have hsplit : ∀ w ∈ T, sr Rs w ∈ T ∧ sr Rs (sr Rs w) = sr Rs w ∧
      rel (sr Rs w) w ++ sr Rs w = w ∧ rel (sr Rs w) w ∈ Gs Rs T (sr Rs w) := by
    intro w hw
    have h1 := sr_suffix (Rs := Rs) w
    have h2 : rel (sr Rs w) w ++ sr Rs w = w := by
      obtain ⟨u, hu⟩ := h1
      have h3 := rel_app u (sr Rs w)
      rw [hu] at h3
      rw [h3]
      exact hu
    refine ⟨suffix_mem hT h1 hw, sr_sr Rs w, h2, ?_, ?_⟩
    · rw [h2]
    · rw [h2]
      exact hw
  have hpack : ∀ F : Finset (List Bool), (∀ v ∈ F, v ∈ T ∧ sr Rs v = v) → ∑ v ∈ F, cr r v ≤ 7 * r := by
    intro F hF
    have hn0 : ∀ v, 0 ≤ cr r v := fun v => (cr_pos hr v).le
    have one : ∀ O : Old g H Q₀ a r T, ∑ v ∈ F.filter (· ∈ O.Rst), cr r v ≤ r := fun O =>
      O.packing _ fun v hv => ⟨(hF v (Finset.mem_filter.1 hv).1).1, (Finset.mem_filter.1 hv).2⟩
    have h1 : ∀ v ∈ F, cr r v ≤ (if v = [] then cr r v else 0) + ((if v ∈ U.Rst then cr r v else 0) +
        ((if v ∈ U'.Rst then cr r v else 0) + ((if v ∈ V.Rst then cr r v else 0) +
          ((if v ∈ V'.Rst then cr r v else 0) + ((if v ∈ Oa.Rst then cr r v else 0) +
            (if v ∈ Ob.Rst then cr r v else 0)))))) := by
      intro v hv
      have h0 := hn0 v
      have hi : ∀ p : Prop, [Decidable p] → 0 ≤ (if p then cr r v else 0) := by
        intro p _
        split_ifs
        · exact h0
        · exact le_rfl
      have i0 := hi (v = [])
      have i1 := hi (v ∈ U.Rst)
      have i2 := hi (v ∈ U'.Rst)
      have i3 := hi (v ∈ V.Rst)
      have i4 := hi (v ∈ V'.Rst)
      have i5 := hi (v ∈ Oa.Rst)
      have i6 := hi (v ∈ Ob.Rst)
      have h3 := sr_mem (Rs := Rs) v
      rw [(hF v hv).2, hRs] at h3
      rcases h3 with h | h | h | h | h | h | h
      · rw [if_pos h]
        linarith
      · rw [if_pos (c := v ∈ U.Rst) h]
        linarith
      · rw [if_pos (c := v ∈ U'.Rst) h]
        linarith
      · rw [if_pos (c := v ∈ V.Rst) h]
        linarith
      · rw [if_pos (c := v ∈ V'.Rst) h]
        linarith
      · rw [if_pos (c := v ∈ Oa.Rst) h]
        linarith
      · rw [if_pos (c := v ∈ Ob.Rst) h]
        linarith
    refine (Finset.sum_le_sum h1).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
    have h2 : ∑ v ∈ F.filter (fun v => v = []), cr r v ≤ r := by
      have h3 : F.filter (fun v => v = []) ⊆ {[]} := fun v hv =>
        Finset.mem_singleton.2 (Finset.mem_filter.1 hv).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun v _ _ => hn0 v).trans (le_of_eq ?_)
      rw [Finset.sum_singleton]
      unfold cr
      rw [List.length_nil, pow_zero, mul_one]
    linarith [one U, one U', one V, one V', one Oa, one Ob]
  refine ⟨Rs, fun w => (P (sr Rs w)).1 (rel (sr Rs w) w), fun w => (P (sr Rs w)).2 (rel (sr Rs w) w),
    fun w hw => ?_, fun w hw => ?_, ⟨sU, sU', sV, sV', sOa, sOb⟩, hpack, fun v hv hvs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsplit w hw
    have h5 := (hP _ h1 h2).1 _ h4
    rwa [h3] at h5
  · obtain ⟨h1, h2, h3, h4⟩ := hsplit w hw
    have h5 := (hP _ h1 h2).2.1 _ h4
    rwa [h3] at h5
  · obtain ⟨pa, pb, 𝒢a, 𝒢b, h7, h5⟩ := (hP v hv hvs).2.2.1
    refine ⟨pa, pb, 𝒢a, 𝒢b, h7, fun w hw => ?_⟩
    have h6 : sr Rs (w ++ v) = v := hw.1
    show (P (sr Rs (w ++ v))).1 (rel (sr Rs (w ++ v)) (w ++ v)) = _ ∧
      (P (sr Rs (w ++ v))).2 (rel (sr Rs (w ++ v)) (w ++ v)) = _
    rw [h6, rel_app]
    exact h5 w
  · intro N' hNN J A dp m hCe hR hJT kr hDX hkr hadm
    have hV : ∀ v ∈ Vseg Rs N' J dp m, v ∈ T ∧ sr Rs v = v := by
      intro v hv
      obtain ⟨n, hn, h1⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨h2, h3, _⟩ := hsplit _ (hJT n hn k hk)
      exact ⟨h2, h3⟩
    rw [sum_seg (dp := dp) (m := m) Rs]
    refine le_trans (Finset.sum_le_sum (g := fun v => Real.exp (-X) * cr r v) fun v hv =>
      le_trans (le_of_eq ?_) ((hP v (hV v hv).1 (hV v hv).2).2.2.2 hNN hCe hR hJT hDX hkr hadm)) ?_
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k hk => ?_
      have h1 : sr Rs (wd (dp n) (m n k)) = v := (mem_jseg.1 hk).2
      beta_reduce
      rw [h1]
    · rw [← Finset.mul_sum]
      calc _ ≤ Real.exp (-X) * (7 * r) :=
            mul_le_mul_of_nonneg_left (hpack _ hV) (Real.exp_pos _).le
        _ = _ := by ring

end Main

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Proposition 5.6 for the tuples of Lemma 5.5 (pp. 33–37)

The projections of all levels are adaptive families on one tree, so that every cell of the tree carries the
data `Levels` of Lemma 5.5, and the older levels in the arguments (8) are older families in the sense of
`Section05/Proposition5_6.lean`.

* `LevF`, `lvv` — the families of all levels and their projections on a cell;
* **`levels_exist`** — Lemma 5.4 at every level, with `k_{m+1} = k_m^{C+1}`; `levels_cell`;
* `lev_old` — level `m ≤ t` as an older family, with one common bound `exp X`;
* `hi_FF`, `tuple_slots`, `tup_FF` — the arguments (8), written with the permutation that puts the two low
  positions first;
* **`prop_5_6_tuple`** — Proposition 5.6 as in the paper, from `LengSahSawhney`: further segments of bounded
  total length, the new approximants, the pair estimates `exp(-k_t^θ)` for (9) on every cell, the local size,
  and the total replacement error from (8) to (9).
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Quasi
open VonNeumann (T16 hm)
open Detect (slots_ne)
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ### All levels -/

/-- One adaptive family for every level; level `m` belongs to position `slotOf m`. -/
abbrev LevF (g : ℕ) (Nn : ℕ → ℕ) (q D₀ Kk : ℝ) (C : ℕ) (a r : ℝ) (T : Set (List Bool))
    (F : Fin 4 → ℝ → ℂ) : Type :=
  ∀ m : ℕ, Adaptive g (Nn m) (Nn m) q D₀ (Real.exp (-kk Kk (C + 1) m)) a r T (F (slotOf m))

variable {g : ℕ} {Nn : ℕ → ℕ} {q D₀ Kk : ℝ} {C : ℕ} {a r : ℝ} {T : Set (List Bool)} {F : Fin 4 → ℝ → ℂ}

/-- The projections of all levels on the cell `w`. -/
def lvv (𝒜 : LevF g Nn q D₀ Kk C a r T F) (w : List Bool) (m : ℕ) : ℝ → ℂ :=
  LocalFit.phys ((𝒜 m).col w) ((𝒜 m).c w)

theorem one_le_kk {Kk : ℝ} (hK : 1 ≤ Kk) (C m : ℕ) : 1 ≤ kk Kk (C + 1) m :=
  hK.trans (kk_ge hK (Nat.succ_le_succ (Nat.zero_le C)) m)

/-- **Lemma 5.4 at every level.** -/
theorem levels_exist (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (q D₀ : ℝ), 2 < q → 1 ≤ D₀ → ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ Kk : ℝ, k₀ ≤ Kk →
      ∃ Nn : ℕ → ℕ, (∀ m, (Nn m : ℝ) ≤ Real.exp (kk Kk (C + 1) m ^ C)) ∧
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {F : Fin 4 → ℝ → ℂ}, (∀ e, Measurable (F e)) →
      (∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q) Decomposition.ν0 ≤ 1) →
      Nonempty (LevF g Nn q D₀ Kk C a r T F) := by
  haveI : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩
  obtain ⟨C, h54⟩ := lemma_5_4 hLSS hg
  refine ⟨C + 1, Nat.succ_le_succ (Nat.zero_le C), fun q D₀ hq hD => ?_⟩
  obtain ⟨k₀, hk₀, h54⟩ := h54 q D₀ hq hD
  refine ⟨k₀, hk₀, fun Kk hKk => ?_⟩
  have hK1 : 1 ≤ Kk := hk₀.trans hKk
  have hk : ∀ m, k₀ ≤ kk Kk (C + 1 + 1) m := fun m =>
    hKk.trans (kk_ge hK1 (Nat.succ_le_succ (Nat.zero_le _)) m)
  choose Nn hN hfam using fun m => h54 (kk Kk (C + 1 + 1) m) (hk m)
  refine ⟨Nn, fun m => (hN m).trans (Real.exp_le_exp.2 ?_), ?_⟩
  · exact pow_le_pow_right₀ (hk₀.trans (hk m)) (Nat.le_succ C)
  · intro a r hr T hT F mF nF
    exact ⟨fun m => (hfam m hr T hT (mF (slotOf m)) (nF (slotOf m))).some⟩

/-- **Every cell of the tree carries the levels of Lemma 5.5.** -/
theorem levels_cell (hq : 2 < q) (hK : 2 ≤ Kk) (hC : 1 ≤ C)
    (hN : ∀ m, (Nn m : ℝ) ≤ Real.exp (kk Kk (C + 1) m ^ C)) (mF : ∀ e, Measurable (F e))
    (nF : ∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q) Decomposition.ν0 ≤ 1)
    (𝒜 : LevF g Nn q D₀ Kk C a r T F) {w : List Bool} (hw : w ∈ T) :
    Levels (ca a r w) (cr r w) q D₀ Kk C F (lvv 𝒜 w) where
  hq := hq
  hK := hK
  hC := hC
  act := fun e => ⟨mF e, nF e w hw⟩
  app := fun m _ => (𝒜 m).isApp hw
    (Real.one_le_exp (pow_nonneg (zero_le_one.trans (one_le_kk (by linarith) C m)) C)) (hN m)

/-! ### Older levels as older families -/

/-- **Level `m`, or no projection, as an older family.** -/
theorem lev_old (hg : 1 ≤ g) (hr : 0 < r) (hq : 2 < q)
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T)
    (nF : ∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q) Decomposition.ν0 ≤ 1)
    (𝒜 : LevF g Nn q D₀ Kk C a r T F) {Q : ℕ} {m : ℕ} (h1 : trH (Nn m) ≤ Q) (h2 : Nn m ≤ Q) {e : Fin 4}
    (he : 1 ≤ m → slotOf m = e) :
    ∃ 𝒪 : Old g Q Q a r T, ∀ w ∈ T, 𝒪.val (F e) w = gz (lvv 𝒜 w) m := by
  by_cases h : 1 ≤ m
  · refine ⟨(Old.ofAdaptive hg hr hT (𝒜 m)).mono h1 h2, fun w hw => ?_⟩
    have e1 : gz (lvv 𝒜 w) m = lvv 𝒜 w m := if_pos h
    rw [e1, ← he h]
    exact (adaptive_val (𝒜 m) hw (two_of_q hq (nF _ w hw))).symm
  · refine ⟨Old.zero g Q Q a hr T, fun w _ => ?_⟩
    have e1 : gz (lvv 𝒜 w) m = fun _ => 0 := if_neg h
    rw [e1]
    exact Old.zero_val hr _ _

/-! ### The arguments (8) with the low positions first -/

/-- The form with two arguments moved into the kernel. -/
theorem hi_FF (r₀ : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (X₁ X₂ A B : ℝ → ℂ) :
    LocalForm.HI r₀ (fun x t => w x t * (X₁ (x + ((σ 0 : ℕ) : ℝ) * t) * X₂ (x + ((σ 1 : ℕ) : ℝ) * t)))
      (two (σ 2) (σ 3) A B) = FF r₀ w σ X₁ X₂ A B := by
  have hne : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
  rw [form_two hne]
  unfold FF LocalForm.HI
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  have e : ∏ j : Fin 4, Detect.Zs σ X₁ X₂ A B j (x + ((j : ℕ) : ℝ) * t) =
      X₁ (x + ((σ 0 : ℕ) : ℝ) * t) * X₂ (x + ((σ 1 : ℕ) : ℝ) * t) * A (x + ((σ 2 : ℕ) : ℝ) * t) *
        B (x + ((σ 3 : ℕ) : ℝ) * t) := by
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four]
    first
      | (rw [Detect.Zs_apply, Detect.Zs_apply, Detect.Zs_apply, Detect.Zs_apply]; done)
      | (rw [Detect.Zs_apply, Detect.Zs_apply, Detect.Zs_apply, Detect.Zs_apply]; rfl)
  show w x t * (X₁ (x + ((σ 0 : ℕ) : ℝ) * t) * X₂ (x + ((σ 1 : ℕ) : ℝ) * t)) *
      (A (x + ((σ 2 : ℕ) : ℝ) * t) * B (x + ((σ 3 : ℕ) : ℝ) * t)) =
    w x t * ∏ j : Fin 4, Detect.Zs σ X₁ X₂ A B j (x + ((j : ℕ) : ℝ) * t)
  rw [e]
  ring

/-- The positions of a tuple: the two low ones, and the last updates in the two others. -/
theorem tuple_slots {s₀ t : ℕ} (ht : 4 ≤ t) (hne : slotOf s₀ ≠ slotOf t) :
    ∃ (σ : Equiv.Perm (Fin 4)) (sa sb : ℕ), σ 0 = slotOf s₀ ∧ σ 1 = slotOf t ∧ σ 2 = slotOf sa ∧
      σ 3 = slotOf sb ∧ t - 3 ≤ sa ∧ sa < t ∧ t - 3 ≤ sb ∧ sb < t := by
  obtain ⟨σ, h0, h1⟩ := perm01 hne
  have key : ∀ k : Fin 4, k ≠ 1 → ∃ m, σ k = slotOf m ∧ t - 3 ≤ m ∧ m < t := by
    intro k hk
    obtain ⟨m, m1, m2, m3⟩ := last_update ht (σ k)
    refine ⟨m, m3.symm, ?_, m1⟩
    by_contra h
    have h2 : m = t - 4 := by omega
    rw [h2, slotOf_sub ht, ← h1] at m3
    exact hk (σ.injective m3).symm
  obtain ⟨sa, a1, a2, a3⟩ := key 2 (by decide)
  obtain ⟨sb, b1, b2, b3⟩ := key 3 (by decide)
  exact ⟨σ, sa, sb, h0, h1, a1, b1, a2, a3, b2, b3⟩

/-- **The arguments (8).** -/
theorem tup_FF {G : ℕ → ℝ → ℂ} {s₀ t sa sb : ℕ} {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = slotOf s₀)
    (h1 : σ 1 = slotOf t) (h2 : σ 2 = slotOf sa) (h3 : σ 3 = slotOf sb) (ha : t - 3 ≤ sa) (ha' : sa < t)
    (hb : t - 3 ≤ sb) (hb' : sb < t) (r₀ : ℝ) (w : ℝ → ℝ → ℂ) : LocalForm.HI r₀ w (tup F G t s₀) =
      FF r₀ w σ (inc G s₀) (inc G t) (rsd F G sa) (rsd F G sb) := by
  have e0 : tup F G t s₀ (σ 0) = inc G s₀ := by
    have hne : σ 0 ≠ slotOf t := by
      rw [← h1]
      exact slots_ne σ (by decide)
    unfold tup
    rw [Function.update_of_ne hne, h0, Function.update_self]
  have e1 : tup F G t s₀ (σ 1) = inc G t := by
    unfold tup
    rw [h1, Function.update_self]
  have ee : ∀ {k : Fin 4} {m : ℕ}, σ k = slotOf m → k ≠ 0 → k ≠ 1 → t - 3 ≤ m → m < t →
      tup F G t s₀ (σ k) = rsd F G m := by
    intro k m hk k0 k1 g1 g2
    have n0 : σ k ≠ slotOf s₀ := by
      rw [← h0]
      exact slots_ne σ k0
    have n1 : σ k ≠ slotOf t := by
      rw [← h1]
      exact slots_ne σ k1
    unfold tup
    rw [Function.update_of_ne n1, Function.update_of_ne n0, hk]
    exact res_eq t m g2 (by omega)
  rw [form_eq_FF r₀ w σ, e0, e1, ee h2 (by decide) (by decide) ha ha', ee h3 (by decide) (by decide) hb hb']

/-! ### The numbers -/

/-- `X = k_t^{3C+2}` dominates everything old. -/
theorem old_numbers {k : ℝ} (hk : 9 ≤ k) {C : ℕ} (hC : 1 ≤ C) {n : ℕ} (hn : (n : ℝ) ≤ Real.exp (k ^ C)) :
    n ≤ ⌊Real.exp (k ^ (3 * C + 2))⌋₊ ∧ trH n ≤ ⌊Real.exp (k ^ (3 * C + 2))⌋₊ ∧
      2 * Real.exp (k ^ C) ≤ Real.exp (k ^ (3 * C + 2)) ∧ 2 * k ≤ k ^ (3 * C + 2) := by
  have hk1 : 1 ≤ k := by linarith
  set y := k ^ C with hy
  have hy1 : 1 ≤ y := one_le_pow₀ hk1
  have hyk : k ≤ y := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ C := pow_le_pow_right₀ hk1 hC
  have hX : k ^ (3 * C + 2) = y ^ 3 * k ^ 2 := by
    rw [hy, pow_add, mul_comm 3 C, pow_mul]
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  have hyy : y ≤ y ^ 3 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have h81 : 81 * y ^ 3 ≤ k ^ (3 * C + 2) := by
    rw [hX]
    have h1 : (81 : ℝ) ≤ k ^ 2 := by nlinarith
    calc 81 * y ^ 3 = y ^ 3 * 81 := mul_comm _ _
      _ ≤ y ^ 3 * k ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hnX : (n : ℝ) ≤ Real.exp (k ^ (3 * C + 2)) :=
    hn.trans (Real.exp_le_exp.2 (by linarith))
  have hlog : Real.log n ≤ y := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 := Real.log_le_log (by exact_mod_cast h) hn
      rwa [Real.log_exp] at h1
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hy2 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have htr : Real.log (trH n) ≤ k ^ (3 * C + 2) := by
    refine (trH_log n).trans ?_
    have h1 : Real.log n * (4 + Real.log n ^ 2) ≤ y * (4 + y ^ 2) := by
      have h2 : Real.log n ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hl0 hlog 2
      exact mul_le_mul hlog (by linarith) (by positivity) (by linarith)
    have h3 : y * (4 + y ^ 2) = 4 * y + y ^ 3 := by ring
    linarith
  refine ⟨Nat.le_floor hnX, Nat.le_floor ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (trH n) with h | h
    · rw [h, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).1 htr
  · have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp y ≤ Real.exp 1 * Real.exp y :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (1 + y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · linarith

theorem theta_le {k : ℝ} (hk : 1 ≤ k) (C : ℕ) : k ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)) ≤ k := by
  have h1 : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le C))
  have h2 : 1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7) ≤ (1 : ℝ) :=
    (div_le_one (by linarith)).2 (by linarith)
  have h3 := Real.rpow_le_rpow_of_exponent_le hk h2
  rwa [Real.rpow_one] at h3

/-! ### Proposition 5.6 -/

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **Proposition 5.6 (Truncating the two high positions)**, from Theorem 4.7.  `𝒜` is the family of
projections of all levels, `k = k_t`, `X = k^{3C+2}`, and `(slotOf s₀, slotOf t)` are the low positions of
the tuple (8).  On every cell `w` of the tree, `Pa w` and `Pb w` are the new approximants; the arguments (9)
are `inc s₀`, `inc t`, `Pa - g_{a,prev}`, `Pb - g_{b,prev}`. -/
theorem prop_5_6_tuple {κ : Type*} (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ C c₁ e : ℕ, 1 ≤ C ∧ ∀ (q₀ D₀ : ℝ), 2 < q₀ → 1 ≤ D₀ → ∃ K₀ : ℝ, 9 ≤ K₀ ∧
    ∀ Kk : ℝ, K₀ ≤ Kk → ∃ Nn : ℕ → ℕ, (∀ m, (Nn m : ℝ) ≤ Real.exp (kk Kk (C + 1) m ^ C)) ∧
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {F : Fin 4 → ℝ → ℂ}, (∀ e, Measurable (F e)) →
      (∀ e, MemLp (F e) 2 ((volume : Measure ℝ).restrict (Ro a r))) →
      (∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q₀) Decomposition.ν0 ≤ 1) →
      ∃ 𝒜 : LevF g Nn q₀ D₀ Kk C a r T F,
        (∀ w ∈ T, Levels (ca a r w) (cr r w) q₀ D₀ Kk C F (lvv 𝒜 w)) ∧
        ∀ {s₀ t : ℕ}, 1 ≤ s₀ → s₀ < t → 12 ≤ t → slotOf s₀ ≠ slotOf t →
        ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
        ∃ (σ : Equiv.Perm (Fin 4)) (sa sb : ℕ), σ 0 = slotOf s₀ ∧ σ 1 = slotOf t ∧ σ 2 = slotOf sa ∧
          σ 3 = slotOf sb ∧ t - 3 ≤ sa ∧ sa < t ∧ t - 3 ≤ sb ∧ sb < t ∧
        ∃ (K Pn Na Nb : ℕ) (εb Ma Mb : ℝ), (K : ℝ) ≤ (kk Kk (C + 1) t ^ (3 * C + 2)) ^ e ∧
          kk Kk (C + 1) t ^ (3 * C + 2) ≤ K ∧ Ma ≤ Real.exp ((K : ℝ) ^ c₁) ∧ Mb ≤ Real.exp ((K : ℝ) ^ c₁) ∧
          (Pn : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧ (Na : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
          (Nb : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) ∧
        ∃ (Rs : Set (List Bool)) (Pa Pb : List Bool → ℝ → ℂ),
          -- the new approximants
          (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ (F (slotOf sa)) (Pa w)
            (Real.exp (-(2 * kk Kk (C + 1) t ^ (3 * C + 2)))) Ma) ∧
          (∀ w ∈ T, IsApp (ca a r w) (cr r w) q₀ D₀ (F (slotOf sb)) (Pb w) εb Mb) ∧
          -- the further segments
          (∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ T ∧ sr Rs v = v) → ∑ v ∈ F', cr r v ≤ 7 * r) ∧
          (∀ v ∈ T, sr Rs v = v → ∃ (pa pb : List Bool → List (ℝ → ℂ))
            (𝒢a : Delayed g Na Na q₀ D₀ (Real.exp (-(2 * kk Kk (C + 1) t ^ (3 * C + 2)))) (ca a r v) (cr r v)
              (Real.exp K) K Pn (Gs Rs T v) (F (slotOf sa)) pa)
            (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v) (cr r v) (Real.exp K) K Pn (Gs Rs T v)
              (F (slotOf sb)) pb), (Pre g K Pn pa ∧ Pre g K Pn pb) ∧ ∀ w ∈ Gs Rs T v,
              Pa (w ++ v) = dly (ca a r v) (cr r v) (F (slotOf sa)) pa K (𝒢a.col w) w ∧
              Pb (w ++ v) = dly (ca a r v) (cr r v) (F (slotOf sb)) pb K (𝒢b.col w) w) ∧
          -- the older projections
          (∃ U U' V V' Oa Ob : Old g ⌊Real.exp (kk Kk (C + 1) t ^ (3 * C + 2))⌋₊
              ⌊Real.exp (kk Kk (C + 1) t ^ (3 * C + 2))⌋₊ a r T,
            (U.Rst ⊆ Rs ∧ U'.Rst ⊆ Rs ∧ V.Rst ⊆ Rs ∧ V'.Rst ⊆ Rs ∧ Oa.Rst ⊆ Rs ∧ Ob.Rst ⊆ Rs) ∧
            ∀ w ∈ T, (inc (lvv 𝒜 w) s₀ = fun y => U.val (F (slotOf s₀)) w y - U'.val (F (slotOf s₀)) w y) ∧
              (inc (lvv 𝒜 w) t = fun y => V.val (F (slotOf t)) w y - V'.val (F (slotOf t)) w y) ∧
              (nwa (lvv 𝒜 w) sa (Pa w) = fun y => Pa w y - Oa.val (F (slotOf sa)) w y) ∧
              nwa (lvv 𝒜 w) sb (Pb w) = fun y => Pb w y - Ob.val (F (slotOf sb)) w y) ∧
          -- the pair estimates for (9)
          (∀ w ∈ T, ∀ {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}, Opp (ca a r w) (cr r w) D₀ ker u v →
            ∀ τ : Equiv.Perm (Fin 4),
              ‖FF (cr r w) ker τ (inc (lvv 𝒜 w) s₀) (inc (lvv 𝒜 w) t) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) ∧
              ‖FF (cr r w) ker τ (inc (lvv 𝒜 w) s₀) (nwa (lvv 𝒜 w) sa (Pa w)) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) ∧
              ‖FF (cr r w) ker τ (inc (lvv 𝒜 w) s₀) (nwa (lvv 𝒜 w) sb (Pb w)) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) ∧
              ‖FF (cr r w) ker τ (inc (lvv 𝒜 w) t) (nwa (lvv 𝒜 w) sa (Pa w)) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) ∧
              ‖FF (cr r w) ker τ (inc (lvv 𝒜 w) t) (nwa (lvv 𝒜 w) sb (Pb w)) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) ∧
              ‖FF (cr r w) ker τ (nwa (lvv 𝒜 w) sa (Pa w)) (nwa (lvv 𝒜 w) sb (Pb w)) u v‖ ≤
                Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))) ∧
          -- the local size
          (∀ w ∈ T, eLpNorm (nw a r w (inc (lvv 𝒜 w) s₀)) 2 Decomposition.ν0 ≤ 2 ∧
            eLpNorm (nw a r w (inc (lvv 𝒜 w) t)) 2 Decomposition.ν0 ≤ 2 ∧
            eLpNorm (nw a r w (nwa (lvv 𝒜 w) sa (Pa w))) 2 Decomposition.ν0 ≤ 2 ∧
            eLpNorm (nw a r w (nwa (lvv 𝒜 w) sb (Pb w))) 2 Decomposition.ν0 ≤ 2) ∧
          -- the replacement of (8) by (9)
          ∀ {N' : Finset ℤ}, N' ⊆ N →
          ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N' J q A dp m →
          InRoot N' J dp m → (∀ n ∈ N', ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
          ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
          (∀ n k, VonNeumann.Admissible (A n k) (q n) D₀ (kr n k)) →
            ∑ n ∈ N', ∑ k ∈ J n, q n *
              ‖LocalForm.HI (q n) (kr n k) (tup F (lvv 𝒜 (wd (dp n) (m n k))) t s₀) -
                FF (q n) (kr n k) σ (inc (lvv 𝒜 (wd (dp n) (m n k))) s₀)
                  (inc (lvv 𝒜 (wd (dp n) (m n k))) t)
                  (nwa (lvv 𝒜 (wd (dp n) (m n k))) sa (Pa (wd (dp n) (m n k))))
                  (nwa (lvv 𝒜 (wd (dp n) (m n k))) sb (Pb (wd (dp n) (m n k))))‖ ≤
              7 * (Real.exp (-(kk Kk (C + 1) t ^ (3 * C + 2))) * r) := by
  obtain ⟨C, hC, hlev⟩ := levels_exist hLSS hg
  obtain ⟨c₁, e, hold⟩ := prop_5_6_old (κ := κ) hLSS hg hc hc2
  refine ⟨C, c₁, e, hC, fun q₀ D₀ hq₀ hD₀ => ?_⟩
  obtain ⟨k₀, hk₀, hlev⟩ := hlev q₀ D₀ hq₀ hD₀
  obtain ⟨X₀, hX₀, hold⟩ := hold q₀ D₀ hq₀ hD₀
  refine ⟨9 + k₀ + X₀ + D₀, by linarith, fun Kk hKk => ?_⟩
  obtain ⟨Nn, hNn, hlev⟩ := hlev Kk (by linarith)
  refine ⟨Nn, hNn, ?_⟩
  intro a r hr T hT F mF lF nF
  obtain ⟨𝒜⟩ := hlev hr T hT mF nF
  have hLv : ∀ w ∈ T, Levels (ca a r w) (cr r w) q₀ D₀ Kk C F (lvv 𝒜 w) := fun w hw =>
    levels_cell hq₀ (by linarith) hC hNn mF nF 𝒜 hw
  refine ⟨𝒜, hLv, ?_⟩
  intro s₀ t hs hst ht hne N q hq0 hq
  obtain ⟨σ, sa, sb, h0, h1, h2, h3, a1, a2, b1, b2⟩ := tuple_slots (by omega : 4 ≤ t) hne
  -- the parameters
  have hKk1 : 1 ≤ Kk := by linarith
  have hC1 : 1 ≤ C + 1 := Nat.succ_le_succ (Nat.zero_le C)
  obtain ⟨k, hkdef⟩ : ∃ k, k = kk Kk (C + 1) t := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = k ^ (3 * C + 2) := ⟨_, rfl⟩
  have hkK : Kk ≤ k := by
    rw [hkdef]
    exact kk_ge hKk1 hC1 t
  have hk9 : 9 ≤ k := by linarith
  have hnum : ∀ m, m ≤ t → trH (Nn m) ≤ ⌊Real.exp X⌋₊ ∧ Nn m ≤ ⌊Real.exp X⌋₊ := by
    intro m hmt
    have h4 : (Nn m : ℝ) ≤ Real.exp (k ^ C) := by
      refine (hNn m).trans (Real.exp_le_exp.2 ?_)
      rw [hkdef]
      exact pow_le_pow_left₀ (zero_le_one.trans (one_le_kk hKk1 C m)) (kk_mono hKk1 hC1 hmt) C
    have h5 := old_numbers hk9 hC h4
    rw [hXdef]
    exact ⟨h5.2.1, h5.1⟩
  have h00 : ((0 : ℕ) : ℝ) ≤ Real.exp (k ^ C) := by
    rw [Nat.cast_zero]
    exact (Real.exp_pos _).le
  obtain ⟨_, _, hMo, h2k⟩ := old_numbers hk9 hC h00
  rw [← hXdef] at hMo h2k
  have hkX : k ≤ X := by linarith
  have hXX : X₀ ≤ X := by linarith
  have hDX : D₀ ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hfl : ((⌊Real.exp X⌋₊ : ℕ) : ℝ) ≤ Real.exp X := Nat.floor_le (Real.exp_pos _).le
  have hHX : Real.log (⌊Real.exp X⌋₊ : ℕ) ≤ X := by
    have h4 : 0 < ⌊Real.exp X⌋₊ := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
    have h5 := Real.log_le_log (by exact_mod_cast h4) hfl
    rwa [Real.log_exp] at h5
  obtain ⟨K, Pn, Na, Nb, εb, Ma, Mb, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, hold⟩ := hold X hXX
  -- the older families
  have hg1 : 1 ≤ g := by omega
  have old : ∀ m, m ≤ t → ∀ e : Fin 4, (1 ≤ m → slotOf m = e) →
      ∃ 𝒪 : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T, ∀ w ∈ T, 𝒪.val (F e) w = gz (lvv 𝒜 w) m :=
    fun m hmt e he => lev_old hg1 hr hq₀ hT nF 𝒜 (hnum m hmt).1 (hnum m hmt).2 he
  have prev : ∀ m, 1 ≤ m - 4 → slotOf (m - 4) = slotOf m := fun m h => slotOf_sub (by omega)
  obtain ⟨U, hU⟩ := old s₀ hst.le (slotOf s₀) fun _ => rfl
  obtain ⟨U', hU'⟩ := old (s₀ - 4) (by omega) (slotOf s₀) (prev s₀)
  obtain ⟨V, hV⟩ := old t le_rfl (slotOf t) fun _ => rfl
  obtain ⟨V', hV'⟩ := old (t - 4) (by omega) (slotOf t) (prev t)
  obtain ⟨Oa, hOa⟩ := old sa a2.le (slotOf sa) fun _ => rfl
  obtain ⟨Ob, hOb⟩ := old sb b2.le (slotOf sb) fun _ => rfl
  have hab : σ 2 ≠ σ 3 := slots_ne σ (by decide)
  have n2 : ∀ e : Fin 4, ∀ w ∈ T, eLpNorm (nw a r w (F e)) 2 Decomposition.ν0 ≤ 1 := fun e w hw =>
    two_of_q hq₀ (nF e w hw)
  obtain ⟨Rs, Pa, Pb, p1, p2, p0, p3, p4, p5⟩ := hold hHX hfl (σ 0) (σ 1) hab (N := N) hq0 hq hr T hT U U' V V'
    Oa Ob (mF (slotOf sa)) (mF (slotOf sb)) (lF (slotOf sa)) (lF (slotOf sb)) (n2 (slotOf s₀))
    (n2 (slotOf t)) (nF (slotOf sa)) (nF (slotOf sb))
  rw [← hkdef, ← hXdef]
  refine ⟨σ, sa, sb, h0, h1, h2, h3, a1, a2, b1, b2, K, Pn, Na, Nb, εb, Ma, Mb, k1, k2, k7, k8, k9, k10, k11,
    Rs, Pa, Pb, p1, p2, p3, p4, ⟨U, U', V, V', Oa, Ob, p0, fun w hw => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [hU _ hw, hU' _ hw]
    rfl
  · rw [hV _ hw, hV' _ hw]
    rfl
  · rw [hOa _ hw]
    rfl
  · rw [hOb _ hw]
    rfl
  · -- the pairs
    intro w hw ker u v hO τ
    have hθ := theta_le (by linarith : 1 ≤ k) C
    have hMo' : Mold Kk C t ≤ Real.exp X := by
      unfold Mold
      rw [← hkdef]
      exact hMo
    have hη : Real.exp (-X) ≤ Real.exp (-(2 * k ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) :=
      Real.exp_le_exp.2 (by linarith)
    have hA : Real.exp (-(2 * X)) * Mold Kk C t ≤
        Real.exp (-(2 * kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) := by
      rw [← hkdef]
      refine le_trans ?_ hη
      calc _ ≤ Real.exp (-(2 * X)) * Real.exp X :=
            mul_le_mul_of_nonneg_left hMo' (Real.exp_pos _).le
        _ = Real.exp (-X) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hB : εb * (Ma + Mold Kk C t) ≤
        Real.exp (-(2 * kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) := by
      rw [← hkdef]
      exact le_trans ((mul_le_mul_of_nonneg_left (by linarith) k5.le).trans k6) hη
    have na : slotOf s₀ ≠ slotOf sa := by
      rw [← h0, ← h2]
      exact slots_ne σ (by decide)
    have nb : slotOf s₀ ≠ slotOf sb := by
      rw [← h0, ← h3]
      exact slots_ne σ (by decide)
    have nab : slotOf sa ≠ slotOf sb := by
      rw [← h2, ← h3]
      exact slots_ne σ (by decide)
    have h := prop_5_6_pairs (hLv w hw) (by linarith) hO hs hst ht hne a1 a2 b1 b2 na nb nab (p1 w hw)
      (p2 w hw) k5.le hA hB τ
    rw [hkdef]
    exact h
  · intro w hw
    exact ⟨inc_two (hLv w hw) s₀, inc_two (hLv w hw) t, new_size (hLv w hw) sa (p1 w hw),
      new_size (hLv w hw) sb (p2 w hw)⟩
  · intro N' hNN J A dp m hCe hR hJT kr hkr hadm
    refine le_trans (le_of_eq ?_) (p5 hNN hCe hR hJT hDX hkr hadm)
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k' hk' => ?_
    have hwT := hJT n hn k' hk'
    set W := wd (dp n) (m n k') with hW
    have f1 : inc (lvv 𝒜 W) s₀ = fun y => U.val (F (slotOf s₀)) W y - U'.val (F (slotOf s₀)) W y := by
      rw [hU _ hwT, hU' _ hwT]
      rfl
    have f2 : inc (lvv 𝒜 W) t = fun y => V.val (F (slotOf t)) W y - V'.val (F (slotOf t)) W y := by
      rw [hV _ hwT, hV' _ hwT]
      rfl
    have f3 : rsd F (lvv 𝒜 W) sa = fun y => F (slotOf sa) y - Oa.val (F (slotOf sa)) W y := by
      rw [hOa _ hwT]
      rfl
    have f4 : rsd F (lvv 𝒜 W) sb = fun y => F (slotOf sb) y - Ob.val (F (slotOf sb)) W y := by
      rw [hOb _ hwT]
      rfl
    have f5 : nwa (lvv 𝒜 W) sa (Pa W) = fun y => Pa W y - Oa.val (F (slotOf sa)) W y := by
      rw [hOa _ hwT]
      rfl
    have f6 : nwa (lvv 𝒜 W) sb (Pb W) = fun y => Pb W y - Ob.val (F (slotOf sb)) W y := by
      rw [hOb _ hwT]
      rfl
    have t1 := hi_FF (q n) (kr n k') σ (inc (lvv 𝒜 W) s₀) (inc (lvv 𝒜 W) t) (rsd F (lvv 𝒜 W) sa)
      (rsd F (lvv 𝒜 W) sb)
    have t2 := hi_FF (q n) (kr n k') σ (inc (lvv 𝒜 W) s₀) (inc (lvv 𝒜 W) t) (nwa (lvv 𝒜 W) sa (Pa W))
      (nwa (lvv 𝒜 W) sb (Pb W))
    rw [tup_FF h0 h1 h2 h3 a1 a2 b1 b2, ← t1, ← t2, f1, f2, f3, f4, f5, f6]
    rfl

end Main

end

end TrilinearHilbert.Manuscript.MeanZero
