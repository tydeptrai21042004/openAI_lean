/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section03.Lemma3_5
import TrilinearHilbert.Section04.Lemma4_3
import TrilinearHilbert.Section04.Tools
import TrilinearHilbert.Section07.Lemma7_3
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6

/-!
# Lemma 8.7 and Lemma 8.8

## Contents

1. Lemma 8.7 (pp. 70-71): the oscillatory estimate for nonadjacent modes
2. Lemma 8.7 (pp. 70-71): separated mode rows
3. Lemma 8.8 (pp. 71-72): composition with the lift and the main histories
4. Lemma 3.5: logarithmic covers and the number of scales
-/

/-!
# Lemma 8.7 (pp. 70-71): the oscillatory estimate for nonadjacent modes

* `phase_bound` — the first-derivative estimate for `e(a y² + b y)` on an interval on which the derivative `2 a y + b`
  has absolute value at least `κ` and varies by at most `κ`;
* `CutExp ϑ ζ B D δ` — the square of the branch cutoff `ζ` is, up to `δ`, a combination of the characters
  `e(ν·ϑ y)` with `|ν| ≤ B` and coefficient sum at most `D`;
* `atom ζ χ s o` — the physical part `ζ(y) e(χ(y)) e(s y²/2 + o y)` of a mode with frequency `s y + o`;
* `cross_int` — the cross integral of two such atoms, when all admissible shifts of the frequency difference are at least
  `κ` on the interval;
* `shift_low` — nonadjacency at some height gives this lower bound, on the whole cell, by the variation of the slope;
* **`cross_nonadj`** — nonadjacent modes have normalized inner product at most `2 D / Ξ + δ`.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open Components
open Chart (ep ep_norm ep_add ep_neg ep_hasDerivAt)
open Weyl (ep_continuous)
open scoped Classical Real ComplexConjugate

noncomputable section

/-! ### The first-derivative estimate -/

theorem quad_deriv (a b y : ℝ) : HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y) (2 * a * y + b) y := by
  have h1 : HasDerivAt (fun y : ℝ => a * y ^ 2) (a * (((2 : ℕ) : ℝ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul a
  have h2 : HasDerivAt (fun y : ℝ => b * y) (b * 1) y := (hasDerivAt_id' y).const_mul b
  have h3 : HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y) (a * (((2 : ℕ) : ℝ) * y ^ (2 - 1)) + b * 1) y := h1.add h2
  refine h3.congr_deriv ?_
  push_cast
  ring

theorem quad_phase_deriv (a b y : ℝ) : HasDerivAt (fun y : ℝ => ep (a * y ^ 2 + b * y))
    (((2 * a * y + b : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I * ep (a * y ^ 2 + b * y))) y := by
  have h2 := HasDerivAt.scomp (h := fun y : ℝ => a * y ^ 2 + b * y) y (ep_hasDerivAt (a * y ^ 2 + b * y))
    (quad_deriv a b y)
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]

theorem quad_phase_cont (a b : ℝ) : Continuous fun y : ℝ => ep (a * y ^ 2 + b * y) :=
  ep_continuous.comp ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id))

/-- A lower bound for an affine function on `[u, v)` holds on `[u, v]`. -/
theorem low_closed {p q u v κ : ℝ} (huv : u < v) (h : ∀ y ∈ Set.Ico u v, κ ≤ |p * y + q|) :
    ∀ y ∈ Set.Icc u v, κ ≤ |p * y + q| := by
  intro y hy
  have hc : Continuous fun y : ℝ => |p * y + q| :=
    ((continuous_const.mul continuous_id).add continuous_const).abs
  have h1 : y ∈ closure (Set.Ico u v) := by
    rw [closure_Ico huv.ne]
    exact hy
  exact le_on_closure (f := fun _ : ℝ => κ) (g := fun y : ℝ => |p * y + q|) h continuousOn_const hc.continuousOn h1

/-- **The first-derivative estimate.** -/
theorem phase_bound {a b u v κ : ℝ} (huv : u < v) (hκ : 0 < κ) (hp : ∀ y ∈ Set.Ico u v, κ ≤ |2 * a * y + b|)
    (ha : |2 * a| * (v - u) ≤ κ) : ‖∫ y in Set.Ico u v, ep (a * y ^ 2 + b * y)‖ ≤ 1 / κ := by
  have hp' := low_closed huv hp
  have huI : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv.le
  have hne : ∀ y ∈ Set.Icc u v, 2 * a * y + b ≠ 0 := fun y hy h0 => by
    have h := hp' y hy
    rw [h0, abs_zero] at h
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((2 * π : ℝ) : ℂ) * Complex.I)⁻¹ := ⟨_, rfl⟩
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hden : (((2 * π : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hπ.ne') Complex.I_ne_zero
  have hcn : ‖c‖ ≤ 1 / 6 := by
    rw [hc, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hπ.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  -- the primitive and its error
  have hder : ∀ y ∈ Set.uIcc u v, HasDerivAt
      (fun y : ℝ => ep (a * y ^ 2 + b * y) * (c * (((2 * a * y + b)⁻¹ : ℝ) : ℂ)))
      (ep (a * y ^ 2 + b * y) + ep (a * y ^ 2 + b * y) * (c * ((-(2 * a) / (2 * a * y + b) ^ 2 : ℝ) : ℂ))) y := by
    intro y hy
    have hy0 := hne y (by rwa [huI] at hy)
    have h1 : HasDerivAt (fun y : ℝ => 2 * a * y + b) (2 * a) y := by
      have h := ((hasDerivAt_id' y).const_mul (2 * a)).add_const b
      rwa [mul_one] at h
    have h2 : HasDerivAt (fun y : ℝ => (2 * a * y + b)⁻¹) (-(2 * a) / (2 * a * y + b) ^ 2) y := h1.inv hy0
    have h3 : HasDerivAt (fun y : ℝ => c * (((2 * a * y + b)⁻¹ : ℝ) : ℂ))
        (c * ((-(2 * a) / (2 * a * y + b) ^ 2 : ℝ) : ℂ)) y := h2.ofReal_comp.const_mul c
    have h4 := (quad_phase_deriv a b y).mul h3
    have e : ((2 * a * y + b : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I * ep (a * y ^ 2 + b * y)) *
        (c * (((2 * a * y + b)⁻¹ : ℝ) : ℂ)) = ep (a * y ^ 2 + b * y) := by
      have e1 : ((2 * a * y + b : ℝ) : ℂ) * (((2 * a * y + b)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hy0, Complex.ofReal_one]
      have e2 : ((2 * π : ℝ) : ℂ) * Complex.I * c = 1 := by
        rw [hc]
        exact mul_inv_cancel₀ hden
      calc ((2 * a * y + b : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I * ep (a * y ^ 2 + b * y)) *
            (c * (((2 * a * y + b)⁻¹ : ℝ) : ℂ))
          = (((2 * a * y + b : ℝ) : ℂ) * (((2 * a * y + b)⁻¹ : ℝ) : ℂ)) * (((2 * π : ℝ) : ℂ) * Complex.I * c) *
              ep (a * y ^ 2 + b * y) := by ring
        _ = ep (a * y ^ 2 + b * y) := by rw [e1, e2, one_mul, one_mul]
    refine h4.congr_deriv ?_
    exact congrArg (fun z => z + ep (a * y ^ 2 + b * y) * (c * ((-(2 * a) / (2 * a * y + b) ^ 2 : ℝ) : ℂ))) e
  have hie : IntervalIntegrable (fun y : ℝ => ep (a * y ^ 2 + b * y)) volume u v :=
    (quad_phase_cont a b).intervalIntegrable u v
  have hlin : Continuous fun y : ℝ => 2 * a * y + b := (continuous_const.mul continuous_id).add continuous_const
  have hcq : ContinuousOn (fun y : ℝ => -(2 * a) / (2 * a * y + b) ^ 2) (Set.uIcc u v) := by
    refine continuousOn_const.div (hlin.pow 2).continuousOn fun y hy => pow_ne_zero 2 (hne y ?_)
    rwa [huI] at hy
  have herr : IntervalIntegrable
      (fun y : ℝ => ep (a * y ^ 2 + b * y) * (c * ((-(2 * a) / (2 * a * y + b) ^ 2 : ℝ) : ℂ))) volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (quad_phase_cont a b).continuousOn.mul
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcq))
  -- the bounds
  have hF : ∀ y ∈ Set.Icc u v, ‖ep (a * y ^ 2 + b * y) * (c * (((2 * a * y + b)⁻¹ : ℝ) : ℂ))‖ ≤ 1 / 6 * (1 / κ) := by
    intro y hy
    rw [norm_mul, ep_norm, one_mul, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, ← one_div |2 * a * y + b|]
    exact mul_le_mul hcn (one_div_le_one_div_of_le hκ (hp' y hy)) (by positivity) (by norm_num)
  have hE : ∀ y ∈ Set.uIoc u v,
      ‖ep (a * y ^ 2 + b * y) * (c * ((-(2 * a) / (2 * a * y + b) ^ 2 : ℝ) : ℂ))‖ ≤ 1 / 6 * (|2 * a| / κ ^ 2) := by
    intro y hy
    have hy' : y ∈ Set.Icc u v := by
      rw [Set.uIoc_of_le huv.le] at hy
      exact Set.Ioc_subset_Icc_self hy
    have h1 := hp' y hy'
    rw [norm_mul, ep_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_pow]
    refine mul_le_mul hcn ?_ (by positivity) (by norm_num)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hκ.le h1 2)
  have hmain := oscillatory_ibp_bound _ _ _ u v _ _ hder hie herr (hF u (Set.left_mem_Icc.2 huv.le))
    (hF v (Set.right_mem_Icc.2 huv.le)) hE
  rw [intervalIntegral.integral_of_le huv.le, ← integral_Ico_eq_integral_Ioc] at hmain
  refine hmain.trans ?_
  have h2 : |2 * a| / κ ^ 2 * |v - u| ≤ 1 / κ := by
    rw [abs_of_nonneg (by linarith : 0 ≤ v - u), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hκ]
    calc |2 * a| * (v - u) * κ ≤ κ * κ := mul_le_mul_of_nonneg_right ha hκ.le
      _ = 1 * κ ^ 2 := by ring
  have h3 : 0 ≤ 1 / κ := by positivity
  have h4 : 1 / 6 * (|2 * a| / κ ^ 2) * |v - u| = 1 / 6 * (|2 * a| / κ ^ 2 * |v - u|) := by ring
  rw [h4]
  linarith

/-! ### Atoms and the branch cutoff -/

/-- The square of the cutoff expanded in the characters of the common gauge. -/
structure CutExp {n : ℕ} (ϑ : Fin n → ℝ) (ζ : ℝ → ℝ) (B : ℕ) (D δ : ℝ) : Prop where
  meas : Measurable ζ
  bd : ∀ y, |ζ y| ≤ 1
  exp : ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ), (∀ ν ∈ S, ∀ k, |ν k| ≤ (B : ℤ)) ∧ ∑ ν ∈ S, ‖c ν‖ ≤ D ∧
    ∀ y, ‖((ζ y ^ 2 : ℝ) : ℂ) - ∑ ν ∈ S, c ν * ep ((∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤ δ

/-- The physical part of a mode of frequency `s y + o`. -/
def atom (ζ χ : ℝ → ℝ) (s o y : ℝ) : ℂ := (ζ y : ℂ) * ep (χ y) * ep (s / 2 * y ^ 2 + o * y)

theorem atom_norm {ζ χ : ℝ → ℝ} (hζ : ∀ y, |ζ y| ≤ 1) (s o y : ℝ) : ‖atom ζ χ s o y‖ ≤ 1 := by
  unfold atom
  rw [norm_mul, norm_mul, ep_norm, ep_norm, mul_one, mul_one, Complex.norm_real]
  exact hζ y

theorem atom_meas {ζ χ : ℝ → ℝ} (hζ : Measurable ζ) (hχ : Measurable χ) (s o : ℝ) :
    Measurable (atom ζ χ s o) :=
  ((Complex.measurable_ofReal.comp hζ).mul (ep_continuous.measurable.comp hχ)).mul
    (quad_phase_cont (s / 2) o).measurable

/-- The common factor cancels. -/
theorem atom_pair (ζ χ : ℝ → ℝ) (s o s' o' y : ℝ) : conj (atom ζ χ s o y) * atom ζ χ s' o' y =
    ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) := by
  have h1 : ep (-(χ y)) * ep (χ y) = 1 := by
    rw [← ep_add, neg_add_cancel, Chart.ep_zero]
  have h2 : ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) =
      ep (-(s / 2 * y ^ 2 + o * y)) * ep (s' / 2 * y ^ 2 + o' * y) := by
    rw [← ep_add]
    congr 1
    ring
  unfold atom
  rw [map_mul, map_mul, Complex.conj_ofReal, ep_neg, ep_neg, h2, Complex.ofReal_pow]
  calc (ζ y : ℂ) * ep (-(χ y)) * ep (-(s / 2 * y ^ 2 + o * y)) * ((ζ y : ℂ) * ep (χ y) * ep (s' / 2 * y ^ 2 + o' * y))
      = (ζ y : ℂ) ^ 2 * (ep (-(χ y)) * ep (χ y)) *
          (ep (-(s / 2 * y ^ 2 + o * y)) * ep (s' / 2 * y ^ 2 + o' * y)) := by ring
    _ = _ := by rw [h1, mul_one]

/-- **The cross integral** under a lower bound for all shifted frequency differences. -/
theorem cross_int {n : ℕ} {ϑ : Fin n → ℝ} {ζ χ : ℝ → ℝ} {B : ℕ} {D δ : ℝ} (hcut : CutExp ϑ ζ B D δ)
    {s o s' o' u v κ : ℝ} (huv : u < v) (hκ : 0 < κ)
    (hlow : ∀ ν : Fin n → ℤ, (∀ k, |ν k| ≤ (B : ℤ)) →
      ∀ y ∈ Set.Ico u v, κ ≤ |(s' * y + o') - (s * y + o) + ∑ k, (ν k : ℝ) * ϑ k|)
    (hs : |s' - s| * (v - u) ≤ κ) :
    ‖∫ y in Set.Ico u v, conj (atom ζ χ s o y) * atom ζ χ s' o' y‖ ≤ D / κ + δ * (v - u) := by
  obtain ⟨S, c, h1, h2, h3⟩ := hcut.exp
  have hfin : (volume : Measure ℝ) (Set.Ico u v) < ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hint : ∀ {g : ℝ → ℂ}, Measurable g → ∀ {C : ℝ}, (∀ y, ‖g y‖ ≤ C) → IntegrableOn g (Set.Ico u v) volume := by
    intro g hg C hC
    exact Measure.integrableOn_of_bounded hfin.ne hg.aestronglyMeasurable (ae_of_all _ hC)
  -- the expanded integrand
  have hterm : ∀ (ν : Fin n → ℤ) (y : ℝ),
      c ν * ep ((∑ k, (ν k : ℝ) * ϑ k) * y) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) =
        c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y) := by
    intro ν y
    rw [mul_assoc, ← ep_add]
    congr 2
    ring
  have hm1 : Measurable fun y : ℝ => ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) :=
    (Complex.measurable_ofReal.comp (hcut.meas.pow_const 2)).mul (quad_phase_cont _ _).measurable
  have hm2 : Measurable fun y : ℝ =>
      ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y) :=
    Finset.measurable_fun_sum S fun ν _ => measurable_const.mul (quad_phase_cont _ _).measurable
  have hb1 : ∀ y, ‖((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y)‖ ≤ 1 := by
    intro y
    rw [norm_mul, ep_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hcut.bd y)
  have hb2 : ∀ y, ‖∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤ D := by
    intro y
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) h2)
    refine sum_congr rfl fun ν _ => ?_
    rw [norm_mul, ep_norm, mul_one]
  have e1 : ∫ y in Set.Ico u v, conj (atom ζ χ s o y) * atom ζ χ s' o' y =
      ∫ y in Set.Ico u v, ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) :=
    integral_congr_ae (ae_of_all _ fun y => atom_pair ζ χ s o s' o' y)
  -- the error of the expansion
  have h4 : ‖(∫ y in Set.Ico u v, ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y)) -
      ∫ y in Set.Ico u v, ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤
        δ * (v - u) := by
    rw [← integral_sub (hint hm1 hb1) (hint hm2 hb2)]
    have h5 : ∀ y ∈ Set.Ico u v, ‖((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) -
        ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤ δ := by
      intro y _
      have e2 : ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) -
          ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y) =
          (((ζ y ^ 2 : ℝ) : ℂ) - ∑ ν ∈ S, c ν * ep ((∑ k, (ν k : ℝ) * ϑ k) * y)) *
            ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) := by
        have e5 : ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y) =
            (∑ ν ∈ S, c ν * ep ((∑ k, (ν k : ℝ) * ϑ k) * y)) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) := by
          rw [sum_mul]
          exact sum_congr rfl fun ν _ => (hterm ν y).symm
        rw [e5]
        exact (sub_mul _ _ _).symm
      rw [e2, norm_mul, ep_norm, mul_one]
      exact h3 y
    have h6 := norm_setIntegral_le_of_norm_le_const hfin h5
    rwa [Real.volume_real_Ico_of_le huv.le] at h6
  -- the main terms
  have h7 : ‖∫ y in Set.Ico u v, ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤
      D / κ := by
    have hf : ∀ ν ∈ S, Integrable
        (fun y : ℝ => c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y))
        ((volume : Measure ℝ).restrict (Set.Ico u v)) := fun ν _ =>
      hint (measurable_const.mul (quad_phase_cont _ _).measurable) (C := ‖c ν‖) fun y => by
        rw [norm_mul, ep_norm, mul_one]
    rw [integral_finsetSum S hf]
    refine (norm_sum_le _ _).trans ?_
    have h8 : ∀ ν ∈ S, ‖∫ y in Set.Ico u v, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y)‖ ≤
        ‖c ν‖ * (1 / κ) := by
      intro ν hν
      rw [integral_const_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (phase_bound huv hκ (fun y hy => ?_) ?_) (norm_nonneg _)
      · have h9 := hlow ν (h1 ν hν) y hy
        have e3 : 2 * ((s' - s) / 2) * y + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) =
            (s' * y + o') - (s * y + o) + ∑ k, (ν k : ℝ) * ϑ k := by ring
        rw [e3]
        exact h9
      · have e4 : 2 * ((s' - s) / 2) = s' - s := by ring
        rw [e4]
        exact hs
    refine (sum_le_sum h8).trans ?_
    rw [← sum_mul, mul_one_div]
    exact div_le_div_of_nonneg_right h2 hκ.le
  rw [e1]
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ y in Set.Ico u v, ((ζ y ^ 2 : ℝ) : ℂ) * ep ((s' - s) / 2 * y ^ 2 + (o' - o) * y) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ y in Set.Ico u v,
      ∑ ν ∈ S, c ν * ep ((s' - s) / 2 * y ^ 2 + (o' - o + ∑ k, (ν k : ℝ) * ϑ k) * y) := ⟨_, rfl⟩
  rw [← hX, ← hY] at h4
  rw [← hY] at h7
  rw [← hX]
  calc ‖X‖ = ‖Y + (X - Y)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Y‖ + ‖X - Y‖ := norm_add_le _ _
    _ ≤ D / κ + δ * (v - u) := add_le_add h7 h4

/-! ### Nonadjacency -/

variable {Mode Prim : Type*} {Φ : FreqData Mode Prim}

/-- At height `h` the shifts by `ν·ϑ`, `|ν| ≤ B ≤ A₀`, are admissible. -/
theorem shift_scaled (h : ℕ) (ν : Fin Φ.dim → ℤ) : Φ.shift h (fun k => 6 ^ h * ν k) = ∑ k, (ν k : ℝ) * Φ.theta k := by
  unfold FreqData.shift
  have h6 : (6 : ℝ) ^ h ≠ 0 := by positivity
  rw [div_eq_iff h6, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem shift_height {B : ℕ} (hB : B ≤ Φ.A0) (h : ℕ) {ν : Fin Φ.dim → ℤ} (hν : ∀ k, |ν k| ≤ (B : ℤ)) (k : Fin Φ.dim) :
    |6 ^ h * ν k| ≤ (Φ.A0 : ℤ) ^ (h + 1) := by
  have h1 : (6 : ℤ) ^ h ≤ (Φ.A0 : ℤ) ^ h := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Φ.A0_ge) h
  have h2 : |ν k| ≤ (Φ.A0 : ℤ) := (hν k).trans (by exact_mod_cast hB)
  have h3 : (0 : ℤ) ≤ (Φ.A0 : ℤ) ^ h := by positivity
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 6 ^ h), pow_succ]
  exact mul_le_mul h1 h2 (abs_nonneg _) h3

/-- **Nonadjacency gives a lower bound on the whole cell**, for all retained shifts. -/
theorem shift_low {i h B : ℕ} {θ R : ℝ} {m m' : Mode} (hB : B ≤ Φ.A0) (hna : ¬ Φ.Adj i h θ m' m)
    (hR : ∀ x ∈ Φ.cell i, ∀ y ∈ Φ.cell i, |x - y| ≤ R) (hosc : |Φ.slope m' - Φ.slope m| * R ≤ θ / 2)
    {ν : Fin Φ.dim → ℤ} (hν : ∀ k, |ν k| ≤ (B : ℤ)) {y : ℝ} (hy : y ∈ Φ.cell i) :
    θ / 2 ≤ |Φ.omega m' y - Φ.omega m y + ∑ k, (ν k : ℝ) * Φ.theta k| := by
  have h1 : ∃ x ∈ Φ.cell i, θ < |Φ.omega m' x - Φ.omega m x + ∑ k, (ν k : ℝ) * Φ.theta k| := by
    by_contra hcon
    refine hna ⟨fun k => 6 ^ h * ν k, shift_height hB h hν, fun x hx => ?_⟩
    rw [shift_scaled]
    by_contra hlt
    exact hcon ⟨x, hx, not_le.1 hlt⟩
  obtain ⟨x, hx, h2⟩ := h1
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ k, (ν k : ℝ) * Φ.theta k := ⟨_, rfl⟩
  rw [← ht] at h2 ⊢
  have e : Φ.omega m' x - Φ.omega m x + t =
      (Φ.omega m' y - Φ.omega m y + t) + (Φ.slope m' - Φ.slope m) * (x - y) := by
    unfold FreqData.omega
    ring
  have h3 : |(Φ.slope m' - Φ.slope m) * (x - y)| ≤ θ / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hR x hx y hy) (abs_nonneg _)).trans hosc
  have h4 := abs_add_le (Φ.omega m' y - Φ.omega m y + t) ((Φ.slope m' - Φ.slope m) * (x - y))
  rw [← e] at h4
  linarith

/-- **The oscillatory estimate for nonadjacent modes** on an interval `[u, v)` of the cell with `Ξ ≤ θ (v - u)`: this is
the PRE graph on a whole pre-cell, and the CURRENT graph on an actual cell of length at least `r_t`. -/
theorem cross_nonadj {i h B : ℕ} {θ R Xi D δ : ℝ} {m m' : Mode} {ζ χ : ℝ → ℝ}
    (hcut : CutExp Φ.theta ζ B D δ) (hB : B ≤ Φ.A0) (hna : ¬ Φ.Adj i h θ m' m)
    (hR : ∀ x ∈ Φ.cell i, ∀ y ∈ Φ.cell i, |x - y| ≤ R) (hosc : |Φ.slope m' - Φ.slope m| * R ≤ θ / 2)
    {u v : ℝ} (huv : u < v) (huvR : v - u ≤ R) (hsub : Set.Ico u v ⊆ Φ.cell i) (hXi : 0 < Xi)
    (hθ : Xi ≤ θ * (v - u)) (hD : 0 ≤ D) :
    ‖∫ y in Set.Ico u v, conj (atom ζ χ (Φ.slope m) (Φ.offset m) y) * atom ζ χ (Φ.slope m') (Φ.offset m') y‖ ≤
      (2 * D / Xi + δ) * (v - u) := by
  have h0 : 0 < v - u := sub_pos.2 huv
  have hθ0 : 0 < θ := by
    by_contra hn
    have h1 : θ * (v - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) h0.le
    linarith
  have h1 := cross_int (χ := χ) hcut (s := Φ.slope m) (o := Φ.offset m) (s' := Φ.slope m') (o' := Φ.offset m') huv
    (half_pos hθ0) (fun ν hν y hy => shift_low hB hna hR hosc hν (hsub hy))
    ((mul_le_mul_of_nonneg_left huvR (abs_nonneg _)).trans hosc)
  refine h1.trans ?_
  have h2 : D / (θ / 2) ≤ 2 * D / Xi * (v - u) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (half_pos hθ0) hXi]
    calc D * Xi ≤ D * (θ * (v - u)) := mul_le_mul_of_nonneg_left hθ hD
      _ = 2 * D * (v - u) * (θ / 2) := by ring
  rw [add_mul]
  linarith

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 8.7 (pp. 70-71): separated mode rows

A row has a cell `c e` of depth `dp e` and a nonempty set `M e` of mode labels.  Its operator is the orthogonal
projection onto the span of the columns of `M e` cut to the cell.

* `ov_set`, `ov_sum`, `meas_sum`, `sep_syn` — the synthesis bound from a pathwise count of rows, a private lower bound and small cross terms;
* `cu` — a combination of columns cut to a cell; `cu_low` its private lower bound, `cu_inner` the inner product of two of
  them;
* `structure SepRows` — hypotheses (1) and (2) of the lemma;
* `rows_syn` — synthesis of separated rows;
* **`lemma_8_7`** — `∑ₑ ‖Pₑ F‖² ≤ 2 ‖F‖²`;
* `proj_err`, `proj_subtotal` — the passage from projections to exact coefficient subtotals (used in Proposition 8.9);
* `cell_eq`, `cell_inter`, `cross_cells` — on dyadic cells, hypothesis (2) follows from nonadjacency (`cross_nonadj`).
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Synthesis from a pathwise count -/

section Abstract

variable {E Ω Ev : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace Ω] [Fintype Ev]
  {μ : Measure Ω} [IsFiniteMeasure μ] {J : Ev → Set Ω} {N : ℕ}

/-- The total overlap of one set with all cells. -/
theorem ov_set (hJ : ∀ e, MeasurableSet (J e)) (hN : ∀ᵐ x ∂μ, (univ.filter fun e => x ∈ J e).card ≤ N) (E₀ : Set Ω) :
    ∑ e', μ.real (E₀ ∩ J e') ≤ N * μ.real E₀ := by
  have h1 : ∑ e', μ (E₀ ∩ J e') ≤ N * μ E₀ := by
    have h2 : ∀ e', μ (E₀ ∩ J e') = ∫⁻ x in E₀, (J e').indicator 1 x ∂μ := by
      intro e'
      rw [lintegral_indicator_one (hJ e'), Measure.restrict_apply (hJ e'), Set.inter_comm]
    rw [sum_congr rfl fun e' _ => h2 e', ← lintegral_finsetSum _ fun e' _ => measurable_one.indicator (hJ e')]
    calc ∫⁻ x in E₀, ∑ e', (J e').indicator (1 : Ω → ENNReal) x ∂μ ≤ ∫⁻ _ in E₀, (N : ENNReal) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hN] with x hx
          have h3 : ∑ e', (J e').indicator (1 : Ω → ENNReal) x = ((univ.filter fun e' => x ∈ J e').card : ENNReal) := by
            rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
            refine sum_congr rfl fun e' _ => ?_
            by_cases h : x ∈ J e'
            · rw [Set.indicator_of_mem h, if_pos h, Nat.cast_one, Pi.one_apply]
            · rw [Set.indicator_of_notMem h, if_neg h]
          rw [h3]
          exact_mod_cast hx
      _ = N * μ E₀ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have h4 : (∑ e', μ (E₀ ∩ J e')).toReal = ∑ e', μ.real (E₀ ∩ J e') :=
    ENNReal.toReal_sum fun e' _ => measure_ne_top μ _
  have h5 : ((N : ENNReal) * μ E₀).toReal = N * μ.real E₀ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]
  rw [← h4, ← h5]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top μ _)) h1

/-- The total overlap of one cell with all cells. -/
theorem ov_sum (hJ : ∀ e, MeasurableSet (J e)) (hN : ∀ᵐ x ∂μ, (univ.filter fun e => x ∈ J e).card ≤ N) (e : Ev) :
    ∑ e', μ.real (J e ∩ J e') ≤ N * μ.real (J e) := ov_set hJ hN (J e)

/-- The total measure of the cells. -/
theorem meas_sum (hJ : ∀ e, MeasurableSet (J e)) (hN : ∀ᵐ x ∂μ, (univ.filter fun e => x ∈ J e).card ≤ N) :
    ∑ e, μ.real (J e) ≤ N * μ.real Set.univ := by
  have h1 : ∑ e, μ.real (Set.univ ∩ J e) = ∑ e, μ.real (J e) := sum_congr rfl fun e _ => by rw [Set.univ_inter]
  have h := ov_set hJ hN Set.univ
  rw [h1] at h
  exact h

/-- **Synthesis of almost orthogonal rows**, with a pathwise count. -/
theorem sep_syn (hJ : ∀ e, MeasurableSet (J e)) (hN : ∀ᵐ x ∂μ, (univ.filter fun e => x ∈ J e).card ≤ N)
    {f : Ev → E} {b : Ev → ℝ} {κ W : ℝ} (hκ : 0 ≤ κ) (hlow : ∀ e, μ.real (J e) * b e ^ 2 ≤ W * ‖f e‖ ^ 2)
    (hcr : ∀ e e', e ≠ e' → ‖(inner ℂ (f e) (f e') : ℂ)‖ ≤ κ * μ.real (J e ∩ J e') * (b e * b e'))
    (hsm : κ * (N * W) ≤ 1) : ‖∑ e, f e‖ ^ 2 ≤ 2 * ∑ e, ‖f e‖ ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : Ev → Ev → ℝ, ∀ e e', T e e' = μ.real (J e ∩ J e') := ⟨_, fun _ _ => rfl⟩
  have hT0 : ∀ e e', 0 ≤ T e e' := fun e e' => by
    rw [hT]
    exact measureReal_nonneg
  have hTs : ∀ e e', T e e' = T e' e := fun e e' => by rw [hT, hT, Set.inter_comm]
  have h1 : ‖∑ e, f e‖ ^ 2 = ∑ e, ∑ e', RCLike.re (inner ℂ (f e) (f e') : ℂ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [inner_sum, map_sum]
  have h2 : ∀ e e', RCLike.re (inner ℂ (f e) (f e') : ℂ) ≤
      (if e = e' then ‖f e‖ ^ 2 else 0) + κ * (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2) := by
    intro e e'
    have h3 : 0 ≤ κ * (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2) :=
      mul_nonneg hκ (add_nonneg (div_nonneg (mul_nonneg (hT0 e e') (sq_nonneg _)) zero_le_two)
        (div_nonneg (mul_nonneg (hT0 e e') (sq_nonneg _)) zero_le_two))
    by_cases h : e = e'
    · rw [if_pos h, ← h, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [← h] at h3
      linarith
    · rw [if_neg h, zero_add]
      have h4 := (RCLike.re_le_norm (inner ℂ (f e) (f e') : ℂ)).trans (hcr e e' h)
      rw [← hT] at h4
      refine h4.trans ?_
      have h5 : b e * b e' ≤ b e ^ 2 / 2 + b e' ^ 2 / 2 := by nlinarith [sq_nonneg (b e - b e')]
      have h6 : 0 ≤ κ * T e e' := mul_nonneg hκ (hT0 e e')
      calc κ * T e e' * (b e * b e') ≤ κ * T e e' * (b e ^ 2 / 2 + b e' ^ 2 / 2) := mul_le_mul_of_nonneg_left h5 h6
        _ = κ * (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2) := by ring
  have h7 : ∑ e, ∑ e', (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2) = ∑ e, (∑ e', T e e') * b e ^ 2 := by
    have h8 : ∑ e, ∑ e', T e e' * b e' ^ 2 / 2 = ∑ e, ∑ e', T e e' * b e ^ 2 / 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by rw [hTs e' e]
    calc ∑ e, ∑ e', (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2)
        = ∑ e, ∑ e', T e e' * b e ^ 2 / 2 + ∑ e, ∑ e', T e e' * b e' ^ 2 / 2 := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun e _ => sum_add_distrib
      _ = ∑ e, ∑ e', T e e' * b e ^ 2 / 2 + ∑ e, ∑ e', T e e' * b e ^ 2 / 2 := by rw [h8]
      _ = ∑ e, (∑ e', T e e') * b e ^ 2 := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          rw [← sum_add_distrib, sum_mul]
          exact sum_congr rfl fun e' _ => by ring
  have h9 : ∑ e, (∑ e', T e e') * b e ^ 2 ≤ N * W * ∑ e, ‖f e‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h10 : ∑ e', T e e' ≤ N * μ.real (J e) := by
      rw [sum_congr rfl fun e' _ => hT e e']
      exact ov_sum hJ hN e
    calc (∑ e', T e e') * b e ^ 2 ≤ N * μ.real (J e) * b e ^ 2 := mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
      _ = N * (μ.real (J e) * b e ^ 2) := by ring
      _ ≤ N * (W * ‖f e‖ ^ 2) := mul_le_mul_of_nonneg_left (hlow e) (Nat.cast_nonneg N)
      _ = N * W * ‖f e‖ ^ 2 := by ring
  have hS : 0 ≤ ∑ e, ‖f e‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ e, f e‖ ^ 2 = ∑ e, ∑ e', RCLike.re (inner ℂ (f e) (f e') : ℂ) := h1
    _ ≤ ∑ e, ∑ e', ((if e = e' then ‖f e‖ ^ 2 else 0) + κ * (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2)) :=
        sum_le_sum fun e _ => sum_le_sum fun e' _ => h2 e e'
    _ = ∑ e, ‖f e‖ ^ 2 + κ * ∑ e, ∑ e', (T e e' * b e ^ 2 / 2 + T e e' * b e' ^ 2 / 2) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_add_distrib, sum_ite_eq univ e fun _ => ‖f e‖ ^ 2, if_pos (mem_univ e), mul_sum]
    _ ≤ ∑ e, ‖f e‖ ^ 2 + κ * (N * W * ∑ e, ‖f e‖ ^ 2) := by
        rw [h7]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h9 hκ)
    _ = (1 + κ * (N * W)) * ∑ e, ‖f e‖ ^ 2 := by ring
    _ ≤ 2 * ∑ e, ‖f e‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hS

end Abstract

/-! ### Combinations of columns cut to a cell -/

/-- The measure on the root. -/
abbrev mur (l w : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ro l w)

variable {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- The combination of the columns of `M` cut to the cell `c` of depth `h`. -/
def cu (h : ℕ) (c : ℤ) (M : Finset (Fin d)) (β : Fin d → ℂ) : LV d l w := ∑ m ∈ M, β m • gen hΦ h c m

/-- All columns of `M` are born on the whole cell. -/
def Born (l w : ℝ) (birth : Fin d → Set ℝ) (h : ℕ) (c : ℤ) (M : Finset (Fin d)) : Prop :=
  ∀ m ∈ M, ∀ x ∈ Ro l w, gi l w h x = c → x ∈ birth m

variable {hΦ}

theorem col_born {x : ℝ} {m : Fin d} (hx : x ∈ birth m) :
    birthColumn birth φ α m x = privateColumn φ α m x :=
  Set.indicator_of_mem (s := birth m) hx (privateColumn φ α m)

theorem cu_ae {h : ℕ} {c : ℤ} {M : Finset (Fin d)} (hb : Born l w birth h c M) (β : Fin d → ℂ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), cu hΦ h c M β x =
      (cS l w h c).indicator (fun x => ∑ i, (if i ∈ M then β i else 0) • privateColumn φ α i x) x := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [Lp.coeFn_fun_finsetSum M fun m => β m • gen hΦ h c m,
    ae_all_iff.2 fun m => Lp.coeFn_smul (β m) (gen hΦ h c m), ae_all_iff.2 fun m => gen_ae hΦ h c m,
    ae_restrict_mem hI] with x a1 a2 a3 a4
  show (∑ m ∈ M, β m • gen hΦ h c m : LV d l w) x = _
  rw [a1]
  by_cases hx : x ∈ cS l w h c
  · rw [Set.indicator_of_mem hx]
    have h1 : ∀ m ∈ M, (β m • gen hΦ h c m : LV d l w) x = β m • privateColumn φ α m x := fun m hm => by
      rw [a2 m, Pi.smul_apply, a3 m, Set.indicator_of_mem hx, col_born (hb m hm x a4 hx)]
    rw [sum_congr rfl h1]
    refine Eq.trans ?_ (sum_subset (subset_univ M) fun i _ hi => ?_)
    · exact sum_congr rfl fun i hi => by rw [if_pos hi]
    · rw [if_neg hi, zero_smul]
  · rw [Set.indicator_of_notMem hx]
    refine sum_eq_zero fun m _ => ?_
    rw [a2 m, Pi.smul_apply, a3 m, Set.indicator_of_notMem hx, smul_zero]

theorem ell_one (M : Finset (Fin d)) (β : Fin d → ℂ) : (∑ m ∈ M, ‖β m‖) ^ 2 ≤ M.card * ∑ m ∈ M, ‖β m‖ ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- **The private coordinates bound the coefficients.** -/
theorem cu_low {h : ℕ} {c : ℤ} {M : Finset (Fin d)} (hb : Born l w birth h c M) {W : ℝ} (hW : 0 ≤ W)
    (hα : ∀ m ∈ M, 1 ≤ W * α m ^ 2) (β : Fin d → ℂ) :
    (mur l w).real (cS l w h c) * (∑ m ∈ M, ‖β m‖) ^ 2 ≤ M.card * W * ‖cu hΦ h c M β‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ M, α m ^ 2 * ‖β m‖ ^ 2 := ⟨_, rfl⟩
  have hm : (0 : ℝ) ≤ (mur l w).real (cS l w h c) := measureReal_nonneg
  have h1 : (mur l w).real (cS l w h c) * S ≤ ‖cu hΦ h c M β‖ ^ 2 := by
    rw [L2_norm_sq_integral]
    have h2 : ∫ x, (cS l w h c).indicator (fun _ => S) x ∂(mur l w) = (mur l w).real (cS l w h c) * S := by
      rw [integral_indicator_const S (cS_meas l w h c), smul_eq_mul]
    rw [← h2]
    refine integral_mono_ae ((integrable_const S).indicator (cS_meas l w h c))
      ((Lp.memLp (cu hΦ h c M β)).norm.integrable_sq) ?_
    filter_upwards [cu_ae (hΦ := hΦ) hb β] with x hx
    show (cS l w h c).indicator (fun _ => S) x ≤ ‖cu hΦ h c M β x‖ ^ 2
    rw [hx]
    by_cases hc : x ∈ cS l w h c
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, Side.syn_sq φ α (fun i => if i ∈ M then β i else 0) x, hS]
      have h3 : ∑ m ∈ M, α m ^ 2 * ‖β m‖ ^ 2 ≤ ∑ i, α i ^ 2 * ‖if i ∈ M then β i else 0‖ ^ 2 := by
        refine le_of_eq (Eq.trans ?_ (sum_subset (subset_univ M) fun i _ hi => ?_))
        · exact sum_congr rfl fun i hi => by rw [if_pos hi]
        · rw [if_neg hi, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact h3.trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Set.indicator_of_notMem hc]
      exact sq_nonneg _
  have h4 : ∑ m ∈ M, ‖β m‖ ^ 2 ≤ W * S := by
    rw [hS, mul_sum]
    refine sum_le_sum fun m hm => ?_
    calc ‖β m‖ ^ 2 = 1 * ‖β m‖ ^ 2 := (one_mul _).symm
      _ ≤ W * α m ^ 2 * ‖β m‖ ^ 2 := mul_le_mul_of_nonneg_right (hα m hm) (sq_nonneg _)
      _ = W * (α m ^ 2 * ‖β m‖ ^ 2) := by ring
  have hc0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  calc (mur l w).real (cS l w h c) * (∑ m ∈ M, ‖β m‖) ^ 2
      ≤ (mur l w).real (cS l w h c) * (M.card * (W * S)) :=
        mul_le_mul_of_nonneg_left ((ell_one M β).trans (mul_le_mul_of_nonneg_left h4 hc0)) hm
    _ = M.card * W * ((mur l w).real (cS l w h c) * S) := by ring
    _ ≤ M.card * W * ‖cu hΦ h c M β‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0 hW)

/-! ### Inner products -/

/-- Distinct labels have orthogonal private coordinates. -/
theorem priv_inner {m m' : Fin d} (hm : m ≠ m') (x : ℝ) :
    (inner ℂ (privateColumn φ α m x) (privateColumn φ α m' x) : ℂ) = conj (φ x m) * φ x m' := by
  have e0 : (inner ℂ (privateColumn φ α m x 0) (privateColumn φ α m' x 0) : ℂ) = conj (φ x m) * φ x m' :=
    RCLike.inner_apply' _ _
  have f1 : ∀ (i j : Fin d), privateColumn φ α i x j.succ = if j = i then (α i : ℂ) else 0 := fun _ _ => rfl
  have e1 : ∀ j : Fin d,
      (inner ℂ (privateColumn φ α m x j.succ) (privateColumn φ α m' x j.succ) : ℂ) = 0 := by
    intro j
    rw [f1, f1]
    by_cases h : j = m
    · have h' : ¬ j = m' := fun e => hm (h.symm.trans e)
      rw [if_neg h', inner_zero_right]
    · rw [if_neg h, inner_zero_left]
  rw [PiLp.inner_apply, Fin.sum_univ_succ, e0, sum_congr rfl fun j _ => e1 j, sum_const_zero, add_zero]

theorem gen_inner {h h' : ℕ} {c c' : ℤ} {m m' : Fin d} (hb : ∀ x ∈ Ro l w, gi l w h x = c → x ∈ birth m)
    (hb' : ∀ x ∈ Ro l w, gi l w h' x = c' → x ∈ birth m')
    (hne : ∀ x ∈ Ro l w, gi l w h x = c → gi l w h' x = c' → m ≠ m') :
    (inner ℂ (gen hΦ h c m) (gen hΦ h' c' m') : ℂ) =
      ∫ x in cS l w h c ∩ cS l w h' c', conj (φ x m) * φ x m' ∂(mur l w) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  rw [L2.inner_def, ← integral_indicator ((cS_meas l w h c).inter (cS_meas l w h' c'))]
  refine integral_congr_ae ?_
  filter_upwards [gen_ae hΦ h c m, gen_ae hΦ h' c' m', ae_restrict_mem hI] with x a1 a2 a3
  rw [a1, a2]
  by_cases h1 : x ∈ cS l w h c
  · by_cases h2 : x ∈ cS l w h' c'
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem (Set.mem_inter h1 h2),
        col_born (hb x a3 h1), col_born (hb' x a3 h2)]
      exact priv_inner (hne x a3 h1 h2) x
    · rw [Set.indicator_of_notMem h2, inner_zero_right, Set.indicator_of_notMem fun h3 : x ∈ cS l w h c ∩ cS l w h' c' => h2 h3.2]
  · rw [Set.indicator_of_notMem h1, inner_zero_left, Set.indicator_of_notMem fun h3 : x ∈ cS l w h c ∩ cS l w h' c' => h1 h3.1]

/-- The two cells meet inside the root. -/
def Meet (l w : ℝ) (h : ℕ) (c : ℤ) (h' : ℕ) (c' : ℤ) : Prop := ∃ x ∈ Ro l w, gi l w h x = c ∧ gi l w h' x = c'

/-- The cross-pair hypothesis for two label sets on two cells. -/
def Pair (l w : ℝ) (φ : ℝ → Fin d → ℂ) (κ : ℝ) (h : ℕ) (c : ℤ) (M : Finset (Fin d)) (h' : ℕ) (c' : ℤ)
    (M' : Finset (Fin d)) : Prop :=
  ∀ m ∈ M, ∀ m' ∈ M', ‖∫ x in cS l w h c ∩ cS l w h' c', conj (φ x m) * φ x m' ∂(mur l w)‖ ≤
    κ * (mur l w).real (cS l w h c ∩ cS l w h' c')

/-- **The inner product of two combinations with separated labels.** -/
theorem cu_inner {h h' : ℕ} {c c' : ℤ} {M M' : Finset (Fin d)} (hb : Born l w birth h c M)
    (hb' : Born l w birth h' c' M') (hdis : Meet l w h c h' c' → Disjoint M M') {κ : ℝ}
    (hcr : Pair l w φ κ h c M h' c' M') (β β' : Fin d → ℂ) :
    ‖(inner ℂ (cu hΦ h c M β) (cu hΦ h' c' M' β') : ℂ)‖ ≤
      κ * (mur l w).real (cS l w h c ∩ cS l w h' c') * ((∑ m ∈ M, ‖β m‖) * ∑ m ∈ M', ‖β' m‖) := by
  have h1 : (inner ℂ (cu hΦ h c M β) (cu hΦ h' c' M' β') : ℂ) =
      ∑ m ∈ M, ∑ m' ∈ M', conj (β m) * (β' m' * inner ℂ (gen hΦ h c m) (gen hΦ h' c' m')) := by
    unfold cu
    rw [sum_inner]
    refine sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun m' _ => ?_
    rw [inner_smul_left, inner_smul_right]
  rw [h1, sum_mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m' hm' => ?_)
  have h2 : ‖(inner ℂ (gen hΦ h c m) (gen hΦ h' c' m') : ℂ)‖ ≤ κ * (mur l w).real (cS l w h c ∩ cS l w h' c') := by
    rw [gen_inner (hΦ := hΦ) (hb m hm) (hb' m' hm') fun x hx h3 h4 e =>
      disjoint_left.1 (hdis ⟨x, hx, h3, h4⟩) hm (by rw [e]; exact hm')]
    exact hcr m hm m' hm'
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc ‖β m‖ * (‖β' m'‖ * ‖(inner ℂ (gen hΦ h c m) (gen hΦ h' c' m') : ℂ)‖)
      ≤ ‖β m‖ * (‖β' m'‖ * (κ * (mur l w).real (cS l w h c ∩ cS l w h' c'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (norm_nonneg _)
    _ = κ * (mur l w).real (cS l w h c ∩ cS l w h' c') * (‖β m‖ * ‖β' m'‖) := by ring

/-! ### The row projections -/

variable (hΦ)

/-- The span of the columns of `M` cut to a cell. -/
def rowS (h : ℕ) (c : ℤ) (M : Finset (Fin d)) : Submodule ℂ (LV d l w) :=
  Submodule.span ℂ (gen hΦ h c '' (M : Set (Fin d)))

instance (h : ℕ) (c : ℤ) (M : Finset (Fin d)) : FiniteDimensional ℂ (rowS hΦ h c M) :=
  FiniteDimensional.span_of_finite ℂ (M.finite_toSet.image _)

instance (h : ℕ) (c : ℤ) (M : Finset (Fin d)) : CompleteSpace (rowS hΦ h c M) := FiniteDimensional.complete ℂ _

/-- **The projection of a row**, with output supported on its cell. -/
def rP (h : ℕ) (c : ℤ) (M : Finset (Fin d)) : LV d l w →L[ℂ] LV d l w := (rowS hΦ h c M).starProjection

variable {hΦ}

theorem mem_rowS {h : ℕ} {c : ℤ} {M : Finset (Fin d)} {F : LV d l w} : F ∈ rowS hΦ h c M ↔ ∃ β, cu hΦ h c M β = F :=
  Submodule.mem_span_image_finset_iff_exists_fun' ℂ

theorem rP_mem (h : ℕ) (c : ℤ) (M : Finset (Fin d)) (F : LV d l w) : rP hΦ h c M F ∈ rowS hΦ h c M :=
  Submodule.starProjection_apply_mem _ F

theorem rP_symm (h : ℕ) (c : ℤ) (M : Finset (Fin d)) (F G : LV d l w) :
    (inner ℂ (rP hΦ h c M F) G : ℂ) = inner ℂ F (rP hΦ h c M G) :=
  Submodule.inner_starProjection_left_eq_right (rowS hΦ h c M) F G

theorem rP_self {h : ℕ} {c : ℤ} {M : Finset (Fin d)} {F : LV d l w} (hF : F ∈ rowS hΦ h c M) : rP hΦ h c M F = F :=
  Submodule.starProjection_eq_self_iff.2 hF

theorem rP_le (h : ℕ) (c : ℤ) (M : Finset (Fin d)) (F : LV d l w) : ‖rP hΦ h c M F‖ ≤ ‖F‖ :=
  Submodule.norm_starProjection_apply_le _ F

/-! ### The lemma -/

/-- **Hypotheses (1) and (2) of Lemma 8.7** for a finite family of rows. -/
structure SepRows (l w : ℝ) (birth : Fin d → Set ℝ) (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) {Ev : Type*} [Fintype Ev]
    (dp : Ev → ℕ) (c : Ev → ℤ) (M : Ev → Finset (Fin d)) (N : ℕ) (κ W : ℝ) : Prop where
  born : ∀ e, Born l w birth (dp e) (c e) (M e)
  ne : ∀ e, (M e).Nonempty
  dis : ∀ e e', e ≠ e' → Meet l w (dp e) (c e) (dp e') (c e') → Disjoint (M e) (M e')
  card : ∀ x ∈ Ro l w, ∑ e ∈ univ.filter (fun e => gi l w (dp e) x = c e), (M e).card ≤ N
  low : ∀ e, ∀ m ∈ M e, 1 ≤ W * α m ^ 2
  W0 : 0 ≤ W
  κ0 : 0 ≤ κ
  cross : ∀ e e', e ≠ e' → Pair l w φ κ (dp e) (c e) (M e) (dp e') (c e') (M e')
  small : κ * (N * (N * W)) ≤ 1

section Rows

variable {Ev : Type*} [Fintype Ev] {dp : Ev → ℕ} {c : Ev → ℤ} {M : Ev → Finset (Fin d)} {N : ℕ} {κ W : ℝ}

/-- **Synthesis of separated rows.** -/
theorem rows_syn (H : SepRows l w birth φ α dp c M N κ W) (β : Ev → Fin d → ℂ) :
    ‖∑ e, cu hΦ (dp e) (c e) (M e) (β e)‖ ^ 2 ≤ 2 * ∑ e, ‖cu hΦ (dp e) (c e) (M e) (β e)‖ ^ 2 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have hcount : ∀ᵐ x ∂(mur l w), (univ.filter fun e => x ∈ cS l w (dp e) (c e)).card ≤ N := by
    filter_upwards [ae_restrict_mem hI] with x hx
    refine le_trans ?_ (H.card x hx)
    have e1 : (univ.filter fun e => x ∈ cS l w (dp e) (c e)) = univ.filter fun e => gi l w (dp e) x = c e := by
      ext e
      rw [mem_filter, mem_filter]
      exact Iff.rfl
    rw [e1, card_eq_sum_ones]
    exact sum_le_sum fun e _ => (H.ne e).card_pos
  refine sep_syn (μ := mur l w) (J := fun e => cS l w (dp e) (c e)) (b := fun e => ∑ m ∈ M e, ‖β e m‖) (W := N * W)
    (fun e => cS_meas l w (dp e) (c e)) hcount H.κ0 (fun e => ?_) (fun e e' he => ?_) H.small
  · show (mur l w).real (cS l w (dp e) (c e)) * (∑ m ∈ M e, ‖β e m‖) ^ 2 ≤
      N * W * ‖cu hΦ (dp e) (c e) (M e) (β e)‖ ^ 2
    by_cases h0 : (mur l w).real (cS l w (dp e) (c e)) = 0
    · rw [h0, zero_mul]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) H.W0) (sq_nonneg _)
    · -- the cell has a point in the root
      have h1 : ∃ x ∈ Ro l w, gi l w (dp e) x = c e := by
        by_contra hcon
        refine h0 ?_
        have h2 : (mur l w) (cS l w (dp e) (c e)) = 0 := by
          rw [Measure.restrict_apply (cS_meas l w (dp e) (c e))]
          have h3 : cS l w (dp e) (c e) ∩ Ro l w = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun x hx => hcon ⟨x, hx.2, hx.1⟩
          rw [h3, measure_empty]
        show ((mur l w) (cS l w (dp e) (c e))).toReal = 0
        rw [h2, ENNReal.toReal_zero]
      obtain ⟨x, hx, hxe⟩ := h1
      have h4 : (M e).card ≤ N :=
        (single_le_sum (f := fun e => (M e).card) (fun _ _ => Nat.zero_le _)
          (mem_filter.2 ⟨mem_univ e, hxe⟩)).trans (H.card x hx)
      refine (cu_low (hΦ := hΦ) (H.born e) H.W0 (H.low e) (β e)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ H.W0) (sq_nonneg _)
      exact_mod_cast h4
  · exact cu_inner (hΦ := hΦ) (H.born e) (H.born e') (H.dis e e' he) (H.cross e e' he) (β e) (β e')

/-- **Lemma 8.7: separated mode rows have a Bessel bound.** -/
theorem lemma_8_7 (H : SepRows l w birth φ α dp c M N κ W) (F : LV d l w) :
    ∑ e, ‖rP hΦ (dp e) (c e) (M e) F‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
  refine Side.dual_rows (T := fun e F => rP hΦ (dp e) (c e) (M e) F) (T' := fun e F => rP hΦ (dp e) (c e) (M e) F)
    (fun e x y => rP_symm (dp e) (c e) (M e) x y) zero_le_two F ?_
  have h1 : ∀ e, ∃ β, cu hΦ (dp e) (c e) (M e) β = rP hΦ (dp e) (c e) (M e) F := fun e =>
    mem_rowS.1 (rP_mem (dp e) (c e) (M e) F)
  choose β hβ using h1
  have h2 := rows_syn (hΦ := hΦ) H β
  have h3 : ∀ e, rP hΦ (dp e) (c e) (M e) (rP hΦ (dp e) (c e) (M e) F) = cu hΦ (dp e) (c e) (M e) (β e) := fun e => by
    rw [rP_self (rP_mem (dp e) (c e) (M e) F), hβ e]
  have h4 : ∑ e, ‖cu hΦ (dp e) (c e) (M e) (β e)‖ ^ 2 = ∑ e, ‖rP hΦ (dp e) (c e) (M e) F‖ ^ 2 :=
    sum_congr rfl fun e _ => by rw [hβ e]
  show ‖∑ e, rP hΦ (dp e) (c e) (M e) (rP hΦ (dp e) (c e) (M e) F)‖ ^ 2 ≤
    2 * ∑ e, ‖rP hΦ (dp e) (c e) (M e) F‖ ^ 2
  rw [sum_congr rfl fun e _ => h3 e, ← h4]
  exact h2

end Rows

/-! ### From projections to exact subtotals -/

theorem cu_split {h : ℕ} {c : ℤ} {M L : Finset (Fin d)} (hM : M ⊆ L) (β : Fin d → ℂ) :
    cu hΦ h c L β = cu hΦ h c M β + cu hΦ h c (L \ M) β := by
  unfold cu
  exact ((sum_sdiff hM).symm).trans (add_comm _ _)

/-- The projection of the whole sum differs from the exact subtotal by the projection of the complementary subtotal. -/
theorem proj_subtotal {h : ℕ} {c : ℤ} {M L : Finset (Fin d)} (hM : M ⊆ L) (β : Fin d → ℂ) :
    rP hΦ h c M (cu hΦ h c L β) - cu hΦ h c M β = rP hΦ h c M (cu hΦ h c (L \ M) β) := by
  have hs : rP hΦ h c M (cu hΦ h c M β) = cu hΦ h c M β := rP_self (mem_rowS.2 ⟨β, rfl⟩)
  rw [cu_split (hΦ := hΦ) hM β, map_add, hs, add_sub_cancel_left]

/-- **The projection of a subtotal with separated labels is small.** -/
theorem proj_err {h : ℕ} {c : ℤ} {M M' : Finset (Fin d)} (hb : Born l w birth h c M) (hb' : Born l w birth h c M')
    (hdis : Disjoint M M') {κ W B : ℝ} (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hα : ∀ m ∈ M, 1 ≤ W * α m ^ 2)
    (hcr : Pair l w φ κ h c M h c M') {β : Fin d → ℂ} (hβ : ∑ m ∈ M', ‖β m‖ ≤ B) :
    ‖rP hΦ h c M (cu hΦ h c M' β)‖ ^ 2 ≤ κ ^ 2 * (M.card * W) * B ^ 2 * (mur l w).real (cS l w h c) := by
  obtain ⟨γ, hγ⟩ := mem_rowS.1 (rP_mem (hΦ := hΦ) h c M (cu hΦ h c M' β))
  obtain ⟨p, hp⟩ : ∃ p, p = rP hΦ h c M (cu hΦ h c M' β) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (mur l w).real (cS l w h c) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ m ∈ M, ‖γ m‖ := ⟨_, rfl⟩
  have hB : 0 ≤ B := (sum_nonneg fun _ _ => norm_nonneg _).trans hβ
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact measureReal_nonneg
  have hint : cS l w h c ∩ cS l w h c = cS l w h c := Set.inter_self _
  have hpS : p ∈ rowS hΦ h c M := by
    rw [hp]
    exact rP_mem h c M _
  -- the square of the projection as a pairing
  have h1 : ‖p‖ ^ 2 ≤ κ * q * (g * B) := by
    have h2 : (inner ℂ p p : ℂ) = inner ℂ (cu hΦ h c M γ) (cu hΦ h c M' β) := by
      rw [hγ, ← hp]
      calc (inner ℂ p p : ℂ) = inner ℂ p (rP hΦ h c M (cu hΦ h c M' β)) := by rw [← hp]
        _ = inner ℂ (rP hΦ h c M p) (cu hΦ h c M' β) := (rP_symm h c M p _).symm
        _ = inner ℂ p (cu hΦ h c M' β) := by rw [rP_self hpS]
    have h3 := cu_inner (hΦ := hΦ) hb hb' (fun _ => hdis) hcr γ β
    rw [← h2, hint, ← hq, ← hg] at h3
    have h4 : ‖p‖ ^ 2 ≤ ‖(inner ℂ p p : ℂ)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) p]
      exact RCLike.re_le_norm _
    refine h4.trans (h3.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hg0) (mul_nonneg hκ hq0)
  have h5 : q * g ^ 2 ≤ M.card * W * ‖p‖ ^ 2 := by
    have h6 := cu_low (hΦ := hΦ) hb hW hα γ
    rwa [hγ, ← hp, ← hq, ← hg] at h6
  rw [← hp, ← hq]
  have hK : 0 ≤ (M.card : ℝ) * W := mul_nonneg (Nat.cast_nonneg _) hW
  by_cases h7 : ‖p‖ ^ 2 = 0
  · rw [h7]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ) hK) (sq_nonneg B)) hq0
  · have h8 : 0 < ‖p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h7)
    refine le_of_mul_le_mul_right ?_ h8
    calc ‖p‖ ^ 2 * ‖p‖ ^ 2 ≤ κ * q * (g * B) * (κ * q * (g * B)) := mul_self_le_mul_self h8.le h1
      _ = κ ^ 2 * B ^ 2 * q * (q * g ^ 2) := by ring
      _ ≤ κ ^ 2 * B ^ 2 * q * (M.card * W * ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left h5
          (mul_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg B)) hq0)
      _ = κ ^ 2 * (M.card * W) * B ^ 2 * q * ‖p‖ ^ 2 := by ring

/-! ### Hypothesis (2) on dyadic cells -/

theorem cell_eq (hw : 0 < w) (h : ℕ) (c : ℤ) :
    cS l w h c = Set.Ico (l + c * gs w h) (l + c * gs w h + gs w h) := by
  ext x
  exact gi_iff hw h x c

/-- Of two cells which meet, the deeper one is contained in the other. -/
theorem cell_inter (hw : 0 < w) {h h' : ℕ} (hh : h ≤ h') {c c' : ℤ} {x₀ : ℝ} (h1 : gi l w h x₀ = c)
    (h2 : gi l w h' x₀ = c') : cS l w h' c' ⊆ cS l w h c := by
  have h3 : ∀ (n : ℕ) (x y : ℝ), gi l w (h + n) x = gi l w (h + n) y → gi l w h x = gi l w h y := by
    intro n
    induction n with
    | zero => exact fun x y e => e
    | succ n ih =>
      intro x y e
      refine ih x y ?_
      rw [gi_half hw (h + n) x, gi_half hw (h + n) y]
      exact congrArg (· / 2) e
  obtain ⟨n, rfl⟩ : ∃ n, h' = h + n := ⟨h' - h, by omega⟩
  intro x hx
  have h4 : gi l w (h + n) x = c' := hx
  show gi l w h x = c
  rw [← h1]
  exact h3 n x x₀ (h4.trans h2.symm)

/-- A cell of the grid which meets the root is contained in it. -/
theorem cell_root (hw : 0 < w) {h : ℕ} {c : ℤ} {x₀ : ℝ} (hx : x₀ ∈ Ro l w) (h1 : gi l w h x₀ = c) :
    cS l w h c ⊆ Ro l w := by
  have h0 : Ro l w = cS l w 0 0 := by
    rw [cell_eq hw]
    unfold gs
    rw [Int.cast_zero, zero_mul, add_zero, pow_zero, div_one]
  have h2 : gi l w 0 x₀ = 0 := by
    have h3 : x₀ ∈ cS l w 0 0 := by
      rw [← h0]
      exact hx
    exact h3
  rw [h0]
  exact cell_inter hw (Nat.zero_le h) h2 h1

/-- **The cross-pair hypothesis on dyadic cells**: it is enough to bound the integrals over the smaller of two meeting
cells, an interval `[u, u + gs w n)` in the root. -/
theorem cross_cells (hw : 0 < w) {κ : ℝ} {h h' : ℕ} {c c' : ℤ} {M M' : Finset (Fin d)}
    (hcr : ∀ x₀ ∈ Ro l w, gi l w h x₀ = c → gi l w h' x₀ = c' → ∀ m ∈ M, ∀ m' ∈ M', ∀ u,
      Set.Ico u (u + gs w (max h h')) = cS l w (max h h') (gi l w (max h h') x₀) →
        ‖∫ x in Set.Ico u (u + gs w (max h h')), conj (φ x m) * φ x m'‖ ≤ κ * gs w (max h h')) :
    Pair l w φ κ h c M h' c' M' := by
  intro m hm m' hm'
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have hmA : MeasurableSet (cS l w h c ∩ cS l w h' c') := (cS_meas l w h c).inter (cS_meas l w h' c')
  by_cases hmeet : Meet l w h c h' c'
  · obtain ⟨x₀, hx, h1, h2⟩ := hmeet
    obtain ⟨k, hk⟩ : ∃ k, k = gi l w (max h h') x₀ := ⟨_, rfl⟩
    -- the intersection is the deeper cell
    have h3 : cS l w h c ∩ cS l w h' c' = cS l w (max h h') k := by
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (cell_inter hw (le_max_left h h') h1 hk.symm) (cell_inter hw (le_max_right h h') h2 hk.symm))
      rcases le_total h h' with hh | hh
      · have e : max h h' = h' := max_eq_right hh
        rw [e, h2] at hk
        rw [e, hk]
        exact Set.inter_subset_right
      · have e : max h h' = h := max_eq_left hh
        rw [e, h1] at hk
        rw [e, hk]
        exact Set.inter_subset_left
    have h4 := cell_eq (l := l) hw (max h h') k
    have h5 : cS l w (max h h') k ⊆ Ro l w := cell_root hw hx hk.symm
    have h6 : (mur l w).restrict (cS l w (max h h') k) = (volume : Measure ℝ).restrict (cS l w (max h h') k) := by
      rw [Measure.restrict_restrict (cS_meas l w _ k), Set.inter_eq_left.2 h5]
    have h7 : (mur l w).real (cS l w (max h h') k) = gs w (max h h') := by
      show ((mur l w) (cS l w (max h h') k)).toReal = _
      rw [Measure.restrict_apply (cS_meas l w _ k), Set.inter_eq_left.2 h5, h4, Real.volume_Ico, add_sub_cancel_left,
        ENNReal.toReal_ofReal (gs_pos hw _).le]
    rw [h3, h7, h6, h4]
    exact hcr x₀ hx h1 h2 m hm m' hm' (l + k * gs w (max h h')) (by rw [← h4, hk])
  · -- the two cells do not meet in the root
    have h8 : (mur l w) (cS l w h c ∩ cS l w h' c') = 0 := by
      rw [Measure.restrict_apply hmA]
      have h9 : cS l w h c ∩ cS l w h' c' ∩ Ro l w = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun x hx => hmeet ⟨x, hx.2, hx.1.1, hx.1.2⟩
      rw [h9, measure_empty]
    have h10 : (mur l w).restrict (cS l w h c ∩ cS l w h' c') = 0 := Measure.restrict_eq_zero.2 h8
    have h11 : (mur l w).real (cS l w h c ∩ cS l w h' c') = 0 := by
      show ((mur l w) (cS l w h c ∩ cS l w h' c')).toReal = 0
      rw [h8, ENNReal.toReal_zero]
    rw [h10, h11, integral_zero_measure, norm_zero, mul_zero]

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 8.8 (pp. 71-72): composition with the lift and the main histories

For every group `G` there are rows `A k`, `grp k = G`, with squared Bessel bound `K`.  Each is local to a decision cell
`(dep k, c k)`, a main endpoint cell with a downstream actual use certificate for `G`.  In the application
`A k = P_e R_G`, with a projection `P_e` of Lemma 8.7 on a smaller cell and the bounded pointwise lift `R_G` of Lemma 8.1.

* `rows_comp_A` — Lemma 3.4 for local rows with Bessel bound `A` and values in any normed space;
* `syn_of_bessel`, `bessel_of_syn` — duality for operators between two Hilbert spaces;
* `outer_rows` — the outer ball projection of one group inserted by Lemma 3.4;
* `adj_us` — the ranges of the adjoints are in the usable spaces of the main balls, on the whole decision cells;
* `joint_rows` — the joint Bessel bound over all groups, before the shared histories;
* **`rows_choice`** — the shared histories inserted by Lemma 3.4, for one choice of the pads;
* **`lemma_8_8`** — the lemma for averaged outputs;
* `rP_cut`, **`lemma_8_8_modes`** — the lemma for `P_e R_G`.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero Side
open Catalog (act act_nil act_true)
open scoped Classical

noncomputable section

variable {d d' : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {D : ℝ}

/-! ### Lemma 3.4 with a Bessel constant -/

theorem rows_comp_A {mk : ℕ → ℕ → ℤ → Finset (Fin d)} (hw : 0 < w) (hD : 2 ≤ D)
    (hF : ∀ j, Fam l w D (mk j) birth φ α) {Row : Type*} [Fintype Row] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (dep : Row → ℕ) (c : Row → ℤ) (B : Row → (LV d l w →L[ℂ] Y)) {A : ℝ} (hA : 0 < A)
    (hB : ∀ g, ∑ q, ‖B q g‖ ^ 2 ≤ A * ‖g‖ ^ 2) (hloc : ∀ q g, B q (RR (cS_meas l w (dep q) (c q)) g) = B q g)
    (u : List (ℕ × Bool)) (z : LV d l w) :
    ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2 ≤ A * (cwD D u.length * ‖z‖) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Real.sqrt A)⁻¹ := ⟨_, rfl⟩
  have hs2 : A * s ^ 2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hA.le]
    exact mul_inv_cancel₀ hA.ne'
  have hn : ∀ q g, ‖((s : ℂ) • B q) g‖ ^ 2 = s ^ 2 * ‖B q g‖ ^ 2 := by
    intro q g
    rw [ContinuousLinearMap.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := rows_comp hw hD hF dep c (fun q => (s : ℂ) • B q)
    (fun g => by
      show ∑ q, ‖((s : ℂ) • B q) g‖ ^ 2 ≤ ‖g‖ ^ 2
      rw [sum_congr rfl fun q _ => hn q g, ← mul_sum]
      calc s ^ 2 * ∑ q, ‖B q g‖ ^ 2 ≤ s ^ 2 * (A * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left (hB g) (sq_nonneg _)
        _ = A * s ^ 2 * ‖g‖ ^ 2 := by ring
        _ = ‖g‖ ^ 2 := by rw [hs2, one_mul])
    (fun q g => by
      show ((s : ℂ) • B q) (RR (cS_meas l w (dep q) (c q)) g) = ((s : ℂ) • B q) g
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hloc]) u z
  have h2 : s ^ 2 * ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2 ≤ (cwD D u.length * ‖z‖) ^ 2 := by
    rw [mul_sum]
    exact le_trans (le_of_eq (sum_congr rfl fun q _ => (hn q _).symm)) h
  calc ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2
      = A * s ^ 2 * ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2 := by rw [hs2, one_mul]
    _ = A * (s ^ 2 * ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2) := by ring
    _ ≤ A * (cwD D u.length * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h2 hA.le

/-! ### Duality -/

section Dual

variable {X Y κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y]
  [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A Bessel bound gives a synthesis bound for the adjoints. -/
theorem syn_of_bessel {T : κ → (X →L[ℂ] Y)} (s : Finset κ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ∑ k ∈ s, ‖T k x‖ ^ 2 ≤ M * ‖x‖ ^ 2) (y : κ → Y) :
    ‖∑ k ∈ s, ContinuousLinearMap.adjoint (T k) (y k)‖ ^ 2 ≤ M * ∑ k ∈ s, ‖y k‖ ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ k ∈ s, ContinuousLinearMap.adjoint (T k) (y k) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ s, ‖y k‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖z‖ ^ 2 ≤ ∑ k ∈ s, ‖T k z‖ * ‖y k‖ := by
    have h2 : RCLike.re (inner ℂ z z : ℂ) = ∑ k ∈ s, RCLike.re (inner ℂ (T k z) (y k) : ℂ) := by
      have h3 : (inner ℂ z z : ℂ) = inner ℂ z (∑ k ∈ s, ContinuousLinearMap.adjoint (T k) (y k)) := by rw [← hz]
      rw [h3, inner_sum, map_sum]
      exact sum_congr rfl fun k _ => by rw [ContinuousLinearMap.adjoint_inner_right]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) z, h2]
    exact sum_le_sum fun k _ => re_inner_le_norm (𝕜 := ℂ) (T k z) (y k)
  have h4 : (∑ k ∈ s, ‖T k z‖ * ‖y k‖) ^ 2 ≤ M * ‖z‖ ^ 2 * S := by
    rw [hS]
    exact (sum_mul_sq_le_sq_mul_sq s (fun k => ‖T k z‖) fun k => ‖y k‖).trans
      (mul_le_mul_of_nonneg_right (h z) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← hz, ← hS]
  rcases (sq_nonneg ‖z‖).eq_or_lt with h5 | h5
  · rw [← h5]
    exact mul_nonneg hM hS0
  · refine le_of_mul_le_mul_right ?_ h5
    calc ‖z‖ ^ 2 * ‖z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ k ∈ s, ‖T k z‖ * ‖y k‖) ^ 2 := pow_le_pow_left₀ h5.le h1 2
      _ ≤ M * ‖z‖ ^ 2 * S := h4
      _ = M * S * ‖z‖ ^ 2 := by ring

/-- A synthesis bound for the adjoints gives a Bessel bound. -/
theorem bessel_of_syn [Fintype κ] {T : κ → (X →L[ℂ] Y)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y : κ → Y, ‖∑ k, ContinuousLinearMap.adjoint (T k) (y k)‖ ^ 2 ≤ M * ∑ k, ‖y k‖ ^ 2) (x : X) :
    ∑ k, ‖T k x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ‖T k x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ k, ContinuousLinearMap.adjoint (T k) (T k x) := ⟨_, rfl⟩
  have h0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : RCLike.re (inner ℂ x z : ℂ) = S := by
    rw [hz, inner_sum, map_sum, hS]
    refine sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (T k x)
  have h2 : S ≤ ‖x‖ * ‖z‖ := by
    rw [← h1]
    exact re_inner_le_norm (𝕜 := ℂ) x z
  have h3 : ‖z‖ ^ 2 ≤ M * S := by
    rw [hz, hS]
    exact h fun k => T k x
  rw [← hS]
  rcases h0.eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_nonneg hM (sq_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h4
    calc S * S ≤ ‖x‖ * ‖z‖ * (‖x‖ * ‖z‖) := mul_self_le_mul_self h0 h2
      _ = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (M * S) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = M * ‖x‖ ^ 2 * S := by ring

end Dual

/-! ### One choice of the pads -/

variable {𝒢 : Type*} [Fintype 𝒢] {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ}
  {κ : Type*} [Fintype κ]

/-- **Rows with certified decision cells**, with squared Bessel bound `K` in every group. -/
structure DecRows (l w : ℝ) (Use : 𝒢 → ℕ → ℤ → Prop) (grp : κ → 𝒢) (dep : κ → ℕ) (c : κ → ℤ)
    (A : κ → (LV d l w →L[ℂ] LV d' l w)) (K : ℝ) : Prop where
  pos : 0 < K
  cert : ∀ k, Use (grp k) (dep k) (c k)
  loc : ∀ k g, A k (RR (cS_meas l w (dep k) (c k)) g) = A k g
  bessel : ∀ G g, ∑ k ∈ univ.filter (fun k => grp k = G), ‖A k g‖ ^ 2 ≤ K * ‖g‖ ^ 2

variable {grp : κ → 𝒢} {dep : κ → ℕ} {c : κ → ℤ} {A : κ → (LV d l w →L[ℂ] LV d' l w)} {K : ℝ}

/-- **The outer ball of one group**, by Lemma 3.4 with one factor. -/
theorem outer_rows (hw : 0 < w) (hD : 2 ≤ D) (hA : DecRows l w Use grp dep c A K)
    {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ G, Fam l w D (bm G) birth φ α) (G : 𝒢) (z : LV d l w) :
    ∑ k ∈ univ.filter (fun k => grp k = G), ‖A k (PP ((hG G).mem hD) (bm G) (dep k) z)‖ ^ 2 ≤
      K * cwD D 1 ^ 2 * ‖z‖ ^ 2 := by
  obtain ⟨A', hA'⟩ : ∃ A' : κ → (LV d l w →L[ℂ] LV d' l w), ∀ k, A' k = if grp k = G then A k else 0 :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ k g, ‖A' k g‖ ^ 2 = if grp k = G then ‖A k g‖ ^ 2 else 0 := by
    intro k g
    rw [hA']
    by_cases h : grp k = G
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ContinuousLinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
  have h2 := rows_comp_A (mk := fun _ => bm G) hw hD (fun _ => hG G) dep c A' hA.pos
    (fun g => by
      rw [sum_congr rfl fun k _ => h1 k g, ← sum_filter]
      exact hA.bessel G g)
    (fun k g => by
      rw [hA']
      by_cases h : grp k = G
      · rw [if_pos h]
        exact hA.loc k g
      · rw [if_neg h, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]) [(0, true)] z
  have h3 : ∀ k, act (pf ((hG G).mem hD) (fun _ : ℕ => bm G) (dep k)) [(0, true)] z =
      PP ((hG G).mem hD) (bm G) (dep k) z := fun k => by
    rw [act_true, act_nil]
    rfl
  have h4 : ∑ k, ‖A' k (PP ((hG G).mem hD) (bm G) (dep k) z)‖ ^ 2 ≤ K * (cwD D 1 * ‖z‖) ^ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h2
    exact congrArg (fun y : LV d l w => ‖A' k y‖ ^ 2) (h3 k).symm
  rw [sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => (h1 k _).symm)) (h4.trans (le_of_eq ?_))
  ring

/-- Restriction to a cell, in the two notations. -/
theorem rr_cu (n : ℕ) (m : ℤ) (g : LV d l w) : RR (cS_meas l w n m) g = Cu d l w n {m} g :=
  RR_congr (cS_meas l w n m) (uS_meas l w n {m}) (fun _ _ => Iff.rfl) g

/-- **The ranges of the adjoints** are in the usable ball space of the group, on the entire decision cell. -/
theorem adj_us (hw : 0 < w) (hA : DecRows l w Use grp dep c A K)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (bm : 𝒢 → ℕ → ℤ → Finset (Fin d)) (k : κ) (y : LV d' l w) :
    ContinuousLinearMap.adjoint ((A k).comp (PP hΦ (bm (grp k)) (dep k))) y ∈ Us hΦ (bm (grp k)) (Use (grp k)) := by
  have h1 : ContinuousLinearMap.adjoint (A k) y = Cu d l w (dep k) {c k} (ContinuousLinearMap.adjoint (A k) y) := by
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← Cu_symm, ← rr_cu, ContinuousLinearMap.adjoint_inner_right, hA.loc]
  have h2 : ContinuousLinearMap.adjoint ((A k).comp (PP hΦ (bm (grp k)) (dep k))) y =
      PP hΦ (bm (grp k)) (dep k) (Cu d l w (dep k) {c k} (ContinuousLinearMap.adjoint (A k) y)) := by
    refine ext_inner_left ℂ fun x => ?_
    rw [← h1, ContinuousLinearMap.adjoint_inner_right, ← PP_symm, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply]
  rw [h2]
  refine cu_us hw hΦ (fun m hm => ?_) _
  have hm' : m = c k := hm
  rw [hm']
  exact hA.cert k

/-- **The joint Bessel bound before the shared histories.** -/
theorem joint_rows (hw : 0 < w) (hD : 2 ≤ D) (hA : DecRows l w Use grp dep c A K)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ G, Fam l w D (bm G) birth φ α)
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) (z : LV d l w) :
    ∑ k, ‖A k (PP hΦ (bm (grp k)) (dep k) z)‖ ^ 2 ≤ 2 * (K * cwD D 1 ^ 2) * ‖z‖ ^ 2 := by
  have hK : 0 ≤ K * cwD D 1 ^ 2 := mul_nonneg hA.pos.le (sq_nonneg _)
  refine bessel_of_syn (T := fun k => (A k).comp (PP hΦ (bm (grp k)) (dep k))) (mul_nonneg zero_le_two hK)
    (fun y => ?_) z
  obtain ⟨Y, hY⟩ : ∃ Y : 𝒢 → LV d l w, ∀ G, Y G = ∑ k ∈ univ.filter (fun k => grp k = G),
      ContinuousLinearMap.adjoint ((A k).comp (PP hΦ (bm (grp k)) (dep k))) (y k) := ⟨_, fun _ => rfl⟩
  -- one group
  have h1 : ∀ G, ‖Y G‖ ^ 2 ≤ K * cwD D 1 ^ 2 * ∑ k ∈ univ.filter (fun k => grp k = G), ‖y k‖ ^ 2 := by
    intro G
    rw [hY]
    refine syn_of_bessel (T := fun k => (A k).comp (PP hΦ (bm (grp k)) (dep k)))
      (univ.filter fun k => grp k = G) hK (fun x => ?_) y
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) (outer_rows hw hD hA hG G x)
    have hkG : grp k = G := (mem_filter.1 hk).2
    show ‖A k (PP hΦ (bm (grp k)) (dep k) x)‖ ^ 2 = ‖A k (PP ((hG G).mem hD) (bm G) (dep k) x)‖ ^ 2
    rw [hkG]
  -- different groups
  have h2 : ‖∑ G, Y G‖ ^ 2 ≤ 2 * ∑ G, ‖Y G‖ ^ 2 := by
    refine us_sep hw hΦ hS Y fun G => ?_
    rw [hY]
    refine Submodule.sum_mem _ fun k hk => ?_
    have h3 := adj_us hw hA hΦ bm k (y k)
    have hkG : grp k = G := (mem_filter.1 hk).2
    rw [← hkG]
    exact h3
  have h4 : ∑ G, Y G = ∑ k, ContinuousLinearMap.adjoint ((A k).comp (PP hΦ (bm (grp k)) (dep k))) (y k) := by
    rw [sum_congr rfl fun G _ => hY G]
    exact sum_fiberwise_of_maps_to (fun k _ => mem_univ (grp k)) _
  have h5 : ∑ G, ∑ k ∈ univ.filter (fun k => grp k = G), ‖y k‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 :=
    sum_fiberwise_of_maps_to (fun k _ => mem_univ (grp k)) _
  show ‖∑ k, ContinuousLinearMap.adjoint ((A k).comp (PP hΦ (bm (grp k)) (dep k))) (y k)‖ ^ 2 ≤
    2 * (K * cwD D 1 ^ 2) * ∑ k, ‖y k‖ ^ 2
  rw [← h4]
  refine h2.trans ?_
  calc 2 * ∑ G, ‖Y G‖ ^ 2
      ≤ 2 * ∑ G, K * cwD D 1 ^ 2 * ∑ k ∈ univ.filter (fun k => grp k = G), ‖y k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => h1 G) zero_le_two
    _ = 2 * (K * cwD D 1 ^ 2) * ∑ k, ‖y k‖ ^ 2 := by rw [← mul_sum, h5]; ring

/-- **Lemma 8.8 for one choice of the pads.** -/
theorem rows_choice (hw : 0 < w) (hD : 2 ≤ D) (hA : DecRows l w Use grp dep c A K)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ G, Fam l w D (bm G) birth φ α)
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) (hc : 0 < cwD D 1) {mk : ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ j, Fam l w D (mk j) birth φ α) (u : List (ℕ × Bool)) (F : LV d l w) :
    ∑ k, ‖A k (Zg hΦ bm mk u F (grp k) (dep k))‖ ^ 2 ≤
      2 * (K * cwD D 1 ^ 2) * (cwD D u.length * ‖F‖) ^ 2 := by
  have hK : 0 < 2 * (K * cwD D 1 ^ 2) := mul_pos zero_lt_two (mul_pos hA.pos (pow_pos hc 2))
  exact rows_comp_A hw hD hF dep c (fun k => (A k).comp (PP hΦ (bm (grp k)) (dep k))) hK
    (fun g => joint_rows hw hD hA hΦ hG hS g)
    (fun k g => by
      show A k (PP hΦ (bm (grp k)) (dep k) (RR (cS_meas l w (dep k) (c k)) g)) = A k (PP hΦ (bm (grp k)) (dep k) g)
      rw [PP_cell hΦ (bm (grp k)) hw le_rfl (c k) g, hA.loc]) u F

/-! ### Averages over the pads -/

theorem cwD_pos (hD : 2 ≤ D) (m : ℕ) : 0 < cwD D m := by
  have h := (base_bounds D hD m m le_rfl).1
  exact pow_pos (by linarith) _

theorem cwD_le_vwD (hD : 2 ≤ D) {n m : ℕ} (h : n ≤ m) : cwD D n ≤ vwD D (m + 1) :=
  single_le_sum (f := fun j => cwD D j) (fun j _ => cwD_nonneg hD j) (mem_range.2 (Nat.lt_succ_of_le h))

/-- **Lemma 8.8.**  The frozen outputs are coupled averages over the choices `a` of the pads (signs and the expansion of
complements are included in the weights) of `L^a_{G,u_e} B^a_{u_e} F`, where the shared product has at most `m` factors.
The rows of all groups together have squared bound `G₀ ‖F‖²`. -/
theorem lemma_8_8 (hw : 0 < w) (hD : 2 ≤ D) (hA : DecRows l w Use grp dep c A K)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)}
    (hG : ∀ a G, Fam l w D (bm a G) birth φ α) (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm)
    {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} (hF : ∀ a j, Fam l w D (mk a j) birth φ α)
    {u : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hu : ∀ a, (u a).length ≤ m) (F : LV d l w) :
    ∑ k, ‖A k (∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F (grp k) (dep k))‖ ^ 2 ≤
      (∑ a, ‖θ a‖) ^ 2 * (2 * (K * cwD D 1 ^ 2) * (vwD D (m + 1) * ‖F‖) ^ 2) := by
  have h1 : ∀ a, ∑ k, ‖A k (Zg hΦ (bm a) (mk a) (u a) F (grp k) (dep k))‖ ^ 2 ≤
      2 * (K * cwD D 1 ^ 2) * (vwD D (m + 1) * ‖F‖) ^ 2 := by
    intro a
    refine (rows_choice hw hD hA hΦ (hG a) (hS a) (cwD_pos hD 1) (hF a) (u a) F).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (mul_nonneg hA.pos.le (sq_nonneg _)))
    exact pow_le_pow_left₀ (mul_nonneg (cwD_nonneg hD _) (norm_nonneg F))
      (mul_le_mul_of_nonneg_right (cwD_le_vwD hD (hu a)) (norm_nonneg F)) 2
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (avg_rows θ h1)
  have e : A k (∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F (grp k) (dep k)) =
      ∑ a, θ a • A k (Zg hΦ (bm a) (mk a) (u a) F (grp k) (dep k)) := by
    rw [map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  exact congrArg (fun y : LV d' l w => ‖y‖ ^ 2) e

/-! ### The rows `P_e R_G` -/

section ModeRows

variable {birth' : Fin d' → Set ℝ} {φ' : ℝ → Fin d' → ℂ} {α' : Fin d' → ℝ}
  {hΨ : ∀ i, MemLp (birthColumn birth' φ' α' i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

theorem rr_gen {E : Set ℝ} (hE : MeasurableSet E) {h : ℕ} {m : ℤ} (hsub : ∀ x ∈ Ro l w, gi l w h x = m → x ∈ E)
    (i : Fin d') : RR hE (gen hΨ h m i) = gen hΨ h m i := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [RR_ae hE (gen hΨ h m i), gen_ae hΨ h m i, ae_restrict_mem hI] with x a1 a2 a3
  rw [a1]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
  · have h1 : x ∉ cS l w h m := fun e => hx (hsub x a3 e)
    rw [Set.indicator_of_notMem hx, a2, Set.indicator_of_notMem h1]

theorem rr_row {E : Set ℝ} (hE : MeasurableSet E) {h : ℕ} {m : ℤ} (hsub : ∀ x ∈ Ro l w, gi l w h x = m → x ∈ E)
    {M : Finset (Fin d')} {y : LV d' l w} (hy : y ∈ rowS hΨ h m M) : RR hE y = y := by
  obtain ⟨β, rfl⟩ := mem_rowS.1 hy
  unfold cu
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, rr_gen hE hsub i]

/-- A row projection depends only on the restriction to any larger set. -/
theorem rP_cut {E : Set ℝ} (hE : MeasurableSet E) {h : ℕ} {m : ℤ} (hsub : ∀ x ∈ Ro l w, gi l w h x = m → x ∈ E)
    (M : Finset (Fin d')) (F : LV d' l w) : rP hΨ h m M (RR hE F) = rP hΨ h m M F := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (rP_mem h m M F) fun y hy => ?_
  rw [inner_sub_left, RR_symm, rr_row hE hsub hy, rP_symm, rP_self hy, sub_self]

/-- **Lemma 8.8 for the mode rows.**  `R G` is the bounded pointwise lift of the group, which commutes with all
restrictions; the row `k` has the cell `(dv k, cv k)` contained in the decision cell `(dep k, c k)`, and the label set
`M k`. -/
theorem decRows_modes {R : 𝒢 → (LV d l w →L[ℂ] LV d' l w)} {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ G g, ‖R G g‖ ≤ ρ * ‖g‖)
    (hRc : ∀ G {E : Set ℝ} (hE : MeasurableSet E) g, R G (RR hE g) = RR hE (R G g)) {dv : κ → ℕ} {cv : κ → ℤ}
    {M : κ → Finset (Fin d')} (hcert : ∀ k, Use (grp k) (dep k) (c k))
    (hsub : ∀ k, ∀ x ∈ Ro l w, gi l w (dv k) x = cv k → gi l w (dep k) x = c k) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hP : ∀ G F, ∑ k ∈ univ.filter (fun k => grp k = G), ‖rP hΨ (dv k) (cv k) (M k) F‖ ^ 2 ≤ K₀ * ‖F‖ ^ 2) :
    DecRows l w Use grp dep c (fun k => (rP hΨ (dv k) (cv k) (M k)).comp (R (grp k))) (K₀ * ρ ^ 2) where
  pos := mul_pos hK₀ (pow_pos hρ 2)
  cert := hcert
  loc := fun k g => by
    show rP hΨ (dv k) (cv k) (M k) (R (grp k) (RR (cS_meas l w (dep k) (c k)) g)) =
      rP hΨ (dv k) (cv k) (M k) (R (grp k) g)
    rw [hRc, rP_cut (cS_meas l w (dep k) (c k)) (hsub k)]
  bessel := fun G g => by
    have h1 : ∑ k ∈ univ.filter (fun k => grp k = G), ‖rP hΨ (dv k) (cv k) (M k) (R (grp k) g)‖ ^ 2 =
        ∑ k ∈ univ.filter (fun k => grp k = G), ‖rP hΨ (dv k) (cv k) (M k) (R G g)‖ ^ 2 :=
      sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
    show ∑ k ∈ univ.filter (fun k => grp k = G), ‖rP hΨ (dv k) (cv k) (M k) (R (grp k) g)‖ ^ 2 ≤ K₀ * ρ ^ 2 * ‖g‖ ^ 2
    rw [h1]
    refine (hP G (R G g)).trans ?_
    calc K₀ * ‖R G g‖ ^ 2 ≤ K₀ * (ρ * ‖g‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR G g) 2) hK₀.le
      _ = K₀ * ρ ^ 2 * ‖g‖ ^ 2 := by ring

end ModeRows

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 3.5: logarithmic covers and the number of scales

The estimates for one real vector.

## Main declarations

* Definitions: `heightScalarAssemblyEval`, `heightValue`, `HeightScalarAssemblyCode`, `heightScalarAssemblyNum`, `heightScalarAssemblyDen`, `heightScalarAssemblyValues` and others.
* Results: `width_nonneg`, `no_height_chain`, `log_packing`, `height_log_cover`, `height_scale_count`, `height_bin_count`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

def heightScalarAssemblyEval (d : ℕ) (ξ : Fin d → ℝ) (p : Fin d → ℤ) (q : Fin d → ℕ) : ℝ :=
  |∑ j, ((p j : ℝ)/(q j : ℝ))*ξ j|

/-- Precisely the positive magnitudes of rational evaluations at height B. Using unreduced fractions gives exactly
the same set as reduced fractions. -/
def heightValue (d B : ℕ) (ξ : Fin d → ℝ) (v : ℝ) : Prop :=
  0 < v ∧ ∃ (p : Fin d → ℤ) (q : Fin d → ℕ),
    (∀ j, |(p j : ℝ)| ≤ B) ∧ (∀ j, 0 < q j ∧ q j ≤ B) ∧
    v = heightScalarAssemblyEval d ξ p q

/-- Finite enumeration of all allowed rational coefficient vectors. -/
abbrev HeightScalarAssemblyCode (d B : ℕ) := Fin d → Fin (2*B+1) × Fin (B+1)

def heightScalarAssemblyNum {d B : ℕ} (a : HeightScalarAssemblyCode d B) (j : Fin d) : ℤ :=
  ((a j).1.val : ℤ) - (B : ℤ)

def heightScalarAssemblyDen {d B : ℕ} (a : HeightScalarAssemblyCode d B) (j : Fin d) : ℕ := (a j).2.val

def heightScalarAssemblyValues (d B : ℕ) (ξ : Fin d → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun a : HeightScalarAssemblyCode d B =>
    (∀ j, 0 < heightScalarAssemblyDen a j) ∧ 0 < heightScalarAssemblyEval d ξ (heightScalarAssemblyNum a) (heightScalarAssemblyDen a))).image
    (fun a => heightScalarAssemblyEval d ξ (heightScalarAssemblyNum a) (heightScalarAssemblyDen a))

/-- Exact equivalence between membership in the enumeration and the
paper's rational-height predicate. -/
theorem mem_values (d B : ℕ) (ξ : Fin d → ℝ) (v : ℝ) :
    v ∈ heightScalarAssemblyValues d B ξ ↔ heightValue d B ξ v := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp h
    have hc := (Finset.mem_filter.mp ha).2
    refine ⟨by simpa only [hv] using hc.2, heightScalarAssemblyNum a, heightScalarAssemblyDen a, ?_, ?_, hv.symm⟩
    · intro j
      have hj := (a j).1.isLt
      have hbound : |heightScalarAssemblyNum a j| ≤ (B : ℤ) := by
        unfold heightScalarAssemblyNum
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast hbound
    · intro j
      exact ⟨hc.1 j, by unfold heightScalarAssemblyDen; have h := (a j).2.isLt; omega⟩
  · rintro ⟨hv, p, q, hp, hq, he⟩
    have hp' (j : Fin d) : |p j| ≤ (B : ℤ) := by exact_mod_cast hp j
    let a : HeightScalarAssemblyCode d B := fun j =>
      (⟨(p j + (B : ℤ)).toNat, by
          have hh := abs_le.mp (hp' j)
          have ht := Int.toNat_of_nonneg (show 0 ≤ p j + (B : ℤ) by omega)
          omega⟩,
       ⟨q j, by have hh := (hq j).2; omega⟩)
    have hn : heightScalarAssemblyNum a = p := by
      funext j
      have hh := abs_le.mp (hp' j)
      have ht := Int.toNat_of_nonneg (show 0 ≤ p j + (B : ℤ) by omega)
      change ((p j + (B : ℤ)).toNat : ℤ) - (B : ℤ) = p j
      rw [ht]; ring
    have hd : heightScalarAssemblyDen a = q := by rfl
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hn, hd]
      exact ⟨fun j => (hq j).1, by simpa only [he] using hv⟩
    · rw [hn, hd]
      exact he.symm

def heightScalarAssemblyRatio (d B : ℕ) : ℝ :=
  1 + (d : ℝ)*(((2*(d+1)*B^d+1)^d : ℕ) : ℝ)*(B^d : ℕ)

def heightScalarAssemblyWidth (d B : ℕ) : ℝ := Real.log (heightScalarAssemblyRatio d B) / Real.log 2

theorem ratio_ge_one (d B : ℕ) : 1 ≤ heightScalarAssemblyRatio d B := by
  unfold heightScalarAssemblyRatio
  have h : 0 ≤ (d : ℝ)*(((2*(d+1)*B^d+1)^d : ℕ) : ℝ)*(B^d : ℕ) := by positivity
  linarith

theorem width_nonneg (d B : ℕ) : 0 ≤ heightScalarAssemblyWidth d B := by
  unfold heightScalarAssemblyWidth
  exact div_nonneg (Real.log_nonneg (ratio_ge_one d B)) (Real.log_pos (by norm_num)).le

/-- A chain of d+1 bounded-height rational evaluations is impossible
at the separation threshold. Denominator clearing is derived here. -/
theorem no_height_chain (d B : ℕ) (ξ : Fin d → ℝ)
    (u : Fin (d+1) → ℝ)
    (hu : ∀ i, heightValue d B ξ (u i))
    (hgap : ∀ i j, i < j → heightScalarAssemblyRatio d B * u i < u j) : False := by
  classical
  choose p q hp hq he using fun i => (hu i).2
  choose Q hQpos hQle a ha using fun i : Fin (d+1) =>
    clear_vector_denominators (p i) (q i) B
      (fun j => (hq i j).1) (fun j => (hq i j).2) (hp i)
  let w : Fin (d+1) → ℝ := fun i => ∑ j, ((p i j : ℝ)/(q i j : ℝ))*ξ j
  have hw (i : Fin (d+1)) : u i = |w i| := he i
  apply no_long_cleared_chain d (B^d) (B^d) a (fun i => (Q i : ℤ)) ξ w
  · intro i j
    have h := (ha i j).2
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  · intro i
    have hh := hQle i
    rw [Fintype.card_fin] at hh
    exact ⟨by exact_mod_cast hQpos i, by exact_mod_cast hh⟩
  · intro i
    push_cast
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← mul_assoc, (ha i j).1]
  · intro i
    rw [← hw i]
    exact (hu i).1
  · intro i j hij
    rw [← hw i, ← hw j]
    have h := hgap i j hij
    unfold heightScalarAssemblyRatio at h
    have hpos := (hu i).1
    nlinarith only [h, hpos]

def logValues (d B : ℕ) (ξ : Fin d → ℝ) : Finset ℝ := by
  classical
  exact (heightScalarAssemblyValues d B ξ).image (fun v => Real.log v / Real.log 2)

/-- The dimension bound for separated logarithmic centers, with no
additional packing hypothesis. Sort any d+1 centers and lift them to the
rational evaluations. -/
theorem log_packing (d B : ℕ) (ξ : Fin d → ℝ) (P : Finset ℝ)
    (hP : P ⊆ logValues d B ξ)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → heightScalarAssemblyWidth d B < |x-y|) : P.card ≤ d := by
  classical
  by_contra hh
  have hc : d+1 ≤ P.card := by omega
  let z := P.orderEmbOfCardLe hc
  have hz (i : Fin (d+1)) : z i ∈ P := Finset.orderEmbOfCardLe_mem P hc i
  have he (i : Fin (d+1)) : ∃ v ∈ heightScalarAssemblyValues d B ξ, Real.log v / Real.log 2 = z i :=
    Finset.mem_image.mp (hP (hz i))
  choose u hu hlog using he
  have hval (i : Fin (d+1)) := (mem_values d B ξ (u i)).mp (hu i)
  apply no_height_chain d B ξ u hval
  intro i j hij
  have hlt : z i < z j := z.strictMono hij
  have hs := hsep (z j) (hz j) (z i) (hz i) (ne_of_gt hlt)
  rw [abs_of_pos (sub_pos.mpr hlt), ← hlog i, ← hlog j] at hs
  unfold heightScalarAssemblyWidth at hs
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < heightScalarAssemblyRatio d B := lt_of_lt_of_le (by norm_num) (ratio_ge_one d B)
  have hloglt : Real.log (heightScalarAssemblyRatio d B) + Real.log (u i) < Real.log (u j) := by
    apply (div_lt_div_iff_of_pos_right h2).mp
    rw [add_div]
    linarith
  rw [← Real.log_mul hratio.ne' (hval i).1.ne'] at hloglt
  exact (Real.log_lt_log_iff (mul_pos hratio (hval i).1) (hval j).1).mp hloglt

/-- Scalar part (1): at most d log intervals of width 2W cover all
nonzero rational evaluations. Symmetric intervals cost a factor two. -/
theorem height_log_cover (d B : ℕ) (ξ : Fin d → ℝ) :
    ∃ P : Finset ℝ, P.card ≤ d ∧
      ∀ v, heightValue d B ξ v →
        ∃ p ∈ P, |Real.log v / Real.log 2 - p| ≤ heightScalarAssemblyWidth d B := by
  obtain ⟨P, hP, hc, hs⟩ := separated_net (logValues d B ξ)
    (heightScalarAssemblyWidth d B) (width_nonneg d B)
  refine ⟨P, log_packing d B ξ P hP hs, ?_⟩
  intro v hv
  exact hc _ (Finset.mem_image.mpr ⟨v, (mem_values d B ξ v).mpr hv, rfl⟩)

/-- Corrected scalar part (2) directly for dyadic radii and positive
integer powers, including both powers in the paper. Finite subsets of
the qualifying integers satisfy a uniform bound; the same proof supplies
a finite covering set for all qualifying integers. -/
theorem height_scale_count (d B ℓ : ℕ) (ξ : Fin d → ℝ)
    (r α β : ℝ) (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β) (hℓ : 0 < ℓ)
    (S : Finset ℤ)
    (hS : ∀ n ∈ S, ∃ v, heightValue d B ξ v ∧
      α ≤ (r * (2 : ℝ)^(-n))^ℓ*v ∧ (r * (2 : ℝ)^(-n))^ℓ*v ≤ β) :
    (S.card : ℝ) ≤ (d : ℝ)*((2*heightScalarAssemblyWidth d B +
      (Real.log β - Real.log α)/Real.log 2)/(ℓ : ℝ)+1) := by
  classical
  obtain ⟨P, hp, hc⟩ := height_log_cover d B ξ
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hb : 0 < β := lt_of_lt_of_le hα hαβ
  let A := Real.log α / Real.log 2
  let D := Real.log β / Real.log 2
  let R := Real.log r / Real.log 2
  let W := heightScalarAssemblyWidth d B
  have hW : 0 ≤ W := width_nonneg d B
  have hAD : A ≤ D := div_le_div_of_nonneg_right (Real.log_le_log hα hαβ) h2.le
  let a (p : ℝ) := (p-W+(ℓ : ℝ)*R-D)/(ℓ : ℝ)
  let b (p : ℝ) := (p+W+(ℓ : ℝ)*R-A)/(ℓ : ℝ)
  have hcover : ∀ n ∈ S, ∃ p ∈ P, a p ≤ (n : ℝ) ∧ (n : ℝ) ≤ b p := by
    intro n hn
    obtain ⟨v, hv, hlo, hhi⟩ := hS n hn
    obtain ⟨p, hp', hdist⟩ := hc v hv
    have hpos : 0 < r*(2:ℝ)^(-n) := mul_pos hr (zpow_pos (by norm_num) _)
    have hlog : Real.log ((r*(2:ℝ)^(-n))^ℓ*v) =
        (ℓ : ℝ)*(Real.log r - (n:ℝ)*Real.log 2) + Real.log v := by
      rw [Real.log_mul (pow_ne_zero _ hpos.ne') hv.1.ne', Real.log_pow,
        Real.log_mul hr.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
      push_cast <;> ring
    have h1 := Real.log_le_log hα hlo
    have h2' := Real.log_le_log (mul_pos (pow_pos hpos _) hv.1) hhi
    rw [hlog] at h1 h2'
    rw [abs_le] at hdist
    refine ⟨p, hp', ?_, ?_⟩
    · dsimp [a, R, D, W]
      apply (div_le_iff₀ hl).mpr
      have hh := div_le_div_of_nonneg_right h2' h2.le
      have hx : (ℓ:ℝ)*(Real.log r - (n:ℝ)*Real.log 2)/Real.log 2 =
          (ℓ:ℝ)*(Real.log r/Real.log 2 - (n:ℝ)) := by field_simp [h2.ne'] <;> ring
      rw [add_div, hx] at hh
      linarith [hdist.1]
    · dsimp [b, R, A, W]
      apply (le_div_iff₀ hl).mpr
      have hh := div_le_div_of_nonneg_right h1 h2.le
      have hx : (ℓ:ℝ)*(Real.log r - (n:ℝ)*Real.log 2)/Real.log 2 =
          (ℓ:ℝ)*(Real.log r/Real.log 2 - (n:ℝ)) := by field_simp [h2.ne'] <;> ring
      rw [add_div, hx] at hh
      linarith [hdist.2]
  have hwidth : ∀ p : ℝ, b p - a p = (2*W+(D-A))/(ℓ : ℝ) := by
    intro p
    dsimp [a,b]
    ring
  have hnon : 0 ≤ (2*W+(D-A))/(ℓ : ℝ) := div_nonneg (by linarith) hl.le
  have hh := corrected_packet_count P a b ((2*W+(D-A))/(ℓ : ℝ)) 0 S
    hnon (by norm_num) (fun p _ => by linarith [hwidth p])
    (fun p _ => by rw [hwidth]; simp) hcover
  have hp' : (P.card : ℝ) ≤ d := by exact_mod_cast hp
  calc
    _ ≤ (P.card : ℝ)*((2*W+(D-A))/(ℓ : ℝ)+1) := by simpa using hh
    _ ≤ (d : ℝ)*((2*W+(D-A))/(ℓ : ℝ)+1) := by
      exact mul_le_mul_of_nonneg_right hp' (by linarith)
    _ = _ := by dsimp [W,D,A]; ring

/-- The set of occupied dyadic magnitude bins, using floor(log₂ v). -/
def heightBins (d B : ℕ) (ξ : Fin d → ℝ) : Finset ℤ := by
  classical
  exact (logValues d B ξ).image Int.floor

/-- No restriction on ξ is needed. -/
theorem height_bin_count (d B : ℕ) (ξ : Fin d → ℝ) :
    ((heightBins d B ξ).card : ℝ) ≤ (d : ℝ)*(2*heightScalarAssemblyWidth d B+2) := by
  classical
  obtain ⟨P, hp, hc⟩ := height_log_cover d B ξ
  let W := heightScalarAssemblyWidth d B
  have hW : 0 ≤ W := width_nonneg d B
  have hcover : ∀ n ∈ heightBins d B ξ,
      ∃ p ∈ P, p-W-1 ≤ (n:ℝ) ∧ (n:ℝ) ≤ p+W := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp', hdist⟩ := hc v ((mem_values d B ξ v).mp hv)
    rw [abs_le] at hdist
    have hf := Int.floor_le (Real.log v / Real.log 2)
    have hg := Int.lt_floor_add_one (Real.log v / Real.log 2)
    refine ⟨p, hp', ?_, ?_⟩ <;> dsimp [W] <;> linarith
  have h := corrected_packet_count P (fun p => p-W-1) (fun p => p+W)
    (2*W+1) 0 (heightBins d B ξ) (by linarith) (by norm_num)
    (by intro p hp; linarith) (by intro p hp; linarith) hcover
  have hp' : (P.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ (P.card : ℝ)*(2*W+2) := by convert h using 1 <;> ring
    _ ≤ (d : ℝ)*(2*W+2) := mul_le_mul_of_nonneg_right hp' (by linarith)
    _ = _ := rfl

end TrilinearHilbert

end
