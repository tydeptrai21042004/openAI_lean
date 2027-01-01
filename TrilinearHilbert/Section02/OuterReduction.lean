/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Bounds
import TrilinearHilbert.Compat
import TrilinearHilbert.Section04.Tools
import TrilinearHilbert.Section05.Summation
import TrilinearHilbert.Section07.Lemma7_1
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6
import TrilinearHilbert.Statement.Theorem1_1

/-!
# Lemma 2.4: the local forms and the outer reduction

## Contents

1. Measurability of grid cells
2. The local form and its absolute bound
3. Outer kernel
4. Outer partition
5. Local norms and the maximal function
6. Outer lattices
7. Outer kernel cells
8. Outer rescaled cancellation
9. Reduction of Theorem 1.1 to compactly supported inputs
10. Outer scale limit
11. Outer smooth cutoffs
12. The local estimate at a finite depth
13. The least constant in the local estimate
14. Pair integral
15. The local form on `L²` inputs
16. The local estimate with equal exponents
17. Stopping packing
18. Lemma 2.4: nested intervals and first stops
19. Outer sparse
20. Outer normalization
21. Outer recursion
22. Lemma 2.4 (p. 5): the absorption argument
23. Outer concrete window
-/

/-!
# Measurability of grid cells

Native interval geometry; only the project's definitions and Mathlib.

## Main declarations

* Definitions: `cellMeasure`.
* Results: `cell_volume`, `cell_probability`, `cell_memLp`, `kernel_support`, `kernel_bound`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

abbrev cellMeasure (L : GridLattice) (I : GridCell) : Measure ℝ :=
  (ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)

theorem cell_volume (L : GridLattice) (I : GridCell) :
    volume (cellInterval L I) = ENNReal.ofReal (L.scale I.1) := by
  simp [cellInterval, Real.volume_Ico]

theorem cell_probability (L : GridLattice) (I : GridCell) :
    IsProbabilityMeasure (cellMeasure L I) := by
  constructor
  change ((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)) Set.univ = 1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, cell_volume, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne' ENNReal.ofReal_ne_top

theorem cell_memLp (L : GridLattice) (I : GridCell) {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp f p (cellMeasure L I) := by
  exact (hf.restrict (cellInterval L I)).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne')

theorem kernel_support (L : GridLattice) (I : GridCell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : AdmissibleKernel L I c0 C0 w)
    (x t : ℝ) (hn : w x t ≠ 0) (j : Fin 4) :
    progressionCoordinate x t j ∈ cellInterval L I := by
  have h := hw.2.1 x t hn j
  have hp := mul_pos hc (L.scale_pos I.1)
  change cellLeft L I ≤ progressionCoordinate x t j ∧
    progressionCoordinate x t j < cellLeft L I + L.scale I.1
  constructor <;> linarith

theorem kernel_bound (L : GridLattice) (I : GridCell) (c0 C0 : ℝ)
    (w : ℝ → ℝ → ℂ) (hw : AdmissibleKernel L I c0 C0 w) (x t : ℝ) :
    ‖w x t‖ ≤ Real.rpow (2*C0) (2*C0) := by
  simpa [kernelPartial, mul_comm] using hw.2.2.2 0 0 x t

end TrilinearHilbert.Native

end

/-!
# The local form and its absolute bound

Fubini and the triangle inequality for the four-linear local form.

## Main declarations

* Definitions: `localIntegrand`.
* Results: `localIntegrand_enorm`, `local_fubini`, `local_form_le_absolute`, `local_integrand_restrict`, `local_form_scale`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

def localIntegrand (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)

theorem localIntegrand_enorm (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (z : ℝ × ℝ) : ‖localIntegrand w f z‖ₑ =
      ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4,
        ‖f j (progressionCoordinate z.1 z.2 j)‖) := by
  rw [← ofReal_norm]
  simp only [localIntegrand, norm_mul, norm_prod]

/-- Fubini for the original iterated integral, with its exact complex scale. -/
theorem local_fubini (r : ℝ) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hi : Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ))) :
    fourLinearLocalForm r w f = (r : ℂ)⁻¹ ^ 2 *
      ∫ z : ℝ × ℝ, localIntegrand w f z := by
  unfold fourLinearLocalForm
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi] <;> rfl

theorem local_form_le_absolute (r : ℝ) (hr : 0 < r)
    (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hi : Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ))) :
    ENNReal.ofReal ‖fourLinearLocalForm r w f‖ ≤ absoluteLocalForm r w f := by
  have hscale : ‖(r : ℂ)⁻¹ ^ 2‖ₑ = (ENNReal.ofReal r)⁻¹ ^ 2 := by
    simp only [← ofReal_norm, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr]
  rw [ofReal_norm, local_fubini r w f hi, enorm_mul, hscale]
  unfold absoluteLocalForm
  apply _root_.mul_le_mul_right
  simpa only [localIntegrand_enorm] using
    (enorm_integral_le_lintegral_enorm (localIntegrand w f))

theorem local_integrand_restrict (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ) :
    localIntegrand w (fun j => (cellInterval L I).indicator (f j)) z =
      localIntegrand w f z := by
  by_cases hz : w z.1 z.2 = 0
  · simp [localIntegrand, hz]
  · unfold localIntegrand
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact Set.indicator_of_mem (kernel_support L I c0 C0 hc w hw z.1 z.2 hz j) _

/-- Exact simultaneous scaling of the four inputs, before using any stopping estimate. -/
theorem local_form_scale (r : ℝ) (w : ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (a : Fin 4 → ℂ) :
    fourLinearLocalForm r w (fun j x => a j * f j x) =
      (∏ j, a j) * fourLinearLocalForm r w f := by
  unfold fourLinearLocalForm
  have he (x t : ℝ) : w x t * ∏ j : Fin 4, a j * f j (progressionCoordinate x t j) =
      (∏ j : Fin 4, a j) * (w x t * ∏ j : Fin 4, f j (progressionCoordinate x t j)) := by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he, integral_const_mul]
  ring

end TrilinearHilbert.Native

end

/-!
# Outer kernel

The differential kernel W on p. 5 of the manuscript. The jet
functions below stand for the derivatives of ω and φ, with the
successive HasDerivAt relations as hypotheses. The four directional
factorizations are proved explicitly.

## Main declarations

* Definitions: `outerKernel`, `outerKernelPrimitive`.
* Results: `outer_jet_product_derivative`, `outer_directional_derivative`, `outer_directional_window_zero`, `outer_directional_marginal`, `outer_kernel_zero_marginals`, `outer_kernel_spatial_sum`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory Set Filter Topology intervalIntegral

/-- ∂S(∂S−∂X)(∂S−2∂X)(∂S−3∂X)(ω(X)φ(S)). -/
def outerKernel (ω φ : ℕ → ℝ → ℝ) (X S : ℝ) : ℝ :=
  ω 0 X * φ 4 S - 6*ω 1 X*φ 3 S + 11*ω 2 X*φ 2 S - 6*ω 3 X*φ 1 S

/-- The product of the three directional factors other than j. -/
def outerKernelPrimitive (ω φ : ℕ → ℝ → ℝ) (j : Fin 4) (X S : ℝ) : ℝ :=
  match j.val with
  | 0 => ω 0 X*φ 3 S - 6*ω 1 X*φ 2 S + 11*ω 2 X*φ 1 S - 6*ω 3 X*φ 0 S
  | 1 => ω 0 X*φ 3 S - 5*ω 1 X*φ 2 S + 6*ω 2 X*φ 1 S
  | 2 => ω 0 X*φ 3 S - 4*ω 1 X*φ 2 S + 3*ω 2 X*φ 1 S
  | _ => ω 0 X*φ 3 S - 3*ω 1 X*φ 2 S + 2*ω 2 X*φ 1 S

/-- Chain rule along the fixed progression line X=u−jS. -/
theorem outer_jet_product_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (k l : ℕ) (u j s : ℝ) :
    HasDerivAt (fun t => ω k (u-j*t)*φ l t)
      ((-j)*ω (k+1) (u-j*s)*φ l s + ω k (u-j*s)*φ (l+1) s) s := by
  have hline : HasDerivAt (fun t : ℝ => u-j*t) (-j) s := by
    exact (((hasDerivAt_id s).const_mul j).const_sub u).congr_deriv (by ring)
  have h := ((hω k (u-j*s)).comp s hline).mul (hφ l s)
  exact h.congr_deriv (by simp only [Function.comp_apply]; ring)

/-- Each of the four primitives differentiates to the same W along its
own progression line. -/
theorem outer_directional_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (u s : ℝ) (j : Fin 4) :
    HasDerivAt (fun t => outerKernelPrimitive ω φ j (u-(j.val : ℝ)*t) t)
      (outerKernel ω φ (u-(j.val : ℝ)*s) s) s := by
  let H := fun k l => outer_jet_product_derivative ω φ hω hφ k l u (j.val : ℝ) s
  fin_cases j
  · refine ((((((H 0 3).sub ((H 1 2).const_mul 6)).add ((H 2 1).const_mul 11)).sub
      ((H 3 0).const_mul 6))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · refine ((((H 0 3).sub ((H 1 2).const_mul 5)).add ((H 2 1).const_mul 6)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · refine ((((H 0 3).sub ((H 1 2).const_mul 4)).add ((H 2 1).const_mul 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · refine ((((H 0 3).sub ((H 1 2).const_mul 3)).add ((H 2 1).const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring

/-- Finite-window marginal cancellation from the fundamental theorem of
calculus. Both endpoints are in the region where all φ jets vanish. -/
theorem outer_directional_window_zero (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (u A B : ℝ) (j : Fin 4)
    (hA : ∀ k, φ k A = 0) (hB : ∀ k, φ k B = 0) :
    (∫ t in A..B, outerKernel ω φ (u-(j.val : ℝ)*t) t) = 0 := by
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hi : IntervalIntegrable (fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t)
      volume A B := by
    apply Continuous.intervalIntegrable
    unfold outerKernel
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt
    (fun t _ => outer_directional_derivative ω φ hω hφ u t j) hi]
  fin_cases j <;> simp [outerKernelPrimitive, hA, hB]

/-- The whole-line real marginal, using support and an ordinary integral
on a finite interval (no totalized nonintegrable integral). -/
theorem outer_directional_marginal (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (R : ℝ) (hR : 0 < R) (hs : ∀ k t, R ≤ |t| → φ k t = 0)
    (u : ℝ) (j : Fin 4) :
    Integrable (fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t) ∧
      (∫ t, outerKernel ω φ (u-(j.val : ℝ)*t) t) = 0 := by
  let F : ℝ → ℝ := fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hc : Continuous F := by unfold F outerKernel; fun_prop
  have hzero : ∀ t ∉ Ioc (-R) R, F t = 0 := by
    intro t ht
    have ha : R ≤ |t| := by
      by_contra! ha
      exact ht ⟨(abs_lt.mp ha).1, (abs_lt.mp ha).2.le⟩
    have hz (k : ℕ) : φ k t = 0 := hs k t ha
    simp [F, outerKernel, hz]
  have hI : IntegrableOn F (Ioc (-R) R) :=
    (hc.intervalIntegrable (-R) R).1
  have hind : (Ioc (-R) R).indicator F = F := by
    funext t
    by_cases ht : t ∈ Ioc (-R) R
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, hzero t ht]
  constructor
  · change Integrable F
    rw [← hind]
    exact hI.integrable_indicator measurableSet_Ioc
  · change (∫ t, F t) = 0
    rw [← hind, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith)]
    exact outer_directional_window_zero ω φ hω hφ u (-R) R j
      (fun k => hs k (-R) (by simp [abs_of_pos hR]))
      (fun k => hs k R (by simp [abs_of_pos hR]))

/-- Complex-valued admissibility condition (2) of the original paper. -/
theorem outer_kernel_zero_marginals (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (R : ℝ) (hR : 0 < R) (hs : ∀ k t, R ≤ |t| → φ k t = 0) :
    HasZeroProgressionMarginals (fun X S => (outerKernel ω φ X S : ℂ)) := by
  intro u j
  obtain ⟨hi, hz⟩ := outer_directional_marginal ω φ hω hφ R hR hs u j
  refine ⟨?_, ?_⟩
  · exact hi.ofReal
  · rw [integral_complex_ofReal, hz]
    simp

/-- Once the partition of unity and its first three differentiated
identities hold, spatial summation has no remaining cross terms. The finite set represents all translates
nonzero at X. -/
theorem outer_kernel_spatial_sum (ω φ : ℕ → ℝ → ℝ) (F : Finset ℤ)
    (X S : ℝ)
    (h0 : (∑ m ∈ F, ω 0 (X-(m : ℝ))) = 1)
    (h1 : (∑ m ∈ F, ω 1 (X-(m : ℝ))) = 0)
    (h2 : (∑ m ∈ F, ω 2 (X-(m : ℝ))) = 0)
    (h3 : (∑ m ∈ F, ω 3 (X-(m : ℝ))) = 0) :
    (∑ m ∈ F, outerKernel ω φ (X-(m : ℝ)) S) = φ 4 S := by
  calc
    _ = (∑ m ∈ F, ω 0 (X-(m : ℝ))) * φ 4 S -
        6*(∑ m ∈ F, ω 1 (X-(m : ℝ)))*φ 3 S +
        11*(∑ m ∈ F, ω 2 (X-(m : ℝ)))*φ 2 S -
        6*(∑ m ∈ F, ω 3 (X-(m : ℝ)))*φ 1 S := by
      simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
    _ = _ := by simp [h0, h1, h2, h3]

end TrilinearHilbert.Native

end

/-!
# Outer partition

Lemma 2.4, p. 5: construct the partition of unity ω from a smooth
step χ via ω(X)=χ(X)−χ(X−1). This is a choice of the Gevrey cutoff
allowed by the paper. The telescoping identities are exact for all jet
orders, on a finite interval of translates containing the support.

## Main declarations

* Definitions: `outerPartitionJet`.
* Results: `outer_partition_derivative`, `outer_partition_support`, `outer_partition_telescope`, `outer_partition_window`, `outer_partition_all_jets`, `outer_kernel_spatial_sum_from_step`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open scoped BigOperators

/-- The derivative jets of the compactly supported partition function. -/
def outerPartitionJet (χ : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  χ k x - χ k (x-1)

theorem outer_partition_derivative (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ k x, HasDerivAt (χ k) (χ (k+1) x) x) (k : ℕ) (x : ℝ) :
    HasDerivAt (outerPartitionJet χ k) (outerPartitionJet χ (k+1) x) x := by
  have hline : HasDerivAt (fun t : ℝ => t-1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  have h := (hχ k x).sub ((hχ k (x-1)).comp x hline)
  exact h.congr_deriv (by simp [outerPartitionJet])

/-- A step equal to zero on (-∞,0] and constant on [1,∞) gives ω
with support in [0,2] at every derivative order. -/
theorem outer_partition_support (χ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (k : ℕ) (x : ℝ) (hx : x ≤ 0 ∨ 2 ≤ x) :
    outerPartitionJet χ k x = 0 := by
  unfold outerPartitionJet
  rcases hx with hx | hx
  · rw [hleft k x hx, hleft k (x-1) (by linarith), sub_self]
  · rw [hright k x (by linarith), hright k (x-1) (by linarith), sub_self]

/-- The exact spatial telescoping identity before any cutoff estimates. The translates are m0, m0+1, ..., m0+N-1. -/
theorem outer_partition_telescope (χ : ℕ → ℝ → ℝ) (k : ℕ)
    (X : ℝ) (m0 : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, outerPartitionJet χ k (X-(m0 : ℝ)-(i : ℝ))) =
      χ k (X-(m0 : ℝ)) - χ k (X-(m0 : ℝ)-(N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [outerPartitionJet, Nat.cast_succ]
    rw [show X-(m0 : ℝ)-(N : ℝ)-1 = X-(m0 : ℝ)-((N : ℝ)+1) by ring]
    ring

/-- Choose integer endpoints so that both endpoint step values are
constant. All translates outside the range vanish (for every jet). -/
theorem outer_partition_window (X : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ, 1 ≤ X-(m0 : ℝ) ∧
      X-(m0 : ℝ)-(N : ℝ) ≤ 0 ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        X-(m : ℝ) ≤ 0 ∨ 2 ≤ X-(m : ℝ) := by
  have hlo := Int.floor_le X
  have hhi := Int.lt_floor_add_one X
  refine ⟨⌊X⌋-2, 4, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · intro m hm
    rcases hm with hm | hm
    · right
      have hh : (m : ℝ) ≤ ((⌊X⌋ : ℤ) : ℝ) - 2 := by
        exact_mod_cast (show m ≤ ⌊X⌋-2 by omega)
      linarith
    · left
      have hh : ((⌊X⌋ : ℤ) : ℝ) + 2 ≤ (m : ℝ) := by
        exact_mod_cast (show ⌊X⌋+2 ≤ m by omega)
      linarith

/-- Derive all differentiated partition identities from the single
step construction; no independent assumptions on the sums of ω', ω'',
ω''' are needed. -/
theorem outer_partition_all_jets (χ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (X : ℝ) (m0 : ℤ) (N : ℕ) (hl : 1 ≤ X-(m0 : ℝ))
    (hr : X-(m0 : ℝ)-(N : ℝ) ≤ 0) (k : ℕ) :
    (∑ i ∈ Finset.range N, outerPartitionJet χ k (X-(m0 : ℝ)-(i : ℝ))) =
      if k=0 then 1 else 0 := by
  rw [outer_partition_telescope, hright k _ hl, hleft k _ hr, sub_zero]

/-- The spatial summation of W for all nonzero translates. The differentiated partition identities follow from
telescoping. -/
theorem outer_kernel_spatial_sum_from_step (χ φ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (X S : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ,
      (∑ i ∈ Finset.range N,
        outerKernel (outerPartitionJet χ) φ (X-(m0 : ℝ)-(i : ℝ)) S) = φ 4 S ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        outerKernel (outerPartitionJet χ) φ (X-(m : ℝ)) S = 0 := by
  obtain ⟨m0,N,hl,hr,houtside⟩ := outer_partition_window X
  have h := outer_partition_all_jets χ hleft hright X m0 N hl hr
  refine ⟨m0,N,?_,?_⟩
  · calc
      _ = (∑ i ∈ Finset.range N, outerPartitionJet χ 0 (X-(m0 : ℝ)-(i : ℝ)))*φ 4 S -
          6*(∑ i ∈ Finset.range N, outerPartitionJet χ 1 (X-(m0 : ℝ)-(i : ℝ)))*φ 3 S +
          11*(∑ i ∈ Finset.range N, outerPartitionJet χ 2 (X-(m0 : ℝ)-(i : ℝ)))*φ 2 S -
          6*(∑ i ∈ Finset.range N, outerPartitionJet χ 3 (X-(m0 : ℝ)-(i : ℝ)))*φ 1 S := by
        simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [h 0,h 1,h 2,h 3]; norm_num
  · intro m hm
    have hz (k : ℕ) := outer_partition_support χ hleft hright k _ (houtside m hm)
    simp [outerKernel, hz]

end TrilinearHilbert.Native

end

/-!
# Local norms and the maximal function

The native maximal supremum dominates each local norm.

## Main declarations

* Results: `local_norm_le_Mq`, `cell_disjoint`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

theorem local_norm_le_Mq (L : GridLattice) (I : GridCell) {q x : ℝ}
    (hq : 0 < q) (hx : x ∈ cellInterval L I) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    cellNorm L I (ENNReal.ofReal q) f ≤ cellMaximal q f x := by
  have hr := L.scale_pos I.1
  have hm := cell_memLp L I hf
  unfold cellNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq.le, lintegral_smul_measure, smul_eq_mul]
  have hgn (y : ℝ) : ‖f y‖ₑ ^ q = ENNReal.ofReal (Real.rpow ‖f y‖ q) := by
    change ‖f y‖ₑ ^ q = ENNReal.ofReal (‖f y‖ ^ q)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  simp_rw [hgn]
  unfold cellMaximal
  apply le_sSup
  refine ⟨cellLeft L I, cellLeft L I + L.scale I.1, by linarith,
    hx.1, hx.2.le, ?_⟩
  rw [add_sub_cancel_left, cellInterval, Measure.restrict_congr_set Ico_ae_eq_Icc,
    one_div]
  rfl

-- Actual half-open interval measure and disjointness of same-depth cells.
theorem cell_disjoint (L : GridLattice) (I J : GridCell)
    (hd : I.1 = J.1) (hne : I ≠ J) :
    Disjoint (cellInterval L I) (cellInterval L J) := by
  have hidx : I.2 ≠ J.2 := fun h => hne (Prod.ext hd h)
  rw [Set.disjoint_left]
  intro x hx hy
  change cellLeft L I ≤ x ∧ x < cellLeft L I + L.scale I.1 at hx
  change cellLeft L J ≤ x ∧ x < cellLeft L J + L.scale J.1 at hy
  unfold cellLeft at hx hy
  rw [← hd] at hy
  rcases lt_or_gt_of_ne hidx with h | h
  · have hh : (I.2 : ℝ) + 1 ≤ (J.2 : ℝ) := by exact_mod_cast (show I.2 + 1 ≤ J.2 by omega)
    have hmul := mul_le_mul_of_nonneg_right hh (L.scale_pos I.1).le
    nlinarith [hx.2, hy.1]
  · have hh : (J.2 : ℝ) + 1 ≤ (I.2 : ℝ) := by exact_mod_cast (show J.2 + 1 ≤ I.2 by omega)
    have hmul := mul_le_mul_of_nonneg_right hh (L.scale_pos I.1).le
    nlinarith [hy.2, hx.1]

end TrilinearHilbert.Native

end

/-!
# Outer lattices

Three shifted lattices from the one-third construction in Lemma 2.4,
p. 5. Their signs alternate with depth, ensuring nesting.

## Main declarations

* Definitions: `outerDyadicScale`, `outerParitySign`, `outerShiftedLattice`.
* Results: `outer_dyadic_scale_pos`, `outer_dyadic_scale_half`, `outer_parity_sign_next`, `outer_three_offsets`.
-/

noncomputable section
namespace TrilinearHilbert.Native

/-- The lengths r = r0 · 2^(−n), at all integer depths. -/
def outerDyadicScale (r0 : ℝ) (n : ℤ) : ℝ := r0 * (2 : ℝ)^(-n : ℤ)

theorem outer_dyadic_scale_pos (r0 : ℝ) (hr : 0 < r0) (n : ℤ) :
    0 < outerDyadicScale r0 n := by
  unfold outerDyadicScale
  positivity

theorem outer_dyadic_scale_half (r0 : ℝ) (n : ℤ) :
    outerDyadicScale r0 (n+1) = outerDyadicScale r0 n / 2 := by
  unfold outerDyadicScale
  rw [show -(n+1) = -n + (-1 : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv, mul_assoc]

/-- Integer signs for the two noncentral lattices. -/
def outerParitySign (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem outer_parity_sign_next (n : ℤ) : outerParitySign (n+1) = -outerParitySign n := by
  unfold outerParitySign
  by_cases h : n % 2 = 0
  · have hn : (n+1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (n+1) % 2 = 0 := by omega
    simp [h, hn]

/-- K=0 gives the central grid, k=±1 gives the two shifted grids. The construction is valid for any integer k;
only these three are needed. -/
def outerShiftedLattice (r0 : ℝ) (hr : 0 < r0) (k : ℤ) : GridLattice where
  scale := outerDyadicScale r0
  offset := fun n => (k : ℝ) * (outerParitySign n : ℝ) * outerDyadicScale r0 n / 3
  scale_pos := outer_dyadic_scale_pos r0 hr
  half_scale := outer_dyadic_scale_half r0
  nested_boundary := by
    intro n
    refine ⟨k * outerParitySign n, ?_⟩
    rw [outer_parity_sign_next, outer_dyadic_scale_half]
    push_cast
    ring

/-- At any fixed depth the offsets are exactly 0 and ±r/3, possibly
interchanging the two shifted grids at the next depth. -/
theorem outer_three_offsets (r0 : ℝ) (hr : 0 < r0) (n : ℤ) :
    (outerShiftedLattice r0 hr 0).offset n = 0 ∧
    (((outerShiftedLattice r0 hr 1).offset n = outerDyadicScale r0 n/3 ∧
      (outerShiftedLattice r0 hr (-1)).offset n = -outerDyadicScale r0 n/3) ∨
     ((outerShiftedLattice r0 hr 1).offset n = -outerDyadicScale r0 n/3 ∧
      (outerShiftedLattice r0 hr (-1)).offset n = outerDyadicScale r0 n/3)) := by
  by_cases h : n % 2 = 0
  · simp [outerShiftedLattice, outerParitySign, h]
  · have h1 : n % 2 = 1 := by omega
    refine ⟨by simp [outerShiftedLattice], Or.inr ?_⟩
    simp [outerShiftedLattice, outerParitySign, h1]

end TrilinearHilbert.Native

end

/-!
# Outer kernel cells

Lemma 2.4, p. 5: rescaled translates and the one-third grid
assignment. The margin is fixed at 1/6. The multiplicity estimate is
independent of the scale, grid, cell and spatial position.

## Main declarations

* Definitions: `outerRescaledKernel`.
* Results: `outer_middle_third_cell`, `outer_kernel_support_box`, `outer_rescaled_identity`, `outer_progression_near_center`, `outer_assign_kernel_cell`, `outer_translate_multiplicity`.
-/

noncomputable section
namespace TrilinearHilbert.Native

/-- Every center is in the middle third of a cell in one of the three
shifted grids. Work with the integer part of x/r, then use the
three possible offsets. -/
theorem outer_middle_third_cell (r0 : ℝ) (hr : 0 < r0) (n : ℤ) (x : ℝ) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ m : ℤ,
      cellLeft (outerShiftedLattice r0 hr k) (n,m) + outerDyadicScale r0 n / 3 ≤ x ∧
      x ≤ cellLeft (outerShiftedLattice r0 hr k) (n,m) + 2 * outerDyadicScale r0 n / 3 := by
  let r := outerDyadicScale r0 n
  have hp : 0 < r := outer_dyadic_scale_pos r0 hr n
  let m : ℤ := ⌊x/r⌋
  have hlow : (m : ℝ)*r ≤ x := (le_div_iff₀ hp).mp (Int.floor_le (x/r))
  have hhigh : x < ((m : ℝ)+1)*r := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/r))
  obtain ⟨h0, hshift⟩ := outer_three_offsets r0 hr n
  have hminus : ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      (outerShiftedLattice r0 hr k).offset n = -r/3 := by
    rcases hshift with h | h
    · exact ⟨-1, Or.inl rfl, h.2⟩
    · exact ⟨1, Or.inr (Or.inr rfl), h.1⟩
  have hplus : ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      (outerShiftedLattice r0 hr k).offset n = r/3 := by
    rcases hshift with h | h
    · exact ⟨1, Or.inr (Or.inr rfl), h.1⟩
    · exact ⟨-1, Or.inl rfl, h.2⟩
  by_cases h1 : x ≤ (m : ℝ)*r + r/3
  · obtain ⟨k,hk,ho⟩ := hminus
    refine ⟨k,hk,m,?_⟩
    change (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + r/3 ≤ x ∧
      x ≤ (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + 2*r/3
    rw [ho]
    constructor <;> linarith
  · by_cases h2 : x ≤ (m : ℝ)*r + 2*r/3
    · refine ⟨0,Or.inr (Or.inl rfl),m,?_⟩
      change (outerShiftedLattice r0 hr 0).offset n + (m : ℝ)*r + r/3 ≤ x ∧
        x ≤ (outerShiftedLattice r0 hr 0).offset n + (m : ℝ)*r + 2*r/3
      rw [h0]
      constructor <;> linarith
    · obtain ⟨k,hk,ho⟩ := hplus
      refine ⟨k,hk,m,?_⟩
      change (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + r/3 ≤ x ∧
        x ≤ (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + 2*r/3
      rw [ho]
      constructor <;> linarith

/-- The support of W lies in the common support box of its derivative jets. -/
theorem outer_kernel_support_box (ω φ : ℕ → ℝ → ℝ) (U V X S : ℝ)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0)
    (hn : outerKernel ω φ X S ≠ 0) : |X| ≤ U ∧ |S| ≤ V := by
  constructor
  · by_contra! h
    apply hn
    have hz : ∀ k, ω k X = 0 := fun k => hω k X h
    simp [outerKernel, hz]
  · by_contra! h
    apply hn
    have hz : ∀ k, φ k S = 0 := fun k => hφ k S h
    simp [outerKernel, hz]

/-- The original W translate in physical coordinates. Its normalization
is exactly the one for r^(-1)w_I = a^(-1)W when r = D*a. -/
def outerRescaledKernel (ω φ : ℕ → ℝ → ℝ) (D a : ℝ) (m : ℤ) (x t : ℝ) : ℂ :=
  (D * outerKernel ω φ (x/a-(m : ℝ)) (t/a) : ℝ)

theorem outer_rescaled_identity (ω φ : ℕ → ℝ → ℝ) (D a r : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hr : r = D*a) (m : ℤ) (x t : ℝ) :
    (r : ℂ)⁻¹ * outerRescaledKernel ω φ D a m x t =
      (a : ℂ)⁻¹ * (outerKernel ω φ (x/a-(m : ℝ)) (t/a) : ℂ) := by
  subst r
  unfold outerRescaledKernel
  push_cast
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp [hDc, hac] <;> ring

/-- All four original progression coordinates are within a(U+3V) of am. -/
theorem outer_progression_near_center (ω φ : ℕ → ℝ → ℝ) (U V D a : ℝ)
    (ha : 0 < a) (m : ℤ) (x t : ℝ)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0)
    (hn : outerRescaledKernel ω φ D a m x t ≠ 0) (j : Fin 4) :
    |progressionCoordinate x t j - a*(m : ℝ)| ≤ a*(U+3*V) := by
  have hw : outerKernel ω φ (x/a-(m : ℝ)) (t/a) ≠ 0 := by
    intro hz
    apply hn
    simp [outerRescaledKernel,hz]
  obtain ⟨hX,hS⟩ := outer_kernel_support_box ω φ U V _ _ hω hφ hw
  have hx : |x-a*(m : ℝ)| ≤ a*U := by
    have he : x-a*(m : ℝ) = a*(x/a-(m : ℝ)) := by field_simp [ha.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hX ha.le
  have ht : |t| ≤ a*V := by
    have he : t = a*(t/a) := by field_simp [ha.ne']
    calc
      |t| = |a*(t/a)| := congrArg abs he
      _ = a*|t/a| := by rw [abs_mul,abs_of_pos ha]
      _ ≤ a*V := mul_le_mul_of_nonneg_left hS ha.le
  have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  have hj0 : 0 ≤ (j.val : ℝ) := by positivity
  change |x+(j.val : ℝ)*t-a*(m : ℝ)| ≤ _
  rw [show x+(j.val : ℝ)*t-a*(m : ℝ) = (x-a*(m : ℝ))+(j.val : ℝ)*t by ring]
  calc
    _ ≤ |x-a*(m : ℝ)|+|(j.val : ℝ)*t| := abs_add_le _ _
    _ = |x-a*(m : ℝ)|+(j.val : ℝ)*|t| := by rw [abs_mul,abs_of_nonneg hj0]
    _ ≤ a*U+3*(a*V) := add_le_add hx (calc
      _ ≤ 3*|t| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ ≤ 3*(a*V) := mul_le_mul_of_nonneg_left ht (by norm_num))
    _ = _ := by ring

/-- Assign a translate to a cell, simultaneously for every x,t
and all four roles, with the paper's positive interior margin c0=1/6. -/
theorem outer_assign_kernel_cell (ω φ : ℕ → ℝ → ℝ) (U V D a r0 : ℝ)
    (ha : 0 < a) (hr : 0 < r0) (n m : ℤ)
    (hscale : outerDyadicScale r0 n = D*a) (hD : 6*(U+3*V) ≤ D)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ i : ℤ,
      let L := outerShiftedLattice r0 hr k
      let I : GridCell := (n,i)
      cellLeft L I + L.scale n/3 ≤ a*(m : ℝ) ∧
      a*(m : ℝ) ≤ cellLeft L I + 2*L.scale n/3 ∧
      ∀ x t, outerRescaledKernel ω φ D a m x t ≠ 0 → ∀ j : Fin 4,
        cellLeft L I + (1/6 : ℝ)*L.scale n ≤ progressionCoordinate x t j ∧
        progressionCoordinate x t j ≤ cellLeft L I + L.scale n - (1/6 : ℝ)*L.scale n := by
  obtain ⟨k,hk,i,hlo,hhi⟩ := outer_middle_third_cell r0 hr n (a*(m : ℝ))
  refine ⟨k,hk,i,hlo,hhi,?_⟩
  intro x t hn j
  have hnear := outer_progression_near_center ω φ U V D a ha m x t hω hφ hn j
  have hrad : a*(U+3*V) ≤ outerDyadicScale r0 n/6 := by
    rw [hscale]
    have hh := mul_le_mul_of_nonneg_left hD ha.le
    linarith
  have hb := abs_le.mp (hnear.trans hrad)
  change cellLeft (outerShiftedLattice r0 hr k) (n,i) + (1/6 : ℝ)*outerDyadicScale r0 n ≤ _ ∧
    _ ≤ cellLeft (outerShiftedLattice r0 hr k) (n,i) + outerDyadicScale r0 n -
      (1/6 : ℝ)*outerDyadicScale r0 n
  constructor <;> linarith [hb.1,hb.2]

/-- The multiplicity estimate: finitely many translates with centers
in a cell of length D*a have cardinal at most D+1. This is stronger than
the O_D(1) needed in the paper. It applies to the assignment above. -/
theorem outer_translate_multiplicity (a D l : ℝ) (ha : 0 < a) (hD : 0 ≤ D)
    (F : Finset ℤ) (hF : ∀ m ∈ F, l ≤ a*(m : ℝ) ∧ a*(m : ℝ) ≤ l+D*a) :
    (F.card : ℝ) ≤ D+1 := by
  have hsub : F ⊆ Finset.Icc (Int.ceil (l/a)) (Int.floor (l/a+D)) := by
    intro m hm
    obtain ⟨hl,hu⟩ := hF m hm
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      apply (div_le_iff₀ ha).mpr
      simpa [mul_comm] using hl
    · apply Int.le_floor.mpr
      have hh : (m : ℝ) ≤ (l+D*a)/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hu)
      have he : (l+D*a)/a = l/a+D := by field_simp [ha.ne']
      simpa only [he] using hh
  calc
    _ ≤ ((Finset.Icc (Int.ceil (l/a)) (Int.floor (l/a+D))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ l/a+D-l/a+1 := real_interval_integer_count _ _ (by linarith)
    _ = _ := by ring

end TrilinearHilbert.Native

end

/-!
# Outer rescaled cancellation

Lemma 2.4, p. 5: cancellation for the scaled kernels assigned
in OuterKernelCells. We differentiate the scaled directional primitive,
then integrate over an interval containing the support. This avoids an
unproved change-of-variable assertion for totalized integrals.

## Main declarations

* Results: `outer_rescaled_primitive_derivative`, `outer_rescaled_marginal`, `outer_rescaled_zero_marginals`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory Set intervalIntegral

/-- Derivative of the scaled primitive, with all scale factors accounted
for: (D*a) times a primitive of W(t/a) differentiates to D*W(t/a). -/
theorem outer_rescaled_primitive_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (ha : 0 < a) (m : ℤ) (u s : ℝ) (j : Fin 4) :
    HasDerivAt (fun t => D*a*outerKernelPrimitive ω φ j
      (u/a-(m : ℝ)-(j.val : ℝ)*(t/a)) (t/a))
      (D*outerKernel ω φ ((u-(j.val : ℝ)*s)/a-(m : ℝ)) (s/a)) s := by
  have hline : HasDerivAt (fun t : ℝ => t/a) a⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const a⁻¹
  have h := ((outer_directional_derivative ω φ hω hφ (u/a-(m : ℝ)) (s/a) j).comp s hline).const_mul (D*a)
  have he : u/a-(m : ℝ)-(j.val : ℝ)*(s/a) = (u-(j.val : ℝ)*s)/a-(m : ℝ) := by
    ring
  convert h using 1 <;> simp only [Function.comp_def, he] <;> field_simp [ha.ne'] <;> ring

/-- Cancellation and integrability of every scaled marginal. -/
theorem outer_rescaled_marginal (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hs : ∀ k t, R ≤ |t| → φ k t = 0) (m : ℤ) (u : ℝ) (j : Fin 4) :
    Integrable (fun t => D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)) ∧
    (∫ t, D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)) = 0 := by
  let B := a*R
  let F : ℝ → ℝ := fun t => D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)
  have hB : 0 < B := mul_pos ha hR
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hc : Continuous F := by
    unfold F outerKernel
    fun_prop
  have htail (t : ℝ) (ht : B ≤ |t|) (k : ℕ) : φ k (t/a) = 0 := by
    apply hs
    rw [abs_div,abs_of_pos ha]
    apply (le_div_iff₀ ha).mpr
    simpa [B,mul_comm] using ht
  have hzero : ∀ t ∉ Ioc (-B) B, F t = 0 := by
    intro t ht
    have hh : B ≤ |t| := by
      by_contra! h
      exact ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    have hz (k : ℕ) := htail t hh k
    simp [F,outerKernel,hz]
  have hI : IntegrableOn F (Ioc (-B) B) := (hc.intervalIntegrable (-B) B).1
  have hind : (Ioc (-B) B).indicator F = F := by
    funext t
    by_cases ht : t ∈ Ioc (-B) B
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht,hzero t ht]
  constructor
  · change Integrable F
    rw [← hind]
    exact hI.integrable_indicator measurableSet_Ioc
  · change (∫ t, F t) = 0
    rw [← hind,MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (show -B ≤ B by linarith)]
    rw [integral_eq_sub_of_hasDerivAt
      (fun t _ => outer_rescaled_primitive_derivative ω φ hω hφ D a ha m u t j)
      (hc.intervalIntegrable (-B) B)]
    have hz1 (k : ℕ) := htail B (by simp [abs_of_pos hB]) k
    have hz2 (k : ℕ) := htail (-B) (by simp [abs_of_pos hB]) k
    fin_cases j <;> simp [outerKernelPrimitive,hz1,hz2]

/-- Admissibility condition (2) for the translated and scaled W. -/
theorem outer_rescaled_zero_marginals (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hs : ∀ k t, R ≤ |t| → φ k t = 0) (m : ℤ) :
    HasZeroProgressionMarginals (outerRescaledKernel ω φ D a m) := by
  intro u j
  obtain ⟨hi,hz⟩ := outer_rescaled_marginal ω φ hω hφ D a R ha hR hs m u j
  refine ⟨?_,?_⟩
  · exact hi.ofReal
  · simp only [outerRescaledKernel]
    rw [integral_complex_ofReal,hz]
    simp

end TrilinearHilbert.Native

end

/-!
# Reduction of Theorem 1.1 to compactly supported inputs

The main theorem follows from the four-linear inequality for compactly supported test functions.

## Main declarations

* Definitions: `CompactTestingBound`.
* Results: `schwartz_estimate_of_compact_tests`, `full_main_of_compact_tests`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory Set

def CompactTestingBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c : SchwartzInput, ∀ f : ℝ → ℂ,
    Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∃ n : ℕ, ∀ x ∉ Icc (-(n : ℝ)) (n : ℝ), f x = 0) →
    ‖∫ x, f x * pvT a b c x‖ ≤
      C * ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖

/-- The L1-valued Schwartz operator is recovered from compact
four-linear tests; the latter must be derived from the paper's Section 2
outer reduction and Section 10 absorption. -/
theorem schwartz_estimate_of_compact_tests (h : CompactTestingBound)
    (hm : ∀ a b c : SchwartzInput, Measurable (pvT a b c)) : SchwartzEstimate := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  intro a b c
  have hi : Integrable (pvT a b c) := memLp_one_iff_integrable.mp (T_memLp a b c)
  have hnorm := compact_testing_L1 (pvT a b c) hi (hm a b c) _ (hb a b c)
  change ‖operatorL1 a b c‖ ≤ _
  have he : ‖operatorL1 a b c‖ = ∫ x, ‖pvT a b c x‖ :=
    (L1.norm_eq_integral_norm (operatorL1 a b c)).trans
      (integral_congr_ae ((actual_L1_ae a b c).mono fun _ hx => congrArg norm hx))
  rw [he]
  exact hnorm

/-- No theorem with these premises is called final. -/
theorem full_main_of_compact_tests (h : CompactTestingBound)
    (hm : ∀ a b c : SchwartzInput, Measurable (pvT a b c)) : TrilinearHilbertBound :=
  full_main_of_schwartz_estimate (schwartz_estimate_of_compact_tests h hm)

end TrilinearHilbert.Native

end

/-!
# Outer scale limit

Lemma 2.4, pp. 5–6: the continuous scale window after spatial
summation. Write ψ = φ''' (even). The paper's kernel is
(ψ(t/A) - ψ(t/B))/t; reflecting the plus progression into the original
minus progression gives the multiplier ψ(t/B) - ψ(t/A) on its paired PV.

## Main declarations

* Definitions: `outerScaleRadius`, `outerScaleMultiplier`, `outerPairedWindow`.
* Results: `outer_pv_measurable`, `outer_raw_window_pair`, `outer_test_pair_integrable`, `outer_paired_window_tendsto`, `outer_compact_tests_of_windows`, `outer_full_main_of_compact_tests`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory Filter Set Topology intervalIntegral

/-- Positive scale windows [1/(n+1), n+1]. -/
def outerScaleRadius (n : ℕ) : ℝ := (n : ℝ) + 1

def outerScaleMultiplier (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ψ (t / outerScaleRadius n) - ψ (t * outerScaleRadius n)

theorem outer_scale_radius_pos (n : ℕ) : 0 < outerScaleRadius n := by
  unfold outerScaleRadius
  positivity

theorem outer_scale_radius_tendsto : Tendsto outerScaleRadius atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold outerScaleRadius
  linarith

theorem outer_scale_multiplier_even (ψ : ℝ → ℝ)
    (he : ∀ t, ψ (-t) = ψ t) (n : ℕ) (t : ℝ) :
    outerScaleMultiplier ψ n (-t) = outerScaleMultiplier ψ n t := by
  simp only [outerScaleMultiplier, neg_div, neg_mul, he]

theorem outer_scale_multiplier_bound (ψ : ℝ → ℝ) (M : ℝ)
    (hM : ∀ t, |ψ t| ≤ M) (n : ℕ) (t : ℝ) :
    |outerScaleMultiplier ψ n t| ≤ 2*M := by
  unfold outerScaleMultiplier
  have ht : |ψ (t / outerScaleRadius n) - ψ (t * outerScaleRadius n)| ≤
      |ψ (t / outerScaleRadius n)| + |ψ (t * outerScaleRadius n)| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (ψ (t / outerScaleRadius n)) (-ψ (t * outerScaleRadius n))
  linarith [hM (t / outerScaleRadius n), hM (t * outerScaleRadius n)]

/-- This is the compact-support endpoint limit of the primitive. -/
theorem outer_scale_multiplier_tendsto (ψ : ℝ → ℝ) (R : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n => outerScaleMultiplier ψ n t) atTop (𝓝 (ψ 0)) := by
  have hsmall : Tendsto (fun n => t / outerScaleRadius n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => (outerScaleRadius n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp outer_scale_radius_tendsto
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul hi
  have hfirst : Tendsto (fun n => ψ (t / outerScaleRadius n)) atTop (𝓝 (ψ 0)) :=
    hc.continuousAt.tendsto.comp hsmall
  have hev : ∀ᶠ n : ℕ in atTop, ψ (t * outerScaleRadius n) = 0 := by
    have hp : 0 < |t| := abs_pos.mpr ht
    filter_upwards [(tendsto_atTop.1 outer_scale_radius_tendsto) (R / |t| + 1)] with n hn
    apply hs
    rw [abs_mul, abs_of_pos (outer_scale_radius_pos n)]
    have hh : R / |t| < outerScaleRadius n := by linarith
    have hm := (div_lt_iff₀ hp).mp hh
    simpa [mul_comm] using hm
  have hsecond : Tendsto (fun n => ψ (t * outerScaleRadius n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono (fun n hn => hn.symm))
  simpa [outerScaleMultiplier] using hfirst.sub hsecond

/-- Exact finite scale-window identity, with the sign in the paper. -/
theorem outer_scale_window (ψ ψ' : ℝ → ℝ) (n : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hi : IntervalIntegrable (fun a => ψ' (t/a)/a^2) volume
      (outerScaleRadius n)⁻¹ (outerScaleRadius n)) :
    (∫ a in (outerScaleRadius n)⁻¹..outerScaleRadius n, ψ' (t/a)/a^2) =
      -(outerScaleMultiplier ψ n t)/t := by
  have hp := outer_scale_radius_pos n
  have h1 : 1 ≤ outerScaleRadius n := by
    unfold outerScaleRadius
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hab : (outerScaleRadius n)⁻¹ ≤ outerScaleRadius n := by
    apply (inv_le_iff_one_le_mul₀ hp).2
    nlinarith [sq_nonneg (outerScaleRadius n - 1)]
  rw [scale_window_identity ψ ψ' t _ _ ht (inv_pos.mpr hp) hab hψ hi]
  simp [outerScaleMultiplier, div_eq_mul_inv] <;> ring

/-- Measurability of the paired output, rather than an external
hypothesis of the final compact-testing reduction. -/
theorem outer_pv_measurable (a b c : SchwartzFn) : Measurable (pvT a b c) := by
  have hp : Measurable (fun z : ℝ × ℝ => pvPair a b c z.1 z.2) := by
    unfold pvPair pairedHilbertKernel symmetricTripleNumerator
    fun_prop
  unfold pvT
  exact measurable_const.mul hp.stronglyMeasurable.integral_prod_right'.measurable

/-- Reflection of the plus progression in the manuscript gives exactly
one copy of the paired minus kernel. The raw window is required to be
integrable; this is later discharged using smooth cutoff derivatives. -/
theorem outer_raw_window_pair (ψ : ℝ → ℝ) (he : ∀ t, ψ (-t) = ψ t)
    (n : ℕ) (a b c : SchwartzFn) (x : ℝ)
    (hi : Integrable (fun t => -(outerScaleMultiplier ψ n t : ℂ) *
      kernelPlus (fun i => (![a,b,c] : Fin 3 → SchwartzFn) i) x t)) :
    (∫ t, -(outerScaleMultiplier ψ n t : ℂ) *
      kernelPlus (fun i => (![a,b,c] : Fin 3 → SchwartzFn) i) x t) =
      (2 : ℂ)⁻¹ * ∫ t, (outerScaleMultiplier ψ n t : ℂ) * pvPair a b c x t := by
  let f : Fin 3 → ℝ → ℂ := fun i => (![a,b,c] : Fin 3 → SchwartzFn) i
  let K : ℝ → ℂ := fun t => -(outerScaleMultiplier ψ n t : ℂ) * kernelPlus f x t
  have hk : Integrable K := hi
  have hsum : (fun t => K t + K (-t)) =
      fun t => (outerScaleMultiplier ψ n t : ℂ) * pvPair a b c x t := by
    funext t
    change -(outerScaleMultiplier ψ n t : ℂ) * kernelPlus f x t +
      -(outerScaleMultiplier ψ n (-t) : ℂ) * kernelPlus f x (-t) = _
    have h₁ : kernelPlus f x t = -kernelMinus f x (-t) := by
      rw [kernel_reversal, neg_neg]
    have h₂ : kernelPlus f x (-t) = -kernelMinus f x t := by
      have h := kernel_reversal f x (-t)
      rw [neg_neg] at h
      rw [h, neg_neg]
    rw [outer_scale_multiplier_even ψ he n t, h₁, h₂]
    change _ = (outerScaleMultiplier ψ n t : ℂ) * pairedHilbertKernel f x t
    rw [show pairedHilbertKernel f x t = kernelMinus f x t + kernelMinus f x (-t) from
      (symmetric_kernel_pair f x t).symm]
    ring
  change (∫ t, K t) = _
  rw [← hsum, integral_add hk hk.comp_neg, integral_neg_eq_self K volume]
  ring

/-- The symmetrized four-linear scale-window integral on R². -/
def outerPairedWindow (ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → ℂ)
    (a b c : SchwartzFn) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ z : ℝ × ℝ,
    (outerScaleMultiplier ψ n z.2 : ℂ) * (f z.1 * pvPair a b c z.1 z.2)
    ∂((volume : Measure ℝ).prod volume)

theorem outer_test_pair_integrable (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    Integrable (fun z : ℝ × ℝ => f z.1 * pvPair a b c z.1 z.2)
      ((volume : Measure ℝ).prod volume) := by
  have hi : Integrable (fun z : ℝ × ℝ => pvPair a b c z.1 z.2)
      ((volume : Measure ℝ).prod volume) := joint_integrable (![a,b,c])
  have hm : Measurable (fun z : ℝ × ℝ => pvPair a b c z.1 z.2) := by
    unfold pvPair pairedHilbertKernel symmetricTripleNumerator
    fun_prop
  apply hi.norm.mono' ((hf.comp measurable_fst).mul hm).aestronglyMeasurable
  filter_upwards [] with z
  change ‖f z.1 * pvPair a b c z.1 z.2‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖pvPair a b c z.1 z.2‖ := mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    _ = _ := one_mul _

/-- Dominated convergence in the original continuous spatial and scale
variables after pairing. No bound in L³ is used to justify this limit. -/
theorem outer_paired_window_tendsto (ψ : ℝ → ℝ) (R M : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (hM : ∀ t, |ψ t| ≤ M) (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    Tendsto (fun n => outerPairedWindow ψ n f a b c) atTop
      (𝓝 ((ψ 0 : ℂ) * ∫ x, f x * pvT a b c x)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let G : ℝ × ℝ → ℂ := fun z => f z.1 * pvPair a b c z.1 z.2
  have hG : Integrable G μ := outer_test_pair_integrable f hf hb a b c
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlim : Tendsto (fun n => ∫ z, (outerScaleMultiplier ψ n z.2 : ℂ) * G z ∂μ)
      atTop (𝓝 (∫ z, (ψ 0 : ℂ) * G z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (2*M)*‖G z‖)
    · intro n
      have hm : Measurable (fun z : ℝ × ℝ => (outerScaleMultiplier ψ n z.2 : ℂ)) := by
        unfold outerScaleMultiplier
        fun_prop
      exact hm.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · exact hG.norm.const_mul _
    · intro n
      filter_upwards [] with z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (outer_scale_multiplier_bound ψ M hM n z.2) (norm_nonneg _)
    · filter_upwards [] with z
      by_cases ht : z.2 = 0
      · have hz : G z = 0 := by simp [G, pvPair, ht, pairedHilbertKernel_zero]
        simp [hz]
      · have h := outer_scale_multiplier_tendsto ψ R hc hs z.2 ht
        have hc' : Tendsto (fun n => (outerScaleMultiplier ψ n z.2 : ℂ)) atTop
            (𝓝 (ψ 0 : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp h
        exact hc'.mul tendsto_const_nhds
  have he : (2 : ℂ)⁻¹ * (∫ z, (ψ 0 : ℂ) * G z ∂μ) =
      (ψ 0 : ℂ) * ∫ x, f x * pvT a b c x := by
    rw [MeasureTheory.integral_const_mul, integral_prod _ hG]
    simp only [G, pvT, MeasureTheory.integral_const_mul]
    rw [show (fun x => f x * ((2 : ℂ)⁻¹ * ∫ t, pvPair a b c x t)) =
      fun x => (2 : ℂ)⁻¹ * (f x * ∫ t, pvPair a b c x t) from by
        funext x; ring, MeasureTheory.integral_const_mul]
    ring
  rw [← he]
  exact (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul hlim

/-- If the windows have the uniform bound furnished by the
local estimate and maximal theorem, their limit gives compact testing. -/
theorem outer_compact_tests_of_windows (ψ : ℝ → ℝ) (R M C : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (hM : ∀ t, |ψ t| ≤ M) (hψ0 : ψ 0 ≠ 0) (hC : 0 ≤ C)
    (hw : ∀ (a b c : SchwartzInput) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow ψ n f a b c‖ ≤ C *
        ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    CompactTestingBound := by
  refine ⟨C / |ψ 0|, div_nonneg hC (abs_nonneg _), ?_⟩
  intro a b c f hf hb hk
  have ht := (outer_paired_window_tendsto ψ R M hc hs hM f hf hb a b c).norm
  have h := le_of_tendsto ht (Filter.Eventually.of_forall (hw a b c f hf hb hk))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hp := abs_pos.mpr hψ0
  calc
    ‖∫ x, f x * pvT a b c x‖ ≤
        (C * ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ *
          ‖schwartzEmbedding c‖) / |ψ 0| := by
      apply (le_div_iff₀ hp).2
      simpa [mul_comm] using h
    _ = _ := by ring

/-- The final extension now follows from the same window bound, without
an additional measurability premise. -/
theorem outer_full_main_of_compact_tests (h : CompactTestingBound) : TrilinearHilbertBound :=
  full_main_of_compact_tests h outer_pv_measurable

end TrilinearHilbert.Native

end

/-!
# Outer smooth cutoffs

Lemma 2.4, p. 5: concrete smooth cutoff functions and their
derivative jets.

## Main declarations

* Definitions: `cutoffStep`, `cutoffPhi`, `stepJet`, `phiJet`, `BumpTerms`, `bumpEval` and others.
* Results: `phi_next_mass`, `phi_terms_mass`, `phi_eval_bound`, `transition_budget`, `phi_horizon`, `omega_budget`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open Filter Set Topology MeasureTheory
open scoped BigOperators

/-- Transition region strictly inside (0,1), so endpoints lie in open
constant neighborhoods, including for every derivative. -/
def cutoffStep (x : ℝ) : ℝ := Real.smoothTransition (3*x-1)

/-- Odd cutoff equal to x³ near zero, vanishing outside [-2,2]. -/
def cutoffPhi (x : ℝ) : ℝ := x^3 * Real.smoothTransition (4-x^2)

abbrev stepJet (n : ℕ) := iteratedDeriv n cutoffStep
abbrev phiJet (n : ℕ) := iteratedDeriv n cutoffPhi

theorem step_smooth : ∀ n : ℕ, ContDiff ℝ n cutoffStep := by
  intro n
  unfold cutoffStep
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem phi_smooth : ∀ n : ℕ, ContDiff ℝ n cutoffPhi := by
  intro n
  unfold cutoffPhi
  exact (by fun_prop : ContDiff ℝ n (fun x : ℝ => x^3)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem smooth_jet_derivative (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (ContDiff.differentiable_iteratedDeriv n (hf (n+1))
    (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt

theorem step_left (n : ℕ) (x : ℝ) (hx : x ≤ 0) : stepJet n x = 0 := by
  have he : cutoffStep =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds (show x < (1:ℝ)/3 by linarith)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by change y < (1:ℝ)/3 at hy; linarith)
  rw [show stepJet n x = iteratedDeriv n (fun _ : ℝ => 0) x from he.iteratedDeriv_eq n]
  simp

theorem step_right (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    stepJet n x = if n=0 then 1 else 0 := by
  have he : cutoffStep =ᶠ[nhds x] (fun _ : ℝ => 1) := by
    filter_upwards [Ioi_mem_nhds (show (2:ℝ)/3 < x by linarith)] with y hy
    exact Real.smoothTransition.one_of_one_le (by change (2:ℝ)/3 < y at hy; linarith)
  rw [show stepJet n x = iteratedDeriv n (fun _ : ℝ => 1) x from he.iteratedDeriv_eq n]
  exact iteratedDeriv_const

theorem phi_odd (x : ℝ) : cutoffPhi (-x) = -cutoffPhi x := by
  unfold cutoffPhi
  rw [show (-x)^2 = x^2 by ring]
  ring

theorem phi_third_at_zero : phiJet 3 0 = 6 := by
  have he : cutoffPhi =ᶠ[nhds (0:ℝ)] (fun x : ℝ => x^3) := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num)
      (show (0:ℝ)<1 by norm_num)] with y hy
    have h : 1 ≤ 4-y^2 := by
      have h1 : -1 < y := hy.1
      have h2 : y < 1 := hy.2
      nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ y+1 by linarith)]
    simp [cutoffPhi, Real.smoothTransition.one_of_one_le h]
  rw [show phiJet 3 0 = iteratedDeriv 3 (fun x : ℝ => x^3) 0 from he.iteratedDeriv_eq 3]
  norm_num [iteratedDeriv_fun_pow_zero]

theorem phi_jet_support (n : ℕ) (x : ℝ) (hx : 3 ≤ |x|) : phiJet n x = 0 := by
  have hnear : {y : ℝ | 2 < |y|} ∈ nhds x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (by change 2 < |x|; linarith)
  have he : cutoffPhi =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [hnear] with y hy
    change 2 < |y| at hy
    have hh : 0 ≤ y^2-4 := by
      rw [← sq_abs y]
      nlinarith [sq_nonneg (|y|-2)]
    simp [cutoffPhi, Real.smoothTransition.zero_of_nonpos (by linarith : 4-y^2 ≤ 0)]
  rw [show phiJet n x = iteratedDeriv n (fun _ : ℝ => 0) x from he.iteratedDeriv_eq n]
  simp

/-- The derivative used in the scale primitive is even. -/
theorem phi_third_even (x : ℝ) : phiJet 3 (-x) = phiJet 3 x := by
  have he : (fun t => cutoffPhi (-t)) = fun t => -cutoffPhi t := funext phi_odd
  have h := iteratedDeriv_comp_neg 3 cutoffPhi x
  rw [he] at h
  have hn : iteratedDeriv 3 (fun t => -cutoffPhi t) x = -iteratedDeriv 3 cutoffPhi x := by
    simp
  rw [hn] at h
  norm_num [smul_eq_mul] at h
  exact h.symm

theorem scale_limit (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n => outerScaleMultiplier (phiJet 3) n t) atTop (nhds 6) := by
  have hc : Continuous (phiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
  have h := outer_scale_multiplier_tendsto (phiJet 3) 3 hc
    (fun t ht => phi_jet_support 3 t ht.le) t ht
  simpa only [phi_third_at_zero] using h

theorem spatial_sum (X S : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ,
      (∑ i ∈ Finset.range N,
        outerKernel (outerPartitionJet stepJet) phiJet
          (X-(m0 : ℝ)-(i : ℝ)) S) = phiJet 4 S ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        outerKernel (outerPartitionJet stepJet) phiJet (X-(m : ℝ)) S = 0 := by
  exact outer_kernel_spatial_sum_from_step stepJet phiJet
    step_left step_right X S

theorem cutoff_marginals :
    HasZeroProgressionMarginals
      (fun X S => (outerKernel (outerPartitionJet stepJet) phiJet X S : ℂ)) := by
  apply outer_kernel_zero_marginals _ _ _ _ 3 (by norm_num) phi_jet_support
  · exact outer_partition_derivative stepJet (smooth_jet_derivative cutoffStep step_smooth)
  · exact smooth_jet_derivative cutoffPhi phi_smooth

end TrilinearHilbert.Native

/-!
Quantitative exponential-bump calculus (positive branch). The derivative is computed from its exponential
formula.
-/
namespace TrilinearHilbert.Native
open Filter Set Topology

/-- A finite sum of monomials represents a polynomial in 1/x. -/
abbrev BumpTerms := List (ℝ × ℕ)

def bumpEval (x : ℝ) : BumpTerms → ℝ
  | [] => 0
  | (c,k)::l => c * x⁻¹ ^ k * Real.exp (-x⁻¹) + bumpEval x l

/-- D/dx [c x^(-k) exp(-1/x)] is the sum of the two listed terms. Zero coefficients are retained, making the
recursion uniform at k=0. -/
def bumpNext : BumpTerms → BumpTerms
  | [] => []
  | (c,k)::l => (c,k+2)::(-c*(k:ℝ),k+1)::bumpNext l

def bumpTerms : ℕ → BumpTerms
  | 0 => [(1,0)]
  | n+1 => bumpNext (bumpTerms n)

def bumpMass : BumpTerms → ℝ
  | [] => 0
  | (c,_)::l => |c| + bumpMass l

def expBump (x : ℝ) : ℝ := if 0 < x then Real.exp (-x⁻¹) else 0

theorem bump_mass_nonneg (l : BumpTerms) : 0 ≤ bumpMass l := by
  induction l with
  | nil => simp [bumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    exact add_nonneg (abs_nonneg c) ih

theorem bump_next_degree (l : BumpTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2 ≤ d) : ∀ a ∈ bumpNext l, a.2 ≤ d+2 := by
  induction l with
  | nil => simp [bumpNext]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk := h (c,k) (by simp)
    have hk' : k ≤ d := hk
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => h b (by simp [hb])
    intro b hb
    simp only [bumpNext, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · dsimp only; omega
    · dsimp only; omega
    · exact ih hl b hb

theorem bump_terms_degree (n : ℕ) : ∀ a ∈ bumpTerms n, a.2 ≤ 2*n := by
  induction n with
  | zero => simp [bumpTerms]
  | succ n ih =>
    intro a ha
    have h := bump_next_degree (bumpTerms n) (2*n) ih a ha
    omega

/-- One derivative multiplies coefficient mass by at most d+1. -/
theorem bump_next_mass (l : BumpTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2 ≤ d) :
    bumpMass (bumpNext l) ≤ ((d:ℝ)+1)*bumpMass l := by
  induction l with
  | nil => simp [bumpNext, bumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : (k:ℝ) ≤ d := by exact_mod_cast h (c,k) (by simp)
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => h b (by simp [hb])
    have hm := ih hl
    simp only [bumpNext, bumpMass, abs_mul, abs_neg, Nat.abs_cast]
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hk)]

/-- The recurrence gives the simple bound 2^n n!, independent of x. -/
theorem bump_terms_mass (n : ℕ) :
    bumpMass (bumpTerms n) ≤ (2:ℝ)^n * (n.factorial:ℝ) := by
  induction n with
  | zero => norm_num [bumpTerms,bumpMass]
  | succ n ih =>
    have h := bump_next_mass (bumpTerms n) (2*n) (bump_terms_degree n)
    change bumpMass (bumpNext (bumpTerms n)) ≤ _
    calc
      _ ≤ ((2:ℝ)*(n:ℝ)+1)*bumpMass (bumpTerms n) := by simpa using h
      _ ≤ ((2:ℝ)*(n:ℝ)+1)*((2:ℝ)^n*(n.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (2:ℝ)^(n+1)*((n+1).factorial:ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        nlinarith [show 0 ≤ (2:ℝ)^n*(n.factorial:ℝ) by positivity]

/-- The derivative formula holds at each positive physical coordinate. -/
theorem bump_monomial_deriv (c : ℝ) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => c*y⁻¹^k*Real.exp (-y⁻¹))
      (c*x⁻¹^(k+2)*Real.exp (-x⁻¹) + (-c*(k:ℝ))*x⁻¹^(k+1)*Real.exp (-x⁻¹)) x := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-x⁻¹^2) x := by
    exact (hasDerivAt_inv hx.ne').congr_deriv (by rw [inv_pow])
  have he := hi.neg.exp
  have hp := (hi.pow k).const_mul c
  refine (hp.mul he).congr_deriv ?_
  cases k with
  | zero => simp <;> ring
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel, Pi.neg_apply, Pi.pow_apply, pow_succ]
    ring

theorem bump_eval_deriv (l : BumpTerms) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => bumpEval y l) (bumpEval x (bumpNext l)) x := by
  induction l with
  | nil => simpa [bumpEval,bumpNext] using (hasDerivAt_const x (0:ℝ))
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    refine ((bump_monomial_deriv c k x hx).add ih).congr_deriv ?_
    simp [bumpEval,bumpNext,add_assoc]

/-- The
local equality on the open positive half-line suffices for every order. -/
theorem bump_derivative_formula (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n expBump x = bumpEval x (bumpTerms n) := by
  induction n generalizing x with
  | zero => simp [expBump,hx,bumpTerms,bumpEval]
  | succ n ih =>
    have he : iteratedDeriv n expBump =ᶠ[nhds x]
        (fun y => bumpEval y (bumpTerms n)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (bump_eval_deriv (bumpTerms n) x hx).deriv

/-- Elementary exponential domination, with no asymptotic hypothesis. For u>=0 and k>0, u^k <= k^k exp(u), by
raising u/k <= exp(u/k)
to the kth power. -/
theorem exp_monomial_le (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    u^k * Real.exp (-u) ≤ (k:ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h : u/(k:ℝ) ≤ Real.exp (u/(k:ℝ)) := by
    linarith [Real.add_one_le_exp (u/(k:ℝ))]
  have hp := pow_le_pow_left₀ (div_nonneg hu hk'.le) h k
  have hexp : Real.exp (u/(k:ℝ))^k = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> field_simp
  rw [div_pow, hexp] at hp
  have h1 := (div_le_iff₀ (pow_pos hk' k)).mp hp
  calc
    _ ≤ (Real.exp u * (k:ℝ)^k)*Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (k:ℝ)^k := by rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]

/-- Uniform bound for a derivative polynomial with degree at most d. -/
theorem bump_eval_bound (l : BumpTerms) (d : ℕ) (x : ℝ) (hx : 0 < x)
    (hd : ∀ a ∈ l, a.2 ≤ d) :
    |bumpEval x l| ≤ bumpMass l * ((d:ℝ)+1)^d := by
  have hbase : 1 ≤ (d:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  induction l with
  | nil => simp [bumpEval,bumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : k ≤ d := hd (c,k) (by simp)
    have hk' : (k:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (show k ≤ d+1 by omega)
    have h1 : (k:ℝ)^k ≤ ((d:ℝ)+1)^d :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' k).trans (pow_le_pow_right₀ hbase hk)
    have hm := (exp_monomial_le x⁻¹ (inv_nonneg.mpr hx.le) k).trans h1
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x⁻¹^k*Real.exp (-x⁻¹)| + |bumpEval x l| := by
        simpa only [bumpEval] using abs_add_le _ _
      _ ≤ |c| *((d:ℝ)+1)^d + bumpMass l*((d:ℝ)+1)^d := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _),
          abs_of_pos (Real.exp_pos _),mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := by simp only [bumpMass]; ring

/-- A quantitative all-order estimate for the exponential bump
on its positive branch. -/
theorem exp_bump_positive_gevrey (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |iteratedDeriv n expBump x| ≤
      (2:ℝ)^n*(n.factorial:ℝ)*(((2*n:ℕ):ℝ) + 1)^(2*n) := by
  rw [bump_derivative_formula n x hx]
  exact (bump_eval_bound _ (2*n) x hx (bump_terms_degree n)).trans
    (mul_le_mul_of_nonneg_right (bump_terms_mass n) (by positivity))

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open Filter Set Topology

/-- Two extra powers of the reciprocal give a uniform quadratic
vanishing estimate for each monomial on approach to the origin. -/
theorem exp_monomial_vanish (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x⁻¹^k * Real.exp (-x⁻¹) ≤ ((k:ℝ)+2)^(k+2)*x^2 := by
  have h := exp_monomial_le x⁻¹ (inv_nonneg.mpr hx.le) (k+2)
  have he : x⁻¹^(k+2)*Real.exp (-x⁻¹)*x^2 = x⁻¹^k*Real.exp (-x⁻¹) := by
    rw [pow_add, inv_pow]; field_simp [hx.ne'] <;> ring
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  rw [he] at hh
  simpa [Nat.cast_add] using hh

theorem bump_eval_vanish (l : BumpTerms) (d : ℕ) (x : ℝ) (hx : 0 < x)
    (hd : ∀ a ∈ l, a.2 ≤ d) :
    |bumpEval x l| ≤ bumpMass l * ((d:ℝ)+2)^(d+2)*x^2 := by
  induction l with
  | nil => simp [bumpEval,bumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : k ≤ d := hd (c,k) (by simp)
    have hk' : (k:ℝ)+2 ≤ (d:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hk 2
    have hb : ((k:ℝ)+2)^(k+2) ≤ ((d:ℝ)+2)^(d+2) :=
      (pow_le_pow_left₀ (by positivity) hk' _).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Nat.add_le_add_right hk 2))
    have hm := (exp_monomial_vanish x hx k).trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg x))
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x⁻¹^k*Real.exp (-x⁻¹)| + |bumpEval x l| := by
        simpa only [bumpEval] using abs_add_le _ _
      _ ≤ |c| *(((d:ℝ)+2)^(d+2)*x^2) + bumpMass l*((d:ℝ)+2)^(d+2)*x^2 := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _),
          abs_of_pos (Real.exp_pos _),mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := by simp only [bumpMass]; ring

/-- Quantified boundary decay of every positive-branch derivative. -/
theorem bump_jet_vanish (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |iteratedDeriv n expBump x| ≤
      bumpMass (bumpTerms n)*(((2*n:ℕ):ℝ)+2)^(2*n+2)*x^2 := by
  rw [bump_derivative_formula n x hx]
  exact bump_eval_vanish _ (2*n) x hx (bump_terms_degree n)

theorem bump_negative_jet (n : ℕ) (x : ℝ) (hx : x < 0) :
    iteratedDeriv n expBump x = 0 := by
  have he : expBump =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    have hy' : y < 0 := hy
    simp [expBump,not_lt_of_ge hy'.le]
  rw [he.iteratedDeriv_eq n]
  simp

theorem bump_nonneg (x : ℝ) : 0 ≤ expBump x := by
  unfold expBump
  split <;> positivity

/-- The standard smooth transition denominator is bounded away from
zero on the entire real line; no compactness-dependent constant. -/
theorem transition_denom_lower (x : ℝ) :
    Real.exp (-2) ≤ expBump x + expBump (1-x) := by
  have hlarge (y : ℝ) (hy : (1:ℝ)/2 ≤ y) : Real.exp (-2) ≤ expBump y := by
    have hp : 0 < y := by linarith
    rw [expBump,if_pos hp]
    apply Real.exp_le_exp.mpr
    have hi : y⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hp]; linarith
    linarith
  by_cases hx : (1:ℝ)/2 ≤ x
  · linarith [hlarge x hx,bump_nonneg (1-x)]
  · linarith [hlarge (1-x) (by linarith),bump_nonneg x]

end TrilinearHilbert.Native

/-! Quantitative calculus on the cutoff functions. -/
namespace TrilinearHilbert.Native
open Filter Set Topology
open scoped BigOperators

theorem bump_eq_glue : expBump = expNegInvGlue := by
  funext x
  by_cases h : 0 < x
  · simp [expBump,expNegInvGlue,h,not_le.mpr h]
  · simp [expBump,expNegInvGlue,h,le_of_not_gt h]

theorem bump_smooth (n : ℕ) : ContDiff ℝ n expBump := by
  rw [bump_eq_glue]
  exact expNegInvGlue.contDiff

/-- All jets vanish at the boundary, by continuity and vanishing on
an open half-line. -/
theorem bump_zero_jet (n : ℕ) : iteratedDeriv n expBump 0 = 0 := by
  have hc : Continuous (iteratedDeriv n expBump) :=
    ContDiff.continuous_iteratedDeriv n (bump_smooth n) (by rfl)
  have hs : IsClosed {x : ℝ | iteratedDeriv n expBump x = 0} :=
    isClosed_eq hc continuous_const
  have hi : Iio (0:ℝ) ⊆ {x : ℝ | iteratedDeriv n expBump x = 0} :=
    fun x hx => bump_negative_jet n x hx
  have hz : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl
  exact closure_minimal hi hs hz

theorem bump_global_gevrey (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expBump x| ≤
      (2:ℝ)^n*(n.factorial:ℝ)*(((2*n:ℕ):ℝ)+1)^(2*n) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [bump_negative_jet n x h,abs_zero]; positivity
  · rw [bump_zero_jet,abs_zero]; positivity
  · exact exp_bump_positive_gevrey n x h

/-- One polynomial base works for all orders up to N. -/
def bumpBase (N : ℕ) : ℝ := 2*(2*(N:ℝ)+2)^3

theorem bump_base_ge (N : ℕ) : 1 ≤ bumpBase N := by
  unfold bumpBase
  have h : (2:ℝ) ≤ 2*(N:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
  norm_num at hpow
  linarith

theorem factorial_bound (k : ℕ) : (k.factorial:ℝ) ≤ ((k:ℝ)+1)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have h : ((k:ℝ)+1)^k ≤ ((k:ℝ)+1+1)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ((k:ℝ)+1)*(((k:ℝ)+1+1)^k) :=
        mul_le_mul_of_nonneg_left (ih.trans h) (by positivity)
      _ ≤ _ := by
        rw [mul_comm ((k:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem bump_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k expBump x| ≤ bumpBase N ^ k := by
  have hcast : (k:ℝ) ≤ N := by exact_mod_cast hk
  have h1 : (k.factorial:ℝ) ≤ (2*(N:ℝ)+2)^k :=
    (factorial_bound k).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h2 : (((2*k:ℕ):ℝ)+1)^(2*k) ≤ (2*(N:ℝ)+2)^(2*k) :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  calc
    _ ≤ (2:ℝ)^k*(k.factorial:ℝ)*(((2*k:ℕ):ℝ)+1)^(2*k) :=
      bump_global_gevrey k x
    _ ≤ (2:ℝ)^k*(2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k) := by
      gcongr
    _ = _ := by
      unfold bumpBase
      rw [mul_pow, ← pow_mul (2*(N:ℝ)+2) 3 k]
      have he : (2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k) = (2*(N:ℝ)+2)^(3*k) := by
        rw [← pow_add]; congr 1; omega
      calc
        _ = (2:ℝ)^k*((2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k)) := by ring
        _ = _ := by rw [he]

/-- A finite-horizon product estimate. -/
theorem cutoff_product_horizon (f g : ℝ → ℝ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, |iteratedDeriv i f x| ≤ M*A^i)
    (bg : ∀ i ≤ N, |iteratedDeriv i g x| ≤ K*A^i) :
    |iteratedDeriv k (fun y => f y*g y) x| ≤ M*K*((k:ℝ)+1)*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        |(k.choose i:ℝ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), M*K*(2*A)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hchoose : (k.choose i:ℝ) ≤ (2:ℝ)^k := by
        exact_mod_cast Nat.choose_le_two_pow k i
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (2:ℝ)^k*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul hchoose (bf i (hik.trans hk))
            (abs_nonneg _) (by positivity)) (bg (k-i) (by omega))
            (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow]
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add,Nat.add_sub_of_le hik]
          calc
            _ = M*K*(2:ℝ)^k*(A^i*A^(k-i)) := by ring
            _ = _ := by rw [he]; ring
    _ = _ := by simp [Finset.sum_const]; ring

/-- Leibniz recurrence for the reciprocal at every positive order. -/
theorem inverse_recurrence (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hnz : ∀ x, f x ≠ 0)
    (n : ℕ) (x : ℝ) :
    f x * iteratedDeriv (n+1) (fun y => (f y)⁻¹) x =
      -(∑ i ∈ Finset.range (n+1),
        ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
          iteratedDeriv (n-i) (fun y => (f y)⁻¹) x) := by
  have hg : ∀ k : ℕ, ContDiff ℝ k (fun y => (f y)⁻¹) :=
    fun k => (hf k).inv hnz
  have he : (fun y => f y * (f y)⁻¹) = fun _ : ℝ => (1:ℝ) := by
    funext y; simp [hnz y]
  have h := iteratedDeriv_fun_mul (hf (n+1)).contDiffAt (hg (n+1)).contDiffAt (x := x)
  rw [he,Finset.sum_range_succ'] at h
  simp only [iteratedDeriv_const,iteratedDeriv_zero,Nat.choose_zero_right,Nat.cast_one,
    one_mul,Nat.sub_zero,Nat.succ_ne_zero,Nat.add_one_ne_zero,if_false] at h
  have hs : (∑ i ∈ Finset.range (n+1),
      ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
        iteratedDeriv (n+1-(i+1)) (fun y => (f y)⁻¹) x) =
      ∑ i ∈ Finset.range (n+1),
      ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
        iteratedDeriv (n-i) (fun y => (f y)⁻¹) x := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show n+1-(i+1) = n-i by omega]
  rw [hs] at h
  linarith

/-- Quantitative reciprocal closure, with R polynomial in the finite
horizon N. A bounds the positive jets by A^i; C bounds the inverse of
f. The proof divides the Leibniz sum by the nonzero zero-order jet. -/
theorem inverse_horizon (f : ℝ → ℝ) (N : ℕ) (A C : ℝ)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hnz : ∀ x, f x ≠ 0) (x : ℝ)
    (h0 : |(f x)⁻¹| ≤ C)
    (hjets : ∀ i, 0 < i → i ≤ N → |iteratedDeriv i f x| ≤ A^i) :
    ∀ k ≤ N, |iteratedDeriv k (fun y => (f y)⁻¹) x| ≤
      C * (((N:ℝ)+1)^2*A*C)^k := by
  let R : ℝ := ((N:ℝ)+1)^2*A*C
  have hR : 0 < R := by dsimp [R]; positivity
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simpa using h0
    | succ n =>
      let T : ℝ := (N:ℝ)+1
      have hT : 1 ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hTp : 0 < T := by linarith
      let S : ℝ := ∑ i ∈ Finset.range (n+1),
        ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
          iteratedDeriv (n-i) (fun y => (f y)⁻¹) x
      have hr := inverse_recurrence f hf hnz n x
      have he : iteratedDeriv (n+1) (fun y => (f y)⁻¹) x = -(f x)⁻¹*S := by
        change f x * _ = -S at hr
        calc
          _ = (f x)⁻¹*(f x*iteratedDeriv (n+1) (fun y => (f y)⁻¹) x) := by
            field_simp [hnz x]
          _ = _ := by rw [hr]; ring
      have hsum : |S| ≤ R^(n+1) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (n+1),
              |((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
                iteratedDeriv (n-i) (fun y => (f y)⁻¹) x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range (n+1), R^(n+1)/T := by
            apply Finset.sum_le_sum
            intro i hi
            have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
            have hiN : i+1 ≤ N := by omega
            have hch : ((n+1).choose (i+1):ℝ) ≤ T^(i+1) := by
              have hnat := Nat.choose_le_pow (n+1) (i+1)
              have hcast : ((n+1).choose (i+1):ℝ) ≤ ((n:ℝ)+1)^(i+1) := by
                exact_mod_cast hnat
              exact hcast.trans (pow_le_pow_left₀ (by positivity) (by dsimp [T]; exact_mod_cast (show n+1 ≤ N+1 by omega)) _)
            have hg := ih (n-i) (by omega) (by omega)
            change |iteratedDeriv (n-i) (fun y => (f y)⁻¹) x| ≤ C*R^(n-i) at hg
            rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
            apply (mul_le_mul (mul_le_mul hch (hjets (i+1) (by omega) hiN)
              (abs_nonneg _) (by positivity)) hg (abs_nonneg _) (by positivity)).trans
            apply (le_div_iff₀ hTp).mpr
            have hbase : 1 ≤ T*C := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hC)]
            have hp : T*C ≤ (T*C)^(i+1) := by
              simpa using (pow_le_pow_right₀ hbase (show 1 ≤ i+1 by omega))
            have hpow : R^(i+1)*R^(n-i) = R^(n+1) := by
              rw [← pow_add]; congr 1; omega
            calc
              _ = (T*A)^(i+1)*(T*C)*R^(n-i) := by rw [mul_pow]; ring
              _ ≤ (T*A)^(i+1)*(T*C)^(i+1)*R^(n-i) := by gcongr
              _ = R^(n+1) := by
                rw [← mul_pow, show (T*A)*(T*C) = R by dsimp [T,R]; ring,hpow]
          _ ≤ R^(n+1) := by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            have hnT : ((n+1:ℕ):ℝ) ≤ T := by
              dsimp [T]; exact_mod_cast (show n+1 ≤ N+1 by omega)
            calc
              _ ≤ T*(R^(n+1)/T) := mul_le_mul_of_nonneg_right hnT (by positivity)
              _ = _ := by field_simp [hTp.ne']
      rw [he,abs_mul,abs_neg]
      exact mul_le_mul h0 hsum (abs_nonneg _) (by linarith)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open Filter Set Topology
open scoped BigOperators

def cutoffDenom (x : ℝ) := expBump x + expBump (1-x)
def recipBase (N : ℕ) : ℝ := ((N:ℝ)+1)^2*(2*bumpBase N)*Real.exp 2

theorem denom_smooth (n : ℕ) : ContDiff ℝ n cutoffDenom := by
  exact (bump_smooth n).add ((bump_smooth n).comp (by fun_prop))

theorem denom_nonzero (x : ℝ) : cutoffDenom x ≠ 0 :=
  (lt_of_lt_of_le (Real.exp_pos (-2)) (transition_denom_lower x)).ne'

theorem denom_inv_bound (x : ℝ) : |(cutoffDenom x)⁻¹| ≤ Real.exp 2 := by
  have h : 0 < cutoffDenom x := lt_of_lt_of_le (Real.exp_pos (-2)) (transition_denom_lower x)
  rw [abs_of_pos (inv_pos.mpr h)]
  calc
    _ ≤ (Real.exp (-2))⁻¹ := (inv_le_inv₀ h (Real.exp_pos (-2))).mpr (transition_denom_lower x)
    _ = _ := by rw [← Real.exp_neg]; norm_num

theorem denom_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k cutoffDenom x| ≤ 2*(bumpBase N)^k := by
  have h2 : ContDiffAt ℝ k (fun y : ℝ => expBump (1-y)) x :=
    ((bump_smooth k).comp (by fun_prop : ContDiff ℝ k (fun y : ℝ => 1-y))).contDiffAt
  change |iteratedDeriv k (fun y : ℝ => expBump y + expBump (1-y)) x| ≤ _
  rw [iteratedDeriv_fun_add (bump_smooth k).contDiffAt h2,
    congrFun (iteratedDeriv_comp_const_sub k expBump 1) x,smul_eq_mul]
  calc
    _ ≤ |iteratedDeriv k expBump x| + |(-1:ℝ)^k*iteratedDeriv k expBump (1-x)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      linarith [bump_horizon N k hk x,bump_horizon N k hk (1-x)]

theorem denom_inverse_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k (fun y => (cutoffDenom y)⁻¹) x| ≤ Real.exp 2 * (recipBase N)^k := by
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hA : 1 ≤ 2*bumpBase N := by linarith [bump_base_ge N]
  apply inverse_horizon cutoffDenom N (2*bumpBase N) (Real.exp 2)
    hA hC denom_smooth denom_nonzero x (denom_inv_bound x) _ k hk
  intro i hi hiN
  calc
    _ ≤ 2*(bumpBase N)^i := denom_horizon N i hiN x
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_trans zero_le_one (bump_base_ge N)) _)
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ i by omega))

theorem recip_base_ge (N : ℕ) : bumpBase N ≤ recipBase N := by
  have hN : 1 ≤ ((N:ℝ)+1)^2 := by nlinarith [sq_nonneg (N:ℝ),Nat.cast_nonneg (α := ℝ) N]
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hB := bump_base_ge N
  unfold recipBase
  calc
    bumpBase N ≤ 1*(2*bumpBase N)*1 := by linarith
    _ ≤ _ := by gcongr

theorem transition_identity : Real.smoothTransition =
    fun x => expBump x * (cutoffDenom x)⁻¹ := by
  funext x
  simp [Real.smoothTransition,cutoffDenom,bump_eq_glue,div_eq_mul_inv]

theorem transition_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k Real.smoothTransition x| ≤
      Real.exp 2 * ((k:ℝ)+1)*(2*recipBase N)^k := by
  have hR : 0 ≤ recipBase N := le_trans (le_trans zero_le_one (bump_base_ge N)) (recip_base_ge N)
  rw [transition_identity]
  have h := cutoff_product_horizon expBump (fun y => (cutoffDenom y)⁻¹) N k hk
    bump_smooth (fun n => (denom_smooth n).inv denom_nonzero)
    (recipBase N) 1 (Real.exp 2) hR (by norm_num) (Real.exp_pos _).le x
    (fun i hi => by
      simp only [one_mul]
      exact (bump_horizon N i hi x).trans
        (pow_le_pow_left₀ (le_trans zero_le_one (bump_base_ge N)) (recip_base_ge N) _))
    (fun i hi => denom_inverse_horizon N i hi x)
  simpa using h

theorem step_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |stepJet k x| ≤ Real.exp 2*((k:ℝ)+1)*(6*recipBase N)^k := by
  have he : cutoffStep = fun x => (fun y => Real.smoothTransition (y-1)) (3*x) := rfl
  have h1 : ContDiff ℝ k (fun y : ℝ => Real.smoothTransition (y-1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ k (fun y : ℝ => y-1))
  change |iteratedDeriv k cutoffStep x| ≤ _
  rw [he,congrFun (iteratedDeriv_comp_const_mul h1 3) x,
    congrFun (iteratedDeriv_comp_sub_const k Real.smoothTransition 1) (3*x),abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ ≤ (3:ℝ)^k*(Real.exp 2*((k:ℝ)+1)*(2*recipBase N)^k) :=
      mul_le_mul_of_nonneg_left (transition_horizon N k hk _) (by positivity)
    _ = _ := by
      have h6 : (6*recipBase N)^k = (3:ℝ)^k*(2*recipBase N)^k := by
        rw [← mul_pow]; congr 1; ring
      rw [h6]; ring

theorem omega_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |outerPartitionJet stepJet k x| ≤ 2*Real.exp 2*((k:ℝ)+1)*(6*recipBase N)^k := by
  unfold outerPartitionJet
  calc
    _ ≤ |stepJet k x|+|stepJet k (x-1)| := compat_abs_sub_le _ _
    _ ≤ _ := by linarith [step_horizon N k hk x,step_horizon N k hk (x-1)]

end TrilinearHilbert.Native

/-!
Chain/product differentiation of the temporal cutoff. Each term records a coefficient, an x-power, and a
transition-jet order. Both orders and coefficient mass grow only at the requisite polynomial
rate per derivative.
-/
namespace TrilinearHilbert.Native
open Filter Set Topology
open scoped BigOperators

abbrev PhiTerms := List (ℝ × ℕ × ℕ)

def phiEval (x : ℝ) : PhiTerms → ℝ
  | [] => 0
  | (c,k,j)::l => c*x^k*iteratedDeriv j Real.smoothTransition (4-x^2) + phiEval x l

def phiNext : PhiTerms → PhiTerms
  | [] => []
  | (c,k,j)::l => (c*(k:ℝ),k-1,j)::(-2*c,k+1,j+1)::phiNext l

def phiTerms : ℕ → PhiTerms
  | 0 => [(1,3,0)]
  | n+1 => phiNext (phiTerms n)

def phiMass : PhiTerms → ℝ
  | [] => 0
  | (c,_,_)::l => |c|+phiMass l

theorem phi_monomial_deriv (c : ℝ) (k j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c*y^k*iteratedDeriv j Real.smoothTransition (4-y^2))
      ((c*(k:ℝ))*x^(k-1)*iteratedDeriv j Real.smoothTransition (4-x^2) +
        (-2*c)*x^(k+1)*iteratedDeriv (j+1) Real.smoothTransition (4-x^2)) x := by
  have hp := ((hasDerivAt_id x).pow k).const_mul c
  have harg : HasDerivAt (fun y : ℝ => 4-y^2) (-2*x) x := by
    exact (((hasDerivAt_id x).pow 2).const_sub 4).congr_deriv (by simp)
  have hj := (smooth_jet_derivative Real.smoothTransition
    (fun n => Real.smoothTransition.contDiff) j (4-x^2)).comp x harg
  refine (hp.mul hj).congr_deriv ?_
  simp [Function.comp_def,pow_succ] <;> ring

theorem phi_eval_deriv (l : PhiTerms) (x : ℝ) :
    HasDerivAt (fun y => phiEval y l) (phiEval x (phiNext l)) x := by
  induction l with
  | nil => simpa [phiEval,phiNext] using (hasDerivAt_const x (0:ℝ))
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    refine ((phi_monomial_deriv c k j x).add ih).congr_deriv ?_
    simp [phiEval,phiNext,add_assoc]

theorem phi_jet_formula (n : ℕ) (x : ℝ) :
    phiJet n x = phiEval x (phiTerms n) := by
  induction n generalizing x with
  | zero => simp [phiTerms,phiEval,cutoffPhi]
  | succ n ih =>
    have he : phiJet n = fun y => phiEval y (phiTerms n) := funext ih
    change iteratedDeriv (n+1) cutoffPhi x = _
    rw [iteratedDeriv_succ]
    change deriv (phiJet n) x = _
    rw [he]
    exact (phi_eval_deriv (phiTerms n) x).deriv

theorem phi_next_orders (l : PhiTerms) (d r : ℕ)
    (h : ∀ a ∈ l, a.2.1 ≤ d ∧ a.2.2 ≤ r) :
    ∀ a ∈ phiNext l, a.2.1 ≤ d+1 ∧ a.2.2 ≤ r+1 := by
  induction l with
  | nil => simp [phiNext]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have ha := h (c,k,j) (by simp)
    have ha1 : k ≤ d := ha.1
    have ha2 : j ≤ r := ha.2
    have hl : ∀ b ∈ l, b.2.1 ≤ d ∧ b.2.2 ≤ r := fun b hb => h b (by simp [hb])
    intro b hb
    simp only [phiNext,List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · dsimp only; omega
    · dsimp only; omega
    · exact ih hl b hb

theorem phi_terms_orders (n : ℕ) :
    ∀ a ∈ phiTerms n, a.2.1 ≤ n+3 ∧ a.2.2 ≤ n := by
  induction n with
  | zero => simp [phiTerms]
  | succ n ih =>
    intro a ha
    have hh := phi_next_orders (phiTerms n) (n+3) n ih a ha
    omega

theorem phi_mass_nonneg (l : PhiTerms) : 0 ≤ phiMass l := by
  induction l with
  | nil => simp [phiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    exact add_nonneg (abs_nonneg _) ih

theorem phi_next_mass (l : PhiTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2.1 ≤ d) :
    phiMass (phiNext l) ≤ ((d:ℝ)+2)*phiMass l := by
  induction l with
  | nil => simp [phiNext,phiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have hk : (k:ℝ) ≤ d := by exact_mod_cast h (c,k,j) (by simp)
    have hl : ∀ b ∈ l, b.2.1 ≤ d := fun b hb => h b (by simp [hb])
    have hm := ih hl
    simp only [phiNext,phiMass,abs_mul,abs_neg,Nat.abs_cast,abs_two]
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hk)]

theorem phi_terms_mass (N n : ℕ) (hn : n ≤ N) :
    phiMass (phiTerms n) ≤ ((N:ℝ)+5)^n := by
  induction n with
  | zero => norm_num [phiTerms,phiMass]
  | succ n ih =>
    have hcast : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    have h := phi_next_mass (phiTerms n) (n+3)
      (fun a ha => (phi_terms_orders n a ha).1)
    change phiMass (phiNext (phiTerms n)) ≤ _
    calc
      _ ≤ ((n:ℝ)+5)*phiMass (phiTerms n) := by push_cast at h; linarith
      _ ≤ ((N:ℝ)+5)*(((N:ℝ)+5)^n) := by
        apply mul_le_mul (by linarith) (ih (by omega)) (phi_mass_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Bound a differentiated term sum in the support of the
cutoff, using no derivative of order larger than N. -/
theorem phi_eval_bound (l : PhiTerms) (d N : ℕ) (x B : ℝ)
    (hx : |x| ≤ 3) (hB : 0 ≤ B)
    (hd : ∀ a ∈ l, a.2.1 ≤ d ∧ a.2.2 ≤ N)
    (hj : ∀ j ≤ N, |iteratedDeriv j Real.smoothTransition (4-x^2)| ≤ B) :
    |phiEval x l| ≤ phiMass l * (3:ℝ)^d * B := by
  induction l with
  | nil => simp [phiEval,phiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have ha := hd (c,k,j) (by simp)
    have hk : |x|^k ≤ (3:ℝ)^d :=
      (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ (by norm_num) ha.1)
    have hl : ∀ b ∈ l, b.2.1 ≤ d ∧ b.2.2 ≤ N := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x^k*iteratedDeriv j Real.smoothTransition (4-x^2)| + |phiEval x l| := by
        simpa only [phiEval] using abs_add_le _ _
      _ ≤ |c| *(3:ℝ)^d*B + phiMass l*(3:ℝ)^d*B := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (hj j ha.2)
          (abs_nonneg _) (by positivity)
      _ = _ := by simp only [phiMass]; ring

/-- A single explicit finite-horizon bound on all transition jets. -/
def transitionBudget (N : ℕ) : ℝ := Real.exp 2*((N:ℝ)+1)*(2*recipBase N)^N

theorem transition_budget (N j : ℕ) (hj : j ≤ N) (x : ℝ) :
    |iteratedDeriv j Real.smoothTransition x| ≤ transitionBudget N := by
  have hbase : 1 ≤ 2*recipBase N := by
    linarith [bump_base_ge N,recip_base_ge N]
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  refine (transition_horizon N j hj x).trans ?_
  unfold transitionBudget
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    (pow_le_pow_right₀ hbase hj) (pow_nonneg (le_trans zero_le_one hbase) _) (by positivity)

def phiBudget (N : ℕ) : ℝ := ((N:ℝ)+5)^N * (3:ℝ)^(N+3) * transitionBudget N

theorem phi_horizon (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    |phiJet n x| ≤ phiBudget N := by
  have hbase : 0 ≤ recipBase N := le_trans (le_trans zero_le_one (bump_base_ge N)) (recip_base_ge N)
  have hB : 0 ≤ transitionBudget N := by unfold transitionBudget; positivity
  by_cases hx : |x| ≤ 3
  · rw [phi_jet_formula]
    have he := phi_eval_bound (phiTerms n) (N+3) N x (transitionBudget N)
      hx hB (fun a ha => by
        have hh := phi_terms_orders n a ha
        omega) (fun j hj => transition_budget N j hj (4-x^2))
    refine he.trans ?_
    unfold phiBudget
    have hm := (phi_terms_mass N n hn).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N:ℝ)+5) hn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hB
  · rw [phi_jet_support n x (le_of_lt (lt_of_not_ge hx)),abs_zero]
    unfold phiBudget
    positivity

def omegaBudget (N : ℕ) : ℝ := 2*Real.exp 2*((N:ℝ)+1)*(6*recipBase N)^N

theorem omega_budget (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    |outerPartitionJet stepJet n x| ≤ omegaBudget N := by
  have hb : 1 ≤ 6*recipBase N := by linarith [bump_base_ge N,recip_base_ge N]
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  refine (omega_horizon N n hn x).trans ?_
  unfold omegaBudget
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (pow_le_pow_right₀ hb hn) (pow_nonneg (le_trans zero_le_one hb) _) (by positivity)

end TrilinearHilbert.Native

end

/-!
# The local estimate at a finite depth

The local estimate is summed over the cells of a finite range of depths.

## Main declarations

* Definitions: `LocalQBound`.
* Results: `cell_maximal_bound`, `one_depth_bound`, `local_sum_depth_bound`, `CN_le_depth`, `CN_finite`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

def LocalQBound (c0 C0 q : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (L : GridLattice) (I : GridCell) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    AdmissibleKernel L I c0 C0 w → (∀ j, MemLp (f j) (ENNReal.ofReal q) volume) →
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      B * ∏ j, cellNorm L I (ENNReal.ofReal q) (f j)

theorem cell_maximal_bound (L : GridLattice) (I : GridCell) (c0 C0 q : ℝ) (B : ℝ≥0∞)
    (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (hf : CompactInputs q f) :
    ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      B * ∫⁻ x in cellInterval L I, ∏ j, cellMaximal q (f j) x := by
  calc
    _ = ∫⁻ _x in cellInterval L I, ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ := by
      rw [setLIntegral_const, cell_volume, mul_comm]
    _ ≤ ∫⁻ x in cellInterval L I, B * ∏ j, cellMaximal q (f j) x := by
      apply setLIntegral_mono' (by exact measurableSet_Ico)
      intro x hx
      exact (hlocal L I w f hw (fun j => (hf j).2)).trans
        (mul_le_mul_right (Finset.prod_le_prod fun j _ =>
          local_norm_le_Mq L I (by linarith) hx (f j) (hf j).2) _)
    _ = _ := lintegral_const_mul' _ _ (hB)

theorem one_depth_bound (L : GridLattice) (S : Finset GridCell) (s : ℤ)
    (c0 C0 q : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (w : GridCell → ℝ → ℝ → ℂ) (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I))
    (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f) :
    localFormSum L (S.filter fun I => I.1 = s) w f ≤ B * cellMaximalIntegral q f := by
  classical
  let T := S.filter fun I => I.1 = s
  have hd : Set.PairwiseDisjoint (T : Set GridCell) (cellInterval L) := by
    intro I hI J hJ hne
    exact cell_disjoint L I J ((Finset.mem_filter.mp hI).2.trans (Finset.mem_filter.mp hJ).2.symm) hne
  unfold localFormSum cellMaximalIntegral
  change (∑ I ∈ T, _) ≤ _
  calc
    _ ≤ ∑ I ∈ T, B * ∫⁻ x in cellInterval L I, ∏ j, cellMaximal q (f j) x :=
      Finset.sum_le_sum fun I hI => cell_maximal_bound L I c0 C0 q B hB hlocal hq (w I)
        (hw I (Finset.mem_filter.mp hI).1) f hf
    _ = B * ∫⁻ x in ⋃ I ∈ T, cellInterval L I, ∏ j, cellMaximal q (f j) x := by
      rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem local_sum_depth_bound (L : GridLattice) (S : Finset GridCell) (N : ℕ)
    (c0 C0 q : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) (hdepth : CellDepthRange S N)
    (w : GridCell → ℝ → ℝ → ℂ) (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I))
    (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f) :
    localFormSum L S w f ≤ (B * (N : ℝ≥0∞)) * cellMaximalIntegral q f := by
  classical
  obtain ⟨n, hn⟩ := hdepth
  let T : Finset ℤ := Finset.Ico n (n + N)
  have hcard : T.card = N := by simp [T, Int.card_Ico]
  let a := fun I : GridCell => ENNReal.ofReal (L.scale I.1) *
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖
  have hpartition : (∑ s ∈ T, ∑ I ∈ S.filter (fun I => I.1 = s), a I) = ∑ I ∈ S, a I := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    have hm : I.1 ∈ T := Finset.mem_Ico.mpr (hn I hI)
    simp [hm]
  change (∑ I ∈ S, a I) ≤ _
  rw [← hpartition]
  calc
    _ ≤ ∑ s ∈ T, B * cellMaximalIntegral q f :=
      Finset.sum_le_sum fun s _ => one_depth_bound L S s c0 C0 q B hB hlocal hq w hw f hf
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ac_rfl

/-- Preliminary C_N ≤ C N, for the original infimum definition. -/
theorem CN_le_depth (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    localFormConstant c0 C0 q N ≤ B * (N : ℝ≥0∞) := by
  unfold localFormConstant
  apply sInf_le
  intro L S w f hd hw hf
  exact local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf

theorem CN_finite (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ)
    (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    localFormConstant c0 C0 q N < ⊤ :=
  (CN_le_depth c0 C0 q B N hB hlocal hq).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB) (by simp))

end TrilinearHilbert.Native

end

/-!
# The least constant in the local estimate

Exact infimum property, including the zero-denominator case.

## Main declarations

* Definitions: `CNBounds`.
* Results: `CNBounds_nonempty`, `CN_le_of_bound`, `CN_spec_finite`, `CN_spec_of_pos`, `CN_mono_depth`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

def CNBounds (c0 C0 q : ℝ) (N : ℕ) : Set ℝ≥0∞ :=
  {C | ∀ (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    CellDepthRange S N → (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
    CompactInputs q f → localFormSum L S w f ≤ C * cellMaximalIntegral q f}

theorem CNBounds_nonempty (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    (CNBounds c0 C0 q N).Nonempty := by
  refine ⟨B * (N : ℝ≥0∞), ?_⟩
  intro L S w f hd hw hf
  exact local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf

theorem CN_le_of_bound (c0 C0 q : ℝ) (N : ℕ) {C : ℝ≥0∞}
    (hC : C ∈ CNBounds c0 C0 q N) : localFormConstant c0 C0 q N ≤ C := by
  exact sInf_le hC

/-- Exact least-bound inequality whenever the denominator is finite. -/
theorem CN_spec_finite (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (L : GridLattice) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f)
    (ht : cellMaximalIntegral q f ≠ ⊤) :
    localFormSum L S w f ≤ localFormConstant c0 C0 q N * cellMaximalIntegral q f := by
  let d := cellMaximalIntegral q f
  change localFormSum L S w f ≤ localFormConstant c0 C0 q N * d
  by_cases hz : d = 0
  · have h := local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf
    change localFormSum L S w f ≤ _ * d at h
    simpa [hz] using h
  · have hb : localFormSum L S w f / d ≤ localFormConstant c0 C0 q N := by
      unfold localFormConstant
      apply le_sInf
      intro C hC
      exact (ENNReal.div_le_iff hz ht).2 (hC L S w f hd hw hf)
    exact (ENNReal.div_le_iff hz ht).1 hb

/-- For an infinite denominator, positivity of C_N (or vanishing of the
numerator) suffices. This exposes the only exceptional infimum case. -/
theorem CN_spec_of_pos (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (L : GridLattice) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f)
    (hpos : localFormConstant c0 C0 q N ≠ 0 ∨ localFormSum L S w f = 0) :
    localFormSum L S w f ≤ localFormConstant c0 C0 q N * cellMaximalIntegral q f := by
  by_cases ht : cellMaximalIntegral q f = ⊤
  · rcases hpos with h | h
    · rw [ht, ENNReal.mul_top h]
      exact le_top
    · rw [h]
      exact zero_le
  · exact CN_spec_finite c0 C0 q B N hB hlocal hq L S w f hd hw hf ht

/-- Monotonicity in the depth range follows directly from the quantified
infimum, without assuming that the infimum is attained. -/
theorem CN_mono_depth (c0 C0 q : ℝ) {N M : ℕ} (hNM : N ≤ M) :
    localFormConstant c0 C0 q N ≤ localFormConstant c0 C0 q M := by
  unfold localFormConstant
  apply le_sInf
  intro C hC
  apply sInf_le
  intro L S w f hd hw hf
  obtain ⟨n, hn⟩ := hd
  have hd' : CellDepthRange S M := by
    refine ⟨n, ?_⟩
    intro I hI
    have hi := hn I hI
    constructor
    · exact hi.1
    · omega
  exact hC L S w f hd' hw hf

end TrilinearHilbert.Native

end

/-!
# Pair integral

Direct continuous two-pair estimate. Only Tonelli, translation invariance
of Lebesgue measure and Mathlib's ordinary Holder inequality are used.

## Main declarations

* Results: `adjacent_pair_integral`, `four_L2_positive`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- Adjacent progression coordinates have determinant one, proved at the
level of nonnegative integrals by two translations and Tonelli. -/
theorem adjacent_pair_integral (a : ℝ) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x : ℝ, ∫⁻ t : ℝ, F (x+a*t) * G (x+(a+1)*t)) =
      (∫⁻ u : ℝ, F u) * (∫⁻ v : ℝ, G v) := by
  have hm : Measurable (fun z : ℝ × ℝ => F (z.1+a*z.2) * G (z.1+(a+1)*z.2)) :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  have hm' : Measurable (fun z : ℝ × ℝ => F z.1 * G (z.1+z.2)) :=
    (hF.comp measurable_fst).mul (hG.comp (by fun_prop))
  have hshift (t : ℝ) :
      (∫⁻ x : ℝ, F (x+a*t) * G (x+(a+1)*t)) =
        ∫⁻ u : ℝ, F u * G (u+t) := by
    calc
      _ = ∫⁻ x : ℝ, (fun u => F u * G (u+t)) (x+a*t) := by
        apply lintegral_congr
        intro x
        congr 1
        congr 1 <;> ring
      _ = _ := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u => F u * G (u+t)) (a*t)
  have hsecond (u : ℝ) : (∫⁻ t : ℝ, F u * G (u+t)) = F u * ∫⁻ v : ℝ, G v := by
    rw [lintegral_const_mul (f := fun t : ℝ => G (u+t)) _
      (hG.comp (by fun_prop : Measurable (fun t : ℝ => u+t)))]
    congr 1
    simpa only [add_comm u] using (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) G u)
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, F (x+a*t) * G (x+(a+1)*t) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, F u * G (u+t) := lintegral_congr hshift
    _ = ∫⁻ u : ℝ, ∫⁻ t : ℝ, F u * G (u+t) :=
      (lintegral_lintegral_swap hm'.aemeasurable).symm
    _ = ∫⁻ u : ℝ, F u * ∫⁻ v : ℝ, G v := lintegral_congr hsecond
    _ = _ := lintegral_mul_const _ hF

/-- Four nonnegative functions, paired in the adjacent slots (0,1),(2,3). No joint integrability or finite square
mass is assumed. -/
theorem four_L2_positive (F : Fin 4 → ℝ → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) :
    (∫⁻ z : ℝ × ℝ, ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j)) ≤
      ((∫⁻ u : ℝ, (F 0 u)^2) * (∫⁻ u : ℝ, (F 1 u)^2)) ^ (1/2 : ℝ) *
      ((∫⁻ u : ℝ, (F 2 u)^2) * (∫⁻ u : ℝ, (F 3 u)^2)) ^ (1/2 : ℝ) := by
  let A : ℝ × ℝ → ℝ≥0∞ := fun z => F 0 z.1 * F 1 (z.1+z.2)
  let B : ℝ × ℝ → ℝ≥0∞ := fun z => F 2 (z.1+2*z.2) * F 3 (z.1+3*z.2)
  have hA : Measurable A := ((hF 0).comp measurable_fst).mul ((hF 1).comp (by fun_prop))
  have hB : Measurable B := ((hF 2).comp (by fun_prop)).mul ((hF 3).comp (by fun_prop))
  have hAB : (fun z : ℝ × ℝ => ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j)) =
      fun z => A z * B z := by
    funext z
    simp [A, B, progressionCoordinate, Fin.prod_univ_succ, mul_assoc]
    norm_num
  have hAsq : (∫⁻ z : ℝ × ℝ, (A z)^2) =
      (∫⁻ u : ℝ, (F 0 u)^2) * (∫⁻ u : ℝ, (F 1 u)^2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hA.pow_const 2).aemeasurable]
    simpa [A, mul_pow] using adjacent_pair_integral 0 (fun u => (F 0 u)^2)
      (fun u => (F 1 u)^2) ((hF 0).pow_const 2) ((hF 1).pow_const 2)
  have hBsq : (∫⁻ z : ℝ × ℝ, (B z)^2) =
      (∫⁻ u : ℝ, (F 2 u)^2) * (∫⁻ u : ℝ, (F 3 u)^2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hB.pow_const 2).aemeasurable]
    have h := adjacent_pair_integral 2 (fun u => (F 2 u)^2)
      (fun u => (F 3 u)^2) ((hF 2).pow_const 2) ((hF 3).pow_const 2)
    rw [show (2:ℝ)+1 = 3 by norm_num] at h
    simpa [B, mul_pow] using h
  have hp : Real.HolderConjugate 2 2 := by
    exact Real.HolderConjugate.two_two
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (ℝ × ℝ)) hp
    hA.aemeasurable hB.aemeasurable
  rw [hAB, ← hAsq, ← hBsq]
  simp only [ENNReal.rpow_two] at hh
  exact hh

end TrilinearHilbert.Native

end

/-!
# The local form on `L²` inputs

Square masses are Lebesgue integrals on the cell.

## Main declarations

* Definitions: `cellSquareMass`.
* Results: `local_L2_square_mass`, `local_integrable_of_square_mass`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

def cellSquareMass (L : GridLattice) (I : GridCell) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in cellInterval L I, ‖f x‖ₑ ^ (2 : ℕ)

theorem local_L2_square_mass (L : GridLattice) (I : GridCell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : AdmissibleKernel L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : ℝ × ℝ, ‖localIntegrand w f z‖ₑ) ≤
      ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) *
      (((cellSquareMass L I (f 0) * cellSquareMass L I (f 1)) ^ (1/2 : ℝ)) *
       ((cellSquareMass L I (f 2) * cellSquareMass L I (f 3)) ^ (1/2 : ℝ))) := by
  let F : Fin 4 → ℝ → ℝ≥0∞ := fun j =>
    (cellInterval L I).indicator (fun x => ‖f j x‖ₑ)
  let D := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  have hF (j : Fin 4) : Measurable (F j) :=
    (hf j).enorm.indicator measurableSet_Ico
  have hmass (j : Fin 4) : (∫⁻ x : ℝ, (F j x)^2) = cellSquareMass L I (f j) := by
    have he : (fun x => (F j x)^2) =
        (cellInterval L I).indicator (fun x => ‖f j x‖ₑ ^ (2 : ℕ)) := by
      funext x
      by_cases hx : x ∈ cellInterval L I <;> simp [F, hx]
    exact (congrArg (lintegral volume) he).trans (lintegral_indicator measurableSet_Ico _)
  have hpt (z : ℝ × ℝ) : ‖localIntegrand w f z‖ₑ ≤
      D * ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) := by
    by_cases hz : w z.1 z.2 = 0
    · simp [localIntegrand, hz]
    · rw [localIntegrand_enorm]
      have hp (j : Fin 4) : F j (progressionCoordinate z.1 z.2 j) =
          ‖f j (progressionCoordinate z.1 z.2 j)‖ₑ :=
        Set.indicator_of_mem (kernel_support L I c0 C0 hc w hw z.1 z.2 hz j) _
      simp_rw [hp, ← ofReal_norm]
      rw [ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      exact _root_.mul_le_mul_left (ENNReal.ofReal_le_ofReal (kernel_bound L I c0 C0 w hw z.1 z.2)) _
  have h := four_L2_positive F hF
  simp_rw [hmass] at h
  calc
    _ ≤ ∫⁻ z : ℝ × ℝ, D * ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) :=
      lintegral_mono hpt
    _ = D * ∫⁻ z : ℝ × ℝ, ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := _root_.mul_le_mul_right h D

theorem local_integrable_of_square_mass (L : GridLattice) (I : GridCell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : AdmissibleKernel L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (hfin : ∀ j, cellSquareMass L I (f j) < ⊤) :
    Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ)) := by
  have hm : Measurable (localIntegrand w f) := by
    unfold localIntegrand
    apply (hw.1 0).continuous.measurable.mul
    exact Finset.measurable_prod _ (fun j _ => (hf j).comp (by unfold progressionCoordinate; fun_prop))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply (local_L2_square_mass L I c0 C0 hc w hw f hf).trans_lt
  have h0 := hfin 0
  have h1 := hfin 1
  have h2 := hfin 2
  have h3 := hfin 3
  finiteness

end TrilinearHilbert.Native

end

/-!
# The local estimate with equal exponents

The equal-exponent continuous local estimate and its finite-depth
consequences.

## Main declarations

* Results: `cell_square_mass_finite`, `local_q_bound_measurable`, `local_q_bound`, `CN_le_depth_native`, `CN_finite_native`, `CN_spec_finite_native`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A progression coordinate pulls back Lebesgue null sets to null sets,
including slot zero. -/
theorem progression_quasi_preserving (j : Fin 4) :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => progressionCoordinate z.1 z.2 j)
      volume volume := by
  rw [Measure.volume_eq_prod]
  apply QuasiMeasurePreserving.prod_of_left
  · exact (show Measurable (fun z : ℝ × ℝ => progressionCoordinate z.1 z.2 j) by
      unfold progressionCoordinate
      fun_prop)
  · apply Filter.Eventually.of_forall
    intro t
    change QuasiMeasurePreserving (fun x : ℝ => x + (j.val : ℝ)*t) volume volume
    exact (measurePreserving_add_right volume ((j.val : ℝ)*t)).quasiMeasurePreserving

/-- Simultaneous changes of representatives in all four inputs. -/
theorem local_integrand_congr_ae (w : ℝ → ℝ → ℂ) (f g : Fin 4 → ℝ → ℂ)
    (h : ∀ j, f j =ᵐ[volume] g j) :
    localIntegrand w f =ᵐ[(volume : Measure (ℝ × ℝ))] localIntegrand w g := by
  have hj (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) := by
    exact (progression_quasi_preserving j).ae_eq_comp (h j)
  filter_upwards [ae_all_iff.mpr hj] with z hz
  unfold localIntegrand
  congr 1
  exact Finset.prod_congr rfl (fun j _ => hz j)

theorem local_form_congr_ae (r : ℝ) (w : ℝ → ℝ → ℂ) (f g : Fin 4 → ℝ → ℂ)
    (h : ∀ j, f j =ᵐ[volume] g j) :
    fourLinearLocalForm r w f = fourLinearLocalForm r w g := by
  have he := local_integrand_congr_ae w f g h
  rw [Measure.volume_eq_prod] at he
  have hs := Measure.ae_ae_of_ae_prod he
  unfold fourLinearLocalForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  exact integral_congr_ae hx

/-- Normalized L² norm in terms of the unnormalized local square mass. -/
theorem local_norm_two_mass (L : GridLattice) (I : GridCell) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f (cellMeasure L I)) :
    cellNorm L I 2 f =
      ((ENNReal.ofReal (L.scale I.1))⁻¹ * cellSquareMass L I f) ^ (1/2 : ℝ) := by
  unfold cellNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  norm_num [cellSquareMass, lintegral_smul_measure, smul_eq_mul, ENNReal.rpow_two, one_div]

/-- The two square roots give one inverse length, even for zero masses. -/
theorem normalized_pair_root (a u v : ℝ≥0∞) :
    (a*u) ^ (1/2 : ℝ) * (a*v) ^ (1/2 : ℝ) = a * (u*v) ^ (1/2 : ℝ) := by
  have h : a ^ (1/2 : ℝ) * a ^ (1/2 : ℝ) = a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  calc
    _ = (a ^ (1/2 : ℝ) * a ^ (1/2 : ℝ)) *
        (u ^ (1/2 : ℝ) * v ^ (1/2 : ℝ)) := by ac_rfl
    _ = _ := by rw [h]

/-- Finite normalized L² norm implies finite unnormalized square mass. -/
theorem cell_square_mass_finite (L : GridLattice) (I : GridCell) (f : ℝ → ℂ)
    (hf : MemLp f 2 (cellMeasure L I)) : cellSquareMass L I f < ⊤ := by
  have h := hf.eLpNorm_lt_top
  change cellNorm L I 2 f < ⊤ at h
  rw [local_norm_two_mass L I f hf.aestronglyMeasurable] at h
  have hp := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1/2)).mp h
  by_contra hn
  have ht : cellSquareMass L I f = ⊤ := top_unique (not_lt.mp hn)
  rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hp
  exact (lt_irrefl ⊤) hp

/-- Equal-exponent local bound for Borel measurable inputs, using the
admissible kernel and normalized cell measure. -/
theorem local_q_bound_measurable (L : GridLattice) (I : GridCell) (c0 C0 q : ℝ)
    (hc : 0 < c0) (hq : 2 ≤ q) (w : ℝ → ℝ → ℂ) (hw : AdmissibleKernel L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hm : ∀ j, Measurable (f j))
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume) :
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ∏ j, cellNorm L I (ENNReal.ofReal q) (f j) := by
  letI : IsProbabilityMeasure (cellMeasure L I) := cell_probability L I
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have h2 (j : Fin 4) : MemLp (f j) 2 (cellMeasure L I) :=
    (cell_memLp L I (hf j)).mono_exponent hp
  have hfin (j : Fin 4) := cell_square_mass_finite L I (f j) (h2 j)
  have hi := local_integrable_of_square_mass L I c0 C0 hc w hw f hm hfin
  have hb := local_L2_square_mass L I c0 C0 hc w hw f hm
  have hnorm (j : Fin 4) : cellNorm L I 2 (f j) ≤
      cellNorm L I (ENNReal.ofReal q) (f j) := by
    unfold cellNorm
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  let a : ℝ≥0∞ := (ENNReal.ofReal (L.scale I.1))⁻¹
  let m : Fin 4 → ℝ≥0∞ := fun j => cellSquareMass L I (f j)
  let D : ℝ≥0∞ := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  have he : a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ∏ j, cellNorm L I 2 (f j) := by
    have hn (j : Fin 4) := local_norm_two_mass L I (f j) (h2 j).aestronglyMeasurable
    simp_rw [hn]
    change a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ∏ j : Fin 4, (a*m j) ^ (1/2 : ℝ)
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ((a*m 0) ^ (1/2 : ℝ) * ((a*m 1) ^ (1/2 : ℝ) *
        ((a*m 2) ^ (1/2 : ℝ) * (a*m 3) ^ (1/2 : ℝ))))
    calc
      _ = D * (((a*m 0) ^ (1/2 : ℝ) * (a*m 1) ^ (1/2 : ℝ)) *
          ((a*m 2) ^ (1/2 : ℝ) * (a*m 3) ^ (1/2 : ℝ))) := by
        rw [normalized_pair_root, normalized_pair_root, pow_two]
        ac_rfl
      _ = _ := by ac_rfl
  calc
    _ ≤ absoluteLocalForm (L.scale I.1) w f :=
      local_form_le_absolute _ (L.scale_pos I.1) w f hi
    _ = a^2 * ∫⁻ z : ℝ × ℝ, ‖localIntegrand w f z‖ₑ := by
      unfold absoluteLocalForm
      simp only [localIntegrand_enorm, a]
    _ ≤ a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) :=
      _root_.mul_le_mul_right hb _
    _ = D * ∏ j, cellNorm L I 2 (f j) := he
    _ ≤ _ := _root_.mul_le_mul_right (Finset.prod_le_prod fun j _ => hnorm j) D

/-- Full input class of the paper's preliminary depth argument, without
assuming LocalQBound. Representatives are chosen only after proving
that all four progression coordinates preserve a.e. equality. -/
theorem local_q_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) :
    LocalQBound c0 C0 q (ENNReal.ofReal (Real.rpow (2*C0) (2*C0))) := by
  intro L I w f hw hf
  let g : Fin 4 → ℝ → ℂ := fun j => (hf j).aestronglyMeasurable.mk (f j)
  have hg (j : Fin 4) : Measurable (g j) := (hf j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (j : Fin 4) : f j =ᵐ[volume] g j := (hf j).aestronglyMeasurable.ae_eq_mk
  have hmem (j : Fin 4) : MemLp (g j) (ENNReal.ofReal q) volume := (hf j).ae_eq (he j)
  have hec (j : Fin 4) : f j =ᵐ[cellMeasure L I] g j := by
    have hr : f j =ᵐ[volume.restrict (cellInterval L I)] g j := ae_restrict_of_ae (he j)
    change f j =ᵐ[(ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)] g j
    change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)),
      f j x = g j x
    change ∀ᵐ x ∂(volume.restrict (cellInterval L I)), f j x = g j x at hr
    rw [ae_iff] at hr ⊢
    rw [Measure.smul_apply, smul_eq_mul, hr, mul_zero]
  have hnorm (j : Fin 4) : cellNorm L I (ENNReal.ofReal q) (f j) =
      cellNorm L I (ENNReal.ofReal q) (g j) := eLpNorm_congr_ae (hec j)
  rw [local_form_congr_ae _ w f g he]
  simp_rw [hnorm]
  exact local_q_bound_measurable L I c0 C0 q hc hq w hw g hg hmem

/-- C_N ≤ C N on the class of admissible kernels and compact Lq
inputs; no extra LocalQBound premise in this declaration. -/
theorem CN_le_depth_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (N : ℕ) :
    localFormConstant c0 C0 q N ≤ ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * (N : ℝ≥0∞) :=
  CN_le_depth c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq) hq

theorem CN_finite_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (N : ℕ) :
    localFormConstant c0 C0 q N < ⊤ :=
  CN_finite c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq) hq

theorem CN_spec_finite_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (N : ℕ) (L : GridLattice) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f)
    (ht : cellMaximalIntegral q f ≠ ⊤) :
    localFormSum L S w f ≤ localFormConstant c0 C0 q N * cellMaximalIntegral q f :=
  CN_spec_finite c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq)
    hq L S w f hd hw hf ht

end TrilinearHilbert.Native

end

/-!
# Stopping packing

Length packing for the first-stop cells in the outer reduction. The proof applies to any disjoint stopped
cells in the parent, so once the
first-crossing construction is built it needs no extra packing assumption.

## Main declarations

* Results: `one_slot_stop_packing`, `four_slot_stop_packing`.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A single-slot family of disjoint bad cells whose q-mass exceeds sixteen
times the parent average has total length at most one sixteenth of the root. The positive root mass case is
expressed using its integral average. -/
theorem one_slot_stop_packing (L : GridLattice) (R : GridCell)
    (S : Finset GridCell) (g : ℝ → ℝ≥0∞)
    (hsub : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L R)
    (hdis : Set.PairwiseDisjoint (S : Set GridCell) (cellInterval L))
    (m : ℝ≥0∞) (hm0 : m ≠ 0) (hmfin : m ≠ ⊤)
    (hroot : (∫⁻ x in cellInterval L R, g x) = m * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ I ∈ S, 16 * m * ENNReal.ofReal (L.scale I.1) ≤
      ∫⁻ x in cellInterval L I, g x) :
    (∑ I ∈ S, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1) / 16 := by
  have hmass : (∑ I ∈ S, ∫⁻ x in cellInterval L I, g x) ≤
      ∫⁻ x in cellInterval L R, g x := by
    rw [← lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico)]
    apply lintegral_mono' _ le_rfl
    exact Measure.restrict_mono (Set.iUnion₂_subset hsub) le_rfl
  have h : 16 * m * (∑ I ∈ S, ENNReal.ofReal (L.scale I.1)) ≤
      m * ENNReal.ofReal (L.scale R.1) := by
    rw [Finset.mul_sum, ← hroot]
    exact (Finset.sum_le_sum hbad).trans hmass
  have h' : m * (16 * (∑ I ∈ S, ENNReal.ofReal (L.scale I.1))) ≤
      m * ENNReal.ofReal (L.scale R.1) := by
    rw [← mul_assoc, mul_comm m 16]
    exact h
  have hh := (ENNReal.mul_le_mul_iff_right hm0 hmfin).mp h'
  exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 (by simpa [mul_comm] using hh)

/-- Four families of stops may overlap. -/
theorem four_slot_stop_packing (L : GridLattice) (R : GridCell)
    (S : Fin 4 → Finset GridCell)
    (h : ∀ j, (∑ I ∈ S j, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1) / 16) :
    (∑ I ∈ Finset.univ.biUnion S, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1) / 4 := by
  classical
  calc
    _ ≤ ∑ j : Fin 4, ∑ I ∈ S j, ENNReal.ofReal (L.scale I.1) := by
      apply sum_biUnion_le_sum
      all_goals positivity
    _ ≤ ∑ _j : Fin 4, ENNReal.ofReal (L.scale R.1) / 16 :=
      Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by
      have h16 : (16 : ℝ≥0∞) = 4*4 := by norm_num
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        h16, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ENNReal.div_eq_inv_mul]

end TrilinearHilbert.Native

end

/-!
# Lemma 2.4: nested intervals and first stops

Nesting and disjointness in the dyadic lattice, for all indices and offsets, and the first stopping cells of a
finite family.

## Main declarations

* Definitions: `firstBadCells`, `outerBadByMass`, `outerFirstStops`.
* Results: `first_bad_covers`, `first_bad_one_slot_packing`, `first_bad_union_subset`, `first_bad_four_slot_packing`, `outer_retained_mass`, `outer_first_stop_packing`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A fine cell has a parent at precisely the preceding integral depth. -/
theorem cell_parent_exists (L : GridLattice) (I : GridCell) :
    ∃ J : GridCell, J.1 = I.1 - 1 ∧ cellInterval L I ⊆ cellInterval L J := by
  obtain ⟨k, hk⟩ := L.nested_boundary (I.1 - 1)
  have hn : I.1 - 1 + 1 = I.1 := by omega
  rw [hn] at hk
  have hs := L.half_scale (I.1 - 1)
  rw [hn] at hs
  let a : ℤ := (I.2 - k) / 2
  let J : GridCell := (I.1 - 1, a)
  have ha : 2*a ≤ I.2 - k ∧ I.2 - k < 2*a+2 := by
    dsimp [a]
    omega
  have hb : 2*a+1 ≤ I.2-k+1 ∧ I.2-k+1 ≤ 2*a+2 := by omega
  have hl : (2*(a:ℝ)) ≤ (I.2:ℝ)-(k:ℝ) := by exact_mod_cast ha.1
  have hu : (I.2:ℝ)-(k:ℝ)+1 ≤ 2*(a:ℝ)+2 := by exact_mod_cast hb.2
  have hp := L.scale_pos I.1
  have hleft : cellLeft L J ≤ cellLeft L I := by
    unfold cellLeft
    change L.offset (I.1-1) + (a:ℝ)*L.scale (I.1-1) ≤ _
    rw [hk]
    have hh : L.scale (I.1-1) = 2*L.scale I.1 := by linarith
    rw [hh]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hright : cellLeft L I + L.scale I.1 ≤ cellLeft L J + L.scale J.1 := by
    unfold cellLeft
    change _ ≤ L.offset (I.1-1) + (a:ℝ)*L.scale (I.1-1) + L.scale (I.1-1)
    rw [hk]
    have hh : L.scale (I.1-1) = 2*L.scale I.1 := by linarith
    rw [hh]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp.le]
  exact ⟨J, rfl, fun x hx => ⟨hleft.trans hx.1, hx.2.trans_le hright⟩⟩

/-- The ancestor at any coarser integral depth exists, by finite descent. -/
theorem cell_ancestor_steps (L : GridLattice) (I : GridCell) (n : ℕ) :
    ∃ J : GridCell, J.1 = I.1 - (n : ℤ) ∧ cellInterval L I ⊆ cellInterval L J := by
  induction n with
  | zero => exact ⟨I, by simp, Set.Subset.rfl⟩
  | succ n ih =>
    obtain ⟨K, hK, hi⟩ := ih
    obtain ⟨J, hJ, hj⟩ := cell_parent_exists L K
    exact ⟨J, by omega, hi.trans hj⟩

theorem cell_ancestor_exists (L : GridLattice) (I : GridCell) (d : ℤ) (hd : d ≤ I.1) :
    ∃ J : GridCell, J.1 = d ∧ cellInterval L I ⊆ cellInterval L J := by
  obtain ⟨J, hJ, hi⟩ := cell_ancestor_steps L I (I.1-d).toNat
  exact ⟨J, by omega, hi⟩

/-- If a finer interval meets a coarser interval, the finer interval is
contained in it. This also proves laminarity for shifted lattices. -/
theorem cell_subset_of_overlap (L : GridLattice) (I J : GridCell)
    (hd : J.1 ≤ I.1) (h : ∃ x, x ∈ cellInterval L I ∧ x ∈ cellInterval L J) :
    cellInterval L I ⊆ cellInterval L J := by
  obtain ⟨K, hK, hi⟩ := cell_ancestor_exists L I J.1 hd
  by_cases he : K = J
  · simpa [he] using hi
  · obtain ⟨x, hx, hy⟩ := h
    exact False.elim ((Set.disjoint_left.mp (cell_disjoint L K J hK he)) (hi hx) hy)

/-- The first bad cells, with the earliest depth selected along
 each branch. It is enough to work with the finite bad-cell collection. -/
def firstBadCells (L : GridLattice) (B : Finset GridCell) : Finset GridCell := by
  classical
  exact B.filter (fun I => ¬ ∃ J ∈ B, J.1 < I.1 ∧ cellInterval L I ⊆ cellInterval L J)

theorem first_bad_mem (L : GridLattice) (B : Finset GridCell) (I : GridCell) :
    I ∈ firstBadCells L B ↔ I ∈ B ∧
      ¬ ∃ J ∈ B, J.1 < I.1 ∧ cellInterval L I ⊆ cellInterval L J := by
  classical
  simp [firstBadCells]

/-- Distinct first bad cells are disjoint, irrespective of depth. -/
theorem first_bad_disjoint (L : GridLattice) (B : Finset GridCell) :
    Set.PairwiseDisjoint (firstBadCells L B : Set GridCell) (cellInterval L) := by
  intro I hI J hJ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi := (first_bad_mem L B I).mp (show I ∈ firstBadCells L B from hI)
  have hj := (first_bad_mem L B J).mp (show J ∈ firstBadCells L B from hJ)
  rcases lt_trichotomy I.1 J.1 with h | h | h
  · exact hj.2 ⟨I, hi.1, h, cell_subset_of_overlap L J I h.le ⟨x, hy, hx⟩⟩
  · exact (Set.disjoint_left.mp (cell_disjoint L I J h hne)) hx hy
  · exact hi.2 ⟨J, hj.1, h, cell_subset_of_overlap L I J h.le ⟨x, hx, hy⟩⟩

/-- Every bad cell is contained in a first bad cell. The minimum is
chosen in the finite set of bad ancestors of the given cell. -/
theorem first_bad_covers (L : GridLattice) (B : Finset GridCell) (I : GridCell) (hI : I ∈ B) :
    ∃ J ∈ firstBadCells L B, cellInterval L I ⊆ cellInterval L J := by
  classical
  let A := B.filter (fun J => cellInterval L I ⊆ cellInterval L J)
  have hA : A.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, Set.Subset.rfl⟩⟩
  let depths := A.image Prod.fst
  have hd : depths.Nonempty := hA.image _
  obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp (Finset.min'_mem depths hd)
  have hj := Finset.mem_filter.mp hJ
  refine ⟨J, (first_bad_mem L B J).mpr ⟨hj.1, ?_⟩, hj.2⟩
  rintro ⟨K, hK, hlt, hsub⟩
  have hk : K ∈ A := Finset.mem_filter.mpr ⟨hK, hj.2.trans hsub⟩
  have hkdepth : K.1 ∈ depths := Finset.mem_image.mpr ⟨K, hk, rfl⟩
  have hm := Finset.min'_le depths K.1 hkdepth
  change J.1 = depths.min' hd at he
  omega

/-- First-stop geometry applies to the one-slot mass condition. All the bad cells may overlap; only the selected
first stops are summed. -/
theorem first_bad_one_slot_packing (L : GridLattice) (R : GridCell)
    (B : Finset GridCell) (g : ℝ → ℝ≥0∞)
    (hsub : ∀ I ∈ B, cellInterval L I ⊆ cellInterval L R)
    (m : ℝ≥0∞) (hm0 : m ≠ 0) (hmfin : m ≠ ⊤)
    (hroot : (∫⁻ x in cellInterval L R, g x) = m * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ I ∈ B, 16*m*ENNReal.ofReal (L.scale I.1) ≤ ∫⁻ x in cellInterval L I, g x) :
    (∑ I ∈ firstBadCells L B, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1)/16 := by
  apply one_slot_stop_packing L R (firstBadCells L B) g
    (fun I hI => hsub I ((first_bad_mem L B I).mp hI).1)
    (first_bad_disjoint L B) m hm0 hmfin hroot
  exact fun I hI => hbad I ((first_bad_mem L B I).mp hI).1

/-- A global first stop belongs to the first-stop family of any slot
that marks it. This proves the union bound without assuming disjointness
of the four separate slot families. -/
theorem first_bad_union_subset (L : GridLattice) (B : Fin 4 → Finset GridCell) :
    firstBadCells L (Finset.univ.biUnion B) ⊆
      Finset.univ.biUnion (fun j => firstBadCells L (B j)) := by
  classical
  intro I hI
  have hi := (first_bad_mem L (Finset.univ.biUnion B) I).mp hI
  obtain ⟨j, hj, hIj⟩ := Finset.mem_biUnion.mp hi.1
  refine Finset.mem_biUnion.mpr ⟨j, hj, (first_bad_mem L (B j) I).mpr ⟨hIj, ?_⟩⟩
  rintro ⟨J, hJ, hlt, hsub⟩
  exact hi.2 ⟨J, Finset.mem_biUnion.mpr ⟨j, hj, hJ⟩, hlt, hsub⟩

/-- The paper's first-stop quarter packing for all four slots, derived
from the mass tests rather than postulating the quarter bound. -/
theorem first_bad_four_slot_packing (L : GridLattice) (R : GridCell)
    (B : Fin 4 → Finset GridCell) (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hsub : ∀ j I, I ∈ B j → cellInterval L I ⊆ cellInterval L R)
    (hm0 : ∀ j, m j ≠ 0) (hmfin : ∀ j, m j ≠ ⊤)
    (hroot : ∀ j, (∫⁻ x in cellInterval L R, g j x) = m j * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ j I, I ∈ B j → 16*m j*ENNReal.ofReal (L.scale I.1) ≤
      ∫⁻ x in cellInterval L I, g j x) :
    (∑ I ∈ firstBadCells L (Finset.univ.biUnion B), ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1)/4 := by
  classical
  calc
    _ ≤ ∑ I ∈ Finset.univ.biUnion (fun j => firstBadCells L (B j)),
          ENNReal.ofReal (L.scale I.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (first_bad_union_subset L B) (fun _ _ _ => zero_le)
    _ ≤ _ := four_slot_stop_packing L R (fun j => firstBadCells L (B j))
      (fun j => first_bad_one_slot_packing L R (B j) (g j) (hsub j) (m j)
        (hm0 j) (hmfin j) (hroot j) (hbad j))

/-- Construct the marked cells from the four mass tests. Restrict
marks to strict descendants within the supplied finite rooted tree. -/
def outerBadByMass (L : GridLattice) (R : GridCell) (T : Finset GridCell)
    (g : ℝ → ℝ≥0∞) (m : ℝ≥0∞) : Finset GridCell := by
  classical
  exact T.filter (fun I => R.1 < I.1 ∧ cellInterval L I ⊆ cellInterval L R ∧
    16*m*ENNReal.ofReal (L.scale I.1) < ∫⁻ x in cellInterval L I, g x)

def outerFirstStops (L : GridLattice) (R : GridCell) (T : Finset GridCell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞) : Finset GridCell :=
  firstBadCells L (Finset.univ.biUnion (fun j => outerBadByMass L R T (g j) (m j)))

/-- No retained strict descendant exceeds any of the four thresholds. -/
theorem outer_retained_mass (L : GridLattice) (R I : GridCell) (T : Finset GridCell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hI : I ∈ T) (hd : R.1 < I.1) (hsub : cellInterval L I ⊆ cellInterval L R)
    (hkeep : ¬ ∃ J ∈ outerFirstStops L R T g m, cellInterval L I ⊆ cellInterval L J) :
    ∀ j, (∫⁻ x in cellInterval L I, g j x) ≤ 16*m j*ENNReal.ofReal (L.scale I.1) := by
  classical
  intro j
  by_contra h
  have hb : I ∈ outerBadByMass L R T (g j) (m j) := by
    unfold outerBadByMass
    exact Finset.mem_filter.mpr ⟨hI, hd, hsub, lt_of_not_ge h⟩
  have hm : I ∈ Finset.univ.biUnion (fun j => outerBadByMass L R T (g j) (m j)) :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hb⟩
  exact hkeep (first_bad_covers L _ I hm)

/-- The first stops selected by the mass algorithm cost at most a
quarter of the root, for finite positive root averages in all slots. -/
theorem outer_first_stop_packing (L : GridLattice) (R : GridCell) (T : Finset GridCell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hm0 : ∀ j, m j ≠ 0) (hmfin : ∀ j, m j ≠ ⊤)
    (hroot : ∀ j, (∫⁻ x in cellInterval L R, g j x) = m j*ENNReal.ofReal (L.scale R.1)) :
    (∑ I ∈ outerFirstStops L R T g m, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1)/4 := by
  classical
  unfold outerFirstStops
  apply first_bad_four_slot_packing L R _ g m _ hm0 hmfin hroot
  · intro j I hI
    exact (Finset.mem_filter.mp hI).2.2.2.le
  · intro j I hI
    exact (Finset.mem_filter.mp hI).2.2.1

end TrilinearHilbert.Native

end

/-!
# Outer sparse

The measurable good sets and the maximal integral charging
argument of Lemma 2.4.

## Main declarations

* Definitions: `stoppedUnion`, `outerGoodSet`.
* Results: `stopped_union_volume`, `outer_good_volume`, `outer_sparse_charge`, `outer_good_pairwise`, `outer_sparse_charge_unscaled`, `outer_charge_from_stops`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

def stoppedUnion (L : GridLattice) (B : Finset GridCell) : Set ℝ :=
  ⋃ I ∈ B, cellInterval L I

def outerGoodSet (L : GridLattice) (R : GridCell) (B : Finset GridCell) : Set ℝ :=
  cellInterval L R \ stoppedUnion L B

theorem stopped_union_measurable (L : GridLattice) (B : Finset GridCell) :
    MeasurableSet (stoppedUnion L B) := by
  classical
  unfold stoppedUnion
  exact Finset.measurableSet_biUnion B (fun I _ => measurableSet_Ico)

theorem outer_good_measurable (L : GridLattice) (R : GridCell) (B : Finset GridCell) :
    MeasurableSet (outerGoodSet L R B) :=
  measurableSet_Ico.diff (stopped_union_measurable L B)

theorem stopped_union_volume (L : GridLattice) (B : Finset GridCell)
    (hd : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L)) :
    volume (stoppedUnion L B) = ∑ I ∈ B, ENNReal.ofReal (L.scale I.1) := by
  classical
  have h : (∫⁻ _x in ⋃ I ∈ B, cellInterval L I, (1 : ℝ≥0∞)) =
      ∑ I ∈ B, ∫⁻ _x in cellInterval L I, (1 : ℝ≥0∞) := by
    rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  simpa [stoppedUnion, setLIntegral_const, cell_volume] using h

/-- A root loses at most one quarter of its length to its disjoint
first stops. Prove the three-quarter lower bound on the good set. -/
theorem outer_good_volume (L : GridLattice) (R : GridCell) (B : Finset GridCell)
    (hd : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L))
    (hs : ∀ I ∈ B, cellInterval L I ⊆ cellInterval L R)
    (hpack : (∑ I ∈ B, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1)/4) :
    (3/4 : ℝ≥0∞) * ENNReal.ofReal (L.scale R.1) ≤ volume (outerGoodSet L R B) := by
  let U := stoppedUnion L B
  let E := outerGoodSet L R B
  let r := ENNReal.ofReal (L.scale R.1)
  have hU : U ⊆ cellInterval L R := Set.iUnion₂_subset hs
  have hE : E ⊆ cellInterval L R := Set.diff_subset
  have hUE : E ∪ U = cellInterval L R := by
    change (cellInterval L R \ U) ∪ U = cellInterval L R
    exact Set.diff_union_of_subset hU
  have huf : volume U ≤ r/4 := by
    change volume (stoppedUnion L B) ≤ _
    rw [stopped_union_volume L B hd]
    exact hpack
  have hefin : volume E ≠ ⊤ := ne_of_lt ((measure_mono hE).trans_lt (by rw [cell_volume]; exact ENNReal.ofReal_lt_top))
  have hufin : volume U ≠ ⊤ := ne_of_lt ((measure_mono hU).trans_lt (by rw [cell_volume]; exact ENNReal.ofReal_lt_top))
  have hrfin : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h : r ≤ volume E + volume U := by
    calc
      r = volume (E ∪ U) := by rw [hUE, cell_volume]
      _ ≤ _ := measure_union_le E U
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hefin,hufin⟩) h
  rw [ENNReal.toReal_add hefin hufin] at ht
  have hfour : r / 4 ≠ ⊤ := by
    apply ne_of_lt
    calc
      r / 4 ≤ r := by
        rw [ENNReal.div_eq_inv_mul]
        exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr (by norm_num))
      _ < ⊤ := lt_top_iff_ne_top.mpr hrfin
  have hu := ENNReal.toReal_mono hfour huf
  rw [ENNReal.toReal_div] at hu
  norm_num at hu
  have hreal : (3/4 : ℝ)*r.toReal ≤ (volume E).toReal := by linarith
  change (3/4 : ℝ≥0∞)*r ≤ volume E
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hrfin) hefin).mp
  rw [ENNReal.toReal_mul]
  norm_num <;> exact hreal

/-- Charge the normalized sizes at roots to disjoint measurable good
sets, using the uncentered maximal operator of the paper. -/
theorem outer_sparse_charge (L : GridLattice) (R : Finset GridCell)
    (E : GridCell → Set ℝ) (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ)
    (hf : CompactInputs q f)
    (hsub : ∀ I ∈ R, E I ⊆ cellInterval L I)
    (hmeas : ∀ I ∈ R, MeasurableSet (E I))
    (hdis : Set.PairwiseDisjoint (R : Set GridCell) E)
    (hsize : ∀ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) ≤ volume (E I)) :
    (∑ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) *
      ∏ j, cellNorm L I (ENNReal.ofReal q) (f j)) ≤ cellMaximalIntegral q f := by
  classical
  unfold cellMaximalIntegral
  calc
    _ ≤ ∑ I ∈ R, ∫⁻ x in E I, ∏ j, cellMaximal q (f j) x := by
      apply Finset.sum_le_sum
      intro I hI
      let a := ∏ j, cellNorm L I (ENNReal.ofReal q) (f j)
      calc
        _ ≤ volume (E I)*a := _root_.mul_le_mul_left (hsize I hI) a
        _ = ∫⁻ _x in E I, a := by rw [setLIntegral_const, mul_comm]
        _ ≤ _ := by
          apply setLIntegral_mono' (hmeas I hI)
          intro x hx
          exact Finset.prod_le_prod fun j _ => local_norm_le_Mq L I hq (hsub I hI hx) (f j) (hf j).2
    _ = ∫⁻ x in ⋃ I ∈ R, E I, ∏ j, cellMaximal q (f j) x := by
      rw [lintegral_biUnion_finset hdis hmeas]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem outer_good_pairwise (L : GridLattice) (R : Finset GridCell)
    (B : GridCell → Finset GridCell)
    (hdesc : ∀ I ∈ R, ∀ J ∈ R, I.1 < J.1 → cellInterval L J ⊆ cellInterval L I →
      cellInterval L J ⊆ stoppedUnion L (B I)) :
    Set.PairwiseDisjoint (R : Set GridCell) (fun I => outerGoodSet L I (B I)) := by
  intro I hI J hJ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : x ∈ cellInterval L I := hx.1
  have hy' : x ∈ cellInterval L J := hy.1
  rcases lt_trichotomy I.1 J.1 with h | h | h
  · exact hx.2 (hdesc I hI J hJ h (cell_subset_of_overlap L J I h.le ⟨x,hy',hx'⟩) hy')
  · exact (Set.disjoint_left.mp (cell_disjoint L I J h hne)) hx' hy'
  · exact hy.2 (hdesc J hJ I hI h (cell_subset_of_overlap L I J h.le ⟨x,hx',hy'⟩) hx')

/-- Recover the paper's exact factor 4/3 from the scaled charging bound. -/
theorem outer_sparse_charge_unscaled (L : GridLattice) (R : Finset GridCell)
    (E : GridCell → Set ℝ) (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ)
    (hf : CompactInputs q f)
    (hsub : ∀ I ∈ R, E I ⊆ cellInterval L I)
    (hmeas : ∀ I ∈ R, MeasurableSet (E I))
    (hdis : Set.PairwiseDisjoint (R : Set GridCell) E)
    (hsize : ∀ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) ≤ volume (E I)) :
    (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
      ∏ j, cellNorm L I (ENNReal.ofReal q) (f j)) ≤ (4/3 : ℝ≥0∞)*cellMaximalIntegral q f := by
  have h := outer_sparse_charge L R E q hq f hf hsub hmeas hdis hsize
  -- The outer multiplier cancels the positive factor, even if a sum is infinite.
  have hc : (4/3 : ℝ≥0∞)*(3/4) = 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc
    _ = (4/3 : ℝ≥0∞) * ((3/4 : ℝ≥0∞) *
      (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
        ∏ j, cellNorm L I (ENNReal.ofReal q) (f j))) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := by
      apply _root_.mul_le_mul_right _ _
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using h

/-- The geometric and measure-theoretic part of the outer stopping
argument, using stopped families and the first-stop packing. -/
theorem outer_charge_from_stops (L : GridLattice) (R : Finset GridCell)
    (B : GridCell → Finset GridCell) (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f)
    (hsub : ∀ I ∈ R, ∀ J ∈ B I, cellInterval L J ⊆ cellInterval L I)
    (hdis : ∀ I ∈ R, Set.PairwiseDisjoint (B I : Set GridCell) (cellInterval L))
    (hpack : ∀ I ∈ R, (∑ J ∈ B I, ENNReal.ofReal (L.scale J.1)) ≤ ENNReal.ofReal (L.scale I.1)/4)
    (hdesc : ∀ I ∈ R, ∀ J ∈ R, I.1 < J.1 → cellInterval L J ⊆ cellInterval L I →
      cellInterval L J ⊆ stoppedUnion L (B I)) :
    (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
      ∏ j, cellNorm L I (ENNReal.ofReal q) (f j)) ≤ (4/3 : ℝ≥0∞)*cellMaximalIntegral q f := by
  apply outer_sparse_charge_unscaled L R (fun I => outerGoodSet L I (B I)) q hq f hf
  · exact fun _ _ => Set.diff_subset
  · exact fun I _ => outer_good_measurable L I (B I)
  · exact outer_good_pairwise L R B hdesc
  · exact fun I hI => outer_good_volume L I (B I) (hdis I hI) (hsub I hI) (hpack I hI)

end TrilinearHilbert.Native

end

/-!
# Outer normalization

Lemma 2.4, pp. 4–5: q-averages, zero-root case and simultaneous
normalization by 16^(1/q) a_j.

## Main declarations

* Definitions: `outerLength`, `outerDensity`, `outerAverage`, `outerDivisor`, `OuterNormalizedAt`.
* Results: `outer_average_zero_descendant`, `outer_zero_root_sum`, `outer_norm_of_mass_le`, `outer_divisor_finite`, `outer_divisor_ne_zero`, `outer_normalized_segment`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

abbrev outerLength (L : GridLattice) (I : GridCell) : ℝ≥0∞ :=
  ENNReal.ofReal (L.scale I.1)

def outerDensity (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow ‖f x‖ q)

def outerAverage (L : GridLattice) (I : GridCell) (q : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (outerLength L I)⁻¹ * ∫⁻ x in cellInterval L I, outerDensity q f x

theorem outer_length_ne_zero (L : GridLattice) (I : GridCell) : outerLength L I ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne'

theorem outer_average_mass (L : GridLattice) (I : GridCell) (q : ℝ) (f : ℝ → ℂ) :
    (∫⁻ x in cellInterval L I, outerDensity q f x) = outerAverage L I q f * outerLength L I := by
  unfold outerAverage
  rw [mul_right_comm, ENNReal.inv_mul_cancel (outer_length_ne_zero L I) ENNReal.ofReal_ne_top, one_mul]

theorem outer_norm_average (L : GridLattice) (I : GridCell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) :
    cellNorm L I (ENNReal.ofReal q) f = (outerAverage L I q f) ^ q⁻¹ := by
  unfold cellNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top (cell_memLp L I hf).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq.le, lintegral_smul_measure, smul_eq_mul]
  have he (x : ℝ) : ‖f x‖ₑ ^ q = outerDensity q f x := by
    unfold outerDensity
    change ‖f x‖ₑ ^ q = ENNReal.ofReal (‖f x‖ ^ q)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  simp_rw [he]
  rw [one_div]
  rfl

theorem outer_average_finite (L : GridLattice) (I : GridCell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) : outerAverage L I q f ≠ ⊤ := by
  have h := (cell_memLp L I hf).eLpNorm_lt_top
  change cellNorm L I (ENNReal.ofReal q) f < ⊤ at h
  rw [outer_norm_average L I q hq f hf] at h
  exact ((ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).mp h).ne

theorem outer_average_zero_descendant (L : GridLattice) (I R : GridCell) (q : ℝ)
    (f : ℝ → ℂ) (hs : cellInterval L I ⊆ cellInterval L R)
    (hz : outerAverage L R q f = 0) : outerAverage L I q f = 0 := by
  have hr := outer_average_mass L R q f
  rw [hz, zero_mul] at hr
  have h : (∫⁻ x in cellInterval L I, outerDensity q f x) ≤
      ∫⁻ x in cellInterval L R, outerDensity q f x :=
    lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl
  rw [hr] at h
  simp [outerAverage, le_antisymm h zero_le]

theorem outer_zero_root_sum (L : GridLattice) (R : GridCell) (S : Finset GridCell)
    (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f)
    (hs : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L R)
    (j : Fin 4) (hz : outerAverage L R q (f j) = 0) : localFormSum L S w f = 0 := by
  unfold localFormSum
  apply Finset.sum_eq_zero
  intro I hI
  have hj := outer_average_zero_descendant L I R q (f j) (hs I hI) hz
  have hn : cellNorm L I (ENNReal.ofReal q) (f j) = 0 := by
    rw [outer_norm_average L I q (by linarith) (f j) (hf j).2, hj,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < q⁻¹)]
  have hp : (∏ i : Fin 4, cellNorm L I (ENNReal.ofReal q) (f i)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) hn
  have h := local_q_bound c0 C0 q hc hq L I (w I) f (hw I hI) (fun i => (hf i).2)
  rw [hp, mul_zero] at h
  rw [le_antisymm h zero_le, mul_zero]

/-- Exact mass-to-norm conversion of the retained-cell threshold. -/
theorem outer_norm_of_mass_le (L : GridLattice) (R I : GridCell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume)
    (h : (∫⁻ x in cellInterval L I, outerDensity q f x) ≤
      16 * outerAverage L R q f * outerLength L I) :
    cellNorm L I (ENNReal.ofReal q) f ≤
      (16 : ℝ≥0∞)^q⁻¹ * cellNorm L R (ENNReal.ofReal q) f := by
  have ha : outerAverage L I q f ≤ 16 * outerAverage L R q f := by
    rw [outer_average_mass L I q f] at h
    refine (ENNReal.mul_le_mul_iff_right (outer_length_ne_zero L I) ENNReal.ofReal_ne_top).mp ?_
    rw [mul_comm (outerLength L I), mul_comm (outerLength L I)]
    exact h
  rw [outer_norm_average L I q hq f hf, outer_norm_average L R q hq f hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le)]
  exact ENNReal.rpow_le_rpow ha (inv_nonneg.mpr hq.le)

/-- Normalizing divisor in the manuscript, as a positive finite extended real. -/
def outerDivisor (L : GridLattice) (R : GridCell) (q : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (16 : ℝ≥0∞)^q⁻¹ * cellNorm L R (ENNReal.ofReal q) f

theorem outer_divisor_finite (L : GridLattice) (R : GridCell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) : outerDivisor L R q f ≠ ⊤ := by
  apply ne_of_lt
  unfold outerDivisor
  apply ENNReal.mul_lt_top
  · exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).2 (by norm_num)
  · exact (cell_memLp L R hf).eLpNorm_lt_top

theorem outer_divisor_ne_zero (L : GridLattice) (R : GridCell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hz : outerAverage L R q f ≠ 0) : outerDivisor L R q f ≠ 0 := by
  unfold outerDivisor
  rw [outer_norm_average L R q hq f hf]
  apply mul_ne_zero
  · exact fun h => absurd ((ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.mpr hq)).mp h) (by norm_num)
  · exact fun h => absurd ((ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.mpr hq)).mp h) hz

/-- Proposition 2.3 at a fixed choice of q, c, A, with exactly its
original rooted-tree and summation-subset quantifiers. -/
def OuterNormalizedAt (c0 C0 q : ℝ) (c A : ℝ≥0∞) (N : ℕ) : Prop :=
  ∀ (L : GridLattice) (T S : Finset GridCell) (R : GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    GridRootedTree L T R → S ⊆ T → CellDepthRange S N →
    (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
    (∀ j, AEStronglyMeasurable (f j) volume) →
    (∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
    localFormSum L S w f ≤ (A + c * localFormConstant c0 C0 q N) * outerLength L R

/-- Apply Proposition 2.3 on one retained segment. -/
theorem outer_normalized_segment (L : GridLattice) (T S : Finset GridCell) (R : GridCell)
    (c0 C0 q : ℝ) (hq : 0 < q) (c A : ℝ≥0∞) (N : ℕ)
    (hp : OuterNormalizedAt c0 C0 q c A N)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hT : GridRootedTree L T R) (hS : S ⊆ T) (hd : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f)
    (hz : ∀ j, outerAverage L R q (f j) ≠ 0)
    (hkeep : ∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (f j) ≤ outerDivisor L R q (f j)) :
    localFormSum L S w f ≤
      ((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * localFormConstant c0 C0 q N) *
        (outerLength L R * ∏ j, cellNorm L R (ENNReal.ofReal q) (f j)) := by
  let d := fun j : Fin 4 => outerDivisor L R q (f j)
  have hd0 (j : Fin 4) : d j ≠ 0 := outer_divisor_ne_zero L R q hq _ (hf j).2 (hz j)
  have hdf (j : Fin 4) : d j ≠ ⊤ := outer_divisor_finite L R q hq _ (hf j).2
  let a := fun j : Fin 4 => ((d j).toReal : ℂ)
  have ha (j : Fin 4) : ‖a j‖ₑ = d j := by
    simp [a, ← ofReal_norm, Complex.norm_real, abs_of_nonneg ENNReal.toReal_nonneg, hdf j]
  have ha0 (j : Fin 4) : a j ≠ 0 := by
    intro h
    have hh := ha j
    rw [h, enorm_zero] at hh
    exact hd0 j hh.symm
  let g := fun (j : Fin 4) (x : ℝ) => (a j)⁻¹ * f j x
  have hg (j : Fin 4) : AEStronglyMeasurable (g j) volume := (hf j).2.aestronglyMeasurable.const_mul _
  have hn (I : GridCell) (hI : I ∈ T) (j : Fin 4) : cellNorm L I (ENNReal.ofReal q) (g j) ≤ 1 := by
    unfold cellNorm
    change eLpNorm (fun x => (a j)⁻¹ * f j x) _ _ ≤ 1
    have hs : eLpNorm (fun x => (a j)⁻¹ * f j x) (ENNReal.ofReal q) (cellMeasure L I) =
        ‖(a j)⁻¹‖ₑ * eLpNorm (f j) (ENNReal.ofReal q) (cellMeasure L I) :=
      eLpNorm_const_smul (a j)⁻¹ (f j) _ _
    rw [hs, enorm_inv (ha0 j), ha]
    change (d j)⁻¹ * cellNorm L I (ENNReal.ofReal q) (f j) ≤ 1
    exact (_root_.mul_le_mul_right (hkeep I hI j) _).trans_eq (ENNReal.inv_mul_cancel (hd0 j) (hdf j))
  have h := hp L T S R w g hT hS hd hw hg hn
  have hf_eq : f = fun j x => a j * g j x := by
    funext j x
    simp [g, ← mul_assoc, ha0 j]
  have hscale (I : GridCell) : ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ =
      (∏ j, d j) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) g‖ := by
    conv_lhs => rw [hf_eq]
    rw [local_form_scale]
    simp only [ofReal_norm, enorm_mul]
    have he : ‖∏ j, a j‖ₑ = ∏ j, ‖a j‖ₑ := by
      first
      | exact enorm_prod _ _
      | simp [Fin.prod_univ_succ, enorm_mul]
    rw [he]
    simp_rw [ha]
  have hprod : (∏ j, d j) = ((16 : ℝ≥0∞)^q⁻¹)^4 *
      ∏ j, cellNorm L R (ENNReal.ofReal q) (f j) := by
    simp [d, outerDivisor, Finset.prod_mul_distrib]
  calc
    localFormSum L S w f = (∏ j, d j) * localFormSum L S w g := by
      unfold localFormSum
      simp_rw [hscale, Finset.mul_sum, mul_left_comm]
    _ ≤ (∏ j, d j) * ((A + c * localFormConstant c0 C0 q N) * outerLength L R) := _root_.mul_le_mul_right h _
    _ = _ := by rw [hprod]; ac_rfl

end TrilinearHilbert.Native

end

/-!
# Outer recursion

First-stop subtrees and recursive summation in Lemma 2.4. Induction on the number of available dyadic cells
implements the paper's
restarts. Good sets are charged inside the current root so the same
integral is never charged twice.

## Main declarations

* Definitions: `outerSubtree`, `outerRetained`.
* Results: `outer_stop_member`, `outer_subtree_card_lt`, `outer_sum_split`, `outer_charge_one_good`, `outer_integral_split`, `outer_root_bound`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

theorem scale_lt_of_depth_lt (L : GridLattice) {d e : ℤ} (h : d < e) : L.scale e < L.scale d := by
  have hs (n : ℤ) : L.scale (n+1) < L.scale n := by
    rw [L.half_scale]; linarith [L.scale_pos n]
  have ha : ∀ k : ℕ, L.scale (d + (k : ℤ)) ≤ L.scale d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hs (d+(k:ℤ))
      push_cast
      rw [← add_assoc]
      exact hh.le.trans ih
  let k := (e-d-1).toNat
  have he : e = d + (k : ℤ) + 1 := by dsimp [k]; omega
  rw [he]
  exact (hs _).trans_le (ha k)

theorem depth_le_of_cell_subset (L : GridLattice) (I J : GridCell)
    (h : cellInterval L I ⊆ cellInterval L J) : J.1 ≤ I.1 := by
  by_contra hn
  have ht := scale_lt_of_depth_lt L (lt_of_not_ge hn)
  have hm := measure_mono (μ := (volume : Measure ℝ)) h
  rw [cell_volume, cell_volume] at hm
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (L.scale_pos I.1).le, ENNReal.toReal_ofReal (L.scale_pos J.1).le] at hr
  exact (not_lt_of_ge hr) ht

theorem cell_nonempty (L : GridLattice) (I : GridCell) : (cellInterval L I).Nonempty :=
  ⟨cellLeft L I, le_rfl, lt_add_of_pos_right _ (L.scale_pos I.1)⟩

theorem cell_eq_of_subset_same_depth (L : GridLattice) (I J : GridCell)
    (hd : I.1 = J.1) (hs : cellInterval L I ⊆ cellInterval L J) : I = J := by
  by_contra hn
  obtain ⟨x,hx⟩ := cell_nonempty L I
  exact (Set.disjoint_left.mp (cell_disjoint L I J hd hn)) hx (hs hx)

/-- Descendant subtree with the stopped cell as its root. -/
def outerSubtree (L : GridLattice) (T : Finset GridCell) (J : GridCell) : Finset GridCell := by
  classical
  exact T.filter (fun I => cellInterval L I ⊆ cellInterval L J)

def outerRetained (L : GridLattice) (T B : Finset GridCell) : Finset GridCell := by
  classical
  exact T.filter (fun I => ¬ ∃ J ∈ B, cellInterval L I ⊆ cellInterval L J)

theorem outer_subtree_rooted (L : GridLattice) (T : Finset GridCell) (R J : GridCell)
    (hT : GridRootedTree L T R) (hJ : J ∈ T) : GridRootedTree L (outerSubtree L T J) J := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨hJ, Set.Subset.rfl⟩, ?_, ?_⟩
  · intro I hI
    exact (Finset.mem_filter.mp hI).2
  · intro I hI K hIK hKJ
    exact Finset.mem_filter.mpr ⟨hT.2.2 I (Finset.mem_filter.mp hI).1 K hIK
      (hKJ.trans (hT.2.1 J hJ)), hKJ⟩

theorem outer_retained_rooted (L : GridLattice) (T B : Finset GridCell) (R : GridCell)
    (hT : GridRootedTree L T R)
    (hB : ∀ J ∈ B, R.1 < J.1) : GridRootedTree L (outerRetained L T B) R := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨hT.1, ?_⟩, ?_, ?_⟩
  · rintro ⟨J,hJ,hs⟩
    exact (not_lt_of_ge (depth_le_of_cell_subset L R J hs)) (hB J hJ)
  · intro I hI
    exact hT.2.1 I (Finset.mem_filter.mp hI).1
  · intro I hI K hIK hKR
    have hi := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨hT.2.2 I hi.1 K hIK hKR, ?_⟩
    rintro ⟨J,hJ,hKJ⟩
    exact hi.2 ⟨J,hJ,hIK.trans hKJ⟩

theorem outer_stop_member (L : GridLattice) (T : Finset GridCell) (R : GridCell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞) (J : GridCell)
    (hJ : J ∈ outerFirstStops L R T g m) :
    J ∈ T ∧ R.1 < J.1 ∧ cellInterval L J ⊆ cellInterval L R := by
  classical
  have hj := (first_bad_mem L _ J).mp hJ
  obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp hj.1
  exact ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.1,
    (Finset.mem_filter.mp hh).2.2.1⟩

theorem outer_subtree_card_lt (L : GridLattice) (T : Finset GridCell) (R J : GridCell)
    (hR : R ∈ T) (hd : R.1 < J.1) : (outerSubtree L T J).card < T.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hr : R ∈ outerSubtree L T J := he.symm ▸ hR
  exact (not_lt_of_ge (depth_le_of_cell_subset L R J (Finset.mem_filter.mp hr).2)) hd

theorem outer_sum_split (L : GridLattice) (S B : Finset GridCell)
    (hB : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L)) (a : GridCell → ℝ≥0∞) :
    (∑ I ∈ S, a I) = (∑ I ∈ outerRetained L S B, a I) +
      ∑ J ∈ B, ∑ I ∈ outerSubtree L S J, a I := by
  classical
  let F := fun J => outerSubtree L S J
  have hdis : (B : Set GridCell).PairwiseDisjoint F := by
    intro J hJ K hK hne
    apply Finset.disjoint_left.mpr
    intro I hi hk
    obtain ⟨x,hx⟩ := cell_nonempty L I
    exact (Set.disjoint_left.mp (hB hJ hK hne)) ((Finset.mem_filter.mp hi).2 hx)
      ((Finset.mem_filter.mp hk).2 hx)
  have hu : B.biUnion F ⊆ S := by
    intro I hi
    obtain ⟨J,_,hI⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hI).1
  have he : outerRetained L S B = S \ B.biUnion F := by
    ext I
    simp [outerRetained, F, outerSubtree, and_assoc]
    intro hI
    simp [hI]
  rw [he, ← Finset.sum_biUnion hdis]
  exact (Finset.sum_sdiff hu).symm

/-- This permits recursion on disjoint stopped subtrees. -/
theorem outer_charge_one_good (L : GridLattice) (R : GridCell) (B : Finset GridCell)
    (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f)
    (hB : ∀ J ∈ B, cellInterval L J ⊆ cellInterval L R)
    (hdis : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L))
    (hpack : (∑ J ∈ B, outerLength L J) ≤ outerLength L R / 4) :
    outerLength L R * ∏ j, cellNorm L R (ENNReal.ofReal q) (f j) ≤
      (4/3 : ℝ≥0∞) * ∫⁻ x in outerGoodSet L R B, ∏ j, cellMaximal q (f j) x := by
  let a := ∏ j, cellNorm L R (ENNReal.ofReal q) (f j)
  have hs := outer_good_volume L R B hdis hB hpack
  have h : (3/4 : ℝ≥0∞) * outerLength L R * a ≤
      ∫⁻ x in outerGoodSet L R B, ∏ j, cellMaximal q (f j) x := by
    calc
      _ ≤ volume (outerGoodSet L R B)*a := _root_.mul_le_mul_left hs a
      _ = ∫⁻ _x in outerGoodSet L R B, a := by rw [setLIntegral_const, mul_comm]
      _ ≤ _ := by
        apply setLIntegral_mono' (outer_good_measurable L R B)
        intro x hx
        exact Finset.prod_le_prod fun j _ => local_norm_le_Mq L R hq hx.1 (f j) (hf j).2
  have hc : (4/3 : ℝ≥0∞)*(3/4) = 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc
    _ = (4/3 : ℝ≥0∞)*((3/4 : ℝ≥0∞)*outerLength L R*a) := by
      rw [← mul_assoc, ← mul_assoc, hc, one_mul]
    _ ≤ _ := _root_.mul_le_mul_right h _

/-- The root integral is partitioned into its good set and the stopped
intervals. This is the measure counterpart of outer_sum_split. -/
theorem outer_integral_split (L : GridLattice) (R : GridCell) (B : Finset GridCell)
    (hB : ∀ J ∈ B, cellInterval L J ⊆ cellInterval L R)
    (hdis : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L)) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in cellInterval L R, g x) = (∫⁻ x in outerGoodSet L R B, g x) +
      ∑ J ∈ B, ∫⁻ x in cellInterval L J, g x := by
  have hu : stoppedUnion L B ⊆ cellInterval L R := Set.iUnion₂_subset hB
  have he : outerGoodSet L R B ∪ stoppedUnion L B = cellInterval L R := Set.diff_union_of_subset hu
  have hd : Disjoint (outerGoodSet L R B) (stoppedUnion L B) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 hy
  have hsplit : (∫⁻ x in outerGoodSet L R B ∪ stoppedUnion L B, g x) =
      (∫⁻ x in outerGoodSet L R B, g x) + ∫⁻ x in stoppedUnion L B, g x := by
    exact lintegral_union (stopped_union_measurable L B) hd
  rw [← he, hsplit]
  congr 1
  unfold stoppedUnion
  exact lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico) _

/-- No additional normalized-segment or packing
estimate is an input. The good-set charging is local to each root. -/
theorem outer_root_bound (L : GridLattice) (T S : Finset GridCell) (R : GridCell)
    (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (c A : ℝ≥0∞) (N : ℕ)
    (hA : A < ⊤) (hcfin : c < ⊤) (hp : OuterNormalizedAt c0 C0 q c A N)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hT : GridRootedTree L T R) (hS : S ⊆ T) (hd : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hf : CompactInputs q f) :
    localFormSum L S w f ≤
      (((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * localFormConstant c0 C0 q N) * (4/3)) *
        ∫⁻ x in cellInterval L R, ∏ j, cellMaximal q (f j) x := by
  classical
  let K := ((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * localFormConstant c0 C0 q N)
  let g := fun j : Fin 4 => outerDensity q (f j)
  let m := fun (R : GridCell) (j : Fin 4) => outerAverage L R q (f j)
  have hmain : ∀ n : ℕ, ∀ (T S : Finset GridCell) (R : GridCell), T.card = n →
      GridRootedTree L T R → S ⊆ T → CellDepthRange S N →
      (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
      localFormSum L S w f ≤ (K * (4/3)) * ∫⁻ x in cellInterval L R, ∏ j, cellMaximal q (f j) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T S R hn hT hS hd hw
      by_cases hz : ∀ j, m R j ≠ 0
      swap
      · push_neg at hz
        obtain ⟨j,hj⟩ := hz
        rw [outer_zero_root_sum L R S c0 C0 q hc hq w f hw hf (fun I hI => hT.2.1 I (hS hI)) j hj]
        exact zero_le
      let B := outerFirstStops L R T g (m R)
      have hB (J : GridCell) (hJ : J ∈ B) := outer_stop_member L T R g (m R) J hJ
      have hdis : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L) := first_bad_disjoint L _
      have hpack := outer_first_stop_packing L R T g (m R) hz
        (fun j => outer_average_finite L R q (by linarith) _ (hf j).2)
        (fun j => outer_average_mass L R q (f j))
      have hTr := outer_retained_rooted L T B R hT (fun J hJ => (hB J hJ).2.1)
      let Sr := outerRetained L S B
      have hSr : Sr ⊆ outerRetained L T B := by
        intro I hi
        exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      have hdsub (U : Finset GridCell) (hu : U ⊆ S) : CellDepthRange U N := by
        obtain ⟨d,hh⟩ := hd
        exact ⟨d,fun I hi => hh I (hu hi)⟩
      have hkeep : ∀ I ∈ outerRetained L T B, ∀ j,
          cellNorm L I (ENNReal.ofReal q) (f j) ≤ outerDivisor L R q (f j) := by
        intro I hi j
        have hI := Finset.mem_filter.mp hi
        have hsub := hT.2.1 I hI.1
        have hdepth := depth_le_of_cell_subset L I R hsub
        apply outer_norm_of_mass_le L R I q (by linarith) _ (hf j).2
        by_cases he : R.1 = I.1
        · have hIR := cell_eq_of_subset_same_depth L I R he.symm hsub
          subst I
          rw [outer_average_mass L R q (f j)]
          exact _root_.mul_le_mul_left (by
            simpa using _root_.mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 16 by norm_num) (m R j)) _
        · exact outer_retained_mass L R I T g (m R) hI.1 (lt_of_le_of_ne hdepth he) hsub hI.2 j
      have hs := outer_normalized_segment L (outerRetained L T B) Sr R c0 C0 q (by linarith) c A N hp w f
        hTr hSr (hdsub Sr (Finset.filter_subset _ _))
        (fun I hi => hw I (Finset.mem_filter.mp hi).1) hf hz hkeep
      have hcharge := outer_charge_one_good L R B q (by linarith) f hf (fun J hJ => (hB J hJ).2.2) hdis hpack
      have hret : localFormSum L Sr w f ≤ (K*(4/3)) * ∫⁻ x in outerGoodSet L R B, ∏ j, cellMaximal q (f j) x := by
        exact hs.trans (by rw [mul_assoc K (4/3)]; exact _root_.mul_le_mul_right hcharge K)
      have hchild (J : GridCell) (hJ : J ∈ B) :
          localFormSum L (outerSubtree L S J) w f ≤ (K*(4/3)) * ∫⁻ x in cellInterval L J, ∏ j, cellMaximal q (f j) x := by
        have hj := hB J hJ
        have hlt := outer_subtree_card_lt L T R J hT.1 hj.2.1
        rw [hn] at hlt
        apply ih _ hlt (outerSubtree L T J) (outerSubtree L S J) J rfl
          (outer_subtree_rooted L T R J hT hj.1)
        · intro I hi
          exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
        · exact hdsub _ (Finset.filter_subset _ _)
        · exact fun I hi => hw I (Finset.mem_filter.mp hi).1
      have hsplit := outer_sum_split L S B hdis (fun I => outerLength L I * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖)
      change localFormSum L S w f = localFormSum L Sr w f + ∑ J ∈ B, localFormSum L (outerSubtree L S J) w f at hsplit
      rw [hsplit, outer_integral_split L R B (fun J hJ => (hB J hJ).2.2) hdis, mul_add, Finset.mul_sum]
      exact add_le_add hret (Finset.sum_le_sum hchild)
  exact hmain T.card T S R rfl hT hS hd hw

end TrilinearHilbert.Native

end

/-!
# Lemma 2.4 (p. 5): the absorption argument

Finite collections of cells, and Proposition 2.3 implies Theorem 2.2.

## Main declarations

* Definitions: `outerAncestorAt`, `outerAncestors`, `outerTree`, `outerConstant`.
* Results: `outer_tree_contains`, `outer_constant_finite`, `outer_collection_bound`, `outer_CN_self_bound`, `outer_CN_absorb`, `outer_uniform_of_normalized`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A chosen dyadic ancestor; the default is never used when
forming the ancestor closure below. -/
def outerAncestorAt (L : GridLattice) (I : GridCell) (d : ℤ) : GridCell :=
  if h : d ≤ I.1 then Classical.choose (cell_ancestor_exists L I d h) else I

theorem outer_ancestor_spec (L : GridLattice) (I : GridCell) (d : ℤ) (hd : d ≤ I.1) :
    (outerAncestorAt L I d).1 = d ∧ cellInterval L I ⊆ cellInterval L (outerAncestorAt L I d) := by
  unfold outerAncestorAt
  rw [dif_pos hd]
  exact Classical.choose_spec (cell_ancestor_exists L I d hd)

def outerAncestors (L : GridLattice) (I R : GridCell) : Finset GridCell :=
  (Finset.Icc R.1 I.1).image (outerAncestorAt L I)

theorem outer_ancestors_mem (L : GridLattice) (I R J : GridCell) :
    J ∈ outerAncestors L I R ↔ R.1 ≤ J.1 ∧ cellInterval L I ⊆ cellInterval L J := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd,hJ⟩ := Finset.mem_image.mp h
    have hs := outer_ancestor_spec L I d (Finset.mem_Icc.mp hd).2
    rw [← hJ]
    exact ⟨by rw [hs.1]; exact (Finset.mem_Icc.mp hd).1, hs.2⟩
  · rintro ⟨hd,hs⟩
    have hJI := depth_le_of_cell_subset L I J hs
    have ha := outer_ancestor_spec L I J.1 hJI
    obtain ⟨x,hx⟩ := cell_nonempty L I
    have hsub := cell_subset_of_overlap L (outerAncestorAt L I J.1) J (by rw [ha.1]) ⟨x,ha.2 hx,hs hx⟩
    exact Finset.mem_image.mpr ⟨J.1,Finset.mem_Icc.mpr ⟨hd,hJI⟩,
      cell_eq_of_subset_same_depth L _ J ha.1 hsub⟩

/-- Including R permits the case of an empty summation subset. -/
def outerTree (L : GridLattice) (S : Finset GridCell) (R : GridCell) : Finset GridCell :=
  (insert R S).biUnion (fun I => outerAncestors L I R)

theorem outer_tree_rooted (L : GridLattice) (S : Finset GridCell) (R : GridCell)
    (hs : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L R) : GridRootedTree L (outerTree L S R) R := by
  classical
  have hsub (I : GridCell) (hi : I ∈ insert R S) : cellInterval L I ⊆ cellInterval L R := by
    rcases Finset.mem_insert.mp hi with h | h
    · subst I; exact Set.Subset.rfl
    · exact hs I h
  refine ⟨Finset.mem_biUnion.mpr ⟨R,Finset.mem_insert_self _ _, (outer_ancestors_mem L R R R).mpr ⟨le_rfl,Set.Subset.rfl⟩⟩, ?_, ?_⟩
  · intro J hj
    obtain ⟨I,hi,hIJ⟩ := Finset.mem_biUnion.mp hj
    have h := (outer_ancestors_mem L I R J).mp hIJ
    obtain ⟨x,hx⟩ := cell_nonempty L I
    exact cell_subset_of_overlap L J R h.1 ⟨x,h.2 hx,hsub I hi hx⟩
  · intro J hj K hJK hKR
    obtain ⟨I,hi,hIJ⟩ := Finset.mem_biUnion.mp hj
    have h := (outer_ancestors_mem L I R J).mp hIJ
    exact Finset.mem_biUnion.mpr ⟨I,hi,(outer_ancestors_mem L I R K).mpr
      ⟨depth_le_of_cell_subset L K R hKR,h.2.trans hJK⟩⟩

theorem outer_tree_contains (L : GridLattice) (S : Finset GridCell) (R : GridCell)
    (hs : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L R) : S ⊆ outerTree L S R := by
  classical
  intro I hi
  exact Finset.mem_biUnion.mpr ⟨I,Finset.mem_insert_of_mem hi,(outer_ancestors_mem L I R I).mpr
    ⟨depth_le_of_cell_subset L I R (hs I hi),Set.Subset.rfl⟩⟩

/-- Constant 16^(4/q) times 4/3 in the original outer reduction. -/
def outerConstant (q : ℝ) : ℝ≥0∞ := ((16 : ℝ≥0∞)^q⁻¹)^4 * (4/3)

theorem outer_constant_finite (q : ℝ) (hq : 0 < q) : outerConstant q < ⊤ := by
  unfold outerConstant
  apply ENNReal.mul_lt_top _ (ENNReal.div_lt_top (by norm_num) (by norm_num))
  have hf : (16 : ℝ≥0∞)^q⁻¹ < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).2 (by norm_num)
  first
  | exact ENNReal.pow_lt_top hf
  | exact ENNReal.pow_lt_top hf.ne
  | simpa [pow_succ] using ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf hf) hf) hf

/-- Extend the rooted estimate to any finite collection, using its
maximal cells as disjoint roots. This is equivalent to the paper's
common top depth after filling the unused ancestors. The summation
cells and their original N-depth range are unchanged. -/
theorem outer_collection_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (c A : ℝ≥0∞) (N : ℕ) (hA : A < ⊤) (hcf : c < ⊤)
    (hp : OuterNormalizedAt c0 C0 q c A N)
    (L : GridLattice) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hd : CellDepthRange S N) (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I))
    (hf : CompactInputs q f) :
    localFormSum L S w f ≤ (outerConstant q * (A+c*localFormConstant c0 C0 q N)) * cellMaximalIntegral q f := by
  classical
  let B := firstBadCells L S
  have hdis : Set.PairwiseDisjoint (B : Set GridCell) (cellInterval L) := first_bad_disjoint L S
  have hkeep : outerRetained L S B = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro I hi
    have h := Finset.mem_filter.mp hi
    exact h.2 (first_bad_covers L S I h.1)
  have hsplit := outer_sum_split L S B hdis (fun I => outerLength L I * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖)
  change localFormSum L S w f = localFormSum L (outerRetained L S B) w f + ∑ J ∈ B, localFormSum L (outerSubtree L S J) w f at hsplit
  rw [hkeep] at hsplit
  simp [localFormSum] at hsplit
  let K := outerConstant q * (A+c*localFormConstant c0 C0 q N)
  have hr (J : GridCell) (hj : J ∈ B) : localFormSum L (outerSubtree L S J) w f ≤
      K * ∫⁻ x in cellInterval L J, ∏ j, cellMaximal q (f j) x := by
    let U := outerSubtree L S J
    have hu : ∀ I ∈ U, cellInterval L I ⊆ cellInterval L J := fun I hi => (Finset.mem_filter.mp hi).2
    have hdu : CellDepthRange U N := by
      obtain ⟨d,hh⟩ := hd
      exact ⟨d,fun I hi => hh I (Finset.mem_filter.mp hi).1⟩
    have h := outer_root_bound L (outerTree L U J) U J c0 C0 q hc hq c A N hA hcf hp w f
      (outer_tree_rooted L U J hu) (outer_tree_contains L U J hu) hdu
      (fun I hi => hw I (Finset.mem_filter.mp hi).1) hf
    simpa only [K, outerConstant, mul_right_comm] using h
  change localFormSum L S w f ≤ K * cellMaximalIntegral q f
  calc
    _ = ∑ J ∈ B, localFormSum L (outerSubtree L S J) w f := by simpa [localFormSum] using hsplit
    _ ≤ ∑ J ∈ B, K * ∫⁻ x in cellInterval L J, ∏ j, cellMaximal q (f j) x := Finset.sum_le_sum hr
    _ = K * ∫⁻ x in ⋃ J ∈ B, cellInterval L J, ∏ j, cellMaximal q (f j) x := by
      rw [lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem outer_CN_self_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (c A : ℝ≥0∞) (N : ℕ) (hA : A < ⊤) (hcf : c < ⊤)
    (hp : OuterNormalizedAt c0 C0 q c A N) :
    localFormConstant c0 C0 q N ≤ outerConstant q * (A+c*localFormConstant c0 C0 q N) := by
  apply CN_le_of_bound
  intro L S w f hd hw hf
  exact outer_collection_bound c0 C0 q hc hq c A N hA hcf hp L S w f hd hw hf

/-- The infimum C_N is finite by the continuous local estimate. Consequently absorption takes place in R rather
than cancelling an
infinite extended-real quantity. -/
theorem outer_CN_absorb (c0 C0 q c : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (hc0 : 0 ≤ c) (A : ℝ≥0∞) (hA : A < ⊤) (N : ℕ)
    (hsmall : (outerConstant q).toReal*c ≤ 1/2)
    (hp : OuterNormalizedAt c0 C0 q (ENNReal.ofReal c) A N) :
    localFormConstant c0 C0 q N ≤ ENNReal.ofReal (2*(outerConstant q).toReal*A.toReal) := by
  let X := localFormConstant c0 C0 q N
  let K := outerConstant q
  have hX : X < ⊤ := CN_finite_native c0 C0 q hc hq N
  have hK : K < ⊤ := outer_constant_finite q (by linarith)
  have h := outer_CN_self_bound c0 C0 q hc hq (ENNReal.ofReal c) A N hA ENNReal.ofReal_lt_top hp
  have hf : K * (A+ENNReal.ofReal c*X) ≠ ⊤ :=
    (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX⟩)).ne
  have hr := ENNReal.toReal_mono hf h
  change X.toReal ≤ (K*(A+ENNReal.ofReal c*X)).toReal at hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hA.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX).ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at hr
  have hs : K.toReal*c ≤ 1/2 := hsmall
  have hreal : X.toReal ≤ 2*K.toReal*A.toReal := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (ENNReal.toReal_nonneg : 0 ≤ X.toReal)]
  have hb := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hX.ne] at hb
  exact hb

/-- First implication of Lemma 2.4 with the original existential
quantifiers: no independent local uniform bound is assumed. -/
theorem outer_uniform_of_normalized (c0 C0 : ℝ) (hc : 0 < c0)
    (hp : NormalizedAbsorption c0 C0) : UniformLocalEstimate c0 C0 := by
  obtain ⟨q,hq,hq3,cmax,hcm,hp⟩ := hp
  let K := (outerConstant q).toReal
  let c := min (cmax/2) (1/(2*(K+1)))
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by positivity) (by positivity)
  have hcmax : c < cmax := (min_le_left _ _).trans_lt (by linarith)
  have hcsmall : K*c ≤ 1/2 := by
    have h := min_le_right (cmax/2) (1/(2*(K+1)))
    change c ≤ 1/(2*(K+1)) at h
    have hh := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp h
    nlinarith
  obtain ⟨A,hA,hp⟩ := hp c hcpos hcmax
  refine ⟨q,hq,hq3,ENNReal.ofReal (2*K*A.toReal),ENNReal.ofReal_lt_top,?_⟩
  intro N
  exact outer_CN_absorb c0 C0 q c hc hq.le hcpos.le A hA N hcsmall (hp N)

end TrilinearHilbert.Native

end

/-!
# Outer concrete window

The concrete cutoffs satisfy support, scaled cancellation and
cell assignment with a fixed D=128. Compact support also gives a uniform
bound for the third jet used in dominated convergence.

## Main declarations

* Definitions: `omegaJet`, `scaleTranslateMass`, `windowScale`, `truncRadius`, `signedTranslateSum`, `WindowRegular` and others.
* Results: `dyadic_paired_limit`, `test_maximal`, `uniform_dyadic_windows`, `compact_tests_of_uniform`, `full_main_of_uniform`, `full_main_of_normalized`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory Filter Set Topology

abbrev omegaJet := outerPartitionJet stepJet

theorem omega_support (k : ℕ) (x : ℝ) (hx : 2 < |x|) : omegaJet k x = 0 := by
  apply outer_partition_support stepJet step_left step_right
  by_cases h : x ≤ 0
  · exact Or.inl h
  · right
    rw [abs_of_pos (lt_of_not_ge h)] at hx
    exact hx.le

/-- The compactly supported third derivative has a global bound. Unlike the all-order Gevrey requirement, this
follows by compactness. -/
theorem phi_third_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |phiJet 3 t| ≤ M := by
  have hc : Continuous (phiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
  have hn : (Icc (-3 : ℝ) 3).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.abs.continuousOn
  refine ⟨|phiJet 3 t|, abs_nonneg _, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (-3 : ℝ) 3
  · exact hmax hx
  · have hh : 3 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    rw [phi_jet_support 3 x hh, abs_zero]
    exact abs_nonneg _

/-- All four marginals cancel for every rescaled translate. -/
theorem scaled_marginals (a : ℝ) (ha : 0 < a) (m : ℤ) :
    HasZeroProgressionMarginals (outerRescaledKernel omegaJet phiJet 128 a m) := by
  exact outer_rescaled_zero_marginals _ _
    (outer_partition_derivative stepJet (smooth_jet_derivative cutoffStep step_smooth))
    (smooth_jet_derivative cutoffPhi phi_smooth) 128 a 3 ha (by norm_num)
    phi_jet_support m

/-- Fixed-scale three-grid assignment for the concrete W. No abstract
support predicates remain in this assignment. D=128 > 6(2+3·3). -/
theorem window_cell (a r0 : ℝ) (ha : 0 < a) (hr : 0 < r0) (n m : ℤ)
    (hscale : outerDyadicScale r0 n = 128*a) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ i : ℤ,
      let L := outerShiftedLattice r0 hr k
      let I : GridCell := (n,i)
      cellLeft L I + L.scale n/3 ≤ a*(m : ℝ) ∧
      a*(m : ℝ) ≤ cellLeft L I + 2*L.scale n/3 ∧
      ∀ x t, outerRescaledKernel omegaJet phiJet 128 a m x t ≠ 0 → ∀ j : Fin 4,
        cellLeft L I + (1/6 : ℝ)*L.scale n ≤ progressionCoordinate x t j ∧
        progressionCoordinate x t j ≤ cellLeft L I + L.scale n - (1/6 : ℝ)*L.scale n := by
  exact outer_assign_kernel_cell omegaJet phiJet 2 3 128 a r0 ha hr n m hscale
    (by norm_num) omega_support (fun k x hx => phi_jet_support k x hx.le)

/-- Concrete convergence of the scale-window forms; no assumed bound on
ψ is needed. -/
theorem window_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    Tendsto (fun n => outerPairedWindow (phiJet 3) n f a b c) atTop
      (𝓝 ((6 : ℂ) * ∫ x, f x * pvT a b c x)) := by
  obtain ⟨M,_,hM⟩ := phi_third_bounded
  have hc : Continuous (phiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
  have h := outer_paired_window_tendsto (phiJet 3) 3 M hc
    (fun t ht => phi_jet_support 3 t ht.le) hM f hf hb a b c
  simpa [phi_third_at_zero] using h

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Filter Set Topology

/-- The concrete window limit now supplies compact testing with
constant C/6. -/
theorem compact_tests_of_concrete_windows (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ (a b c : SchwartzInput) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow (phiJet 3) n f a b c‖ ≤ C *
        ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    CompactTestingBound := by
  refine ⟨C/6, by positivity, ?_⟩
  intro a b c f hf hb hk
  have h := le_of_tendsto (window_limit f hf hb a b c).norm
    (Filter.Eventually.of_forall (hw a b c f hf hb hk))
  rw [norm_mul] at h
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6] at h
  have h' : ‖∫ x, f x * pvT a b c x‖ ≤
      (C * ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖)/6 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).2
    simpa [mul_comm] using h
  convert h' using 1 <;> ring

/-- Only the concrete uniform-window estimate is the paper-specific
analytic premise of this final transfer. -/
theorem full_main_of_concrete_windows (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ (a b c : SchwartzInput) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow (phiJet 3) n f a b c‖ ≤ C *
        ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    TrilinearHilbertBound :=
  outer_full_main_of_compact_tests (compact_tests_of_concrete_windows C hC hw)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Group a finite sum by its image, selecting a maximizing
representative in each fibre. -/
theorem finite_fibre_bound {A B : Type*} [DecidableEq A] [DecidableEq B] [Nonempty A]
    (F : Finset A) (owner : A → B) (v : A → ℝ≥0∞) (M : ℝ≥0∞)
    (hcard : ∀ b ∈ F.image owner,
      ((F.filter (fun a => owner a = b)).card : ℝ≥0∞) ≤ M) :
    ∃ pick : B → A, (∀ b ∈ F.image owner, pick b ∈ F ∧ owner (pick b) = b) ∧
      (∑ a ∈ F, v a) ≤ M * ∑ b ∈ F.image owner, v (pick b) := by
  classical
  by_cases he : F.Nonempty
  · have hex (b : B) : b ∈ F.image owner → ∃ a ∈ F.filter (fun a => owner a = b),
        ∀ t ∈ F.filter (fun a => owner a = b), v t ≤ v a := by
      intro hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
      exact Finset.exists_max_image _ v ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    let pick : B → A := fun b => if hb : b ∈ F.image owner then
      Classical.choose (hex b hb) else he.choose
    have hp (b : B) (hb : b ∈ F.image owner) :
        pick b ∈ F.filter (fun a => owner a = b) ∧
        ∀ t ∈ F.filter (fun a => owner a = b), v t ≤ v (pick b) := by
      simpa only [pick, dif_pos hb] using Classical.choose_spec (hex b hb)
    refine ⟨pick, fun b hb => Finset.mem_filter.mp (hp b hb).1, ?_⟩
    have hpart : (∑ b ∈ F.image owner, ∑ a ∈ F.filter (fun a => owner a = b), v a) =
        ∑ a ∈ F, v a := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single (owner a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hb
        exact (hb (Finset.mem_image_of_mem owner ha)).elim
    rw [← hpart]
    calc
      _ ≤ ∑ b ∈ F.image owner, M * v (pick b) := by
        apply Finset.sum_le_sum
        intro b hb
        calc
          _ ≤ ∑ _a ∈ F.filter (fun a => owner a = b), v (pick b) :=
            Finset.sum_le_sum (hp b hb).2
          _ = ((F.filter (fun a => owner a = b)).card : ℝ≥0∞) * v (pick b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := _root_.mul_le_mul_left (hcard b hb) _
      _ = _ := by rw [Finset.mul_sum]
  · have hf : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    refine ⟨fun _ => Classical.choice ‹Nonempty A›, ?_, ?_⟩
    · simp [hf]
    · simp [hf]

/-- On a single shifted lattice, the finite family of translates
at scales b*2^(-n) pays at most 129 copies of the local bound. -/
theorem one_grid_translate_bound (L : GridLattice) (F : Finset (ℤ × ℤ))
    (cell : ℤ × ℤ → GridCell) (a : ℤ → ℝ) (N : ℕ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f)
    (ht : cellMaximalIntegral q f ≠ ⊤)
    (ha : ∀ n, 0 < a n)
    (hdepth : CellDepthRange (F.image cell) N)
    (hscale : ∀ p ∈ F, (cell p).1 = p.1 ∧ L.scale p.1 = 128 * a p.1)
    (hcenter : ∀ p ∈ F, cellLeft L (cell p) ≤ a p.1 * (p.2 : ℝ) ∧
       a p.1 * (p.2 : ℝ) ≤ cellLeft L (cell p) + L.scale (cell p).1)
    (hadm : ∀ p ∈ F, AdmissibleKernel L (cell p) (1/6) C0
      (outerRescaledKernel omegaJet phiJet 128 (a p.1) p.2)) :
    (∑ p ∈ F, ENNReal.ofReal (L.scale (cell p).1) * ENNReal.ofReal
      ‖fourLinearLocalForm (L.scale (cell p).1)
        (outerRescaledKernel omegaJet phiJet 128 (a p.1) p.2) f‖) ≤
      129 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f) := by
  classical
  let v : ℤ × ℤ → ℝ≥0∞ := fun p => ENNReal.ofReal (L.scale (cell p).1) *
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale (cell p).1)
      (outerRescaledKernel omegaJet phiJet 128 (a p.1) p.2) f‖
  have hcard (I : GridCell) (hI : I ∈ F.image cell) :
      ((F.filter (fun p => cell p = I)).card : ℝ≥0∞) ≤ 129 := by
    let G := F.filter (fun p => cell p = I)
    have hd (p : ℤ × ℤ) (hp : p ∈ G) : p.1 = I.1 := by
      obtain ⟨hpF, hpI⟩ := Finset.mem_filter.mp hp
      exact (hscale p hpF).1.symm.trans (congrArg Prod.fst hpI)
    have hinj : Set.InjOn Prod.snd (↑G : Set (ℤ × ℤ)) := by
      intro p hp t ht he
      exact Prod.ext ((hd p hp).trans (hd t ht).symm) he
    have hm : ∀ m ∈ G.image Prod.snd, cellLeft L I ≤ a I.1 * (m : ℝ) ∧
        a I.1 * (m : ℝ) ≤ cellLeft L I + 128 * a I.1 := by
      intro m hm
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hpF,hpI⟩ := Finset.mem_filter.mp hp
      have hh := hcenter p hpF
      rw [hpI, hd p hp] at hh
      have hs := (hscale p hpF).2
      rw [hd p hp] at hs
      simpa only [hs] using hh
    have hb := outer_translate_multiplicity (a I.1) 128 (cellLeft L I)
      (ha _) (by norm_num) (G.image Prod.snd) hm
    rw [Finset.card_image_of_injOn hinj] at hb
    have hnat : G.card ≤ 129 := by exact_mod_cast (show (G.card : ℝ) ≤ 129 by linarith)
    exact_mod_cast hnat
  obtain ⟨pick,hpick,hsum⟩ := finite_fibre_bound F cell v 129 hcard
  let w : GridCell → ℝ → ℝ → ℂ := fun I =>
    outerRescaledKernel omegaJet phiJet 128 (a (pick I).1) (pick I).2
  have hw : ∀ I ∈ F.image cell, AdmissibleKernel L I (1/6) C0 (w I) := by
    intro I hI
    have h := hadm (pick I) (hpick I hI).1
    simpa only [w, (hpick I hI).2] using h
  have he : (∑ I ∈ F.image cell, v (pick I)) = localFormSum L (F.image cell) w f := by
    unfold localFormSum
    apply Finset.sum_congr rfl
    intro I hI
    simp only [v, w, (hpick I hI).2]
  calc
    _ ≤ 129 * ∑ I ∈ F.image cell, v (pick I) := hsum
    _ = 129 * localFormSum L (F.image cell) w f := by rw [he]
    _ ≤ _ := _root_.mul_le_mul_right (CN_spec_finite_native (1/6) C0 q (by norm_num)
      hq N L (F.image cell) w f hdepth hw hf ht) _

/-- Exact length normalization of each translate as it appears in the
scale decomposition. -/
theorem translate_local_identity (a : ℝ) (ha : 0 < a) (m : ℤ)
    (f : Fin 4 → ℝ → ℂ) :
    ((128*a : ℝ) : ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel omegaJet phiJet 128 a m) f =
      ∫ x : ℝ, ∫ t : ℝ, (a : ℂ)⁻¹ *
        (outerKernel omegaJet phiJet (x/a-(m : ℝ)) (t/a) : ℂ) *
          ∏ j : Fin 4, f j (progressionCoordinate x t j) := by
  have hr : ((128*a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 128*a ≠ 0 from (show 0 < 128*a by positivity).ne')
  unfold fourLinearLocalForm
  rw [← mul_assoc, pow_two, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with x
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [← mul_assoc, outer_rescaled_identity omegaJet phiJet 128 a (128*a)
    (by norm_num) ha rfl m x t]

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- All three grids, with a common finite depth window. The
assignment is chosen from the already established middle-third geometry. The only kernel premise is smoothness
and the quantitative derivative
bound at the rescaled length; support and cancellation are derived. -/
theorem three_grid_translate_bound (r0 : ℝ) (hr : 0 < r0)
    (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f)
    (ht : cellMaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : ∀ n m : ℤ,
      let w := outerRescaledKernel omegaJet phiJet 128 (outerDyadicScale r0 n / 128) m
      (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
      (∀ (i j : ℕ) (x t : ℝ), ‖kernelPartial i j w x t‖ ≤
        (outerDyadicScale r0 n)⁻¹ ^ (i+j) * Real.rpow
          (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))) :
    (∑ p ∈ F, ENNReal.ofReal (outerDyadicScale r0 p.1) * ENNReal.ofReal
      ‖fourLinearLocalForm (outerDyadicScale r0 p.1)
        (outerRescaledKernel omegaJet phiJet 128
          (outerDyadicScale r0 p.1 / 128) p.2) f‖) ≤
      387 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f) := by
  classical
  let a : ℤ → ℝ := fun n => outerDyadicScale r0 n / 128
  have ha (n : ℤ) : 0 < a n := div_pos (outer_dyadic_scale_pos r0 hr n) (by norm_num)
  have hs (n : ℤ) : outerDyadicScale r0 n = 128*a n := by dsimp [a]; ring
  have hex (p : ℤ × ℤ) := window_cell (a p.1) r0 (ha _) hr p.1 p.2 (hs _)
  choose k hk i hlo hhi hsupport using hex
  let K : Finset ℤ := {-1, 0, 1}
  have hk' (p : ℤ × ℤ) : k p ∈ K := by
    rcases hk p with h | h | h <;> simp [K,h]
  let cell : ℤ × ℤ → GridCell := fun p => (p.1,i p)
  let v : ℤ × ℤ → ℝ≥0∞ := fun p => ENNReal.ofReal (outerDyadicScale r0 p.1) *
    ENNReal.ofReal ‖fourLinearLocalForm (outerDyadicScale r0 p.1)
      (outerRescaledKernel omegaJet phiJet 128 (a p.1) p.2) f‖
  have hgrid (g : ℤ) : (∑ p ∈ F.filter (fun p => k p = g), v p) ≤
      129 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f) := by
    let L := outerShiftedLattice r0 hr g
    let G := F.filter (fun p => k p = g)
    have hd : CellDepthRange (G.image cell) N := by
      refine ⟨d,?_⟩
      intro I hI
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hI
      exact hdepth p (Finset.mem_filter.mp hp).1
    have hc : ∀ p ∈ G, cellLeft L (cell p) ≤ a p.1 * (p.2 : ℝ) ∧
      a p.1 * (p.2 : ℝ) ≤ cellLeft L (cell p) + L.scale (cell p).1 := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have h1 := hlo p
      have h2 := hhi p
      rw [he] at h1 h2
      have hpos := L.scale_pos p.1
      change cellLeft L (cell p) ≤ _ ∧ _ ≤ cellLeft L (cell p) + L.scale p.1
      change cellLeft L (cell p) + L.scale p.1/3 ≤ _ at h1
      change _ ≤ cellLeft L (cell p) + 2*L.scale p.1/3 at h2
      constructor <;> linarith
    have hw : ∀ p ∈ G, AdmissibleKernel L (cell p) (1/6) C0
      (outerRescaledKernel omegaJet phiJet 128 (a p.1) p.2) := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      obtain ⟨hsm,hder⟩ := hregular p.1 p.2
      refine ⟨hsm,?_,scaled_marginals _ (ha _) _,hder⟩
      have h := hsupport p
      rw [he] at h
      exact h
    exact one_grid_translate_bound L G cell a N C0 q hq f hf ht ha hd
      (fun p _ => ⟨rfl,hs _⟩) hc hw
  have hpart : (∑ g ∈ K, ∑ p ∈ F.filter (fun p => k p = g), v p) = ∑ p ∈ F, v p := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp [hk' p]
  change (∑ p ∈ F, v p) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ g ∈ K, 129 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f) :=
      Finset.sum_le_sum (fun g _ => hgrid g)
    _ = _ := by
      have hK : K.card = 3 := by decide
      rw [Finset.sum_const, nsmul_eq_mul, hK]
      rw [← mul_assoc]
      norm_num

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Absolute sum of the rescaled translates at a fixed
continuous scale parameter b, with r0 = 128*b. -/
noncomputable def scaleTranslateMass (F : Finset (ℤ × ℤ))
    (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℝ≥0∞ :=
  ∑ p ∈ F, ENNReal.ofReal (outerDyadicScale (128*b) p.1) * ENNReal.ofReal
    ‖fourLinearLocalForm (outerDyadicScale (128*b) p.1)
      (outerRescaledKernel omegaJet phiJet 128
        (outerDyadicScale (128*b) p.1 / 128) p.2) f‖

/-- Integration of the finite absolute translate sum against db/b on
[1,2]. The bound uses only b⁻¹ ≤ 1 and the interval's length one, so no
additional dependence on the depth range is introduced. -/
theorem integrated_translate_mass
    (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : CompactInputs q f)
    (ht : cellMaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : ∀ b : ℝ, b ∈ Icc (1:ℝ) 2 → ∀ n m : ℤ,
      let w := outerRescaledKernel omegaJet phiJet 128 (outerDyadicScale (128*b) n / 128) m
      (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
      (∀ (i j : ℕ) (x t : ℝ), ‖kernelPartial i j w x t‖ ≤
        (outerDyadicScale (128*b) n)⁻¹ ^ (i+j) * Real.rpow
          (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))) :
    (∫⁻ b in Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * scaleTranslateMass F f b) ≤
      387 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f) := by
  let K := 387 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q f)
  have hbound : ∀ b ∈ Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * scaleTranslateMass F f b ≤ K := by
    intro b hb
    have hbpos : 0 < b := by linarith [hb.1]
    have hmass : scaleTranslateMass F f b ≤ K :=
      three_grid_translate_bound (128*b) (by positivity) F N d C0 q hq f hf ht hdepth
        (hregular b hb)
    have hinv : b⁻¹ ≤ 1 := by
      have hh : (1:ℝ)/b ≤ 1 := (div_le_iff₀ hbpos).2 (by simpa using hb.1)
      simpa [one_div] using hh
    have hinv' : ENNReal.ofReal (b⁻¹) ≤ 1 := by
      simpa using (ENNReal.ofReal_le_ofReal hinv)
    calc
      _ ≤ 1 * K := mul_le_mul' hinv' hmass
      _ = K := one_mul _
  calc
    _ ≤ ∫⁻ b in Icc (1:ℝ) 2, K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      exact hbound b hb
    _ = K := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal

/-- The maximal function used in the exact local target is bounded by
the q-root of the nonnegative maximal operator introduced for Lemma 7.1. This needs no
measurable-representative assumption and no maximal theorem. -/
theorem mq_le_maximal_root (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (x : ℝ) :
    cellMaximal q f x ≤ (hlMaximal (outerDensity q f) x)^q⁻¹ := by
  unfold cellMaximal
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hq.le)
  unfold hlMaximal
  apply le_sSup
  exact ⟨a,b,hab,hax,hxb,rfl⟩

/-- Uniform bound of the slot-zero maximal factor for bounded test inputs. The upper bound is valid for the
uncentered supremum over all
intervals, including intervals extending outside the support. -/
theorem maximal_bounded (g : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (h : ∀ y, g y ≤ A) (x : ℝ) : hlMaximal g x ≤ A := by
  unfold hlMaximal
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
  have hlen : 0 < b-a := sub_pos.mpr hab
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ y in Icc a b, A :=
      _root_.mul_le_mul_right (lintegral_mono h) _
    _ = A := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [mul_comm A _, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top, one_mul]

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal

/-- Slot zero in the outer reduction has a uniform L-infinity bound,
without invoking the strong maximal theorem. -/
theorem bounded_mq (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ)
    (A : ℝ≥0∞) (h : ∀ y, ENNReal.ofReal ‖f y‖ ≤ A) (x : ℝ) :
    cellMaximal q f x ≤ A := by
  have hd (y : ℝ) : outerDensity q f y ≤ A^q := by
    change ENNReal.ofReal (‖f y‖ ^ q) ≤ A^q
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    exact ENNReal.rpow_le_rpow (h y) hq.le
  calc
    _ ≤ (hlMaximal (outerDensity q f) x)^q⁻¹ := mq_le_maximal_root q hq f x
    _ ≤ (A^q)^q⁻¹ := ENNReal.rpow_le_rpow
      (maximal_bounded (outerDensity q f) (A^q) hd x) (inv_nonneg.mpr hq.le)
    _ = A := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- In particular the
choice p=3, 2<q<3 gives the needed exponent. -/
theorem mq_power_of_scalar_maximal (p q : ℝ) (hq : 0 < q) (hpq : q < p)
    (hscalar : WeightedMaximalBound)
    (hone : ApWeight (p/q) (fun _ => 1)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable (outerDensity q f) →
      (∫⁻ y, (cellMaximal q f y)^p) ≤
        C * ∫⁻ y, ENNReal.ofReal (Real.rpow ‖f y‖ p) := by
  have hp : 0 < p := hq.trans hpq
  have ha : 1 < p/q := (lt_div_iff₀ hq).2 (by simpa using hpq)
  obtain ⟨C,hC,hbound⟩ := hscalar (p/q) ha
  refine ⟨C (apCharacteristic (p/q) (fun _ => 1)), hC _ hone.2.2.2.2, ?_⟩
  intro f hf
  have h := hbound (fun _ => 1) hone (hlMaximal (outerDensity q f))
    (outerDensity q f) ⟨hf,rfl⟩
  simp only [weightedPower, mul_one] at h
  have hqp : q⁻¹*p = p/q := by field_simp
  have hpq' : q*(p/q) = p := by field_simp
  have hd (y : ℝ) : (outerDensity q f y)^(p/q) = ENNReal.ofReal (Real.rpow ‖f y‖ p) := by
    change (ENNReal.ofReal (‖f y‖ ^ q))^(p/q) = ENNReal.ofReal (‖f y‖ ^ p)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ← ENNReal.rpow_mul, hpq', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  calc
    _ ≤ ∫⁻ y, ((hlMaximal (outerDensity q f) y)^q⁻¹)^p :=
      lintegral_mono (fun y => ENNReal.rpow_le_rpow (mq_le_maximal_root q hq f y) hp.le)
    _ = ∫⁻ y, (hlMaximal (outerDensity q f) y)^(p/q) := by
      simp_rw [← ENNReal.rpow_mul, hqp]
    _ ≤ _ := by simpa only [hd] using h

end TrilinearHilbert.Native

/-!
Exact maximal-function identification, constant weight, and
three-factor Hölder bridge for the outer estimate.
-/
namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Monotone inverse powers commute with the supremum. -/
theorem mq_eq_maximal_root (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ) (x : ℝ) :
    cellMaximal q f x = (hlMaximal (outerDensity q f) x)^q⁻¹ := by
  apply le_antisymm (mq_le_maximal_root q hq f x)
  have h : hlMaximal (outerDensity q f) x ≤ (cellMaximal q f x)^q := by
    unfold hlMaximal
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
    let A := intervalAverage (outerDensity q f) a b
    have hA : A^q⁻¹ ≤ cellMaximal q f x := by
      unfold cellMaximal
      exact le_sSup ⟨a,b,hab,hax,hxb,rfl⟩
    have hp := ENNReal.rpow_le_rpow hA hq.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at hp
    exact hp
  have hp := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at hp

/-- M_q is measurable without needing a representative of f first. -/
theorem mq_measurable (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ) :
    Measurable (cellMaximal q f) := by
  have he : cellMaximal q f = fun x => (hlMaximal (outerDensity q f) x)^q⁻¹ :=
    funext (mq_eq_maximal_root q hq f)
  rw [he]
  exact (maximal_measurable (outerDensity q f)).pow_const _

theorem mq_power (p q : ℝ) (hq : 0 < q) (hpq : q < p)
    (hscalar : WeightedMaximalBound) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable (outerDensity q f) →
      (∫⁻ y, (cellMaximal q f y)^p) ≤ C * ∫⁻ y, outerDensity p f y := by
  exact mq_power_of_scalar_maximal p q hq hpq hscalar
    (one_ap (p/q) ((lt_div_iff₀ hq).2 (by simpa using hpq)))

/-- Three-factor Hölder on the real line with extended integrals. Two ordinary two-factor Hölder applications
preserve the exponent 3. -/
theorem holder_three (A B C : ℝ → ℝ≥0∞)
    (ha : Measurable A) (hb : Measurable B) (hc : Measurable C) :
    (∫⁻ x, A x * B x * C x) ≤
      (∫⁻ x, (A x)^ (3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (B x)^ (3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (C x)^ (3:ℝ))^(1/3:ℝ) := by
  have h3 : Real.HolderConjugate 3 (3/2) := by
    exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.HolderConjugate 2 2 := by
    exact Real.HolderConjugate.two_two
  have hbc : (∫⁻ x, (B x * C x)^(3/2:ℝ)) ≤
      (∫⁻ x, (B x)^(3:ℝ))^(1/2:ℝ) * (∫⁻ x, (C x)^(3:ℝ))^(1/2:ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) h2
      (hb.pow_const (3/2:ℝ)).aemeasurable (hc.pow_const (3/2:ℝ)).aemeasurable
    simpa only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (3/2:ℝ)),
      ← ENNReal.rpow_mul, show (3/2:ℝ)*2=3 by norm_num] using h
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) h3
    ha.aemeasurable (hb.mul hc).aemeasurable
  calc
    _ = ∫⁻ x, A x * (B x * C x) := by simp only [mul_assoc]
    _ ≤ (∫⁻ x, (A x)^(3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (B x * C x)^(3/2:ℝ))^(2/3:ℝ) := by
        convert h using 1 <;> norm_num [one_div, div_eq_mul_inv]
    _ ≤ (∫⁻ x, (A x)^(3:ℝ))^(1/3:ℝ) *
      ((∫⁻ x, (B x)^(3:ℝ))^(1/2:ℝ) * (∫⁻ x, (C x)^(3:ℝ))^(1/2:ℝ))^(2/3:ℝ) :=
        _root_.mul_le_mul_right (ENNReal.rpow_le_rpow hbc (by norm_num)) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2/3:ℝ))]
      simp only [← ENNReal.rpow_mul, show (1/2:ℝ)*(2/3)=1/3 by norm_num, mul_assoc]

/-- The outer maximal integral is controlled by the three cubic
moments and the slot-zero bound. No compact-support hypothesis is used
in this step. -/
theorem maximal_integral_holder (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞)
    (hA : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A) :
    cellMaximalIntegral q f ≤ A *
      ((∫⁻ x, (cellMaximal q (f 1) x)^(3:ℝ))^(1/3:ℝ) *
       (∫⁻ x, (cellMaximal q (f 2) x)^(3:ℝ))^(1/3:ℝ) *
       (∫⁻ x, (cellMaximal q (f 3) x)^(3:ℝ))^(1/3:ℝ)) := by
  let B := cellMaximal q (f 1)
  let C := cellMaximal q (f 2)
  let D := cellMaximal q (f 3)
  have hb := mq_measurable q hq (f 1)
  have hc := mq_measurable q hq (f 2)
  have hd := mq_measurable q hq (f 3)
  unfold cellMaximalIntegral
  calc
    _ ≤ ∫⁻ x, A * (B x * C x * D x) := by
      apply lintegral_mono
      intro x
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change cellMaximal q (f 0) x * (B x * (C x * D x)) ≤ A * (B x * C x * D x)
      rw [← mul_assoc (B x)]
      exact _root_.mul_le_mul_left (bounded_mq q hq (f 0) A hA x) _
    _ = A * ∫⁻ x, B x * C x * D x := lintegral_const_mul _ ((hb.mul hc).mul hd)
    _ ≤ _ := _root_.mul_le_mul_right (holder_three B C D hb hc hd) A

/-- Truncating an input outside any set can only decrease M_q. -/
theorem mq_indicator_le (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ)
    (S : Set ℝ) (x : ℝ) : cellMaximal q (S.indicator f) x ≤ cellMaximal q f x := by
  classical
  rw [mq_eq_maximal_root q hq, mq_eq_maximal_root q hq]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hq.le)
  apply maximal_mono
  intro y
  by_cases hy : y ∈ S
  · simp [outerDensity, Set.indicator_of_mem hy]
  · simp [outerDensity, Set.indicator_of_notMem hy, Real.zero_rpow hq.ne']

end TrilinearHilbert.Native

/-!
A fixed finite spatial window, common compact truncation,
and the signed scale integral bound. No Gevrey or scalar maximal theorem
is assumed proved.
-/
namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The concrete telescoping identity on *any* sufficiently large integer
window, so the window can be chosen before integrating in x or b. -/
theorem spatial_sum_fixed (X S : ℝ) (m0 : ℤ) (N : ℕ)
    (hl : 1 ≤ X-(m0 : ℝ)) (hr : X-(m0 : ℝ)-(N : ℝ) ≤ 0) :
    (∑ i ∈ Finset.range N, outerKernel omegaJet phiJet
      (X-(m0 : ℝ)-(i : ℝ)) S) = phiJet 4 S := by
  have h := outer_partition_all_jets stepJet step_left step_right X m0 N hl hr
  calc
    _ = (∑ i ∈ Finset.range N, omegaJet 0 (X-(m0 : ℝ)-(i : ℝ)))*phiJet 4 S -
      6*(∑ i ∈ Finset.range N, omegaJet 1 (X-(m0 : ℝ)-(i : ℝ)))*phiJet 3 S +
      11*(∑ i ∈ Finset.range N, omegaJet 2 (X-(m0 : ℝ)-(i : ℝ)))*phiJet 2 S -
      6*(∑ i ∈ Finset.range N, omegaJet 3 (X-(m0 : ℝ)-(i : ℝ)))*phiJet 1 S := by
        simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [h 0,h 1,h 2,h 3]; norm_num

/-- Physical scale corresponding to a depth n and b in [1,2]. -/
def windowScale (b : ℝ) (n : ℤ) : ℝ := outerDyadicScale (128*b) n / 128

theorem window_scale_eq (b : ℝ) (n : ℤ) :
    windowScale b n = b*(2:ℝ)^(-n : ℤ) := by
  unfold windowScale outerDyadicScale
  ring

theorem scale_bounds (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) (n : ℤ) :
    (2:ℝ)^(-n : ℤ) ≤ windowScale b n ∧
      windowScale b n ≤ 2*(2:ℝ)^(-n : ℤ) := by
  rw [window_scale_eq]
  have h0 : 0 ≤ (2:ℝ)^(-n : ℤ) := by positivity
  exact ⟨le_mul_of_one_le_left h0 hb.1, mul_le_mul_of_nonneg_right hb.2 h0⟩

/-- Uniform finite spatial window over all b in [1,2] and x in the
support of the compact test function. Its endpoints are independent of
x, t, and b. -/
theorem uniform_spatial_window (R : ℝ) (hR : 0 ≤ R) (n : ℤ) :
    ∃ M : ℕ, ∀ b ∈ Icc (1:ℝ) 2, ∀ x : ℝ, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/windowScale b n + (M:ℝ) - (i:ℝ)) (t/windowScale b n)) =
        phiJet 4 (t/windowScale b n) := by
  let s : ℝ := (2:ℝ)^(-n : ℤ)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (R/s+2)
  refine ⟨M,?_⟩
  intro b hb x hx t
  have hsa : s ≤ windowScale b n := (scale_bounds b hb n).1
  have ha : 0 < windowScale b n := hs.trans_le hsa
  have hX : |x/windowScale b n| ≤ R/s := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_div_of_nonneg_right hx ha.le).trans
      (div_le_div_of_nonneg_left hR hs hsa)
  have hl : 1 ≤ x/windowScale b n - ((-(M:ℤ):ℤ):ℝ) := by
    push_cast
    linarith [(abs_le.mp hX).1]
  have hr : x/windowScale b n - ((-(M:ℤ):ℤ):ℝ) - ((2*M+1:ℕ):ℝ) ≤ 0 := by
    push_cast
    linarith [(abs_le.mp hX).2]
  have h := spatial_sum_fixed (x/windowScale b n) (t/windowScale b n) (-(M:ℤ)) (2*M+1) hl hr
  simpa only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add] using h

/-- Every finite family of physical scales is bounded uniformly in b. The sum avoids taking a maximum of a
possibly empty family. -/
def truncRadius (F : Finset (ℤ × ℤ)) (R : ℝ) : ℝ :=
  R + 18 * ∑ p ∈ F, (2:ℝ)^(-p.1 : ℤ)

theorem trunc_radius_ge (F : Finset (ℤ × ℤ)) (R : ℝ) :
    R ≤ truncRadius F R := by
  unfold truncRadius
  have h : 0 ≤ ∑ p ∈ F, (2:ℝ)^(-p.1 : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

/-- The integrand is unchanged by simultaneous compact truncation
of all four functions on the finite scale family, if slot zero is already
supported in [-R,R]. The radius follows from |t|≤3a and j≤3. -/
theorem translate_trunc_integrand (F : Finset (ℤ × ℤ)) (R : ℝ) (hR : 0 ≤ R)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ x, R < |x| → f 0 x = 0)
    (p : ℤ × ℤ) (hp : p ∈ F) (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) (x t : ℝ) :
    let w := outerRescaledKernel omegaJet phiJet 128 (windowScale b p.1) p.2
    let S := Icc (-truncRadius F R) (truncRadius F R)
    localIntegrand w (fun j => S.indicator (f j)) (x,t) = localIntegrand w f (x,t) := by
  classical
  dsimp only
  let a := windowScale b p.1
  let w := outerRescaledKernel omegaJet phiJet 128 a p.2
  let K := truncRadius F R
  let S := Icc (-K) K
  change localIntegrand w (fun j => S.indicator (f j)) (x,t) = localIntegrand w f (x,t)
  by_cases hw : w x t = 0
  · simp [localIntegrand,hw]
  by_cases hx : R < |x|
  · have hz : f 0 x = 0 := hf x hx
    have hz' : S.indicator (f 0) x = 0 := by by_cases h : x ∈ S <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,h,hz]
    simp [localIntegrand, Fin.prod_univ_succ, progressionCoordinate,hz,hz']
  have ha : 0 < a := (show 0 < (2:ℝ)^(-p.1 : ℤ) by positivity).trans_le
    (scale_bounds b hb p.1).1
  have hk : outerKernel omegaJet phiJet (x/a-(p.2:ℝ)) (t/a) ≠ 0 := by
    intro hz; apply hw; simp [w,outerRescaledKernel,hz]
  have ht := (outer_kernel_support_box omegaJet phiJet 2 3 _ _ omega_support
    (fun k y hy => phi_jet_support k y hy.le) hk).2
  rw [abs_div,abs_of_pos ha] at ht
  have ht' : |t| ≤ 3*a := (div_le_iff₀ ha).mp ht
  have ha' : a ≤ 2*(2:ℝ)^(-p.1 : ℤ) := (scale_bounds b hb p.1).2
  have hsum : (2:ℝ)^(-p.1 : ℤ) ≤ ∑ z ∈ F, (2:ℝ)^(-z.1 : ℤ) :=
    Finset.single_le_sum (f := fun z : ℤ × ℤ => (2:ℝ)^(-z.1 : ℤ)) (fun z _ => by positivity) hp
  have hcoords (j : Fin 4) : progressionCoordinate x t j ∈ S := by
    have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    have hj0 : 0 ≤ (j.val:ℝ) := by positivity
    have hh : |progressionCoordinate x t j| ≤ K := by
      unfold progressionCoordinate
      calc
        _ ≤ |x| + |(j.val:ℝ)*t| := abs_add_le _ _
        _ = |x| + (j.val:ℝ)*|t| := by rw [abs_mul,abs_of_nonneg hj0]
        _ ≤ R + 3*(3*a) := add_le_add (le_of_not_gt hx)
          (mul_le_mul hj ht' (abs_nonneg _) (by norm_num))
        _ ≤ K := by unfold K truncRadius; linarith
    exact abs_le.mp hh
  unfold localIntegrand
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact Set.indicator_of_mem (hcoords j) _

theorem translate_trunc_form (F : Finset (ℤ × ℤ)) (R : ℝ) (hR : 0 ≤ R)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ x, R < |x| → f 0 x = 0)
    (p : ℤ × ℤ) (hp : p ∈ F) (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) :
    let r := outerDyadicScale (128*b) p.1
    let w := outerRescaledKernel omegaJet phiJet 128 (windowScale b p.1) p.2
    let S := Icc (-truncRadius F R) (truncRadius F R)
    fourLinearLocalForm r w (fun j => S.indicator (f j)) = fourLinearLocalForm r w f := by
  dsimp only
  unfold fourLinearLocalForm
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with t
  exact translate_trunc_integrand F R hR f hf p hp b hb x t

/-- The compactly truncated tuple belongs to the original input class
whenever the four original inputs belong to L^q. -/
theorem compact_inputs (q K : ℝ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume) :
    CompactInputs q (fun j => (Icc (-K) K).indicator (f j)) := by
  intro j
  constructor
  · change IsCompact (closure (Function.support ((Icc (-K) K).indicator (f j))))
    refine (isCompact_Icc (a := -K) (b := K)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_Icc)
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  · exact (hf j).indicator measurableSet_Icc.nullMeasurableSet

/-- The signed sum of rescaled forms before the b integration. -/
def signedTranslateSum (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℂ :=
  ∑ p ∈ F, (outerDyadicScale (128*b) p.1 : ℂ) *
    fourLinearLocalForm (outerDyadicScale (128*b) p.1)
      (outerRescaledKernel omegaJet phiJet 128 (windowScale b p.1) p.2) f

theorem signed_le_mass (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ)
    (b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal ‖signedTranslateSum F f b‖ ≤ scaleTranslateMass F f b := by
  unfold signedTranslateSum scaleTranslateMass
  calc
    _ ≤ ENNReal.ofReal (∑ p ∈ F, ‖(outerDyadicScale (128*b) p.1 : ℂ) *
        fourLinearLocalForm (outerDyadicScale (128*b) p.1)
          (outerRescaledKernel omegaJet phiJet 128 (windowScale b p.1) p.2) f‖) :=
      ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => norm_nonneg _)]
      apply Finset.sum_congr rfl
      intro p _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (outer_dyadic_scale_pos _ (by positivity : 0 < 128*b) p.1),
        ENNReal.ofReal_mul (outer_dyadic_scale_pos _ (by positivity : 0 < 128*b) p.1).le] <;> rfl

/-- No unproved cancellation is needed for this
norm bound; identifying this integral with a continuous window still
requires the dyadic change of variables and Fubini. -/
theorem signed_integral_le_mass (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F f b‖ ≤
      ∫⁻ b in Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * scaleTranslateMass F f b := by
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
  have hp : 0 < b := by linarith [hb.1]
  rw [← ofReal_norm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  exact _root_.mul_le_mul_right (signed_le_mass F f b hp) _

theorem maximal_integral_trunc (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (S : Set ℝ) :
    cellMaximalIntegral q (fun j => S.indicator (f j)) ≤ cellMaximalIntegral q f := by
  unfold cellMaximalIntegral
  apply lintegral_mono
  intro x
  exact Finset.prod_le_prod (fun j _ => mq_indicator_le q hq (f j) S x)

/-- Close the strong-maximal/Hölder assembly with a single finite scalar
constant. -/
theorem window_maximal_integral_cubic (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (hscalar : WeightedMaximalBound) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞),
      (∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A) →
      (∀ j, Measurable (outerDensity q (f j))) →
      cellMaximalIntegral q f ≤ A*C *
        (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := mq_power 3 q hq hq3 hscalar
  let c := C^(1/3:ℝ)
  refine ⟨c*c*c, ?_, ?_⟩
  · have hc : c ≠ ⊤ := by dsimp [c]; exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1/3:ℝ))).2 hC).ne
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hc)
  intro f A hA hf
  have h (j : Fin 4) := ENNReal.rpow_le_rpow (hbound (f j) (hf j)) (by norm_num : 0 ≤ (1/3:ℝ))
  have h' (j : Fin 4) : (∫⁻ x, (cellMaximal q (f j) x)^(3:ℝ))^(1/3:ℝ) ≤
      c * (∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ) := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)),c] using h j
  calc
    _ ≤ _ := maximal_integral_holder q hq f A hA
    _ ≤ A * ((c * (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) :=
      _root_.mul_le_mul_right (mul_le_mul' (mul_le_mul' (h' 1) (h' 2)) (h' 3)) A
    _ = _ := by ac_rfl

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Naming it
once permits the finite-scale estimate to be used without weakening it. -/
def WindowRegular (C0 : ℝ) : Prop :=
  ∀ b : ℝ, b ∈ Icc (1:ℝ) 2 → ∀ n m : ℤ,
    let w := outerRescaledKernel omegaJet phiJet 128 (windowScale b n) m
    (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
    (∀ (i j : ℕ) (x t : ℝ), ‖kernelPartial i j w x t‖ ≤
      (outerDyadicScale (128*b) n)⁻¹ ^ (i+j) * Real.rpow
      (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))

/-- The uniform finite signed-integral estimate now applies to general
L^q inputs with compact slot zero, without assuming compact support for
slots one through three. The regularity premise is exactly the remaining
Gevrey kernel condition. -/
theorem window_signed_uniform_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (C0 q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, localFormConstant (1/6) C0 q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (ht : cellMaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : WindowRegular C0) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F f b‖ ≤
      387 * (C * cellMaximalIntegral q f) := by
  let K := truncRadius F R
  let S := Icc (-K) K
  let g : Fin 4 → ℝ → ℂ := fun j => S.indicator (f j)
  have hcompact : CompactInputs q g := compact_inputs q K f hf
  have hqpos : 0 < q := by linarith
  have hmax : cellMaximalIntegral q g ≤ cellMaximalIntegral q f :=
    maximal_integral_trunc q hqpos f S
  have hfinite : cellMaximalIntegral q g ≠ ⊤ :=
    (lt_of_le_of_lt hmax (lt_top_iff_ne_top.mpr ht)).ne
  have hs (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) :
      signedTranslateSum F f b = signedTranslateSum F g b := by
    unfold signedTranslateSum
    apply Finset.sum_congr rfl
    intro p hp
    exact congrArg (fun z : ℂ => (outerDyadicScale (128*b) p.1 : ℂ) * z)
      (translate_trunc_form F R hR f hzero p hp b hb).symm
  have he : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F f b) =
      ∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F g b := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    rw [hs b hb]
  rw [he]
  calc
    _ ≤ _ := signed_integral_le_mass F g
    _ ≤ 387 * (localFormConstant (1/6) C0 q N * cellMaximalIntegral q g) :=
      integrated_translate_mass F N d C0 q hq g hcompact hfinite hdepth hregular
    _ ≤ _ := _root_.mul_le_mul_right (mul_le_mul' (hC N) hmax) _

/-- Exact cubic moment in the normalization of the original Schwartz
embedding. This is the final L³ norm conversion for the outer estimate. -/
theorem schwartz_cubic_norm (f : SchwartzInput) :
    (∫⁻ x, outerDensity 3 (fun y => f y) x)^(1/3:ℝ) =
      ENNReal.ofReal ‖schwartzEmbedding f‖ := by
  rw [L3_ofReal_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num : (3:ℝ≥0∞) ≠ ⊤)
    f.continuous.aestronglyMeasurable]
  have he (x : ℝ) : outerDensity 3 (fun y => f y) x = ‖f x‖ₑ ^ (3:ℝ) := by
    change ENNReal.ofReal (‖f x‖ ^ (3:ℝ)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : 0 ≤ (3:ℝ)), ofReal_norm]
  simp_rw [he]
  norm_num [one_div]

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped BigOperators

/-- Spatial summation inside the product-measure integral at one
physical scale. The finite window has already been chosen uniformly in
b by uniform_spatial_window. -/
theorem window_fixed_scale_integral (a : ℝ) (ha : 0 < a) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (R : ℝ) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/a + (M:ℝ) - (i:ℝ)) (t/a)) = phiJet 4 (t/a))
    (hi : ∀ i ∈ Finset.range (2*M+1), Integrable
      (localIntegrand (outerRescaledKernel omegaJet phiJet 128 a ((i:ℤ)-(M:ℤ))) f)
      (volume : Measure (ℝ × ℝ))) :
    (∑ i ∈ Finset.range (2*M+1), ((128*a:ℝ):ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel omegaJet phiJet 128 a ((i:ℤ)-(M:ℤ))) f) =
      (a:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (phiJet 4 (z.2/a):ℂ) *
        ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j) := by
  let G : ℕ → ℝ × ℝ → ℂ := fun i => localIntegrand
    (outerRescaledKernel omegaJet phiJet 128 a ((i:ℤ)-(M:ℤ))) f
  let r : ℂ := ((128*a:ℝ):ℂ)
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast (show (128:ℝ)*a ≠ 0 from (show 0 < 128*a by positivity).ne')
  have hac : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpoint (z : ℝ × ℝ) :
      (∑ i ∈ Finset.range (2*M+1), G i z) =
        (128:ℂ)*((phiJet 4 (z.2/a):ℂ) *
          ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)) := by
    by_cases hx : |z.1| ≤ R
    · have hk : (∑ i ∈ Finset.range (2*M+1),
          outerRescaledKernel omegaJet phiJet 128 a ((i:ℤ)-(M:ℤ)) z.1 z.2) =
          (128:ℂ)*(phiJet 4 (z.2/a):ℂ) := by
        have he : (∑ i ∈ Finset.range (2*M+1), (128:ℝ)*outerKernel omegaJet phiJet
            (z.1/a + (M:ℝ) - (i:ℝ)) (z.2/a)) = 128*phiJet 4 (z.2/a) := by
          rw [← Finset.mul_sum, hwindow z.1 hx z.2]
        have hc : (∑ i ∈ Finset.range (2*M+1), (((128:ℝ)*outerKernel omegaJet phiJet
            (z.1/a + (M:ℝ) - (i:ℝ)) (z.2/a):ℝ):ℂ)) =
            (((128:ℝ)*phiJet 4 (z.2/a):ℝ):ℂ) := by exact_mod_cast he
        simpa [outerRescaledKernel, show ∀ i : ℕ, z.1/a-((i:ℝ)-(M:ℝ)) =
          z.1/a+(M:ℝ)-(i:ℝ) by intro i; ring] using hc
      simp only [G,localIntegrand,← Finset.sum_mul]
      rw [hk]
      ring
    · have hz : f 0 z.1 = 0 := hzero z.1 (lt_of_not_ge hx)
      simp [G,localIntegrand,Fin.prod_univ_succ,progressionCoordinate,hz]
  calc
    _ = ∑ i ∈ Finset.range (2*M+1), r⁻¹ * ∫ z, G i z := by
      apply Finset.sum_congr rfl
      intro i hi'
      rw [local_fubini _ _ _ (hi i hi')]
      change r*(r⁻¹^2*(∫ z, G i z)) = _
      field_simp [hr] <;> ring
    _ = r⁻¹ * ∫ z, ∑ i ∈ Finset.range (2*M+1), G i z := by
      rw [integral_finsetSum _ (fun i hi' => hi i hi'), Finset.mul_sum]
    _ = r⁻¹*((128:ℂ)* ∫ z : ℝ × ℝ, (phiJet 4 (z.2/a):ℂ) *
        ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)) := by
      simp_rw [hpoint, integral_const_mul]
    _ = _ := by dsimp [r]; push_cast; field_simp [hac] <;> ring

end TrilinearHilbert.Native

/-!
The derivative-order shifts in the four-term differential
kernel, and their exact scaling by a^(-i-j).
-/
namespace TrilinearHilbert.Native
open MeasureTheory Filter Set Topology

def shiftedKernel (ω φ : ℕ → ℝ → ℝ) (i j : ℕ) (X S : ℝ) : ℝ :=
  outerKernel (fun k => ω (i+k)) (fun k => φ (j+k)) X S

def scaledJet (ω φ : ℕ → ℝ → ℝ) (D a : ℝ) (m : ℤ)
    (i j : ℕ) (x t : ℝ) : ℝ :=
  D * a⁻¹^(i+j) * shiftedKernel ω φ i j (x/a-(m:ℝ)) (t/a)

theorem shifted_deriv_x (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (i j : ℕ) (X S : ℝ) :
    HasDerivAt (fun y => shiftedKernel ω φ i j y S)
      (shiftedKernel ω φ (i+1) j X S) X := by
  let H := fun k l : ℕ => (hω (i+k) X).mul_const (φ (j+l) S)
  refine (((((H 0 4).sub ((H 1 3).const_mul 6)).add ((H 2 2).const_mul 11)).sub
      ((H 3 1).const_mul 6)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_ <;>
    simp [H,shiftedKernel,outerKernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring

theorem shifted_deriv_t (ω φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (i j : ℕ) (X S : ℝ) :
    HasDerivAt (fun y => shiftedKernel ω φ i j X y)
      (shiftedKernel ω φ i (j+1) X S) S := by
  let H := fun k l : ℕ => (hφ (j+l) S).const_mul (ω (i+k) X)
  refine (((((H 0 4).sub ((H 1 3).const_mul 6)).add ((H 2 2).const_mul 11)).sub
      ((H 3 1).const_mul 6)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_ <;>
    simp [H,shiftedKernel,outerKernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring

theorem scaled_deriv_x (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => scaledJet ω φ D a m i j y t)
      (scaledJet ω φ D a m (i+1) j x t) x := by
  have hl : HasDerivAt (fun y : ℝ => y/a-(m:ℝ)) a⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const a).sub_const (m:ℝ)
  have h := ((shifted_deriv_x ω φ hω i j (x/a-(m:ℝ)) (t/a)).comp x hl).const_mul
    (D*a⁻¹^(i+j))
  convert h using 1 <;>
    simp [scaledJet,Function.comp_def,show i+1+j=i+j+1 by omega,pow_succ] <;> ring

theorem scaled_deriv_t (ω φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => scaledJet ω φ D a m i j x y)
      (scaledJet ω φ D a m i (j+1) x t) t := by
  have hl : HasDerivAt (fun y : ℝ => y/a) a⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const a
  have h := ((shifted_deriv_t ω φ hφ i j (x/a-(m:ℝ)) (t/a)).comp t hl).const_mul
    (D*a⁻¹^(i+j))
  convert h using 1 <;>
    simp [scaledJet,Function.comp_def,Nat.add_assoc,pow_succ] <;> ring

/-- Move a real derivative to the complex kernel by the continuous
real-linear inclusion. -/
theorem real_complex_deriv (f : ℝ → ℝ) (v x : ℝ)
    (hf : HasDerivAt f v x) : HasDerivAt (fun y => (f y:ℂ)) (v:ℂ) x := by
  exact hf.ofReal_comp

theorem iterated_jets (F : ℕ → ℝ → ℂ)
    (hF : ∀ k x, HasDerivAt (F k) (F (k+1) x) x) (n : ℕ) :
    iteratedDeriv n (F 0) = F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (hF n x).deriv

/-- There is no separate assumption of the mixed derivative identity. -/
theorem rescaled_partial_formula (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    kernelPartial i j (outerRescaledKernel ω φ D a m) x t =
      (scaledJet ω φ D a m i j x t:ℂ) := by
  have hx (s : ℝ) : iteratedDeriv i (fun y => outerRescaledKernel ω φ D a m y s) x =
      (scaledJet ω φ D a m i 0 x s:ℂ) := by
    have h := congrFun (iterated_jets (fun k y => (scaledJet ω φ D a m k 0 y s:ℂ))
      (fun k y => real_complex_deriv _ _ _ (scaled_deriv_x ω φ hω D a m k 0 y s)) i) x
    simpa [scaledJet,shiftedKernel,outerRescaledKernel] using h
  unfold kernelPartial
  simp_rw [hx]
  exact congrFun (iterated_jets (fun k y => (scaledJet ω φ D a m i k x y:ℂ))
    (fun k y => real_complex_deriv _ _ _ (scaled_deriv_t ω φ hφ D a m i k x y)) j) t

/-- The exact coefficient sum in W is 24. If each of its eight jet
values is bounded by B, the shifted kernel is bounded by 24 B². -/
theorem shifted_kernel_bound (ω φ : ℕ → ℝ → ℝ) (i j : ℕ) (X S B : ℝ)
    (hB : 0 ≤ B) (hω : ∀ k ≤ 3, |ω (i+k) X| ≤ B)
    (hφ : ∀ k ≤ 4, |φ (j+k) S| ≤ B) :
    |shiftedKernel ω φ i j X S| ≤ 24*B^2 := by
  let p := fun k l : ℕ => ω (i+k) X * φ (j+l) S
  have hp (k l : ℕ) (hk : k ≤ 3) (hl : l ≤ 4) : |p k l| ≤ B^2 := by
    dsimp [p]
    rw [abs_mul,pow_two]
    exact mul_le_mul (hω k hk) (hφ l hl) (abs_nonneg _) hB
  have h0 := hp 0 4 (by decide) (by decide)
  have h1 := hp 1 3 (by decide) (by decide)
  have h2 := hp 2 2 (by decide) (by decide)
  have h3 := hp 3 1 (by decide) (by decide)
  have htri : |p 0 4 - 6*p 1 3 + 11*p 2 2 - 6*p 3 1| ≤
      |p 0 4| + 6*|p 1 3| + 11*|p 2 2| + 6*|p 3 1| := by
    calc
      _ ≤ |p 0 4 - 6*p 1 3 + 11*p 2 2| + |-(6*p 3 1)| := by
        simpa [sub_eq_add_neg] using abs_add_le (p 0 4 - 6*p 1 3 + 11*p 2 2) (-(6*p 3 1))
      _ ≤ (|p 0 4 - 6*p 1 3| + |11*p 2 2|) + |-(6*p 3 1)| :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ (|p 0 4| + |-(6*p 1 3)| + |11*p 2 2|) + |-(6*p 3 1)| := by
        have h := abs_add_le (p 0 4) (-(6*p 1 3))
        rw [← sub_eq_add_neg] at h
        linarith
      _ = _ := by simp [abs_mul]
  have h : |p 0 4 - 6*p 1 3 + 11*p 2 2 - 6*p 3 1| ≤ 24*B^2 := by linarith
  simpa [p,shiftedKernel,outerKernel,mul_assoc] using h

/-- Quantitative mixed-partial estimate for the physical kernel at
r=128a, using only cutoff-jet magnitude bounds at orders i..i+3,
j..j+4. The remaining task is the all-order concrete B choice. -/
theorem partial_bound (a : ℝ) (ha : 0 < a) (m : ℤ)
    (i j : ℕ) (x t B : ℝ) (hB : 0 ≤ B)
    (hω : ∀ k ≤ 3, |omegaJet (i+k) (x/a-(m:ℝ))| ≤ B)
    (hφ : ∀ k ≤ 4, |phiJet (j+k) (t/a)| ≤ B) :
    ‖kernelPartial i j (outerRescaledKernel omegaJet phiJet 128 a m) x t‖ ≤
      (128*a)⁻¹^(i+j) * (3072 * (128:ℝ)^(i+j) * B^2) := by
  rw [rescaled_partial_formula _ _
    (outer_partition_derivative stepJet (smooth_jet_derivative cutoffStep step_smooth))
    (smooth_jet_derivative cutoffPhi phi_smooth), Complex.norm_real,Real.norm_eq_abs]
  unfold scaledJet
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 128*a⁻¹^(i+j))]
  calc
    _ ≤ (128*a⁻¹^(i+j))*(24*B^2) :=
      mul_le_mul_of_nonneg_left (shifted_kernel_bound _ _ i j _ _ B hB hω hφ) (by positivity)
    _ = _ := by
      rw [mul_inv_rev,mul_pow]
      have h128 : (128:ℝ)⁻¹^(i+j)*(128:ℝ)^(i+j) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        _ = a⁻¹^(i+j)*(3072*B^2) := by ring
        _ = _ := by
          have he : a⁻¹^(i+j)*(3072*B^2) =
              a⁻¹^(i+j)*(3072*B^2)*((128:ℝ)⁻¹^(i+j)*(128:ℝ)^(i+j)) := by rw [h128,mul_one]
          rw [he]; ring

end TrilinearHilbert.Native

/-!
The scalar b-to-a identity can be proved by differentiating
its explicit primitive, so no substitution at zero is required. The
remaining Fubini step is the interchange with the full progression form.
-/
namespace TrilinearHilbert.Native
open MeasureTheory Set intervalIntegral
open scoped BigOperators

def scaleSlice (ψ' : ℝ → ℝ) (s t b : ℝ) : ℝ :=
  ψ' (t/(b*s))/(b^2*s)

theorem scale_slice_deriv (ψ ψ' : ℝ → ℝ) (s t b : ℝ)
    (hs : 0 < s) (ht : t ≠ 0) (hb : 0 < b)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fun u => -ψ (t/(u*s))/t) (scaleSlice ψ' s t b) b := by
  have ha : b*s ≠ 0 := (mul_pos hb hs).ne'
  have h := (scale_primitive_derivative ψ ψ' t (b*s) ht ha (hψ _)).comp b
    ((hasDerivAt_id b).mul_const s)
  convert h using 1 <;> simp [Function.comp_def,scaleSlice] <;>
    field_simp [hb.ne',hs.ne'] <;> ring

theorem scale_slice_integrable (ψ' : ℝ → ℝ) (hψ : Continuous ψ')
    (s t : ℝ) (hs : 0 < s) :
    IntervalIntegrable (scaleSlice ψ' s t) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  have hlin : Continuous (fun b : ℝ => b*s) := continuous_id.mul continuous_const
  have hden : Continuous (fun b : ℝ => b^2*s) := (continuous_id.pow 2).mul continuous_const
  have hn (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) : 0 < b := by linarith [hb.1]
  have harg : ContinuousOn (fun b : ℝ => t/(b*s)) (Icc 1 2) :=
    continuousOn_const.div hlin.continuousOn (fun b hb => (mul_pos (hn b hb) hs).ne')
  exact (hψ.comp_continuousOn harg).div hden.continuousOn
    (fun b hb => (mul_pos (pow_pos (hn b hb) 2) hs).ne')

theorem scale_slice_integral (ψ ψ' : ℝ → ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ') :
    (∫ b in (1:ℝ)..2, scaleSlice ψ' s t b) =
      (ψ (t/s)-ψ (t/(2*s)))/t := by
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun b => -ψ (t/(b*s))/t)
    (fun b hb => by
      have hb' : b ∈ Icc (1:ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] using hb
      exact scale_slice_deriv ψ ψ' s t b hs ht (by linarith [hb'.1]) hψ)
    (scale_slice_integrable ψ' hc s t hs)]
  simp only [one_mul]
  ring

theorem dyadic_slice_boundary (n : ℤ) :
    2*(2:ℝ)^(-(n+1):ℤ) = (2:ℝ)^(-n:ℤ) := by
  rw [show -(n+1) = -n+(-1:ℤ) by omega,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num <;> ring

/-- The finite consecutive depth sum telescopes to the scalar continuous
scale primitive. Endpoints are [2*2^(-(d+N)), 2*2^(-d)]. -/
theorem dyadic_scale_telescope (ψ ψ' : ℝ → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ') (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in (1:ℝ)..2,
      scaleSlice ψ' ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (ψ (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-ψ (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,scale_slice_integral ψ ψ' _ t (by positivity) ht hψ hc]
    have he : d+((N+1:ℕ):ℤ) = d+(N:ℤ)+1 := by push_cast; ring
    rw [he,dyadic_slice_boundary]
    ring

/-- The scalar identity no longer needs an assumed integrability
or change-of-variables hypothesis. -/
theorem dyadic_telescope (t : ℝ) (ht : t ≠ 0) (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in (1:ℝ)..2,
      scaleSlice (phiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (phiJet 3 (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-phiJet 3 (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  apply dyadic_scale_telescope _ _ t ht
  · exact smooth_jet_derivative cutoffPhi phi_smooth 3
  · exact ContDiff.continuous_iteratedDeriv 4 (phi_smooth 4) (by rfl)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native

/-- The common derivative budget at a fixed total order horizon. -/
def kernelJetBudget (N : ℕ) : ℝ := omegaBudget N + phiBudget N

theorem budget_nonneg (N : ℕ) :
    0 ≤ omegaBudget N ∧ 0 ≤ phiBudget N := by
  have hR : 0 ≤ recipBase N := le_trans (le_trans zero_le_one (bump_base_ge N)) (recip_base_ge N)
  constructor
  · unfold omegaBudget; positivity
  · unfold phiBudget transitionBudget; positivity

/-- Rescaled partials with an explicit all-order bound on their
magnitudes. The bound grows as exp(O((i+j+1) log(i+j+2))). -/
theorem partial_explicit (a : ℝ) (ha : 0 < a) (m : ℤ)
    (i j : ℕ) (x t : ℝ) :
    ‖kernelPartial i j (outerRescaledKernel omegaJet phiJet 128 a m) x t‖ ≤
      (128*a)⁻¹^(i+j) * (3072*(128:ℝ)^(i+j)*(kernelJetBudget (i+j+4))^2) := by
  let N := i+j+4
  have hn := budget_nonneg N
  apply partial_bound a ha m i j x t (kernelJetBudget N)
  · exact add_nonneg hn.1 hn.2
  · intro k hk
    exact (omega_budget N (i+k) (by dsimp [N]; omega) _).trans
      (le_add_of_nonneg_right hn.2)
  · intro k hk
    exact (phi_horizon N (j+k) (by dsimp [N]; omega) _).trans
      (le_add_of_nonneg_left hn.1)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open Set

/-- A deliberately generous fixed constant. It is independent of the
physical scale, translate, and all derivative orders. -/
def kernelRegularityConstant : ℝ := 1000*Real.exp 2

theorem regular_constant_ge : 1000 ≤ kernelRegularityConstant := by
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold kernelRegularityConstant
  linarith

/-- Explicit power comparison for the combined cutoff budget, at the
same horizon as the mixed partial. All factors are bounded separately
so there is no asymptotic or order-dependent choice of C0. -/
theorem kernel_budget_envelope (n : ℕ) :
    kernelJetBudget (n+4) ≤
      (kernelRegularityConstant*((n:ℝ)+2))^(10*(n+4)+5) := by
  let N : ℕ := n+4
  let T : ℝ := kernelRegularityConstant*((n:ℝ)+2)
  let C : ℝ := Real.exp 2
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr (by norm_num)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hT : 1 ≤ T := by
    dsimp [T]; nlinarith [regular_constant_ge,
      mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]
  have hTp : 0 ≤ T := le_trans zero_le_one hT
  have hTbig : 2000 ≤ T := by
    dsimp [T]; nlinarith [regular_constant_ge,
      mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]
  have hC0 : C ≤ kernelRegularityConstant := by dsimp [kernelRegularityConstant,C]; linarith
  have hCT : C ≤ T := by
    dsimp [T]; nlinarith [regular_constant_ge,
      mul_nonneg (show 0 ≤ kernelRegularityConstant by linarith [regular_constant_ge]) hn]
  have hN1 : (N:ℝ)+1 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [regular_constant_ge,mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]
  have hN5 : (N:ℝ)+5 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [regular_constant_ge,mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]
  have hN2 : 2*(N:ℝ)+2 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [regular_constant_ge,mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]
  have hpref : 2*C*((N:ℝ)+1) ≤ T := by
    dsimp [T,N,kernelRegularityConstant]; push_cast
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) hn,
      mul_nonneg (Real.exp_pos 2).le hn, show C = Real.exp 2 from rfl]
  have hpref' : C*((N:ℝ)+1) ≤ T := by
    have : 0 ≤ C*((N:ℝ)+1) := by positivity
    linarith
  have hB : 2*bumpBase N ≤ T^4 := by
    unfold bumpBase
    calc
      _ = 4*(2*(N:ℝ)+2)^3 := by ring
      _ ≤ T*T^3 := by
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hN2 _) (by positivity) hTp
      _ = _ := by ring
  have hR : recipBase N ≤ T^7 := by
    unfold recipBase
    calc
      _ ≤ T^2*T^4*T := by
        have hN : ((N:ℝ)+1)^2 ≤ T^2 := pow_le_pow_left₀ (by positivity) hN1 _
        exact mul_le_mul (mul_le_mul hN hB (by
          exact mul_nonneg (by norm_num) (le_trans zero_le_one (bump_base_ge N))) (by positivity))
          hCT (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hR0 : 0 ≤ recipBase N := le_trans (le_trans zero_le_one (bump_base_ge N)) (recip_base_ge N)
  have h6R : 6*recipBase N ≤ T^8 := by
    calc
      _ ≤ T*T^7 := mul_le_mul (by linarith) hR hR0 hTp
      _ = _ := by ring
  have h2R : 2*recipBase N ≤ T^8 := by linarith
  have hPow8 : (T^8)^N = T^(8*N) := (pow_mul T 8 N).symm
  have hOmega : omegaBudget N ≤ T^(8*N+1) := by
    unfold omegaBudget
    calc
      _ ≤ T*(T^8)^N := by
        exact mul_le_mul hpref (pow_le_pow_left₀ (by positivity) h6R _) (by positivity) hTp
      _ = _ := by rw [hPow8,pow_succ]; ring
  have hTransition : transitionBudget N ≤ T^(8*N+1) := by
    unfold transitionBudget
    calc
      _ ≤ T*(T^8)^N :=
        mul_le_mul hpref' (pow_le_pow_left₀ (by positivity) h2R _) (by positivity) hTp
      _ = _ := by rw [hPow8,pow_succ]; ring
  have hPhi : phiBudget N ≤ T^(10*N+4) := by
    unfold phiBudget
    calc
      _ ≤ T^N*T^(N+3)*T^(8*N+1) := by
        have hTr0 : 0 ≤ transitionBudget N := by
          unfold transitionBudget
          positivity
        apply mul_le_mul _ hTransition hTr0 (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hN5 _)
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  have hOm : omegaBudget N ≤ T^(10*N+4) :=
    hOmega.trans (pow_le_pow_right₀ hT (by omega))
  change omegaBudget N + phiBudget N ≤ T^(10*N+5)
  calc
    _ ≤ 2*T^(10*N+4) := by linarith
    _ ≤ T*T^(10*N+4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The exact paper envelope, with one fixed C0. The arithmetic exponent
21n+91 is bounded by 46(n+2), and C0 is chosen larger than 46. -/
theorem partial_envelope (n : ℕ) :
    3072*(128:ℝ)^n*(kernelJetBudget (n+4))^2 ≤
      Real.rpow (kernelRegularityConstant*((n:ℝ)+2))
        (kernelRegularityConstant*((n:ℝ)+2)) := by
  let T : ℝ := kernelRegularityConstant*((n:ℝ)+2)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hT : 3072 ≤ T := by
    dsimp [T,kernelRegularityConstant]
    -- exp(2) >= 3 by exp(x) >= 1+x
    nlinarith [Real.add_one_le_exp 2,mul_nonneg (Real.exp_pos 2).le hn]
  have hT1 : 1 ≤ T := by linarith
  have hp := kernel_budget_envelope n
  change kernelJetBudget (n+4) ≤ T^(10*(n+4)+5) at hp
  have hB0 : 0 ≤ kernelJetBudget (n+4) :=
    add_nonneg (budget_nonneg _).1 (budget_nonneg _).2
  calc
    _ ≤ T*T^n*(T^(10*(n+4)+5))^2 := by
      exact mul_le_mul (mul_le_mul hT (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ hB0 hp 2) (by positivity) (by positivity)
    _ = T^(21*n+91) := by
      calc
        _ = T^1*T^n*(T^(10*(n+4)+5))^2 := by rw [pow_one]
        _ = T^((1+n)+(10*(n+4)+5)*2) := by rw [← pow_mul,← pow_add,← pow_add]
        _ = _ := by congr 1; omega
    _ ≤ T^(46*(n+2)) := pow_le_pow_right₀ hT1 (by omega)
    _ = Real.rpow T ((46*(n+2):ℕ):ℝ) := (Real.rpow_natCast T _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hT1
      push_cast
      nlinarith [regular_constant_ge,mul_nonneg (sub_nonneg.mpr regular_constant_ge) hn]

/-- Every jet of an all-orders smooth function is again all-orders
smooth. This uses the iterated derivative composition law. -/
theorem iterated_jet_add (f : ℝ → ℝ) (k j : ℕ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (k+j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem smooth_jets (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (j n : ℕ) : ContDiff ℝ n (iteratedDeriv j f) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    rw [iterated_jet_add]
    exact ContDiff.continuous_iteratedDeriv _ (hf (m+j)) (by rfl)
  · intro m hm
    rw [iterated_jet_add]
    exact (hf (m+j+1)).differentiable_iteratedDeriv _ (by exact_mod_cast Nat.lt_succ_self (m+j))

/-- Joint smoothness on the two physical coordinates, rather than just
separate partial differentiability. -/
theorem joint_smooth (a : ℝ) (m : ℤ) (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => outerRescaledKernel omegaJet phiJet 128 a m z.1 z.2) := by
  have hω (j : ℕ) : ContDiff ℝ n (omegaJet j) := by
    change ContDiff ℝ n (fun x => stepJet j x-stepJet j (x-1))
    have h := smooth_jets cutoffStep step_smooth j n
    exact h.sub (h.comp (by fun_prop))
  have hφ (j : ℕ) : ContDiff ℝ n (phiJet j) :=
    smooth_jets cutoffPhi phi_smooth j n
  have hx : ContDiff ℝ n (fun z : ℝ × ℝ => z.1/a-(m:ℝ)) := by fun_prop
  have ht : ContDiff ℝ n (fun z : ℝ × ℝ => z.2/a) := by fun_prop
  have hw (j : ℕ) : ContDiff ℝ n (fun z : ℝ × ℝ => omegaJet j (z.1/a-(m:ℝ))) := (hω j).comp hx
  have hp (j : ℕ) : ContDiff ℝ n (fun z : ℝ × ℝ => phiJet j (z.2/a)) := (hφ j).comp ht
  have h6 : ContDiff ℝ n (fun _ : ℝ × ℝ => (6:ℝ)) := contDiff_const
  have h11 : ContDiff ℝ n (fun _ : ℝ × ℝ => (11:ℝ)) := contDiff_const
  have h128 : ContDiff ℝ n (fun _ : ℝ × ℝ => (128:ℝ)) := contDiff_const
  have hfirst := ((hw 0).mul (hp 4)).sub ((h6.mul (hw 1)).mul (hp 3))
  have hsecond := (hfirst.add ((h11.mul (hw 2)).mul (hp 2))).sub ((h6.mul (hw 3)).mul (hp 1))
  have hreal := h128.mul hsecond
  change ContDiff ℝ n (fun z : ℝ × ℝ => (outerRescaledKernel omegaJet phiJet 128 a m z.1 z.2))
  simpa [outerRescaledKernel,outerKernel,Function.comp_def] using
    (Complex.ofRealCLM.contDiff.comp hreal)

theorem window_regular : WindowRegular kernelRegularityConstant := by
  intro b hb n m
  dsimp
  constructor
  · intro j
    exact joint_smooth _ _ j
  · intro i j x t
    have hscale : 0 < windowScale b n :=
      lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^(-n:ℤ)) (scale_bounds b hb n).1
    have h := partial_explicit (windowScale b n) hscale m i j x t
    have he : 128*windowScale b n = outerDyadicScale (128*b) n := by
      rw [window_scale_eq]
      unfold outerDyadicScale
      ring
    rw [he] at h
    refine h.trans ?_
    have hpos : 0 < outerDyadicScale (128*b) n := by rw [← he]; positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := partial_envelope (i+j)
    push_cast at hh
    exact hh

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal

/-- Existence of a fixed regularity constant, at the exact original
kernel and scale normalization. -/
theorem exists_window_regular : ∃ C0 : ℝ, 1 ≤ C0 ∧ WindowRegular C0 :=
  ⟨kernelRegularityConstant, by linarith [regular_constant_ge], window_regular⟩

/-- The additional hregular parameter is eliminated;
the uniform local estimate hC is still the intended premise. -/
theorem signed_uniform_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, localFormConstant (1/6) kernelRegularityConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (ht : cellMaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ)) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F f b‖ ≤
      387 * (C * cellMaximalIntegral q f) := by
  exact window_signed_uniform_bound F N d kernelRegularityConstant q hq C hC f hf R hR hzero ht
    hdepth window_regular

end TrilinearHilbert.Native

/-! The outer maximal bound uses only the unweighted theorem. -/
namespace TrilinearHilbert.Native
open MeasureTheory Set
open scoped ENNReal

/-- Strong M_q power estimate from the unweighted scalar theorem. -/
theorem window_mq_power (p q : ℝ) (hq : 0 < q) (hpq : q < p) (f : ℝ → ℂ)
    (hf : Measurable (outerDensity q f)) :
    (∫⁻ x, (cellMaximal q f x)^p) ≤ strongMaximalConstant (p/q) * ∫⁻ x, outerDensity p f x := by
  have hp : 0 < p := hq.trans hpq
  have ha : 1 < p/q := (lt_div_iff₀ hq).2 (by simpa using hpq)
  have hqp : q⁻¹*p = p/q := by field_simp
  have hpq' : q*(p/q) = p := by field_simp
  have hd (x : ℝ) : (outerDensity q f x)^(p/q) = outerDensity p f x := by
    change (ENNReal.ofReal (‖f x‖ ^ q))^(p/q) = ENNReal.ofReal (‖f x‖ ^ p)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ← ENNReal.rpow_mul,hpq',ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  calc
    _ = ∫⁻ x, (hlMaximal (outerDensity q f) x)^(p/q) := by
      simp_rw [mq_eq_maximal_root q hq f,← ENNReal.rpow_mul,hqp]
    _ ≤ _ := by
      simpa only [hd] using strong_maximal (p/q) ha (outerDensity q f) hf

/-- The cubic maximal integral in Lemma 2.4, without the weighted
maximal theorem or the extrapolation theorem as hypotheses. -/
theorem maximal_integral_cubic (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞)
    (hA : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A)
    (hf : ∀ j, Measurable (outerDensity q (f j))) :
    cellMaximalIntegral q f ≤ A*(strongMaximalConstant (3/q)) *
      (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
      (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
      (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ) := by
  let C := strongMaximalConstant (3/q)
  let c := C^(1/3:ℝ)
  have h (j : Fin 4) := ENNReal.rpow_le_rpow (window_mq_power 3 q hq hq3 (f j) (hf j))
    (by norm_num : 0 ≤ (1/3:ℝ))
  have h' (j : Fin 4) : (∫⁻ x, (cellMaximal q (f j) x)^(3:ℝ))^(1/3:ℝ) ≤
      c * (∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ) := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)),c,C] using h j
  have hc : c*c*c = C := by
    dsimp [c]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : 0 ≤ (1/3:ℝ)),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)+(1/3:ℝ)) (by norm_num : 0 ≤ (1/3:ℝ))]
    norm_num
  calc
    _ ≤ _ := maximal_integral_holder q hq f A hA
    _ ≤ A * ((c * (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) :=
      _root_.mul_le_mul_right (mul_le_mul' (mul_le_mul' (h' 1) (h' 2)) (h' 3)) A
    _ = _ := by
      change _ = A*C * _ * _ * _
      rw [← hc]
      ac_rfl

theorem signed_cubic_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (q : ℝ) (hq : 2 ≤ q) (hq3 : q < 3) (C : ℝ≥0∞)
    (hC : ∀ n, localFormConstant (1/6) kernelRegularityConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (hm : ∀ j, Measurable (outerDensity q (f j)))
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (A : ℝ≥0∞) (hA : A ≠ ⊤) (hbound : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A)
    (h3 : ∀ j : Fin 4, (∫⁻ x, outerDensity 3 (f j) x) ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ)) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * signedTranslateSum F f b‖ ≤
      387 * (C * (A*(strongMaximalConstant (3/q)) *
        (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) := by
  have hq0 : 0 < q := by linarith
  have hb := maximal_integral_cubic q hq0 hq3 f A hbound hm
  have hc := (strong_constant_finite (3/q) ((lt_div_iff₀ hq0).2 (by simpa using hq3))).ne
  have hr (j : Fin 4) : ((∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ)) ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1/3:ℝ))).2 (lt_top_iff_ne_top.mpr (h3 j))).ne
  have ht : cellMaximalIntegral q f ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hb
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA hc) (hr 1)) (hr 2)) (hr 3))))
  exact (signed_uniform_bound F N d q hq C hC f hf R hR hzero ht hdepth).trans
    (_root_.mul_le_mul_right (_root_.mul_le_mul_right hb C) 387)

end TrilinearHilbert.Native

/-!
Finite continuous reconstruction for the progression
integrand (paper Lemma 2.4, pp. 5–6). Bounded measurable test data are
used here; this includes compact bounded slot zero and Schwartz slots
1–3.
-/
namespace TrilinearHilbert.Native
open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators

/-- A bounded measurable function supported on a compact set is integrable. -/
theorem integrable_compact_bound {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (K : Set X) (hK : IsCompact K) (G : X → ℂ) (hm : Measurable G)
    (B : ℝ) (hb : ∀ z ∈ K, ‖G z‖ ≤ B)
    (hz : ∀ z ∉ K, G z = 0) : Integrable G μ := by
  have hi : IntegrableOn G K μ := by
    apply IntegrableOn.of_bound hK.measure_lt_top hm.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hK.measurableSet] with z h
    exact hb z h
  exact hi.integrable_of_forall_notMem_eq_zero hz

/-- The four-input product in the exact progression coordinates. -/
def windowProgression (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)

theorem progression_measurable (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) : Measurable (windowProgression f) := by
  unfold windowProgression
  apply Finset.measurable_prod _
  intro j _
  apply (hf j).comp
  unfold progressionCoordinate
  fun_prop

theorem progression_bound (f : Fin 4 → ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (z : ℝ × ℝ) : ‖windowProgression f z‖ ≤ B^4 := by
  rw [windowProgression, norm_prod]
  calc
    _ ≤ ∏ _j : Fin 4, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
    _ = _ := by simp

theorem progression_zero (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ)
    (h : f 0 z.1 = 0) : windowProgression f z = 0 := by
  simp [windowProgression, Fin.prod_univ_succ, progressionCoordinate, h]

/-- Local kernel support in the t variable, independent of translate. -/
theorem kernel_time_zero (a : ℝ) (ha : 0 < a) (m : ℤ) (x t : ℝ)
    (ht : 3*a < |t|) : outerRescaledKernel omegaJet phiJet 128 a m x t = 0 := by
  have h : 3 ≤ |t/a| := by
    rw [abs_div, abs_of_pos ha]
    exact (le_div_iff₀ ha).2 (le_of_lt ht)
  have hz (k : ℕ) : phiJet k (t/a) = 0 := phi_jet_support k _ h
  simp [outerRescaledKernel, outerKernel, hz]

theorem local_integrable (a : ℝ) (ha : 0 < a) (m : ℤ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (localIntegrand (outerRescaledKernel omegaJet phiJet 128 a m) f)
      (volume : Measure (ℝ × ℝ)) := by
  let K := Icc (-R) R ×ˢ Icc (-(3*a)) (3*a)
  let w := outerRescaledKernel omegaJet phiJet 128 a m
  have hw : Continuous (fun z : ℝ × ℝ => w z.1 z.2) :=
    (joint_smooth a m 0).continuous
  have hm : Measurable (localIntegrand w f) := hw.measurable.mul (progression_measurable f hf)
  refine integrable_compact_bound volume K (isCompact_Icc.prod isCompact_Icc)
    _ hm (3072*(kernelJetBudget 4)^2*B^4) ?_ ?_
  · intro z _
    have hk : ‖w z.1 z.2‖ ≤ 3072*(kernelJetBudget 4)^2 := by
      simpa [w, kernelPartial] using partial_explicit a ha m 0 0 z.1 z.2
    change ‖w z.1 z.2 * windowProgression f z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hk (progression_bound f B hB hb z) (norm_nonneg _) (by positivity)
  · intro z hz
    by_cases hx : |z.1| ≤ R
    · have ht : 3*a < |z.2| := by
        by_contra! ht
        exact hz ⟨abs_le.mp hx,abs_le.mp ht⟩
      simp [localIntegrand,w,kernel_time_zero a ha m z.1 z.2 ht]
    · change w z.1 z.2 * windowProgression f z = 0
      rw [progression_zero f z (hzero _ (lt_of_not_ge hx)),mul_zero]

theorem fixed_scale_integral (a : ℝ) (ha : 0 < a) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/a + (M:ℝ) - (i:ℝ)) (t/a)) = phiJet 4 (t/a)) :
    (∑ i ∈ Finset.range (2*M+1), ((128*a:ℝ):ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel omegaJet phiJet 128 a ((i:ℤ)-(M:ℤ))) f) =
      (a:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (phiJet 4 (z.2/a):ℂ) * windowProgression f z := by
  exact window_fixed_scale_integral a ha M f R hzero hwindow
    (fun i _ => local_integrable a ha _ f hf B R hB hb hzero)

/-- The b-slice, extended by zero off the scale interval. The b^(-2) factor is exactly db/b times the physical
a^(-1). -/
def scaleDensity (s : ℝ) (f : Fin 4 → ℝ → ℂ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  (Icc (1:ℝ) 2).indicator (fun b =>
    (scaleSlice (phiJet 4) s p.2.2 b : ℂ) * windowProgression f p.2) p.1

/-- Compact support and an explicit uniform bound on the joint (b,x,t)
integrand. -/
theorem joint_scale_integrable (s : ℝ) (hs : 0 < s)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (scaleDensity s f) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  let K := Icc (1:ℝ) 2 ×ˢ (Icc (-R) R ×ˢ Icc (-(6*s)) (6*s))
  have hφ : Continuous (phiJet 4) :=
    ContDiff.continuous_iteratedDeriv 4 (phi_smooth 4) (by rfl)
  have hslice : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      (scaleSlice (phiJet 4) s p.2.2 p.1 : ℂ) * windowProgression f p.2) := by
    apply Measurable.mul _ ((progression_measurable f hf).comp measurable_snd)
    unfold scaleSlice
    fun_prop
  have he : scaleDensity s f = (Prod.fst ⁻¹' Icc (1:ℝ) 2).indicator
      (fun p : ℝ × (ℝ × ℝ) =>
        (scaleSlice (phiJet 4) s p.2.2 p.1 : ℂ) * windowProgression f p.2) := by
    funext p
    by_cases hp : p.1 ∈ Icc (1:ℝ) 2 <;> simp [scaleDensity,hp]
  have hm : Measurable (scaleDensity s f) := by
    rw [he]
    exact hslice.indicator (measurable_fst measurableSet_Icc)
  refine integrable_compact_bound volume K (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    _ hm ((phiBudget 4 / s)*B^4) ?_ ?_
  · intro p hp
    have hbp : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
    have hsq : 1 ≤ p.1^2 := by nlinarith [hp.1.1, sq_nonneg (p.1-1)]
    have hd : s ≤ p.1^2*s := by
      simpa using mul_le_mul_of_nonneg_right hsq hs.le
    have hpos : 0 < p.1^2*s := hs.trans_le hd
    have hphi : |phiJet 4 (p.2.2/(p.1*s))| ≤ phiBudget 4 := phi_horizon 4 4 le_rfl _
    have hbudget : 0 ≤ phiBudget 4 := (abs_nonneg _).trans hphi
    have hsl : |scaleSlice (phiJet 4) s p.2.2 p.1| ≤ phiBudget 4 / s := by
      unfold scaleSlice
      rw [abs_div,abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right hphi hpos.le).trans (div_le_div_of_nonneg_left hbudget hs hd)
    rw [scaleDensity,indicator_of_mem hp.1,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hsl (progression_bound f B hB hb _) (norm_nonneg _) (div_nonneg hbudget hs.le)
  · intro p hp
    by_cases hscale : p.1 ∈ Icc (1:ℝ) 2
    · rw [scaleDensity,indicator_of_mem hscale]
      by_cases hx : |p.2.1| ≤ R
      · have ht : 6*s < |p.2.2| := by
          by_contra! ht
          exact hp ⟨hscale,abs_le.mp hx,abs_le.mp ht⟩
        have hpos : 0 < p.1*s := mul_pos (by linarith [hscale.1]) hs
        have hbig : 3 ≤ |p.2.2/(p.1*s)| := by
          rw [abs_div,abs_of_pos hpos]
          apply (le_div_iff₀ hpos).2
          have hh := mul_le_mul_of_nonneg_right hscale.2 hs.le
          linarith
        simp [scaleSlice,phi_jet_support 4 _ hbig]
      · rw [progression_zero f p.2 (hzero _ (lt_of_not_ge hx)),mul_zero]
    · simp [scaleDensity,hscale]

/-- Exact swap of the scale parameter and the two-dimensional Lebesgue
integral. All integrability hypotheses are constructed above. -/
theorem scale_fubini (s : ℝ) (hs : 0 < s)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    (∫ b in Icc (1:ℝ) 2, ∫ z : ℝ × ℝ,
      (scaleSlice (phiJet 4) s z.2 b : ℂ) * windowProgression f z) =
    ∫ z : ℝ × ℝ, ∫ b in Icc (1:ℝ) 2,
      (scaleSlice (phiJet 4) s z.2 b : ℂ) * windowProgression f z := by
  have hi := joint_scale_integrable s hs f hf B R hB hb hzero
  rw [Measure.volume_eq_prod] at hi
  have h := integral_integral_swap (f := fun b z => scaleDensity s f (b,z)) hi
  have hl (b : ℝ) : (∫ z : ℝ × ℝ, scaleDensity s f (b,z)) =
      (Icc (1:ℝ) 2).indicator (fun b => ∫ z : ℝ × ℝ,
        (scaleSlice (phiJet 4) s z.2 b : ℂ) * windowProgression f z) b := by
    by_cases hb' : b ∈ Icc (1:ℝ) 2 <;> simp [scaleDensity,hb']
  simp_rw [hl,MeasureTheory.integral_indicator measurableSet_Icc] at h
  simpa only [scaleDensity,MeasureTheory.integral_indicator measurableSet_Icc] using h

theorem scale_weight_identity (b t : ℝ) (n : ℤ)
    (hb : 0 < b) :
    (b:ℂ)⁻¹ * (windowScale b n:ℂ)⁻¹ *
      (phiJet 4 (t/windowScale b n):ℂ) =
      (scaleSlice (phiJet 4) ((2:ℝ)^(-n:ℤ)) t b : ℂ) := by
  rw [window_scale_eq]
  unfold scaleSlice
  push_cast
  have hc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (((2:ℝ)^(-n:ℤ):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show (2:ℝ)^(-n:ℤ) ≠ 0 by positivity)
  field_simp [hc,hd] <;> ring

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators

/-- Oddness of the fourth derivative gives the exact removable value at
zero in the scalar scale identity. -/
theorem phi_fourth_zero : phiJet 4 0 = 0 := by
  have he : (fun t => cutoffPhi (-t)) = fun t => -cutoffPhi t := funext phi_odd
  have h := iteratedDeriv_comp_neg 4 cutoffPhi (0:ℝ)
  rw [he] at h
  have hn : iteratedDeriv 4 (fun t => -cutoffPhi t) 0 = -iteratedDeriv 4 cutoffPhi 0 := by simp
  rw [hn] at h
  norm_num [smul_eq_mul] at h
  change phiJet 4 0 = 0
  linarith

/-- Scalar integration in b at every t, including the totalized value
at t=0. This is the signed scale multiplier, with its paper orientation. -/
theorem scalar_window (t : ℝ) (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in Icc (1:ℝ) 2,
      scaleSlice (phiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (phiJet 3 (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-phiJet 3 (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  by_cases ht : t = 0
  · simp [ht,scaleSlice,phi_fourth_zero]
  · simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact dyadic_telescope t ht d N

/-- One complete physical-depth contribution, integrated in b after
summing all spatial translates in the common finite window. -/
def depthIntegral (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ) : ℂ :=
  ∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
    ∑ i ∈ Finset.range (2*M+1), (outerDyadicScale (128*b) n:ℂ) *
      fourLinearLocalForm (outerDyadicScale (128*b) n)
        (outerRescaledKernel omegaJet phiJet 128 (windowScale b n) ((i:ℤ)-(M:ℤ))) f

/-- Identification of the signed, weighted depth contribution with the
integral of the scalar scale density. M is chosen uniformly over
b by the already established finite spatial window lemma. -/
theorem depth_integral_identity (n : ℤ) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/windowScale b n + (M:ℝ) - (i:ℝ)) (t/windowScale b n)) =
        phiJet 4 (t/windowScale b n)) :
    depthIntegral n M f = ∫ z : ℝ × ℝ, ∫ b in Icc (1:ℝ) 2,
      (scaleSlice (phiJet 4) ((2:ℝ)^(-n:ℤ)) z.2 b:ℂ) * windowProgression f z := by
  unfold depthIntegral
  rw [← scale_fubini _ (by positivity) f hf B R hB hb hzero]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hbi
  have hbp : 0 < b := by linarith [hbi.1]
  have ha : 0 < windowScale b n := by rw [window_scale_eq]; positivity
  have hr : outerDyadicScale (128*b) n = 128*windowScale b n := by
    unfold windowScale
    ring
  conv_lhs => rw [hr, fixed_scale_integral _ ha M f hf B R hB hb hzero (hwindow b hbi)]
  rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with z
  rw [← mul_assoc,scale_weight_identity b z.2 n hbp]

/-- No Fubini assumption
is passed through the theorem interface. -/
theorem consecutive_reconstruction (d : ℤ) (N : ℕ)
    (M : ℕ → ℕ) (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ k ∈ Finset.range N, ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M k+1), outerKernel omegaJet phiJet
        (x/windowScale b (d+(k:ℤ)) + (M k:ℝ) - (i:ℝ))
        (t/windowScale b (d+(k:ℤ)))) = phiJet 4 (t/windowScale b (d+(k:ℤ)))) :
    (∑ k ∈ Finset.range N, depthIntegral (d+(k:ℤ)) (M k) f) =
      ∫ z : ℝ × ℝ,
        (((phiJet 3 (z.2/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))) -
           phiJet 3 (z.2/(2*(2:ℝ)^(-d:ℤ)))) / z.2 : ℝ):ℂ) * windowProgression f z := by
  let G (k : ℕ) (z : ℝ × ℝ) := ∫ b in Icc (1:ℝ) 2,
    (scaleSlice (phiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) z.2 b:ℂ) * windowProgression f z
  have hG (k : ℕ) : Integrable (G k) (volume : Measure (ℝ × ℝ)) := by
    have h := joint_scale_integrable ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) (by positivity)
      f hf B R hB hb hzero
    rw [Measure.volume_eq_prod] at h
    have hi := h.integral_prod_right
    simpa only [G,scaleDensity,MeasureTheory.integral_indicator measurableSet_Icc] using hi
  calc
    _ = ∑ k ∈ Finset.range N, ∫ z, G k z := by
      apply Finset.sum_congr rfl
      intro k hk
      exact depth_integral_identity (d+(k:ℤ)) (M k) f hf B R hB hb hzero (hwindow k hk)
    _ = ∫ z, ∑ k ∈ Finset.range N, G k z := by
      rw [integral_finsetSum _ (fun k _ => hG k)]
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with z
      simp only [G, MeasureTheory.integral_mul_const, ← Finset.sum_mul, integral_complex_ofReal, ← Complex.ofReal_sum]
      rw [scalar_window]

/-- Construct the spatial windows rather than assume their existence. This is the finite, unpaired continuous
reconstruction statement. -/
theorem exists_consecutive_reconstruction (d : ℤ) (N : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    ∃ M : ℕ → ℕ,
      (∑ k ∈ Finset.range N, depthIntegral (d+(k:ℤ)) (M k) f) =
      ∫ z : ℝ × ℝ,
        (((phiJet 3 (z.2/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))) -
           phiJet 3 (z.2/(2*(2:ℝ)^(-d:ℤ)))) / z.2 : ℝ):ℂ) * windowProgression f z := by
  classical
  let M (k : ℕ) := Classical.choose (uniform_spatial_window R hR (d+(k:ℤ)))
  refine ⟨M,consecutive_reconstruction d N M f hf B R hB hb hzero ?_⟩
  intro k _
  exact Classical.choose_spec (uniform_spatial_window R hR (d+(k:ℤ)))

end TrilinearHilbert.Native

/-!
Bridge the reconstructed finite windows to the
uniform C_N estimate, with a cofinal symmetric dyadic scale sequence.
-/
namespace TrilinearHilbert.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-- Inject a physical-depth translate index into the original finite family. -/
def depthEmbedding (d : ℤ) (k M : ℕ) : ℕ ↪ ℤ × ℤ where
  toFun i := (d+(k:ℤ),(i:ℤ)-(M:ℤ))
  inj' := by
    intro i j h
    have hh := congrArg Prod.snd h
    simp at hh
    exact_mod_cast hh

def depthFamily (d : ℤ) (k M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (2*M+1)).map (depthEmbedding d k M)

def windowFamily (d : ℤ) (N : ℕ) (M : ℕ → ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range N).biUnion (fun k => depthFamily d k (M k))

theorem depth_family_mem (d : ℤ) (k M : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ depthFamily d k M) : p.1 = d+(k:ℤ) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hp
  exact (congrArg Prod.fst hi).symm

theorem family_depth (d : ℤ) (N : ℕ) (M : ℕ → ℕ) (p : ℤ × ℤ)
    (hp : p ∈ windowFamily d N M) : d ≤ p.1 ∧ p.1 < d+(N:ℤ) := by
  obtain ⟨k,hk,hp'⟩ := Finset.mem_biUnion.mp hp
  rw [depth_family_mem d k (M k) p hp']
  have hk' : k < N := Finset.mem_range.mp hk
  constructor <;> omega

/-- Exact regrouping; different depths have disjoint translate families. -/
theorem signed_family (d : ℤ) (N : ℕ) (M : ℕ → ℕ)
    (f : Fin 4 → ℝ → ℂ) (b : ℝ) :
    signedTranslateSum (windowFamily d N M) f b =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2*M k+1),
        (outerDyadicScale (128*b) (d+(k:ℤ)):ℂ) *
        fourLinearLocalForm (outerDyadicScale (128*b) (d+(k:ℤ)))
          (outerRescaledKernel omegaJet phiJet 128
            (windowScale b (d+(k:ℤ))) ((i:ℤ)-(M k:ℤ))) f := by
  classical
  have hdis : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => depthFamily d k (M k)) := by
    intro k hk l hl hkl
    apply Finset.disjoint_left.mpr
    intro p hp hpl
    have h1 := depth_family_mem d k (M k) p hp
    have h2 := depth_family_mem d l (M l) p hpl
    exact hkl (by omega)
  unfold signedTranslateSum windowFamily
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro k _
  rw [depthFamily,Finset.sum_map] <;> rfl

def depthSlice (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℂ :=
  (b:ℂ)⁻¹ * ∑ i ∈ Finset.range (2*M+1), (outerDyadicScale (128*b) n:ℂ) *
    fourLinearLocalForm (outerDyadicScale (128*b) n)
      (outerRescaledKernel omegaJet phiJet 128 (windowScale b n) ((i:ℤ)-(M:ℤ))) f

theorem depth_slice_eq (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hw : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/windowScale b n + (M:ℝ) - (i:ℝ)) (t/windowScale b n)) =
        phiJet 4 (t/windowScale b n)) (b : ℝ) (hbi : b ∈ Icc (1:ℝ) 2) :
    depthSlice n M f b = ∫ z : ℝ × ℝ,
      (scaleSlice (phiJet 4) ((2:ℝ)^(-n:ℤ)) z.2 b:ℂ) * windowProgression f z := by
  have hbp : 0 < b := by linarith [hbi.1]
  have ha : 0 < windowScale b n := by rw [window_scale_eq]; positivity
  have hr : outerDyadicScale (128*b) n = 128*windowScale b n := by
    unfold windowScale
    ring
  unfold depthSlice
  rw [hr, fixed_scale_integral _ ha M f hf B R hB hb hzero (hw b hbi)]
  rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with z
  rw [← mul_assoc,scale_weight_identity b z.2 n hbp]

/-- Integrability of each depth as a function of b, from the joint density. -/
theorem depth_slice_integrable (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hw : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel omegaJet phiJet
        (x/windowScale b n + (M:ℝ) - (i:ℝ)) (t/windowScale b n)) =
        phiJet 4 (t/windowScale b n)) :
    IntegrableOn (depthSlice n M f) (Icc (1:ℝ) 2) := by
  have h := joint_scale_integrable ((2:ℝ)^(-n:ℤ)) (by positivity)
    f hf B R hB hb hzero
  rw [Measure.volume_eq_prod] at h
  have hi := h.integral_prod_left
  have he : (fun b => ∫ z : ℝ × ℝ, scaleDensity ((2:ℝ)^(-n:ℤ)) f (b,z)) =
      (Icc (1:ℝ) 2).indicator (depthSlice n M f) := by
    funext b
    by_cases hbi : b ∈ Icc (1:ℝ) 2
    · simp only [scaleDensity,Set.indicator_of_mem hbi]
      exact (depth_slice_eq n M f hf B R hB hb hzero hw b hbi).symm
    · simp [scaleDensity,hbi]
  rw [he] at hi
  exact (integrable_indicator_iff measurableSet_Icc).mp hi

/-- Unpaired scale window with the exact signed endpoint convention. -/
def rawKernel (A B t : ℝ) : ℂ :=
  (((phiJet 3 (t/A) - phiJet 3 (t/B))/t : ℝ):ℂ)

def rawWindow (A B : ℝ) (f : Fin 4 → ℝ → ℂ) : ℂ :=
  ∫ z : ℝ × ℝ, rawKernel A B z.2 * windowProgression f z

theorem reconstructed_uniform (d : ℤ) (N : ℕ)
    (q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, localFormConstant (1/6) kernelRegularityConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (hlp : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) (ht : cellMaximalIntegral q f ≠ ⊤) :
    ENNReal.ofReal ‖rawWindow (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))
      (2*(2:ℝ)^(-d:ℤ)) f‖ ≤ 387 * (C * cellMaximalIntegral q f) := by
  classical
  let M (k : ℕ) := Classical.choose (uniform_spatial_window R hR (d+(k:ℤ)))
  have hw (k : ℕ) := Classical.choose_spec (uniform_spatial_window R hR (d+(k:ℤ)))
  have hi (k : ℕ) : IntegrableOn (depthSlice (d+(k:ℤ)) (M k) f) (Icc (1:ℝ) 2) :=
    depth_slice_integrable _ _ f hf B R hB hb hzero (hw k)
  have he := consecutive_reconstruction d N M f hf B R hB hb hzero (fun k _ => hw k)
  have hs : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
      signedTranslateSum (windowFamily d N M) f b) =
      ∑ k ∈ Finset.range N, depthIntegral (d+(k:ℤ)) (M k) f := by
    have heq (b : ℝ) : (b:ℂ)⁻¹ * signedTranslateSum (windowFamily d N M) f b =
        ∑ k ∈ Finset.range N, depthSlice (d+(k:ℤ)) (M k) f b := by
      rw [signed_family,Finset.mul_sum] <;> rfl
    simp_rw [heq]
    rw [integral_finsetSum _ (fun k _ => hi k)] <;> rfl
  have hr : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
      signedTranslateSum (windowFamily d N M) f b) =
      rawWindow (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)) (2*(2:ℝ)^(-d:ℤ)) f :=
    hs.trans he
  rw [← hr]
  exact signed_uniform_bound _ N d q hq C hC f hlp R hR hzero ht
    (family_depth d N M)

/-- Raw integrability obtained from the integrated scale slices themselves. -/
theorem window_raw_integrable (d : ℤ) (N : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (fun z : ℝ × ℝ => rawKernel
      (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)) (2*(2:ℝ)^(-d:ℤ)) z.2 * windowProgression f z) := by
  let G (k : ℕ) (z : ℝ × ℝ) := ∫ b in Icc (1:ℝ) 2,
    (scaleSlice (phiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) z.2 b:ℂ) * windowProgression f z
  have hG (k : ℕ) : Integrable (G k) (volume : Measure (ℝ × ℝ)) := by
    have h := joint_scale_integrable ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) (by positivity)
      f hf B R hB hb hzero
    rw [Measure.volume_eq_prod] at h
    have hi := h.integral_prod_right
    simpa only [G,scaleDensity,MeasureTheory.integral_indicator measurableSet_Icc] using hi
  have hi : Integrable (fun z => ∑ k ∈ Finset.range N, G k z) :=
    integrable_finsetSum _ (fun k _ => hG k)
  apply hi.congr
  filter_upwards [] with z
  simp only [G,integral_mul_const,← Finset.sum_mul,integral_complex_ofReal,← Complex.ofReal_sum]
  rw [scalar_window] <;> rfl

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-- Compact bounded test in slot zero and the original Schwartz inputs. -/
def testInputs (f : ℝ → ℂ) (a b c : SchwartzFn) : Fin 4 → ℝ → ℂ :=
  ![f,(fun x => a x),(fun x => b x),(fun x => c x)]

theorem test_measurable (f : ℝ → ℂ) (hf : Measurable f) (a b c : SchwartzFn) :
    ∀ j, Measurable (testInputs f a b c j) := by
  intro j
  fin_cases j <;> simp [testInputs] <;> first | exact hf | exact Continuous.measurable (by fun_prop)

theorem test_bounded (f : ℝ → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖testInputs f a b c j x‖ ≤ B := by
  let A := (SchwartzMap.seminorm ℝ 0 0) a
  let B := (SchwartzMap.seminorm ℝ 0 0) b
  let C := (SchwartzMap.seminorm ℝ 0 0) c
  have ha : 0 ≤ A := by positivity
  have hb' : 0 ≤ B := by positivity
  have hc : 0 ≤ C := by positivity
  refine ⟨1+A+B+C,by positivity,?_⟩
  intro j x
  fin_cases j
  · exact (hb x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm a x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm b x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm c x).trans (by linarith)

/-- Compact support supplies the finite-measure hypothesis of MemLp.of_bound. -/
theorem compact_test_memLp (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (R : ℝ) (hz : ∀ x, R < |x| → f x = 0)
    (p : ℝ≥0∞) : MemLp f p volume := by
  let S := Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Icc
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact isCompact_Icc.measure_lt_top⟩
  have hi : MemLp f p ((volume : Measure ℝ).restrict S) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have he : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      apply (hz x _).symm
      exact lt_of_not_ge (fun h => hx (abs_le.mp h))
  rw [← he]
  exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hi

theorem test_memLp (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (R : ℝ) (hz : ∀ x, R < |x| → f x = 0)
    (a b c : SchwartzFn) (p : ℝ≥0∞) : ∀ j, MemLp (testInputs f a b c j) p volume := by
  intro j
  fin_cases j
  · exact compact_test_memLp f hf hb R hz p
  · exact a.eLpNorm_lt_top p volume
  · exact b.eLpNorm_lt_top p volume
  · exact c.eLpNorm_lt_top p volume

/-- Reflect the raw plus progression: the minus-oriented multiplier is
psi(t/B)-psi(t/A), with precisely one half of the paired numerator. -/
def windowMultiplier (A B t : ℝ) : ℝ := phiJet 3 (t/B) - phiJet 3 (t/A)

def pairedWindow (A B : ℝ) (f : ℝ → ℂ) (a b c : SchwartzFn) : ℂ :=
  (2:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (windowMultiplier A B z.2 : ℂ) *
    (f z.1 * pvPair a b c z.1 z.2) ∂((volume : Measure ℝ).prod volume)

theorem reflect_pointwise (A B : ℝ) (f : ℝ → ℂ) (a b c : SchwartzFn) (x t : ℝ) :
    rawKernel A B t * windowProgression (testInputs f a b c) (x,t) +
    rawKernel A B (-t) * windowProgression (testInputs f a b c) (x,-t) =
      (windowMultiplier A B t:ℂ) * (f x * pvPair a b c x t) := by
  simp [rawKernel,windowProgression,testInputs,windowMultiplier,
    Fin.prod_univ_succ,progressionCoordinate,pvPair,pairedHilbertKernel,
    symmetricTripleNumerator,neg_div,phi_third_even,div_eq_mul_inv,mul_neg] <;> ring

theorem raw_eq_paired (A B : ℝ) (f : ℝ → ℂ) (a b c : SchwartzFn)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hi : Integrable (fun z : ℝ × ℝ => rawKernel A B z.2 *
      windowProgression (testInputs f a b c) z)) :
    rawWindow A B (testInputs f a b c) = pairedWindow A B f a b c := by
  let K (z : ℝ × ℝ) := rawKernel A B z.2 * windowProgression (testInputs f a b c) z
  let G (z : ℝ × ℝ) := (windowMultiplier A B z.2:ℂ) * (f z.1 * pvPair a b c z.1 z.2)
  have hK : Integrable K ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi
  have hslice : ∀ᵐ x ∂(volume : Measure ℝ), Integrable (fun t => K (x,t)) := by
    exact hK.prod_right_ae
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    have hbase := outer_test_pair_integrable f hf hb a b c
    obtain ⟨M,hM0,hM⟩ := phi_third_bounded
    have hc : Continuous (phiJet 3) :=
      ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
    have hm : Measurable (fun z : ℝ × ℝ => (windowMultiplier A B z.2:ℂ)) := by
      unfold windowMultiplier
      fun_prop
    apply (hbase.norm.const_mul (2*M)).mono' (hm.aestronglyMeasurable.mul hbase.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖(windowMultiplier A B z.2:ℂ) * (f z.1 * pvPair a b c z.1 z.2)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold windowMultiplier
    have hh := abs_sub_le (phiJet 3 (z.2/B)) 0 (phiJet 3 (z.2/A))
    rw [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by linarith [hM (z.2/B),hM (z.2/A)])
  have he : (∫ z, G z ∂((volume : Measure ℝ).prod volume)) = 2 * ∫ z, K z ∂((volume : Measure ℝ).prod volume) := by
    rw [integral_prod _ hG,integral_prod _ hK,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    have hp : (fun t => G (x,t)) = fun t => K (x,t) + K (x,-t) := by
      funext t
      exact (reflect_pointwise A B f a b c x t).symm
    rw [hp,integral_add hx hx.comp_neg,integral_neg_eq_self (fun t => K (x,t)) volume]
    ring
  unfold rawWindow pairedWindow
  rw [Measure.volume_eq_prod]
  change (∫ z, K z ∂((volume : Measure ℝ).prod volume)) = _
  rw [show (fun z : ℝ × ℝ => (windowMultiplier A B z.2:ℂ) * (f z.1 * pvPair a b c z.1 z.2)) = G from rfl,he]
  ring

/-- Exact symmetric dyadic endpoints: depths [1-n,1+n) give scales
[2^(-n),2^n]. No rounding of an arbitrary continuous window is needed. -/
theorem dyadic_endpoints (n : ℕ) :
    2*(2:ℝ)^(-((1-(n:ℤ))+((2*n:ℕ):ℤ)):ℤ) = ((2:ℝ)^n)⁻¹ ∧
    2*(2:ℝ)^(-(1-(n:ℤ)):ℤ) = (2:ℝ)^n := by
  constructor
  · have he : (-((1-(n:ℤ))+((2*n:ℕ):ℤ)):ℤ) = -1-(n:ℤ) := by push_cast; ring
    rw [he,sub_eq_add_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_neg_one,zpow_neg,zpow_natCast]
    norm_num <;> ring
  · have he : (-(1-(n:ℤ)):ℤ) = -1+(n:ℤ) := by ring
    rw [he,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
    norm_num <;> ring

/-- Pointwise cofinal multiplier convergence, using compact support. -/
theorem dyadic_multiplier_limit (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => windowMultiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) t) atTop
      (𝓝 (phiJet 3 0)) := by
  have hr : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hs : Tendsto (fun n : ℕ => t/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul
      (tendsto_inv_atTop_zero.comp hr)
  have hc : Continuous (phiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
  have h1 := hc.continuousAt.tendsto.comp hs
  have hz : ∀ᶠ n : ℕ in atTop, phiJet 3 (t/((2:ℝ)^n)⁻¹) = 0 := by
    filter_upwards [(tendsto_atTop.1 hr) (3/|t|+1)] with n hn
    apply phi_jet_support 3
    rw [div_inv_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    have hh : 3/|t| ≤ (2:ℝ)^n := by linarith
    simpa [mul_comm] using (div_le_iff₀ (abs_pos.mpr ht)).1 hh
  have h2 : Tendsto (fun n : ℕ => phiJet 3 (t/((2:ℝ)^n)⁻¹)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono (fun n hn => hn.symm))
  simpa [windowMultiplier] using h1.sub h2

/-- Dominated convergence on the cofinal dyadic windows. The integrable
majorant is the original paired Schwartz kernel, independent of n. -/
theorem dyadic_paired_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    Tendsto (fun n : ℕ => pairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c)
      atTop (𝓝 ((6:ℂ)* ∫ x, f x * pvT a b c x)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let G (z : ℝ × ℝ) := f z.1 * pvPair a b c z.1 z.2
  obtain ⟨M,hM0,hM⟩ := phi_third_bounded
  have hG : Integrable G μ := outer_test_pair_integrable f hf hb a b c
  have hc : Continuous (phiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (phi_smooth 3) (by rfl)
  have hlim : Tendsto (fun n : ℕ => ∫ z, (windowMultiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) z.2:ℂ) * G z ∂μ)
      atTop (𝓝 (∫ z, (6:ℂ)*G z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (2*M)*‖G z‖)
    · intro n
      have hm : Measurable (fun z : ℝ × ℝ => (windowMultiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) z.2:ℂ)) := by
        unfold windowMultiplier
        fun_prop
      exact hm.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · exact hG.norm.const_mul _
    · intro n
      filter_upwards [] with z
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold windowMultiplier
      have hh := abs_sub_le (phiJet 3 (z.2/(2:ℝ)^n)) 0 (phiJet 3 (z.2/((2:ℝ)^n)⁻¹))
      rw [sub_zero,zero_sub,abs_neg] at hh
      exact hh.trans (by linarith [hM (z.2/(2:ℝ)^n),hM (z.2/((2:ℝ)^n)⁻¹)])
    · filter_upwards [] with z
      by_cases ht : z.2 = 0
      · have h0 : G z = 0 := by simp [G,pvPair,ht,pairedHilbertKernel_zero]
        simp [h0]
      · have h := dyadic_multiplier_limit z.2 ht
        have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
        simpa [phi_third_at_zero] using h'.mul (tendsto_const_nhds (x := G z))
  have he : (2:ℂ)⁻¹ * (∫ z, (6:ℂ)*G z ∂μ) = (6:ℂ)* ∫ x, f x * pvT a b c x := by
    rw [integral_const_mul,integral_prod _ hG]
    simp only [G,pvT,integral_const_mul]
    rw [show (fun x => f x * ((2:ℂ)⁻¹ * ∫ t, pvPair a b c x t)) =
      fun x => (2:ℂ)⁻¹ * (f x * ∫ t, pvPair a b c x t) from by funext x; ring,integral_const_mul]
    ring
  rw [← he]
  exact (tendsto_const_nhds (x := (2:ℂ)⁻¹)).mul hlim

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

theorem test_maximal (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : SchwartzFn) :
    cellMaximalIntegral q (testInputs f a b c) ≤
      strongMaximalConstant (3/q) * ENNReal.ofReal ‖schwartzEmbedding a‖ *
        ENNReal.ofReal ‖schwartzEmbedding b‖ * ENNReal.ofReal ‖schwartzEmbedding c‖ := by
  have hm (j : Fin 4) : Measurable (outerDensity q (testInputs f a b c j)) := by
    unfold outerDensity
    have h := test_measurable f hf a b c j
    exact ENNReal.measurable_ofReal.comp (h.norm.pow_const q)
  have hb' (x : ℝ) : ENNReal.ofReal ‖testInputs f a b c 0 x‖ ≤ 1 := by
    simpa [testInputs] using ENNReal.ofReal_le_ofReal (hb x)
  have h := maximal_integral_cubic q hq hq3 (testInputs f a b c) 1 hb' hm
  rw [← schwartz_cubic_norm a, ← schwartz_cubic_norm b, ← schwartz_cubic_norm c]
  simpa [testInputs] using h

/-- Uniform paired-window bound deduced from Theorem 2.2, with the same
constant for every depth range. No extra window bound is a hypothesis. -/
theorem uniform_dyadic_windows (q : ℝ) (hq : 2 < q) (hq3 : q < 3)
    (C : ℝ≥0∞) (hCfin : C < ⊤)
    (hC : ∀ n, localFormConstant (1/6) kernelRegularityConstant q n ≤ C)
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (hz : ∀ x, R < |x| → f x = 0) (a b c : SchwartzFn) (n : ℕ) :
    ‖pairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c‖ ≤
      (387 * (C * strongMaximalConstant (3/q))).toReal *
        ‖schwartzEmbedding a‖ * ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖ := by
  let g := testInputs f a b c
  have hq0 : 0 < q := by linarith
  have hg := test_measurable f hf a b c
  obtain ⟨B,hB,hgB⟩ := test_bounded f hb a b c
  have hgz (x : ℝ) (hx : R < |x|) : g 0 x = 0 := hz x hx
  have hlp := test_memLp f hf hb R hz a b c (ENNReal.ofReal q)
  have hmax := test_maximal q hq0 hq3 f hf hb a b c
  have hs : strongMaximalConstant (3/q) ≠ ⊤ :=
    (strong_constant_finite _ ((lt_div_iff₀ hq0).2 (by simpa using hq3))).ne
  have hfinite : cellMaximalIntegral q g ≠ ⊤ := by
    apply ne_of_lt (lt_of_le_of_lt hmax _)
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hs ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hw := reconstructed_uniform (1-(n:ℤ)) (2*n) q hq.le C hC g hg hlp B R hB hR hgB hgz hfinite
  have hi := window_raw_integrable (1-(n:ℤ)) (2*n) g hg B R hB hgB hgz
  obtain ⟨hA,hD⟩ := dyadic_endpoints n
  rw [hA,hD] at hw hi
  rw [raw_eq_paired _ _ f a b c hf hb hi] at hw
  let K : ℝ≥0∞ := 387 * (C * strongMaximalConstant (3/q))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hCfin.ne hs)
  have he : ENNReal.ofReal ‖pairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c‖ ≤
      K * ENNReal.ofReal ‖schwartzEmbedding a‖ * ENNReal.ofReal ‖schwartzEmbedding b‖ *
        ENNReal.ofReal ‖schwartzEmbedding c‖ := by
    calc
      _ ≤ 387*(C*cellMaximalIntegral q g) := hw
      _ ≤ 387*(C*(strongMaximalConstant (3/q) * ENNReal.ofReal ‖schwartzEmbedding a‖ *
          ENNReal.ofReal ‖schwartzEmbedding b‖ * ENNReal.ofReal ‖schwartzEmbedding c‖)) :=
        _root_.mul_le_mul_right (_root_.mul_le_mul_right hmax C) 387
      _ = _ := by dsimp [K]; ac_rfl
  have hright : K * ENNReal.ofReal ‖schwartzEmbedding a‖ * ENNReal.ofReal ‖schwartzEmbedding b‖ *
        ENNReal.ofReal ‖schwartzEmbedding c‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright he
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),K] using hreal

theorem compact_tests_of_uniform (h : UniformLocalEstimate (1/6) kernelRegularityConstant) :
    CompactTestingBound := by
  obtain ⟨q,hq,hq3,C,hCfin,hC⟩ := h
  let K : ℝ := (387 * (C * strongMaximalConstant (3/q))).toReal
  refine ⟨K/6,by positivity,?_⟩
  intro a b c f hf hb hk
  obtain ⟨r,hr⟩ := hk
  have hz (x : ℝ) (hx : (r:ℝ) < |x|) : f x = 0 := by
    apply hr x
    intro hm
    exact (not_le_of_gt hx) (abs_le.mpr hm)
  have hw (n : ℕ) := uniform_dyadic_windows q hq hq3 C hCfin hC f hf hb r (by positivity) hz a b c n
  have hlim := le_of_tendsto (dyadic_paired_limit f hf hb a b c).norm
    (Eventually.of_forall hw)
  rw [norm_mul,show ‖(6:ℂ)‖ = 6 by norm_num] at hlim
  change 6*‖∫ x, f x * pvT a b c x‖ ≤ K*‖schwartzEmbedding a‖*‖schwartzEmbedding b‖*‖schwartzEmbedding c‖ at hlim
  calc
    _ ≤ (K*‖schwartzEmbedding a‖*‖schwartzEmbedding b‖*‖schwartzEmbedding c‖)/6 := by linarith
    _ = _ := by ring

theorem full_main_of_uniform (h : UniformLocalEstimate (1/6) kernelRegularityConstant) :
    TrilinearHilbertBound := outer_full_main_of_compact_tests (compact_tests_of_uniform h)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Native

/-- Both implications of Lemma 2.4 composed at the concrete admissibility
constants. Proposition 2.3 is still the unproved mathematical premise. -/
theorem full_main_of_normalized
    (h : NormalizedAbsorption (1/6) kernelRegularityConstant) : TrilinearHilbertBound :=
  full_main_of_uniform (outer_uniform_of_normalized _ _ (by norm_num) h)

end TrilinearHilbert.Native

end
