/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.CompressionStages

/-!
# Section 5: kernels and base summation

## Contents

1. Tiny gap closure
2. Scale kernel
3. Base summation
4. Complex predictor moment
5. Concrete restrictions
-/

/-!
# Tiny gap closure

Lemma 8.2, page 68: once a bounded coefficient representation in tiny
vectors is obtained, the gap forces its evaluation into the tiny range.

## Main declarations

* Results: `tiny_span_evaluation`, `tiny_gap_forces_small`.
-/

namespace TrilinearHilbert

theorem tiny_span_evaluation {I : Type*} [Fintype I]
    (c v : I → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ i, |v i| ≤ δ) (hc : (∑ i, |c i|) ≤ M) :
    |∑ i, c i*v i| ≤ M*δ := by
  classical
  calc
    _ ≤ ∑ i, |c i*v i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset I) (fun i => c i*v i))
    _ ≤ ∑ i, |c i| *δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = (∑ i, |c i|)*δ := by rw [Finset.sum_mul]
    _ ≤ M*δ := mul_le_mul_of_nonneg_right hc hδ

/-- The exact dichotomy argument in the second assertion of Lemma 8.2. -/
theorem tiny_gap_forces_small {I : Type*} [Fintype I]
    (c v : I → ℝ) (δ M A x : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ i, |v i| ≤ δ) (hc : (∑ i, |c i|) ≤ M)
    (hx : x = ∑ i, c i*v i) (hsep : M*δ < A)
    (hgap : |x| ≤ δ ∨ A ≤ |x|) : |x| ≤ δ := by
  have h := tiny_span_evaluation c v δ M hδ hv hc
  rw [← hx] at h
  rcases hgap with hs | hl
  · exact hs
  · linarith

end TrilinearHilbert

/-!
# Scale kernel

The scalar continuous scale reconstruction in Lemma 2.4. This is the integral on a finite positive scale
window.

## Main declarations

* Results: `scale_primitive_derivative`, `scale_window_identity`.
-/

namespace TrilinearHilbert
open MeasureTheory intervalIntegral

/-- The antiderivative of the scale kernel a⁻² ψ'(t/a), for t ≠ 0. This direct derivative avoids a change of
variables at the singular endpoint. -/
theorem scale_primitive_derivative (ψ ψ' : ℝ → ℝ) (t a : ℝ)
    (ht : t ≠ 0) (ha : a ≠ 0) (hψ : HasDerivAt ψ (ψ' (t/a)) (t/a)) :
    HasDerivAt (fun s : ℝ => -(ψ (t/s))/t) (ψ' (t/a)/a^2) a := by
  have hdiv : HasDerivAt (fun s : ℝ => t/s) (-(t/a^2)) a := by
    exact ((hasDerivAt_const a t).div (hasDerivAt_id a) ha).congr_deriv (by simp [neg_div])
  have hc := hψ.comp a hdiv
  have hh := hc.neg.div_const t
  exact hh.congr_deriv (by field_simp)

/-- Exact scale integral over a positive finite window. In the paper ψ is
φ''' and ψ' = φ''''. This proves the reconstruction identity prior to
endpoint limits, for both signs of t. -/
theorem scale_window_identity (ψ ψ' : ℝ → ℝ) (t A B : ℝ)
    (ht : t ≠ 0) (hA : 0 < A) (hAB : A ≤ B)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hi : IntervalIntegrable (fun a => ψ' (t/a)/a^2) volume A B) :
    (∫ a in A..B, ψ' (t/a)/a^2) = (ψ (t/A)-ψ (t/B))/t := by
  have h := integral_eq_sub_of_hasDerivAt
    (f := fun a : ℝ => -(ψ (t/a))/t) (f' := fun a => ψ' (t/a)/a^2)
    (fun a ha => by
      have ha' : a ∈ Set.Icc A B := by simpa [Set.uIcc_of_le hAB] using ha
      exact scale_primitive_derivative ψ ψ' t a ht (ne_of_gt (hA.trans_le ha'.1)) (hψ _)) hi
  rw [h]
  ring

end TrilinearHilbert

/-!
# Base summation

## Main declarations

* Results: `tuple_cutoff_bound`, `choose_uniform_tuple_cutoff`, `cutoff_limit_bound`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Sum the individual tuple bounds using the O(t) multiplicity. No
uniform bound on the total number of tuples across levels is required. -/
theorem tuple_cutoff_bound {I : Type*} (S : ℕ → Finset I)
    (cost : ℕ → I → ℝ) (w : ℕ → ℝ) (B CN R ε : ℝ) (m n : ℕ)
    (hB : 0 ≤ B) (hCN : 0 ≤ CN) (hR : 0 ≤ R)
    (hw : ∀ j, 0 ≤ w j)
    (hcount : ∀ j, ((S j).card : ℝ) ≤ B*((j:ℝ)+m))
    (hcost : ∀ j i, i ∈ S j → cost j i ≤ w j*(1+CN)*R)
    (hs : Summable (fun j : ℕ => ((j:ℝ)+m)*w j))
    (ht : (∑' j : ℕ, ((j:ℝ)+m)*w j) ≤ ε) :
    (∑ j ∈ Finset.range n, ∑ i ∈ S j, cost j i) ≤ B*ε*(1+CN)*R := by
  classical
  have hlevel : ∀ j, (∑ i ∈ S j, cost j i) ≤ B*(((j:ℝ)+m)*w j)*(1+CN)*R := by
    intro j
    calc
      _ ≤ ∑ _i ∈ S j, w j*(1+CN)*R := Finset.sum_le_sum fun i hi => hcost j i hi
      _ = ((S j).card:ℝ)*(w j*(1+CN)*R) := by simp [nsmul_eq_mul]
      _ ≤ (B*((j:ℝ)+m))*(w j*(1+CN)*R) :=
        mul_le_mul_of_nonneg_right (hcount j) (mul_nonneg (mul_nonneg (hw j) (by linarith)) hR)
      _ = _ := by ring
  have hnonneg : ∀ j : ℕ, 0 ≤ ((j:ℝ)+m)*w j := fun j => mul_nonneg (by positivity) (hw j)
  have hcut : (∑ j ∈ Finset.range n, ((j:ℝ)+m)*w j) ≤ ε :=
    (hs.sum_le_tsum _ (fun j _ => hnonneg j)).trans ht
  calc
    _ ≤ ∑ j ∈ Finset.range n, B*(((j:ℝ)+m)*w j)*(1+CN)*R := Finset.sum_le_sum fun j _ => hlevel j
    _ = B*(∑ j ∈ Finset.range n, ((j:ℝ)+m)*w j)*(1+CN)*R := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcut hB) (by linarith)) hR

/-- A single initial accuracy works for every finite cutoff and every
choice of tuple sets obeying the stated multiplicity and per-tuple estimate. B is the constant that includes
the segment/restart packing cost. -/
theorem choose_uniform_tuple_cutoff (A c θ ε K B : ℝ) (m : ℕ)
    (hA : 2 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) (hB : 0 < B) (hm : 0 < m) :
    ∃ k : ℝ, K ≤ k ∧ 1 ≤ k ∧
      ∀ {I : Type} (S : ℕ → Finset I) (cost : ℕ → I → ℝ) (CN R : ℝ) (n : ℕ),
        0 ≤ CN → 0 ≤ R →
        (∀ j, ((S j).card : ℝ) ≤ B*((j:ℝ)+m)) →
        (∀ j i, i ∈ S j → cost j i ≤ Real.exp (-c*(accuracyTailAccuracy A k j)^θ)*(1+CN)*R) →
        (∑ j ∈ Finset.range n, ∑ i ∈ S j, cost j i) ≤ ε*(1+CN)*R := by
  obtain ⟨k,hK,hk,hs,ht⟩ := choose_accuracy_start A c θ (ε/B) K m hA hc hθ
    (div_pos hε hB) hm
  refine ⟨k,hK,hk,?_⟩
  intro I S cost CN R n hCN hR hcount hcost
  have hb := tuple_cutoff_bound S cost (fun j => Real.exp (-c*(accuracyTailAccuracy A k j)^θ))
    B CN R (ε/B) m n hB.le hCN hR (fun j => (Real.exp_pos _).le) hcount hcost hs ht
  rw [show B*(ε/B)=ε by field_simp [hB.ne']] at hb
  exact hb

/-- The uniform estimate survives a limit of cutoff costs with a vanishing
remainder. -/
theorem cutoff_limit_bound (a : ℕ → ℝ) (L R A c CN : ℝ)
    (hlim : Filter.Tendsto a Filter.atTop (nhds L))
    (hb : ∀ n, a n ≤ (A+c*CN)*R) : L ≤ (A+c*CN)*R := by
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hb)

end TrilinearHilbert

end

/-!
# Complex predictor moment

Complex Bochner integral for the corrected private-coordinate
moment in Lemma 5.3, on a normalized cell measure.

## Main declarations

* Results: `complex_predictor_moment`, `complex_predictor_increment`, `predictor_increment_energy`, `private_residual_increment_energy`, `private_residual_weighted_energy`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory

/-- Orthogonality of the augmented residual yields the corrected complex
moment, with the average of the input's private component retained. `m` is the bilinear physical residual
times the chosen predictor multiplier. `p` is the input's private coordinate and `c` the private output
coefficient divided by sqrt(ε). -/
theorem complex_predictor_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m p : X → ℂ)
    (ε : ℝ) (c : ℂ) (hε : 0 ≤ ε)
    (hm : Integrable m μ) (hp : Integrable p μ)
    (hortho : (∫ x, (m x + (Real.sqrt ε : ℂ)*
      (p x - (Real.sqrt ε : ℂ)*c)) ∂μ) = 0) :
    (∫ x, m x ∂μ) = (ε : ℂ)*c - (Real.sqrt ε : ℂ)*(∫ x, p x ∂μ) := by
  have hsR : Real.sqrt ε * Real.sqrt ε = ε := by
    simpa [pow_two] using Real.sq_sqrt hε
  have hs : (Real.sqrt ε : ℂ)*(Real.sqrt ε : ℂ) = (ε : ℂ) := by
    exact_mod_cast hsR
  have hi : Integrable (fun _ : X => (Real.sqrt ε : ℂ)*c) μ := integrable_const _
  have hj : Integrable (fun x => (Real.sqrt ε : ℂ)*(p x-(Real.sqrt ε : ℂ)*c)) μ :=
    (hp.sub hi).const_mul _
  rw [integral_add hm hj, integral_const_mul, integral_sub hp hi] at hortho
  have hconst : (∫ _x : X, (Real.sqrt ε : ℂ)*c ∂μ) = (Real.sqrt ε : ℂ)*c := by
    simp [MeasureTheory.integral_const, Measure.real]
  rw [hconst] at hortho
  calc
    _ = -( (Real.sqrt ε : ℂ)*((∫ x, p x ∂μ)-(Real.sqrt ε : ℂ)*c)) := by
      linear_combination hortho
    _ = (Real.sqrt ε : ℂ)*(Real.sqrt ε : ℂ)*c -
      (Real.sqrt ε : ℂ)*(∫ x, p x ∂μ) := by ring
    _ = _ := by rw [hs]

/-- Exact difference of the two corrected moments on nested cells. -/
theorem complex_predictor_increment (ε : ℝ) (a b p q : ℂ) :
    ((ε : ℂ)*b - (Real.sqrt ε : ℂ)*q) -
      ((ε : ℂ)*a - (Real.sqrt ε : ℂ)*p) =
    (ε : ℂ)*(b-a) - (Real.sqrt ε : ℂ)*(q-p) := by ring

/-- Two increments cost at most twice the sum of their energies. -/
theorem predictor_increment_energy (ε : ℝ) (u v : ℂ) (hε : 0 ≤ ε) :
    ‖(Real.sqrt ε : ℂ)*(u-v)‖^2 ≤ 2*ε*(‖u‖^2+‖v‖^2) := by
  have hnorm : ‖(Real.sqrt ε : ℂ)‖ = Real.sqrt ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, hnorm, mul_pow, Real.sq_sqrt hε]
  have h := norm_sub_le u v
  have hsum : 0 ≤ ‖u‖+‖v‖ := by positivity
  have hsq : ‖u-v‖^2 ≤ (‖u‖+‖v‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg (u-v)) hsum)]
  calc
    _ ≤ ε*(‖u‖+‖v‖)^2 := mul_le_mul_of_nonneg_left hsq hε
    _ ≤ _ := by
      have hh : (‖u‖+‖v‖)^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
        nlinarith [sq_nonneg (‖u‖-‖v‖)]
      nlinarith [mul_le_mul_of_nonneg_left hh hε]

end TrilinearHilbert

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Write the corrected predictor moment in terms of the private
output and input mean, rather than the coefficient. -/
theorem private_residual_increment_energy (ε : ℝ) (u v p q : ℂ)
    (hε : 0 ≤ ε) :
    ‖(Real.sqrt ε : ℂ) * ((v-q)-(u-p))‖^2 ≤
      2*ε*(‖v-u‖^2+‖q-p‖^2) := by
  have he : (v-q)-(u-p) = (v-u)-(q-p) := by ring
  rw [he]
  exact predictor_increment_energy ε (v-u) (q-p) hε

/-- Sum over disjoint-cell weights. Here u,v are private output
coordinates and p,q are private-input conditional means at the two depths. The private-input contribution
cannot be discarded without a hypothesis. -/
theorem private_residual_weighted_energy {ι : Type*} (S : Finset ι)
    (ε : ℝ) (hε : 0 ≤ ε) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (u v p q : ι → ℂ) :
    (∑ i ∈ S, w i * ‖(Real.sqrt ε : ℂ)*((v i-q i)-(u i-p i))‖^2) ≤
      2*ε*((∑ i ∈ S, w i * ‖v i-u i‖^2) +
        (∑ i ∈ S, w i * ‖q i-p i‖^2)) := by
  calc
    _ ≤ ∑ i ∈ S, w i * (2*ε*(‖v i-u i‖^2+‖q i-p i‖^2)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (private_residual_increment_energy ε (u i) (v i) (p i) (q i) hε) (hw i hi)
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end TrilinearHilbert

end

end

/-!
# Concrete restrictions

Concrete measurable cut restrictions.

## Main declarations

* Definitions: `restrictL2`.
* Results: `restrict_ae`, `L2_disjoint_support`, `restrict_orthogonal`.
-/

namespace TrilinearHilbert
open MeasureTheory

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

noncomputable def restrictL2 (μ : Measure Ω) (s : Set Ω)
    (hs : MeasurableSet s) (f : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator (fun x => f x))

theorem restrict_ae (μ : Measure Ω) (s : Set Ω)
    (hs : MeasurableSet s) (f : Lp H 2 μ) :
    (fun x => restrictL2 μ s hs f x) =ᵐ[μ] s.indicator (fun x => f x) := by
  unfold restrictL2
  exact MemLp.coeFn_toLp _

theorem L2_disjoint_support (μ : Measure Ω) (s t : Set Ω)
    (f g : Lp H 2 μ) (hst : Disjoint s t)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hg : ∀ᵐ x ∂μ, x ∉ t → g x = 0) : inner ℂ f g = 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _x : Ω, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with x hfx hgx
      by_cases hx : x ∈ s
      · have ht : x ∉ t := fun ht => Set.disjoint_left.mp hst hx ht
        rw [hgx ht, inner_zero_right]
      · rw [hfx hx, inner_zero_left]
    _ = 0 := by simp

theorem restrict_orthogonal (μ : Measure Ω) (s t : Set Ω)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t)
    (f g : Lp H 2 μ) :
    inner ℂ (restrictL2 μ s hs f) (restrictL2 μ t ht g) = 0 := by
  apply L2_disjoint_support μ s t _ _ hst
  · filter_upwards [restrict_ae μ s hs f] with x hx
    intro h; rw [hx, Set.indicator_of_notMem h]
  · filter_upwards [restrict_ae μ t ht g] with x hx
    intro h; rw [hx, Set.indicator_of_notMem h]

end TrilinearHilbert
