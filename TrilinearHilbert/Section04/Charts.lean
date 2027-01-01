/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TrilinearHilbert.Compat
import TrilinearHilbert.Section04.Lemma4_2
import TrilinearHilbert.Section04.Theorem4_7
import TrilinearHilbert.Section04.Tools
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6

/-!
# Chart tools: phases, returns, projectors

## Contents

1. Return covariance
2. Chart translation
3. Lattice support
4. Return threshold
5. Actual short returns
6. Lemma 4.3 (p. 18): integer dual vectors and the slow projector
7. Exact phase splitting
8. Inverse transfer
9. The interface of the inverse theorem with uniform constants
-/

/-!
# Return covariance

Connect the L¹ translation error to the Fourier
packing obstruction in Lemma 4.3 (pp. 16–17). No bound on the horizontal oscillation is imposed.

## Main declarations

* Results: `cutoff_product_error`, `sum_chart_errors`, `choose_sample_count`, `modulation_covariance`, `supported_error_L1`, `radius_bounds`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- A one-step Fourier recurrence obtained from the same physical
translation error at every frequency. -/
theorem fourier_recurrence {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] (μ : Measure X) (F G : X → ℂ)
    (χ : E → X → ℂ) (ξ ω : E) (u a : ℂ) (e : ℝ)
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hχ : ∀ x, ‖χ ξ x‖ = 1)
    (hG : Integrable (fun x => G x * χ ξ x) μ)
    (hleft : fourierSample μ G χ ξ = u * fourierSample μ F χ (ξ-ω))
    (H : X → ℂ) (hH : Integrable (fun x => H x * χ ξ x) μ)
    (hright : fourierSample μ H χ ξ = a * fourierSample μ F χ ξ)
    (herr : (∫ x, ‖G x-H x‖ ∂μ) ≤ e) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      ‖fourierSample μ F χ (ξ-ω)-b*fourierSample μ F χ ξ‖ ≤ e := by
  have he := fourier_error μ G H χ ξ hχ hG hH e herr
  rw [hleft,hright] at he
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  refine ⟨u⁻¹*a, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hu, ha] <;> norm_num
  · have hid : u * (fourierSample μ F χ (ξ-ω) -
        (u⁻¹*a)*fourierSample μ F χ ξ) =
        u*fourierSample μ F χ (ξ-ω)-a*fourierSample μ F χ ξ := by
      rw [mul_sub, ← mul_assoc u (u⁻¹*a), ← mul_assoc u u⁻¹, mul_inv_cancel₀ hu0, one_mul]
    rw [← hid, norm_mul, hu, one_mul] at he
    exact he

/-- Scalar cutoff product error. The phase factor has modulus one;
its difference from one is controlled by the bounded residual phase. -/
theorem cutoff_product_error (a b a' b' p : ℂ)
    (A B da db dp : ℝ) (ha : ‖a‖ ≤ A) (hb' : ‖b'‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hp : ‖p‖ = 1)
    (hda : ‖a'-a‖ ≤ da) (hdb : ‖b'-b‖ ≤ db)
    (hdp : ‖p-1‖ ≤ dp) :
    ‖a'*b'*p-a*b‖ ≤ da*B+A*db+A*B*dp := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have hda0 : 0 ≤ da := (norm_nonneg _).trans hda
  have hdb0 : 0 ≤ db := (norm_nonneg _).trans hdb
  have hdp0 : 0 ≤ dp := (norm_nonneg _).trans hdp
  have hid : a'*b'*p-a*b = ((a'-a)*b'*p+a*(b'-b)*p)+a*b*(p-1) := by ring
  rw [hid]
  calc
    _ ≤ ‖(a'-a)*b'*p+a*(b'-b)*p‖+‖a*b*(p-1)‖ := norm_add_le _ _
    _ ≤ (‖(a'-a)*b'*p‖+‖a*(b'-b)*p‖)+‖a*b*(p-1)‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ da*B+A*db+A*B*dp := by
      simp only [norm_mul, hp, mul_one]
      exact add_le_add (add_le_add
        (mul_le_mul hda hb' (norm_nonneg _) hda0)
        (mul_le_mul ha hdb (norm_nonneg _) hA))
        (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hA) hdp
          (norm_nonneg _) (mul_nonneg hA hB))

/-- Finite chart summation with a common pointwise error bound. -/
theorem sum_chart_errors {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ) (ε : ℝ) (h : ∀ i ∈ s, ‖a i-b i‖ ≤ ε) :
    ‖(∑ i ∈ s, a i)-(∑ i ∈ s, b i)‖ ≤ (s.card:ℝ)*ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖a i-b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Choose enough Fourier balls to contradict a finite energy bound. This eliminates a free sample-count premise
in the packing argument. -/
theorem choose_sample_count (δ v energy : ℝ)
    (hδ : 0 < δ) (hv : 0 < v) :
    ∃ M : ℕ, 0 < M ∧ energy < (M:ℝ)*((δ/3)^2*v) := by
  have hc : 0 < (δ/3)^2*v := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (energy/((δ/3)^2*v)))
  refine ⟨M, ?_, ?_⟩
  · have h : (0:ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    exact_mod_cast h
  · exact (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hM)

/-- Modulating the physical input shifts the Fourier frequency. -/
theorem modulation_covariance {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] (μ : Measure X) (F : X → ℂ)
    (χ : E → X → ℂ) (m : X → ℂ) (ξ ω : E) (u : ℂ)
    (hc : ∀ x, m x * χ ξ x = χ (ξ-ω) x) :
    fourierSample μ (fun x => u*m x*F x) χ ξ =
      u*fourierSample μ F χ (ξ-ω) := by
  unfold fourierSample
  have hid : (fun x => u*m x*F x*χ ξ x) =
      (fun x => u*(F x*χ (ξ-ω) x)) := by
    funext x
    calc
      _ = u*(F x*(m x*χ ξ x)) := by ring
      _ = _ := by rw [hc x]
  rw [hid, integral_const_mul]

/-- Convert the uniform chart error on its fixed support into the L¹
error used by the Fourier argument. The indicator is integrable because
in the intended application the support is a fixed finite-volume box. -/
theorem supported_error_L1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (E : X → ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hS : MeasurableSet S) (hE : Integrable E μ)
    (hconst : Integrable (S.indicator (fun _ : X => b)) μ)
    (hout : ∀ x ∉ S, E x = 0) (hin : ∀ x ∈ S, ‖E x‖ ≤ b) :
    (∫ x, ‖E x‖ ∂μ) ≤ b*(μ S).toReal := by
  have hmono : ∀ x, ‖E x‖ ≤ S.indicator (fun _ : X => b) x := by
    intro x
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using hin x hx
    · simp [Set.indicator_of_notMem hx, hout x hx]
  calc
    _ ≤ ∫ x, S.indicator (fun _ : X => b) x ∂μ :=
      integral_mono hE.norm hconst hmono
    _ = _ := by
      rw [integral_indicator hS, integral_const]
      simp [Measure.real, smul_eq_mul, mul_comm]

/-- The paper's explicit choice of ball radius gives both needed
smallness inequalities without any dependence on the spatial frequencies. -/
theorem radius_bounds (δ D : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : 1 ≤ D) :
    let ρ := δ/(100*D)
    0 < ρ ∧ 2*ρ < 1 ∧ D*ρ ≤ δ/6 := by
  dsimp
  have hden : 0 < 100*D := by linarith
  refine ⟨div_pos hδ hden, ?_, ?_⟩
  · have hh : δ/(100*D) < (1:ℝ)/2 := (div_lt_iff₀ hden).2 (by nlinarith)
    linarith
  · have he : D*(δ/(100*D)) = δ/100 := by
      field_simp [show D ≠ 0 by linarith] <;> ring
    rw [he]
    linarith

end TrilinearHilbert

/-!
# Chart translation

Bilinear chart summands and shifted finite lattice sums
for Lemma 4.3, pp. 16–17. The finite index set must contain the active
amplitude terms in both charts, after reindexing. The overlap and cutoff
bounds are explicit until the Gevrey lattice-support bridge is proved.

## Main declarations

* Definitions: `quadraticChartPhase`, `chartPhase`, `returnConstant`, `chartTerm`, `translateIndex`.
* Results: `chart_translation_phase_increment`, `chart_term_error`, `shifted_chart_sum`, `chart_translation_bound`, `lattice_translation_bound`, `residual_on_support`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def quadraticChartPhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

theorem phase_add (s t : ℝ) :
    quadraticChartPhase (s+t) = quadraticChartPhase s * quadraticChartPhase t := by
  unfold quadraticChartPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_norm (s : ℝ) : ‖quadraticChartPhase s‖ = 1 := by
  unfold quadraticChartPhase
  rw [Complex.norm_exp]
  simp

theorem phase_zero : quadraticChartPhase 0 = 1 := by
  simp [quadraticChartPhase]

theorem phase_one : quadraticChartPhase 1 = 1 := by
  unfold quadraticChartPhase
  have he : Complex.I * ((2 * Real.pi * (1:ℝ) : ℝ) : ℂ) =
      2 * (Real.pi:ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact Complex.exp_two_pi_mul_I

theorem phase_nat (n : ℕ) : quadraticChartPhase (n:ℝ) = 1 := by
  induction n with
  | zero => simpa using phase_zero
  | succ n ih => rw [Nat.cast_succ, phase_add, ih, phase_one, mul_one]

theorem phase_int (j : ℤ) : quadraticChartPhase (j:ℝ) = 1 := by
  cases j with
  | ofNat n => simpa using phase_nat n
  | negSucc n =>
    have hc : ((Int.negSucc n : ℤ):ℝ) = -((n+1:ℕ):ℝ) := by
      simp [Int.cast_negSucc, Nat.cast_succ]
    rw [hc]
    have h := phase_add (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)
    rw [neg_add_cancel, phase_zero, phase_nat, mul_one] at h
    exact h.symm

theorem phase_period (s : ℝ) (j : ℤ) : quadraticChartPhase (s-(j:ℝ)) = quadraticChartPhase s := by
  rw [sub_eq_add_neg, phase_add, ← Int.cast_neg, phase_int, mul_one]

/-- Clearing the denominators of C makes the translated lattice term
    integral. K is the integer matrix P*C. -/
theorem lattice_pair_integral {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (a n : Fin d → ℤ) (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    (∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*(n j:ℝ)) =
      ((∑ i, ∑ j, a i*K i j*n j : ℤ):ℝ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK]
  ring

section Chart
variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup E] [Module ℝ E]

/-- Ordinary quadratic phase and the horizontal chart phase, in precisely
    the bilinear convention of the manuscript. -/
def chartPhase
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ) (z : X) (n : E) : ℝ :=
  B z z + b z + C (V z) (V z-n)

/-- Constant part of the translation phase. -/
def returnConstant
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (b : X →ₗ[ℝ] ℝ) (h : X) (m d : E) : ℝ :=
  B h h + b h + C m d + C d d

/-- Exact factorization of the shifted phase, with the lattice contribution
    kept explicit. No bound on V, B, b or m is used. -/
theorem chart_translation_phase_increment
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ) (z h : X) (n m d : E)
    (hv : V h = m+d) (hs : B h z = B z h) :
    chartPhase C B V b (z+h) (n+m) =
      chartPhase C B V b z n +
      (returnPair C B V z h m + returnConstant C B b h m d) +
      C d (V z-n) - C m n := by
  have hi := chart_total_increment C B V b z h n m d hv hs
  unfold chartPhase returnPair returnConstant
  linarith

/-- A chart summand after multiplication by the spatial cutoff. -/
def chartTerm (e : ℝ → ℂ)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z : X) (n : E) : ℂ :=
  θ z * χ (V z-n) * e (chartPhase C B V b z n)

/-- The error for a shifted chart summand depends only on the cutoff
    changes and the residual phase. Integer-periodicity of the phase is
    isolated as a premise and supplied by phase_period. -/
theorem chart_term_error (e : ℝ → ℂ)
    (headd : ∀ s t, e (s+t) = e s * e t)
    (henorm : ∀ s, ‖e s‖ = 1)
    (heperiod : ∀ (s : ℝ) (j : ℤ), e (s-(j:ℝ)) = e s)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X) (n m d : E)
    (hv : V h = m+d) (hs : B h z = B z h)
    (j : ℤ) (hj : C m n = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hχ : ‖χ (V z-n)‖ ≤ U) (hχ' : ‖χ (V z-n+d)‖ ≤ U)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hdχ : ‖χ (V z-n+d)-χ (V z-n)‖ ≤ db)
    (hdp : ‖e (C d (V z-n))-1‖ ≤ dp) :
    ‖chartTerm e C B V b θ χ (z+h) (n+m) -
      e (returnPair C B V z h m + returnConstant C B b h m d) *
        chartTerm e C B V b θ χ z n‖ ≤ da*U+A*db+A*U*dp := by
  have hw : V (z+h)-(n+m) = V z-n+d := by
    rw [map_add, hv]
    abel
  have hphase := chart_translation_phase_increment C B V b z h n m d hv hs
  rw [hj] at hphase
  unfold chartTerm
  rw [hw, hphase, heperiod,
    headd (chartPhase C B V b z n +
      (returnPair C B V z h m + returnConstant C B b h m d)) (C d (V z-n)),
    headd (chartPhase C B V b z n)
      (returnPair C B V z h m + returnConstant C B b h m d)]
  let p := e (chartPhase C B V b z n)
  let q := e (returnPair C B V z h m + returnConstant C B b h m d)
  let r := e (C d (V z-n))
  change ‖θ (z+h)*χ (V z-n+d)*(p*q*r)-q*(θ z*χ (V z-n)*p)‖ ≤ _
  have hfact : θ (z+h)*χ (V z-n+d)*(p*q*r)-q*(θ z*χ (V z-n)*p) =
      (p*q)*(θ (z+h)*χ (V z-n+d)*r-θ z*χ (V z-n)) := by ring
  rw [hfact]
  simp only [norm_mul, show ‖p‖ = 1 from henorm _,
    show ‖q‖ = 1 from henorm _, one_mul]
  exact cutoff_product_error _ _ _ _ r A U da db dp hθ hχ' hχ
    (henorm _) hdθ hdχ hdp

def translateIndex (m : E) : E ≃ E where
  toFun n := n+m
  invFun n := n-m
  left_inv n := add_sub_cancel_right n m
  right_inv n := sub_add_cancel n m

/-- Reindexing the translated finite lattice sum and applying the
per-term bound. The cardinality here is the *common local support*. This is the pointwise chart-error step
preceding the L¹ estimate. -/
theorem shifted_chart_sum {ι : Type*} [AddCommGroup ι]
    (S : Finset ι) (m : ι) (f g : ι → ℂ) (u : ℂ) (ε : ℝ)
    (herr : ∀ n ∈ S, ‖f (n+m)-u*g n‖ ≤ ε) :
    ‖(∑ n ∈ S.map (translateIndex m).toEmbedding, f n) -
      u*(∑ n ∈ S, g n)‖ ≤ (S.card:ℝ)*ε := by
  rw [Finset.sum_map, Finset.mul_sum]
  exact sum_chart_errors S (fun n => f (n+m)) (fun n => u*g n) ε herr

/-- The chart sum with the complex exponential. Each hypothesis is
    local to the common support; no finite global frequency cutoff is assumed. -/
theorem chart_translation_bound
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X) (m d : E) (S : Finset E)
    (hv : V h = m+d) (hs : B h z = B z h)
    (hint : ∀ n ∈ S, ∃ j : ℤ, C m n = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hχ : ∀ n ∈ S, ‖χ (V z-n)‖ ≤ U)
    (hχ' : ∀ n ∈ S, ‖χ (V z-n+d)‖ ≤ U)
    (hdχ : ∀ n ∈ S, ‖χ (V z-n+d)-χ (V z-n)‖ ≤ db)
    (hdp : ∀ n ∈ S, ‖quadraticChartPhase (C d (V z-n))-1‖ ≤ dp) :
    ‖(∑ n ∈ S.map (translateIndex m).toEmbedding,
          chartTerm quadraticChartPhase C B V b θ χ (z+h) n) -
        quadraticChartPhase (returnPair C B V z h m + returnConstant C B b h m d)*
          (∑ n ∈ S, chartTerm quadraticChartPhase C B V b θ χ z n)‖ ≤
      (S.card:ℝ)*(da*U+A*db+A*U*dp) := by
  apply shifted_chart_sum
  intro n hn
  obtain ⟨j,hj⟩ := hint n hn
  exact chart_term_error quadraticChartPhase phase_add phase_norm phase_period
    C B V b θ χ z h n m d hv hs j hj A U da db dp hθ (hχ n hn) (hχ' n hn)
    hdθ (hdχ n hn) (hdp n hn)

/-- Lattice-indexed finite summation: the integer index translates
    by a lattice vector, and the additive embedding gives exactly the
    horizontal shift. This is valid for the embedding ℤ^d → ℝ^d. -/
theorem lattice_translation_bound {ι : Type*} [AddCommGroup ι]
    (L : ι →+ E) (m : ι) (d : E) (S : Finset ι)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X)
    (hv : V h = L m+d) (hs : B h z = B z h)
    (hint : ∀ n ∈ S, ∃ j : ℤ, C (L m) (L n) = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hχ : ∀ n ∈ S, ‖χ (V z-L n)‖ ≤ U)
    (hχ' : ∀ n ∈ S, ‖χ (V z-L n+d)‖ ≤ U)
    (hdχ : ∀ n ∈ S, ‖χ (V z-L n+d)-χ (V z-L n)‖ ≤ db)
    (hdp : ∀ n ∈ S, ‖quadraticChartPhase (C d (V z-L n))-1‖ ≤ dp) :
    ‖(∑ n ∈ S.map (translateIndex m).toEmbedding,
          chartTerm quadraticChartPhase C B V b θ χ (z+h) (L n)) -
        quadraticChartPhase (returnPair C B V z h (L m) + returnConstant C B b h (L m) d)*
          (∑ n ∈ S, chartTerm quadraticChartPhase C B V b θ χ z (L n))‖ ≤
      (S.card:ℝ)*(da*U+A*db+A*U*dp) := by
  apply shifted_chart_sum
  intro n hn
  obtain ⟨j,hj⟩ := hint n hn
  rw [map_add]
  exact chart_term_error quadraticChartPhase phase_add phase_norm phase_period
    C B V b θ χ z h (L n) (L m) d hv hs j hj A U da db dp hθ (hχ n hn) (hχ' n hn)
    hdθ (hdχ n hn) (hdp n hn)

end Chart

/-- Obtain the residual phase bound on the union of the old and shifted
    supports. In the shifted-only case the old displacement is controlled
    by the support radius plus the return residual. -/
theorem residual_on_support {E : Type*} [SeminormedAddCommGroup E]
    (w d : E) (R : ℝ) (hd : ‖d‖ ≤ 1)
    (hw : ‖w‖ ≤ R ∨ ‖w+d‖ ≤ R) : ‖w‖ ≤ R+1 := by
  rcases hw with hw | hw
  · linarith
  · have ht := norm_add_le (w+d) (-d)
    have he : w+d+(-d) = w := by abel
    rw [he, norm_neg] at ht
    linarith

end TrilinearHilbert

/-!
# Lattice support

Concrete lattice support for the chart sums (Definition 4.1,
Lemma 4.3).

## Main declarations

* Definitions: `latticeBox`, `horizontalTerm`, `chartAtom`.
* Results: `mem_lattice_box`, `lattice_box_card`, `common_lattice_support`, `horizontal_sum_finite`, `horizontal_sum_bound`, `chart_atom_bound`.
-/

namespace TrilinearHilbert

/-- Integer lattice points in a box about an arbitrary real center. -/
noncomputable def latticeBox {d : ℕ} (x : Fin d → ℝ) (R : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact Fintype.piFinset (fun i => Finset.Icc (Int.ceil (x i-R)) (Int.floor (x i+R)))

theorem mem_lattice_box {d : ℕ} (x : Fin d → ℝ) (R : ℝ)
    (n : Fin d → ℤ) : n ∈ latticeBox x R ↔
      ∀ i, |x i-(n i:ℝ)| ≤ R := by
  classical
  unfold latticeBox
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    have h' := Finset.mem_Icc.mp (h i)
    have h1 := Int.ceil_le.mp h'.1
    have h2 := Int.le_floor.mp h'.2
    rw [abs_le]
    constructor <;> linarith
  · intro h i
    have h' := abs_le.mp (h i)
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),
      Int.le_floor.mpr (by linarith)⟩

/-- Uniform local lattice count, including the dimension-zero chart. -/
theorem lattice_box_card {d : ℕ} (x : Fin d → ℝ) (R : ℝ)
    (hR : 0 ≤ R) : ((latticeBox x R).card:ℝ) ≤ (2*R+1)^d := by
  classical
  unfold latticeBox
  rw [Fintype.card_piFinset]
  push_cast
  calc
    _ ≤ ∏ _i : Fin d, (2*R+1) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _
        have h := real_interval_integer_count (x i-R) (x i+R) (by linarith)
        linarith
    _ = _ := by simp

/-- One box covers both amplitudes after translating the lattice index. -/
theorem common_lattice_support {d : ℕ} (x r : Fin d → ℝ) (R : ℝ)
    (n : Fin d → ℤ) (hr : ∀ i, |r i| ≤ 1)
    (h : (∀ i, |x i-(n i:ℝ)| ≤ R) ∨
      (∀ i, |x i-(n i:ℝ)+r i| ≤ R)) :
    n ∈ latticeBox x (R+1) := by
  apply (mem_lattice_box x (R+1) n).mpr
  intro i
  rcases h with h | h
  · linarith [h i]
  · have ht := compat_abs_sub_le (x i-(n i:ℝ)+r i) (r i)
    rw [show x i-(n i:ℝ)+r i-r i = x i-(n i:ℝ) by ring] at ht
    linarith [h i, hr i]

/-- The horizontal chart summand, with unrestricted frequency x
and the real matrix representing the rational matrix C of the paper. -/
noncomputable def horizontalTerm {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (n : Fin d → ℤ) : ℂ :=
  χ (fun i => x i-(n i:ℝ)) *
    quadraticChartPhase (∑ i, ∑ j, x i*C i j*(x j-(n j:ℝ)))

/-- The support hypothesis is the box support in Definition 4.1. -/
theorem horizontal_sum_finite {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (R : ℝ)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R) :
    (∑' n : Fin d → ℤ, horizontalTerm C χ x n) =
      ∑ n ∈ latticeBox x R, horizontalTerm C χ x n := by
  classical
  apply tsum_eq_sum
  intro n hn
  have hz : χ (fun i => x i-(n i:ℝ)) = 0 := by
    by_contra h
    exact hn ((mem_lattice_box x R n).mpr (hs _ h))
  simp [horizontalTerm, hz]

theorem horizontal_sum_bound {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (R U : ℝ)
    (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R)
    (hu : ∀ y, ‖χ y‖ ≤ U) :
    ‖∑' n : Fin d → ℤ, horizontalTerm C χ x n‖ ≤ (2*R+1)^d*U := by
  rw [horizontal_sum_finite C χ x R hs]
  calc
    _ ≤ ∑ n ∈ latticeBox x R, ‖horizontalTerm C χ x n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ latticeBox x R, U := by
      apply Finset.sum_le_sum
      intro n _
      rw [horizontalTerm, norm_mul, phase_norm, mul_one]
      exact hu _
    _ = ((latticeBox x R).card:ℝ)*U := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (lattice_box_card x R hR) hU

/-- Full ordinary quadratic phase times the horizontal sum. -/
noncomputable def chartAtom {d : ℕ} (lam β : ℝ) (θ : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (χ : (Fin d → ℝ) → ℂ) (y : ℝ) : ℂ :=
  quadraticChartPhase (lam*y^2+β*y) *
    (∑' n : Fin d → ℤ, horizontalTerm C χ (fun i => θ i*y) n)

theorem chart_atom_bound {d : ℕ} (lam β : ℝ) (θ : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (χ : (Fin d → ℝ) → ℂ) (R U : ℝ)
    (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R)
    (hu : ∀ y, ‖χ y‖ ≤ U) (y : ℝ) :
    ‖chartAtom lam β θ C χ y‖ ≤ (2*R+1)^d*U := by
  unfold chartAtom
  rw [norm_mul, phase_norm, one_mul]
  exact horizontal_sum_bound C χ _ R U hR hU hs hu

end TrilinearHilbert

/-!
# Return threshold

Uniform Fourier return threshold. The threshold is constructed
before the return direction, rather than assuming a sample count or an
error budget chosen separately for each return.

## Main declarations

* Results: `uniform_fourier_return`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- The per-sample error may be chosen uniformly for all directions and
all Fourier returns with the given Lipschitz and energy bounds. -/
theorem uniform_fourier_return {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (F : E → ℂ) (x : E) (D δ v energy : ℝ)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hv : 0 < v)
    (hLip : ∀ a b, ‖F a-F b‖ ≤ D*dist a b)
    (hinitial : 3*δ/4 ≤ ‖F x‖)
    (hvolume : ∀ y, v ≤ (μ (Metric.closedBall y (δ/(100*D)))).toReal)
    (hconst : ∀ y, Integrable ((Metric.closedBall y (δ/(100*D))).indicator
        (fun _ : E => (δ/3)^2)) μ)
    (hi : Integrable (fun z => ‖F z‖^2) μ)
    (henergy : (∫ z, ‖F z‖^2 ∂μ) ≤ energy) :
    ∃ a : ℝ, 0 < a ∧ ∀ ω : E, ∀ e : ℝ, 0 ≤ e → e ≤ a →
      (∀ y : E, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖F (y-ω)-u*F y‖ ≤ e) → ‖ω‖ < 1 := by
  obtain ⟨M,hM,hcontr⟩ := choose_sample_count δ v energy hδ hv
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hden : 0 < 4*(M:ℝ) := by positivity
  let a := δ/(4*(M:ℝ))
  have ha : 0 < a := div_pos hδ hden
  refine ⟨a,ha,?_⟩
  intro ω e he hea hstep
  have hb : (M:ℝ)*e ≤ δ/4 := by
    have he' : e*(4*(M:ℝ)) ≤ δ := (le_div_iff₀ hden).mp hea
    have he'' : 4*((M:ℝ)*e) ≤ δ := by
      calc
        _ = e*(4*(M:ℝ)) := by ring
        _ ≤ δ := he'
    linarith
  have hρ := radius_bounds δ D hδ hδ' hD
  dsimp at hρ
  apply return_bound_from_iterated_samples μ F x ω M D δ (δ/(100*D)) v energy e
    hδ (by linarith) he hρ.2.1 hρ.2.2 hLip hinitial ?_ hb
    (fun j _ => hvolume _) (fun j _ => hconst _) hi henergy hcontr
  intro j _
  have hshift : x-((j+1:ℕ):ℝ) • ω = (x-(j:ℝ) • ω)-ω := by
    rw [Nat.cast_succ, add_smul, one_smul]
    abel
  rw [hshift]
  exact hstep (x-(j:ℝ) • ω)

end TrilinearHilbert

/-!
# Actual short returns

Denominator-cleared return directions and the integer
obstruction of Lemma 4.3, pp.17–18.

## Main declarations

* Results: `uniform_isotropic_span`, `effective_sample_bound`, `effective_slow_bound`, `effective_coordinate`, `zero_horizontal`, `fast_residual`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Return modulo P Z^d, using M+1 sampled points. The residual
is bounded coordinatewise; the horizontal frequencies are unrestricted. -/
theorem scaled_torus_return {d : ℕ} (v : Fin d → ℝ) (P q M : ℕ)
    (hP : 0 < P) (hq : 0 < q) (hM : q^d ≤ M) (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, ∃ n : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
      ∀ i, |t*v i-(P:ℝ)*(n i:ℝ)| ≤ (P:ℝ)/(q:ℝ) := by
  obtain ⟨t,n,ht,hb',hn⟩ := sampled_torus_return
    (fun i => v i/(P:ℝ)) q M hq hM b hb
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  refine ⟨t,n,ht,hb',?_⟩
  intro i
  have he : t*v i-(P:ℝ)*(n i:ℝ) =
      (P:ℝ)*(t*(v i/(P:ℝ))-(n i:ℝ)) := by
    field_simp [hPr.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos hPr]
  calc
    _ ≤ (P:ℝ)*(1/(q:ℝ)) := mul_le_mul_of_nonneg_left (hn i) hPr.le
    _ = _ := by ring

/-- For a prescribed residual b/4, the torus sample count can be chosen
explicitly from the positive integer ceiling of 4/b. -/
theorem small_coordinate_return {d : ℕ} (v : Fin d → ℝ) (P : ℕ)
    (hP : 0 < P) (b : ℝ) (hb : 0 < b) :
    ∃ q M : ℕ, M = q^d ∧ 0 < q ∧ (q:ℝ) ≤ 4/b+2 ∧
      ∃ t : ℝ, ∃ n : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
        ∀ i, |t*v i-(P:ℝ)*(n i:ℝ)| ≤ (P:ℝ)*b/4 := by
  let q := ⌈4/b⌉₊ + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hceil : 4/b ≤ (⌈4/b⌉₊:ℝ) := Nat.le_ceil _
  have hceil' : (⌈4/b⌉₊:ℝ) < 4/b+1 := Nat.ceil_lt_add_one (by positivity)
  have hqlo : 4/b ≤ (q:ℝ) := by dsimp [q]; push_cast; linarith
  have hqhi : (q:ℝ) ≤ 4/b+2 := by dsimp [q]; push_cast; linarith
  obtain ⟨t,n,ht,ht',hn⟩ := scaled_torus_return v P q (q^d) hP hq le_rfl b hb
  refine ⟨q,q^d,rfl,hq,hqhi,t,n,ht,ht',?_⟩
  have hqmul : 4 ≤ (q:ℝ)*b := (div_le_iff₀ hb).mp hqlo
  have hinv : 1/(q:ℝ) ≤ b/4 := by
    apply (div_le_iff₀ hqr).mpr
    nlinarith [hqmul]
  intro i
  calc
    _ ≤ (P:ℝ)/(q:ℝ) := hn i
    _ = (P:ℝ)*(1/(q:ℝ)) := by ring
    _ ≤ (P:ℝ)*(b/4) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg P)
    _ = _ := by ring

/-- The lattice point belongs to the scaled Minkowski body used in
Lemma 4.3: n=P⁻¹ Vh+w with |h|∞≤b, |w|∞≤b/4. This is expressed
in coordinates, before invoking successive minima or polar transference. -/
theorem minkowski_coordinate_return {d : ℕ} (v : Fin d → ℝ) (P : ℕ)
    (hP : 0 < P) (b : ℝ) (hb : 0 < b) :
    ∃ q M : ℕ, M = q^d ∧ 0 < q ∧ (q:ℝ) ≤ 4/b+2 ∧
      ∃ t : ℝ, ∃ n : Fin d → ℤ, ∃ w : Fin d → ℝ,
        b/(M:ℝ) ≤ t ∧ t ≤ b ∧
        (∀ i, (n i:ℝ) = t*v i/(P:ℝ)+w i) ∧
        (∀ i, |w i| ≤ b/4) := by
  obtain ⟨q,M,hM,hq,hqhi,t,n,ht,ht',hn⟩ := small_coordinate_return v P hP b hb
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  let w : Fin d → ℝ := fun i => (n i:ℝ)-t*v i/(P:ℝ)
  refine ⟨q,M,hM,hq,hqhi,t,n,w,ht,ht',?_,?_⟩
  · intro i
    dsimp [w]
    ring
  · intro i
    have he : (P:ℝ)*w i = -(t*v i-(P:ℝ)*(n i:ℝ)) := by
      dsimp [w]
      field_simp [hPr.ne'] <;> ring
    have h := hn i
    have hh : |(P:ℝ)*w i| ≤ (P:ℝ)*b/4 := by
      rw [he,abs_neg]
      exact h
    rw [abs_mul,abs_of_pos hPr] at hh
    apply (mul_le_mul_iff_right₀ hPr).mp
    calc
      (P:ℝ)*|w i| ≤ (P:ℝ)*b/4 := hh
      _ = (P:ℝ)*(b/4) := by ring

/-- Both lattice vectors have their denominator-clearing factor P. -/
theorem lattice_skew_integral {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (n m : Fin d → ℤ) (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    ∃ z : ℤ,
      (∑ i, ∑ j, ((P:ℝ)*(n i:ℝ))*C i j*((P:ℝ)*(m j:ℝ))) -
      (∑ i, ∑ j, ((P:ℝ)*(m i:ℝ))*C i j*((P:ℝ)*(n j:ℝ))) = (z:ℝ) := by
  refine ⟨(P:ℤ)*((∑ i, ∑ j, n i*K i j*m j)-(∑ i, ∑ j, m i*K i j*n j)),?_⟩
  have hfactor (a b : Fin d → ℤ) :
      (∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*((P:ℝ)*(b j:ℝ))) =
      (P:ℝ)*(∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*(b j:ℝ)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor n m,hfactor m n,lattice_pair_integral P C K n m hK,
    lattice_pair_integral P C K m n hK]
  push_cast
  ring

/-- Uniform threshold for the skew obstruction. The return functional
is bounded in operator norm by the Fourier packing argument. Here we
construct the threshold and discharge all three small-pair inequalities
used in the isotropic-span theorem. -/
theorem uniform_isotropic_span {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (K a₀ : ℝ) (hK : 0 ≤ K) (ha₀ : 0 < a₀)
    (hB : ∀ x y, B x y = B y x)
    (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧
      ∀ (S : Set E) (h : E → X) (err : E → E),
        (∀ m ∈ S, V (h m) = m+err m) →
        (∀ m ∈ S, ‖h m‖+‖err m‖ ≤ a) →
        (∀ m ∈ S, ∀ n ∈ S, ∃ z : ℤ, C n m-C m n = (z:ℝ)) →
        (∀ m ∈ S, ∀ z : X, |returnPair C B V z (h m) m| ≤ ‖z‖) →
        ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, C x y = C y x := by
  let a := min a₀ (1/(4*(K+1)))
  have hden : 0 < 4*(K+1) := by linarith
  have ha : 0 < a := lt_min ha₀ (div_pos (by norm_num) hden)
  have haK : a ≤ 1/(4*(K+1)) := min_le_right _ _
  have hka : 4*(K+1)*a ≤ 1 := by
    have h := (le_div_iff₀ hden).mp haK
    nlinarith
  have haquarter : a ≤ 1/4 := by nlinarith [mul_nonneg hK ha.le]
  refine ⟨a,ha,min_le_left _ _,?_⟩
  intro S h err hv hsmall hint hpair
  apply return_span C B V S h err hv hB hint
  · intro m hm n hn
    exact (hpair m hm (h n)).trans (by
      have hh := hsmall n hn
      linarith [norm_nonneg (err n)])
  · intro m hm n hn
    have hm' : ‖err m‖ ≤ a := by linarith [hsmall m hm,norm_nonneg (h m)]
    have hn' : ‖err n‖ ≤ a := by linarith [hsmall n hn,norm_nonneg (h n)]
    have hk' : K*a ≤ 1/4 := by nlinarith
    calc
      _ ≤ K*‖err n‖*‖err m‖ := hskew _ _
      _ ≤ K*a*a := mul_le_mul (mul_le_mul_of_nonneg_left hn' hK) hm'
        (norm_nonneg _) (mul_nonneg hK ha.le)
      _ ≤ (1/4:ℝ)*1 := mul_le_mul hk' (by linarith) ha.le (by norm_num)
      _ = _ := by ring

/-- Transfer a bound on the effective quadratic form at a sampled
coordinate return back to the unscaled coordinate, preserving the
explicit cost M/b. The return pair identity is the paper's exact one. -/
theorem effective_sample_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (t b : ℝ) (M : ℕ) (hb : 0 < b) (hM : 0 < M) (ht : b/(M:ℝ) ≤ t)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (R S U Q : ℝ) (hQ : effectivePair C q fz sz fh sh = t*Q)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R)
    (hS : |(C sz sh-C sh sz)/2| ≤ S)
    (hU : |C sz (m-fh)-C (m-fh) sz| ≤ U) :
    |Q| ≤ (R+S+U)*(M:ℝ)/b := by
  have h := effective_return_bound C q fz sz fh sh m hff hm R S U hR hS hU
  rw [hQ] at h
  exact sample_column_bound t b (M:ℝ) Q (R+S+U) hb
    (by exact_mod_cast hM) ((abs_nonneg _).trans h) ht h

end TrilinearHilbert

namespace TrilinearHilbert

/-- Derive both slow terms of the effective quadratic identity from a
single skew norm bound, using the fast/slow splitting. -/
theorem effective_slow_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (K R : ℝ) (hK : 0 ≤ K)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R) :
    |effectivePair C q fz sz fh sh| ≤
      R+K*‖sz‖*(‖sh‖/2+‖m-fh‖) := by
  have hS : |(C sz sh-C sh sz)/2| ≤ K*‖sz‖*‖sh‖/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hskew sz sh) (by norm_num)
  have h := effective_return_bound C q fz sz fh sh m hff hm R
    (K*‖sz‖*‖sh‖/2) (K*‖sz‖*‖m-fh‖) hR hS (hskew sz (m-fh))
  calc
    _ ≤ R+K*‖sz‖*‖sh‖/2+K*‖sz‖*‖m-fh‖ := h
    _ = _ := by ring

/-- A sampled coordinate estimate in the bilinear convention. Isotropy on the fast subspace supplies both
vanishing skew pairings. -/
theorem effective_coordinate {X E : Type*}
    [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V Vf Vs : X →ₗ[ℝ] E) (U : Submodule ℝ E)
    (hsplit : ∀ x, V x = Vf x+Vs x)
    (hfast : ∀ x, Vf x ∈ U)
    (hiso : ∀ x ∈ U, ∀ y ∈ U, C x y = C y x)
    (z e : X) (m : E) (hm : m ∈ U)
    (t b M K R : ℝ) (hb : 0 < b) (hM : 0 < M) (ht : b/M ≤ t)
    (hK : 0 ≤ K) (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖)
    (hR : |returnPair C B V z (t • e) m| ≤ R) :
    |effectivePair C (B z e) (Vf z) (Vs z) (Vf e) (Vs e)| ≤
      (R+K*‖Vs z‖*(‖Vs (t • e)‖/2+‖m-Vf (t • e)‖))*M/b := by
  have hp : |2*B z (t • e)+C (Vf z+Vs z) (Vf (t • e)+Vs (t • e))-
      (C (Vf z+Vs z) m-C m (Vf z+Vs z))| ≤ R := by
    simpa only [returnPair, hsplit] using hR
  have h := effective_slow_bound C (B z (t • e)) (Vf z) (Vs z)
    (Vf (t • e)) (Vs (t • e)) m K R hK
    (hiso _ (hfast z) _ (hfast _))
    (hiso _ (hfast z) _ (U.sub_mem hm (hfast _))) hskew hp
  have he : effectivePair C (B z (t • e)) (Vf z) (Vs z)
      (Vf (t • e)) (Vs (t • e)) =
      t*effectivePair C (B z e) (Vf z) (Vs z) (Vf e) (Vs e) := by
    unfold effectivePair
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    ring
  rw [he] at h
  exact sample_column_bound t b M _ _ hb hM ((abs_nonneg _).trans h) ht h

/-- The zero-horizontal-dimension case of the final Weyl step. A short
return bound on 2B controls the full ordinary quadratic pairing. -/
theorem zero_horizontal {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (a : ℝ) (ha : 0 < a)
    (hreturn : ∀ h, ‖h‖ ≤ a → ∀ z, |2*B z h| ≤ ‖z‖)
    (z e : X) (he : ‖e‖ ≤ 1) : |B z e| ≤ ‖z‖/a := by
  have ht : ‖(a/2) • e‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a/2)]
    calc
      _ ≤ (a/2)*1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ a := by linarith
  have h := hreturn ((a/2) • e) ht z
  have hid : 2*B z ((a/2) • e) = a*B z e := by
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hid, abs_mul, abs_of_pos ha] at h
  apply (le_div_iff₀ ha).mpr
  simpa [mul_comm] using h

/-- At a return, the fast residual is the negative fast
projection of the return error. The bound uses only contractivity of
the fast projection, never the size of the original horizontal map. -/
theorem fast_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →ₗ[ℝ] E) (u m err : E) (hu : u = m+err)
    (hm : P m = m) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) :
    m-P u = -P err ∧ ‖m-P u‖ ≤ ‖err‖ := by
  have he : m-P u = -P err := by
    rw [hu, map_add, hm]
    abel
  exact ⟨he, by rw [he, norm_neg]; exact hP err⟩

end TrilinearHilbert

end

/-!
# Lemma 4.3 (p. 18): integer dual vectors and the slow projector

Integer dual vectors and the rational slow projector on p.18. The lemmas below
implement the orthogonality and matrix steps after that selection.

## Main declarations

* Definitions: `polarProjectorGram`.
* Results: `bounded_system_solution`, `slow_image_bound`, `transference_products`, `dual_gap`, `short_dual_rows`, `cross_volume_product`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Integral polar pairing smaller than one vanishes. -/
theorem polar_annihilation {d : ℕ} (q n : Fin d → ℤ)
    (h : |∑ i, (q i : ℝ)*(n i : ℝ)| < 1) :
    (∑ i, (q i : ℝ)*(n i : ℝ)) = 0 := by
  let z : ℤ := ∑ i, q i*n i
  have hz : (z : ℝ) = ∑ i, (q i : ℝ)*(n i : ℝ) := by
    simp [z]
  by_contra hn
  have hz0 : z ≠ 0 := by
    intro he
    apply hn
    rw [← hz, he, Int.cast_zero]
  have hh := nonzero_integer_abs_cast z hz0
  rw [hz] at hh
  linarith

/-- Coordinate bounds of a polar vector from the two inclusions in K. The hypotheses express the polar
inequalities, restricted to
coordinate unit vectors in the two boxes. -/
theorem polar_coordinate_bounds {d k : ℕ}
    (q : Fin d → ℝ) (V : Fin d → Fin k → ℝ) (P T : ℝ)
    (hP : 0 < P)
    (hbox : ∀ i, |q i| ≤ T)
    (himage : ∀ j, |(∑ i, q i*V i j)/P| ≤ T) :
    (∀ i, |q i| ≤ T) ∧ (∀ j, |∑ i, q i*V i j| ≤ P*T) := by
  refine ⟨hbox, ?_⟩
  intro j
  have h := himage j
  rw [abs_div, abs_of_pos hP] at h
  simpa [mul_comm] using (div_le_iff₀ hP).mp h

/-- Integer Gram matrix of the selected polar rows. -/
def polarProjectorGram {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => ∑ a, S i a*S j a

theorem gram_entry_bound {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ)
    (H : ℝ) (hH : 0 ≤ H) (hS : ∀ i j, |(S i j : ℝ)| ≤ H) :
    ∀ i j, |(polarProjectorGram S i j : ℝ)| ≤ (d:ℝ)*H^2 := by
  intro i j
  simp only [polarProjectorGram, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ a : Fin d, |(S i a : ℝ)*(S j a : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin d))
        (fun a => (S i a : ℝ)*(S j a : ℝ))
    _ ≤ ∑ _a : Fin d, H^2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, pow_two]
      exact mul_le_mul (hS i a) (hS j a) (abs_nonneg _) hH
    _ = _ := by simp [nsmul_eq_mul]

/-- The normal-equation solution has a common integer denominator. -/
theorem projector_column_rational {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (j : Fin d) (c : Fin r → ℝ)
    (h : ∀ i, (∑ a, (polarProjectorGram S i a : ℝ)*c a) = (S i j : ℝ)) :
    ∃ N : Fin d → ℤ, ∀ i,
      ((polarProjectorGram S).det : ℝ)*(∑ a, (S a i : ℝ)*c a) = (N i : ℝ) := by
  let A := polarProjectorGram S
  let b : Fin r → ℤ := fun a => S a j
  let n := A.adjugate.mulVec b
  have hc := adjugate_cramer A b c h
  refine ⟨fun i => ∑ a, S a i*n a, ?_⟩
  intro i
  simp only [Int.cast_sum, Int.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (A.det : ℝ)*((S a i : ℝ)*c a) = (S a i : ℝ)*(n a : ℝ)
  rw [← hc a]
  ring

/-- Quantitative rational heights from the Gram system. -/
theorem projector_column_height {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (j : Fin d) (c : Fin r → ℝ)
    (H : ℝ) (hH : 1 ≤ H) (hS : ∀ i j, |(S i j : ℝ)| ≤ H)
    (hdet : (polarProjectorGram S).det ≠ 0)
    (h : ∀ i, (∑ a, (polarProjectorGram S i a : ℝ)*c a) = (S i j : ℝ)) :
    let B := 1 + (d:ℝ)*H^2 + H
    let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
    ∃ N : Fin d → ℤ,
      1 ≤ |((polarProjectorGram S).det : ℝ)| ∧ |((polarProjectorGram S).det : ℝ)| ≤ D ∧
      ∀ i, ((polarProjectorGram S).det : ℝ)*(∑ a, (S a i : ℝ)*c a) = (N i : ℝ) ∧
        |(N i : ℝ)| ≤ H*(r:ℝ)*D := by
  dsimp only
  let A := polarProjectorGram S
  let B := 1 + (d:ℝ)*H^2 + H
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hHB : H ≤ B := by dsimp [B]; linarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg H)]
  have hA : ∀ a b, |(A a b : ℝ)| ≤ B := by
    intro a b
    apply (gram_entry_bound S H (by linarith) hS a b).trans
    dsimp [B]
    linarith
  have hDb : |(A.det : ℝ)| ≤ D := by
    have hh := matrix_det_bound (fun a b => (A a b : ℝ)) B hA
    rw [Int.cast_det]
    exact hh.trans (le_of_eq (by simp [D]))
  let b : Fin r → ℤ := fun a => S a j
  let n := A.adjugate.mulVec b
  have hc := adjugate_cramer A b c h
  have hn : ∀ a, |(n a : ℝ)| ≤ D := by
    intro a
    have he := cramer_from_system A b c h a
    rw [hc a] at he
    rw [show (n a : ℝ) = ((A.adjugate.mulVec b) a : ℝ) by rfl, he]
    exact (cramer_numerator_bound (fun i k => (A i k : ℝ))
      (fun i => (b i : ℝ)) B a hA (fun i => (hS i j).trans hHB)).trans (le_of_eq (by simp [D]))
  refine ⟨fun i => ∑ a, S a i*n a, nonzero_integer_abs_cast _ hdet, hDb, ?_⟩
  intro i
  constructor
  · simp only [Int.cast_sum, Int.cast_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (A.det : ℝ)*((S a i : ℝ)*c a) = (S a i : ℝ)*(n a : ℝ)
    rw [← hc a]
    ring
  · push_cast
    calc
      _ ≤ ∑ a : Fin r, |(S a i : ℝ)*(n a : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
          (fun a => (S a i : ℝ)*(n a : ℝ))
      _ ≤ ∑ _a : Fin r, H*D := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (hS a i) (hn a) (abs_nonneg _) (by linarith)
      _ = H*(r:ℝ)*D := by simp [nsmul_eq_mul]; ring

/-- A solution of the normal equations yields the exact orthogonality of
its residual to every selected row. This is the linear algebra of Ps. -/
theorem normal_residual {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (x : Fin d → ℝ) (c : Fin r → ℝ)
    (h : ∀ i, (∑ a, (polarProjectorGram S i a : ℝ)*c a) = ∑ j, (S i j : ℝ)*x j) :
    ∀ i, (∑ j, (S i j : ℝ)*(x j-∑ a, (S a j : ℝ)*c a)) = 0 := by
  intro i
  have he : (∑ j, (S i j : ℝ)*(∑ a, (S a j : ℝ)*c a)) =
      ∑ a, (polarProjectorGram S i a : ℝ)*c a := by
    simp only [polarProjectorGram, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [mul_sub, Finset.sum_sub_distrib, he, h i, sub_self]

/-- Construct the real normal-equation solution directly from the integer
adjugate. The nonzero determinant is the only invertibility premise. -/
theorem integer_system_solution {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℝ) (hdet : A.det ≠ 0) :
    ∃ c : Fin r → ℝ, ∀ i, (∑ j, (A i j : ℝ)*c j) = b i := by
  classical
  have hd : (A.det : ℝ) ≠ 0 := by exact_mod_cast hdet
  let c : Fin r → ℝ := fun j => (∑ k, (A.adjugate j k : ℝ)*b k)/(A.det : ℝ)
  refine ⟨c, ?_⟩
  intro i
  have hadj : A * A.adjugate = A.det • (1 : Matrix (Fin r) (Fin r) ℤ) := Matrix.mul_adjugate A
  have hentry (k : Fin r) : (∑ j, (A i j : ℝ)*(A.adjugate j k : ℝ)) =
      if i = k then (A.det : ℝ) else 0 := by
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i k) hadj
    simp [Matrix.mul_apply, Matrix.one_apply] at h
    by_cases hik : i = k <;> simp [hik] at h ⊢ <;> exact_mod_cast h
  have hsum : (∑ j, (A i j : ℝ)*(∑ k, (A.adjugate j k : ℝ)*b k)) = (A.det : ℝ)*b i := by
    calc
      _ = ∑ k, (∑ j, (A i j : ℝ)*(A.adjugate j k : ℝ))*b k := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp [hentry, ite_mul]
  calc
    _ = (∑ j, (A i j : ℝ)*(∑ k, (A.adjugate j k : ℝ)*b k))/(A.det : ℝ) := by
      simp only [c, mul_div_assoc, Finset.sum_div]
    _ = _ := by rw [hsum]; field_simp

theorem construct_rational_projector {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (H : ℝ) (hH : 1 ≤ H)
    (hS : ∀ i j, |(S i j : ℝ)| ≤ H) (hdet : (polarProjectorGram S).det ≠ 0) :
    ∃ c : Fin d → Fin r → ℝ, ∃ N : Fin d → Fin d → ℤ,
      (∀ j i, (∑ a, (polarProjectorGram S i a : ℝ)*c j a) = (S i j : ℝ)) ∧
      (∀ j i, ((polarProjectorGram S).det : ℝ)*(∑ a, (S a i : ℝ)*c j a) = (N j i : ℝ)) ∧
      (∀ j i, |(N j i : ℝ)| ≤ H*(r:ℝ)*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r)) := by
  classical
  choose c hc using fun j : Fin d => integer_system_solution
    (polarProjectorGram S) (fun i => (S i j : ℝ)) hdet
  have hheight (j : Fin d) := projector_column_height S j (c j) H hH hS hdet (hc j)
  have hex (j : Fin d) : ∃ N : Fin d → ℤ, ∀ i,
      ((polarProjectorGram S).det : ℝ)*(∑ a, (S a i : ℝ)*c j a) = (N i : ℝ) ∧
      |(N i : ℝ)| ≤ H*(r:ℝ)*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r) := by
    obtain ⟨N, _, _, hN⟩ := hheight j
    exact ⟨N,hN⟩
  choose N hN using hex
  exact ⟨c,N,hc,fun j i => (hN j i).1,fun j i => (hN j i).2⟩

/-- A bounded real right-hand side has a bounded solution, with the
same determinant budget used for the rational projector. -/
theorem bounded_system_solution {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (B T : ℝ) (hB : 1 ≤ B) (hT : 0 ≤ T) (hdet : A.det ≠ 0)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (b : Fin r → ℝ) (hb : ∀ i, |b i| ≤ T) :
    ∃ c : Fin r → ℝ, (∀ i, (∑ j, (A i j : ℝ)*c j) = b i) ∧
      ∀ i, |c i| ≤ (r:ℝ)*((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r)*T := by
  classical
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd := nonzero_integer_abs_cast A.det hdet
  have hadjBound (i j : Fin r) : |(A.adjugate i j : ℝ)| ≤ D := by
    let e : Fin r → ℤ := fun k => if k = j then 1 else 0
    obtain ⟨x,hx⟩ := integer_system_solution A (fun k => (e k : ℝ)) hdet
    have hc := adjugate_cramer A e x hx i
    have he : A.adjugate.mulVec e i = A.adjugate i j := by
      simp [Matrix.mulVec,dotProduct,e,mul_ite]
    rw [he] at hc
    have ht := cramer_from_system A e x hx i
    rw [hc] at ht
    rw [ht]
    refine (cramer_numerator_bound (fun k l => (A k l : ℝ)) (fun k => (e k : ℝ)) B i hA ?_).trans
      (le_of_eq (by simp [D]))
    intro k
    by_cases hk : k = j <;> simp [e,hk] <;> linarith
  choose x hx using fun j : Fin r => integer_system_solution A
    (fun k => if k = j then (1:ℝ) else 0) hdet
  let c : Fin r → ℝ := fun i => ∑ j, x j i*b j
  refine ⟨c,?_,?_⟩
  · intro i
    calc
      _ = ∑ j, (∑ k, (A i k : ℝ)*x j k)*b j := by
        simp only [c,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp [hx,ite_mul]
  · intro i
    have hxB (j : Fin r) : |x j i| ≤ D := by
      let e : Fin r → ℤ := fun k => if k = j then 1 else 0
      have heq : ∀ k, (∑ l, (A k l : ℝ)*x j l) = (e k : ℝ) := by
        intro k
        rw [hx j k]
        by_cases hk : k = j <;> simp [e,hk]
      have hcr := adjugate_cramer A e (x j) heq i
      have he : A.adjugate.mulVec e i = A.adjugate i j := by
        simp [Matrix.mulVec,dotProduct,e,mul_ite]
      rw [he] at hcr
      have hh := mul_le_mul_of_nonneg_right hd (abs_nonneg (x j i))
      rw [one_mul,← abs_mul,hcr] at hh
      exact hh.trans (hadjBound i j)
    calc
      |c i| ≤ ∑ j, |x j i*b j| := by
        simpa only [c,Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
          (fun j => x j i*b j)
      _ ≤ ∑ _j : Fin r, D*T := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hxB j) (hb j) (abs_nonneg _) hD
      _ = _ := by simp [nsmul_eq_mul,D]; ring

/-- The slow image of a horizontal column is controlled by the polar
pairings S V, without any bound on V itself. -/
theorem slow_image_bound {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ)
    (v : Fin d → ℝ) (H T : ℝ) (hH : 1 ≤ H) (hT : 0 ≤ T)
    (hS : ∀ i j, |(S i j : ℝ)| ≤ H) (hdet : (polarProjectorGram S).det ≠ 0)
    (hv : ∀ i, |∑ j, (S i j : ℝ)*v j| ≤ T) :
    ∃ c : Fin r → ℝ,
      (∀ i, (∑ a, (polarProjectorGram S i a : ℝ)*c a) = ∑ j, (S i j : ℝ)*v j) ∧
      (∀ i, |∑ a, (S a i : ℝ)*c a| ≤ (r:ℝ)^2*H*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r)*T) := by
  let B := 1+(d:ℝ)*H^2+H
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg H)]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG (i j : Fin r) : |(polarProjectorGram S i j : ℝ)| ≤ B := by
    apply (gram_entry_bound S H (by linarith) hS i j).trans
    dsimp [B]
    linarith
  obtain ⟨c,hc,hcb⟩ := bounded_system_solution (polarProjectorGram S) B T hB hT hdet hG
    (fun i => ∑ j, (S i j : ℝ)*v j) hv
  refine ⟨c,hc,?_⟩
  intro i
  calc
    _ ≤ ∑ a : Fin r, |(S a i : ℝ)*c a| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
        (fun a => (S a i : ℝ)*c a)
    _ ≤ ∑ _a : Fin r, H*((r:ℝ)*D*T) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (hS a i) (hcb a) (abs_nonneg _) (by linarith)
    _ = _ := by simp [nsmul_eq_mul,D,B]; ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Extract the individual transference bounds from the two
Minkowski product estimates and the lower volume-product estimate. The opposite dual indexing is already built
into `mu`. The geometric
Minkowski and volume premises are deliberately explicit. -/
theorem transference_products {d : ℕ} (lam mu : Fin d → ℝ)
    (v w A B : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hA : 0 ≤ A) (hB : 0 < B)
    (hl : 0 ≤ ∏ i, lam i) (hm : 0 ≤ ∏ i, mu i)
    (hL : (∏ i, lam i) * v ≤ A)
    (hM : (∏ i, mu i) * w ≤ A) (hvol : B ≤ v*w)
    (hopp : ∀ i, 1 ≤ lam i * mu i) :
    ∀ i, lam i * mu i ≤ A^2/B := by
  intro i
  apply product_to_individual (fun j => lam j * mu j) (A^2/B) hopp
  rw [Finset.prod_mul_distrib]
  apply (le_div_iff₀ hB).mpr
  calc
    _ ≤ ((∏ j, lam j) * (∏ j, mu j)) * (v*w) :=
      mul_le_mul_of_nonneg_left hvol (mul_nonneg hl hm)
    _ = ((∏ j, lam j)*v)*((∏ j, mu j)*w) := by ring
    _ ≤ A*A := mul_le_mul hL hM (mul_nonneg hm hw.le) hA
    _ = A^2 := by ring

/-- A gap in the primal minima forces the corresponding dual minimum
below the polar radius used in the manuscript. -/
theorem dual_gap (lam mu L b K : ℝ) (hL : 0 < L)
    (hb : 0 < b) (hmu : 0 ≤ mu) (hgap : L*b < lam)
    (htr : lam*mu ≤ K) : mu ≤ K/(L*b) := by
  apply (le_div_iff₀ (mul_pos hL hb)).mpr
  calc
    mu*(L*b) ≤ mu*lam := mul_le_mul_of_nonneg_left hgap.le hmu
    _ = lam*mu := by ring
    _ ≤ K := htr

/-- Integer lattice pairings vanish throughout a primal/dual
pair of short-return families if their polar bound is below one. -/
theorem short_dual_rows {r s d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (N : Fin s → Fin d → ℤ)
    (b K L : ℝ) (hb : 0 < b) (hL : 0 < L) (hKL : K < L)
    (hpair : ∀ i j, |∑ a, (S i a : ℝ)*(N j a : ℝ)| ≤ b*(K/(L*b))) :
    ∀ i j, ∑ a, (S i a : ℝ)*(N j a : ℝ) = 0 := by
  intro i j
  apply polar_annihilation (S i) (N j)
  have he : b*(K/(L*b)) = K/L := by
    field_simp [hb.ne', hL.ne'] <;> ring
  have h := hpair i j
  rw [he] at h
  exact h.trans_lt ((div_lt_iff₀ hL).mpr (by simpa using hKL))

end TrilinearHilbert

namespace TrilinearHilbert

/-- The two inscribed cross-polytopes of reciprocal determinants give
this volume-product lower bound, once their geometric volume formulas
and containment estimates have been established. -/
theorem cross_volume_product (v w a det : ℝ) (ha : 0 ≤ a)
    (hd : 0 < det) (hv : a*det ≤ v) (hw : a/det ≤ w) :
    a^2 ≤ v*w := by
  have he : a*det*(a/det) = a^2 := by field_simp [hd.ne'] <;> ring
  rw [← he]
  exact mul_le_mul hv hw (div_nonneg ha hd.le) ((mul_nonneg ha hd.le).trans hv)

end TrilinearHilbert

end

/-!
# Exact phase splitting

Phase algebra of Lemmas 4.4 and 4.5, pp.19–20.

## Main declarations

* Definitions: `phaseSymAux`, `phaseSkewAux`, `phasePeriodization`, `phaseRate`, `phaseMode`, `phaseCoeff` and others.
* Results: `kernel_linear_split`, `bounded_multiplier_error`, `global_chart_fourier`, `family_shell_mass`, `family_truncation`, `product_approx`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

section Bilinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def phaseSymAux (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : ℝ := (C u v+C v u)/2

def phaseSkewAux (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : ℝ := (C u v-C v u)/2

/-- The symmetric phase is a difference of three quadratic terms. -/
theorem symmetric_phase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u n : E) :
    phaseSymAux C u (u-n) = (phaseSymAux C u u + phaseSymAux C (u-n) (u-n) - phaseSymAux C n n)/2 := by
  unfold phaseSymAux
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- The skew phase splits off the fast-slow quadratic and the rational
linear phase attached to the selected slow lattice value N. -/
theorem skew_phase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (uf us nf ns : E) (hiso : C uf nf = C nf uf) :
    phaseSkewAux C (uf+us) (uf+us-(nf+ns)) =
      phaseSkewAux C uf us - phaseSkewAux C uf ns +
      phaseSkewAux C us (uf+us-(nf+ns)) := by
  unfold phaseSkewAux
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hiso]
  ring

/-- Full phase decomposition at one lattice point. -/
theorem full_phase_split (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (uf us nf ns : E) (hiso : C uf nf = C nf uf) :
    C (uf+us) (uf+us-(nf+ns)) =
      phaseSymAux C (uf+us) (uf+us)/2 + phaseSkewAux C uf us - phaseSkewAux C uf ns +
      phaseSymAux C (uf+us-(nf+ns)) (uf+us-(nf+ns))/2 +
      phaseSkewAux C us (uf+us-(nf+ns)) - phaseSymAux C (nf+ns) (nf+ns)/2 := by
  have hs := symmetric_phase C (uf+us) (nf+ns)
  have ha := skew_phase C uf us nf ns hiso
  have he : C (uf+us) (uf+us-(nf+ns)) =
      phaseSymAux C (uf+us) (uf+us-(nf+ns)) +
      phaseSkewAux C (uf+us) (uf+us-(nf+ns)) := by
    unfold phaseSymAux phaseSkewAux
    ring
  linarith
end Bilinear

/-- This justifies the equality cutoff in Lemma 4.4. -/
theorem slow_lattice_separation {d : ℕ} (q : ℕ) (hq : 0 < q)
    (a b : Fin d → ℤ) (hne : a ≠ b) :
    ∃ i, 1/(q:ℝ) ≤ |(a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)| := by
  classical
  have hex : ∃ i, a i ≠ b i := by
    by_contra hn
    push_neg at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hz := nonzero_integer_abs_cast (a i-b i) (sub_ne_zero.mpr hi)
  rw [Int.cast_sub] at hz
  rw [← sub_div, abs_div, abs_of_pos hqr]
  exact div_le_div_of_nonneg_right hz hqr.le

/-- Exact Kronecker selector on the rational slow lattice. The cutoff
can be any smooth function with the paper's support and value at zero. -/
theorem equality_cutoff {d : ℕ} (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (a b : Fin d → ℤ) :
    E (fun i => (a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)) = if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have h0 : (fun i => (a i:ℝ)/(q:ℝ)-(a i:ℝ)/(q:ℝ)) = 0 := by
      funext i
      exact sub_self _
    rw [h0, if_pos rfl]
    exact hzero
  · rw [if_neg hab]
    apply hsupp
    obtain ⟨i,hi⟩ := slow_lattice_separation q hq a b hab
    refine ⟨i,?_⟩
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have h : 1/(3*(q:ℝ)) ≤ 1/(q:ℝ) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 3*(q:ℝ)) hqr).mpr
      linarith
    exact h.trans hi

/-- The symmetric quadratic residue phase is unchanged by a lattice shift
P0*m when P0/2 clears the denominators of the symmetric coefficient. This uses integer coordinates. -/
theorem residue_quadratic {d : ℕ} (C : Fin d → Fin d → ℝ)
    (K : Fin d → Fin d → ℤ) (P : ℕ) (n m : Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    ∃ z : ℤ,
      (∑ i, ∑ j, ((n i:ℝ)+2*(P:ℝ)*(m i:ℝ))*C i j*((n j:ℝ)+2*(P:ℝ)*(m j:ℝ)))/2 -
      (∑ i, ∑ j, (n i:ℝ)*C i j*(n j:ℝ))/2 = (z:ℝ) := by
  refine ⟨∑ i, ∑ j, (m i*K i j*n j+n i*K i j*m j+2*(P:ℤ)*m i*K i j*m j),?_⟩
  push_cast
  -- Move the factor 1/2 into each sum before expanding the lattice shift.
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK]
  ring

/-- Exact lift relation in Lemma 4.5. -/
theorem progression_lift {d : ℕ} (θ : Fin d → ℝ)
    (x t : ℝ) (j a : ℤ) (mj ma mt : Fin d → ℤ) :
    ∀ i, (θ i*(x+(j:ℝ)*t)-(mj i:ℝ)) -
      (θ i*(x+(a:ℝ)*t)-(ma i:ℝ)) - ((j-a:ℤ):ℝ)*(θ i*t-(mt i:ℝ)) =
      ((ma i-mj i+(j-a)*mt i : ℤ):ℝ) := by
  intro i
  push_cast
  ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- The coefficient-counting step of Lemma 4.4. -/
theorem phase_shell_decay_aux {I : Type*} (s : Finset I) (a : I → ℂ)
    (D C T : ℝ) (p q : ℕ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hcount : (s.card : ℝ) ≤ C*T^p)
    (hcoeff : ∀ i ∈ s, ‖a i‖ ≤ D/T^(p+q)) :
    ∑ i ∈ s, ‖a i‖ ≤ C*D/T^q := by
  have ht : 0 < T := by linarith
  have hd : 0 ≤ D/T^(p+q) := by positivity
  calc
    _ ≤ ∑ _i ∈ s, D/T^(p+q) := Finset.sum_le_sum hcoeff
    _ = (s.card : ℝ)*(D/T^(p+q)) := by simp [nsmul_eq_mul]
    _ ≤ (C*T^p)*(D/T^(p+q)) := mul_le_mul_of_nonneg_right hcount hd
    _ = C*D/T^q := by
      rw [pow_add]
      field_simp [ht.ne'] <;> ring

/-- Finite shell pooling with a uniform coefficient envelope; collisions
are handled by the triangle inequality, without injectivity of frequencies. -/
theorem pool_envelope {I J : Type*} [Fintype I] [Fintype J]
    (a : I → J → ℂ) (M : ℝ) (h : ∀ i, ∑ j, ‖a i j‖ ≤ M) :
    ∑ j, ‖∑ i, a i j‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ j, ∑ i, ‖a i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact norm_sum_le _ _
    _ = ∑ i, ∑ j, ‖a i j‖ := Finset.sum_comm
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform finite tail estimate for dyadic Fourier shells. A geometric
majorant with ratio at most 1/2 costs at most twice the first envelope. -/
theorem finite_shell_tail (f : ℕ → ℝ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hf : ∀ n, f n ≤ M*r^n) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ 2*M*(1-r^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hstep : M*r^N ≤ 2*M*r^N*(1-r) := by
      have h : 1 ≤ 2*(1-r) := by linarith
      calc
        M*r^N = M*r^N*1 := by ring
        _ ≤ M*r^N*(2*(1-r)) := mul_le_mul_of_nonneg_left h (mul_nonneg hM (pow_nonneg hr _))
        _ = _ := by ring
    nlinarith [hf N]

/-- The full absolute tail follows from the geometric majorant. This
handles summing the shells after the Fourier decay estimate is obtained. -/
theorem infinite_shell_tail (f : ℕ → ℝ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hf0 : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ M*r^n) :
    Summable f ∧ (∑' n, f n) ≤ 2*M := by
  have hr1 : r < 1 := by linarith
  have hg : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr hr1
  have hmg : Summable (fun n : ℕ => M*r^n) := hg.mul_left M
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hf hmg
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M*r^n := Summable.tsum_le_tsum hf hs hmg
    _ = M/(1-r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]; ring
    _ ≤ 2*M := (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by nlinarith [mul_nonneg hM (show 0 ≤ 1-2*r by linarith)])

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Common integer denominator for a coordinate of the frequency
sigma_N + Ps^T p / P1 + ell / P0 in the manuscript's periodic expansion. The normal form below preserves the
dependence on the integer Fourier
indices without imposing a bound on V. -/
theorem frequency_denominator {d : ℕ} (n ell A B P1 P0 : ℤ)
    (b p : Fin d → ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h1 : P1 ≠ 0) (h0 : P0 ≠ 0) :
    let N := n*B*P1*P0 + (∑ j, b j*p j)*A*P0 + ell*A*B*P1
    (n:ℝ)/(A:ℝ) + (∑ j, (b j:ℝ)*(p j:ℝ))/((B:ℝ)*(P1:ℝ)) +
      (ell:ℝ)/(P0:ℝ) = (N:ℝ)/((A:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)) := by
  dsimp only
  have ha : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB
  have hp1 : (P1:ℝ) ≠ 0 := by exact_mod_cast h1
  have hp0 : (P0:ℝ) ≠ 0 := by exact_mod_cast h0
  push_cast
  field_simp [ha,hb,hp1,hp0] <;> ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-- The residue-class periodization used in Lemma 4.4, with the slow
variable retained as an independent parameter. The summand F includes
its amplitude, equality selector, and bounded phase. -/
noncomputable def phasePeriodization {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) : ℂ :=
  ∑' n : Fin d → ℤ, F s (fun i => u i-((a i+P*n i : ℤ):ℝ))

/-- Exact horizontal periodicity by a bijective shift of the entire
integer lattice. No finite approximation or bound on u is needed. -/
theorem periodic_shift {d : ℕ} (P : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    phasePeriodization P a F s (fun i => u i+(P:ℝ)*(m i:ℝ)) =
      phasePeriodization P a F s u := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun n => n-m
      invFun := fun n => n+m
      left_inv := fun n => sub_add_cancel n m
      right_inv := fun n => add_sub_cancel_right n m }
  unfold phasePeriodization
  calc
    _ = ∑' n : Fin d → ℤ, F s (fun i => u i-((a i+P*(e n i) : ℤ):ℝ)) := by
      apply tsum_congr
      intro n
      congr 1
      funext i
      change u i+(P:ℝ)*(m i:ℝ)-((a i+P*n i:ℤ):ℝ) =
        u i-((a i+P*(n i-m i):ℤ):ℝ)
      push_cast
      ring
    _ = _ := e.tsum_eq (fun n : Fin d → ℤ => F s (fun i => u i-((a i+P*n i : ℤ):ℝ)))

/-- On a unit coordinate neighborhood of u0 the lattice sum is
one fixed finite sum, uniformly in the slow variable. This is the local
finiteness input to the smooth-periodization argument. -/
theorem local_finite {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (s u u0 : Fin d → ℝ) (R : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, |u i-u0 i| ≤ 1) :
    (∑' n : Fin d → ℤ, F s (fun i => u i-(n i:ℝ))) =
      ∑ n ∈ latticeBox u0 (R+1), F s (fun i => u i-(n i:ℝ)) := by
  classical
  apply tsum_eq_sum
  intro n hn
  by_contra h
  apply hn
  apply (mem_lattice_box u0 (R+1) n).mpr
  intro i
  have ht := abs_add_le (u0 i-u i) (u i-(n i:ℝ))
  rw [show u0 i-u i+(u i-(n i:ℝ)) = u0 i-(n i:ℝ) by ring, abs_sub_comm (u0 i) (u i)] at ht
  linarith [hu i, hs s _ h i]

/-- Evaluation of the equality selector on a slow lattice point. The residual slow coordinate is eliminated before
Fourier expansion. -/
theorem slow_selector {d : ℕ} (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (s w N : Fin d → ℝ) (a b : Fin d → ℤ)
    (ha : ∀ i, s i-w i = (a i:ℝ)/(q:ℝ))
    (hb : ∀ i, N i = (b i:ℝ)/(q:ℝ)) :
    E (fun i => s i-w i-N i) = if a = b then 1 else 0 := by
  have he : (fun i => s i-w i-N i) =
      (fun i => (a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)) := by
    funext i
    rw [ha, hb]
  rw [he]
  exact equality_cutoff q hq E hzero hsupp a b

/-- Fourier rate on the unit period. -/
noncomputable def phaseRate (k : ℤ) : ℂ :=
  -((2 * Real.pi * (k:ℝ) : ℝ):ℂ) * Complex.I

noncomputable def phaseMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (phaseRate k * (x:ℂ))

theorem mode_phase (k : ℤ) (x : ℝ) :
    phaseMode k x = quadraticChartPhase (-(k:ℝ)*x) := by
  unfold phaseMode phaseRate quadraticChartPhase
  congr 1
  push_cast
  ring

theorem mode_derivative (k : ℤ) (x : ℝ) :
    HasDerivAt (phaseMode k) (phaseRate k * phaseMode k x) x := by
  have h := (Complex.hasDerivAt_exp (phaseRate k * (x:ℂ))).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).const_mul (phaseRate k))
  have hr := h.comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.exp (phaseRate k * (y:ℂ))) _ x
  simpa [phaseMode, Function.comp_def, mul_comm] using hr

noncomputable def phaseCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x * phaseMode k x

/-- A single integration by parts on the unit period: both endpoint
terms cancel by periodicity. Uses Mathlib's analytic integration theorem. -/
theorem fourier_ibp (f df : ℝ → ℂ) (k : ℤ)
    (hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt f (df x) x)
    (hi : IntervalIntegrable df volume 0 1)
    (hp : f 1 = f 0) :
    phaseCoeff df k = -(phaseRate k) * phaseCoeff f k := by
  have hm : Continuous (fun x : ℝ => phaseRate k * phaseMode k x) := by
    unfold phaseMode
    fun_prop
  have hib := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x _ => mode_derivative k x) hi (hm.intervalIntegrable 0 1)
  have h0 : phaseMode k 0 = 1 := by
    rw [mode_phase, mul_zero, phase_zero]
  have h1 : phaseMode k 1 = 1 := by
    rw [mode_phase, mul_one, ← Int.cast_neg, phase_int]
  rw [h0, h1, hp, sub_self, zero_sub] at hib
  have he : (fun x : ℝ => f x * (phaseRate k * phaseMode k x)) =
      (fun x : ℝ => phaseRate k * (f x * phaseMode k x)) := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul] at hib
  unfold phaseCoeff
  linear_combination hib

/-- Iteration of interval integration by parts for a periodic
coordinate derivative chain. The Gevrey estimates on this chain remain
separate from the Fourier identity. -/
theorem fourier_iterated (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0) :
    phaseCoeff (f m) k = (-(phaseRate k))^m * phaseCoeff (f 0) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fourier_ibp (f m) (f (m+1)) k (hd m) (hi m) (hp m), ih, pow_succ]
    ring

/-- Decay from a coordinate derivative bound. The coefficient of
the m-th derivative is bounded separately using its L1 estimate. -/
theorem fourier_decay (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ) (M : ℝ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0)
    (hk : k ≠ 0) (hM : ‖phaseCoeff (f m) k‖ ≤ M) :
    ‖phaseCoeff (f 0) k‖ ≤ M/‖phaseRate k‖^m := by
  have hkc : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hreal : 2 * Real.pi * (k:ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkc
  have hc : ((2 * Real.pi * (k:ℝ) : ℝ):ℂ) ≠ 0 := by exact_mod_cast hreal
  have hrate : phaseRate k ≠ 0 := by
    unfold phaseRate
    exact mul_ne_zero (neg_ne_zero.mpr hc) Complex.I_ne_zero
  rw [fourier_iterated f k m hd hi hp, norm_mul, norm_pow, norm_neg] at hM
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hrate) _)).mpr
  simpa [mul_comm] using hM

/-- The unit Fourier mode has norm one, so a derivative supremum bound
controls its Fourier coefficient with no extra length factor. -/
theorem phase_coeff_sup (f : ℝ → ℂ) (k : ℤ) (M : ℝ)
    (h : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f x‖ ≤ M) :
    ‖phaseCoeff f k‖ ≤ M := by
  unfold phaseCoeff
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f x * phaseMode k x‖ ≤ M := by
    intro x hx
    rw [norm_mul, mode_phase, phase_norm, mul_one]
    exact h x hx
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem fourier_decay_sup (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ) (M : ℝ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0) (hk : k ≠ 0)
    (hM : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f m x‖ ≤ M) :
    ‖phaseCoeff (f 0) k‖ ≤ M/‖phaseRate k‖^m := by
  exact fourier_decay f k m M hd hi hp hk (phase_coeff_sup (f m) k M hM)

/-- Pointwise horizontal chart phase cancellation of Lemma 4.5. Each coordinate-pair contribution is treated with
the progression
weights. Summation against the matrix entries preserves the identity. -/
theorem horizontal_separation (i a b x t U w d ka kb ki : ℝ)
    (hab : a ≠ b) :
    (U*(x+i*t))*(w+(i-a)*d+ki) +
      (i-b)/(b-a)*(U*(x+a*t))*(w+ka) +
      (a-i)/(b-a)*(U*(x+b*t))*(w+(b-a)*d+kb) =
    (i-a)*(i-b)*(U*t)*d +
      U*(x+i*t)*ki + (i-b)/(b-a)*U*(x+a*t)*ka +
      (a-i)/(b-a)*U*(x+b*t)*kb := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- The residual linear phase is expressible in the two remaining slots,
with coefficients independent of the physical interval scale. -/
theorem linear_separation (a b x t p q : ℝ) (hab : a ≠ b) :
    p*x+q*t = ((b*p-q)/(b-a))*(x+a*t)+((q-a*p)/(b-a))*(x+b*t) := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- Full ordinary quadratic plus linear phase, i.e. the dimension-zero
case of progression separation, with exactly three unimodular factors. -/
theorem pure_phase_product (i a b x t lam β : ℝ) (hab : a ≠ b) :
    quadraticChartPhase (lam*(x+i*t)^2+β*(x+i*t)) =
      quadraticChartPhase (-(i-b)/(b-a)*lam*(x+a*t)^2+β*(b-i)/(b-a)*(x+a*t)) *
      quadraticChartPhase (-(a-i)/(b-a)*lam*(x+b*t)^2+β*(i-a)/(b-a)*(x+b*t)) *
      quadraticChartPhase (lam*(i-a)*(i-b)*t^2) := by
  rw [← phase_add, ← phase_add]
  congr 1
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-- Absolute summability on the index type, from a finite-shell
partition. -/
theorem shell_partition_summable {I : Type*} {S : ℕ → Type*}
    [∀ n, Fintype (S n)] (e : (Σ n, S n) ≃ I) (a : I → ℂ)
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : S n, ‖a (e ⟨n,j⟩)‖ ≤ M*r^n) :
    Summable (fun i => ‖a i‖) ∧ (∑' i, ‖a i‖) ≤ 2*M := by
  let f : (Σ n, S n) → ℝ := fun i => ‖a (e i)‖
  let g : ℕ → ℝ := fun n => ∑ j : S n, ‖a (e ⟨n,j⟩)‖
  have hg := infinite_shell_tail g M r hM hr hr2
    (fun n => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) h
  have hf : Summable f := by
    apply (summable_sigma_of_nonneg (f := f) (fun i => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype (fun j : S n => f ⟨n,j⟩)).summable, ?_⟩
    simpa [f, g, tsum_fintype] using hg.1
  refine ⟨e.summable_iff.mp hf, ?_⟩
  calc
    (∑' i : I, ‖a i‖) = ∑' i, f i := (e.tsum_eq (fun i : I => ‖a i‖)).symm
    _ = ∑' n, ∑' j : S n, f ⟨n,j⟩ := hf.tsum_sigma
    _ = ∑' n, g n := by simp [f, g, tsum_fintype]
    _ ≤ 2*M := hg.2

/-- Fourier reconstruction on a finite-dimensional unit torus,
using Mathlib's completeness theorem. -/
theorem torus_reconstruction {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖)) :
    HasSum (fun n : d → ℤ => UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n) f := by
  exact UnitAddTorus.hasSum_mFourier_series_of_summable
    (Summable.of_norm_bounded h (fun _ => le_rfl))

theorem torus_pointwise {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (x : UnitAddTorus d) :
    (∑' n : d → ℤ, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n x) = f x := by
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm_bounded h (fun _ => le_rfl)) x).tsum_eq

/-- A uniform truncation estimate for the multidimensional Fourier
series. The omitted coefficient mass controls the supremum norm error. -/
theorem torus_truncation {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) :
    ‖f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n‖ ≤
      ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ := by
  let b : (d → ℤ) → C(UnitAddTorus d, ℂ) :=
    fun n => UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n
  have hs := torus_reconstruction f h
  have he := hs.summable.sum_add_tsum_subtype_compl s
  change (∑ n ∈ s, b n) + (∑' n : {n : d → ℤ // n ∉ s}, b n.1) = ∑' n, b n at he
  have ht : (∑' n, b n) = f := hs.tsum_eq
  rw [ht] at he
  have hd : f - ∑ n ∈ s, b n = ∑' n : {n : d → ℤ // n ∉ s}, b n.1 := by
    rw [← he, add_sub_cancel_left]
  change ‖f - ∑ n ∈ s, b n‖ ≤ _
  rw [hd]
  have hn : ∀ n, ‖b n‖ = ‖UnitAddTorus.mFourierCoeff f n‖ := by
    intro n
    simp [b, norm_smul, UnitAddTorus.mFourier_norm]
  have hc : Summable (fun n : {n : d → ℤ // n ∉ s} => ‖b n.1‖) := by
    simpa only [hn, Function.comp_def] using h.subtype (fun n => n ∉ s)
  simpa only [hn] using norm_tsum_le_tsum_norm hc

/-- The chart-frequency character on real lifts of the unit torus. This identifies the library monomials with the
manuscript convention. -/
theorem torus_real_lift {d : Type*} [Fintype d]
    (n : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) =
      ∏ j, quadraticChartPhase ((n j : ℝ)*x j) := by
  change (∏ j, fourier (n j) (x j : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply]
  unfold quadraticChartPhase
  congr 1
  push_cast
  ring

/-- Bound the pointwise truncation uniformly after an arbitrary pullback
of the torus map, including the unbounded horizontal frequencies. -/
theorem chart_pullback_tail {d X : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) (u : X → UnitAddTorus d) (x : X) :
    ‖f (u x) - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n (u x)‖ ≤
      ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ := by
  let g : C(UnitAddTorus d, ℂ) := f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n
  have hg := ContinuousMap.norm_coe_le_norm g (u x)
  have hb := torus_truncation f h s
  simpa [g] using hg.trans hb

/-- Combining two finite separated expansions, with the two remaining
physical slots and the time slot retained. -/
theorem separated_product {I J : Type*}
    (s : Finset I) (t : Finset J) (c : I → ℂ) (e : J → ℂ)
    (A B Q : I → ℂ) (A' B' Q' : J → ℂ) :
    (∑ i ∈ s, c i * A i * B i * Q i) * (∑ j ∈ t, e j * A' j * B' j * Q' j) =
      ∑ i ∈ s, ∑ j ∈ t, (c i * e j) * (A i * A' j) * (B i * B' j) * (Q i * Q' j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TrilinearHilbert

namespace TrilinearHilbert

/-- Coordinate derivative of a quadratic exponential with bounded
coefficients. -/
theorem quadratic_phase_derivative (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => phaseMode (-1) (a*y^2+b*y+c))
      ((2*a*x+b) • (phaseRate (-1) * phaseMode (-1) (a*x^2+b*x+c))) x := by
  have hp : HasDerivAt (fun y : ℝ => a*y^2+b*y+c) (2*a*x+b) x := by
    have h1 := ((hasDerivAt_id x).pow 2).const_mul a
    have h2 := (hasDerivAt_id x).const_mul b
    convert (h1.add h2).add_const c using 1 <;> simp [id] <;> ring
  exact (mode_derivative (-1) (a*x^2+b*x+c)).scomp x hp

/-- Local quantitative bound for the first derivative of the phase. -/
theorem quadratic_phase_derivative_bound (a b c x A B R : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hx : |x| ≤ R) :
    ‖(2*a*x+b) • (phaseRate (-1) * phaseMode (-1) (a*x^2+b*x+c))‖ ≤
      (2*A*R+B)*‖phaseRate (-1)‖ := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hprod : |a| *|x| ≤ A*R :=
    mul_le_mul ha hx (abs_nonneg x) hA
  have hsum : |2*a*x+b| ≤ 2*A*R+B := by
    calc
      _ ≤ |2*a*x| + |b| := abs_add_le _ _
      _ = 2*(|a| *|x|)+|b| := by rw [abs_mul, abs_mul]; norm_num <;> ring
      _ ≤ _ := by linarith
  rw [norm_smul, Real.norm_eq_abs, norm_mul, mode_phase, phase_norm, mul_one]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Quantitative cutoff for a torus Fourier series whose omitted modes
are enumerated by shells beginning at K. This composes Fourier
reconstruction with the shell summation bound. -/
theorem torus_dyadic_cutoff {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) {S : ℕ → Type*} [∀ n, Fintype (S n)]
    (e : (Σ n, S n) ≃ {n : d → ℤ // n ∉ s})
    (M r : ℝ) (K : ℕ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hs : ∀ n, ∑ j : S n, ‖UnitAddTorus.mFourierCoeff f (e ⟨n,j⟩).1‖ ≤ M*r^(K+n)) :
    ‖f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n‖ ≤ 2*M*r^K := by
  have hb := shell_partition_summable e
    (fun n : {n : d → ℤ // n ∉ s} => UnitAddTorus.mFourierCoeff f n.1)
    (M*r^K) r (mul_nonneg hM (pow_nonneg hr _)) hr hr2
    (fun n => by simpa only [pow_add, mul_assoc] using hs n)
  calc
    _ ≤ ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ :=
      torus_truncation f h s
    _ ≤ 2*(M*r^K) := hb.2
    _ = 2*M*r^K := by ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Max-coordinate lattice radius, including the zero-dimensional lattice. The extra one assigns the zero mode to
shell zero. -/
def phaseRadius {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  1 + Finset.univ.sup (fun j => (v j).natAbs)

def shellIndex {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  (phaseRadius v).log2

abbrev PhaseShell (d n : ℕ) := {v : Fin d → ℤ // shellIndex v = n}

theorem shell_bounds {d n : ℕ} (v : PhaseShell d n) :
    2^n ≤ phaseRadius v.1 ∧ phaseRadius v.1 < 2^(n+1) := by
  have hp : phaseRadius v.1 ≠ 0 := by unfold phaseRadius; omega
  have hl := Nat.log2_self_le hp
  have hu := Nat.lt_log2_self (n := phaseRadius v.1)
  have he : (phaseRadius v.1).log2 = n := v.property
  exact ⟨by simpa only [he] using hl, by simpa only [he] using hu⟩

/-- Every coordinate lies in a finite integer box, with no restriction on
which lattice points are considered in the complete infinite partition. -/
theorem coordinate_bound {d n : ℕ} (v : PhaseShell d n) (j : Fin d) :
    (v.1 j).natAbs < 2^(n+1) := by
  have h : (v.1 j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (v.1 i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (v.1 i).natAbs) (Finset.mem_univ j)
  have hu := (shell_bounds v).2
  unfold phaseRadius at hu
  omega

/-- A concrete finite box encoding. The sign is retained, so positive and
negative frequencies cannot be accidentally identified. -/
def phaseEncode {d n : ℕ} (v : PhaseShell d n) : Fin d → Fin (2*2^(n+1)+1) :=
  fun j => ⟨(v.1 j + (2^(n+1) : ℕ)).toNat, by
    have h := coordinate_bound v j
    have h' : |v.1 j| < (2^(n+1) : ℕ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    have hh := abs_lt.mp h'
    have ht := Int.toNat_of_nonneg (show 0 ≤ v.1 j + (2^(n+1) : ℕ) by omega)
    omega⟩

theorem phase_encode_injective (d n : ℕ) : Function.Injective (@phaseEncode d n) := by
  intro u v h
  apply Subtype.ext
  funext j
  have h' := congrArg (fun f => (f j).val) h
  have hu := coordinate_bound u j
  have hv := coordinate_bound v j
  have hu' : |u.1 j| < (2^(n+1) : ℕ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hu
  have hv' : |v.1 j| < (2^(n+1) : ℕ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hv
  have h1 := (abs_lt.mp hu').1
  have h2 := (abs_lt.mp hv').1
  have hu0 := Int.toNat_of_nonneg (show 0 ≤ u.1 j + (2^(n+1) : ℕ) by omega)
  have hv0 := Int.toNat_of_nonneg (show 0 ≤ v.1 j + (2^(n+1) : ℕ) by omega)
  change (u.1 j + (2^(n+1) : ℕ)).toNat = (v.1 j + (2^(n+1) : ℕ)).toNat at h'
  omega

noncomputable instance shellFintype (d n : ℕ) : Fintype (PhaseShell d n) :=
  Fintype.ofInjective phaseEncode (phase_encode_injective d n)

/-- A box count with the correct dimension exponent. -/
theorem shell_card (d n : ℕ) :
    Fintype.card (PhaseShell d n) ≤ (2*2^(n+1)+1)^d := by
  simpa [Fintype.card_fun] using
    (Fintype.card_le_of_injective phaseEncode (phase_encode_injective d n))

def shellEquiv (d : ℕ) : (Σ n, PhaseShell d n) ≃ (Fin d → ℤ) :=
  Equiv.sigmaFiberEquiv (@shellIndex d)

/-- Only coefficient decay on these concrete shells is required. -/
theorem lattice_summable (d : ℕ) (a : (Fin d → ℤ) → ℂ)
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : PhaseShell d n, ‖a j.1‖ ≤ M*r^n) :
    Summable (fun j => ‖a j‖) ∧ (∑' j, ‖a j‖) ≤ 2*M := by
  apply shell_partition_summable (shellEquiv d) a M r hM hr hr2
  intro n
  exact h n

/-- Fourier reconstruction on the torus from concrete lattice-shell
bounds, without a separately assumed global summability statement. -/
theorem torus_from_shells (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : PhaseShell d n, ‖UnitAddTorus.mFourierCoeff f j.1‖ ≤ M*r^n) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  exact torus_reconstruction f
    (lattice_summable d (UnitAddTorus.mFourierCoeff f) M r hM hr hr2 h).1

end TrilinearHilbert

namespace TrilinearHilbert

/-- Derivative recurrence for a function whose logarithmic derivative is
an affine function L with constant derivative mu. -/
noncomputable def phaseJet (f L : ℝ → ℂ) (mu : ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | 1 => fun x => L x * f x
  | n+2 => fun x => L x * phaseJet f L mu (n+1) x +
      ((n+1 : ℕ) : ℂ) * mu * phaseJet f L mu n x

/-- Prove the recurrence is the successive derivative chain, by
simultaneous induction on two consecutive derivatives. -/
theorem jet_derivative (f L : ℝ → ℂ) (mu : ℂ) (x : ℝ)
    (hf : HasDerivAt f (L x*f x) x) (hL : HasDerivAt L mu x) (n : ℕ) :
    HasDerivAt (phaseJet f L mu n) (phaseJet f L mu (n+1) x) x := by
  have hp : ∀ k : ℕ,
      HasDerivAt (phaseJet f L mu k) (phaseJet f L mu (k+1) x) x ∧
      HasDerivAt (phaseJet f L mu (k+1)) (phaseJet f L mu (k+2) x) x := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [phaseJet] using hf, ?_⟩
      refine ((hL.mul hf).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_ <;> simp [phaseJet] <;> ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have ha := hL.mul ih.2
      have hb := ih.1.const_mul (((k+1 : ℕ) : ℂ)*mu)
      have hc := ha.add hb
      change HasDerivAt
        (fun y => L y * phaseJet f L mu (k+1) y +
          ((k+1 : ℕ) : ℂ)*mu*phaseJet f L mu k y)
        (L x*phaseJet f L mu (k+2) x +
          ((k+2 : ℕ) : ℂ)*mu*phaseJet f L mu (k+1) x) x
      convert hc using 1 <;> push_cast <;> ring
  exact (hp n).1

/-- Pointwise all-order bound for the jet. The factorial absorbs
both terms of the affine logarithmic-derivative recurrence. -/
theorem jet_bound (f L : ℝ → ℂ) (mu : ℂ) (x B : ℝ)
    (hB : 0 ≤ B) (hf : ‖f x‖ ≤ 1) (hL : ‖L x‖ ≤ B)
    (hmu : ‖mu‖ ≤ B^2) (n : ℕ) :
    ‖phaseJet f L mu n x‖ ≤ (n.factorial:ℝ)*B^n := by
  have hp : ∀ k : ℕ,
      ‖phaseJet f L mu k x‖ ≤ (k.factorial:ℝ)*B^k ∧
      ‖phaseJet f L mu (k+1) x‖ ≤ ((k+1).factorial:ℝ)*B^(k+1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [phaseJet] using hf, ?_⟩
      simpa [phaseJet, norm_mul] using
        (mul_le_mul hL hf (norm_nonneg _) hB)
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change ‖L x*phaseJet f L mu (k+1) x +
        ((k+1 : ℕ) : ℂ)*mu*phaseJet f L mu k x‖ ≤
        ((k+2).factorial:ℝ)*B^(k+2)
      calc
        _ ≤ ‖L x‖*‖phaseJet f L mu (k+1) x‖ +
            ((k+1:ℕ):ℝ)*‖mu‖*‖phaseJet f L mu k x‖ := by
          simpa only [norm_mul, Complex.norm_natCast] using
            (norm_add_le (L x*phaseJet f L mu (k+1) x)
              (((k+1:ℕ):ℂ)*mu*phaseJet f L mu k x))
        _ ≤ B*(((k+1).factorial:ℝ)*B^(k+1)) +
            ((k+1:ℕ):ℝ)*B^2*((k.factorial:ℝ)*B^k) := by
          apply add_le_add
          · exact mul_le_mul hL ih.2 (norm_nonneg _) hB
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hmu (by positivity))
              ih.1 (norm_nonneg _) (by positivity)
        _ ≤ ((k+2).factorial:ℝ)*B^(k+2) := by
          have hpos : 0 ≤ ((k+1).factorial:ℝ)*B^(k+2) := by positivity
          have he : B*(((k+1).factorial:ℝ)*B^(k+1)) +
              ((k+1:ℕ):ℝ)*B^2*((k.factorial:ℝ)*B^k) =
              2*(((k+1).factorial:ℝ)*B^(k+2)) := by
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              pow_succ] <;> ring
          have hk : (2:ℝ) ≤ ((k+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ k+2 by omega)
          calc
            _ = 2*(((k+1).factorial:ℝ)*B^(k+2)) := he
            _ ≤ ((k+2:ℕ):ℝ)*(((k+1).factorial:ℝ)*B^(k+2)) :=
              mul_le_mul_of_nonneg_right hk hpos
            _ = ((k+2).factorial:ℝ)*B^(k+2) := by
              rw [Nat.factorial_succ (k+1), Nat.cast_mul]
              ring
  exact (hp n).1

/-- Specialize the recurrence to the quadratic phase used in the
chart. -/
noncomputable def quadraticJet (a b c : ℝ) : ℕ → ℝ → ℂ :=
  phaseJet (fun x => phaseMode (-1) (a*x^2+b*x+c))
    (fun x => (2*a*x+b) • phaseRate (-1)) ((2*a) • phaseRate (-1))

theorem quadratic_jet_derivative (a b c x : ℝ) (n : ℕ) :
    HasDerivAt (quadraticJet a b c n)
      (quadraticJet a b c (n+1) x) x := by
  unfold quadraticJet
  apply jet_derivative
  · simpa [mul_assoc] using quadratic_phase_derivative a b c x
  · have h := ((hasDerivAt_id x).const_mul (2*a)).add_const b
    have h' := h.smul_const (phaseRate (-1))
    simpa [id] using h'

/-- Uniform bound on each coordinate derivative of a quadratic
phase on a bounded coordinate set, with the two rate bounds exposed. -/
theorem quadratic_jet_bound (a b c x B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hL : |2*a*x+b| *‖phaseRate (-1)‖ ≤ B)
    (hmu : |2*a| *‖phaseRate (-1)‖ ≤ B^2) :
    ‖quadraticJet a b c n x‖ ≤ (n.factorial:ℝ)*B^n := by
  unfold quadraticJet
  apply jet_bound _ _ _ _ _ hB
  · rw [mode_phase, phase_norm]
  · change ‖(2*a*x+b) • phaseRate (-1)‖ ≤ B
    rw [norm_smul, Real.norm_eq_abs]
    exact hL
  · simpa [norm_smul, Real.norm_eq_abs] using hmu

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Concrete shell count and coefficient decay imply the shell mass bound. -/
theorem shell_decay (d n q : ℕ) (a : (Fin d → ℤ) → ℂ)
    (D : ℝ) (hD : 0 ≤ D)
    (hcoeff : ∀ v : PhaseShell d n, ‖a v.1‖ ≤ D/((2:ℝ)^n)^(d+q)) :
    ∑ v : PhaseShell d n, ‖a v.1‖ ≤ (5:ℝ)^d*D/((2:ℝ)^n)^q := by
  classical
  have hT : (1:ℝ) ≤ 2^n := by
    first | exact one_le_pow₀ (by norm_num) | exact one_le_pow₀ (by norm_num) _
  have hbox : (2:ℝ)*2^(n+1)+1 ≤ 5*2^n := by
    rw [pow_succ]
    linarith
  have hnat := shell_card d n
  have hc : (Fintype.card (PhaseShell d n):ℝ) ≤ ((2:ℝ)*2^(n+1)+1)^d := by
    exact_mod_cast hnat
  have hcount : (Fintype.card (PhaseShell d n):ℝ) ≤ (5:ℝ)^d*((2:ℝ)^n)^d := by
    rw [← mul_pow]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hbox _)
  apply phase_shell_decay_aux Finset.univ (fun v : PhaseShell d n => a v.1)
    D ((5:ℝ)^d) ((2:ℝ)^n) d q hD (by positivity) hT
  · simpa using hcount
  · exact fun v _ => hcoeff v

/-- Uniform reconstruction from concrete inverse-power decay, with one
power beyond the dimension already sufficient for absolute convergence. -/
theorem torus_from_pointwise_decay (d : ℕ)
    (f : C(UnitAddTorus (Fin d), ℂ)) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ n (v : PhaseShell d n),
      ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ D/((2:ℝ)^n)^(d+1)) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  apply torus_from_shells d f ((5:ℝ)^d*D) (1/2) (by positivity)
    (by norm_num) (by norm_num)
  intro n
  have hs := shell_decay d n 1 (UnitAddTorus.mFourierCoeff f) D hD (h n)
  convert hs using 1
  rw [one_div, inv_pow, pow_one]
  ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-- Identify the analytic quadratic jet with Mathlib's iterated
one-dimensional derivative. -/
theorem quadratic_iterated (a b c : ℝ) (n : ℕ) :
    iteratedDeriv n (quadraticJet a b c 0) = quadraticJet a b c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (quadratic_jet_derivative a b c x n).deriv

/-- Coordinate-wise Leibniz estimate for complex-valued cutoff/phase
products. The finite-horizon base A can depend on the Gevrey order N. This uses the real-domain,
complex-algebra iterated derivative theorem. -/
theorem phase_product_horizon (f g : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y) x‖ ≤ M*K*((k:ℝ)+1)*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ‖(k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), M*K*(2*A)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hchoose : (k.choose i:ℝ) ≤ (2:ℝ)^k := by
        exact_mod_cast Nat.choose_le_two_pow k i
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (2:ℝ)^k*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul hchoose (bf i (hik.trans hk))
            (norm_nonneg _) (by positivity)) (bg (k-i) (by omega))
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow]
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add, Nat.add_sub_of_le hik]
          calc
            _ = M*K*(2:ℝ)^k*(A^i*A^(k-i)) := by ring
            _ = _ := by rw [he]; ring
    _ = _ := by simp [Finset.sum_const]; ring

theorem quadratic_iterated_bound (a b c x B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hL : |2*a*x+b| *‖phaseRate (-1)‖ ≤ B)
    (hmu : |2*a| *‖phaseRate (-1)‖ ≤ B^2) :
    ‖iteratedDeriv n (quadraticJet a b c 0) x‖ ≤ (n.factorial:ℝ)*B^n := by
  rw [quadratic_iterated]
  exact quadratic_jet_bound a b c x B n hB hL hmu

/-- A product-measure Fourier integral with one real coordinate
and the remaining coordinates in an arbitrary measured parameter space. Integrability is required on the
product, rather than assuming Fubini. -/
theorem fubini_coefficient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (F : X → ℝ → ℂ) (w : X → ℂ) (k : ℤ)
    (hi : Integrable (fun z : X × ℝ => (F z.1 z.2 * phaseMode k z.2)*w z.1)
      (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    (∫ z : X × ℝ, (F z.1 z.2 * phaseMode k z.2)*w z.1
      ∂(μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) =
    ∫ x, phaseCoeff (F x) k * w x ∂μ := by
  rw [integral_prod _ hi]
  congr 1
  funext x
  change (∫ y in Set.Ioc (0:ℝ) 1, (F x y * phaseMode k y) * w x) = _
  rw [integral_mul_const]
  unfold phaseCoeff
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

/-- Coordinate IBP followed by integration in all remaining
parameters. -/
theorem product_fourier_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : ℕ → X → ℝ → ℂ)
    (w : X → ℂ) (k : ℤ) (m : ℕ) (M : ℝ) (hk : k ≠ 0)
    (hw : ∀ x, ‖w x‖ = 1)
    (hd : ∀ p x t, t ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (F p x) (F (p+1) x t) t)
    (hi : ∀ p x, IntervalIntegrable (F (p+1) x) volume 0 1)
    (hp : ∀ p x, F p x 1 = F p x 0)
    (hM : ∀ x t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F m x t‖ ≤ M)
    (hprod : Integrable (fun z : X × ℝ => (F 0 z.1 z.2*phaseMode k z.2)*w z.1)
      (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    ‖∫ z : X × ℝ, (F 0 z.1 z.2*phaseMode k z.2)*w z.1
      ∂(μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))‖ ≤ M/‖phaseRate k‖^m := by
  rw [fubini_coefficient μ (F 0) w k hprod]
  have h : ∀ x, ‖phaseCoeff (F 0 x) k * w x‖ ≤ M/‖phaseRate k‖^m := by
    intro x
    rw [norm_mul, hw x, mul_one]
    exact fourier_decay_sup (fun p => F p x) k m M
      (fun p t ht => hd p x t ht) (fun p => hi p x) (fun p => hp p x) hk (hM x)
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall h : ∀ᵐ x ∂μ,
      ‖phaseCoeff (F 0 x) k * w x‖ ≤ M/‖phaseRate k‖^m)
  simpa using hb

/-- Positive shells contain a coordinate at least half their lower
radius. -/
theorem large_coordinate {d n : ℕ} (v : PhaseShell d (n+1)) :
    ∃ j : Fin d, 2^n ≤ (v.1 j).natAbs := by
  classical
  by_contra! h
  have hsup : Finset.univ.sup (fun j : Fin d => (v.1 j).natAbs) ≤ 2^n-1 := by
    apply Finset.sup_le
    intro j _
    have hj := h j
    omega
  have hl := (shell_bounds v).1
  unfold phaseRadius at hl
  rw [pow_succ] at hl
  have hp : 0 < (2:ℕ)^n := by positivity
  omega

end TrilinearHilbert

namespace TrilinearHilbert

/-- Reconstruction follows from decay in every nonzero coordinate of the
torus coefficient. The largest-coordinate shell choice is now
internal. -/
theorem torus_from_coordinate_decay (d : ℕ)
    (f : C(UnitAddTorus (Fin d), ℂ)) (M0 M : ℝ)
    (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (h0 : ∀ v : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M0)
    (h : ∀ (v : Fin d → ℤ) (j : Fin d), 0 < (v j).natAbs →
      ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M/((v j).natAbs:ℝ)^(d+1)) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  let D : ℝ := M0 + M*2^(d+1)
  apply torus_from_pointwise_decay d f D (by dsimp [D]; positivity)
  intro n v
  cases n with
  | zero =>
    simp only [pow_zero, one_pow, div_one]
    apply (h0 v.1).trans
    dsimp [D]
    have hp : 0 ≤ M*2^(d+1) := by positivity
    linarith
  | succ n =>
    obtain ⟨j, hj⟩ := large_coordinate v
    have hp : 0 < (2:ℕ)^n := by positivity
    have hv : 0 < (v.1 j).natAbs := hp.trans_le hj
    have hj' : (2:ℝ)^n ≤ ((v.1 j).natAbs:ℝ) := by exact_mod_cast hj
    have hpow : ((2:ℝ)^n)^(d+1) ≤ ((v.1 j).natAbs:ℝ)^(d+1) :=
      pow_le_pow_left₀ (by positivity) hj' _
    calc
      _ ≤ M/((v.1 j).natAbs:ℝ)^(d+1) := h v.1 j hv
      _ ≤ M/((2:ℝ)^n)^(d+1) := div_le_div_of_nonneg_left hM (by positivity) hpow
      _ = (M*2^(d+1))/((2:ℝ)^(n+1))^(d+1) := by
        rw [pow_succ (2:ℝ) n, mul_pow]
        field_simp <;> ring
      _ ≤ D/((2:ℝ)^(n+1))^(d+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [D]
        linarith

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-! Haar coefficients, coordinate Fubini and reconstruction. -/

/-- The normalized Haar measure on the unit circle is the standard volume. -/
theorem circle_haar_volume : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

instance torus_volume_probability {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
  have h : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  exact inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : d => (volume : Measure UnitAddCircle)))

/-- Mathlib defines `mFourierCoeff` with the normalized Haar measure on the circle; it is the
same measure as the standard volume on `UnitAddCircle`. -/
theorem torus_coeff_volume {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ) (v : d → ℤ) :
    UnitAddTorus.mFourierCoeff f v =
      ∫ x : UnitAddTorus d, UnitAddTorus.mFourier (-v) x • f x := by
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x, UnitAddTorus.mFourier (-v) x • f x
    ∂(Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
  rw [circle_haar_volume]
  rfl

/-- The coordinate integration interval is the unit-period Haar
fundamental cube; no equality of Fourier coefficients is assumed. -/
theorem cube_coeff (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (v : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f v =
      ∫ x : Fin d → ℝ in {x | ∀ j, x j ∈ Set.Ioc (0:ℝ) 1},
        f (fun j => (x j : UnitAddCircle)) * ∏ j, phaseMode (v j) (x j) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral f v (fun _ => 0)]
  simp only [zero_add]
  apply integral_congr_ae
  filter_upwards with x
  rw [torus_real_lift (-v) x, smul_eq_mul, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mode_phase]
  simp

theorem circle_mode (k : ℤ) (x : ℝ) :
    fourier (-k) (x : UnitAddCircle) = phaseMode k x := by
  rw [fourier_coe_apply]
  unfold phaseMode phaseRate
  congr 1
  push_cast
  ring

theorem character_split (d : ℕ) (j : Fin (d+1))
    (v : Fin (d+1) → ℤ) (a : UnitAddCircle) (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-v) (j.insertNth a z) =
      fourier (-(v j)) a *
        UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z := by
  change (∏ i, (fourier ((-v) i) : C(UnitAddCircle, ℂ))
    (Fin.insertNth (α := fun _ => UnitAddCircle) j a z i)) = _
  rw [Fin.prod_univ_succAbove _ j]
  simp [UnitAddTorus.mFourier]

/-- Disintegrate a torus coefficient into Haar integrals on the
remaining coordinates and the selected unit interval. Fubini is invoked
on a compact torus; the integrability premise is stated explicitly. -/
theorem torus_slice (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ)
    (hi : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2))) :
    UnitAddTorus.mFourierCoeff f v =
      ∫ z : UnitAddTorus (Fin d),
        phaseCoeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j) *
          UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) j
  let g : UnitAddTorus (Fin (d+1)) → ℂ := fun x => UnitAddTorus.mFourier (-v) x * f x
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove _ j
  have hcomp := (MeasurePreserving.symm e hm).integral_comp e.symm.measurableEmbedding g
  have he : ∀ p : UnitAddCircle × UnitAddTorus (Fin d), e.symm p = j.insertNth p.1 p.2 := by
    intro p
    rfl
  have hchange : UnitAddTorus.mFourierCoeff f v =
      ∫ p : UnitAddCircle × UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2) := by
    rw [torus_coeff_volume]
    simp only [smul_eq_mul]
    simpa only [g, Function.comp_def, he] using hcomp.symm
  rw [hchange, Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hi)]
  apply integral_congr_ae
  filter_upwards with z
  let w := UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z
  have hfun : (fun a : UnitAddCircle => UnitAddTorus.mFourier (-v) (j.insertNth a z) *
      f (j.insertNth a z)) =
      (fun a : UnitAddCircle => (fourier (-(v j)) a * f (j.insertNth a z))*w) := by
    funext a
    rw [character_split]
    dsimp [w]
    ring
  rw [hfun, integral_mul_const]
  congr 1
  unfold phaseCoeff
  have hc := fourierCoeff_eq_intervalIntegral
    (fun a : UnitAddCircle => f (j.insertNth a z)) (v j) 0
  unfold fourierCoeff at hc
  change (∫ a : UnitAddCircle, fourier (-(v j)) a • f (j.insertNth a z)
    ∂AddCircle.haarAddCircle) = _ at hc
  rw [circle_haar_volume] at hc
  simp only [smul_eq_mul, circle_mode, one_div, inv_one, one_smul, zero_add] at hc
  refine hc.trans (intervalIntegral.integral_congr fun x _ => ?_)
  exact mul_comm _ _

/-- Compute the Fourier rate exactly and remove the frequency-denominator
comparison from the reconstruction interface. -/
theorem rate_norm (k : ℤ) :
    ‖phaseRate k‖ = 2 * Real.pi * (k.natAbs : ℝ) := by
  rw [phaseRate, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg Real.pi_pos.le]
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- Uniform coefficient bound on the probability torus. -/
theorem coeff_sup (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (v : Fin d → ℤ) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) :
    ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M := by
  rw [torus_coeff_volume]
  refine (MeasureTheory.norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
  filter_upwards with x
  rw [norm_smul]
  have hnorm : ‖UnitAddTorus.mFourier (-v) x‖ ≤ 1 := by
    simpa only [UnitAddTorus.mFourier_norm] using
      ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-v)) x
  calc
    _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ M := by simpa using hf x

/-- Coordinate Fourier decay: no assumed coefficient-decay or
assumed equality of the torus and slice integrals. -/
theorem torus_coordinate_decay (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ)
    (F : ℕ → UnitAddTorus (Fin d) → ℝ → ℂ) (m : ℕ) (M : ℝ)
    (hk : v j ≠ 0) (hM0 : 0 ≤ M)
    (hbase : ∀ z x, F 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F p z) (F (p+1) z t) t)
    (hi : ∀ p z, IntervalIntegrable (F (p+1) z) volume 0 1)
    (hp : ∀ p z, F p z 1 = F p z 0)
    (hM : ∀ z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F m z t‖ ≤ M)
    (hprod : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2))) :
    ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M / ((v j).natAbs:ℝ)^m := by
  rw [torus_slice d j f v hprod]
  have hbound : ∀ z : UnitAddTorus (Fin d),
      ‖phaseCoeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j) *
        UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z‖ ≤ M/‖phaseRate (v j)‖^m := by
    intro z
    rw [norm_mul]
    have hw : ‖UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z‖ ≤ 1 := by
      simpa only [UnitAddTorus.mFourier_norm] using ContinuousMap.norm_coe_le_norm
        (UnitAddTorus.mFourier (fun i => -(v (j.succAbove i)))) z
    have hb := fourier_decay_sup (fun p => F p z) (v j) m M
      (fun p t ht => hd p z t ht) (fun p => hi p z) (fun p => hp p z) hk (hM z)
    have hF0 : F 0 z = fun x : ℝ => f (j.insertNth (x : UnitAddCircle) z) := funext (hbase z)
    beta_reduce at hb
    rw [hF0] at hb
    calc
      _ ≤ ‖phaseCoeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j)‖ * 1 :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ ≤ _ := by simpa using hb
  have hh := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (Filter.Eventually.of_forall hbound)
  apply hh.trans
  rw [rate_norm, MeasureTheory.probReal_univ, mul_one]
  have hpos : (0:ℝ) < (v j).natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr hk)
  have hrate : (↑(v j).natAbs : ℝ) ≤ 2 * Real.pi * (v j).natAbs := by
    have hpi : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hpos.le
  exact div_le_div_of_nonneg_left hM0 (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hrate _)

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

theorem product_horizon (f g : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y) x‖ ≤ M*K*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ‖(k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(M*K*A^k) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (k.choose i:ℝ)*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i (hik.trans hk)) (by positivity))
            (bg (k-i) (by omega)) (norm_nonneg _) (by positivity)
        _ = _ := by
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add, Nat.add_sub_of_le hik]
          calc
            _ = (k.choose i:ℝ)*(M*K*(A^i*A^(k-i))) := by ring
            _ = _ := by rw [he]
    _ = _ := by
      rw [← Finset.sum_mul, mul_pow]
      have hc : (∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)) = (2:ℝ)^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hc]
      ring

theorem slice_integrable (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ) :
    Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) j
  let g : UnitAddTorus (Fin (d+1)) → ℂ := fun x => UnitAddTorus.mFourier (-v) x * f x
  have hg : Continuous g := (UnitAddTorus.mFourier (-v)).continuous.mul f.continuous
  have hi : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ j
  have ht := ((MeasurePreserving.symm e hm).integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  change Integrable (g ∘ e.symm) at ht
  exact ht

/-- Quantitative reconstruction of a continuous torus amplitude from
coordinate derivative chains. No coefficient bound, Fubini
identity or product-integrability premise is required. -/
theorem reconstruction_from_chains (d : ℕ)
    (f : C(UnitAddTorus (Fin (d+1)), ℂ))
    (F : Fin (d+1) → ℕ → UnitAddTorus (Fin d) → ℝ → ℂ)
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M0)
    (hbase : ∀ j z x, F j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F j p z) (F j (p+1) z t) t)
    (hi : ∀ j p z, IntervalIntegrable (F j (p+1) z) volume 0 1)
    (hp : ∀ j p z, F j p z 1 = F j p z 0)
    (hb : ∀ j z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F j (d+2) z t‖ ≤ M) :
    HasSum (fun v : Fin (d+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f := by
  apply torus_from_coordinate_decay (d+1) f M0 M hM0 hM
  · intro v
    exact coeff_sup (d+1) f v M0 hf
  · intro v j hv
    have hk : v j ≠ 0 := by
      intro h
      simp [h] at hv
    exact torus_coordinate_decay d j f v (F j) (d+2) M hk hM
      (hbase j) (hd j) (hi j) (hp j) (hb j) (slice_integrable d j f v)

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-- All derivatives of a differentiable periodic chain are periodic. This discharges endpoint matching in
integration by parts from a single
period identity, whenever the global derivative chain exists. -/
theorem periodic_chain (F : ℕ → ℝ → ℂ)
    (h0 : Function.Periodic (F 0) 1)
    (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x) :
    ∀ n, Function.Periodic (F n) 1 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro x
    have hshift := HasDerivAt.comp_add_const x 1 (hd n (x+1))
    have he : (fun t : ℝ => F n (t+1)) = F n := funext ih
    have hs : HasDerivAt (F n) (F (n+1) (x+1)) x := by
      rw [he] at hshift
      exact hshift
    exact hs.unique (hd n x)

/-- A general decay exponent, rather than only dimension plus one. The upper shell bound is uniform in every
coefficient satisfying
the derived coordinate estimate. This is the shell mechanism on p.20. -/
theorem phase_shell_decay (d q n : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (h0 : ∀ v : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M0)
    (h : ∀ (v : Fin d → ℤ) (j : Fin d), 0 < (v j).natAbs →
      ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M/((v j).natAbs:ℝ)^(d+q)) :
    ∑ v : PhaseShell d n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤
      (5:ℝ)^d*(M0+M*2^(d+q))/((2:ℝ)^n)^q := by
  let D : ℝ := M0+M*2^(d+q)
  apply shell_decay d n q (UnitAddTorus.mFourierCoeff f) D (by dsimp [D]; positivity)
  intro v
  cases n with
  | zero =>
    simp only [pow_zero, one_pow, div_one]
    apply (h0 v.1).trans
    dsimp [D]
    have hp : 0 ≤ M*2^(d+q) := by positivity
    linarith
  | succ n =>
    obtain ⟨j, hj⟩ := large_coordinate v
    have hv : 0 < (v.1 j).natAbs := (by positivity : 0 < (2:ℕ)^n).trans_le hj
    have hj' : (2:ℝ)^n ≤ ((v.1 j).natAbs:ℝ) := by exact_mod_cast hj
    have hpow : ((2:ℝ)^n)^(d+q) ≤ ((v.1 j).natAbs:ℝ)^(d+q) :=
      pow_le_pow_left₀ (by positivity) hj' _
    calc
      _ ≤ M/((v.1 j).natAbs:ℝ)^(d+q) := h v.1 j hv
      _ ≤ M/((2:ℝ)^n)^(d+q) := div_le_div_of_nonneg_left hM (by positivity) hpow
      _ = (M*2^(d+q))/((2:ℝ)^(n+1))^(d+q) := by
        rw [pow_succ (2:ℝ) n, mul_pow]
        field_simp <;> ring
      _ ≤ D/((2:ℝ)^(n+1))^(d+q) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [D]
        linarith

/-- Torus shell masses with an arbitrary prescribed inverse-power
saving. The order of the coordinate derivative is dimension + q, so
choosing q=J(d_paper+1)^2 produces the needed positive tail exponent
once the chart-specific Gevrey envelope is established. -/
theorem shells_from_chains (d q n : ℕ)
    (f : C(UnitAddTorus (Fin (d+1)), ℂ))
    (F : Fin (d+1) → ℕ → UnitAddTorus (Fin d) → ℝ → ℂ)
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M0)
    (hbase : ∀ j z x, F j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F j p z) (F j (p+1) z t) t)
    (hi : ∀ j p z, IntervalIntegrable (F j (p+1) z) volume 0 1)
    (hp : ∀ j p z, F j p z 1 = F j p z 0)
    (hb : ∀ j z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F j (d+1+q) z t‖ ≤ M) :
    ∑ v : PhaseShell (d+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤
      (5:ℝ)^(d+1)*(M0+M*2^(d+1+q))/((2:ℝ)^n)^q := by
  apply phase_shell_decay (d+1) q n f M0 M hM0 hM
  · intro v
    exact coeff_sup (d+1) f v M0 hf
  · intro v j hv
    have hk : v j ≠ 0 := by
      intro h
      simp [h] at hv
    exact torus_coordinate_decay d j f v (F j) (d+1+q) M hk hM
      (hbase j) (hd j) (hi j) (hp j) (hb j) (slice_integrable d j f v)

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory Filter Topology

/-!
Differentiate the residue periodization along real
coordinate paths. A single finite box works in a whole neighborhood. No global termwise differentiation of an
uncontrolled infinite series
is used.
-/

/-- Derivatives of a smooth chain vanish wherever the original function
vanishes on an open set. This includes derivatives at all orders. -/
theorem chain_zero_open (G : ℕ → ℝ → ℂ) (O : Set ℝ)
    (hO : IsOpen O) (hz : ∀ x ∈ O, G 0 x = 0)
    (hd : ∀ p x, HasDerivAt (G p) (G (p+1) x) x) :
    ∀ p x, x ∈ O → G p x = 0 := by
  intro p
  induction p with
  | zero => exact hz
  | succ p ih =>
    intro x hx
    have he : G p =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih y hy
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 x := by
      simpa using (hasDerivAt_const x (0 : ℂ))
    exact (hd p x).unique (hconst.congr_of_eventuallyEq he)

/-- Coordinate support is inherited by every term derivative along a
continuous path, without assuming that support separately at each order. -/
theorem chain_support {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (u : ℝ → Fin d → ℝ) (R : ℝ) (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (h0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) :
    ∀ p n x, G p n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
  intro p n x hn i
  by_contra h
  let O : Set ℝ := {y | R < |u y i-((a i+P*n i:ℤ):ℝ)|}
  have hO : IsOpen O := isOpen_lt continuous_const ((hu i).sub continuous_const).abs
  have hx : x ∈ O := lt_of_not_ge h
  have hz : ∀ y ∈ O, G 0 n y = 0 := by
    intro y hy
    by_contra hy0
    exact (not_lt_of_ge (h0 n y hy0 i)) hy
  exact hn (chain_zero_open (fun k => G k n) O hO hz (fun k y => hd k n y) p x hx)

/-- Index-space box for the residue class a+P Z^d. The radius decreases
by P, rather than growing with the size of the horizontal frequency. -/
noncomputable def residueBox {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (u : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℤ) :=
  latticeBox (fun i => (u i-(a i:ℝ))/(P:ℝ)) (R/(P:ℝ))

theorem mem_residue_box {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R : ℝ) (n : Fin d → ℤ) :
    n ∈ residueBox P a u R ↔ ∀ i, |u i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast hP
  unfold residueBox
  rw [mem_lattice_box]
  constructor <;> intro h i
  · have hi := h i
    have he : (u i-(a i:ℝ))/(P:ℝ)-(n i:ℝ) =
        (u i-((a i+P*n i:ℤ):ℝ))/(P:ℝ) := by
      push_cast
      field_simp [hp.ne'] <;> ring
    rw [he, abs_div, abs_of_pos hp] at hi
    exact (div_le_div_iff_of_pos_right hp).mp hi
  · have he : (u i-(a i:ℝ))/(P:ℝ)-(n i:ℝ) =
        (u i-((a i+P*n i:ℤ):ℝ))/(P:ℝ) := by
      push_cast
      field_simp [hp.ne'] <;> ring
    rw [he, abs_div, abs_of_pos hp]
    exact (div_le_div_iff_of_pos_right hp).mpr (h i)

theorem residue_card {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ((residueBox P a u R).card:ℝ) ≤ (2*(R/(P:ℝ))+1)^d := by
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast hP
  exact lattice_box_card _ _ (div_nonneg hR hp.le)

/-- A fixed finite sum represents a chain at all nearby points. -/
theorem local_residue_sum {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (p : ℕ) (x y : ℝ)
    (hs : ∀ n t, G p n t ≠ 0 → ∀ i, |u t i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hxy : |y-x| ≤ 1) :
    (∑' n, G p n y) = ∑ n ∈ residueBox P a (u x) (R+L), G p n y := by
  classical
  apply tsum_eq_sum
  intro n hn
  by_contra hz
  apply hn
  apply (mem_residue_box P hP a (u x) (R+L) n).mpr
  intro i
  have hstep : |u x i-u y i| ≤ L := by
    calc
      _ = |u y i-u x i| := abs_sub_comm _ _
      _ ≤ L*|y-x| := hLip y x i
      _ ≤ L*1 := mul_le_mul_of_nonneg_left hxy hL
      _ = L := mul_one _
  have ht := abs_add_le (u x i-u y i) (u y i-((a i+P*n i:ℤ):ℝ))
  rw [show u x i-u y i+(u y i-((a i+P*n i:ℤ):ℝ)) =
    u x i-((a i+P*n i:ℤ):ℝ) by ring] at ht
  linarith [hs n y hz i]

/-- Termwise differentiation of the infinite residue series by
local finite agreement and Mathlib's finite-sum derivative theorem. -/
theorem residue_derivative {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hs : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) (p : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, G p n y) (∑' n, G (p+1) n x) x := by
  classical
  let S := residueBox P a (u x) (R+L)
  have hall := chain_support P a u R G hu hs hd
  have he : (fun y => ∑' n, G p n y) =ᶠ[𝓝 x] (fun y => ∑ n ∈ S, G p n y) := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    have hy' : |y-x| ≤ 1 := by
      rw [Real.dist_eq] at hy
      exact hy.le
    exact local_residue_sum P hP a u R L hL G p x y (hall p) hLip hy'
  have hsum : HasDerivAt (fun y => ∑ n ∈ S, G p n y) (∑ n ∈ S, G (p+1) n x) x :=
    HasDerivAt.fun_sum (fun n _ => hd p n x)
  have hvalue : (∑' n, G (p+1) n x) = ∑ n ∈ S, G (p+1) n x :=
    local_residue_sum P hP a u R L hL G (p+1) x x (hall (p+1)) hLip (by simp)
  rw [hvalue]
  exact hsum.congr_of_eventuallyEq he

/-- Connect the periodized amplitude at order zero to its entire
coordinate derivative chain. -/
theorem periodized_chain {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) :
    let A : ℕ → ℝ → ℂ := fun p x => ∑' n, G p n x
    (∀ x, A 0 x = phasePeriodization P a F (s x) (u x)) ∧
    (∀ p x, HasDerivAt (A p) (A (p+1) x) x) ∧
    (∀ p, Continuous (A p)) ∧
    (∀ p, IntervalIntegrable (A p) volume 0 1) := by
  dsimp only
  have hs0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
    intro n x hn
    rw [hbase] at hn
    exact hs _ _ hn
  have hder := residue_derivative P hP a u R L hL G hu hs0 hLip hd
  have hc : ∀ p, Continuous (fun x => ∑' n, G p n x) :=
    fun p => continuous_iff_continuousAt.mpr (fun x => (hder p x).continuousAt)
  refine ⟨?_, hder, hc, ?_⟩
  · intro x
    unfold phasePeriodization
    exact tsum_congr (fun n => hbase n x)
  · intro p
    exact (hc p).intervalIntegrable 0 1

/-! Quantitative summand-to-periodization and pooling budgets. -/

/-- Uniform derivative budget of a residue periodization. -/
theorem residue_bound {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (g : (Fin d → ℤ) → ℂ)
    (hs : ∀ n, g n ≠ 0 → ∀ i, |u i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hb : ∀ n, ‖g n‖ ≤ M) :
    ‖∑' n, g n‖ ≤ (2*(R/(P:ℝ))+1)^d*M := by
  classical
  have he : (∑' n, g n) = ∑ n ∈ residueBox P a u R, g n := by
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    exact hn ((mem_residue_box P hP a u R n).mpr (hs n hz))
  rw [he]
  calc
    _ ≤ ∑ n ∈ residueBox P a u R, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ residueBox P a u R, M := Finset.sum_le_sum (fun n _ => hb n)
    _ = ((residueBox P a u R).card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (residue_card P hP a u R hR) hM

/-- Transfer termwise derivative bounds to the periodized chain,
including the zero-dimensional case. -/
theorem phase_chain_bound {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hs : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p n x, ‖G p n x‖ ≤ B p) :
    ∀ p x, ‖∑' n, G p n x‖ ≤ (2*(R/(P:ℝ))+1)^d*B p := by
  intro p x
  exact residue_bound P hP a (u x) R (B p) hR (hB p) (fun n => G p n x)
    (fun n hn => chain_support P a u R G hu hs hd p n x hn) (fun n => hb p n x)

/-- Pool nonnegative coefficient envelopes across frequency collisions. Unlike a bound on the norm of a pooled
complex coefficient, this bounds
its sum of absolute envelopes, as required by Lemma 4.4. -/
theorem pool_collisions {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (key : I → J) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ j : J, ∑ i : I, (if key i = j then b i else 0) = ∑ i : I, b i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

/-- A pooled shell envelope can pay for any finite number of projection,
residue and slow-lattice choices. No cancellation is used. -/
theorem pool_shells {I J : Type*} [Fintype I] [Fintype J]
    (b : I → J → ℝ) (D T : ℝ) (q : ℕ)
    (h : ∀ i, ∑ j, b i j ≤ D/T^q) :
    ∑ j, ∑ i, b i j ≤ (Fintype.card I:ℝ)*D/T^q := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : I, D/T^q := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul] <;> ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory

/-- The exact bounded amplitude inside the residue periodization on
p.19: the original cutoff, slow-coordinate cutoff, equality selector,
symmetric quadratic term and slow-skew phase. -/
noncomputable def chartAmplitude {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w : Fin d → ℝ) : ℂ :=
  η s * χ w * E (fun i => s i - (∑ j, Ps i j*w j) - N i) *
    quadraticChartPhase ((∑ i, ∑ j, w i*Cs i j*w j)/2 + ∑ i, ∑ j, s i*Ca i j*w j)

theorem chart_support {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (R : ℝ)
    (hs : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R) :
    ∀ s w, chartAmplitude Cs Ca Ps N χ η E s w ≠ 0 → ∀ i, |w i| ≤ R := by
  intro s w h
  apply hs w
  intro hz
  exact h (by simp [chartAmplitude, hz])

/-- Construct the summand chain from ordinary smoothness, rather
than requiring the existence of an arbitrary derivative chain. -/
theorem smooth_chain {I : Type*} (g : I → ℝ → ℂ)
    (hg : ∀ i (n : ℕ), ContDiff ℝ n (g i)) :
    ∀ p i x, HasDerivAt (iteratedDeriv p (g i)) (iteratedDeriv (p+1) (g i) x) x := by
  intro p i x
  have hh := (contDiff_nat_iff_iteratedDeriv.mp (hg i (p+1))).2 p (by omega)
  rw [iteratedDeriv_succ]
  exact (hh x).hasDerivAt

/-- All iterated coordinate derivatives of the residue sum are
sums of the true iterated derivatives of its individual smooth terms. -/
theorem iterated_periodization {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hg : ∀ (n : Fin d → ℤ) (k : ℕ), ContDiff ℝ k
      (fun x => F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))) :
    ∀ p, iteratedDeriv p (fun x => phasePeriodization P a F (s x) (u x)) =
      fun x => ∑' n : Fin d → ℤ, iteratedDeriv p
        (fun y => F (s y) (fun i => u y i-((a i+P*n i:ℤ):ℝ))) x := by
  let g := fun (n : Fin d → ℤ) (x : ℝ) => F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ))
  let G := fun (p : ℕ) (n : Fin d → ℤ) => iteratedDeriv p (g n)
  have hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x := smooth_chain g hg
  have hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)) := by
    intro n x
    simp [G,g]
  have hchain := periodized_chain P hP a s u R L hL F G hbase hs hu hLip hd
  intro p
  induction p with
  | zero =>
    simp only [iteratedDeriv_zero]
    funext x
    exact (hchain.1 x).symm
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hchain.2.1 p x).deriv

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory

/-- Integrated coordinate Fourier bound on the residue-periodized
amplitude. Periodicity of the order-zero path suffices; all derivative
endpoint identities and interval integrability follow from the chain. -/
theorem periodized_fourier_decay {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ) (k : ℤ) (m : ℕ)
    (hk : k ≠ 0)
    (hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x)
    (hperiod : Function.Periodic (fun x => phasePeriodization P a F (s x) (u x)) 1)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p n x, ‖G p n x‖ ≤ B p) :
    ‖phaseCoeff (fun x => phasePeriodization P a F (s x) (u x)) k‖ ≤
      ((2*(R/(P:ℝ))+1)^d*B m)/‖phaseRate k‖^m := by
  let A := fun (p : ℕ) (x : ℝ) => ∑' n, G p n x
  have hc := periodized_chain P hP a s u R L hL F G hbase hs hu hLip hd
  have hzero : A 0 = fun x => phasePeriodization P a F (s x) (u x) := funext hc.1
  have hp0 : Function.Periodic (A 0) 1 := by rw [hzero]; exact hperiod
  have hp := periodic_chain A hp0 hc.2.1
  have hs0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
    intro n x hn
    rw [hbase] at hn
    exact hs _ _ hn
  have hbound := phase_chain_bound P hP a u R hR G B hu hs0 hd hB hb
  have h := fourier_decay_sup A k m ((2*(R/(P:ℝ))+1)^d*B m)
    (fun p x _ => hc.2.1 p x) (fun p => hc.2.2.2 (p+1))
    (fun p => by simpa using hp p 0) hk (fun x _ => hbound m x)
  rw [hzero] at h
  exact h

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open Filter Topology MeasureTheory

/-!
Slow extension and concrete four-factor chart estimates. The derivative estimates are finite-horizon and keep
the individual
pulled-back cutoff bounds explicit.
-/

/-- Four factors, with the same finite-horizon derivative rate. The
balanced product avoids a superfluous polynomial loss in derivative order. -/
theorem four_product (f g h l : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (hh : ∀ n : ℕ, ContDiff ℝ n h) (hl : ∀ n : ℕ, ContDiff ℝ n l)
    (A M K U W : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i)
    (bh : ∀ i ≤ N, ‖iteratedDeriv i h x‖ ≤ U*A^i)
    (bl : ∀ i ≤ N, ‖iteratedDeriv i l x‖ ≤ W*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y*h y*l y) x‖ ≤ M*K*U*W*(4*A)^k := by
  have bfg : ∀ i ≤ N, ‖iteratedDeriv i (fun y => f y*g y) x‖ ≤ (M*K)*(2*A)^i :=
    fun i hi => product_horizon f g N i hi hf hg A M K hA hM hK x bf bg
  have bhl : ∀ i ≤ N, ‖iteratedDeriv i (fun y => h y*l y) x‖ ≤ (U*W)*(2*A)^i :=
    fun i hi => product_horizon h l N i hi hh hl A U W hA hU hW x bh bl
  have H := product_horizon (fun y => f y*g y) (fun y => h y*l y) N k hk
    (fun n => (hf n).mul (hg n)) (fun n => (hh n).mul (hl n))
    (2*A) (M*K) (U*W) (by positivity) (mul_nonneg hM hK) (mul_nonneg hU hW) x bfg bhl
  simpa only [mul_assoc, show (2:ℝ)*(2*A)=4*A by ring] using H

/-- A finite derivative horizon absorbs the quadratic factorial in the
rate, with no dependence on the constant phase coefficient. -/
theorem quadratic_horizon (a b c x B : ℝ) (N k : ℕ) (hk : k ≤ N)
    (hB : 0 ≤ B) (hL : |2*a*x+b| *‖phaseRate (-1)‖ ≤ B)
    (hmu : |2*a| *‖phaseRate (-1)‖ ≤ B^2) :
    ‖iteratedDeriv k (quadraticJet a b c 0) x‖ ≤ (((N+1:ℕ):ℝ)*B)^k := by
  have hfac : ∀ i ≤ N, i.factorial ≤ (N+1)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.factorial_succ, pow_succ]
      calc
        (i+1)*i.factorial ≤ (N+1)*(N+1)^i := Nat.mul_le_mul (by omega) (ih (by omega))
        _ = _ := Nat.mul_comm _ _
  have hfac' : (k.factorial:ℝ) ≤ ((N+1:ℕ):ℝ)^k := by exact_mod_cast hfac k hk
  calc
    _ ≤ (k.factorial:ℝ)*B^k := quadratic_iterated_bound a b c x B k hB hL hmu
    _ ≤ ((N+1:ℕ):ℝ)^k*B^k := mul_le_mul_of_nonneg_right hfac' (pow_nonneg hB k)
    _ = _ := by rw [mul_pow]

/-- Apply the four-factor estimate to the chart expression. -/
theorem chart_horizon {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w : ℝ → Fin d → ℝ)
    (N k : ℕ) (hk : k ≤ N) (A M K U W x : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    let f := fun y => η (s y)
    let g := fun y => χ (w y)
    let h := fun y => E (fun i => s y i - (∑ j, Ps i j*w y j) - N0 i)
    let l := fun y => quadraticChartPhase ((∑ i, ∑ j, w y i*Cs i j*w y j)/2 + ∑ i, ∑ j, s y i*Ca i j*w y j)
    (∀ n : ℕ, ContDiff ℝ n f) → (∀ n : ℕ, ContDiff ℝ n g) →
    (∀ n : ℕ, ContDiff ℝ n h) → (∀ n : ℕ, ContDiff ℝ n l) →
    (∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i h x‖ ≤ U*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i l x‖ ≤ W*A^i) →
    ‖iteratedDeriv k (fun y => chartAmplitude Cs Ca Ps N0 χ η E (s y) (w y)) x‖ ≤ M*K*U*W*(4*A)^k := by
  dsimp only
  intro hf hg hh hl bf bg bh bl
  unfold chartAmplitude
  exact four_product _ _ _ _ N k hk hf hg hh hl A M K U W hA hM hK hU hW x bf bg bh bl

/-- Slow periodization by a second residue sum. The inner horizontal
period remains P0, and the outer slow period is P1. -/
noncomputable def doublePeriodization {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) : ℂ :=
  phasePeriodization P1 0 (fun u' s' => phasePeriodization P0 a F s' u') u s

theorem slow_period {d : ℕ} (P0 P1 : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    doublePeriodization P0 P1 a F (fun i => s i+(P1:ℝ)*(m i:ℝ)) u =
      doublePeriodization P0 P1 a F s u := by
  unfold doublePeriodization
  exact periodic_shift P1 0 m (fun u' s' => phasePeriodization P0 a F s' u') u s

theorem horizontal_period {d : ℕ} (P0 P1 : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    doublePeriodization P0 P1 a F s (fun i => u i+(P0:ℝ)*(m i:ℝ)) =
      doublePeriodization P0 P1 a F s u := by
  unfold doublePeriodization
  change (∑' n : Fin d → ℤ, phasePeriodization P0 a F
      (fun i => s i-((0+P1*n i:ℤ):ℝ)) (fun i => u i+(P0:ℝ)*(m i:ℝ))) =
    ∑' n : Fin d → ℤ, phasePeriodization P0 a F (fun i => s i-((0+P1*n i:ℤ):ℝ)) u
  apply tsum_congr
  intro n
  exact periodic_shift P0 a m F _ u

/-- The strict width assumption prevents aliasing. -/
theorem slow_agreement {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) (R : ℝ)
    (hP : 2*R < (P1:ℝ)) (hR : 0 ≤ R)
    (hs : ∀ i, |s i| ≤ R)
    (hF : ∀ s' w, F s' w ≠ 0 → ∀ i, |s' i| ≤ R) :
    doublePeriodization P0 P1 a F s u = phasePeriodization P0 a F s u := by
  classical
  let G := fun (m : Fin d → ℤ) => phasePeriodization P0 a F
    (fun i => s i-((0+P1*m i:ℤ):ℝ)) u
  change (∑' m, G m) = _
  have hG : ∀ m : Fin d → ℤ, m ≠ 0 → G m = 0 := by
    intro m hm
    have he : ∃ i, m i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hm (funext h)
    obtain ⟨i, hi⟩ := he
    have hp : 0 < (P1:ℝ) := by linarith
    have ha := nonzero_integer_abs_cast (m i) hi
    have hl : (P1:ℝ) ≤ |(P1:ℝ)*(m i:ℝ)| := by
      rw [abs_mul, abs_of_pos hp]
      simpa using mul_le_mul_of_nonneg_left ha hp.le
    unfold G phasePeriodization
    have hz : ∀ n : Fin d → ℤ, F (fun j => s j-((0+P1*m j:ℤ):ℝ))
        (fun j => u j-((a j+P0*n j:ℤ):ℝ)) = 0 := by
      intro n
      by_contra hn
      have hb := hF _ _ hn i
      push_cast at hb
      have ht := compat_abs_sub_le (s i) (s i-(P1:ℝ)*(m i:ℝ))
      rw [show s i-(s i-(P1:ℝ)*(m i:ℝ)) = (P1:ℝ)*(m i:ℝ) by ring] at ht
      have hb' : |s i-(P1:ℝ)*(m i:ℝ)| ≤ R := by simpa using hb
      linarith [hs i]
    simp only [hz, tsum_zero]
  rw [tsum_eq_single 0 hG]
  simp [G]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open Filter Topology MeasureTheory

/-- Joint continuity of the residue sum. -/
theorem continuous_periodization {d : ℕ} {X : Type*} [TopologicalSpace X]
    (P : ℤ) (hP : 0 < P) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (s u : X → Fin d → ℝ) (hs : Continuous s) (hu : Continuous u)
    (R : ℝ) (hR : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R) :
    Continuous (fun x => phasePeriodization P a F (s x) (u x)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  let S := residueBox P a (u x) (R+1)
  let g := fun (n : Fin d → ℤ) (y : X) => F (s y) (fun i => u y i-((a i+P*n i:ℤ):ℝ))
  have hc : ∀ n, Continuous (g n) := by
    intro n
    exact hF.comp (hs.prodMk (continuous_pi (fun i => ((continuous_apply i).comp hu).sub continuous_const)))
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ i, |u y i-u x i| < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have h : ContinuousAt (fun y : X => |u y i-u x i|) x :=
      (((continuous_apply i).comp hu).sub continuous_const).abs.continuousAt
    exact h.eventually_lt (show ContinuousAt (fun _ : X => (1:ℝ)) x from continuousAt_const) (by simp)
  have he : (fun y => phasePeriodization P a F (s y) (u y)) =ᶠ[𝓝 x]
      (fun y => ∑ n ∈ S, g n y) := by
    filter_upwards [hsmall] with y hy
    unfold phasePeriodization
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    apply hn
    apply (mem_residue_box P hP a (u x) (R+1) n).mpr
    intro i
    have hb := hR _ _ hz i
    have ht := abs_add_le (u x i-u y i) (u y i-((a i+P*n i:ℤ):ℝ))
    rw [show u x i-u y i+(u y i-((a i+P*n i:ℤ):ℝ)) =
      u x i-((a i+P*n i:ℤ):ℝ) by ring, abs_sub_comm (u x i) (u y i)] at ht
    linarith [hy i]
  exact (continuousAt_congr he).mpr (continuous_finsetSum S (fun n _ => hc n)).continuousAt

/-- Joint continuity of the two-period extension from compact coordinate
support of the original amplitude. -/
theorem double_continuous {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => doublePeriodization P0 P1 a F p.1 p.2) := by
  have hc := continuous_periodization P0 hP0 a F hF
    (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) (fun p => p.1) continuous_snd continuous_fst R0 hw
  have hsup : ∀ u s, phasePeriodization P0 a F s u ≠ 0 → ∀ i, |s i| ≤ R1 := by
    intro u s h i
    by_contra hi
    apply h
    unfold phasePeriodization
    have hz : ∀ n : Fin d → ℤ, F s (fun j => u j-((a j+P0*n j:ℤ):ℝ)) = 0 := by
      intro n
      by_contra hn
      exact hi (hs _ _ hn i)
    simp only [hz, tsum_zero]
  unfold doublePeriodization
  exact continuous_periodization P1 hP1 0 (fun u s => phasePeriodization P0 a F s u)
    hc (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) (fun p => p.1)
    continuous_snd continuous_fst R1 hsup

/-- Descent of a continuous lattice-periodic function to the actual
Mathlib unit torus, using the product open quotient map. No assumed
continuous lift is needed. -/
theorem torus_descent {ι : Type*} [Fintype ι] (G : (ι → ℝ) → ℂ)
    (hG : Continuous G)
    (hp : ∀ x (m : ι → ℤ), G (fun i => x i+(m i:ℝ)) = G x) :
    ∃ f : C(UnitAddTorus ι, ℂ), ∀ x : ι → ℝ, f (fun i => (x i : UnitAddCircle)) = G x := by
  classical
  let q : (ι → ℝ) → UnitAddTorus ι := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := by
    exact IsOpenQuotientMap.piMap (fun _ : ι =>
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1:ℝ))))
  have hfiber : ∀ x y, q x = q y → G x = G y := by
    intro x y hxy
    have hm : ∀ i, ∃ m : ℤ, x i = y i+(m:ℝ) := by
      intro i
      have he : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hxy i
      have hmem : x i-y i ∈ AddSubgroup.zmultiples (1:ℝ) :=
        QuotientAddGroup.eq_iff_sub_mem.mp he
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      refine ⟨m, ?_⟩
      have hm' : (m:ℝ) = x i-y i := by simpa [zsmul_eq_mul] using hm
      linarith
    choose m hm using hm
    rw [show x = (fun i => y i+(m i:ℝ)) from funext hm]
    exact hp y m
  let r : UnitAddTorus ι → (ι → ℝ) := fun z => Classical.choose (hq.surjective z)
  have hr : ∀ z, q (r z) = z := fun z => Classical.choose_spec (hq.surjective z)
  let f : UnitAddTorus ι → ℂ := G ∘ r
  have he : ∀ x, f (q x) = G x := fun x => hfiber _ _ (hr (q x))
  have hc : Continuous f := by
    apply hq.isQuotientMap.continuous_iff.mpr
    rw [show f ∘ q = G from funext he]
    exact hG
  exact ⟨⟨f, hc⟩, he⟩

/-- The normalized two-period chart descends to a torus with exactly
2d coordinates, indexed by the disjoint union of the two Fin d sets. -/
theorem chart_torus {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ),
      ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        doublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (Sum.inl i))
          (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  let G := fun x : (Fin d ⊕ Fin d) → ℝ => doublePeriodization P0 P1 a F
    (fun i => (P1:ℝ)*x (Sum.inl i)) (fun i => (P0:ℝ)*x (Sum.inr i))
  apply torus_descent G
  · exact (double_continuous P0 P1 hP0 hP1 a F hF R0 R1 hs hw).comp
      ((continuous_pi (fun i => continuous_const.mul (continuous_apply (Sum.inl i)))).prodMk
        (continuous_pi (fun i => continuous_const.mul (continuous_apply (Sum.inr i)))))
  · intro x m
    dsimp [G]
    simp only [mul_add]
    rw [slow_period P0 P1 a (fun i => m (Sum.inl i)) F,
      horizontal_period P0 P1 a (fun i => m (Sum.inr i)) F]

theorem chart_reconstruct {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (R : ℝ) (hP : 2*R < (P1:ℝ)) (hR : 0 ≤ R)
    (hF : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R)
    (f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ))
    (hbase : ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
      doublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (Sum.inl i))
        (fun i => (P0:ℝ)*x (Sum.inr i)))
    (habs : Summable (fun v : (Fin d ⊕ Fin d) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖))
    (x : (Fin d ⊕ Fin d) → ℝ) (hs : ∀ i, |(P1:ℝ)*x (Sum.inl i)| ≤ R) :
    (∑' v : (Fin d ⊕ Fin d) → ℤ, UnitAddTorus.mFourierCoeff f v *
      ∏ j, quadraticChartPhase ((v j:ℝ)*x j)) =
      phasePeriodization P0 a F (fun i => (P1:ℝ)*x (Sum.inl i))
        (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  calc
    _ = f (fun i => (x i : UnitAddCircle)) := by
      simpa only [torus_real_lift, smul_eq_mul] using
        torus_pointwise f habs (fun i => (x i : UnitAddCircle))
    _ = _ := by rw [hbase x, slow_agreement P0 P1 a F _ _ R hP hR hs hF]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Continuity of the exact p.19 amplitude follows from continuity of
its three cutoffs and the polynomial phase. -/
theorem chart_amplitude_continuous {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (hχ : Continuous χ) (hη : Continuous η) (hE : Continuous E) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      chartAmplitude Cs Ca Ps N χ η E p.1 p.2) := by
  unfold chartAmplitude quadraticChartPhase
  fun_prop

theorem phase_chart_torus {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (hχ : Continuous χ) (hη : Continuous η) (hE : Continuous E)
    (R0 R1 : ℝ) (hs : ∀ s, η s ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ),
      ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        doublePeriodization P0 P1 a (chartAmplitude Cs Ca Ps N χ η E)
          (fun i => (P1:ℝ)*x (Sum.inl i)) (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  apply chart_torus P0 P1 hP0 hP1 a _
    (chart_amplitude_continuous Cs Ca Ps N χ η E hχ hη hE) R0 R1
  · intro s w h
    apply hs s
    intro hz
    exact h (by simp [chartAmplitude, hz])
  · exact chart_support Cs Ca Ps N χ η E R0 hw

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory Filter Topology

/-!
Two-stage locally finite differentiation. The constants
are products of the slow and horizontal lattice counts.
-/

/-- Horizontal periodization preserves the compact slow support. -/
theorem slow_support {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (R : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R) :
    ∀ s u, phasePeriodization P a F s u ≠ 0 → ∀ i, |s i| ≤ R := by
  intro s u h i
  by_contra hi
  apply h
  unfold phasePeriodization
  have hz : ∀ n : Fin d → ℤ, F s (fun j => u j-((a j+P*n j:ℤ):ℝ)) = 0 := by
    intro n
    by_contra hn
    exact hi (hs _ _ hn i)
  simp only [hz, tsum_zero]

/-- The double periodization has a global derivative chain. Each differentiation is justified by the finite-box
support theorem;
no interchange of uncontrolled infinite sums is used. -/
theorem double_chain {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (s u : ℝ → Fin d → ℝ) (R0 R1 L0 L1 : ℝ)
    (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1)
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |z i| ≤ R1)
    (hw : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R0)
    (hcS : ∀ i, Continuous (fun x => s x i))
    (hcU : ∀ i, Continuous (fun x => u x i))
    (hLipS : ∀ t t' i, |s t i-s t' i| ≤ L1*|t-t'|)
    (hLipU : ∀ t t' i, |u t i-u t' i| ≤ L0*|t-t'|)
    (G : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ)
    (hbase : ∀ m n x, G 0 m n x = F (fun i => s x i-((0+P1*m i:ℤ):ℝ))
      (fun i => u x i-((a i+P0*n i:ℤ):ℝ)))
    (hd : ∀ p m n x, HasDerivAt (G p m n) (G (p+1) m n x) x)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p m n x, ‖G p m n x‖ ≤ B p) :
    let A : ℕ → ℝ → ℂ := fun p x => ∑' m, ∑' n, G p m n x
    (∀ x, A 0 x = doublePeriodization P0 P1 a F (s x) (u x)) ∧
    (∀ p x, HasDerivAt (A p) (A (p+1) x) x) ∧
    (∀ p, IntervalIntegrable (A p) volume 0 1) ∧
    (∀ p x, ‖A p x‖ ≤ (2*(R1/(P1:ℝ))+1)^d*((2*(R0/(P0:ℝ))+1)^d*B p)) := by
  dsimp only
  let H := fun (p : ℕ) (m : Fin d → ℤ) (x : ℝ) => ∑' n, G p m n x
  let S := fun (m : Fin d → ℤ) (x : ℝ) i => s x i-((0+P1*m i:ℤ):ℝ)
  have hinner : ∀ m, (∀ x, H 0 m x = phasePeriodization P0 a F (S m x) (u x)) ∧
      (∀ p x, HasDerivAt (H p m) (H (p+1) m x) x) := by
    intro m
    have hc := periodized_chain P0 hP0 a (S m) u R0 L0 hL0 F
      (fun p n x => G p m n x) (hbase m) hw hcU hLipU (fun p n x => hd p m n x)
    exact ⟨hc.1, hc.2.1⟩
  have hbound : ∀ p m x, ‖H p m x‖ ≤ (2*(R0/(P0:ℝ))+1)^d*B p := by
    intro p m x
    apply phase_chain_bound P0 hP0 a u R0 hR0 (fun k n y => G k m n y) B hcU
    · intro n y hn
      rw [hbase] at hn
      exact hw _ _ hn
    · exact fun k n y => hd k m n y
    · exact hB
    · exact fun k n y => hb k m n y
  let F' := fun (u' s' : Fin d → ℝ) => phasePeriodization P0 a F s' u'
  have hsup : ∀ z w, F' z w ≠ 0 → ∀ i, |w i| ≤ R1 :=
    fun z w h => slow_support P0 a F R1 hs w z h
  have hbase' : ∀ m x, H 0 m x = F' (u x) (fun i => s x i-((0+P1*m i:ℤ):ℝ)) :=
    fun m x => (hinner m).1 x
  have hd' : ∀ p m x, HasDerivAt (H p m) (H (p+1) m x) x :=
    fun p m x => (hinner m).2 p x
  have hc := periodized_chain P1 hP1 0 u s R1 L1 hL1 F' H hbase' hsup hcS hLipS hd'
  refine ⟨hc.1, hc.2.1, hc.2.2.2, ?_⟩
  apply phase_chain_bound P1 hP1 0 s R1 hR1 H (fun p => (2*(R0/(P0:ℝ))+1)^d*B p) hcS
  · intro m x hn
    rw [hbase'] at hn
    exact hsup _ _ hn
  · exact hd'
  · intro p
    have hp : 0 < (P0:ℝ) := by exact_mod_cast hP0
    have hb0 := hB p
    positivity
  · exact hbound

theorem chain_identification (A : ℕ → ℝ → ℂ)
    (hd : ∀ p x, HasDerivAt (A p) (A (p+1) x) x) :
    ∀ p, iteratedDeriv p (A 0) = A p := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hd p x).deriv

/-!
Remove separate endpoint, interval-integrability and absolute
summability assumptions from the Fourier interface.
-/

/-- A globally differentiable coordinate chain for the periodic
slice automatically supplies all endpoint and integrability conditions. -/
theorem slice_conditions (D : ℕ) (j : Fin (D+1))
    (f : C(UnitAddTorus (Fin (D+1)), ℂ))
    (A : ℕ → UnitAddTorus (Fin D) → ℝ → ℂ)
    (hbase : ∀ z x, A 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ p z x, HasDerivAt (A p z) (A (p+1) z x) x) :
    (∀ p z, IntervalIntegrable (A p z) volume 0 1) ∧
    (∀ p z, A p z 1 = A p z 0) := by
  refine ⟨?_, ?_⟩
  · intro p z
    exact (continuous_iff_continuousAt.mpr (fun x => (hd p z x).continuousAt)).intervalIntegrable 0 1
  · intro p z
    have hperiod : Function.Periodic (A 0 z) 1 := by
      intro x
      have he : ((x+1:ℝ):UnitAddCircle) = (x:UnitAddCircle) :=
        (QuotientAddGroup.eq_iff_sub_mem).mpr (by
          rw [show x+1-x = (1:ℝ) by ring]
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
      simp only [hbase, he]
    have hp := periodic_chain (fun k => A k z) hperiod (fun k x => hd k z x) p 0
    simpa using hp

/-- All coefficient shells and absolute convergence follow from
uniform derivative envelopes on global coordinate chains. The first
bound controls the whole coefficient mass; the second allows arbitrary
positive tail powers. -/
theorem fourier_from_global_chains (D : ℕ)
    (f : C(UnitAddTorus (Fin (D+1)), ℂ))
    (A : Fin (D+1) → ℕ → UnitAddTorus (Fin D) → ℝ → ℂ)
    (B : ℕ → ℝ) (hB : ∀ p, 0 ≤ B p)
    (hf : ∀ x, ‖f x‖ ≤ B 0)
    (hbase : ∀ j z x, A j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z x, HasDerivAt (A j p z) (A j (p+1) z x) x)
    (hb : ∀ j p z x, ‖A j p z x‖ ≤ B p) :
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(B 0+B (D+1+q)*2^(D+1+q))
    (∀ q n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
    Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
    (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
    HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f := by
  dsimp only
  let K := fun q : ℕ => (5:ℝ)^(D+1)*(B 0+B (D+1+q)*2^(D+1+q))
  have hcond := fun j => slice_conditions D j f (A j) (hbase j) (hd j)
  have hs : ∀ q n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q := by
    intro q n
    exact shells_from_chains D q n f A (B 0) (B (D+1+q)) (hB 0) (hB _) hf hbase
      (fun j p z t _ => hd j p z t) (fun j p z => (hcond j).1 (p+1) z)
      (fun j p z => (hcond j).2 p z) (fun j z t _ => hb j (D+1+q) z t)
  have hK : 0 ≤ K 1 := by
    have h0 := hB 0
    have h1 := hB (D+1+1)
    dsimp [K]
    positivity
  have hgeo : ∀ n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K 1*(1/2:ℝ)^n := by
    intro n
    have h := hs 1 n
    convert h using 1
    rw [one_div, inv_pow, pow_one]
    ring
  have ha := lattice_summable (D+1) (UnitAddTorus.mFourierCoeff f) (K 1) (1/2) hK
    (by norm_num) (by norm_num) hgeo
  exact ⟨hs, ha.1, ha.2, torus_reconstruction f ha.1⟩

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open MeasureTheory Filter Topology

/-- Real representatives of the remaining torus coordinates. -/
noncomputable def realLift (z : UnitAddCircle) : ℝ :=
  Classical.choose ((QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1:ℝ))).surjective z)

theorem real_lift (z : UnitAddCircle) : (realLift z : UnitAddCircle) = z :=
  Classical.choose_spec ((QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1:ℝ))).surjective z)

noncomputable def phaseSlice {D : ℕ} (j : Fin (D+1)) (z : UnitAddTorus (Fin D))
    (x : ℝ) : Fin (D+1) → ℝ := j.insertNth x (fun i => realLift (z i))

theorem slice_lift {D : ℕ} (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (x : ℝ) :
    (fun i => (phaseSlice j z x i : UnitAddCircle)) = j.insertNth (x : UnitAddCircle) z := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
  · simp [phaseSlice]
  · simp [phaseSlice, real_lift]

/-- A coordinate of the real slice is either the identity or a constant. The affine slope and its Lipschitz bound
are independent of the lift. -/
theorem slice_affine {D : ℕ} (j i : Fin (D+1)) (z : UnitAddTorus (Fin D)) :
    (fun x => phaseSlice j z x i) = id ∨
      ∃ c : ℝ, (fun x => phaseSlice j z x i) = fun _ => c := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
  · left; funext x; simp [phaseSlice]
  · right; exact ⟨realLift (z k), by funext x; simp [phaseSlice]⟩

/-- Coordinate path continuity and Lipschitz bound after normalization. -/
theorem scaled_slice {D : ℕ} (j i : Fin (D+1)) (z : UnitAddTorus (Fin D))
    (P : ℝ) (hP : 0 ≤ P) :
    Continuous (fun x => P*phaseSlice j z x i) ∧
      (∀ t t', |P*phaseSlice j z t i-P*phaseSlice j z t' i| ≤ P*|t-t'|) := by
  rcases slice_affine j i z with h | ⟨c,h⟩
  · have he : ∀ x, phaseSlice j z x i = x := fun x => congrFun h x
    simp only [he]
    refine ⟨continuous_const.mul continuous_id, ?_⟩
    intro t t'
    rw [← mul_sub, abs_mul, abs_of_nonneg hP]
  · have he : ∀ x, phaseSlice j z x i = c := fun x => congrFun h x
    simp only [he]
    refine ⟨continuous_const, ?_⟩
    intro t t'
    simpa using mul_nonneg hP (abs_nonneg (t-t'))

/-- Exact finite-indexed torus descent for the normalized two-period
chart. The maps l and r can be chosen as the two blocks of Fin (2*d). -/
theorem fin_chart_torus {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ), ∀ x : Fin (D+1) → ℝ,
      f (fun i => (x i : UnitAddCircle)) = doublePeriodization P0 P1 a F
        (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i)) := by
  let G := fun x : Fin (D+1) → ℝ => doublePeriodization P0 P1 a F
    (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))
  apply torus_descent G
  · exact (double_continuous P0 P1 hP0 hP1 a F hF R0 R1 hs hw).comp
      ((continuous_pi (fun i => continuous_const.mul (continuous_apply (l i)))).prodMk
        (continuous_pi (fun i => continuous_const.mul (continuous_apply (r i)))))
  · intro x m
    dsimp [G]
    simp only [mul_add]
    rw [slow_period P0 P1 a (fun i => m (l i)) F,
      horizontal_period P0 P1 a (fun i => m (r i)) F]

/-- End-to-end Fourier expansion for a single double-periodized residue
amplitude, assuming smooth translated coordinate paths and their uniform
individual derivative budget. No Fourier decay or summability hypothesis. For the original paper, these path
bounds must be derived from the
Gevrey cutoffs and bounded phase parameters. -/
theorem double_chart_fourier {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0)
    (B : ℕ → ℝ) (hB : ∀ p, 0 ≤ B p) :
    let g := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
      F (fun i => (P1:ℝ)*phaseSlice j z x (l i)-((0+P1*m i:ℤ):ℝ))
        (fun i => (P0:ℝ)*phaseSlice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
    (∀ j z m n (p : ℕ), ContDiff ℝ p (g j z m n)) →
    (∀ j z m n p x, ‖iteratedDeriv p (g j z m n) x‖ ≤ B p) →
    let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(C*B 0+C*B (D+1+q)*2^(D+1+q))
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ x : Fin (D+1) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        doublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) ∧
      (∀ q n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
      Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
      (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
      HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f ∧
      (∀ x : Fin (D+1) → ℝ, 2*R1 < (P1:ℝ) → (∀ i, |(P1:ℝ)*x (l i)| ≤ R1) →
        (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff f v * ∏ j, quadraticChartPhase ((v j:ℝ)*x j)) =
          phasePeriodization P0 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) := by
  dsimp only
  intro hg hb
  obtain ⟨f,hf⟩ := fin_chart_torus l r P0 P1 hP0 hP1 a F hF R0 R1 hs hw
  let g := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
    F (fun i => (P1:ℝ)*phaseSlice j z x (l i)-((0+P1*m i:ℤ):ℝ))
      (fun i => (P0:ℝ)*phaseSlice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
  let A := fun j (p : ℕ) z x => ∑' m : Fin d → ℤ, ∑' n : Fin d → ℤ, iteratedDeriv p (g j z m n) x
  let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
  have h0 : 0 < (P0:ℝ) := by exact_mod_cast hP0
  have h1 : 0 < (P1:ℝ) := by exact_mod_cast hP1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : ∀ j z, (∀ x, A j 0 z x = f (j.insertNth (x : UnitAddCircle) z)) ∧
      (∀ p x, HasDerivAt (A j p z) (A j (p+1) z x) x) ∧
      (∀ p x, ‖A j p z x‖ ≤ C*B p) := by
    intro j z
    let s := fun x i => (P1:ℝ)*phaseSlice j z x (l i)
    let u := fun x i => (P0:ℝ)*phaseSlice j z x (r i)
    have hd := double_chain P0 P1 hP0 hP1 a F s u R0 R1 (P0:ℝ) (P1:ℝ)
      hR0 hR1 h0.le h1.le hs hw
      (fun i => (scaled_slice j (l i) z (P1:ℝ) h1.le).1)
      (fun i => (scaled_slice j (r i) z (P0:ℝ) h0.le).1)
      (fun t t' i => (scaled_slice j (l i) z (P1:ℝ) h1.le).2 t t')
      (fun t t' i => (scaled_slice j (r i) z (P0:ℝ) h0.le).2 t t')
      (fun p m n x => iteratedDeriv p (g j z m n) x) B
      (fun m n x => by simp [g,s,u])
      (fun p m n x => smooth_chain (fun n' => g j z m n') (fun n' k => hg j z m n' k) p n x)
      hB (fun p m n x => hb j z m n p x)
    refine ⟨?_, hd.2.1, ?_⟩
    · intro x
      have he := hf (phaseSlice j z x)
      rw [slice_lift] at he
      exact (hd.1 x).trans he.symm
    · intro p x
      simpa only [C, mul_assoc] using hd.2.2.2 p x
  have hfbound : ∀ y, ‖f y‖ ≤ C*B 0 := by
    intro y
    let j : Fin (D+1) := 0
    let z : UnitAddTorus (Fin D) := fun i => y (j.succAbove i)
    let x := realLift (y j)
    have he : j.insertNth (x : UnitAddCircle) z = y := by
      funext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
      · simp [x, real_lift]
      · simp [z]
    rw [← he, ← (hc j z).1 x]
    exact (hc j z).2.2 0 x
  have h := fourier_from_global_chains D f A (fun p => C*B p)
    (fun p => mul_nonneg hC (hB p)) hfbound
    (fun j z x => (hc j z).1 x) (fun j p z x => (hc j z).2.1 p x)
    (fun j p z x => (hc j z).2.2 p x)
  refine ⟨f,hf,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro x hP hx
  calc
    _ = f (fun i => (x i : UnitAddCircle)) := by
      simpa only [torus_real_lift, smul_eq_mul] using
        torus_pointwise f h.2.1 (fun i => (x i : UnitAddCircle))
    _ = _ := by rw [hf x, slow_agreement P0 P1 a F _ _ R1 hP hR1 hx hs]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open Filter Topology

/-!
Derive coordinate-path estimates from mixed Fréchet
partials, rather than assuming bounds on the composed cutoff paths.
-/

/-- Affine restriction of a smooth function: evaluate the Fréchet
jet on repeated copies of the velocity. Translation is unrestricted. -/
theorem affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (v b : E) (hf : ∀ n : ℕ, ContDiff ℝ n f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => f (t • v + b)) x =
      iteratedFDeriv ℝ k f (x • v + b) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun y : E => f (y+b)
  have hF : ContDiff ℝ k F := (hf k).comp (contDiff_id.add contDiff_const)
  have h := L.iteratedFDeriv_comp_right hF x (i := k) (by exact le_rfl)
  have he := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ => T (fun _ => 1)) h
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at he
  have hL1 : L 1 = v := by simp [L]
  rw [hL1] at he
  change iteratedDeriv k (fun t => f (t • v+b)) x =
    iteratedFDeriv ℝ k F (x • v) (fun _ => v) at he
  rw [show iteratedFDeriv ℝ k F (x • v) = iteratedFDeriv ℝ k f (x • v+b) from
    iteratedFDeriv_comp_add_right k b (x • v)] at he
  exact he

/-- The mixed partial envelope, evaluated on coordinate basis vectors. -/
def MixedBound {d : ℕ} (f : (Fin d → ℝ) → ℂ) (G : ℕ → ℝ) : Prop :=
  ∀ k x (ι : Fin k → Fin d),
    ‖iteratedFDeriv ℝ k f x (fun j => Pi.single (ι j) (1:ℝ))‖ ≤ G k

/-- Expanding the repeated direction in the coordinate basis costs at
most d^k terms. This also handles the empty derivative and d=0. -/
theorem mixed_diagonal {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℂ) (v : Fin d → ℝ) (G M : ℝ)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M)
    (hT : ∀ ι : Fin k → Fin d, ‖T (fun j => Pi.single (ι j) (1:ℝ))‖ ≤ G) :
    ‖T (fun _ => v)‖ ≤ G*((d:ℝ)*M)^k := by
  classical
  have hvec : (∑ i : Fin d, v i • Pi.single i (1:ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hex : T (fun _ => v) = ∑ ι : Fin k → Fin d,
      T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ)) := by
    conv_lhs => rw [← hvec]
    exact T.toMultilinearMap.map_sum (fun (_ : Fin k) (i : Fin d) => v i • Pi.single i (1:ℝ))
  rw [hex]
  calc
    _ ≤ ∑ ι : Fin k → Fin d, ‖T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ι : Fin k → Fin d, M^k*G := by
      apply Finset.sum_le_sum
      intro ι _
      rw [show T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ)) =
          (∏ j, v (ι j)) • T (fun j => Pi.single (ι j) (1:ℝ)) from
          T.toMultilinearMap.map_smul_univ _ _, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hp : (∏ j : Fin k, |v (ι j)|) ≤ M^k := by
        calc
          _ ≤ ∏ _j : Fin k, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hv (ι j))
          _ = _ := by simp
      exact mul_le_mul hp (hT ι) (norm_nonneg _) (pow_nonneg hM k)
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm]

/-- Affine cutoff bounds follow from the mixed derivative budget. -/
theorem affine_cutoff {d : ℕ} (f : (Fin d → ℝ) → ℂ) (v b : Fin d → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k)
    (h : MixedBound f G) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => f (t • v+b)) x‖ ≤ G k*((d:ℝ)*M)^k := by
  rw [affine_deriv f v b hf k x]
  exact mixed_diagonal _ v (G k) M (hG k) hM hv (h k _)

/-- Gevrey mixed bounds imply one finite-horizon exponential budget. The same base works for every order up to N. -/
theorem gevrey_horizon (H : ℝ) (hH : 1 ≤ H) (s N k : ℕ) (hk : k ≤ N) :
    H^(s*(k+1))*((k+1:ℕ):ℝ)^(s*(k+1)) ≤
      ((H*((N+1:ℕ):ℝ))^s) * ((H*((N+1:ℕ):ℝ))^s)^k := by
  have h0 : 0 ≤ H := by linarith
  have h1 : ((k+1:ℕ):ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  calc
    _ = (H*((k+1:ℕ):ℝ))^(s*(k+1)) := by rw [mul_pow]
    _ ≤ (H*((N+1:ℕ):ℝ))^(s*(k+1)) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 h0) _
    _ = _ := by rw [pow_mul, pow_succ]; ring

/-- Uniform affine path bound for any cutoff satisfying the paper's
mixed Gevrey envelope, with an explicit rate. -/
theorem gevrey_cutoff {d : ℕ} (f : (Fin d → ℝ) → ℂ) (v b : Fin d → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (s N k : ℕ) (hk : k ≤ N) (hv : ∀ i, |v i| ≤ M)
    (h : MixedBound f (fun p => H^(s*(p+1))*((p+1:ℕ):ℝ)^(s*(p+1)))) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => f (t • v+b)) x‖ ≤
      (H*((N+1:ℕ):ℝ))^s * (((H*((N+1:ℕ):ℝ))^s)*((d:ℝ)*M))^k := by
  have h0 : 0 ≤ H := by linarith
  calc
    _ ≤ (H^(s*(k+1))*((k+1:ℕ):ℝ)^(s*(k+1)))*((d:ℝ)*M)^k :=
      affine_cutoff f v b hf _ (fun p => by positivity) h M hM hv k x
    _ ≤ (((H*((N+1:ℕ):ℝ))^s)*((H*((N+1:ℕ):ℝ))^s)^k)*((d:ℝ)*M)^k :=
      mul_le_mul_of_nonneg_right (gevrey_horizon H hH s N k hk) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Polynomial bilinear phase as used in the residue amplitude. -/
def skewBilinear {d : ℕ} (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, u i*C i j*v j

/-- Uniform entrywise matrix estimate, independent of unbounded original
oscillation parameters. -/
theorem bilinear_bound {d : ℕ} (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hC : ∀ i j, |C i j| ≤ M)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M) :
    |skewBilinear C u v| ≤ (d:ℝ)^2*M^3 := by
  unfold skewBilinear
  calc
    _ ≤ ∑ i : Fin d, |∑ j : Fin d, u i*C i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |u i*C i j*v j| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M*M*M := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hu i) (hC i j) (abs_nonneg _) hM) (hv j) (abs_nonneg _) (mul_nonneg hM hM)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Expansion about a given point: no bound on the constant phase or
on the intercepts of the original affine paths is needed. -/
theorem bilinear_affine {d : ℕ} (C : Fin d → Fin d → ℝ)
    (u v U V : Fin d → ℝ) (t : ℝ) :
    skewBilinear C (fun i => u i+t*U i) (fun i => v i+t*V i) =
      skewBilinear C U V*t^2 +
      (skewBilinear C U v+skewBilinear C u V)*t + skewBilinear C u v := by
  unfold skewBilinear
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Centered quadratic coefficients of the amplitude phase. -/
theorem chart_phase_affine {d : ℕ} (Cs Ca : Fin d → Fin d → ℝ)
    (s w S W : Fin d → ℝ) (t : ℝ) :
    skewBilinear Cs (fun i => w i+t*W i) (fun i => w i+t*W i)/2 +
      skewBilinear Ca (fun i => s i+t*S i) (fun i => w i+t*W i) =
    (skewBilinear Cs W W/2+skewBilinear Ca S W)*t^2 +
      ((skewBilinear Cs W w+skewBilinear Cs w W)/2+
        skewBilinear Ca S w+skewBilinear Ca s W)*t +
      (skewBilinear Cs w w/2+skewBilinear Ca s w) := by
  rw [bilinear_affine, bilinear_affine]
  ring

/-- Two rate conditions for the centered phase, derived from bounded
coordinate values, velocities and matrix entries. -/
theorem chart_phase_rates {d : ℕ} (Cs Ca : Fin d → Fin d → ℝ)
    (s w S W : Fin d → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M)
    (hs : ∀ i, |s i| ≤ M) (hw : ∀ i, |w i| ≤ M)
    (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M) :
    let a := skewBilinear Cs W W/2+skewBilinear Ca S W
    let b := (skewBilinear Cs W w+skewBilinear Cs w W)/2+
      skewBilinear Ca S w+skewBilinear Ca s W
    let B := 1+3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖
    |b| *‖phaseRate (-1)‖ ≤ B ∧ |2*a| *‖phaseRate (-1)‖ ≤ B^2 := by
  dsimp only
  have h0 : 0 ≤ M := by linarith
  have h1 := bilinear_bound Cs W W M h0 hCs hW hW
  have h2 := bilinear_bound Ca S W M h0 hCa hS hW
  have h3 := bilinear_bound Cs W w M h0 hCs hW hw
  have h4 := bilinear_bound Cs w W M h0 hCs hw hW
  have h5 := bilinear_bound Ca S w M h0 hCa hS hw
  have h6 := bilinear_bound Ca s W M h0 hCa hs hW
  have ha : |2*(skewBilinear Cs W W/2+skewBilinear Ca S W)| ≤ 3*(d:ℝ)^2*M^3 := by
    rw [show 2*(skewBilinear Cs W W/2+skewBilinear Ca S W) =
      skewBilinear Cs W W+2*skewBilinear Ca S W by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hb : |(skewBilinear Cs W w+skewBilinear Cs w W)/2+
        skewBilinear Ca S w+skewBilinear Ca s W| ≤ 3*(d:ℝ)^2*M^3 := by
    apply (abs_add_le _ _).trans
    have hh := abs_add_le ((skewBilinear Cs W w+skewBilinear Cs w W)/2) (skewBilinear Ca S w)
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    have ht := abs_add_le (skewBilinear Cs W w) (skewBilinear Cs w W)
    linarith
  have hx : 0 ≤ 3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖ := by positivity
  constructor
  · have hh := mul_le_mul_of_nonneg_right hb (norm_nonneg (phaseRate (-1)))
    linarith
  · have hh := mul_le_mul_of_nonneg_right ha (norm_nonneg (phaseRate (-1)))
    nlinarith [sq_nonneg (3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖)]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
open Filter Topology

/-- Equality-selector velocity has at most d matrix contributions. -/
theorem selector_velocity {d : ℕ} (Ps : Fin d → Fin d → ℝ)
    (S W : Fin d → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hPs : ∀ i j, |Ps i j| ≤ M) (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M) :
    ∀ i, |S i - ∑ j, Ps i j*W j| ≤ M+(d:ℝ)*M^2 := by
  intro i
  calc
    _ ≤ |S i|+|∑ j, Ps i j*W j| := compat_abs_sub_le _ _
    _ ≤ M+∑ j, |Ps i j*W j| := add_le_add (hS i) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M+∑ _j : Fin d, M*M := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hPs i j) (hW j) (abs_nonneg _) (by linarith)
    _ = _ := by simp [nsmul_eq_mul, pow_two] <;> ring

theorem chart_affine_smooth {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w S W : Fin d → ℝ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E) (k : ℕ) :
    ContDiff ℝ k (fun t : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
      (fun i => s i+t*S i) (fun i => w i+t*W i)) := by
  have hc := hχ k
  have he := hE k
  have hη' := hη k
  have hof : ∀ {g : ℝ → ℝ}, ContDiff ℝ k g → ContDiff ℝ k (fun t => ((g t : ℝ) : ℂ)) :=
    fun hg => Complex.ofRealCLM.contDiff.comp hg
  unfold chartAmplitude quadraticChartPhase
  refine ContDiff.mul (by fun_prop) (ContDiff.cexp (contDiff_const.mul (hof ?_)))
  fun_prop

/-- Uniform all-order envelope for the three-cutoff quadratic
amplitude on affine paths. Outside the two support boxes, every
summand derivative vanishes, so phase rates are needed only inside. -/
theorem chart_bound {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w S W : Fin d → ℝ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g k : ℕ)
    (hχG : MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M)
    (hPs : ∀ i j, |Ps i j| ≤ M) (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ M)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ M) (x : ℝ) :
    let G := (H*((k+1:ℕ):ℝ))^g
    let V := M+(d:ℝ)*M^2
    let B := 1+3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖
    let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
    ‖iteratedDeriv k (fun t : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
      (fun i => s i+t*S i) (fun i => w i+t*W i)) x‖ ≤ G^3*(4*A)^k := by
  dsimp only
  let G := (H*((k+1:ℕ):ℝ))^g
  let V := M+(d:ℝ)*M^2
  let B := 1+3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖
  let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
  have h0 : 0 ≤ M := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hMV : M ≤ V := by
    dsimp [V]
    exact le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let s' := fun i => s i+x*S i
  let w' := fun i => w i+x*W i
  let F := fun t : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
    (fun i => s i+t*S i) (fun i => w i+t*W i)
  let Fc := fun t : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
    (fun i => s' i+t*S i) (fun i => w' i+t*W i)
  have hshift : Fc = fun t => F (t+x) := by
    funext t
    dsimp [Fc,F,s',w']
    congr 1 <;> funext i <;> ring
  have hder : iteratedDeriv k Fc 0 = iteratedDeriv k F x := by
    rw [hshift, iteratedDeriv]
    rw [iteratedFDeriv_comp_add_right]
    simp [iteratedDeriv]
  change ‖iteratedDeriv k F x‖ ≤ G^3*(4*A)^k
  rw [← hder]
  have hsm : ∀ n : ℕ, ContDiff ℝ n Fc := fun n =>
    chart_affine_smooth Cs Ca Ps N0 χ η E s' w' S W hχ hη hE n
  by_cases hsupport : (∀ i, |s' i| ≤ M) ∧ (∀ i, |w' i| ≤ M)
  · let ss := fun t i => s' i+t*S i
    let ww := fun t i => w' i+t*W i
    let ee := fun t i => ss t i-(∑ j, Ps i j*ww t j)-N0 i
    let ev := fun i => S i-∑ j, Ps i j*W j
    let eb := fun i => s' i-(∑ j, Ps i j*w' j)-N0 i
    have hse : ss = fun t : ℝ => t • S+s' := by funext t i; simp [ss, smul_eq_mul]; ring
    have hwe : ww = fun t : ℝ => t • W+w' := by funext t i; simp [ww, smul_eq_mul]; ring
    have hee : ee = fun t : ℝ => t • ev+eb := by
      funext t i
      simp only [ee,ss,ww,ev,eb,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have h1 : ∑ j, Ps i j*(w' j+t*W j) = (∑ j, Ps i j*w' j) + t*∑ j, Ps i j*W j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      ring
    let a := skewBilinear Cs W W/2+skewBilinear Ca S W
    let b := (skewBilinear Cs W w'+skewBilinear Cs w' W)/2+
        skewBilinear Ca S w'+skewBilinear Ca s' W
    let c := skewBilinear Cs w' w'/2+skewBilinear Ca s' w'
    have hphase : (fun t : ℝ => quadraticChartPhase (skewBilinear Cs (ww t) (ww t)/2+
        skewBilinear Ca (ss t) (ww t))) = quadraticJet a b c 0 := by
      funext t
      rw [show quadraticJet a b c 0 t = phaseMode (-1) (a*t^2+b*t+c) by rfl,
        mode_phase]
      congr 1
      simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact chart_phase_affine Cs Ca s' w' S W t
    have hrate := chart_phase_rates Cs Ca s' w' S W M hM hCs hCa hsupport.1 hsupport.2 hS hW
    have hcutrate : G*((d:ℝ)*V) ≤ A := by dsimp [A]; rw [← mul_assoc]; linarith [mul_nonneg (show 0 ≤ ((k+1:ℕ):ℝ) by positivity) hB0]
    have hprate : ((k+1:ℕ):ℝ)*B ≤ A := by dsimp [A]; linarith [mul_nonneg (mul_nonneg hG0 (show 0 ≤ (d:ℝ) by positivity)) hV0]
    have cut {f : (Fin d → ℝ) → ℂ} (v u : Fin d → ℝ)
        (hf : ∀ n : ℕ, ContDiff ℝ n f)
        (hb : MixedBound f (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
        (hv : ∀ i, |v i| ≤ V) : ∀ p ≤ k,
        ‖iteratedDeriv p (fun t : ℝ => f (t • v+u)) 0‖ ≤ G*A^p := by
      intro p hp
      have hh := gevrey_cutoff f v u hf H V hH hV0 g k p hp hv hb 0
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcutrate _) hG0)
    have hηb := cut S s' hη hηG (fun i => (hS i).trans hMV)
    have hχb := cut W w' hχ hχG (fun i => (hW i).trans hMV)
    have hEb := cut ev eb hE hEG (selector_velocity Ps S W M hM hPs hS hW)
    have hp : ∀ p ≤ k, ‖iteratedDeriv p (quadraticJet a b c 0) 0‖ ≤ (1:ℝ)*A^p := by
      intro p hp
      have hh := quadratic_horizon a b c 0 B k p hp hB0
        (by simpa [a,b,B] using hrate.1) (by simpa [a,B] using hrate.2)
      simpa using hh.trans (pow_le_pow_left₀ (by positivity) hprate _)
    have hf : ∀ n : ℕ, ContDiff ℝ n (fun t => η (ss t)) := by
      intro n; rw [hse]; exact (hη n).comp (by fun_prop)
    have hg' : ∀ n : ℕ, ContDiff ℝ n (fun t => χ (ww t)) := by
      intro n; rw [hwe]; exact (hχ n).comp (by fun_prop)
    have he' : ∀ n : ℕ, ContDiff ℝ n (fun t => E (ee t)) := by
      intro n; rw [hee]; exact (hE n).comp (by fun_prop)
    have hl : ∀ n : ℕ, ContDiff ℝ n (quadraticJet a b c 0) := by
      intro n
      change ContDiff ℝ n (fun t => phaseMode (-1) (a*t^2+b*t+c))
      simp_rw [mode_phase]
      unfold quadraticChartPhase
      have hof : ∀ {g : ℝ → ℝ}, ContDiff ℝ n g → ContDiff ℝ n (fun t => ((g t : ℝ) : ℂ)) :=
        fun hg => Complex.ofRealCLM.contDiff.comp hg
      refine ContDiff.cexp (contDiff_const.mul (hof ?_))
      fun_prop
    have hprod := four_product (fun t => η (ss t)) (fun t => χ (ww t))
      (fun t => E (ee t)) (quadraticJet a b c 0) k k le_rfl hf hg' he' hl
      A G G G 1 hA0 hG0 hG0 hG0 (by norm_num) 0
      (by simpa only [hse] using hηb) (by simpa only [hwe] using hχb)
      (by simpa only [hee] using hEb) hp
    have hF : Fc = fun t => η (ss t)*χ (ww t)*E (ee t)*quadraticJet a b c 0 t := by
      funext t
      rw [← hphase]
      rfl
    rw [hF]
    simpa [pow_succ, mul_assoc] using hprod
  · have hz : iteratedDeriv k Fc 0 = 0 := by
      have hchain := fun p t => smooth_chain (fun _ : Unit => Fc) (fun _ n => hsm n) p () t
      by_cases hs : ∀ i, |s' i| ≤ M
      · have hwbad : ¬ (∀ i, |w' i| ≤ M) := fun hw => hsupport ⟨hs,hw⟩
        push_neg at hwbad
        obtain ⟨i,hi⟩ := hwbad
        let O : Set ℝ := {t | M < |w' i+t*W i|}
        have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
        have hmem : (0:ℝ) ∈ O := by simpa [O] using hi
        have hz0 : ∀ t ∈ O, iteratedDeriv 0 Fc t = 0 := by
          intro t ht
          simp only [iteratedDeriv_zero]
          by_contra hn
          have hχn : χ (fun j => w' j+t*W j) ≠ 0 := by
            intro h; exact hn (by simp [Fc,chartAmplitude,h])
          exact (not_lt_of_ge (hwsupp _ hχn i)) ht
        exact chain_zero_open (fun p => iteratedDeriv p Fc) O hO hz0 hchain k 0 hmem
      · push_neg at hs
        obtain ⟨i,hi⟩ := hs
        let O : Set ℝ := {t | M < |s' i+t*S i|}
        have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
        have hmem : (0:ℝ) ∈ O := by simpa [O] using hi
        have hz0 : ∀ t ∈ O, iteratedDeriv 0 Fc t = 0 := by
          intro t ht
          simp only [iteratedDeriv_zero]
          by_contra hn
          have hηn : η (fun j => s' j+t*S j) ≠ 0 := by
            intro h; exact hn (by simp [Fc,chartAmplitude,h])
          exact (not_lt_of_ge (hsupp _ hηn i)) ht
        exact chain_zero_open (fun p => iteratedDeriv p Fc) O hO hz0 hchain k 0 hmem
    rw [hz, norm_zero]
    positivity

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Budget shared by all residue indices and all Fourier coordinate slices. -/
noncomputable def phaseBudget (d g : ℕ) (H M : ℝ) (k : ℕ) : ℝ :=
  let G := (H*((k+1:ℕ):ℝ))^g
  let V := M+(d:ℝ)*M^2
  let B := 1+3*(d:ℝ)^2*M^3*‖phaseRate (-1)‖
  let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
  G^3*(4*A)^k

/-- Concrete affine parametrization of translated slices. The intercepts
can be arbitrarily large, while the velocities are bounded by the period. -/
theorem slice_translated_affine {d D : ℕ} (l : Fin d → Fin (D+1))
    (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (P : ℝ) (hP : 0 ≤ P)
    (c : Fin d → ℝ) :
    ∃ s S : Fin d → ℝ, (∀ i, |S i| ≤ P) ∧
      (∀ x i, P*phaseSlice j z x (l i)-c i = s i+x*S i) := by
  classical
  let S := fun i => if l i = j then P else 0
  let s := fun i => P*phaseSlice j z 0 (l i)-c i
  refine ⟨s,S,?_,?_⟩
  · intro i; by_cases h : l i=j <;> simp [S,h,abs_of_nonneg hP,hP]
  · intro x i
    rcases Fin.eq_self_or_eq_succAbove j (l i) with h | ⟨m,hm⟩
    · simp [s,S,h,phaseSlice]; ring
    · have hn : l i ≠ j := by rw [hm]; exact Fin.succAbove_ne _ _
      simp [s,S,hn,hm,phaseSlice]

/-- Coordinate smoothness and quantitative derivative bounds for
all residue indices, with no derivative hypothesis on a composed path. -/
theorem slice_bounds {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η) (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M) (hPs : ∀ i j, |Ps i j| ≤ M)
    (hperiod0 : (P0:ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ M)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ M) :
    let F := chartAmplitude Cs Ca Ps N0 χ η E
    let path := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
      F (fun i => (P1:ℝ)*phaseSlice j z x (l i)-((0+P1*m i:ℤ):ℝ))
        (fun i => (P0:ℝ)*phaseSlice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
    (∀ j z m n, ∀ k : ℕ, ContDiff ℝ k (path j z m n)) ∧
      (∀ j z m n k x, ‖iteratedDeriv k (path j z m n) x‖ ≤ phaseBudget d g H M k) := by
  dsimp only
  have h0 : (0:ℝ) ≤ P0 := by exact_mod_cast hP0.le
  have h1 : (0:ℝ) ≤ P1 := by exact_mod_cast hP1.le
  have haff (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) :
      ∃ s w S W : Fin d → ℝ, (∀ i, |S i| ≤ M) ∧ (∀ i, |W i| ≤ M) ∧
        (fun x : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
          (fun i => (P1:ℝ)*phaseSlice j z x (l i)-((0+P1*m i:ℤ):ℝ))
          (fun i => (P0:ℝ)*phaseSlice j z x (r i)-((a i+P0*n i:ℤ):ℝ))) =
        (fun x : ℝ => chartAmplitude Cs Ca Ps N0 χ η E
          (fun i => s i+x*S i) (fun i => w i+x*W i)) := by
    obtain ⟨s,S,hS,hs⟩ := slice_translated_affine l j z (P1:ℝ) h1 (fun i => ((0+P1*m i:ℤ):ℝ))
    obtain ⟨w,W,hW,hw⟩ := slice_translated_affine r j z (P0:ℝ) h0 (fun i => ((a i+P0*n i:ℤ):ℝ))
    refine ⟨s,w,S,W,fun i => (hS i).trans hperiod1,fun i => (hW i).trans hperiod0,?_⟩
    funext x; simp only [hs,hw]
  constructor
  · intro j z m n k
    obtain ⟨s,w,S,W,hS,hW,he⟩ := haff j z m n
    rw [he]
    exact chart_affine_smooth Cs Ca Ps N0 χ η E s w S W hχ hη hE k
  · intro j z m n k x
    obtain ⟨s,w,S,W,hS,hW,he⟩ := haff j z m n
    rw [he]
    exact chart_bound Cs Ca Ps N0 χ η E s w S W hχ hη hE H M hH hM g k
      hχG hηG hEG hCs hCa hPs hS hW hsupp hwsupp x

/-- Residue-family Fourier reconstruction from mixed Gevrey data. -/
theorem chart_fourier {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η) (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M) (hPs : ∀ i j, |Ps i j| ≤ M)
    (hperiod0 : (P0:ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (R0 R1 : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hRM0 : R0 ≤ M) (hRM1 : R1 ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ R1)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R0) :
    let F := chartAmplitude Cs Ca Ps N0 χ η E
    let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let B := phaseBudget d g H M
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(C*B 0+C*B (D+1+q)*2^(D+1+q))
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ x : Fin (D+1) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        doublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) ∧
      (∀ q n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
      Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
      (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
      HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f ∧
      (∀ x : Fin (D+1) → ℝ, 2*R1 < (P1:ℝ) → (∀ i, |(P1:ℝ)*x (l i)| ≤ R1) →
        (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff f v * ∏ j, quadraticChartPhase ((v j:ℝ)*x j)) =
          phasePeriodization P0 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) := by
  dsimp only
  have hF := chart_amplitude_continuous Cs Ca Ps N0 χ η E (hχ 0).continuous (hη 0).continuous (hE 0).continuous
  have hslow : ∀ s w, chartAmplitude Cs Ca Ps N0 χ η E s w ≠ 0 → ∀ i, |s i| ≤ R1 := by
    intro s w h
    apply hsupp s
    intro hz; exact h (by simp [chartAmplitude,hz])
  have hfast := chart_support Cs Ca Ps N0 χ η E R0 hwsupp
  have hb : ∀ k, 0 ≤ phaseBudget d g H M k := by
    intro k; unfold phaseBudget
    have : 0 ≤ H := by linarith
    have : 0 ≤ M := by linarith
    positivity
  have h := slice_bounds l r P0 P1 hP0 hP1 a Cs Ca Ps N0 χ η E H M hH hM g
    hχ hη hE hχG hηG hEG hCs hCa hPs hperiod0 hperiod1
    (fun y hy i => (hsupp y hy i).trans hRM1) (fun y hy i => (hwsupp y hy i).trans hRM0)
  exact double_chart_fourier l r P0 P1 hP0 hP1 a _ hF R0 R1 hR0 hR1 hslow hfast
    (phaseBudget d g H M) hb h.1 h.2

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-!
Exact rational residue-family assembly and frequency bounds. The finite support and equality cutoff are used
before Fourier expansion.
-/

def matVec {d : ℕ} (Ps : Fin d → Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, Ps i j*u j

def slowNumerator {d : ℕ} (K : Fin d → Fin d → ℤ) (n : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ∑ j, K i j*n j

/-- The slow coordinate of a lattice point has exactly denominator q,
regardless of the magnitude of the real horizontal variable u. -/
theorem slow_identity {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (u : Fin d → ℝ) (n : Fin d → ℤ) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    ∀ i, matVec Ps u i - matVec Ps (fun j => u j-(n j:ℝ)) i =
      (slowNumerator K n i:ℝ)/(q:ℝ) := by
  dsimp only
  intro i
  unfold matVec slowNumerator
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A finite slow catalog, independent of the unbounded horizontal
frequency and of the lattice lift n. -/
theorem slow_catalog {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (u : Fin d → ℝ) (n : Fin d → ℤ) (B R S : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (hw : ∀ i, |u i-(n i:ℝ)| ≤ R) :
    slowNumerator K n ∈ latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (mem_lattice_box _ _ _).mpr
  intro i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  have h := slow_identity K q hq u n i
  have hn : |(slowNumerator K n i:ℝ)/(q:ℝ)| ≤ S+(d:ℝ)*B*R := by
    rw [← h]
    apply (compat_abs_sub_le _ _).trans
    apply add_le_add (hs i)
    unfold matVec
    calc
      _ ≤ ∑ j : Fin d, |((K i j:ℝ)/(q:ℝ))*(u j-(n j:ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, B*R := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        exact mul_le_mul (hK i j) (hw j) (abs_nonneg _) hB
      _ = _ := by simp [nsmul_eq_mul]; ring
  rw [abs_div, abs_of_pos hq'] at hn
  have hh := (div_le_iff₀ hq').mp hn
  simpa [mul_comm] using hh

/-- The paper's equality selector exactly selects the slow numerator. -/
theorem slow_selector_matrix {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (u : Fin d → ℝ) (n b : Fin d → ℤ) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    E (fun i => matVec Ps u i - matVec Ps (fun j => u j-(n j:ℝ)) i - (b i:ℝ)/(q:ℝ)) =
      if slowNumerator K n = b then 1 else 0 := by
  dsimp only
  have h := slow_identity K q hq u n
  simp_rw [h]
  exact equality_cutoff q hq E hzero hsupp (slowNumerator K n) b

/-- The residue class catalog has exactly P^d elements. -/
noncomputable def phaseResidues (d P : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Ico (0:ℤ) (P:ℤ))

theorem residue_catalog {d P : ℕ} (hP : 0 < P) (n : Fin d → ℤ) :
    (fun i => n i % (P:ℤ)) ∈ phaseResidues d P := by
  classical
  have hP' : (0:ℤ) < P := by exact_mod_cast hP
  unfold phaseResidues
  rw [Fintype.mem_piFinset]
  intro i
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hP'.ne', Int.emod_lt_of_pos _ hP'⟩

theorem phase_residue_card (d P : ℕ) : (phaseResidues d P).card = P^d := by
  classical
  unfold phaseResidues
  rw [Fintype.card_piFinset]
  simp

/-- The original support box is exactly the preimage of a residue box
inside each lattice class. -/
theorem residue_reindex {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i < P)
    (u : Fin d → ℝ) (R : ℝ) (f : (Fin d → ℤ) → ℂ) :
    (∑ n ∈ residueBox P a u R, f (fun i => a i+P*n i)) =
      ∑ n ∈ (latticeBox u R).filter (fun n => (fun i => n i % P) = a), f n := by
  classical
  apply Finset.sum_bij (fun n _ i => a i+P*n i)
  · intro n hn
    refine Finset.mem_filter.mpr ⟨(mem_lattice_box _ _ _).mpr ((mem_residue_box P hP a u R n).mp hn),?_⟩
    funext i
    change (a i + P*n i) % P = a i
    rw [mul_comm P, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (ha i).1 (ha i).2]
  · intro n _ m _ he
    funext i
    have hh := congrFun he i
    exact mul_left_cancel₀ hP.ne' (add_left_cancel hh)
  · intro n hn
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp hn
    let m := fun i => n i / P
    have hm : (fun i => a i+P*m i) = n := by
      funext i
      have hi := congrFun ha' i
      dsimp [m]
      rw [← hi]
      exact Int.emod_add_mul_ediv _ _
    refine ⟨m,(mem_residue_box P hP a u R m).mpr ?_,hm⟩
    intro i
    rw [congrFun hm i]
    exact (mem_lattice_box _ _ _).mp hu i
  · intro n _; rfl

/-- Insert the exact equality selector, and regroup all active original
lattice points into finitely many slow and residue classes. No
positivity, cancellation, or injectivity of the Fourier frequencies is
assumed. -/
theorem finite_assembly {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (L : Finset I) (S : Finset A) (T : Finset B) (slow : I → A) (res : I → B)
    (f : I → ℂ) (hS : ∀ n ∈ L, f n ≠ 0 → slow n ∈ S)
    (hT : ∀ n ∈ L, f n ≠ 0 → res n ∈ T) :
    ∑ n ∈ L, f n =
      ∑ b ∈ S, ∑ a ∈ T, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0 := by
  classical
  -- Move the lattice sum past both family sums explicitly.
  have he : (∑ b ∈ S, ∑ a ∈ T, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0) =
      ∑ n ∈ L, ∑ a ∈ T, ∑ b ∈ S, if slow n=b ∧ res n=a then f n else 0 := by
    calc
      _ = ∑ a ∈ T, ∑ b ∈ S, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0 := Finset.sum_comm
      _ = ∑ a ∈ T, ∑ n ∈ L, ∑ b ∈ S, if slow n=b ∧ res n=a then f n else 0 := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Use an explicitly oriented family/lattice exchange to avoid relying
  -- on the simplifier choosing a sum order.
  symm
  rw [he]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hz : f n = 0
  · simp [hz]
  · rw [Finset.sum_eq_single_of_mem (res n) (hT n hn hz)]
    · simp only [and_true]
      rw [Finset.sum_eq_single_of_mem (slow n) (hS n hn hz)]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
    · intro a _ hne; simp [Ne.symm hne]

/-- Restored rational frequency evaluation in the original horizontal
variable, including the slow-variable modes. -/
theorem frequency_evaluation {d : ℕ} (Ps : Fin d → Fin d → ℝ)
    (p ell : Fin d → ℤ) (P0 P1 : ℝ) (u σ : Fin d → ℝ) :
    (∑ i, σ i*u i) + (∑ i, (p i:ℝ)*matVec Ps u i/P1) +
      (∑ i, (ell i:ℝ)*u i/P0) =
    ∑ j, (σ j + (∑ i, Ps i j*(p i:ℝ))/P1+(ell j:ℝ)/P0)*u j := by
  unfold matVec
  have h : (∑ i, (p i:ℝ)*(∑ j, Ps i j*u j)/P1) =
      ∑ j, ((∑ i, Ps i j*(p i:ℝ))/P1)*u j := by
    simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem frequency_height_bound {d : ℕ} (n ell A B P1 P0 : ℤ)
    (b p : Fin d → ℤ) (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (hn : |(n:ℝ)| ≤ H) (hA : |(A:ℝ)| ≤ H) (hB : |(B:ℝ)| ≤ H)
    (h0 : |(P0:ℝ)| ≤ H) (h1 : |(P1:ℝ)| ≤ H)
    (hb : ∀ j, |(b j:ℝ)| ≤ H) (hp : ∀ j, |(p j:ℝ)| ≤ T) (he : |(ell:ℝ)| ≤ T) :
    |((n*B*P1*P0+(∑ j, b j*p j)*A*P0+ell*A*B*P1:ℤ):ℝ)| ≤
      ((d:ℝ)+2)*H^4*T := by
  have hH0 : 0 ≤ H := by linarith
  have hT0 : 0 ≤ T := by linarith
  push_cast
  have hs : |∑ j : Fin d, (b j:ℝ)*(p j:ℝ)| ≤ (d:ℝ)*H*T := by
    calc
      _ ≤ ∑ j : Fin d, |(b j:ℝ)*(p j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, H*T := by
        apply Finset.sum_le_sum; intro j _; rw [abs_mul]
        exact mul_le_mul (hb j) (hp j) (abs_nonneg _) hH0
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hfirst : |(n:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)| ≤ H^4 := by
    simp only [abs_mul]
    calc
      _ ≤ H*H*H*H := mul_le_mul (mul_le_mul (mul_le_mul hn hB (abs_nonneg _) hH0) h1 (abs_nonneg _) (by positivity)) h0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmid : |(∑ j : Fin d, (b j:ℝ)*(p j:ℝ))*(A:ℝ)*(P0:ℝ)| ≤ (d:ℝ)*H^3*T := by
    simp only [abs_mul]
    calc
      _ ≤ (d:ℝ)*H*T*H*H := mul_le_mul (mul_le_mul hs hA (abs_nonneg _) (by positivity)) h0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlast : |(ell:ℝ)*(A:ℝ)*(B:ℝ)*(P1:ℝ)| ≤ H^3*T := by
    simp only [abs_mul]
    calc
      _ ≤ T*H*H*H := mul_le_mul (mul_le_mul (mul_le_mul he hA (abs_nonneg _) hT0) hB (abs_nonneg _) (by positivity)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hHT : H^3 ≤ H^4 := by rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg hH0 3) (sub_nonneg.mpr hH)]
  have hTT : H^4 ≤ H^4*T := by nlinarith [mul_nonneg (pow_nonneg hH0 4) (sub_nonneg.mpr hT)]
  have hm := mul_le_mul_of_nonneg_right hHT hT0
  have hd := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have hh := abs_add_le ((n:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)) ((∑ j : Fin d, (b j:ℝ)*(p j:ℝ))*(A:ℝ)*(P0:ℝ))
  apply (abs_add_le _ _).trans
  nlinarith

theorem zero_chart (lam β y : ℝ) (χ : (Fin 0 → ℝ) → ℂ) :
    quadraticChartPhase (lam*y^2+β*y) * (∑' n : Fin 0 → ℤ, horizontalTerm (fun _ _ => 0) χ 0 n) =
      χ 0 * quadraticChartPhase (lam*y^2+β*y) := by
  haveI : Unique (Fin 0 → ℤ) := ⟨⟨0⟩,fun f => Subsingleton.elim _ _⟩
  have e : ∀ v w : Fin 0 → ℝ, χ v = χ w := fun v w => congrArg χ (Subsingleton.elim v w)
  simp [horizontalTerm,phase_zero,mul_comm]
  rw [mul_comm]
  exact congrArg (· * _) (e _ _)

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Exact finite-to-infinite residue-family assembly of the selected
slow lattice terms, with the support box centered at the u. The coefficient f can contain the original chart's
phase. -/
theorem residue_assembly {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (K : Fin d → Fin d → ℤ) (u : Fin d → ℝ) (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (f : (Fin d → ℤ) → ℂ)
    (hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R) :
    (∑' n, f n) =
      ∑ b ∈ latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ phaseResidues d P,
          ∑' m : Fin d → ℤ, if slowNumerator K (fun i => a i+(P:ℤ)*m i)=b
            then f (fun i => a i+(P:ℤ)*m i) else 0 := by
  classical
  let L := latticeBox u R
  let C := latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R))
  let T := phaseResidues d P
  have hP' : (0:ℤ) < P := by exact_mod_cast hP
  have hfinite : (∑' n, f n) = ∑ n ∈ L, f n := by
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    exact hn ((mem_lattice_box u R n).mpr (hf n hz))
  rw [hfinite]
  calc
    _ = ∑ b ∈ C, ∑ a ∈ T, ∑ n ∈ L,
          if slowNumerator K n=b ∧ (fun i => n i%(P:ℤ))=a then f n else 0 :=
      finite_assembly L C T (slowNumerator K) (fun n i => n i%(P:ℤ)) f
        (fun n _ hn => slow_catalog K q hq u n B R S hB hR hS hK hs (hf n hn))
        (fun n _ _ => residue_catalog hP n)
    _ = _ := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a ha
      let g := fun n => if slowNumerator K n=b then f n else 0
      have ha' : ∀ i, 0 ≤ a i ∧ a i < (P:ℤ) := by
        unfold T phaseResidues at ha
        rw [Fintype.mem_piFinset] at ha
        exact fun i => Finset.mem_Ico.mp (ha i)
      have hfilter : (∑ n ∈ L, if slowNumerator K n=b ∧ (fun i => n i%(P:ℤ))=a then f n else 0) =
          ∑ n ∈ L.filter (fun n => (fun i => n i%(P:ℤ))=a), g n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _
        by_cases h1 : slowNumerator K n=b <;> by_cases h2 : (fun i => n i%(P:ℤ))=a <;> simp [g,h1,h2]
      rw [hfilter, ← residue_reindex (P:ℤ) hP' a ha' u R g]
      symm
      apply tsum_eq_sum
      intro m hm
      by_contra hz
      apply hm
      apply (mem_residue_box (P:ℤ) hP' a u R m).mpr
      apply hf
      intro hf0
      exact hz (by simp [g,hf0])

/-- Two ordinary quadratic atoms separated simultaneously into the
same remaining slots. -/
theorem two_pure_phases (i j a b x t lam μ β γ : ℝ) (hab : a ≠ b) :
    quadraticChartPhase (lam*(x+i*t)^2+β*(x+i*t)) * quadraticChartPhase (μ*(x+j*t)^2+γ*(x+j*t)) =
      quadraticChartPhase ((-(i-b)/(b-a)*lam-(j-b)/(b-a)*μ)*(x+a*t)^2+
        (β*(b-i)/(b-a)+γ*(b-j)/(b-a))*(x+a*t)) *
      quadraticChartPhase ((-(a-i)/(b-a)*lam-(a-j)/(b-a)*μ)*(x+b*t)^2+
        (β*(i-a)/(b-a)+γ*(j-a)/(b-a))*(x+b*t)) *
      quadraticChartPhase ((lam*(i-a)*(i-b)+μ*(j-a)*(j-b))*t^2) := by
  rw [← phase_add, ← phase_add, ← phase_add]
  congr 1
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- Coefficient mass for the paired finite separated expansions. This preserves absolute mass even when mode
frequencies collide. -/
theorem pair_mass {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (e : J → ℂ) :
    (∑ i ∈ s, ∑ j ∈ t, ‖c i*e j‖) =
      (∑ i ∈ s, ‖c i‖)*(∑ j ∈ t, ‖e j‖) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  simp only [norm_mul]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-!
1: restore the lattice phases and assemble the
finite residue families.
-/

section MatrixPhase
variable {d : ℕ}

def phaseSym (C : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (C i j+C j i)/2

def phaseSkew (C : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (C i j-C j i)/2

theorem bilin_add_left (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    skewBilinear C (u+v) w = skewBilinear C u w+skewBilinear C v w := by
  unfold skewBilinear
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem bilin_add_right (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    skewBilinear C u (v+w) = skewBilinear C u v+skewBilinear C u w := by
  unfold skewBilinear
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bilin_sub_right (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    skewBilinear C u (v-w) = skewBilinear C u v-skewBilinear C u w := by
  unfold skewBilinear
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bilin_sub_left (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    skewBilinear C (u-v) w = skewBilinear C u w-skewBilinear C v w := by
  unfold skewBilinear
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem sym_swap (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    skewBilinear (phaseSym C) u v = skewBilinear (phaseSym C) v u := by
  unfold skewBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold phaseSym
  ring

theorem skew_swap (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    skewBilinear (phaseSkew C) u v = -skewBilinear (phaseSkew C) v u := by
  unfold skewBilinear
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  unfold phaseSkew
  ring

theorem skew_diag (C : Fin d → Fin d → ℝ) (u : Fin d → ℝ) :
    skewBilinear (phaseSkew C) u u = 0 := by
  linarith [skew_swap C u u]

theorem sym_skew (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    skewBilinear C u v = skewBilinear (phaseSym C) u v + skewBilinear (phaseSkew C) u v := by
  unfold skewBilinear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  unfold phaseSym phaseSkew
  ring

theorem matrix_phase (C : Fin d → Fin d → ℝ) (u n uf us nf ns : Fin d → ℝ)
    (hu : u=uf+us) (hn : n=nf+ns)
    (hiso : skewBilinear (phaseSkew C) uf nf = 0) :
    skewBilinear C u (u-n) =
      skewBilinear (phaseSym C) u u/2 + skewBilinear (phaseSkew C) uf us -
      skewBilinear (phaseSkew C) uf ns +
      skewBilinear (phaseSym C) (u-n) (u-n)/2 +
      skewBilinear (phaseSkew C) us (u-n) - skewBilinear (phaseSym C) n n/2 := by
  have hs : skewBilinear (phaseSym C) u (u-n) =
      (skewBilinear (phaseSym C) u u + skewBilinear (phaseSym C) (u-n) (u-n) -
        skewBilinear (phaseSym C) n n)/2 := by
    simp only [bilin_sub_left,bilin_sub_right]
    rw [sym_swap C n u]
    ring
  have ha : skewBilinear (phaseSkew C) u (u-n) =
      skewBilinear (phaseSkew C) uf us - skewBilinear (phaseSkew C) uf ns +
        skewBilinear (phaseSkew C) us (u-n) := by
    have hfast : skewBilinear (phaseSkew C) uf (u-n) =
        skewBilinear (phaseSkew C) uf us - skewBilinear (phaseSkew C) uf ns := by
      rw [hu,hn,bilin_sub_right,bilin_add_right,bilin_add_right,
        skew_diag,hiso]
      ring
    calc
      _ = skewBilinear (phaseSkew C) (uf+us) (u-n) := by
        exact congrArg (fun v => skewBilinear (phaseSkew C) v (u-n)) hu
      _ = _ := by rw [bilin_add_left,hfast]
  rw [sym_skew,hs,ha]
  ring

/-- The residue term really is constant modulo integers on the even
lattice period used in the manuscript. -/
theorem residue_phase (Cs : Fin d → Fin d → ℝ)
    (K : Fin d → Fin d → ℤ) (P : ℕ) (a m : Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*Cs i j) :
    quadraticChartPhase (-skewBilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2) =
    quadraticChartPhase (-skewBilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2) := by
  obtain ⟨z,hz⟩ := residue_quadratic Cs K P a m hK
  have hdiff : skewBilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2 -
      skewBilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2 = (z:ℝ) := by
    unfold skewBilinear
    push_cast
    exact hz
  rw [show -skewBilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2 =
      -skewBilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2-(z:ℝ) by linarith]
  exact phase_period _ _

end MatrixPhase

theorem restore_term {d : ℕ} (C : Fin d → Fin d → ℝ)
    (u n uf us nf ns : Fin d → ℝ) (base residue : ℝ)
    (hu : u=uf+us) (hn : n=nf+ns)
    (hiso : skewBilinear (phaseSkew C) uf nf = 0)
    (hres : quadraticChartPhase (-skewBilinear (phaseSym C) n n/2) = quadraticChartPhase residue) :
    quadraticChartPhase (base+skewBilinear C u (u-n)) =
      quadraticChartPhase (base+skewBilinear (phaseSym C) u u/2+skewBilinear (phaseSkew C) uf us) *
      quadraticChartPhase (-skewBilinear (phaseSkew C) uf ns) *
      quadraticChartPhase residue *
      quadraticChartPhase (skewBilinear (phaseSym C) (u-n) (u-n)/2+skewBilinear (phaseSkew C) us (u-n)) := by
  rw [matrix_phase C u n uf us nf ns hu hn hiso]
  rw [← hres]
  rw [← phase_add, ← phase_add, ← phase_add]
  congr 1
  ring

/-- Original lattice sum after regrouping the selected terms and
restoring the phase of each family. -/
theorem global_restore {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (K : Fin d → Fin d → ℤ) (u : Fin d → ℝ) (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (f : (Fin d → ℤ) → ℂ) (hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R)
    (outer : ℂ) (factor : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (F : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hrestore : ∀ b a m : Fin d → ℤ,
      (if slowNumerator K (fun i => a i+(P:ℤ)*m i)=b then f (fun i => a i+(P:ℤ)*m i) else 0) =
      outer*factor b a*F b (matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        (fun i => u i-((a i+(P:ℤ)*m i:ℤ):ℝ))) :
    (∑' n, f n) = outer *
      ∑ b ∈ latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ phaseResidues d P, factor b a *
          phasePeriodization (P:ℤ) a (F b) (matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u) u := by
  rw [residue_assembly hP hq K u R B S hR hB hS hK hs f hf]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  unfold phasePeriodization
  rw [← mul_assoc, ← tsum_mul_left]
  exact tsum_congr (hrestore b a)

/-- Quantitative count of the residue and slow families. -/
theorem family_count {d P q : ℕ} (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ((latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R))).card:ℝ) *
      ((phaseResidues d P).card:ℝ) ≤
      (2*(q:ℝ)*(S+(d:ℝ)*B*R)+1)^d*(P:ℝ)^d := by
  rw [phase_residue_card, Nat.cast_pow]
  have h := lattice_box_card (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)) (by positivity)
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P:ℝ)^d)
  have he : 2*((q:ℝ)*(S+(d:ℝ)*B*R))+1 = 2*(q:ℝ)*(S+(d:ℝ)*B*R)+1 := by ring
  rw [← he]
  exact h'

/-- A finite sum of convergent Fourier expansions, with every
unimodular restored phase absorbed into the modes. -/
theorem finite_fourier_assembly {I J : Type*} (s : Finset I)
    (a : I → J → ℂ) (phase : I → J → ℂ) (outer : I → ℂ) (F : I → ℂ)
    (h : ∀ i ∈ s, (∑' j, a i j*phase i j)=F i) :
    (∑ i ∈ s, outer i*F i) = ∑ i ∈ s, ∑' j, outer i*(a i j*phase i j) := by
  apply Finset.sum_congr rfl; intro i hi
  rw [tsum_mul_left,h i hi]

/-- Uniform coefficient envelope over finite families, with
no injectivity assumption on restored frequency keys. -/
theorem pool_finite {I J K : Type*} [DecidableEq K]
    (s : Finset I) (t : Finset J) (keys : Finset K) (key : I → J → K)
    (b : I → J → ℝ) (M : ℝ)
    (hkey : ∀ i ∈ s, ∀ j ∈ t, key i j ∈ keys)
    (h : ∀ i ∈ s, ∑ j ∈ t, b i j ≤ M) :
    ∑ k ∈ keys, ∑ i ∈ s, ∑ j ∈ t, (if key i j=k then b i j else 0) ≤ (s.card:ℝ)*M := by
  classical
  have he : (∑ k ∈ keys, ∑ i ∈ s, ∑ j ∈ t, if key i j=k then b i j else 0) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ keys, if key i j=k then b i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    exact Finset.sum_comm
  rw [he]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, b i j := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.sum_eq_single_of_mem (key i j) (hkey i hi j hj)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Positive-dimensional horizontal phase separation: sum the exact
coordinate identities over the chart matrix. -/
theorem matrix_separation {d : ℕ} (C : Fin d → Fin d → ℝ)
    (θ w v ki kb : Fin d → ℝ) (i a b x t : ℝ) (hab : a ≠ b) :
    skewBilinear C (fun j => θ j*(x+i*t)) (fun j => w j+(i-a)*v j+ki j) +
      (i-b)/(b-a)*skewBilinear C (fun j => θ j*(x+a*t)) w +
      (a-i)/(b-a)*skewBilinear C (fun j => θ j*(x+b*t)) (fun j => w j+(b-a)*v j+kb j) =
      (i-a)*(i-b)*skewBilinear C (fun j => θ j*t) v +
      skewBilinear C (fun j => θ j*(x+i*t)) ki +
      (a-i)/(b-a)*skewBilinear C (fun j => θ j*(x+b*t)) kb := by
  unfold skewBilinear
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  have h := horizontal_separation i a b x t (θ j*C j k) (w k) (v k) 0 (kb k) (ki k) hab
  simp only [add_zero,mul_zero] at h
  convert h using 1 <;> ring

/-- The integer lift discrepancy is bounded uniformly in the original
horizontal frequency and the real progression coordinates. -/
theorem lift_bound (j a : ℤ) (dj da dt : ℝ) (k : ℤ)
    (Rj Ra Rt : ℝ) (hj : |dj| ≤ Rj) (ha : |da| ≤ Ra) (ht : |dt| ≤ Rt)
    (hk : (k:ℝ)=dj-da-((j-a:ℤ):ℝ)*dt) :
    |(k:ℝ)| ≤ Rj+Ra+|((j-a:ℤ):ℝ)| *Rt := by
  rw [hk]
  calc
    _ ≤ |dj-da|+|((j-a:ℤ):ℝ)*dt| := compat_abs_sub_le _ _
    _ ≤ (|dj|+|da|)+|((j-a:ℤ):ℝ)| *|dt| := by rw [abs_mul]; exact add_le_add_left (compat_abs_sub_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hj ha) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

theorem linear_phase (a b x t p q : ℝ) (hab : a ≠ b) :
    quadraticChartPhase (p*x+q*t) = quadraticChartPhase (((b*p-q)/(b-a))*(x+a*t))*
      quadraticChartPhase (((q-a*p)/(b-a))*(x+b*t)) := by
  rw [← phase_add, ← linear_separation a b x t p q hab]

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Identify the matrix action on integral coordinates with the
slow numerator. -/
theorem slow_eval {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (n : Fin d → ℤ) :
    matVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ)) =
      fun i => (slowNumerator K n i:ℝ)/(q:ℝ) := by
  funext i
  unfold matVec slowNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Concrete assembly of the chart on the slow box. The
remaining structural premise is isotropy of the fast projection. -/
theorem phase_restore {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (C : Fin d → Fin d → ℝ) (K L : Fin d → Fin d → ℤ)
    (hL : ∀ i j, (L i j:ℝ) = (P:ℝ)*phaseSym C i j)
    (u : Fin d → ℝ) (base R B S : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (χ η E : (Fin d → ℝ) → ℂ)
    (hχ : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R)
    (hE0 : E 0 = 1)
    (hE : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (hη : η (matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u) = 1)
    (hiso : ∀ n : Fin d → ℤ,
      skewBilinear (phaseSkew C)
        (u-matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        ((fun i => (n i:ℝ))-matVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ))) = 0) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    let s := matVec Ps u
    let uf := u-s
    let outer := quadraticChartPhase (base+skewBilinear (phaseSym C) u u/2+skewBilinear (phaseSkew C) uf s)
    (∑' n : Fin d → ℤ, χ (u-(fun i => (n i:ℝ))) *
      quadraticChartPhase (base+skewBilinear C u (u-(fun i => (n i:ℝ))))) =
      outer * ∑ b ∈ latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ phaseResidues d (2*P),
          (quadraticChartPhase (-skewBilinear (phaseSkew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
            quadraticChartPhase (-skewBilinear (phaseSym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)) *
          phasePeriodization ((2*P:ℕ):ℤ) a
            (chartAmplitude (phaseSym C) (phaseSkew C) Ps (fun i => (b i:ℝ)/(q:ℝ)) χ η E) s u := by
  dsimp only
  let Ps : Fin d → Fin d → ℝ := fun i j => (K i j:ℝ)/(q:ℝ)
  let s := matVec Ps u
  let uf := u-s
  let f : (Fin d → ℤ) → ℂ := fun n => χ (u-(fun i => (n i:ℝ))) *
      quadraticChartPhase (base+skewBilinear C u (u-(fun i => (n i:ℝ))))
  let outer := quadraticChartPhase (base+skewBilinear (phaseSym C) u u/2+skewBilinear (phaseSkew C) uf s)
  let factor : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun b a =>
    quadraticChartPhase (-skewBilinear (phaseSkew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
      quadraticChartPhase (-skewBilinear (phaseSym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)
  let F := fun b : Fin d → ℤ => chartAmplitude (phaseSym C) (phaseSkew C) Ps
    (fun i => (b i:ℝ)/(q:ℝ)) χ η E
  have hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R := by
    intro n hn i
    apply hχ _ _ i
    intro hz
    have hz' : χ (u - fun i => (n i:ℝ)) = 0 := hz
    exact hn (by simp [f,hz'])
  apply global_restore (P:=2*P) (by omega) hq K u R B S hR hB hS hK hs f hf outer factor F
  intro b a m
  let n : Fin d → ℤ := fun i => a i+((2*P:ℕ):ℤ)*m i
  let nr : Fin d → ℝ := fun i => (n i:ℝ)
  let ns := matVec Ps nr
  let nf := nr-ns
  have hsel := slow_selector_matrix K q hq E hE0 hE u n b
  dsimp only at hsel
  have hselector : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) =
      if slowNumerator K n=b then 1 else 0 := hsel
  change (if slowNumerator K n=b then f n else 0) = outer*factor b a*F b s (u-nr)
  by_cases hnb : slowNumerator K n=b
  · rw [if_pos hnb]
    have hns : ns = fun i => (b i:ℝ)/(q:ℝ) := by
      dsimp [ns,Ps,nr]
      rw [slow_eval,hnb]
    have hres : quadraticChartPhase (-skewBilinear (phaseSym C) nr nr/2) =
      quadraticChartPhase (-skewBilinear (phaseSym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2) := by
      simpa [nr,n,Nat.cast_mul] using residue_phase (phaseSym C) L P a m hL
    have hphase := restore_term C u nr uf s nf ns base
      (-skewBilinear (phaseSym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)
      (by simp [uf]) (by simp [nf]) (hiso n) hres
    rw [hns] at hphase
    have hη' : η s = 1 := hη
    have hsel' : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) = 1 := by
      simpa [hnb] using hselector
    dsimp only [f, F, chartAmplitude, outer, factor]
    simp only [Pi.sub_apply] at hphase hsel' ⊢
    rw [hη', hsel',hphase]
    simp only [one_mul,mul_one]
    unfold skewBilinear
    rw [show (fun i : Fin d => (n i:ℝ)) = nr from rfl]
    simp only [Pi.sub_apply]
    ring
  · rw [if_neg hnb]
    have hz : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) = 0 := by
      simpa [hnb] using hselector
    dsimp only [F,chartAmplitude]
    simp only [Pi.sub_apply]
    rw [hz]
    simp

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- The discrepancy catalog for the two lifted progression coordinates
is a finite integer box, independent of x,t and θ. -/
theorem lift_catalog {d : ℕ} (θ : Fin d → ℝ) (x t : ℝ)
    (j a : ℤ) (mj ma mt : Fin d → ℤ) (Rj Ra Rt : ℝ)
    (hj : ∀ i, |θ i*(x+(j:ℝ)*t)-(mj i:ℝ)| ≤ Rj)
    (ha : ∀ i, |θ i*(x+(a:ℝ)*t)-(ma i:ℝ)| ≤ Ra)
    (ht : ∀ i, |θ i*t-(mt i:ℝ)| ≤ Rt) :
    (fun i => ma i-mj i+(j-a)*mt i) ∈
      latticeBox (0 : Fin d → ℝ) (Rj+Ra+|((j-a:ℤ):ℝ)| *Rt) := by
  apply (mem_lattice_box _ _ _).mpr
  intro i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  exact lift_bound j a _ _ _ _ Rj Ra Rt (hj i) (ha i) (ht i)
    ((progression_lift θ x t j a mj ma mt i).symm)

theorem selector_sum {d : ℕ} (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ)
    (hk : k ∈ K) (E : (Fin d → ℝ) → ℂ) (hE0 : E 0 = 1)
    (hE : ∀ w, (∃ i, (1:ℝ)/3 ≤ |w i|) → E w = 0)
    (f : (Fin d → ℤ) → ℂ) :
    ∑ b ∈ K, E (fun i => (k i:ℝ)-(b i:ℝ))*f b = f k := by
  classical
  have he (b : Fin d → ℤ) : E (fun i => (k i:ℝ)-(b i:ℝ)) = if k=b then 1 else 0 := by
    simpa using equality_cutoff 1 (by decide) E hE0 (by simpa using hE) k b
  calc
    _ = E (fun i => (k i:ℝ)-(k i:ℝ))*f k := by
      apply Finset.sum_eq_single_of_mem k hk
      intro b _ hne
      rw [he,if_neg (Ne.symm hne),zero_mul]
    _ = _ := by rw [he,if_pos rfl,one_mul]

/-- The phase associated with a Fourier index in a separated amplitude
is a product of three independent factors. -/
theorem fourier_factor {d : ℕ} (p q r : Fin d → ℤ)
    (a b c : Fin d → ℝ) (P : ℝ) :
    quadraticChartPhase ((∑ j, (p j:ℝ)*a j/P)+(∑ j, (q j:ℝ)*b j/P)+(∑ j, (r j:ℝ)*c j/P)) =
      quadraticChartPhase (∑ j, (p j:ℝ)*a j/P)*quadraticChartPhase (∑ j, (q j:ℝ)*b j/P)*
      quadraticChartPhase (∑ j, (r j:ℝ)*c j/P) := by
  rw [phase_add,phase_add]

/-- Product of independent finite lattice sums, the final reordering
used after a single Fourier term has split into three factors. -/
theorem three_lattice_sums {I J K : Type*}
    (s : Finset I) (t : Finset J) (u : Finset K)
    (A : I → ℂ) (B : J → ℂ) (C : K → ℂ) :
    (∑ i ∈ s, A i)*(∑ j ∈ t, B j)*(∑ k ∈ u, C k) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, A i*B j*C k := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum t B (A i),Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]

/-- Pure linear modulation in the single-scale kernel (Lemma 4.6). There is no bound on γ; only the curvature
needs a quantitative bound. -/
theorem kernel_linear_split (ya yb a b γ : ℝ) (hab : a ≠ b) :
    quadraticChartPhase (γ*(yb-ya)/(b-a)) =
      quadraticChartPhase (-γ*ya/(b-a))*quadraticChartPhase (γ*yb/(b-a)) := by
  rw [← phase_add]
  congr 1
  ring

/-- Uniform error after restoring bounded multipliers. This is the
pointwise error estimate for the separated approximation of Lemma 4.6. -/
theorem bounded_multiplier_error (A B z w : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (h : ‖z-w‖ ≤ ε) :
    ‖A*B*z-A*B*w‖ ≤ ε := by
  rw [← mul_sub, norm_mul, norm_mul]
  have hab : ‖A‖*‖B‖ ≤ 1 := by
    simpa using mul_le_mul hA hB (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  calc
    _ ≤ (‖A‖*‖B‖)*ε := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hab hε

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-!
One fixed Fourier family per residue, chosen before the
point of evaluation.
-/
theorem global_chart_fourier {d D P q : ℕ} (l r : Fin d → Fin (D+1))
    (hP : 0 < P) (hq : 0 < q) (P1 : ℤ) (hP1 : 0 < P1)
    (C : Fin d → Fin d → ℝ) (K L : Fin d → Fin d → ℤ)
    (hL : ∀ i j, (L i j:ℝ) = (P:ℝ)*phaseSym C i j)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |phaseSym C i j| ≤ M) (hCa : ∀ i j, |phaseSkew C i j| ≤ M)
    (hPs : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ M)
    (hperiod0 : (((2*P:ℕ):ℤ):ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (R0 R1 S : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hS : 0 ≤ S)
    (hSM : S ≤ R1) (hRM0 : R0 ≤ M) (hRM1 : R1 ≤ M)
    (hsmall : 2*R1 < (P1:ℝ))
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ R1)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R0)
    (hηone : ∀ y, (∀ i, |y i| ≤ S) → η y = 1)
    (hE0 : E 0 = 1) (hEcut : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (X : (Fin d → ℝ) → Fin (D+1) → ℝ)
    (hXl : ∀ u i, (P1:ℝ)*X u (l i) = matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i)
    (hXr : ∀ u i, (((2*P:ℕ):ℤ):ℝ)*X u (r i) = u i)
    (hiso : ∀ u : Fin d → ℝ, ∀ n : Fin d → ℤ,
      skewBilinear (phaseSkew C)
        (u-matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        ((fun i => (n i:ℝ))-matVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ))) = 0) :
    let P0 := ((2*P:ℕ):ℤ)
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    let lat := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let B := phaseBudget d g H M
    let Kq := fun k : ℕ => (5:ℝ)^(D+1)*(lat*B 0+lat*B (D+1+k)*2^(D+1+k))
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ) → C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ b a k n, ∑ v : PhaseShell (D+1) n, ‖UnitAddTorus.mFourierCoeff (f b a) v.1‖ ≤ Kq k/((2:ℝ)^n)^k) ∧
      (∀ b a, Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff (f b a) v‖)) ∧
      (∀ b a, (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff (f b a) v‖) ≤ 2*Kq 1) ∧
      (∀ u : Fin d → ℝ, ∀ base : ℝ, (∀ i, |matVec Ps u i| ≤ S) →
        let s := matVec Ps u
        let uf := u-s
        (∑' n : Fin d → ℤ, χ (u-(fun i => (n i:ℝ))) *
          quadraticChartPhase (base+skewBilinear C u (u-(fun i => (n i:ℝ))))) =
          quadraticChartPhase (base+skewBilinear (phaseSym C) u u/2+skewBilinear (phaseSkew C) uf s) *
          ∑ b ∈ latticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*M*R0)),
            ∑ a ∈ phaseResidues d (2*P),
              (quadraticChartPhase (-skewBilinear (phaseSkew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
                quadraticChartPhase (-skewBilinear (phaseSym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)) *
              (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff (f b a) v *
                ∏ j, quadraticChartPhase ((v j:ℝ)*X u j))) := by
  dsimp only
  have hP0 : (0:ℤ) < ((2*P:ℕ):ℤ) := by exact_mod_cast (show 0 < 2*P by omega)
  have hfamily := fun (b a : Fin d → ℤ) =>
    chart_fourier l r ((2*P:ℕ):ℤ) P1 hP0 hP1 a
      (phaseSym C) (phaseSkew C) (fun i j => (K i j:ℝ)/(q:ℝ))
      (fun i => (b i:ℝ)/(q:ℝ)) χ η E H M hH hM g hχ hη hE hχG hηG hEG
      hCs hCa hPs hperiod0 hperiod1 R0 R1 hR0 hR1 hRM0 hRM1 hsupp hwsupp
  choose f hf using hfamily
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro b a k n; exact (hf b a).2.1 k n
  · intro b a; exact (hf b a).2.2.1
  · intro b a; exact (hf b a).2.2.2.1
  · intro u base hu
    rw [phase_restore hP hq C K L hL u base R0 M S hR0 (by linarith) hS
      χ η E hwsupp hE0 hEcut hPs hu (hηone _ hu) (hiso u)]
    congr 1
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    congr 1
    have hs : ∀ i, |(P1:ℝ)*X u (l i)| ≤ R1 := by
      intro i; rw [hXl]; exact (hu i).trans hSM
    have hrec := (hf b a).2.2.2.2.2 (X u) hsmall hs
    have hslow : (fun i => (P1:ℝ)*X u (l i)) = matVec (fun i j => (K i j:ℝ)/(q:ℝ)) u := by
      funext i; exact hXl u i
    have hfast : (fun i => (((2*P:ℕ):ℤ):ℝ)*X u (r i)) = u := by
      funext i; exact hXr u i
    rw [hslow,hfast] at hrec
    exact hrec.symm

/-- Uniform shell mass over a finite set of projections/residue families. No collisions are discarded: every term
is counted once before pooling. -/
theorem family_shell_mass {I : Type*} (s : Finset I) (D n k : ℕ)
    (c : I → (Fin D → ℤ) → ℂ) (K : ℝ)
    (h : ∀ i ∈ s, ∑ v : PhaseShell D n, ‖c i v.1‖ ≤ K/((2:ℝ)^n)^k) :
    ∑ i ∈ s, ∑ v : PhaseShell D n, ‖c i v.1‖ ≤ (s.card:ℝ)*K/((2:ℝ)^n)^k := by
  calc
    _ ≤ ∑ _i ∈ s, K/((2:ℝ)^n)^k := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]; ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- Uniform approximation of the whole restored family: torus
Fourier coefficients, arbitrary pullback and all unimodular phases. This composes individual tail estimates
before taking a supremum. -/
theorem family_truncation {I d X : Type*} [Fintype d]
    (s : Finset I) (F : I → C(UnitAddTorus d, ℂ)) (t : Finset (d → ℤ))
    (u : X → UnitAddTorus d) (w : I → X → ℂ) (x : X) (ε : ℝ)
    (hs : ∀ i ∈ s, Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff (F i) n‖))
    (hw : ∀ i ∈ s, ‖w i x‖ ≤ 1)
    (ht : ∀ i ∈ s, (∑' n : {n : d → ℤ // n ∉ t}, ‖UnitAddTorus.mFourierCoeff (F i) n.1‖) ≤ ε) :
    ‖(∑ i ∈ s, w i x*F i (u x)) -
      ∑ i ∈ s, w i x*(∑ n ∈ t, UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x))‖ ≤
      (s.card:ℝ)*ε := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖w i x*F i (u x) - w i x*(∑ n ∈ t,
        UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ε := by
      apply Finset.sum_le_sum; intro i hi
      rw [← mul_sub,norm_mul]
      have hb := (chart_pullback_tail (F i) (hs i hi) t u x).trans (ht i hi)
      calc
        _ ≤ 1*‖F i (u x) - ∑ n ∈ t, UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x)‖ :=
          mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)
        _ ≤ ε := by simpa using hb
    _ = _ := by simp [nsmul_eq_mul]

/-- Product error when combining two separated expansions; the bound
uses their original supremum norms and both approximation errors. -/
theorem product_approx (a b A B : ℂ) (ε δ : ℝ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖a-A‖ ≤ ε) (hB : ‖b-B‖ ≤ δ) :
    ‖a*b-A*B‖ ≤ ε+δ+ε*δ := by
  have hA' : ‖A‖ ≤ 1+ε := by
    calc
      _ = ‖a+(A-a)‖ := by congr 1 <;> ring
      _ ≤ ‖a‖+‖A-a‖ := norm_add_le _ _
      _ ≤ 1+ε := add_le_add ha (by simpa only [norm_sub_rev] using hA)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  rw [show a*b-A*B = (a-A)*b+A*(b-B) by ring]
  calc
    _ ≤ ‖(a-A)*b‖+‖A*(b-B)‖ := norm_add_le _ _
    _ = ‖a-A‖*‖b‖+‖A‖*‖b-B‖ := by simp only [norm_mul]
    _ ≤ ε*1+(1+ε)*δ := add_le_add
      (mul_le_mul hA hb (norm_nonneg _) ((norm_nonneg _).trans hA))
      (mul_le_mul hA' hB (norm_nonneg _) (by linarith [(norm_nonneg (a-A)).trans hA]))
    _ = _ := by ring

end TrilinearHilbert

end

/-!
# Inverse transfer

Coordinate algebra and exact interpolation in Lemma 4.9.

## Main declarations

* Results: `nilsequence_chart_phase`, `floor_phase_identity`, `floor_bilinear_identity`, `open_floor_unique`, `floor_selector`, `separated_detection`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

section TwoStep
variable {H Z : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup Z] [Module ℝ Z]

/-- The third unit right difference is exactly the ordinary third
central difference once the horizontal increments are constant. -/
theorem third_right_difference (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (g : ℤ → H × Z) (θ : H) (hθ : ∀ n, (g (n+1)).1-(g n).1 = θ) (n : ℤ) :
    rightDifference B (rightDifference B (rightDifference B g)) n =
      (0, (g (n+1+1+1)).2 - (g (n+1+1)).2 - ((g (n+1+1)).2-(g (n+1)).2) -
        ((g (n+1+1)).2-(g (n+1)).2-((g (n+1)).2-(g n).2))) := by
  rw [right_difference_formula, second_right_difference B g θ hθ (n+1),
    second_right_difference B g θ hθ n]
  apply Prod.ext <;> simp <;> abel

/-- Right multiplication by a horizontal lattice element gives the
exact coordinates used for the nilsequence partition of unity. -/
theorem right_lattice_translation (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (LH : AddSubgroup H) (LZ : AddSubgroup Z)
    (hB : ∀ x ∈ LH, ∀ y ∈ LH, B x y ∈ LZ)
    (z : H) (s : Z) (m : H) (hm : m ∈ LH) :
    (TwoStepCoord.rightCosetSetoid B (TwoStepCoord.integralSubgroup B LH LZ hB)).r
      (⟨z,s⟩ : TwoStepCoord B) (⟨z-m,s-B z m⟩ : TwoStepCoord B) := by
  let a : TwoStepCoord B := ⟨z,s⟩
  let l : TwoStepCoord B := ⟨-m,0⟩
  have hl : l ∈ TwoStepCoord.integralSubgroup B LH LZ hB :=
    ⟨LH.neg_mem hm,LZ.zero_mem⟩
  have he : a*l = (⟨z-m,s-B z m⟩ : TwoStepCoord B) := by
    apply TwoStepCoord.ext <;> simp [a,l,sub_eq_add_neg,map_neg]
  change a⁻¹*(⟨z-m,s-B z m⟩ : TwoStepCoord B) ∈ _
  rw [← he, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hl
end TwoStep

/-- The central Fourier frequency after reducing the horizontal orbit
produces exactly the chart phase of p.24. -/
theorem nilsequence_chart_phase {H : Type*} [AddCommGroup H] [Module ℝ H]
    (C : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (z m : H) (s l : ℝ) :
    s-C z m+l = (s-C z z)+l+C z (z-m) := by
  rw [map_sub]
  ring

/-- Algebra of the enlarged chart on p.25. The sample coordinate m may
be any real number; the support of η will force it to be the floor. -/
theorem floor_phase_identity (lam β K L v m : ℝ) :
    lam*v^2+β*v+v*L-(2*lam+K)*v*(v-m)-(v-m)*L+
      (lam+K)*(v-m)^2-β*(v-m) =
      lam*m^2+β*m+m*(L-K*(v-m)) := by ring

/-- Bilinear form version of the floor identity, without
restricting the horizontal oscillation θ. -/
theorem floor_bilinear_identity {H : Type*} [AddCommGroup H] [Module ℝ H]
    (C : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (θ n : H) (lam β v m : ℝ) :
    lam*v^2+β*v+C (v • θ) (v • θ-n)-(2*lam+C θ θ)*v*(v-m) -
      (v-m)*C θ (v • θ-n)+(lam+C θ θ)*(v-m)^2-β*(v-m) =
      lam*m^2+β*m+C (m • θ) (m • θ-n) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
  ring

/-- There is exactly one possible lattice cell at a noninteger argument. At integer arguments no cell passes the
open support condition. -/
theorem open_floor_unique (v : ℝ) (m : ℤ)
    (h0 : 0 < v-(m:ℝ)) (h1 : v-(m:ℝ) < 1) : m = ⌊v⌋ := by
  apply le_antisymm
  · exact Int.le_floor.mpr (by linarith)
  · have hf : (⌊v⌋:ℝ) ≤ v := Int.floor_le v
    have hlt : (⌊v⌋:ℝ) < (m:ℝ)+1 := by linarith
    have hcast : ⌊v⌋ < m+1 := by exact_mod_cast hlt
    omega

/-- On a finite sum containing the floor, the open-cell cutoff selects
exactly the floor sample. This also holds at integers, where η(0)=0. -/
theorem floor_selector (s : Finset ℤ) (v : ℝ) (η : ℝ → ℂ) (a : ℤ → ℂ)
    (hm : ⌊v⌋ ∈ s) (hsupp : ∀ t, t ≤ 0 ∨ 1 ≤ t → η t = 0) :
    ∑ m ∈ s, η (v-(m:ℝ))*a m = η (v-(⌊v⌋:ℝ))*a ⌊v⌋ := by
  classical
  apply Finset.sum_eq_single_of_mem ⌊v⌋ hm
  intro m _ hne
  have hz : η (v-(m:ℝ)) = 0 := by
    apply hsupp
    by_contra h
    push_neg at h
    exact hne (open_floor_unique v m h.1 h.2)
  rw [hz,zero_mul]

/-- Quantitative last step of the local detection lemma: if the surviving
separated form exceeds a threshold, one first moment is large. -/
theorem separated_detection {I : Type*} (s : Finset I)
    (c a b : I → ℂ) (D δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ D) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1)
    (hlarge : D*δ < ‖∑ i ∈ s, c i*(a i*b i)‖) :
    ∃ i ∈ s, δ < ‖a i‖ := by
  obtain ⟨i,hi,h⟩ := weighted_witness s c (fun i => a i*b i) D δ hδ hc hlarge
  rw [norm_mul] at h
  refine ⟨i,hi,?_⟩
  have hle := mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg (a i))
  simpa only [mul_one] using h.trans_le hle

end TrilinearHilbert

end

/-!
# The interface of the inverse theorem with uniform constants

The complexity bounds of the witness do not depend on the function.

## Main declarations

* Definitions: `inverseBudget`, `UniformInverseInput`.
* Results: `uniform_lss_to_legacy`.
-/

namespace TrilinearHilbert

noncomputable def inverseBudget (C : ℝ) (p : ℕ) (δ : ℝ) : ℝ :=
  C*(1+Real.log (1/δ))^p

def UniformInverseInput : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ (L : ℕ) [NeZero (16*L)] (f : Fin L → ℂ) (δ : ℝ),
      0 < L → 0 < δ → δ ≤ 1 → (∀ n, ‖f n‖ ≤ 1) →
      δ^8 ≤ intervalCubeRatio L f →
      ∃ w : ExternalInverseWitness L f δ,
        (w.dimension:ℝ) ≤ inverseBudget C p δ ∧
        w.complexity ≤ Real.exp (inverseBudget C p δ) ∧
        w.lipschitzNorm ≤ Real.exp (inverseBudget C p δ) ∧
        w.epsilon⁻¹ ≤ Real.exp (inverseBudget C p δ) ∧
        (∀ x, ‖w.F x‖ ≤ Real.exp (inverseBudget C p δ))

/-- The stronger, uniformly quantified input implies the old interface. No assertion that either inverse-theorem
input holds is made. -/
theorem uniform_lss_to_legacy (h : UniformInverseInput) : ExternalInverseInput := by
  obtain ⟨C,p,hC,h⟩ := h
  intro L inst f δ hL hδ hδ1 hf hu
  obtain ⟨w,_⟩ := h L f δ hL hδ hδ1 hf hu
  exact ⟨w⟩

end TrilinearHilbert
