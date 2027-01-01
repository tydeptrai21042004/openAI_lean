/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section02.OuterReduction
import TrilinearHilbert.Section04.Lemma4_11
import TrilinearHilbert.Section04.Theorem4_7
import TrilinearHilbert.Section05.Lemma5_5
import TrilinearHilbert.Section05.Summation

/-!
# Section 10.4: the base expansion implies Theorem 1.1

## Contents

1. Actual absorption bridge
2. The base expansion implies Theorem 1.1
3. Chronological cutoff
-/

/-!
# Actual absorption bridge

Section 10.4: integrate the exact local sum with the cutoff and
accuracy-series argument. The starting log is chosen before N, the tree, and the input functions. No
unconditional Theorem 1.1 is claimed.

## Main declarations

* Definitions: `realLocalSum`, `CutoffData`, `BaseExpansionEstimate`.
* Results: `real_local_sum_eq`, `cutoff_residual_absorb`, `normalized_of_expansion`, `main_of_base_expansion`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators ENNReal

/-- Real representation of the original (nonnegative) length-weighted sum. -/
def realLocalSum (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖fourLinearLocalForm (L.scale I.1) (w I) f‖

theorem real_local_sum_eq (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ) :
    ENNReal.ofReal (realLocalSum L S w f) = localFormSum L S w f := by
  unfold realLocalSum localFormSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _))]
  apply Finset.sum_congr rfl
  intro I _
  rw [ENNReal.ofReal_mul (L.scale_pos I.1).le]

/-- Data of the true base expansion on a single normalized tree, after
summing the bounded number of patterns and segment/restart families. -/
structure CutoffData (A c θ k B initial CN R L : ℝ) where
  tuples : ℕ → Finset ℕ
  cost : ℕ → ℕ → ℝ
  remainder : ℕ → ℝ
  count : ∀ j, ((tuples j).card : ℝ) ≤ B*((j:ℝ)+12)
  tuple_bound : ∀ j i, i ∈ tuples j →
    cost j i ≤ Real.exp (-c*(accuracyTailAccuracy A k j)^θ)*(1+CN)*R
  cutoff_bound : ∀ n, L ≤ initial*R + (∑ j ∈ Finset.range n, ∑ i ∈ tuples j, cost j i) + remainder n
  residual_limit : Filter.Tendsto remainder Filter.atTop (nhds 0)

/-- Limit passage on a fixed finite tree. This version takes no limit of
C_N and needs neither uniform convergence across trees nor a uniform
bound on the total number of terms. -/
theorem cutoff_residual_absorb (A c θ k B initial CN R L ε : ℝ)
    (hB : 0 ≤ B) (hCN : 0 ≤ CN) (hR : 0 ≤ R)
    (data : CutoffData A c θ k B initial CN R L)
    (hs : Summable (fun j : ℕ => ((j:ℝ)+12)*Real.exp (-c*(accuracyTailAccuracy A k j)^θ)))
    (ht : (∑' j : ℕ, ((j:ℝ)+12)*Real.exp (-c*(accuracyTailAccuracy A k j)^θ)) ≤ ε) :
    L ≤ (initial+B*ε+B*ε*CN)*R := by
  have hcut (n : ℕ) := tuple_cutoff_bound data.tuples data.cost
    (fun j => Real.exp (-c*(accuracyTailAccuracy A k j)^θ)) B CN R ε 12 n hB hCN hR
    (fun _ => (Real.exp_pos _).le) data.count data.tuple_bound hs ht
  have hb (n : ℕ) : L-data.remainder n ≤ (initial+B*ε+B*ε*CN)*R := by
    have h := data.cutoff_bound n
    linarith [hcut n]
  have hl : Filter.Tendsto (fun n => L-data.remainder n) Filter.atTop (nhds L) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub data.residual_limit)
  exact le_of_tendsto hl (Filter.Eventually.of_forall hb)

/-- Precise remaining Section 5–10 construction on the normalized
rooted trees. Constants A,c,θ,B,K are fixed before the initial log and
all data, while the finite leading-level cost is allowed to depend on k. -/
def BaseExpansionEstimate (c0 C0 q A c θ B K : ℝ) : Prop :=
  ∀ k : ℝ, K ≤ k → 1 ≤ k → ∃ initial : ℝ, 0 ≤ initial ∧
    ∀ (N : ℕ) (L : GridLattice) (T S : Finset GridCell) (R : GridCell)
      (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
      GridRootedTree L T R → S ⊆ T → CellDepthRange S N →
      (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
      (∀ j, AEStronglyMeasurable (f j) volume) →
      (∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
      Nonempty (CutoffData A c θ k B initial (localFormConstant c0 C0 q N).toReal
        (L.scale R.1) (realLocalSum L S w f))

/-- Proposition 2.3 follows from the expansion construction. The
accuracy start and the leading constant are chosen uniformly in N. The finite-C_N property is taken from the
original Section 2 proof. -/
theorem normalized_of_expansion (c0 C0 q A c θ B K : ℝ)
    (hc0 : 0 < c0) (hq : 2 < q) (hq3 : q < 3) (hA : 2 ≤ A)
    (hc : 0 < c) (hθ : 0 < θ) (hB : 0 < B)
    (hexp : BaseExpansionEstimate c0 C0 q A c θ B K) :
    NormalizedAbsorption c0 C0 := by
  refine ⟨q,hq,hq3,1,by norm_num,?_⟩
  intro b hb _
  obtain ⟨k,hK,hk,hs,ht⟩ := choose_accuracy_start A c θ (b/B) K 12 hA hc hθ
    (div_pos hb hB) (by decide)
  obtain ⟨initial,hi,hdata⟩ := hexp k hK hk
  refine ⟨ENNReal.ofReal (initial+b), ENNReal.ofReal_lt_top, ?_⟩
  intro N L T S R w f htree hsub hd hw hf hn
  obtain ⟨data⟩ := hdata N L T S R w f htree hsub hd hw hf hn
  let CN := localFormConstant c0 C0 q N
  have hfinite : CN ≠ ⊤ := (Native.CN_finite_native c0 C0 q hc0 hq.le N).ne
  have hreal := cutoff_residual_absorb A c θ k B initial CN.toReal
    (L.scale R.1) (realLocalSum L S w f) (b/B) hB.le ENNReal.toReal_nonneg
    (L.scale_pos R.1).le data hs ht
  rw [show B*(b/B)=b by field_simp [hB.ne']] at hreal
  have hh := ENNReal.ofReal_le_ofReal hreal
  rw [real_local_sum_eq, ENNReal.ofReal_mul (by positivity : 0 ≤ initial+b+b*CN.toReal),
    ENNReal.ofReal_add (add_nonneg hi hb.le) (mul_nonneg hb.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hb.le, ENNReal.ofReal_toReal hfinite] at hh
  exact hh

/-- Final conditional composition with both implications of Lemma
2.4, including the concrete continuous principal-value reconstruction. -/
theorem main_of_base_expansion (q A c θ B K : ℝ)
    (hq : 2 < q) (hq3 : q < 3) (hA : 2 ≤ A) (hc : 0 < c)
    (hθ : 0 < θ) (hB : 0 < B)
    (hexp : BaseExpansionEstimate (1/6) Native.kernelRegularityConstant q A c θ B K) :
    TrilinearHilbertBound :=
  Native.full_main_of_normalized
    (normalized_of_expansion _ _ q A c θ B K (by norm_num) hq hq3 hA hc hθ hB hexp)

end TrilinearHilbert

end

/-!
# The base expansion implies Theorem 1.1

* `Remaining` — the statement which the later parts prove: from Theorem 4.7 (`LengSahSawhney`),
  the base expansion of Sections 4–10 (`BaseExpansionEstimate`) for some admissible constants.
  It is proved by `remaining_of_active` and `num_goal`.
* `theorem_1_1` — `LengSahSawhney → Remaining → TrilinearHilbertBound`, where `TrilinearHilbertBound` is
  Theorem 1.1: the `L³ × L³ × L³ → L¹` bound on Schwartz functions and the unique bounded
  trilinear extension.
* `HI_eq_fourLinear`, `admissible_of_gridCell`, `lemma_4_11_native` — the forms and kernels of the
  `Manuscript` files agree with those of the final reduction, so Lemma 4.11 (first bound) holds
  for the project's own admissible kernels.
-/

namespace TrilinearHilbert.Manuscript

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- **The base expansion, from Theorem 4.7.** -/
def Remaining : Prop :=
  LengSahSawhney → ∃ q A c θ B K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧ 0 < θ ∧ 0 < B ∧
    BaseExpansionEstimate (1 / 6) Native.kernelRegularityConstant q A c θ B K

/-- **Theorem 1.1**, from Theorem 4.7 and the base expansion. -/
theorem theorem_1_1 (hLSS : LengSahSawhney) (h : Remaining) : TrilinearHilbertBound := by
  obtain ⟨q, A, c, θ, B, K, hq, hq3, hA, hc, hθ, hB, hexp⟩ := h hLSS
  exact main_of_base_expansion q A c θ B K hq hq3 hA hc hθ hB hexp

/-! ### The local forms and kernels agree -/

theorem HI_eq_fourLinear (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z = fourLinearLocalForm r w z := by
  have e : (((r ^ 2)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ ^ 2 := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  unfold LocalForm.HI fourLinearLocalForm
  rw [e]
  rfl

theorem iter_two (f : ℝ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  show iteratedDeriv (0 + 1 + 1) f = deriv (deriv f)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]

theorem Dxx_eq {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ (2 : ℕ) W) (x t : ℝ) :
    VonNeumann.Dxx W (x, t) = iteratedDeriv 2 (fun u => W (u, t)) x := by
  have h1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have h2 : Differentiable ℝ (VonNeumann.dir (1, 0) W) :=
    (VonNeumann.dir_smooth (k := 1) hW (1, 0)).differentiable (by norm_num)
  have e1 : deriv (fun u => W (u, t)) = fun u => VonNeumann.dir (1, 0) W (u, t) :=
    funext fun u => (VonNeumann.deriv_x h1 u t).deriv
  rw [iter_two, e1]
  exact (VonNeumann.deriv_x h2 x t).deriv.symm

theorem Dtt_eq {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ (2 : ℕ) W) (x t : ℝ) :
    VonNeumann.Dtt W (x, t) = iteratedDeriv 2 (fun s => W (x, s)) t := by
  have h1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have h2 : Differentiable ℝ (VonNeumann.dir (0, 1) W) :=
    (VonNeumann.dir_smooth (k := 1) hW (0, 1)).differentiable (by norm_num)
  have e1 : deriv (fun s => W (x, s)) = fun s => VonNeumann.dir (0, 1) W (x, s) :=
    funext fun s => (VonNeumann.deriv_t h1 x s).deriv
  rw [iter_two, e1]
  exact (VonNeumann.deriv_t h2 x t).deriv.symm

/-- `(C₀(n+2))^{C₀(n+2)}` is increasing in `n`; the value at `n = 4` bounds the ones used. -/
def kernelBound (C0 : ℝ) : ℝ := (C0 * 6) ^ (C0 * 6)

theorem kernelBound_mono {C0 s : ℝ} (hC : 1 ≤ C0) (h2 : 2 ≤ s) (h6 : s ≤ 6) :
    (C0 * s) ^ (C0 * s) ≤ kernelBound C0 := by
  have h1 : 1 ≤ C0 * s := by nlinarith
  have hle : C0 * s ≤ C0 * 6 := mul_le_mul_of_nonneg_left h6 (by linarith)
  exact (Real.rpow_le_rpow (by linarith) hle (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hle)

/-- **An admissible kernel of the final reduction satisfies the hypotheses of Lemma 4.11.** -/
theorem admissible_of_gridCell {L : GridLattice} {I : GridCell} {c0 C0 : ℝ} (hc0 : 0 < c0)
    (hC : 1 ≤ C0) {w : ℝ → ℝ → ℂ} (h : AdmissibleKernel L I c0 C0 w) :
    VonNeumann.Admissible (cellLeft L I) (L.scale I.1) (kernelBound C0) w := by
  obtain ⟨hs, hsupp, -, hder⟩ := h
  set r := L.scale I.1 with hr
  have hr0 : 0 < r := L.scale_pos I.1
  have hW4 : ContDiff ℝ (4 : ℕ) fun p : ℝ × ℝ => w p.1 p.2 := hs 4
  have hW2 : ContDiff ℝ (2 : ℕ) fun p : ℝ × ℝ => w p.1 p.2 := hs 2
  have hWxx : ContDiff ℝ (2 : ℕ) (VonNeumann.Dxx fun p : ℝ × ℝ => w p.1 p.2) :=
    VonNeumann.dir_smooth (k := 2) (VonNeumann.dir_smooth (k := 3) hW4 (1, 0)) (1, 0)
  -- `r^n |∂ⁿ w| ≤ D` from condition (3)
  have scale : ∀ (n : ℕ) {y D : ℝ}, y ≤ r⁻¹ ^ n * D → r ^ n * y ≤ D := by
    intro n y D hy
    calc r ^ n * y ≤ r ^ n * (r⁻¹ ^ n * D) := mul_le_mul_of_nonneg_left hy (pow_nonneg hr0.le n)
      _ = D := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, one_mul]
  have bd : ∀ (a b : ℕ) (x t : ℝ), a + b ≤ 4 →
      r ^ (a + b) * ‖kernelPartial a b w x t‖ ≤ kernelBound C0 := by
    intro a b x t hab
    have hcast : (a : ℝ) + (b : ℝ) ≤ 4 := by exact_mod_cast hab
    have h0 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by positivity
    exact (scale (a + b) (hder a b x t)).trans
      (kernelBound_mono hC (by linarith) (by linarith))
  refine ⟨by exact_mod_cast hW4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t hne j
    obtain ⟨h1, h2⟩ := hsupp x t hne j
    have hm : 0 < c0 * r := mul_pos hc0 hr0
    unfold progressionCoordinate at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨x, t⟩
    have h1 := bd 0 0 x t (by norm_num)
    have e : kernelPartial 0 0 w x t = w x t := by
      unfold kernelPartial
      simp only [iteratedDeriv_zero]
    rw [e] at h1
    simpa using h1
  · rintro ⟨x, t⟩
    have h1 := bd 2 0 x t (by norm_num)
    have e : kernelPartial 2 0 w x t = VonNeumann.Dxx (fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      unfold kernelPartial
      rw [iteratedDeriv_zero, Dxx_eq hW2]
    rw [e] at h1
    exact h1
  · rintro ⟨x, t⟩
    have h1 := bd 0 2 x t (by norm_num)
    have e : kernelPartial 0 2 w x t = VonNeumann.Dtt (fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      unfold kernelPartial
      simp only [iteratedDeriv_zero]
      rw [Dtt_eq hW2]
    rw [e] at h1
    exact h1
  · rintro ⟨x, t⟩
    have h1 := bd 2 2 x t (by norm_num)
    have e : kernelPartial 2 2 w x t =
        VonNeumann.Dtt (VonNeumann.Dxx fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      rw [Dtt_eq hWxx]
      unfold kernelPartial
      congr 1
      funext s
      exact (Dxx_eq hW2 x s).symm
    rw [e] at h1
    exact h1

/-- **Lemma 4.11, first bound, for the project's own forms and admissible kernels.** -/
theorem lemma_4_11_native [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    {L : GridLattice} {I : GridCell} {c0 C0 : ℝ} (hc0 : 0 < c0) (hC : 1 ≤ C0)
    {w : ℝ → ℝ → ℂ} (hw : AdmissibleKernel L I c0 C0 w)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ cellInterval L I → z (σ 0) x = 0)
    (hg0 : ∀ x, x ∉ cellInterval L I → z (σ 1) x = 0)
    (hR2 : eLpNorm (VonNeumann.nrm (cellLeft L I) (L.scale I.1) (z (σ 0))) 2
      (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (VonNeumann.nrm (cellLeft L I) (L.scale I.1) (z (σ 1))) 2
      (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖fourLinearLocalForm (L.scale I.1) w z‖ₑ ≤
      256 * (ENNReal.ofReal (VonNeumann.Cq ^ 2 * kernelBound C0) *
        (eLpNorm (VonNeumann.nrm (cellLeft L I) (L.scale I.1) (z (σ 0))) 2
            (volume.restrict (Ico 0 1)) *
          Cube.unorm AddCircle.haarAddCircle
            (Cube.ext16 (VonNeumann.nrm (cellLeft L I) (L.scale I.1) (z (σ 1)))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  rw [← HI_eq_fourLinear]
  exact VonNeumann.lemma_4_11_first (L.scale_pos I.1) (admissible_of_gridCell hc0 hC hw) σ z hz
    hR0 hg0 hR2 hg2 hMb hMc hb1 hc1

end

end TrilinearHilbert.Manuscript

/-!
# Chronological cutoff

## Main declarations

* Definitions: `tupleIntegral`, `residualIntegral`, `tupleCost`, `remainderCost`, `terminalResidual`, `terminalOne` and others.
* Results: `terminal_residual_coordinate`, `terminal_integrand_five`, `terminal_integral_five`, `terminal_cost_bound`, `terminal_cost_tendsto`, `chronological_cutoff_cutoff`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

def tupleIntegral (L : GridLattice) (w : GridCell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ)
    (I : GridCell) (t u : ℕ) : ℂ :=
  ((L.scale I.1 : ℝ) : ℂ)⁻¹^2 *
    ∫ z : ℝ × ℝ, physicalPair (w I) f slot (d I) t u z

def residualIntegral (L : GridLattice) (w : GridCell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ)
    (I : GridCell) (n : ℕ) : ℂ :=
  ((L.scale I.1 : ℝ) : ℂ)⁻¹^2 *
    ∫ z : ℝ × ℝ, physicalRemainder (w I) f slot (d I) n z

def tupleCost (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (t u : ℕ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖tupleIntegral L w f slot d I t u‖

def remainderCost (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (n : ℕ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖residualIntegral L w f slot d I n‖

/-- The terminal integrand is integrable as soon as the original form and
all finite chronological pair terms are integrable. No separate terminal
integrability assumption is required. -/
theorem remainder_integrable (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ)
    (hi : Integrable (Native.localIntegrand w f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ t < n, ∀ u < t, Integrable (physicalPair w f slot d t u)
      (volume : Measure (ℝ × ℝ))) :
    Integrable (physicalRemainder w f slot d n) (volume : Measure (ℝ × ℝ)) := by
  have hs : Integrable (fun z : ℝ × ℝ => ∑ t ∈ Finset.range n,
      ∑ u ∈ Finset.range t, physicalPair w f slot d t u z) volume :=
    integrable_finsetSum _ (fun t ht => integrable_finsetSum _ (fun u hu =>
      hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu)))
  have he : physicalRemainder w f slot d n =
      fun z => Native.localIntegrand w f z - ∑ t ∈ Finset.range n,
        ∑ u ∈ Finset.range t, physicalPair w f slot d t u z := by
    funext z
    rw [local_integrand_expansion w f slot d n z]
    ring
  rw [he]
  exact hi.sub hs

/-- The terminal physical residual at each role, using its own progression
coordinate. -/
def terminalResidual (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (n : ℕ) (j : Fin 4) (y : ℝ) : ℂ :=
  chronologicalExpansionResidual (fun a => f a y) slot (fun u => d u y) n j

/-- The terminal one-fit input: the full cumulative fit in slot i, and
terminal residuals in the other three slots. -/
def terminalOne (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (n : ℕ) (i : Fin 4) : Fin 4 → ℝ → ℂ :=
  fun j y => if j = i then f j y - terminalResidual f slot d n j y
    else terminalResidual f slot d n j y

/-- The residual computation at each progression coordinate agrees with
the chronological residual evaluated on the two-dimensional progression. -/
theorem terminal_residual_coordinate (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ) (j : Fin 4) (x t : ℝ) :
    chronologicalExpansionResidual (fun a => f a (progressionCoordinate x t a)) slot
      (fun u => d u (progressionCoordinate x t (slot u))) n j =
      terminalResidual f slot d n j (progressionCoordinate x t j) := by
  unfold terminalResidual
  rw [residual_eq, residual_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : j = slot u
  · simp [h]
  · simp [h]

/-- The terminal integrand is the all-residual integrand plus four actual
one-fit integrands, independent of the chronological cutoff length. -/
theorem terminal_integrand_five (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ) (z : ℝ × ℝ) :
    physicalRemainder w f slot d n z =
      Native.localIntegrand w (terminalResidual f slot d n) z +
        ∑ i : Fin 4, Native.localIntegrand w (terminalOne f slot d n i) z := by
  classical
  unfold physicalRemainder
  rw [remainder_four_slots, mul_add, Finset.mul_sum]
  congr 1
  · simp only [Native.localIntegrand, Fin.prod_univ_four, chronologicalExpansionProduct,
      terminal_residual_coordinate]
  · apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> simp [Native.localIntegrand, Fin.prod_univ_four, chronologicalExpansionOne,
      chronologicalExpansionProduct, terminalOne, terminal_residual_coordinate]

/-- Exact five-term Bochner-integral decomposition. The individual five
terms must be integrable: cancellation of their sum alone is insufficient. -/
theorem terminal_integral_five (L : GridLattice) (I : GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (n : ℕ)
    (h0 : Integrable (Native.localIntegrand (w I)
      (terminalResidual f slot (d I) n)) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (terminalOne f slot (d I) n i)) (volume : Measure (ℝ × ℝ))) :
    residualIntegral L w f slot d I n =
      fourLinearLocalForm (L.scale I.1) (w I) (terminalResidual f slot (d I) n) +
        ∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (terminalOne f slot (d I) n i) := by
  unfold residualIntegral
  rw [show physicalRemainder (w I) f slot (d I) n =
    (fun z => Native.localIntegrand (w I) (terminalResidual f slot (d I) n) z +
      ∑ i : Fin 4, Native.localIntegrand (w I) (terminalOne f slot (d I) n i) z) from
        funext (terminal_integrand_five (w I) f slot (d I) n)]
  rw [integral_add h0 (integrable_finsetSum _ (fun i _ => h1 i)),
    integral_finsetSum _ (fun i _ => h1 i), mul_add, Finset.mul_sum,
    Native.local_fubini _ _ _ h0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Native.local_fubini _ _ _ (h1 i)).symm

/-- A fixed finite tree needs only smallness of the five terminal forms. -/
theorem terminal_cost_bound (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (n : ℕ) (e : ℝ)
    (h0 : ∀ I ∈ S, Integrable (Native.localIntegrand (w I)
      (terminalResidual f slot (d I) n)) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ I ∈ S, ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (terminalOne f slot (d I) n i)) (volume : Measure (ℝ × ℝ)))
    (hsmall0 : ∀ I ∈ S, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (terminalResidual f slot (d I) n)‖ ≤ e)
    (hsmall1 : ∀ I ∈ S, ∀ i : Fin 4, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (terminalOne f slot (d I) n i)‖ ≤ e) :
    remainderCost L S w f slot d n ≤ 5*e*(∑ I ∈ S, L.scale I.1) := by
  unfold remainderCost
  calc
    _ ≤ ∑ I ∈ S, L.scale I.1 * (5*e) := by
      apply Finset.sum_le_sum
      intro I hI
      apply mul_le_mul_of_nonneg_left _ (L.scale_pos I.1).le
      rw [terminal_integral_five L I w f slot d n (h0 I hI) (h1 I hI)]
      refine (norm_add_le _ _).trans ?_
      have hs : ‖∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (terminalOne f slot (d I) n i)‖ ≤ ∑ _i : Fin 4, e :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hsmall1 I hI i))
      have hs' : ‖∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (terminalOne f slot (d I) n i)‖ ≤ 4*e := by simpa using hs
      linarith [hsmall0 I hI]
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro I _; ring

/-- Smallness of the five forms on each fixed finite tree suffices for the
terminal convergence premise of the absorption proof. No uniform bound
on the sum of all cell lengths is needed for this limit. -/
theorem terminal_cost_tendsto (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (h0 : ∀ n, ∀ I ∈ S, Integrable (Native.localIntegrand (w I)
      (terminalResidual f slot (d I) (12+n))) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ n, ∀ I ∈ S, ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (terminalOne f slot (d I) (12+n) i)) (volume : Measure (ℝ × ℝ)))
    (hs0 : ∀ n, ∀ I ∈ S, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (terminalResidual f slot (d I) (12+n))‖ ≤ e n)
    (hs1 : ∀ n, ∀ I ∈ S, ∀ i : Fin 4, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (terminalOne f slot (d I) (12+n) i)‖ ≤ e n) :
    Filter.Tendsto (fun n => remainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0) := by
  have hl : ∀ n : ℕ, 0 ≤ remainderCost L S w f slot d (12+n) := by
    intro n
    unfold remainderCost
    exact Finset.sum_nonneg (fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _))
  have hu : ∀ n : ℕ, remainderCost L S w f slot d (12+n) ≤
      5*e n*(∑ I ∈ S, L.scale I.1) := fun n =>
    terminal_cost_bound L S w f slot d (12+n) (e n) (h0 n) (h1 n) (hs0 n) (hs1 n)
  have ht : Filter.Tendsto (fun n => 5*e n*(∑ I ∈ S, L.scale I.1)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (5 : ℝ)) Filter.atTop (nhds 5)).mul he).mul
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ∑ I ∈ S, L.scale I.1)
        Filter.atTop (nhds (∑ I ∈ S, L.scale I.1)))
  exact squeeze_zero hl hu ht

/-- The triangular cutoff inequality for the original normalized local
sum follows from Fubini, the exact chronological identity and triangle
inequalities. No abstract cutoff-bound premise is used. -/
theorem chronological_cutoff_cutoff (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ) (n : ℕ)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t < n, ∀ u < t, Integrable (physicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ))) :
    realLocalSum L S w f ≤ remainderCost L S w f slot d n +
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, tupleCost L S w f slot d t u := by
  classical
  have hlocal (I : GridCell) (hI : I ∈ S) :
      ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ ≤
        ‖residualIntegral L w f slot d I n‖ +
        ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, ‖tupleIntegral L w f slot d I t u‖ := by
    have he := local_form_expansion (L.scale I.1) (w I) f slot (d I) n
      (hi I hI) (remainder_integrable (w I) f slot (d I) n (hi I hI) (hp I hI)) (hp I hI)
    simp only [mul_add, Finset.mul_sum] at he
    change fourLinearLocalForm (L.scale I.1) (w I) f =
      residualIntegral L w f slot d I n +
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, tupleIntegral L w f slot d I t u at he
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add_right
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun t _ => norm_sum_le _ _)
  unfold realLocalSum remainderCost tupleCost
  calc
    _ ≤ ∑ I ∈ S, L.scale I.1 * (‖residualIntegral L w f slot d I n‖ +
        ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, ‖tupleIntegral L w f slot d I t u‖) :=
      Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_left (hlocal I hI) (L.scale_pos I.1).le)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.sum_comm

def cutoff_data (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ)
    (A c θ k initial CN R : ℝ)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t u, u < t → Integrable (physicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ)))
    (hfirst : (∑ t ∈ Finset.range 12, ∑ u ∈ Finset.range t, tupleCost L S w f slot d t u) ≤ initial*R)
    (hlater : ∀ j u : ℕ, u < j+12 → tupleCost L S w f slot d (j+12) u ≤
      Real.exp (-c*(accuracyTailAccuracy A k j)^θ)*(1+CN)*R)
    (hlim : Filter.Tendsto (fun n => remainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0)) :
    CutoffData A c θ k 1 initial CN R (realLocalSum L S w f) := by
  refine {
    tuples := (fun j => Finset.range (j+12))
    cost := (fun j u => tupleCost L S w f slot d (j+12) u)
    remainder := (fun n => remainderCost L S w f slot d (12+n))
    count := ?_
    tuple_bound := ?_
    cutoff_bound := ?_
    residual_limit := hlim }
  · intro j
    simp [Nat.cast_add]
  · intro j u hu
    exact hlater j u (Finset.mem_range.mp hu)
  · intro n
    have h := chronological_cutoff_cutoff L S w f slot d (12+n) hi
      (fun I hI t _ u hu => hp I hI t u hu)
    rw [Finset.sum_range_add] at h
    have he : (∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (12+j),
        tupleCost L S w f slot d (12+j) u) =
        ∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (j+12),
          tupleCost L S w f slot d (j+12) u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm 12 j]
    rw [he] at h
    linarith

end TrilinearHilbert

end
