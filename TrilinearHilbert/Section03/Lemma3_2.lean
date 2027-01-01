/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section03.CompressionStages
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section03.Lemma3_1_and_3_3
import TrilinearHilbert.Section05.Summation

/-!
# Lemma 3.2: private columns, and the stopping rule

## Contents

1. Lemma 3.2: columns with private coordinates
2. Private refit
3. Scalar moment
4. Lemma 3.2: assembly
5. Lemma 3.4: the stopping rule for the averages
6. Stopping budget
-/

/-!
# Lemma 3.2: columns with private coordinates

Synthesis of finitely many columns on a normalized cell, with the Hilbert norm on the private coordinates.

## Main declarations

* Definitions: `l2Norm`, `privateColumnsSynthesis`, `privateColumnsPairing`.
* Results: `l2_sq`, `synthesis_energy`, `complex_column_bounds`, `synthesis_injective`, `private_columns_pairing_bound`, `complex_refit_bound`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

def l2Norm {I : Type*} [Fintype I] (z : I → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖z i‖^2)

theorem l2_nonneg {I : Type*} [Fintype I] (z : I → ℂ) : 0 ≤ l2Norm z :=
  Real.sqrt_nonneg _

theorem l2_sq {I : Type*} [Fintype I] (z : I → ℂ) :
    (l2Norm z)^2 = ∑ i, ‖z i‖^2 := by
  unfold l2Norm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Physical coordinate followed by the distinct private coordinates. -/
def privateColumnsSynthesis {n : ℕ} (φ : Fin n → ℂ) (a : Fin n → ℝ) (c : Fin n → ℂ) :
    Fin (n+1) → ℂ :=
  Fin.cases (∑ i, c i * φ i) (fun i => (a i : ℂ) * c i)

theorem synthesis_energy {n : ℕ} (φ : Fin n → ℂ) (a : Fin n → ℝ)
    (c : Fin n → ℂ) :
    (l2Norm (privateColumnsSynthesis φ a c))^2 =
      ‖∑ i, c i * φ i‖^2 + ∑ i, (a i)^2 * ‖c i‖^2 := by
  rw [l2_sq, Fin.sum_univ_succ]
  simp only [privateColumnsSynthesis, Fin.cases_zero, Fin.cases_succ, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Two-sided coefficient bounds, allowing arbitrary complex coefficients
and physical columns. The amplitude a is sqrt(epsilon) in the paper. -/
theorem complex_column_bounds {n : ℕ} (φ : Fin n → ℂ)
    (a : Fin n → ℝ) (c : Fin n → ℂ) (D : ℝ)
    (hD : 0 < D) (hn : (n:ℝ) ≤ D) (ha : ∀ i, 1/D ≤ a i)
    (hcol : ∀ i, ‖φ i‖^2 + (a i)^2 ≤ D^2) :
    (l2Norm c)^2/D^2 ≤ (l2Norm (privateColumnsSynthesis φ a c))^2 ∧
    l2Norm (privateColumnsSynthesis φ a c) ≤ D*Real.sqrt D*l2Norm c := by
  have hc := l2_sq c
  have he := synthesis_energy φ a c
  have hp : ‖∑ i, c i * φ i‖^2 ≤ (∑ i, ‖c i‖^2)*(∑ i, ‖φ i‖^2) := by
    simpa only [smul_eq_mul] using complex_vector_cs c φ
  have hpriv := private_energy_finite_upper a (fun i => ‖c i‖)
  simp only [mul_pow] at hpriv
  have hcolsum : (∑ i, (‖φ i‖^2 + (a i)^2)) ≤ D^3 := by
    calc
      _ ≤ ∑ _i : Fin n, D^2 := Finset.sum_le_sum (fun i _ => hcol i)
      _ = (n:ℝ)*D^2 := by simp
      _ ≤ D^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg D)]
  have hC : 0 ≤ ∑ i, ‖c i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hupper : (l2Norm (privateColumnsSynthesis φ a c))^2 ≤ D^3*(l2Norm c)^2 := by
    rw [he, hc]
    calc
      _ ≤ (∑ i, ‖c i‖^2)*(∑ i, ‖φ i‖^2) +
          (∑ i, ‖c i‖^2)*(∑ i, (a i)^2) := add_le_add hp hpriv
      _ = (∑ i, ‖c i‖^2)*(∑ i, (‖φ i‖^2+(a i)^2)) := by
        rw [Finset.sum_add_distrib]; ring
      _ ≤ (∑ i, ‖c i‖^2)*D^3 := mul_le_mul_of_nonneg_left hcolsum hC
      _ = _ := by ring
  constructor
  · rw [hc, he]
    have hl := private_energy_lower_bound a (fun i => ‖c i‖) D hD ha
    simp only [mul_pow] at hl
    have hEq : (∑ i, (‖c i‖/D)^2) = (∑ i, ‖c i‖^2)/D^2 := by
      simp only [div_pow, Finset.sum_div]
    rw [hEq] at hl
    linarith [sq_nonneg ‖∑ i, c i * φ i‖]
  · apply (sq_le_sq₀ (l2_nonneg _) (mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg D)) (l2_nonneg c))).mp
    calc
      _ ≤ D^3*(l2Norm c)^2 := hupper
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hD.le]; ring

/-- Coefficient uniqueness without any assumptions on physical phases. -/
theorem synthesis_injective {n : ℕ} (φ : Fin n → ℂ) (a : Fin n → ℝ)
    (ha : ∀ i, a i ≠ 0) : Function.Injective (privateColumnsSynthesis φ a) := by
  intro c d h
  funext i
  have hi := congrFun h i.succ
  simp only [privateColumnsSynthesis, Fin.cases_succ] at hi
  have hne : (a i : ℂ) ≠ 0 := by exact_mod_cast ha i
  exact mul_left_cancel₀ hne hi

/-- Real part of the complex Hilbert inner product, linear in the first
argument before taking real parts. -/
def privateColumnsPairing {I : Type*} [Fintype I] (z w : I → ℂ) : ℝ :=
  ∑ i, (z i * star (w i)).re

theorem private_columns_pairing_bound {I : Type*} [Fintype I] (z w : I → ℂ) :
    privateColumnsPairing z w ≤ l2Norm z * l2Norm w := by
  have hcs := finite_row_cauchy_schwarz (fun i => ‖z i‖) (fun i => ‖w i‖)
  have hs : 0 ≤ ∑ i, ‖z i‖*‖w i‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hprod : 0 ≤ l2Norm z * l2Norm w :=
    mul_nonneg (l2_nonneg _) (l2_nonneg _)
  have hbound : (∑ i, ‖z i‖*‖w i‖) ≤ l2Norm z * l2Norm w := by
    apply (sq_le_sq₀ hs hprod).mp
    rw [mul_pow, l2_sq, l2_sq]
    exact hcs
  apply le_trans _ hbound
  unfold privateColumnsPairing
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖z i * star (w i)‖ := Complex.re_le_norm _
    _ = _ := by simp [norm_mul]

/-- D^5 bound from the *complex coordinate* moment identity. No coefficient coercivity, synthesis bound, or
pointwise Cauchy–Schwarz
is passed as a hypothesis. -/
theorem complex_refit_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (c : Fin n → ℂ)
    (z : Ω → Fin (n+1) → ℂ) (D : ℝ)
    (hD : 0 < D) (hn : (n:ℝ) ≤ D) (ha : ∀ i, 1/D ≤ a i)
    (hcol : ∀ x i, ‖φ x i‖^2+(a i)^2 ≤ D^2)
    (hf : Integrable (fun x => l2Norm (z x)) μ)
    (hg : Integrable (fun x => (l2Norm (privateColumnsSynthesis (φ x) a c))^2) μ)
    (hfg : Integrable (fun x => l2Norm (z x)*l2Norm (privateColumnsSynthesis (φ x) a c)) μ)
    (hp : Integrable (fun x => privateColumnsPairing (z x) (privateColumnsSynthesis (φ x) a c)) μ)
    (hmoment : (∫ x, (l2Norm (privateColumnsSynthesis (φ x) a c))^2 ∂μ) =
      ∫ x, privateColumnsPairing (z x) (privateColumnsSynthesis (φ x) a c) ∂μ) :
    ∀ x, l2Norm (privateColumnsSynthesis (φ x) a c) ≤ D^5*(∫ y, l2Norm (z y) ∂μ) := by
  apply refit_bound μ (fun x => l2Norm (z x))
    (fun x => l2Norm (privateColumnsSynthesis (φ x) a c)) D (l2Norm c) hD (l2_nonneg c)
  · intro x; exact l2_nonneg _
  · intro x; exact (complex_column_bounds (φ x) a c D hD hn ha (hcol x)).1
  · intro x; exact (complex_column_bounds (φ x) a c D hD hn ha (hcol x)).2
  · exact hf
  · exact hg
  · exact hfg
  · rw [hmoment]
    exact integral_mono hp hfg (fun x => private_columns_pairing_bound _ _)

end TrilinearHilbert

end

/-!
# Private refit

Private-coordinate column synthesis in the complex Euclidean
value space, rather than the sup norm on a raw function type. All equalities
of L² representatives are almost everywhere.

## Main declarations

* Definitions: `ColumnValue`, `privateColumn`.
* Results: `private_synthesis_coords`, `private_pointwise_injective`, `l2_synthesis_injective`, `private_refit_unique`, `private_norm_bounds`, `private_projection_bound`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

abbrev ColumnValue (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def privateColumn {Ω : Type*} {n : ℕ} (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (i : Fin n) (x : Ω) : ColumnValue n :=
  WithLp.toLp 2 (Fin.cases (φ x i) (fun j => if j = i then (a i : ℂ) else 0))

/-- Exact coordinate formula for the synthesis, including the private
component of every selected label. -/
theorem private_synthesis_coords {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (c : Fin n → ℂ) (x : Ω) :
    (∑ i, c i • privateColumn φ a i x).ofLp = privateColumnsSynthesis (φ x) a c := by
  classical
  funext j
  have hp := map_sum (EuclideanSpace.proj (𝕜 := ℂ) j)
    (fun i : Fin n => c i • privateColumn φ a i x) Finset.univ
  simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul] at hp
  change (∑ i, c i • privateColumn φ a i x).ofLp j = _
  rw [hp]
  induction j using Fin.cases with
  | zero =>
      simp [privateColumn, privateColumnsSynthesis]
  | succ k =>
      simp [privateColumn, privateColumnsSynthesis, mul_ite, mul_comm]

/-- Pointwise injectivity follows from the private coordinates. -/
theorem private_pointwise_injective {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (x : Ω) :
    Function.Injective (fun c : Fin n → ℂ => ∑ i, c i • privateColumn φ a i x) := by
  intro c d h
  have h' : (∑ i, c i • privateColumn φ a i x) = ∑ i, d i • privateColumn φ a i x := h
  apply synthesis_injective (φ x) a ha
  rw [← private_synthesis_coords φ a c x, ← private_synthesis_coords φ a d x, h']

/-- A pointwise injective synthesis remains injective in L² on a
probability space. No bound on the size of the original label set is used. -/
theorem l2_synthesis_injective {Ω H ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : ι → Ω → H) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hinj : ∀ x, Function.Injective (fun c : ι → ℂ => ∑ i, c i • φ i x)) :
    Function.Injective (fun c : ι → ℂ => ∑ i, c i • l2Columns μ φ hφ i) := by
  intro c d h
  have he : ∀ᵐ x ∂μ, (∑ i, c i • φ i x) = ∑ i, d i • φ i x := by
    filter_upwards [l2_sum_ae μ φ hφ c, l2_sum_ae μ φ hφ d] with x hc hd
    change (∑ i, c i • l2Columns μ φ hφ i) x = _ at hc
    change (∑ i, d i • l2Columns μ φ hφ i) x = _ at hd
    have h' : (∑ i, c i • l2Columns μ φ hφ i) = ∑ i, d i • l2Columns μ φ hφ i := h
    rw [h'] at hc
    exact hc.symm.trans hd
  have hcd : ∀ᵐ x ∂μ, c = d := he.mono (fun x hx => hinj x hx)
  simpa only [Filter.eventually_const] using hcd

/-- The finite span of the augmented columns has an orthogonal
projection with unique constant coefficients. -/
theorem private_refit_unique {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (hφ : ∀ i, MemLp (privateColumn φ a i) 2 μ) (z : Lp (ColumnValue n) 2 μ) :
    ∃! c : Fin n → ℂ,
      (∑ i, c i • l2Columns μ (privateColumn φ a) hφ i) =
        columnProjection (l2Columns μ (privateColumn φ a) hφ) z := by
  apply projection_unique_coeff
  exact l2_synthesis_injective μ _ hφ (private_pointwise_injective φ a ha)

/-- The original two-sided coefficient inequalities transferred to the
Euclidean value space. -/
theorem private_norm_bounds {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (c : Fin n → ℂ) (D : ℝ)
    (hD : 0 < D) (hn : (n:ℝ) ≤ D) (ha : ∀ i, 1/D ≤ a i)
    (x : Ω) (hcol : ∀ i, ‖φ x i‖^2 + (a i)^2 ≤ D^2) :
    (l2Norm c)^2 / D^2 ≤ ‖∑ i, c i • privateColumn φ a i x‖^2 ∧
    ‖∑ i, c i • privateColumn φ a i x‖ ≤ D*Real.sqrt D*l2Norm c := by
  have hnorm : ‖∑ i, c i • privateColumn φ a i x‖ =
      l2Norm (privateColumnsSynthesis (φ x) a c) := by
    simpa only [EuclideanSpace.norm_eq, private_synthesis_coords, l2Norm]
  rw [hnorm]
  exact complex_column_bounds (φ x) a c D hD hn ha hcol

/-- Normalized L² projection, with the D^5 estimate derived from
its energy identity and the concrete column bounds. The input norm is
integrable (automatic for L² on a probability space); this technical
hypothesis is explicit pending the general normalized-measure bridge. -/
theorem private_projection_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D) (hn : (n:ℝ) ≤ D)
    (ha : ∀ i, 1/D ≤ a i)
    (hcol : ∀ᵐ x ∂μ, ∀ i, ‖φ x i‖^2+(a i)^2 ≤ D^2)
    (hφ : ∀ i, MemLp (privateColumn φ a i) 2 μ)
    (z : Lp (ColumnValue n) 2 μ) (hz : Integrable (fun x => ‖z x‖) μ) :
    ∀ᵐ x ∂μ, ‖columnProjection (l2Columns μ (privateColumn φ a) hφ) z x‖ ≤
      D^5*(∫ y, ‖z y‖ ∂μ) := by
  let Φ := l2Columns μ (privateColumn φ a) hφ
  let g := columnProjection Φ z
  obtain ⟨c, hc⟩ := projection_repr Φ z
  have hre : (fun x => g x) =ᵐ[μ] fun x => ∑ i, c i • privateColumn φ a i x := by
    change (fun x => columnProjection Φ z x) =ᵐ[μ] _
    rw [← hc]
    exact l2_sum_ae μ _ hφ c
  let b := l2Norm c
  let U := D*Real.sqrt D
  let F := ∫ y, ‖z y‖ ∂μ
  let E := ∫ y, ‖g y‖^2 ∂μ
  have hb : 0 ≤ b := l2_nonneg c
  have hU : 0 ≤ U := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hF : 0 ≤ F := integral_nonneg (fun _ => norm_nonneg _)
  have hbounds : ∀ᵐ x ∂μ, b^2/D^2 ≤ ‖g x‖^2 ∧ ‖g x‖ ≤ U*b := by
    filter_upwards [hre, hcol] with x hx hy
    rw [hx]
    exact private_norm_bounds φ a c D hD hn ha x hy
  have hgi : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hgg : Integrable (fun x => inner ℂ (g x) (g x)) μ := by
    exact L2.integrable_inner g g
  have hzg : Integrable (fun x => inner ℂ (z x) (g x)) μ := by
    exact L2.integrable_inner z g
  have hm : (∫ x, inner ℂ (g x) (g x) ∂μ) = ∫ x, inner ℂ (z x) (g x) ∂μ :=
    L2_energy μ _ hφ z
  have hmoment : E = ∫ x, (inner ℂ (z x) (g x)).re ∂μ := by
    calc
      E = ∫ x, (inner ℂ (g x) (g x)).re ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (g x)).symm)
      _ = (∫ x, inner ℂ (g x) (g x) ∂μ).re := integral_re hgg
      _ = (∫ x, inner ℂ (z x) (g x) ∂μ).re := congrArg Complex.re hm
      _ = _ := (integral_re hzg).symm
  have hlo : b^2/D^2 ≤ E := by
    have h := integral_mono_ae (integrable_const (b^2/D^2)) hgi (hbounds.mono (fun _ hx => hx.1))
    simpa [E] using h
  have hup : E ≤ U*b*F := by
    rw [hmoment]
    have h := integral_mono_ae hzg.re (hz.const_mul (U*b)) (by
      filter_upwards [hbounds] with x hx
      calc
        (inner ℂ (z x) (g x)).re ≤ ‖inner ℂ (z x) (g x)‖ := Complex.re_le_norm _
        _ ≤ ‖z x‖ * ‖g x‖ := norm_inner_le_norm _ _
        _ ≤ ‖z x‖ * (U*b) := mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)
        _ = U*b*‖z x‖ := by ring)
    simpa [F, integral_const_mul] using h
  have hcoef : b ≤ D^2*U*F := by
    rcases refit_coefficient b D U F E hb hD hlo hup with h | h
    · exact h
    · rw [h]; exact mul_nonneg (mul_nonneg (sq_nonneg D) hU) hF
  have hU2 : U^2 = D^3 := by
    dsimp [U]; rw [mul_pow, Real.sq_sqrt hD.le]; ring
  filter_upwards [hbounds] with x hx
  change ‖g x‖ ≤ D^5*F
  calc
    _ ≤ U*b := hx.2
    _ ≤ U*(D^2*U*F) := mul_le_mul_of_nonneg_left hcoef hU
    _ = D^2*U^2*F := by ring
    _ = D^5*F := by rw [hU2]; ring

end TrilinearHilbert

end

/-!
# Scalar moment

The scalar-input clause of Lemma 3.2 on the normalized L²
space. Mathlib's inner product is conjugate-linear in its first slot,
so the column is placed in that slot.

## Main declarations

* Definitions: `scalarValue`.
* Results: `column_inner`, `scalar_moment`, `scalar_moment_epsilon`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- The inner product with a column reads exactly its two coordinates. -/
theorem column_inner {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω)
    (u : ColumnValue n) :
    inner ℂ (privateColumn φ a i x) u =
      u.ofLp 0 * star (φ x i) + u.ofLp i.succ * (a i : ℂ) := by
  classical
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [privateColumn, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The physical coordinate of the scalar embedding is f; all private
coordinates vanish. -/
def scalarValue {n : ℕ} (f : ℂ) : ColumnValue n :=
  WithLp.toLp 2 (Fin.cases f (fun _ : Fin n => 0))

/-- Exact moment for a scalar input. -/
theorem scalar_moment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (hφ : ∀ i, MemLp (privateColumn φ a i) 2 μ)
    (z : Lp (ColumnValue n) 2 μ) (f : Ω → ℂ)
    (hz : ∀ᵐ x ∂μ, z x = scalarValue (f x)) :
    ∃ c : Fin n → ℂ,
      (∑ i, c i • l2Columns μ (privateColumn φ a) hφ i) =
        columnProjection (l2Columns μ (privateColumn φ a) hφ) z ∧
      ∀ i, (∫ x, (f x -
          (columnProjection (l2Columns μ (privateColumn φ a) hφ) z x).ofLp 0)
          * star (φ x i) ∂μ) = (a i : ℂ)^2 * c i := by
  let Φ := l2Columns μ (privateColumn φ a) hφ
  let g := columnProjection Φ z
  obtain ⟨c, hc⟩ := projection_repr Φ z
  have hg : (fun x => g x) =ᵐ[μ] (fun x => ∑ j, c j • privateColumn φ a j x) := by
    change (fun x => columnProjection Φ z x) =ᵐ[μ] _
    rw [← hc]
    exact l2_sum_ae μ _ hφ c
  refine ⟨c, hc, ?_⟩
  intro i
  let r : Ω → ℂ := fun x => inner ℂ (Φ i x) (z x) - inner ℂ (Φ i x) (g x)
  let m : Ω → ℂ := fun x => (f x - (g x).ofLp 0) * star (φ x i)
  let b : ℂ := (a i : ℂ)^2 * c i
  have hi₁ : Integrable (fun x => inner ℂ (Φ i x) (z x)) μ := L2.integrable_inner _ _
  have hi₂ : Integrable (fun x => inner ℂ (Φ i x) (g x)) μ := L2.integrable_inner _ _
  have hr : Integrable r μ := hi₁.sub hi₂
  have hmoment := projection_moment Φ z (Φ i) (Submodule.subset_span (Set.mem_range_self i))
  have hmoment' : inner ℂ (Φ i) z = inner ℂ (Φ i) g := by
    have h := congrArg (starRingEnd ℂ) hmoment.symm
    simpa only [inner_conj_symm] using h
  have hzero : (∫ x, r x ∂μ) = 0 := by
    dsimp only [r]
    rw [integral_sub hi₁ hi₂]
    rw [← L2.inner_def, ← L2.inner_def, hmoment', sub_self]
  have he : m =ᵐ[μ] fun x => r x + b := by
    filter_upwards [hz, hg, MemLp.coeFn_toLp (hφ i)] with x hx hy hcol
    have hp : (g x).ofLp i.succ = (a i : ℂ)*c i := by
      rw [hy, private_synthesis_coords]
      simp [privateColumnsSynthesis]
    have hcol' : Φ i x = privateColumn φ a i x := hcol
    dsimp only [m, r, b]
    rw [hcol', column_inner, column_inner, hp, hx]
    simp only [scalarValue, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero]
    ring
  calc
    (∫ x, m x ∂μ) = ∫ x, (r x + b) ∂μ := integral_congr_ae he
    _ = b := by
      rw [integral_add hr (integrable_const b), hzero, zero_add]
      simp [MeasureTheory.integral_const, Measure.real]

/-- Paper's epsilon formulation on an explicitly embedded scalar input. -/
theorem scalar_moment_epsilon {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (ε : Fin n → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hφ : ∀ i, MemLp (privateColumn φ (fun j => Real.sqrt (ε j)) i) 2 μ)
    (f : Ω → ℂ) (hf : MemLp (fun x => (scalarValue (n := n) (f x))) 2 μ) :
    let Φ := l2Columns μ (privateColumn φ (fun j => Real.sqrt (ε j))) hφ
    let z := hf.toLp (fun x => scalarValue (n := n) (f x))
    ∃ c : Fin n → ℂ, (∑ i, c i • Φ i) = columnProjection Φ z ∧
      ∀ i, (∫ x, (f x - (columnProjection Φ z x).ofLp 0)*star (φ x i) ∂μ) =
        (ε i : ℂ)*c i := by
  dsimp only
  obtain ⟨c, hc, hm⟩ := scalar_moment μ φ (fun j => Real.sqrt (ε j)) hφ
    (hf.toLp _) f (MemLp.coeFn_toLp hf)
  refine ⟨c, hc, fun i => ?_⟩
  rw [hm i]
  have hs : ((Real.sqrt (ε i) : ℝ) : ℂ)^2 = (ε i : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hε i)
  rw [hs]

end TrilinearHilbert

end

/-!
# Lemma 3.2: assembly

Lemma 3.2 on a normalized cell. The active labels are numbered
by Fin n; a_i = sqrt(epsilon_i). Measurability and essential bounds of
columns are the source hypotheses. No Gram estimate or normal equation
is assumed.

## Main declarations

* Results: `private_column_norm_sq`, `private_column_memLp`, `lemma_3_2`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Norm of one augmented column, with its private coordinate. -/
theorem private_column_norm_sq {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) :
    ‖privateColumn φ a i x‖^2 = ‖φ x i‖^2 + (a i)^2 := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_succ]
  simp only [privateColumn, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j _ hj
    simp [hj]
  · simp

theorem private_column_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hm : ∀ i, AEStronglyMeasurable (privateColumn φ a i) μ)
    (hb : ∀ᵐ x ∂μ, ∀ i, ‖φ x i‖^2 + (a i)^2 ≤ D^2) :
    ∀ i, MemLp (privateColumn φ a i) 2 μ := by
  intro i
  apply MemLp.of_bound (hm i) D
  filter_upwards [hb] with x hx
  apply (sq_le_sq₀ (norm_nonneg _) hD.le).mp
  rw [private_column_norm_sq]
  exact hx i

/-- All three assertions of the paper's local coefficient lemma: the
pointwise two-sided estimate, uniqueness and the D^5 average estimate
for the orthogonal refit, and the physical-input moment identity. The scalar input is given by its canonical
physical-coordinate embedding. -/
theorem lemma_3_2 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin n → ℂ)
    (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D) (hn : (n : ℝ) ≤ D)
    (ha : ∀ i, 1 / D ≤ a i)
    (hm : ∀ i, AEStronglyMeasurable (privateColumn φ a i) μ)
    (hb : ∀ᵐ x ∂μ, ∀ i, ‖φ x i‖^2 + (a i)^2 ≤ D^2) :
    let hφ := private_column_memLp μ φ a D hD hm hb
    let Φ := l2Columns μ (privateColumn φ a) hφ
    (∀ c : Fin n → ℂ, ∀ᵐ x ∂μ,
      l2Norm c / D ≤ ‖∑ i, c i • privateColumn φ a i x‖ ∧
      ‖∑ i, c i • privateColumn φ a i x‖ ≤ D * Real.sqrt D * l2Norm c) ∧
    (∀ z : Lp (ColumnValue n) 2 μ,
      (∃! c : Fin n → ℂ, (∑ i, c i • Φ i) = columnProjection Φ z) ∧
      (∀ᵐ x ∂μ, ‖columnProjection Φ z x‖ ≤ D^5 * (∫ y, ‖z y‖ ∂μ))) ∧
    (∀ (f : Ω → ℂ) (hf : MemLp (fun x => scalarValue (n := n) (f x)) 2 μ),
      let z := hf.toLp (fun x => scalarValue (n := n) (f x))
      ∃ c : Fin n → ℂ, (∑ i, c i • Φ i) = columnProjection Φ z ∧
        ∀ i, (∫ x, (f x - (columnProjection Φ z x).ofLp 0) * star (φ x i) ∂μ) =
          (a i : ℂ)^2 * c i) := by
  dsimp only
  let hφ := private_column_memLp μ φ a D hD hm hb
  have hapos : ∀ i, 0 < a i := fun i => (one_div_pos.mpr hD).trans_le (ha i)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    filter_upwards [hb] with x hx
    obtain ⟨hl, hu⟩ := private_norm_bounds φ a c D hD hn ha x hx
    refine ⟨?_, hu⟩
    apply (sq_le_sq₀ (div_nonneg (l2_nonneg c) hD.le) (norm_nonneg _)).mp
    rw [div_pow]
    exact hl
  · intro z
    refine ⟨private_refit_unique μ φ a (fun i => (hapos i).ne') hφ z, ?_⟩
    have hz : Integrable (fun x => ‖z x‖) μ :=
      ((Lp.memLp z).integrable (by norm_num)).norm
    exact private_projection_bound μ φ a D hD hn ha hb hφ z hz
  · intro f hf
    exact scalar_moment μ φ a hφ (hf.toLp _) f (MemLp.coeFn_toLp hf)

end TrilinearHilbert

end

/-!
# Lemma 3.4: the stopping rule for the averages

The root is at depth zero, and a new root is born when the average exceeds twice the average at the last root.
On a refining partition the decisions are constant on cells.

## Main declarations

* Definitions: `rootDepth`, `pathAverages`.
* Results: `path_doubling`, `retained_average`, `path_prefix_congr`, `spatial_stopping_cell`, `cut_average`, `path_square_sum`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def rootDepth (a : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if 2*a (rootDepth a n) < a (n+1) then n+1 else rootDepth a n

noncomputable def pathAverages (a : ℕ → ℝ) : ℕ → List ℝ
  | 0 => [a 0]
  | n+1 => if 2*a (rootDepth a n) < a (n+1) then
      a (n+1)::pathAverages a n else pathAverages a n

theorem root_depth_le (a : ℕ → ℝ) (n : ℕ) : rootDepth a n ≤ n := by
  induction n with
  | zero => simp [rootDepth]
  | succ n ih =>
    rw [rootDepth]
    split_ifs <;> omega

theorem path_nonempty (a : ℕ → ℝ) (n : ℕ) : pathAverages a n ≠ [] := by
  induction n with
  | zero => simp [pathAverages]
  | succ n ih =>
    rw [pathAverages]
    split_ifs <;> simp_all

theorem path_head (a : ℕ → ℝ) (n : ℕ) :
    (pathAverages a n).headD 0 = a (rootDepth a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathAverages, rootDepth]
    split_ifs <;> simp_all

/-- The stopping rule constructs the descending doubling list rather than
assuming its existence. -/
theorem path_doubling (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    CompressionEnergySplitDoubling (pathAverages a n) := by
  induction n with
  | zero => exact .single _ (ha 0)
  | succ n ih =>
    rw [pathAverages]
    split_ifs with hs
    · have hn := path_nonempty a n
      have hh := path_head a n
      cases he : pathAverages a n with
      | nil => exact (hn he).elim
      | cons b l =>
        simp only [he, List.headD_cons] at ih hh
        rw [← hh] at hs
        have hb : 0 ≤ b := by rw [hh]; exact ha _
        exact .cons _ b l hb hs.le ih
    · exact ih

/-- All current cells in a size segment have average at most twice the
segment root average. -/
theorem retained_average (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    a n ≤ 2*a (rootDepth a n) := by
  cases n with
  | zero => simp only [rootDepth]; linarith [ha 0]
  | succ n =>
    rw [rootDepth]
    split_ifs with hs
    · linarith [ha (n+1)]
    · exact le_of_not_gt hs

/-- When the two paths have the same averages through n, they have the
same last root and the same entire stopping list through n. -/
theorem path_prefix_congr (a b : ℕ → ℝ) (n : ℕ)
    (h : ∀ j ≤ n, a j = b j) :
    rootDepth a n = rootDepth b n ∧ pathAverages a n = pathAverages b n := by
  induction n with
  | zero => simp [rootDepth, pathAverages, h 0 (by omega)]
  | succ n ih =>
    obtain ⟨hd, hl⟩ := ih (fun j hj => h j (by omega))
    have hr := h (rootDepth a n) (by have := root_depth_le a n; omega)
    have hs := h (n+1) (by omega)
    constructor
    · simp only [rootDepth, ← hd, hr, hs]
    · simp only [pathAverages, ← hd, hr, hs, hl]

theorem spatial_stopping_cell {Ω C : Type*}
    (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (n : ℕ) (x y : Ω) (hxy : cell n x = cell n y) :
    rootDepth (fun j => avg j (cell j x)) n =
      rootDepth (fun j => avg j (cell j y)) n ∧
    pathAverages (fun j => avg j (cell j x)) n =
      pathAverages (fun j => avg j (cell j y)) n := by
  apply path_prefix_congr
  intro j hj
  rw [href j n hj x y hxy]

/-- The terminal cut at the next stopping root has at most four times the
old segment average if the child average is at most twice its parent. The dyadic equal-length child property
supplies this last premise. -/
theorem cut_average (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (n : ℕ) (hchild : a (n+1) ≤ 2*a n) :
    a (n+1) ≤ 4*a (rootDepth a n) := by
  linarith [retained_average a ha n]

/-- Pointwise square sum for the stopping algorithm. -/
theorem path_square_sum (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (n : ℕ) (M : ℝ) (hM : ∀ j ≤ n, a j ≤ M) :
    ((pathAverages a n).map (fun x => x^2)).sum ≤ (4/3 : ℝ)*M^2 := by
  have h := doubling_square_sum _ (path_doubling a ha n)
  rw [path_head] at h
  have hm := hM _ (root_depth_le a n)
  have hs : (a (rootDepth a n))^2 ≤ M^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ M+a (rootDepth a n) by linarith [ha (rootDepth a n)])]
  linarith

end TrilinearHilbert

/-!
# Stopping budget

Integrate the stopping rule on the finite terminal partition. The resulting cost counts a stopping ancestor
once on each point of its
support, and hence weights it by the mass of that support.

## Main declarations

* Definitions: `sizeStop`.
* Results: `stopping_cost_identity`, `measured_stopping_budget`, `stop_statistics`, `path_split`, `low_representative_sum`, `representative_energy_from_depths`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Whether the original size-stopping algorithm selects depth n. -/
def sizeStop (a : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => 2*a (rootDepth a n) < a (n+1)

noncomputable instance (a : ℕ → ℝ) (n : ℕ) : Decidable (sizeStop a n) :=
  Classical.propDecidable _

/-- The stopping-list energy is exactly the sum over selected depths;
this identity prevents double-counting a retained root at later depths. -/
theorem stopping_cost_identity (a : ℕ → ℝ) (n : ℕ) :
    ((pathAverages a n).map (fun b => b^2)).sum =
      ∑ j ∈ Finset.range (n+1), if sizeStop a j then (a j)^2 else 0 := by
  classical
  induction n with
  | zero => simp [pathAverages,sizeStop]
  | succ n ih =>
    rw [Finset.sum_range_succ, pathAverages]
    by_cases h : 2*a (rootDepth a n) < a (n+1)
    · rw [if_pos h, if_pos (show sizeStop a (n+1) from h)]
      simp [ih,add_comm]
    · rw [if_neg h, if_neg (show ¬ sizeStop a (n+1) from h)]
      simp [ih]

/-- Measured stopping-root budget. The integral of the path list energy
is at most 16/3 of the input squared integral. The root tree must be
represented by positive-length measurable terminal cells and nested
ancestors. -/
theorem measured_stopping_budget {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (f : Ω → ℝ) (hf : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ)
    (hn : ∀ x, 0 ≤ f x) (N : ℕ) :
    (∫ x, ((pathAverages (fun j => cellAverage ancestor
      (fun q => (μ {y | cell y = q}).toReal) (leafMean μ cell f)
      j (ancestor j (cell x))) N).map (fun a => a^2)).sum ∂μ) ≤
      (16/3 : ℝ)*(∫ x, (f x)^2 ∂μ) := by
  let w : Q → ℝ := fun q => (μ {x | cell x = q}).toReal
  let b := leafMean μ cell f
  let a : ℕ → Q → ℝ := fun j q => cellAverage ancestor w b j (ancestor j q)
  let M := runningMax a (N+1)
  have hb (q : Q) : 0 ≤ b q := by
    apply div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  have ha (j : ℕ) (q : Q) : 0 ≤ a j q := by
    dsimp [a,cellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact mul_nonneg ENNReal.toReal_nonneg (hb i) | exact le_rfl
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  let F : Q → ℝ := fun q => ((pathAverages (fun j => a j q) N).map (fun x => x^2)).sum
  have hpoint (q : Q) : F q ≤ (4/3 : ℝ)*(M q)^2 :=
    path_square_sum (fun j => a j q) (fun j => ha j q) N (M q)
      (fun j hj => running_max_ge a (N+1) j (by omega) q)
  have hM := measured_maximal_L2 μ cell hm ancestor href f hf hs (N+1)
  change (∫ x, (M (cell x))^2 ∂μ) ≤ _ at hM
  rw [integral_cell_constant μ cell hm (fun q => (M q)^2)] at hM
  change (∫ x, F (cell x) ∂μ) ≤ _
  rw [integral_cell_constant μ cell hm F]
  calc
    _ ≤ ∑ q, w q*((4/3 : ℝ)*(M q)^2) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hpoint q) ENNReal.toReal_nonneg)
    _ = (4/3 : ℝ)*(∑ q, w q*(M q)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ _ := by linarith

end TrilinearHilbert

/-!
Identify the low/high statistics of the *constructed* stopping
list with sums over the selected depths. This supplies the pointwise
logarithmic estimate used in the representative-energy proof on p.11.
-/
namespace TrilinearHilbert
open scoped BigOperators

/-- No arbitrary doubling list is supplied: these statistics are computed
from the original recursive size-stopping algorithm. -/
theorem stop_statistics (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    lowSum t (pathAverages a N) =
      (∑ j ∈ Finset.range (N+1), if sizeStop a j ∧ a j < t then a j else 0) ∧
    highCount t (pathAverages a N) =
      (∑ j ∈ Finset.range (N+1), if sizeStop a j ∧ t ≤ a j then (1:ℕ) else 0) := by
  classical
  induction N with
  | zero => simp [pathAverages,sizeStop,lowSum,highCount]
  | succ N ih =>
    obtain ⟨hl,hh⟩ := ih
    constructor
    · rw [Finset.sum_range_succ, pathAverages]
      by_cases h : 2*a (rootDepth a N) < a (N+1)
      · simp [h,sizeStop,lowSum,hl,add_comm]
      · simp [h,sizeStop,hl]
    · rw [Finset.sum_range_succ, pathAverages]
      by_cases h : 2*a (rootDepth a N) < a (N+1)
      · simp [h,sizeStop,highCount,hh,add_comm]
      · simp [h,sizeStop,hh]

/-- The pointwise low-root sum and logarithmic count in the manuscript,
now in terms of the depths selected by the stopping rule. -/
theorem path_split (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (N : ℕ) (M D : ℝ) (hM : 0 < M) (hD : 2 ≤ D)
    (hmax : ∀ j ≤ N, a j ≤ M) :
    (4*D^5)*(∑ j ∈ Finset.range (N+1),
      if sizeStop a j ∧ a j < M/((4*D^5)*D^2) then a j else 0) ≤ 2*M/D^2 ∧
    ((∑ j ∈ Finset.range (N+1),
      if sizeStop a j ∧ M/((4*D^5)*D^2) ≤ a j then (1:ℕ) else 0 : ℕ) : ℝ) ≤
        3+7*Real.log D/Real.log 2 := by
  have hh : (pathAverages a N).headD 0 ≤ M := by
    rw [path_head]
    exact hmax _ (root_depth_le a N)
  have h := stopping_energy_path_split _ (path_doubling a ha N) M D (4*D^5) hM hD rfl hh
  rw [(stop_statistics a N _).1, (stop_statistics a N _).2] at h
  exact h

/-- The bounded moment representatives have small total low-root
amplitude, with no factor depending on the number of depths. At a point,
representatives are zero away from selected roots and are bounded by the
size of their own stopping root times G. -/
theorem low_representative_sum (a g : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (N : ℕ) (M D : ℝ) (hM : 0 < M) (hD : 2 ≤ D)
    (hmax : ∀ j ≤ N, a j ≤ M)
    (hcap : ∀ j ≤ N, g j ≤ 4*D^5*a j)
    (hzero : ∀ j ≤ N, ¬ sizeStop a j → g j = 0) :
    (∑ j ∈ Finset.range (N+1),
      if sizeStop a j ∧ M/((4*D^5)*D^2) ≤ a j then 0 else g j) ≤ 2*M/D^2 := by
  classical
  have hsplit := (path_split a ha N M D hM hD hmax).1
  generalize M/((4*D^5)*D^2) = t at hsplit ⊢
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), (4*D^5)*
      (if sizeStop a j ∧ a j < t then a j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ N := by have := Finset.mem_range.mp hj; omega
      by_cases hs : sizeStop a j
      · by_cases ht : t ≤ a j
        · simp [hs,ht,not_lt.mpr ht]
        · have ht' : a j < t := lt_of_not_ge ht
          simpa [hs,ht,ht'] using hcap j hj'
      · simp [hs,hzero j hj' hs]
    _ = (4*D^5)*(∑ j ∈ Finset.range (N+1),
      if sizeStop a j ∧ a j < t then a j else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := hsplit

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- The logarithmic representative-energy estimate with the low/high
split derived from the stopping algorithm. Here g_j and p_j are
respectively the norm and pairing of the moment representative at the
selected depth j, patched across disjoint roots of that depth. No bound on the number of spatial depths is
used in the conclusion. -/
theorem representative_energy_from_depths {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (a : Ω → ℕ → ℝ)
    (f M : Ω → ℝ) (g p : Fin (N+1) → Ω → ℝ) (D : ℝ)
    (hD : 2 ≤ D) (hf : ∀ x, 0 ≤ f x) (hM : ∀ x, 0 ≤ M x)
    (ha : ∀ x n, 0 ≤ a x n) (hmaxa : ∀ x j, j ≤ N → a x j ≤ M x)
    (hcap : ∀ x j, g j x ≤ 4*D^5*a x j.val)
    (hzero : ∀ x j, ¬ sizeStop (a x) j.val → g j x = 0)
    (hp : ∀ x j, p j x ≤ f x*g j x)
    (hfi : Integrable (fun x => (f x)^2) μ)
    (hMi : Integrable (fun x => (M x)^2) μ)
    (hgi : ∀ j, Integrable (fun x => (g j x)^2) μ)
    (hpi : ∀ j, Integrable (p j) μ)
    (hmoment : ∀ j, (∫ x, p j x ∂μ) = ∫ x, (g j x)^2 ∂μ)
    (hmax : (∫ x, (M x)^2 ∂μ) ≤ 4*(∫ x, (f x)^2 ∂μ)) :
    (∑ j, ∫ x, (g j x)^2 ∂μ) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*(∫ x, (f x)^2 ∂μ) := by
  classical
  let L := 3+7*Real.log D/Real.log 2
  let H : Ω → Finset (Fin (N+1)) := fun x => Finset.univ.filter (fun j =>
    0 < M x ∧ sizeStop (a x) j.val ∧ M x/((4*D^5)*D^2) ≤ a x j.val)
  have hDp : 0 < D := by linarith
  have hL : 0 ≤ L := by
    dsimp [L]
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hlow (x : Ω) : (∑ j ∈ Finset.univ \ H x, g j x) ≤ 2*D⁻¹^2*M x := by
    by_cases hm : 0 < M x
    · let t := M x/((4*D^5)*D^2)
      let G : ℕ → ℝ := fun j => if hj : j < N+1 then g ⟨j,hj⟩ x else 0
      have hG (j : ℕ) (hj : j ≤ N) : G j ≤ 4*D^5*a x j := by
        have hj' : j < N+1 := by omega
        simpa [G,hj,hj'] using hcap x ⟨j,hj'⟩
      have hGz (j : ℕ) (hj : j ≤ N) (hs : ¬ sizeStop (a x) j) : G j = 0 := by
        have hj' : j < N+1 := by omega
        simpa [G,hj,hj'] using hzero x ⟨j,hj'⟩ hs
      have hl := low_representative_sum (a x) G (ha x) N (M x) D hm hD
        (hmaxa x) hG hGz
      have he : (∑ j ∈ Finset.univ \ H x, g j x) =
          ∑ j : Fin (N+1), if sizeStop (a x) j.val ∧ t ≤ a x j.val then 0 else G j.val := by
        rw [show Finset.univ \ H x = Finset.univ.filter (fun j => j ∉ H x) by ext j; simp,
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        have hj := j.isLt
        have hj' : j.val ≤ N := by omega
        by_cases hs : sizeStop (a x) j.val ∧ t ≤ a x j.val <;>
          simp [H,hm,t,hs,G,hj,hj']
      rw [he,Fin.sum_univ_eq_sum_range
        (fun j => if sizeStop (a x) j ∧ t ≤ a x j then 0 else G j) (N+1)]
      calc
        _ ≤ 2*M x/D^2 := hl
        _ = _ := by field_simp [hDp.ne'] <;> ring
    · have hm0 : M x = 0 := le_antisymm (le_of_not_gt hm) (hM x)
      rw [hm0,mul_zero]
      apply Finset.sum_nonpos
      intro j _
      have hj : j.val ≤ N := by have := j.isLt; omega
      have haz : a x j.val = 0 := le_antisymm (by simpa [hm0] using hmaxa x j.val hj) (ha x _)
      simpa [haz] using hcap x j
  have hcard (x : Ω) : ((H x).card:ℝ) ≤ L := by
    by_cases hm : 0 < M x
    · have he : (H x).card = ∑ j : Fin (N+1),
          if sizeStop (a x) j.val ∧ M x/((4*D^5)*D^2) ≤ a x j.val then (1:ℕ) else 0 := by
        calc
          _ = ∑ _j ∈ H x, (1:ℕ) := by simp
          _ = _ := by simp [H,hm,Finset.sum_filter]
      rw [he,Fin.sum_univ_eq_sum_range
        (fun j => if sizeStop (a x) j ∧ M x/((4*D^5)*D^2) ≤ a x j then (1:ℕ) else 0) (N+1)]
      exact (path_split (a x) (ha x) N (M x) D hm hD (hmaxa x)).2
    · simpa [H,hm] using hL
  exact integrated_representative_energy μ f M g p H D L hDp hf hM hp
    hlow hcard hfi hMi hgi hpi hmoment hmax

end TrilinearHilbert

end
