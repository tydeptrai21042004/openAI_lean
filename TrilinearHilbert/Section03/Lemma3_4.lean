/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.CompressionStages
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section03.Lemma3_1_and_3_3
import TrilinearHilbert.Section03.Lemma3_2
import TrilinearHilbert.Section05.Summation
import TrilinearHilbert.Section10.ParameterOrder

/-!
# Lemma 3.4: compression

## Contents

1. Compression column energy
2. Birth supported columns
3. Local birth bridge
4. Separated rows
5. Integrated rows
-/

/-!
# Compression column energy

Lemma 3.4 p.12: derive the integrated pathwise column-energy
budget in the real Bochner L² space. Here it follows from the original birth-cell support and multiplicity
bound.

## Main declarations

* Definitions: `stageAverage`, `cutMask`, `maskedColumn`, `stageRepresentative`, `nextCut`, `selectedPiece` and others.
* Results: `birth_memLp`, `birth_restrict`, `polar_rows`, `subtree_compression`, `extended_private_memLp`, `integrated_row_maps`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem L2_norm_sq_integral {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (z : Lp H 2 μ) :
    ‖z‖^2 = ∫ x, ‖z x‖^2 ∂μ := by
  have hi : Integrable (fun x => inner ℂ (z x) (z x)) μ := by
    exact L2.integrable_inner z z
  calc
    ‖z‖^2 = (inner ℂ z z).re := (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
    _ = (∫ x, inner ℂ (z x) (z x) ∂μ).re := by rw [MeasureTheory.L2.inner_def]
    _ = ∫ x, (inner ℂ (z x) (z x)).re ∂μ := (integral_re hi).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      (fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (z x)))

/-- The pointwise budget permits an arbitrary number of labels off the
current path. Only the cardinality of labels born at this point appears. -/
theorem column_pointwise {Label H : Type*} [Fintype Label]
    [NormedAddCommGroup H] (A : Finset Label) (v : Label → H) (D : ℝ)
    (hD : 0 ≤ D) (hcard : (A.card : ℝ) ≤ D)
    (hcap : ∀ l ∈ A, ‖v l‖ ≤ D) (hzero : ∀ l ∉ A, v l = 0) :
    (∑ l, ‖v l‖^2) ≤ D^3 := by
  classical
  have hs : (∑ l, ‖v l‖^2) = ∑ l ∈ A, ‖v l‖^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro l _ hl
    simp [hzero l hl]
  rw [hs]
  calc
    _ ≤ ∑ _l ∈ A, D^2 := by
      apply Finset.sum_le_sum
      intro l hl
      have hh := hcap l hl
      nlinarith [norm_nonneg (v l), mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ D+‖v l‖ by positivity)]
    _ = (A.card : ℝ)*D^2 := by simp
    _ ≤ D*D^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg D)
    _ = _ := by ring

/-- Integrated energy of the restrictions of birth-supported
columns. μ is the finite measure on the ambient root J. The estimate
is independent of the number of labels and of the spatial depth. -/
theorem restricted_column_energy {Ω H Label : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Set Ω) (hR : MeasurableSet R) (birth : Label → Set Ω)
    (φ : Label → Lp H 2 μ) (D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0) :
    (∑ l, ‖restrictL2 μ R hR (φ l)‖^2) ≤ D^3*(μ R).toReal := by
  classical
  let g : Label → Lp H 2 μ := fun l => restrictL2 μ R hR (φ l)
  have hg (l : Label) : (fun x => g l x) =ᵐ[μ] R.indicator (fun x => φ l x) :=
    restrict_ae μ R hR (φ l)
  have hi (l : Label) : Integrable (fun x => ‖g l x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (g l)).aestronglyMeasurable).mp (Lp.memLp (g l))
  have hp : ∀ᵐ x ∂μ, (∑ l, ‖g l x‖^2) ≤ R.indicator (fun _ => D^3) x := by
    filter_upwards [hcard, ae_all_iff.mpr hcap, ae_all_iff.mpr hzero, ae_all_iff.mpr hg] with x hc hb hz he
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      apply column_pointwise (Finset.univ.filter (fun l => x ∈ birth l)) (fun l => g l x) D hD hc
      · intro l _
        rw [he l, Set.indicator_of_mem hx]
        exact hb l
      · intro l hl
        rw [he l, Set.indicator_of_mem hx]
        apply hz l
        simpa using hl
    · rw [Set.indicator_of_notMem hx]
      have hh (l : Label) : g l x = 0 := by rw [he l, Set.indicator_of_notMem hx]
      simp [hh]
  have hsum : Integrable (fun x => ∑ l, ‖g l x‖^2) μ := integrable_finsetSum _ (fun l _ => hi l)
  have hconst : Integrable (R.indicator (fun _ : Ω => D^3)) μ := (integrable_const _).indicator hR
  have hh := integral_mono_ae hsum hconst hp
  rw [integral_finsetSum _ (fun l _ => hi l), integral_indicator hR, integral_const] at hh
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] at hh
  change (∑ l, ‖g l‖^2) ≤ D^3*(μ R).toReal
  simp_rw [L2_norm_sq_integral μ]
  exact hh

/-- The coefficient-error estimate of the paper now uses the actual
column restrictions. -/
theorem stage_anchor_error_rows {Ω H Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r) (err : Row → Label → ℂ)
    (τ a D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖err r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2) :
    (∑ r, ‖B r (∑ l, err r l • restrictL2 μ R hR (φ l))‖^2) ≤
      τ^2*a^2*D^3*(μ R).toReal := by
  exact anchor_error_rows B (fun l => restrictL2 μ R hR (φ l)) err τ a D _
    hsmall hrow (restricted_column_energy μ R hR birth φ D hD hcard hcap hzero)

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- A restriction to the row cell is unchanged by first restricting
 to the attempt root. This is equality in the Bochner L². -/
theorem restrict_nested {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (z : Lp H 2 μ) :
    restrictL2 μ u hu (restrictL2 μ R hR z) = restrictL2 μ u hu z := by
  apply Lp.ext
  filter_upwards [restrict_ae μ u hu (restrictL2 μ R hR z),
    restrict_ae μ R hR z, restrict_ae μ u hu z] with x h1 h2 h3
  rw [h1,h3]
  by_cases hx : x ∈ u
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, Set.indicator_of_mem (hsub hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- A Bessel row supported in u cannot distinguish an ambient column
from its restriction to the attempt root containing u. -/
theorem row_root_locality {Ω H Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (B : Lp H 2 μ →L[ℂ] Y)
    (hlocal : ∀ z, B (restrictL2 μ u hu z) = B z) (z : Lp H 2 μ) :
    B (restrictL2 μ R hR z) = B z := by
  calc
    _ = B (restrictL2 μ u hu (restrictL2 μ R hR z)) := (hlocal _).symm
    _ = B (restrictL2 μ u hu z) := congrArg B (restrict_nested μ u R hu hR hsub z)
    _ = _ := hlocal z

theorem row_decomposition {Ω H Label Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (B : Lp H 2 μ →L[ℂ] Y)
    (hlocal : ∀ z, B (restrictL2 μ u hu z) = B z)
    (φ : Label → Lp H 2 μ) (c d : Label → ℂ) (actual anchor : Lp H 2 μ)
    (hc : restrictL2 μ u hu actual = ∑ v, c v • restrictL2 μ u hu (φ v))
    (hd : restrictL2 μ u hu anchor = ∑ v, d v • restrictL2 μ u hu (φ v)) :
    B actual = B anchor + B (∑ v, (c v-d v) • restrictL2 μ R hR (φ v)) := by
  have h1 : B actual = ∑ v, c v • B (φ v) := by
    rw [← hlocal actual, hc, map_sum]
    simp only [map_smul, hlocal]
  have h2 : B anchor = ∑ v, d v • B (φ v) := by
    rw [← hlocal anchor, hd, map_sum]
    simp only [map_smul, hlocal]
  rw [h1,h2,map_sum]
  simp only [map_smul, row_root_locality μ u R hu hR hsub B hlocal]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Combine the local row decomposition with the birth-label
energy estimate. The remaining anchor-energy hypothesis is exactly the
bound to be supplied by nested-prefix products on stopping partitions. No separate coefficient-error
row-energy premise is required. -/
theorem attempt_actual_rows {Ω H Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (u : Row → Set Ω) (hu : ∀ r, MeasurableSet (u r)) (hsub : ∀ r, u r ⊆ R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (c d : Row → Label → ℂ) (actual anchor : Row → Lp H 2 μ)
    (g : Lp H 2 μ) (τ a D U : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖c r l - d r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (restrictL2 μ (u r) (hu r) z) = B r z)
    (hc : ∀ r, restrictL2 μ (u r) (hu r) (actual r) =
      ∑ l, c r l • restrictL2 μ (u r) (hu r) (φ l))
    (hd : ∀ r, restrictL2 μ (u r) (hu r) (anchor r) =
      ∑ l, d r l • restrictL2 μ (u r) (hu r) (φ l))
    (hanchor : (∑ r, ‖B r (anchor r)‖^2) ≤ U * ‖restrictL2 μ R hR g‖^2) :
    (∑ r, ‖B r (actual r)‖^2) ≤
      2*U*‖restrictL2 μ R hR g‖^2 + 2*τ^2*a^2*D^3*(μ R).toReal := by
  let e : (r : Row) → Y r := fun r =>
    B r (∑ l, (c r l-d r l) • restrictL2 μ R hR (φ l))
  have he : (∑ r, ‖e r‖^2) ≤ τ^2*a^2*D^3*(μ R).toReal :=
    stage_anchor_error_rows μ R hR birth φ B (fun r l => c r l-d r l)
      τ a D hD hcard hcap hzero hsmall hrow
  have hsplit (r : Row) : B r (actual r) = B r (anchor r) + e r :=
    row_decomposition μ (u r) R (hu r) hR (hsub r) (B r)
      (hlocal r) φ (c r) (d r) (actual r) (anchor r) (hc r) (hd r)
  simp_rw [hsplit]
  calc
    _ ≤ 2*(∑ r, ‖B r (anchor r)‖^2)+2*(∑ r, ‖e r‖^2) :=
      row_split (fun r => B r (anchor r)) e
    _ ≤ 2*(U*‖restrictL2 μ R hR g‖^2)+2*(τ^2*a^2*D^3*(μ R).toReal) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hanchor (by norm_num))
        (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by ring

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Derive the squared anchor-row estimate from the nested
stage spans. The one-step refinement identity remains a premise; a
separate anchor-energy inequality is no longer needed. -/
theorem stage_anchor_energy {Ω H Atom Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype Label]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω)
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (m : ℕ) (N : Row → Fin (T+1))
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2) (x : Lp H 2 μ) :
    (∑ r, ‖B r (anchorOrderedProduct μ columns hcolumns (N r) m x)‖^2) ≤
      (dyadicLength T)^(2*m)*‖x‖^2 := by
  have h := submodule_prefix (𝕜 := ℂ) (m := m)
    (anchorStageFamily μ columns hcolumns)
    (fun layer a b hab => anchor_stage_family_nested μ columns hcolumns hrefine layer a b hab)
    N (fun r => (B r).toLinearMap.toAddMonoidHom) hrow x
  change Real.sqrt (∑ r, ‖B r (anchorOrderedProduct μ columns hcolumns (N r) m x)‖^2) ≤ _ at h
  have hn : 0 ≤ ∑ r, ‖B r (anchorOrderedProduct μ columns hcolumns (N r) m x)‖^2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hL : 0 ≤ (dyadicLength T)^m*‖x‖ :=
    mul_nonneg (pow_nonneg (paper_L_nonneg T) m) (norm_nonneg _)
  have hs : (Real.sqrt (∑ r, ‖B r (anchorOrderedProduct μ columns hcolumns (N r) m x)‖^2))^2 ≤
      ((dyadicLength T)^m*‖x‖)^2 := by
    simpa only [pow_two] using (mul_le_mul h h (Real.sqrt_nonneg _) hL)
  rw [Real.sq_sqrt hn, mul_pow, ← pow_mul] at hs
  simpa [Nat.mul_comm] using hs

theorem attempt_stage_rows {Ω H Atom Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype Label]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (u : Row → Set Ω) (hu : ∀ r, MeasurableSet (u r)) (hsub : ∀ r, u r ⊆ R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (c d : Row → Label → ℂ) (actual : Row → Lp H 2 μ)
    (g : Lp H 2 μ) (τ a D : ℝ) (hD : 0 ≤ D)
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns) (m : ℕ) (N : Row → Fin (T+1))
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖c r l - d r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (restrictL2 μ (u r) (hu r) z) = B r z)
    (hc : ∀ r, restrictL2 μ (u r) (hu r) (actual r) =
      ∑ l, c r l • restrictL2 μ (u r) (hu r) (φ l))
    (hd : ∀ r, restrictL2 μ (u r) (hu r)
      (anchorOrderedProduct μ columns hcolumns (N r) m (restrictL2 μ R hR g)) =
      ∑ l, d r l • restrictL2 μ (u r) (hu r) (φ l)) :
    (∑ r, ‖B r (actual r)‖^2) ≤
      2*(dyadicLength T)^(2*m)*‖restrictL2 μ R hR g‖^2 +
        2*τ^2*a^2*D^3*(μ R).toReal := by
  exact attempt_actual_rows μ R hR u hu hsub birth φ B c d actual
    (fun r => anchorOrderedProduct μ columns hcolumns (N r) m (restrictL2 μ R hR g))
    g τ a D ((dyadicLength T)^(2*m)) hD hcard hcap hzero hsmall hrow hlocal hc hd
    (stage_anchor_energy μ columns hcolumns hrefine m N B hrow (restrictL2 μ R hR g))

end TrilinearHilbert

/-!
Sum the attempt row estimates over unique row owners,
then over the size segments as in pp.12–13.
-/
namespace TrilinearHilbert
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Once each attempt's row bound has been derived, sum the row energies
without counting any row twice. The two packing hypotheses concern
restricted representative energy and length-weighted stopping averages. -/
theorem attempt_owner_sum {Row Attempt : Type*} [Fintype Row] [Fintype Attempt]
    (owner : Row → Attempt) (cost : Row → ℝ) (energy mass : Attempt → ℝ)
    (U D E M : ℝ) (hU : 0 ≤ U) (hD : 2 ≤ D)
    (hE : (∑ i, energy i) ≤ 2*E) (hM : (∑ i, mass i) ≤ 2*M)
    (hrow : ∀ i, (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
      2*U*energy i+2*(D⁻¹)^20*D^3*mass i) :
    (∑ r, cost r) ≤ 4*U*E+4*(D⁻¹)^20*D^3*M := by
  classical
  rw [← sum_by_owner owner cost]
  calc
    _ ≤ ∑ i, (2*U*energy i+2*(D⁻¹)^20*D^3*mass i) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = 2*U*(∑ i, energy i)+2*(D⁻¹)^20*D^3*(∑ i, mass i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2*U*(2*E)+2*(D⁻¹)^20*D^3*(2*M) := add_le_add
      (mul_le_mul_of_nonneg_left hE (by positivity))
      (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = 4*U*E+4*(D⁻¹)^20*D^3*M := by ring

/-- Assemble the two levels of row ownership. No bound on the
number of segments, attempts or rows occurs in the conclusion. -/
theorem global_owned_rows {K : Type*} [Fintype K]
    (Row Attempt : K → Type*) [∀ k, Fintype (Row k)] [∀ k, Fintype (Attempt k)]
    (owner : ∀ k, Row k → Attempt k) (cost : ∀ k, Row k → ℝ)
    (energy mass : ∀ k, Attempt k → ℝ) (rep avg : K → ℝ)
    (D L U Z : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hrep : (∑ k, rep k) ≤ (8*D⁻¹^2+L)*Z^2)
    (havg : (∑ k, avg k) ≤ (16/3)*Z^2)
    (hE : ∀ k, (∑ i, energy k i) ≤ 2*rep k)
    (hM : ∀ k, (∑ i, mass k i) ≤ 2*avg k)
    (hrow : ∀ k i, (∑ r ∈ Finset.univ.filter (fun r => owner k r = i), cost k r) ≤
      2*U*energy k i+2*(D⁻¹)^20*D^3*mass k i) :
    (∑ k, ∑ r, cost k r) ≤ (4*U*(8*D⁻¹^2+L)+(64/3)*(D⁻¹)^17)*Z^2 := by
  classical
  apply global_compression_budget (fun k => ∑ r, cost k r) rep avg D L U Z hD hU hrep havg
  intro k
  exact attempt_owner_sum (owner k) (cost k) (energy k) (mass k) U D
    (rep k) (avg k) hU hD (hE k) (hM k) (hrow k)

end TrilinearHilbert

/-!
Size-segment cut masks, local ambient-measure refit bounds,
and the logarithmic energy bridge. The finite spatial cut geometry and
private-coordinate synthesis inequalities are explicit hypotheses.
-/
noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section StageLocal
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I]

/-- Normalized L¹ average over a cut atom, in the common ambient measure. -/
def stageAverage (μ : Measure Ω) (A : Set Ω) (z : Lp H 2 μ) : ℝ :=
  (∫ x in A, ‖z x‖ ∂μ) / (μ A).toReal

/-- The local projection bound in the *ambient* L² space. The two synthesis
bounds are precisely the private-coordinate bounds of Lemma 3.2, allowing
zero columns for inactive labels. No normalized/ambient refit equality or
local projection estimate is assumed. -/
theorem ambient_refit_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) (hmass : 0 < (μ A).toReal)
    (φ : I → Ω → H) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hs : ∀ i x, x ∉ A → φ i x = 0) (z : Lp H 2 μ)
    (D : ℝ) (hD : 0 < D) (b : (I → ℂ) → ℝ) (hb : ∀ c, 0 ≤ b c)
    (hbounds : ∀ c, ∀ᵐ x ∂μ, x ∈ A →
      (b c)^2/D^2 ≤ ‖∑ i, c i • φ i x‖^2 ∧
      ‖∑ i, c i • φ i x‖ ≤ D*Real.sqrt D*b c) :
    ∀ᵐ x ∂μ, x ∈ A → ‖columnProjection (l2Columns μ φ hφ) z x‖ ≤
      D^5*stageAverage μ A z := by
  classical
  let g := columnProjection (l2Columns μ φ hφ) z
  obtain ⟨c,hc⟩ := projection_repr (l2Columns μ φ hφ) z
  have he := l2_sum_ae μ φ hφ c
  rw [hc] at he
  let U := D*Real.sqrt D
  let E := ∫ x, ‖g x‖^2 ∂μ
  let F := ∫ x in A, ‖z x‖ ∂μ
  let m := (μ A).toReal
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hF : 0 ≤ F := integral_nonneg (fun _ => norm_nonneg _)
  have hg : ∀ᵐ x ∂μ, x ∉ A → g x = 0 := by
    filter_upwards [he] with x hx hnot
    change columnProjection (l2Columns μ φ hφ) z x = 0
    rw [hx]
    exact Finset.sum_eq_zero (fun i _ => by rw [hs i x hnot, smul_zero])
  have hgi : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hzi : Integrable (fun x => ‖z x‖) μ :=
    ((Lp.memLp z).integrable (by norm_num)).norm
  have hzg : Integrable (fun x => inner ℂ (z x) (g x)) μ := by
    exact L2.integrable_inner z g
  have hgg : Integrable (fun x => inner ℂ (g x) (g x)) μ := by
    exact L2.integrable_inner g g
  have hm : E = ∫ x, (inner ℂ (z x) (g x)).re ∂μ := by
    calc
      E = ∫ x, (inner ℂ (g x) (g x)).re ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (g x)).symm)
      _ = (∫ x, inner ℂ (g x) (g x) ∂μ).re := integral_re hgg
      _ = (∫ x, inner ℂ (z x) (g x) ∂μ).re :=
        congrArg Complex.re (L2_energy μ φ hφ z)
      _ = _ := (integral_re hzg).symm
  have hlo : (b c)^2/D^2*m ≤ E := by
    have hh := integral_mono_ae ((integrable_const ((b c)^2/D^2)).indicator hA) hgi (by
      filter_upwards [he,hbounds c] with x hx hy
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h]
        change _ ≤ ‖columnProjection (l2Columns μ φ hφ) z x‖^2
        rw [hx]
        exact (hy h).1
      · rw [Set.indicator_of_notMem h]; positivity)
    rw [integral_indicator hA, integral_const] at hh
    simpa [E,m,Measure.real,smul_eq_mul,mul_comm] using hh
  have hup : E ≤ U*b c*F := by
    rw [hm]
    have hh := integral_mono_ae hzg.re ((hzi.const_mul (U*b c)).indicator hA) (by
      filter_upwards [he,hg,hbounds c] with x hx hzero hy
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h]
        calc
          (inner ℂ (z x) (g x)).re ≤ ‖inner ℂ (z x) (g x)‖ := Complex.re_le_norm _
          _ ≤ ‖z x‖*‖g x‖ := norm_inner_le_norm _ _
          _ ≤ ‖z x‖*(U*b c) := mul_le_mul_of_nonneg_left
            (by change ‖columnProjection (l2Columns μ φ hφ) z x‖ ≤ _; rw [hx]; exact (hy h).2)
            (norm_nonneg _)
          _ = U*b c*‖z x‖ := by ring
      · rw [Set.indicator_of_notMem h, hzero h, inner_zero_right]; simp)
    rw [integral_indicator hA, integral_const_mul] at hh
    exact hh
  have hcoef : b c ≤ D^2*U*(F/m) := by
    have h1 : (b c)^2/D^2 ≤ E/m := (le_div_iff₀ hmass).2 hlo
    have h2 : E/m ≤ U*b c*(F/m) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hup hmass.le
    rcases refit_coefficient (b c) D U (F/m) (E/m) (hb c) hD h1 h2 with h | h
    · exact h
    · rw [h]; positivity
  have hU2 : U^2 = D^3 := by dsimp [U]; rw [mul_pow, Real.sq_sqrt hD.le]; ring
  filter_upwards [he,hbounds c] with x hx hy hmem
  change ‖columnProjection (l2Columns μ φ hφ) z x‖ ≤ D^5*(F/m)
  rw [hx]
  calc
    _ ≤ U*b c := (hy hmem).2
    _ ≤ U*(D^2*U*(F/m)) := mul_le_mul_of_nonneg_left hcoef hU
    _ = D^5*(F/m) := by calc
      _ = D^2*U^2*(F/m) := by ring
      _ = _ := by rw [hU2]; ring

end StageLocal

section StageCut
attribute [local instance] Classical.propDecidable
variable {Ω H Q R I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Q] [Fintype R] [Fintype I] [DecidableEq I]

/-- Include exactly the labels used on segment cells containing a given cut
atom, as prescribed on p.10. There is no bound on the global label count. -/
def cutMask (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (q : Q) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ r, A q ⊆ u r ∧ i ∈ mask r)

def maskedColumn (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (φ : I → Ω → H) (q : Q) (i : I) : Ω → H := by
  classical
  exact if i ∈ cutMask A u mask q then (A q).indicator (φ i) else 0

theorem stage_masked_memLp (μ : Measure Ω) (A : Q → Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ) :
    ∀ q i, MemLp (maskedColumn A u mask φ q i) 2 μ := by
  classical
  intro q i
  unfold maskedColumn
  split_ifs
  · exact (hφ i).indicator (hA q).nullMeasurableSet
  · exact MemLp.zero

theorem masked_support (A : Q → Set Ω) (u : R → Set Ω)
    (mask : R → Finset I) (φ : I → Ω → H) :
    ∀ q i x, x ∉ A q → maskedColumn A u mask φ q i x = 0 := by
  classical
  intro q i x hx
  by_cases h : i ∈ cutMask A u mask q <;>
    simp [maskedColumn,h,Set.indicator_of_notMem hx]

/-- The segment representative, with the mask determined by all
segment ancestors of each cut. -/
def stageRepresentative (μ : Measure Ω) (A : Q → Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (z : Lp H 2 μ) : Lp H 2 μ :=
  cutRepresentative μ (maskedColumn A u mask φ)
    (stage_masked_memLp μ A u mask φ hA hφ) z

/-- Every original segment cell is tiled by its contained cut atoms. Its
selected column splits into those masked columns with coefficients 0 or 1. The condition that cuts cannot
straddle segment cells is explicit. -/
theorem row_column_split (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hpart : ∀ x ∈ K, ∃! q, x ∈ A q) (hsub : ∀ q, A q ⊆ K)
    (hu : ∀ r, u r ⊆ K) (halign : ∀ q r, A q ⊆ u r ∨ Disjoint (A q) (u r))
    (r : R) (i : I) (hi : i ∈ mask r) (x : Ω) :
    (∑ p : Q × I, (if A p.1 ⊆ u r ∧ p.2 = i then (1:ℂ) else 0) •
      maskedColumn A u mask φ p.1 p.2 x) = (u r).indicator (φ i) x := by
  classical
  by_cases hx : x ∈ K
  · obtain ⟨q,hq,huniq⟩ := hpart x hx
    rw [Finset.sum_eq_single (q,i)]
    · rcases halign q r with h | h
      · have hm : i ∈ cutMask A u mask q := by
          simp only [cutMask,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨r,h,hi⟩
        simp [h,hm,maskedColumn,Set.indicator_of_mem hq,Set.indicator_of_mem (h hq)]
      · have hn : x ∉ u r := fun hmem => Set.disjoint_left.mp h hq hmem
        have hns : ¬ A q ⊆ u r := fun hsub' => hn (hsub' hq)
        simp [hns,Set.indicator_of_notMem hn]
    · intro p _ hp
      by_cases he : p.2 = i
      · have hne : p.1 ≠ q := fun he' => hp (Prod.ext he' he)
        have hnot : x ∉ A p.1 := fun hmem => hne (huniq _ hmem)
        rw [masked_support A u mask φ p.1 p.2 x hnot, smul_zero]
      · simp [he]
    · simp
  · rw [Set.indicator_of_notMem (fun h => hx (hu r h))]
    apply Finset.sum_eq_zero
    intro p _
    rw [masked_support A u mask φ p.1 p.2 x (fun h => hx (hsub _ h)),smul_zero]

/-- Coarse first-layer projection agrees for z and the constructed g_K. Inactive coarse labels are zero columns. -/
theorem segment_refit (μ : Measure Ω) (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s))
    (hpart : ∀ x ∈ K, ∃! q, x ∈ A q) (hsub : ∀ q, A q ⊆ K)
    (hu : ∀ r, u r ⊆ K) (humeas : ∀ r, MeasurableSet (u r))
    (halign : ∀ q r, A q ⊆ u r ∨ Disjoint (A q) (u r))
    (r : R) (z : Lp H 2 μ) :
    let ψ : I → Ω → H := fun i => if i ∈ mask r then (u r).indicator (φ i) else 0
    let hψ : ∀ i, MemLp (ψ i) 2 μ := fun i => by
      classical
      dsimp [ψ]; split_ifs
      · exact (hφ i).indicator (humeas r).nullMeasurableSet
      · exact MemLp.zero
    columnProjection (l2Columns μ ψ hψ) (stageRepresentative μ A u mask φ hA hφ z) =
      columnProjection (l2Columns μ ψ hψ) z := by
  classical
  dsimp only
  let χ := maskedColumn A u mask φ
  let hχ := stage_masked_memLp μ A u mask φ hA hφ
  let Φ := l2Columns μ (fun p : Q × I => χ p.1 p.2) (fun p => hχ p.1 p.2)
  have hrep : stageRepresentative μ A u mask φ hA hφ z = columnProjection Φ z :=
    (global_projection_eq_local_sum μ A χ hχ hd (masked_support A u mask φ) z).symm
  rw [hrep]
  apply nested_refit
  apply l2_span_refinement
  intro i
  by_cases hi : i ∈ mask r
  · refine ⟨fun p => if A p.1 ⊆ u r ∧ p.2 = i then 1 else 0, Filter.Eventually.of_forall ?_⟩
    intro x
    simpa [hi,χ] using row_column_split A K u mask φ hpart hsub hu halign r i hi x
  · refine ⟨fun _ => 0, Filter.Eventually.of_forall ?_⟩
    intro x
    simp [hi]

/-- The quantitative
synthesis estimates are the Lemma 3.2 input on the active mask, and the
cut-average premise is the size-stopping geometry. -/
theorem segment_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Q → Set Ω) (K : Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (φ : I → Ω → H) (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s)) (hsub : ∀ q, A q ⊆ K)
    (hmass : ∀ q, 0 < (μ (A q)).toReal) (z : Lp H 2 μ)
    (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a)
    (havg : ∀ q, stageAverage μ (A q) z ≤ 4*a)
    (b : Q → (I → ℂ) → ℝ) (hb : ∀ q c, 0 ≤ b q c)
    (hbound : ∀ q c, ∀ᵐ x ∂μ, x ∈ A q →
      (b q c)^2/D^2 ≤ ‖∑ i, c i • maskedColumn A u mask φ q i x‖^2 ∧
      ‖∑ i, c i • maskedColumn A u mask φ q i x‖ ≤ D*Real.sqrt D*b q c) :
    let g := stageRepresentative μ A u mask φ hA hφ z
    (∀ᵐ x ∂μ, x ∉ K → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a) := by
  dsimp only
  let χ := maskedColumn A u mask φ
  let hχ := stage_masked_memLp μ A u mask φ hA hφ
  have hs := masked_support A u mask φ
  refine ⟨cut_rep_support μ A K χ hχ hd hs z hsub,
    cut_refit_cut_energy μ A χ hχ hd hs z, ?_⟩
  apply cut_rep_paper_bound μ A χ hχ hd hs z D a hD.le ha
    (fun q => stageAverage μ (A q) z) havg
  intro q
  exact ambient_refit_bound μ (A q) (hA q) (hmass q) (χ q) (hχ q)
    (hs q) z D hD (b q) (hb q) (hbound q)

end StageCut
end TrilinearHilbert

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

theorem L2_stopping_energy {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (N : ℕ) (a : Ω → ℕ → ℝ) (M : Ω → ℝ)
    (z : Lp H 2 μ) (g : Fin (N+1) → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D)
    (hM : ∀ x, 0 ≤ M x) (ha : ∀ x n, 0 ≤ a x n)
    (hmaxa : ∀ x j, j ≤ N → a x j ≤ M x)
    (hcap : ∀ j, ∀ᵐ x ∂μ, ‖g j x‖ ≤ 4*D^5*a x j.val)
    (hzero : ∀ j, ∀ᵐ x ∂μ, ¬ sizeStop (a x) j.val → g j x = 0)
    (henergy : ∀ j, inner ℂ (g j) (g j) = inner ℂ z (g j))
    (hMi : Integrable (fun x => (M x)^2) μ)
    (hmax : (∫ x, (M x)^2 ∂μ) ≤ 4*‖z‖^2) :
    (∑ j, ‖g j‖^2) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  let good : Ω → Prop := fun x => ∀ j : Fin (N+1),
    ‖g j x‖ ≤ 4*D^5*a x j.val ∧ (¬ sizeStop (a x) j.val → g j x = 0)
  have hgood : ∀ᵐ x ∂μ, good x := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hcap j,hzero j] with x hc hz
    exact ⟨hc,hz⟩
  let G : Fin (N+1) → Ω → ℝ := fun j x => if good x then ‖g j x‖ else 0
  let P : Fin (N+1) → Ω → ℝ := fun j x => if good x then (inner ℂ (z x) (g j x)).re else 0
  have hG (j : Fin (N+1)) : G j =ᵐ[μ] fun x => ‖g j x‖ := by
    filter_upwards [hgood] with x hx
    simp [G,hx]
  have hP (j : Fin (N+1)) : P j =ᵐ[μ] fun x => (inner ℂ (z x) (g j x)).re := by
    filter_upwards [hgood] with x hx
    simp [P,hx]
  have hG2 (j : Fin (N+1)) : (fun x => (G j x)^2) =ᵐ[μ] fun x => ‖g j x‖^2 :=
    (hG j).mono (fun _ hx => congrArg (fun r : ℝ => r^2) hx)
  have hgi (j : Fin (N+1)) : Integrable (fun x => ‖g j x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (g j)).aestronglyMeasurable).mp (Lp.memLp (g j))
  have hzi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)
  have hinner (j : Fin (N+1)) : Integrable (fun x => inner ℂ (z x) (g j x)) μ := by
    exact L2.integrable_inner z (g j)
  have hmoment (j : Fin (N+1)) : (∫ x, P j x ∂μ) = ∫ x, (G j x)^2 ∂μ := by
    rw [integral_congr_ae (hP j),integral_congr_ae (hG2 j),← L2_norm_sq_integral μ]
    calc
      _ = (∫ x, inner ℂ (z x) (g j x) ∂μ).re := integral_re (hinner j)
      _ = (inner ℂ z (g j)).re := by rw [L2.inner_def]
      _ = (inner ℂ (g j) (g j)).re := congrArg Complex.re (henergy j).symm
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) (g j)
  have hGcap (x : Ω) (j : Fin (N+1)) : G j x ≤ 4*D^5*a x j.val := by
    by_cases hx : good x
    · simpa [G,hx] using (hx j).1
    · simp [G,hx]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha x _)
  have hGzero (x : Ω) (j : Fin (N+1)) (hn : ¬ sizeStop (a x) j.val) : G j x = 0 := by
    by_cases hx : good x
    · simp [G,hx,(hx j).2 hn]
    · simp [G,hx]
  have hpair (x : Ω) (j : Fin (N+1)) : P j x ≤ ‖z x‖*G j x := by
    by_cases hx : good x
    · simp only [P,G,hx,if_true]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    · simp [P,G,hx]
  have h := representative_energy_from_depths μ N a (fun x => ‖z x‖) M G P D hD
    (fun _ => norm_nonneg _) hM ha hmaxa hGcap hGzero hpair hzi hMi
    (fun j => (hgi j).congr (hG2 j).symm) (fun j => (hinner j).re.congr (hP j).symm)
    hmoment (by rw [← L2_norm_sq_integral μ z]; exact hmax)
  rw [← L2_norm_sq_integral μ z] at h
  have he : (∑ j, ∫ x, (G j x)^2 ∂μ) = ∑ j, ‖g j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_congr_ae (hG2 j),← L2_norm_sq_integral μ]
  rwa [he] at h

end TrilinearHilbert

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Quantitative synthesis for a cut's active private columns, with the
original private coordinates retained in the common value space. Only
active labels are counted, even when the global label set is huge. -/
theorem masked_private_bounds {Ω Q R : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype R] {n : ℕ}
    (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hε : ∀ i, 1/D ≤ ε i) (q : Q) (x : Ω) (hx : x ∈ A q)
    (hc : ((cutMask A u mask q).card:ℝ) ≤ D)
    (hcol : ∀ i ∈ cutMask A u mask q, ‖privateColumn φ ε i x‖ ≤ D)
    (c : Fin n → ℂ) :
    let b := l2Norm (fun i => if i ∈ cutMask A u mask q then c i else 0)
    let w := ∑ i, c i • maskedColumn A u mask (privateColumn φ ε) q i x
    b^2/D^2 ≤ ‖w‖^2 ∧ ‖w‖ ≤ D*Real.sqrt D*b := by
  classical
  dsimp only
  let B := cutMask A u mask q
  let d : Fin n → ℂ := fun i => if i ∈ B then c i else 0
  let W : Fin n → ColumnValue n := fun i =>
    maskedColumn A u mask (privateColumn φ ε) q i x
  have he : (∑ i, c i • W i) = ∑ i, d i • privateColumn φ ε i x := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · have hi' : i ∈ cutMask A u mask q := hi
      simp [W,d,hi,hi',maskedColumn,Set.indicator_of_mem hx]
    · have hi' : i ∉ cutMask A u mask q := hi
      simp [W,d,hi,hi',maskedColumn]
  have he' : (∑ i, c i • W i) = ∑ i, d i • W i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · simp [d,hi]
    · have hw : W i = 0 := by
        have hh : i ∉ cutMask A u mask q := hi
        simp [W,maskedColumn,hh]
      simp [d,hi,hw]
  have hn : ‖∑ i, d i • privateColumn φ ε i x‖ =
      l2Norm (privateColumnsSynthesis (φ x) ε d) := by
    simpa only [EuclideanSpace.norm_eq,private_synthesis_coords,l2Norm]
  have hl := private_energy_lower_bound ε (fun i => ‖d i‖) D hD hε
  have hlow : (l2Norm d)^2/D^2 ≤ ‖∑ i, c i • W i‖^2 := by
    rw [he,hn,synthesis_energy,l2_sq]
    simp only [mul_pow] at hl
    have hEq : (∑ i, (‖d i‖/D)^2) = (∑ i, ‖d i‖^2)/D^2 := by
      simp only [div_pow,Finset.sum_div]
    rw [hEq] at hl
    linarith [sq_nonneg ‖∑ i, d i * φ x i‖]
  have hbudget : (∑ i, ‖W i‖^2) ≤ D^3 := by
    apply column_pointwise B W D hD.le hc
    · intro i hi
      have hi' : i ∈ cutMask A u mask q := hi
      simpa [W,maskedColumn,hi',Set.indicator_of_mem hx] using hcol i hi
    · intro i hi
      have hi' : i ∉ cutMask A u mask q := hi
      simp [W,maskedColumn,hi']
  have hupper : ‖∑ i, c i • W i‖ ≤ D*Real.sqrt D*l2Norm d := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg D)) (l2_nonneg d))).mp
    rw [he']
    calc
      _ ≤ (∑ i, ‖d i‖^2)*(∑ i, ‖W i‖^2) := complex_vector_cs d W
      _ ≤ (∑ i, ‖d i‖^2)*D^3 :=
        mul_le_mul_of_nonneg_left hbudget (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ = (D*Real.sqrt D*l2Norm d)^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,l2_sq]; ring
  exact ⟨hlow,hupper⟩

/-- Specialize the segment construction to the manuscript's common private
coordinate value space. The abstract synthesis hypotheses in the preceding
bound are discharged by the active mask, private amplitude and
column norm assumptions; the global number of labels is unrestricted. -/
theorem private_segment_bounds {Ω Q R : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype R] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset (Fin n)) (φ : Ω → Fin n → ℂ)
    (ε : Fin n → ℝ) (hA : ∀ q, MeasurableSet (A q))
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s)) (hsub : ∀ q, A q ⊆ K)
    (hmass : ∀ q, 0 < (μ (A q)).toReal) (z : Lp (ColumnValue n) 2 μ)
    (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a) (hε : ∀ i, 1/D ≤ ε i)
    (havg : ∀ q, stageAverage μ (A q) z ≤ 4*a)
    (hcard : ∀ q, ((cutMask A u mask q).card:ℝ) ≤ D)
    (hcol : ∀ q, ∀ᵐ x ∂μ, x ∈ A q →
      ∀ i ∈ cutMask A u mask q, ‖privateColumn φ ε i x‖ ≤ D) :
    let g := stageRepresentative μ A u mask (privateColumn φ ε) hA hφ z
    (∀ᵐ x ∂μ, x ∉ K → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a) := by
  classical
  apply segment_bounds μ A K u mask (privateColumn φ ε) hA hφ hd hsub
    hmass z D a hD ha havg
    (fun q c => l2Norm (fun i => if i ∈ cutMask A u mask q then c i else 0))
    (fun _ _ => l2_nonneg _)
  intro q c
  filter_upwards [hcol q] with x hx hmem
  exact masked_private_bounds A u mask φ ε D hD hε q x hmem (hcard q) (hx hmem) c

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- The active mask count is a consequence of the pathwise birth budget:
every active label was born on an ancestor of the cut atom. -/
theorem cut_mask_card {Ω Q R I : Type*} [Fintype I] [Fintype Q] [Fintype R]
    [DecidableEq I] (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (birth : I → Set Ω) (q : Q) (x : Ω) (hx : x ∈ A q) (D : ℝ)
    (hbirth : ∀ r i, i ∈ mask r → u r ⊆ birth i)
    [DecidablePred (fun i => x ∈ birth i)]
    (hpath : ((Finset.univ.filter (fun i => x ∈ birth i)).card:ℝ) ≤ D) :
    ((cutMask A u mask q).card:ℝ) ≤ D := by
  classical
  have hs : cutMask A u mask q ⊆ Finset.univ.filter (fun i => x ∈ birth i) := by
    intro i hi
    simp only [cutMask,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    obtain ⟨r,hr,hm⟩ := hi
    exact hbirth r i hm (hr hx)
  exact (show ((cutMask A u mask q).card:ℝ) ≤ _ by
    exact_mod_cast Finset.card_le_card hs).trans hpath

/-- Finite-valued functions on a measurable partition are
integrable for a finite measure. No point-sampling assumption. -/
theorem cell_constant_integrable {Ω Q : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] (μ : Measure Ω) [IsFiniteMeasure μ]
    (cell : Ω → Q) (hm : ∀ q, MeasurableSet {x | cell x = q}) (b : Q → ℝ) :
    Integrable (fun x => b (cell x)) μ := by
  classical
  have he : (fun x => b (cell x)) = fun x => ∑ q,
      ({y | cell y = q} : Set Ω).indicator (fun _ => b q) x := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · simp
    · intro q _ hq
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hq) _
    · simp
  rw [he]
  exact integrable_finsetSum _ (fun q _ => (integrable_const (b q)).indicator (hm q))

/-- The logarithmic bound with the maximal theorem discharged for the
measured finite tree. The remaining depth-representative support,
cap and energy identities must be supplied by the spatial root assembly. -/
theorem measured_stopping_energy {Ω H Q C : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) (g : Fin (N+1) → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D) :
    let a : Ω → ℕ → ℝ := fun x j => cellAverage ancestor
      (fun q => (μ {y | cell y = q}).toReal) (leafMean μ cell (fun y => ‖z y‖)) j
      (ancestor j (cell x))
    (∀ j, ∀ᵐ x ∂μ, ‖g j x‖ ≤ 4*D^5*a x j.val) →
    (∀ j, ∀ᵐ x ∂μ, ¬ sizeStop (a x) j.val → g j x = 0) →
    (∀ j, inner ℂ (g j) (g j) = inner ℂ z (g j)) →
    (∑ j, ‖g j‖^2) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  dsimp only
  intro hcap hzero he
  let f : Ω → ℝ := fun x => ‖z x‖
  let w : Q → ℝ := fun q => (μ {y | cell y = q}).toReal
  let b := leafMean μ cell f
  let a : ℕ → Q → ℝ := fun j q => cellAverage ancestor w b j (ancestor j q)
  let M : Ω → ℝ := fun x => runningMax a (N+1) (cell x)
  have hf : Integrable f μ := ((Lp.memLp z).integrable (by norm_num)).norm
  have hs : Integrable (fun x => (f x)^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)
  have hb (q : Q) : 0 ≤ b q := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have ha (j : ℕ) (q : Q) : 0 ≤ a j q := by
    dsimp [a,cellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact mul_nonneg ENNReal.toReal_nonneg (hb i) | exact le_rfl
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  apply L2_stopping_energy μ N (fun x j => a j (cell x)) M z g D hD
    (fun x => max_nonneg a (N+1) (cell x)) (fun x j => ha j (cell x))
    (fun x j hj => running_max_ge a (N+1) j (by omega) (cell x)) hcap hzero he
  · exact cell_constant_integrable μ cell hm (fun q => (runningMax a (N+1) q)^2)
  · rw [L2_norm_sq_integral μ z]
    exact measured_maximal_L2 μ cell hm ancestor href f hf hs (N+1)

end TrilinearHilbert

/-! Stopping-cut geometry and disjoint root assembly. -/
noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

theorem stop_prefix_congr (a b : ℕ → ℝ) (n : ℕ)
    (h : ∀ j ≤ n, a j = b j) : sizeStop a n ↔ sizeStop b n := by
  cases n with
  | zero => simp [sizeStop]
  | succ n =>
    have hr := (path_prefix_congr a b n (fun j hj => h j (by omega))).1
    have ha := h (rootDepth a n) (by have := root_depth_le a n; omega)
    rw [hr] at ha
    simp only [sizeStop, h (n+1) (le_refl _), hr, ha]

/-- Being a selected root at depth n is equivalent to the last-root
index being n, including the initial root at depth zero. -/
theorem stop_iff_root (a : ℕ → ℝ) (n : ℕ) :
    sizeStop a n ↔ rootDepth a n = n := by
  cases n with
  | zero => simp [sizeStop,rootDepth]
  | succ n =>
    have h := root_depth_le a n
    by_cases hs : 2*a (rootDepth a n) < a (n+1)
    · simp [sizeStop,rootDepth,hs]
    · simp [sizeStop,rootDepth,hs,show rootDepth a n ≠ n+1 by omega]

/-- No stop in the following k levels means the root stays fixed. -/
theorem root_persists (a : ℕ → ℝ) (j k : ℕ)
    (h : ∀ i < k, ¬ sizeStop a (j+1+i)) :
    rootDepth a (j+k) = rootDepth a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hn := h k (by omega)
    have he : j+1+k = (j+k)+1 := by omega
    rw [he, sizeStop] at hn
    rw [show j+(k+1) = (j+k)+1 by omega, rootDepth, if_neg hn, hp]

/-- The next cut after a selected root is the first proper stopping
cell, or the extra terminal generation. The offset starts at j+1. -/
def nextCut {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) : ℕ :=
  firstStop (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      sizeStop (fun n => avg n (cell n y)) (j+1+i)) T x

/-- The cut is a whole cell, even if different paths stop at
unequal depths. -/
theorem next_cut_fiber {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (x y : Ω) :
    (nextCut cell avg j T y, cell (j+1+nextCut cell avg j T y) y) =
      (nextCut cell avg j T x, cell (j+1+nextCut cell avg j T x) x) ↔
      cell (j+1+nextCut cell avg j T x) y =
        cell (j+1+nextCut cell avg j T x) x := by
  exact cut_fiber_eq_cell (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      sizeStop (fun n => avg n (cell n y)) (j+1+i)) T
    (fun a b hab x y hxy => href _ _ (by omega) x y hxy) x y

/-- The cut depth is bounded by the added final generation. -/
theorem next_cut_le {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) :
    nextCut cell avg j T x ≤ T :=
  first_stop_horizon _ _ _ _

/-- Before the cut, no subsequent size stop has occurred. -/
theorem no_stop_before_cut {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) (i : ℕ)
    (hi : i < nextCut cell avg j T x) :
    ¬ sizeStop (fun n => avg n (cell n x)) (j+1+i) := by
  intro hs
  exact (no_earlier_stop (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      sizeStop (fun n => avg n (cell n y)) (j+1+i)) T x i hi) ⟨x,rfl,hs⟩

/-- Only the dyadic child
average inequality remains as a geometric input. -/
theorem next_cut_average {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (hn : ∀ n, 0 ≤ avg n (cell n x))
    (hchild : ∀ n, avg (n+1) (cell (n+1) x) ≤ 2*avg n (cell n x))
    (hs : sizeStop (fun n => avg n (cell n x)) j) :
    avg (j+1+nextCut cell avg j T x) (cell (j+1+nextCut cell avg j T x) x)
      ≤ 4*avg j (cell j x) := by
  let a : ℕ → ℝ := fun n => avg n (cell n x)
  let k := nextCut cell avg j T x
  have hr := root_persists a j k (fun i hi => no_stop_before_cut cell avg j T x i hi)
  rw [(stop_iff_root a j).mp hs] at hr
  have h := cut_average a hn (j+k) (hchild (j+k))
  rw [hr] at h
  change a (j+1+k) ≤ 4*a j
  rw [show j+1+k = j+k+1 by omega]
  exact h

/-- At equal measure children, the normalized weighted mean can grow by
at most two. This uses positive child mass and nonnegative terminal
integrals, rather than a point sample. -/
theorem weighted_child_average {Q C : Type*} [Fintype Q] [DecidableEq C]
    (ancestor : ℕ → Q → C) (w b : Q → ℝ) (n : ℕ) (q : Q)
    (hw : ∀ r, 0 ≤ w r) (hb : ∀ r, 0 ≤ b r)
    (href : ∀ r, ancestor (n+1) r = ancestor (n+1) q → ancestor n r = ancestor n q)
    (hpos : 0 < ∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0)
    (hhalf : (∑ r, if ancestor n r = ancestor n q then w r else 0) =
      2*(∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0)) :
    cellAverage ancestor w b (n+1) (ancestor (n+1) q) ≤
      2*cellAverage ancestor w b n (ancestor n q) := by
  classical
  have hnum : (∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r*b r else 0) ≤
      ∑ r, if ancestor n r = ancestor n q then w r*b r else 0 := by
    apply Finset.sum_le_sum
    intro r _
    by_cases h : ancestor (n+1) r = ancestor (n+1) q
    · simp [h,href r h]
    · by_cases hp : ancestor n r = ancestor n q
      · simpa [h,hp] using mul_nonneg (hw r) (hb r)
      · simp [h,hp]
  unfold cellAverage
  rw [hhalf]
  calc
    _ ≤ _ / (∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0) :=
      div_le_div_of_nonneg_right hnum hpos.le
    _ = _ := by field_simp [hpos.ne'] <;> ring

section RootAssembly
variable {Ω H C : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype C] [DecidableEq C]

/-- Patch arbitrary L² pieces on one disjoint measurable level. The
pointwise identity and energy identity are both derived in the ambient
Hilbert space. No bound on the number of cells is used. -/
theorem level_patch (μ : Measure Ω) (cell : Ω → C)
    (g : C → Lp H 2 μ) (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0) :
    ∀ᵐ x ∂μ, (∑ c, g c) x = g (cell x) x := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ c, cell x ≠ c → g c x = 0 := ae_all_iff.mpr hs
  filter_upwards [lp_sum_ae μ g,hall] with x hx hz
  rw [hx, Finset.sum_eq_single (cell x)]
  · intro c _ hc
    exact hz c (Ne.symm hc)
  · simp

theorem level_inner (μ : Measure Ω) (cell : Ω → C)
    (z : Lp H 2 μ) (g : C → Lp H 2 μ)
    (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0)
    (he : ∀ c, inner ℂ (g c) (g c) = inner ℂ z (g c)) :
    inner ℂ (∑ c, g c) (∑ c, g c) = inner ℂ z (∑ c, g c) := by
  classical
  rw [inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [sum_inner, Finset.sum_eq_single c]
  · exact he c
  · intro d _ hd
    apply disjoint_L2_inner μ {x | cell x = d} {x | cell x = c}
    · rw [Set.disjoint_left]
      intro x hx hy
      exact hd (hx.symm.trans hy)
    · exact hs d
    · exact hs c
  · simp

theorem level_norm_sq (μ : Measure Ω) (cell : Ω → C)
    (g : C → Lp H 2 μ) (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0) :
    ‖∑ c, g c‖^2 = ∑ c, ‖g c‖^2 := by
  classical
  have h : inner ℂ (∑ c, g c) (∑ c, g c) = ∑ c, inner ℂ (g c) (g c) := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [sum_inner, Finset.sum_eq_single c]
    · intro d _ hd
      apply disjoint_L2_inner μ {x | cell x = d} {x | cell x = c}
      · rw [Set.disjoint_left]
        intro x hx hy
        exact hd (hx.symm.trans hy)
      · exact hs d
      · exact hs c
    · simp
  have hr : (inner ℂ (∑ c, g c) (∑ c, g c)).re = (∑ c, inner ℂ (g c) (g c)).re :=
    congrArg Complex.re h
  rw [Complex.re_sum] at hr
  have hn (w : Lp H 2 μ) : (inner ℂ w w).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  simpa only [hn] using hr

/-- Non-stopping cells contribute the zero L² element. Selection
uses the recursive size rule on the measured paths. -/
def selectedPiece (μ : Measure Ω) (cell : ℕ → Ω → C)
    (a : ℕ → C → ℝ) (j : ℕ) (g : C → Lp H 2 μ) (c : C) : Lp H 2 μ := by
  classical
  exact if ∃ x, cell j x = c ∧ sizeStop (fun n => a n (cell n x)) j then g c else 0

/-- Root-to-depth assembly on the measured tree. -/
theorem measured_root_energy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) (g : Fin (N+1) → C → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D) :
    let cell : ℕ → Ω → C := fun n x => ancestor n (leaf x)
    let a : ℕ → C → ℝ := fun n c => cellAverage ancestor
      (fun q => (μ {x | leaf x = q}).toReal) (leafMean μ leaf (fun x => ‖z x‖)) n c
    (∀ j c, ∀ᵐ x ∂μ, cell j.val x ≠ c → g j c x = 0) →
    (∀ j c, inner ℂ (g j c) (g j c) = inner ℂ z (g j c)) →
    (∀ j c, ∀ᵐ x ∂μ, cell j.val x = c → ‖g j c x‖ ≤ 4*D^5*a j.val c) →
    (∑ j, ∑ c, ‖selectedPiece μ cell a j.val (g j) c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  dsimp only
  intro hs he hc
  let cell : ℕ → Ω → C := fun n x => ancestor n (leaf x)
  let a : ℕ → C → ℝ := fun n c => cellAverage ancestor
      (fun q => (μ {x | leaf x = q}).toReal) (leafMean μ leaf (fun x => ‖z x‖)) n c
  let p : Fin (N+1) → C → Lp H 2 μ := fun j => selectedPiece μ cell a j.val (g j)
  let G : Fin (N+1) → Lp H 2 μ := fun j => ∑ c, p j c
  have ha (n : ℕ) (c : C) : 0 ≤ a n c := by
    dsimp [a,cellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro q _
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg)
      · exact le_rfl
    · apply Finset.sum_nonneg
      intro q _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have hp (j : Fin (N+1)) (c : C) : ∀ᵐ x ∂μ, cell j.val x ≠ c → p j c x = 0 := by
    dsimp [p,selectedPiece]
    split_ifs
    · exact hs j c
    · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero _ _ _
      filter_upwards [hz] with x hx _
      exact hx
  have hpe (j : Fin (N+1)) (c : C) : inner ℂ (p j c) (p j c) = inner ℂ z (p j c) := by
    dsimp [p,selectedPiece]
    split_ifs
    · exact he j c
    · simp
  have hpc (j : Fin (N+1)) (c : C) : ∀ᵐ x ∂μ,
      cell j.val x = c → ‖p j c x‖ ≤ 4*D^5*a j.val c := by
    dsimp [p,selectedPiece]
    split_ifs
    · exact hc j c
    · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero _ _ _
      filter_upwards [hz] with x hx _
      rw [hx,norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha _ _)
  have hGcap (j : Fin (N+1)) : ∀ᵐ x ∂μ, ‖G j x‖ ≤ 4*D^5*a j.val (cell j.val x) := by
    have hall := ae_all_iff.mpr (hpc j)
    filter_upwards [level_patch μ (cell j.val) (p j) (hp j),hall] with x hx hb
    change ‖(∑ c, p j c) x‖ ≤ _
    rw [hx]
    exact hb (cell j.val x) rfl
  have hGzero (j : Fin (N+1)) : ∀ᵐ x ∂μ,
      ¬ sizeStop (fun n => a n (cell n x)) j.val → G j x = 0 := by
    have hlocal (c : C) : ∀ᵐ x ∂μ, cell j.val x = c →
        ¬ sizeStop (fun n => a n (cell n x)) j.val → p j c x = 0 := by
      dsimp [p,selectedPiece]
      split_ifs with hsel
      · obtain ⟨y,hy,hstop⟩ := hsel
        filter_upwards [] with x hx hn
        exfalso
        apply hn
        apply (stop_prefix_congr (fun n => a n (cell n y)) (fun n => a n (cell n x)) j.val ?_).mp hstop
        intro n hn'
        exact congrArg (a n) (href n j.val hn' (leaf y) (leaf x) (hy.trans hx.symm))
      · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero _ _ _
        filter_upwards [hz] with x hx _ _
        exact hx
    have hall := ae_all_iff.mpr hlocal
    filter_upwards [level_patch μ (cell j.val) (p j) (hp j),hall] with x hx hb hn
    change (∑ c, p j c) x = 0
    rw [hx]
    exact hb (cell j.val x) rfl hn
  have hbound := measured_stopping_energy μ N leaf hm ancestor href z G D hD hGcap hGzero
    (fun j => level_inner μ (cell j.val) z (p j) (hp j) (hpe j))
  have hsum : (∑ j, ‖G j‖^2) = ∑ j, ∑ c, ‖p j c‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact level_norm_sq μ (cell j.val) (p j) (hp j)
  rw [hsum] at hbound
  exact hbound

end RootAssembly
end TrilinearHilbert

namespace TrilinearHilbert

theorem root_monotone (a : ℕ → ℝ) : Monotone (rootDepth a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rootDepth]
  split_ifs
  · exact (root_depth_le a n).trans (Nat.le_succ n)
  · exact le_rfl

theorem cut_is_stop {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (h : nextCut cell avg j T x < T) :
    sizeStop (fun n => avg n (cell n x)) (j+1+nextCut cell avg j T x) := by
  let k := nextCut cell avg j T x
  have he := first_stop_eligible (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      sizeStop (fun n => avg n (cell n y)) (j+1+i)) T x
  change (k ≤ T ∧ ∃ y, cell (j+1+k) y = cell (j+1+k) x ∧
    sizeStop (fun n => avg n (cell n y)) (j+1+k)) ∨ k = T at he
  rcases he with ⟨_,y,hy,hs⟩ | he
  · apply (stop_prefix_congr (fun n => avg n (cell n y))
      (fun n => avg n (cell n x)) (j+1+k) ?_).mp hs
    intro n hn
    rw [href n _ hn y x hy]
  · exact (ne_of_lt h he).elim

/-- A cut atom is contained in its original root. -/
theorem cut_inside_root {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    {y | cell (j+1+nextCut cell avg j T x) y = cell (j+1+nextCut cell avg j T x) x} ⊆
      {y | cell j y = cell j x} := by
  intro y hy
  exact href j _ (by omega) y x hy

/-- Every cut is either inside a retained row cell or disjoint from it. The horizon j+1+T includes an extra final
generation below the last
row depth j+T, as on p.10. No cut may straddle a retained row cell. -/
theorem cut_segment_alignment {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T n : ℕ) (x y : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (hn : n ≤ j+T) (howner : rootDepth (fun i => avg i (cell i y)) n = j) :
    let A : Set Ω := {z | cell (j+1+nextCut cell avg j T x) z = cell (j+1+nextCut cell avg j T x) x}
    let U : Set Ω := {z | cell n z = cell n y}
    A ⊆ U ∨ Disjoint A U := by
  dsimp only
  let k := nextCut cell avg j T x
  let d := j+1+k
  by_cases h : ∃ z, cell d z = cell d x ∧ cell n z = cell n y
  · obtain ⟨z,hzx,hzy⟩ := h
    have hnd : n < d := by
      by_contra hle
      have hdn : d ≤ n := by omega
      have hk : k < T := by dsimp [d] at hdn; omega
      have hs := cut_is_stop cell avg j T x href hk
      have hsz : sizeStop (fun i => avg i (cell i z)) d := by
        apply (stop_prefix_congr (fun i => avg i (cell i x))
          (fun i => avg i (cell i z)) d ?_).mp hs
        intro i hi
        rw [href i d hi x z hzx.symm]
      have hrz := (stop_iff_root (fun i => avg i (cell i z)) d).mp hsz
      have hmon := root_monotone (fun i => avg i (cell i z)) hdn
      have hsame := (path_prefix_congr (fun i => avg i (cell i z))
        (fun i => avg i (cell i y)) n (fun i hi => by rw [href i n hi z y hzy])).1
      rw [hrz,hsame,howner] at hmon
      dsimp [d] at hmon
      omega
    left
    intro w hw
    exact (href n d hnd.le w z (hw.trans hzx.symm)).trans hzy
  · right
    rw [Set.disjoint_left]
    intro z hz hz'
    exact h ⟨z,hz,hz'⟩

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- The weighted mass of an ancestor is exactly its measured mass. This
allows the dyadic half-length condition to be expressed on cells. -/
theorem ancestor_mass {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (parent : Q → C) (c : C)
    (hc : MeasurableSet {x | parent (leaf x) = c}) :
    (∑ q, if parent q = c then (μ {x | leaf x = q}).toReal else 0) =
      (μ {x | parent (leaf x) = c}).toReal := by
  have h := coarse_integral μ leaf hm parent c (fun _ => (1:ℝ))
    (integrable_const 1) hc
  simpa [integral_const,Measure.real,smul_eq_mul] using h.symm

/-- Real measured child-average inequality. The geometry is now just the
positive mass and half-mass equality of the two cells. -/
theorem measured_child_average {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (q : Q)
    (href : ∀ r, ancestor (n+1) r = ancestor (n+1) q → ancestor n r = ancestor n q)
    (hc : ∀ k c, MeasurableSet {x | ancestor k (leaf x) = c})
    (hpos : 0 < (μ {x | ancestor (n+1) (leaf x) = ancestor (n+1) q}).toReal)
    (hhalf : (μ {x | ancestor n (leaf x) = ancestor n q}).toReal =
      2*(μ {x | ancestor (n+1) (leaf x) = ancestor (n+1) q}).toReal) :
    cellAverage ancestor (fun r => (μ {x | leaf x = r}).toReal)
      (leafMean μ leaf f) (n+1) (ancestor (n+1) q) ≤
    2*cellAverage ancestor (fun r => (μ {x | leaf x = r}).toReal)
      (leafMean μ leaf f) n (ancestor n q) := by
  apply weighted_child_average ancestor _ _ n q
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => div_nonneg (integral_nonneg hf) ENNReal.toReal_nonneg) href
  · rw [ancestor_mass μ leaf hm (ancestor (n+1)) _ (hc _ _)]
    exact hpos
  · rw [ancestor_mass μ leaf hm (ancestor n) _ (hc _ _),
      ancestor_mass μ leaf hm (ancestor (n+1)) _ (hc _ _)]
    exact hhalf

end TrilinearHilbert

/-!
Finite positive-mass spatial instantiation of the stopping
representatives. Cut and retained-cell index sets are constructed
from the first-stop rule. The final family is in the common ambient L²
space.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

section StageCuts
variable {Ω C : Type*} [Fintype C]

/-- Nonempty cut cells inside the root, with depth part of the index. -/
def CutIndex (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) :=
  {p : Fin (T+1) × C // ∃ x : Ω, cell j x = c ∧
    nextCut cell avg j T x = p.1.val ∧ cell (j+1+p.1.val) x = p.2}

def cutSet (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) (p : CutIndex cell avg j T c) : Set Ω :=
  {x | cell (j+1+p.val.1.val) x = p.val.2}

/-- Nonempty retained cells in the size segment of this root. -/
def RowIndex (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) :=
  {p : Fin (j+T+1) × C // ∃ x : Ω, cell j x = c ∧ cell p.1.val x = p.2 ∧
    rootDepth (fun k => avg k (cell k x)) p.1.val = j}

def rowSet (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) (p : RowIndex cell avg j T c) : Set Ω :=
  {x | cell p.val.1.val x = p.val.2}

noncomputable instance (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) : Fintype (CutIndex cell avg j T c) := by
  classical
  unfold CutIndex
  infer_instance

noncomputable instance (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) : Fintype (RowIndex cell avg j T c) := by
  classical
  unfold RowIndex
  infer_instance

/-- Membership in a constructed cut fixes both its depth and its cell. -/
theorem cut_label (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (p : CutIndex cell avg j T c) (x : Ω)
    (hx : x ∈ cutSet cell avg j T c p) :
    nextCut cell avg j T x = p.val.1.val ∧ cell j x = c := by
  obtain ⟨y,hy,hk,hcell⟩ := p.property
  have hx' : cell (j+1+p.val.1.val) x = cell (j+1+p.val.1.val) y := hx.trans hcell.symm
  have hl := (next_cut_fiber cell avg j T href y x).2 (by simpa only [hk] using hx')
  exact ⟨(congrArg Prod.fst hl).trans hk, (href j _ (by omega) x y hx').trans hy⟩

/-- The cuts partition the root, including the extra final depth. -/
theorem cut_partition (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    (∀ x ∈ {x | cell j x = c}, ∃! p : CutIndex cell avg j T c,
      x ∈ cutSet cell avg j T c p) ∧
    (∀ p, cutSet cell avg j T c p ⊆ {x | cell j x = c}) ∧
    (∀ p s, p ≠ s → Disjoint (cutSet cell avg j T c p) (cutSet cell avg j T c s)) := by
  classical
  have hu (p s : CutIndex cell avg j T c) (x : Ω)
      (hp : x ∈ cutSet cell avg j T c p) (hs : x ∈ cutSet cell avg j T c s) : p = s := by
    have hk := (cut_label cell avg j T c href p x hp).1.symm.trans
      (cut_label cell avg j T c href s x hs).1
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext hk
    · change p.val.2 = s.val.2
      change cell (j+1+p.val.1.val) x = p.val.2 at hp
      change cell (j+1+s.val.1.val) x = s.val.2 at hs
      rw [hk] at hp
      exact hp.symm.trans hs
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let k := nextCut cell avg j T x
    let p : CutIndex cell avg j T c :=
      ⟨(⟨k, by have := next_cut_le cell avg j T x; dsimp [k]; omega⟩,
        cell (j+1+k) x), ⟨x,hx,rfl,rfl⟩⟩
    exact ⟨p,rfl,fun s hs => hu s p x hs rfl⟩
  · intro p x hx
    exact (cut_label cell avg j T c href p x hx).2
  · intro p s hne
    rw [Set.disjoint_left]
    intro x hp hs
    exact hne (hu p s x hp hs)

/-- Retained cells are contained in their root and are tiled by the
cut partition; no free alignment hypothesis remains. -/
theorem row_geometry (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    (∀ r : RowIndex cell avg j T c, rowSet cell avg j T c r ⊆ {x | cell j x = c}) ∧
    (∀ (p : CutIndex cell avg j T c) (r : RowIndex cell avg j T c),
      cutSet cell avg j T c p ⊆ rowSet cell avg j T c r ∨
      Disjoint (cutSet cell avg j T c p) (rowSet cell avg j T c r)) := by
  constructor
  · intro r x hx
    obtain ⟨y,hy,hcell,ho⟩ := r.property
    have hj : j ≤ r.val.1.val := ho.symm.le.trans (root_depth_le _ _)
    exact (href j _ hj x y (hx.trans hcell.symm)).trans hy
  · intro p r
    obtain ⟨x,hx,hk,hxc⟩ := p.property
    obtain ⟨y,hy,hyc,ho⟩ := r.property
    have hn : r.val.1.val ≤ j+T := by have := r.val.1.isLt; omega
    have h := cut_segment_alignment cell avg j T r.val.1.val x y href hn ho
    simpa only [hk,hxc,hyc,cutSet,rowSet] using h

end StageCuts

section StageMeasured
variable {Ω Q C : Type*} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C]

/-- Every ancestor fiber is measurable by a finite union of terminal
fibers, independent of the values taken by the continuous input. -/
theorem cell_measurable (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C) (k : ℕ) (c : C) :
    MeasurableSet {x | ancestor k (leaf x) = c} := by
  classical
  have he : {x | ancestor k (leaf x) = c} =
      ⋃ q : Q, if ancestor k q = c then {x | leaf x = q} else ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hx; exact ⟨leaf x, by simp [hx]⟩
    · rintro ⟨q,hq⟩
      by_cases h : ancestor k q = c
      · have heq : leaf x = q := by simpa [h] using hq
        rwa [heq]
      · simp [h] at hq
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact hm q
  · exact MeasurableSet.empty

/-- Positivity of any occupied ancestor fiber follows from terminal
positivity and measure monotonicity; no positive cut premise is needed. -/
theorem cell_mass_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    (leaf : Ω → Q) (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C) (k : ℕ) (x : Ω) :
    0 < (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal := by
  have hsub : {y | leaf y = leaf x} ⊆ {y | ancestor k (leaf y) = ancestor k (leaf x)} := by
    intro y hy
    exact congrArg (ancestor k) hy
  exact (hpos (leaf x)).trans_le (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))

/-- The mean used in the stopping rule is the normalized integral. -/
def stageMean {H : Type*} [NormedAddCommGroup H] (μ : Measure Ω)
    (leaf : Ω → Q) (ancestor : ℕ → Q → C) (z : Lp H 2 μ) : ℕ → C → ℝ :=
  cellAverage ancestor (fun q => (μ {x | leaf x = q}).toReal)
    (leafMean μ leaf (fun x => ‖z x‖))

theorem mean_eq {H : Type*} [NormedAddCommGroup H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C) (z : Lp H 2 μ) (k : ℕ) (c : C) :
    stageMean μ leaf ancestor z k c = stageAverage μ {x | ancestor k (leaf x) = c} z := by
  exact coarse_average μ leaf hm hpos ancestor k c (fun x => ‖z x‖)
    ((Lp.memLp z).integrable (by norm_num)).norm (cell_measurable leaf hm ancestor k c)

/-- Construct the entire root representative, including the local
average caps, from the balanced measured tree and original column data. The only geometric mass input is the
equal-halving relation. The path
budget is stated almost everywhere, as in the paper. -/
theorem root_representative {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (leaf : Ω → Q) (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (j T : ℕ) (c : C) (z : Lp (ColumnValue n) 2 μ)
    (hhalf : ∀ k < j+T+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d → {x | ancestor k (leaf x) = d} ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (hroot : ∃ x, ancestor j (leaf x) = c ∧
      sizeStop (fun k => stageMean μ leaf ancestor z k (ancestor k (leaf x))) j) :
    let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
    let a := stageMean μ leaf ancestor z
    let A := cutSet cell a j T c
    let u := rowSet cell a j T c
    let m : RowIndex cell a j T c → Finset (Fin n) := fun r => mask r.val.1.val r.val.2
    let g := stageRepresentative μ A u m (privateColumn φ ε)
      (fun p => cell_measurable leaf hm ancestor _ _) hφ z
    (∀ᵐ x ∂μ, cell j x ≠ c → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a j c) ∧
    (∀ r : RowIndex cell a j T c,
      let ψ : Fin n → Ω → ColumnValue n := fun i => if i ∈ m r then (u r).indicator (privateColumn φ ε i) else 0
      let hψ : ∀ i, MemLp (ψ i) 2 μ := fun i => by
        classical
        dsimp [ψ]; split_ifs
        · exact (hφ i).indicator (cell_measurable leaf hm ancestor _ _).nullMeasurableSet
        · exact MemLp.zero
      columnProjection (l2Columns μ ψ hψ) g = columnProjection (l2Columns μ ψ hψ) z) := by
  classical
  dsimp only
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := stageMean μ leaf ancestor z
  let A := cutSet cell a j T c
  let u := rowSet cell a j T c
  let m : RowIndex cell a j T c → Finset (Fin n) := fun r => mask r.val.1.val r.val.2
  have hmeas : ∀ k d, MeasurableSet {x | cell k x = d} := cell_measurable leaf hm ancestor
  have hrf : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y :=
    fun i k hik x y h => href i k hik (leaf x) (leaf y) h
  obtain ⟨hpart,hsub,hd⟩ := cut_partition cell a j T c hrf
  obtain ⟨hu,halign⟩ := row_geometry cell a j T c hrf
  have ha (k : ℕ) (d : C) : 0 ≤ a k d := by
    change 0 ≤ stageMean μ leaf ancestor z k d
    rw [mean_eq μ leaf hm hpos ancestor z k d]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have hmass (p : CutIndex cell a j T c) : 0 < (μ (A p)).toReal := by
    obtain ⟨x,_,_,hx⟩ := p.property
    change 0 < (μ {y | cell (j+1+p.val.1.val) y = p.val.2}).toReal
    rw [← hx]
    exact cell_mass_pos μ leaf hpos ancestor _ x
  have hcapavg (p : CutIndex cell a j T c) : stageAverage μ (A p) z ≤ 4*a j c := by
    obtain ⟨x,hx,hk,hxc⟩ := p.property
    obtain ⟨y,hy,hstop⟩ := hroot
    have hs : sizeStop (fun k => a k (cell k x)) j :=
      (stop_prefix_congr (fun k => a k (cell k y)) (fun k => a k (cell k x)) j
        (fun k hk' => by rw [hrf k j hk' y x (hy.trans hx.symm)])).mp hstop

    -- prefix is used; extend the path by its last value past the cut.
    let k := nextCut cell a j T x
    have hr := root_persists (fun l => a l (cell l x)) j k
      (fun i hi => no_stop_before_cut cell a j T x i hi)
    rw [(stop_iff_root _ j).mp hs] at hr
    have hlim : k ≤ T := next_cut_le cell a j T x
    have hp := cell_mass_pos μ leaf hpos ancestor (j+k+1) x
    have hc := measured_child_average μ leaf hm ancestor (fun y => ‖z y‖)
      (fun _ => norm_nonneg _) (j+k) (leaf x)
      (fun r h => href _ _ (Nat.le_succ _) r (leaf x) h) hmeas hp
      (hhalf (j+k) (by omega) x)
    have hb := cut_average (fun l => a l (cell l x)) (fun l => ha l (cell l x)) (j+k) hc
    rw [hr] at hb
    change a (j+k+1) (cell (j+k+1) x) ≤ 4*a j (cell j x) at hb
    rw [show j+k+1 = j+1+k by omega, show k = p.val.1.val from hk, hxc, hx] at hb
    exact (mean_eq μ leaf hm hpos ancestor z (j+1+p.val.1.val) p.val.2).symm.le.trans hb
  have hbm (r : RowIndex cell a j T c) (i : Fin n) (hi : i ∈ m r) : u r ⊆ birth i :=
    hbirth _ _ i hi
  have hactive (p : CutIndex cell a j T c) (x : Ω) (hx : x ∈ A p) (i : Fin n)
      (hi : i ∈ cutMask A u m p) : x ∈ birth i := by
    simp only [cutMask,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    obtain ⟨r,hr,hi⟩ := hi
    exact hbm r i hi (hr hx)
  have hcard (p : CutIndex cell a j T c) : ((cutMask A u m p).card : ℝ) ≤ D := by
    by_contra hn
    have hzero : ∀ᵐ x ∂μ, x ∉ A p := by
      filter_upwards [hpath] with x hx hmem
      exact hn (cut_mask_card A u m birth p x hmem D hbm hx)
    rw [ae_iff] at hzero
    have hz : μ (A p) = 0 := by simpa using hzero
    have hh := hmass p
    rw [hz, ENNReal.toReal_zero] at hh
    exact (lt_irrefl 0 hh)
  have hbc (p : CutIndex cell a j T c) : ∀ᵐ x ∂μ, x ∈ A p →
      ∀ i ∈ cutMask A u m p, ‖privateColumn φ ε i x‖ ≤ D := by
    filter_upwards [ae_all_iff.mpr hcol] with x hx hmem i hi
    exact hx i (hactive p x hmem i hi)
  obtain ⟨hs,he,hb⟩ := private_segment_bounds μ A {x | cell j x = c} u m φ ε
    (fun p => hmeas _ _) hφ hd hsub hmass z D (a j c) (by linarith) (ha j c) hε hcapavg hcard hbc
  refine ⟨hs,he,hb,?_⟩
  intro r
  exact segment_refit μ A {x | cell j x = c} u m (privateColumn φ ε)
    (fun p => hmeas _ _) hφ hd hpart hsub hu (fun r => hmeas _ _) halign r z

end StageMeasured
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

section StageAssembly
variable {Ω Q C : Type*} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C]

/-- The representative at a stopping root, and zero at every
unselected cell. No local representative is supplied as a parameter. -/
def rootPiece {n : ℕ} (μ : Measure Ω) (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (z : Lp (ColumnValue n) 2 μ) (mask : ℕ → C → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (j : Fin (N+1)) (c : C) : Lp (ColumnValue n) 2 μ := by
  classical
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := stageMean μ leaf ancestor z
  exact if ∃ x, cell j.val x = c ∧ sizeStop (fun k => a k (cell k x)) j.val then
    stageRepresentative μ (cutSet cell a j.val (N-j.val) c)
      (rowSet cell a j.val (N-j.val) c)
      (fun r => mask r.val.1.val r.val.2) (privateColumn φ ε)
      (fun p => cell_measurable leaf hm ancestor _ _) hφ z
    else 0

/-- The paper's logarithmic moment-representative energy bound on a
balanced measured tree. All cut support, energy and average caps are
obtained from the preceding construction. The half-mass and leaf
positivity hypotheses refer only to the finite underlying geometry. -/
theorem root_energy {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ)
    (leaf : Ω → Q) (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (ColumnValue n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d → {x | ancestor k (leaf x) = d} ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D) :
    (∑ j : Fin (N+1), ∑ c : C, ‖rootPiece μ N leaf hm ancestor z mask φ ε hφ j c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := stageMean μ leaf ancestor z
  let g := rootPiece μ N leaf hm ancestor z mask φ ε hφ
  have ha (k : ℕ) (c : C) : 0 ≤ a k c := by
    change 0 ≤ stageMean μ leaf ancestor z k c
    rw [mean_eq μ leaf hm hpos ancestor z k c]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have hlocal (j : Fin (N+1)) (c : C) :
      (∀ᵐ x ∂μ, cell j.val x ≠ c → g j c x = 0) ∧
      (inner ℂ (g j c) (g j c) = inner ℂ z (g j c)) ∧
      (∀ᵐ x ∂μ, ‖g j c x‖ ≤ 4*D^5*a j.val c) := by
    by_cases hs : ∃ x, cell j.val x = c ∧ sizeStop (fun k => a k (cell k x)) j.val
    · have h := root_representative μ leaf hm hpos ancestor href j.val (N-j.val) c z
        (fun k hk x => hhalf k (by have hj := j.isLt; omega) x)
        mask birth φ ε hφ D hD hε hbirth hpath hcol hs
      have hg : g j c = stageRepresentative μ (cutSet cell a j.val (N-j.val) c)
          (rowSet cell a j.val (N-j.val) c) (fun r => mask r.val.1.val r.val.2)
          (privateColumn φ ε) (fun p => cell_measurable leaf hm ancestor _ _) hφ z := by
        dsimp [g,rootPiece]
        rw [if_pos hs]
      rw [hg]
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · have hg : g j c = 0 := by
        dsimp [g,rootPiece]
        rw [if_neg hs]
      rw [hg]
      have hz : (fun x => (0 : Lp (ColumnValue n) 2 μ) x) =ᵐ[μ] (fun _ => (0:ColumnValue n)) := Lp.coeFn_zero _ _ _
      refine ⟨?_,by simp,?_⟩
      · filter_upwards [hz] with x hx _
        exact hx
      · filter_upwards [hz] with x hx
        rw [hx,norm_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha _ _)
  have he := measured_root_energy μ N leaf hm ancestor href z g D hD
    (fun j c => (hlocal j c).1) (fun j c => (hlocal j c).2.1)
    (fun j c => by filter_upwards [(hlocal j c).2.2] with x hx _; exact hx)
  have hsel (j : Fin (N+1)) (c : C) : selectedPiece μ cell a j.val (g j) c = g j c := by
    by_cases hs : ∃ x, cell j.val x = c ∧ sizeStop (fun k => a k (cell k x)) j.val
    · simp [selectedPiece,hs]
    · have hg : g j c = 0 := by
        dsimp [g,rootPiece]
        rw [if_neg hs]
      simp [selectedPiece,hs,hg]
  change (∑ j : Fin (N+1), ∑ c : C, ‖selectedPiece μ cell a j.val (g j) c‖^2) ≤ _ at he
  simpa only [hsel,g] using he

end StageAssembly

section StageLebesgue
/-- The mass of a nonempty half-open subinterval in the root-restricted
Lebesgue measure is its length. -/
theorem interval_mass (J : Set ℝ) (l r : ℝ) (hlr : l ≤ r)
    (hsub : Set.Ico l r ⊆ J) :
    ((volume.restrict J) (Set.Ico l r)).toReal = r-l := by
  rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]

/-- Both dyadic children have half the parent mass in the ambient
root measure. Applied to identified cell fibers, this discharges the
balanced-tree mass relation of the preceding energy theorem. -/
theorem interval_half_mass (J : Set ℝ) (l r : ℝ) (hlr : l < r)
    (hsub : Set.Ico l r ⊆ J) :
    let m := (l+r)/2
    ((volume.restrict J) (Set.Ico l r)).toReal =
      2*((volume.restrict J) (Set.Ico l m)).toReal ∧
    ((volume.restrict J) (Set.Ico l r)).toReal =
      2*((volume.restrict J) (Set.Ico m r)).toReal := by
  dsimp only
  have hleft : Set.Ico l ((l+r)/2) ⊆ Set.Ico l r := by
    intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
  have hright : Set.Ico ((l+r)/2) r ⊆ Set.Ico l r := by
    intro x hx; exact ⟨by linarith [hx.1],hx.2⟩
  rw [interval_mass J l r hlr.le hsub,
      interval_mass J l ((l+r)/2) (by linarith) (hleft.trans hsub),
      interval_mass J ((l+r)/2) r (by linarith) (hright.trans hsub)]
  constructor <;> ring
end StageLebesgue
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Private-coordinate motion uses only the lower amplitude bound. -/
theorem private_motion_sq {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (c d : Fin n → ℂ)
    (D b : ℝ) (hD : 0 < D) (hb : 0 ≤ b) (hε : ∀ i, 1/D ≤ ε i)
    (hm : b ≤ l2Norm (c-d)) (x : Ω) :
    (D⁻¹*b)^2 ≤ ‖(∑ i, c i • privateColumn φ ε i x) -
      (∑ i, d i • privateColumn φ ε i x)‖^2 := by
  have hsum : (∑ i, c i • privateColumn φ ε i x) -
      (∑ i, d i • privateColumn φ ε i x) =
      ∑ i, (c-d) i • privateColumn φ ε i x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [sub_smul]
  have hn : ‖∑ i, (c-d) i • privateColumn φ ε i x‖ =
      l2Norm (privateColumnsSynthesis (φ x) ε (c-d)) := by
    simpa only [EuclideanSpace.norm_eq,private_synthesis_coords,l2Norm]
  have hl := private_energy_lower_bound ε (fun i => ‖(c-d) i‖) D hD hε
  simp only [mul_pow] at hl
  have hEq : (∑ i, (‖(c-d) i‖/D)^2) = (∑ i, ‖(c-d) i‖^2)/D^2 := by
    simp only [div_pow,Finset.sum_div]
  rw [hEq] at hl
  have hsq : b^2 ≤ (l2Norm (c-d))^2 := (sq_le_sq₀ hb (l2_nonneg _)).mpr hm
  calc
    (D⁻¹*b)^2 = b^2/D^2 := by ring
    _ ≤ (l2Norm (c-d))^2/D^2 := div_le_div_of_nonneg_right hsq (sq_nonneg D)
    _ ≤ _ := by
      rw [hsum,hn,synthesis_energy,l2_sq]
      linarith [sq_nonneg ‖∑ i, (c-d) i * φ x i‖]

/-- A pointwise bound on a representative gives the exact restricted
L² energy cap used in the length/energy restart packing argument. -/
theorem restricted_energy_cap {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (g : Lp H 2 μ) (B : ℝ) (hb : 0 ≤ B)
    (hcap : ∀ᵐ x ∂μ, x ∈ R → ‖g x‖ ≤ B) :
    ‖restrictL2 μ R hR g‖^2 ≤ B^2*(μ R).toReal := by
  let z := restrictL2 μ R hR g
  have hi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)
  have h := integral_mono_ae hi ((integrable_const (B^2)).indicator hR) (by
    filter_upwards [restrict_ae μ R hR g,hcap] with x hx hbound
    change ‖z x‖^2 ≤ R.indicator (fun _ => B^2) x
    rw [hx]
    by_cases hmem : x ∈ R
    · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
      exact (sq_le_sq₀ (norm_nonneg _) hb).mpr (hbound hmem)
    · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem]
      simp)
  rw [integral_indicator hR,integral_const] at h
  rw [L2_norm_sq_integral μ]
  simpa [Measure.real,smul_eq_mul,mul_comm,z] using h

/-- Integrated cost of T L² increments on the restart union. -/
theorem increment_cost {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (T : ℕ) (δ : Fin T → Lp H 2 μ) (B : ℝ)
    (hlarge : ∀ k, ∀ᵐ x ∂μ, x ∈ R → B^2 ≤ ‖δ k x‖^2) :
    (T:ℝ)*B^2*(μ R).toReal ≤ ∑ k, ‖δ k‖^2 := by
  have hstep (k : Fin T) : B^2*(μ R).toReal ≤ ‖δ k‖^2 := by
    have hi : Integrable (fun x => ‖δ k x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (δ k)).aestronglyMeasurable).mp (Lp.memLp (δ k))
    have h := integral_mono_ae ((integrable_const (B^2)).indicator hR) hi (by
      filter_upwards [hlarge k] with x hx
      by_cases hmem : x ∈ R
      · rw [Set.indicator_of_mem hmem]; exact hx hmem
      · rw [Set.indicator_of_notMem hmem]; positivity)
    rw [integral_indicator hR,integral_const] at h
    rw [L2_norm_sq_integral μ]
    simpa [Measure.real,smul_eq_mul,mul_comm] using h
  calc
    _ = ∑ _k : Fin T, B^2*(μ R).toReal := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hstep k)

/-- Both restart budgets follow for L² data. The a.e. synthesis
identification and the L² variation inequality are explicit remaining
anchor-construction premises. The representative cap and private
amplitude lower bound are the only quantitative column inputs. -/
theorem restart_budgets {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R S : Set Ω)
    (hR : MeasurableSet R) (hS : MeasurableSet S) (T : ℕ) (hT : 0 < T)
    (g : Lp (ColumnValue n) 2 μ) (δ : Fin T → Lp (ColumnValue n) 2 μ)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (c d : Fin T → Ω → Fin n → ℂ) (D a τ V : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ) (hV : 0 ≤ V)
    (hε : ∀ i, 1/D ≤ ε i)
    (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (hmove : ∀ k, ∀ᵐ x ∂μ, x ∈ S → τ*a ≤ l2Norm (c k x-d k x))
    (hsyn : ∀ k, ∀ᵐ x ∂μ, x ∈ S → δ k x =
      (∑ i, c k x i • privateColumn φ ε i x) -
        (∑ i, d k x i • privateColumn φ ε i x))
    (hvariation : (∑ k, ‖δ k‖^2) ≤ V*‖restrictL2 μ R hR g‖^2) :
    (μ S).toReal ≤ (V*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2))*(μ R).toReal ∧
    ‖restrictL2 μ S hS g‖^2 ≤ (V*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2))*
      ‖restrictL2 μ R hR g‖^2 := by
  have hlarge (k : Fin T) : ∀ᵐ x ∂μ, x ∈ S → (D⁻¹*τ*a)^2 ≤ ‖δ k x‖^2 := by
    filter_upwards [hmove k,hsyn k] with x hm hs hmem
    rw [hs hmem,show D⁻¹*τ*a = D⁻¹*(τ*a) by ring]
    exact private_motion_sq φ ε (c k x) (d k x) D (τ*a) hD
      (mul_nonneg hτ.le ha.le) hε (hm hmem) x
  have hcost := (increment_cost μ S hS T δ (D⁻¹*τ*a) hlarge).trans hvariation
  have hstep : ((T:ℝ)*(D⁻¹*τ)^2)*a^2*(μ S).toReal ≤ V*‖restrictL2 μ R hR g‖^2 := by
    convert hcost using 1 <;> ring
  have hcapR : ‖restrictL2 μ R hR g‖^2 ≤ (4*D^5)^2*a^2*(μ R).toReal := by
    have h := restricted_energy_cap μ R hR g (4*D^5*a) (by positivity)
      (by filter_upwards [hcap] with x hx _; exact hx)
    simpa only [mul_pow] using h
  have hcapS : ‖restrictL2 μ S hS g‖^2 ≤ (4*D^5)^2*a^2*(μ S).toReal := by
    have h := restricted_energy_cap μ S hS g (4*D^5*a) (by positivity)
      (by filter_upwards [hcap] with x hx _; exact hx)
    simpa only [mul_pow] using h
  have hcostpos : 0 < (T:ℝ)*(D⁻¹*τ)^2 := by
    have ht : 0 < (T:ℝ) := by exact_mod_cast hT
    positivity
  exact anchor_restart_budgets (μ S).toReal (μ R).toReal
    (‖restrictL2 μ R hR g‖^2) (‖restrictL2 μ S hS g‖^2) a (4*D^5)
    ((T:ℝ)*(D⁻¹*τ)^2) V hcostpos ha hV hstep hcapR hcapS

end TrilinearHilbert

/-!
The ambient measure is
volume restricted to an arbitrary half-open root. All Boolean leaf words
have positive mass.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def stageWidth (r : ℝ) (k : ℕ) : ℝ := r/(2:ℝ)^k

theorem width_pos (r : ℝ) (hr : 0 < r) (k : ℕ) : 0 < stageWidth r k := by
  unfold stageWidth
  positivity

theorem width_succ (r : ℝ) (k : ℕ) : stageWidth r k = 2*stageWidth r (k+1) := by
  unfold stageWidth
  rw [pow_succ]
  field_simp <;> ring

noncomputable def pathLeft (l r : ℝ) (p : ℕ → Bool) : ℕ → ℝ
  | 0 => l
  | k+1 => if p k then pathLeft l r p k + stageWidth r (k+1)
      else pathLeft l r p k

noncomputable def walkLeft (l r x : ℝ) : ℕ → ℝ
  | 0 => l
  | k+1 => if x < walkLeft l r x k + stageWidth r (k+1) then
      walkLeft l r x k else walkLeft l r x k + stageWidth r (k+1)

noncomputable def walkBit (l r x : ℝ) (k : ℕ) : Bool :=
  if x < walkLeft l r x k + stageWidth r (k+1) then false else true

noncomputable def pathInterval (l r : ℝ) (p : ℕ → Bool) (k : ℕ) : Set ℝ :=
  Set.Ico (pathLeft l r p k) (pathLeft l r p k + stageWidth r k)

theorem path_left_congr (l r : ℝ) (p q : ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, p i = q i) : pathLeft l r p k = pathLeft l r q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pathLeft,pathLeft,h k (by omega),ih (fun i hi => h i (by omega))]

theorem walk_left_eq (l r x : ℝ) (k : ℕ) :
    pathLeft l r (walkBit l r x) k = walkLeft l r x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pathLeft,walkLeft,ih]
    unfold walkBit
    split_ifs <;> simp_all

theorem path_interval_subset_parent (l r : ℝ) (hr : 0 < r)
    (p : ℕ → Bool) (k : ℕ) :
    pathInterval l r p (k+1) ⊆ pathInterval l r p k := by
  have hw := width_succ r k
  have hpos := width_pos r hr (k+1)
  intro x hx
  change pathLeft l r p (k+1) ≤ x ∧
    x < pathLeft l r p (k+1)+stageWidth r (k+1) at hx
  change pathLeft l r p k ≤ x ∧ x < pathLeft l r p k+stageWidth r k
  rw [pathLeft] at hx
  cases h : p k <;> simp [h] at hx <;>
    constructor <;> linarith [hx.1,hx.2]

theorem path_interval_subset_root (l r : ℝ) (hr : 0 < r)
    (p : ℕ → Bool) (k : ℕ) : pathInterval l r p k ⊆ Set.Ico l (l+r) := by
  induction k with
  | zero => simp [pathInterval,pathLeft,stageWidth]
  | succ k ih => exact (path_interval_subset_parent l r hr p k).trans ih

/-- A root point belongs to the depth-k dyadic interval if and only if
its first k decisions agree with the interval's path. -/
theorem path_interval_iff (l r x : ℝ) (hr : 0 < r)
    (hx : x ∈ Set.Ico l (l+r)) (p : ℕ → Bool) (k : ℕ) :
    x ∈ pathInterval l r p k ↔ ∀ i < k, walkBit l r x i = p i := by
  induction k with
  | zero => simpa [pathInterval,pathLeft,stageWidth] using hx
  | succ k ih =>
    have hw := width_succ r k
    have hpos := width_pos r hr (k+1)
    constructor
    · intro hchild
      have hpar := path_interval_subset_parent l r hr p k hchild
      have hpre := ih.mp hpar
      have hleft : walkLeft l r x k = pathLeft l r p k :=
        (walk_left_eq l r x k).symm.trans (path_left_congr l r _ p k hpre)
      intro i hi
      by_cases he : i = k
      · subst i
        change pathLeft l r p (k+1) ≤ x ∧
          x < pathLeft l r p (k+1)+stageWidth r (k+1) at hchild
        rw [pathLeft] at hchild
        unfold walkBit
        rw [hleft]
        cases hp : p k
        · simp [hp] at hchild
          rw [if_pos hchild.2]
        · simp [hp] at hchild
          rw [if_neg (not_lt.mpr hchild.1)]
      · exact hpre i (by omega)
    · intro hpre
      have hpar := ih.mpr (fun i hi => hpre i (by omega))
      have hleft : walkLeft l r x k = pathLeft l r p k :=
        (walk_left_eq l r x k).symm.trans
          (path_left_congr l r _ p k (fun i hi => hpre i (by omega)))
      have hb := hpre k (by omega)
      unfold walkBit at hb
      rw [hleft] at hb
      change pathLeft l r p k ≤ x ∧ x < pathLeft l r p k+stageWidth r k at hpar
      change pathLeft l r p (k+1) ≤ x ∧
        x < pathLeft l r p (k+1)+stageWidth r (k+1)
      rw [pathLeft]
      cases hp : p k
      · have h : x < pathLeft l r p k + stageWidth r (k+1) := by
          by_contra hn
          simp [hn,hp] at hb
        simpa [hp] using (show pathLeft l r p k ≤ x ∧ x < pathLeft l r p k+stageWidth r (k+1) from ⟨hpar.1,h⟩)
      · have h : ¬ x < pathLeft l r p k + stageWidth r (k+1) := by
          intro ht
          simp [ht,hp] at hb
        simpa [hp] using (show pathLeft l r p k+stageWidth r (k+1) ≤ x ∧
          x < pathLeft l r p k+stageWidth r (k+1)+stageWidth r (k+1) from
          ⟨le_of_not_gt h,by linarith [hpar.2]⟩)

/-- All Boolean words of a fixed length index the terminal cells. Points outside the ambient root are assigned the
zero word; this changes
no mass in the root-restricted Lebesgue measure. -/
noncomputable def realLeaf (l r : ℝ) (L : ℕ) (x : ℝ) : Fin L → Bool :=
  if x ∈ Set.Ico l (l+r) then fun i => walkBit l r x i.val else fun _ => false

noncomputable def wordPath {L : ℕ} (p : Fin L → Bool) (i : ℕ) : Bool :=
  if h : i < L then p ⟨i,h⟩ else false

noncomputable def wordAncestor {L : ℕ} (k : ℕ) (p : Fin L → Bool) : Fin L → Bool :=
  fun i => if i.val < k then p i else false

theorem word_refines {L : ℕ} : ∀ i j, i ≤ j → ∀ p q : Fin L → Bool,
    wordAncestor j p = wordAncestor j q →
    wordAncestor i p = wordAncestor i q := by
  intro i j hij p q he
  funext t
  by_cases ht : t.val < i
  · have ht' : t.val < j := lt_of_lt_of_le ht hij
    have h := congrFun he t
    simpa [wordAncestor,ht,ht'] using h
  · simp [wordAncestor,ht]

/-- The ancestor fiber, intersected with the ambient root, is exactly the
specified half-open dyadic interval, including the endpoint convention. -/
theorem real_fiber_inter {L : ℕ} (l r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k ≤ L)
    (p : Fin L → Bool) :
    {x | wordAncestor k (realLeaf l r L x) = wordAncestor k p} ∩ Set.Ico l (l+r) =
      pathInterval l r (wordPath p) k := by
  ext x
  constructor
  · rintro ⟨he,hx⟩
    apply (path_interval_iff l r x hr hx _ k).mpr
    intro i hi
    have hiL : i < L := hi.trans_le hk
    have h := congrFun he ⟨i,hiL⟩
    simpa [realLeaf,hx,wordAncestor,hi,wordPath,hiL] using h
  · intro hx
    have hroot := path_interval_subset_root l r hr _ k hx
    refine ⟨?_,hroot⟩
    change wordAncestor k (realLeaf l r L x) = wordAncestor k p
    funext i
    by_cases hi : i.val < k
    · have h := (path_interval_iff l r x hr hroot _ k).mp hx i.val hi
      simpa [realLeaf,hroot,wordAncestor,hi,wordPath,i.isLt] using h
    · simp [wordAncestor,hi]

/-- A terminal fiber is the leaf interval plus, for the zero word
only, the complement of the root. This proves global measurability. -/
theorem real_leaf_measurable (l r : ℝ) (hr : 0 < r) (L : ℕ) (p : Fin L → Bool) :
    MeasurableSet {x | realLeaf l r L x = p} := by
  classical
  have hid (q : Fin L → Bool) : wordAncestor L q = q := by
    funext i; simp [wordAncestor,i.isLt]
  have he := real_fiber_inter l r hr L le_rfl p
  simp only [hid] at he
  have hset : {x | realLeaf l r L x = p} =
      pathInterval l r (wordPath p) L ∪
        (if (fun _ : Fin L => false) = p then (Set.Ico l (l+r))ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Set.Ico l (l+r)
    · have hiff : x ∈ {x | realLeaf l r L x = p} ↔
          x ∈ pathInterval l r (wordPath p) L := by
        rw [← he]; simp [hx]
      simp only [Set.mem_union]
      rw [hiff]
      split_ifs <;> simp [hx]
    · have hn : x ∉ pathInterval l r (wordPath p) L :=
        fun h => hx (path_interval_subset_root l r hr _ L h)
      have hx' : ¬(l ≤ x ∧ x < l+r) := hx
      by_cases hz : (fun _ : Fin L => false) = p
      · simp [realLeaf,hx',hn,hz]
        exact fun h1 h2 => absurd ⟨h1,h2⟩ hx'
      · simp [realLeaf,hx',hn,hz]
  rw [hset]
  apply MeasurableSet.union measurableSet_Ico
  split_ifs
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.empty

/-- Exact measured mass of every occupied ancestor, independent of the
particular terminal point used to specify the ancestor. -/
theorem real_ancestor_mass {L : ℕ} (l r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k ≤ L)
    (p : Fin L → Bool) :
    ((volume.restrict (Set.Ico l (l+r)))
      {x | wordAncestor k (realLeaf l r L x) = wordAncestor k p}).toReal =
        stageWidth r k := by
  have hm := cell_measurable (realLeaf l r L)
    (real_leaf_measurable l r hr L) wordAncestor k (wordAncestor k p)
  rw [Measure.restrict_apply hm,real_fiber_inter l r hr k hk p]
  unfold pathInterval
  rw [Real.volume_Ico]
  rw [show pathLeft l r (wordPath p) k+stageWidth r k-
    pathLeft l r (wordPath p) k = stageWidth r k by ring]
  exact ENNReal.toReal_ofReal (width_pos r hr k).le

theorem real_leaf_mass (l r : ℝ) (hr : 0 < r) (L : ℕ) (p : Fin L → Bool) :
    0 < ((volume.restrict (Set.Ico l (l+r))) {x | realLeaf l r L x = p}).toReal := by
  have h := real_ancestor_mass l r hr L le_rfl p
  have hid (q : Fin L → Bool) : wordAncestor L q = q := by
    funext i; simp [wordAncestor,i.isLt]
  simp only [hid] at h
  rw [h]
  exact width_pos r hr L

/-- Root-restricted Lebesgue geometry, with a full finite terminal
partition at depth N+1, satisfies the balanced measured-tree hypotheses. -/
theorem real_half_mass (l r : ℝ) (hr : 0 < r) (N k : ℕ) (hk : k < N+1) (x : ℝ) :
    ((volume.restrict (Set.Ico l (l+r)))
      {y | wordAncestor k (realLeaf l r (N+1) y) =
        wordAncestor k (realLeaf l r (N+1) x)}).toReal =
    2*((volume.restrict (Set.Ico l (l+r)))
      {y | wordAncestor (k+1) (realLeaf l r (N+1) y) =
        wordAncestor (k+1) (realLeaf l r (N+1) x)}).toReal := by
  rw [real_ancestor_mass l r hr k hk.le,
    real_ancestor_mass l r hr (k+1) (by omega)]
  exact width_succ r k

theorem real_root_energy {n : ℕ} (l r : ℝ) (hr : 0 < r) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+r)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → (Fin (N+1) → Bool) → Finset (Fin n)) (birth : Fin n → Set ℝ)
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d →
      {x | wordAncestor k (realLeaf l r (N+1) x) = d} ∩ Set.Ico l (l+r) ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D) :
    (∑ j : Fin (N+1), ∑ c : Fin (N+1) → Bool,
      ‖rootPiece μ N (realLeaf l r (N+1))
        (real_leaf_measurable l r hr (N+1)) wordAncestor z mask φ ε hφ j c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  -- Outside-root points carry no measure. Extending births there lets
  -- the abstract cut construction use literal set inclusions without
  -- strengthening the paper's assumptions inside the root.
  let J := Set.Ico l (l+r)
  let B : Fin n → Set ℝ := fun i => birth i ∪ Jᶜ
  have hJ : ∀ᵐ x ∂μ, x ∈ J := by
    rw [hμ]
    exact ae_restrict_mem measurableSet_Ico
  have hB (k : ℕ) (d : Fin (N+1) → Bool) (i : Fin n) (hi : i ∈ mask k d) :
      {x | wordAncestor k (realLeaf l r (N+1) x) = d} ⊆ B i := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Or.inl (hbirth k d i hi ⟨hx,hj⟩)
    · exact Or.inr hj
  have hpathB : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ B i)).card : ℝ) ≤ D := by
    filter_upwards [hJ,hpath] with x hx hb
    have he : (Finset.univ.filter (fun i => x ∈ B i)) =
        (Finset.univ.filter (fun i => x ∈ birth i)) := by
      ext i; simp [B,hx]
    rw [he]; exact hb
  have hcolB (i : Fin n) : ∀ᵐ x ∂μ, x ∈ B i → ‖privateColumn φ ε i x‖ ≤ D := by
    filter_upwards [hJ,hcol i] with x hx hb hmem
    exact hb (by simpa [B,hx] using hmem)
  exact root_energy μ N (realLeaf l r (N+1))
    (real_leaf_measurable l r hr (N+1))
    (fun q => by rw [hμ]; exact real_leaf_mass l r hr (N+1) q)
    wordAncestor word_refines z
    (fun k hk x => by rw [hμ]; exact real_half_mass l r hr N k hk x)
    mask B φ ε hφ D hD hε hB (by convert hpathB) hcolB

end TrilinearHilbert

/-!
First-motion anchor stages on a refining spatial partition. The terminal predicate represents the cut cells of
a size segment. Once a path reaches a terminal cut, its stage atom is frozen.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

section Stages
variable {Ω C X : Type*} [NormedAddCommGroup X]

noncomputable def nextDepth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) : ℕ :=
  if d < L ∧ ¬ terminal d (cell d x) then
    d+1+firstStop (fun k y => cell (d+1+k) y)
      (fun k c => terminal (d+1+k) c ∨ b < ‖coeff (d+1+k) c-coeff d (cell d x)‖)
      (L-(d+1)) x
  else d

theorem next_ge (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) :
    d ≤ nextDepth cell coeff terminal b L d x := by
  unfold nextDepth
  split_ifs <;> omega

theorem next_le (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) (hd : d ≤ L) :
    nextDepth cell coeff terminal b L d x ≤ L := by
  unfold nextDepth
  split_ifs with h
  · have hh := first_stop_horizon (fun k y => cell (d+1+k) y)
      (fun k c => terminal (d+1+k) c ∨ b < ‖coeff (d+1+k) c-coeff d (cell d x)‖)
      (L-(d+1)) x
    have := h.1
    omega
  · exact hd

theorem next_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (x y : Ω)
    (he : cell (nextDepth cell coeff terminal b L d x) y =
      cell (nextDepth cell coeff terminal b L d x) x) :
    nextDepth cell coeff terminal b L d y = nextDepth cell coeff terminal b L d x := by
  have hd := href d _ (next_ge cell coeff terminal b L d x) y x he
  by_cases h : d < L ∧ ¬ terminal d (cell d x)
  · have hy : d < L ∧ ¬ terminal d (cell d y) := by rw [hd]; exact h
    let stop : ℕ → C → Prop := fun k c => terminal (d+1+k) c ∨
      b < ‖coeff (d+1+k) c-coeff d (cell d x)‖
    let shifted : ℕ → Ω → C := fun k z => cell (d+1+k) z
    let k := firstStop shifted stop (L-(d+1)) x
    have hnx : nextDepth cell coeff terminal b L d x = d+1+k := by
      simp [nextDepth,h,k,shifted,stop]
    have hny : nextDepth cell coeff terminal b L d y =
        d+1+firstStop shifted stop (L-(d+1)) y := by
      simp [nextDepth,h,hd,shifted,stop]
    have hconst := first_stop_constant_on_cut shifted stop (L-(d+1))
      (fun i j hij a z heq => href _ _ (by omega) a z heq) x y
      (by rw [hnx] at he; exact he.symm)
    rw [hny,hnx,hconst]
  · have hy : ¬ (d < L ∧ ¬ terminal d (cell d y)) := by rw [hd]; exact h
    simp [nextDepth,h,hy]

/-- Stage depths start at an attempt root and are recursively advanced
only at the first motion or terminal cut. -/
noncomputable def stageDepth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) : ℕ → ℕ
  | 0 => s
  | k+1 => nextDepth cell coeff terminal b L
      (stageDepth cell coeff terminal b L s x k) x

theorem stage_le (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L) (x : Ω) (k : ℕ) :
    stageDepth cell coeff terminal b L s x k ≤ L := by
  induction k with
  | zero => exact hs
  | succ k ih => exact next_le cell coeff terminal b L _ x ih

theorem stage_ge (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (k : ℕ) :
    stageDepth cell coeff terminal b L s x k ≤
      stageDepth cell coeff terminal b L s x (k+1) :=
  next_ge cell coeff terminal b L _ x

theorem stage_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω)
    (he : cell (stageDepth cell coeff terminal b L s x k) y =
      cell (stageDepth cell coeff terminal b L s x k) x) :
    stageDepth cell coeff terminal b L s y k = stageDepth cell coeff terminal b L s x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := href _ _ (stage_ge cell coeff terminal b L s x k) y x he
    have hd := ih hp
    change nextDepth cell coeff terminal b L
      (stageDepth cell coeff terminal b L s y k) y =
      nextDepth cell coeff terminal b L (stageDepth cell coeff terminal b L s x k) x
    rw [hd]
    exact next_constant cell coeff terminal b L _ href x y he

noncomputable def stageLabel (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L) (k : ℕ) (x : Ω) : Fin (L+1) × C :=
  (⟨stageDepth cell coeff terminal b L s x k,
      Nat.lt_succ_of_le (stage_le cell coeff terminal b L s hs x k)⟩,
    cell (stageDepth cell coeff terminal b L s x k) x)

theorem stage_fiber (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω) :
    stageLabel cell coeff terminal b L s hs k y = stageLabel cell coeff terminal b L s hs k x ↔
      cell (stageDepth cell coeff terminal b L s x k) y =
      cell (stageDepth cell coeff terminal b L s x k) x := by
  constructor
  · intro h
    have hd := congrArg (fun a : Fin (L+1) × C => a.1.val) h
    have hc := congrArg Prod.snd h
    change stageDepth cell coeff terminal b L s y k = stageDepth cell coeff terminal b L s x k at hd
    change cell (stageDepth cell coeff terminal b L s y k) y =
      cell (stageDepth cell coeff terminal b L s x k) x at hc
    rwa [hd] at hc
  · intro h
    have hd := stage_constant cell coeff terminal b L s href k x y h
    apply Prod.ext
    · exact Fin.ext hd
    · change cell (stageDepth cell coeff terminal b L s y k) y =
        cell (stageDepth cell coeff terminal b L s x k) x
      rw [hd]; exact h

/-- The stage partitions refine, with the last terminal atom
retained unchanged, as required by the nested-prefix estimate. -/
theorem stage_refines (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω)
    (he : stageLabel cell coeff terminal b L s hs (k+1) y =
      stageLabel cell coeff terminal b L s hs (k+1) x) :
    stageLabel cell coeff terminal b L s hs k y = stageLabel cell coeff terminal b L s hs k x := by
  apply (stage_fiber cell coeff terminal b L s hs href k x y).2
  exact href _ _ (stage_ge cell coeff terminal b L s x k) y x
    ((stage_fiber cell coeff terminal b L s hs href (k+1) x y).1 he)

/-- A retained nonterminal point has coefficient motion at most the
threshold until the next first-motion cut. -/
theorem before_next_small (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (n : ℕ) (hd : d < n) (hn : n < nextDepth cell coeff terminal b L d x) :
    ¬ terminal n (cell n x) ∧ ‖coeff n (cell n x)-coeff d (cell d x)‖ ≤ b := by
  by_cases ha : d < L ∧ ¬ terminal d (cell d x)
  · let k := n-(d+1)
    let shifted : ℕ → Ω → C := fun j y => cell (d+1+j) y
    let stop : ℕ → C → Prop := fun j c => terminal (d+1+j) c ∨
      b < ‖coeff (d+1+j) c-coeff d (cell d x)‖
    have hk : d+1+k = n := by dsimp [k]; omega
    have hnext : nextDepth cell coeff terminal b L d x =
        d+1+firstStop shifted stop (L-(d+1)) x := by simp [nextDepth,ha,shifted,stop]
    have hlt : k < firstStop shifted stop (L-(d+1)) x := by rw [hnext] at hn; omega
    have hh := no_earlier_stop shifted stop (L-(d+1)) x k hlt
    change ¬ (terminal (d+1+k) (cell (d+1+k) x) ∨
      b < ‖coeff (d+1+k) (cell (d+1+k) x)-coeff d (cell d x)‖) at hh
    rw [hk] at hh
    exact ⟨fun h => hh (Or.inl h),le_of_not_gt (fun h => hh (Or.inr h))⟩
  · rw [nextDepth,if_neg ha] at hn
    omega

theorem next_motion (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (hd : d < L) (ht : ¬ terminal d (cell d x))
    (hn : nextDepth cell coeff terminal b L d x < L)
    (hnot : ¬ terminal (nextDepth cell coeff terminal b L d x)
      (cell (nextDepth cell coeff terminal b L d x) x)) :
    b < ‖coeff (nextDepth cell coeff terminal b L d x)
        (cell (nextDepth cell coeff terminal b L d x) x)-coeff d (cell d x)‖ := by
  let shifted : ℕ → Ω → C := fun k y => cell (d+1+k) y
  let stop : ℕ → C → Prop := fun k c => terminal (d+1+k) c ∨
    b < ‖coeff (d+1+k) c-coeff d (cell d x)‖
  let k := firstStop shifted stop (L-(d+1)) x
  have hnext : nextDepth cell coeff terminal b L d x = d+1+k := by
    simp [nextDepth,hd,ht,k,shifted,stop]
  have hlt : k < L-(d+1) := by rw [hnext] at hn; omega
  have he := first_stop_eligible shifted stop (L-(d+1)) x
  change (k ≤ L-(d+1) ∧ (terminal (d+1+k) (cell (d+1+k) x) ∨
    b < ‖coeff (d+1+k) (cell (d+1+k) x)-coeff d (cell d x)‖)) ∨ k = L-(d+1) at he
  rw [hnext] at hnot ⊢
  rcases he with ⟨_,h | h⟩ | h
  · exact (hnot h).elim
  · exact h
  · exact (ne_of_lt hlt h).elim

end Stages

section ProjectionStages
variable {Ω C X H I : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] [DecidableEq I]

/-- Empty
labels are allowed but have no effect on the resulting L² spaces. -/
noncomputable def atomParent {A : Type*} (label : ℕ → Ω → A) (k : ℕ) (a : A) : A :=
  if h : ∃ x, label (k+1) x = a then label k (Classical.choose h) else a

theorem parent_contains {A : Type*} (label : ℕ → Ω → A)
    (href : ∀ k x y, label (k+1) y = label (k+1) x → label k y = label k x)
    (k : ℕ) (a : A) : {x | label (k+1) x = a} ⊆ {x | label k x = atomParent label k a} := by
  intro x hx
  have h : ∃ y, label (k+1) y = a := ⟨x,hx⟩
  change label k x = atomParent label k a
  rw [atomParent,dif_pos h]
  exact href k (Classical.choose h) x (hx.trans (Classical.choose_spec h).symm)

/-- Explicit stage columns, with a harmless full mask on empty atoms so
inheritance holds on the entire finite index type. -/
noncomputable def stageMask {L : ℕ} (label : ℕ → Ω → Fin (L+1) × C)
    (mask : ℕ → ℕ → C → Finset I) (k layer : ℕ) (a : Fin (L+1) × C) : Finset I :=
  if ∃ x, label k x = a then mask a.1.val layer a.2 else Finset.univ

/-- The constructed first-motion partitions and the original inherited
physical masks yield the one-step refinement identity for the actual
L² stage columns. There is no additional stage-span inclusion premise. -/
theorem stage_column_refinement (μ : Measure Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ k c, MeasurableSet {x | cell k x = c})
    (mask : ℕ → ℕ → C → Finset I) (Φ : I → Ω → H)
    (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let label := stageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {x | label k x = a}
    let columns := maskedColumns A (stageMask label mask) Φ
    (∀ k layer a i, MemLp (columns k layer a i) 2 μ) ∧ OneStepRefinement μ columns := by
  classical
  dsimp only
  let label := stageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {x | label k x = a}
  let M := stageMask label mask
  let parent := atomParent label
  have hrf : ∀ k x y, label (k+1) y = label (k+1) x → label k y = label k x :=
    stage_refines cell coeff terminal b L s hs href
  have hpart : ∀ k x, ∃! a, x ∈ A k a := by
    intro k x; exact ⟨label k x,rfl,fun a ha => ha.symm⟩
  have hp : ∀ k a, A (k+1) a ⊆ A k (parent k a) := parent_contains label hrf
  have hmeas (k : ℕ) (a : Fin (L+1) × C) : MeasurableSet (A k a) := by
    by_cases h : ∃ x, label k x = a
    · obtain ⟨x,hx⟩ := h
      have he : A k a = {y | cell (stageDepth cell coeff terminal b L s x k) y =
          cell (stageDepth cell coeff terminal b L s x k) x} := by
        ext y
        change label k y = a ↔ _
        rw [← hx]
        exact stage_fiber cell coeff terminal b L s hs href k x y
      rw [he]; exact hm _ _
    · have he : A k a = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx; exact h ⟨x,hx⟩
      rw [he]; exact MeasurableSet.empty
  have hmask (k layer : ℕ) (a : Fin (L+1) × C) : M k layer (parent k a) ⊆ M (k+1) layer a := by
    by_cases he : ∃ x, label (k+1) x = a
    · obtain ⟨x,hx⟩ := he
      have hp' : label k x = parent k a := hp k a hx
      have hnon : ∃ y, label k y = parent k a := ⟨x,hp'⟩
      dsimp [M,stageMask]
      rw [if_pos hnon,if_pos ⟨x,hx⟩,← hp',← hx]
      exact hinherit _ _ (stage_ge cell coeff terminal b L s x k) layer x
    · dsimp [M,stageMask]
      rw [if_neg he]
      exact Finset.subset_univ _
  constructor
  · intro k layer a i
    unfold maskedColumns
    split_ifs
    · exact (hΦ i).indicator (hmeas k a).nullMeasurableSet
    · exact MemLp.zero
  · exact masked_column_refinement μ A M Φ parent hpart hp hmask

end ProjectionStages
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Apply Lemma 3.3 to the stage spaces constructed from the first-motion
rule, simultaneously obtaining the anchor-row and square-variation
estimates. -/
theorem stage_lemma_3_3 {Ω C X H I Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ k c, MeasurableSet {x | cell k x = c})
    (mask : ℕ → ℕ → C → Finset I) (Φ : I → Ω → H)
    (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (m : ℕ) (N : Row → Fin (T+1)) (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : Lp H 2 μ) :
    let label := stageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {y | label k y = a}
    let columns := maskedColumns A (stageMask label mask) Φ
    ∃ hc : ∀ k layer a i, MemLp (columns k layer a i) 2 μ,
      Lemma3_3Statement m (anchorStageFamily μ columns hc) N B x := by
  dsimp only
  obtain ⟨hc,hr⟩ := stage_column_refinement μ cell coeff terminal b L s hs
    href hm mask Φ hΦ hinherit
  exact ⟨hc,anchor_stage_lemma_3_3 μ _ hc hr N B hrow x⟩

end TrilinearHilbert

/-!
Last-layer coefficients and their local/stage identities. The local projections live in the original ambient
Bochner L². Unselected
labels are explicitly zeroed, including on empty cells.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section StageLocalAux
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]

noncomputable def stageMasked (A : Set Ω) (M : Finset I) (Φ : I → Ω → H)
    (i : I) : Ω → H := if i ∈ M then A.indicator (Φ i) else 0

theorem masked_memLp (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ) (i : I) :
    MemLp (stageMasked A M Φ i) 2 μ := by
  unfold stageMasked
  split_ifs
  · exact (hΦ i).indicator hA.nullMeasurableSet
  · exact MemLp.zero

noncomputable def localColumns (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (k : ℕ) : I → Lp H 2 μ :=
  l2Columns μ (stageMasked A (M k) Φ)
    (masked_memLp μ A hA (M k) Φ hΦ)

/-- Ordered local product: no commutation of different layers is used. -/
noncomputable def localProduct {μ : Measure Ω} (F : ℕ → I → Lp H 2 μ)
    (g : Lp H 2 μ) : ℕ → Lp H 2 μ
  | 0 => g
  | k+1 => columnProjection (F k) (localProduct F g k)

theorem local_repr (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) :
    ∃ c : I → ℂ, (∀ i ∉ M, c i = 0) ∧
      ∀ᵐ x ∂μ, x ∈ A →
        columnProjection (localColumns μ A hA (fun _ => M) Φ hΦ 0) g x =
          ∑ i, c i • Φ i x := by
  classical
  let F := localColumns μ A hA (fun _ => M) Φ hΦ 0
  obtain ⟨d, hd⟩ := projection_repr F g
  let c : I → ℂ := fun i => if i ∈ M then d i else 0
  refine ⟨c, fun i hi => if_neg hi, ?_⟩
  have he := l2_sum_ae μ (stageMasked A M Φ)
    (masked_memLp μ A hA M Φ hΦ) d
  change (fun x => (∑ i, d i • F i) x) =ᵐ[μ] _ at he
  rw [hd] at he
  filter_upwards [he] with x hx hmem
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ M <;> simp [stageMasked,c,hi,Set.indicator_of_mem hmem]

/-- The chosen coefficients of the last projection are zero-padded over
all labels. In particular there is no dependence on the number of labels
born off this cell. -/
noncomputable def localCoeff (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) (k : ℕ) : I → ℂ :=
  Classical.choose (local_repr μ A hA (M k) Φ hΦ
    (localProduct (localColumns μ A hA M Φ hΦ) g k))

theorem local_coeff_spec (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) (k : ℕ) :
    (∀ i ∉ M k, localCoeff μ A hA M Φ hΦ g k i = 0) ∧
      (∀ᵐ x ∂μ, x ∈ A →
        localProduct (localColumns μ A hA M Φ hΦ) g (k+1) x =
          ∑ i, localCoeff μ A hA M Φ hΦ g k i • Φ i x) := by
  exact Classical.choose_spec (local_repr μ A hA (M k) Φ hΦ
    (localProduct (localColumns μ A hA M Φ hΦ) g k))

/-- Equality on an atom suffices for equality of the local refits. -/
theorem local_refit_congr (μ : Measure Ω) (A : Set Ω)
    (F : I → Ω → H) (hF : ∀ i, MemLp (F i) 2 μ)
    (hs : ∀ i x, x ∉ A → F i x = 0) (z w : Lp H 2 μ)
    (he : ∀ᵐ x ∂μ, x ∈ A → z x = w x) :
    columnProjection (l2Columns μ F hF) z =
      columnProjection (l2Columns μ F hF) w := by
  apply refit_eq_of_moments
  intro i
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,MemLp.coeFn_toLp (hF i)] with x hx hf
  change inner ℂ (z x) (((hF i).toLp (F i)) x) =
    inner ℂ (w x) (((hF i).toLp (F i)) x)
  rw [hf]
  by_cases h : x ∈ A
  · rw [hx h]
  · simp [hs i x h]

end StageLocalAux

/-- On a positive-measure cell the private coordinates uniquely determine
all the coefficients of the product. -/
theorem private_coeff_unique {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Set Ω) (hmass : μ A ≠ 0)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (c d : Fin n → ℂ)
    (he : ∀ᵐ x ∂μ, x ∈ A →
      (∑ i, c i • privateColumn φ ε i x) = ∑ i, d i • privateColumn φ ε i x) : c = d := by
  by_contra hn
  have hzero : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [he] with x hx hmem
    exact hn (private_pointwise_injective φ ε hε x (hx hmem))
  rw [ae_iff] at hzero
  exact hmass (by simpa using hzero)

section StageStage
variable {Ω H I Atom : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I] [Fintype Atom] [DecidableEq Atom]

/-- Exact evaluation of one global stage projection on each atom. -/
theorem stage_projection_ae (μ : Measure Ω) (label : Ω → Atom)
    (F : Atom → I → Ω → H) (hF : ∀ a i, MemLp (F a i) 2 μ)
    (hs : ∀ a i x, label x ≠ a → F a i x = 0) (g : Lp H 2 μ) :
    ∀ᵐ x ∂μ,
      columnProjection (l2Columns μ (fun p : Atom × I => F p.1 p.2)
        (fun p => hF p.1 p.2)) g x =
      columnProjection (l2Columns μ (F (label x)) (hF (label x))) g x := by
  let A : Atom → Set Ω := fun a => {x | label x = a}
  have hd : ∀ a b, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hx hy
    exact hab (hx.symm.trans hy)
  rw [global_projection_eq_local_sum μ A F hF hd hs g]
  exact level_patch μ label (fun a => columnProjection (cutColumns μ F hF a) g)
    (fun a => cut_refit_support μ A F hF hs g a)

theorem stage_product_ae (μ : Measure Ω) (label : Ω → Atom)
    (F : ℕ → Atom → I → Ω → H) (hF : ∀ k a i, MemLp (F k a i) 2 μ)
    (hs : ∀ k a i x, label x ≠ a → F k a i x = 0)
    (g : Lp H 2 μ) (m : ℕ) :
    ∀ᵐ x ∂μ,
      localProduct (fun k => l2Columns μ
        (fun p : Atom × I => F k p.1 p.2) (fun p => hF k p.1 p.2)) g m x =
      localProduct (fun k => l2Columns μ (F k (label x)) (hF k (label x))) g m x := by
  induction m with
  | zero => exact Filter.Eventually.of_forall (fun x => rfl)
  | succ k ih =>
    let G := localProduct (fun j => l2Columns μ
      (fun p : Atom × I => F j p.1 p.2) (fun p => hF j p.1 p.2)) g k
    let Z := fun a => localProduct (fun j => l2Columns μ (F j a) (hF j a)) g k
    have he (a : Atom) : columnProjection (l2Columns μ (F k a) (hF k a)) G =
        columnProjection (l2Columns μ (F k a) (hF k a)) (Z a) := by
      apply local_refit_congr μ {x | label x = a} (F k a) (hF k a) (hs k a)
      filter_upwards [ih] with x hx hmem
      change label x = a at hmem
      subst hmem
      exact hx
    filter_upwards [stage_projection_ae μ label (F k) (hF k) (hs k) G] with x hx
    change columnProjection (l2Columns μ (fun p : Atom × I => F k p.1 p.2)
      (fun p => hF k p.1 p.2)) G x =
      columnProjection (l2Columns μ (F k (label x)) (hF k (label x))) (Z (label x)) x
    rw [hx,he]

end StageStage

theorem ordered_product_eq {Ω H Atom I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype I]
    [DecidableEq Atom] [DecidableEq I] {T : ℕ} (μ : Measure Ω)
    (F : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := I))
    (hF : ∀ k j a i, MemLp (F k j a i) 2 μ)
    (t : Fin (T+1)) (m : ℕ) (g : Lp H 2 μ) :
    anchorOrderedProduct μ F hF t m g =
      localProduct (anchorStageColumns μ F hF t.val) g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change columnProjection (anchorStageColumns μ F hF t.val k)
      (anchorOrderedProduct μ F hF t k g) = _
    rw [ih] <;> rfl

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section StageActual
variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C] {n : ℕ}

/-- The
Euclidean norm is essential: the norm of an unwrapped function type
would instead be the maximum coordinate magnitude. -/
noncomputable def stageCoeff (μ : Measure Ω) (cell : ℕ → Ω → C)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (g : Lp (ColumnValue n) 2 μ) (k d : ℕ) (c : C) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (localCoeff μ {x | cell d x = c} (hm d c)
    (fun j => mask d j c) (privateColumn φ ε) hΦ g k)

/-- The physical local product associated with a stage atom is the same
product that defines its coefficient field. -/
theorem stage_actual_synthesis (μ : Measure Ω) (cell : ℕ → Ω → C)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
    let label := stageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t a => {x | label t x = a}
    let F := maskedColumns A (stageMask label mask) (privateColumn φ ε)
    ∃ hc : ∀ t j a i, MemLp (F t j a i) 2 μ,
      OneStepRefinement μ F ∧
      ∀ t : ℕ, ∀ᵐ x ∂μ,
        localProduct (anchorStageColumns μ F hc t) g (k+1) x =
          ∑ i, (coeff (label t x).1.val (label t x).2).ofLp i • privateColumn φ ε i x := by
  classical
  dsimp only
  let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
  let label := stageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t a => {x | label t x = a}
  let F := maskedColumns A (stageMask label mask) (privateColumn φ ε)
  obtain ⟨hc,hr⟩ := stage_column_refinement μ cell coeff terminal b L s hs href hm
    mask (privateColumn φ ε) hΦ hinherit
  refine ⟨hc,hr,?_⟩
  intro t
  have hsupport : ∀ j a i x, label t x ≠ a → F t j a i x = 0 := by
    intro j a i x hx
    simp [F,maskedColumns,A,Set.indicator_of_notMem (show x ∉ A t a from hx)]
  have he := stage_product_ae μ (label t) (F t) (hc t) hsupport g (k+1)
  have hlocal (a : Fin (L+1) × C) : (∀ᵐ x ∂μ, label t x = a →
      localProduct (fun j => l2Columns μ (F t j a) (hc t j a)) g (k+1) x =
        ∑ i, (coeff a.1.val a.2).ofLp i • privateColumn φ ε i x) := by
    by_cases h : ∃ y, label t y = a
    · obtain ⟨y,hy⟩ := h
      have hA : A t a = {x | cell a.1.val x = a.2} := by
        rw [← hy]
        ext x
        exact stage_fiber cell coeff terminal b L s hs href t y x
      have hcols (j : ℕ) : (l2Columns μ (F t j a) (hc t j a)) =
          localColumns μ {x | cell a.1.val x = a.2} (hm _ _)
            (fun j => mask a.1.val j a.2) (privateColumn φ ε) hΦ j := by
        have hf : F t j a = stageMasked {x | cell a.1.val x = a.2}
            (mask a.1.val j a.2) (privateColumn φ ε) := by
          have hex : ∃ y, label t y = a := ⟨y,hy⟩
          have hM : stageMask label mask t j a = mask a.1.val j a.2 := by
            unfold stageMask
            exact if_pos hex
          funext i x
          change (if i ∈ stageMask label mask t j a then
            (A t a).indicator (privateColumn φ ε i) x else 0) = _
          rw [hM,hA]
          unfold stageMasked
          split_ifs <;> rfl
        funext i
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hc t j a i),
          MemLp.coeFn_toLp (masked_memLp μ {x | cell a.1.val x = a.2}
            (hm _ _) (mask a.1.val j a.2) (privateColumn φ ε) hΦ i)] with x hx hy'
        change ((hc t j a i).toLp (F t j a i)) x =
          ((masked_memLp μ {x | cell a.1.val x = a.2}
            (hm _ _) (mask a.1.val j a.2) (privateColumn φ ε) hΦ i).toLp _) x
        rw [hx,hy']
        exact congrFun (congrFun hf i) x
      have hfun : (fun j => l2Columns μ (F t j a) (hc t j a)) =
          localColumns μ {x | cell a.1.val x = a.2} (hm _ _)
            (fun j => mask a.1.val j a.2) (privateColumn φ ε) hΦ := funext hcols
      rw [hfun]
      have hh := (local_coeff_spec μ {x | cell a.1.val x = a.2} (hm _ _)
        (fun j => mask a.1.val j a.2) (privateColumn φ ε) hΦ g k).2
      filter_upwards [hh] with x hx hmem
      have hcell : x ∈ {x | cell a.1.val x = a.2} := by
        rw [← hA]; exact hmem
      exact hx hcell
    · exact Filter.Eventually.of_forall (fun x hx => (h ⟨x,hx⟩).elim)
  filter_upwards [he,ae_all_iff.mpr hlocal] with x hx hh
  exact hx.trans (hh (label t x) rfl)

end StageActual

section StageRestart
variable {Ω C X : Type*} [NormedAddCommGroup X]

/-- A terminal cut (or horizon) is absorbing for all later stages. -/
theorem inactive_next (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (h : ¬ (d < L ∧ ¬ terminal d (cell d x))) :
    nextDepth cell coeff terminal b L d x = d := by
  simp [nextDepth,h]

/-- In particular a terminal cut is never charged as a coefficient motion. -/
theorem active_prior (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T j : ℕ) (hj : j ≤ T)
    (hT : stageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (stageDepth cell coeff terminal b L s x T)
        (cell (stageDepth cell coeff terminal b L s x T) x)) :
    stageDepth cell coeff terminal b L s x j < L ∧
      ¬ terminal (stageDepth cell coeff terminal b L s x j)
        (cell (stageDepth cell coeff terminal b L s x j) x) := by
  induction T generalizing j with
  | zero =>
    have he : j = 0 := by omega
    simpa [he] using hT
  | succ T ih =>
    by_cases he : j = T+1
    · simpa [he] using hT
    · have hp : stageDepth cell coeff terminal b L s x T < L ∧
          ¬ terminal (stageDepth cell coeff terminal b L s x T)
            (cell (stageDepth cell coeff terminal b L s x T) x) := by
        by_contra hn
        have hstep := inactive_next cell coeff terminal b L
          (stageDepth cell coeff terminal b L s x T) x hn
        exact hn (by simpa only [stageDepth,hstep] using hT)
      exact ih j (by omega) hp

theorem restart_all_motion (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T : ℕ)
    (hT : stageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (stageDepth cell coeff terminal b L s x T)
        (cell (stageDepth cell coeff terminal b L s x T) x)) (j : Fin T) :
    b < ‖coeff (stageDepth cell coeff terminal b L s x (j.val+1))
        (cell (stageDepth cell coeff terminal b L s x (j.val+1)) x) -
      coeff (stageDepth cell coeff terminal b L s x j.val)
        (cell (stageDepth cell coeff terminal b L s x j.val) x)‖ := by
  have hjlt := j.isLt
  have hj := active_prior cell coeff terminal b L s x T j.val (by omega) hT
  have hj1 := active_prior cell coeff terminal b L s x T (j.val+1) (by omega) hT
  exact next_motion cell coeff terminal b L
    (stageDepth cell coeff terminal b L s x j.val) x hj.1 hj.2 hj1.1 hj1.2

end StageRestart
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section StageUnion
attribute [local instance] Classical.propDecidable
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup X]

/-- A restart union consists only of active stage-T atoms of the
attempt. Intersecting with the attempt root excludes other branches. -/
noncomputable def restartUnion (R : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) : Set Ω :=
  {x | x ∈ R ∧ stageDepth cell coeff terminal b L s x T < L ∧
    ¬ terminal (stageDepth cell coeff terminal b L s x T)
      (cell (stageDepth cell coeff terminal b L s x T) x)}

theorem stage_fiber_measurable (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (T : ℕ) (a : Fin (L+1) × C) :
    MeasurableSet {x | stageLabel cell coeff terminal b L s hs T x = a} := by
  classical
  by_cases h : ∃ y, stageLabel cell coeff terminal b L s hs T y = a
  · obtain ⟨y,hy⟩ := h
    rw [← hy]
    have he : {x | stageLabel cell coeff terminal b L s hs T x =
      stageLabel cell coeff terminal b L s hs T y} =
      {x | cell (stageDepth cell coeff terminal b L s y T) x =
        cell (stageDepth cell coeff terminal b L s y T) y} := by
      ext x
      exact stage_fiber cell coeff terminal b L s hs href T y x
    rw [he]
    exact hm _ _
  · have he : {x | stageLabel cell coeff terminal b L s hs T x = a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨x,hx⟩
    rw [he]; exact MeasurableSet.empty

/-- The restart union is a finite union of disjoint stage atoms. -/
theorem restart_union_eq (R : Set Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) :
    restartUnion R cell coeff terminal b L s T =
      R ∩ ⋃ a : Fin (L+1) × C,
        if a.1.val < L ∧ ¬ terminal a.1.val a.2 then
          {x | stageLabel cell coeff terminal b L s hs T x = a} else ∅ := by
  classical
  ext x
  constructor
  · rintro ⟨hx,hd,ht⟩
    refine ⟨hx,Set.mem_iUnion.mpr ⟨stageLabel cell coeff terminal b L s hs T x,?_⟩⟩
    have hh : (stageLabel cell coeff terminal b L s hs T x).1.val < L ∧
        ¬ terminal (stageLabel cell coeff terminal b L s hs T x).1.val
          (stageLabel cell coeff terminal b L s hs T x).2 := ⟨hd,ht⟩
    rw [if_pos hh]; rfl
  · rintro ⟨hx,hu⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    by_cases h : a.1.val < L ∧ ¬ terminal a.1.val a.2
    · rw [if_pos h] at ha
      change stageLabel cell coeff terminal b L s hs T x = a at ha
      rw [← ha] at h
      exact ⟨hx,h.1,h.2⟩
    · simp [h] at ha

theorem restart_union_measurable (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c}) :
    MeasurableSet (restartUnion R cell coeff terminal b L s T) := by
  classical
  rw [restart_union_eq R cell coeff terminal b L s T hs]
  apply hR.inter
  apply MeasurableSet.iUnion
  intro a
  split_ifs
  · exact stage_fiber_measurable cell coeff terminal b L s hs href hm T a
  · exact MeasurableSet.empty

end StageUnion

/-- A single restart budget. No hypothesis of coefficient motion
or of stage-increment synthesis is passed to this theorem: both are
obtained from the refits and the first-motion construction. The input to the attempt is the root restriction
of its representative. -/
theorem restart_budget {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let z := restrictL2 μ R hR g
    let coeff := stageCoeff μ cell hm mask φ ε hΦ z k
    let S := restartUnion R cell coeff terminal (τ*a) L s T
    let E := ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2)
    ∃ hS : MeasurableSet S, (μ S).toReal ≤ E*(μ R).toReal ∧
      ‖restrictL2 μ S hS g‖^2 ≤ E*‖z‖^2 := by
  classical
  dsimp only
  let z := restrictL2 μ R hR g
  let coeff := stageCoeff μ cell hm mask φ ε hΦ z k
  let b := τ*a
  let S := restartUnion R cell coeff terminal b L s T
  let label := stageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t q => {x | label t x = q}
  let F := maskedColumns A (stageMask label mask) (privateColumn φ ε)
  have hS : MeasurableSet S := restart_union_measurable R hR cell coeff terminal b L s T hs href hm
  obtain ⟨hc,hr,hsyn⟩ := stage_actual_synthesis μ cell hm mask φ ε hΦ z k terminal b L s hs href hinherit
  let P : Fin (T+1) → Lp (ColumnValue n) 2 μ := fun t => anchorOrderedProduct μ F hc t (k+1) z
  let δ : Fin T → Lp (ColumnValue n) 2 μ := fun j => P j.succ - P j.castSucc
  let c : Fin T → Ω → Fin n → ℂ := fun j x => (coeff (label (j.val+1) x).1.val (label (j.val+1) x).2).ofLp
  let d : Fin T → Ω → Fin n → ℂ := fun j x => (coeff (label j.val x).1.val (label j.val x).2).ofLp
  have hsynP (t : Fin (T+1)) : ∀ᵐ x ∂μ, P t x =
      ∑ i, (coeff (label t.val x).1.val (label t.val x).2).ofLp i • privateColumn φ ε i x := by
    dsimp only [P]
    rw [ordered_product_eq]
    exact hsyn t.val
  have hδ (j : Fin T) : ∀ᵐ x ∂μ, x ∈ S → δ j x =
      (∑ i, c j x i • privateColumn φ ε i x) -
        (∑ i, d j x i • privateColumn φ ε i x) := by
    filter_upwards [Lp.coeFn_sub (P j.succ) (P j.castSucc),hsynP j.succ,hsynP j.castSucc] with x hx hy hz _
    change (P j.succ - P j.castSucc) x = _
    rw [hx]
    change P j.succ x - P j.castSucc x = _
    rw [hy,hz] <;> rfl
  have hmove (j : Fin T) : ∀ᵐ x ∂μ, x ∈ S → τ*a ≤ l2Norm (c j x-d j x) := by
    apply Filter.Eventually.of_forall
    intro x hx
    have h := restart_all_motion cell coeff terminal b L s x T hx.2 j
    have hnorm : ‖coeff (label (j.val+1) x).1.val (label (j.val+1) x).2 -
        coeff (label j.val x).1.val (label j.val x).2‖ = l2Norm (c j x-d j x) := by
      simp [EuclideanSpace.norm_eq,l2Norm,c,d]
    change b < ‖coeff (label (j.val+1) x).1.val (label (j.val+1) x).2 -
        coeff (label j.val x).1.val (label j.val x).2‖ at h
    rw [hnorm] at h
    exact h.le
  have hv : (∑ j, ‖δ j‖^2) ≤ ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*‖z‖^2 := by
    have h := submodule_variation (𝕜 := ℂ) (T := T) (k+1)
      (anchorStageFamily μ F hc)
      (anchor_stage_family_nested μ F hc hr) z
    simpa only [δ,P,anchorOrderedProduct,Nat.add_sub_cancel] using h
  refine ⟨hS,?_⟩
  have hdy := dyadicLength_nonneg T
  exact restart_budgets μ R S hR hS T hT g δ φ ε c d D a τ
    (((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)) hD ha hτ (by positivity) hε hcap hmove hδ hv

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Local ordered products agree on a cell when the input agrees there. This lets an attempt use the same
representative as its parent. -/
theorem local_product_congr {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (z w : Lp H 2 μ) (he : ∀ᵐ x ∂μ, x ∈ A → z x = w x) (m : ℕ) :
    ∀ᵐ x ∂μ, x ∈ A →
      localProduct (localColumns μ A hA M Φ hΦ) z m x =
        localProduct (localColumns μ A hA M Φ hΦ) w m x := by
  induction m with
  | zero => exact he
  | succ k ih =>
    let F := localColumns μ A hA M Φ hΦ
    have hz : columnProjection (F k) (localProduct F z k) =
        columnProjection (F k) (localProduct F w k) := by
      apply local_refit_congr μ A (stageMasked A (M k) Φ)
        (masked_memLp μ A hA (M k) Φ hΦ)
      · intro i x hx
        by_cases hi : i ∈ M k <;> simp [stageMasked,hi,Set.indicator_of_notMem hx]
      · exact ih
    exact Filter.Eventually.of_forall (fun x _ => congrArg (fun u : Lp H 2 μ => u x) hz)

/-- On a positive-mass subcell of a restart root, coefficients
computed using the restricted representative are exactly the original
coefficients. No global label-count premise is involved. -/
theorem coeff_root_invariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A R : Set Ω) (hA : MeasurableSet A) (hR : MeasurableSet R)
    (hsub : A ⊆ R) (hmass : μ A ≠ 0) (M : ℕ → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ) (g : Lp (ColumnValue n) 2 μ) (k : ℕ) :
    localCoeff μ A hA M (privateColumn φ ε) hΦ (restrictL2 μ R hR g) k =
      localCoeff μ A hA M (privateColumn φ ε) hΦ g k := by
  let z := restrictL2 μ R hR g
  have he : ∀ᵐ x ∂μ, x ∈ A → z x = g x := by
    filter_upwards [restrict_ae μ R hR g] with x hx hmem
    rw [show z x = R.indicator (fun y => g y) x from hx,Set.indicator_of_mem (hsub hmem)]
  have hp := local_product_congr μ A hA M (privateColumn φ ε) hΦ z g he (k+1)
  have hz := (local_coeff_spec μ A hA M (privateColumn φ ε) hΦ z k).2
  have hg := (local_coeff_spec μ A hA M (privateColumn φ ε) hΦ g k).2
  apply private_coeff_unique μ A hmass φ ε hε
  filter_upwards [hp,hz,hg] with x h1 h2 h3 hx
  exact (h2 hx).symm.trans ((h1 hx).trans (h3 hx))

/-- The logarithmic envelope hypothesis is kept explicit. -/
theorem restart_factor_half (D L : ℝ) (m T : ℕ)
    (hD : 2 ≤ D) (hm : 1 ≤ m) (hT : 0 < T) (hL : 1 ≤ L)
    (hLbound : L ≤ (2*D*((m:ℝ)+1))^4)
    (hcut : (2*D*((m:ℝ)+1))^(restartExponent m) ≤ (T:ℝ)) :
    (m:ℝ)^2*L^(2*(m-1))*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) < 1/2 := by
  have hEq : (m:ℝ)^2*L^(2*(m-1))*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) =
      16*D^32*(m:ℝ)^2*L^(2*(m-1))/(T:ℝ) := by
    calc
      _ = (m:ℝ)^2*L^(2*(m-1))*16*D^10/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) := by ring
      _ = _ := restart_factor_from_variation D L m T (by linarith) hT
  rw [hEq]
  have hp : L^(2*(m-1)) ≤ L^(2*m) := pow_le_pow_right₀ hL (by omega)
  have hTp : 0 < (T:ℝ) := by exact_mod_cast hT
  have hle : 16*D^32*(m:ℝ)^2*L^(2*(m-1))/(T:ℝ) ≤ restartFactor D L m T := by
    unfold restartFactor
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hTp.le
  exact lt_of_le_of_lt hle (restart_factor_lt_half D L (2*D*((m:ℝ)+1)) m T
    hD hm rfl (by linarith) hLbound hcut)

section AttemptPath
variable {Ω C X : Type*} [NormedAddCommGroup X]
attribute [local instance] Classical.propDecidable

/-- A successful block of T active motions advances at least T physical
depths. This is the bound required to make recursive restarts finite. -/
theorem active_growth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T : ℕ)
    (hT : stageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (stageDepth cell coeff terminal b L s x T)
        (cell (stageDepth cell coeff terminal b L s x T) x)) :
    s+T ≤ stageDepth cell coeff terminal b L s x T := by
  induction T with
  | zero => simp [stageDepth]
  | succ T ih =>
    have hp := active_prior cell coeff terminal b L s x (T+1) T (by omega) hT
    have hl := ih hp
    have hstep : stageDepth cell coeff terminal b L s x T + 1 ≤
        stageDepth cell coeff terminal b L s x (T+1) := by
      change _ ≤ nextDepth cell coeff terminal b L (stageDepth cell coeff terminal b L s x T) x
      rw [nextDepth,if_pos hp]
      omega
    omega

/-- The recursive attempt path is optional: after termination there is
no extra copy of the last root. All attempts use one coefficient
field; root restriction invariance justifies this choice on subcells. -/
noncomputable def attemptPath (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (x : Ω) : ℕ → Option ℕ
  | 0 => some s
  | j+1 => (attemptPath cell coeff terminal b L s T x j).bind (fun d =>
      let e := stageDepth cell coeff terminal b L d x T
      if e < L ∧ ¬ terminal e (cell e x) then some e else none)

theorem attempt_path_depth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) (x : Ω) (j d : ℕ)
    (hd : attemptPath cell coeff terminal b L s T x j = some d) :
    s+j*T ≤ d ∧ d ≤ L := by
  induction j generalizing d with
  | zero =>
    have h : s = d := by simpa [attemptPath] using hd
    subst d
    simp [hs]
  | succ j ih =>
    cases hprev : attemptPath cell coeff terminal b L s T x j with
    | none => simp [attemptPath,hprev] at hd
    | some u =>
      have hu := ih u hprev
      let e := stageDepth cell coeff terminal b L u x T
      by_cases hactive : e < L ∧ ¬ terminal e (cell e x)
      · have hde : e = d := by
          rw [attemptPath,hprev] at hd
          change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
          rw [if_pos hactive] at hd
          exact Option.some.inj hd
        have hmove := active_growth cell coeff terminal b L u x T hactive
        constructor
        · rw [← hde, Nat.succ_mul]
          simpa only [Nat.add_assoc] using (Nat.add_le_add_right hu.1 T).trans hmove
        · rw [← hde]; exact hactive.1.le
      · rw [attemptPath,hprev] at hd
        change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
        rw [if_neg hactive] at hd
        contradiction

/-- Explicit finite termination; no assumed bound on the number of
attempts is used. -/
theorem attempt_path_terminates (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T) (x : Ω) :
    attemptPath cell coeff terminal b L s T x (L+1) = none := by
  cases h : attemptPath cell coeff terminal b L s T x (L+1) with
  | none => rfl
  | some d =>
    have hd := attempt_path_depth cell coeff terminal b L s T hs x (L+1) d h
    have hm : L+1 ≤ (L+1)*T := by
      calc
        L+1 = (L+1)*1 := by simp
        _ ≤ (L+1)*T := Nat.mul_le_mul_left _ (show 1 ≤ T by omega)
    omega

end AttemptPath
end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators
section Ownership
variable {Ω C X : Type*} [NormedAddCommGroup X]
attribute [local instance] Classical.propDecidable

/-- The recursively selected attempt roots are whole physical cells. -/
theorem attempt_path_cell (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (j d : ℕ) (x y : Ω)
    (hx : attemptPath cell coeff terminal b L s T x j = some d)
    (he : cell d y = cell d x) :
    attemptPath cell coeff terminal b L s T y j = some d := by
  induction j generalizing d with
  | zero => exact hx
  | succ j ih =>
    cases hp : attemptPath cell coeff terminal b L s T x j with
    | none => simp [attemptPath,hp] at hx
    | some u =>
      let e := stageDepth cell coeff terminal b L u x T
      rw [attemptPath,hp] at hx
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hx
      by_cases h : e < L ∧ ¬ terminal e (cell e x)
      · rw [if_pos h] at hx
        have hd : e = d := Option.some.inj hx
        have hu : u ≤ d := by
          have hm := active_growth cell coeff terminal b L u x T h
          change u+T ≤ e at hm
          omega
        have hy := ih u hp (href u d hu y x he)
        have hs : stageDepth cell coeff terminal b L u y T = e :=
          stage_constant cell coeff terminal b L u href T x y (by rw [show stageDepth cell coeff terminal b L u x T = d from hd]; exact he)
        have ha : e < L ∧ ¬ terminal e (cell e y) := by
          have hcell : cell e y = cell e x := by rw [hd]; exact he
          rw [hcell]
          exact h
        rw [attemptPath,hy]
        change (if stageDepth cell coeff terminal b L u y T < L ∧
          ¬ terminal (stageDepth cell coeff terminal b L u y T)
            (cell (stageDepth cell coeff terminal b L u y T) y)
          then some (stageDepth cell coeff terminal b L u y T) else none) = some d
        rw [hs,if_pos ha,hd]
      · rw [if_neg h] at hx
        contradiction

/-- Eligible attempts are the roots at or above the row's physical
cell. A finite maximum gives a unique deepest generation on each path. -/
noncomputable def eligibleAttempts (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω) : Finset ℕ :=
  (Finset.range (L+1)).filter (fun j => ∃ d ≤ r,
    attemptPath cell coeff terminal b L s T x j = some d)

/-- Existence and maximality of the row-owner generation. -/
theorem owner_generation (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω) (hr : s ≤ r) :
    ∃ j ∈ eligibleAttempts cell coeff terminal b L s T r x,
      ∀ i ∈ eligibleAttempts cell coeff terminal b L s T r x, i ≤ j := by
  classical
  let E := eligibleAttempts cell coeff terminal b L s T r x
  have h0 : 0 ∈ E := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),⟨s,hr,rfl⟩⟩
  have hE : E.Nonempty := ⟨0,h0⟩
  exact ⟨E.max' hE,Finset.max'_mem E hE,fun i hi => Finset.le_max' E i hi⟩

/-- On a row cell of depth r every eligible restart is the same for all
points of the cell. -/
theorem eligible_cell_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x y : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (he : cell r y = cell r x) :
    eligibleAttempts cell coeff terminal b L s T r x =
      eligibleAttempts cell coeff terminal b L s T r y := by
  classical
  ext j
  simp only [eligibleAttempts,Finset.mem_filter]
  constructor
  · rintro ⟨hj,d,hd,hx⟩
    exact ⟨hj,d,hd,attempt_path_cell cell coeff terminal b L s T href j d x y hx (href d r hd y x he)⟩
  · rintro ⟨hj,d,hd,hy⟩
    exact ⟨hj,d,hd,attempt_path_cell cell coeff terminal b L s T href j d y x hy (href d r hd x y he.symm)⟩

end Ownership
end TrilinearHilbert

/-!
Packing the optional restart paths and assembling their
rows. The local contraction
must refer to the same coefficient field as the path.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section StagePackingAux
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C]
  [DecidableEq C] [NormedAddCommGroup X]
attribute [local instance] Classical.propDecidable

/-- A tag includes depth, so equal cell names at different depths
cannot be confused. Inactive tags have empty pieces. -/
noncomputable def attemptPiece (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C) : Set Ω :=
  {x | x ∈ K ∧ attemptPath cell coeff terminal b L s T x j = some a.1.val ∧
    cell a.1.val x = a.2}

/-- Whole-cell coherence upgrades every nonempty piece to a physical
cell intersected with the initial root. -/
theorem attempt_piece_eq (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (h : (attemptPiece K cell coeff terminal b L s T j a).Nonempty) :
    attemptPiece K cell coeff terminal b L s T j a = K ∩ {x | cell a.1.val x = a.2} := by
  obtain ⟨y,hy⟩ := h
  ext x
  constructor
  · intro hx; exact ⟨hx.1,hx.2.2⟩
  · intro hx
    exact ⟨hx.1,attempt_path_cell cell coeff terminal b L s T href j a.1.val y x
      hy.2.1 (hx.2.trans hy.2.2.symm),hx.2⟩

theorem attempt_piece_measurable (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c}) :
    MeasurableSet (attemptPiece K cell coeff terminal b L s T j a) := by
  by_cases h : (attemptPiece K cell coeff terminal b L s T j a).Nonempty
  · rw [attempt_piece_eq K cell coeff terminal b L s T j a href h]
    exact hK.inter (hm _ _)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact MeasurableSet.empty

/-- Distinct active tags in the same generation are disjoint. -/
theorem attempt_piece_disjoint (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) : Pairwise (fun a d : Fin (L+1) × C =>
      Disjoint (attemptPiece K cell coeff terminal b L s T j a)
        (attemptPiece K cell coeff terminal b L s T j d)) := by
  intro a d hne
  rw [Set.disjoint_left]
  intro x hx hy
  have hdepth : a.1.val = d.1.val := Option.some.inj (hx.2.1.symm.trans hy.2.1)
  apply hne
  apply Prod.ext
  · exact Fin.ext hdepth
  · exact hx.2.2.symm.trans (by simpa only [hdepth] using hy.2.2)

/-- The union of active roots at a generation. -/
noncomputable def attemptLevel (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) : Set Ω :=
  ⋃ a : Fin (L+1) × C, attemptPiece K cell coeff terminal b L s T j a

theorem level_iff (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (hs : s ≤ L) (x : Ω) :
    x ∈ attemptLevel K cell coeff terminal b L s T j ↔
      x ∈ K ∧ ∃ d, attemptPath cell coeff terminal b L s T x j = some d := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨ha.1,a.1.val,ha.2.1⟩
  · rintro ⟨hx,d,hd⟩
    have hle := (attempt_path_depth cell coeff terminal b L s T hs x j d hd).2
    exact Set.mem_iUnion.mpr ⟨(⟨d,by omega⟩,cell d x),hx,hd,rfl⟩

theorem level_zero (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L) :
    attemptLevel K cell coeff terminal b L s T 0 = K := by
  ext x
  rw [level_iff K cell coeff terminal b L s T 0 hs]
  simp [attemptPath]

/-- Exact child-union identity from the optional path recursion. No
assumed tree parent map or generation contraction is used. -/
theorem level_succ (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (hs : s ≤ L) :
    attemptLevel K cell coeff terminal b L s T (j+1) =
      ⋃ a : Fin (L+1) × C, restartUnion
        (attemptPiece K cell coeff terminal b L s T j a)
        cell coeff terminal b L a.1.val T := by
  ext x
  rw [level_iff K cell coeff terminal b L s T (j+1) hs]
  constructor
  · rintro ⟨hx,d,hd⟩
    cases hp : attemptPath cell coeff terminal b L s T x j with
    | none => simp [attemptPath,hp] at hd
    | some u =>
      have hu := (attempt_path_depth cell coeff terminal b L s T hs x j u hp).2
      let e := stageDepth cell coeff terminal b L u x T
      rw [attemptPath,hp] at hd
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
      by_cases h : e < L ∧ ¬ terminal e (cell e x)
      · exact Set.mem_iUnion.mpr ⟨(⟨u,by omega⟩,cell u x),⟨hx,hp,rfl⟩,h.1,h.2⟩
      · simp [h] at hd
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨hK,hp,_⟩,hd,ht⟩ := ha
    refine ⟨hK,stageDepth cell coeff terminal b L a.1.val x T,?_⟩
    rw [attemptPath,hp]
    change (if stageDepth cell coeff terminal b L a.1.val x T < L ∧
      ¬ terminal (stageDepth cell coeff terminal b L a.1.val x T)
        (cell (stageDepth cell coeff terminal b L a.1.val x T) x)
      then some (stageDepth cell coeff terminal b L a.1.val x T) else none) = _
    rw [if_pos ⟨hd,ht⟩]

/-- Additivity of real integrals over a finite pairwise-disjoint family,
including empty pieces. This is used for both length and energy. -/
theorem disjoint_integral {A : Type*} [Fintype A]
    (μ : Measure Ω) (S : A → Set Ω) (hm : ∀ a, MeasurableSet (S a))
    (hd : Pairwise (fun a c => Disjoint (S a) (S c)))
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x in (⋃ a, S a), f x ∂μ) = ∑ a, ∫ x in S a, f x ∂μ := by
  classical
  have hu : MeasurableSet (⋃ a, S a) := MeasurableSet.iUnion hm
  have he : (⋃ a, S a).indicator f = fun x => ∑ a, (S a).indicator f x := by
    funext x
    by_cases hx : x ∈ ⋃ a, S a
    · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single a, Set.indicator_of_mem ha]
      · intro c _ hc
        exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hc) h ha) _
      · simp
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro a _
      exact Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨a,h⟩)) _
  rw [← integral_indicator hu, he, integral_finsetSum _ (fun a _ => hf.indicator (hm a))]
  exact Finset.sum_congr rfl (fun a _ => integral_indicator (hm a))

/-- From local restart contractions to a global packing bound
for any integrable nonnegative density. In particular f=1 and f=‖g‖²
use the same geometric tree, without an extra depth factor. -/
theorem attempt_integral_packing (μ : Measure Ω)
    (K : Set Ω) (hK : MeasurableSet K) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (f : Ω → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlocal : ∀ j (a : Fin (L+1) × C),
      let R := attemptPiece K cell coeff terminal b L s T j a
      (∫ x in restartUnion R cell coeff terminal b L a.1.val T, f x ∂μ) ≤
        ρ * ∫ x in R, f x ∂μ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ a : Fin (L+1) × C,
      ∫ x in attemptPiece K cell coeff terminal b L s T j a, f x ∂μ) ≤
      (∫ x in K, f x ∂μ)/(1-ρ) := by
  classical
  let P := attemptPiece K cell coeff terminal b L s T
  let U := attemptLevel K cell coeff terminal b L s T
  let M : ℕ → ℝ := fun j => ∫ x in U j, f x ∂μ
  have hp (j : ℕ) (a : Fin (L+1) × C) : MeasurableSet (P j a) :=
    attempt_piece_measurable K hK cell coeff terminal b L s T j a href hm
  have hsum (j : ℕ) : M j = ∑ a, ∫ x in P j a, f x ∂μ :=
    disjoint_integral μ (P j) (hp j)
      (attempt_piece_disjoint K cell coeff terminal b L s T j) f hf
  have hM0 : M 0 = ∫ x in K, f x ∂μ := by
    dsimp [M,U]; rw [level_zero K cell coeff terminal b L s T hs]
  have hstep (j : ℕ) : M (j+1) ≤ ρ*M j := by
    let S := fun a : Fin (L+1) × C => restartUnion (P j a) cell coeff terminal b L a.1.val T
    have hS (a : Fin (L+1) × C) : MeasurableSet (S a) :=
      restart_union_measurable _ (hp j a) cell coeff terminal b L _ T
        (Nat.le_of_lt_succ a.1.isLt) href hm
    have hdis : Pairwise (fun a d => Disjoint (S a) (S d)) := by
      intro a d had
      exact (attempt_piece_disjoint K cell coeff terminal b L s T j had).mono
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    change (∫ x in U (j+1), f x ∂μ) ≤ ρ*M j
    rw [show U (j+1) = ⋃ a, S a from level_succ K cell coeff terminal b L s T j hs,
      disjoint_integral μ S hS hdis f hf, hsum j, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hlocal j a)
  have h0 : 0 ≤ M 0 := by rw [hM0]; exact integral_nonneg hf0
  have h := packing_of_contracted_generations M ρ hρ0 hρ1 h0 hstep N
  rw [hM0] at h
  simpa only [hsum] using h

end StagePackingAux
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section PathCongruence
variable {Ω C X : Type*} [NormedAddCommGroup X]
attribute [local instance] Classical.propDecidable

/-- A first stop is unchanged when its predicates agree along the path. -/
theorem first_stop_congr (cell : ℕ → Ω → C) (p q : ℕ → C → Prop)
    (T : ℕ) (x : Ω) (h : ∀ i, p i (cell i x) ↔ q i (cell i x)) :
    firstStop cell p T x = firstStop cell q T x := by
  apply le_antisymm
  · apply first_stop_le
    rcases first_stop_eligible cell q T x with hq | hq
    · exact Or.inl ⟨hq.1,(h _).mpr hq.2⟩
    · exact Or.inr hq
  · apply first_stop_le
    rcases first_stop_eligible cell p T x with hp | hp
    · exact Or.inl ⟨hp.1,(h _).mp hp.2⟩
    · exact Or.inr hp

theorem stage_coeff_congr (cell : ℕ → Ω → C) (c c' : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω)
    (h : ∀ d, s ≤ d → c d (cell d x) = c' d (cell d x)) (j : ℕ) :
    stageDepth cell c terminal b L s x j = stageDepth cell c' terminal b L s x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stageDepth]
    rw [← ih]
    let d := stageDepth cell c terminal b L s x j
    have hdepth : ∀ i, s ≤ stageDepth cell c terminal b L s x i := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i hi => exact hi.trans (stage_ge cell c terminal b L s x i)
    have hd : s ≤ d := hdepth j
    change nextDepth cell c terminal b L d x = nextDepth cell c' terminal b L d x
    unfold nextDepth
    by_cases ha : d < L ∧ ¬ terminal d (cell d x)
    · rw [if_pos ha,if_pos ha]
      congr 1
      apply first_stop_congr
      intro i
      rw [h d hd,h (d+1+i) (by omega)]
    · rw [if_neg ha,if_neg ha]

/-- The root cell is inherited by every finer cell on its path. -/
theorem descendant_in_piece [Fintype C] [DecidableEq C]
    [MeasurableSpace Ω] (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hK : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hs : s ≤ L) (x : Ω)
    (hx : x ∈ attemptPiece K cell coeff terminal b L s T j a)
    (d : ℕ) (hd : a.1.val ≤ d) :
    {y | cell d y = cell d x} ⊆ attemptPiece K cell coeff terminal b L s T j a := by
  have hdepth := (attempt_path_depth cell coeff terminal b L s T hs x j a.1.val hx.2.1).1
  have hsd : s ≤ d := by omega
  intro y hy
  have he := href a.1.val d hd y x hy
  exact ⟨hK x hx.1 d hsd hy,
    attempt_path_cell cell coeff terminal b L s T href j a.1.val x y hx.2.1 he,
    he.trans hx.2.2⟩

/-- The full block of T transitions cannot have been reached before the row
unless the row belongs to a later attempt. -/
theorem last_anchor (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω)
    (hs : s ≤ r) (hT : 0 < T) (hb : 0 ≤ b)
    (hafter : r < stageDepth cell coeff terminal b L s x T) :
    ∃ j < T, stageDepth cell coeff terminal b L s x j ≤ r ∧
      r < stageDepth cell coeff terminal b L s x (j+1) ∧
      ‖coeff r (cell r x) - coeff (stageDepth cell coeff terminal b L s x j)
        (cell (stageDepth cell coeff terminal b L s x j) x)‖ ≤ b := by
  classical
  let E := (Finset.range (T+1)).filter (fun j => stageDepth cell coeff terminal b L s x j ≤ r)
  have h0 : 0 ∈ E := by simp [E,stageDepth,hs]
  let j := E.max' ⟨0,h0⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem E ⟨0,h0⟩)
  have hjT : j < T := by
    have hjle := Finset.mem_range.mp hj.1
    by_contra hn
    have he : j = T := by omega
    exact (not_le_of_gt hafter) (he ▸ hj.2)
  have hn : r < stageDepth cell coeff terminal b L s x (j+1) := by
    by_contra hn
    have he : j+1 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt hn⟩
    have hh := Finset.le_max' E (j+1) he
    omega
  refine ⟨j,hjT,hj.2,hn,?_⟩
  rcases lt_or_eq_of_le hj.2 with hlt | he
  · exact (before_next_small cell coeff terminal b L _ x r hlt hn).2
  · rw [he,sub_self,norm_zero]; exact hb

end PathCongruence
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section StagePacking
variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
attribute [local instance] Classical.propDecidable

/-- Integral on a root equals its restricted L² energy. -/
theorem restrict_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S) (g : Lp H 2 μ) :
    ‖restrictL2 μ S hS g‖^2 = ∫ x in S, ‖g x‖^2 ∂μ := by
  rw [L2_norm_sq_integral μ,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [restrict_ae μ S hS g] with x hx
  by_cases hm : x ∈ S
  · rw [hx,Set.indicator_of_mem hm,Set.indicator_of_mem hm]
  · rw [hx,Set.indicator_of_notMem hm,Set.indicator_of_notMem hm,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Invariance on descendant
cells removes the former independent local-budget hypothesis. Positive
mass of each occupied cell and closure of the initial root are explicit. -/
theorem piece_contract {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (ρ : ℝ) (hρ : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*τ)^2) ≤ ρ) (j : ℕ) (p : Fin (L+1) × C) :
    let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
    let R := attemptPiece K cell coeff terminal (τ*a) L s T j p
    let S := restartUnion R cell coeff terminal (τ*a) L p.1.val T
    (μ S).toReal ≤ ρ*(μ R).toReal ∧
      (∫ x in S, ‖g x‖^2 ∂μ) ≤ ρ*(∫ x in R, ‖g x‖^2 ∂μ) := by
  classical
  dsimp only
  let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
  let R := attemptPiece K cell coeff terminal (τ*a) L s T j p
  let S := restartUnion R cell coeff terminal (τ*a) L p.1.val T
  have hR := attempt_piece_measurable K hK cell coeff terminal (τ*a) L s T j p href hm
  let z := restrictL2 μ R hR g
  let coeff' := stageCoeff μ cell hm mask φ ε hΦ z k
  have hcoeff (x : Ω) (hx : x ∈ R) (d : ℕ) (hd : p.1.val ≤ d) :
      coeff' d (cell d x) = coeff d (cell d x) := by
    have hsub := descendant_in_piece K cell coeff terminal (τ*a) L s T j p href hKcell hs x hx d hd
    have hne (i : Fin n) : ε i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1/D) (hε i))
    unfold coeff' coeff stageCoeff
    exact congrArg (WithLp.toLp 2) (coeff_root_invariant μ _ R (hm d (cell d x)) hR
      hsub (hpos x hx.1 d) (fun l => mask d l (cell d x)) φ ε hne hΦ g k)
  have hS_eq : S = restartUnion R cell coeff' terminal (τ*a) L p.1.val T := by
    ext x
    by_cases hx : x ∈ R
    · have he := stage_coeff_congr cell coeff' coeff terminal (τ*a) L p.1.val x
        (hcoeff x hx) T
      simp [S,restartUnion,hx,he]
    · simp [S,restartUnion,hx]
  obtain ⟨hS,hM,hE⟩ := restart_budget μ R hR cell hm mask φ ε hΦ g k terminal
    D a τ hD ha hτ hε hcap L p.1.val T (Nat.le_of_lt_succ p.1.isLt) hT href hinherit
  change (μ S).toReal ≤ _ ∧ _
  constructor
  · rw [hS_eq]
    exact hM.trans (mul_le_mul_of_nonneg_right hρ ENNReal.toReal_nonneg)
  · change (∫ x in S, ‖g x‖^2 ∂μ) ≤ ρ*(∫ x in R, ‖g x‖^2 ∂μ)
    rw [hS_eq,← restrict_energy μ _ hS g,← restrict_energy μ R hR g]
    exact hE.trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))

/-- Both budgets on a size segment, over all finitely many
possible generations. The factor is independent of the horizon L. -/
theorem segment_packing {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (hhalf : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*τ)^2) ≤ 1/2) :
    let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
    let P := attemptPiece K cell coeff terminal (τ*a) L s T
    (∑ j ∈ Finset.range (L+1), ∑ p : Fin (L+1) × C, (μ (P j p)).toReal) ≤ 2*(μ K).toReal ∧
    (∑ j ∈ Finset.range (L+1), ∑ p : Fin (L+1) × C, ∫ x in P j p, ‖g x‖^2 ∂μ) ≤
      2*‖g‖^2 := by
  classical
  dsimp only
  let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
  let P := attemptPiece K cell coeff terminal (τ*a) L s T
  have hc (j : ℕ) (p : Fin (L+1) × C) := piece_contract μ K hK cell hm mask φ ε hΦ g k terminal
    D a τ hD ha hτ hε hcap L s T hs hT href hinherit hKcell hpos (1/2) hhalf j p
  have hi : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  constructor
  · have h := attempt_integral_packing μ K hK cell coeff terminal (τ*a) L s T hs href hm
      (fun _ => (1:ℝ)) (integrable_const _) (fun _ => by norm_num) (1/2) (by norm_num) (by norm_num)
      (fun j p => by simpa [integral_const,Measure.real,smul_eq_mul] using (hc j p).1) (L+1)
    have hone (X : Set Ω) : (∫ _x in X, (1:ℝ) ∂μ) = (μ X).toReal := by
      simp [Measure.real]
    simp only [hone] at h
    exact h.trans (le_of_eq (by ring))
  · have h := attempt_integral_packing μ K hK cell coeff terminal (τ*a) L s T hs href hm
      (fun x => ‖g x‖^2) hi (fun x => sq_nonneg _) (1/2) (by norm_num) (by norm_num)
      (fun j p => (hc j p).2) (L+1)
    have hKle : (∫ x in K, ‖g x‖^2 ∂μ) ≤ ‖g‖^2 := by
      rw [L2_norm_sq_integral μ,← integral_indicator hK]
      apply integral_mono_ae (hi.indicator hK) hi
      filter_upwards [] with x
      by_cases hx : x ∈ K <;> simp [hx,sq_nonneg]
    calc
      _ ≤ (∫ x in K, ‖g x‖^2 ∂μ)/(1-1/2) := h
      _ = 2*(∫ x in K, ‖g x‖^2 ∂μ) := by ring
      _ ≤ 2*‖g‖^2 := mul_le_mul_of_nonneg_left hKle (by norm_num)

end StagePacking
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
section RowOwner
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C]
  [DecidableEq C] [NormedAddCommGroup X]
attribute [local instance] Classical.propDecidable

/-- The maximum eligible attempt owns a whole row, and its final stage
is strictly below the row in the tree (greater numerical depth). Terminal cells of the size segment cannot
precede a retained row. -/
theorem owned_row_last_anchor (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T r : ℕ) (hs : s ≤ r) (hr : r < L) (hT : 0 < T) (hb : 0 ≤ b)
    (x : Ω) (hx : x ∈ K)
    (hterminal : ∀ d, s ≤ d → d ≤ r → ¬ terminal d (cell d x)) :
    ∃ j : Fin (L+1), ∃ p : Fin (L+1) × C,
      x ∈ attemptPiece K cell coeff terminal b L s T j.val p ∧ p.1.val ≤ r ∧
      ∃ i : Fin (T+1), i.val < T ∧
        stageDepth cell coeff terminal b L p.1.val x i.val ≤ r ∧
        r < stageDepth cell coeff terminal b L p.1.val x (i.val+1) ∧
        ‖coeff r (cell r x) - coeff (stageDepth cell coeff terminal b L p.1.val x i.val)
          (cell (stageDepth cell coeff terminal b L p.1.val x i.val) x)‖ ≤ b := by
  classical
  obtain ⟨j,hj,hmax⟩ := owner_generation cell coeff terminal b L s T r x hs
  obtain ⟨hjrange,d,hd,hpath⟩ := Finset.mem_filter.mp hj
  have hjle := Finset.mem_range.mp hjrange
  have hds := (attempt_path_depth cell coeff terminal b L s T (by omega) x j d hpath).1
  have hdL : d ≤ L := by omega
  let e := stageDepth cell coeff terminal b L d x T
  have he : r < e := by
    by_contra h
    have her : e ≤ r := le_of_not_gt h
    have hsd : s ≤ d := by omega
    have hde : d ≤ e := by
      have hh : ∀ k, d ≤ stageDepth cell coeff terminal b L d x k := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (stage_ge cell coeff terminal b L d x k)
      exact hh T
    have hactive : e < L ∧ ¬ terminal e (cell e x) :=
      ⟨by omega,hterminal e (hsd.trans hde) her⟩
    have hn : attemptPath cell coeff terminal b L s T x (j+1) = some e := by
      rw [attemptPath,hpath]
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some e
      rw [if_pos hactive]
    have hj1 : j+1 < L+1 := by
      have hh := (attempt_path_depth cell coeff terminal b L s T (by omega) x (j+1) e hn).1
      have hm : j+1 ≤ (j+1)*T := by
        calc
          j+1 = (j+1)*1 := by simp
          _ ≤ (j+1)*T := Nat.mul_le_mul_left _ (by omega)
      omega
    have helig : j+1 ∈ eligibleAttempts cell coeff terminal b L s T r x :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1,⟨e,her,hn⟩⟩
    have hh := hmax _ helig
    omega
  obtain ⟨i,hi,hlo,hhi,hsmall⟩ := last_anchor cell coeff terminal b L d T r x hd hT hb he
  exact ⟨⟨j,hjle⟩,(⟨d,by omega⟩,cell d x),⟨hx,hpath,rfl⟩,hd,⟨i,by omega⟩,hi,hlo,hhi,hsmall⟩

/-- Restriction of the original row contraction to any chosen owner
family. There is no factor counting the number of owners. -/
theorem subfamily_bessel {Row X' : Type*} [Fintype Row]
    [NormedAddCommGroup X'] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (B : (r : Row) → X' → Y r) (hB : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (p : Row → Prop) [DecidablePred p] (z : X') :
    (∑ r : {r // p r}, ‖B r.val z‖^2) ≤ ‖z‖^2 := by
  classical
  have h : (∑ r : {r // p r}, ‖B r.val z‖^2) =
      ∑ r ∈ Finset.univ.filter p, ‖B r z‖^2 :=
    (Finset.sum_subtype (Finset.univ.filter p) (by simp) (fun r => ‖B r z‖^2)).symm
  rw [h]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => sq_nonneg _)).trans (hB z)

end RowOwner
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Convert the integral packing budgets into the row-energy
bound for one size segment. -/
theorem segment_rows_of_packing {Ω C X Row H : Type*}
    [MeasurableSpace Ω] [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    [Fintype Row] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (g : Lp H 2 μ)
    (owner : Row → Fin (L+1) × (Fin (L+1) × C)) (cost : Row → ℝ)
    (D a U : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hmass : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      (μ (attemptPiece K cell coeff terminal b L s T j.val p)).toReal) ≤ 2*(μ K).toReal)
    (henergy : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      ∫ x in attemptPiece K cell coeff terminal b L s T j.val p, ‖g x‖^2 ∂μ) ≤ 2*‖g‖^2)
    (hrow : ∀ i : Fin (L+1) × (Fin (L+1) × C),
      let R := attemptPiece K cell coeff terminal b L s T i.1.val i.2
      (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
        2*U*(∫ x in R, ‖g x‖^2 ∂μ)+2*(D⁻¹)^20*D^3*(a^2*(μ R).toReal)) :
    (∑ r, cost r) ≤ 4*U*‖g‖^2+4*(D⁻¹)^20*D^3*(a^2*(μ K).toReal) := by
  classical
  let R := fun i : Fin (L+1) × (Fin (L+1) × C) => attemptPiece K cell coeff terminal b L s T i.1.val i.2
  let energy := fun i => ∫ x in R i, ‖g x‖^2 ∂μ
  let mass := fun i => a^2*(μ (R i)).toReal
  have he : (∑ i, energy i) ≤ 2*‖g‖^2 := by
    simpa only [Fintype.sum_prod_type,energy,R] using henergy
  have hm : (∑ i, mass i) ≤ 2*(a^2*(μ K).toReal) := by
    dsimp only [mass]
    rw [← Finset.mul_sum]
    have hh : (∑ i, (μ (R i)).toReal) ≤ 2*(μ K).toReal := by
      simpa only [Fintype.sum_prod_type,R] using hmass
    calc
      _ ≤ a^2*(2*(μ K).toReal) := mul_le_mul_of_nonneg_left hh (sq_nonneg a)
      _ = _ := by ring
  exact attempt_owner_sum owner cost energy mass U D (‖g‖^2) (a^2*(μ K).toReal)
    hU hD he hm (fun i => by
      have h := hrow i
      change _ ≤ 2*U*energy i+2*(D⁻¹)^20*D^3*mass i at h
      convert h)

/-- The scalar logarithmic estimate obtained by summing segment
row bounds. Unlike the full paper target, this still takes the local
segment row estimates and the cutoff envelope as hypotheses. -/
theorem global_square_bound {K : Type*} [Fintype K]
    (rowEnergy rep avg : K → ℝ) (D U Z : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hrep : (∑ k, rep k) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*Z^2)
    (havg : (∑ k, avg k) ≤ (16/3)*Z^2)
    (hrow : ∀ k, rowEnergy k ≤ 4*U*rep k+4*(D⁻¹)^20*D^3*avg k) :
    (∑ k, rowEnergy k) ≤
      (4*U*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*Z^2 :=
  global_compression_budget rowEnergy rep avg D (3+7*Real.log D/Real.log 2) U Z
    hD hU hrep havg hrow

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Lift a pointwise synthesis on a row cell to an equality of restricted
Bochner L² elements. The global columns can be birth-masked; only their
values on the row matter for nonzero coefficients. -/
theorem restrict_synthesis {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (u : Set Ω) (hu : MeasurableSet u) (Φ : I → Lp H 2 μ)
    (c : I → ℂ) (w : Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, x ∈ u → w x = ∑ i, c i • Φ i x) :
    restrictL2 μ u hu w = ∑ i, c i • restrictL2 μ u hu (Φ i) := by
  classical
  apply Lp.ext
  have hs (i : I) : ∀ᵐ x ∂μ, (c i • restrictL2 μ u hu (Φ i)) x =
      c i • u.indicator (fun y => Φ i y) x := by
    filter_upwards [Lp.coeFn_smul (c i) (restrictL2 μ u hu (Φ i)),
      restrict_ae μ u hu (Φ i)] with x h1 h2
    rw [h1]
    change c i • (restrictL2 μ u hu (Φ i)) x = _
    rw [h2]
  filter_upwards [restrict_ae μ u hu w,
    lp_sum_ae μ (fun i => c i • restrictL2 μ u hu (Φ i)),ae_all_iff.mpr hs,h] with x hw hsum hc hx
  rw [hw,hsum]
  by_cases hm : x ∈ u
  · rw [Set.indicator_of_mem hm,hx hm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i,Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [hc i,Set.indicator_of_notMem hm,smul_zero]

/-- Nonzero coefficients of a local mask may use the raw private column
on its cell but the global error calculation must use the extension by
zero from its birth set. This bridge avoids imposing a false global
cardinality bound on all private coordinates. -/
theorem birth_synthesis {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (u : Set Ω) (hu : MeasurableSet u)
    (birth : I → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (c : I → ℂ) (w : Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, x ∈ u → w x = ∑ i, c i • Φ i x)
    (hs : ∀ i, c i ≠ 0 → u ⊆ birth i) :
    restrictL2 μ u hu w = ∑ i, c i • restrictL2 μ u hu
      (l2Columns μ (fun i => (birth i).indicator (Φ i))
        (fun i => (hΦ i).indicator (hb i).nullMeasurableSet) i) := by
  classical
  apply restrict_synthesis
  have he (i : I) := MemLp.coeFn_toLp ((hΦ i).indicator (hb i).nullMeasurableSet)
  filter_upwards [ae_all_iff.mpr he,h] with x hx hw hm
  rw [hw hm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : c i = 0
  · simp [hc]
  · change c i • Φ i x = c i • (((hΦ i).indicator (hb i).nullMeasurableSet).toLp ((birth i).indicator (Φ i))) x
    rw [hx i,Set.indicator_of_mem (hs i hc hm)]

open Classical in
/-- The local estimate for one attempt with the stage index constructed
from its last anchor. The row cells and the fact that their T-th stage
lies below them are the ownership input, now furnished by
owned_row_last_anchor. -/
theorem attempt_rows {Ω C Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | cell d x = c} ⊆ birth i)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 ≤ D) (hb0 : 0 ≤ τ*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (rdepth : Row → ℕ) (point : Row → Ω)
    (hdepth : ∀ r, s ≤ rdepth r)
    (hsub : ∀ r, {x | cell (rdepth r) x = cell (rdepth r) (point r)} ⊆ R)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (restrictL2 μ {x | cell (rdepth r) x = cell (rdepth r) (point r)}
      (hm _ _) z) = B r z)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (hafter : ∀ r, rdepth r < stageDepth cell
      (stageCoeff μ cell hm mask φ ε hΦ (restrictL2 μ R hR g) k)
      terminal (τ*a) L s (point r) T) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (privateColumn φ ε) hΦ) g (k+1))‖^2) ≤
    2*(dyadicLength T)^(2*(k+1))*‖restrictL2 μ R hR g‖^2 +
      2*τ^2*a^2*D^3*(μ R).toReal := by
  classical
  let z := restrictL2 μ R hR g
  let coeff := stageCoeff μ cell hm mask φ ε hΦ z k
  let label := stageLabel cell coeff terminal (τ*a) L s hs
  let F := maskedColumns (fun t a => {x | label t x = a}) (stageMask label mask)
    (privateColumn φ ε)
  let u := fun r : Row => {x | cell (rdepth r) x = cell (rdepth r) (point r)}
  let hu : ∀ r, MeasurableSet (u r) := fun r => hm _ _
  let actual := fun r : Row => localProduct (localColumns μ (u r) (hu r)
    (fun l => mask (rdepth r) l (cell (rdepth r) (point r))) (privateColumn φ ε) hΦ) g (k+1)
  obtain ⟨hc,hr,hsyn⟩ := stage_actual_synthesis μ cell hm mask φ ε hΦ z k terminal
    (τ*a) L s hs href hinherit
  have hex (r : Row) := last_anchor cell coeff terminal (τ*a) L s T (rdepth r) (point r)
    (hdepth r) hT hb0 (hafter r)
  let j := fun r : Row => Classical.choose (hex r)
  have hj (r : Row) := Classical.choose_spec (hex r)
  let N : Row → Fin (T+1) := fun r => ⟨j r,by have h : j r < T := (hj r).1; omega⟩
  let d := fun r : Row => stageDepth cell coeff terminal (τ*a) L s (point r) (j r)
  let c := fun r : Row => (coeff (rdepth r) (cell (rdepth r) (point r))).ofLp
  let e := fun r : Row => (coeff (d r) (cell (d r) (point r))).ofLp
  let Ψ := l2Columns μ (fun i => (birth i).indicator (privateColumn φ ε i))
    (fun i => (hΦ i).indicator (hb i).nullMeasurableSet)
  have hsmall (r : Row) : (∑ i, ‖c r i-e r i‖^2) ≤ (τ*a)^2 := by
    have h := (hj r).2.2.2
    have heq : ‖coeff (rdepth r) (cell (rdepth r) (point r)) -
        coeff (d r) (cell (d r) (point r))‖^2 = ∑ i, ‖c r i-e r i‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [← heq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hraw (i : Fin n) : ∀ᵐ x ∂μ, Ψ i x = (birth i).indicator (privateColumn φ ε i) x :=
    MemLp.coeFn_toLp ((hΦ i).indicator (hb i).nullMeasurableSet)
  have hcap' (i : Fin n) : ∀ᵐ x ∂μ, ‖Ψ i x‖ ≤ D := by
    filter_upwards [hraw i,hcap i] with x hx hbound
    by_cases h : x ∈ birth i
    · rw [hx,Set.indicator_of_mem h]; exact hbound h
    · rw [hx,Set.indicator_of_notMem h,norm_zero]; exact hD
  have hzero (i : Fin n) : ∀ᵐ x ∂μ, x ∉ birth i → Ψ i x = 0 := by
    filter_upwards [hraw i] with x hx h
    rw [hx,Set.indicator_of_notMem h]
  have hactual (r : Row) : restrictL2 μ (u r) (hu r) (actual r) =
      ∑ i, c r i • restrictL2 μ (u r) (hu r) (Ψ i) := by
    apply birth_synthesis μ (u r) (hu r) birth hb (privateColumn φ ε) hΦ (c r) (actual r)
    · have hz : ∀ᵐ x ∂μ, x ∈ u r → g x = z x := by
        filter_upwards [restrict_ae μ R hR g] with x hx hmem
        rw [show z x = R.indicator (fun y => g y) x from hx,Set.indicator_of_mem (hsub r hmem)]
      have hcongr := local_product_congr μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (privateColumn φ ε) hΦ g z hz (k+1)
      have hrepr := (local_coeff_spec μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (privateColumn φ ε) hΦ z k).2
      filter_upwards [hcongr,hrepr] with x hx hy hmem
      exact (hx hmem).trans (hy hmem)
    · intro i hi
      apply hbirth (rdepth r) k (cell (rdepth r) (point r)) i
      by_contra hn
      exact hi ((local_coeff_spec μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (privateColumn φ ε) hΦ z k).1 i hn)
  have hanchor (r : Row) : restrictL2 μ (u r) (hu r)
      (anchorOrderedProduct μ F hc (N r) (k+1) z) =
      ∑ i, e r i • restrictL2 μ (u r) (hu r) (Ψ i) := by
    apply birth_synthesis μ (u r) (hu r) birth hb (privateColumn φ ε) hΦ (e r)
    · rw [ordered_product_eq]
      filter_upwards [hsyn (j r)] with x hx hmem
      have hlabel : label (j r) x = label (j r) (point r) :=
        (stage_fiber cell coeff terminal (τ*a) L s hs href (j r) (point r) x).mpr
          (href (d r) (rdepth r) (hj r).2.1 x (point r) hmem)
      refine hx.trans ?_
      change (∑ i, (coeff (label (j r) x).1.val (label (j r) x).2).ofLp i •
        privateColumn φ ε i x) = _
      rw [hlabel]
      rfl
    · intro i hi x hx
      have hmask : i ∈ mask (d r) k (cell (d r) (point r)) := by
        by_contra hn
        exact hi ((local_coeff_spec μ {x | cell (d r) x = cell (d r) (point r)}
          (hm _ _) (fun l => mask (d r) l (cell (d r) (point r)))
          (privateColumn φ ε) hΦ z k).1 i hn)
      exact hbirth (d r) k (cell (d r) (point r)) i hmask
        (href (d r) (rdepth r) (hj r).2.1 x (point r) hx)
  exact attempt_stage_rows μ R hR u hu hsub birth Ψ B c e actual g τ a D hD F hc hr
    (k+1) N hcard hcap' hzero hsmall hrow hlocal hactual hanchor

end TrilinearHilbert

/-! Join the restart packing and row estimates. -/
noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Stop at the first cell belonging to a different size segment. -/
def stageTerminal {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s : ℕ) (d : ℕ) (c : C) : Prop :=
  ∃ x, cell d x = c ∧ rootDepth (fun i => avg i (cell i x)) d ≠ s

theorem terminal_iff {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s d : ℕ) (x : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y) :
    stageTerminal cell avg s d (cell d x) ↔
      rootDepth (fun i => avg i (cell i x)) d ≠ s := by
  constructor
  · rintro ⟨y,hy,hn⟩
    rw [← (spatial_stopping_cell cell avg href d y x hy).1]
    exact hn
  · intro h
    exact ⟨x,rfl,h⟩

/-- The last-root index is itself a selected root. -/
theorem root_idempotent (a : ℕ → ℝ) (n : ℕ) :
    rootDepth a (rootDepth a n) = rootDepth a n := by
  induction n with
  | zero => simp [rootDepth]
  | succ n ih =>
    by_cases h : 2*a (rootDepth a n) < a (n+1)
    · have hs : rootDepth a (n+1) = n+1 := by simp [rootDepth,h]
      simp only [hs]
    · simpa only [rootDepth,if_neg h] using ih

/-- Every ancestor between a retained row and its size root is retained. -/
theorem retained_nonterminal {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s r : ℕ) (x : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hroot : rootDepth (fun i => avg i (cell i x)) r = s) :
    ∀ d, s ≤ d → d ≤ r → ¬ stageTerminal cell avg s d (cell d x) := by
  intro d hd hr
  rw [terminal_iff cell avg s d x href]
  have hfix := root_idempotent (fun i => avg i (cell i x)) r
  rw [hroot] at hfix
  have hlo := root_monotone (fun i => avg i (cell i x)) hd
  have hhi := root_monotone (fun i => avg i (cell i x)) hr
  rw [hfix] at hlo
  rw [hroot] at hhi
  intro hn
  exact hn (le_antisymm hhi hlo)

/-- Equality of the first-layer refits propagates through the entire
ordered product; no commutation of the subsequent layers is needed. -/
theorem first_layer_product {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (F : ℕ → I → Lp H 2 μ) (g z : Lp H 2 μ)
    (h : columnProjection (F 0) g = columnProjection (F 0) z) (k : ℕ) :
    localProduct F g (k+1) = localProduct F z (k+1) := by
  induction k with
  | zero => simpa [localProduct] using h
  | succ k ih =>
    change columnProjection (F (k+1)) (localProduct F g (k+1)) =
      columnProjection (F (k+1)) (localProduct F z (k+1))
    rw [ih]

theorem zero_cap {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure Ω)
    (g : Lp H 2 μ) (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ 0) : g = 0 := by
  apply Lp.ext
  have he : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0 : H)) := Lp.coeFn_zero _ _ _
  filter_upwards [h,he] with x hx hz
  rw [hz]
  exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))

/-- For an owned row the T-th stage is strictly deeper than the row. The full stage bound is needed by
attempt_rows. -/
theorem owned_stage_after {Ω C X : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    (K : Set Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ)
    (hs : s ≤ r) (hr : r < L) (hT : 0 < T) (hb : 0 ≤ b)
    (x : Ω) (hx : x ∈ K)
    (hterminal : ∀ d, s ≤ d → d ≤ r → ¬ terminal d (cell d x)) :
    ∃ i : Fin (L+1) × (Fin (L+1) × C),
      x ∈ attemptPiece K cell coeff terminal b L s T i.1.val i.2 ∧
      i.2.1.val ≤ r ∧ r < stageDepth cell coeff terminal b L i.2.1.val x T := by
  obtain ⟨j,p,hp,hd,i,hi,hlo,hhi,_⟩ := owned_row_last_anchor K cell coeff terminal b L s T r hs hr hT hb x hx hterminal
  have hmono : Monotone (fun k => stageDepth cell coeff terminal b L p.1.val x k) := by
    apply monotone_nat_of_le_succ
    intro k
    exact stage_ge cell coeff terminal b L p.1.val x k
  exact ⟨(j,p),hp,hd,hhi.trans_le (hmono (by omega : i.val+1 ≤ T))⟩

open Classical in
/-- Positive-average segment: use deepest owners to partition the
rows, derive both packing budgets from the same coefficient field, and
apply the per-attempt bound on each owner subtype. No local row-energy
or global packing premise is supplied. -/
theorem segment_rows {Ω C Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | cell d x = c} ⊆ birth i)
    (g : Lp (ColumnValue n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a : ℝ) (hD : 2 ≤ D) (ha : 0 < a)
    (hε : ∀ i, 1/D ≤ ε i) (hgcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (rdepth : Row → ℕ) (point : Row → Ω)
    (hdepth : ∀ r, s ≤ rdepth r ∧ rdepth r < L)
    (hpoint : ∀ r, point r ∈ K)
    (hterminal : ∀ r d, s ≤ d → d ≤ rdepth r → ¬ terminal d (cell d (point r)))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (restrictL2 μ {x | cell (rdepth r) x = cell (rdepth r) (point r)}
      (hm _ _) z) = B r z)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (hhalf : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (privateColumn φ ε) hΦ) g (k+1))‖^2) ≤
      4*(dyadicLength T)^(2*(k+1))*‖g‖^2+4*(D⁻¹)^20*D^3*(a^2*(μ K).toReal) := by
  classical
  let τ : ℝ := (D⁻¹)^10
  have hDp : 0 < D := by linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let coeff := stageCoeff μ cell hm mask φ ε hΦ g k
  let I := Fin (L+1) × (Fin (L+1) × C)
  let R := fun i : I => attemptPiece K cell coeff terminal (τ*a) L s T i.1.val i.2
  let cost := fun r : Row => ‖B r (localProduct (localColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (privateColumn φ ε) hΦ) g (k+1))‖^2
  have hex (r : Row) := owned_stage_after K cell coeff terminal (τ*a) L s T (rdepth r)
    (hdepth r).1 (hdepth r).2 hT (by positivity) (point r) (hpoint r) (hterminal r)
  let owner : Row → I := fun r => Classical.choose (hex r)
  have ho (r : Row) := Classical.choose_spec (hex r)
  obtain ⟨hM,hE⟩ := segment_packing μ K hK cell hm mask φ ε hΦ g k terminal
    D a τ hDp ha hτ hε hgcap L s T hs hT href hinherit hKcell hpos hhalf
  have hmass : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      (μ (attemptPiece K cell coeff terminal (τ*a) L s T j.val p)).toReal) ≤ 2*(μ K).toReal := by
    exact (Fin.sum_univ_eq_sum_range (fun j => ∑ p : Fin (L+1) × C,
      (μ (attemptPiece K cell coeff terminal (τ*a) L s T j p)).toReal) (L+1)).le.trans hM
  have henergy : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      ∫ x in attemptPiece K cell coeff terminal (τ*a) L s T j.val p, ‖g x‖^2 ∂μ) ≤ 2*‖g‖^2 := by
    exact (Fin.sum_univ_eq_sum_range (fun j => ∑ p : Fin (L+1) × C,
      ∫ x in attemptPiece K cell coeff terminal (τ*a) L s T j p, ‖g x‖^2 ∂μ) (L+1)).le.trans hE
  have hrows (i : I) : (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
      2*(dyadicLength T)^(2*(k+1))*(∫ x in R i, ‖g x‖^2 ∂μ)+
      2*(D⁻¹)^20*D^3*(a^2*(μ (R i)).toReal) := by
    let S := {r : Row // owner r = i}
    have hRi := attempt_piece_measurable K hK cell coeff terminal (τ*a) L s T i.1.val i.2 href hm
    have hmem (r : S) : point r.val ∈ R i := by
      have h := (ho r.val).1
      change point r.val ∈ R (owner r.val) at h
      rwa [r.property] at h
    have hd (r : S) : i.2.1.val ≤ rdepth r.val := by
      have h := (ho r.val).2.1
      change (owner r.val).2.1.val ≤ rdepth r.val at h
      rwa [r.property] at h
    have hsub (r : S) : {x | cell (rdepth r.val) x = cell (rdepth r.val) (point r.val)} ⊆ R i :=
      descendant_in_piece K cell coeff terminal (τ*a) L s T i.1.val i.2 href hKcell hs
        (point r.val) (hmem r) (rdepth r.val) (hd r)
    let coeff' := stageCoeff μ cell hm mask φ ε hΦ (restrictL2 μ (R i) hRi g) k
    have hafter (r : S) : rdepth r.val < stageDepth cell coeff' terminal (τ*a) L i.2.1.val (point r.val) T := by
      have h := (ho r.val).2.2
      change rdepth r.val < stageDepth cell coeff terminal (τ*a) L (owner r.val).2.1.val (point r.val) T at h
      rw [r.property] at h
      have heq (d : ℕ) (hd' : i.2.1.val ≤ d) : coeff d (cell d (point r.val)) = coeff' d (cell d (point r.val)) := by
        have hsub' := descendant_in_piece K cell coeff terminal (τ*a) L s T i.1.val i.2 href hKcell hs
          (point r.val) (hmem r) d hd'
        have hne (v : Fin n) : ε v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1/D) (hε v))
        unfold coeff coeff' stageCoeff
        exact (congrArg (WithLp.toLp 2) (coeff_root_invariant μ _ (R i) (hm _ _) hRi
          hsub' (hpos _ (hpoint r.val) d) (fun l => mask d l (cell d (point r.val))) φ ε hne hΦ g k)).symm
      rw [← stage_coeff_congr cell coeff coeff' terminal (τ*a) L i.2.1.val (point r.val) heq T]
      exact h
    have hB (z : Lp (ColumnValue n) 2 μ) : (∑ r : S, ‖B r.val z‖^2) ≤ ‖z‖^2 :=
      subfamily_bessel (fun r x => B r x) hrow (fun r => owner r = i) z
    have h := attempt_rows μ (R i) hRi cell hm mask φ ε hΦ birth hb hbirth g k terminal
      D a τ (by linarith) (by positivity) L i.2.1.val T (Nat.le_of_lt_succ i.2.1.isLt) hT href hinherit
      (fun r : S => rdepth r.val) (fun r : S => point r.val) hd hsub
      (fun r : S => B r.val) hB (fun r z => hlocal r.val z) hcard hcap hafter
    change (∑ r : S, cost r.val) ≤ _ at h
    rw [restrict_energy μ (R i) hRi g] at h
    have hsum : (∑ r : S, cost r.val) = ∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r :=
      (Finset.sum_subtype (Finset.univ.filter (fun r => owner r = i)) (by simp) cost).symm
    rw [← hsum]
    calc
      _ ≤ 2*(dyadicLength T)^(2*(k+1))*(∫ x in R i, ‖g x‖^2 ∂μ)+2*τ^2*a^2*D^3*(μ (R i)).toReal := h
      _ = _ := by dsimp [τ]; ring
  have hdy := dyadicLength_nonneg T
  exact segment_rows_of_packing μ K cell coeff terminal (τ*a) L s T g owner cost D a
    ((dyadicLength T)^(2*(k+1))) hD (by positivity) hmass henergy hrows

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The stopping average budget expressed as a sum over root
cells, rather than a sum over points or an assumed global budget. -/
theorem selected_average_budget {Ω Q C H : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) :
    let cell := fun d x => ancestor d (leaf x)
    let a := stageMean μ leaf ancestor z
    (∑ j : Fin (N+1), ∑ c : C, if ∃ x, cell j.val x = c ∧
      sizeStop (fun k => a k (cell k x)) j.val then
        (a j.val c)^2*(μ {x | cell j.val x = c}).toReal else 0) ≤ (16/3)*‖z‖^2 := by
  classical
  dsimp only
  let cell := fun d x => ancestor d (leaf x)
  let a := stageMean μ leaf ancestor z
  let f := fun (j : Fin (N+1)) (c : C) => if ∃ x, cell j.val x = c ∧
    sizeStop (fun k => a k (cell k x)) j.val then (a j.val c)^2 else 0
  have he (j : Fin (N+1)) (x : Ω) : f j (cell j.val x) =
      if sizeStop (fun k => a k (cell k x)) j.val then (a j.val (cell j.val x))^2 else 0 := by
    have hiff : (∃ y, cell j.val y = cell j.val x ∧ sizeStop (fun k => a k (cell k y)) j.val) ↔
        sizeStop (fun k => a k (cell k x)) j.val := by
      constructor
      · rintro ⟨y,hy,hs⟩
        apply (stop_prefix_congr _ _ j.val ?_).mp hs
        intro k hk
        rw [show cell k y = cell k x from href k j.val hk (leaf y) (leaf x) hy]
      · intro h; exact ⟨x,rfl,h⟩
    simp only [f,hiff]
  have hfi (j : Fin (N+1)) : Integrable (fun x => f j (cell j.val x)) μ := by
    have heq : (fun x => f j (cell j.val x)) = fun x =>
        ∑ c : C, ({y | cell j.val y = c} : Set Ω).indicator (fun _ => f j c) x := by
      funext x
      rw [Finset.sum_eq_single (cell j.val x)]
      · simp
      · intro c _ hc; exact Set.indicator_of_notMem (by simpa [eq_comm] using hc) _
      · simp
    rw [heq]
    exact integrable_finsetSum _ (fun c _ => (integrable_const _).indicator
      (cell_measurable leaf hm ancestor j.val c))
  have hpoint (x : Ω) : (∑ j : Fin (N+1), f j (cell j.val x)) =
      ((pathAverages (fun k => a k (cell k x)) N).map (fun t => t^2)).sum := by
    simp only [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => if sizeStop (fun k => a k (cell k x)) j then
      (a j (cell j x))^2 else 0) (N+1)]
    exact (stopping_cost_identity (fun k => a k (cell k x)) N).symm
  have h := measured_stopping_budget μ leaf hm ancestor href (fun x => ‖z x‖)
    ((Lp.memLp z).integrable (by norm_num)).norm
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)) (fun _ => norm_nonneg _) N
  change (∫ x, ((pathAverages (fun k => a k (cell k x)) N).map (fun t => t^2)).sum ∂μ) ≤ _ at h
  simp_rw [← hpoint] at h
  rw [integral_finsetSum _ (fun j _ => hfi j), ← L2_norm_sq_integral μ z] at h
  have hcell (j : Fin (N+1)) := integral_cell_constant μ (cell j.val)
    (cell_measurable leaf hm ancestor j.val) (f j)
  simp_rw [hcell] at h
  calc
    _ = ∑ j : Fin (N+1), ∑ c : C, (μ {x | cell j.val x = c}).toReal*f j c := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro c _
      change (if ∃ x, cell j.val x = c ∧ sizeStop (fun k => a k (cell k x)) j.val then
          (a j.val c)^2*(μ {x | cell j.val x = c}).toReal else 0) =
        (μ {x | cell j.val x = c}).toReal*(if ∃ x, cell j.val x = c ∧
          sizeStop (fun k => a k (cell k x)) j.val then (a j.val c)^2 else 0)
      split_ifs <;> ring
    _ ≤ _ := h

/-- Connect a selected size root and its cut refits to the
original input. The zero-average case has zero product by moment
preservation, so the restart algorithm is used only for positive roots. -/
theorem selected_segment_rows {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (ColumnValue n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (s : Fin (N+1)) (c : C) (k T : ℕ) (hT : 0 < T)
    (hcut : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (hroot : ∃ x, ancestor s.val (leaf x) = c ∧ sizeStop
      (fun d => stageMean μ leaf ancestor z d (ancestor d (leaf x))) s.val)
    (howner : ∀ r, ancestor s.val (leaf (point r)) = c ∧
      rootDepth (fun d => stageMean μ leaf ancestor z d (ancestor d (leaf (point r)))) (rdepth r).val = s.val)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (restrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (privateColumn φ ε) hφ) z (k+1))‖^2) ≤
      4*(dyadicLength T)^(2*(k+1))*‖rootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ s c‖^2 +
      4*(D⁻¹)^20*D^3*((stageMean μ leaf ancestor z s.val c)^2*(μ {x | ancestor s.val (leaf x) = c}).toReal) := by
  classical
  let cell := fun d x => ancestor d (leaf x)
  let avg := stageMean μ leaf ancestor z
  let K := {x | cell s.val x = c}
  let meas := cell_measurable leaf hm ancestor
  have rf : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y :=
    fun i j hij x y h => href i j hij (leaf x) (leaf y) h
  let g := rootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ s c
  have hh := root_representative μ leaf hm hpos ancestor href s.val (N-s.val) c z
    (fun d hd x => hhalf d (by have hs := s.isLt; omega) x)
    (fun d c => mask d 0 c) birth φ ε hφ D hD hε (fun d c i hi => hbirth d 0 c i hi) hpath hcol hroot
  have hg : g = stageRepresentative μ (cutSet cell avg s.val (N-s.val) c)
      (rowSet cell avg s.val (N-s.val) c) (fun r => mask r.val.1.val 0 r.val.2)
      (privateColumn φ ε) (fun p => meas _ _) hφ z := by
    dsimp [g,rootPiece]; rw [if_pos hroot]
  have hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*avg s.val c := by rw [hg]; exact hh.2.2.1
  have hfirst (r : Row) : let F := (localColumns μ
      {x | cell (rdepth r).val x = cell (rdepth r).val (point r)} (meas _ _)
      (fun l => mask (rdepth r).val l (cell (rdepth r).val (point r))) (privateColumn φ ε) hφ);
      localProduct F g (k+1) = localProduct F z (k+1) := by
    dsimp only
    apply first_layer_product μ _ g z
    let rr : RowIndex cell avg s.val (N-s.val) c :=
      ⟨(⟨(rdepth r).val, by have hs := s.isLt; have hr := (rdepth r).isLt; omega⟩,
        cell (rdepth r).val (point r)), ⟨point r,(howner r).1,rfl,(howner r).2⟩⟩
    rw [hg]
    exact hh.2.2.2 rr
  refine (Finset.sum_congr rfl (fun r _ =>
    congrArg (fun w => ‖B r w‖^2) (hfirst r).symm)).le.trans ?_
  beta_reduce
  have ha : 0 ≤ avg s.val c := by
    change 0 ≤ stageMean μ leaf ancestor z s.val c
    rw [mean_eq μ leaf hm hpos ancestor z]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  by_cases hzero : avg s.val c = 0
  · have hz : g = 0 := zero_cap μ g (by simpa [hzero] using hcap)
    have hp (F : ℕ → Fin n → Lp (ColumnValue n) 2 μ) : ∀ j, localProduct F 0 j = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => simp [localProduct,ih]
    simp [hz, hp, hzero]
    have hdy := dyadicLength_nonneg T
    have hD0 : 0 ≤ D := by linarith
    positivity
  · have hpositive : 0 < avg s.val c := lt_of_le_of_ne ha (Ne.symm hzero)
    exact segment_rows μ K (meas _ _) cell meas mask φ ε hφ birth hb hbirth g k
      (stageTerminal cell avg s.val) D (avg s.val c) hD hpositive hε hcap (N+1) s.val T (by omega) hT
      rf hinherit (fun x hx d hd y hy => (rf s.val d hd y x hy).trans hx)
      (fun x _ d he => (cell_mass_pos μ leaf hpos ancestor d x).ne'
        ((congrArg ENNReal.toReal he).trans ENNReal.toReal_zero))
      (fun r => (rdepth r).val) point
      (fun r => ⟨by rw [← (howner r).2]; exact root_depth_le _ _,(rdepth r).isLt⟩)
      (fun r => (howner r).1) (fun r => retained_nonterminal cell avg s.val _ (point r) rf (howner r).2)
      B hB hlocal hpath hcol hcut

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Global squared estimate on a balanced measured dyadic tree. Every
row is assigned by the last-root rule. The numerical half-contraction condition is still explicit. -/
theorem measured_compression {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (ColumnValue n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (k T : ℕ) (hT : 0 < T)
    (hcut : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (restrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (privateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(dyadicLength T)^(2*(k+1))*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  classical
  let cell := fun d x => ancestor d (leaf x)
  let avg := stageMean μ leaf ancestor z
  let I := Fin (N+1) × C
  let dep := fun r : Row => rootDepth (fun d => avg d (cell d (point r))) (rdepth r).val
  let owner : Row → I := fun r => (⟨dep r, lt_of_le_of_lt (root_depth_le _ _) (rdepth r).isLt⟩,
    cell (dep r) (point r))
  let selected := fun i : I => ∃ x, cell i.1.val x = i.2 ∧ sizeStop (fun d => avg d (cell d x)) i.1.val
  let rep := fun i : I => ‖rootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ i.1 i.2‖^2
  let mass := fun i : I => if selected i then (avg i.1.val i.2)^2*(μ {x | cell i.1.val x = i.2}).toReal else 0
  let cost := fun r : Row => ‖B r (localProduct (localColumns μ
      {x | cell (rdepth r).val x = cell (rdepth r).val (point r)}
      (cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (cell (rdepth r).val (point r)))
      (privateColumn φ ε) hφ) z (k+1))‖^2
  let rows := fun i : I => ∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r
  have hsel (r : Row) : selected (owner r) := by
    refine ⟨point r,rfl,?_⟩
    apply (stop_iff_root _ _).mpr
    exact root_idempotent _ _
  have hdy := dyadicLength_nonneg T
  have hrep : (∑ i : I, rep i) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
    simpa only [Fintype.sum_prod_type,rep,I] using root_energy μ N leaf hm hpos ancestor href z hhalf
      (fun d c => mask d 0 c) birth φ ε hφ D hD hε (fun d c i hi => hbirth d 0 c i hi) hpath hcol
  have hmass : (∑ i : I, mass i) ≤ (16/3)*‖z‖^2 := by
    simpa only [Fintype.sum_prod_type,mass,selected,avg,cell,I] using
      selected_average_budget μ N leaf hm ancestor href z
  have hrows (i : I) : rows i ≤ 4*(dyadicLength T)^(2*(k+1))*rep i+4*(D⁻¹)^20*D^3*mass i := by
    by_cases hs : selected i
    · let S := {r : Row // owner r = i}
      have ho (r : S) : cell i.1.val (point r.val) = i.2 ∧ dep r.val = i.1.val := by
        have h1 := congrArg (fun p : I => p.1.val) r.property
        have h2 := congrArg Prod.snd r.property
        change dep r.val = i.1.val at h1
        change cell (dep r.val) (point r.val) = i.2 at h2
        exact ⟨by rw [← h1]; exact h2,h1⟩
      have hh := selected_segment_rows μ N leaf hm hpos ancestor href z hhalf mask birth hb φ ε hφ
        D hD hε hbirth hinherit hpath hcol i.1 i.2 k T hT hcut
        (fun r : S => rdepth r.val) (fun r : S => point r.val) hs ho
        (fun r : S => B r.val) (fun w => subfamily_bessel (fun r w => B r w) hB (fun r => owner r = i) w)
        (fun r w => hlocal r.val w)
      change (∑ r : S, cost r.val) ≤ _ at hh
      have he : (∑ r : S, cost r.val) = rows i := by
        exact (Finset.sum_subtype (Finset.univ.filter (fun r => owner r = i)) (by simp) cost).symm
      rw [he] at hh
      simpa only [rep,mass,if_pos hs] using hh
    · have he : Finset.univ.filter (fun r : Row => owner r = i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        have hh := hsel r
        rw [(Finset.mem_filter.mp hr).2] at hh
        exact hs hh
      dsimp [rows]; rw [he,Finset.sum_empty]
      dsimp [mass]; rw [if_neg hs]
      dsimp [rep]; positivity
  have h := global_square_bound rows rep mass D ((dyadicLength T)^(2*(k+1))) ‖z‖ hD
    (by positivity) hrep hmass hrows
  change (∑ r, cost r) ≤ _
  rw [← sum_by_owner owner cost]
  exact h

/-- A dyadic cutoff has an explicit logarithmic envelope. This avoids
assuming L_T itself when an exponent bound is known. -/
theorem power_two_envelope (p : ℕ) : dyadicLength (2^p) ≤ (p:ℝ)+2 := by
  have h : 2^p+1 ≤ (2:ℕ)^(p+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^p := by positivity
    omega
  have hh := clog_minimal (2^p) (p+1) h
  unfold dyadicLength
  have hr : (Nat.clog 2 (2^p+1) : ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hh
  linarith

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- A concrete dyadic restart horizon, enlarged at most logarithmically
in the exponent relative to the paper's choice. The binary envelope
and the half-contraction condition are derived from D and m alone. -/
theorem exists_cutoff (D : ℝ) (m : ℕ) (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ T : ℕ, 0 < T ∧
      (m:ℝ)^2*(dyadicLength T)^(2*(m-1))*(4*D^5)^2/
        ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2 ∧
      dyadicLength T ≤ 128*((m:ℝ)+1)^2*
        (Real.log (2*D*((m:ℝ)+1))/Real.log 2+1)+2 := by
  let b : ℝ := 2*D*((m:ℝ)+1)
  let e := restartExponent m
  let q := Nat.ceil (Real.log b/Real.log 2)
  let p := e*q
  let T : ℕ := 2^p
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : 8 ≤ b := by dsimp [b]; nlinarith
  have hb0 : 0 < b := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log b/Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) h2.le
  have hqlo : Real.log b/Real.log 2 ≤ (q:ℝ) := Nat.le_ceil _
  have hqhi : (q:ℝ) ≤ Real.log b/Real.log 2+1 := by
    have h : (q:ℝ) < Real.log b/Real.log 2+1 := by
      dsimp [q]
      exact Nat.ceil_lt_add_one hlog
    exact h.le
  have h2lower : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at hh
    linarith
  have hlog8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have hlogb : Real.log b ≤ 3*Real.log 2+b/8-1 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < b/8 by positivity)
    rw [Real.log_div hb0.ne' (by norm_num : (8:ℝ) ≠ 0),hlog8] at hh
    linarith
  have hqsmall : (q:ℝ) ≤ b/2 := by
    have hh : Real.log b/Real.log 2 ≤ b/2-1 := by
      apply (div_le_iff₀ h2).2
      have hx := mul_nonneg (show 0 ≤ b/2-4 by linarith) (show 0 ≤ Real.log 2-1/2 by linarith)
      nlinarith [hlogb]
    linarith
  have hbpow : b ≤ (2:ℝ)^q := by
    apply (Real.log_le_log_iff hb0 (by positivity : 0 < (2:ℝ)^q)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp hqlo
  have hcut : b^e ≤ (T:ℝ) := by
    calc
      _ ≤ ((2:ℝ)^q)^e := pow_le_pow_left₀ hb0.le hbpow e
      _ = (T:ℝ) := by
        rw [← pow_mul]
        change (2:ℝ)^(q*e) = ((2^(e*q) : ℕ) : ℝ)
        rw [Nat.mul_comm q e, Nat.cast_pow, Nat.cast_ofNat]
  have he : (e:ℝ) = 128*((m:ℝ)+1)^2 := by simp [e,restartExponent]
  have hmB : (m:ℝ)+1 ≤ b/4 := by dsimp [b]; nlinarith
  have heB : (e:ℝ) ≤ 8*b^2 := by
    rw [he]
    have hh := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)+1 by positivity) hmB 2
    nlinarith
  have hpB : (p:ℝ)+2 ≤ b^4 := by
    have hh : (p:ℝ) ≤ 4*b^3 := by
      change ((e*q:ℕ):ℝ) ≤ _
      rw [Nat.cast_mul]
      calc
        _ ≤ (8*b^2)*(b/2) := mul_le_mul heB hqsmall (by positivity) (by positivity)
        _ = _ := by ring
    have hcube : (512:ℝ) ≤ b^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 3
      norm_num at h; exact h
    have hh' := mul_nonneg (show 0 ≤ b-8 by linarith) (pow_nonneg hb0.le 3)
    nlinarith
  have hL := power_two_envelope p
  have hL1 : 1 ≤ dyadicLength T := by
    unfold dyadicLength
    have h : (0:ℝ) ≤ Nat.clog 2 (T+1) := by positivity
    linarith
  have hTp : 0 < T := by dsimp [T]; positivity
  have hhalf := restart_factor_half D (dyadicLength T) m T hD hm hTp hL1
    (hL.trans hpB) hcut
  refine ⟨T,hTp,hhalf.le,?_⟩
  calc
    _ ≤ (p:ℝ)+2 := hL
    _ ≤ _ := by
      change ((e*q:ℕ):ℝ)+2 ≤ _
      rw [Nat.cast_mul,he]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hqhi (by positivity)) _

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Measured-tree compression, with no independent cutoff hypothesis. The displayed explicit square constant
retains logarithmic dependence. -/
theorem measured_log_compression {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (ColumnValue n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (k : ℕ)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (restrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (privateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(128*((k:ℝ)+2)^2*(Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2)^(2*(k+1))*
        (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  obtain ⟨T,hT,hcut,hL⟩ := exists_cutoff D (k+1) hD (by omega)
  have hcut' : ((k+1:ℕ):ℝ)^2*(dyadicLength T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2 := by simpa using hcut
  have hL' : dyadicLength T ≤ 128*((k:ℝ)+2)^2*
      (Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2 := by
    push_cast at hL
    rw [show (k:ℝ)+1+1 = (k:ℝ)+2 by ring] at hL
    exact hL
  have hh := measured_compression μ N leaf hm hpos ancestor href z hhalf mask birth hb φ ε hφ
    D hD hε hbirth hinherit hpath hcol k T hT hcut' rdepth point B hB hlocal
  have hp := pow_le_pow_left₀ (show 0 ≤ dyadicLength T by unfold dyadicLength; positivity) hL' (2*(k+1))
  have hrep : 0 ≤ 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) := by
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hrep) _

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem real_log_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (wordAncestor d (realLeaf l w (N+1) x)) ⊆
      mask e j (wordAncestor e (realLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (k : ℕ) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g) :
    (∑ r, ‖B r (localProduct (localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (privateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(128*((k:ℝ)+2)^2*(Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2)^(2*(k+1))*
        (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  classical
  let J := Set.Ico l (l+w)
  let birth' : Fin n → Set ℝ := fun i => birth i ∪ Jᶜ
  have hJ : ∀ᵐ x ∂μ, x ∈ J := by rw [hμ]; exact ae_restrict_mem measurableSet_Ico
  have hb' (i : Fin n) : MeasurableSet (birth' i) := (hb i).union measurableSet_Ico.compl
  have hbsub (d j : ℕ) (c : Fin (N+1) → Bool) (i : Fin n) (hi : i ∈ mask d j c) :
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ⊆ birth' i := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Or.inl (hbirth d j c i hi ⟨hx,hj⟩)
    · exact Or.inr hj
  have hpath' : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth' i)).card : ℝ) ≤ D := by
    filter_upwards [hJ,hpath] with x hx hp
    have he : (Finset.univ.filter (fun i => x ∈ birth' i)) = (Finset.univ.filter (fun i => x ∈ birth i)) := by
      ext i; simp [birth',hx]
    rw [he]; exact hp
  have hcol' (i : Fin n) : ∀ᵐ x ∂μ, x ∈ birth' i → ‖privateColumn φ ε i x‖ ≤ D := by
    filter_upwards [hJ,hcol i] with x hx hc hi
    exact hc (by simpa [birth',hx] using hi)
  exact measured_log_compression μ N (realLeaf l w (N+1))
    (real_leaf_measurable l w hw (N+1))
    (fun q => by rw [hμ]; exact real_leaf_mass l w hw (N+1) q)
    wordAncestor word_refines z
    (fun d hd x => by rw [hμ]; exact real_half_mass l w hw N d hd x)
    mask birth' hb' φ ε hφ D hD hε hbsub hinherit (by convert hpath') hcol' k rdepth point B hB hlocal

/-- Empty products require no stopping argument. -/
theorem stage_empty_product {Ω H I Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (μ : Measure Ω) (F : Row → ℕ → I → Lp H 2 μ) (z : Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ → Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2) :
    (∑ r, ‖B r (localProduct (F r) z 0)‖^2) ≤ ‖z‖^2 := by
  simpa only [localProduct] using hB z

end TrilinearHilbert

/-!
Ordered complement expansion and Bochner averaging. The
projection-only theorem supplies the bounds for all reindexed pure words. The dependence on the product length
is kept explicit.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section OrderedWords
variable {X Row : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Fintype Row] {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]

/-- Outermost layer first; the tail is applied first. -/
noncomputable def pureWord (P : ℕ → X →L[ℂ] X) (z : X) : List ℕ → X
  | [] => z
  | i :: w => P i (pureWord P z w)

noncomputable def mixedWord (P : ℕ → X →L[ℂ] X) (z : X) : List (ℕ × Bool) → X
  | [] => z
  | (i,c) :: w =>
      if c then mixedWord P z w - P i (mixedWord P z w)
      else P i (mixedWord P z w)

/-- A row-square triangle estimate with no dimension factor. -/
theorem row_sub (a b : (r : Row) → Y r) :
    (∑ r, ‖a r-b r‖^2) ≤ 2*(∑ r, ‖a r‖^2)+2*(∑ r, ‖b r‖^2) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- Expand the right-hand sums pointwise.
  apply Finset.sum_le_sum
  intro r _
  have h := pow_le_pow_left₀ (norm_nonneg (a r-b r)) (norm_sub_le (a r) (b r)) 2
  exact h.trans (by nlinarith [sq_nonneg (‖a r‖-‖b r‖)])

/-- Expand complements without commuting the projections. The premise
bounds all pure words of length at most the original length with the
same row operators. The inductive step composes the *outer* row with
one projection, retaining the original order of the remaining word. -/
theorem mixed_of_pure (P : Row → ℕ → X →L[ℂ] X) (z : X)
    (B : (r : Row) → X →L[ℂ] Y r) (w : List (ℕ × Bool)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u : List ℕ, u.length ≤ w.length →
      (∑ r, ‖B r (pureWord (P r) z u)‖^2) ≤ K) :
    (∑ r, ‖B r (mixedWord (P r) z w)‖^2) ≤ 4^w.length*K := by
  classical
  induction w generalizing B with
  | nil => simpa [pureWord,mixedWord] using h [] (by simp)
  | cons a w ih =>
    rcases a with ⟨i,c⟩
    let B' : (r : Row) → X →L[ℂ] Y r := fun r => (B r).comp (P r i)
    have h₀ : ∀ u : List ℕ, u.length ≤ w.length →
        (∑ r, ‖B r (pureWord (P r) z u)‖^2) ≤ K :=
      fun u hu => h u (by simp; omega)
    have h₁ : ∀ u : List ℕ, u.length ≤ w.length →
        (∑ r, ‖B' r (pureWord (P r) z u)‖^2) ≤ K := by
      intro u hu
      simpa [B',pureWord,ContinuousLinearMap.comp_apply] using h (i::u) (by simp; omega)
    have e₀ := ih B h₀
    have e₁ := ih B' h₁
    have hp : 0 ≤ (4:ℝ)^w.length*K := by positivity
    cases c with
    | false =>
      simp only [mixedWord, Bool.false_eq_true,if_false,List.length_cons,pow_succ]
      change (∑ r, ‖B' r (mixedWord (P r) z w)‖^2) ≤ _
      exact e₁.trans (by nlinarith)
    | true =>
      simp only [mixedWord,if_true,List.length_cons,pow_succ,map_sub]
      have ht := row_sub
        (fun r => B r (mixedWord (P r) z w))
        (fun r => B' r (mixedWord (P r) z w))
      apply ht.trans
      nlinarith
end OrderedWords

/-- Enumerate the word from its innermost layer, to match LocalProduct. -/
def wordIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i::w, k => if k = w.length then i else wordIndex w k

section LocalBridge
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I]

theorem prefix_congr {μ : Measure Ω} (F G : ℕ → I → Lp H 2 μ)
    (z : Lp H 2 μ) (m : ℕ) (h : ∀ k < m, F k = G k) :
    localProduct F z m = localProduct G z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [localProduct]
    rw [h m (by omega),ih (fun k hk => h k (by omega))]

theorem pure_local {μ : Measure Ω} (F : ℕ → I → Lp H 2 μ)
    (z : Lp H 2 μ) (w : List ℕ) :
    pureWord (fun j => columnProjection (F j)) z w =
      localProduct (fun k => F (wordIndex w k)) z w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hindex : wordIndex (i::w) w.length = i := by simp [wordIndex]
    have ht : localProduct (fun k => F (wordIndex w k)) z w.length =
        localProduct (fun k => F (wordIndex (i::w) k)) z w.length := by
      apply prefix_congr
      intro k hk
      simp [wordIndex,ne_of_lt hk]
    simp only [pureWord,List.length_cons,localProduct]
    rw [hindex,ih,ht]

end LocalBridge

noncomputable def stageSquare (D : ℝ) (m : ℕ) : ℝ :=
  4*(128*((m:ℝ)+1)^2*(Real.log (2*D*((m:ℝ)+1))/Real.log 2+1)+2)^(2*m)*
    (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17

/-- Uniform upper envelope over shorter subwords; no monotonicity of the
explicit cutoff formula needs to be assumed. -/
noncomputable def uniformSquare (D : ℝ) (m : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range m, stageSquare D (k+1)

theorem square_nonneg (D : ℝ) (hD : 2 ≤ D) (m : ℕ) : 0 ≤ stageSquare D m := by
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD0 : 0 < D := by linarith
  have hl : 0 ≤ Real.log (2*D*((m:ℝ)+1)) := Real.log_nonneg (by
    nlinarith [mul_nonneg hD0.le (Nat.cast_nonneg (α := ℝ) m)])
  unfold stageSquare
  positivity

theorem uniform_one (D : ℝ) (hD : 2 ≤ D) (m : ℕ) : 1 ≤ uniformSquare D m := by
  unfold uniformSquare
  have h : 0 ≤ ∑ k ∈ Finset.range m, stageSquare D (k+1) :=
    Finset.sum_nonneg (fun k _ => square_nonneg D hD (k+1))
  linarith

theorem square_le_uniform (D : ℝ) (hD : 2 ≤ D) (m k : ℕ) (hk : k < m) :
    stageSquare D (k+1) ≤ uniformSquare D m := by
  have h := Finset.single_le_sum (f := fun j => stageSquare D (j+1))
    (fun j _ => square_nonneg D hD (j+1)) (Finset.mem_range.mpr hk)
  unfold uniformSquare
  linarith

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Reindex each pure subword into the real dyadic compression
theorem. Inheritance and birth containment are preserved for every chosen
layer; no global label-count or extra Bessel premise is imposed. -/
theorem real_mixed_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (wordAncestor d (realLeaf l w (N+1) x)) ⊆
      mask e j (wordAncestor e (realLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g) :
    (∑ r, ‖B r (mixedWord (fun j => columnProjection ((localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (privateColumn φ ε) hφ) j)) z word)‖^2) ≤
      4^word.length*uniformSquare D word.length*‖z‖^2 := by
  classical
  let F := fun r => localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (privateColumn φ ε) hφ
  let P := fun r j => columnProjection (F r j)
  let K := uniformSquare D word.length*‖z‖^2
  have hU := uniform_one D hD word.length
  have hK : 0 ≤ K := mul_nonneg (by linarith) (sq_nonneg _)
  have hpure (u : List ℕ) (hu : u.length ≤ word.length) :
      (∑ r, ‖B r (pureWord (P r) z u)‖^2) ≤ K := by
    cases u with
    | nil =>
      simp only [pureWord]
      exact (hB z).trans (by dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ uniformSquare D word.length-1 by linarith) (sq_nonneg ‖z‖)])
    | cons j us =>
      let idx := wordIndex (j::us)
      let mask' := fun d k c => mask d (idx k) c
      have h := real_log_compression l w hw N μ hμ z mask' birth hb φ ε hφ
        D hD hε (fun d k c i hi => hbirth d (idx k) c i hi)
        (fun d e hde k x => hinherit d e hde (idx k) x) hpath hcol
        us.length rdepth point B hB hlocal
      have h' : (∑ r, ‖B r (pureWord (P r) z (j::us))‖^2) ≤
          stageSquare D (us.length+1)*‖z‖^2 := by
        have h2 : (∑ r, ‖B r (localProduct (fun k => F r (idx k)) z (us.length+1))‖^2) ≤ _ := h
        simpa only [P,pure_local,List.length_cons,idx,stageSquare,Nat.cast_add,Nat.cast_one,
          show (us.length:ℝ)+1+1 = (us.length:ℝ)+2 by ring] using h2
      exact h'.trans (mul_le_mul_of_nonneg_right
        (square_le_uniform D hD word.length us.length (by simp at hu; omega)) (sq_nonneg _))
  have h := mixed_of_pure P z B word K hK hpure
  simpa only [P,F,K,mul_assoc] using h

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Real finite Cauchy--Schwarz with no assumption about the row dimension. -/
theorem dot_square {R : Type*} [Fintype R] (a b : R → ℝ) :
    (∑ r, a r*b r)^2 ≤ (∑ r, (a r)^2)*(∑ r, (b r)^2) := by
  classical
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- Bochner averaging in the heterogeneous row space. Instead of
using a coordinatewise bound (which would cost the number of rows), pair
the row integrals with their vector of norms and use Cauchy--Schwarz. The weight can be the modulus of a
complex density relative to a positive
control measure. Integrability of the vector components is explicit. -/
theorem integrated_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℝ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S)
    (F : (r : R) → S → Y r) (hF : ∀ r, Integrable (F r) ν)
    (weight : S → ℝ) (hw : Integrable weight ν) (hw0 : ∀ᵐ t ∂ν, 0 ≤ weight t)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂ν, (∑ r, ‖F r t‖^2) ≤ (K*weight t)^2) :
    (∑ r, ‖∫ t, F r t ∂ν‖^2) ≤ (K*(∫ t, weight t ∂ν))^2 := by
  classical
  let a : R → ℝ := fun r => ‖∫ t, F r t ∂ν‖
  let A := Real.sqrt (∑ r, (a r)^2)
  have ha0 (r : R) : 0 ≤ a r := norm_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA : A^2 = ∑ r, (a r)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hi : Integrable (fun t => ∑ r, a r*‖F r t‖) ν :=
    integrable_finsetSum _ (fun r _ => (hF r).norm.const_mul (a r))
  have hp : ∀ᵐ t ∂ν, (∑ r, a r*‖F r t‖) ≤ A*K*weight t := by
    filter_upwards [hw0,hbound] with t ht hb
    have hs := dot_square a (fun r => ‖F r t‖)
    rw [← hA] at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg A))
    have hr : 0 ≤ A*K*weight t := by positivity
    by_contra! hbad
    have hh := mul_pos (sub_pos.mpr hbad) (show 0 < (∑ r, a r*‖F r t‖)+A*K*weight t by linarith)
    nlinarith [hs']
  have hint := integral_mono_ae hi (hw.const_mul (A*K)) hp
  have hint' : (∑ r, ∫ t, a r*‖F r t‖ ∂ν) ≤ (A*K)*(∫ t, weight t ∂ν) := by
    simpa only [integral_finsetSum _ (fun r _ => (hF r).norm.const_mul (a r)), integral_const_mul] using hint
  have hleft : (∑ r, (a r)^2) ≤ ∑ r, ∫ t, a r*‖F r t‖ ∂ν := by
    apply Finset.sum_le_sum
    intro r _
    rw [integral_const_mul,pow_two]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (F r)) (ha0 r)
  have hh := hleft.trans hint'
  rw [← hA] at hh
  have hwint : 0 ≤ ∫ t, weight t ∂ν := integral_nonneg_of_ae hw0
  have hKA : A ≤ K*(∫ t, weight t ∂ν) := by
    by_contra! hbad
    have ha : 0 < A := lt_of_le_of_lt (mul_nonneg hK hwint) hbad
    nlinarith [mul_pos ha (sub_pos.mpr hbad)]
  change (∑ r, (a r)^2) ≤ _
  rw [← hA]
  exact pow_le_pow_left₀ hA0 hKA 2

/-- Complex scalar weights: the integral of the modulus is the variation
cost for the density representation. The pointwise compression estimate
is applied before integration. -/
theorem weighted_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) (G : (r : R) → S → Y r)
    (a : S → ℂ) (ha : Integrable a ν)
    (hG : ∀ r, Integrable (fun t => a t • G r t) ν)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂ν, (∑ r, ‖G r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, a t • G r t ∂ν‖^2) ≤ (K*(∫ t, ‖a t‖ ∂ν))^2 := by
  apply integrated_rows ν (fun r t => a t • G r t) hG
    (fun t => ‖a t‖) ha.norm (Filter.Eventually.of_forall (fun t => norm_nonneg _)) K hK
  filter_upwards [hbound] with t ht
  simp only [norm_smul,mul_pow,← Finset.mul_sum]
  calc
    _ ≤ ‖a t‖^2*K^2 := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- A convenient explicit base for the parenthesized constant on p.10
of the paper. The exponent on the *whole* base is O(m+1). -/
noncomputable def stageBase (D : ℝ) (m : ℕ) : ℝ :=
  2048*((m:ℝ)+1)^3*Real.log (2*D)

/-- The logarithmic envelope, including all shorter words, is bounded by
an absolute base of the precise form required by Lemma 3.4. -/
theorem base_bounds (D : ℝ) (hD : 2 ≤ D) (m k : ℕ) (hk : k ≤ m) :
    4 ≤ stageBase D m ∧ (m:ℝ)+1 ≤ stageBase D m ∧
    128*((k:ℝ)+1)^2*(Real.log (2*D*((k:ℝ)+1))/Real.log 2+1)+2 ≤ stageBase D m ∧
    8*D⁻¹^2+(3+7*Real.log D/Real.log 2) ≤ stageBase D m ∧
    (64/3:ℝ)*(D⁻¹)^17 ≤ 1 := by
  let x : ℝ := (k:ℝ)+1
  let y : ℝ := (m:ℝ)+1
  let L := Real.log (2*D)
  have hD0 : 0 < D := by linarith
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy : 1 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hxy : x ≤ y := by dsimp [x,y]; exact add_le_add_left (by exact_mod_cast hk) 1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at hh
    linarith
  have hLD : Real.log D ≤ L := by
    dsimp [L]
    exact Real.log_le_log hD0 (by linarith)
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : 0 < (4:ℝ)) (show 4 ≤ 2*D by linarith)
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    dsimp [L]
    linarith
  have hlogx : Real.log x ≤ x-1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog : Real.log (2*D*x) = L+Real.log x := by
    rw [Real.log_mul (by positivity : (2*D:ℝ) ≠ 0) (by linarith : x ≠ 0)]
  have hratio : Real.log (2*D*x)/Real.log 2 + 1 ≤ 4*x*L := by
    have hs : L+Real.log x ≤ 2*x*L-1 := by
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ L-1 by linarith)]
    have hq : Real.log (2*D*x)/Real.log 2 ≤ 4*x*L-1 := by
      apply (div_le_iff₀ h2).2
      rw [hlog]
      have hm := mul_nonneg (show 0 ≤ 4*x*L-1 by nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ L-1 by linarith)]) (show 0 ≤ Real.log 2-1/2 by linarith)
      nlinarith
    linarith
  have hx3 : x^3 ≤ y^3 := pow_le_pow_left₀ (by linarith) hxy 3
  have hy3 : y ≤ y^3 := by
    have h := mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y*(y+1) by positivity)
    nlinarith
  have hbase : stageBase D m = 2048*y^3*L := rfl
  have hyL : y^3 ≤ y^3*L := by nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ y by linarith) 3) (show 0 ≤ L-1 by linarith)]
  have hsmall : 1 ≤ y^3*L := by linarith
  have hLbase : L ≤ y^3*L := by nlinarith [mul_nonneg (show 0 ≤ y^3-1 by linarith) (show 0 ≤ L by linarith)]
  have hinv : D⁻¹ ≤ (1/2:ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hD0).2 (by linarith)
  have hinv0 : 0 ≤ D⁻¹ := by positivity
  have hrep : 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) ≤ 19*L := by
    have hsq := pow_le_pow_left₀ hinv0 hinv 2
    have hr : Real.log D/Real.log 2 ≤ 2*L := by
      apply (div_le_iff₀ h2).2
      nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ Real.log 2-1/2 by linarith)]
    rw [show (1/2:ℝ)^2 = 1/4 by norm_num] at hsq
    rw [mul_div_assoc]
    linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hbase]; linarith
  · change y ≤ _; rw [hbase]; linarith
  · change 128*x^2*(Real.log (2*D*x)/Real.log 2+1)+2 ≤ _
    rw [hbase]
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 128*x^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right hx3 (show 0 ≤ L by linarith)
    nlinarith
  · rw [hbase]; linarith
  · have h := pow_le_pow_left₀ hinv0 hinv 17
    rw [show (1/2:ℝ)^17 = 1/131072 by norm_num] at h
    linarith

/-- Explicit scalar envelope for the squared mixed-word estimate. The
empty word and sum over shorter lengths are included. -/
theorem square_envelope (D : ℝ) (hD : 2 ≤ D) (m : ℕ) :
    4^m*uniformSquare D m ≤ (stageBase D m)^(4*(m+1)) := by
  classical
  let A := stageBase D m
  obtain ⟨hA4,hAm,_,_,_⟩ := base_bounds D hD m m le_rfl
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hA5 : 5 ≤ A := by
    have hL : 1 ≤ Real.log (2*D) := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at h2
      have hh := Real.log_le_log (by norm_num : 0 < (4:ℝ)) (show 4 ≤ 2*D by linarith)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hh
      norm_num at hh; linarith
    have hm : 1 ≤ ((m:ℝ)+1)^3 := by
      have h : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact one_le_pow₀ h
    have h := mul_le_mul hm hL (by norm_num) (by positivity : 0 ≤ ((m:ℝ)+1)^3)
    dsimp [A,stageBase]
    nlinarith
  have hsingle (k : ℕ) (hk : k < m) : stageSquare D (k+1) ≤ A^(2*m+2) := by
    obtain ⟨_,_,hL,hR,herr⟩ := base_bounds D hD m (k+1) (by omega)
    let E := 128*(((k+1:ℕ):ℝ)+1)^2*(Real.log (2*D*(((k+1:ℕ):ℝ)+1))/Real.log 2+1)+2
    have hE : 0 ≤ E := by
      have hD0 : 0 < D := by linarith
      have hlog : 0 ≤ Real.log (2*D*(((k+1:ℕ):ℝ)+1)) := Real.log_nonneg (by push_cast; nlinarith)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp [E]; positivity
    have hp : E^(2*(k+1)) ≤ A^(2*m) := by
      apply (pow_le_pow_left₀ hE hL _).trans
      exact pow_le_pow_right₀ hA1 (by omega)
    have hr0 : 0 ≤ 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) := by
      have hd : 0 < D := by linarith
      have hh := Real.log_nonneg (show 1 ≤ D by linarith)
      have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
      positivity
    have hprod := mul_le_mul hp hR hr0 (pow_nonneg hA0 _)
    have hpow : 1 ≤ A^(2*m+1) := by first | exact one_le_pow₀ hA1 | exact one_le_pow₀ hA1 _
    have hbig := mul_le_mul_of_nonneg_right hA5 (pow_nonneg hA0 (2*m+1))
    change 4*E^(2*(k+1))*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17 ≤ _
    calc
      _ ≤ 4*(A^(2*m)*A)+1 := by linarith [hprod,herr]
      _ = 4*A^(2*m+1)+1 := by rw [pow_succ A (2*m)]
      _ ≤ 5*A^(2*m+1) := by linarith
      _ ≤ A*A^(2*m+1) := hbig
      _ = A^(2*m+2) := by rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ]; ring
  have hsum : (∑ k ∈ Finset.range m, stageSquare D (k+1)) ≤ (m:ℝ)*A^(2*m+2) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range m, A^(2*m+2) := Finset.sum_le_sum (fun k hk => hsingle k (Finset.mem_range.mp hk))
      _ = _ := by simp
  have hP : 1 ≤ A^(2*m+2) := by first | exact one_le_pow₀ hA1 | exact one_le_pow₀ hA1 _
  have hU : uniformSquare D m ≤ A^(2*m+3) := by
    unfold uniformSquare
    have hh := mul_le_mul_of_nonneg_right hAm (pow_nonneg hA0 (2*m+2))
    rw [show 2*m+3 = (2*m+2)+1 by omega, pow_succ]
    nlinarith
  calc
    _ ≤ A^m*A^(2*m+3) := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hA4 m) hU
      (by have := uniform_one D hD m; linarith) (pow_nonneg hA0 _)
    _ = A^(m+(2*m+3)) := (pow_add _ _ _).symm
    _ ≤ A^(4*(m+1)) := pow_le_pow_right₀ hA1 (by omega)

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Convert the explicit squared estimate into a norm estimate with the
paper's parenthesized logarithmic base. -/
theorem norm_bound (D : ℝ) (hD : 2 ≤ D) (m : ℕ) (S Z : ℝ)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z)
    (h : S ≤ 4^m*uniformSquare D m*Z^2) :
    Real.sqrt S ≤ (stageBase D m)^(2*(m+1))*Z := by
  have hb := (base_bounds D hD m m le_rfl).1
  have hsq := h.trans (mul_le_mul_of_nonneg_right (square_envelope D hD m) (sq_nonneg Z))
  let C := (stageBase D m)^(2*(m+1))
  have hC : 0 ≤ C := pow_nonneg (by linarith) _
  have he : C^2 = (stageBase D m)^(4*(m+1)) := by
    dsimp [C]
    rw [← pow_mul]
    congr 1
    omega
  have ht : S ≤ (C*Z)^2 := by rw [mul_pow,he]; exact hsq
  calc
    Real.sqrt S ≤ Real.sqrt ((C*Z)^2) := Real.sqrt_le_sqrt ht
    _ = C*Z := Real.sqrt_sq (mul_nonneg hC hZ)

/-- Positive finite measures as a special case of the weighted row integral
bound. The mass is exactly the total variation for a positive measure. -/
theorem finite_measure_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℝ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (F : (r : R) → S → Y r) (hF : ∀ r, Integrable (F r) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖F r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, F r t ∂ν‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := integrated_rows ν F hF (fun _ => (1:ℝ)) (integrable_const 1)
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) K hK (by simpa using hbound)
  simpa [integral_const, Measure.real, smul_eq_mul] using h
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Real dyadic compression with both pure and complementary factors,
with the paper-shaped constant (C(m+1)^C log(2D))^(C(m+1)). -/
theorem real_paper_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (wordAncestor d (realLeaf l w (N+1) x)) ⊆
      mask e j (wordAncestor e (realLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (mixedWord (fun j => columnProjection ((localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (privateColumn φ ε) hφ) j)) z word)‖^2) ≤ (stageBase D word.length)^(2*(word.length+1))*‖z‖ := by
  apply norm_bound D hD word.length _ ‖z‖ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (norm_nonneg _)
  exact real_mixed_compression l w hw N μ hμ z mask birth hb φ ε hφ D hD hε hbirth hinherit hpath hcol word rdepth point B hB hlocal

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Truncating a binary word twice is the same as the shorter truncation. -/
theorem ancestor_comp {L : ℕ} (p : Fin L → Bool) (a b : ℕ) (h : a ≤ b) :
    wordAncestor a (wordAncestor b p) = wordAncestor a p := by
  funext i
  by_cases hi : i.val < a
  · simp [wordAncestor, hi, lt_of_lt_of_le hi h]
  · simp [wordAncestor, hi]

/-- The union includes the cell itself if it was in the original subtree. -/
noncomputable def extendMask {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (d j : ℕ) (p : Fin L → Bool) : Finset I := by
  classical
  exact (Finset.range (d+1)).biUnion fun a =>
    if active a (wordAncestor a p) then M a j (wordAncestor a p) else ∅

theorem extend_mem {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I) (d j : ℕ) (p : Fin L → Bool) (i : I) :
    i ∈ extendMask active M d j p ↔
      ∃ a ≤ d, active a (wordAncestor a p) ∧ i ∈ M a j (wordAncestor a p) := by
  classical
  unfold extendMask
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a,ha,hi⟩
    have had : a ≤ d := by simpa using Finset.mem_range.mp ha
    by_cases h : active a (wordAncestor a p)
    · exact ⟨a,had,h,by simpa [h] using hi⟩
    · simp [h] at hi
  · rintro ⟨a,ha,hact,hi⟩
    exact ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le ha),by simpa [hact] using hi⟩

/-- Full-depth extension is inherited, even if the original family was
only defined on selected cells. -/
theorem extend_inherit {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I) (d e j : ℕ) (h : d ≤ e)
    (p : Fin L → Bool) :
    extendMask active M d j (wordAncestor d p) ⊆
      extendMask active M e j (wordAncestor e p) := by
  intro i hi
  obtain ⟨a,ha,hact,hm⟩ := (extend_mem active M d j _ i).mp hi
  rw [ancestor_comp p a d ha] at hact hm
  have hae := ha.trans h
  apply (extend_mem active M e j _ i).mpr
  exact ⟨a,hae,by rw [ancestor_comp p a e hae]; exact hact,
    by rw [ancestor_comp p a e hae]; exact hm⟩

/-- On each retained cell the extension is exactly the original mask. -/
theorem stage_extend_agrees {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (hM : ∀ a d, a ≤ d → ∀ j p, active a (wordAncestor a p) →
      active d (wordAncestor d p) →
      M a j (wordAncestor a p) ⊆ M d j (wordAncestor d p))
    (d j : ℕ) (p : Fin L → Bool) (hd : active d (wordAncestor d p)) :
    extendMask active M d j (wordAncestor d p) = M d j (wordAncestor d p) := by
  ext i
  rw [extend_mem]
  constructor
  · rintro ⟨a,ha,hact,hm⟩
    rw [ancestor_comp p a d ha] at hact hm
    exact hM a d ha j p hact hd hm
  · intro hi
    exact ⟨d,le_rfl,by rw [ancestor_comp p d d le_rfl]; exact hd,
      by rw [ancestor_comp p d d le_rfl]; exact hi⟩

/-- Birth containment passes to the extended mask because ancestor
fibres contain their descendant fibres. -/
theorem extend_birth {L : ℕ} {I : Type*} [DecidableEq I] {X : Type*}
    (leaf : X → Fin L → Bool) (root : Set X) (birth : I → Set X)
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (hM : ∀ a j c i, active a c → i ∈ M a j c →
      {x | wordAncestor a (leaf x) = c} ∩ root ⊆ birth i)
    (d j : ℕ) (c : Fin L → Bool) (i : I) (hi : i ∈ extendMask active M d j c) :
    {x | wordAncestor d (leaf x) = c} ∩ root ⊆ birth i := by
  obtain ⟨a,ha,hact,hm⟩ := (extend_mem active M d j c i).mp hi
  rintro x ⟨hx,hr⟩
  apply hM a j (wordAncestor a c) i hact hm
  refine ⟨?_,hr⟩
  change wordAncestor d (leaf x) = c at hx
  change wordAncestor a (leaf x) = wordAncestor a c
  rw [← hx, ancestor_comp (leaf x) a d ha]

/-- Birth-supported columns belong to ambient L² using only a bound
on their birth set. -/
theorem birth_memLp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (F : X → H) (D : ℝ) (hD : 0 ≤ D)
    (hm : AEStronglyMeasurable (A.indicator F) μ)
    (hb : ∀ᵐ x ∂μ, x ∈ A → ‖F x‖ ≤ D) : MemLp (A.indicator F) 2 μ := by
  apply MemLp.of_bound hm D
  filter_upwards [hb] with x hx
  by_cases h : x ∈ A
  · simpa [Set.indicator_of_mem h] using hx h
  · simpa [Set.indicator_of_notMem h] using hD

/-- Restricting to an available cell cannot distinguish a birth-supported
column from any extension of that column. -/
theorem birth_restrict {X H : Type*} [Zero H] (A J : Set X)
    (F G : X → H) (hA : A ⊆ J) (h : ∀ x ∈ J, F x = G x) :
    A.indicator F = A.indicator G := by
  funext x
  by_cases hx : x ∈ A
  · simp [Set.indicator_of_mem hx, h x (hA hx)]
  · simp [Set.indicator_of_notMem hx]

/-- A polar density of modulus one has exactly the mass of its positive
control measure as variation cost. -/
theorem polar_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (G : (r : R) → S → Y r) (a : S → ℂ) (ha : Integrable a ν)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1)
    (hG : ∀ r, Integrable (fun t => a t • G r t) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖G r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, a t • G r t ∂ν‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := weighted_rows ν G a ha hG K hK hbound
  have he : (∫ t, ‖a t‖ ∂ν) = (ν Set.univ).toReal := by
    calc
      _ = ∫ _t : S, (1:ℝ) ∂ν := integral_congr_ae hunit
      _ = _ := by simp [integral_const, Measure.real, smul_eq_mul]
  rwa [he] at h

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Compression on retained cells of a finite dyadic subtree via the inherited-mask completion. The ambient
private-column MemLp premise is unchanged. -/
theorem subtree_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (privateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, active d c → i ∈ mask d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active d (wordAncestor d p) → active e (wordAncestor e p) →
      mask d j (wordAncestor d p) ⊆ mask e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ r, active (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (mixedWord (fun j => columnProjection ((localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (privateColumn φ ε) hφ) j)) z word)‖^2) ≤ (stageBase D word.length)^(2*(word.length+1))*‖z‖ := by
  classical
  let extMask := extendMask active mask
  have heq (r : Row) :
      (fun j => extMask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r)))) =
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r)))) := by
    funext j
    exact stage_extend_agrees active mask hinherit _ _ _ (hactive r)
  have h := real_paper_compression l w hw N μ hμ z extMask birth hb φ ε hφ D hD hε
    (fun d j c i hi => extend_birth (realLeaf l w (N+1)) (Set.Ico l (l+w)) birth active mask hbirth d j c i hi)
    (fun d e hde j x => extend_inherit active mask d e j hde (realLeaf l w (N+1) x))
    hpath hcol word rdepth point B hB hlocal
  simpa only [heq] using h

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Extend only the physical coordinate by zero off its birth set;
private coordinates keep their global labels and constant amplitudes. -/
noncomputable def extendPhysical {X : Type*} {n : ℕ} (birth : Fin n → Set X)
    (φ : X → Fin n → ℂ) (x : X) (i : Fin n) : ℂ := by
  classical
  exact (birth i).indicator (fun y => φ y i) x

/-- The augmented zero-extension is square integrable on the ambient
finite root. Measurability of the extended column and the private
amplitude cap are explicit paper hypotheses. -/
theorem extended_private_memLp {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (birth : Fin n → Set X)
    (φ : X → Fin n → ℂ) (ε : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hε : ∀ i, |ε i| ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (privateColumn (extendPhysical birth φ) ε i) μ)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D) :
    ∀ i, MemLp (privateColumn (extendPhysical birth φ) ε i) 2 μ := by
  intro i
  apply MemLp.of_bound (hm i) D
  filter_upwards [hcap i] with x hx
  by_cases h : x ∈ birth i
  · have he : privateColumn (extendPhysical birth φ) ε i x = privateColumn φ ε i x := by
      simp [privateColumn,extendPhysical,Set.indicator_of_mem h]
    rw [he]
    exact hx h
  · apply (sq_le_sq₀ (norm_nonneg _) hD).mp
    rw [private_column_norm_sq]
    have hz : extendPhysical birth φ x i = 0 := by
      simp [extendPhysical,Set.indicator_of_notMem h]
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rw [← sq_abs (ε i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hε i) 2

/-- The row map can be moved through the Bochner integral of a
strongly integrable vector family. Weighted polar integrals are covered
by choosing F to include the scalar weight. -/
theorem integrated_row_maps {S R X : Type*} [MeasurableSpace S] [Fintype R]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (B : (r : R) → X →L[ℂ] Y r) (F : R → S → X)
    (hF : ∀ r, Integrable (F r) ν)
    (hBF : ∀ r, Integrable (fun t => B r (F r t)) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖B r (F r t)‖^2) ≤ K^2) :
    (∑ r, ‖B r (∫ t, F r t ∂ν)‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := finite_measure_rows ν (fun r t => B r (F r t)) hBF K hK hbound
  have he (r : R) : (∫ t, B r (F r t) ∂ν) = B r (∫ t, F r t ∂ν) := by
    first | exact (B r).integral_comp_comm (hF r) | exact ((B r).integral_comp_comm (hF r)).symm
  simpa only [he] using h

end TrilinearHilbert

end

end

end

end

end

end

/-!
# Birth supported columns

The birth extension on p.7 must set BOTH the physical and
private coordinate to zero off the birth cell. Construct the L² columns and apply that energy theorem.

## Main declarations

* Definitions: `birthColumn`.
* Results: `birth_column_on`, `birth_column_off`, `birth_column_memLp`, `birth_column_energy`.
-/

namespace TrilinearHilbert
open MeasureTheory
attribute [local instance] Classical.propDecidable

noncomputable def birthColumn {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) : Ω → ColumnValue n :=
  (birth i).indicator (privateColumn φ a i)

theorem birth_column_on {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) (hx : x ∈ birth i) :
    birthColumn birth φ a i x = privateColumn φ a i x := by
  simp [birthColumn,Set.indicator_of_mem hx]

theorem birth_column_off {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) (hx : x ∉ birth i) :
    birthColumn birth φ a i x = 0 := by
  simp [birthColumn,Set.indicator_of_notMem hx]

theorem birth_column_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ a i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ a i x‖ ≤ D) :
    ∀ i, MemLp (birthColumn birth φ a i) 2 μ := by
  intro i
  exact birth_memLp μ (birth i) (privateColumn φ a i) D hD (hm i) (hb i)

theorem birth_column_energy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ a i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ a i x‖ ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i : Fin n => x ∈ birth i)).card:ℝ) ≤ D)
    (R : Set Ω) (hR : MeasurableSet R) :
    ∑ i : Fin n, ‖restrictL2 μ R hR
      ((birth_column_memLp μ birth φ a D hD hm hb i).toLp (birthColumn birth φ a i))‖^2
      ≤ D^3*(μ R).toReal := by
  classical
  let C : Fin n → Lp (ColumnValue n) 2 μ := fun i =>
    (birth_column_memLp μ birth φ a D hD hm hb i).toLp (birthColumn birth φ a i)
  have he (i : Fin n) : (fun x => C i x) =ᵐ[μ] birthColumn birth φ a i :=
    MemLp.coeFn_toLp (birth_column_memLp μ birth φ a D hD hm hb i)
  have hcap (i : Fin n) : ∀ᵐ x ∂μ, ‖C i x‖ ≤ D := by
    filter_upwards [he i,hb i] with x hx hbx
    rw [hx]
    by_cases h : x ∈ birth i
    · rw [birth_column_on birth φ a i x h]; exact hbx h
    · rw [birth_column_off birth φ a i x h,norm_zero]; exact hD
  have hzero (i : Fin n) : ∀ᵐ x ∂μ, x ∉ birth i → C i x = 0 := by
    filter_upwards [he i] with x hx h
    rw [hx]
    exact birth_column_off birth φ a i x h
  exact restricted_column_energy μ R hR birth C D hD hcard hcap hzero

end TrilinearHilbert

/-!
# Local birth bridge

Remove the ambient integrability assumption on the original
physical columns. The paper only defines them on their birth cells. The auxiliary extension keeps private
coordinates constant; the actual
local columns are restrictions of the fully birth-supported extension. The two extensions agree on every
selected cell.

## Main declarations

* Definitions: `birthWord`.
* Results: `polar_mass`, `atomic_birth_compression`, `polar_birth_compression`, `partition_birth_compression`, `atomic_row_limit`, `positive_measure_birth_compression`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem auxiliary_on {Ω : Type*} {n : ℕ}
    (birth : Fin n → Set Ω) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (i : Fin n) (x : Ω) (hx : x ∈ birth i) :
    privateColumn (extendPhysical birth φ) a i x =
      privateColumn φ a i x := by
  simp [privateColumn, extendPhysical, Set.indicator_of_mem hx]

theorem auxiliary_off {Ω : Type*} {n : ℕ}
    (birth : Fin n → Set Ω) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (i : Fin n) (x : Ω) (hx : x ∉ birth i) :
    privateColumn (extendPhysical birth φ) a i x =
      privateColumn (fun _ _ => 0) a i x := by
  simp [privateColumn, extendPhysical, Set.indicator_of_notMem hx]

/-- The added term is the constant private direction
restricted to the complement of the birth cell. -/
theorem auxiliary_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ a i) μ) :
    ∀ i, AEStronglyMeasurable
      (privateColumn (extendPhysical birth φ) a i) μ := by
  intro i
  let p : ColumnValue n := WithLp.toLp 2
    (Fin.cases 0 (fun j : Fin n => if j = i then (a i : ℂ) else 0))
  have hconst : Measurable ((birth i)ᶜ.indicator (fun _ : Ω => p)) :=
    measurable_const.indicator (hb i).compl
  have he : (fun x => birthColumn birth φ a i x +
      (birth i)ᶜ.indicator (fun _ : Ω => p) x) =
      privateColumn (extendPhysical birth φ) a i := by
    funext x
    by_cases hx : x ∈ birth i
    · rw [birth_column_on birth φ a i x hx,
        Set.indicator_of_notMem (show x ∉ (birth i)ᶜ from fun h => h hx), add_zero,
        auxiliary_on birth φ a i x hx]
    · rw [birth_column_off birth φ a i x hx,
        Set.indicator_of_mem (show x ∈ (birth i)ᶜ from hx), zero_add,
        auxiliary_off birth φ a i x hx] <;> rfl
  rw [← he]
  exact (hm i).add hconst.aestronglyMeasurable

/-- Integrability on the ambient root follows without any bound on the
physical coordinate outside its birth set, or on the total label count. -/
theorem auxiliary_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ a i) μ)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ a i x‖ ≤ D) :
    ∀ i, MemLp (privateColumn (extendPhysical birth φ) a i) 2 μ := by
  intro i
  apply MemLp.of_bound (auxiliary_measurable μ birth hb φ a hm i) (max D |a i|)
  filter_upwards [hcap i] with x hx
  by_cases h : x ∈ birth i
  · rw [auxiliary_on birth φ a i x h]
    exact (hx h).trans (le_max_left _ _)
  · rw [auxiliary_off birth φ a i x h]
    apply le_trans _ (le_max_right D |a i|)
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg (a i))).mp
    rw [private_column_norm_sq, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, sq_abs]

/-- The inclusion only
needs to hold almost everywhere in the root measure. -/
theorem local_columns_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (haux : ∀ i, MemLp (privateColumn (extendPhysical birth φ) a i) 2 μ)
    (hactual : ∀ i, MemLp (birthColumn birth φ a i) 2 μ)
    (hsub : ∀ k i, i ∈ M k → ∀ᵐ x ∂μ, x ∈ A → x ∈ birth i) (k : ℕ) :
    localColumns μ A hA M (privateColumn (extendPhysical birth φ) a) haux k =
      localColumns μ A hA M (birthColumn birth φ a) hactual k := by
  classical
  funext i
  unfold localColumns l2Columns
  apply Lp.ext
  have hsub' : ∀ᵐ x ∂μ, i ∈ M k → x ∈ A → x ∈ birth i := by
    by_cases hi : i ∈ M k
    · filter_upwards [hsub k i hi] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
  filter_upwards [MemLp.coeFn_toLp (masked_memLp μ A hA (M k)
      (privateColumn (extendPhysical birth φ) a) haux i),
    MemLp.coeFn_toLp (masked_memLp μ A hA (M k)
      (birthColumn birth φ a) hactual i), hsub'] with x hx hy hsubx
  rw [hx, hy]
  by_cases hi : i ∈ M k
  · by_cases hAx : x ∈ A
    · have hb := hsubx hi hAx
      simp only [stageMasked, if_pos hi, Set.indicator_of_mem hAx]
      rw [auxiliary_on birth φ a i x hb, birth_column_on birth φ a i x hb]
    · simp [stageMasked, hi, Set.indicator_of_notMem hAx]
  · simp [stageMasked, hi]

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Birth-local version of the real dyadic compression estimate, with
arbitrarily many labels on different branches and mixed complement factors. -/
theorem lemma_3_4 {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, active d c → i ∈ mask d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active d (wordAncestor d p) → active e (wordAncestor e p) →
      mask d j (wordAncestor d p) ⊆ mask e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ r, active (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (mixedWord (fun j => columnProjection ((localColumns μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
      (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
      (birthColumn birth φ ε) (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)) j)) z word)‖^2) ≤ (stageBase D word.length)^(2*(word.length+1))*‖z‖ := by
  classical
  let φ' := extendPhysical birth φ
  have hφ' := auxiliary_memLp μ birth hb φ ε D (by linarith) hm hcol
  have hc' : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ' ε i x‖ ≤ D := by
    intro i
    filter_upwards [hcol i] with x hx h
    rw [show privateColumn φ' ε i x = privateColumn φ ε i x from
      auxiliary_on birth φ ε i x h]
    exact hx h
  have h := subtree_compression l w hw N μ hμ z mask active birth hb φ' ε hφ'
    D hD hε hbirth hinherit hpath hc' word rdepth point hactive B hB hlocal
  have hroot : ∀ᵐ x ∂μ, x ∈ Set.Ico l (l+w) := by
    rw [hμ]
    exact ae_restrict_mem measurableSet_Ico
  have heq (r : Row) (j : ℕ) := local_columns_eq μ
    {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
      wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
    (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
      wordAncestor _ _)
    (fun j => mask (rdepth r).val j (wordAncestor (rdepth r).val
      (realLeaf l w (N+1) (point r)))) birth φ ε hφ'
    (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
    (fun k i hi => by
      filter_upwards [hroot] with x hx hcell
      exact hbirth _ _ _ i (hactive r) hi ⟨hcell,hx⟩) j
  -- Equality of the selected L² columns implies equality of their
  -- orthogonal projections and all ordered words, including complements.
  simpa only [φ', heq] using h

end TrilinearHilbert

/-!
Connect the birth-local compression estimate to the
finite-variation averaging clause on pp. 10 and 13.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The common envelope depends on the maximum word length, so identity
factors can be omitted and different parameter values can have different
word lengths. -/
theorem compression_constant_mono (D : ℝ) (hD : 2 ≤ D)
    (k m : ℕ) (hkm : k ≤ m) :
    (stageBase D k)^(2*(k+1)) ≤ (stageBase D m)^(2*(m+1)) := by
  have hk := (base_bounds D hD k k le_rfl).1
  have hm := (base_bounds D hD m m le_rfl).1
  have hcast : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hp : ((k:ℝ)+1)^3 ≤ ((m:ℝ)+1)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hlog : 0 ≤ Real.log (2*D) := Real.log_nonneg (by linarith)
  have hb : stageBase D k ≤ stageBase D m := by
    unfold stageBase
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num)) hlog
  calc
    _ ≤ (stageBase D m)^(2*(k+1)) :=
      pow_le_pow_left₀ (by linarith) hb _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- The row-cell word of orthogonal projections of birth-supported
columns. -/
noncomputable def birthWord {n : ℕ}
    (l w : ℝ) (hw : 0 < w) (N : ℕ) (μ : Measure ℝ)
    (z : Lp (ColumnValue n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (φ : ℝ → Fin n → ℂ) (a : Fin n → ℝ)
    (hactual : ∀ i, MemLp (birthColumn birth φ a i) 2 μ)
    (d : Fin (N+1)) (x : ℝ) (word : List (ℕ × Bool)) : Lp (ColumnValue n) 2 μ :=
  mixedWord (fun j => columnProjection (localColumns μ
    {y | wordAncestor d.val (realLeaf l w (N+1) y) =
      wordAncestor d.val (realLeaf l w (N+1) x)}
    (cell_measurable (realLeaf l w (N+1))
      (real_leaf_measurable l w hw (N+1)) wordAncestor _ _)
    (fun j => mask d.val j (wordAncestor d.val (realLeaf l w (N+1) x)))
    (birthColumn birth φ a) hactual j)) z word

/-- Integrate birth-local mixed words over a parameter space. The
same birth budget controls each mask family; the word may vary with the
parameter, including omitted identities. Integrability is the natural
hypothesis for this Bochner integral. The variation cost is the integral
of the modulus of the density. -/
theorem integrated_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) (a : S → ℂ) (ha : Integrable a ν)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (wordAncestor d p) → active t e (wordAncestor e p) →
      mask t d j (wordAncestor d p) ⊆ mask t e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (stageBase D m)^(2*(m+1)) * ‖z‖ * (∫ t, ‖a t‖ ∂ν) := by
  classical
  let F : Row → S → Lp (ColumnValue n) 2 μ := fun r t =>
    birthWord l w hw N μ z (mask t) birth φ ε
      (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)
  let K : ℝ := (stageBase D m)^(2*(m+1)) * ‖z‖
  have hb0 := (base_bounds D hD m m le_rfl).1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hpoint (t : S) : Real.sqrt (∑ r, ‖B r (F r t)‖^2) ≤ K := by
    have h := lemma_3_4 l w hw N μ hμ z (mask t) (active t)
      birth hb φ ε hm D hD hε (hbirth t) (hinherit t) hpath hcol
      (word t) rdepth point (hactive t) B hB hlocal
    have hmono := compression_constant_mono D hD (word t).length m (hlen t)
    have h' := h.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg z))
    simpa only [F, K, birthWord] using h'
  have hsquare : ∀ᵐ t ∂ν, (∑ r, ‖B r (F r t)‖^2) ≤ K^2 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpoint t) 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
  have hBF (r : Row) : Integrable (fun t => a t • B r (F r t)) ν := by
    have hh : Integrable (fun t => B r (a t • F r t)) ν :=
      (B r).integrable_comp (hF r)
    simpa only [map_smul] using hh
  have h := weighted_rows ν (fun r t => B r (F r t)) a ha hBF K hK hsquare
  have he (r : Row) : (∫ t, a t • B r (F r t) ∂ν) = B r (∫ t, a t • F r t ∂ν) := by
    simp only [← map_smul]
    first | exact (B r).integral_comp_comm (hF r) | exact ((B r).integral_comp_comm (hF r)).symm
  have hv : 0 ≤ ∫ t, ‖a t‖ ∂ν := integral_nonneg_of_ae
    (Filter.Eventually.of_forall (fun t => norm_nonneg (a t)))
  calc
    _ ≤ Real.sqrt ((K*(∫ t, ‖a t‖ ∂ν))^2) := by
      apply Real.sqrt_le_sqrt
      simpa only [he, F] using h
    _ = _ := by rw [Real.sqrt_sq (mul_nonneg hK hv)]

end TrilinearHilbert

/-!
Finite simple compositions and polar-density integration. The
finite atomic estimate uses the birth-supported words, without a
measurability premise on the finite index set.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Triangle inequality in the heterogeneous row Hilbert sum, proved
by pairing the sum with its vector of norms. Complex atom masses enter
only through their absolute values. -/
theorem atomic_rows {S Row : Type*} [Fintype S] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)]
    (G : (r : Row) → S → Y r) (a : S → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ t, Real.sqrt (∑ r, ‖G r t‖^2) ≤ K) :
    Real.sqrt (∑ r, ‖∑ t, a t • G r t‖^2) ≤ K * ∑ t, ‖a t‖ := by
  classical
  let b : Row → ℝ := fun r => ‖∑ t, a t • G r t‖
  let A : ℝ := Real.sqrt (∑ r, (b r)^2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hb0 (r : Row) : 0 ≤ b r := norm_nonneg _
  have hA : A^2 = ∑ r, (b r)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsum (r : Row) : b r ≤ ∑ t, ‖a t‖ * ‖G r t‖ := by
    simpa only [b, norm_smul] using
      (norm_sum_le (Finset.univ : Finset S) (fun t => a t • G r t))
  have hdot (t : S) : (∑ r, b r * ‖G r t‖) ≤ A*K := by
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hG t) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
    have hs := dot_square b (fun r => ‖G r t‖)
    rw [← hA] at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg A))
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hb0 r) (norm_nonneg _))) (mul_nonneg hA0 hK)).mp
    simpa only [mul_pow] using hs'
  have henergy : A^2 ≤ A * (K * ∑ t, ‖a t‖) := by
    calc
      A^2 = ∑ r, (b r)^2 := hA
      _ ≤ ∑ r, b r * ∑ t, ‖a t‖ * ‖G r t‖ := by
        apply Finset.sum_le_sum
        intro r _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hsum r) (hb0 r)
      _ = ∑ t, ‖a t‖ * ∑ r, b r * ‖G r t‖ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ t, ‖a t‖ * (A*K) :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hdot t) (norm_nonneg _))
      _ = A * (K * ∑ t, ‖a t‖) := by rw [← Finset.sum_mul]; ring
  change A ≤ _
  by_contra! hbad
  have hpos : 0 < A := lt_of_le_of_lt
    (mul_nonneg hK (Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hbad
  nlinarith [mul_pos hpos (sub_pos.mpr hbad)]

/-- Exact variation mass for a polar density over a finite positive
control measure. -/
theorem polar_mass {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] (a : S → ℂ)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1) :
    (∫ t, ‖a t‖ ∂ν) = (ν Set.univ).toReal := by
  calc
    _ = ∫ _ : S, (1 : ℝ) ∂ν := integral_congr_ae hunit
    _ = _ := by simp [integral_const, Measure.real]

/-- Compression of a finite simple composition against complex
masses. For distinct atoms, the sum of moduli is their total variation. -/
theorem atomic_birth_compression {S Row : Type*} [Fintype S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (a : S → ℂ)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (wordAncestor d p) → active t e (wordAncestor e p) →
      mask t d j (wordAncestor d p) ⊆ mask t e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g)
    : Real.sqrt (∑ r, ‖B r (∑ t, a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t))‖^2) ≤
      (stageBase D m)^(2*(m+1)) * ‖z‖ * (∑ t, ‖a t‖) := by
  classical
  let F : Row → S → Lp (ColumnValue n) 2 μ := fun r t =>
    birthWord l w hw N μ z (mask t) birth φ ε
      (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)
  let K : ℝ := (stageBase D m)^(2*(m+1)) * ‖z‖
  have hb0 := (base_bounds D hD m m le_rfl).1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hp (t : S) : Real.sqrt (∑ r, ‖B r (F r t)‖^2) ≤ K := by
    have h := lemma_3_4 l w hw N μ hμ z (mask t) (active t)
      birth hb φ ε hm D hD hε (hbirth t) (hinherit t) hpath hcol
      (word t) rdepth point (hactive t) B hB hlocal
    have hh := compression_constant_mono D hD (word t).length m (hlen t)
    simpa only [F, K, birthWord] using
      h.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg z))
  have h := atomic_rows (fun r t => B r (F r t)) a K hK hp
  simpa only [F, K, map_sum, map_smul] using h

/-- Birth-local compression against a polar density with unit
modulus relative to a finite control measure. -/
theorem polar_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) [IsFiniteMeasure ν] (a : S → ℂ) (ha : Integrable a ν)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (wordAncestor d p) → active t e (wordAncestor e p) →
      mask t d j (wordAncestor d p) ⊆ mask t e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (stageBase D m)^(2*(m+1)) * ‖z‖ * (ν Set.univ).toReal := by
  have h := integrated_birth_compression ν a ha l w hw N μ hμ z mask active
    birth hb φ ε hm D hD hε hbirth hinherit hpath hcol m word hlen rdepth point
    hactive B hB hlocal hF
  rw [polar_mass ν a hunit] at h
  exact h

/-- For a simple word family on a finite partition, use any upper bound
on the sum of the moduli of the partition masses (in particular the
total variation). -/
theorem partition_birth_compression {S Row : Type*} [Fintype S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (a : S → ℂ) (V : ℝ) (hV : (∑ t, ‖a t‖) ≤ V)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (wordAncestor d p) → active t e (wordAncestor e p) →
      mask t d j (wordAncestor d p) ⊆ mask t e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g)
    : Real.sqrt (∑ r, ‖B r (∑ t, a t • birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t))‖^2) ≤
      (stageBase D m)^(2*(m+1)) * ‖z‖ * V := by
  have h := atomic_birth_compression a l w hw N μ hμ z mask active
    birth hb φ ε hm D hD hε hbirth hinherit hpath hcol m word hlen rdepth point
    hactive B hB hlocal
  have hb0 := (base_bounds D hD m m le_rfl).1
  exact h.trans (mul_le_mul_of_nonneg_left hV
    (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)))

/-- Stability of the finite-variation estimate under norm approximation
of each row. -/
theorem atomic_row_limit {S : ℕ → Type*} [∀ n, Fintype (S n)] {Row : Type*} [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)]
    (G : (n : ℕ) → (r : Row) → S n → Y r) (a : (n : ℕ) → S n → ℂ)
    (g : (r : Row) → Y r) (K V : ℝ) (hK : 0 ≤ K)
    (hG : ∀ n t, Real.sqrt (∑ r, ‖G n r t‖^2) ≤ K)
    (hV : ∀ n, (∑ t, ‖a n t‖) ≤ V)
    (hlim : ∀ r, Filter.Tendsto (fun n => ∑ t, a n t • G n r t)
      Filter.atTop (nhds (g r))) :
    Real.sqrt (∑ r, ‖g r‖^2) ≤ K*V := by
  classical
  have hfinite (n : ℕ) := (atomic_rows (G n) (a n) K hK (hG n)).trans
    (mul_le_mul_of_nonneg_left (hV n) hK)
  have hsum (T : Finset Row) : Filter.Tendsto
      (fun n => ∑ r ∈ T, ‖∑ t, a n t • G n r t‖^2)
      Filter.atTop (nhds (∑ r ∈ T, ‖g r‖^2)) := by
    induction T using Finset.induction_on with
    | empty => simpa using (show Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) from tendsto_const_nhds)
    | @insert r T hr ih =>
      simpa only [Finset.sum_insert hr] using ((hlim r).norm.pow 2).add ih
  have hs := hsum (Finset.univ : Finset Row)
  have ht : Filter.Tendsto (fun n => Real.sqrt (∑ r, ‖∑ t, a n t • G n r t‖^2))
      Filter.atTop (nhds (Real.sqrt (∑ r, ‖g r‖^2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hs
  exact le_of_tendsto ht (Filter.Eventually.of_forall hfinite)

/-- Ordinary integration against a finite positive measure. -/
theorem positive_measure_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) [IsFiniteMeasure ν]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (ColumnValue n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | wordAncestor d (realLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (wordAncestor d p) → active t e (wordAncestor e p) →
      mask t d j (wordAncestor d p) ⊆ mask t e j (wordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (ColumnValue n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (restrictL2 μ
      {x | wordAncestor (rdepth r).val (realLeaf l w (N+1) x) =
        wordAncestor (rdepth r).val (realLeaf l w (N+1) (point r))}
      (cell_measurable (realLeaf l w (N+1)) (real_leaf_measurable l w hw (N+1))
        wordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, birthWord l w hw N μ z (mask t)
      birth φ ε (birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (stageBase D m)^(2*(m+1)) * ‖z‖ * (ν Set.univ).toReal := by
  have h := polar_birth_compression ν (fun _ : S => (1:ℂ))
    (integrable_const _) (Filter.Eventually.of_forall (fun _ => norm_one))
    l w hw N μ hμ z mask active birth hb φ ε hm D hD hε hbirth hinherit
    hpath hcol m word hlen rdepth point hactive B hB hlocal
    (fun r => by simpa only [one_smul] using hF r)
  simpa only [one_smul] using h

end TrilinearHilbert

end

/-!
# Separated rows

Lemma 8.7 p.71. Pointwise pathwise multiplicity bound for the
cross terms in synthesis. No bound on the total number of rows is used.

## Main declarations

* Results: `path_synthesis_square`, `separated_synthesis_budget`.
-/

namespace TrilinearHilbert

theorem path_synthesis_square {I : Type*} [DecidableEq I]
    (s : Finset I) (b : I → ℝ) (D : ℝ) (hD : (s.card:ℝ) ≤ D) :
    (∑ i ∈ s, b i)^2 ≤ D*(∑ i ∈ s, (b i)^2) := by
  classical
  have h := finite_row_cauchy_schwarz (fun i : s => b i) (fun _ : s => (1:ℝ))
  have hs : (∑ i ∈ s, (b i)^2) ≥ 0 := Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  have h' : (∑ i ∈ s, b i)^2 ≤ (∑ i ∈ s, (b i)^2)*(s.card:ℝ) := by
    have e1 : (∑ i : s, b i) = ∑ i ∈ s, b i := Finset.sum_coe_sort s b
    have e2 : (∑ i : s, (b i)^2) = ∑ i ∈ s, (b i)^2 :=
      Finset.sum_coe_sort s (fun i => (b i)^2)
    simp only [mul_one, one_pow, e1, e2, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul] at h
    exact h
  calc
    _ ≤ _ := h'
    _ ≤ _ := by rw [mul_comm (∑ i ∈ s, (b i)^2) (s.card:ℝ)]; exact mul_le_mul_of_nonneg_right hD hs

/-- Close the synthesis estimate once the integrated cross-term and
private-coordinate bounds of the paper have been obtained. -/
theorem separated_synthesis_budget (S cross B D ε : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hdiag : S ≤ B+cross) (hcross : cross ≤ ε*D*D^2*B) :
    S ≤ (1+ε*D^3)*B := by
  calc
    S ≤ B+cross := hdiag
    _ ≤ B+ε*D*D^2*B := add_le_add_right hcross B
    _ = _ := by ring

end TrilinearHilbert

/-!
# Integrated rows

Lemma 8.7: integrate the pathwise overlap bound. Integrability of
the displayed square sums is explicit.

## Main declarations

* Results: `integrated_path_synthesis`, `integral_supported_square_sum`, `integrated_separated_budget`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Pointwise multiplicity, followed by integration. The set of rows
active at a point may vary arbitrarily; only the pointwise cardinal counts. -/
theorem integrated_path_synthesis {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] (μ : Measure Ω) (active : Ω → Finset I)
    (b : I → Ω → ℝ) (D : ℝ)
    (hD : ∀ x, ((active x).card : ℝ) ≤ D)
    (hL : Integrable (fun x => (∑ i ∈ active x, b i x)^2) μ)
    (hR : Integrable (fun x => ∑ i ∈ active x, (b i x)^2) μ) :
    (∫ x, (∑ i ∈ active x, b i x)^2 ∂μ) ≤
      D*(∫ x, ∑ i ∈ active x, (b i x)^2 ∂μ) := by
  have h := integral_mono hL (hR.const_mul D)
    (fun x => path_synthesis_square (active x) (fun i => b i x) D (hD x))
  simpa only [integral_const_mul] using h

/-- For a finite collection of measurable supports and constant row
coefficients, integrate the sum of the supported squared coefficients. The support integrability hypothesis is
explicit. -/
theorem integral_supported_square_sum {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (μ : Measure Ω) (J : I → Set Ω) (b : I → ℝ)
    (hm : ∀ i, MeasurableSet (J i)) (hf : ∀ i, μ (J i) ≠ ⊤)
    (hi : ∀ i, Integrable ((J i).indicator (fun _ : Ω => (b i)^2)) μ) :
    (∫ x, ∑ i, (J i).indicator (fun _ : Ω => (b i)^2) x ∂μ) =
      ∑ i, (μ (J i)).toReal*(b i)^2 := by
  classical
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hm i)]
  simp [MeasureTheory.integral_const, Measure.real, smul_eq_mul, mul_comm]

/-- Integrated cross-term closure, using explicit pointwise and integrated
bounds from the row synthesis. The exponent cost is D³ times the overlap
coefficient. -/
theorem integrated_separated_budget {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] (μ : Measure Ω) (active : Ω → Finset I)
    (b : I → Ω → ℝ) (D ε S B cross : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hcard : ∀ x, ((active x).card : ℝ) ≤ D)
    (hL : Integrable (fun x => (∑ i ∈ active x, b i x)^2) μ)
    (hR : Integrable (fun x => ∑ i ∈ active x, (b i x)^2) μ)
    (hcross : cross ≤ ε*(∫ x, (∑ i ∈ active x, b i x)^2 ∂μ))
    (hpriv : (∫ x, ∑ i ∈ active x, (b i x)^2 ∂μ) ≤ D^2*B)
    (hdiag : S ≤ B+cross) : S ≤ (1+ε*D^3)*B := by
  have h1 := integrated_path_synthesis μ active b D hcard hL hR
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hpriv hD)) hε
  apply separated_synthesis_budget S cross B D ε hD hε hdiag
  calc
    cross ≤ ε*(∫ x, (∑ i ∈ active x, b i x)^2 ∂μ) := hcross
    _ ≤ ε*(D*(D^2*B)) := h2
    _ = ε*D*D^2*B := by ring

end TrilinearHilbert
