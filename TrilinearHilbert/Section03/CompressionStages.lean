/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section03.Lemma3_1_and_3_3
import TrilinearHilbert.Section05.Lemma5_3_Telescope

/-!
# Lemma 3.4: refits and stages

## Contents

1. Accuracy tail
2. Compression assembly
3. Error rows
4. Stage projection bridge
5. Cut refit
6. Stage refit
7. Compression maximal
8. Measured maximal
9. `L2` moment assembly
-/

/-!
# Accuracy tail

Section 10.4: make the shifted, weighted infinite accuracy
series arbitrarily small.

## Main declarations

* Definitions: `accuracyTailAccuracy`.
* Results: `accuracy_at_least_one`, `accuracy_square_growth`, `shifted_accuracy_tail`, `choose_accuracy_start`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

def accuracyTailAccuracy (A k : ℝ) : ℕ → ℝ
  | 0 => k
  | n+1 => Real.rpow (accuracyTailAccuracy A k n) A

theorem accuracy_at_least_one (A k : ℝ) (hA : 2 ≤ A) (hk : 1 ≤ k) :
    ∀ n, 1 ≤ accuracyTailAccuracy A k n := by
  intro n
  induction n with
  | zero => exact hk
  | succ n ih =>
    change 1 ≤ Real.rpow (accuracyTailAccuracy A k n) A
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) ih (by linarith : 0 ≤ A)

theorem accuracy_square_growth (A k : ℝ) (hA : 2 ≤ A) (hk : 1 ≤ k) :
    ∀ n, (accuracyTailAccuracy A k n)^2 ≤ accuracyTailAccuracy A k (n+1) := by
  intro n
  have h := Real.rpow_le_rpow_of_exponent_le (accuracy_at_least_one A k hA hk n) hA
  change (accuracyTailAccuracy A k n)^2 ≤ (accuracyTailAccuracy A k n)^A
  simpa only [Real.rpow_two] using h

/-- The multiplicity t = n+12 is handled without discarding it. This bound is uniform in the finite cutoff and in
the full infinite sum. -/
theorem shifted_accuracy_tail (k : ℕ → ℝ) (c θ δ : ℝ) (m : ℕ)
    (hc : 0 < c) (hθ : 0 < θ) (hδ : 0 < δ) (hm : 0 < m)
    (hk : 0 < k 0) (hstart : 2 ≤ (k 0)^θ) (hlarge : 3 ≤ c*(k 0)^θ)
    (hsmall : 2*(m:ℝ)/δ ≤ c*(k 0)^θ)
    (hstep : ∀ n, (k n)^2 ≤ k (n+1)) :
    Summable (fun n : ℕ => ((n:ℝ)+m)*Real.exp (-c*(k n)^θ)) ∧
    (∑' n : ℕ, ((n:ℝ)+m)*Real.exp (-c*(k n)^θ)) ≤ δ := by
  obtain ⟨hs, hb⟩ := accuracy_series k c θ hc hθ hk hstart hlarge hstep
  have hm' : (1:ℝ) ≤ m := by
    have hm1 : 1 ≤ m := hm
    exact_mod_cast hm1
  let f : ℕ → ℝ := fun n => ((n:ℝ)+m)*Real.exp (-c*(k n)^θ)
  let g : ℕ → ℝ := fun n => (m:ℝ)*(((n:ℝ)+1)*Real.exp (-c*(k n)^θ))
  have hg : Summable g := hs.mul_left _
  have hle : ∀ n, f n ≤ g n := by
    intro n
    dsimp [f,g]
    have h : (n:ℝ)+m ≤ (m:ℝ)*((n:ℝ)+1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (n:ℝ) by positivity)]
    calc
      _ ≤ ((m:ℝ)*((n:ℝ)+1))*Real.exp (-c*(k n)^θ) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by ring
  have hsf : Summable f := Summable.of_nonneg_of_le (fun n => by dsimp [f]; positivity) hle hg
  refine ⟨hsf, ?_⟩
  change (∑' n, f n) ≤ δ
  calc
    _ ≤ ∑' n, g n := hsf.tsum_le_tsum hle hg
    _ = (m:ℝ)*(∑' n : ℕ, ((n:ℝ)+1)*Real.exp (-c*(k n)^θ)) := by
      simp only [g, tsum_mul_left]
    _ ≤ (m:ℝ)*(2*Real.exp (-c*(k 0)^θ)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ δ := by
      have h : 2*(m:ℝ)/δ ≤ Real.exp (c*(k 0)^θ) := by
        linarith [Real.add_one_le_exp (c*(k 0)^θ)]
      have hh := (div_le_iff₀ hδ).mp h
      rw [neg_mul, Real.exp_neg]
      calc
        _ = (2*(m:ℝ))/Real.exp (c*(k 0)^θ) := by ring
        _ ≤ δ := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hh)

/-- Existence of arbitrarily large initial logarithms, with the explicit
power recurrence and the small infinite coefficient of the paper. -/
theorem choose_accuracy_start (A c θ δ K : ℝ) (m : ℕ)
    (hA : 2 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hδ : 0 < δ) (hm : 0 < m) :
    ∃ k : ℝ, K ≤ k ∧ 1 ≤ k ∧
      Summable (fun n : ℕ => ((n:ℝ)+m)*Real.exp (-c*(accuracyTailAccuracy A k n)^θ)) ∧
      (∑' n : ℕ, ((n:ℝ)+m)*Real.exp (-c*(accuracyTailAccuracy A k n)^θ)) ≤ δ := by
  let M := max 2 (max (3/c) ((2*(m:ℝ)/δ)/c))
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  let k := max (max K 1) (Real.rpow M θ⁻¹)
  have hk1 : 1 ≤ k := (le_max_right K 1).trans (le_max_left _ _)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hp : M ≤ k^θ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) (le_max_right (max K 1) (Real.rpow M θ⁻¹)) hθ.le
    rw [← Real.rpow_mul hM.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one] at h
    exact h
  have h2 : 2 ≤ k^θ := (le_max_left _ _).trans hp
  have h3 : 3 ≤ c*k^θ := by
    have h : 3/c ≤ k^θ := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    simpa [mul_comm] using (div_le_iff₀ hc).mp h
  have hd : 2*(m:ℝ)/δ ≤ c*k^θ := by
    have h : (2*(m:ℝ)/δ)/c ≤ k^θ := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    simpa [mul_comm] using (div_le_iff₀ hc).mp h
  refine ⟨k,(le_max_left K 1).trans (le_max_left _ _),hk1,?_⟩
  exact shifted_accuracy_tail (accuracyTailAccuracy A k) c θ δ m hc hθ hδ hm hk h2 h3 hd
    (accuracy_square_growth A k hA hk1)

end TrilinearHilbert

end

/-!
# Compression assembly

Assemble the quantitative row estimates in Lemma 3.4, p.13.

## Main declarations

* Results: `sum_by_owner`, `row_split`, `segment_row_bound`, `global_compression_budget`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- Finite row costs, indexed by their unique size segment and restart
attempt, can be summed without paying for unused pairs of indices. -/
theorem sum_by_owner {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    (owner : R → K) (f : R → ℝ) :
    (∑ k, ∑ r ∈ Finset.univ.filter (fun r => owner r = k), f r) = ∑ r, f r := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (owner r)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The squared row norm is bounded by twice each of its two constituent
squared norms. Works for dependent row spaces. -/
theorem row_split {R : Type*} [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (a e : (r : R) → Y r) :
    (∑ r, ‖a r + e r‖^2) ≤ 2*(∑ r, ‖a r‖^2)+2*(∑ r, ‖e r‖^2) := by
  calc
    _ ≤ ∑ r, (2*‖a r‖^2+2*‖e r‖^2) := by
      apply Finset.sum_le_sum
      intro r _
      have h := norm_add_le (a r) (e r)
      have hs : ‖a r + e r‖^2 ≤ (‖a r‖+‖e r‖)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ ‖a r‖+‖e r‖+‖a r+e r‖ by positivity)]
      nlinarith [sq_nonneg (‖a r‖-‖e r‖)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Sum the anchor and coefficient-error bounds once per row,
then once per attempt, using the two independent attempt budgets. Energy is the squared L² norm of the segment
representative, mass is
the length-weighted square of its stopping average. -/
theorem segment_row_bound {R A : Type*} [Fintype R] [Fintype A] [DecidableEq A]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (owner : R → A) (anchor err : (r : R) → Y r)
    (energy mass : A → ℝ) (E M U V : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hE : (∑ i, energy i) ≤ 2*E) (hM : (∑ i, mass i) ≤ 2*M)
    (ha : ∀ i, (∑ r ∈ Finset.univ.filter (fun r => owner r = i), ‖anchor r‖^2) ≤ U*energy i)
    (he : ∀ i, (∑ r ∈ Finset.univ.filter (fun r => owner r = i), ‖err r‖^2) ≤ V*mass i) :
    (∑ r, ‖anchor r+err r‖^2) ≤ 4*U*E+4*V*M := by
  classical
  have h1 : (∑ r, ‖anchor r‖^2) ≤ U*(2*E) := by
    rw [← sum_by_owner owner (fun r => ‖anchor r‖^2)]
    calc
      _ ≤ ∑ i, U*energy i := Finset.sum_le_sum (fun i _ => ha i)
      _ = U*(∑ i, energy i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hU
  have h2 : (∑ r, ‖err r‖^2) ≤ V*(2*M) := by
    rw [← sum_by_owner owner (fun r => ‖err r‖^2)]
    calc
      _ ≤ ∑ i, V*mass i := Finset.sum_le_sum (fun i _ => he i)
      _ = V*(∑ i, mass i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hM hV
  have hh := row_split anchor err
  linarith

/-- Final global square estimate after summing the size segments. L is
the high-root multiplicity bound. The exponent -17 in the squared error
comes from tau=D^-10 and the pathwise column energy D^3. -/
theorem global_compression_budget {K : Type*} [Fintype K]
    (rowEnergy repEnergy avgEnergy : K → ℝ) (D L U Z : ℝ)
    (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hrep : (∑ k, repEnergy k) ≤ (8*D⁻¹^2+L)*Z^2)
    (havg : (∑ k, avgEnergy k) ≤ (16/3)*Z^2)
    (hrow : ∀ k, rowEnergy k ≤ 4*U*repEnergy k+4*(D⁻¹)^20*D^3*avgEnergy k) :
    (∑ k, rowEnergy k) ≤ (4*U*(8*D⁻¹^2+L)+(64/3)*(D⁻¹)^17)*Z^2 := by
  have hd : D ≠ 0 := by linarith
  have hpow : (D⁻¹)^20*D^3 = (D⁻¹)^17 := by
    rw [show (20:ℕ) = 17+3 by norm_num, pow_add]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, mul_one]
  have hsum : (∑ k, rowEnergy k) ≤ 4*U*(∑ k, repEnergy k)+
      4*(D⁻¹)^17*(∑ k, avgEnergy k) := by
    calc
      _ ≤ ∑ k, (4*U*repEnergy k+4*(D⁻¹)^17*avgEnergy k) := by
        apply Finset.sum_le_sum
        intro k _
        have hh : 4*(D⁻¹)^20*D^3 = 4*(D⁻¹)^17 := by
          rw [mul_assoc, hpow]
        simpa only [hh] using hrow k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  calc
    _ ≤ _ := hsum
    _ ≤ 4*U*((8*D⁻¹^2+L)*Z^2)+4*(D⁻¹)^17*((16/3)*Z^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hrep (by positivity))
        (mul_le_mul_of_nonneg_left havg (by positivity))
    _ = _ := by ring

end TrilinearHilbert

/-!
# Error rows

The exact coefficient-error row estimate on pp.12--13.

For each row, the coefficient vector has squared norm at most
`(tau * a)^2`. The row operators are Bessel contractions. Cauchy--Schwarz
in the finite label variable, followed by the row contraction and the
integrated pathwise column-energy budget, gives the paper's
`tau^2 * a^2 * D^3 * |R|` error term without a label-count loss.

## Main declarations

* Results: `anchor_error_rows`, `anchor_error_rows_of_pathwise_budget`, `segment_anchor_error_assembly`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- Coefficient-error rows are bounded by the total column energy. This
is the precise finite Hilbert-space form of the p.12 double-sum argument. -/
theorem anchor_error_rows
    {Row Label X : Type*} [Fintype Row] [Fintype Label]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
      [∀ r, NormedSpace ℂ (Y r)]
    (B : (r : Row) → X →L[ℂ] Y r)
    (column : Label → X) (error : Row → Label → ℂ)
    (τ a D mass : ℝ)
    (hsmall : ∀ r, (∑ v, ‖error r v‖^2) ≤ (τ*a)^2)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2)
    (hcolumn : (∑ v, ‖column v‖^2) ≤ D^3*mass) :
    (∑ r, ‖B r (∑ v, error r v • column v)‖^2) ≤
      τ^2*a^2*D^3*mass := by
  have hbase := complex_row_error B column error (τ*a) hsmall hrow
  calc
    (∑ r, ‖B r (∑ v, error r v • column v)‖^2)
        ≤ (τ*a)^2*(∑ v, ‖column v‖^2) := hbase
    _ ≤ (τ*a)^2*(D^3*mass) :=
      mul_le_mul_of_nonneg_left hcolumn (sq_nonneg (τ*a))
    _ = τ^2*a^2*D^3*mass := by ring

/-- The row-error theorem with the paper's pathwise budget exposed as a
separate premise. The caller supplies the integrated column estimate
`sum_v ||1_R Phi_v||_2^2 <= D^3 |R|`, obtained from the pointwise
multiplicity bound by Tonelli. -/
theorem anchor_error_rows_of_pathwise_budget
    {Row Label X : Type*} [Fintype Row] [Fintype Label]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
      [∀ r, NormedSpace ℂ (Y r)]
    (B : (r : Row) → X →L[ℂ] Y r)
    (column : Label → X) (error : Row → Label → ℂ)
    (τ a D : ℝ) (rootMass : ℝ)
    (hsmall : ∀ r, (∑ v, ‖error r v‖^2) ≤ (τ*a)^2)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2)
    (hpathwise : (∑ v, ‖column v‖^2) ≤ D^3*rootMass) :
    (∑ r, ‖B r (∑ v, error r v • column v)‖^2) ≤
      τ^2*a^2*D^3*rootMass :=
  anchor_error_rows B column error τ a D rootMass hsmall hrow hpathwise

/-- Combine the anchor and coefficient-error pieces for one size segment
using the two independent attempt budgets. The ownership map is unique,
so no artificial product of row and attempt counts is introduced. -/
theorem segment_anchor_error_assembly
    {Row Attempt : Type*} [Fintype Row] [Fintype Attempt] [DecidableEq Attempt]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (owner : Row → Attempt)
    (anchor error : (r : Row) → Y r)
    (energy mass : Attempt → ℝ)
    (E M U V : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (henergy : (∑ a, energy a) ≤ 2*E)
    (hmass : (∑ a, mass a) ≤ 2*M)
    (hanchor : ∀ a,
      (∑ r ∈ Finset.univ.filter (fun r => owner r = a), ‖anchor r‖^2)
        ≤ U*energy a)
    (herror : ∀ a,
      (∑ r ∈ Finset.univ.filter (fun r => owner r = a), ‖error r‖^2)
        ≤ V*mass a) :
    (∑ r, ‖anchor r + error r‖^2) ≤ 4*U*E+4*V*M :=
  segment_row_bound owner anchor error energy mass E M U V
    hU hV henergy hmass hanchor herror

end TrilinearHilbert

/-!
# Stage projection bridge

Continuous L² stage projections for the anchor partitions.

The local columns are honest measurable functions with explicit `MemLp`
witnesses. Each generation's global stage space is the finite span of all
(atom,label)-restricted columns in the common Bochner L² space. A one-step
refinement identity in `L²` gives nested stage spaces, hence Mathlib
orthogonal projections. Lemma 3.3 is then applied to these concrete global
stage spaces.

The final part proves that consecutive ordered projection products, when
represented in the inherited last-layer columns, differ by the synthesis of
the coefficient difference. This is the exact algebraic bridge needed to
feed the private-coordinate lower bound into the restart argument.

## Main declarations

* Definitions: `ColumnFamily`, `anchorStageColumns`, `anchorStageSpan`, `anchorStageProjection`, `OneStepRefinement`, `anchorStageFamily` and others.
* Results: `anchor_stage_family_nested`, `anchor_stage_lemma_3_3`, `anchor_ordered_product_mem_last_layer`, `anchor_ordered_product_coefficients`, `synthesis_increment`, `anchor_ordered_product_increment_coefficients`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section ActualStageColumns

variable {Ω H Atom Label : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype Atom] [Fintype Label]
variable (μ : Measure Ω)

/-- Measurable local columns, indexed by generation, layer, spatial
atom, and local label. -/
abbrev ColumnFamily := ℕ → ℕ → Atom → Label → Ω → H

/-- The L² representatives of all local columns at one generation
and layer. -/
def anchorStageColumns
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) : Atom × Label → Lp H 2 μ :=
  l2Columns μ
    (fun p : Atom × Label => columns generation layer p.1 p.2)
    (fun p : Atom × Label => hcolumns generation layer p.1 p.2)

/-- The stage subspace in the common continuous L² space. -/
def anchorStageSpan
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) : Submodule ℂ (Lp H 2 μ) :=
  columnSpan (anchorStageColumns μ columns hcolumns generation layer)

instance anchorStageSpan_hasProjection
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) :
    (anchorStageSpan μ columns hcolumns generation layer).HasOrthogonalProjection := by
  unfold anchorStageSpan
  infer_instance

/-- The continuous-linear orthogonal projection onto a local-column
stage space. -/
noncomputable def anchorStageProjection
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (anchorStageSpan μ columns hcolumns generation layer).starProjection

/-- The constructed stage projection satisfies all integrated normal
equations against the local columns. -/
theorem anchor_stage_projection_moment
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) (z w : Lp H 2 μ)
    (hw : w ∈ anchorStageSpan μ columns hcolumns generation layer) :
    inner ℂ (anchorStageProjection μ columns hcolumns generation layer z) w =
      inner ℂ z w := by
  exact projection_moment
    (anchorStageColumns μ columns hcolumns generation layer) z w hw

/-- Every stage projection has constant coefficients in its finite
local-column family. -/
theorem anchor_stage_projection_representation
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation layer : ℕ) (z : Lp H 2 μ) :
    ∃ c : Atom × Label → ℂ,
      (∑ p, c p • anchorStageColumns μ columns hcolumns generation layer p) =
        anchorStageProjection μ columns hcolumns generation layer z := by
  exact projection_repr
    (anchorStageColumns μ columns hcolumns generation layer) z

/-- The precise one-step inheritance condition: every old local column is
an almost-everywhere finite linear combination of columns on the next
partition. -/
def OneStepRefinement
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label)) : Prop :=
  ∀ generation layer atom label,
    ∃ c : Atom × Label → ℂ,
      ∀ᵐ x ∂μ,
        (∑ p, c p • columns (generation+1) layer p.1 p.2 x) =
          columns generation layer atom label x

/-- The L² stage spans are nested when the local columns satisfy the
one-step inherited-mask/refit identity. -/
theorem anchor_stage_span_step
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (generation layer : ℕ) :
    anchorStageSpan μ columns hcolumns generation layer ≤
      anchorStageSpan μ columns hcolumns (generation+1) layer := by
  apply l2_span_refinement μ
    (fun p : Atom × Label => columns generation layer p.1 p.2)
    (fun p : Atom × Label => columns (generation+1) layer p.1 p.2)
    (fun p : Atom × Label => hcolumns generation layer p.1 p.2)
    (fun p : Atom × Label => hcolumns (generation+1) layer p.1 p.2)
  intro p
  exact hrefine generation layer p.1 p.2

/-- Nestedness at any two generations follows from the one-step local
refinement identity. -/
theorem anchor_stage_span_mono
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (layer generation later : ℕ) (hgen : generation ≤ later) :
    anchorStageSpan μ columns hcolumns generation layer ≤
      anchorStageSpan μ columns hcolumns later layer := by
  induction later with
  | zero =>
      have hEq : generation = 0 := by omega
      subst generation
      exact le_rfl
  | succ later ih =>
      by_cases hprev : generation ≤ later
      · exact le_trans (ih hprev)
          (anchor_stage_span_step μ columns hcolumns hrefine later layer)
      · have hEq : generation = later + 1 := by omega
        subst generation
        exact le_rfl

end ActualStageColumns

section Lemma33Bridge

variable {Ω H Atom Label Row : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype Atom] [Fintype Label] [Fintype Row]
variable (μ : Measure Ω)
variable {T m : ℕ}
variable {Y : Row → Type*}
variable [∀ r, NormedAddCommGroup (Y r)]
variable [∀ r, NormedSpace ℂ (Y r)]

/-- The family of continuous L² stage spans, indexed by projection
layer and finite anchor generation in the form required by Lemma 3.3. -/
def anchorStageFamily
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ) :
    ℕ → Fin (T+1) → Submodule ℂ (Lp H 2 μ) :=
  fun layer generation =>
    anchorStageSpan μ columns hcolumns generation.val layer

/-- Every member of the stage family has its Mathlib orthogonal
projection. -/
instance anchorStageFamily_hasProjection
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (layer : ℕ) (generation : Fin (T+1)) :
    (anchorStageFamily μ columns hcolumns layer generation).HasOrthogonalProjection := by
  unfold anchorStageFamily
  infer_instance

/-- The one-step AE column-refinement identity gives the nestedness
hypothesis for every layer in the exact Hilbert-space Lemma 3.3. -/
theorem anchor_stage_family_nested
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (layer : ℕ) (a b : Fin (T+1)) (hab : a ≤ b) :
    anchorStageFamily μ columns hcolumns layer a ≤
      anchorStageFamily μ columns hcolumns layer b := by
  apply anchor_stage_span_mono μ columns hcolumns hrefine layer a.val b.val
  exact Fin.le_iff_val_le_val.mp hab

/-- Lemma 3.3 for the continuous L² projections onto the finite
local-column spans. Once the paper's active-anchor/terminal-cut construction
discharges `hrefine`, this supplies both the row-prefix and square-variation
bounds for the concrete stage projection families. -/
theorem anchor_stage_lemma_3_3
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (N : Row → Fin (T+1))
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2)
    (x : Lp H 2 μ) :
    Lemma3_3Statement m (anchorStageFamily μ columns hcolumns) N B x := by
  exact lemma_3_3 m (anchorStageFamily μ columns hcolumns)
    (by
      intro layer a b hab
      exact anchor_stage_family_nested μ columns hcolumns hrefine layer a b hab)
    N B hrow x

end Lemma33Bridge

section ProductCoefficients

variable {Ω H Atom Label : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype Atom] [Fintype Label]
variable (μ : Measure Ω)

/-- The ordered product of the stage projections from Lemma 3.3. -/
noncomputable def anchorOrderedProduct {T : ℕ}
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation : Fin (T+1)) (m : ℕ) (z : Lp H 2 μ) : Lp H 2 μ :=
  finiteProduct
    (fun layer n =>
      (anchorStageFamily μ columns hcolumns layer n).starProjection.toLinearMap.toAddMonoidHom)
    generation m z

/-- A nonempty ordered product lands in the last layer's local
column span, because its final operation is that layer's orthogonal
projection. -/
theorem anchor_ordered_product_mem_last_layer {T : ℕ}
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation : Fin (T+1)) (m : ℕ) (hm : 0 < m) (z : Lp H 2 μ) :
    anchorOrderedProduct μ columns hcolumns generation m z ∈
      anchorStageSpan μ columns hcolumns generation.val (m-1) := by
  cases m with
  | zero => omega
  | succ k =>
      change (anchorStageFamily μ columns hcolumns k generation).starProjection
        (finiteProduct
          (fun layer n =>
            (anchorStageFamily μ columns hcolumns layer n).starProjection.toLinearMap.toAddMonoidHom)
          generation k z) ∈ _
      exact (anchorStageFamily μ columns hcolumns k generation).starProjection_apply_mem _

theorem anchor_ordered_product_coefficients {T : ℕ}
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (generation : Fin (T+1)) (m : ℕ) (hm : 0 < m) (z : Lp H 2 μ) :
    ∃ c : Atom × Label → ℂ,
      (∑ p, c p • anchorStageColumns μ columns hcolumns generation.val (m-1) p) =
        anchorOrderedProduct μ columns hcolumns generation m z := by
  have hmem := anchor_ordered_product_mem_last_layer
    μ columns hcolumns generation m hm z
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem

end ProductCoefficients

section CoefficientIncrement

variable {Label X : Type*} [Fintype Label]
variable [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Difference of two constant-coefficient local refits is exactly the
synthesis of the coefficient difference. -/
theorem synthesis_increment
    (Φ : Label → X) (c d : Label → ℂ) :
    (∑ v, c v • Φ v) - (∑ v, d v • Φ v) =
      ∑ v, (c v - d v) • Φ v := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  simp [sub_smul]

end CoefficientIncrement

section ProductIncrement

variable {Ω H Atom Label : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype Atom] [Fintype Label]
variable (μ : Measure Ω)

/-- The difference between consecutive ordered projection products is the
synthesis of their coefficient difference in the newer inherited local
column family. This is the exact algebraic identification needed before
applying the private-coordinate transition lower bound. -/
theorem anchor_ordered_product_increment_coefficients {T : ℕ}
    (columns : ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : OneStepRefinement μ columns)
    (generation : Fin T) (m : ℕ) (hm : 0 < m) (z : Lp H 2 μ) :
    ∃ c d : Atom × Label → ℂ,
      anchorOrderedProduct μ columns hcolumns generation.succ m z -
        anchorOrderedProduct μ columns hcolumns generation.castSucc m z =
      ∑ p, (c p - d p) •
        anchorStageColumns μ columns hcolumns generation.succ.val (m-1) p := by
  obtain ⟨c, hc⟩ := anchor_ordered_product_coefficients
    μ columns hcolumns generation.succ m hm z
  have hmemOld := anchor_ordered_product_mem_last_layer
    μ columns hcolumns generation.castSucc m hm z
  have hmemNew : anchorOrderedProduct μ columns hcolumns generation.castSucc m z ∈
      anchorStageSpan μ columns hcolumns generation.succ.val (m-1) := by
    have hstep := anchor_stage_span_step μ columns hcolumns hrefine
      generation.val (m-1)
    simpa using hstep hmemOld
  have hmemNew' : anchorOrderedProduct μ columns hcolumns generation.castSucc m z ∈
      columnSpan
        (anchorStageColumns μ columns hcolumns generation.succ.val (m-1)) := hmemNew
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmemNew'
  refine ⟨c, d, ?_⟩
  calc
    _ = (∑ p, c p • anchorStageColumns μ columns hcolumns generation.succ.val (m-1) p) -
        (∑ p, d p • anchorStageColumns μ columns hcolumns generation.succ.val (m-1) p) := by
          rw [← hc, ← hd]
    _ = _ := synthesis_increment
      (anchorStageColumns μ columns hcolumns generation.succ.val (m-1)) c d

end ProductIncrement

end TrilinearHilbert

end

/-!
# Cut refit

Continuous moment representatives for a finite disjoint cut. The
projection is constructed from the given square-integrable columns;
locality and orthogonality of different cut atoms are proved below.

## Main declarations

* Definitions: `cutColumns`, `cutRepresentative`.
* Results: `inherited_cut_refit`, `lp_sum_ae`, `cut_patch`, `cut_rep_ess_bound`, `cut_rep_support`, `cut_rep_paper_bound`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section Hilbert
variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Fintype I]

/-- Equality of moments against generators implies equality against every
vector of their complex linear span. -/
theorem moments_span (Φ : I → X) (g z : X)
    (h : ∀ i, inner ℂ g (Φ i) = inner ℂ z (Φ i))
    (w : X) (hw : w ∈ columnSpan Φ) : inner ℂ g w = inner ℂ z w := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [← hc, inner_sum, inner_sum]
  simp only [inner_smul_right, h]

/-- Refits are equal when their input moments agree on the refit span. -/
theorem refit_eq_of_moments (Φ : I → X) (g z : X)
    (h : ∀ i, inner ℂ g (Φ i) = inner ℂ z (Φ i)) :
    columnProjection Φ g = columnProjection Φ z := by
  let u := columnProjection Φ g
  let v := columnProjection Φ z
  have hu : u ∈ columnSpan Φ := (columnSpan Φ).starProjection_apply_mem g
  have hv : v ∈ columnSpan Φ := (columnSpan Φ).starProjection_apply_mem z
  have hw : u-v ∈ columnSpan Φ := (columnSpan Φ).sub_mem hu hv
  have hm : inner ℂ u (u-v) = inner ℂ v (u-v) :=
    (projection_moment Φ g (u-v) hw).trans
      ((moments_span Φ g z h (u-v) hw).trans
        (projection_moment Φ z (u-v) hw).symm)
  have h0 : inner ℂ (u-v) (u-v) = 0 := by rw [inner_sub_left, hm, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
end Hilbert

section Cut
variable {Ω H Q I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Q] [Fintype I]

/-- Bochner L² vectors with disjoint a.e. supports are orthogonal. -/
theorem disjoint_L2_inner (μ : Measure Ω) (A B : Set Ω)
    (hd : Disjoint A B) (u v : Lp H 2 μ)
    (hu : ∀ᵐ x ∂μ, x ∉ A → u x = 0)
    (hv : ∀ᵐ x ∂μ, x ∉ B → v x = 0) : inner ℂ u v = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ _x : Ω, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hx hy
      by_cases hA : x ∈ A
      · have hB : x ∉ B := fun h => (Set.disjoint_left.mp hd) hA h
        rw [hy hB, inner_zero_right]
      · rw [hx hA, inner_zero_left]
    _ = 0 := integral_zero _ _

/-- Absent labels may be
represented by zero columns; no global label-count bound is required. -/
def cutColumns (μ : Measure Ω) (φ : Q → I → Ω → H)
    (hφ : ∀ q i, MemLp (φ q i) 2 μ) (q : Q) : I → Lp H 2 μ :=
  l2Columns μ (φ q) (hφ q)

/-- The moment representative is the sum of the local refits of
z on the individual cut-column spans (each extended by zero). -/
def cutRepresentative (μ : Measure Ω) (φ : Q → I → Ω → H)
    (hφ : ∀ q i, MemLp (φ q i) 2 μ) (z : Lp H 2 μ) : Lp H 2 μ :=
  ∑ q, columnProjection (cutColumns μ φ hφ q) z

/-- A local projection has the same support as its defining columns. -/
theorem cut_refit_support (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ) (q : Q) :
    ∀ᵐ x ∂μ, x ∉ A q → columnProjection (cutColumns μ φ hφ q) z x = 0 := by
  obtain ⟨c, hc⟩ := projection_repr (cutColumns μ φ hφ q) z
  have he := l2_sum_ae μ (φ q) (hφ q) c
  change (fun x => (∑ i, c i • cutColumns μ φ hφ q i) x) =ᵐ[μ] _ at he
  rw [hc] at he
  filter_upwards [he] with x hx hA
  rw [hx]
  apply Finset.sum_eq_zero
  intro i _
  rw [hs q i x hA, smul_zero]

/-- Each test column has its full-input moment preserved by the cut
representative. Cross-atom cancellation follows from disjointness. -/
theorem cut_moment (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0)
    (z : Lp H 2 μ) (q : Q) (i : I) :
    inner ℂ (cutRepresentative μ φ hφ z) (cutColumns μ φ hφ q i) =
      inner ℂ z (cutColumns μ φ hφ q i) := by
  classical
  unfold cutRepresentative
  rw [sum_inner, Finset.sum_eq_single q]
  · exact projection_moment (cutColumns μ φ hφ q) z _
      (Submodule.subset_span (Set.mem_range_self i))
  · intro r _ hr
    apply disjoint_L2_inner μ (A r) (A q) (hd r q hr)
    · exact cut_refit_support μ A φ hφ hs z r
    · filter_upwards [MemLp.coeFn_toLp (hφ q i)] with x hx hA
      change ((hφ q i).toLp (φ q i)) x = 0
      rw [hx, hs q i x hA]
  · simp

/-- The moment representative has the exact global energy identity,
without assuming orthogonality of its local projection outputs. -/
theorem cut_refit_cut_energy (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ) :
    inner ℂ (cutRepresentative μ φ hφ z) (cutRepresentative μ φ hφ z) =
      inner ℂ z (cutRepresentative μ φ hφ z) := by
  let g := cutRepresentative μ φ hφ z
  have hq : ∀ q, inner ℂ g (columnProjection (cutColumns μ φ hφ q) z) =
      inner ℂ z (columnProjection (cutColumns μ φ hφ q) z) := by
    intro q
    apply moments_span (cutColumns μ φ hφ q) g z
    · exact cut_moment μ A φ hφ hd hs z q
    · exact (columnSpan (cutColumns μ φ hφ q)).starProjection_apply_mem z
  change inner ℂ g (∑ q, columnProjection (cutColumns μ φ hφ q) z) =
    inner ℂ z (∑ q, columnProjection (cutColumns μ φ hφ q) z)
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl (fun q _ => hq q)

/-- Coarse inherited columns are sums of their pieces on a finite cut. The input moment is therefore preserved and
the first-layer coarse
projection of g equals that of z, as required on p.10. -/
theorem inherited_cut_refit {K : Type*} [Fintype K]
    (μ : Measure Ω) (A : Q → Set Ω) (S : Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0)
    (hpartition : ∀ x ∈ S, ∃! q, x ∈ A q) (hsub : ∀ q, A q ⊆ S)
    (ψ : K → Ω → H) (hψ : ∀ i, MemLp (S.indicator (ψ i)) 2 μ)
    (inherit : ∀ i q, ∃ j, φ q j = (A q).indicator (ψ i)) (z : Lp H 2 μ) :
    columnProjection (l2Columns μ (fun i => S.indicator (ψ i)) hψ)
      (cutRepresentative μ φ hφ z) =
    columnProjection (l2Columns μ (fun i => S.indicator (ψ i)) hψ) z := by
  classical
  apply refit_eq_of_moments
  intro i
  choose j hj using inherit i
  have hsum : (∑ q, cutColumns μ φ hφ q (j q)) =
      l2Columns μ (fun i => S.indicator (ψ i)) hψ i := by
    apply Lp.ext
    have ha := l2_sum_ae μ (fun q => φ q (j q)) (fun q => hφ q (j q)) (fun _ => 1)
    filter_upwards [ha, MemLp.coeFn_toLp (hψ i)] with x hx hy
    change (∑ q, (1 : ℂ) • cutColumns μ φ hφ q (j q)) x = _ at hx
    simp only [one_smul] at hx
    change (∑ q, cutColumns μ φ hφ q (j q)) x = ((hψ i).toLp _) x
    rw [hx, hy]
    simp only [hj]
    exact cut_indicator_sum A S (ψ i) hpartition hsub x
  rw [← hsum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl (fun q _ => cut_moment μ A φ hφ hd hs z q (j q))

end Cut
end TrilinearHilbert

/-! Pointwise patching of the L² cut representative. -/
namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators

section CutRefitCut
variable {Ω H Q I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Q] [Fintype I]

/-- Finite L² sums have their pointwise sums as a.e. representatives. -/
theorem lp_sum_ae (μ : Measure Ω) (P : Q → Lp H 2 μ) :
    (fun x => (∑ q, P q) x) =ᵐ[μ] fun x => ∑ q, P q x := by
  classical
  have h (s : Finset Q) :
      (fun x => (∑ q ∈ s, P q) x) =ᵐ[μ] fun x => ∑ q ∈ s, P q x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero H 2 μ
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      filter_upwards [Lp.coeFn_add (P q) (∑ r ∈ s, P r), ih] with x hx hy
      rw [hx]
      change P q x + (∑ r ∈ s, P r) x = _
      rw [hy]
  exact h Finset.univ

/-- All local refits vanish off their own cut atom simultaneously. Consequently the representative agrees with the
local refit on the
unique containing atom and vanishes off the union. -/
theorem cut_patch (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ) :
    ∀ᵐ x ∂μ,
      (∀ q, x ∈ A q → cutRepresentative μ φ hφ z x =
        columnProjection (cutColumns μ φ hφ q) z x) ∧
      ((∀ q, x ∉ A q) → cutRepresentative μ φ hφ z x = 0) := by
  classical
  let P : Q → Lp H 2 μ := fun q => columnProjection (cutColumns μ φ hφ q) z
  have hvan : ∀ᵐ x ∂μ, ∀ q, x ∉ A q → P q x = 0 := by
    rw [ae_all_iff]
    intro q
    exact cut_refit_support μ A φ hφ hs z q
  filter_upwards [lp_sum_ae μ P,hvan] with x hx hv
  change (∀ q, x ∈ A q → (∑ r, P r) x = P q x) ∧
    ((∀ q, x ∉ A q) → (∑ r, P r) x = 0)
  rw [hx]
  constructor
  · intro q hq
    apply Finset.sum_eq_single q
    · intro r _ hr
      apply hv r
      exact fun h => Set.disjoint_left.mp (hd r q hr) h hq
    · simp
  · intro h
    exact Finset.sum_eq_zero (fun q _ => hv q (h q))

/-- Transfer any uniform essential bound of the individual refits
on their cut atoms to the representative, without a cut-count loss. -/
theorem cut_rep_ess_bound (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ q, ∀ᵐ x ∂μ, x ∈ A q →
      ‖columnProjection (cutColumns μ φ hφ q) z x‖ ≤ B) :
    ∀ᵐ x ∂μ, ‖cutRepresentative μ φ hφ z x‖ ≤ B := by
  classical
  have hl : ∀ᵐ x ∂μ, ∀ q, x ∈ A q →
      ‖columnProjection (cutColumns μ φ hφ q) z x‖ ≤ B := by
    rw [ae_all_iff]
    exact hlocal
  filter_upwards [cut_patch μ A φ hφ hd hs z,hl] with x hx hb
  by_cases he : ∃ q, x ∈ A q
  · obtain ⟨q,hq⟩ := he
    rw [hx.1 q hq]
    exact hb q hq
  · rw [hx.2 (fun q hq => he ⟨q,hq⟩),norm_zero]
    exact hB

/-- The moment representative is supported in its size-segment
root, whenever the disjoint cut atoms lie inside that root. -/
theorem cut_rep_support (μ : Measure Ω) (A : Q → Set Ω) (R : Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ)
    (hsub : ∀ q, A q ⊆ R) :
    ∀ᵐ x ∂μ, x ∉ R → cutRepresentative μ φ hφ z x = 0 := by
  filter_upwards [cut_patch μ A φ hφ hd hs z] with x hx hR
  exact hx.2 (fun q hq => hR (hsub q hq))

/-- The bound 4D^5 a_K follows once each local refit satisfies
Lemma 3.2 on the cut and each cut average is at most 4a_K. -/
theorem cut_rep_paper_bound (μ : Measure Ω) (A : Q → Set Ω)
    (φ : Q → I → Ω → H) (hφ : ∀ q i, MemLp (φ q i) 2 μ)
    (hd : ∀ q r, q ≠ r → Disjoint (A q) (A r))
    (hs : ∀ q i x, x ∉ A q → φ q i x = 0) (z : Lp H 2 μ)
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (avg : Q → ℝ)
    (havg : ∀ q, avg q ≤ 4*a)
    (hlocal : ∀ q, ∀ᵐ x ∂μ, x ∈ A q →
      ‖columnProjection (cutColumns μ φ hφ q) z x‖ ≤ D^5*avg q) :
    ∀ᵐ x ∂μ, ‖cutRepresentative μ φ hφ z x‖ ≤ 4*D^5*a := by
  apply cut_rep_ess_bound μ A φ hφ hd hs z _ (by positivity)
  intro q
  filter_upwards [hlocal q] with x hx hmem
  calc
    _ ≤ D^5*avg q := hx hmem
    _ ≤ D^5*(4*a) := mul_le_mul_of_nonneg_left (havg q) (pow_nonneg hD _)
    _ = _ := by ring

end CutRefitCut
end TrilinearHilbert

end

/-!
# Stage refit

Sections 3.2–3.4: identify the global L² projection with local refits,
and derive the one-step refinement identity for masked columns on
finite spatial partitions.

## Main declarations

* Definitions: `maskedColumns`.
* Results: `global_projection_eq_local_sum`, `masked_column_refinement`, `masked_stage_span_step`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

variable {Ω H Atom Label : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Atom] [Fintype Label]

/-- The global span projection is exactly the direct sum of the local
refits, for disjoint atoms and columns supported on their own atoms. -/
theorem global_projection_eq_local_sum
    (μ : Measure Ω) (A : Atom → Set Ω) (φ : Atom → Label → Ω → H)
    (hφ : ∀ a i, MemLp (φ a i) 2 μ)
    (hd : ∀ a b, a ≠ b → Disjoint (A a) (A b))
    (hs : ∀ a i x, x ∉ A a → φ a i x = 0) (z : Lp H 2 μ) :
    columnProjection (l2Columns μ (fun p : Atom × Label => φ p.1 p.2)
      (fun p => hφ p.1 p.2)) z = cutRepresentative μ φ hφ z := by
  classical
  let Φ := l2Columns μ (fun p : Atom × Label => φ p.1 p.2)
      (fun p => hφ p.1 p.2)
  let g := cutRepresentative μ φ hφ z
  have hmem : g ∈ columnSpan Φ := by
    change (∑ a, columnProjection (cutColumns μ φ hφ a) z) ∈ columnSpan Φ
    apply Submodule.sum_mem
    intro a _
    obtain ⟨c, hc⟩ := projection_repr (cutColumns μ φ hφ a) z
    rw [← hc]
    apply Submodule.sum_mem
    intro i _
    exact (columnSpan Φ).smul_mem (c i)
      (Submodule.subset_span (Set.mem_range_self (a,i)))
  have hm : ∀ p, inner ℂ g (Φ p) = inner ℂ z (Φ p) := by
    intro p
    exact cut_moment μ A φ hφ hd hs z p.1 p.2
  have hproj := refit_eq_of_moments Φ g z hm
  have hg : columnProjection Φ g = g := by
    -- Both vectors lie in the span, with equal moments against it.
    let w := columnProjection Φ g - g
    have hw : w ∈ columnSpan Φ := (columnSpan Φ).sub_mem
      ((columnSpan Φ).starProjection_apply_mem g) hmem
    have hz : inner ℂ w w = 0 := by
      change inner ℂ (columnProjection Φ g - g) w = 0
      rw [inner_sub_left, projection_moment Φ g w hw, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  exact hproj.symm.trans hg

/-- Construct the masked, spatially restricted column family used by the
paper. -/
def maskedColumns [DecidableEq Label] (cell : ℕ → Atom → Set Ω)
    (mask : ℕ → ℕ → Atom → Finset Label) (Φ : Label → Ω → H) :
    ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label) :=
  fun n l a i x => if i ∈ mask n l a then (cell n a).indicator (Φ i) x else 0

theorem masked_column_refinement [DecidableEq Atom] [DecidableEq Label]
    (μ : Measure Ω) (cell : ℕ → Atom → Set Ω)
    (mask : ℕ → ℕ → Atom → Finset Label) (Φ : Label → Ω → H)
    (parent : ℕ → Atom → Atom)
    (hpartition : ∀ n x, ∃! a, x ∈ cell n a)
    (hparent : ∀ n a, cell (n+1) a ⊆ cell n (parent n a))
    (hinherit : ∀ n l a, mask n l (parent n a) ⊆ mask (n+1) l a) :
    OneStepRefinement μ (maskedColumns cell mask Φ) := by
  classical
  intro n l a i
  let c : Atom × Label → ℂ := fun p =>
    if i ∈ mask n l a ∧ parent n p.1 = a ∧ p.2 = i then 1 else 0
  refine ⟨c, Filter.Eventually.of_forall ?_⟩
  intro x
  obtain ⟨b,hb,hu⟩ := hpartition (n+1) x
  have hp : x ∈ cell n (parent n b) := hparent n b hb
  obtain ⟨a',ha',hua'⟩ := hpartition n x
  have hiff : x ∈ cell n a ↔ parent n b = a := by
    constructor
    · intro ha
      exact (hua' _ hp).trans (hua' _ ha).symm
    · intro he
      simpa [← he] using hp
  rw [Finset.sum_eq_single (b,i)]
  · by_cases hi : i ∈ mask n l a
    · by_cases he : parent n b = a
      · have hf : i ∈ mask (n+1) l b := hinherit n l b (by simpa [he] using hi)
        simp [c, maskedColumns, hi, he, hf, Set.indicator_of_mem hb,
          Set.indicator_of_mem (hiff.mpr he)]
      · simp [c, maskedColumns, hi, he, Set.indicator_of_notMem (fun ha => he (hiff.mp ha))]
    · simp [c, maskedColumns, hi]
  · intro p _ hpne
    by_cases hcase : i ∈ mask n l a ∧ parent n p.1 = a ∧ p.2 = i
    · have hne : p.1 ≠ b := by
        intro h
        exact hpne (Prod.ext h hcase.2.2)
      have hn : x ∉ cell (n+1) p.1 := fun hx => hne (hu _ hx)
      simp [c, hcase, maskedColumns, hn, Set.indicator_of_notMem]
    · simp [c, hcase]
  · simp

/-- Constructed stage projections are nested, without a separately
assumed AE linear-combination identity. -/
theorem masked_stage_span_step [DecidableEq Atom] [DecidableEq Label]
    (μ : Measure Ω) (cell : ℕ → Atom → Set Ω)
    (mask : ℕ → ℕ → Atom → Finset Label) (Φ : Label → Ω → H)
    (parent : ℕ → Atom → Atom)
    (hpartition : ∀ n x, ∃! a, x ∈ cell n a)
    (hparent : ∀ n a, cell (n+1) a ⊆ cell n (parent n a))
    (hinherit : ∀ n l a, mask n l (parent n a) ⊆ mask (n+1) l a)
    (hcol : ∀ n l a i, MemLp (maskedColumns cell mask Φ n l a i) 2 μ)
    (n l : ℕ) :
    anchorStageSpan μ (maskedColumns cell mask Φ) hcol n l ≤
      anchorStageSpan μ (maskedColumns cell mask Φ) hcol (n+1) l :=
  anchor_stage_span_step μ _ hcol
    (masked_column_refinement μ cell mask Φ parent hpartition hparent hinherit) n l

end TrilinearHilbert

end

/-!
# Compression maximal

Lemma 3.4, p.10: maximal inequality for finite weighted refining
partitions. The proof uses running maxima rather than a distribution-function integral.

## Main declarations

* Definitions: `runningMax`, `cellAverage`.
* Results: `max_square_step`, `max_adapted`, `weighted_cell_moment`, `compression_maximal_weighted_maximal_L2`, `average_moment`, `weighted_maximal_L2`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

variable {Ω C : Type*} [Fintype Ω] [Fintype C]

def runningMax (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, x => max (runningMax a n x) (a n x)

theorem max_nonneg (a : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ runningMax a n x := by
  induction n with
  | zero => simp [runningMax]
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- The square increment of a running maximum is bounded by twice the
current value times the (nonnegative) maximum increment. -/
theorem max_square_step (u b : ℝ) (hu : 0 ≤ u) :
    (max u b)^2-u^2 ≤ 2*b*(max u b-u) := by
  rcases le_total b u with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]; nlinarith [sq_nonneg (b-u)]

/-- Running maxima through level n are constant on every finer cell. -/
theorem max_adapted (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (n j : ℕ) (hn : n ≤ j+1) (x y : Ω) (he : cell j x = cell j y) :
    runningMax (fun i t => avg i (cell i t)) n x =
    runningMax (fun i t => avg i (cell i t)) n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runningMax]
    rw [ih (by omega), href n j (by omega) x y he]

/-- Finite cellwise moment identities imply the identity with every test
constant on those cells. No bound on the number of cells is involved. -/
theorem weighted_cell_moment [DecidableEq C]
    (cell : Ω → C) (w f a b : Ω → ℝ)
    (hm : ∀ c : C,
      (∑ x, if cell x = c then w x*a x else 0) =
      ∑ x, if cell x = c then w x*f x else 0)
    (hb : ∀ x y, cell x = cell y → b x = b y) :
    (∑ x, w x*a x*b x) = ∑ x, w x*f x*b x := by
  classical
  let t : C → ℝ := fun c => if h : ∃ x, cell x = c then b (Classical.choose h) else 0
  have ht (x : Ω) : t (cell x) = b x := by
    unfold t
    rw [dif_pos (show ∃ y, cell y = cell x from ⟨x,rfl⟩)]
    exact hb _ x (Classical.choose_spec (show ∃ y, cell y = cell x from ⟨x,rfl⟩))
  have expand (g : Ω → ℝ) :
      (∑ x, w x*g x*b x) = ∑ c : C, (∑ x, if cell x = c then w x*g x else 0)*t c := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [ite_mul, ht]
  rw [expand a, expand f]
  exact Finset.sum_congr rfl (fun c _ => by rw [hm c])

/-- L² maximal inequality from the exact finite conditional-average moment
identities. The weight can be zero at individual points. -/
theorem compression_maximal_weighted_maximal_L2 [DecidableEq C]
    (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ) (w f : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ n c, (∑ x, if cell n x = c then w x*avg n c else 0) =
      ∑ x, if cell n x = c then w x*f x else 0)
    (N : ℕ) :
    (∑ x, w x*(runningMax (fun n x => avg n (cell n x)) N x)^2) ≤
      4*(∑ x, w x*(f x)^2) := by
  classical
  let a : ℕ → Ω → ℝ := fun n x => avg n (cell n x)
  let M : ℕ → Ω → ℝ := runningMax a
  have main (n : ℕ) : (∑ x, w x*(M n x)^2) ≤ 2*(∑ x, w x*f x*M n x) := by
    induction n with
    | zero => simp [M, runningMax]
    | succ n ih =>
      let b : Ω → ℝ := fun x => M (n+1) x-M n x
      have hba (x y : Ω) (he : cell n x = cell n y) : b x = b y := by
        dsimp [b,M,a]
        rw [max_adapted cell avg href (n+1) n (by omega) x y he,
            max_adapted cell avg href n n (by omega) x y he]
      have hma : ∀ c, (∑ x, if cell n x = c then w x*a n x else 0) =
          ∑ x, if cell n x = c then w x*f x else 0 := by
        intro c
        calc
          _ = ∑ x, if cell n x = c then w x*avg n c else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : cell n x = c <;> simp [h,a]
          _ = _ := hm n c
      have he := weighted_cell_moment (cell n) w f (a n) b hma hba
      have hs : (∑ x, w x*(M (n+1) x)^2) ≤
          ∑ x, (w x*(M n x)^2+2*(w x*a n x*b x)) := by
        apply Finset.sum_le_sum
        intro x _
        have h := max_square_step (M n x) (a n x) (max_nonneg a n x)
        change (M (n+1) x)^2-(M n x)^2 ≤ 2*a n x*b x at h
        nlinarith [mul_le_mul_of_nonneg_left h (hw x)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      rw [he] at hs
      have hsplit : (∑ x, w x*f x*M (n+1) x) =
          (∑ x, w x*f x*M n x)+(∑ x, w x*f x*b x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by dsimp [b]; ring)
      rw [hsplit]
      linarith
  have hpoint : (∑ x, 2*(w x*f x*M N x)) ≤
      ∑ x, (w x*(M N x)^2/2+2*(w x*(f x)^2)) := by
    apply Finset.sum_le_sum
    intro x _
    have h : 0 ≤ (M N x-2*f x)^2 := sq_nonneg _
    nlinarith [mul_nonneg (hw x) h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hpoint
  have h := main N
  change (∑ x, w x*(M N x)^2) ≤ 4*(∑ x, w x*(f x)^2)
  linarith

/-- The normalized weighted cell average (zero on zero-mass cells). -/
noncomputable def cellAverage [DecidableEq C] (cell : ℕ → Ω → C)
    (w f : Ω → ℝ) (n : ℕ) (c : C) : ℝ :=
  (∑ x, if cell n x = c then w x*f x else 0) /
    (∑ x, if cell n x = c then w x else 0)

/-- The cellwise moment identities are proved for the average,
including zero-mass cells. -/
theorem average_moment [DecidableEq C] (cell : ℕ → Ω → C)
    (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (n : ℕ) (c : C) :
    (∑ x, if cell n x = c then w x*cellAverage cell w f n c else 0) =
    ∑ x, if cell n x = c then w x*f x else 0 := by
  classical
  let mass : ℝ := ∑ x, if cell n x = c then w x else 0
  let moment : ℝ := ∑ x, if cell n x = c then w x*f x else 0
  have hfactor : (∑ x, if cell n x = c then w x*cellAverage cell w f n c else 0) =
      mass*cellAverage cell w f n c := by
    dsimp [mass]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : cell n x = c <;> simp [hx]
  rw [hfactor]
  change mass*(moment/mass) = moment
  by_cases hm : mass = 0
  · have hz (x : Ω) (hx : cell n x = c) : w x = 0 := by
      have hle : (if cell n x = c then w x else 0) ≤ mass :=
        Finset.single_le_sum (f := fun y => if cell n y = c then w y else 0)
          (fun y _ => by
            show (0:ℝ) ≤ if cell n y = c then w y else 0
            split_ifs <;> first | exact hw y | exact le_rfl) (Finset.mem_univ x)
      rw [if_pos hx, hm] at hle
      exact le_antisymm hle (hw x)
    have hmom : moment = 0 := by
      dsimp [moment]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : cell n x = c
      · simp [hx, hz x hx]
      · simp [hx]
    simp [hmom]
  · field_simp [hm]

/-- Unconditional finite weighted maximal estimate for the normalized
cell-average construction. No martingale identity is assumed. -/
theorem weighted_maximal_L2 [DecidableEq C]
    (cell : ℕ → Ω → C) (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (N : ℕ) :
    (∑ x, w x*(runningMax (fun n x => cellAverage cell w f n (cell n x)) N x)^2) ≤
      4*(∑ x, w x*(f x)^2) :=
  compression_maximal_weighted_maximal_L2 cell (cellAverage cell w f) w f hw href
    (average_moment cell w f hw) N

end TrilinearHilbert

/-!
# Measured maximal

Continuous finite-depth maximal estimate (Lemma 3.4, p.10). The final measurable partition is represented by a
finite-valued cell map. The running
maximum on a coarser partition is exactly a function on these terminal
atoms. No approximation of the input by point samples is used.

## Main declarations

* Definitions: `leafMean`, `measuredMax`.
* Results: `integral_cell_constant`, `weighted_jensen`, `measured_maximal_L2`, `coarse_integral`, `coarse_average`, `running_max_ge`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section Measure
variable {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]

/-- Integration over a finite measurable partition given by its cell map. -/
theorem measured_maximal_integral_partition (μ : Measure Ω) (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ q, ∫ x in {x | cell x = q}, f x ∂μ := by
  classical
  have he : (fun x => f x) = fun x => ∑ q, ({y | cell y = q} : Set Ω).indicator f x := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · simp
    · intro q _ hq
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hq) _
    · simp
  calc
    _ = ∫ x, ∑ q, ({y | cell y = q} : Set Ω).indicator f x ∂μ := by rw [← he]
    _ = ∑ q, ∫ x, ({y | cell y = q} : Set Ω).indicator f x ∂μ :=
      integral_finsetSum _ (fun q _ => hf.indicator (hm q))
    _ = _ := Finset.sum_congr rfl (fun q _ => integral_indicator (hm q))

/-- Exact integral of a finite cell-constant function. -/
theorem integral_cell_constant (μ : Measure Ω) [IsFiniteMeasure μ]
    (cell : Ω → Q) (hm : ∀ q, MeasurableSet {x | cell x = q}) (b : Q → ℝ) :
    (∫ x, b (cell x) ∂μ) = ∑ q, (μ {x | cell x = q}).toReal*b q := by
  classical
  have he : (fun x => b (cell x)) =
      fun x => ∑ q, ({y | cell y = q} : Set Ω).indicator (fun _ => b q) x := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · simp
    · intro q _ hq
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hq) _
    · simp
  rw [he, integral_finsetSum _ (fun q _ => (integrable_const (b q)).indicator (hm q))]
  apply Finset.sum_congr rfl
  intro q _
  rw [integral_indicator (hm q), integral_const]
  simp [Measure.real, smul_eq_mul]

/-- Jensen for an unnormalized finite measure, including the zero-mass case. -/
theorem weighted_jensen (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ) :
    (μ Set.univ).toReal * ((∫ x, f x ∂μ)/(μ Set.univ).toReal)^2 ≤
      ∫ x, (f x)^2 ∂μ := by
  let w := (μ Set.univ).toReal
  let b := (∫ x, f x ∂μ)/w
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  by_cases h : w = 0
  · change w*b^2 ≤ _
    rw [h, zero_mul]
    exact integral_nonneg (fun x => sq_nonneg (f x))
  · have hnon : 0 ≤ ∫ x, (f x)^2-2*b*f x+b^2 ∂μ :=
      integral_nonneg (fun x => by
        change 0 ≤ (f x)^2-2*b*f x+b^2
        nlinarith [sq_nonneg (f x-b)])
    have i1 : Integrable (fun x => 2*b*f x) μ := hf.const_mul (2*b)
    have i2 : Integrable (fun x => (f x)^2-2*b*f x) μ := hs.sub i1
    rw [integral_add i2 (integrable_const (b^2)),
      integral_sub hs i1, integral_const_mul, integral_const] at hnon
    simp only [Measure.real, smul_eq_mul] at hnon
    change 0 ≤ (∫ x, (f x)^2 ∂μ)-2*b*(∫ x, f x ∂μ)+w*b^2 at hnon
    have he : w*b = ∫ x, f x ∂μ := by dsimp [b]; field_simp [h]
    rw [← he] at hnon
    change w*b^2 ≤ _
    linarith only [hnon, show (2*b*(w*b):ℝ) = 2*(w*b^2) by ring]

/-- Terminal means computed from Lebesgue/Bochner integrals (real scalar
input, in particular f = ‖z‖). -/
def leafMean (μ : Measure Ω) (cell : Ω → Q) (f : Ω → ℝ) (q : Q) : ℝ :=
  (∫ x in {x | cell x = q}, f x ∂μ)/(μ {x | cell x = q}).toReal

/-- Finite-depth running maximal function on a measurable tree. `ancestor n q` identifies the level-n ancestor of
terminal atom q. -/
def measuredMax {C : Type*} [DecidableEq C] (μ : Measure Ω)
    (cell : Ω → Q) (ancestor : ℕ → Q → C) (f : Ω → ℝ) (N : ℕ) (x : Ω) : ℝ :=
  runningMax (fun n q => cellAverage ancestor
    (fun q => (μ {y | cell y = q}).toReal) (leafMean μ cell f) n (ancestor n q)) N (cell x)

/-- The continuous finite-depth L² maximal estimate, with exact squared
constant four. No maximal-function inequality is assumed. -/
theorem measured_maximal_L2 {C : Type*} [Fintype C] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (f : Ω → ℝ) (hf : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ) (N : ℕ) :
    (∫ x, (measuredMax μ cell ancestor f N x)^2 ∂μ) ≤ 4*(∫ x, (f x)^2 ∂μ) := by
  let w : Q → ℝ := fun q => (μ {x | cell x = q}).toReal
  let b := leafMean μ cell f
  let M := runningMax (fun n q => cellAverage ancestor w b n (ancestor n q)) N
  have hJ : (∑ q, w q*(b q)^2) ≤ ∫ x, (f x)^2 ∂μ := by
    rw [measured_maximal_integral_partition μ cell hm _ hs]
    apply Finset.sum_le_sum
    intro q _
    have hj := weighted_jensen (μ.restrict {x | cell x = q}) f
      hf.integrableOn hs.integrableOn
    simpa [w,b,leafMean, Measure.restrict_apply MeasurableSet.univ] using hj
  have hM := weighted_maximal_L2 ancestor w b
    (fun _ => ENNReal.toReal_nonneg) href N
  change (∑ q, w q*(M q)^2) ≤ 4*(∑ q, w q*(b q)^2) at hM
  change (∫ x, (M (cell x))^2 ∂μ) ≤ _
  rw [integral_cell_constant μ cell hm (fun q => (M q)^2)]
  exact hM.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))

/-- The integral on a coarse cell is the sum over its terminal
atoms. This identifies the finite weighted representation with the
continuous spatial averages. -/
theorem coarse_integral {C : Type*} [DecidableEq C]
    (μ : Measure Ω) (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (parent : Q → C) (c : C) (f : Ω → ℝ) (hf : Integrable f μ)
    (hc : MeasurableSet {x | parent (cell x) = c}) :
    (∫ x in {x | parent (cell x) = c}, f x ∂μ) =
      ∑ q, if parent q = c then (∫ x in {x | cell x = q}, f x ∂μ) else 0 := by
  classical
  let A : Set Ω := {x | parent (cell x) = c}
  have he : A.indicator f = fun x => ∑ q,
      if parent q = c then ({y | cell y = q} : Set Ω).indicator f x else 0 := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · by_cases h : parent (cell x) = c <;> simp [A,h]
    · intro q _ hq
      by_cases h : parent q = c
      · rw [if_pos h, Set.indicator_of_notMem]
        exact fun hx => hq (by simpa [eq_comm] using hx)
      · simp [h]
    · simp
  rw [← integral_indicator hc]
  change (∫ x, A.indicator f x ∂μ) = _
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    by_cases h : parent q = c
    · simp only [h, if_true]
      exact integral_indicator (hm q)
    · simp [h]
  · intro q _
    by_cases h : parent q = c
    · simpa [h] using hf.indicator (hm q)
    · simp [h]

/-- For positive-length terminal atoms, weighted ancestor means are
exactly the normalized integral on the ancestor. -/
theorem coarse_average {C : Type*} [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (hpos : ∀ q, 0 < (μ {x | cell x = q}).toReal)
    (ancestor : ℕ → Q → C) (n : ℕ) (c : C) (f : Ω → ℝ)
    (hf : Integrable f μ) (hc : MeasurableSet {x | ancestor n (cell x) = c}) :
    cellAverage ancestor (fun q => (μ {x | cell x = q}).toReal)
      (leafMean μ cell f) n c =
      (∫ x in {x | ancestor n (cell x) = c}, f x ∂μ) /
        (μ {x | ancestor n (cell x) = c}).toReal := by
  unfold cellAverage
  have hnum : (∑ q, if ancestor n q = c then
      (μ {x | cell x = q}).toReal * leafMean μ cell f q else 0) =
      ∫ x in {x | ancestor n (cell x) = c}, f x ∂μ := by
    rw [coarse_integral μ cell hm (ancestor n) c f hf hc]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : ancestor n q = c
    · simp only [h, if_true, leafMean]
      field_simp [(hpos q).ne'] <;> ring
    · simp [h]
  have hden : (∑ q, if ancestor n q = c then (μ {x | cell x = q}).toReal else 0) =
      (μ {x | ancestor n (cell x) = c}).toReal := by
    have hh := coarse_integral μ cell hm (ancestor n) c (fun _ => (1:ℝ))
      (integrable_const 1) hc
    simpa [integral_const, Measure.real, smul_eq_mul] using hh.symm
  rw [hnum,hden]

/-- Pointwise upper bound for every average included in the running max. -/
theorem running_max_ge (a : ℕ → Q → ℝ) (n j : ℕ) (hj : j < n) (q : Q) :
    a j q ≤ runningMax a n q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [runningMax]
    by_cases h : j = n
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

end Measure
end TrilinearHilbert

end

/-!
# `L2` moment assembly

Lemma 3.4: Hilbert-space local refits and L² assembly.

## Main declarations

* Results: `glue_cut_moments`, `L2_cut_moment`, `refit_energy_complex`, `glue_cut_energy`, `construct_refit`, `construct_L2_refits`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Glue orthogonal residuals to preserve a global moment. The local test
vectors are restrictions of the old column to the cut atoms. -/
theorem glue_cut_moments {Q X : Type*} [Fintype Q]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (g z φ : Q → X)
    (hlocal : ∀ q, inner ℂ (g q) (φ q) = inner ℂ (z q) (φ q))
    (hoff : ∀ q r, q ≠ r → inner ℂ (g q) (φ r) = 0 ∧ inner ℂ (z q) (φ r) = 0) :
    inner ℂ (∑ q, g q) (∑ q, φ q) = inner ℂ (∑ q, z q) (∑ q, φ q) := by
  classical
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  by_cases he : q = r
  · subst r; exact hlocal q
  · rw [(hoff r q (Ne.symm he)).1, (hoff r q (Ne.symm he)).2]

theorem L2_cut_moment {Ω Q H : Type*} [MeasurableSpace Ω] [Fintype Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (g z φ : Q → Lp H 2 μ)
    (hlocal : ∀ q, inner ℂ (g q) (φ q) = inner ℂ (z q) (φ q))
    (hoff : ∀ q r, q ≠ r → inner ℂ (g q) (φ r) = 0 ∧ inner ℂ (z q) (φ r) = 0) :
    inner ℂ (∑ q, g q) (∑ q, φ q) = inner ℂ (∑ q, z q) (∑ q, φ q) :=
  glue_cut_moments g z φ hlocal hoff

/-- Given a refit in a subspace whose residual is orthogonal to that
subspace, its coefficient-free energy identity follows. -/
theorem refit_energy_complex {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (V : Submodule ℂ X) (z g : X)
    (hg : g ∈ V) (horth : ∀ φ ∈ V, inner ℂ (z-g) φ = 0) :
    inner ℂ z g = inner ℂ g g := by
  have h := horth g hg
  rw [inner_sub_left, sub_eq_zero] at h
  exact h

/-- Patch energy identity and orthogonality across all cut atoms. -/
theorem glue_cut_energy {Q X : Type*} [Fintype Q]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (g z : Q → X)
    (hlocal : ∀ q, inner ℂ (g q) (g q) = inner ℂ (z q) (g q))
    (hoff : ∀ q r, q ≠ r → inner ℂ (g q) (g r) = 0 ∧ inner ℂ (z q) (g r) = 0) :
    inner ℂ (∑ q, g q) (∑ q, g q) = inner ℂ (∑ q, z q) (∑ q, g q) :=
  glue_cut_moments g z g hlocal hoff

/-- Construct a cut-cell refit with Mathlib's orthogonal projection
onto the local subspace. No residual-orthogonality premise is needed. -/
theorem construct_refit {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (V : Submodule ℂ X) [V.HasOrthogonalProjection] (z : X) :
    ∃ g ∈ V, ∀ φ ∈ V, inner ℂ g φ = inner ℂ z φ := by
  refine ⟨V.starProjection z, V.starProjection_apply_mem z, ?_⟩
  intro φ hφ
  have h := Submodule.starProjection_inner_eq_zero (K := V) z φ hφ
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- L² local refits assembled by finite sums. Identifying these conditions for the concrete dyadic cuts
and proving pointwise bounds are the remaining compression steps. -/
theorem construct_L2_refits {Ω Q H : Type*} [MeasurableSpace Ω] [Fintype Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (V : Q → Submodule ℂ (Lp H 2 μ))
    [∀ q, (V q).HasOrthogonalProjection] (z φ : Q → Lp H 2 μ)
    (hφ : ∀ q, φ q ∈ V q)
    (hoff : ∀ q r, q ≠ r → ∀ g ∈ V q, inner ℂ g (φ r) = 0)
    (hzoff : ∀ q r, q ≠ r → inner ℂ (z q) (φ r) = 0) :
    ∃ g : Q → Lp H 2 μ, (∀ q, g q ∈ V q) ∧
      inner ℂ (∑ q, g q) (∑ q, φ q) = inner ℂ (∑ q, z q) (∑ q, φ q) := by
  choose g hg hm using fun q => construct_refit (V q) (z q)
  refine ⟨g, hg, L2_cut_moment μ g z φ (fun q => hm q (φ q) (hφ q)) ?_⟩
  intro q r hne
  exact ⟨hoff q r hne (g q) (hg q), hzoff q r hne⟩

end TrilinearHilbert
