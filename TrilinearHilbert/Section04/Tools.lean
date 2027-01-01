/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Compat
import TrilinearHilbert.Section03.Lemma3_4
import TrilinearHilbert.Section05.Summation

/-!
# General tools for Section 4

## Contents

1. Returns
2. Ball packing
3. Lemma 4.3: iterated translations
4. Integral
5. Subspace
6. Short block resonance
7. Lemma 4.3: algebra of the returns
8. Rational height bounds
9. Rational Cramer bridge
10. Cramer numerators
11. Progression separation algebra
12. Detection extraction
13. `L1` duality
14. Oscillatory pre graph
15. Oscillatory integral
16. Lemma 3.5: integer relations and dominant evaluations
17. Height bounded relation
-/

/-!
# Returns

Lemma 4.3, p.17: exact antisymmetrization and the integer obstruction.

## Main declarations

* Definitions: `returnPair`.
* Results: `returns_return_antisymmetry`, `integral_skew_zero`, `return_energy_obstruction`, `return_pair_skew`, `short_return_skew_zero`, `returns_small_pair`.
-/

namespace TrilinearHilbert

theorem returns_return_antisymmetry {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (m m' d d' : E) (q : ℝ) :
    let A := fun u v => C u v - C v u
    (q + C (m'+d') (m+d) - A (m'+d') m) -
      (q + C (m+d) (m'+d') - A (m+d) m') = A d' d - A m' m := by
  dsimp
  simp only [map_add, LinearMap.add_apply]
  ring

/-- Once the two return pairings and the small-return skew pairing are
small enough, the integral lattice skew pairing vanishes exactly. -/
theorem integral_skew_zero (p q e : ℝ) (z : ℤ)
    (hid : p-q = e-(z : ℝ))
    (hp : |p| ≤ 1/4) (hq : |q| ≤ 1/4) (he : |e| ≤ 1/4) : z = 0 := by
  have hz : |(z : ℝ)| ≤ 3/4 := by
    rw [abs_le] at hp hq he ⊢
    constructor <;> linarith
  by_contra hn
  have h1 : (1 : ℤ) ≤ |z| := by
    have hpos : 0 < |z| := abs_pos.mpr hn
    omega
  have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h1
  linarith

/-- Finite Plancherel packing obstruction. -/
theorem return_energy_obstruction (n : ℕ) (E c : ℝ)
    (energy : ℕ → ℝ) (hlower : ∀ j < n, c ≤ energy j)
    (hupper : (∑ j ∈ Finset.range n, energy j) ≤ E) : (n : ℝ)*c ≤ E := by
  calc
    (n : ℝ)*c = ∑ j ∈ Finset.range n, c := by simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range n, energy j := Finset.sum_le_sum
      (fun j hj => hlower j (Finset.mem_range.mp hj))
    _ ≤ E := hupper

end TrilinearHilbert

namespace TrilinearHilbert

/-!
Connect the short-return pairing to isotropy. The
quantitative Fourier return norm and lattice integrality remain visible.
-/

/-- Evaluation of the frequency increment Ω(h,m) at z, in the exact
bilinear convention of Lemma 4.3. -/
def returnPair {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (z h : X) (m : E) : ℝ :=
  2*B z h + C (V z) (V h) - (C (V z) m - C m (V z))

/-- Antisymmetrization with horizontal returns Vh=m+d. -/
theorem return_pair_skew {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (h h' : X) (m m' d d' : E)
    (hv : V h = m+d) (hv' : V h' = m'+d') (hs : B h' h = B h h') :
    returnPair C B V h' h m - returnPair C B V h h' m' =
      (C d' d - C d d') - (C m' m - C m m') := by
  unfold returnPair
  rw [hv,hv',hs]
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The three 1/4 estimates follow in the paper from the short-return
threshold, the Fourier bound and the norm of the skew form. -/
theorem short_return_skew_zero {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (h h' : X) (m m' d d' : E)
    (hv : V h = m+d) (hv' : V h' = m'+d') (hs : B h' h = B h h')
    (z : ℤ) (hz : C m' m - C m m' = (z:ℝ))
    (hp : |returnPair C B V h' h m| ≤ 1/4)
    (hq : |returnPair C B V h h' m'| ≤ 1/4)
    (he : |C d' d - C d d'| ≤ 1/4) : C m' m - C m m' = 0 := by
  have hid := return_pair_skew C B V h h' m m' d d' hv hv' hs
  rw [hz] at hid
  have hz0 := integral_skew_zero _ _ _ z hid hp hq he
  simp [hz,hz0]

/-- A norm bound on a return functional gives the two short-return
pairing estimates directly, with no bound on V. -/
theorem returns_small_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) (x : X) (hL : ‖L‖ ≤ 1) (hx : ‖x‖ ≤ 1/4) :
    |L x| ≤ 1/4 := by
  calc
    |L x| = ‖L x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    _ ≤ 1/4 := by simpa using hx

end TrilinearHilbert

/-!
# Ball packing

Lemma 4.3, pages 16–17: measure integration of disjoint
Fourier balls, and the small-return contradiction.

## Main declarations

* Results: `shift_sample`, `ball_lower`, `progression_separated`, `disjoint_energy`, `ball_packing_return_bound`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- A unimodular translation error transfers the lower bound at the
original Fourier sample to the shifted sample. -/
theorem shift_sample (z w u : ℂ) (δ e : ℝ)
    (hu : ‖u‖ = 1) (hz : 3*δ/4 ≤ ‖z‖)
    (herr : ‖z-u*w‖ ≤ e) (he : e ≤ δ/4) : δ/2 ≤ ‖w‖ := by
  have h := norm_add_le (z-u*w) (u*w)
  rw [sub_add_cancel, norm_mul, hu, one_mul] at h
  linarith

/-- Norm Lipschitz control extends each Fourier sample to an entire ball. -/
theorem ball_lower {E : Type*} [MetricSpace E] (F : E → ℂ)
    (c x : E) (D δ ρ : ℝ) (hD : 0 ≤ D)
    (hLip : ∀ a b, ‖F a-F b‖ ≤ D*dist a b)
    (hc : δ/2 ≤ ‖F c‖) (hx : dist c x ≤ ρ) (hr : D*ρ ≤ δ/6) :
    δ/3 ≤ ‖F x‖ := by
  have h := norm_add_le (F c-F x) (F x)
  rw [sub_add_cancel] at h
  have hm := mul_le_mul_of_nonneg_left hx hD
  linarith [hLip c x]

/-- A separated arithmetic progression has disjoint closed balls. -/
theorem progression_separated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x ω : E) (i j : ℕ) (hij : i ≠ j)
    (hω : 1 ≤ ‖ω‖) :
    1 ≤ dist (x-(i:ℝ) • ω) (x-(j:ℝ) • ω) := by
  have he : (x-(i:ℝ) • ω)-(x-(j:ℝ) • ω) = ((j:ℝ)-(i:ℝ)) • ω := by
    rw [sub_smul]
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
  have ha : 1 ≤ |(j:ℝ)-(i:ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hn : i+1 ≤ j := by omega
      have hr : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hn : j+1 ≤ i := by omega
      have hr : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith)]
      linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hω)]

/-- Integrated finite packing: the mass of a constant lower bound on
pairwise disjoint measurable sets is at most the total squared energy. Using a real integral requires the
stated integrability hypotheses. -/
theorem disjoint_energy {X : Type*} [MeasurableSpace X]
    {I : Type*} (μ : Measure X) (s : Finset I) (B : I → Set X)
    (g : X → ℝ) (a : ℝ) (ha : 0 ≤ a) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hm : ∀ i ∈ s, MeasurableSet (B i))
    (hi : ∀ i ∈ s, Integrable ((B i).indicator (fun _ : X => a)) μ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hl : ∀ i ∈ s, ∀ x ∈ B i, a ≤ g x) :
    (∑ i ∈ s, a*(μ (B i)).toReal) ≤ ∫ x, g x ∂μ := by
  classical
  let f : I → X → ℝ := fun i => (B i).indicator (fun _ : X => a)
  have hp (x : X) : (∑ i ∈ s, f i x) ≤ g x := by
    by_cases h : ∃ i ∈ s, x ∈ B i
    · obtain ⟨i, his, hxi⟩ := h
      have hs : (∑ j ∈ s, f j x) = f i x := by
        apply Finset.sum_eq_single i
        · intro j hjs hji
          have hn : x ∉ B j := fun hxj =>
            (Set.disjoint_left.mp (hd j hjs i his hji)) hxj hxi
          simp [f, Set.indicator_of_notMem hn]
        · intro hn
          exact (hn his).elim
      rw [hs]
      simpa [f, Set.indicator_of_mem hxi] using hl i his x hxi
    · have hs : (∑ j ∈ s, f j x) = 0 := by
        apply Finset.sum_eq_zero
        intro j hjs
        have hn : x ∉ B j := fun hxj => h ⟨j,hjs,hxj⟩
        simp [f, Set.indicator_of_notMem hn]
      rw [hs]
      exact hg0 x
  have hf : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
    integrable_finsetSum _ (fun i hi' => hi i hi')
  have he := integral_mono hf hg hp
  rw [integral_finsetSum _ (fun i hi' => hi i hi')] at he
  calc
    _ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i his
      dsimp [f]
      rw [integral_indicator (hm i his), integral_const]
      simp [Measure.real, smul_eq_mul, mul_comm]
    _ ≤ _ := he

/-- The return increment must have norm < 1 once the sample,
Lipschitz, ball measure and Plancherel energy bounds are supplied. No pre-assumed scalar row energy budget is
needed. -/
theorem ball_packing_return_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (F : E → ℂ) (x ω : E) (M : ℕ)
    (D δ ρ v energy : ℝ) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hρ : 2*ρ < 1) (hsmall : D*ρ ≤ δ/6)
    (hLip : ∀ a b, ‖F a-F b‖ ≤ D*dist a b)
    (hsample : ∀ j < M, δ/2 ≤ ‖F (x-(j:ℝ) • ω)‖)
    (hvolume : ∀ j < M, v ≤ (μ (Metric.closedBall (x-(j:ℝ) • ω) ρ)).toReal)
    (hconst : ∀ j < M, Integrable ((Metric.closedBall (x-(j:ℝ) • ω) ρ).indicator
      (fun _ : E => (δ/3)^2)) μ)
    (hi : Integrable (fun z => ‖F z‖^2) μ)
    (he : (∫ z, ‖F z‖^2 ∂μ) ≤ energy)
    (hcontr : energy < (M:ℝ)*((δ/3)^2*v)) : ‖ω‖ < 1 := by
  by_contra hn
  have hω : 1 ≤ ‖ω‖ := le_of_not_gt hn
  let c : ℕ → E := fun j => x-(j:ℝ) • ω
  let B : ℕ → Set E := fun j => Metric.closedBall (c j) ρ
  have hd : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
      i ≠ j → Disjoint (B i) (B j) := by
    intro i hi' j hj' hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hi'' : dist z (c i) ≤ ρ := hz
    have hj'' : dist z (c j) ≤ ρ := hz'
    have ht := dist_triangle (c i) z (c j)
    rw [dist_comm (c i) z] at ht
    have hs : 1 ≤ dist (c i) (c j) := progression_separated x ω i j hij hω
    linarith
  have hl : ∀ i ∈ Finset.range M, ∀ z ∈ B i, (δ/3)^2 ≤ ‖F z‖^2 := by
    intro i his z hz
    have hdist : dist z (c i) ≤ ρ := hz
    have hdist' : dist (c i) z ≤ ρ := by simpa only [dist_comm] using hdist
    have hs := ball_lower F (c i) z D δ ρ hD hLip
      (hsample i (Finset.mem_range.mp his)) hdist' hsmall
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ ‖F z‖+δ/3 by positivity)]
  have hp := disjoint_energy μ (Finset.range M) B (fun z => ‖F z‖^2)
    ((δ/3)^2) (sq_nonneg _) hi (fun z => sq_nonneg _)
    (fun _ _ => by
      first | exact Metric.isClosed_closedBall.measurableSet | exact isClosed_closedBall.measurableSet)
    (fun j hj => hconst j (Finset.mem_range.mp hj)) hd hl
  have hsum : (M:ℝ)*((δ/3)^2*v) ≤ ∑ i ∈ Finset.range M, (δ/3)^2*(μ (B i)).toReal := by
    calc
      _ = ∑ _i ∈ Finset.range M, (δ/3)^2*v := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i his =>
        mul_le_mul_of_nonneg_left (hvolume i (Finset.mem_range.mp his)) (sq_nonneg _)
  exact (not_lt_of_ge ((hsum.trans hp).trans he)) hcontr

end TrilinearHilbert

/-!
# Lemma 4.3: iterated translations

Repeated use of the translation identity, with the sum of the errors.

## Main declarations

* Results: `iterated_sample_lower_bound`, `return_bound_from_iterated_samples`.
-/

namespace TrilinearHilbert

/-- Propagate a large initial Fourier sample through M approximate
unimodular translations. -/
theorem iterated_sample_lower_bound
    (F : ℕ → ℂ) (M : ℕ) (δ e : ℝ)
    (hδ : 0 < δ) (he : 0 ≤ e)
    (hinit : 3*δ/4 ≤ ‖F 0‖)
    (hstep : ∀ j < M, ∃ u : ℂ,
      ‖u‖ = 1 ∧ ‖F (j+1)-u*F j‖ ≤ e)
    (hbudget : (M:ℝ)*e ≤ δ/4) :
    ∀ j, j ≤ M → δ/2 ≤ ‖F j‖ := by
  have hacc : ∀ j, j ≤ M → ‖F j‖ ≥ ‖F 0‖-(j:ℝ)*e := by
    intro j
    induction j with
    | zero =>
        intro _
        simp
    | succ j ih =>
        intro hj
        have hjlt : j < M := by omega
        obtain ⟨u, hu, herr⟩ := hstep j hjlt
        have herr' : ‖u*F j-F (j+1)‖ ≤ e := by
          simpa [norm_sub_rev] using herr
        have htri := norm_add_le (u*F j-F (j+1)) (F (j+1))
        rw [sub_add_cancel, norm_mul, hu, one_mul] at htri
        have hrec : ‖F (j+1)‖ ≥ ‖F j‖-e := by linarith
        have hprev := ih (by omega)
        have hcast : ((j+1:ℕ):ℝ) = (j:ℝ)+1 := by norm_num
        rw [hcast]
        linarith
  intro j hj
  have haccj := hacc j hj
  have hjM : (j:ℝ) ≤ (M:ℝ) := by exact_mod_cast hj
  have hbudgetj : (j:ℝ)*e ≤ (M:ℝ)*e :=
    mul_le_mul_of_nonneg_right hjM he
  linarith

open MeasureTheory in
/-- The sample propagation lemma discharges the repeated-sample premise
in the Plancherel return obstruction. -/
theorem return_bound_from_iterated_samples
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (F : E → ℂ) (x ω : E) (M : ℕ)
    (D δ ρ v energy e : ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hρ : 2*ρ < 1) (hsmall : D*ρ ≤ δ/6)
    (hLip : ∀ a b, ‖F a-F b‖ ≤ D*dist a b)
    (hinitial : 3*δ/4 ≤ ‖F x‖)
    (hstep : ∀ j < M, ∃ u : ℂ, ‖u‖ = 1 ∧
      ‖F (x-((j+1:ℕ):ℝ) • ω)-u*F (x-(j:ℝ) • ω)‖ ≤ e)
    (hbudget : (M:ℝ)*e ≤ δ/4)
    (hvolume : ∀ j < M,
      v ≤ (μ (Metric.closedBall (x-(j:ℝ) • ω) ρ)).toReal)
    (hconst : ∀ j < M, Integrable
      ((Metric.closedBall (x-(j:ℝ) • ω) ρ).indicator
        (fun _ : E => (δ/3)^2)) μ)
    (hi : Integrable (fun z => ‖F z‖^2) μ)
    (henergy : (∫ z, ‖F z‖^2 ∂μ) ≤ energy)
    (hcontr : energy < (M:ℝ)*((δ/3)^2*v)) :
    ‖ω‖ < 1 := by
  apply ball_packing_return_bound μ F x ω M D δ ρ v energy hδ hD hρ hsmall hLip
    ?_ hvolume hconst hi henergy hcontr
  intro j hj
  let samples : ℕ → ℂ := fun n => F (x-(n:ℝ) • ω)
  have hinit' : 3*δ/4 ≤ ‖samples 0‖ := by simpa [samples] using hinitial
  have hstep' : ∀ n < M, ∃ u : ℂ,
      ‖u‖ = 1 ∧ ‖samples (n+1)-u*samples n‖ ≤ e := by
    intro n hn
    obtain ⟨u, hu, he'⟩ := hstep n hn
    refine ⟨u, hu, ?_⟩
    simpa [samples, Nat.cast_succ] using he'
  have hall := iterated_sample_lower_bound samples M δ e hδ he
    hinit' hstep' hbudget
  exact hall j (Nat.le_of_lt hj)

end TrilinearHilbert

/-!
# Integral

Lemma 4.3, p.17: integrate the pointwise modulation/translation
identity and its error.

## Main declarations

* Definitions: `fourierSample`.
* Results: `integral_modulation_error`, `integrated_sample_propagation`, `fourier_error`, `fourier_lipschitz`.
-/

namespace TrilinearHilbert
open MeasureTheory

theorem integral_modulation_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F G E : X → ℂ) (u : ℂ) (e : ℝ)
    (hG : Integrable G μ) (hE : Integrable E μ)
    (hid : ∀ x, F x = u*G x+E x)
    (he : (∫ x, ‖E x‖ ∂μ) ≤ e) :
    ‖(∫ x, F x ∂μ)-u*(∫ x, G x ∂μ)‖ ≤ e := by
  have hfun : F = fun x => u*G x+E x := funext hid
  rw [hfun, integral_add (hG.const_mul u) hE, integral_const_mul, add_sub_cancel_left]
  exact (norm_integral_le_integral_norm E).trans he

theorem integrated_sample_propagation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → X → ℂ) (E : ℕ → X → ℂ)
    (u : ℕ → ℂ) (M : ℕ) (δ e : ℝ)
    (hδ : 0 < δ) (he : 0 ≤ e)
    (hF : ∀ j ≤ M, Integrable (F j) μ)
    (hE : ∀ j < M, Integrable (E j) μ)
    (hu : ∀ j < M, ‖u j‖ = 1)
    (hid : ∀ j < M, ∀ x, F (j+1) x = u j*F j x+E j x)
    (herror : ∀ j < M, (∫ x, ‖E j x‖ ∂μ) ≤ e)
    (hinit : 3*δ/4 ≤ ‖∫ x, F 0 x ∂μ‖)
    (hbudget : (M:ℝ)*e ≤ δ/4) :
    ∀ j ≤ M, δ/2 ≤ ‖∫ x, F j x ∂μ‖ := by
  apply iterated_sample_lower_bound (fun j => ∫ x, F j x ∂μ) M δ e hδ he hinit ?_ hbudget
  intro j hj
  exact ⟨u j, hu j hj, integral_modulation_error μ (F (j+1)) (F j) (E j)
    (u j) e (hF j hj.le) (hE j hj) (hid j hj) (herror j hj)⟩

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory

/-!
Transfer an L¹ translation error through a Fourier
integral.
-/

/-- Fourier integral with a unit-modulus character. Keeping the
character abstract allows the same lemma for the paper's real coordinates. -/
noncomputable def fourierSample {X E : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℂ) (χ : E → X → ℂ) (ξ : E) : ℂ :=
  ∫ x, F x * χ ξ x ∂μ

theorem fourier_error {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    (F G : X → ℂ) (χ : E → X → ℂ) (ξ : E)
    (hχ : ∀ x, ‖χ ξ x‖ = 1)
    (hF : Integrable (fun x => F x*χ ξ x) μ)
    (hG : Integrable (fun x => G x*χ ξ x) μ)
    (e : ℝ) (he : (∫ x, ‖F x-G x‖ ∂μ) ≤ e) :
    ‖fourierSample μ F χ ξ-fourierSample μ G χ ξ‖ ≤ e := by
  unfold fourierSample
  rw [← integral_sub hF hG]
  calc
    _ ≤ ∫ x, ‖F x*χ ξ x-G x*χ ξ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖F x-G x‖ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simp only [← sub_mul,norm_mul,hχ x,mul_one])
    _ ≤ e := he

/-- A pointwise character-difference bound yields Fourier Lipschitz
control from the first absolute moment. This is the step before the
Fourier-ball packing argument. -/
theorem fourier_lipschitz {X E : Type*} [MeasurableSpace X] [MetricSpace E]
    (μ : Measure X) (F : X → ℂ) (χ : E → X → ℂ) (w : X → ℝ)
    (hw : Integrable (fun x => ‖F x‖*w x) μ)
    (hF : ∀ ξ, Integrable (fun x => F x*χ ξ x) μ)
    (hc : ∀ ξ η x, ‖χ ξ x-χ η x‖ ≤ w x*dist ξ η)
    (D : ℝ) (hD : (∫ x, ‖F x‖*w x ∂μ) ≤ D) :
    ∀ ξ η, ‖fourierSample μ F χ ξ-fourierSample μ F χ η‖ ≤ D*dist ξ η := by
  intro ξ η
  unfold fourierSample
  rw [← integral_sub (hF ξ) (hF η)]
  have hf := ((hF ξ).sub (hF η)).norm
  have hg : Integrable (fun x => (‖F x‖*w x)*dist ξ η) μ := hw.mul_const _
  calc
    _ ≤ ∫ x, ‖F x*χ ξ x-F x*χ η x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (‖F x‖*w x)*dist ξ η ∂μ := by
      apply integral_mono hf hg
      intro x
      change ‖F x*χ ξ x-F x*χ η x‖ ≤ (‖F x‖*w x)*dist ξ η
      rw [← mul_sub,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc ξ η x) (norm_nonneg _)
    _ = (∫ x, ‖F x‖*w x ∂μ)*dist ξ η := by rw [integral_mul_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD dist_nonneg

end TrilinearHilbert

/-!
# Subspace

Algebraic and subspace steps of the Weyl alternative. The
finite short-return directions generate a real isotropic subspace.

## Main declarations

* Definitions: `subspaceSkew`, `effectivePair`.
* Results: `product_to_individual`, `torus_collision`, `torus_bin_residual`, `sample_spacing`, `floor_bin`, `sampled_torus_return`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact chart translation identity, before reducing the integral
lattice term modulo one. No bound on the horizontal oscillation u is
needed for the error term B d (u-n). -/
theorem chart_return_phase (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u n m d : E) :
    B (u+m+d) ((u+m+d)-(n+m))-B u (u-n) =
      B u d+B m u+B d (u-n)-B m n+B m d+B d d := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- Vanishing of a bilinear form on all generating pairs implies
vanishing on the entire span, including a span of unbounded cardinality. -/
theorem isotropic_span (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Set E)
    (h : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, B x y = 0 := by
  intro x hx y hy
  have hygen : ∀ z ∈ S, B z y = 0 := by
    intro z hz
    have hsub : Submodule.span ℝ S ≤ LinearMap.ker (B z) :=
      Submodule.span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (h z hz w hw))
    exact LinearMap.mem_ker.mp (hsub hy)
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun z => B z y
      map_add' := by intro a b; simp [map_add, LinearMap.add_apply]
      map_smul' := by intro c a; simp [map_smul, LinearMap.smul_apply] }
  have hsub : Submodule.span ℝ S ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (hygen z hz))
  exact LinearMap.mem_ker.mp (hsub hx)

/-- The effective quadratic identity (page 18) evaluated on two
arbitrary vectors. C is the full chart bilinear form. -/
theorem effective_quadratic (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fu su fv sv : E) (hff : C fu fv = C fv fu) :
    C (fu+su) (fv+sv) - (C (fu+su) fv - C fv (fu+su)) =
      (C (fu+su) (fv+sv)+C (fv+sv) (fu+su))/2 +
      (C fu sv-C sv fu)/2 + (C fv su-C su fv)/2 +
      (C su sv-C sv su)/2 := by
  simp only [map_add, LinearMap.add_apply]
  rw [hff]
  ring

end
end TrilinearHilbert

namespace TrilinearHilbert

/-! Short-return span and the final effective quadratic step. -/

/-- The skew bilinear form C-Cᵀ. -/
def subspaceSkew {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  C - { toFun := fun x =>
          { toFun := fun y => C y x
            map_add' := by intro a b; simp [map_add, LinearMap.add_apply]
            map_smul' := by intro r a; simp [map_smul, LinearMap.smul_apply] }
        map_add' := by intro a b; ext y; simp [map_add, LinearMap.add_apply]
        map_smul' := by intro r a; ext y; simp [map_smul, LinearMap.smul_apply] }

theorem return_span {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (S : Set E) (h : E → X) (err : E → E)
    (hV : ∀ m ∈ S, V (h m) = m+err m)
    (hB : ∀ x y, B x y = B y x)
    (hint : ∀ m ∈ S, ∀ n ∈ S, ∃ z : ℤ, C n m - C m n = (z:ℝ))
    (hp : ∀ m ∈ S, ∀ n ∈ S, |returnPair C B V (h n) (h m) m| ≤ 1/4)
    (he : ∀ m ∈ S, ∀ n ∈ S, |C (err n) (err m)-C (err m) (err n)| ≤ 1/4) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, C x y = C y x := by
  have hgen : ∀ x ∈ S, ∀ y ∈ S, subspaceSkew C x y = 0 := by
    intro x hx y hy
    obtain ⟨z,hz⟩ := hint y hy x hx
    have hz0 := short_return_skew_zero C B V (h y) (h x) y x (err y) (err x)
      (hV y hy) (hV x hx) (hB _ _) z hz (hp y hy x hx) (hp x hx y hy) (he y hy x hx)
    simpa [subspaceSkew, LinearMap.sub_apply] using hz0
  intro x hx y hy
  have hzero := isotropic_span (subspaceSkew C) S hgen x hx y hy
  exact sub_eq_zero.mp (by simpa [subspaceSkew, LinearMap.sub_apply] using hzero)

/-- Twice the effective ordinary quadratic form in the paper's fast/slow
splitting, evaluated on two vectors. -/
noncomputable def effectivePair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh : E) : ℝ :=
  2*q + (C (fz+sz) (fh+sh)+C (fh+sh) (fz+sz))/2 +
    (C fz sh-C sh fz)/2 + (C fh sz-C sz fh)/2

/-- Exact final identity for the return pairing. The unbounded fast-fast
contribution cancels by isotropy, as does the fast pairing with m-fh. -/
theorem effective_return_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz) :
    2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz)) =
      effectivePair C q fz sz fh sh + (C sz sh-C sh sz)/2 -
        (C sz (m-fh)-C (m-fh) sz) := by
  unfold effectivePair
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hm ⊢
  linarith

/-- The remaining quadratic pairing is controlled by the return bound
and two slow terms; no estimate of the fast horizontal matrix is used. -/
theorem effective_return_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (R S U : ℝ)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R)
    (hS : |(C sz sh-C sh sz)/2| ≤ S)
    (hU : |C sz (m-fh)-C (m-fh) sz| ≤ U) :
    |effectivePair C q fz sz fh sh| ≤ R+S+U := by
  have hid := effective_return_identity C q fz sz fh sh m hff hm
  rw [abs_le] at hR hS hU ⊢
  constructor <;> linarith [hR.1,hR.2,hS.1,hS.2,hU.1,hU.2]

/-- Passing from a sampled coordinate return t e_j to e_j costs at most
M/b when the spacing t≥b/M is available. -/
theorem sample_column_bound (t b M x K : ℝ) (hb : 0 < b) (hM : 0 < M)
    (hK : 0 ≤ K) (ht : b/M ≤ t) (hx : |t*x| ≤ K) : |x| ≤ K*M/b := by
  have ht0 : 0 < t := (div_pos hb hM).trans_le ht
  rw [abs_mul,abs_of_pos ht0] at hx
  have h := (mul_le_mul_of_nonneg_right ht (abs_nonneg x)).trans hx
  have h' : b*|x| ≤ K*M := by
    have he : b/M*|x| = (b*|x|)/M := by ring
    rw [he] at h
    exact (div_le_iff₀ hM).mp h
  apply (le_div_iff₀ hb).mpr
  simpa [mul_comm] using h'

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

/-- The elementary pigeonhole step for the d+1 successive-minimum gaps. The intervals need only be disjoint; no
assumption of distinct minima. -/
theorem empty_minimum_gap (d : ℕ) (lam : Fin d → ℝ)
    (J : Fin (d+1) → Set ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    ∃ i, ∀ j, lam j ∉ J i := by
  classical
  by_contra h
  push_neg at h
  let f : Fin (d+1) → Fin d := fun i => Classical.choose (h i)
  have hf : ∀ i, lam (f i) ∈ J i := fun i => Classical.choose_spec (h i)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hi := hf i
    have hj := hf j
    rw [he] at hi
    exact (Set.disjoint_left.mp (hd i j hn)) hi hj
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

/-- An explicit empty geometric gap as in the proof: adjacent half-open
intervals (b/L^(i+1), b/L^i] are disjoint. -/
theorem geometric_minimum_gap (d : ℕ) (lam : Fin d → ℝ) (b L : ℝ)
    (hb : 0 < b) (hL : 1 < L) :
    ∃ i : Fin (d+1), ∀ j, lam j ∉ Set.Ioc (b/L^(i.val+1)) (b/L^i.val) := by
  apply empty_minimum_gap d lam
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply Set.disjoint_left.mpr
    intro x hi hj
    have hp : L^(i.val+1) ≤ L^j.val := pow_le_pow_right₀ hL.le hlt
    have hdiv : b/L^j.val ≤ b/L^(i.val+1) :=
      div_le_div_of_nonneg_left hb.le (pow_pos (by linarith : 0 < L) _) hp
    exact (not_lt_of_ge (hj.2.trans hdiv)) hi.1
  · apply Set.disjoint_left.mpr
    intro x hi hj
    have hp : L^(j.val+1) ≤ L^i.val := pow_le_pow_right₀ hL.le hgt
    have hdiv : b/L^i.val ≤ b/L^(j.val+1) :=
      div_le_div_of_nonneg_left hb.le (pow_pos (by linarith : 0 < L) _) hp
    exact (not_lt_of_ge (hi.2.trans hdiv)) hj.1

/-- From the product bound and the lower bound on every opposite
minimum product, extract the same upper bound on each individual term. This is the scalar step after
Minkowski's second theorem. -/
theorem product_to_individual {I : Type*} [Fintype I] (f : I → ℝ)
    (K : ℝ) (hlo : ∀ i, 1 ≤ f i) (hprod : (∏ i, f i) ≤ K) (i : I) : f i ≤ K := by
  classical
  have hp : (1:ℝ) ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    calc
      (1:ℝ) = ∏ _j ∈ Finset.univ.erase i, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hlo j)
  have he := Finset.prod_erase_mul (Finset.univ : Finset I) f (Finset.mem_univ i)
  have hi : 0 ≤ f i := (zero_le_one.trans (hlo i))
  calc
    f i = 1*f i := by ring
    _ ≤ (∏ j ∈ Finset.univ.erase i, f j)*f i := mul_le_mul_of_nonneg_right hp hi
    _ = ∏ j, f j := he
    _ ≤ K := hprod

/-- Pigeonhole principle for equally spaced samples on a partitioned
horizontal torus. The bin assignment can be the coordinatewise floor;
its geometric residual estimate is proved separately below. -/
theorem torus_collision (N q d : ℕ) (hN : q^d < N)
    (bin : Fin N → (Fin d → Fin q)) :
    ∃ i j : Fin N, i.val < j.val ∧ bin i = bin j := by
  classical
  by_contra h
  push_neg at h
  have hinj : Function.Injective bin := by
    intro i j he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact h i j hh he
    · exact h j i hh he.symm
  have hc := Fintype.card_le_of_injective bin hinj
  simp [Fintype.card_fun] at hc
  omega

/-- Samples in one coordinate bin differ by at most its width, after
subtracting their integer lattice components. -/
theorem torus_bin_residual {d : ℕ} (u v : Fin d → ℝ)
    (m n : Fin d → ℤ) (low : Fin d → ℝ) (w : ℝ)
    (hu : ∀ i, low i ≤ u i-(m i:ℝ) ∧ u i-(m i:ℝ) ≤ low i+w)
    (hv : ∀ i, low i ≤ v i-(n i:ℝ) ∧ v i-(n i:ℝ) ≤ low i+w) :
    ∀ i, |(v i-u i)-((n i-m i:ℤ):ℝ)| ≤ w := by
  intro i
  rw [abs_le, Int.cast_sub]
  constructor <;> linarith [(hu i).1,(hu i).2,(hv i).1,(hv i).2]

/-- If the samples use t_i=b*i/M, a collision has the spacing needed in
Lemma 4.3. -/
theorem sample_spacing (i j M : ℕ) (hij : i < j) (hj : j ≤ M)
    (b : ℝ) (hb : 0 < b) :
    b/(M:ℝ) ≤ b*((j:ℝ)-(i:ℝ))/(M:ℝ) ∧
      b*((j:ℝ)-(i:ℝ))/(M:ℝ) ≤ b := by
  have hM : (0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hd : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  have hJ : (j:ℝ) ≤ (M:ℝ) := by exact_mod_cast hj
  have hI : (0:ℝ) ≤ (i:ℝ) := by positivity
  constructor
  · apply (div_le_div_iff_of_pos_right hM).mpr
    nlinarith [mul_nonneg hb.le (show 0 ≤ (j:ℝ)-(i:ℝ)-1 by linarith)]
  · apply (div_le_iff₀ hM).mpr
    nlinarith [mul_nonneg hb.le (show 0 ≤ (M:ℝ)-((j:ℝ)-(i:ℝ)) by linarith)]

end TrilinearHilbert

namespace TrilinearHilbert

theorem floor_bin (q : ℕ) (hq : 0 < q) (x : ℝ) :
    ∃ a : Fin q, (a.val:ℝ)/q ≤ x-(Int.floor x:ℝ) ∧
      x-(Int.floor x:ℝ) < ((a.val:ℝ)+1)/q := by
  let f := x-(Int.floor x:ℝ)
  let k := Int.floor (f*(q:ℝ))
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x)
  have hf1 : f < 1 := by
    change x-(Int.floor x:ℝ) < 1
    linarith [Int.lt_floor_add_one x]
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hk0 : 0 ≤ k := by
    apply Int.le_floor.mpr
    simpa using mul_nonneg hf0 hqr.le
  have hkq : k < (q:ℤ) := by
    have h := Int.floor_le (f*(q:ℝ))
    have hh : f*(q:ℝ) < q := by nlinarith
    have hr : (k:ℝ) < (q:ℝ) := h.trans_lt hh
    exact_mod_cast hr
  have hcast : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk0
  have hnat : k.toNat < q := by omega
  have hreal : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast hcast
  refine ⟨⟨k.toNat,hnat⟩,?_,?_⟩
  · apply (div_le_iff₀ hqr).mpr
    change (k.toNat:ℝ) ≤ f*(q:ℝ)
    rw [hreal]
    exact Int.floor_le _
  · apply (lt_div_iff₀ hqr).mpr
    change f*(q:ℝ) < (k.toNat:ℝ)+1
    rw [hreal]
    exact Int.lt_floor_add_one _

/-- Coordinate return from samples of a horizontal line, modulo
Z^d. M+1 samples suffice when M≥q^d. No bound on the real horizontal
frequencies is required. -/
theorem sampled_torus_return {d : ℕ} (v : Fin d → ℝ)
    (q M : ℕ) (hq : 0 < q) (hM : q^d ≤ M) (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, ∃ m : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
      ∀ i, |t*v i-(m i:ℝ)| ≤ 1/(q:ℝ) := by
  classical
  have hM0 : 0 < M := (pow_pos hq d).trans_le hM
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  let u : Fin (M+1) → Fin d → ℝ := fun j i => b*(j.val:ℝ)/(M:ℝ)*v i
  let bin : Fin (M+1) → Fin d → Fin q := fun j i =>
    Classical.choose (floor_bin q hq (u j i))
  have hbin (j : Fin (M+1)) (i : Fin d) :
      ((bin j i).val:ℝ)/q ≤ u j i-(Int.floor (u j i):ℝ) ∧
      u j i-(Int.floor (u j i):ℝ) < (((bin j i).val:ℝ)+1)/q :=
    Classical.choose_spec (floor_bin q hq (u j i))
  obtain ⟨j,k,hjk,heq⟩ := torus_collision (M+1) q d (by omega) bin
  let t := b*((k.val:ℝ)-(j.val:ℝ))/(M:ℝ)
  let m : Fin d → ℤ := fun i => Int.floor (u k i)-Int.floor (u j i)
  have ht := sample_spacing j.val k.val M hjk (by have := k.isLt; omega) b hb
  refine ⟨t,m,ht.1,ht.2,?_⟩
  intro i
  have hh : bin j i = bin k i := congrFun heq i
  have hj := hbin j i
  have hk := hbin k i
  change ((bin j i).val:ℝ)/q ≤ u j i-(Int.floor (u j i):ℝ) ∧
    u j i-(Int.floor (u j i):ℝ) < (((bin j i).val:ℝ)+1)/q at hj
  change ((bin k i).val:ℝ)/q ≤ u k i-(Int.floor (u k i):ℝ) ∧
    u k i-(Int.floor (u k i):ℝ) < (((bin k i).val:ℝ)+1)/q at hk
  rw [hh] at hj
  have hlow : |(u k i-u j i)-(m i:ℝ)| ≤ 1/(q:ℝ) := by
    dsimp [m]
    rw [abs_le, Int.cast_sub]
    have he : (((bin k i).val:ℝ)+1)/q = ((bin k i).val:ℝ)/q+1/q := by ring
    rw [he] at hj hk
    constructor <;> linarith [hj.1,hj.2,hk.1,hk.2]
  have he : u k i-u j i = t*v i := by dsimp [u,t]; ring
  rwa [he] at hlow

end TrilinearHilbert

/-!
# Short block resonance

Lemma 7.2, p.55: quadratic randomization preserves resonant terms.

## Main declarations

* Results: `quadratic_resonance`, `fourth_moment_pairings`, `slow_fast_progression`.
-/

namespace TrilinearHilbert

/-- The two progression frequency constraints imply phase cancellation. -/
theorem quadratic_resonance (m0 m1 m2 m3 : ℝ)
    (h0 : m0+m1+m2+m3 = 0) (h1 : m1+2*m2+3*m3 = 0) :
    -m0^2 + m1^2/3 - m2^2/3 + m3^2 = 0 := by
  have hm0 : m0 = m2+2*m3 := by linarith
  have hm1 : m1 = -2*m2-3*m3 := by linarith
  rw [hm0, hm1]
  ring

/-- A resonance in the fourth moment is one of the two possible pairings. -/
theorem fourth_moment_pairings (a b c d : ℝ)
    (hs : a+b = c+d) (hq : a^2+b^2 = c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hd : d = a+b-c := by linarith
  have hp : (a-c)*(b-c) = 0 := by
    rw [hd] at hq
    nlinarith only [hq]
  rcases mul_eq_zero.mp hp with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- In slow-fast coordinates the same progression identity holds exactly. -/
theorem slow_fast_progression (δ n0 n1 u v j : ℝ) :
    δ*((1-j)*n0+j*n1 + ((1-j)*u+j*v)) =
      (1-j)*(δ*(n0+u)) + j*(δ*(n1+v)) := by ring

end TrilinearHilbert

/-!
# Lemma 4.3: algebra of the returns

Identities for the returns of a chart and their integer combinations.

## Main declarations

* Results: `progression_frequency_kernel_coordinates`, `progression_randomizer_phase_zero`, `progression_randomizer_exp_one`, `short_return_span_isotropic`.
-/

namespace TrilinearHilbert

/-- The two progression constraints have a two-parameter nullspace. The basis is exactly c_j(h+j h') with
c=(-1,3,-3,1). -/
theorem progression_frequency_kernel_coordinates
    (m0 m1 m2 m3 : ℝ)
    (h0 : m0 + m1 + m2 + m3 = 0)
    (h1 : m1 + 2*m2 + 3*m3 = 0) :
    ∃ h h' : ℝ,
      m0 = -h ∧
      m1 = 3*(h+h') ∧
      m2 = -3*(h+2*h') ∧
      m3 = h+3*h' := by
  have hm2 : m2 = -3*m0-2*m1 := by linarith
  have hm3 : m3 = 2*m0+m1 := by linarith
  refine ⟨-m0, m0+m1/3, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · rw [hm2]
    ring
  · rw [hm3]
    ring

/-- The exact quadratic phase in the four-slot randomization is zero
on the progression-frequency nullspace. -/
theorem progression_randomizer_phase_zero
    (γ m0 m1 m2 m3 : ℝ)
    (h0 : m0 + m1 + m2 + m3 = 0)
    (h1 : m1 + 2*m2 + 3*m3 = 0) :
    γ * (-m0^2 + m1^2/3 - m2^2/3 + m3^2) = 0 := by
  rw [quadratic_resonance m0 m1 m2 m3 h0 h1]
  ring

/-- Consequently the combined complex quadratic modulation is exactly
one. This is the phase-invariance identity used before the fourth-moment
calculation in Lemma 7.2. -/
theorem progression_randomizer_exp_one
    (γ m0 m1 m2 m3 : ℝ)
    (h0 : m0 + m1 + m2 + m3 = 0)
    (h1 : m1 + 2*m2 + 3*m3 = 0) :
    Complex.exp (Complex.I *
      ((γ * (-m0^2 + m1^2/3 - m2^2/3 + m3^2) : ℝ) : ℂ)) = 1 := by
  have hz := progression_randomizer_phase_zero γ m0 m1 m2 m3 h0 h1
  have hzc : ((γ * (-m0^2 + m1^2/3 - m2^2/3 + m3^2) : ℝ) : ℂ) = 0 := by
    exact_mod_cast hz
  simp [hzc]

/-- If the skew pairing of short-return generators is integral and its
absolute value is at most 1/4, the generated real span is isotropic. This isolates the exact
integer-obstruction step in Lemma 4.3. -/
theorem short_return_span_isotropic
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Set E)
    (hint : ∀ x ∈ S, ∀ y ∈ S, ∃ z : ℤ, A x y = (z : ℝ))
    (hsmall : ∀ x ∈ S, ∀ y ∈ S, |A x y| ≤ (1/4 : ℝ)) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, A x y = 0 := by
  have hgen : ∀ x ∈ S, ∀ y ∈ S, A x y = 0 := by
    intro x hx y hy
    obtain ⟨z, hz⟩ := hint x hx y hy
    have hz0 : z = 0 :=
      integral_skew_zero 0 0 (A x y) z (by rw [hz]; norm_num)
        (by norm_num) (by norm_num) (hsmall x hx y hy)
    rw [hz]
    exact_mod_cast hz0
  exact isotropic_span A S hgen

end TrilinearHilbert

/-!
# Rational height bounds

Lemma 8.2: the integral denominator lower bound, coefficient bound
for Cramer ratios, and the ensuing tiny-space gap closure.

## Main declarations

* Results: `nonzero_integer_abs_cast`, `cramer_ratio_l1`, `cramer_tiny_closure`, `bounded_product`, `matrix_det_bound`, `packet_no_six_starts`.
-/

namespace TrilinearHilbert

theorem nonzero_integer_abs_cast (d : ℤ) (hd : d ≠ 0) : 1 ≤ |(d : ℝ)| := by
  have hi : (1 : ℤ) ≤ |d| := by
    rcases lt_or_gt_of_ne hd with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  exact_mod_cast hi

/-- Integral Cramer numerators, with a common nonzero integral determinant. This proves the division step rather
than assuming bounded coefficients. -/
theorem cramer_ratio_l1 {I : Type*} [Fintype I]
    (d : ℤ) (hd : d ≠ 0) (num : I → ℤ) (c : I → ℝ) (M : ℝ)
    (hc : ∀ i, (d : ℝ)*c i = (num i : ℝ))
    (hnum : ∀ i, |(num i : ℝ)| ≤ M) :
    (∑ i, |c i|) ≤ (Fintype.card I : ℝ)*M := by
  classical
  have hd' := nonzero_integer_abs_cast d hd
  calc
    _ ≤ ∑ _i : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h1 : |(d : ℝ)| *|c i| = |(num i : ℝ)| := by rw [← abs_mul, hc]
      have h2 := mul_le_mul_of_nonneg_right hd' (abs_nonneg (c i))
      rw [one_mul, h1] at h2
      exact h2.trans (hnum i)
    _ = _ := by simp

/-- Combine the explicit determinant-division bound with the gap argument. -/
theorem cramer_tiny_closure {I : Type*} [Fintype I]
    (d : ℤ) (hd : d ≠ 0) (num : I → ℤ) (c v : I → ℝ)
    (M δ A x : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ i, (d : ℝ)*c i = (num i : ℝ))
    (hnum : ∀ i, |(num i : ℝ)| ≤ M) (hv : ∀ i, |v i| ≤ δ)
    (hx : x = ∑ i, c i*v i) (hsep : ((Fintype.card I : ℝ)*M)*δ < A)
    (hgap : |x| ≤ δ ∨ A ≤ |x|) : |x| ≤ δ :=
  tiny_gap_forces_small c v δ ((Fintype.card I : ℝ)*M) A x hδ hv
    (cramer_ratio_l1 d hd num c M hc hnum) hx hsep hgap

/-- Product bound for a determinant expansion term (after clearing
rational denominators). -/
theorem bounded_product {I : Type*} [Fintype I]
    (a : I → ℝ) (H : ℝ) (ha : ∀ i, |a i| ≤ H) :
    (∏ i, |a i|) ≤ H^(Fintype.card I) := by
  classical
  calc
    _ ≤ ∏ _i : I, H := Finset.prod_le_prod₀ (fun i _ => abs_nonneg (a i)) (fun i _ => ha i)
    _ = _ := by simp

/-- Determinant estimate via the Leibniz expansion, uniform in all
matrix entries. The permutation cardinal is k!, without a dimension loss
beyond the usual determinant bound. -/
theorem matrix_det_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (H : ℝ) (hA : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ (Fintype.card (Equiv.Perm I) : ℝ)*H^(Fintype.card I) := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm I, |(((σ.sign : ℤˣ) : ℤ) : ℝ) * (∏ i, A (σ i) i)| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le (Finset.univ : Finset (Equiv.Perm I))
          (fun σ => (((σ.sign : ℤˣ) : ℤ) : ℝ) * (∏ i, A (σ i) i))
    _ ≤ ∑ _σ : Equiv.Perm I, H^(Fintype.card I) := by
      apply Finset.sum_le_sum
      intro σ _
      have h := bounded_product (fun i => A (σ i) i) H (fun i => hA (σ i) i)
      have hp : |∏ i, A (σ i) i| = ∏ i, |A (σ i) i| := by
        exact Finset.abs_prod _ _
      rw [← hp] at h
      rcases Int.units_eq_one_or σ.sign with hσ | hσ
      · simpa [hσ] using h
      · simpa [hσ] using h
    _ = _ := by simp

/-- Lemma 8.2 packet-width argument: six K-spaced exceptional starts
cannot lie inside the open interval of length at most 4K. -/
theorem packet_no_six_starts (K W τ α b₀ b₅ : ℝ)
    (hK : 0 < K) (hw : W+2*τ ≤ K)
    (hlo : α-K-τ < b₀) (hhi : b₅ < α+W+2*K+τ)
    (hspacing : b₀+5*K ≤ b₅) : False := by linarith

end TrilinearHilbert

/-!
# Rational Cramer bridge

Clearing denominators in one bounded-height rational vector and the
adjugate bridge for a selected nonsingular integer minor (Lemma 8.2).

## Main declarations

* Results: `clear_vector_denominators`, `adjugate_cramer`, `integer_system_l1`.
-/

namespace TrilinearHilbert

/-- Explicit common denominator, without reducing fractions. The numerator
of each coordinate uses the product of all other denominators. -/
theorem clear_vector_denominators {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℤ) (q : I → ℕ) (H : ℕ)
    (hq : ∀ i, 0 < q i) (hqH : ∀ i, q i ≤ H)
    (hp : ∀ i, |(p i : ℝ)| ≤ H) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ H^(Fintype.card I) ∧
      ∃ a : I → ℤ, ∀ i, (Q : ℝ)*((p i : ℝ)/(q i : ℝ)) = (a i : ℝ) ∧
        |(a i : ℝ)| ≤ (H : ℝ)^(Fintype.card I) := by
  classical
  let Q := ∏ i, q i
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => hq i)
  have hQH : Q ≤ H^(Fintype.card I) := by
    calc
      Q ≤ ∏ _i : I, H := Finset.prod_le_prod (fun i _ => hqH i)
      _ = _ := by simp
  refine ⟨Q, hQ, hQH, fun i => p i * (↑(∏ j ∈ Finset.univ.erase i, q j) : ℤ), ?_⟩
  intro i
  have he : (∏ j ∈ Finset.univ.erase i, q j)*q i = Q := by
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have her : (↑(∏ j ∈ Finset.univ.erase i, q j) : ℝ)*(q i : ℝ) = Q := by exact_mod_cast he
  have hqi : (q i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq i))
  constructor
  · push_cast
    rw [← her]
    push_cast
    field_simp
  · have hP : (0:ℝ) ≤ (↑(∏ j ∈ Finset.univ.erase i, q j) : ℝ) := Nat.cast_nonneg _
    change |((p i * (↑(∏ j ∈ Finset.univ.erase i, q j) : ℤ) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_nonneg hP]
    calc
      _ ≤ (H : ℝ)*(↑(∏ j ∈ Finset.univ.erase i, q j) : ℝ) :=
        mul_le_mul_of_nonneg_right (hp i) (Nat.cast_nonneg _)
      _ ≤ (H : ℝ)*(∏ _j ∈ Finset.univ.erase i, (H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        push_cast
        exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => by exact_mod_cast hqH j)
      _ = (H : ℝ)^(Fintype.card I) := by
        have hh : (Finset.univ.erase i).card + 1 = Fintype.card I :=
          Finset.card_erase_add_one (Finset.mem_univ i)
        rw [Finset.prod_const, ← hh, pow_succ, mul_comm]

/-- Real coefficients solving an integer linear system have integer Cramer
numerators. -/
theorem adjugate_cramer {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (b : I → ℤ) (c : I → ℝ)
    (h : ∀ i, (∑ j, (A i j : ℝ)*c j) = (b i : ℝ)) :
    ∀ i, (A.det : ℝ)*c i = ((A.adjugate.mulVec b i : ℤ) : ℝ) := by
  classical
  intro i
  have hadj : A.adjugate * A = A.det • (1 : Matrix I I ℤ) := Matrix.adjugate_mul A
  have hentry (j : I) : (∑ k, (A.adjugate i k : ℝ)*(A k j : ℝ)) =
      if i = j then (A.det : ℝ) else 0 := by
    have hh := congrArg (fun M : Matrix I I ℤ => M i j) hadj
    simp [Matrix.mul_apply, Matrix.one_apply] at hh
    by_cases hij : i = j <;> simp [hij] at hh ⊢ <;> exact_mod_cast hh
  symm
  calc
    ((A.adjugate.mulVec b i : ℤ) : ℝ) = ∑ k, (A.adjugate i k : ℝ)*(b k : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    _ = ∑ k, (A.adjugate i k : ℝ)*(∑ j, (A k j : ℝ)*c j) := by simp only [h]
    _ = ∑ j, (∑ k, (A.adjugate i k : ℝ)*(A k j : ℝ))*c j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = (A.det : ℝ)*c i := by simp [hentry, ite_mul]

/-- Coefficient bound with an explicit bound on the adjugate numerators. -/
theorem integer_system_l1 {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (b : I → ℤ) (c : I → ℝ) (M : ℝ)
    (hd : A.det ≠ 0) (h : ∀ i, (∑ j, (A i j : ℝ)*c j) = (b i : ℝ))
    (hnum : ∀ i, |((A.adjugate.mulVec b i : ℤ) : ℝ)| ≤ M) :
    (∑ i, |c i|) ≤ (Fintype.card I : ℝ)*M :=
  cramer_ratio_l1 A.det hd (A.adjugate.mulVec b) c M (adjugate_cramer A b c h) hnum

end TrilinearHilbert

/-!
# Cramer numerators

Lemma 8.2: Cramer numerator bounds through replacement-column
matrices.

## Main declarations

* Definitions: `replaceColumn`.
* Results: `cramer_numerator_bound`, `cramer_from_system`, `selected_cramer_l1`.
-/

namespace TrilinearHilbert

def replaceColumn {I : Type*} [DecidableEq I] (A : Matrix I I ℝ)
    (b : I → ℝ) (j : I) : Matrix I I ℝ := fun r s => if s = j then b r else A r s

/-- All entries of a Cramer replacement matrix obey the original height
bound, so its determinant has the same Leibniz bound. -/
theorem cramer_numerator_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b : I → ℝ) (H : ℝ) (j : I)
    (hA : ∀ r s, |A r s| ≤ H) (hb : ∀ r, |b r| ≤ H) :
    |(replaceColumn A b j).det| ≤
      (Fintype.card (Equiv.Perm I) : ℝ)*H^(Fintype.card I) := by
  apply matrix_det_bound
  intro r s
  by_cases h : s = j
  · simp [replaceColumn, h, hb]
  · simp [replaceColumn, h, hA]

/-- Derive the exact Cramer determinant identity from the linear system. Mathlib's determinant column
multilinearity eliminates the old numerator
identity hypothesis. -/
theorem cramer_from_system {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (b : I → ℤ) (c : I → ℝ)
    (h : ∀ i, (∑ j, (A i j : ℝ)*c j) = (b i : ℝ)) (j : I) :
    (A.det : ℝ)*c j =
      (replaceColumn (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ)) j).det := by
  let M : Matrix I I ℝ := fun i k => (A i k : ℝ)
  have hcol : (fun r => ∑ k, c k • M r k) = (fun r => (b r : ℝ)) := by
    funext r
    simpa [M, smul_eq_mul, mul_comm] using h r
  have hmat : M.updateCol j (fun r => (b r : ℝ)) =
      replaceColumn M (fun r => (b r : ℝ)) j := by
    ext r k
    by_cases hk : k = j <;> simp [Matrix.updateCol, replaceColumn, hk]
  have hdet := Matrix.det_updateCol_sum M j c
  rw [hcol, hmat, smul_eq_mul] at hdet
  have hc : (A.det : ℝ) = M.det := by
    rw [Int.cast_det]
    rfl
  rw [hc, mul_comm]
  exact hdet.symm

/-- Selected minor Cramer bound after denominator clearing. -/
theorem selected_cramer_l1 {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (b : I → ℤ) (c : I → ℝ) (H : ℝ)
    (hd : A.det ≠ 0) (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    (hb : ∀ i, |(b i : ℝ)| ≤ H)
    (h : ∀ i, (∑ j, (A i j : ℝ)*c j) = (b i : ℝ)) :
    (∑ j, |c j|) ≤ (Fintype.card I : ℝ)*
      ((Fintype.card (Equiv.Perm I) : ℝ)*H^(Fintype.card I)) := by
  have hd' := nonzero_integer_abs_cast A.det hd
  calc
    _ ≤ ∑ _j : I, (Fintype.card (Equiv.Perm I) : ℝ)*H^(Fintype.card I) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := mul_le_mul_of_nonneg_right hd' (abs_nonneg (c j))
      rw [one_mul, ← abs_mul, cramer_from_system A b c h j] at hh
      exact hh.trans (cramer_numerator_bound (fun i k => (A i k : ℝ))
        (fun i => (b i : ℝ)) H j hA hb)
    _ = _ := by simp

end TrilinearHilbert

/-!
# Progression separation algebra

The exact quadratic cancellation used in Lemma 4.5 (pp. 20–21). The scalar identity is valid over any
commutative ring.

## Main declarations

* Results: `progression_quadratic_separation`, `progression_separation_weights`, `progression_pure_quadratic`.
-/

namespace TrilinearHilbert

/-- Weighted progression identity with the two moment cancellations. -/
theorem progression_quadratic_separation {R : Type*} [CommRing R]
    (α j : Fin 4 → R) (x t lam : R)
    (h0 : (∑ s : Fin 4, α s) = 0)
    (h1 : (∑ s : Fin 4, α s * j s) = 0) :
    (∑ s : Fin 4, α s * (lam * (x + j s * t)^2)) =
      (∑ s : Fin 4, α s * (j s)^2) * lam * t^2 := by
  have hpoint (s : Fin 4) :
      α s * (lam * (x + j s * t)^2) =
      α s * (lam*x^2) + (α s*j s)*(2*lam*x*t) +
        (α s*(j s)^2)*(lam*t^2) := by ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, h0, h1, zero_mul, zero_add]
  ring

/-- The exact rational coefficients used to eliminate an input slot i
in favor of the two distinct remaining slots a,b. -/
theorem progression_separation_weights (i a b : ℚ) (hab : a ≠ b) :
    1 + (i-b)/(b-a) + (a-i)/(b-a) = 0 ∧
    i + a*((i-b)/(b-a)) + b*((a-i)/(b-a)) = 0 := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  constructor <;> field_simp [h] <;> ring

/-- Direct separation of an ordinary quadratic phase, the dimension-zero
chart case, with no scale-dependent parameters. -/
theorem progression_pure_quadratic (i a b x t lam : ℝ) (hab : a ≠ b) :
    lam*(x+i*t)^2 + (i-b)/(b-a)*lam*(x+a*t)^2 +
      (a-i)/(b-a)*lam*(x+b*t)^2 = lam*(i-a)*(i-b)*t^2 := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

end TrilinearHilbert

/-!
# Detection extraction

Lemma 4.12 (pp.28–29): weighted extraction of a witnessing atom pair
and explicit clipping-tail integrability.

## Main declarations

* Results: `weighted_witness`, `weighted_pair_witness`, `clipping_tail_pointwise`, `clipping_tail_integral`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- A large weighted complex form forces a large individual term. -/
theorem weighted_witness {I : Type*} (s : Finset I)
    (c z : I → ℂ) (A δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∑ i ∈ s, ‖c i‖ ≤ A)
    (hlarge : A*δ < ‖∑ i ∈ s, c i*z i‖) :
    ∃ i ∈ s, δ < ‖z i‖ := by
  classical
  by_contra! h
  have hb : ‖∑ i ∈ s, c i*z i‖ ≤ A*δ := calc
    _ ≤ ∑ i ∈ s, ‖c i*z i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖c i‖*‖z i‖ := by simp only [norm_mul]
    _ ≤ ∑ i ∈ s, ‖c i‖*δ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖)*δ := by rw [Finset.sum_mul]
    _ ≤ A*δ := mul_le_mul_of_nonneg_right hA hδ
  exact (not_lt_of_ge hb) hlarge

/-- Extract a pair from the two structured expansions. -/
theorem weighted_pair_witness {I J : Type*} (s : Finset I) (t : Finset J)
    (a : I → ℂ) (b : J → ℂ) (z : I → J → ℂ)
    (A B δ : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hδ : 0 ≤ δ)
    (ha : ∑ i ∈ s, ‖a i‖ ≤ A) (hb : ∑ j ∈ t, ‖b j‖ ≤ B)
    (hlarge : A*(B*δ) < ‖∑ i ∈ s, a i*(∑ j ∈ t, b j*z i j)‖) :
    ∃ i ∈ s, ∃ j ∈ t, δ < ‖z i j‖ := by
  obtain ⟨i, hi, hz⟩ := weighted_witness s a
    (fun i => ∑ j ∈ t, b j*z i j) A (B*δ) (mul_nonneg hB0 hδ) ha hlarge
  obtain ⟨j, hj, hzij⟩ := weighted_witness t b (z i) B δ hδ hb hz
  exact ⟨i, hi, j, hj, hzij⟩

/-- Pointwise tail clipping inequality for arbitrary real powers q ≥ p. This is the exact inequality integrated in
the clipping part of Lemma 4.12. -/
theorem clipping_tail_pointwise (x B p q : ℝ)
    (hx : 0 ≤ x) (hB : 0 < B) (hpq : p ≤ q) :
    (if B < x then x^p else 0) ≤ B^(p-q)*x^q := by
  by_cases h : B < x
  · rw [if_pos h]
    have hxp : 0 < x := hB.trans h
    have hh : B^(q-p) ≤ x^(q-p) :=
      Real.rpow_le_rpow hB.le h.le (sub_nonneg.mpr hpq)
    have hpos : 0 < B^(q-p) := Real.rpow_pos_of_pos hB _
    have hmul := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx p)
    rw [← Real.rpow_add hxp] at hmul
    have hqp : p+(q-p) = q := by ring
    rw [hqp] at hmul
    have he : p-q = -(q-p) := by ring
    rw [he, Real.rpow_neg hB.le]
    calc
      x^p ≤ x^q / B^(q-p) := (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hmul)
      _ = (B^(q-p))⁻¹*x^q := by ring
  · rw [if_neg h]
    positivity

theorem clipping_tail_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (B p q : ℝ) (hB : 0 < B) (hpq : p ≤ q)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h1 : Integrable (fun x => if B < f x then (f x)^p else 0) μ)
    (h2 : Integrable (fun x => (f x)^q) μ) :
    (∫ x, (if B < f x then (f x)^p else 0) ∂μ) ≤
       B^(p-q)*(∫ x, (f x)^q ∂μ) := by
  calc
    _ ≤ ∫ x, B^(p-q)*(f x)^q ∂μ := by
      apply integral_mono_ae h1 (h2.const_mul _)
      filter_upwards [hn] with x hx
      exact clipping_tail_pointwise (f x) B p q hx hB hpq
    _ = _ := by rw [integral_const_mul]

end TrilinearHilbert

/-!
# `L1` duality

Lemma 2.4: compactly supported bounded tests recover the L¹
norm of an integrable complex output.

## Main declarations

* Definitions: `testPhase`, `compactTest`.
* Results: `test_phase_exact`, `compact_test_bound`, `compact_test_measurable`, `compact_test_zero`, `compact_test_pair`, `compact_testing_L1`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Set Topology

/-- Division at zero is total. -/
def testPhase (z : ℂ) : ℂ := star z / (‖z‖ : ℂ)

theorem test_phase_bound (z : ℂ) : ‖testPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, testPhase]
  · rw [testPhase, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z)]
    change ‖(starRingEnd ℂ) z‖ / ‖z‖ ≤ 1
    rw [Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

theorem test_phase_exact (z : ℂ) : testPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, testPhase]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [testPhase, div_mul_eq_mul_div]
    change (starRingEnd ℂ z * z) / (‖z‖ : ℂ) = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [hn]

/-- Test on the whole interval, then extend by zero. -/
def compactTest (g : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun x => testPhase (g x))

theorem compact_test_bound (g : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    ‖compactTest g n x‖ ≤ 1 := by
  by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)
  · simpa [compactTest, Set.indicator_of_mem hx] using test_phase_bound (g x)
  · simp [compactTest, Set.indicator_of_notMem hx]

theorem compact_test_measurable (g : ℝ → ℂ) (hg : Measurable g) (n : ℕ) :
    Measurable (compactTest g n) := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold testPhase
  fun_prop

theorem compact_test_zero (g : ℝ → ℂ) (n : ℕ) (x : ℝ)
    (hx : x ∉ Icc (-(n : ℝ)) (n : ℝ)) : compactTest g n x = 0 := by
  simp [compactTest, Set.indicator_of_notMem hx]

theorem compact_test_pair (g : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    compactTest g n x * g x =
      (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun x => (‖g x‖ : ℂ)) x := by
  by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ)
  · simpa [compactTest, Set.indicator_of_mem hx] using test_phase_exact (g x)
  · simp [compactTest, Set.indicator_of_notMem hx]

/-- Ordinary L¹ norm is recovered by bounded tests of compact support. -/
theorem compact_testing_L1 (g : ℝ → ℂ) (hg : Integrable g) (hm : Measurable g)
    (B : ℝ) (htest : ∀ f : ℝ → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      (∃ n : ℕ, ∀ x ∉ Icc (-(n : ℝ)) (n : ℝ), f x = 0) →
      ‖∫ x, f x * g x‖ ≤ B) : (∫ x, ‖g x‖) ≤ B := by
  let F : ℕ → ℝ → ℝ := fun n =>
    (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun x => ‖g x‖)
  have hF : ∀ n, Integrable (F n) := fun n => hg.norm.indicator measurableSet_Icc
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, ‖g x‖)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    · exact fun n => (hF n).aestronglyMeasurable
    · exact hg.norm
    · intro n; filter_upwards [] with x
      by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ) <;>
        simp [F, Set.indicator, hx, abs_of_nonneg (norm_nonneg (g x))]
    · filter_upwards [] with x
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm'
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      have hx : x ∈ Icc (-(m : ℝ)) (m : ℝ) := by
        rw [mem_Icc, ← abs_le]; linarith
      simp [F, Set.indicator_of_mem hx]
  apply le_of_tendsto hlim
  filter_upwards [] with n
  have htestn := htest (compactTest g n) (compact_test_measurable g hm n)
    (compact_test_bound g n) ⟨n, compact_test_zero g n⟩
  have hp : (fun x => compactTest g n x * g x) = fun x => (F n x : ℂ) := by
    funext x
    rw [compact_test_pair]
    by_cases hx : x ∈ Icc (-(n : ℝ)) (n : ℝ) <;> simp [F, Set.indicator, hx]
  rw [hp, integral_complex_ofReal, Complex.norm_real] at htestn
  exact (le_abs_self _).trans htestn

end TrilinearHilbert

end

/-!
# Oscillatory pre graph

Lemma 8.7 and Proposition 8.9: the affine derivative test in
(22), PRE connectivity, and projection leakage from small cross pairings.

## Main declarations

* Definitions: `modeDerivative`, `preEdge`.
* Results: `projection_leakage`, `fourier_pair_budget`, `pre_path_current`, `pre_primary_subset_current`, `current_threshold`, `pre_primary_subset_current_radii`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- Affine derivative of a difference of two quadratic modes, with a
fixed rational-frequency witness shift. -/
def modeDerivative (lam γ shift x : ℝ) : ℝ := 2*lam*x+γ+shift

theorem affine_derivative_variation (lam γ shift x y R : ℝ)
    (hxy : |x-y| ≤ R) :
    |modeDerivative lam γ shift x-modeDerivative lam γ shift y| ≤ 2*|lam| *R := by
  have he : modeDerivative lam γ shift x-modeDerivative lam γ shift y = 2*lam*(x-y) := by
    unfold modeDerivative; ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

/-- Nonadjacency supplies one large derivative value. The slope
oscillation bound then makes it large everywhere on the cell. -/
theorem derivative_uniform_lower (lam γ shift x y R A : ℝ)
    (hxy : |x-y| ≤ R) (hlarge : A < |modeDerivative lam γ shift y|)
    (hsmall : 2*|lam| *R ≤ A/2) : A/2 < |modeDerivative lam γ shift x| := by
  have hv := (affine_derivative_variation lam γ shift x y R hxy).trans hsmall
  have he : modeDerivative lam γ shift y = modeDerivative lam γ shift x -
    (modeDerivative lam γ shift x-modeDerivative lam γ shift y) := by ring
  have ht : |modeDerivative lam γ shift y| ≤ |modeDerivative lam γ shift x|+
    |modeDerivative lam γ shift x-modeDerivative lam γ shift y| := by
    conv_lhs => rw [he]
    exact compat_abs_sub_le _ _
  linarith

/-- Equation (22), with the shift set representing n·ϑ/L_h and the
cell an arbitrary subset of the real line. -/
def preEdge {M : Type*} (J : Set ℝ) (shifts : Set ℝ) (A : ℝ)
    (lam γ : M → ℝ) (m m' : M) : Prop :=
  ∃ s ∈ shifts, ∀ x ∈ J, |modeDerivative (lam m-lam m') (γ m-γ m') s x| ≤ A

/-- Old witnesses persist when the shift set grows, the cell shrinks,
and the graph threshold increases. -/
theorem pre_edge_persistent {M : Type*} (J K shifts shifts' : Set ℝ)
    (A B : ℝ) (lam γ : M → ℝ) (m m' : M)
    (hJ : K ⊆ J) (hs : shifts ⊆ shifts') (hA : A ≤ B)
    (h : preEdge J shifts A lam γ m m') : preEdge K shifts' B lam γ m m' := by
  rcases h with ⟨s, hs', hbound⟩
  exact ⟨s, hs hs', fun x hx => (hbound x (hJ hx)).trans hA⟩

/-- Different connected components have no edge. This is stated on the
relation rather than an assumed component-number array. -/
theorem pre_no_edge_between_components {M : Type*} (edge : M → M → Prop)
    (m m' : M) (h : ¬ Relation.ReflTransGen edge m m') : ¬ edge m m' := by
  intro he
  exact h (Relation.ReflTransGen.single he)

/-- Duality proof for a projection leakage bound. -/
theorem projection_leakage {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (P : X →+ X) (z : X) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (hi : ∀ x, P (P x) = P x)
    (hpair : ∀ w, P w = w → |inner ℝ z w| ≤ ε*‖w‖) : ‖P z‖ ≤ ε := by
  have hp := hpair (P z) (hi z)
  have he : inner ℝ z (P z) = ‖P z‖^2 := by
    calc
      _ = inner ℝ z (P (P z)) := by rw [hi]
      _ = inner ℝ (P z) (P z) := (hs z (P z)).symm
      _ = _ := real_inner_self_eq_norm_sq _
  rw [he, abs_of_nonneg (sq_nonneg _)] at hp
  by_contra! hn
  have hpos : 0 < ‖P z‖ := lt_of_le_of_lt hε hn
  nlinarith [mul_pos hpos (sub_pos.mpr hn)]

/-- Sum Fourier head contributions plus the tail, with the paper's
absolute-coefficient-sum bound. -/
theorem fourier_pair_budget {I : Type*} [Fintype I]
    (c mode : I → ℂ) (tail : ℂ) (B A ε : ℝ) (hA : 0 ≤ A)
    (hcoeff : (∑ i, ‖c i‖) ≤ B) (hmode : ∀ i, ‖mode i‖ ≤ A)
    (htail : ‖tail‖ ≤ ε) : ‖(∑ i, c i*mode i)+tail‖ ≤ B*A+ε := by
  calc
    _ ≤ ‖∑ i, c i*mode i‖+‖tail‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖c i*mode i‖)+‖tail‖ := add_le_add_left (norm_sum_le _ _) _
    _ ≤ (∑ i, ‖c i‖*A)+ε := by
      apply add_le_add _ htail
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmode i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖)*A+ε := by rw [Finset.sum_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hcoeff hA) _

end TrilinearHilbert

namespace TrilinearHilbert

/-- Equation (22): every PRE path on a retained cell is also a CURRENT
path on that cell, when the CURRENT threshold is at least the PRE one. The two graphs use the same shift set
and frozen mode list. -/
theorem pre_path_current {M : Type*} (J shifts : Set ℝ) (A B : ℝ)
    (lam γ : M → ℝ) (hAB : A ≤ B) {m m' : M}
    (h : Relation.ReflTransGen (preEdge J shifts A lam γ) m m') :
    Relation.ReflTransGen (preEdge J shifts B lam γ) m m' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
      exact ih.tail (pre_edge_persistent J J shifts shifts A B lam γ _ _
        (fun _ hx => hx) (fun _ hx => hx) hAB he)

/-- Taking the primary-label image of the graph component preserves
PRE ⊆ CURRENT, including at the final spatial position of a chain. The inequality of the two thresholds
follows from the block radii. -/
theorem pre_primary_subset_current {M V : Type*} (J shifts : Set ℝ)
    (A B : ℝ) (lam γ : M → ℝ) (primary : M → V) (m : M) (hAB : A ≤ B) :
    primary '' {u | Relation.ReflTransGen (preEdge J shifts A lam γ) m u} ⊆
    primary '' {u | Relation.ReflTransGen (preEdge J shifts B lam γ) m u} := by
  rintro v ⟨u, hu, rfl⟩
  exact ⟨u, pre_path_current J shifts A B lam γ hAB hu, rfl⟩

/-- A positive smaller CURRENT radius gives the larger CURRENT threshold
in the exact radius convention of Equation (22). -/
theorem current_threshold (Ξ rv rt : ℝ) (hΞ : 0 ≤ Ξ)
    (ht : 0 < rt) (htr : rt ≤ rv) : Ξ / rv ≤ Ξ / rt := by
  have hv : 0 < rv := ht.trans_le htr
  apply (div_le_div_iff₀ hv ht).mpr
  exact mul_le_mul_of_nonneg_left htr hΞ

/-- Primary inclusion using the paper's two radii. No extra terminal
inclusion assumption is required at a block where (22) is instantiated. -/
theorem pre_primary_subset_current_radii {M V : Type*} (J shifts : Set ℝ)
    (Ξ rv rt : ℝ) (lam γ : M → ℝ) (primary : M → V) (m : M)
    (hΞ : 0 ≤ Ξ) (ht : 0 < rt) (htr : rt ≤ rv) :
    primary '' {u | Relation.ReflTransGen (preEdge J shifts (Ξ / rv) lam γ) m u} ⊆
    primary '' {u | Relation.ReflTransGen (preEdge J shifts (Ξ / rt) lam γ) m u} :=
  pre_primary_subset_current J shifts _ _ lam γ primary m
    (current_threshold Ξ rv rt hΞ ht htr)

end TrilinearHilbert

/-!
# Oscillatory integral

An analytic integration-by-parts bridge for Lemma 8.7.

## Main declarations

* Results: `oscillatory_ibp_bound`, `small_slope_oscillatory_bound`.
-/

namespace TrilinearHilbert
open MeasureTheory intervalIntegral

/-- A primitive correction F' = e + err bounds the oscillatory
integral by its two boundary contributions and the integrated error. -/
theorem oscillatory_ibp_bound (F e err : ℝ → ℂ) (a b A B : ℝ)
    (hder : ∀ x ∈ Set.uIcc a b, HasDerivAt F (e x+err x) x)
    (he : IntervalIntegrable e volume a b)
    (herr : IntervalIntegrable err volume a b)
    (ha : ‖F a‖ ≤ A) (hb : ‖F b‖ ≤ A)
    (hpoint : ∀ x ∈ Set.uIoc a b, ‖err x‖ ≤ B) :
    ‖∫ x in a..b, e x‖ ≤ 2*A+B*|b-a| := by
  have hft := integral_eq_sub_of_hasDerivAt hder (he.add herr)
  rw [integral_add he herr] at hft
  have hidentity : (∫ x in a..b, e x) = F b-F a-(∫ x in a..b, err x) := by
    rw [← hft]; abel
  rw [hidentity]
  calc
    _ ≤ ‖F b-F a‖+‖∫ x in a..b, err x‖ := norm_sub_le _ _
    _ ≤ (‖F b‖+‖F a‖)+B*|b-a| :=
      add_le_add (norm_sub_le _ _) (norm_integral_le_of_norm_le_const hpoint)
    _ ≤ _ := by linarith

/-- The paper has a small slope oscillation in addition to its derivative
lower bound. Under the reciprocal correction estimates this gives an
O(1/A) integral without needing a monotonicity partition. -/
theorem small_slope_oscillatory_bound (F e err : ℝ → ℂ) (a b A K : ℝ)
    (hA : 0 < A) (hK : K*|b-a| ≤ A)
    (hder : ∀ x ∈ Set.uIcc a b, HasDerivAt F (e x+err x) x)
    (he : IntervalIntegrable e volume a b) (herr : IntervalIntegrable err volume a b)
    (ha : ‖F a‖ ≤ 1/A) (hb : ‖F b‖ ≤ 1/A)
    (hpoint : ∀ x ∈ Set.uIoc a b, ‖err x‖ ≤ K/A^2) :
    ‖∫ x in a..b, e x‖ ≤ 3/A := by
  have h := oscillatory_ibp_bound F e err a b (1/A) (K/A^2) hder he herr ha hb hpoint
  have h' : K/A^2*|b-a| ≤ 1/A := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hA)).2
    calc
      _ ≤ A := hK
      _ = 1/A*A^2 := by field_simp [ne_of_gt hA]
  have h3 : 3/A = 2*(1/A)+1/A := by ring
  rw [h3]
  linarith

end TrilinearHilbert

/-!
# Lemma 3.5: integer relations and dominant evaluations

A nonzero bounded integer relation cannot have a last evaluation which dominates all earlier ones.

## Main declarations

* Results: `dominant_integer_relation`, `independent_evaluation_count`.
-/

namespace TrilinearHilbert
open scoped BigOperators

theorem dominant_integer_relation {I : Type*} [DecidableEq I]
    (s : Finset I) (j : I) (hj : j ∈ s) (a : I → ℤ) (v : I → ℝ)
    (H M : ℝ) (hH : 0 ≤ H) (hM : 0 ≤ M) (ha : a j ≠ 0)
    (hsmall : ∀ i ∈ s.erase j, |(a i : ℝ)| ≤ H ∧ |v i| ≤ M)
    (hlarge : (s.erase j).card * H * M < |v j|) :
    (∑ i ∈ s, (a i : ℝ)*v i) ≠ 0 := by
  classical
  intro hz
  have hcast : (1 : ℝ) ≤ |(a j : ℝ)| := by
    have h : (1 : ℤ) ≤ |a j| := by
      have hp : 0 < |a j| := abs_pos.mpr ha
      omega
    exact_mod_cast h
  have hrest : |∑ i ∈ s.erase j, (a i : ℝ)*v i| ≤ (s.erase j).card * H * M := by
    calc
      _ ≤ ∑ i ∈ s.erase j, |(a i : ℝ)*v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s.erase j, H*M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hsmall i hi).1 (hsmall i hi).2 (abs_nonneg _) hH
      _ = _ := by simp [mul_assoc]
  have heq : (∑ i ∈ s.erase j, (a i : ℝ)*v i) + (a j : ℝ)*v j = 0 :=
    (Finset.sum_erase_add _ _ hj).trans hz
  have he : |(a j : ℝ)*v j| = |∑ i ∈ s.erase j, (a i : ℝ)*v i| := by
    rw [show (a j : ℝ)*v j = -(∑ i ∈ s.erase j, (a i : ℝ)*v i) by linarith, abs_neg]
  have hleft : |v j| ≤ |(a j : ℝ)*v j| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcast (abs_nonneg (v j))
  linarith

/-- A single separated packet contains at most `d` selected values once
bounded-relation exclusion has established their linear independence. The nontrivial bounded-minor
construction must supply that independence. -/
theorem independent_evaluation_count {I : Type*} [Fintype I]
    (d : ℕ) (v : I → Fin d → ℚ) (hv : LinearIndependent ℚ v) :
    Fintype.card I ≤ d := by
  have h := hv.fintype_card_le_finrank
  simpa using h

end TrilinearHilbert

/-!
# Height bounded relation

The finite pigeonhole step in an alternative bounded-dependence proof. For d+1 integer vectors in a
d-dimensional box, encode the sums with
coefficients in [0,K]. This lemma proves a collision and converts
it into a nonzero bounded integer relation, without assuming independence
or a Cramer-minor selection. The next theorem constructs the concrete range encoding and proves the
cardinal comparison for an explicit coefficient budget.

## Main declarations

* Results: `integer_relation_from_box`, `integer_box_dependence`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- If the number of coefficient choices exceeds the number of encoded
sums, and the encoding distinguishes different vector sums, then a
bounded nonzero integer relation exists. -/
theorem integer_relation_from_box {I J F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (K : ℕ) (v : I → J → ℤ) (enc : (I → Fin (K+1)) → F)
    (hcard : Fintype.card F < Fintype.card (I → Fin (K+1)))
    (henc : ∀ a b, enc a = enc b → ∀ j,
      (∑ i, ((a i).val:ℤ) * v i j : ℤ) = ∑ i, ((b i).val:ℤ) * v i j) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ (K:ℤ)) ∧
      ∀ j, (∑ i, c i * v i j) = 0 := by
  classical
  have hn : ¬ Function.Injective enc := by
    intro hi
    exact (not_le_of_gt hcard) (Fintype.card_le_of_injective enc hi)
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  let c : I → ℤ := fun i => ((a i).val:ℤ) - ((b i).val:ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · by_contra hh
    push_neg at hh
    apply hne
    funext i
    apply Fin.ext
    have hi := hh i
    dsimp [c] at hi
    omega
  · intro i
    have ha := (a i).isLt
    have hb := (b i).isLt
    dsimp [c]
    rw [abs_le]
    constructor <;> omega
  · intro j
    have h := henc a b hab j
    dsimp [c]
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h

/-- Bounded integer dependence for d+1 vectors in Z^d, with no rank
hypothesis. The coefficient bound is explicit and its logarithm is
polynomial in d and log M. -/
theorem integer_box_dependence (d M : ℕ)
    (v : Fin (d+1) → Fin d → ℤ)
    (hv : ∀ i j, |v i j| ≤ (M:ℤ)) :
    ∃ c : Fin (d+1) → ℤ, (∃ i, c i ≠ 0) ∧
      (∀ i, |c i| ≤ (((2*(d+1)*M+1)^d : ℕ):ℤ)) ∧
      ∀ j, (∑ i, c i * v i j) = 0 := by
  classical
  let A : ℕ := 2*(d+1)*M+1
  let K : ℕ := A^d
  let B : ℕ := (d+1)*M*K
  let S (a : Fin (d+1) → Fin (K+1)) (j : Fin d) : ℤ :=
    ∑ i, ((a i).val:ℤ) * v i j
  have hb (a : Fin (d+1) → Fin (K+1)) (j : Fin d) : |S a j| ≤ (B:ℤ) := by
    calc
      |S a j| ≤ ∑ i : Fin (d+1), |((a i).val:ℤ) * v i j| := by
        dsimp [S]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (d+1), (K:ℤ)*(M:ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ ((a i).val:ℤ))]
        have hki : ((a i).val:ℤ) ≤ (K:ℤ) := by
          have h := (a i).isLt
          omega
        exact mul_le_mul hki (hv i j) (abs_nonneg _) (by positivity)
      _ = (B:ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [B]
        push_cast
        ring
  have hnonneg (a : Fin (d+1) → Fin (K+1)) (j : Fin d) :
      0 ≤ S a j + (B:ℤ) := by
    have h := (abs_le.mp (hb a j)).1
    omega
  let enc (a : Fin (d+1) → Fin (K+1)) (j : Fin d) : Fin (2*B+1) :=
    ⟨(S a j + (B:ℤ)).toNat, by
      have h := (abs_le.mp (hb a j)).2
      have ht := Int.toNat_of_nonneg (hnonneg a j)
      omega⟩
  have henc : ∀ a b, enc a = enc b → ∀ j, S a j = S b j := by
    intro a b he j
    have he' := congrArg (fun f : Fin d → Fin (2*B+1) => (f j).val) he
    change (S a j + (B:ℤ)).toNat = (S b j + (B:ℤ)).toNat at he'
    have ha := Int.toNat_of_nonneg (hnonneg a j)
    have hb' := Int.toNat_of_nonneg (hnonneg b j)
    omega
  have hwidth : 2*B+1 ≤ A*(K+1) := by
    calc
      2*B+1 ≤ 2*B+1+(2*(d+1)*M+K) := by omega
      _ = A*(K+1) := by dsimp [A, B]; ring
  have hp : (2*B+1)^d ≤ (A*(K+1))^d := by gcongr
  have hstrict : (2*B+1)^d < (K+1)^(d+1) := by
    calc
      _ ≤ (A*(K+1))^d := hp
      _ = K*(K+1)^d := by rw [mul_pow]
      _ < (K+1)*(K+1)^d := by
        gcongr <;> omega
      _ = _ := by rw [pow_succ]; ac_rfl
  have hcard : Fintype.card (Fin d → Fin (2*B+1)) <
      Fintype.card (Fin (d+1) → Fin (K+1)) := by
    simpa [Fintype.card_fun] using hstrict
  have h := integer_relation_from_box K v enc hcard henc
  simpa [K, A] using h

end TrilinearHilbert
