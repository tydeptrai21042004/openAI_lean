/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Compat
import TrilinearHilbert.Section03.Lemma3_4
import TrilinearHilbert.Section07.Lemma7_1
import TrilinearHilbert.Section08.Lemma8_7_and_8_8
import TrilinearHilbert.Section09.Lemma9_1_Counting

/-!
# Lemma 9.1: the sparse mass bound

## Contents

1. Proposition 9.3: sums over amplitudes and groups
2. Slab localization
3. Global mass
4. Neighborhood reserves
5. Actual slab
6. Translated outputs
7. Slab output count
8. Uniform reserves
9. Role growth
10. Combination count
11. Key restriction
12. Ordered blocks
13. Key ranges
14. Cover index
15. Key geometry
16. Progression application
-/

/-!
# Proposition 9.3: sums over amplitudes and groups

## Main declarations

* Results: `core_summation_min_add`, `min_finite_sum`, `cell_powered`, `weighted_core_bound`, `core_summation_path_integral`, `integrated_core_budget`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory

theorem geom_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, r^n) ≤ 1/(1-r) := by
  have he (n : ℕ) : (∑ k ∈ Finset.range n, r^k)*(1-r)=1-r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [he]
  linarith [pow_nonneg hr N]

/-- The gap exponents have strictly negative cumulative sums, so each
of the three dyadic ratios is in [0,1). -/
theorem amplitude_gap_ratios (p0 θ : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1/4) :
    let p := 1-θ+θ*p0
    let e1 := p-2*(1-θ)
    let e2 := e1
    let e3 := p
    (0 ≤ (2:ℝ)^e1 ∧ (2:ℝ)^e1 < 1) ∧
      (0 ≤ (2:ℝ)^(e1+e2) ∧ (2:ℝ)^(e1+e2) < 1) ∧
      (0 ≤ (2:ℝ)^(e1+e2+e3) ∧ (2:ℝ)^(e1+e2+e3) < 1) := by
  have h := amplitude_exponents p0 θ hp0 hp1 hθ hθ1
  dsimp at h ⊢
  have hpow (x : ℝ) (hx : x < 0) : 0 ≤ (2:ℝ)^x ∧ (2:ℝ)^x < 1 := by
    constructor
    · positivity
    · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hx
  exact ⟨hpow _ h.2.1,hpow _ h.2.2.1,hpow _ h.2.2.2.1⟩

theorem three_gap_sum (r₁ r₂ r₃ : ℝ)
    (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃)
    (h₁' : r₁ < 1) (h₂' : r₂ < 1) (h₃' : r₃ < 1) (N₁ N₂ N₃ : ℕ) :
    (∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂, ∑ k ∈ Finset.range N₃,
      r₁^i*r₂^j*r₃^k) ≤ (1/(1-r₁))*(1/(1-r₂))*(1/(1-r₃)) := by
  have he : (∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂, ∑ k ∈ Finset.range N₃,
      r₁^i*r₂^j*r₃^k) =
      (∑ i ∈ Finset.range N₁, r₁^i)*(∑ j ∈ Finset.range N₂, r₂^j)*(∑ k ∈ Finset.range N₃, r₃^k) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [he]
  have hA := geom_bound r₁ h₁ h₁' N₁
  have hB := geom_bound r₂ h₂ h₂' N₂
  have hC := geom_bound r₃ h₃ h₃' N₃
  apply mul_le_mul _ hC (Finset.sum_nonneg fun i _ => pow_nonneg h₃ i) (by positivity)
  exact mul_le_mul hA hB (Finset.sum_nonneg fun i _ => pow_nonneg h₂ i) (by positivity)

/-- Common-bin shift: at most N high bins and a geometric tail below
the core-count threshold. The number of lower bins is unrestricted. -/
theorem common_shift_sum (N K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑ _i ∈ Finset.range N, (1:ℝ)) + (∑ i ∈ Finset.range K, r^i) ≤
      (N:ℝ)+1/(1-r) := by
  have h := geom_bound r hr hr1 K
  simpa using add_le_add_right h (N:ℝ)

/-- For nonnegative terms the cell minimum is subadditive. This gives
the same powered gain as subadditivity of t^p, without any fractional
power being applied to the absolute error. -/
theorem core_summation_min_add (η a b : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min η (a+b) ≤ min η a+min η b := by
  by_cases hA : a ≤ η
  · by_cases hB : b ≤ η
    · rw [min_eq_right hA,min_eq_right hB]
      exact min_le_right _ _
    · rw [min_eq_right hA,min_eq_left (le_of_not_ge hB)]
      exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge hA)]
    exact (min_le_left _ _).trans (by linarith [(le_min hη hb : 0 ≤ min η b)])

theorem min_finite_sum {I : Type*} (S : Finset I) (a : I → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (ha : ∀ i ∈ S, 0 ≤ a i) :
    min η (∑ i ∈ S, a i) ≤ ∑ i ∈ S, min η (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [min_eq_right hη]
  | @insert i S hi ih =>
    have hi0 := ha i (Finset.mem_insert_self _ _)
    have hS0 : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (core_summation_min_add η (a i) _ hη hi0 (Finset.sum_nonneg hS0)).trans
      (add_le_add_right (ih hS0) _)

theorem cell_powered {I : Type*} (S : Finset I) (a : I → ℝ)
    (η p err : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : ∀ i ∈ S, 0 ≤ a i) (he : 0 ≤ err) :
    min η ((∑ i ∈ S, a i)+err) ≤ η^(1-p)*(∑ i ∈ S, (a i)^p)+err := by
  apply (min_add_error η _ err he).trans
  apply add_le_add_left
  apply (min_finite_sum S a η hη.le ha).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => min_power η (a i) p hη (ha i hi) hp hp1

/-- Convert a bound for the weighted powered principal terms
and the absolute errors to the conclusion of Proposition 9.3. -/
theorem weighted_core_bound {Cell Config : Type*} (cells : Finset Cell)
    (configs : Cell → Finset Config) (w err : Cell → ℝ) (a : Cell → Config → ℝ)
    (η p K E : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : ∀ i ∈ cells, 0 ≤ w i) (he : ∀ i ∈ cells, 0 ≤ err i)
    (ha : ∀ i ∈ cells, ∀ c ∈ configs i, 0 ≤ a i c)
    (hcore : (∑ i ∈ cells, w i*(∑ c ∈ configs i, (a i c)^p)) ≤ K)
    (herr : (∑ i ∈ cells, w i*err i) ≤ E) :
    (∑ i ∈ cells, w i*min η ((∑ c ∈ configs i, a i c)+err i)) ≤ η^(1-p)*K+E := by
  calc
    _ ≤ ∑ i ∈ cells, w i*(η^(1-p)*(∑ c ∈ configs i, (a i c)^p)+err i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (cell_powered (configs i) (a i) η p (err i) hη hp hp1 (ha i hi) (he i hi)) (hw i hi)
    _ = η^(1-p)*(∑ i ∈ cells, w i*(∑ c ∈ configs i, (a i c)^p)) + ∑ i ∈ cells, w i*err i := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcore (by positivity)) herr

/-- Exact path integration for a finite set of real spatial cells. The measure may be restricted to the current
attempt root. -/
theorem core_summation_path_integral {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cells : Finset Cell) (J : Cell → Set Ω) (F : Cell → ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hi : ∀ i ∈ cells, Integrable ((J i).indicator (fun _ : Ω => F i)) μ) :
    (∫ x, ∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x ∂μ) =
      ∑ i ∈ cells, (μ (J i)).toReal*F i := by
  classical
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro i hmem
  rw [integral_indicator (hm i hmem)]
  simp [MeasureTheory.integral_const, Measure.real, smul_eq_mul, mul_comm]

/-- Integrate the pointwise powered budget. The integral is over
 the current root when μ is its restricted Lebesgue measure. -/
theorem integrated_core_budget {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (K : ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hi : ∀ i ∈ cells, Integrable ((J i).indicator (fun _ : Ω => F i)) μ)
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) ≤ K) :
    (∑ i ∈ cells, (μ (J i)).toReal*F i) ≤ K*(μ Set.univ).toReal := by
  rw [← core_summation_path_integral μ cells J F hm hi]
  have hs : Integrable (fun x => ∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) μ :=
    integrable_finsetSum _ hi
  have h := integral_mono_ae hs (integrable_const K) hpath
  simpa [MeasureTheory.integral_const,Measure.real,smul_eq_mul,mul_comm] using h

end TrilinearHilbert

/-!
# Slab localization

Quantitative local third-coordinate localization for the slab on
p.86. The witnesses are extracted from finite integer neighborhoods. The integer 6 reserve is used before
division by a role coefficient.

## Main declarations

* Results: `shift_bound_linear`, `role_divides_six`, `localize_third`, `third_error_bound`, `localize_third_bounded`, `anchor_collision`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- Recover the horizontal and scalar witnesses from a finite
neighborhood membership, including possible noninjective lattice images. -/
theorem paperU_elim {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ)
    (x : ℝ) (hx : x ∈ neighborhoodUAux ζ h N K t) :
    ∃ (n : Fin d → ℤ) (k : ℤ), (∀ j, |n j| ≤ t*N) ∧ |k| ≤ t*K ∧
      x = 6*progressionShift n ζ+h*(k:ℝ) := by
  classical
  unfold neighborhoodUAux neighborhoodU at hx
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
  have hb := (neighborhood_mem_box _ _ _).mp hz
  refine ⟨fun j => z j.succ,z 0,?_,?_,?_⟩
  · intro j
    simpa using hb j.succ
  · simpa using hb 0
  · rw [← he]
    simp [neighborhoodLinear,Fin.sum_univ_succ,progressionShift,Finset.mul_sum] <;> ring

theorem shift_linear {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (n m p : Fin d → ℤ) :
    progressionShift (fun j => a*n j+b*m j+c*p j) ζ =
      (a:ℝ)*progressionShift n ζ+(b:ℝ)*progressionShift m ζ+(c:ℝ)*progressionShift p ζ := by
  simp only [progressionShift,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  ring

theorem shift_bound_linear {d : ℕ} (a b c : ℤ) (n m p : Fin d → ℤ)
    (A B C : ℝ) (hn : progressionShiftBound n A) (hm : progressionShiftBound m B)
    (hp : progressionShiftBound p C) :
    progressionShiftBound (fun j => a*n j+b*m j+c*p j) (|(a:ℝ)| *A+|(b:ℝ)| *B+|(c:ℝ)| *C) := by
  intro j
  push_cast
  calc
    _ ≤ |(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)|+|(c:ℝ)*(p j:ℝ)| := abs_add_le _ _
    _ ≤ (|(a:ℝ)*(n j:ℝ)|+|(b:ℝ)*(m j:ℝ)|)+|(c:ℝ)*(p j:ℝ)| := add_le_add_left (abs_add_le _ _) _
    _ = |(a:ℝ)| *|(n j:ℝ)|+|(b:ℝ)| *|(m j:ℝ)|+|(c:ℝ)| *|(p j:ℝ)| := by simp only [abs_mul]
    _ ≤ _ := by
      gcongr
      · exact hn j
      · exact hm j
      · exact hp j

/-- Each nonzero progression coefficient divides 6 in the integers,
with quotient of magnitude at most six. -/
theorem role_divides_six (a : ℤ) (ha : a ≠ 0) (hb : |a| ≤ 3) :
    ∃ t : ℤ, t*a=6 ∧ |t| ≤ 6 := by
  have h := abs_le.mp hb
  have h1 := h.1
  have h2 := h.2
  interval_cases a <;> first | contradiction | exact ⟨-2,by decide,by decide⟩ |
    exact ⟨-3,by decide,by decide⟩ | exact ⟨-6,by decide,by decide⟩ |
    exact ⟨6,by decide,by decide⟩ | exact ⟨3,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

/-- Local slab coordinate identity. The two first-coordinate
boxes are represented by their horizontal and scalar witnesses. No real-valued horizontal coefficient is
introduced by division. -/
theorem localize_third {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (hc : c ≠ 0) (hc3 : |c| ≤ 3) (x y z A B u v e : ℝ)
    (n m p : Fin d → ℤ)
    (hx : x=A+6*progressionShift n ζ+u)
    (hy : y=B+6*progressionShift m ζ+v)
    (he : (a:ℝ)*x+(b:ℝ)*y+(c:ℝ)*z+36*progressionShift p ζ=e) :
    ∃ q : Fin d → ℤ, ∃ err : ℝ,
      z=-((a:ℝ)*A+(b:ℝ)*B)/(c:ℝ)+progressionShift q ζ+err ∧
      q = (fun j => -(Classical.choose (role_divides_six c hc hc3)) *
        (a*n j+b*m j+6*p j)) ∧
      err=(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ) := by
  classical
  let t := Classical.choose (role_divides_six c hc hc3)
  have ht := (Classical.choose_spec (role_divides_six c hc hc3)).1
  have ht' : (t:ℝ)*(c:ℝ)=6 := by exact_mod_cast ht
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  let q : Fin d → ℤ := fun j => -t*(a*n j+b*m j+6*p j)
  have hq : progressionShift q ζ = -(t:ℝ)*((a:ℝ)*progressionShift n ζ+(b:ℝ)*progressionShift m ζ+6*progressionShift p ζ) := by
    unfold q progressionShift
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨q,(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ),?_,rfl,rfl⟩
  rw [hq]
  rw [hx,hy] at he
  have htc := congrArg (fun r : ℝ => r*((a:ℝ)*progressionShift n ζ+(b:ℝ)*progressionShift m ζ+6*progressionShift p ζ)) ht'
  field_simp [hc']
  nlinarith only [he,htc]

/-- A convenient explicit reserve for the third-coordinate error. -/
theorem third_error_bound (a b c : ℤ) (hc : c ≠ 0)
    (u v e U V W : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) (he : |e| ≤ W) :
    |(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ)| ≤ W+|(a:ℝ)| *U+|(b:ℝ)| *V := by
  have hc1 : (1:ℝ) ≤ |(c:ℝ)| := by
    have h : (1:ℤ) ≤ |c| := by have := abs_pos.mpr hc; omega
    exact_mod_cast h
  have hnum : |e-(a:ℝ)*u-(b:ℝ)*v| ≤ W+|(a:ℝ)| *U+|(b:ℝ)| *V := by
    calc
      _ ≤ |e-(a:ℝ)*u|+|(b:ℝ)*v| := compat_abs_sub_le _ _
      _ ≤ (|e|+|(a:ℝ)*u|)+|(b:ℝ)*v| := add_le_add_left (compat_abs_sub_le _ _) _
      _ = |e|+|(a:ℝ)| *|u|+|(b:ℝ)| *|v| := by rw [abs_mul,abs_mul]
      _ ≤ _ := by gcongr
  rw [abs_div]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc1)).mpr
  have h0 := le_trans (abs_nonneg _) hnum
  exact hnum.trans (by nlinarith only [hc1, h0])

/-- Quantitative local fiber theorem on the finite box witnesses. The horizontal width is 18 N1 + 18 N2 + 36 B,
and the scalar width
is W + 3 U1 + 3 U2. Both are independent of zeta. -/
theorem localize_third_bounded {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (ha3 : |a| ≤ 3) (hb3 : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (x y z A B u v e N1 N2 N3 U1 U2 W : ℝ) (n m p : Fin d → ℤ)
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hN3 : 0 ≤ N3)
    (hn : progressionShiftBound n N1) (hm : progressionShiftBound m N2) (hp : progressionShiftBound p N3)
    (hu : |u| ≤ U1) (hv : |v| ≤ U2) (heW : |e| ≤ W)
    (hx : x=A+6*progressionShift n ζ+u) (hy : y=B+6*progressionShift m ζ+v)
    (he : (a:ℝ)*x+(b:ℝ)*y+(c:ℝ)*z+36*progressionShift p ζ=e) :
    ∃ q : Fin d → ℤ, ∃ err : ℝ,
      z=-((a:ℝ)*A+(b:ℝ)*B)/(c:ℝ)+progressionShift q ζ+err ∧
      progressionShiftBound q (18*N1+18*N2+36*N3) ∧ |err| ≤ W+3*U1+3*U2 := by
  classical
  obtain ⟨q,err,hz,hq,herr⟩ := localize_third ζ a b c hc hc3 x y z A B u v e n m p hx hy he
  let t := Classical.choose (role_divides_six c hc hc3)
  have ht : |(t:ℝ)| ≤ 6 := by
    exact_mod_cast (Classical.choose_spec (role_divides_six c hc hc3)).2
  have ha : |(a:ℝ)| ≤ 3 := by exact_mod_cast ha3
  have hb : |(b:ℝ)| ≤ 3 := by exact_mod_cast hb3
  have hU : 0 ≤ U1 := (abs_nonneg _).trans hu
  have hV : 0 ≤ U2 := (abs_nonneg _).trans hv
  refine ⟨q,err,hz,?_,?_⟩
  · intro j
    rw [hq]
    push_cast
    rw [abs_mul,abs_neg]
    have hlin := shift_bound_linear a b 6 n m p N1 N2 N3 hn hm hp j
    push_cast at hlin
    norm_num at hlin
    have hlin' : |(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)+6*(p j:ℝ)| ≤ 3*N1+3*N2+6*N3 := by
      exact hlin.trans (by gcongr)
    change |(t:ℝ)| *|(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)+6*(p j:ℝ)| ≤ _
    calc
      _ ≤ 6*(3*N1+3*N2+6*N3) := mul_le_mul ht hlin' (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [herr]
    exact (third_error_bound a b c hc u v e U1 U2 W hu hv heW).trans (by gcongr)

/-- Differences of localized third-coordinate values have no dependence
on the center of the local fiber. A distinct-anchor collision is
excluded when the explicitly accumulated reserve fits Q and Sigma. -/
theorem anchor_collision {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (i : ProgressionRole) (hi : i ∈ D.core)
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : ProgressionTuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t) (hne : a i ≠ b i)
    (p q center u v w : ℝ) (n m k : Fin d → ℤ)
    (hp : p=center+progressionShift n D.zeta+u)
    (hq : q=center+progressionShift m D.zeta+v)
    (hcoll : a i+p-(b i+q)=progressionShift k D.zeta+w)
    (N E : ℝ) (hn : progressionShiftBound n N) (hm : progressionShiftBound m N)
    (hk : progressionShiftBound k N) (hu : |u| ≤ E) (hv : |v| ≤ E) (hw : |w| ≤ E)
    (hQ : 3*N ≤ D.Q) (hSig : 3*E ≤ D.Sig*max (D.radius s) (D.radius t)) : False := by
  let j : Fin d → ℤ := fun r => n r-m r-k r
  have hj : progressionShiftBound j D.Q := by
    intro r
    have h0 : |(j r:ℝ)| ≤ 3*N := by
      dsimp [j]
      push_cast
      linarith only [compat_abs_sub_le (n r:ℝ) (m r:ℝ),compat_abs_sub_le ((n r:ℝ)-(m r:ℝ)) (k r:ℝ),hn r,hm r,hk r]
    exact h0.trans hQ
  have hj' : progressionShift j D.zeta=progressionShift n D.zeta-progressionShift m D.zeta-progressionShift k D.zeta := by
    simp only [j,progressionShift,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have heq : a i-b i+progressionShift j D.zeta=w-u+v := by rw [hj']; linarith only [hp,hq,hcoll]
  have he : |w-u+v| ≤ 3*E := by linarith only [compat_abs_sub_le w u,abs_add_le (w-u) v,hu,hv,hw]
  have hsep := H.separated i hi s hs t ht a ha b hb hne j hj
  rw [heq] at hsep
  exact (not_lt_of_ge (he.trans hSig)) hsep

end TrilinearHilbert

/-!
# Global mass

Occurrence accounting, p.84.

## Main declarations

* Definitions: `globalMassCovered`, `globalMassPairMass`, `keyMass`.
* Results: `pair_mass_symm`, `some_core`, `nonfuture_pair`, `wrong_block_empty`, `covered_mass`, `total_mass`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def globalMassCovered {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ) : Finset ProgressionTuple := by
  classical
  exact (D.tuples s).filter (fun a => ∀ i ∈ D.core, a i ∈ globalOccurrencesOwn C b i)

noncomputable def globalMassPairMass {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (i j : Fin 4) : ℝ := by
  classical
  exact ∑ b : Fin J, ∑ s ∈ S b,
    (((globalMassCovered D C b s).filter (fun a => ¬ globalOccurrencesFuture D C b a i ∧
      ¬ globalOccurrencesFuture D C b a j)).card : ℝ)

noncomputable def keyMass {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) : ℝ := by
  classical
  exact ∑ s ∈ S key.1,
    (((globalMassCovered D C key.1 s).filter (fun a => globalOccurrencesFits D C key.1 a key)).card : ℝ)

open Classical in
/-- The covered occurrence is in both nonfuture label sets. -/
theorem core_pair_subset {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (i j : Fin 4) (hi : i ∈ D.core) (hj : j ∈ D.core) :
    (globalMassCovered D C b s).filter (fun a => ¬ globalOccurrencesFuture D C b a i ∧ ¬ globalOccurrencesFuture D C b a j) ⊆
      (residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J (fun e => globalOccurrencesOwn C e i) b ∧
        a j ∈ futureCoversNonfuture J (fun e => globalOccurrencesOwn C e j) b)).tuples s := by
  classical
  intro a ha
  obtain ⟨ha,hni,hnj⟩ := Finset.mem_filter.mp ha
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ha
  exact (restrict_mem D _ s a).mpr ⟨ht,
    (nonfuture_core D C b a i hi (hc i hi)).mp hni,
    (nonfuture_core D C b a j hj (hc j hj)).mp hnj⟩

open Classical in
/-- For a core/side pair only the core nonfuture restriction is needed. -/
theorem core_side_subset {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (i j : Fin 4) (hi : i ∈ D.core) :
    (globalMassCovered D C b s).filter (fun a => ¬ globalOccurrencesFuture D C b a i ∧ ¬ globalOccurrencesFuture D C b a j) ⊆
      (residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J (fun e => globalOccurrencesOwn C e i) b)).tuples s := by
  classical
  intro a ha
  obtain ⟨ha,hni,_⟩ := Finset.mem_filter.mp ha
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ha
  exact (restrict_mem D _ s a).mpr ⟨ht,
    (nonfuture_core D C b a i hi (hc i hi)).mp hni⟩

theorem pair_mass_symm {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (i j : Fin 4) :
    globalMassPairMass D C S i j = globalMassPairMass D C S j i := by
  classical
  unfold globalMassPairMass
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro s _
  refine congrArg (fun S : Finset ProgressionTuple => (S.card : ℝ)) ?_
  ext a
  simp only [Finset.mem_filter]
  tauto

/-- No pair of distinct roles can both be sides. -/
theorem some_core (core : Finset (Fin 4)) (hc : 3 ≤ core.card)
    (i j : Fin 4) (hij : i ≠ j) : i ∈ core ∨ j ∈ core := by
  classical
  by_contra! h
  have hs : core ⊆ (Finset.univ : Finset (Fin 4)) \ {i,j} := by
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact h.1 hx
    · exact h.2 hx
  have hcard := Finset.card_le_card hs
  have h2 : ((Finset.univ : Finset (Fin 4)) \ {i,j}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  omega

/-- Integrate the two nonfuture estimates for an arbitrary role pair. -/
theorem nonfuture_pair {d J K : ℕ} (D : ProgressionFamily d)
    (Cres gap α : ℝ) (H : SparseHypotheses D Cres gap) (hα : 0 ≤ α)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (hC : ∀ b i, i ∈ D.core → globalOccurrencesOwn C b i ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2)
    (i j : Fin 4) (hij : i ≠ j) :
    globalMassPairMass D C S i j ≤ Real.sqrt (D.L*α)*D.M^2 := by
  classical
  have hsize : 3 ≤ D.core.card := by rcases H.core_card with h | h <;> omega
  have hside (k : Fin 4) (hk : k ∉ D.core) : D.core.card=3 := by
    rcases H.core_card with h | h
    · exact h
    · have hs : D.core ⊆ (Finset.univ : Finset (Fin 4)).erase k := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hk (e ▸ hx),Finset.mem_univ _⟩
      have hc := Finset.card_le_card hs
      simp at hc
      omega
  have hcs (i j : Fin 4) (hi : i ∈ D.core) (hj : j ∉ D.core) :
      globalMassPairMass D C S i j ≤ Real.sqrt (D.L*α)*D.M^2 := by
    apply le_trans _ (nonfuture_core_side D Cres α H (hside j hj) hα i hi S hS hdis
      (fun b => globalOccurrencesOwn C b i) (fun b => hC b i hi) hcap)
    unfold globalMassPairMass
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro s _
    exact_mod_cast Finset.card_le_card (core_side_subset D C b s i j hi)
  by_cases hi : i ∈ D.core
  · by_cases hj : j ∈ D.core
    · apply le_trans _ (nonfuture_core_pair D Cres α H hα i j hi hj hij S hS
        (fun b => globalOccurrencesOwn C b i) (fun b => globalOccurrencesOwn C b j)
        (fun b => hC b i hi) (fun b => hC b j hj) hcap)
      unfold globalMassPairMass
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      exact_mod_cast Finset.card_le_card (core_pair_subset D C b s i j hi hj)
    · exact hcs i j hi hj
  · have hj := (some_core D.core hsize i j hij).resolve_left hi
    rw [pair_mass_symm]
    exact hcs j i hj hi

open Classical in
/-- A future key is charged only in its own current block. -/
theorem wrong_block_empty {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (key : GlobalOccurrencesKey J K) (hb : key.1 ≠ b) :
    (globalMassCovered D C b s).filter (fun a => globalOccurrencesFits D C b a key) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact hb (Finset.mem_filter.mp ha).2.1

/-- All pair and future costs account for the retained occurrences. -/
theorem covered_mass {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) :
    (∑ b : Fin J, ∑ s ∈ S b, ((globalMassCovered D C b s).card:ℝ)) ≤
      (∑ ij ∈ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)),
        globalMassPairMass D C S ij.1 ij.2) + ∑ key : GlobalOccurrencesKey J K, keyMass D C S key := by
  classical
  let P := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)
  let A := fun b s (ij : Fin 4 × Fin 4) =>
    (((globalMassCovered D C b s).filter (fun a => ¬ globalOccurrencesFuture D C b a ij.1 ∧ ¬ globalOccurrencesFuture D C b a ij.2)).card:ℝ)
  let B := fun b s (key : GlobalOccurrencesKey J K) =>
    (((globalMassCovered D C b s).filter (fun a => globalOccurrencesFits D C b a key)).card:ℝ)
  have hB (key : GlobalOccurrencesKey J K) : (∑ b : Fin J, ∑ s ∈ S b, B b s key) = keyMass D C S key := by
    rw [Finset.sum_eq_single key.1]
    · rfl
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro s _
      have h0 := wrong_block_empty D C b s key (Ne.symm hb)
      simp only [B]
      rw [h0]
      simp
    · simp
  calc
    _ ≤ ∑ b : Fin J, ∑ s ∈ S b, ((∑ ij ∈ P, A b s ij) + ∑ key : GlobalOccurrencesKey J K, B b s key) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      have h1 := block_classification_count D C b (globalMassCovered D C b s)
      refine ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_of_eq ?_)
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · have hinner (b : Fin J) : (∑ s ∈ S b, ∑ ij ∈ P, A b s ij) =
            ∑ ij ∈ P, ∑ s ∈ S b, A b s ij := Finset.sum_comm
        simp only [hinner]
        rw [Finset.sum_comm]
        <;> rfl
      · have hinner (b : Fin J) : (∑ s ∈ S b, ∑ key : GlobalOccurrencesKey J K, B b s key) =
            ∑ key : GlobalOccurrencesKey J K, ∑ s ∈ S b, B b s key := Finset.sum_comm
        simp only [hinner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun key _ => hB key)

/-- Account for every occurrence, including those discarded before the
nonfuture/future dichotomy. Overlap of key classes is harmless. -/
theorem total_mass {d J K : ℕ} (D : ProgressionFamily d)
    (Cres gap α κ : ℝ) (H : SparseHypotheses D Cres gap)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (hC : ∀ b i, i ∈ D.core → globalOccurrencesOwn C b i ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2)
    (hrole : ∀ b, ∀ i ∈ D.core,
      (∑ s ∈ S b, (((D.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card:ℝ)) ≤ κ*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b, (D.count s:ℝ)) ≤
      4*(J:ℝ)*κ*D.M^2 + 6*Real.sqrt (D.L*α)*D.M^2 +
        ∑ key : GlobalOccurrencesKey J K, keyMass D C S key := by
  classical
  let P := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)
  have hP : P.card = 6 := by
    have h : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)).card = 6 := by decide
    exact h
  let U := fun (b : Fin J) (s : ℤ) =>
    (((D.tuples s).filter (fun a => ∃ i ∈ D.core, a i ∉ globalOccurrencesOwn C b i)).card:ℝ)
  have hsplit (b : Fin J) (s : ℤ) : (D.count s:ℝ) = U b s + ((globalMassCovered D C b s).card:ℝ) := by
    have he : (D.tuples s).filter (fun a => ∃ i ∈ D.core, a i ∉ globalOccurrencesOwn C b i) =
        (D.tuples s).filter (fun a => ¬ ∀ i ∈ D.core, a i ∈ globalOccurrencesOwn C b i) := by
      ext a
      simp only [Finset.mem_filter]
      push_neg <;> rfl
    let F := (D.tuples s).filter (fun a => ∀ i ∈ D.core, a i ∈ globalOccurrencesOwn C b i)
    let G := (D.tuples s).filter (fun a => ¬ ∀ i ∈ D.core, a i ∈ globalOccurrencesOwn C b i)
    have hdis : Disjoint G F := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have huf : G ∪ F = D.tuples s := by
      ext a
      simp only [G,F,Finset.mem_union,Finset.mem_filter]
      tauto
    have hcard := Finset.card_union_of_disjoint hdis
    rw [huf] at hcard
    dsimp [U,globalMassCovered,ProgressionFamily.count]
    rw [he]
    exact_mod_cast hcard
  have hpair : (∑ ij ∈ P, globalMassPairMass D C S ij.1 ij.2) ≤ 6*Real.sqrt (D.L*α)*D.M^2 := by
    calc
      _ ≤ ∑ _ij ∈ P, Real.sqrt (D.L*α)*D.M^2 := by
        apply Finset.sum_le_sum
        intro ij hij
        exact nonfuture_pair D Cres gap α H hα C S hS hdis hC hcap ij.1 ij.2
          (ne_of_lt (Finset.mem_filter.mp hij).2)
      _ = _ := by simp [hP,mul_assoc]
  have hu := global_uncovered D C S κ hκ hrole
  have ht := covered_mass D C S
  calc
    _ = (∑ b : Fin J, ∑ s ∈ S b, U b s) + (∑ b : Fin J, ∑ s ∈ S b, ((globalMassCovered D C b s).card:ℝ)) := by
      exact (Finset.sum_congr rfl fun b _ => (Finset.sum_congr rfl fun s _ => hsplit b s).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib
    _ ≤ _ := by
      have hU : (∑ b : Fin J, ∑ s ∈ S b, U b s) ≤ 4*(J:ℝ)*κ*D.M^2 := hu
      change (∑ b : Fin J, ∑ s ∈ S b, ((globalMassCovered D C b s).card:ℝ)) ≤
        (∑ ij ∈ P, globalMassPairMass D C S ij.1 ij.2) + ∑ key : GlobalOccurrencesKey J K, keyMass D C S key at ht
      linarith only [hU,ht,hpair]

end TrilinearHilbert

/-!
# Neighborhood reserves

Instantiate the grid widths and derive the separation reserve
for the anchor translates.

## Main declarations

* Definitions: `neighborhoodReservesWidth`.
* Results: `width_bounds`, `neighborhood_sub`, `anchor_reserve`.
-/

namespace TrilinearHilbert

noncomputable def neighborhoodReservesWidth (h x : ℝ) : ℤ := Int.ceil (x/h)

theorem width_bounds (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x) :
    0 ≤ neighborhoodReservesWidth h x ∧ x ≤ h*(neighborhoodReservesWidth h x:ℝ) ∧ h*(neighborhoodReservesWidth h x:ℝ) < x+h := by
  have hlo := Int.le_ceil (x/h)
  have hhi := Int.ceil_lt_add_one (x/h)
  have hn : 0 ≤ (neighborhoodReservesWidth h x:ℝ) := (div_nonneg hx hh.le).trans hlo
  refine ⟨by exact_mod_cast hn,?_,?_⟩
  · have h := (div_le_iff₀ hh).mp hlo
    simpa [neighborhoodReservesWidth,mul_comm] using h
  · have h := (lt_div_iff₀ hh).mp (show (Int.ceil (x/h):ℝ) < (x+h)/h by
        rw [add_div,div_self hh.ne']; exact hhi)
    simpa [neighborhoodReservesWidth,mul_comm] using h

/-- A difference between two anchor translates in the same finite
neighborhood lies in the double-width neighborhood. -/
theorem neighborhood_sub {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K H : ℤ) (x y : ℝ) (hx : x ∈ neighborhoodUAux ζ h N K H)
    (hy : y ∈ neighborhoodUAux ζ h N K H) : x-y ∈ neighborhoodUAux ζ h N K (H+H) := by
  unfold neighborhoodUAux at *
  rw [sub_eq_add_neg]
  exact neighborhood_add _ _ H H x (-y) hx (neighborhood_neg _ _ H y hy)

/-- Quantitative separation of distinct anchors for the finite
neighborhood used in the small-growth construction. -/
theorem anchor_reserve {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (HD : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : Fin 4) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h) (N K H : ℤ)
    (hQ : 6*(((H+H)*N:ℤ):ℝ) ≤ D.Q) (hE : h*(((H+H)*K:ℤ):ℝ) ≤ D.Sig*R)
    (a b : ℝ) (ha : a ∈ occurrenceIntegrationAnchors D S i) (hb : b ∈ occurrenceIntegrationAnchors D S i)
    (hab : a ≠ b) : a-b ∉ neighborhoodUAux D.zeta h N K (H+H) := by
  intro hm
  obtain ⟨n,k,hn,hk,he⟩ := paperU_elim D.zeta h N K (H+H) (a-b) hm
  let j : Fin d → ℤ := fun z => -6*n z
  have hj : progressionShiftBound j D.Q := by
    intro z
    have hz : |(n z:ℝ)| ≤ (((H+H)*N:ℤ):ℝ) := by exact_mod_cast hn z
    dsimp [j]
    push_cast
    rw [abs_mul,abs_neg]
    norm_num
    exact (mul_le_mul_of_nonneg_left hz (by norm_num)).trans hQ
  have hshift : progressionShift j D.zeta = -6*progressionShift n D.zeta := by
    simp [j,progressionShift,Int.cast_mul,Finset.mul_sum,mul_assoc]
  have hsep := anchor_separated D Cres HD S hS i hi R hR hSig a b ha hb hab j hj
  rw [hshift,show a-b + -6*progressionShift n D.zeta = h*(k:ℝ) by linarith only [he]] at hsep
  have hk' : |(k:ℝ)| ≤ (((H+H)*K:ℤ):ℝ) := by exact_mod_cast hk
  have hbound : |h*(k:ℝ)| ≤ D.Sig*R := by
    rw [abs_mul,abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left hk' hh).trans hE
  exact (not_lt_of_ge hbound) hsep

end TrilinearHilbert

/-!
# Actual slab

Construct the slab on p.86 and discharge the local-fiber
collision premise in fiber_cover.

## Main declarations

* Definitions: `actualSlabSlab`.
* Results: `slab_mem`, `neighborhood_witness`, `fiber_localization`, `fiber_cross`, `actual_slab_slab_cover`.
-/

namespace TrilinearHilbert

/-- Finite slab; horizontal witnesses are bounded, rather than
an arbitrary predicate on a supplied set of triples. -/
noncomputable def actualSlabSlab {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) : Finset SlabIntegrationTriple := by
  classical
  exact ((iterSum B1 2).product ((iterSum B2 2).product (iterSum B3 2))).filter
    (fun x => ∃ n : Fin d → ℤ, progressionShiftBound n B ∧
      |(a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*progressionShift n ζ| ≤ W)

theorem slab_mem {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) (x : SlabIntegrationTriple) :
    x ∈ actualSlabSlab ζ a b c B1 B2 B3 B W ↔
      x.1 ∈ iterSum B1 2 ∧ x.2.1 ∈ iterSum B2 2 ∧
      x.2.2 ∈ iterSum B3 2 ∧ ∃ n : Fin d → ℤ, progressionShiftBound n B ∧
        |(a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*progressionShift n ζ| ≤ W := by
  classical
  simp [actualSlabSlab,Finset.mem_filter,Finset.mem_product,and_assoc]

/-- Uniform real bounds extracted from a finite grid neighborhood. There is no bound on the magnitude of the
frequencies. -/
theorem neighborhood_witness {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K t : ℤ) (A E x : ℝ) (hh : 0 ≤ h)
    (hA : ((t*N:ℤ):ℝ) ≤ A) (hE : h*((t*K:ℤ):ℝ) ≤ E)
    (hx : x ∈ neighborhoodUAux ζ h N K t) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ, progressionShiftBound n A ∧ |u| ≤ E ∧
      x = 6*progressionShift n ζ+u := by
  obtain ⟨n,k,hn,hk,he⟩ := paperU_elim ζ h N K t x hx
  refine ⟨n,h*(k:ℝ),?_,?_,he⟩
  · intro j
    have hb : |(n j:ℝ)| ≤ ((t*N:ℤ):ℝ) := by exact_mod_cast hn j
    exact hb.trans hA
  · rw [abs_mul,abs_of_nonneg hh]
    have hb : |(k:ℝ)| ≤ ((t*K:ℤ):ℝ) := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left hb hh).trans hE

/-- Third-coordinate localization for every point of a dependent
fiber of the slab. The first two box witnesses are extracted from the
finite neighborhoods, and the third coefficient is divided in Z. -/
theorem fiber_localization {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (a b c : ℤ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (N1 K1 t1 N2 K2 t2 : ℤ) (A E : ℝ) (hA : 0 ≤ A)
    (hN1 : ((t1*N1:ℤ):ℝ) ≤ A) (hN2 : ((t2*N2:ℤ):ℝ) ≤ A)
    (hK1 : h*((t1*K1:ℤ):ℝ) ≤ E) (hK2 : h*((t2*K2:ℤ):ℝ) ≤ E)
    (p q z : ℝ)
    (hz : z ∈ slabIntegrationFiber (actualSlabSlab ζ a b c B1 B2 B3 B W)
      (neighborhoodUAux ζ h N1 K1 t1) (neighborhoodUAux ζ h N2 K2 t2) p q) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ,
      z = -((a:ℝ)*p+(b:ℝ)*q)/(c:ℝ)+progressionShift n ζ+u ∧
      progressionShiftBound n (36*A+36*B) ∧ |u| ≤ W+6*E := by
  obtain ⟨x,hx,hxp,hxq,heq⟩ := (fiber_mem _ _ _ p q z).mp hz
  obtain ⟨_,_,_,m,hm,hw⟩ := (slab_mem ζ a b c B1 B2 B3 B W x).mp hx
  obtain ⟨n1,u1,hn1,hu1,he1⟩ := neighborhood_witness ζ h N1 K1 t1 A E (x.1-p) hh hN1 hK1 hxp
  obtain ⟨n2,u2,hn2,hu2,he2⟩ := neighborhood_witness ζ h N2 K2 t2 A E (x.2.1-q) hh hN2 hK2 hxq
  let e := (a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*progressionShift m ζ
  obtain ⟨n,u,he,hn,hu⟩ := localize_third_bounded ζ a b c ha hb hc hc3
    x.1 x.2.1 x.2.2 p q u1 u2 e A A B E E W n1 n2 m hA hA hB hn1 hn2 hm hu1 hu2 hw
    (by linarith only [he1]) (by linarith only [he2]) rfl
  refine ⟨n,u,?_,?_,?_⟩
  · rw [← heq]; exact he
  · intro j
    exact (hn j).trans_eq (by ring)
  · exact hu.trans_eq (by ring)

/-- Derive the cross-anchor exclusion required by the local packing
lemma. The two fiber values have a common affine center; it cancels. -/
theorem fiber_cross {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : ProgressionRole) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h)
    (N K t : ℤ) (A E V W center : ℝ)
    (hN : ((t*N:ℤ):ℝ) ≤ A) (hK : h*((t*K:ℤ):ℝ) ≤ E)
    (hQ : 2*V+6*A ≤ D.Q) (hErr : 2*W+E ≤ D.Sig*R)
    (a b p q : ℝ) (ha : a ∈ occurrenceIntegrationAnchors D S i) (hb : b ∈ occurrenceIntegrationAnchors D S i) (hab : a ≠ b)
    (n m : Fin d → ℤ) (u v : ℝ) (hn : progressionShiftBound n V) (hm : progressionShiftBound m V)
    (hu : |u| ≤ W) (hv : |v| ≤ W)
    (hp : p = center+progressionShift n D.zeta+u) (hq : q = center+progressionShift m D.zeta+v) :
    a+p-(b+q) ∉ neighborhoodUAux D.zeta h N K t := by
  intro hcoll
  obtain ⟨k,w,hk,hw,he⟩ := neighborhood_witness D.zeta h N K t A E _ hh hN hK hcoll
  let j : Fin d → ℤ := fun r => 1*n r + (-1)*m r + (-6)*k r
  have hj0 := shift_bound_linear 1 (-1) (-6) n m k V V A hn hm hk
  have hj : progressionShiftBound j D.Q := by
    intro r
    exact (hj0 r).trans (show |((1:ℤ):ℝ)| *V+|((-1:ℤ):ℝ)| *V+|((-6:ℤ):ℝ)| *A ≤ D.Q by norm_num; linarith only [hQ])
  have hshift : progressionShift j D.zeta = progressionShift n D.zeta-progressionShift m D.zeta-6*progressionShift k D.zeta := by
    unfold j
    rw [shift_linear]
    push_cast
    ring
  have heq : a-b+progressionShift j D.zeta=w-u+v := by rw [hshift]; linarith only [hp,hq,he]
  have hbound : |w-u+v| ≤ 2*W+E := by
    have hsub : |w-u| ≤ |w|+|u| := by
      simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le w (-u))
    linarith only [abs_add_le (w-u) v,hsub,hw,hu,hv]
  have hs := anchor_separated D Cres H S hS i hi R hR hSig a b ha hb hab j hj
  rw [heq] at hs
  exact (not_lt_of_ge (hbound.trans hErr)) hs

/-- Unlike slab_cover, this theorem derives
all third-coordinate covers and their cardinality from the annular slab. Only the upstream growth and
numerical reserve inequalities remain. -/
theorem actual_slab_slab_cover {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : ProgressionRole) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h)
    (a b c : ℤ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (B1 B2 B3 P1 P2 X Y : Finset ℝ) (B W r ρ c0 A E : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hr : 0 ≤ r) (hρ : 0 < ρ) (hc0 : 0 < c0)
    (N1 K1 t1 N2 K2 t2 N3 K3 t3 : ℤ)
    (ht3 : 0 ≤ t3) (hN3 : 0 ≤ N3) (hK3 : 0 ≤ K3)
    (hn1 : ((t1*N1:ℤ):ℝ) ≤ A) (hn2 : ((t2*N2:ℤ):ℝ) ≤ A)
    (hn3 : ((t3*N3:ℤ):ℝ) ≤ A)
    (hk1 : h*((t1*K1:ℤ):ℝ) ≤ E) (hk2 : h*((t2*K2:ℤ):ℝ) ≤ E)
    (hk3 : h*((t3*K3:ℤ):ℝ) ≤ E)
    (hQ : 2*(36*A+36*B)+6*A ≤ D.Q)
    (hErr : 2*(W+6*E)+E ≤ D.Sig*R)
    (hP1 : (P1.card:ℝ) ≤ r^2*D.M) (hP2 : (P2.card:ℝ) ≤ r^2*D.M)
    (hC1 : iterSum B1 2 ⊆ iteratedSumset P1 (neighborhoodUAux D.zeta h N1 K1 t1))
    (hC2 : iterSum B2 2 ⊆ iteratedSumset P2 (neighborhoodUAux D.zeta h N2 K2 t2))
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ D.M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ neighborhoodUAux D.zeta h N3 K3 t3)
    (hg : ((iteratedSumset X ((iterSum B3 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hAB : occurrenceIntegrationAnchors D S i ⊆ B3)
    (hcount : c0*ρ*D.M/D.L ≤ ((occurrenceIntegrationAnchors D S i).card:ℝ)) :
    ∃ C : Finset SlabIntegrationTriple, (C.card:ℝ) ≤ r^7*(D.L/(c0*ρ))*D.M^2 ∧
      ∀ x ∈ actualSlabSlab D.zeta a b c B1 B2 B3 B W, ∃ y ∈ C,
        x.1-y.1 ∈ neighborhoodUAux D.zeta h N1 K1 t1 ∧
        x.2.1-y.2.1 ∈ neighborhoodUAux D.zeta h N2 K2 t2 ∧
        x.2.2-y.2.2 ∈ neighborhoodUAux D.zeta h N3 K3 t3 := by
  classical
  let U := neighborhoodUAux D.zeta h N1 K1 t1
  let V := neighborhoodUAux D.zeta h N2 K2 t2
  let Z := neighborhoodUAux D.zeta h N3 K3 t3
  let slab := actualSlabSlab D.zeta a b c B1 B2 B3 B W
  let K := r^3*D.L/(c0*ρ)
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hz : (0:ℝ) ∈ Z := by
    unfold Z neighborhoodUAux
    apply neighborhood_zero _ _ _ ht3
    intro j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [hK3,hN3]
  have hneg : ∀ x ∈ Z, -x ∈ Z := by
    intro x hx
    unfold Z neighborhoodUAux at *
    exact neighborhood_neg _ _ _ x hx
  have hloc (p q : ℝ) : ∃ P : Finset ℝ, (P.card:ℝ) ≤ K ∧
      slabIntegrationFiber slab U V p q ⊆ iteratedSumset P Z := by
    let F := slabIntegrationFiber slab U V p q
    have hF : F ⊆ iterSum B3 2 := by
      intro z hz
      obtain ⟨x,hx,_,_,he⟩ := (fiber_mem slab U V p q z).mp hz
      rw [← he]
      exact ((slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).2.2.1
    have hcross : ∀ x ∈ occurrenceIntegrationAnchors D S i, ∀ y ∈ occurrenceIntegrationAnchors D S i,
        x ≠ y → ∀ z ∈ F, ∀ w ∈ F, x+z-(y+w) ∉ Z := by
      intro x hx y hy hxy z hz w hw
      obtain ⟨n,u,he,hn,hu⟩ := fiber_localization D.zeta h a b c ha hb hc hc3
        B1 B2 B3 B W hB hh N1 K1 t1 N2 K2 t2 A E hA hn1 hn2 hk1 hk2 p q z hz
      obtain ⟨m,v,hf,hm,hv⟩ := fiber_localization D.zeta h a b c ha hb hc hc3
        B1 B2 B3 B W hB hh N1 K1 t1 N2 K2 t2 A E hA hn1 hn2 hk1 hk2 p q w hw
      exact fiber_cross D Cres gap H S hS i hi R h hR hSig hh
        N3 K3 t3 A E (36*A+36*B) (W+6*E) (-((a:ℝ)*p+(b:ℝ)*q)/(c:ℝ))
        hn3 hk3 hQ hErr x y z w hx hy hxy n m u v hn hm hu hv he hf
    obtain ⟨P,_,hp,hcov⟩ := fiber_cover F (occurrenceIntegrationAnchors D S i) B3 Z X Y
      r D.M D.L ρ c0 hM hL hρ hc0 hr hX hY hYM hYdiff hg hz hneg hAB hF hcount hcross
    exact ⟨P,hp,hcov⟩
  obtain ⟨C,hcard,hcov⟩ := slab_cover P1 P2 U V Z slab K
    (fun x hx => hC1 ((slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).1)
    (fun x hx => hC2 ((slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).2.1)
    (fun p _ q _ => hloc p q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,?_,hcov⟩
  calc
    _ ≤ _ := hcard
    _ ≤ (r^2*D.M)*(r^2*D.M)*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul hP1 hP2 (by positivity) (by positivity)) hK
    _ = _ := by dsimp [K]; ring

end TrilinearHilbert

/-!
# Translated outputs

Derive the no-two-output property of the grid boxes.

## Main declarations

* Results: `same_translator_label`, `role_coeff_bound`, `form_bound`, `box_shift_bound`, `different_translators`, `different_same_box`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- Convert two memberships in the same grid box to a bounded
horizontal and scalar difference. -/
theorem box_difference {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K t : ℤ) (A E x y p : ℝ) (hh : 0 ≤ h)
    (hA : (((t+t)*N:ℤ):ℝ) ≤ A) (hE : h*(((t+t)*K:ℤ):ℝ) ≤ E)
    (hx : x-p ∈ neighborhoodUAux ζ h N K t) (hy : y-p ∈ neighborhoodUAux ζ h N K t) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ, progressionShiftBound n A ∧ |u| ≤ E ∧
      x-y = 6*progressionShift n ζ+u := by
  have hd := neighborhood_sub ζ h N K t (x-p) (y-p) hx hy
  rw [show (x-p)-(y-p)=x-y by ring] at hd
  exact neighborhood_witness ζ h N K (t+t) A E (x-y) hh hA hE hd

/-- Equal translators cannot place two different core labels in
one coordinate box. The combined finite neighborhood is the only source
of the shift and scalar error. -/
theorem same_translator_label {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (f g : ProgressionTuple) (hf : f ∈ D.tuples s) (hg : g ∈ D.tuples t)
    (i : ProgressionRole) (hi : i ∈ D.core) (a p h : ℝ) (hh : 0 ≤ h)
    (N K j : ℤ) (A E : ℝ)
    (hA : (((j+j)*N:ℤ):ℝ) ≤ A) (hE : h*(((j+j)*K:ℤ):ℝ) ≤ E)
    (hQ : 6*A ≤ D.Q) (hSig : E ≤ D.Sig*max (D.radius s) (D.radius t))
    (h1 : a+f i-p ∈ neighborhoodUAux D.zeta h N K j)
    (h2 : a+g i-p ∈ neighborhoodUAux D.zeta h N K j) : f i = g i := by
  by_contra hne
  obtain ⟨n,u,hn,hu,he⟩ := box_difference D.zeta h N K j A E (a+f i) (a+g i) p hh hA hE h1 h2
  let m : Fin d → ℤ := fun k => -6*n k
  have hm : progressionShiftBound m D.Q := by
    intro k
    calc
      |(m k:ℝ)| = 6*|(n k:ℝ)| := by simp [m,abs_mul]
      _ ≤ 6*A := mul_le_mul_of_nonneg_left (hn k) (by norm_num)
      _ ≤ D.Q := hQ
  have hshift : progressionShift m D.zeta = -6*progressionShift n D.zeta := by
    unfold progressionShift m
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hs' := H.separated i hi s hs t ht f hf g hg hne m hm
  rw [show f i-g i+progressionShift m D.zeta=u by rw [hshift]; linarith only [he]] at hs'
  exact (not_lt_of_ge (hu.trans hSig)) hs'

/-- Absolute value of each progression coefficient, independent of the
role choices. -/
theorem role_coeff_bound (i l : ProgressionRole) : |(i.val:ℝ)-(l.val:ℝ)| ≤ 3 := by
  have hi : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hl : (l.val:ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
  have hi0 : 0 ≤ (i.val:ℝ) := by positivity
  have hl0 : 0 ≤ (l.val:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A box difference across three roles has scalar residual at most
9E. This avoids treating the combined scalar reserve as an independent
geometric assumption. -/
theorem form_bound (T : Finset ProgressionRole) (l : ProgressionRole) (u : ProgressionTuple)
    (hT : T.card = 3) (E : ℝ) (hE : 0 ≤ E)
    (hu : ∀ i ∈ T, |u i| ≤ E) : |outputGeometryForm T l u| ≤ 9*E := by
  unfold outputGeometryForm
  calc
    _ ≤ ∑ i ∈ T, |((i.val:ℝ)-(l.val:ℝ))*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, 3*E := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (role_coeff_bound i l) (hu i hi) (abs_nonneg _) (by norm_num)
    _ = _ := by simp [hT] <;> ring

/-- Horizontal reserve of the same three-role form, including the four
annular witnesses. No magnitude bound on zeta is used. -/
theorem box_shift_bound {d : ℕ} (T : Finset ProgressionRole) (l : ProgressionRole)
    (hT : T.card = 3) (n : ProgressionRole → Fin d → ℤ) (m : Fin d → ℤ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ i ∈ T, progressionShiftBound (n i) A) (hm : progressionShiftBound m (4*B)) :
    progressionShiftBound (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j)
      (54*A+144*B) := by
  intro j
  push_cast
  have hform := form_bound T l (fun i => (n i j:ℝ)) hT A hA (fun i hi => hn i hi j)
  unfold outputGeometryForm at hform
  calc
    _ ≤ |6*(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))|+|36*(m j:ℝ)| := abs_add_le _ _
    _ = 6*|∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ)|+36*|(m j:ℝ)| := by
      rw [abs_mul,abs_mul]; norm_num
    _ ≤ 54*A+144*B := by
      linarith only [hform,hm j]

/-- Different translators are excluded by the pure-shift gap on
the rounded data (factor 50). Derive the linear-form reserves from the
coordinate witnesses; this works for every choice of three core roles. -/
theorem different_translators {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres 50) (T : Finset ProgressionRole) (l : ProgressionRole)
    (hT : T.card = 3) (hsub : T ⊆ D.core) (hl : l ∉ T)
    (s t v w : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales) (hv : v ∈ D.scales) (hw : w ∈ D.scales)
    (a b f g : ProgressionTuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hf : f ∈ D.tuples v) (hg : g ∈ D.tuples w)
    (Γ A E : ℝ) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (htgap : Γ*D.radius t ≤ D.radius s) (hvgap : Γ*D.radius v ≤ D.radius s)
    (hwgap : Γ*D.radius w ≤ D.radius s)
    (n : ProgressionRole → Fin d → ℤ) (u : ProgressionTuple)
    (hx : ∀ i ∈ T, a i-b i+f i-g i=6*progressionShift (n i) D.zeta+u i)
    (hn : ∀ i ∈ T, progressionShiftBound (n i) A) (hu : ∀ i ∈ T, |u i| ≤ E)
    (hQ : 54*A+144*D.B ≤ D.Q) (hscalar : 9*E ≤ D.μ*D.radius s/10) : False := by
  obtain ⟨n1,hn1,hlo1,hhi1⟩ := H.annular s hs a ha T hsub hT l hl
  obtain ⟨n2,hn2,hlo2,hhi2⟩ := H.annular t ht b hb T hsub hT l hl
  obtain ⟨n3,hn3,hlo3,hhi3⟩ := H.annular v hv f hf T hsub hT l hl
  obtain ⟨n4,hn4,hlo4,hhi4⟩ := H.annular w hw g hg T hsub hT l hl
  have hr (k : ℤ) : 0 < D.radius k := by unfold ProgressionFamily.radius; have hp := H.radius_pos; positivity
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  have hB : 0 ≤ D.B := by linarith [H.B_ge]
  have hb' : |outputGeometryResidual D T l b n2| ≤ D.ν*D.radius t := hhi2
  have hf' : |outputGeometryResidual D T l f n3| ≤ D.ν*D.radius v := hhi3
  have hg' : |outputGeometryResidual D T l g n4| ≤ D.ν*D.radius w := hhi4
  have hsmall := small_residuals D.μ D.ν (D.radius s) (D.radius t) (D.radius v) (D.radius w) Γ
    (outputGeometryResidual D T l b n2) (outputGeometryResidual D T l f n3) (outputGeometryResidual D T l g n4)
    H.mu_pos hν (hr s) hΓ hΓlarge htgap hvgap hwgap hb' hf' hg'
  let m : Fin d → ℤ := fun j => n1 j-n2 j+n3 j-n4 j
  let z : ProgressionTuple := fun i => a i-b i+f i-g i
  have hres := abs_annular_difference (outputGeometryResidual D T l a n1) (outputGeometryResidual D T l b n2)
    (outputGeometryResidual D T l f n3) (outputGeometryResidual D T l g n4) D.μ D.ν (D.radius s)
    H.mu_pos (H.mu_le.trans H.nu_ge) (hr s) hlo1 hhi1 hsmall
  have hres' : 9*D.μ*D.radius s/10 ≤ |outputGeometryResidual D T l z m| ∧
      |outputGeometryResidual D T l z m| ≤ 2*D.ν*D.radius s := by
    dsimp [z,m]
    rw [residual_difference]
    exact hres
  let p : Fin d → ℤ := fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j
  have hp0 := box_shift_bound T l hT n m A D.B hA hB hn
    (four_shift_bound n1 n2 n3 n4 D.B hn1 hn2 hn3 hn4)
  have hp : progressionShiftBound p D.Q := fun j => (hp0 j).trans hQ
  have he := box_linear_identity D T l z n u m hx
  exact relaxed_gap_excludes D Cres H s hs ⟨a,ha⟩ p hp
    (outputGeometryResidual D T l z m) (outputGeometryForm T l u) hres'.1 hres'.2
    ((form_bound T l u hT E hE hu).trans hscalar) he

/-- Extract every coordinate witness automatically from two outputs in
one grid box, then apply the different-translator exclusion. -/
theorem different_same_box {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres 50) (T : Finset ProgressionRole) (l : ProgressionRole)
    (hT : T.card = 3) (hsub : T ⊆ D.core) (hl : l ∉ T)
    (s t v w : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales) (hv : v ∈ D.scales) (hw : w ∈ D.scales)
    (a b f g : ProgressionTuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hf : f ∈ D.tuples v) (hg : g ∈ D.tuples w)
    (Γ A E h : ℝ) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hh : 0 ≤ h)
    (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (htgap : Γ*D.radius t ≤ D.radius s) (hvgap : Γ*D.radius v ≤ D.radius s)
    (hwgap : Γ*D.radius w ≤ D.radius s)
    (N K j : ProgressionRole → ℤ) (p : ProgressionTuple)
    (hn : ∀ i ∈ T, (((j i+j i)*N i:ℤ):ℝ) ≤ A)
    (hk : ∀ i ∈ T, h*(((j i+j i)*K i:ℤ):ℝ) ≤ E)
    (h1 : ∀ i ∈ T, a i+f i-p i ∈ neighborhoodUAux D.zeta h (N i) (K i) (j i))
    (h2 : ∀ i ∈ T, b i+g i-p i ∈ neighborhoodUAux D.zeta h (N i) (K i) (j i))
    (hQ : 54*A+144*D.B ≤ D.Q) (hscalar : 9*E ≤ D.μ*D.radius s/10) : False := by
  classical
  have hx (i : ProgressionRole) (hi : i ∈ T) : ∃ n : Fin d → ℤ, ∃ u : ℝ,
      progressionShiftBound n A ∧ |u| ≤ E ∧ a i-b i+f i-g i=6*progressionShift n D.zeta+u := by
    obtain ⟨n,u,hnb,hub,he⟩ := box_difference D.zeta h (N i) (K i) (j i) A E
      (a i+f i) (b i+g i) (p i) hh (hn i hi) (hk i hi) (h1 i hi) (h2 i hi)
    exact ⟨n,u,hnb,hub,by linarith only [he]⟩
  let n : ProgressionRole → Fin d → ℤ := fun i => if hi : i ∈ T then Classical.choose (hx i hi) else 0
  let u : ProgressionTuple := fun i => if hi : i ∈ T then Classical.choose (Classical.choose_spec (hx i hi)) else 0
  have hnu (i : ProgressionRole) (hi : i ∈ T) : progressionShiftBound (n i) A ∧ |u i| ≤ E ∧
      a i-b i+f i-g i=6*progressionShift (n i) D.zeta+u i := by
    simpa [n,u,hi] using Classical.choose_spec (Classical.choose_spec (hx i hi))
  exact different_translators D Cres H T l hT hsub hl s t v w hs ht hv hw a b f g ha hb hf hg
    Γ A E hΓ hA hE hΓlarge htgap hvgap hwgap n u (fun i hi => (hnu i hi).2.2)
    (fun i hi => (hnu i hi).1) (fun i hi => (hnu i hi).2.1) hQ hscalar

end TrilinearHilbert

/-!
# Slab output count

Connect the three-role slab, the indexed
translator/last-tuple outputs, and the finite box-count theorem.

## Main declarations

* Definitions: `slabOutputCountOutput`, `roleCenter`, `slabOutputCountFits`.
* Results: `two_sum_mem`, `projected_form`, `output_mem_slab`, `fits_roles`, `indexed_output_count`.
-/

namespace TrilinearHilbert

noncomputable def slabOutputCountOutput (i j k : ProgressionRole) (a f : ProgressionTuple) : SlabIntegrationTriple :=
  (a i+f i,a j+f j,a k+f k)

theorem two_sum_mem (B : Finset ℝ) (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) :
    a+b ∈ iterSum B 2 := by
  change a+b ∈ iteratedSumset B (iteratedSumset B {0})
  apply (mem_sumset _ _ _).mpr
  refine ⟨a,ha,b,?_,rfl⟩
  exact (mem_sumset _ _ _).mpr ⟨b,hb,0,Finset.mem_singleton_self 0,by simp⟩

theorem projected_form (i j k l : ProgressionRole) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (x : ProgressionTuple) :
    outputGeometryForm ({i,j,k}:Finset ProgressionRole) l x =
      ((i.val:ℝ)-(l.val:ℝ))*x i+((j.val:ℝ)-(l.val:ℝ))*x j+((k.val:ℝ)-(l.val:ℝ))*x k := by
  classical
  simp [outputGeometryForm,hij,hik,hjk] <;> ring

/-- The translated pair is in the slab: the two annular witnesses
add, so both the horizontal reserve and the upper radius are doubled. -/
theorem output_mem_slab {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (i j k l : ProgressionRole)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset ProgressionRole) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset ProgressionRole))
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a f : ProgressionTuple) (ha : a ∈ D.tuples s) (hf : f ∈ D.tuples t)
    (B1 B2 B3 : Finset ℝ) (hai : a i ∈ B1) (haj : a j ∈ B2) (hak : a k ∈ B3)
    (hfi : f i ∈ B1) (hfj : f j ∈ B2) (hfk : f k ∈ B3)
    (R : ℝ) (hr1 : D.radius s ≤ R) (hr2 : D.radius t ≤ R) :
    slabOutputCountOutput i j k a f ∈ actualSlabSlab D.zeta
      ((i.val:ℤ)-(l.val:ℤ)) ((j.val:ℤ)-(l.val:ℤ)) ((k.val:ℤ)-(l.val:ℤ))
      B1 B2 B3 (2*D.B) (2*D.ν*R) := by
  classical
  let T : Finset ProgressionRole := {i,j,k}
  have hcard : T.card=3 := by simp [T,hij,hik,hjk]
  obtain ⟨n,hn,hlo,hhi⟩ := H.annular s hs a ha T hT hcard l hl
  obtain ⟨m,hm,hlo',hhi'⟩ := H.annular t ht f hf T hT hcard l hl
  let p : Fin d → ℤ := fun q => n q+m q
  have hp : progressionShiftBound p (2*D.B) := by
    intro q
    change |((n q+m q:ℤ):ℝ)| ≤ 2*D.B
    push_cast
    linarith only [abs_add_le (n q:ℝ) (m q:ℝ),hn q,hm q]
  have hp' : progressionShift p D.zeta = progressionShift n D.zeta+progressionShift m D.zeta := by
    simp only [p,progressionShift,Int.cast_add,add_mul,Finset.sum_add_distrib]
  have hs' : 0 < D.radius s := by unfold ProgressionFamily.radius; have hz := H.radius_pos; positivity
  have ht' : 0 < D.radius t := by unfold ProgressionFamily.radius; have hz := H.radius_pos; positivity
  have haform := projected_form i j k l hij hik hjk a
  have hfform := projected_form i j k l hij hik hjk f
  change outputGeometryForm T l a = _ at haform
  change outputGeometryForm T l f = _ at hfform
  change |outputGeometryForm T l a+36*progressionShift n D.zeta| ≤ D.ν*D.radius s at hhi
  change |outputGeometryForm T l f+36*progressionShift m D.zeta| ≤ D.ν*D.radius t at hhi'
  apply (slab_mem _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨two_sum_mem B1 _ _ hai hfi,two_sum_mem B2 _ _ haj hfj,
    two_sum_mem B3 _ _ hak hfk,p,hp,?_⟩
  dsimp [slabOutputCountOutput]
  push_cast
  rw [hp']
  rw [haform] at hhi
  rw [hfform] at hhi'
  have hb := abs_le.mp hhi
  have hb' := abs_le.mp hhi'
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  apply abs_le.mpr
  constructor
  · nlinarith only [hb.1,hb'.1,mul_le_mul_of_nonneg_left hr1 hν,mul_le_mul_of_nonneg_left hr2 hν]
  · nlinarith only [hb.2,hb'.2,mul_le_mul_of_nonneg_left hr1 hν,mul_le_mul_of_nonneg_left hr2 hν]

/-- Turn a triple box into the role-indexed center used by the
collision lemma. The unused role is immaterial. -/
noncomputable def roleCenter (i j k : ProgressionRole) (p : SlabIntegrationTriple) : ProgressionTuple :=
  fun r => if r=i then p.1 else if r=j then p.2.1 else if r=k then p.2.2 else 0

def slabOutputCountFits {d : ℕ} (D : ProgressionFamily d) (i j k : ProgressionRole)
    (h : ℝ) (N K H : ProgressionRole → ℤ) (x p : SlabIntegrationTriple) : Prop :=
  x.1-p.1 ∈ neighborhoodUAux D.zeta h (N i) (K i) (H i) ∧
  x.2.1-p.2.1 ∈ neighborhoodUAux D.zeta h (N j) (K j) (H j) ∧
  x.2.2-p.2.2 ∈ neighborhoodUAux D.zeta h (N k) (K k) (H k)

theorem fits_roles {d : ℕ} (D : ProgressionFamily d) (i j k : ProgressionRole)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : ℝ) (N K H : ProgressionRole → ℤ)
    (a f : ProgressionTuple) (p : SlabIntegrationTriple) (hf : slabOutputCountFits D i j k h N K H (slabOutputCountOutput i j k a f) p) :
    ∀ r ∈ ({i,j,k}:Finset ProgressionRole), a r+f r-roleCenter i j k p r ∈
      neighborhoodUAux D.zeta h (N r) (K r) (H r) := by
  intro r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · simpa [roleCenter,slabOutputCountOutput,slabOutputCountFits] using hf.1
  · simpa [roleCenter,slabOutputCountOutput,slabOutputCountFits,Ne.symm hij] using hf.2.1
  · simpa [roleCenter,slabOutputCountOutput,slabOutputCountFits,Ne.symm hik,Ne.symm hjk] using hf.2.2

/-- The local counting step of p.87, now with translator scales
and last-range tuples. Its only geometry hypotheses are explicit
width/gap inequalities and the already constructed slab cover. -/
theorem indexed_output_count {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres 50) (i j k l : ProgressionRole)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset ProgressionRole) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset ProgressionRole))
    (S : Finset ℤ) (F : Finset ProgressionTuple) (a : ℤ → ProgressionTuple) (scale : ProgressionTuple → ℤ)
    (hS : S ⊆ D.scales) (ha : ∀ s ∈ S, a s ∈ D.tuples s)
    (hfs : ∀ f ∈ F, scale f ∈ D.scales) (hf : ∀ f ∈ F, f ∈ D.tuples (scale f))
    (h : ℝ) (N K J : ProgressionRole → ℤ) (Γ A E : ℝ)
    (hh : 0 ≤ h) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (hn : ∀ r ∈ ({i,j,k}:Finset ProgressionRole), (((J r+J r)*N r:ℤ):ℝ) ≤ A)
    (hk : ∀ r ∈ ({i,j,k}:Finset ProgressionRole), h*(((J r+J r)*K r:ℤ):ℝ) ≤ E)
    (hQ1 : 6*A ≤ D.Q) (hQ2 : 54*A+144*D.B ≤ D.Q)
    (hSig : ∀ f ∈ F, ∀ g ∈ F, E ≤ D.Sig*max (D.radius (scale f)) (D.radius (scale g)))
    (hscalar : ∀ s ∈ S, 9*E ≤ D.μ*D.radius s/10)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, t < s → Γ*D.radius t ≤ D.radius s)
    (hsmall : ∀ s ∈ S, ∀ f ∈ F, Γ*D.radius (scale f) ≤ D.radius s)
    (C : Finset SlabIntegrationTriple)
    (hcover : ∀ s ∈ S, ∀ f ∈ F, ∃ p ∈ C,
      slabOutputCountFits D i j k h N K J (slabOutputCountOutput i j k (a s) f) p) :
    S.card*F.card ≤ C.card := by
  classical
  let T : Finset ProgressionRole := {i,j,k}
  have hcard : T.card=3 := by simp [T,hij,hik,hjk]
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  have hneq (s : ℤ) (hs : s ∈ S) (t : ℤ) (ht : t ∈ S) (hst : t < s)
      (f : ProgressionTuple) (hfm : f ∈ F) (g : ProgressionTuple) (hgm : g ∈ F) (p : SlabIntegrationTriple)
      (hp : slabOutputCountFits D i j k h N K J (slabOutputCountOutput i j k (a s) f) p)
      (hq : slabOutputCountFits D i j k h N K J (slabOutputCountOutput i j k (a t) g) p) : False := by
    exact different_same_box D Cres H T l hcard hT hl s t (scale f) (scale g)
      (hS hs) (hS ht) (hfs f hfm) (hfs g hgm) (a s) (a t) f g (ha s hs) (ha t ht) (hf f hfm) (hf g hgm)
      Γ A E h hΓ hA hE hh hΓlarge (hgap s hs t ht hst) (hsmall s hs f hfm) (hsmall s hs g hgm)
      N K J (roleCenter i j k p) hn hk
      (fits_roles D i j k hij hik hjk h N K J (a s) f p hp)
      (fits_roles D i j k hij hik hjk h N K J (a t) g p hq) hQ2 (hscalar s hs)
  apply count_from_cover S F C (fun s f => slabOutputCountOutput i j k (a s) f)
    (slabOutputCountFits D i j k h N K J) hcover
  intro s hs f hfm t ht g hgm p _ hp hq
  have hst : s=t := by
    rcases lt_trichotomy t s with hlt | heq | hgt
    · exact False.elim (hneq s hs t ht hlt f hfm g hgm p hp hq)
    · exact heq.symm
    · exact False.elim (hneq t ht s hs hgt g hgm f hfm p hq hp)
  subst t
  have hlabels (r : ProgressionRole) (hr : r ∈ T) : f r=g r := by
    exact same_translator_label D Cres 50 H (scale f) (scale g) (hfs f hfm) (hfs g hgm)
      f g (hf f hfm) (hf g hgm) r (hT hr) (a s r) (roleCenter i j k p r) h hh
      (N r) (K r) (J r) A E (hn r hr) (hk r hr) hQ1 (hSig f hfm g hgm)
      (fits_roles D i j k hij hik hjk h N K J (a s) f p hp r hr)
      (fits_roles D i j k hij hik hjk h N K J (a s) g p hq r hr)
  exact ⟨rfl,H.pair_unique i (hT hi) j (hT hj) hij (scale f) (hfs f hfm) (scale g) (hfs g hgm)
    f (hf f hfm) g (hf g hgm) (hlabels i hi) (hlabels j hj)⟩

end TrilinearHilbert

/-!
# Uniform reserves

Explicit common numerical reserves for the neighborhoods
in pp.83–86.

## Main declarations

* Definitions: `reserveDim`, `reserveN`, `reserveK`, `reserveGamma`.
* Results: `N_bounds`, `K_bounds`, `double_box_bounds`, `shared_reserves`, `scalar_gap`, `gap_from_middle`.
-/

namespace TrilinearHilbert

noncomputable def reserveDim (d : ℕ) : ℝ := ((d:ℝ)+1)^2
noncomputable def reserveN (B : ℝ) : ℤ := Int.ceil (32*B)
noncomputable def reserveK (h ν R : ℝ) : ℤ := neighborhoodReservesWidth h (16*ν*R)

theorem N_bounds (B : ℝ) (hB : 1 ≤ B) :
    0 ≤ reserveN B ∧ 32*B ≤ (reserveN B:ℝ) ∧ (reserveN B:ℝ) ≤ 33*B := by
  have hlo := Int.le_ceil (32*B)
  have hhi := Int.ceil_lt_add_one (32*B)
  have h0 : 0 ≤ (reserveN B:ℝ) := by unfold reserveN; linarith only [hlo,hB]
  refine ⟨by exact_mod_cast h0, ?_, ?_⟩
  · exact hlo
  · unfold reserveN; linarith only [hhi,hB]

theorem K_bounds (h ν R : ℝ) (hh : 0 < h) (hν : 1 ≤ ν) (hR : 0 < R)
    (hsmall : h ≤ ν*R) :
    0 ≤ reserveK h ν R ∧ 16*ν*R ≤ h*(reserveK h ν R:ℝ) ∧
      h*(reserveK h ν R:ℝ) ≤ 17*ν*R := by
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨h0,hlo,hhi⟩ := width_bounds h (16*ν*R) hh (by positivity)
  exact ⟨h0,hlo,by unfold reserveK; linarith only [hhi,hsmall]⟩

/-- Covers use U(2H), whereas collisions use U(4H). The latter
bound is sufficient for either application. -/
theorem double_box_bounds (d : ℕ) (B h ν R Rf : ℝ) (H : ℕ)
    (hB : 1 ≤ B) (hh : 0 < h) (hν : 1 ≤ ν) (hR : 0 < R)
    (hsmall : h ≤ ν*R) (hRf : R ≤ Rf) (hH : H ≤ 100*(d+1)^2) :
    (((4*(H:ℤ))*reserveN B:ℤ):ℝ) ≤ 13200*reserveDim d*B ∧
    h*(((4*(H:ℤ))*reserveK h ν R:ℤ):ℝ) ≤ 6800*reserveDim d*ν*Rf := by
  have hD : 0 ≤ reserveDim d := by unfold reserveDim; positivity
  have hν0 : 0 ≤ ν := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hH' : (H:ℝ) ≤ 100*reserveDim d := by
    unfold reserveDim
    exact_mod_cast hH
  have hN := (N_bounds B hB).2.2
  obtain ⟨hK0,_,hK⟩ := K_bounds h ν R hh hν hR hsmall
  have hN0 : 0 ≤ (reserveN B:ℝ) := by exact_mod_cast (N_bounds B hB).1
  have hK0' : 0 ≤ (reserveK h ν R:ℝ) := by exact_mod_cast hK0
  have hK' : 0 ≤ h*(reserveK h ν R:ℝ) := mul_nonneg hh.le hK0'
  constructor
  · push_cast
    have hc := mul_le_mul hH' hN (by positivity : 0 ≤ (reserveN B:ℝ)) (by positivity : 0 ≤ 100*reserveDim d)
    nlinarith only [hc]
  · push_cast
    have hwidth : h*(reserveK h ν R:ℝ) ≤ 17*ν*Rf := hK.trans
      (mul_le_mul_of_nonneg_left hRf (by positivity))
    have hc := mul_le_mul hH' hwidth hK' (by positivity : 0 ≤ 100*reserveDim d)
    nlinarith only [hc]

/-- Shared constants for both the local slab theorem and output counting. R# is the largest second-range radius;
Rf bounds every future width. The constant 2,000,000 is deliberately nonoptimal. -/
theorem shared_reserves {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (HD : SparseHypotheses D Cres gap) (hC : 2000000 ≤ Cres)
    (R Rf : ℝ) (hR : 0 < R) (hRf : 0 ≤ Rf) (hf : Rf ≤ R) :
    let A := 13200*reserveDim d*D.B
    let E := 6800*reserveDim d*D.ν*Rf
    let W := 2*D.ν*R
    0 ≤ A ∧ 0 ≤ E ∧ 0 ≤ D.Sig ∧
    6*A ≤ D.Q ∧ 54*A+144*D.B ≤ D.Q ∧
    2*(36*A+36*(2*D.B))+6*A ≤ D.Q ∧
    2*(W+6*E)+E ≤ D.Sig*R := by
  dsimp
  have hd : 1 ≤ reserveDim d := by unfold reserveDim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hD0 : 0 ≤ reserveDim d := by linarith
  have hb := HD.B_ge
  have hv := HD.nu_ge
  have hB0 : 0 ≤ D.B := by linarith
  have hv0 : 0 ≤ D.ν := by linarith
  have hq : 2000000*reserveDim d*D.B ≤ D.Q := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ reserveDim d))
      (by linarith : 0 ≤ D.B)).trans HD.shift_reserve
  have hSig : 2000000*reserveDim d*D.ν ≤ D.Sig := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ reserveDim d))
      (by linarith : 0 ≤ D.ν)).trans HD.separation_reserve
  have hb' : D.B ≤ reserveDim d*D.B := by nlinarith only [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ D.B)]
  have hSig' := mul_le_mul_of_nonneg_right hSig hR.le
  have hv' : D.ν*R ≤ reserveDim d*D.ν*R := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ D.ν)) hR.le]
  have hE := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6800*reserveDim d*D.ν by positivity)
  refine ⟨by positivity,by positivity,by linarith [show 0 ≤ 2000000*reserveDim d*D.ν by positivity],?_,?_,?_,?_⟩ <;>
    nlinarith only [hq,hSig',hb',hv',hE,show 0 ≤ reserveDim d*D.B by positivity,
      show 0 ≤ reserveDim d*D.ν*R by positivity]

noncomputable def reserveGamma {d : ℕ} (D : ProgressionFamily d) : ℝ :=
  1000000*reserveDim d*D.ν/D.μ

/-- If the future radii lie below a selected translator by Gamma,
the doubled scalar box error is below the one-tenth annular margin. -/
theorem scalar_gap {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (HD : SparseHypotheses D Cres gap) (R Rf : ℝ) (hR : 0 < R)
    (hRf : 0 ≤ Rf) (hg : reserveGamma D*Rf ≤ R) :
    0 < reserveGamma D ∧ 30*D.ν ≤ D.μ*reserveGamma D ∧
      9*(6800*reserveDim d*D.ν*Rf) ≤ D.μ*R/10 := by
  have hD : 1 ≤ reserveDim d := by unfold reserveDim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hD0 : 0 ≤ reserveDim d := by linarith
  have hν := HD.nu_ge
  have hν0 : 0 ≤ D.ν := by linarith
  have hμ := HD.mu_pos
  have hG : D.μ*reserveGamma D = 1000000*reserveDim d*D.ν := by
    unfold reserveGamma
    field_simp [hμ.ne']
  have hg' := mul_le_mul_of_nonneg_left hg hμ.le
  have hg'' : 1000000*reserveDim d*D.ν*Rf ≤ D.μ*R := by
    rw [← hG]; nlinarith only [hg']
  refine ⟨by unfold reserveGamma; positivity, ?_, ?_⟩
  · rw [hG]
    nlinarith only [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ D.ν),hν]
  · nlinarith only [hg'',show 0 ≤ reserveDim d*D.ν*Rf by positivity]

theorem gap_from_middle {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (HD : SparseHypotheses D Cres gap) (S : Finset ℤ) (s t : ℤ) (k : ℕ)
    (hst : t < s) (hm : ∀ u ∈ S, t < u ∧ u < s) (hk : k ≤ S.card+1)
    (hΓ : reserveGamma D ≤ (2:ℝ)^k) :
    reserveGamma D*D.radius t ≤ D.radius s := by
  have hn := middle_gap S s t hm hst
  have hk' : (k:ℤ) ≤ s-t := by exact le_trans (by exact_mod_cast hk) hn
  have hr : 0 ≤ D.radius t := by unfold ProgressionFamily.radius; have h := HD.radius_pos; positivity
  exact (mul_le_mul_of_nonneg_right hΓ hr).trans (radius_gap D s t k HD.radius_pos hk')

end TrilinearHilbert

/-!
# Role growth

Obtain the per-role growth witnesses for a future cover
piece.

## Main declarations

* Results: `anchor_label_subset`, `role_growth`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

theorem anchor_label_subset {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (HD : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : ProgressionRole) (hi : i ∈ D.core) : occurrenceIntegrationAnchors D S i ⊆ D.labels i := by
  intro a ha
  obtain ⟨s,hs,u,hu,he⟩ := (anchor_mem D S i a).mp ha
  rw [← he]
  exact (HD.tuple_labels s (hS hs) u hu).1 i hi

/-- Use the first-range mass and the cover piece to construct X,Y
and all additive sumset covers. -/
theorem role_growth {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (HD : SparseHypotheses D Cres gap) (hC : 2000000 ≤ Cres)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (ρ K1 R Rf Ri h : ℝ) (hρ : 0 < ρ) (hK1 : 1 ≤ K1)
    (hR : 0 < R) (hRi : 0 < Ri) (hiR : Ri ≤ Rf) (hfuture : Rf ≤ R)
    (hh : 0 < h) (hsmall : h ≤ D.ν*Ri) (hRanchor : ∀ s ∈ S, R ≤ D.radius s)
    (hmass : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ))
    (B P : Finset ℝ) (hAB : occurrenceIntegrationAnchors D S i ⊆ B)
    (hP : (P.card:ℝ) ≤ K1*D.M)
    (hcover : denseCoverIntegrationDiff B ⊆ iteratedSumset P (neighborhoodUAux D.zeta h (reserveN D.B) (reserveK h D.ν Ri) 2)) :
    let r := 16*K1*D.L/ρ
    let A := 13200*reserveDim d*D.B
    let E := 6800*reserveDim d*D.ν*Rf
    let N := reserveN D.B
    let K := reserveK h D.ν Ri
    ∃ (J : ℤ) (X Y P2 : Finset ℝ),
      0 ≤ J ∧ 0 ≤ N ∧ 0 ≤ K ∧
      (((J+J)*N:ℤ):ℝ) ≤ A ∧ h*(((J+J)*K:ℤ):ℝ) ≤ E ∧
      X.Nonempty ∧ Y ⊆ X ∧ (X.card:ℝ) ≤ D.M*(Y.card:ℝ) ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ neighborhoodUAux D.zeta h N K J) ∧
      ((iteratedSumset X ((iterSum B 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ) ∧
      (P2.card:ℝ) ≤ r^2*D.M ∧ iterSum B 2 ⊆ iteratedSumset P2 (neighborhoodUAux D.zeta h N K J) := by
  classical
  dsimp only
  let N := reserveN D.B
  let K := reserveK h D.ν Ri
  let r := 16*K1*D.L/ρ
  let A := 13200*reserveDim d*D.B
  let E := 6800*reserveDim d*D.ν*Rf
  let anchors := occurrenceIntegrationAnchors D S i
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  have hK1n : 0 ≤ K1 := by linarith
  have hv0 : 0 ≤ D.ν := by linarith [HD.nu_ge]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 0 ≤ N := (N_bounds D.B HD.B_ge).1
  have hk : 0 ≤ K := (K_bounds h D.ν Ri hh HD.nu_ge hRi hsmall).1
  let w : Fin (d+1) → ℤ := Fin.cases K (fun _ : Fin d => N)
  let lam : Fin (d+1) → ℝ := Fin.cases h (fun u : Fin d => 6*D.zeta u)
  have hw : ∀ u, 0 ≤ w u := by
    intro u
    refine Fin.cases ?_ (fun v => ?_) u
    · exact hk
    · exact hn
  obtain ⟨H,hH,hHcap,hgrowth⟩ := neighborhood_small_growth w lam hw
  have hJ0 : 0 ≤ (H:ℤ)+(H:ℤ) := by positivity
  have hN0 : 0 ≤ (N:ℝ) := by exact_mod_cast hn
  have hK0 : 0 ≤ (K:ℝ) := by exact_mod_cast hk
  obtain ⟨hn4,hk4⟩ := double_box_bounds d D.B h D.ν Ri Rf H HD.B_ge hh HD.nu_ge hRi hsmall hiR hHcap
  change (((4*(H:ℤ))*N:ℤ):ℝ) ≤ A at hn4
  change h*(((4*(H:ℤ))*K:ℤ):ℝ) ≤ E at hk4
  have hn2 : ((((H:ℤ)+(H:ℤ))*N:ℤ):ℝ) ≤ A := by
    push_cast at hn4 ⊢
    nlinarith only [hn4,show 0 ≤ (H:ℝ)*(N:ℝ) by positivity]
  have hk2 : h*((((H:ℤ)+(H:ℤ))*K:ℤ):ℝ) ≤ E := by
    push_cast at hk4 ⊢
    nlinarith only [hk4,show 0 ≤ h*(H:ℝ)*(K:ℝ) by positivity]
  obtain ⟨_,hE0,hSig,hQ,_,_,herr⟩ := shared_reserves D Cres gap HD hC R Rf hR (hRi.le.trans hiR) hfuture
  change 6*A ≤ D.Q at hQ
  change 0 ≤ E at hE0
  change 2*(2*D.ν*R+6*E)+E ≤ D.Sig*R at herr
  have hE : E ≤ D.Sig*R := by nlinarith only [herr,hE0,show 0 ≤ D.ν*R by positivity]
  have hsep : ∀ a ∈ anchors, ∀ b ∈ anchors, a ≠ b →
      a-b ∉ neighborhoodU w lam ((H:ℤ)+(H:ℤ)) := by
    intro a ha b hb hab
    exact anchor_reserve D Cres gap HD S hS i hi R h hRanchor hSig hh.le N K H
      (by nlinarith only [hn2,hQ]) (hk2.trans hE) a b ha hb hab
  have hcount := anchor_count D Cres HD i j hi hj hij S hS ρ hmass
  change ρ*D.M/(8*D.L) ≤ (anchors.card:ℝ) at hcount
  have hcardpos : 0 < (anchors.card:ℝ) := lt_of_lt_of_le (by positivity) hcount
  have ha : anchors.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  have hAM : (anchors.card:ℝ) ≤ D.M :=
    (show (anchors.card:ℝ) ≤ (D.labels i).card by
      exact_mod_cast Finset.card_le_card (anchor_label_subset D Cres HD S hS i hi)).trans (HD.label_bound i hi)
  have hfactor : 2*(P.card:ℝ) ≤ r*(anchors.card:ℝ) := by
    have hprod := mul_le_mul_of_nonneg_left hcount hr
    have he : r*(ρ*D.M/(8*D.L)) = 2*K1*D.M := by
      dsimp [r]
      field_simp [hρ.ne',hL.ne'] <;> ring
    rw [he] at hprod
    linarith only [hP,hprod]
  obtain ⟨X,Y,hX,_,hY,hYM,hYdiff,hg,hcov⟩ :=
    sumset_covers w lam H anchors B P D.M r hM hr ha hAM (by positivity) hw
      hAB hsep hcover hgrowth hfactor
  obtain ⟨P2,_,hP2,hcov2⟩ := hcov 2
  refine ⟨(H:ℤ)+(H:ℤ),X,Y,P2,hJ0,hn,hk,?_,?_,hX,hY,hYM,hYdiff,hg 3,hP2,hcov2⟩
  · refine le_trans (le_of_eq ?_) (show (((4*(H:ℤ))*(reserveN D.B):ℤ):ℝ) ≤ _ from hn4)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (show h*(((4*(H:ℤ))*(reserveK h D.ν Ri):ℤ):ℝ) ≤ _ from hk4)
    push_cast
    ring

end TrilinearHilbert

/-!
# Combination count

Combine slab construction, membership of translated
last-range tuples, and indexed output counting with common reserves.

## Main declarations

* Results: `tenth_to_linear`, `count_actual_combination`, `linear_from_count`.
-/

namespace TrilinearHilbert

/-- Use rpow monotonicity to avoid any unstated uniformity in the constant. -/
theorem tenth_to_linear (ρ δ ell L K C : ℝ)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hell : 1 ≤ ell) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hm : ρ^10 ≤ C*δ*ell*K^7*L^9) :
    ρ ≤ C*ell*K*L*δ^(1/10:ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^10)^(1/10:ℝ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hC0 : 0 ≤ C := by linarith
  have he0 : 0 ≤ ell := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hA : 0 ≤ C*ell*K*L := by positivity
  have hδroot : (δ^(1/10:ℝ))^10 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have hC10 : C ≤ C^10 := by
    calc
      C = C*1 := by ring
      _ ≤ C*C^9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hC) (by positivity)
      _ = _ := by ring
  have he10 : ell ≤ ell^10 := by
    calc
      ell = ell*1 := by ring
      _ ≤ ell*ell^9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hell) (by positivity)
      _ = _ := by ring
  have hK10 : K^7 ≤ K^10 := by
    calc
      K^7 = K^7*1 := by ring
      _ ≤ K^7*K^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) (by positivity)
      _ = _ := by ring
  have hL10 : L^9 ≤ L^10 := by
    calc
      L^9 = L^9*1 := by ring
      _ ≤ L^9*L := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  have hprod : C*δ*ell*K^7*L^9 ≤ (C*ell*K*L*δ^(1/10:ℝ))^10 := by
    calc
      _ = (C*ell)*(K^7*L^9)*δ := by ring
      _ ≤ (C^10*ell^10)*(K^10*L^10)*δ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hC10 he10 (by positivity) (by positivity))
            (mul_le_mul hK10 hL10 (by positivity) (by positivity)) (by positivity) (by positivity)) hδ.le
      _ = _ := by simp only [mul_pow,hδroot]; ring
  have h := Real.rpow_le_rpow (show 0 ≤ ρ^10 by positivity) (hm.trans hprod) (by norm_num : 0 ≤ (1/10:ℝ))
  rw [hpow ρ hρ,hpow _ (by positivity)] at h
  exact h

/-- Local output count. Growth witnesses can be obtained using
role_growth; this theorem no longer assumes the slab size or the
injective assignment of outputs to boxes. -/
theorem count_actual_combination {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (HD : SparseHypotheses D Cres 50) (hC : 2000000 ≤ Cres)
    (i j k l : ProgressionRole) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset ProgressionRole) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset ProgressionRole))
    (U S : Finset ℤ) (F : Finset ProgressionTuple) (a : ℤ → ProgressionTuple) (scale : ProgressionTuple → ℤ)
    (hU : U ⊆ D.scales) (hS : S ⊆ D.scales) (hSn : S.Nonempty)
    (ha : ∀ s ∈ S, a s ∈ D.tuples s)
    (hfs : ∀ f ∈ F, scale f ∈ D.scales) (hf : ∀ f ∈ F, f ∈ D.tuples (scale f))
    (R Rf h ρ r c0 : ℝ) (hR : 0 < R) (hRf : 0 < Rf) (hfR : Rf ≤ R)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (hr : 0 ≤ r) (hc0 : 0 < c0)
    (hanchor : ∀ s ∈ U, R ≤ D.radius s)
    (hupperS : ∀ s ∈ S, D.radius s ≤ R) (hupperF : ∀ f ∈ F, D.radius (scale f) ≤ R)
    (hlowerF : ∀ f ∈ F, Rf ≤ D.radius (scale f))
    (hgap : ∀ s ∈ S, ∀ t ∈ S, t < s → reserveGamma D*D.radius t ≤ D.radius s)
    (hsmall : ∀ s ∈ S, ∀ f ∈ F, reserveGamma D*D.radius (scale f) ≤ D.radius s)
    (hfuture : ∀ s ∈ S, reserveGamma D*Rf ≤ D.radius s)
    (N K J : ProgressionRole → ℤ)
    (hN : ∀ u, 0 ≤ N u) (hK : ∀ u, 0 ≤ K u) (hJ : ∀ u, 0 ≤ J u)
    (hn : ∀ u ∈ ({i,j,k}:Finset ProgressionRole), (((J u+J u)*N u:ℤ):ℝ) ≤ 13200*reserveDim d*D.B)
    (hk : ∀ u ∈ ({i,j,k}:Finset ProgressionRole), h*(((J u+J u)*K u:ℤ):ℝ) ≤ 6800*reserveDim d*D.ν*Rf)
    (B1 B2 B3 P1 P2 X Y : Finset ℝ)
    (hmemS : ∀ s ∈ S, a s i ∈ B1 ∧ a s j ∈ B2 ∧ a s k ∈ B3)
    (hmemF : ∀ f ∈ F, f i ∈ B1 ∧ f j ∈ B2 ∧ f k ∈ B3)
    (hP1 : (P1.card:ℝ) ≤ r^2*D.M) (hP2 : (P2.card:ℝ) ≤ r^2*D.M)
    (hC1 : iterSum B1 2 ⊆ iteratedSumset P1 (neighborhoodUAux D.zeta h (N i) (K i) (J i)))
    (hC2 : iterSum B2 2 ⊆ iteratedSumset P2 (neighborhoodUAux D.zeta h (N j) (K j) (J j)))
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ D.M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ neighborhoodUAux D.zeta h (N k) (K k) (J k))
    (hg : ((iteratedSumset X ((iterSum B3 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hAB : occurrenceIntegrationAnchors D U k ⊆ B3)
    (hcount : c0*ρ*D.M/D.L ≤ ((occurrenceIntegrationAnchors D U k).card:ℝ)) :
    (S.card:ℝ)*(F.card:ℝ) ≤ r^7*(D.L/(c0*ρ))*D.M^2 := by
  classical
  let T : Finset ProgressionRole := {i,j,k}
  let A := 13200*reserveDim d*D.B
  let E := 6800*reserveDim d*D.ν*Rf
  let W := 2*D.ν*R
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  have hk' : k ∈ T := by simp [T]
  have hi' : i ∈ D.core := hT hi
  have hj' : j ∈ D.core := hT hj
  have hk'' : k ∈ D.core := hT hk'
  have hcoeff (u : ProgressionRole) : |(u.val:ℤ)-(l.val:ℤ)| ≤ 3 := by
    exact_mod_cast role_coeff_bound u l
  have hkl : k ≠ l := fun e => hl (e ▸ hk')
  have hc : (k.val:ℤ)-(l.val:ℤ) ≠ 0 := by
    intro hz
    apply hkl
    apply Fin.ext
    omega
  obtain ⟨hA,hE,hSig,hQ1,hQ2,hQ3,herr⟩ := shared_reserves D Cres 50 HD hC R Rf hR hRf.le hfR
  have hns (u : ProgressionRole) (hu : u ∈ T) : ((J u*N u:ℤ):ℝ) ≤ A := by
    have hm := hn u hu
    change (((J u+J u)*N u:ℤ):ℝ) ≤ A at hm
    push_cast at hm ⊢
    have h0 : 0 ≤ (J u:ℝ)*(N u:ℝ) := mul_nonneg (by exact_mod_cast hJ u) (by exact_mod_cast hN u)
    nlinarith only [hm,h0]
  have hks (u : ProgressionRole) (hu : u ∈ T) : h*((J u*K u:ℤ):ℝ) ≤ E := by
    have hm := hk u hu
    change h*(((J u+J u)*K u:ℤ):ℝ) ≤ E at hm
    push_cast at hm ⊢
    have h0 : 0 ≤ h*(J u:ℝ)*(K u:ℝ) := mul_nonneg (mul_nonneg hh (by exact_mod_cast hJ u)) (by exact_mod_cast hK u)
    nlinarith only [hm,h0]
  obtain ⟨C,hcard,hcov⟩ := actual_slab_slab_cover D Cres 50 HD U hU k hk'' R h hanchor hSig hh
    ((i.val:ℤ)-(l.val:ℤ)) ((j.val:ℤ)-(l.val:ℤ)) ((k.val:ℤ)-(l.val:ℤ)) (hcoeff i) (hcoeff j) hc (hcoeff k)
    B1 B2 B3 P1 P2 X Y (2*D.B) W r ρ c0 A E (by linarith [HD.B_ge]) hA hr hρ hc0
    (N i) (K i) (J i) (N j) (K j) (J j) (N k) (K k) (J k) (hJ k) (hN k) (hK k)
    (hns i hi) (hns j hj) (hns k hk') (hks i hi) (hks j hj) (hks k hk') hQ3 herr
    hP1 hP2 hC1 hC2 hX hY hYM hYdiff hg hAB hcount
  have hcover : ∀ s ∈ S, ∀ f ∈ F, ∃ p ∈ C,
      slabOutputCountFits D i j k h N K J (slabOutputCountOutput i j k (a s) f) p := by
    intro s hs f hfm
    obtain ⟨h1,h2,h3⟩ := hmemS s hs
    obtain ⟨h4,h5,h6⟩ := hmemF f hfm
    exact hcov _ (output_mem_slab D Cres 50 HD i j k l hij hik hjk hT hl s (scale f)
      (hS hs) (hfs f hfm) (a s) f (ha s hs) (hf f hfm) B1 B2 B3 h1 h2 h3 h4 h5 h6
      R (hupperS s hs) (hupperF f hfm))
  have hRpos (s : ℤ) : 0 < D.radius s := by
    unfold ProgressionFamily.radius
    have h := HD.radius_pos
    positivity
  obtain ⟨s0,hs0⟩ := hSn
  obtain ⟨hΓ,hΓlarge,_⟩ := scalar_gap D Cres 50 HD (D.radius s0) Rf (hRpos s0) hRf.le (hfuture s0 hs0)
  have hscalar : ∀ s ∈ S, 9*E ≤ D.μ*D.radius s/10 := by
    intro s hs
    exact (scalar_gap D Cres 50 HD (D.radius s) Rf (hRpos s) hRf.le (hfuture s hs)).2.2
  obtain ⟨_,_,_,_,_,_,herrf⟩ := shared_reserves D Cres 50 HD hC Rf Rf hRf hRf.le le_rfl
  have hEf : E ≤ D.Sig*Rf := by
    change 2*(2*D.ν*Rf+6*E)+E ≤ D.Sig*Rf at herrf
    nlinarith only [herrf,hE,show 0 ≤ D.ν*Rf by have h := HD.nu_ge; positivity]
  have hsame : ∀ f ∈ F, ∀ g ∈ F, E ≤ D.Sig*max (D.radius (scale f)) (D.radius (scale g)) := by
    intro f hfm g hgm
    exact hEf.trans (mul_le_mul_of_nonneg_left ((hlowerF f hfm).trans (le_max_left _ _)) hSig)
  have hcnt := indexed_output_count D Cres HD i j k l hij hik hjk hT hl S F a scale hS ha hfs hf
    h N K J (reserveGamma D) A E hh hΓ hA hE hΓlarge hn hk hQ1 hQ2 hsame hscalar hgap hsmall C hcover
  exact (show (S.card:ℝ)*(F.card:ℝ) ≤ C.card by exact_mod_cast hcnt).trans hcard

/-- Substitute the common growth budget r=16 K1 L/ρ and the
anchor constant 1/8 into the local slab estimate. -/
theorem linear_from_count (ρ δ ell L K M c q F : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 1 ≤ ell) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (hM : 0 < M) (hc : 0 < c)
    (hq : c*ρ/(δ*ell) ≤ q) (hF : c*ρ*M^2/L ≤ F)
    (hcount : q*F ≤ (16*K*L/ρ)^7*(L/((1/8:ℝ)*ρ))*M^2) :
    ρ ≤ max 1 ((8*16^7)/c^2)*ell*K*L*δ^(1/10:ℝ) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have he0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hK0 : 0 ≤ K := by linarith
  have heq : (16*K*L/ρ)^7*(L/((1/8:ℝ)*ρ))*M^2 =
      (8*16^7)*K^7*(L/ρ)^8*M^2 := by
    field_simp [hρ.ne'] <;> ring
  rw [heq] at hcount
  have h := combination_tenth_power ρ δ ell L K M c (8*16^7) q F
    hρ hδ he0 hL0 hK0 hM hc (by norm_num) hq hF hcount
  have hm : ρ^10 ≤ max 1 ((8*16^7)/c^2)*δ*ell*K^7*L^9 := by
    calc
      _ ≤ _ := h
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ((8*16^7)/c^2))
          (show 0 ≤ δ*ell*K^7*L^9 by positivity)
        nlinarith only [hh]
  exact tenth_to_linear ρ δ ell L K _ hρ.le hδ hell hL hK (le_max_left _ _) hm

end TrilinearHilbert

/-!
# Key restriction

Restrict the tuple record to one future key. This
makes the occurrence mass used in the four-range argument exactly the
one summed by total_mass, rather than a separate model count.

## Main declarations

* Definitions: `keyData`.
* Results: `key_hypotheses`, `key_tuple_eq`, `key_mass_eq`, `key_membership`.
-/

namespace TrilinearHilbert

noncomputable def keyData {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) : ProgressionFamily d :=
  residualDataRestrict D (fun s a => s ∈ S key.1 ∧
    (∀ i ∈ D.core, a i ∈ globalOccurrencesOwn C key.1 i) ∧ globalOccurrencesFits D C key.1 a key)

theorem key_hypotheses {d J K : ℕ} (D : ProgressionFamily d)
    (Cres gap : ℝ) (HD : SparseHypotheses D Cres gap)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : GlobalOccurrencesKey J K) :
    SparseHypotheses (keyData D C S key) Cres gap :=
  restrict_hypotheses D Cres HD _

open Classical in
theorem key_tuple_eq {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : GlobalOccurrencesKey J K)
    (s : ℤ) (hs : s ∈ S key.1) :
    (keyData D C S key).tuples s =
      (globalMassCovered D C key.1 s).filter (fun a => globalOccurrencesFits D C key.1 a key) := by
  classical
  ext a
  simp only [keyData,restrict_mem,globalMassCovered,Finset.mem_filter,hs,true_and]
  tauto

theorem key_mass_eq {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : GlobalOccurrencesKey J K) :
    (∑ s ∈ S key.1, ((keyData D C S key).count s:ℝ)) = keyMass D C S key := by
  classical
  unfold keyMass ProgressionFamily.count
  apply Finset.sum_congr rfl
  intro s hs
  rw [key_tuple_eq D C S key s hs]

/-- Every tuple in the restricted record supplies the three actual
future-cover memberships in its own key. -/
theorem key_membership {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : GlobalOccurrencesKey J K)
    (s : ℤ) (a : ProgressionTuple) (ha : a ∈ (keyData D C S key).tuples s) :
    s ∈ S key.1 ∧ globalOccurrencesFits D C key.1 a key := by
  have hx := (restrict_mem D _ s a).mp ha
  exact ⟨hx.2.1,hx.2.2.2⟩

end TrilinearHilbert

/-!
# Ordered blocks

Connect the greedy lists to finite block indexing. The recursion processes from the right, so only the first
block can be
unfinished; this is sufficient for the same uniform count.

## Main declarations

* Definitions: `blockSets`, `orderedBlocksPadded`.
* Results: `indexed_block_cap`, `padded_union`, `indexed_order`, `indexed_disjoint`, `indexed_union`, `indexed_mass`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

theorem mass_toFinset {A : Type*} [DecidableEq A] (w : A → ℝ)
    (xs : List A) (hn : xs.Nodup) : rangeMass w xs = ∑ a ∈ xs.toFinset, w a := by
  induction xs with
  | nil => simp [rangeMass]
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    simp only [rangeMass,List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1)]
    exact congrArg (fun x : ℝ => w a+x) (ih h.2)

theorem flatten_mass {A : Type*} (w : A → ℝ) (bs : List (List A)) :
    rangeMass w bs.flatten = rangeMass (rangeMass w) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons,mass_append]
    change rangeMass w b+rangeMass w bs.flatten = rangeMass w b+rangeMass (rangeMass w) bs
    rw [ih]

theorem list_lower {A : Type*} (w : A → ℝ) (xs : List A) (c : ℝ)
    (h : ∀ a ∈ xs, c ≤ w a) : (xs.length:ℝ)*c ≤ rangeMass w xs := by
  induction xs with
  | nil => simp [rangeMass]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [rangeMass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem list_mass_nonneg {A : Type*} (w : A → ℝ) (xs : List A)
    (h : ∀ a ∈ xs, 0 ≤ w a) : 0 ≤ rangeMass w xs := by
  simpa using list_lower w xs 0 h

/-- The count of greedy blocks is independent of the number of scales. -/
theorem counting_block_budget {d : ℕ} (D : ProgressionFamily d)
    (Cres gap α δ : ℝ) (H : SparseHypotheses D Cres gap)
    (hα : 0 < α) (hα1 : α ≤ 1) (hδ : δ ≤ α/2)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    ((countingBlocks D α δ).length:ℝ) ≤ 3*D.L/α := by
  classical
  let w : ℤ → ℝ := fun s => D.count s
  let bs := countingBlocks D α δ
  have hmass : rangeMass (rangeMass w) bs ≤ D.L*D.M^2 := by
    rw [← flatten_mass]
    change rangeMass w (countingBlocks D α δ).flatten ≤ _
    rw [counting_blocks_flatten D α δ]
    rw [mass_toFinset w _ (Finset.sort_nodup _ _)]
    simpa [w] using sparse_total_mass D Cres H δ i j hi hj hij
  have htail := (counting_blocks_mass D α δ (by linarith)).2
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 1 ≤ D.L := H.L_ge
  have hcap : 0 < α*D.M^2/2 := by positivity
  cases he : bs with
  | nil =>
    change (bs.length:ℝ) ≤ _
    rw [he]
    simp only [List.length_nil,Nat.cast_zero]
    positivity
  | cons b ts =>
    have hb : 0 ≤ rangeMass w b := list_mass_nonneg w b (fun _ _ => by positivity)
    have ht : (ts.length:ℝ)*(α*D.M^2/2) ≤ rangeMass (rangeMass w) ts := by
      apply list_lower
      intro a ha
      have hc : a ∈ (countingBlocks D α δ).tail := by change a ∈ bs.tail; rw [he]; exact ha
      have h := htail a hc
      change (α-δ)*D.M^2 < rangeMass w a at h
      nlinarith only [h,mul_le_mul_of_nonneg_right hδ (sq_nonneg D.M)]
    have hm := hmass
    rw [he] at hm
    change rangeMass w b+rangeMass (rangeMass w) ts ≤ _ at hm
    have hx : ((ts.length:ℝ)*α)*D.M^2 ≤ 2*D.L*D.M^2 := by nlinarith only [ht,hm,hb]
    have hstep := le_of_mul_le_mul_right hx (show 0 < D.M^2 by positivity)
    change (bs.length:ℝ) ≤ _
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (le_div_iff₀ hα).mpr
    nlinarith only [hstep,hα1,hL]

/-- A strictly descending concatenation orders every pair of different
blocks, without needing an assumption on their individual lengths. -/
theorem cross_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    ∀ x ∈ a, ∀ y ∈ b, y < x := by
  induction a with
  | nil => simp
  | cons u a ih =>
    have hp := List.pairwise_cons.mp h
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp.1 y (List.mem_append.mpr (Or.inr hy))
    · exact ih hp.2 x hx y hy

theorem left_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    a.Pairwise (· > ·) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hp := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy => hp.1 y (List.mem_append.mpr (Or.inl hy)),ih hp.2⟩

theorem right_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    b.Pairwise (· > ·) := by
  induction a with
  | nil => exact h
  | cons x a ih => exact ih (List.pairwise_cons.mp h).2

theorem strict_of_sorted (xs : List ℤ) (h : xs.Pairwise (· ≥ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· > ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    obtain ⟨hnhead,hntail⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail hntail⟩
    intro y hy
    have hne : x ≠ y := fun e => hnhead (e.symm ▸ hy)
    exact lt_of_le_of_ne (hhead y hy) (Ne.symm hne)

theorem strict_nodup (xs : List ℤ) (h : xs.Pairwise (· > ·)) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => (lt_irrefl x) (hhead x hx),ih htail⟩

theorem flatten_block_order (bs : List (List ℤ))
    (h : bs.flatten.Pairwise (· > ·)) :
    (∀ b ∈ bs, b.Pairwise (· > ·)) ∧
    bs.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    change (a++bs.flatten).Pairwise (· > ·) at h
    obtain ⟨hb,hp⟩ := ih (right_order a bs.flatten h)
    constructor
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact left_order b bs.flatten h
      · exact hb b hmem
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hp⟩
      intro b hmem x hx y hy
      exact cross_order a bs.flatten h x hx y (List.mem_flatten.mpr ⟨b,hmem,hy⟩)

/-- Blocks inherit strict descending order from the sparse scale list. -/
theorem block_order {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) :
    (∀ b ∈ countingBlocks D α δ, b.Pairwise (· > ·)) ∧
    (countingBlocks D α δ).Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) := by
  classical
  apply flatten_block_order
  rw [counting_blocks_flatten]
  exact strict_of_sorted _ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

noncomputable def blockSets {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ)
    (b : Fin (countingBlocks D α δ).length) : Finset ℤ :=
  ((countingBlocks D α δ).get b).toFinset

/-- Every indexed block lies in the sparse scales and satisfies the mass cap. -/
theorem indexed_block_cap {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) (hδα : δ ≤ α)
    (b : Fin (countingBlocks D α δ).length) :
    blockSets D α δ b ⊆ sparseScales D δ ∧
    (∑ s ∈ blockSets D α δ b, (D.count s:ℝ)) ≤ α*D.M^2 := by
  classical
  let bs := countingBlocks D α δ
  have hb : bs.get b ∈ bs := List.get_mem _ _
  have hn := strict_nodup _ ((block_order D α δ).1 _ hb)
  constructor
  · intro s hs
    have hs' : s ∈ bs.flatten := List.mem_flatten.mpr ⟨bs.get b,hb,by simpa [blockSets,bs] using hs⟩
    change s ∈ (countingBlocks D α δ).flatten at hs'
    rw [counting_blocks_flatten D α δ] at hs'
    simpa using hs'
  · change (∑ s ∈ (bs.get b).toFinset, (D.count s:ℝ)) ≤ _
    rw [← mass_toFinset _ _ hn]
    exact (counting_blocks_mass D α δ hδα).1 _ hb

noncomputable def orderedBlocksPadded {A : Type*} (ps : List (Finset A)) (K : ℕ)
    (k : Fin K) : Finset A := if h : k.val < ps.length then ps.get ⟨k.val,h⟩ else ∅

theorem padded_union {A : Type*} [DecidableEq A] (ps : List (Finset A)) (K : ℕ)
    (hK : ps.length ≤ K) (a : A) :
    (∃ k : Fin K, a ∈ orderedBlocksPadded ps K k) ↔ ∃ P ∈ ps, a ∈ P := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    unfold orderedBlocksPadded at hk
    split at hk
    · exact ⟨_,List.get_mem _ _,hk⟩
    · simp at hk
  · rintro ⟨P,hP,ha⟩
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hP
    let j : Fin K := ⟨k.val,lt_of_lt_of_le k.isLt hK⟩
    refine ⟨j,?_⟩
    subst hk
    simpa [orderedBlocksPadded,j,k.isLt] using ha

theorem indexed_order {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ)
    (b c : Fin (countingBlocks D α δ).length) (hbc : b < c)
    (s t : ℤ) (hs : s ∈ blockSets D α δ b) (ht : t ∈ blockSets D α δ c) : t < s := by
  classical
  let bs := countingBlocks D α δ
  have h := (block_order D α δ).2
  have hp : ∀ x ∈ bs.get b, ∀ y ∈ bs.get c, y < x := by
    change bs.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) at h
    exact (List.pairwise_iff_get.mp h) b c hbc
  exact hp s (by simpa [blockSets,bs] using hs) t (by simpa [blockSets,bs] using ht)

theorem indexed_disjoint {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ)
    (b c : Fin (countingBlocks D α δ).length) (hne : b ≠ c) :
    Disjoint (blockSets D α δ b) (blockSets D α δ c) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  rcases lt_or_gt_of_ne hne with h | h
  · exact (lt_irrefl s) (indexed_order D α δ b c h s s hs ht)
  · exact (lt_irrefl s) (indexed_order D α δ c b h s s ht hs)

/-- Every sparse scale appears in precisely one indexed block. -/
theorem indexed_union {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) (hδα : δ ≤ α) :
    (Finset.univ.biUnion (blockSets D α δ)) = sparseScales D δ := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hs
    exact (indexed_block_cap D α δ hδα b).1 hb
  · intro hs
    have hf : s ∈ (countingBlocks D α δ).flatten := by
      rw [counting_blocks_flatten]
      simpa using hs
    obtain ⟨B,hB,hsB⟩ := List.mem_flatten.mp hf
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hB
    subst hb
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,by simpa [blockSets] using hsB⟩

/-- Finite partition mass, with no sum over extra scales. -/
theorem indexed_mass {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) (hδα : δ ≤ α) :
    (∑ b : Fin (countingBlocks D α δ).length, ∑ s ∈ blockSets D α δ b, (D.count s:ℝ)) =
      ∑ s ∈ sparseScales D δ, (D.count s:ℝ) := by
  classical
  let S := blockSets D α δ
  let T := sparseScales D δ
  have hsubset : ∀ b, S b ⊆ T := fun b => (indexed_block_cap D α δ hδα b).1
  have he (b : Fin (countingBlocks D α δ).length) :
      (∑ s ∈ S b, (D.count s:ℝ)) = ∑ s ∈ T, if s ∈ S b then (D.count s:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : T.filter (fun s => s ∈ S b) = S b := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hs => ⟨hsubset b hs,hs⟩⟩
    rw [hf]
  calc
    _ = ∑ b : Fin (countingBlocks D α δ).length, ∑ s ∈ T, if s ∈ S b then (D.count s:ℝ) else 0 :=
      Finset.sum_congr rfl (fun b _ => he b)
    _ = ∑ s ∈ T, ∑ b : Fin (countingBlocks D α δ).length, if s ∈ S b then (D.count s:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s ∈ Finset.univ.biUnion S := by rw [indexed_union D α δ hδα]; exact hs
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hs'
      let F := Finset.univ.filter (fun c => s ∈ S c)
      have hf : F = {b} := by
        ext c
        simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hc
          by_contra hne
          exact (Finset.disjoint_left.mp (indexed_disjoint D α δ c b hne)) hc hb
        · rintro rfl; exact hb
      rw [← Finset.sum_filter]
      change (∑ c ∈ F, (D.count s:ℝ)) = _
      rw [hf]
      simp

end TrilinearHilbert

/-!
# Key ranges

Build the four ranges for a restricted key, and thin
its occupied second range using an absolute logarithmic budget.

## Main declarations

* Definitions: `keyRangesOccupied`, `scaleMass`.
* Results: `occupied_mass`, `four_actual_ranges`, `key_ranges`, `log_thinning`, `key_ranges_translators`.
-/

namespace TrilinearHilbert

noncomputable def keyRangesOccupied {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ) : Finset ℤ :=
  S.filter (fun s => 0 < D.count s)

noncomputable def scaleMass {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ) : ℝ :=
  ∑ s ∈ S, (D.count s:ℝ)

theorem occupied_mass {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ) :
    scaleMass D (keyRangesOccupied D S) = scaleMass D S := by
  classical
  unfold scaleMass keyRangesOccupied
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rfl
  · have he : D.count s = 0 := by omega
    simp [he]

/-- Output four ordered finite sets. -/
theorem four_actual_ranges {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ)
    (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hM : 0 < D.M)
    (hcap : ∀ s ∈ S, (D.count s:ℝ) ≤ δ*D.M^2)
    (hmass : scaleMass D S = ρ*D.M^2) (hlarge : 8*δ ≤ ρ) :
    ∃ A B C F : Finset ℤ,
      A ∪ B ∪ C ∪ F = keyRangesOccupied D S ∧
      (∀ s ∈ A, ∀ t ∈ B ∪ C ∪ F, t < s) ∧
      (∀ s ∈ B, ∀ t ∈ C ∪ F, t < s) ∧
      (∀ s ∈ C, ∀ t ∈ F, t < s) ∧
      (∀ V ∈ [A,B,C,F], ρ*D.M^2/8 ≤ scaleMass D V ∧ ρ/(8*δ) ≤ (V.card:ℝ)) := by
  classical
  let O := keyRangesOccupied D S
  let xs := O.sort (· ≥ ·)
  let w : ℤ → ℝ := fun s => D.count s
  have hn : xs.Nodup := Finset.sort_nodup _ _
  have hsorted := strict_of_sorted xs (Finset.pairwise_sort _ _) hn
  have hmass' : rangeMass w xs = ρ*D.M^2 := by
    rw [mass_toFinset w xs hn]
    change (∑ s ∈ xs.toFinset, (D.count s:ℝ)) = _
    have hset : xs.toFinset = O := by simp [xs]
    rw [hset]
    change scaleMass D O = _
    exact (occupied_mass D S).trans hmass
  have hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ*D.M^2 := by
    intro a ha
    have ho : a ∈ O := by simpa [xs] using ha
    exact ⟨by positivity,hcap a (Finset.mem_filter.mp ho).1⟩
  obtain ⟨a,b,c,f,he,ha,hb,hc,hf⟩ := four_ranges w xs (δ*D.M^2)
    (by positivity) hw (by rw [hmass']; nlinarith only [mul_le_mul_of_nonneg_right hlarge (sq_nonneg D.M)])
  have hp : (a++(b++(c++f))).Pairwise (· > ·) := by
    rw [he] at hsorted
    simpa only [List.append_assoc] using hsorted
  have htail := right_order a (b++(c++f)) hp
  have htail' := right_order b (c++f) htail
  have hca := cross_order a (b++(c++f)) hp
  have hcb := cross_order b (c++f) htail
  have hcc := cross_order c f htail'
  have na := strict_nodup a (left_order a (b++(c++f)) hp)
  have nb := strict_nodup b (left_order b (c++f) htail)
  have nc := strict_nodup c (left_order c f htail')
  have nf := strict_nodup f (right_order c f htail')
  have hset : a.toFinset ∪ b.toFinset ∪ c.toFinset ∪ f.toFinset = O := by
    ext s
    have hh : s ∈ xs ↔ s ∈ O := by simp [xs]
    rw [he] at hh
    simpa [Finset.mem_union,List.mem_append] using hh
  have hm (u : List ℤ) (hu : u.Nodup) (hh : rangeMass w xs/8 ≤ rangeMass w u)
      (hsub : u.toFinset ⊆ O) : ρ*D.M^2/8 ≤ scaleMass D u.toFinset ∧
        ρ/(8*δ) ≤ (u.toFinset.card:ℝ) := by
    rw [hmass',mass_toFinset w u hu] at hh
    refine ⟨hh,occupied_count w u.toFinset δ D.M ρ hδ hM ?_ hh⟩
    intro s hs
    exact hcap s (Finset.mem_filter.mp (hsub hs)).1
  have hsub (V : Finset ℤ) (hV : V ∈ [a.toFinset,b.toFinset,c.toFinset,f.toFinset]) : V ⊆ O := by
    intro s hs
    rw [← hset]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hV
    rcases hV with rfl | rfl | rfl | rfl <;> simp [hs]
  refine ⟨a.toFinset,b.toFinset,c.toFinset,f.toFinset,hset,?_,?_,?_,?_⟩
  · intro s hs t ht
    exact hca s (by simpa using hs) t (by simpa [Finset.mem_union,List.mem_append,or_assoc] using ht)
  · intro s hs t ht
    exact hcb s (by simpa using hs) t (by simpa [Finset.mem_union,List.mem_append] using ht)
  · intro s hs t ht
    exact hcc s (by simpa using hs) t (by simpa using ht)
  · intro V hV
    have hVo := hsub V hV
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hV
    rcases hV with rfl | rfl | rfl | rfl
    · exact hm a na ha hVo
    · exact hm b nb hb hVo
    · exact hm c nc hc hVo
    · exact hm f nf hf hVo

/-- Instantiate the four-range construction for each future key. All sizes use the restricted key record and agree
with keyMass. -/
theorem key_ranges {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hM : 0 < D.M)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hm : keyMass D C S key = ρ*D.M^2) (hlarge : 8*δ ≤ ρ) :
    let E := keyData D C S key
    ∃ A B G F : Finset ℤ,
      A ∪ B ∪ G ∪ F = keyRangesOccupied E (S key.1) ∧
      (∀ s ∈ A, ∀ t ∈ B ∪ G ∪ F, t < s) ∧
      (∀ s ∈ B, ∀ t ∈ G ∪ F, t < s) ∧
      (∀ s ∈ G, ∀ t ∈ F, t < s) ∧
      (∀ V ∈ [A,B,G,F], ρ*D.M^2/8 ≤ scaleMass E V ∧ ρ/(8*δ) ≤ (V.card:ℝ)) := by
  classical
  dsimp only
  apply four_actual_ranges (keyData D C S key) (S key.1) δ ρ hδ hρ hM _ _ hlarge
  · intro s hs
    have hc : (keyData D C S key).count s ≤ D.count s := by
      apply Finset.card_le_card
      intro a ha
      exact ((restrict_mem D _ s a).mp ha).1
    exact (show ((keyData D C S key).count s:ℝ) ≤ D.count s by exact_mod_cast hc).trans (hcap s hs)
  · exact (key_mass_eq D C S key).trans hm

/-- An explicit uniform logarithmic thinning budget, with the constants
from reserveGamma. The ceiling is taken in Nat, independent of all depths. -/
theorem log_thinning {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) :
    ∃ k : ℕ, reserveGamma D ≤ (2:ℝ)^k ∧ (2*k+1:ℝ) ≤ 43*sparseLogFactor D ∧ 1 ≤ sparseLogFactor D := by
  let x := reserveDim d*D.ν/D.μ
  have hx : 0 < x := by dsimp [x,reserveDim]; have hν := H.nu_ge; have hμ := H.mu_pos; positivity
  have hG : reserveGamma D = 1000000*x := by dsimp [reserveGamma,x]; ring
  have hGp : 0 < reserveGamma D := by rw [hG]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := ⌈Real.log (reserveGamma D)/Real.log 2⌉₊
  have hceil : Real.log (reserveGamma D)/Real.log 2 ≤ (k:ℝ) := Nat.le_ceil _
  have hp : reserveGamma D ≤ (2:ℝ)^k := by
    by_contra h
    have hh := Real.log_lt_log (by positivity : 0 < (2:ℝ)^k) (lt_of_not_ge h)
    rw [Real.log_pow] at hh
    have h := (div_le_iff₀ hl2).mp hceil
    nlinarith only [hh,h]
  have hx1 : 1 ≤ x := by
    apply (le_div_iff₀ H.mu_pos).mpr
    have hd : 1 ≤ reserveDim d := by unfold reserveDim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hn := mul_le_mul_of_nonneg_right hd (show 0 ≤ D.ν by linarith [H.nu_ge])
    nlinarith only [H.mu_le,H.nu_ge,hn]
  have hlog0 : 0 ≤ Real.log (reserveGamma D)/Real.log 2 := by
    apply div_nonneg _ hl2.le
    apply Real.log_nonneg
    rw [hG]
    linarith only [hx1]
  have hk : (k:ℝ) < Real.log (reserveGamma D)/Real.log 2+1 := Nat.ceil_lt_add_one hlog0
  have hlc : Real.log 1000000 ≤ 20*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (1000000:ℝ)) (by norm_num : (1000000:ℝ) ≤ 2^20)
    rwa [Real.log_pow] at h
  have hlx : Real.log x ≤ Real.log (2+x) := Real.log_le_log hx (by linarith)
  have hell : sparseLogFactor D = 1+Real.log (2+x)/Real.log 2 := rfl
  have he1 : 1 ≤ sparseLogFactor D := by
    rw [hell]
    have h := div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2+x)) hl2.le
    linarith
  have hlog : Real.log (reserveGamma D)/Real.log 2 ≤ 20+Real.log (2+x)/Real.log 2 := by
    rw [hG,Real.log_mul (by norm_num : (1000000:ℝ) ≠ 0) hx.ne']
    apply (div_le_iff₀ hl2).mpr
    have he := (div_mul_cancel₀ (Real.log (2+x)) hl2.ne')
    nlinarith only [hlc,hlx,he]
  refine ⟨k,hp,?_,he1⟩
  rw [hell] at he1 ⊢
  linarith only [hk,hlog,he1]

/-- Thin an occupied second range; every chosen scale has a
witness tuple. No separate nonemptiness or count oracle is required. -/
theorem key_ranges_translators {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (B : Finset ℤ) (δ ρ : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hocc : ∀ s ∈ B, 0 < D.count s)
    (hB : ρ/(8*δ) ≤ (B.card:ℝ)) :
    ∃ P : Finset ℤ, P ⊆ B ∧ P.Nonempty ∧
      (∀ s ∈ P, (D.tuples s).Nonempty) ∧
      (∀ s ∈ P, ∀ t ∈ P, t < s → reserveGamma D*D.radius t ≤ D.radius s) ∧
      ρ/(344*δ*sparseLogFactor D) ≤ (P.card:ℝ) := by
  classical
  obtain ⟨k,hΓ,hk,hell⟩ := log_thinning D Cres gap H
  obtain ⟨P,hP,hsep,hcount⟩ := thin_scales B k
  have hc : (B.card:ℝ) ≤ (P.card:ℝ)*(2*(k:ℝ)+1) := by exact_mod_cast hcount
  have hp := mul_le_mul_of_nonneg_left hk (show 0 ≤ (P.card:ℝ) by positivity)
  have hd : 0 < 344*δ*sparseLogFactor D := by positivity
  have hmass : ρ/(344*δ*sparseLogFactor D) ≤ (P.card:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have h1 := (div_le_iff₀ (show 0 < 8*δ by positivity)).mp (hB.trans (hc.trans hp))
    nlinarith only [h1]
  refine ⟨P,hP,Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ/(344*δ*sparseLogFactor D)) hmass)),?_,?_,hmass⟩
  · intro s hs
    exact Finset.card_pos.mp (hocc s (hP hs))
  · intro s hs t ht hst
    have hsep' := hsep s hs t ht (ne_of_gt hst)
    rw [abs_of_nonneg (by omega : 0 ≤ s-t)] at hsep'
    have hr : 0 ≤ D.radius t := by unfold ProgressionFamily.radius; have hh := H.radius_pos; positivity
    exact (mul_le_mul_of_nonneg_right hΓ hr).trans (radius_gap D s t k H.radius_pos (by omega))

end TrilinearHilbert

/-!
# Cover index

Turn the per-block cover list into the finite index
family consumed by global occurrence accounting. The chosen common
cover budget is independent of every label and scale cardinality.

## Main declarations

* Definitions: `coverBudget`, `blockRadius`.
* Results: `rounded_block_cover_index`, `radius_mono`, `cover_index_radius_pos`, `block_radius_witness`, `block_radius_bounds`, `all_block_covers`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def coverBudget (L κ : ℝ) : ℕ := ⌈20480000*(L/κ)^6⌉₊

theorem cover_budget_bounds (L κ : ℝ) (hL : 1 ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    1 ≤ (coverBudget L κ:ℝ) ∧
    5*(L/κ) ≤ (coverBudget L κ:ℝ) ∧
    20480000*(L/κ)^5 ≤ (coverBudget L κ:ℝ) ∧
    (coverBudget L κ:ℝ) ≤ 20480001*(L/κ)^6 := by
  have hx : 1 ≤ L/κ := (le_div_iff₀ hκ).mpr (by linarith)
  have hx0 : 0 ≤ L/κ := by linarith
  have h5 : 1 ≤ (L/κ)^5 := one_le_pow₀ hx
  have h6 : 1 ≤ (L/κ)^6 := one_le_pow₀ hx
  have h56 : (L/κ)^5 ≤ (L/κ)^6 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (L/κ)^5 by positivity)]
  have h16 : L/κ ≤ (L/κ)^6 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h5 hx0]
  have hlo : 20480000*(L/κ)^6 ≤ (coverBudget L κ:ℝ) := Nat.le_ceil _
  have hhi : (coverBudget L κ:ℝ) < 20480000*(L/κ)^6+1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hlo,hhi,h56,h16,h6,hx0]

/-- Every core role has two other core roles and an excluded role. -/
theorem other_roles (core : Finset ProgressionRole) (hcard : core.card=3 ∨ core.card=4)
    (i : ProgressionRole) (hi : i ∈ core) :
    ∃ j k l : ProgressionRole, j ∈ core ∧ k ∈ core ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  classical
  have h : 1 < (core.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    rcases hcard with h | h <;> omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp h
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have hT : ({i,j,k}:Finset ProgressionRole).card=3 := by simp [Ne.symm hj'.1,Ne.symm hk'.1,hjk]
  have hl : ∃ l : ProgressionRole, l ∉ ({i,j,k}:Finset ProgressionRole) := by
    by_contra! hn
    have he : ({i,j,k}:Finset ProgressionRole) = Finset.univ := by ext x; simp [hn x]
    rw [he] at hT
    norm_num at hT
  obtain ⟨l,hl⟩ := hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ⟨j,k,l,hj'.2,hk'.2,Ne.symm hj'.1,Ne.symm hk'.1,hjk,hl.1,hl.2.1,hl.2.2⟩

/-- One rounded block/role has an indexed cover with the same
residual mass bound as its unpadded cover list. -/
theorem rounded_block_cover_index {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (hc : 0 < Cres) (G : GridBudget D h)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i : ProgressionRole) (hi : i ∈ D.core)
    (κ R : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R)
    (hupper : ∀ s ∈ S, D.radius s ≤ R) (hsmall : h ≤ 2*D.ν*R) :
    let E := gridData D h
    let K := coverBudget D.L κ
    ∃ C : Fin K → Finset ℝ,
      (∀ a : Fin K, C a ⊆ E.labels i ∧ ∃ P : Finset ℝ,
        (P.card:ℝ) ≤ (K:ℝ)*E.M ∧ denseCoverIntegrationDiff (C a) ⊆
          iteratedSumset P (neighborhoodUAux E.zeta h (reserveN E.B) (reserveK h E.ν R) 2)) ∧
      (∑ s ∈ S, (((E.tuples s).filter (fun a => ¬ ∃ k : Fin K, a i ∈ C k)).card:ℝ)) ≤ κ*E.M^2 := by
  classical
  dsimp only
  let E := gridData D h
  let K := coverBudget D.L κ
  let N := reserveN E.B
  let W := reserveK h E.ν R
  have HE := grid_hypotheses D Cres h H hc G
  obtain ⟨j,k,l,hj,hk,hij,hik,hjk,hli,hlj,hlk⟩ := other_roles D.core H.core_card i hi
  have hN : 24*D.B ≤ (N:ℝ) := by
    have hb := (N_bounds D.B H.B_ge).2.1
    change 24*D.B ≤ (reserveN D.B:ℝ)
    linarith only [hb,H.B_ge]
  have hW : 8*D.ν*R ≤ h*(W:ℝ) := by
    have hw := (K_bounds h E.ν R G.positive HE.nu_ge hR hsmall).2.1
    change 16*(2*D.ν)*R ≤ h*(W:ℝ) at hw
    nlinarith only [hw,mul_nonneg (show 0 ≤ D.ν by linarith [H.nu_ge]) hR.le]
  obtain ⟨ps,A,hA,hm,hps,hcov,hbudget⟩ := grid_block_covers D Cres h H hc G S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk κ R hκ hR.le hupper N W hN hW
  obtain ⟨hK1,hKlen,hKcent,hKmax⟩ := cover_budget_bounds D.L κ H.L_ge hκ hκ1
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hlen : ps.length ≤ K := by
    change (ps.length:ℝ)*((κ/D.L)*D.M/5) ≤ D.M at hbudget
    have ht : (ps.length:ℝ) ≤ 5*(D.L/κ) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < (κ/D.L)*D.M/5 by positivity)
      have he : 5*(D.L/κ)*((κ/D.L)*D.M/5)=D.M := by field_simp [hκ.ne',hL.ne'] <;> ring
      rwa [he]
    exact_mod_cast ht.trans hKlen
  let C : Fin K → Finset ℝ := orderedBlocksPadded ps K
  refine ⟨C,?_,?_⟩
  · intro a
    by_cases ha : a.val < ps.length
    · have hCa : C a = ps.get ⟨a.val,ha⟩ := by simp [C,orderedBlocksPadded,ha]
      obtain ⟨hsub,P,hcard,hcover⟩ := hps _ (List.get_mem ps ⟨a.val,ha⟩)
      rw [hCa]
      refine ⟨hsub,P,?_,hcover⟩
      have he : D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) = 20480000*(D.L/κ)^5*D.M := by
        field_simp [hκ.ne',hL.ne',hM.ne'] <;> ring
      change (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) at hcard
      rw [he] at hcard
      exact hcard.trans (mul_le_mul_of_nonneg_right hKcent hM.le)
    · have hCa : C a = ∅ := by simp [C,orderedBlocksPadded,ha]
      rw [hCa]
      refine ⟨Finset.empty_subset _,∅,?_,?_⟩
      · rw [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hM.le
      · simp [denseCoverIntegrationDiff,iteratedSumset]
  · apply le_trans _ hm
    apply Finset.sum_le_sum
    intro s hs
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hat,hn⟩ := Finset.mem_filter.mp ha
    have hal := (HE.tuple_labels s (hS hs) a hat).1 i hi
    refine (restrict_mem E _ s a).mpr ⟨hat,?_⟩
    rcases hcov (a i) hal with hmem | ⟨P,hP,hmem⟩
    · exact hmem
    · exact (hn ((padded_union ps K hlen (a i)).mpr ⟨P,hP,hmem⟩)).elim

/-! One simultaneous cover family for all counting blocks. -/

noncomputable def blockRadius {d : ℕ} (D : ProgressionFamily d)
    (h : ℝ) (S : Finset ℤ) : ℝ :=
  if hn : S.Nonempty then D.radius (S.max' hn) else h

theorem radius_mono {d : ℕ} (D : ProgressionFamily d)
    (h0 : 0 < D.R0) {s t : ℤ} (hst : s ≤ t) : D.radius s ≤ D.radius t := by
  simpa using radius_gap D t s 0 h0 (by omega)

theorem cover_index_radius_pos {d : ℕ} (D : ProgressionFamily d)
    (h0 : 0 < D.R0) (s : ℤ) : 0 < D.radius s := by
  unfold ProgressionFamily.radius
  positivity

theorem block_radius_witness {d : ℕ} (D : ProgressionFamily d)
    (h : ℝ) (S : Finset ℤ) (hn : S.Nonempty) :
    ∃ s ∈ S, blockRadius D h S = D.radius s := by
  exact ⟨S.max' hn, Finset.max'_mem S hn, by simp [blockRadius,hn]⟩

theorem block_radius_bounds {d : ℕ} (D : ProgressionFamily d)
    (Cres h : ℝ) (H : SparseHypotheses D Cres) (G : GridBudget D h)
    (S : Finset ℤ) (hS : S ⊆ D.scales) :
    0 < blockRadius D h S ∧
    (∀ s ∈ S, D.radius s ≤ blockRadius D h S) ∧
    h ≤ 2*D.ν*blockRadius D h S := by
  classical
  by_cases hn : S.Nonempty
  · let t := S.max' hn
    have ht : t ∈ S := Finset.max'_mem S hn
    have hR := cover_index_radius_pos D H.radius_pos t
    have he : blockRadius D h S = D.radius t := by simp [blockRadius,hn,t]
    rw [he]
    refine ⟨hR, fun s hs => radius_mono D H.radius_pos (Finset.le_max' S s hs), ?_⟩
    have hbudget := G.annular t (hS ht)
    have hB : 0 ≤ (d:ℝ)*D.B := by have hb := H.B_ge; positivity
    have h₁ : h ≤ (54+216*(d:ℝ)*D.B)*h := by
      have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 54+216*(d:ℝ)*D.B by linarith only [hB]) G.positive.le
      simpa using hh
    have h₂ : D.μ*D.radius t/2 ≤ 2*D.ν*D.radius t := by
      have hh := mul_le_mul_of_nonneg_right (show D.μ ≤ 4*D.ν by linarith [H.mu_le,H.nu_ge]) hR.le
      linarith only [hh]
    exact h₁.trans (hbudget.trans h₂)
  · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : blockRadius D h S = h := by simp [blockRadius,hn]
    rw [he]
    refine ⟨G.positive, ?_, ?_⟩
    · intro s hs
      rw [hE] at hs
      simpa using hs
    · nlinarith only [mul_le_mul_of_nonneg_right H.nu_ge G.positive.le,G.positive]

/-- One family of indexed covers with a uniform difference-cover
budget, a radius witness, and the per-role discarded occurrence bound. Empty blocks and noncore roles have
empty pieces, so they cannot create
spurious future keys. -/
theorem all_block_covers {d J : ℕ} (D : ProgressionFamily d) (Cres h κ : ℝ)
    (H : SparseHypotheses D Cres) (hc : 0 < Cres) (G : GridBudget D h)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) :
    let E := gridData D h
    let K := coverBudget D.L κ
    let R := fun b => blockRadius D h (S b)
    ∃ C : Fin J → Fin 4 → Fin K → Finset ℝ,
      (∀ b i k, C b i k ⊆ E.labels i ∧
        ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*E.M ∧
          denseCoverIntegrationDiff (C b i k) ⊆ iteratedSumset P
            (neighborhoodUAux E.zeta h (reserveN E.B) (reserveK h E.ν (R b)) 2)) ∧
      (∀ b i k, (C b i k).Nonempty → (S b).Nonempty ∧ i ∈ E.core) ∧
      (∀ b i, i ∈ E.core →
        (∑ s ∈ S b, (((E.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card:ℝ)) ≤ κ*E.M^2) := by
  classical
  dsimp only
  let E := gridData D h
  let K := coverBudget D.L κ
  let R := fun b => blockRadius D h (S b)
  have hM : 0 < E.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hl : ∀ b : Fin J, ∀ i : Fin 4, ∃ c : Fin K → Finset ℝ,
      (∀ k, c k ⊆ E.labels i ∧ ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*E.M ∧
        denseCoverIntegrationDiff (c k) ⊆ iteratedSumset P
          (neighborhoodUAux E.zeta h (reserveN E.B) (reserveK h E.ν (R b)) 2)) ∧
      (∀ k, (c k).Nonempty → (S b).Nonempty ∧ i ∈ E.core) ∧
      (i ∈ E.core → (∑ s ∈ S b, (((E.tuples s).filter
        (fun a => ¬ ∃ k : Fin K, a i ∈ c k)).card:ℝ)) ≤ κ*E.M^2) := by
    intro b i
    by_cases hi : i ∈ E.core
    · by_cases hn : (S b).Nonempty
      · obtain ⟨hR,hup,hh⟩ := block_radius_bounds D Cres h H G (S b) (hS b)
        obtain ⟨c,hcov,hm⟩ := rounded_block_cover_index D Cres h H hc G
          (S b) (hS b) i hi κ (R b) hκ hκ1 hR hup hh
        exact ⟨c,hcov,fun _ _ => ⟨hn,hi⟩,fun _ => hm⟩
      · refine ⟨fun _ => ∅,?_,by simp,?_⟩
        · intro k
          refine ⟨Finset.empty_subset _,∅,?_,?_⟩
          · simp; positivity
          · simp [denseCoverIntegrationDiff,iteratedSumset]
        · intro _
          rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simp; positivity
    · refine ⟨fun _ => ∅,?_,by simp,fun he => (hi he).elim⟩
      intro k
      refine ⟨Finset.empty_subset _,∅,?_,?_⟩
      · simp; positivity
      · simp [denseCoverIntegrationDiff,iteratedSumset]
  let C : Fin J → Fin 4 → Fin K → Finset ℝ := fun b i => Classical.choose (hl b i)
  have hC (b : Fin J) (i : Fin 4) := Classical.choose_spec (hl b i)
  refine ⟨C,fun b i => (hC b i).1,fun b i => (hC b i).2.1,?_⟩
  intro b i hi
  have hm := (hC b i).2.2 hi
  simpa only [C,own_mem] using hm

end TrilinearHilbert

/-!
# Key geometry

Connect future pieces, ordered ranges, selected
translator tuples, and last-range tuple witnesses.

## Main declarations

* Definitions: `futurePair`, `futurePiece`, `keyConstant`, `geometryConstant`.
* Results: `key_card`, `rounded_geometry`, `grid_log_bound`, `original_geometry`, `uniform_geometry`, `lemma_9_1`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

def futurePair {J K : ℕ} (key : GlobalOccurrencesKey J K) (r : Fin 3) : Fin J × Fin K :=
  ![key.2.2.1,key.2.2.2.1,key.2.2.2.2] r

noncomputable def futurePiece {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (key : GlobalOccurrencesKey J K) (r : Fin 3) : Finset ℝ :=
  C (futurePair key r).1 (globalOccurrencesRoles key.2.1 r) (futurePair key r).2

/-- The same key fixes both the label membership and the strictly
later block, for each of the three selected core roles. -/
theorem key_future_piece {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (s : ℤ) (a : ProgressionTuple)
    (ha : a ∈ (keyData D C S key).tuples s) (r : Fin 3) :
    globalOccurrencesRoles key.2.1 r ∈ D.core ∧ key.1 < (futurePair key r).1 ∧
      a (globalOccurrencesRoles key.2.1 r) ∈ futurePiece C key r := by
  have h := (key_membership D C S key s a ha).2
  have h' := h.2
  fin_cases r
  · simpa [futurePair,futurePiece] using h'.1
  · simpa [futurePair,futurePiece] using h'.2.1
  · simpa [futurePair,futurePiece] using h'.2.2

/-- Every anchor of a key is in its designated future cover piece. -/
theorem key_anchor_subset {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (A : Finset ℤ) (r : Fin 3) :
    occurrenceIntegrationAnchors (keyData D C S key) A (globalOccurrencesRoles key.2.1 r) ⊆ futurePiece C key r := by
  intro x hx
  obtain ⟨s,hs,a,ha,he⟩ := (anchor_mem _ _ _ _).mp hx
  rw [← he]
  exact (key_future_piece D C S key s a ha r).2.2

/-- The third range produces the required factor Gamma between any
second-range and last-range scales in the large-mass branch. -/
theorem large_middle_gap {d : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (C : Finset ℤ) (s t : ℤ) (δ ρ : ℝ)
    (hδ : 0 < δ) (hlarge : 344*δ*sparseLogFactor D ≤ ρ)
    (hcount : ρ/(8*δ) ≤ (C.card:ℝ))
    (hst : t < s) (hmid : ∀ u ∈ C, t < u ∧ u < s) :
    reserveGamma D*D.radius t ≤ D.radius s := by
  obtain ⟨k,hΓ,hk,hell⟩ := log_thinning D Cres gap H
  have hc := (div_le_iff₀ (show 0 < 8*δ by positivity)).mp hcount
  have hbig : 43*sparseLogFactor D ≤ (C.card:ℝ) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 8*δ by positivity)
    nlinarith only [hc,hlarge]
  have hkc : k ≤ C.card := by
    have h : (k:ℝ) ≤ C.card := by linarith only [hk,hbig,show 0 ≤ (k:ℝ) by positivity]
    exact_mod_cast h
  exact gap_from_middle D Cres gap H C s t k hst hmid (by omega) hΓ

/-- Every chosen translator scale and every distinct last-range tuple
has a witness in the tuple record. This construction retains the
scale witness for each last tuple, rather than counting it with multiplicity. -/
theorem tuple_witnesses {d : ℕ} (D : ProgressionFamily d) (P Fsc : Finset ℤ)
    (hocc : ∀ s ∈ P, (D.tuples s).Nonempty) :
    ∃ (a : ℤ → ProgressionTuple) (F : Finset ProgressionTuple) (scale : ProgressionTuple → ℤ),
      (∀ s ∈ P, a s ∈ D.tuples s) ∧ F = Fsc.biUnion D.tuples ∧
      (∀ f ∈ F, scale f ∈ Fsc ∧ f ∈ D.tuples (scale f)) := by
  classical
  let a : ℤ → ProgressionTuple := fun s => if h : s ∈ P then Classical.choose (hocc s h) else fun _ => 0
  let F := Fsc.biUnion D.tuples
  have hw (f : ProgressionTuple) (hf : f ∈ F) : ∃ s ∈ Fsc, f ∈ D.tuples s := Finset.mem_biUnion.mp hf
  let scale : ProgressionTuple → ℤ := fun f => if h : f ∈ F then Classical.choose (hw f h) else 0
  refine ⟨a,F,scale,?_,rfl,?_⟩
  · intro s hs
    simpa [a,hs] using Classical.choose_spec (hocc s hs)
  · intro f hf
    simpa [scale,hf] using Classical.choose_spec (hw f hf)

/-- Future scales below a current last-range witness automatically have
the same factor gap from the selected translator. -/
theorem future_radius_gap {d : ℕ} (D : ProgressionFamily d) (Cres gap α δ : ℝ)
    (H : SparseHypotheses D Cres gap) (b c : Fin (countingBlocks D α δ).length)
    (hbc : b < c) (s t u : ℤ) (ht : t ∈ blockSets D α δ b)
    (hu : u ∈ blockSets D α δ c) (hgap : reserveGamma D*D.radius t ≤ D.radius s) :
    reserveGamma D*D.radius u ≤ D.radius s := by
  have hut := indexed_order D α δ b c hbc t u ht hu
  have hr := radius_gap D t u 0 H.radius_pos (by omega)
  have hr' : D.radius u ≤ D.radius t := by simpa using hr
  have hΓ : 0 ≤ reserveGamma D := by
    unfold reserveGamma
    have hν := H.nu_ge
    have hμ := H.mu_pos
    have hν0 : 0 ≤ D.ν := by linarith
    unfold reserveDim
    positivity
  exact (mul_le_mul_of_nonneg_left hr' hΓ).trans hgap

/-- Each distinct tuple in a finite range occurs on at most L scales. The bound uses the real tuple record and the
pair-occurrence hypothesis. -/
theorem distinct_tuple_mass {d : ℕ} (D : ProgressionFamily d)
    (Cres gap : ℝ) (H : SparseHypotheses D Cres gap)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Finset ℤ) (hS : S ⊆ D.scales) :
    scaleMass D S ≤ D.L*((S.biUnion D.tuples).card:ℝ) := by
  classical
  let F := S.biUnion D.tuples
  have hs (s : ℤ) (hs : s ∈ S) : D.tuples s ⊆ F := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨s,hs,ha⟩
  have he (s : ℤ) (hs' : s ∈ S) : (D.count s:ℝ) =
      ∑ a ∈ F, if a ∈ D.tuples s then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : F.filter (fun a => a ∈ D.tuples s) = D.tuples s := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun ha => ⟨hs s hs' ha,ha⟩⟩
    rw [hf]
    simp [ProgressionFamily.count]
  have hocc (a : ProgressionTuple) : (S.filter (fun s => a ∈ D.tuples s)).card ≤
      (pairOccurrences D i j (a i) (a j)).card := by
    apply Finset.card_le_card
    intro s hs'
    obtain ⟨hss,ha⟩ := Finset.mem_filter.mp hs'
    exact Finset.mem_filter.mpr ⟨hS hss,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  unfold scaleMass
  calc
    _ = ∑ s ∈ S, ∑ a ∈ F, if a ∈ D.tuples s then (1:ℝ) else 0 := Finset.sum_congr rfl he
    _ = ∑ a ∈ F, ∑ s ∈ S, if a ∈ D.tuples s then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ F, D.L := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter]
      have h : ((S.filter (fun s => a ∈ D.tuples s)).card:ℝ) ≤ D.L :=
        (show ((S.filter (fun s => a ∈ D.tuples s)).card:ℝ) ≤
          (pairOccurrences D i j (a i) (a j)).card by exact_mod_cast hocc a).trans
          (H.pair_occurs i hi j hj hij (a i) (a j))
      simpa using h
    _ = _ := by simp [F,nsmul_eq_mul,mul_comm]

/-- The last-range distinct tuple cardinal required on manuscript p.84. -/
theorem last_range_count {d : ℕ} (D : ProgressionFamily d)
    (Cres gap ρ : ℝ) (H : SparseHypotheses D Cres gap)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (hm : ρ*D.M^2/8 ≤ scaleMass D S) :
    ρ*D.M^2/(8*D.L) ≤ ((S.biUnion D.tuples).card:ℝ) := by
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  have hb := hm.trans (distinct_tuple_mass D Cres gap H i j hi hj hij S hS)
  nlinarith only [hb]

theorem range_members {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (A B G F : Finset ℤ) (ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : A ∪ B ∪ G ∪ F = keyRangesOccupied (keyData D C S key) (S key.1))
    (hm : ∀ V ∈ [A,B,G,F], ρ/(8*δ) ≤ (V.card:ℝ)) :
    ∀ V ∈ [A,B,G,F], V ⊆ S key.1 ∧ V.Nonempty ∧
      ∀ s ∈ V, 0 < (keyData D C S key).count s := by
  classical
  intro V hv
  have hsub : V ⊆ keyRangesOccupied (keyData D C S key) (S key.1) := by
    intro s hs
    rw [← hu]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hs]
  refine ⟨fun s hs => (Finset.mem_filter.mp (hsub hs)).1,?_,fun s hs => (Finset.mem_filter.mp (hsub hs)).2⟩
  exact Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ/(8*δ)) (hm V hv)))

/-- Construct the quantitative growth witnesses for all three actual
future roles, with one common upper reserve. No growth oracle is assumed. -/
theorem three_role_growth {d J K : ℕ} (D : ProgressionFamily d)
    (Cres gap h ρ R Rf : ℝ) (HD : SparseHypotheses D Cres gap)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hρ : 0 < ρ)
    (hR : 0 < R) (hh : 0 < h) (hRf : Rf ≤ R)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (A : Finset ℤ) (Ri : Fin 3 → ℝ)
    (hA : A ⊆ D.scales)
    (hanchor : ∀ s ∈ A, R ≤ D.radius s)
    (hm : ρ*D.M^2/8 ≤ scaleMass (keyData D C S key) A)
    (hrole : ∀ r : Fin 3, globalOccurrencesRoles key.2.1 r ∈ D.core)
    (hRi : ∀ r, 0 < Ri r ∧ Ri r ≤ Rf ∧ h ≤ D.ν*Ri r)
    (hcover : ∀ r : Fin 3, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      denseCoverIntegrationDiff (futurePiece C key r) ⊆
        iteratedSumset P (neighborhoodUAux D.zeta h (reserveN D.B) (reserveK h D.ν (Ri r)) 2)) :
    let E := keyData D C S key
    let r0 := 16*(K:ℝ)*D.L/ρ
    ∃ (j0 : Fin 3 → ℤ) (X Y P2 : Fin 3 → Finset ℝ),
      ∀ u : Fin 3,
        0 ≤ j0 u ∧ 0 ≤ reserveN D.B ∧ 0 ≤ reserveK h D.ν (Ri u) ∧
        (((j0 u+j0 u)*reserveN D.B:ℤ):ℝ) ≤ 13200*reserveDim d*D.B ∧
        h*(((j0 u+j0 u)*reserveK h D.ν (Ri u):ℤ):ℝ) ≤ 6800*reserveDim d*D.ν*Rf ∧
        (X u).Nonempty ∧ Y u ⊆ X u ∧ ((X u).card:ℝ) ≤ E.M*((Y u).card:ℝ) ∧
        (∀ y ∈ Y u, ∀ z ∈ Y u, y-z ∈ neighborhoodUAux E.zeta h
          (reserveN D.B) (reserveK h D.ν (Ri u)) (j0 u)) ∧
        ((iteratedSumset (X u) ((iterSum (futurePiece C key u) 3).image Neg.neg)).card:ℝ)
          ≤ r0^3*((X u).card:ℝ) ∧
        ((P2 u).card:ℝ) ≤ r0^2*D.M ∧
        iterSum (futurePiece C key u) 2 ⊆ iteratedSumset (P2 u)
          (neighborhoodUAux E.zeta h (reserveN D.B) (reserveK h D.ν (Ri u)) (j0 u)) := by
  classical
  dsimp only
  let E := keyData D C S key
  let r0 := 16*(K:ℝ)*D.L/ρ
  have HE : SparseHypotheses E Cres gap := key_hypotheses D Cres gap HD C S key
  have hsingle (u : Fin 3) : ∃ (v : ℤ) (x y p : Finset ℝ),
        0 ≤ v ∧ 0 ≤ reserveN D.B ∧ 0 ≤ reserveK h D.ν (Ri u) ∧
        (((v+v)*reserveN D.B:ℤ):ℝ) ≤ 13200*reserveDim d*D.B ∧
        h*(((v+v)*reserveK h D.ν (Ri u):ℤ):ℝ) ≤ 6800*reserveDim d*D.ν*Rf ∧
        x.Nonempty ∧ y ⊆ x ∧ (x.card:ℝ) ≤ E.M*(y.card:ℝ) ∧
        (∀ a ∈ y, ∀ b ∈ y, a-b ∈ neighborhoodUAux E.zeta h
          (reserveN D.B) (reserveK h D.ν (Ri u)) v) ∧
        ((iteratedSumset x ((iterSum (futurePiece C key u) 3).image Neg.neg)).card:ℝ)
          ≤ r0^3*(x.card:ℝ) ∧
        (p.card:ℝ) ≤ r0^2*D.M ∧
        iterSum (futurePiece C key u) 2 ⊆ iteratedSumset p
          (neighborhoodUAux E.zeta h (reserveN D.B) (reserveK h D.ν (Ri u)) v) := by
    let w : Fin 3 := if u = 0 then 1 else 0
    have huw : u ≠ w := by
      dsimp [w]
      split_ifs with hu
      · subst u; decide
      · exact hu
    have hij : globalOccurrencesRoles key.2.1 u ≠ globalOccurrencesRoles key.2.1 w :=
      fun he => huw (roles_injective key.2.1 he)
    obtain ⟨P,hP,hcov⟩ := hcover u
    exact role_growth E Cres HE hCres A hA
      (globalOccurrencesRoles key.2.1 u) (globalOccurrencesRoles key.2.1 w) (hrole u) (hrole w) hij
      ρ (K:ℝ) R Rf (Ri u) h hρ hK hR (hRi u).1 (hRi u).2.1 hRf hh
      (hRi u).2.2 hanchor hm (futurePiece C key u) P
      (key_anchor_subset D C S key A u) hP hcov
  choose j0 X Y P2 hdata using hsingle
  exact ⟨j0,X,Y,P2,hdata⟩

/-- Four-range geometry, including the upper radius of every
future piece. The minimum last-range radius is a common upper bound
for all future radii, and a common lower bound for last-range witnesses. -/
theorem key_scale_geometry {d J K : ℕ} (D : ProgressionFamily d)
    (Cres gap h δ ρ : ℝ) (HD : SparseHypotheses D Cres gap)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hh : 0 < h)
    (hlarge : 344*δ*sparseLogFactor D ≤ ρ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (A B G F : Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*blockRadius D h (S b))
    (hu : A ∪ B ∪ G ∪ F = keyRangesOccupied (keyData D C S key) (S key.1))
    (hAB : ∀ s ∈ A, ∀ t ∈ B ∪ G ∪ F, t < s)
    (hBG : ∀ s ∈ B, ∀ t ∈ G ∪ F, t < s)
    (hGF : ∀ s ∈ G, ∀ t ∈ F, t < s)
    (hm : ∀ V ∈ [A,B,G,F], ρ/(8*δ) ≤ (V.card:ℝ)) :
    let E := keyData D C S key
    let Ri := fun u : Fin 3 => blockRadius D h (S (futurePair key u).1)
    ∃ R Rf : ℝ, 0 < R ∧ 0 < Rf ∧ Rf ≤ R ∧
      (∀ V ∈ [A,B,G,F], V ⊆ E.scales) ∧
      (∀ s ∈ A, R ≤ D.radius s) ∧
      (∀ s ∈ B, D.radius s ≤ R) ∧
      (∀ s ∈ F, Rf ≤ D.radius s ∧ D.radius s ≤ R) ∧
      (∀ s ∈ B, ∀ t ∈ F, reserveGamma D*D.radius t ≤ D.radius s) ∧
      (∀ s ∈ B, reserveGamma D*Rf ≤ D.radius s) ∧
      (∀ u : Fin 3, globalOccurrencesRoles key.2.1 u ∈ D.core ∧
        0 < Ri u ∧ Ri u ≤ Rf ∧ h ≤ D.ν*Ri u) := by
  classical
  dsimp only
  let E := keyData D C S key
  let Ri := fun u : Fin 3 => blockRadius D h (S (futurePair key u).1)
  have hranges := range_members D C S key A B G F ρ δ hρ hδ hu hm
  have hA := hranges A (by simp)
  have hB := hranges B (by simp)
  have hG := hranges G (by simp)
  have hF := hranges F (by simp)
  let b := B.max' hB.2.1
  let f := F.min' hF.2.1
  have hb : b ∈ B := Finset.max'_mem B hB.2.1
  have hf : f ∈ F := Finset.min'_mem F hF.2.1
  let R := D.radius b
  let Rf := D.radius f
  have hR : 0 < R := cover_index_radius_pos D HD.radius_pos b
  have hRf : 0 < Rf := cover_index_radius_pos D HD.radius_pos f
  have hfb : f < b := hBG b hb f (by simp [hf])
  have hgap (s : ℤ) (hs : s ∈ B) (t : ℤ) (ht : t ∈ F) :
      reserveGamma D*D.radius t ≤ D.radius s := by
    exact large_middle_gap D Cres gap HD G s t δ ρ hδ hlarge
      (hm G (by simp)) (hBG s hs t (by simp [ht]))
      (fun u hu' => ⟨hGF u hu' t ht,hBG s hs u (by simp [hu'])⟩)
  refine ⟨R,Rf,hR,hRf,radius_mono D HD.radius_pos hfb.le,?_,?_,?_,?_,hgap,?_,?_⟩
  · intro V hv s hs
    exact hS key.1 ((hranges V hv).1 hs)
  · intro s hs
    exact radius_mono D HD.radius_pos (hAB s hs b (by simp [hb])).le
  · intro s hs
    exact radius_mono D HD.radius_pos (Finset.le_max' B s hs)
  · intro s hs
    exact ⟨radius_mono D HD.radius_pos (Finset.min'_le F s hs),
      radius_mono D HD.radius_pos (hBG b hb s (by simp [hs])).le⟩
  · intro s hs
    exact hgap s hs f hf
  · intro u
    obtain ⟨s,hs⟩ := hA.2.1
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (hA.2.2 s hs)
    obtain ⟨hi,hfuture,hamem⟩ := key_future_piece D C S key s a ha u
    let c := (futurePair key u).1
    let k := (futurePair key u).2
    have hn : (S c).Nonempty := hcover c (globalOccurrencesRoles key.2.1 u) k ⟨_,hamem⟩
    obtain ⟨t,ht,he⟩ := block_radius_witness D h (S c) hn
    have htf : t < f := horder key.1 c hfuture f (hF.1 hf) t ht
    refine ⟨hi,?_,?_,hsmall c⟩
    · change 0 < blockRadius D h (S c)
      rw [he]
      exact cover_index_radius_pos D HD.radius_pos t
    · change blockRadius D h (S c) ≤ Rf
      rw [he]
      exact radius_mono D HD.radius_pos htf.le

/-- Discharge the slab-count premises for a large key using
four ranges, chosen translator tuples, and all three growth witnesses. The lower bound rho >= 344 delta ell is
the manuscript's large branch. -/
theorem large_key_count {d J K : ℕ} (D : ProgressionFamily d)
    (Cres h δ ρ : ℝ) (HD : SparseHypotheses D Cres 50)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hh : 0 < h)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hlarge : 344*δ*sparseLogFactor D ≤ ρ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hmass : keyMass D C S key = ρ*D.M^2)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*blockRadius D h (S b))
    (hdiff : ∀ b i k, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      denseCoverIntegrationDiff (C b i k) ⊆ iteratedSumset P (neighborhoodUAux D.zeta h (reserveN D.B)
        (reserveK h D.ν (blockRadius D h (S b))) 2)) :
    ρ ≤ max 1 ((8*16^7)/((1/344:ℝ)^2))*sparseLogFactor D*(K:ℝ)*D.L*δ^(1/10:ℝ) := by
  classical
  let E := keyData D C S key
  let Ri := fun u : Fin 3 => blockRadius D h (S (futurePair key u).1)
  let i := globalOccurrencesRoles key.2.1 0
  let j := globalOccurrencesRoles key.2.1 1
  let k := globalOccurrencesRoles key.2.1 2
  let l := key.2.1
  have HE : SparseHypotheses E Cres 50 := key_hypotheses D Cres 50 HD C S key
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  obtain ⟨_,_,_,hell⟩ := log_thinning D Cres 50 HD
  have hlarge' : 8*δ ≤ ρ := by
    have he := mul_le_mul_of_nonneg_left hell (show 0 ≤ 344*δ by positivity)
    nlinarith only [he,hlarge,hδ]
  obtain ⟨A,B,G,Fsc,hu,hAB,hBG,hGF,hm⟩ :=
    key_ranges D C S key δ ρ hδ hρ hM hcap hmass hlarge'
  have hranges := range_members D C S key A B G Fsc ρ δ hρ hδ hu
    (fun V hv => (hm V hv).2)
  obtain ⟨R,Rf,hR,hRf,hRfR,hsub,hanchor,hupperB,hupperF,hgap,hfuture,hRi⟩ :=
    key_scale_geometry D Cres 50 h δ ρ HD hδ hρ hh hlarge C S key A B G Fsc
      hS horder hcover hsmall hu hAB hBG hGF (fun V hv => (hm V hv).2)
  obtain ⟨P,hPB,hPn,hocc,hsep,hPcount⟩ := key_ranges_translators E Cres 50 HE B δ ρ hδ hρ
    (hranges B (by simp)).2.2 (hm B (by simp)).2
  obtain ⟨a,F,scale,ha,hFeq,hFsc⟩ := tuple_witnesses E P Fsc hocc
  have hi : i ∈ E.core := (hRi 0).1
  have hj : j ∈ E.core := (hRi 1).1
  have hk : k ∈ E.core := (hRi 2).1
  have hij : i ≠ j := fun he => (by decide : (0:Fin 3) ≠ 1) (roles_injective l he)
  have hik : i ≠ k := fun he => (by decide : (0:Fin 3) ≠ 2) (roles_injective l he)
  have hjk : j ≠ k := fun he => (by decide : (1:Fin 3) ≠ 2) (roles_injective l he)
  have hT : ({i,j,k}:Finset ProgressionRole) ⊆ E.core := by
    intro u hu'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hl : l ∉ ({i,j,k}:Finset ProgressionRole) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨Ne.symm (roles_ne l 0),Ne.symm (roles_ne l 1),Ne.symm (roles_ne l 2)⟩
  have hAs : A ⊆ E.scales := hsub A (by simp)
  have hBs : B ⊆ E.scales := hsub B (by simp)
  have hFs : Fsc ⊆ E.scales := hsub Fsc (by simp)
  have hdiff' (u : Fin 3) : ∃ Q : Finset ℝ, (Q.card:ℝ) ≤ (K:ℝ)*D.M ∧
      denseCoverIntegrationDiff (futurePiece C key u) ⊆ iteratedSumset Q
        (neighborhoodUAux D.zeta h (reserveN D.B) (reserveK h D.ν (Ri u)) 2) :=
    hdiff (futurePair key u).1 (globalOccurrencesRoles l u) (futurePair key u).2
  obtain ⟨j0,X,Y,P2,hgrowth⟩ := three_role_growth D Cres 50 h ρ R Rf HD hCres hK hρ hR hh hRfR
    C S key A Ri hAs hanchor (hm A (by simp)).1 (fun u => (hRi u).1) (fun u => (hRi u).2) hdiff'
  let index : ProgressionRole → Fin 3 := fun u => if u = i then 0 else if u = j then 1 else 2
  have hidxi : index i = 0 := by simp [index]
  have hidxj : index j = 1 := by simp [index,Ne.symm hij]
  have hidxk : index k = 2 := by simp [index,Ne.symm hik,Ne.symm hjk]
  let N : ProgressionRole → ℤ := fun _ => reserveN D.B
  let W : ProgressionRole → ℤ := fun u => reserveK h D.ν (Ri (index u))
  let Q : ProgressionRole → ℤ := fun u => j0 (index u)
  have hN0 (u : ProgressionRole) : 0 ≤ N u := (hgrowth (index u)).2.1
  have hW0 (u : ProgressionRole) : 0 ≤ W u := (hgrowth (index u)).2.2.1
  have hQ0 (u : ProgressionRole) : 0 ≤ Q u := (hgrowth (index u)).1
  have hn (u : ProgressionRole) : (((Q u+Q u)*N u:ℤ):ℝ) ≤ 13200*reserveDim d*E.B :=
    (hgrowth (index u)).2.2.2.1
  have hw (u : ProgressionRole) : h*(((Q u+Q u)*W u:ℤ):ℝ) ≤ 6800*reserveDim d*E.ν*Rf :=
    (hgrowth (index u)).2.2.2.2.1
  have hmem (s : ℤ) (t : ProgressionTuple) (ht : t ∈ E.tuples s) :
      t i ∈ futurePiece C key 0 ∧ t j ∈ futurePiece C key 1 ∧ t k ∈ futurePiece C key 2 :=
    ⟨(key_future_piece D C S key s t ht 0).2.2,
      (key_future_piece D C S key s t ht 1).2.2,
      (key_future_piece D C S key s t ht 2).2.2⟩
  have hdata0 := (hgrowth 0).2.2.2.2.2
  have hdata1 := (hgrowth 1).2.2.2.2.2
  have hdata2 := (hgrowth 2).2.2.2.2.2
  have hcov0 : iterSum (futurePiece C key 0) 2 ⊆
      iteratedSumset (P2 0) (neighborhoodUAux E.zeta h (N i) (W i) (Q i)) := by
    simpa only [N,W,Q,hidxi] using hdata0.2.2.2.2.2.2
  have hcov1 : iterSum (futurePiece C key 1) 2 ⊆
      iteratedSumset (P2 1) (neighborhoodUAux E.zeta h (N j) (W j) (Q j)) := by
    simpa only [N,W,Q,hidxj] using hdata1.2.2.2.2.2.2
  have hYdiff : ∀ y ∈ Y 2, ∀ z ∈ Y 2, y-z ∈ neighborhoodUAux E.zeta h (N k) (W k) (Q k) := by
    simpa only [N,W,Q,hidxk] using hdata2.2.2.2.1
  let r := 16*(K:ℝ)*D.L/ρ
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hanchorCount := anchor_count E Cres HE k i hk hi (Ne.symm hik) A hAs ρ (hm A (by simp)).1
  have hcnt := count_actual_combination E Cres HE hCres i j k l hij hik hjk hT hl
    A P F a scale hAs (hPB.trans hBs) hPn ha
    (fun f hf => hFs (hFsc f hf).1) (fun f hf => (hFsc f hf).2)
    R Rf h ρ r (1/8:ℝ) hR hRf hRfR hh.le hρ hr (by norm_num)
    hanchor (fun s hs => hupperB s (hPB hs))
    (fun f hf => (hupperF (scale f) (hFsc f hf).1).2)
    (fun f hf => (hupperF (scale f) (hFsc f hf).1).1)
    hsep (fun s hs f hf => hgap s (hPB hs) (scale f) (hFsc f hf).1)
    (fun s hs => hfuture s (hPB hs)) N W Q hN0 hW0 hQ0 (fun u _ => hn u) (fun u _ => hw u)
    (futurePiece C key 0) (futurePiece C key 1) (futurePiece C key 2) (P2 0) (P2 1) (X 2) (Y 2)
    (fun s hs => hmem s (a s) (ha s hs)) (fun f hf => hmem (scale f) f (hFsc f hf).2)
    hdata0.2.2.2.2.2.1 hdata1.2.2.2.2.2.1 hcov0 hcov1
    hdata2.1 hdata2.2.1 hdata2.2.2.1 hYdiff hdata2.2.2.2.2.1
    (key_anchor_subset D C S key A 2) (by convert hanchorCount using 1 <;> ring)
  have hFcount := last_range_count E Cres 50 ρ HE i j hi hj hij Fsc hFs (hm Fsc (by simp)).1
  rw [← hFeq] at hFcount
  rw [show E.M = D.M from rfl, show E.L = D.L from rfl] at hFcount
  rw [show sparseLogFactor E = sparseLogFactor D from rfl] at hPcount
  have hq : (1/344:ℝ)*ρ/(δ*sparseLogFactor D) ≤ (P.card:ℝ) := by
    convert hPcount using 1 <;> field_simp [hδ.ne',show sparseLogFactor D ≠ 0 by linarith] <;> ring
  have hF' : (1/344:ℝ)*ρ*D.M^2/D.L ≤ (F.card:ℝ) := by
    apply le_trans _ hFcount
    apply (div_le_div_iff₀ hL (show 0 < 8*D.L by positivity)).mpr
    have hnon : 0 ≤ ρ*D.M^2*D.L := by positivity
    nlinarith only [hnon]
  exact linear_from_count ρ δ (sparseLogFactor D) D.L (K:ℝ) D.M (1/344:ℝ)
    (P.card:ℝ) (F.card:ℝ) hρ hδ hell HD.L_ge hK hM (by norm_num) hq hF' hcnt

noncomputable def keyConstant : ℝ := max 344 (max 1 ((8*16^7)/((1/344:ℝ)^2)))

/-- Combine the small and large cases of the future key. -/
theorem key_bound {d J K : ℕ} (D : ProgressionFamily d)
    (Cres h δ : ℝ) (HD : SparseHypotheses D Cres 50)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hh : 0 < h)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : GlobalOccurrencesKey J K) (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*blockRadius D h (S b))
    (hdiff : ∀ b i k, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      denseCoverIntegrationDiff (C b i k) ⊆ iteratedSumset P (neighborhoodUAux D.zeta h (reserveN D.B)
        (reserveK h D.ν (blockRadius D h (S b))) 2)) :
    keyMass D C S key/D.M^2 ≤ keyConstant*sparseLogFactor D*(K:ℝ)*D.L*δ^(1/10:ℝ) := by
  classical
  let ρ := keyMass D C S key/D.M^2
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  have hρ0 : 0 ≤ ρ := by dsimp [ρ,keyMass]; positivity
  have hm : keyMass D C S key = ρ*D.M^2 := by
    dsimp [ρ]
    field_simp [hM.ne']
  obtain ⟨_,_,_,hell⟩ := log_thinning D Cres 50 HD
  have hC : 344 ≤ keyConstant := le_max_left _ _
  have hc' : max 1 ((8*16^7)/((1/344:ℝ)^2)) ≤ keyConstant := le_max_right _ _
  have hC0 : 0 ≤ keyConstant := by linarith only [hC]
  have hell0 : 0 ≤ sparseLogFactor D := by linarith only [hell]
  have hpow : δ ≤ δ^(1/10:ℝ) := by
    simpa only [Real.rpow_one] using small_base_power δ (1/10) 1 hδ hδ1 (by norm_num)
  have hKL : 1 ≤ (K:ℝ)*D.L := by
    have he := mul_le_mul hK HD.L_ge (by norm_num : (0:ℝ) ≤ 1) (by linarith)
    simpa using he
  change ρ ≤ _
  by_cases hlarge : 344*δ*sparseLogFactor D ≤ ρ
  · have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hlarge
    have hg := large_key_count D Cres h δ ρ HD hCres hK hh hδ hρ hlarge C S key hS horder hcap hm hcover hsmall hdiff
    calc
      _ ≤ _ := hg
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right hc' (show 0 ≤ sparseLogFactor D*(K:ℝ)*D.L*δ^(1/10:ℝ) by positivity)
        nlinarith only [he]
  · have h1 : ρ ≤ 344*sparseLogFactor D*δ := by nlinarith only [le_of_not_ge hlarge]
    calc
      _ ≤ _ := h1
      _ ≤ keyConstant*sparseLogFactor D*δ^(1/10:ℝ) := by
        have he := mul_le_mul (mul_le_mul_of_nonneg_right hC (show 0 ≤ sparseLogFactor D by linarith)) hpow hδ.le
          (show 0 ≤ keyConstant*sparseLogFactor D by positivity)
        exact he
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hKL (show 0 ≤ keyConstant*sparseLogFactor D*δ^(1/10:ℝ) by positivity)
        nlinarith only [he]

theorem key_card (J K : ℕ) :
    ((Fintype.card (GlobalOccurrencesKey J K)):ℝ) = 4*(J:ℝ)^4*(K:ℝ)^3 := by
  simp [GlobalOccurrencesKey,Fintype.card_prod,Nat.cast_mul]
  <;> ring

noncomputable def geometryConstant : ℝ := 4*keyConstant*3^4*20480001^4

/-- Global mass accounting for the rounded data. All
indexed cover families and key estimates are constructed internally. -/
theorem rounded_geometry {d : ℕ} (D : ProgressionFamily d)
    (Cres h α κ δ : ℝ) (HD : SparseHypotheses D Cres)
    (hCres : 8000000 ≤ Cres) (G : GridBudget D h)
    (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδα : δ ≤ α/2) :
    let E := gridData D h
    (∑ s ∈ sparseScales E δ, (E.count s:ℝ))/E.M^2 ≤
      12*(E.L*κ/α)+6*Real.sqrt (E.L*α)+
      geometryConstant*sparseLogFactor E*E.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  classical
  dsimp only
  let E := gridData D h
  let J := (countingBlocks E α δ).length
  let K := coverBudget D.L κ
  let S : Fin J → Finset ℤ := blockSets E α δ
  have hres : 0 < Cres := by linarith
  have HE : SparseHypotheses E (Cres/4) 50 := grid_hypotheses D Cres h HD hres G
  have hM : 0 < E.M := lt_of_lt_of_le zero_lt_one HE.M_ge
  have hda : δ ≤ α := by linarith
  have hsparse (b : Fin J) := (indexed_block_cap E α δ hda b).1
  have hS (b : Fin J) : S b ⊆ E.scales := fun s hs => (Finset.mem_filter.mp (hsparse b hs)).1
  have horder (b c : Fin J) (hbc : b < c) (s : ℤ) (hs : s ∈ S b) (t : ℤ) (ht : t ∈ S c) : t < s :=
    indexed_order E α δ b c hbc s t hs ht
  obtain ⟨C,hcov,hne,hresid⟩ := all_block_covers D Cres h κ HD hres G hκ hκ1 S hS
  obtain ⟨hK1,_,_,hKmax⟩ := cover_budget_bounds D.L κ HD.L_ge hκ hκ1
  have hsmall (b : Fin J) : h ≤ E.ν*blockRadius E h (S b) :=
    (block_radius_bounds D Cres h HD G (S b) (hS b)).2.2
  have hkey (key : GlobalOccurrencesKey J K) : keyMass E C S key/E.M^2 ≤
      keyConstant*sparseLogFactor E*(K:ℝ)*E.L*δ^(1/10:ℝ) :=
    key_bound E (Cres/4) h δ HE (by linarith) hK1 G.positive hδ hδ1 C S key hS horder
      (fun s hs => (Finset.mem_filter.mp (hsparse key.1 hs)).2)
      (fun b i k hn => (hne b i k hn).1) hsmall (fun b i k => (hcov b i k).2)
  have hcore : 1 < E.core.card := by rcases HE.core_card with h | h <;> omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcore
  have hJcap : (J:ℝ) ≤ 3*E.L/α := counting_block_budget E (Cres/4) 50 α δ HE hα hα1 hδα i j hi hj hij
  have hOwn (b : Fin J) (u : Fin 4) (_hu : u ∈ E.core) : globalOccurrencesOwn C b u ⊆ E.labels u := by
    intro x hx
    obtain ⟨k,hk⟩ := (own_mem C b u x).mp hx
    exact (hcov b u k).1 hk
  have ht := total_mass E (Cres/4) 50 α κ HE hα.le hκ.le C S hS
    (fun b c hbc => indexed_disjoint E α δ b c hbc) hOwn
    (fun b => (indexed_block_cap E α δ hda b).2) hresid
  rw [indexed_mass E α δ hda] at ht
  let mass := (∑ s ∈ sparseScales E δ, (E.count s:ℝ))/E.M^2
  let ρ := fun key : GlobalOccurrencesKey J K => keyMass E C S key/E.M^2
  have hm : mass ≤ 4*(J:ℝ)*κ+6*Real.sqrt (E.L*α)+∑ key : GlobalOccurrencesKey J K, ρ key := by
    dsimp [mass,ρ]
    apply (div_le_iff₀ (show 0 < E.M^2 by positivity)).mpr
    rw [add_mul,add_mul,Finset.sum_mul]
    have he (key : GlobalOccurrencesKey J K) : keyMass E C S key/E.M^2*E.M^2 = keyMass E C S key := by
      field_simp [hM.ne']
    simp only [he]
    exact ht
  have hkcard : ((Finset.univ : Finset (GlobalOccurrencesKey J K)).card:ℝ) ≤ 4*(J:ℝ)^4*(K:ℝ)^3 := by
    simpa only [Finset.card_univ] using (key_card J K).le
  have hc0 : 0 ≤ keyConstant := le_trans (by norm_num) (le_max_left _ _)
  have hell := (log_thinning E (Cres/4) 50 HE)
  obtain ⟨_,_,_,he1⟩ := hell
  have hg := geometry_accounting (Finset.univ : Finset (GlobalOccurrencesKey J K)) ρ mass E.L (sparseLogFactor E)
    α κ δ (J:ℝ) (K:ℝ) 3 20480001 keyConstant HE.L_ge he1 hα hκ hδ
    (by positivity) (by positivity) (by norm_num) (by norm_num) hc0 hJcap hKmax hkcard (fun key _ => hkey key) hm
  show mass ≤ 12*(E.L*κ/α)+6*Real.sqrt (E.L*α)+
    geometryConstant*sparseLogFactor E*E.L^29/(α^4*κ^24)*δ^(1/10:ℝ)
  unfold geometryConstant
  convert hg using 1 <;> ring

/-- Rounding relaxes μ and ν by factors of two; this costs at most
three in the logarithmic factor and is independent of the dimension. -/
theorem grid_log_bound {d : ℕ} (D : ProgressionFamily d)
    (Cres h : ℝ) (HD : SparseHypotheses D Cres) :
    sparseLogFactor (gridData D h) ≤ 3*sparseLogFactor D := by
  let x := ((d:ℝ)+1)^2*D.ν/D.μ
  have hx : 0 ≤ x := by dsimp [x]; have hn := HD.nu_ge; have hm := HD.mu_pos; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxpos : 0 < 2+x := by linarith
  have he : sparseLogFactor (gridData D h) = 1+Real.log (2+4*x)/Real.log 2 := by
    unfold sparseLogFactor
    change 1+Real.log (2+((d:ℝ)+1)^2*(2*D.ν)/(D.μ/2))/Real.log 2 = _
    have hx' : ((d:ℝ)+1)^2*(2*D.ν)/(D.μ/2) = 4*x := by
      dsimp [x]
      field_simp [HD.mu_pos.ne'] <;> ring
    rw [hx']
  have hd : sparseLogFactor D = 1+Real.log (2+x)/Real.log 2 := rfl
  have hlog : Real.log (2+4*x) ≤ Real.log (4*(2+x)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hxpos.ne'] at hlog
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hlog
  have hh : Real.log (2+4*x)/Real.log 2 ≤ 2+Real.log (2+x)/Real.log 2 := by
    apply (div_le_iff₀ hl).mpr
    have hcancel := div_mul_cancel₀ (Real.log (2+x)) hl.ne'
    nlinarith only [hlog,hcancel]
  have hnon : 0 ≤ Real.log (2+x)/Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hl.le
  rw [he,hd]
  linarith only [hh,hnon]

/-- Return to the unrounded progression record. The exact sparse mass
is preserved, and the only changed factor is the controlled logarithm. -/
theorem original_geometry {d : ℕ} (D : ProgressionFamily d)
    (Cres α κ δ : ℝ) (HD : SparseHypotheses D Cres)
    (hCres : 8000000 ≤ Cres)
    (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδα : δ ≤ α/2) :
    (∑ s ∈ sparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
      12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
      3*geometryConstant*sparseLogFactor D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  classical
  obtain ⟨h,G⟩ := grid_exists D Cres HD (by linarith)
  let E := gridData D h
  have hm : (∑ s ∈ sparseScales E δ, (E.count s:ℝ)) =
      ∑ s ∈ sparseScales D δ, (D.count s:ℝ) :=
    sparse_mass_preserved D Cres h δ HD (fun i hi =>
      round_injective (D.labels i) h G.positive (G.injective_margin i hi))
  have hg := rounded_geometry D Cres h α κ δ HD hCres G hα hα1 hκ hκ1 hδ hδ1 hδα
  change (∑ s ∈ sparseScales E δ, (E.count s:ℝ))/D.M^2 ≤
    12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
    geometryConstant*sparseLogFactor E*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) at hg
  rw [hm] at hg
  have hlog := grid_log_bound D Cres h HD
  have hC : 0 ≤ geometryConstant := by
    unfold geometryConstant keyConstant
    positivity
  have hL : 0 ≤ D.L := by linarith [HD.L_ge]
  have hfac : 0 ≤ geometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by positivity
  apply hg.trans
  have hprod := mul_le_mul_of_nonneg_left hlog hfac
  calc
    _ = 12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
        (geometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ))*sparseLogFactor E := by ring
    _ ≤ 12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
        (geometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ))*(3*sparseLogFactor D) :=
      add_le_add_right hprod _
    _ = _ := by ring

theorem uniform_geometry : UniformGeometryStatement := by
  classical
  let C := max 12 (max 6 (3*geometryConstant))
  have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨8000000,C,1/4,by norm_num,hC0,by norm_num,by norm_num,?_⟩
  intro d D HD δ hδ hδ0
  let α := δ^(1/1040:ℝ)
  let κ := α*α
  have hδ1 : δ ≤ 1 := by linarith
  have hα : 0 < α := Real.rpow_pos_of_pos hδ _
  have hα1 : α ≤ 1 := by
    dsimp [α]
    simpa only [Real.rpow_zero] using small_base_power δ 0 (1/1040) hδ hδ1 (by norm_num)
  have hκ : 0 < κ := mul_pos hα hα
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    nlinarith only [mul_le_mul hα1 hα1 hα.le (by norm_num : (0:ℝ) ≤ 1)]
  have hroot : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hroot2 := Real.sq_sqrt hδ.le
  have hrootle : Real.sqrt δ ≤ 1/2 := by
    by_contra! hn
    nlinarith only [hroot2,hδ0,mul_pos (sub_pos.mpr hn) (show 0 < Real.sqrt δ+1/2 by linarith)]
  have hrootα : Real.sqrt δ ≤ α := by
    rw [Real.sqrt_eq_rpow]
    exact small_base_power δ (1/1040) (1/2) hδ hδ1 (by norm_num)
  have hδα : δ ≤ α/2 := by
    have hp := mul_le_mul_of_nonneg_left hrootle hroot.le
    nlinarith only [hp,hroot2,hrootα]
  have hg := original_geometry D 8000000 α κ δ HD (by norm_num) hα hα1 hκ hκ1 hδ hδ1 hδα
  change (∑ s ∈ sparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
    C*(D.L*κ/α+Real.sqrt (D.L*α)+sparseLogFactor D*D.L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))
  have hL : 0 ≤ D.L := by linarith [HD.L_ge]
  have hell : 0 ≤ sparseLogFactor D := le_trans (by norm_num) (sparse_log_ge_one D 8000000 HD)
  have hc12 : 12 ≤ C := le_max_left _ _
  have hc6 : 6 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcG : 3*geometryConstant ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have he : α^(-4:ℝ)*κ^(-24:ℝ) = 1/(α^4*κ^24) := by
    rw [show (-4:ℝ) = -(4:ℝ) by norm_num,show (-24:ℝ) = -(24:ℝ) by norm_num,
      Real.rpow_neg hα.le,Real.rpow_neg hκ.le]
    norm_num [Real.rpow_natCast] <;> field_simp [hα.ne',hκ.ne'] <;> ring
  apply hg.trans
  rw [show sparseLogFactor D*D.L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ) =
    sparseLogFactor D*D.L^29*(α^(-4:ℝ)*κ^(-24:ℝ))*δ^(1/10:ℝ) by ring, he]
  have h1 := mul_le_mul_of_nonneg_right hc12 (show 0 ≤ D.L*κ/α by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc6 (Real.sqrt_nonneg (D.L*α))
  have h3 := mul_le_mul_of_nonneg_right hcG (show 0 ≤ sparseLogFactor D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) by positivity)
  calc
    _ ≤ C*(D.L*κ/α)+C*Real.sqrt (D.L*α)+C*(sparseLogFactor D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ)) := by
      have ht := add_le_add (add_le_add h1 h2) h3
      convert ht using 1 <;> ring
    _ = _ := by ring

theorem lemma_9_1 : SparseMassBound :=
  sparse_from_uniform_geometry uniform_geometry

end TrilinearHilbert

/-!
# Progression application

Apply the sparse theorem to real-frequency tuple data. The geometry, annular and side-window premises still
have to be derived from Sections 6–8 and equations (25), (31), (32).

## Main declarations

* Definitions: `FrequencyTests`, `heightVector`, `heightBudget`.
* Results: `annular_height`, `progression_application_pair_occurs`, `sparse_hypotheses`, `core_pair_mass`, `progression_application_core_side_mass`, `progression_application_powered_count`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- Inputs before pair determination and multiplicity counting. The
original separation and annular tests are retained, with no pair premise. -/
structure FrequencyTests {d : ℕ} (D : ProgressionFamily d) : Prop where
  core_card : D.core.card = 3 ∨ D.core.card = 4
  radius_pos : 0 < D.R0
  mu_pos : 0 < D.μ
  mu_le : D.μ ≤ 1
  nu_ge : 1 ≤ D.ν
  B_ge : 1 ≤ D.B
  tuple_labels : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    (∀ i ∈ D.core, a i ∈ D.labels i) ∧ (∀ i ∉ D.core, a i = 0)
  separated : ∀ i ∈ D.core, ∀ s ∈ D.scales, ∀ t ∈ D.scales,
    ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t, a i ≠ b i →
      ∀ n : Fin d → ℤ, progressionShiftBound n D.Q →
        D.Sig * max (D.radius s) (D.radius t) < |a i-b i+progressionShift n D.zeta|
  annular : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    ∀ T : Finset ProgressionRole, T ⊆ D.core → T.card = 3 → ∀ l : ProgressionRole, l ∉ T →
      ∃ n : Fin d → ℤ, progressionShiftBound n D.B ∧
        D.μ * D.radius s ≤ |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*progressionShift n D.zeta| ∧
        |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*progressionShift n D.zeta| ≤ D.ν * D.radius s
  shift_margin : 72 * D.B ≤ D.Q
  separation_margin : 2 * D.ν ≤ D.Sig

theorem radius_positive {d : ℕ} (D : ProgressionFamily d)
    (H : FrequencyTests D) (s : ℤ) : 0 < D.radius s := by
  unfold ProgressionFamily.radius
  exact mul_pos H.radius_pos (zpow_pos (by norm_num) _)

/-- The exclusion of one role gives a divisor of 36. No rational
approximation of the horizontal shifts is made. -/
theorem shift_difference {d : ℕ} (ζ : Fin d → ℝ) (u v : Fin d → ℤ) (m : ℤ) :
    progressionShift (fun j => m*(u j-v j)) ζ = (m:ℝ)*(progressionShift u ζ-progressionShift v ζ) := by
  unfold progressionShift
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- Pair determination from the three-role annuli and hereditary
separation. Applies to both three-core and four-core tests, because
one can use the triple consisting of the fixed pair and any third role. -/
theorem progression_application_pair_unique {d : ℕ} (D : ProgressionFamily d)
    (H : FrequencyTests D) (i j : ProgressionRole) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : ProgressionTuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hai : a i = b i) (haj : a j = b j) : a = b := by
  classical
  funext k
  by_cases hk : k ∈ D.core
  · by_cases hki : k = i
    · simpa [hki] using hai
    by_cases hkj : k = j
    · simpa [hkj] using haj
    let T : Finset ProgressionRole := {i,j,k}
    have hT : T ⊆ D.core := by
      intro x hx
      simp [T] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hTc : T.card = 3 := by simp [T,hij,Ne.symm hki,Ne.symm hkj]
    obtain ⟨l,hl⟩ : ∃ l : ProgressionRole, l ∉ T := by
      by_contra! hn
      have he : T = Finset.univ := Finset.eq_univ_of_forall hn
      simp [he] at hTc
    have hkl : k ≠ l := by
      intro he
      apply hl
      simp [T, ← he]
    obtain ⟨u,hu,_,hu'⟩ := H.annular s hs a ha T hT hTc l hl
    obtain ⟨v,hv,_,hv'⟩ := H.annular t ht b hb T hT hTc l hl
    obtain ⟨m,hm,hm',hc⟩ := role_divisor k l hkl
    let n : Fin d → ℤ := fun x => (6*m)*(u x-v x)
    have hn : progressionShiftBound n D.Q := by
      intro x
      have hmR : |(m:ℝ)| ≤ 6 := by exact_mod_cast hm
      have hdiff : |(u x:ℝ)-(v x:ℝ)| ≤ 2*D.B := by
        have h := compat_abs_sub_le (u x:ℝ) (v x:ℝ)
        linarith [hu x,hv x]
      have hm6 : |(6:ℝ)*(m:ℝ)| ≤ 36 := by
        rw [abs_mul]
        norm_num <;> linarith
      calc
        |(n x:ℝ)| = |(6:ℝ)*(m:ℝ)| *|(u x:ℝ)-(v x:ℝ)| := by simp [n,Int.cast_mul,Int.cast_sub,abs_mul,mul_assoc]
        _ ≤ 36*(2*D.B) := mul_le_mul hm6 hdiff (abs_nonneg _) (by norm_num)
        _ ≤ D.Q := by linarith [H.shift_margin]
    let c : ℝ := (k.val:ℝ)-(l.val:ℝ)
    let A : ℝ := (∑ x ∈ T, ((x.val:ℝ)-(l.val:ℝ))*a x)+36*progressionShift u D.zeta
    let B : ℝ := (∑ x ∈ T, ((x.val:ℝ)-(l.val:ℝ))*b x)+36*progressionShift v D.zeta
    have hshift := shift_difference D.zeta u v (6*m)
    have hshift' : progressionShift n D.zeta = (6*(m:ℝ))*(progressionShift u D.zeta-progressionShift v D.zeta) := by simpa [n] using hshift
    have he : c*(a k-b k+progressionShift n D.zeta) = A-B := by
      dsimp [A,B,c]
      rw [hshift']
      have hiT : i ∉ ({j,k} : Finset ProgressionRole) := by simp [hij,Ne.symm hki]
      have hjT : j ∉ ({k} : Finset ProgressionRole) := by simp [Ne.symm hkj]
      simp only [T,Finset.sum_insert hiT,Finset.sum_insert hjT,Finset.sum_singleton,hai,haj]
      nlinarith only [congrArg (fun x : ℝ => x * (6*(progressionShift u D.zeta-progressionShift v D.zeta))) hm']
    have hnorm : |a k-b k+progressionShift n D.zeta| ≤ |A-B| := by
      rw [← he,abs_mul]
      have hh : 1 ≤ |c| := hc
      simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (a k-b k+progressionShift n D.zeta))
    have hAB : |A-B| ≤ 2*D.ν*max (D.radius s) (D.radius t) := by
      have hA : |A| ≤ D.ν*D.radius s := hu'
      have hB : |B| ≤ D.ν*D.radius t := hv'
      have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (D.radius s) (D.radius t)) hν
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (D.radius s) (D.radius t)) hν
      linarith [compat_abs_sub_le A B]
    by_contra hne
    have hsep := H.separated k hk s hs t ht a ha b hb hne n hn
    have hR : 0 ≤ max (D.radius s) (D.radius t) := (radius_positive D H s).le.trans (le_max_left _ _)
    have hmargin := mul_le_mul_of_nonneg_right H.separation_margin hR
    exact (not_lt_of_ge ((hnorm.trans hAB).trans hmargin)) hsep
  · rw [(H.tuple_labels s hs a ha).2 k hk,(H.tuple_labels t ht b hb).2 k hk]

/-- One extra coordinate represents the fixed linear combination of the
three labels. -/
noncomputable def heightVector {d : ℕ} (D : ProgressionFamily d)
    (T : Finset ProgressionRole) (l : ProgressionRole) (a : ProgressionTuple) : Fin (d+1) → ℝ :=
  Fin.cons (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) (fun j => 36*D.zeta j)

theorem annular_height {d : ℕ} (D : ProgressionFamily d)
    (T : Finset ProgressionRole) (l : ProgressionRole) (a : ProgressionTuple)
    (n : Fin d → ℤ) (B : ℕ) (hB : 1 ≤ B) (hn : progressionShiftBound n (B:ℝ))
    (hpos : 0 < |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*progressionShift n D.zeta|) :
    heightValue (d+1) B (heightVector D T l a)
      |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*progressionShift n D.zeta| := by
  refine ⟨hpos,Fin.cons (1:ℤ) n,fun _ => 1,?_,fun _ => ⟨by simp,hB⟩,?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using (show (1:ℝ) ≤ (B:ℝ) by exact_mod_cast hB)
    · simpa using hn k
  · unfold heightScalarAssemblyEval heightVector progressionShift
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Int.cast_one,Nat.cast_one,div_one,one_mul]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

noncomputable def heightBudget (d B : ℕ) (μ ν : ℝ) : ℝ :=
  max 1 (((d+1:ℕ):ℝ)*(2*heightScalarAssemblyWidth (d+1) B+(Real.log ν-Real.log μ)/Real.log 2+1))

theorem progression_application_pair_occurs {d : ℕ} (D : ProgressionFamily d)
    (H : FrequencyTests D) (B : ℕ) (hB : 1 ≤ B) (hDB : D.B ≤ B)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (x y : ℝ) : ((pairOccurrences D i j x y).card:ℝ) ≤ heightBudget d B D.μ D.ν := by
  classical
  let S := pairOccurrences D i j x y
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs⟩ := hS
    have hs' := Finset.mem_filter.mp hs
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp (show (x,y) ∈ progressionPairSet D i j s from hs'.2)
    have hc : ({i,j} : Finset ProgressionRole).card < D.core.card := by
      have h2 : ({i,j} : Finset ProgressionRole).card = 2 := by simp [hij]
      rcases H.core_card with h | h <;> omega
    obtain ⟨k,hk,hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hki : k ≠ i := by intro h; apply hkn; simp [h]
    have hkj : k ≠ j := by intro h; apply hkn; simp [h]
    let T : Finset ProgressionRole := {i,j,k}
    have hT : T ⊆ D.core := by
      intro r hr
      simp [T] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hTc : T.card = 3 := by simp [T,hij,Ne.symm hki,Ne.symm hkj]
    obtain ⟨l,hl⟩ : ∃ l : ProgressionRole, l ∉ T := by
      by_contra! hn
      have he : T = Finset.univ := Finset.eq_univ_of_forall hn
      simp [he] at hTc
    have hcount := height_scale_count (d+1) B 1 (heightVector D T l a)
      (1/D.R0) D.μ D.ν (by have hh := H.radius_pos; positivity) H.mu_pos
      (H.mu_le.trans H.nu_ge) (by omega) S (by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp (show (x,y) ∈ progressionPairSet D i j t from ht'.2)
        have hab : a = b := progression_application_pair_unique D H i j hi hj hij s t hs'.1 ht'.1 a b ha hb
          ((congrArg Prod.fst hea).trans (congrArg Prod.fst heb).symm)
          ((congrArg Prod.snd hea).trans (congrArg Prod.snd heb).symm)
        subst b
        obtain ⟨n,hn,hlo,hhi⟩ := H.annular t ht'.1 a hb T hT hTc l hl
        let v := |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*progressionShift n D.zeta|
        have hv : 0 < v := (mul_pos H.mu_pos (radius_positive D H t)).trans_le hlo
        refine ⟨v,annular_height D T l a n B hB (fun j => (hn j).trans hDB) hv,?_⟩
        have hR : 0 < D.radius t := radius_positive D H t
        have he : (1/D.R0*(2:ℝ)^(-t))^1*v = v/D.radius t := by
          rw [pow_one,zpow_neg,ProgressionFamily.radius]
          field_simp [H.radius_pos.ne', (zpow_pos (by norm_num : (0:ℝ)<2) t).ne'] <;> ring
        rw [he]
        exact ⟨(le_div_iff₀ hR).mpr hlo,(div_le_iff₀ hR).mpr hhi⟩)
    have hcount' : (S.card:ℝ) ≤ ((d+1:ℕ):ℝ)*(2*heightScalarAssemblyWidth (d+1) B+(Real.log D.ν-Real.log D.μ)/Real.log 2+1) := by
      simpa only [Nat.cast_one,div_one] using hcount
    exact hcount'.trans (le_max_right _ _)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card:ℝ) ≤ _
    rw [he]
    simpa using (show (0:ℝ) ≤ heightBudget d B D.μ D.ν from le_trans (by norm_num) (le_max_left _ _))

/-- Supply the two derived pair fields to the sparse-count theorem. -/
theorem sparse_hypotheses {d : ℕ} (D : ProgressionFamily d) (H : FrequencyTests D)
    (Cres : ℝ) (B : ℕ) (hB : 1 ≤ B) (hDB : D.B ≤ B)
    (hL : heightBudget d B D.μ D.ν ≤ D.L) (hM : 1 ≤ D.M)
    (hlabel : ∀ i ∈ D.core, ((D.labels i).card:ℝ) ≤ D.M)
    (hside0 : ∀ s ∈ D.scales, 0 ≤ D.sideBudget s)
    (hside : D.core.card = 3 → (∑ s ∈ D.scales, D.sideBudget s) ≤ D.M)
    (hinc : D.core.card = 3 → ∀ s ∈ D.scales, ∀ i ∈ D.core,
      ∀ a ∈ D.labels i, (labelIncidence D i a s:ℝ) ≤ D.sideBudget s)
    (hgap : ∀ s ∈ D.scales, (D.tuples s).Nonempty → ∀ n : Fin d → ℤ, progressionShiftBound n D.Q →
      ¬ (D.μ * D.radius s / 1000 ≤ |progressionShift n D.zeta| ∧ |progressionShift n D.zeta| ≤ 1000*D.ν*D.radius s))
    (hQ : Cres*((d:ℝ)+1)^2*D.B ≤ D.Q) (hSig : Cres*((d:ℝ)+1)^2*D.ν ≤ D.Sig) :
    SparseHypotheses D Cres 1000 := by
  refine {
    core_card := H.core_card
    radius_pos := H.radius_pos
    M_ge := hM
    L_ge := (le_max_left _ _).trans hL
    B_ge := H.B_ge
    mu_pos := H.mu_pos
    mu_le := H.mu_le
    nu_ge := H.nu_ge
    label_bound := hlabel
    tuple_labels := H.tuple_labels
    pair_unique := ?_
    pair_occurs := ?_
    side_nonneg := hside0
    side_sum := hside
    side_incidence := hinc
    separated := H.separated
    annular := H.annular
    pure_shift_gap := hgap
    shift_reserve := hQ
    separation_reserve := hSig }
  · intro i hi j hj hij s hs t ht a ha b hb
    exact progression_application_pair_unique D H i j hi hj hij s t hs ht a b ha hb
  · intro i hi j hj hij x y
    exact (progression_application_pair_occurs D H B hB hDB i j hi hj hij x y).trans hL

/-- Unequal role cardinalities in the first inequality of (34). -/
theorem core_pair_mass {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres) (i j : ProgressionRole) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ D.L*((D.labels i).card:ℝ)*((D.labels j).card:ℝ) := by
  classical
  have h := restricted_pair_mass D Cres H D.scales (fun _ hs => hs) i j hi hj hij (D.labels i) (D.labels j)
  have he (s : ℤ) (hs : s ∈ D.scales) :
      (residualDataRestrict D (fun _ a => a i ∈ D.labels i ∧ a j ∈ D.labels j)).count s = D.count s := by
    unfold ProgressionFamily.count
    congr 1
    ext a
    rw [restrict_mem]
    exact ⟨fun h => h.1,fun ha => ⟨ha,(H.tuple_labels s hs a ha).1 i hi,(H.tuple_labels s hs a ha).1 j hj⟩⟩
  have hsums : (∑ s ∈ D.scales, ((residualDataRestrict D (fun _ a => a i ∈ D.labels i ∧ a j ∈ D.labels j)).count s:ℝ)) = (∑ s ∈ D.scales, (D.count s:ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [he s hs]
  rw [hsums] at h
  exact h

/-- The first inequality of (34) in the core/side case. The side size
is the sum of the scale energy budgets. -/
theorem progression_application_core_side_mass {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres) (hc : D.core.card=3) (i : ProgressionRole) (hi : i ∈ D.core) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ ((D.labels i).card:ℝ)*(∑ s ∈ D.scales, D.sideBudget s) := by
  classical
  have h := core_side_mass D Cres H hc i hi D.scales (fun _ hs => hs) (D.labels i) (fun _ hx => hx)
  have he (s : ℤ) (hs : s ∈ D.scales) :
      (residualDataRestrict D (fun _ a => a i ∈ D.labels i)).count s = D.count s := by
    unfold ProgressionFamily.count
    congr 1
    ext a
    rw [restrict_mem]
    exact ⟨fun h => h.1,fun ha => ⟨ha,(H.tuple_labels s hs a ha).1 i hi⟩⟩
  have hsums : (∑ s ∈ D.scales, ((residualDataRestrict D (fun _ a => a i ∈ D.labels i)).count s:ℝ)) = (∑ s ∈ D.scales, (D.count s:ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [he s hs]
  rw [hsums] at h
  exact h

/-- No separate sparse mass assumption is passed to the application. -/
theorem progression_application_powered_count :
    ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ (d : ℕ) (D : ProgressionFamily d),
      SparseHypotheses D Cres →
      (∑ s ∈ D.scales, (D.count s:ℝ)^(1-1/4160:ℝ)) ≤
        (D.M^2)^(1-1/4160:ℝ) * ((C*sparseLogFactor D*D.L^29)/
          ((1/2:ℝ)^(1-(1-1/4160):ℝ)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-(1-1/4160):ℝ)))) := by
  obtain ⟨C,Cres,hC,hres,hmass⟩ := lemma_9_1
  exact ⟨C,Cres,hC,hres,fun d D H => powered_from_sparse D Cres C H hC.le (hmass d D H)⟩

end TrilinearHilbert
