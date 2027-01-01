/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section02.OuterReduction

/-!
# Lemma 2.1 of the paper (p. 4): the local absolute estimate

If `p_j ≥ 1` and `∑ 1/p_j ≤ 2`, then

  `r⁻² ∫ |w_I(x,t)| ∏ ‖z_j(x+jt)‖ dx dt ≤ C ∏ ‖z_j‖_{p_j,I}`,

for inputs with values in arbitrary normed spaces.  All exponents in `[1,∞]` are allowed, and `C` depends only
on the admissibility constants: it is chosen before the value spaces, the interval, the kernel and the exponents.

The proof is the one of the paper for the endpoints with two exponents one (`slope_pair_integral`: the map
`(x,t) ↦ (x+at, x+bt)` has constant determinant).  Instead of interpolating, `weighted_le_two_largest` bounds
the weighted product of four normalized densities pointwise by the product of the two largest ones.

## Main declarations

* `local_mixed_moments`: the estimate with the norms written as moments.
* `lemma_2_1_scalar`: Lemma 2.1 for complex-valued inputs.
* `Manuscript.lemma_2_1`: **Lemma 2.1**.
-/

noncomputable section
namespace TrilinearHilbert.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- The exact determinant factor for any distinct pair of real slopes. -/
theorem slope_pair_integral (a b : ℝ) (hab : a ≠ b) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z : ℝ × ℝ, F (z.1+a*z.2)*G (z.1+b*z.2)) =
      ENNReal.ofReal |(b-a)⁻¹| * ((∫⁻ u, F u)*(∫⁻ v, G v)) := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hm : Measurable (fun z : ℝ × ℝ => F (z.1+a*z.2)*G (z.1+b*z.2)) :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  have hm' : Measurable (fun z : ℝ × ℝ => F z.1*G (z.1+d*z.2)) :=
    (hF.comp measurable_fst).mul (hG.comp (by fun_prop))
  have hs (t : ℝ) : (∫⁻ x, F (x+a*t)*G (x+b*t)) = ∫⁻ u, F u*G (u+d*t) := by
    calc
      _ = ∫⁻ x, (fun u => F u*G (u+d*t)) (x+a*t) := by
        apply lintegral_congr
        intro x
        congr 1
        congr 1
        dsimp [d]
        ring
      _ = _ := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u => F u*G (u+d*t)) (a*t)
  have ht (u : ℝ) : (∫⁻ t, G (u+d*t)) = ENNReal.ofReal |d⁻¹| * ∫⁻ v, G v := by
    let H : ℝ → ℝ≥0∞ := fun x => G (u+x)
    have hH : Measurable H := hG.comp (by fun_prop)
    calc
      _ = ∫⁻ x, H x ∂Measure.map (fun t : ℝ => d*t) volume := by
        rw [lintegral_map hH (by fun_prop : Measurable (fun t : ℝ => d*t))]
      _ = ENNReal.ofReal |d⁻¹| * ∫⁻ x, H x := by
        rw [Real.map_volume_mul_left hd, lintegral_smul_measure, smul_eq_mul]
      _ = _ := by
        congr 1
        simpa [H, add_comm u] using (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) G u)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ t, ∫⁻ x, F (x+a*t)*G (x+b*t) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, ∫⁻ u, F u*G (u+d*t) := lintegral_congr hs
    _ = ∫⁻ u, ∫⁻ t, F u*G (u+d*t) := (lintegral_lintegral_swap hm'.aemeasurable).symm
    _ = ∫⁻ u, F u*(ENNReal.ofReal |d⁻¹| * ∫⁻ v, G v) := by
      apply lintegral_congr
      intro u
      rw [lintegral_const_mul (f := fun t : ℝ => G (u+d*t)) _ (hG.comp (by fun_prop)), ht]
    _ = _ := by rw [lintegral_mul_const _ hF]; ac_rfl

/-- Integer progression slopes give a contraction at all six pair endpoints. -/
theorem progression_pair_le (i j : Fin 4) (hij : i ≠ j) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z : ℝ × ℝ, F (progressionCoordinate z.1 z.2 i)*G (progressionCoordinate z.1 z.2 j)) ≤
      (∫⁻ x, F x)*(∫⁻ x, G x) := by
  have hd : (i.val : ℝ) ≠ (j.val : ℝ) := by
    intro he
    apply hij
    apply Fin.ext
    exact_mod_cast he
  unfold progressionCoordinate
  rw [slope_pair_integral _ _ hd F G hF hG]
  have hdist : 1 ≤ |(j.val : ℝ)-(i.val : ℝ)| := by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at *
  have hinv : |((j.val : ℝ)-(i.val : ℝ))⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hdist
  calc
    _ ≤ 1 * ((∫⁻ x, F x)*(∫⁻ x, G x)) :=
      _root_.mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hinv) _
    _ = _ := one_mul _

/-- Full reciprocal-exponent polytope, pointwise. For positive quantities
at least one, the weighted product is at most the product of the two
largest quantities. The proof uses logarithms and the bound on total
weight, and works also for zero reciprocal exponents. -/
theorem weighted_le_two_largest (u a : Fin 4 → ℝ)
    (hu : ∀ i, 1 ≤ u i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hs : ∑ i, a i ≤ 2) :
    ∃ i j : Fin 4, i ≠ j ∧ (∏ k, (u k) ^ (a k)) ≤ u i*u j := by
  classical
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) u Finset.univ_nonempty
  have hne : (Finset.univ.erase i : Finset (Fin 4)).Nonempty := by
    apply Finset.card_pos.mp
    simp
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) u hne
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hlog (k : Fin 4) : 0 ≤ Real.log (u k) := Real.log_nonneg (hu k)
  have hp (k : Fin 4) : 0 < u k := lt_of_lt_of_le zero_lt_one (hu k)
  have hjiLog : Real.log (u j) ≤ Real.log (u i) :=
    Real.strictMonoOn_log.monotoneOn (hp j) (hp i) (himax j (Finset.mem_univ j))
  have hrest : (∑ k ∈ Finset.univ.erase i, Real.log (u k)*a k) ≤
      Real.log (u j)*(∑ k ∈ Finset.univ.erase i, a k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (Real.strictMonoOn_log.monotoneOn (hp k) (hp j) (hjmax k hk)) (ha k).1
  have hsum : (∑ k ∈ Finset.univ.erase i, a k) + a i = ∑ k, a k :=
    Finset.sum_erase_add _ _ hi
  have hsplit : (∑ k ∈ Finset.univ.erase i, Real.log (u k)*a k) + Real.log (u i)*a i =
      ∑ k, Real.log (u k)*a k := Finset.sum_erase_add _ _ hi
  have htotal : (∑ k, Real.log (u k)*a k) ≤ Real.log (u i)+Real.log (u j) := by
    have h1 := mul_le_mul_of_nonneg_left (show (∑ k ∈ Finset.univ.erase i, a k) ≤ 2-a i by linarith) (hlog j)
    have h2 := mul_nonneg (sub_nonneg.mpr hjiLog) (sub_nonneg.mpr (ha i).2)
    nlinarith
  refine ⟨i,j,hji.symm,?_⟩
  calc
    (∏ k, (u k) ^ (a k)) = ∏ k, Real.exp (Real.log (u k)*a k) :=
      Finset.prod_congr rfl (fun k _ => Real.rpow_def_of_pos (hp k) (a k))
    _ = Real.exp (∑ k, Real.log (u k)*a k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (u i)+Real.log (u j)) := Real.exp_le_exp.mpr htotal
    _ = u i*u j := by rw [Real.exp_add, Real.exp_log (hp i), Real.exp_log (hp j)]

/-- All exponent weights in the full polytope, on the actual admissible
kernel. The functions g are normalized positive densities (at least one),
with local integral at most 2r; the input norms are bounded pointwise
by A_j g_j^(a_j). This replaces the interpolation step of the paper by a
direct argument for the positive form. -/
theorem local_mixed_density (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (g : Fin 4 → ℝ → ℝ) (a A : Fin 4 → ℝ)
    (hg : ∀ j, Measurable (g j)) (hpos : ∀ j x, 1 ≤ g j x)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hs : ∑ j, a j ≤ 2)
    (hA : ∀ j, 0 ≤ A j)
    (hdom : ∀ j x, x ∈ cellInterval L I → ‖f j x‖ ≤ A j * (g j x)^(a j))
    (hmass : ∀ j, (∫⁻ x in cellInterval L I, ENNReal.ofReal (g j x)) ≤
      2 * ENNReal.ofReal (L.scale I.1)) :
    absoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  classical
  let r : ℝ≥0∞ := ENNReal.ofReal (L.scale I.1)
  let D : ℝ≥0∞ := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  let M : ℝ≥0∞ := ENNReal.ofReal (∏ j, A j)
  let P : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  let G : Fin 4 → ℝ → ℝ≥0∞ := fun j =>
    (cellInterval L I).indicator (fun x => ENNReal.ofReal (g j x))
  let B : (Fin 4 × Fin 4) → (ℝ × ℝ) → ℝ≥0∞ := fun ij z =>
    G ij.1 (progressionCoordinate z.1 z.2 ij.1) *
      G ij.2 (progressionCoordinate z.1 z.2 ij.2)
  have hG (j : Fin 4) : Measurable (G j) :=
    (ENNReal.measurable_ofReal.comp (hg j)).indicator measurableSet_Ico
  have hB (ij : Fin 4 × Fin 4) : Measurable (B ij) :=
    ((hG ij.1).comp (by unfold progressionCoordinate; fun_prop)).mul
      ((hG ij.2).comp (by unfold progressionCoordinate; fun_prop))
  have hmass' (j : Fin 4) : (∫⁻ x, G j x) ≤ 2*r := by
    exact (lintegral_indicator (s := cellInterval L I) measurableSet_Ico _).trans_le (hmass j)
  have hpair (ij : Fin 4 × Fin 4) (hij : ij ∈ P) :
      (∫⁻ z : ℝ × ℝ, B ij z) ≤ (2*r)^2 := by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    exact (progression_pair_le ij.1 ij.2 hne _ _ (hG _) (hG _)).trans
      (by rw [pow_two]; exact mul_le_mul' (hmass' _) (hmass' _))
  have hpoint (z : ℝ × ℝ) :
      ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖) ≤
        D*M*(∑ ij ∈ P, B ij z) := by
    by_cases hz : w z.1 z.2 = 0
    · simp [hz]
    · let u : Fin 4 → ℝ := fun j => g j (progressionCoordinate z.1 z.2 j)
      have hloc (j : Fin 4) := kernel_support L I c0 C0 hc w hw z.1 z.2 hz j
      obtain ⟨i,j,hij,hmax⟩ := weighted_le_two_largest u a (fun k => hpos _ _) ha hs
      have hprod : (∏ k : Fin 4, ‖f k (progressionCoordinate z.1 z.2 k)‖) ≤
          (∏ k, A k)*(u i*u j) := by
        calc
          _ ≤ ∏ k, A k * (u k)^(a k) := Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
            (fun k _ => hdom k _ (hloc k))
          _ = (∏ k, A k)*(∏ k, (u k)^(a k)) := Finset.prod_mul_distrib
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Finset.prod_nonneg (fun k _ => hA k))
      have hnorm : ‖w z.1 z.2‖ * (∏ k : Fin 4, ‖f k (progressionCoordinate z.1 z.2 k)‖) ≤
          Real.rpow (2*C0) (2*C0) * ((∏ k, A k)*(u i*u j)) :=
        mul_le_mul (kernel_bound L I c0 C0 w hw z.1 z.2) hprod
          (Finset.prod_nonneg (fun k _ => norm_nonneg _)) ((norm_nonneg (w z.1 z.2)).trans (kernel_bound L I c0 C0 w hw z.1 z.2))
      -- The nonnegative constant follows from the kernel bound, without a
      -- separate restriction on C0. Use it to expand ofReal of products.
      have hD0 : 0 ≤ Real.rpow (2*C0) (2*C0) :=
        (norm_nonneg (w z.1 z.2)).trans (kernel_bound L I c0 C0 w hw z.1 z.2)
      have hM0 : 0 ≤ ∏ k, A k := Finset.prod_nonneg (fun k _ => hA k)
      have hterm : B (i,j) z = ENNReal.ofReal (u i*u j) := by
        simp only [B, G, Set.indicator_of_mem (hloc i), Set.indicator_of_mem (hloc j)]
        rw [ENNReal.ofReal_mul (le_trans zero_le_one (hpos i _))]
      have hp : (i,j) ∈ P := by simp [P, hij]
      calc
        _ ≤ ENNReal.ofReal (Real.rpow (2*C0) (2*C0) * ((∏ k, A k)*(u i*u j))) :=
          ENNReal.ofReal_le_ofReal hnorm
        _ = D*M*B (i,j) z := by
          rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_mul hM0, hterm]
          dsimp [D,M]
          ac_rfl
        _ ≤ _ := _root_.mul_le_mul_right (Finset.single_le_sum
          (f := fun ij => B ij z) (fun k _ => zero_le) hp) _
  have hcount : P.card = 12 := by
    dsimp [P]
    decide
  have hDfin : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMfin : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne'
  have hrfin : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum : (∫⁻ z : ℝ × ℝ, ∑ ij ∈ P, B ij z) ≤ 48*r^2 := by
    rw [lintegral_finsetSum _ (fun ij _ => hB ij)]
    calc
      _ ≤ ∑ _ij ∈ P, (2*r)^2 := Finset.sum_le_sum hpair
      _ = _ := by simp [hcount, pow_two, mul_assoc]; ring
  have hcancel : r⁻¹^2 * r^2 = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel hr0 hrfin, one_pow]
  unfold absoluteLocalForm
  change r⁻¹^2 * _ ≤ 48*D*M
  calc
    _ ≤ r⁻¹^2 * ∫⁻ z : ℝ × ℝ, D*M*(∑ ij ∈ P, B ij z) :=
      _root_.mul_le_mul_right (lintegral_mono hpoint) _
    _ = r⁻¹^2 * (D*M*(∫⁻ z : ℝ × ℝ, ∑ ij ∈ P, B ij z)) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hDfin hMfin)]
    _ ≤ r⁻¹^2 * (D*M*(48*r^2)) := _root_.mul_le_mul_right (_root_.mul_le_mul_right hsum _) _
    _ = 48*D*M := by
      calc
        _ = (48*D*M)*(r⁻¹^2*r^2) := by ac_rfl
        _ = _ := by rw [hcancel, mul_one]

/-- Construct the densities from the actual input norms. For a positive
reciprocal a_j the moment hypothesis is precisely the local L^{1/a_j}
normalization with upper bound A_j; at a_j=0 it is the L∞ pointwise
normalization. The inputs are measurable and the upper bounds positive. -/
theorem local_mixed_moments (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (a A : Fin 4 → ℝ) (hf : ∀ j, Measurable (f j))
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hs : ∑ j, a j ≤ 2)
    (hA : ∀ j, 0 < A j)
    (hm : ∀ j, 0 < a j →
      (∫⁻ x in cellInterval L I, ENNReal.ofReal ((‖f j x‖ / A j)^((a j)⁻¹))) ≤
        ENNReal.ofReal (L.scale I.1))
    (hinfty : ∀ j, a j = 0 → ∀ x ∈ cellInterval L I, ‖f j x‖ ≤ A j) :
    absoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  let g : Fin 4 → ℝ → ℝ := fun j x =>
    if a j = 0 then 1 else max 1 ((‖f j x‖ / A j)^((a j)⁻¹))
  apply local_mixed_density L I c0 C0 hc w hw f g a A
  · intro j
    by_cases h : a j = 0
    · simp [g,h]
    · have hq : Measurable (fun x => (‖f j x‖ / A j)^((a j)⁻¹)) :=
        Measurable.pow ((hf j).norm.div_const (A j)) measurable_const
      simpa only [g,h,if_false] using measurable_const.max hq
  · intro j x
    by_cases h : a j = 0 <;> simp [g,h]
  · exact ha
  · exact hs
  · exact fun j => (hA j).le
  · intro j x hx
    by_cases h : a j = 0
    · simpa [g,h] using hinfty j h x hx
    · have hp : 0 < a j := lt_of_le_of_ne (ha j).1 (Ne.symm h)
      have hbase : 0 ≤ ‖f j x‖ / A j := div_nonneg (norm_nonneg _) (hA j).le
      have hg : (‖f j x‖ / A j)^((a j)⁻¹) ≤ g j x := by simp [g,h]
      have hr : ‖f j x‖ / A j ≤ (g j x)^(a j) := by
        calc
          _ = ((‖f j x‖ / A j)^((a j)⁻¹))^(a j) := by
            rw [← Real.rpow_mul hbase, inv_mul_cancel₀ h, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hg hp.le
      simpa only [mul_comm] using (div_le_iff₀ (hA j)).mp hr
  · intro j
    let r := ENNReal.ofReal (L.scale I.1)
    have hconst : (∫⁻ _x in cellInterval L I, (1:ℝ≥0∞)) = r := by
      simp [r, cell_volume, measurableSet_Ico]
    by_cases h : a j = 0
    · simp only [g,h,if_true,ENNReal.ofReal_one]
      rw [hconst]
      calc
        r = 1*r := (one_mul r).symm
        _ ≤ 2*r := _root_.mul_le_mul_left (by norm_num) r
    · have hp : 0 < a j := lt_of_le_of_ne (ha j).1 (Ne.symm h)
      let Q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((‖f j x‖ / A j)^((a j)⁻¹))
      have hpoint (x : ℝ) : ENNReal.ofReal (g j x) ≤ 1 + Q x := by
        have hq : 0 ≤ (‖f j x‖ / A j)^((a j)⁻¹) :=
          Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hA j).le) _
        have hh : max 1 ((‖f j x‖ / A j)^((a j)⁻¹)) ≤
            1 + (‖f j x‖ / A j)^((a j)⁻¹) := max_le (by linarith) (by linarith)
        simpa [g,h,Q,ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) hq] using
          ENNReal.ofReal_le_ofReal hh
      calc
        _ ≤ ∫⁻ x in cellInterval L I, 1 + Q x := lintegral_mono hpoint
        _ = (∫⁻ _x in cellInterval L I, (1:ℝ≥0∞)) + ∫⁻ x in cellInterval L I, Q x := by
          rw [lintegral_add_left measurable_const]
        _ ≤ r+r := add_le_add (le_of_eq hconst) (hm j hp)
        _ = _ := by rw [two_mul]

/-- A.e. equality for the actual positive local integral, including
functions not themselves Borel measurable. -/
theorem absolute_form_congr_ae (r : ℝ) (w : ℝ → ℝ → ℂ)
    (f g : Fin 4 → ℝ → ℂ) (he : ∀ j, f j =ᵐ[volume] g j) :
    absoluteLocalForm r w f = absoluteLocalForm r w g := by
  have hj (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) :=
    (progression_quasi_preserving j).ae_eq_comp (he j)
  unfold absoluteLocalForm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hj] with z hz
  have hp : (∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖) =
      ∏ j : Fin 4, ‖g j (progressionCoordinate z.1 z.2 j)‖ :=
    Finset.prod_congr rfl (fun j _ => congrArg norm (hz j))
  rw [hp]

/-- Global null sets remain null on each normalized cell. -/
theorem cell_congr_ae (L : GridLattice) (I : GridCell)
    (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) : f =ᵐ[cellMeasure L I] g := by
  have hr : f =ᵐ[volume.restrict (cellInterval L I)] g := ae_restrict_of_ae h
  change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)), f x = g x
  change ∀ᵐ x ∂(volume.restrict (cellInterval L I)), f x = g x at hr
  rw [ae_iff] at hr ⊢
  rw [Measure.smul_apply, smul_eq_mul, hr, mul_zero]

/-- The normalized p-moment identity needs only local a.e. measurability,
not a global Lp hypothesis. It is valid for zero and infinite moments. -/
theorem cell_norm_eq_average (L : GridLattice) (I : GridCell) (p : ℝ) (hp : 0 < p)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (cellMeasure L I)) :
    cellNorm L I (ENNReal.ofReal p) f = (outerAverage L I p f) ^ p⁻¹ := by
  unfold cellNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hp.le, lintegral_smul_measure, smul_eq_mul, one_div]
  have he (x : ℝ) : ‖f x‖ₑ ^ p = outerDensity p f x := by
    change ‖f x‖ₑ ^ p = ENNReal.ofReal (‖f x‖ ^ p)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  simp_rw [he] <;> rfl

/-- Raise the norm inequality to p; then recover the unnormalized
moment of the function divided by a strictly positive upper bound.
The factor of the cell length is exact. -/
theorem moment_of_cell_norm_le (L : GridLattice) (I : GridCell)
    (p A : ℝ) (hp : 0 < p) (hA : 0 < A) (f : ℝ → ℂ)
    (hf : Measurable f)
    (hn : cellNorm L I (ENNReal.ofReal p) f ≤ ENNReal.ofReal A) :
    (∫⁻ x in cellInterval L I, ENNReal.ofReal ((‖f x‖ / A)^p)) ≤ outerLength L I := by
  let r := outerLength L I
  let B := ENNReal.ofReal A
  let Q := outerAverage L I p f
  have hnorm := cell_norm_eq_average L I p hp f hf.aestronglyMeasurable
  have hQ : Q ^ p⁻¹ ≤ B := by
    rw [hnorm] at hn
    exact hn
  have hpow := ENNReal.rpow_le_rpow hQ hp.le
  have hQ' : Q ≤ B ^ p := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hB0 : B ^ p ≠ 0 := by
    have hB : B ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
    exact fun h => absurd ((ENNReal.rpow_eq_zero_iff_of_pos hp).mp h) hB
  have hBt : B ^ p ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos hp).2 ENNReal.ofReal_lt_top).ne
  have hpoint (x : ℝ) : ENNReal.ofReal ((‖f x‖ / A)^p) =
      (B ^ p)⁻¹ * outerDensity p f x := by
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hA.le),
      Real.inv_rpow hA.le, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    unfold outerDensity B
    rw [ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hA _),
      ENNReal.ofReal_rpow_of_nonneg hA.le hp.le]
    ac_rfl
  have hm : Measurable (outerDensity p f) := by
    unfold outerDensity
    exact ENNReal.measurable_ofReal.comp (hf.norm.pow_const p)
  simp_rw [hpoint]
  rw [lintegral_const_mul _ hm, outer_average_mass]
  change (B ^ p)⁻¹ * (Q*r) ≤ r
  calc
    _ ≤ (B ^ p)⁻¹ * ((B ^ p)*r) := _root_.mul_le_mul_right (_root_.mul_le_mul_left hQ' r) _
    _ = r := by rw [← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]

/-- Normalization does not change the null sets of the restricted measure. -/
theorem ae_restrict_of_cell (L : GridLattice) (I : GridCell) (P : ℝ → Prop)
    (h : ∀ᵐ x ∂cellMeasure L I, P x) :
    ∀ᵐ x ∂volume.restrict (cellInterval L I), P x := by
  change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I)), P x at h
  rw [ae_iff, Measure.smul_apply, smul_eq_mul] at h
  rw [ae_iff]
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- An a.e. equality on the normalized cell is sufficient for the
actual kernel integral, since the kernel is supported in that cell in
all four progression coordinates. -/
theorem absolute_form_congr_cell (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f g : Fin 4 → ℝ → ℂ)
    (he : ∀ j, f j =ᵐ[cellMeasure L I] g j) :
    absoluteLocalForm (L.scale I.1) w f = absoluteLocalForm (L.scale I.1) w g := by
  have hglobal (j : Fin 4) : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ cellInterval L I → f j x = g j x := by
    have h := ae_restrict_of_cell L I (fun x => f j x = g j x) (he j)
    exact (ae_restrict_iff' measurableSet_Ico).mp h
  have hp (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      progressionCoordinate z.1 z.2 j ∈ cellInterval L I →
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) :=
    (progression_quasi_preserving j).ae (hglobal j)
  unfold absoluteLocalForm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hp] with z hz
  by_cases h : w z.1 z.2 = 0
  · simp [h]
  · have hh (j : Fin 4) := hz j (kernel_support L I c0 C0 hc w hw z.1 z.2 h j)
    simp_rw [hh]

/-- For a finite essential supremum bound, clipping the measurable
representative changes it only on a normalized-cell null set. -/
theorem ess_sup_clip (L : GridLattice) (I : GridCell) (g : ℝ → ℂ)
    (hg : Measurable g) (A : ℝ) (hA : 0 ≤ A)
    (h : cellNorm L I ⊤ g ≤ ENNReal.ofReal A) :
    ∃ k : ℝ → ℂ, Measurable k ∧ g =ᵐ[cellMeasure L I] k ∧ ∀ x, ‖k x‖ ≤ A := by
  let k : ℝ → ℂ := fun x => if ‖g x‖ ≤ A then g x else 0
  have hm : Measurable k := by
    apply Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have he : ∀ᵐ x ∂cellMeasure L I, ‖g x‖ₑ ≤ ENNReal.ofReal A := by
    have hh : ∀ᵐ x ∂cellMeasure L I, ‖g x‖ₑ ≤ cellNorm L I ⊤ g := by
      unfold cellNorm
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    exact hh.mono (fun x hx => hx.trans h)
  refine ⟨k, hm, ?_, ?_⟩
  · filter_upwards [he] with x hx
    have hx' : ‖g x‖ ≤ A := by
      rw [← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_ofReal_iff hA).mp hx
    simp [k, hx']
  · intro x
    by_cases hx : ‖g x‖ ≤ A <;> simp [k, hx, hA]

/-- Positive finite norm upper bounds, with arbitrary mixtures of finite
exponents and infinity. Reciprocal exponents are the original ENNReal
reciprocals, converted to real numbers only after proving finiteness. -/
theorem local_mixed_upper (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (p : Fin 4 → ℝ≥0∞) (A : Fin 4 → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hs : ∑ j, (p j)⁻¹ ≤ 2) (hA : ∀ j, 0 < A j)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hn : ∀ j, cellNorm L I (p j) (f j) ≤ ENNReal.ofReal (A j)) :
    absoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  classical
  let g : Fin 4 → ℝ → ℂ := fun j => (hf j).mk (f j)
  have hg (j : Fin 4) : Measurable (g j) := (hf j).stronglyMeasurable_mk.measurable
  have he (j : Fin 4) : f j =ᵐ[cellMeasure L I] g j :=
    cell_congr_ae L I _ _ (hf j).ae_eq_mk
  have hng (j : Fin 4) : cellNorm L I (p j) (g j) ≤ ENNReal.ofReal (A j) := by
    have hh : cellNorm L I (p j) (f j) = cellNorm L I (p j) (g j) :=
      eLpNorm_congr_ae (he j)
    rw [← hh]
    exact hn j
  have hex (j : Fin 4) : ∃ k : ℝ → ℂ, Measurable k ∧ g j =ᵐ[cellMeasure L I] k ∧
      (p j = ⊤ → ∀ x, ‖k x‖ ≤ A j) := by
    by_cases h : p j = ⊤
    · obtain ⟨k, hk, heq, hb⟩ := ess_sup_clip L I (g j) (hg j) (A j) (hA j).le
        (by simpa [h] using hng j)
      exact ⟨k, hk, heq, fun _ => hb⟩
    · exact ⟨g j, hg j, Filter.EventuallyEq.rfl, fun ht => False.elim (h ht)⟩
  choose k hk hek hkinf using hex
  have hnk (j : Fin 4) : cellNorm L I (p j) (k j) ≤ ENNReal.ofReal (A j) := by
    have hh : cellNorm L I (p j) (g j) = cellNorm L I (p j) (k j) :=
      eLpNorm_congr_ae (hek j)
    rw [← hh]
    exact hng j
  let a : Fin 4 → ℝ := fun j => ((p j)⁻¹).toReal
  have hp0 (j : Fin 4) : p j ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hp j))
  have hrec (j : Fin 4) : (p j)⁻¹ ≤ 1 := by
    simpa using (ENNReal.inv_le_inv.mpr (hp j))
  have hrecfin (j : Fin 4) : (p j)⁻¹ ≠ ⊤ := ne_of_lt ((hrec j).trans_lt (by norm_num))
  have ha (j : Fin 4) : 0 ≤ a j ∧ a j ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [a] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) (hrec j)
  have hsum : ∑ j, a j ≤ 2 := by
    have hh := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hs
    rw [ENNReal.toReal_sum (fun j _ => hrecfin j)] at hh
    simpa [a] using hh
  have hzero (j : Fin 4) : a j = 0 ↔ p j = ⊤ := by
    change ((p j)⁻¹).toReal = 0 ↔ _
    rw [ENNReal.toReal_eq_zero_iff]
    simp [hrecfin j]
  rw [absolute_form_congr_cell L I c0 C0 hc w hw f k (fun j => (he j).trans (hek j))]
  apply local_mixed_moments L I c0 C0 hc w hw k a A hk ha hsum hA
  · intro j hj
    have ht : p j ≠ ⊤ := fun h => (ne_of_gt hj) ((hzero j).2 h)
    have heq : ENNReal.ofReal ((p j).toReal) = p j := ENNReal.ofReal_toReal ht
    have hp' : 0 < (p j).toReal := ENNReal.toReal_pos (hp0 j) ht
    have ha' : (a j)⁻¹ = (p j).toReal := by simp [a, ENNReal.toReal_inv]
    rw [ha']
    apply moment_of_cell_norm_le L I (p j).toReal (A j) hp' (hA j) (k j) (hk j)
    simpa [heq] using hnk j
  · intro j hj x _
    exact hkinf j ((hzero j).1 hj) x

/-- A zero local norm kills the original integral, including when other
slots have infinite norms. This avoids treating zero times infinity as
an indeterminate quantity. -/
theorem local_zero_norm (L : GridLattice) (I : GridCell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : AdmissibleKernel L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (j : Fin 4) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hz : cellNorm L I p (f j) = 0) :
    absoluteLocalForm (L.scale I.1) w f = 0 := by
  classical
  have hzero : f j =ᵐ[cellMeasure L I] (0 : ℝ → ℂ) := by
    unfold cellNorm at hz
    exact (eLpNorm_eq_zero_iff hp).mp hz
  let g : Fin 4 → ℝ → ℂ := fun i => if i = j then 0 else f i
  have hg (i : Fin 4) : f i =ᵐ[cellMeasure L I] g i := by
    by_cases h : i = j
    · subst i
      simpa [g] using hzero
    · simp [g,h]
  rw [absolute_form_congr_cell L I c0 C0 hc w hw f g hg]
  unfold absoluteLocalForm
  have hpoint (z : ℝ × ℝ) : (∏ i : Fin 4, ‖g i (progressionCoordinate z.1 z.2 i)‖) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [g]
  simp [hpoint]

/-- **Lemma 2.1 for scalar inputs**, with no restriction on the norms.
Infinite norms are handled after excluding the slots with zero norm. -/
theorem lemma_2_1_scalar (c0 C0 : ℝ) (hc : 0 < c0) : Lemma2_1Scalar c0 C0 := by
  classical
  let C : ℝ≥0∞ := max 1 (48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)))
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact max_lt (by norm_num) (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
  intro L I w f p hw hp hs hf
  let N : Fin 4 → ℝ≥0∞ := fun j => cellNorm L I (p j) (f j)
  by_cases hz : ∃ j, N j = 0
  · obtain ⟨j,hj⟩ := hz
    rw [local_zero_norm L I c0 C0 hc w hw f j (p j)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (hp j))) hj]
    exact zero_le
  have hn0 (j : Fin 4) : N j ≠ 0 := fun h => hz ⟨j,h⟩
  by_cases ht : ∃ j, N j = ⊤
  · obtain ⟨j,hj⟩ := ht
    have hprod : (∏ i, N i) = ⊤ := by
      have hrest : (∏ i ∈ Finset.univ.erase j, N i) ≠ 0 := by
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn0 i)
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hj, ENNReal.mul_top hrest]
    have hc' : C ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    change _ ≤ C * (∏ i, N i)
    rw [hprod, ENNReal.mul_top hc']
    exact le_top
  have hnt (j : Fin 4) : N j ≠ ⊤ := fun h => ht ⟨j,h⟩
  let A : Fin 4 → ℝ := fun j => (N j).toReal
  have hA (j : Fin 4) : 0 < A j := ENNReal.toReal_pos (hn0 j) (hnt j)
  have hAn (j : Fin 4) : ENNReal.ofReal (A j) = N j := ENNReal.ofReal_toReal (hnt j)
  have hh := local_mixed_upper L I c0 C0 hc w hw f p A hp hs hA hf
    (fun j => le_of_eq (hAn j).symm)
  have hprod : ENNReal.ofReal (∏ j, A j) = ∏ j, N j := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (hA j).le)]
    exact Finset.prod_congr rfl (fun j _ => hAn j)
  rw [hprod] at hh
  exact hh.trans (_root_.mul_le_mul_left (le_max_right _ _) _)

end TrilinearHilbert.Native

namespace TrilinearHilbert.Manuscript
open MeasureTheory
open scoped ENNReal BigOperators

universe u

/-- **Lemma 2.1 (local absolute estimate).**  The value spaces may differ from slot to slot. -/
theorem lemma_2_1 (c0 C0 : ℝ) (hc : 0 < c0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (E : Fin 4 → Type u) [∀ j, NormedAddCommGroup (E j)]
      (L : GridLattice) (I : GridCell) (w : ℝ → ℝ → ℂ) (z : (j : Fin 4) → ℝ → E j) (p : Fin 4 → ℝ≥0∞),
      AdmissibleKernel L I c0 C0 w → (∀ j, 1 ≤ p j) → (∑ j, (p j)⁻¹) ≤ 2 →
      (∀ j, AEStronglyMeasurable (z j) volume) →
      (ENNReal.ofReal (L.scale I.1))⁻¹ ^ 2 * ∫⁻ y : ℝ × ℝ,
          ENNReal.ofReal (‖w y.1 y.2‖ * ∏ j : Fin 4, ‖z j (progressionCoordinate y.1 y.2 j)‖) ≤
        C * ∏ j, eLpNorm (z j) (p j) (Native.cellMeasure L I) := by
  obtain ⟨C, hC, hscalar⟩ := Native.lemma_2_1_scalar c0 C0 hc
  refine ⟨C, hC, ?_⟩
  intro E _ L I w z p hw hp hs hz
  -- the form and the norms only see the norms of the inputs
  let g : Fin 4 → ℝ → ℂ := fun j x => (‖z j x‖ : ℂ)
  have hg (j : Fin 4) : AEStronglyMeasurable (g j) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hz j).norm
  have hnorm (j : Fin 4) (x : ℝ) : ‖g j x‖ = ‖z j x‖ := by
    simp [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have heq (j : Fin 4) : cellNorm L I (p j) (g j) = eLpNorm (z j) (p j) (Native.cellMeasure L I) :=
    eLpNorm_congr_norm_ae ((hg j).restrict.smul_measure _) ((hz j).restrict.smul_measure _)
      (Filter.Eventually.of_forall (hnorm j))
  have h := hscalar L I w g p hw hp hs hg
  simp_rw [heq] at h
  unfold absoluteLocalForm at h
  simp_rw [hnorm] at h
  exact h

end TrilinearHilbert.Manuscript

end
