/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_10
import TrilinearHilbert.Section04.Lemma4_6
import TrilinearHilbert.Section04.Lemma4_8
import TrilinearHilbert.Section04.Lemma4_9

/-!
# Lemma 4.12

## Contents

1. Lemma 4.12: the normalized four-linear form and its absolute estimates
2. Lemma 4.12: Lemma 4.5 with the high shells discarded (p. 28)
3. Lemma 4.12: one separated term with a large form gives a moment (pp. 28–29)
4. Lemma 4.12: an atom pair with a large form gives a moment (p. 28)
5. Lemma 4.12 (local detection) for bounded inputs, from Theorem 4.7
6. Lemma 4.12 (local detection), pp. 27–29, from Theorem 4.7
-/

/-!
# Lemma 4.12: the normalized four-linear form and its absolute estimates

Everything here is on `I = [0,1)`.  For four distinct slots `a, b, c, d`,

  `Fm a b c d W R h u v = ∬ W(x,t) R(x+at) h(x+bt) u(x+ct) v(x+dt) dx dt`.

* `G22`, `Gu`, `Gv`, `Gh` — absolute estimates with exponents `(2,2,2,2)`, `(2,∞,1,2)`,
  `(2,∞,2,1)` and `(1,1,∞,∞)` for `(R,h,u,v)`.  The first three are the cases of Lemma 2.1 used for
  the clipping step.  The paper uses `(2,q,q',2)` for the tails of `u` and `v`; after `h` has been
  clipped, `(2,∞,1,2)` is enough and follows from Cauchy–Schwarz alone, without interpolation;
* `Bl` — the form as a bilinear map on square-integrable functions on `I`;
* `HI_eq_Fm` — `H_I` is `Fm`; `vn_h`, `vn_u` — the first bound of Lemma 4.11 for `h` and for `u`;
* `Kf`, `Kf_le`, `Kf_prod` — forms with only two free inputs, and the product formula
  `∬ f(x+at) g(x+dt) = |d−a|⁻¹ ∫f ∫g`.
-/

namespace TrilinearHilbert.Manuscript.Detect

open MeasureTheory Set VonNeumann Decomposition
open scoped ENNReal

noncomputable section

/-! ### Slots -/

/-- The slot `j` as a real number. -/
def sl (j : Fin 4) : ℝ := ((j : ℕ) : ℝ)

theorem sl_ne {a b : Fin 4} (h : a ≠ b) : sl a ≠ sl b := fun h' =>
  h (Fin.ext (by unfold sl at h'; exact_mod_cast h'))

theorem sl_inv {a b : Fin 4} (h : a ≠ b) : |(sl b - sl a)⁻¹| ≤ 1 := by
  rw [abs_inv]
  refine inv_le_one_of_one_le₀ ?_
  have h0 : ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) ≠ 0 := sub_ne_zero.2 fun h' =>
    h (Fin.ext (by exact_mod_cast h'.symm))
  have h1 : (1 : ℤ) ≤ |((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)| := Int.one_le_abs h0
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
  unfold sl
  push_cast at h2
  exact h2

/-- `y_j = x + j t`. -/
def yy (j : Fin 4) (p : ℝ × ℝ) : ℝ := p.1 + sl j * p.2

theorem yy_measurable (j : Fin 4) : Measurable (yy j) :=
  measurable_fst.add (measurable_const.mul measurable_snd)

/-! ### Three estimates for nonnegative functions -/

theorem pair_le {a b : Fin 4} (h : a ≠ b) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ p : ℝ × ℝ, f (yy a p) * g (yy b p) ≤ (∫⁻ y, f y) * ∫⁻ y, g y := by
  have hm : Measurable fun p : ℝ × ℝ => f (yy a p) * g (yy b p) :=
    (hf.comp (yy_measurable a)).mul (hg.comp (yy_measurable b))
  rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hm.aemeasurable]
  show ∫⁻ x, ∫⁻ t, f (x + sl a * t) * g (x + sl b * t) ≤ _
  rw [LocalForm.progression_two_L1 (sl_ne h).symm hf hg, mul_assoc]
  calc _ ≤ 1 * ((∫⁻ y, f y) * ∫⁻ y, g y) :=
        mul_le_mul' (ENNReal.ofReal_le_one.2 (sl_inv h)) le_rfl
    _ = _ := one_mul _

/-- The `L²` norm of a nonnegative function. -/
def e2 (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ y, f y ^ (2 : ℝ)) ^ (1 / (2 : ℝ))

theorem sq_pair {a d : Fin 4} (h : a ≠ d) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ p : ℝ × ℝ, (f (yy a p) * g (yy d p)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ e2 f * e2 g := by
  have e : ∀ p : ℝ × ℝ, (f (yy a p) * g (yy d p)) ^ (2 : ℝ) =
      f (yy a p) ^ (2 : ℝ) * g (yy d p) ^ (2 : ℝ) := fun p =>
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  rw [lintegral_congr e]
  unfold e2
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.rpow_le_rpow (pair_le h (hf.pow_const _) (hg.pow_const _)) (by norm_num)

/-- Exponents `(2,2,2,2)`. -/
theorem core22 {a b c d : Fin 4} (had : a ≠ d) (hbc : b ≠ c) {f0 f1 f2 f3 : ℝ → ℝ≥0∞}
    (m0 : Measurable f0) (m1 : Measurable f1) (m2 : Measurable f2) (m3 : Measurable f3) :
    ∫⁻ p : ℝ × ℝ, (f0 (yy a p) * f3 (yy d p)) * (f1 (yy b p) * f2 (yy c p)) ≤
      (e2 f0 * e2 f3) * (e2 f1 * e2 f2) := by
  have g1 : Measurable fun p : ℝ × ℝ => f0 (yy a p) * f3 (yy d p) :=
    (m0.comp (yy_measurable a)).mul (m3.comp (yy_measurable d))
  have g2 : Measurable fun p : ℝ × ℝ => f1 (yy b p) * f2 (yy c p) :=
    (m1.comp (yy_measurable b)).mul (m2.comp (yy_measurable c))
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two g1.aemeasurable
    g2.aemeasurable).trans (mul_le_mul' (sq_pair had m0 m3) (sq_pair hbc m1 m2))

theorem half_half (x : ℝ≥0∞) : x ^ (1 / (2 : ℝ)) * x ^ (1 / (2 : ℝ)) = x := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- Exponents `(2,2,1)`. -/
theorem core221 {a b c : Fin 4} (hac : a ≠ c) (hbc : b ≠ c) {f0 f1 f2 : ℝ → ℝ≥0∞}
    (m0 : Measurable f0) (m1 : Measurable f1) (m2 : Measurable f2) :
    ∫⁻ p : ℝ × ℝ, f0 (yy a p) * f1 (yy b p) * f2 (yy c p) ≤ e2 f0 * e2 f1 * ∫⁻ y, f2 y := by
  set s : ℝ → ℝ≥0∞ := fun y => f2 y ^ (1 / (2 : ℝ)) with hs
  have ms : Measurable s := m2.pow_const _
  have es : e2 s * e2 s = ∫⁻ y, f2 y := by
    have h1 : e2 s = (∫⁻ y, f2 y) ^ (1 / (2 : ℝ)) := by
      show (∫⁻ y, (f2 y ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = _
      rw [lintegral_congr fun y => half_sq (f2 y)]
    rw [h1, half_half]
  have g1 : Measurable fun p : ℝ × ℝ => f0 (yy a p) * s (yy c p) :=
    (m0.comp (yy_measurable a)).mul (ms.comp (yy_measurable c))
  have g2 : Measurable fun p : ℝ × ℝ => f1 (yy b p) * s (yy c p) :=
    (m1.comp (yy_measurable b)).mul (ms.comp (yy_measurable c))
  have h := (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    g1.aemeasurable g2.aemeasurable).trans (mul_le_mul' (sq_pair hac m0 ms) (sq_pair hbc m1 ms))
  calc ∫⁻ p : ℝ × ℝ, f0 (yy a p) * f1 (yy b p) * f2 (yy c p)
      = ∫⁻ p : ℝ × ℝ, (f0 (yy a p) * s (yy c p)) * (f1 (yy b p) * s (yy c p)) := by
        refine lintegral_congr fun p => ?_
        rw [mul_mul_mul_comm]
        congr 1
        exact (half_half _).symm
    _ ≤ (e2 f0 * e2 s) * (e2 f1 * e2 s) := h
    _ = e2 f0 * e2 f1 * ∫⁻ y, f2 y := by rw [mul_mul_mul_comm, es]

/-! ### Functions on the unit interval -/

/-- `|f|` on `[0,1)`, zero elsewhere. -/
def ind (f : ℝ → ℂ) : ℝ → ℝ≥0∞ := (Ico (0 : ℝ) 1).indicator fun y => ‖f y‖ₑ

theorem ind_measurable {f : ℝ → ℂ} (hf : Measurable f) : Measurable (ind f) :=
  hf.enorm.indicator measurableSet_Ico

theorem ind_of {f : ℝ → ℂ} {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : ind f y = ‖f y‖ₑ :=
  indicator_of_mem hy _

/-- The `L¹` and `L²` norms on `[0,1)`. -/
def N1 (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ y, ind f y
def N2 (f : ℝ → ℂ) : ℝ≥0∞ := e2 (ind f)

theorem N1_eq (f : ℝ → ℂ) : N1 f = ∫⁻ y, ‖f y‖ₑ ∂ν0 := lintegral_indicator measurableSet_Ico _

theorem N2_eq {f : ℝ → ℂ} (hf : Measurable f) : N2 f = eLpNorm f 2 ν0 := by
  rw [Cube.eLp2 ν0 hf]
  unfold N2 e2
  congr 1
  rw [← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun y => ?_
  unfold ind
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h]
    exact ENNReal.zero_rpow_of_pos (by norm_num)

theorem N1_le_N2 {f : ℝ → ℂ} (hf : Measurable f) : N1 f ≤ N2 f := by
  rw [N2_eq hf, N1_eq, ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

theorem N2_bdd {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    N2 f ≤ ENNReal.ofReal B := by
  rw [N2_eq hf]
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable (ae_of_all _ hB)).trans (le_of_eq ?_)
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- Square-integrable functions on `[0,1)`, extended by zero. -/
def EE : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Measurable f ∧ (∀ x, x ∉ Ico (0 : ℝ) 1 → f x = 0) ∧ MemLp f 2 ν0}
  zero_mem' := ⟨measurable_zero, fun _ _ => rfl, MemLp.zero⟩
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨f1.add g1, fun x hx => ?_, f3.add g3⟩
    show f x + g x = 0
    rw [f2 x hx, g2 x hx, add_zero]
  smul_mem' := by
    rintro c f ⟨f1, f2, f3⟩
    refine ⟨measurable_const.mul f1, fun x hx => ?_, f3.const_smul c⟩
    show c * f x = 0
    rw [f2 x hx, mul_zero]

theorem EE_iff {f : ℝ → ℂ} : f ∈ EE ↔
    Measurable f ∧ (∀ x, x ∉ Ico (0 : ℝ) 1 → f x = 0) ∧ MemLp f 2 ν0 := Iff.rfl

theorem EE_meas {f : ℝ → ℂ} (hf : f ∈ EE) : Measurable f := (EE_iff.1 hf).1

theorem EE_van {f : ℝ → ℂ} (hf : f ∈ EE) : ∀ x, x ∉ Ico (0 : ℝ) 1 → f x = 0 := (EE_iff.1 hf).2.1

theorem EE_L2 {f : ℝ → ℂ} (hf : f ∈ EE) : eLpNorm f 2 ν0 < ⊤ :=
  memLp_iff.1 (EE_iff.1 hf).2.2

theorem EE_fin {f : ℝ → ℂ} (hf : f ∈ EE) : N2 f < ⊤ := by
  rw [N2_eq (EE_meas hf)]
  exact EE_L2 hf

/-- The restriction to `[0,1)`. -/
def res01 (f : ℝ → ℂ) : ℝ → ℂ := (Ico (0 : ℝ) 1).indicator f

theorem res01_measurable {f : ℝ → ℂ} (hf : Measurable f) : Measurable (res01 f) :=
  hf.indicator measurableSet_Ico

theorem res01_of (f : ℝ → ℂ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : res01 f y = f y :=
  indicator_of_mem hy f

theorem res01_le {f : ℝ → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, ‖f y‖ ≤ B) (y : ℝ) :
    ‖res01 f y‖ ≤ B := by
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · rw [res01_of f h]
    exact hB y
  · unfold res01
    rw [indicator_of_notMem h, norm_zero]
    exact hB0

theorem ind_res01 (f : ℝ → ℂ) : ind (res01 f) = ind f := by
  funext y
  unfold ind
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h, res01_of f h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem N1_res01 (f : ℝ → ℂ) : N1 (res01 f) = N1 f := by
  unfold N1
  rw [ind_res01]

theorem N2_res01 (f : ℝ → ℂ) : N2 (res01 f) = N2 f := by
  unfold N2
  rw [ind_res01]

theorem res01_mem {f : ℝ → ℂ} (hf : Measurable f) (h2 : N2 f < ⊤) : res01 f ∈ EE := by
  refine EE_iff.2 ⟨res01_measurable hf, fun x hx => indicator_of_notMem hx f, ?_⟩
  refine memLp_iff.2 ?_
  rwa [← N2_eq (res01_measurable hf), N2_res01]

/-! ### The form -/

/-- The kernel conditions used here. -/
structure Ker (M : ℝ≥0∞) (W : ℝ → ℝ → ℂ) : Prop where
  meas : Measurable fun p : ℝ × ℝ => W p.1 p.2
  bd : ∀ x t, ‖W x t‖ₑ ≤ M
  supp : ∀ x t, W x t ≠ 0 → ∀ j : Fin 4, x + sl j * t ∈ Ico (0 : ℝ) 1

variable {a b c d : Fin 4} {W : ℝ → ℝ → ℂ} {M : ℝ≥0∞} {R h u v : ℝ → ℂ}

/-- The integrand. -/
def Gf (a b c d : Fin 4) (W : ℝ → ℝ → ℂ) (R h u v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  W p.1 p.2 * (R (yy a p) * h (yy b p) * u (yy c p) * v (yy d p))

/-- The form. -/
def Fm (a b c d : Fin 4) (W : ℝ → ℝ → ℂ) (R h u v : ℝ → ℂ) : ℂ := ∫ p, Gf a b c d W R h u v p

theorem Gf_measurable (hW : Ker M W) (mR : Measurable R) (mh : Measurable h) (mu : Measurable u)
    (mv : Measurable v) : Measurable (Gf a b c d W R h u v) :=
  hW.meas.mul ((((mR.comp (yy_measurable a)).mul (mh.comp (yy_measurable b))).mul
    (mu.comp (yy_measurable c))).mul (mv.comp (yy_measurable d)))

theorem Gf_le (hW : Ker M W) (p : ℝ × ℝ) : ‖Gf a b c d W R h u v p‖ₑ ≤
    M * (ind R (yy a p) * ind h (yy b p) * ind u (yy c p) * ind v (yy d p)) := by
  unfold Gf
  by_cases h0 : W p.1 p.2 = 0
  · rw [h0, zero_mul, enorm_zero]
    exact zero_le
  · have hs := hW.supp _ _ h0
    have ea : ind R (yy a p) = ‖R (yy a p)‖ₑ := ind_of (hs a)
    have eb : ind h (yy b p) = ‖h (yy b p)‖ₑ := ind_of (hs b)
    have ec : ind u (yy c p) = ‖u (yy c p)‖ₑ := ind_of (hs c)
    have ed : ind v (yy d p) = ‖v (yy d p)‖ₑ := ind_of (hs d)
    rw [ea, eb, ec, ed, enorm_mul, enorm_mul, enorm_mul, enorm_mul]
    exact mul_le_mul' (hW.bd _ _) le_rfl

theorem Fm_le (a b c d : Fin 4) (W : ℝ → ℝ → ℂ) (R h u v : ℝ → ℂ) :
    ‖Fm a b c d W R h u v‖ₑ ≤ ∫⁻ p, ‖Gf a b c d W R h u v p‖ₑ := enorm_integral_le_lintegral_enorm _

theorem ind_bdd {f : ℝ → ℂ} {B : ℝ≥0∞} (hB : ∀ y, ‖f y‖ₑ ≤ B) (y : ℝ) : ind f y ≤ B := by
  unfold ind
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h]
    exact hB y
  · rw [indicator_of_notMem h]
    exact zero_le

/-- **Exponents `(2,2,2,2)`.** -/
theorem G22 (hW : Ker M W) (had : a ≠ d) (hbc : b ≠ c) (mR : Measurable R) (mh : Measurable h)
    (mu : Measurable u) (mv : Measurable v) :
    ∫⁻ p, ‖Gf a b c d W R h u v p‖ₑ ≤ M * ((N2 R * N2 v) * (N2 h * N2 u)) := by
  have iR := ind_measurable mR
  have ih := ind_measurable mh
  have iu := ind_measurable mu
  have iv := ind_measurable mv
  have hm : Measurable fun p : ℝ × ℝ =>
      (ind R (yy a p) * ind v (yy d p)) * (ind h (yy b p) * ind u (yy c p)) :=
    ((iR.comp (yy_measurable a)).mul (iv.comp (yy_measurable d))).mul
      ((ih.comp (yy_measurable b)).mul (iu.comp (yy_measurable c)))
  calc ∫⁻ p, ‖Gf a b c d W R h u v p‖ₑ
      ≤ ∫⁻ p : ℝ × ℝ, M * ((ind R (yy a p) * ind v (yy d p)) * (ind h (yy b p) * ind u (yy c p))) :=
        lintegral_mono fun p => (Gf_le hW p).trans (le_of_eq (by ring))
    _ = M * ∫⁻ p : ℝ × ℝ, (ind R (yy a p) * ind v (yy d p)) * (ind h (yy b p) * ind u (yy c p)) :=
        lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (core22 had hbc iR ih iu iv)

theorem Gf_integrable (hW : Ker M W) (hM : M < ⊤) (had : a ≠ d) (hbc : b ≠ c) (hR : R ∈ EE)
    (hh : h ∈ EE) (hu : u ∈ EE) (hv : v ∈ EE) : Integrable (Gf a b c d W R h u v) := by
  refine ⟨(Gf_measurable hW (EE_meas hR) (EE_meas hh) (EE_meas hu) (EE_meas hv)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (G22 hW had hbc (EE_meas hR) (EE_meas hh) (EE_meas hu) (EE_meas hv)) ?_
  exact ENNReal.mul_lt_top hM (ENNReal.mul_lt_top (ENNReal.mul_lt_top (EE_fin hR) (EE_fin hv))
    (ENNReal.mul_lt_top (EE_fin hh) (EE_fin hu)))

/-- **Exponents `(2,∞,1,2)`.** -/
theorem Gu (hW : Ker M W) (hac : a ≠ c) (hdc : d ≠ c) (mR : Measurable R) (mu : Measurable u)
    (mv : Measurable v) {B : ℝ≥0∞} (hB : ∀ y, ‖h y‖ₑ ≤ B) :
    ‖Fm a b c d W R h u v‖ₑ ≤ M * B * (N2 R * N2 v * N1 u) := by
  have iR := ind_measurable mR
  have iu := ind_measurable mu
  have iv := ind_measurable mv
  have hm : Measurable fun p : ℝ × ℝ => ind R (yy a p) * ind v (yy d p) * ind u (yy c p) :=
    ((iR.comp (yy_measurable a)).mul (iv.comp (yy_measurable d))).mul (iu.comp (yy_measurable c))
  refine (Fm_le _ _ _ _ _ _ _ _ _).trans ?_
  calc ∫⁻ p, ‖Gf a b c d W R h u v p‖ₑ
      ≤ ∫⁻ p : ℝ × ℝ, M * B * (ind R (yy a p) * ind v (yy d p) * ind u (yy c p)) := by
        refine lintegral_mono fun p => (Gf_le hW p).trans ?_
        calc M * (ind R (yy a p) * ind h (yy b p) * ind u (yy c p) * ind v (yy d p))
            ≤ M * (ind R (yy a p) * B * ind u (yy c p) * ind v (yy d p)) :=
              mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
                (ind_bdd hB _)) le_rfl) le_rfl)
          _ = _ := by ring
    _ = M * B * ∫⁻ p : ℝ × ℝ, ind R (yy a p) * ind v (yy d p) * ind u (yy c p) :=
        lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (core221 hac hdc iR iv iu)

/-- **Exponents `(2,∞,2,1)`.** -/
theorem Gv (hW : Ker M W) (had : a ≠ d) (hcd : c ≠ d) (mR : Measurable R) (mu : Measurable u)
    (mv : Measurable v) {B : ℝ≥0∞} (hB : ∀ y, ‖h y‖ₑ ≤ B) :
    ‖Fm a b c d W R h u v‖ₑ ≤ M * B * (N2 R * N2 u * N1 v) := by
  have e : Fm a b c d W R h u v = Fm a b d c W R h v u := by
    unfold Fm
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show W p.1 p.2 * _ = W p.1 p.2 * _
    ring
  rw [e]
  exact Gu hW had hcd mR mv mu hB

/-- **Exponents `(1,1,∞,∞)`.** -/
theorem Gh (hW : Ker M W) (hab : a ≠ b) (mR : Measurable R) (mh : Measurable h) {B B' : ℝ≥0∞}
    (hu : ∀ y, ‖u y‖ₑ ≤ B) (hv : ∀ y, ‖v y‖ₑ ≤ B') :
    ‖Fm a b c d W R h u v‖ₑ ≤ M * (B * B') * (N1 R * N1 h) := by
  have iR := ind_measurable mR
  have ih := ind_measurable mh
  have hm : Measurable fun p : ℝ × ℝ => ind R (yy a p) * ind h (yy b p) :=
    (iR.comp (yy_measurable a)).mul (ih.comp (yy_measurable b))
  refine (Fm_le _ _ _ _ _ _ _ _ _).trans ?_
  calc ∫⁻ p, ‖Gf a b c d W R h u v p‖ₑ
      ≤ ∫⁻ p : ℝ × ℝ, M * (B * B') * (ind R (yy a p) * ind h (yy b p)) := by
        refine lintegral_mono fun p => (Gf_le hW p).trans ?_
        calc M * (ind R (yy a p) * ind h (yy b p) * ind u (yy c p) * ind v (yy d p))
            ≤ M * (ind R (yy a p) * ind h (yy b p) * B * B') :=
              mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (ind_bdd hu _)) (ind_bdd hv _))
          _ = _ := by ring
    _ = M * (B * B') * ∫⁻ p : ℝ × ℝ, ind R (yy a p) * ind h (yy b p) := lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (pair_le hab iR ih)

/-- Exchanging the roles of `h` and `u`. -/
theorem Fm_swap (a b c d : Fin 4) (W : ℝ → ℝ → ℂ) (R h u v : ℝ → ℂ) :
    Fm a b c d W R h u v = Fm a c b d W R u h v := by
  unfold Fm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show W p.1 p.2 * _ = W p.1 p.2 * _
  ring

/-- Only the values on `[0,1)` matter. -/
theorem Fm_congr (hW : Ker M W) {R' h' u' v' : ℝ → ℂ}
    (e1 : ∀ y ∈ Ico (0 : ℝ) 1, R y = R' y) (e2 : ∀ y ∈ Ico (0 : ℝ) 1, h y = h' y)
    (e3 : ∀ y ∈ Ico (0 : ℝ) 1, u y = u' y) (e4 : ∀ y ∈ Ico (0 : ℝ) 1, v y = v' y) :
    Fm a b c d W R h u v = Fm a b c d W R' h' u' v' := by
  unfold Fm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show W p.1 p.2 * _ = W p.1 p.2 * _
  by_cases h0 : W p.1 p.2 = 0
  · rw [h0, zero_mul, zero_mul]
  · have hs := hW.supp _ _ h0
    rw [e1 (yy a p) (hs a), e2 (yy b p) (hs b), e3 (yy c p) (hs c), e4 (yy d p) (hs d)]

/-- **The form as a bilinear map in `h` and `u`.** -/
def Bl (hW : Ker M W) (hM : M < ⊤) (had : a ≠ d) (hbc : b ≠ c) (hR : R ∈ EE) (hv : v ∈ EE) :
    EE →ₗ[ℂ] EE →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun h u => Fm a b c d W R h.1 u.1 v)
    (fun h h' u => by
      show Fm a b c d W R (h.1 + h'.1) u.1 v = _
      unfold Fm
      rw [← integral_add (Gf_integrable hW hM had hbc hR h.2 u.2 hv)
        (Gf_integrable hW hM had hbc hR h'.2 u.2 hv)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show W p.1 p.2 * (R (yy a p) * (h.1 (yy b p) + h'.1 (yy b p)) * u.1 (yy c p) * v (yy d p)) =
        W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * u.1 (yy c p) * v (yy d p)) +
          W p.1 p.2 * (R (yy a p) * h'.1 (yy b p) * u.1 (yy c p) * v (yy d p))
      ring)
    (fun s h u => by
      show Fm a b c d W R (s • h.1) u.1 v = s * Fm a b c d W R h.1 u.1 v
      unfold Fm
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show W p.1 p.2 * (R (yy a p) * (s * h.1 (yy b p)) * u.1 (yy c p) * v (yy d p)) =
        s * (W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * u.1 (yy c p) * v (yy d p)))
      ring)
    (fun h u u' => by
      show Fm a b c d W R h.1 (u.1 + u'.1) v = _
      unfold Fm
      rw [← integral_add (Gf_integrable hW hM had hbc hR h.2 u.2 hv)
        (Gf_integrable hW hM had hbc hR h.2 u'.2 hv)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * (u.1 (yy c p) + u'.1 (yy c p)) * v (yy d p)) =
        W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * u.1 (yy c p) * v (yy d p)) +
          W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * u'.1 (yy c p) * v (yy d p))
      ring)
    (fun s h u => by
      show Fm a b c d W R h.1 (s • u.1) v = s * Fm a b c d W R h.1 u.1 v
      unfold Fm
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * (s * u.1 (yy c p)) * v (yy d p)) =
        s * (W p.1 p.2 * (R (yy a p) * h.1 (yy b p) * u.1 (yy c p) * v (yy d p)))
      ring)

theorem Bl_apply (hW : Ker M W) (hM : M < ⊤) (had : a ≠ d) (hbc : b ≠ c) (hR : R ∈ EE)
    (hv : v ∈ EE) (h u : EE) : Bl (b := b) (c := c) hW hM had hbc hR hv h u =
      Fm a b c d W R h.1 u.1 v := rfl

/-! ### Comparison with `H_I` and Lemma 4.11 -/

/-- The four functions placed in the slots `σ 0, …, σ 3`. -/
def Zs (σ : Equiv.Perm (Fin 4)) (R h u v : ℝ → ℂ) : Fin 4 → ℝ → ℂ := fun j => ![R, h, u, v] (σ.symm j)

theorem Zs_apply (σ : Equiv.Perm (Fin 4)) (R h u v : ℝ → ℂ) (k : Fin 4) :
    Zs σ R h u v (σ k) = ![R, h, u, v] k := by
  unfold Zs
  rw [Equiv.symm_apply_apply]

theorem HI_eq_Fm (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ)
    (hi : Integrable (Gf (σ 0) (σ 1) (σ 2) (σ 3) W (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)))) :
    LocalForm.HI 1 W z =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) := by
  unfold LocalForm.HI Fm
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [MeasureTheory.integral_prod _ hi, one_pow, inv_one, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show W x t * ∏ j : Fin 4, z j (x + sl j * t) = W x t * (z (σ 0) (x + sl (σ 0) * t) *
    z (σ 1) (x + sl (σ 1) * t) * z (σ 2) (x + sl (σ 2) * t) * z (σ 3) (x + sl (σ 3) * t))
  rw [← Equiv.prod_comp σ fun j => z j (x + sl j * t), Fin.prod_univ_four]

theorem nrm01 (f : ℝ → ℂ) : nrm 0 1 f = f := by
  funext y
  show f (0 + 1 * y) = f y
  rw [one_mul, zero_add]

theorem Ico01 : Ico (0 : ℝ) (0 + 1) = Ico (0 : ℝ) 1 := by rw [zero_add]

/-- An admissible kernel on `[0,1)` satisfies the conditions above. -/
theorem ker_of {D : ℝ} (hW : Admissible 0 1 D W) : Ker (ENNReal.ofReal D) W where
  meas := hW.smooth.continuous.measurable
  bd x t := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hW.b0 (x, t))
  supp x t h0 j := by
    have h1 := hW.supp x t h0 j
    rw [zero_add] at h1
    exact ⟨h1.1.le, h1.2⟩

theorem slots_ne (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (h : i ≠ j) : σ i ≠ σ j :=
  fun h' => h (σ.injective h')

section VonNeumannBound

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

theorem cir_EE {f : ℝ → ℂ} (hf : f ∈ EE) : cir f = Cube.ext16 (nrm 0 1 f) := by
  rw [nrm01]
  unfold cir
  congr 1
  funext y
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h, EE_van hf y h]

/-- **Lemma 4.11, first bound**, with the uniformity norm of `h`. -/
theorem vn_h {D : ℝ} (hW : Admissible 0 1 D W) (σ : Equiv.Perm (Fin 4)) (hR : R ∈ EE)
    (hh : h ∈ EE) (hu : u ∈ EE) (hv : v ∈ EE) {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hub : ∀ y, ‖u y‖ ≤ Mb) (hvc : ∀ y, ‖v y‖ ≤ Mc) :
    ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v‖ₑ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * D) *
      (N2 R * Cube.unorm hm (cir h) * ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  set z := Zs σ R h u v with hz
  have z0 : z (σ 0) = R := Zs_apply σ R h u v 0
  have z1 : z (σ 1) = h := Zs_apply σ R h u v 1
  have z2 : z (σ 2) = u := Zs_apply σ R h u v 2
  have z3 : z (σ 3) = v := Zs_apply σ R h u v 3
  have hi := Gf_integrable (ker_of hW) ENNReal.ofReal_lt_top (slots_ne σ (by decide : (0 : Fin 4) ≠ 3))
    (slots_ne σ (by decide : (1 : Fin 4) ≠ 2)) hR hh hu hv
  have e := HI_eq_Fm (W := W) σ z (by rw [z0, z1, z2, z3]; exact hi)
  rw [z0, z1, z2, z3] at e
  have hzm : ∀ j, Measurable (z j) := fun j => by
    have h2 : ∀ k : Fin 4, Measurable (![R, h, u, v] k) := fun k => by
      fin_cases k
      exacts [EE_meas hR, EE_meas hh, EE_meas hu, EE_meas hv]
    exact h2 (σ.symm j)
  have hvan : ∀ {f : ℝ → ℂ}, f ∈ EE → ∀ x, x ∉ Ico (0 : ℝ) (0 + 1) → f x = 0 := fun hf x hx =>
    EE_van hf x (by rwa [Ico01] at hx)
  have hfin : ∀ {f : ℝ → ℂ}, f ∈ EE →
      eLpNorm (nrm 0 1 f) 2 (volume.restrict (Ico (0 : ℝ) 1)) < ⊤ := fun hf => by
    rw [nrm01]
    exact EE_L2 hf
  have key := lemma_4_11_first one_pos hW σ z hzm (by rw [z0]; exact hvan hR)
    (by rw [z1]; exact hvan hh) (by rw [z0]; exact hfin hR) (by rw [z1]; exact hfin hh) hMb hMc
    (by rw [z2]; exact hub) (by rw [z3]; exact hvc)
  rw [e, z0, z1, ← cir_EE hh, nrm01] at key
  rw [N2_eq (EE_meas hR)]
  exact key

theorem swap12 (σ : Equiv.Perm (Fin 4)) : ((Equiv.swap (1 : Fin 4) 2).trans σ) 0 = σ 0 ∧
    ((Equiv.swap (1 : Fin 4) 2).trans σ) 1 = σ 2 ∧ ((Equiv.swap (1 : Fin 4) 2).trans σ) 2 = σ 1 ∧
      ((Equiv.swap (1 : Fin 4) 2).trans σ) 3 = σ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 2) 0 = 0)
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 2) 1 = 2)
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 2) 2 = 1)
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 2) 3 = 3)

/-- The same with the uniformity norm of `u`. -/
theorem vn_u {D : ℝ} (hW : Admissible 0 1 D W) (σ : Equiv.Perm (Fin 4)) (hR : R ∈ EE)
    (hh : h ∈ EE) (hu : u ∈ EE) (hv : v ∈ EE) {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hhb : ∀ y, ‖h y‖ ≤ Mb) (hvc : ∀ y, ‖v y‖ ≤ Mc) :
    ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v‖ₑ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * D) *
      (N2 R * Cube.unorm hm (cir u) * ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  obtain ⟨s0, s1, s2, s3⟩ := swap12 σ
  have key := vn_h hW ((Equiv.swap (1 : Fin 4) 2).trans σ) hR hu hh hv hMb hMc hhb hvc
  rw [s0, s1, s2, s3] at key
  rw [Fm_swap]
  exact key

end VonNeumannBound

/-! ### Forms with two free inputs -/

/-- `∬ K(x,t) f(x+at) g(x+dt)`. -/
def Kf (a d : Fin 4) (K : ℝ × ℝ → ℂ) (f g : ℝ → ℂ) : ℂ := ∫ p, K p * (f (yy a p) * g (yy d p))

theorem Kf_lint {K : ℝ × ℝ → ℂ} {f g : ℝ → ℂ} (had : a ≠ d) (mf : Measurable f)
    (mg : Measurable g) (f0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → f x = 0)
    (g0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → g x = 0) {e : ℝ≥0∞}
    (hK : ∀ p, yy a p ∈ Ico (0 : ℝ) 1 → yy d p ∈ Ico (0 : ℝ) 1 → ‖K p‖ₑ ≤ e) :
    ∫⁻ p, ‖K p * (f (yy a p) * g (yy d p))‖ₑ ≤ e * (N1 f * N1 g) := by
  have i1 := ind_measurable mf
  have i2 := ind_measurable mg
  have hm : Measurable fun p : ℝ × ℝ => ind f (yy a p) * ind g (yy d p) :=
    (i1.comp (yy_measurable a)).mul (i2.comp (yy_measurable d))
  calc ∫⁻ p, ‖K p * (f (yy a p) * g (yy d p))‖ₑ
      ≤ ∫⁻ p : ℝ × ℝ, e * (ind f (yy a p) * ind g (yy d p)) := by
        refine lintegral_mono fun p => ?_
        by_cases h1 : yy a p ∈ Ico (0 : ℝ) 1
        · by_cases h2 : yy d p ∈ Ico (0 : ℝ) 1
          · rw [ind_of h1, ind_of h2, enorm_mul, enorm_mul]
            exact mul_le_mul' (hK p h1 h2) le_rfl
          · show ‖K p * (f (yy a p) * g (yy d p))‖ₑ ≤ _
            rw [g0 _ h2, mul_zero, mul_zero, enorm_zero]
            exact zero_le
        · show ‖K p * (f (yy a p) * g (yy d p))‖ₑ ≤ _
          rw [f0 _ h1, zero_mul, mul_zero, enorm_zero]
          exact zero_le
    _ = e * ∫⁻ p : ℝ × ℝ, ind f (yy a p) * ind g (yy d p) := lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (pair_le had i1 i2)

/-- The hypotheses on the free inputs. -/
structure Free (f : ℝ → ℂ) : Prop where
  meas : Measurable f
  van : ∀ x, x ∉ Ico (0 : ℝ) 1 → f x = 0
  fin : N1 f < ⊤

theorem Free.of_EE {f : ℝ → ℂ} (hf : f ∈ EE) : Free f :=
  ⟨EE_meas hf, EE_van hf, (N1_le_N2 (EE_meas hf)).trans_lt (EE_fin hf)⟩

/-- Multiplication by a bounded function. -/
theorem N1_mul_le {f ψ : ℝ → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1) : N1 (fun y => f y * ψ y) ≤ N1 f := by
  unfold N1
  refine lintegral_mono fun y => ?_
  show ind (fun y => f y * ψ y) y ≤ ind f y
  unfold ind
  refine indicator_le_indicator ?_
  rw [enorm_mul]
  calc ‖f y‖ₑ * ‖ψ y‖ₑ ≤ ‖f y‖ₑ * 1 := mul_le_mul' le_rfl (by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (hψ y))
    _ = _ := mul_one _

theorem N2_mul_le {f ψ : ℝ → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1) : N2 (fun y => f y * ψ y) ≤ N2 f := by
  unfold N2 e2
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ (by norm_num))
    (by norm_num)
  show ind (fun y => f y * ψ y) y ≤ ind f y
  unfold ind
  refine indicator_le_indicator ?_
  rw [enorm_mul]
  calc ‖f y‖ₑ * ‖ψ y‖ₑ ≤ ‖f y‖ₑ * 1 := mul_le_mul' le_rfl (by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (hψ y))
    _ = _ := mul_one _

theorem Free.mul {f ψ : ℝ → ℂ} (hf : Free f) (mψ : Measurable ψ) (hψ : ∀ y, ‖ψ y‖ ≤ 1) :
    Free fun y => f y * ψ y :=
  ⟨hf.meas.mul mψ, fun x hx => by rw [hf.van x hx, zero_mul], (N1_mul_le hψ).trans_lt hf.fin⟩

theorem EE_mul {f ψ : ℝ → ℂ} (hf : f ∈ EE) (mψ : Measurable ψ) (hψ : ∀ y, ‖ψ y‖ ≤ 1) :
    (fun y => f y * ψ y) ∈ EE := by
  have hm : Measurable fun y => f y * ψ y := (EE_meas hf).mul mψ
  refine EE_iff.2 ⟨hm, fun x hx => by rw [EE_van hf x hx, zero_mul], memLp_iff.2 ?_⟩
  rw [← N2_eq hm]
  exact (N2_mul_le hψ).trans_lt (EE_fin hf)

theorem Kf_integrable {K : ℝ × ℝ → ℂ} {f g : ℝ → ℂ} (had : a ≠ d) (mK : Measurable K)
    (hf : Free f) (hg : Free g) {e : ℝ≥0∞} (he : e < ⊤)
    (hK : ∀ p, yy a p ∈ Ico (0 : ℝ) 1 → yy d p ∈ Ico (0 : ℝ) 1 → ‖K p‖ₑ ≤ e) :
    Integrable fun p => K p * (f (yy a p) * g (yy d p)) :=
  ⟨(mK.mul ((hf.meas.comp (yy_measurable a)).mul
      (hg.meas.comp (yy_measurable d)))).aestronglyMeasurable,
    (Kf_lint had hf.meas hg.meas hf.van hg.van hK).trans_lt
      (ENNReal.mul_lt_top he (ENNReal.mul_lt_top hf.fin hg.fin))⟩

theorem Kf_le {K : ℝ × ℝ → ℂ} {f g : ℝ → ℂ} (had : a ≠ d) (hf : Free f) (hg : Free g) {e : ℝ≥0∞}
    (hK : ∀ p, yy a p ∈ Ico (0 : ℝ) 1 → yy d p ∈ Ico (0 : ℝ) 1 → ‖K p‖ₑ ≤ e) :
    ‖Kf a d K f g‖ₑ ≤ e * (N1 f * N1 g) :=
  (enorm_integral_le_lintegral_enorm _).trans (Kf_lint had hf.meas hg.meas hf.van hg.van hK)

theorem Free.integrable {f : ℝ → ℂ} (hf : Free f) : Integrable f := by
  refine ⟨hf.meas.aestronglyMeasurable, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ind f y := fun y => by
    unfold ind
    by_cases h : y ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hf.van y h, enorm_zero]
  show ∫⁻ y, ‖f y‖ₑ < ⊤
  rw [lintegral_congr e]
  exact hf.fin

/-- **The product formula.** -/
theorem Kf_prod {f g : ℝ → ℂ} (had : a ≠ d) (hf : Free f) (hg : Free g) :
    ∫ p : ℝ × ℝ, f (yy a p) * g (yy d p) =
      ((|(sl d - sl a)⁻¹| : ℝ) : ℂ) * ((∫ y, f y) * ∫ y, g y) := by
  have hs : sl d - sl a ≠ 0 := sub_ne_zero.2 (sl_ne had).symm
  have hi : Integrable fun p : ℝ × ℝ => f (yy a p) * g (yy d p) := by
    have h := Kf_integrable (K := fun _ => 1) had measurable_const hf hg ENNReal.one_lt_top
      fun p _ _ => le_of_eq (by rw [enorm_one])
    simpa only [one_mul] using h
  -- the sheared function
  have hi2 : Integrable (Function.uncurry fun t y : ℝ => f y * g (y + (sl d - sl a) * t))
      (volume.prod volume) := by
    have hm : Measurable fun p : ℝ × ℝ => f p.2 * g (p.2 + (sl d - sl a) * p.1) :=
      (hf.meas.comp measurable_snd).mul
        (hg.meas.comp (measurable_snd.add (measurable_const.mul measurable_fst)))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have mf := hf.meas.enorm
    have mg := hg.meas.enorm
    have hm' : AEMeasurable (fun p : ℝ × ℝ => ‖f p.2 * g (p.2 + (sl d - sl a) * p.1)‖ₑ)
      (volume.prod volume) := hm.enorm.aemeasurable
    show ∫⁻ p : ℝ × ℝ, ‖f p.2 * g (p.2 + (sl d - sl a) * p.1)‖ₑ ∂(volume.prod volume) < ⊤
    rw [MeasureTheory.lintegral_prod_symm _ hm']
    show ∫⁻ y, ∫⁻ t, ‖f y * g (y + (sl d - sl a) * t)‖ₑ < ⊤
    have e : ∀ y, ∫⁻ t, ‖f y * g (y + (sl d - sl a) * t)‖ₑ =
        ‖f y‖ₑ * (ENNReal.ofReal |(sl d - sl a)⁻¹| * ∫⁻ s, ‖g s‖ₑ) := by
      intro y
      have hgy : Measurable fun s => ‖g (y + s)‖ₑ := mg.comp (measurable_const_add y)
      have h1 : ∀ t, ‖f y * g (y + (sl d - sl a) * t)‖ₑ =
          ‖f y‖ₑ * ‖g (y + (sl d - sl a) * t)‖ₑ := fun t => enorm_mul _ _
      rw [lintegral_congr h1, lintegral_const_mul (f := fun t => ‖g (y + (sl d - sl a) * t)‖ₑ) _ (hgy.comp (measurable_const_mul _)),
        LocalForm.lintegral_comp_mul_real hs (g := fun s => ‖g (y + s)‖ₑ) hgy,
        lintegral_add_left_eq_self (fun s => ‖g s‖ₑ) y]
    rw [lintegral_congr e, lintegral_mul_const _ mf]
    exact ENNReal.mul_lt_top hf.integrable.2
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.integrable.2)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [MeasureTheory.integral_prod_symm _ hi]
  calc ∫ t, ∫ x, f (yy a (x, t)) * g (yy d (x, t))
      = ∫ t, ∫ y, f y * g (y + (sl d - sl a) * t) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        show ∫ x, f (yy a (x, t)) * g (yy d (x, t)) = ∫ y, f y * g (y + (sl d - sl a) * t)
        rw [← integral_add_right_eq_self (fun y => f y * g (y + (sl d - sl a) * t)) (sl a * t)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show f (x + sl a * t) * g (x + sl d * t) =
          f (x + sl a * t) * g (x + sl a * t + (sl d - sl a) * t)
        rw [show x + sl a * t + (sl d - sl a) * t = x + sl d * t by ring]
    _ = ∫ y, ∫ t, f y * g (y + (sl d - sl a) * t) := integral_integral_swap hi2
    _ = ∫ y, f y * (((|(sl d - sl a)⁻¹| : ℝ) : ℂ) * ∫ s, g s) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show ∫ t, f y * g (y + (sl d - sl a) * t) = _
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => g (y + s)) (sl d - sl a),
          integral_add_left_eq_self g y, Complex.real_smul]
    _ = _ := by
        rw [integral_mul_const]
        ring

end

end TrilinearHilbert.Manuscript.Detect

/-!
# Lemma 4.12: Lemma 4.5 with the high shells discarded (p. 28)

* `trunc_dom` — truncation of a lattice series dominated by coefficients with shell bounds;
* `Atom.shrink` — an atom multiplied by a number in `[0,1]`, with the same complexity;
* `one_sep` — a chart atom at `y_i`, up to a uniform error, as a finite sum of products of three
  atoms of supremum at most one at `y_a`, `y_b` and `t`;
* **`pair_sep`** — the same for the product of two bounded atoms in the slots `i, i'`.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset Quasi
open scoped Real

noncomputable section

/-- **Truncation with a dominating sequence.** -/
theorem trunc_dom {D : ℕ} {α : (Fin D → ℤ) → ℝ} (h0 : ∀ ν, 0 ≤ α ν) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ∑ v : PhaseShell D n, α v.1 ≤ K / ((2 : ℝ) ^ n) ^ 2) (n₀ : ℕ)
    {f : (Fin D → ℤ) → ℂ} (hf : ∀ ν, ‖f ν‖ ≤ α ν) {s : ℂ} (hs : HasSum f s) :
    ∑ ν ∈ zbox D n₀, α ν ≤ 2 * K ∧ ‖s - ∑ ν ∈ zbox D n₀, f ν‖ ≤ 2 * K / 2 ^ n₀ := by
  classical
  have hn : ∀ ν, ‖((α ν : ℝ) : ℂ)‖ = α ν := fun ν => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 ν)]
  have h' : ∀ n, ∑ v : PhaseShell D n, ‖((α v.1 : ℝ) : ℂ)‖ ≤ K / ((2 : ℝ) ^ n) ^ 2 := fun n => by
    rw [sum_congr rfl fun v _ => hn v.1]
    exact h n
  have h2n : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ (by norm_num)
  have hall := lattice_summable D (fun ν => ((α ν : ℝ) : ℂ)) K (1 / 2) hK (by norm_num) le_rfl
    fun n => by
      refine (h' n).trans ?_
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left hK (by positivity) ?_
      calc (2 : ℝ) ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ n) ^ 2 := pow_le_pow_right₀ (h2n n) (by norm_num)
  have hsα : Summable α := hall.1.congr hn
  set S := ∑' ν, α ν with hS
  have hSα : HasSum α S := hsα.hasSum
  have hSc : HasSum (fun ν => ((α ν : ℝ) : ℂ) * 1) ((S : ℝ) : ℂ) := by
    have h1 : HasSum (fun ν => ((α ν : ℝ) : ℂ)) ((S : ℝ) : ℂ) := Complex.hasSum_ofReal.2 hSα
    refine h1.congr_fun fun ν => ?_
    rw [mul_one]
  obtain ⟨t1, t2⟩ := trunc_series hK h' n₀ (e := fun _ => 1) (fun _ => norm_one) hSc
  rw [sum_congr rfl fun ν _ => hn ν] at t1
  have t3 : S - ∑ ν ∈ zbox D n₀, α ν ≤ 2 * K / 2 ^ n₀ := by
    have e : ((S : ℝ) : ℂ) - ∑ ν ∈ zbox D n₀, ((α ν : ℝ) : ℂ) * 1 =
        ((S - ∑ ν ∈ zbox D n₀, α ν : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sum]
      congr 1
      exact sum_congr rfl fun ν _ => mul_one _
    rw [e, Complex.norm_real] at t2
    exact (Real.le_norm_self _).trans t2
  refine ⟨t1, le_trans ?_ t3⟩
  -- the tails
  have k1 : HasSum (fun ν => if ν ∈ zbox D n₀ then 0 else f ν) (s - ∑ ν ∈ zbox D n₀, f ν) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := zbox D n₀)
      (f := fun ν => if ν ∈ zbox D n₀ then f ν else 0) fun ν hν => if_neg hν
    rw [sum_congr rfl fun ν hν => if_pos hν] at h1
    refine (hs.sub h1).congr_fun fun ν => ?_
    split_ifs
    · rw [sub_self]
    · rw [sub_zero]
  have k2 : HasSum (fun ν => if ν ∈ zbox D n₀ then 0 else α ν) (S - ∑ ν ∈ zbox D n₀, α ν) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := zbox D n₀)
      (f := fun ν => if ν ∈ zbox D n₀ then α ν else 0) fun ν hν => if_neg hν
    rw [sum_congr rfl fun ν hν => if_pos hν] at h1
    refine (hSα.sub h1).congr_fun fun ν => ?_
    split_ifs
    · rw [sub_self]
    · rw [sub_zero]
  refine k1.norm_le_of_bounded k2 fun ν => ?_
  split_ifs
  · rw [norm_zero]
  · exact hf ν

/-! ### Shrinking an atom -/

section Shrink

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The atom `s ψ`. -/
def Atom.shrink (s : ℝ) (a : Atom ι) : Atom ι := { a with χ := fun x => (s : ℂ) * a.χ x }

theorem eval_shrink (s : ℝ) (a : Atom ι) (y : ℝ) : (a.shrink s).eval y = (s : ℂ) * a.eval y := by
  have h : ∀ n, termU (a.shrink s).χ (a.shrink s).C ((a.shrink s).hv y) n =
      (s : ℂ) * termU a.χ a.C (a.hv y) n := fun n => mul_assoc _ _ _
  show a.c * ep (a.lam * y ^ 2 + a.β * y) * ∑' n, termU (a.shrink s).χ (a.shrink s).C
    ((a.shrink s).hv y) n = (s : ℂ) * (a.c * ep (a.lam * y ^ 2 + a.β * y) * _)
  rw [tsum_congr h, tsum_mul_left]
  ring

theorem Cx.shrink {g H : ℕ} {a : Atom ι} (h : Cx g H a) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Cx g H (a.shrink s) where
  base := h.base
  dim := h.dim
  height := h.height
  supp x hx := h.supp x (right_ne_zero_of_mul hx)
  gev := by
    refine ⟨fun n => contDiff_const.mul (h.gev.1 n), fun k x => ?_⟩
    have e : iteratedFDeriv ℝ k (fun x => (s : ℂ) * a.χ x) x =
        (s : ℂ) • iteratedFDeriv ℝ k a.χ x :=
      iteratedFDeriv_const_smul_apply (a := (s : ℂ)) (h.gev.1 k).contDiffAt
    show ‖iteratedFDeriv ℝ k (fun x => (s : ℂ) * a.χ x) x‖ ≤ _
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg s0]
    calc s * ‖iteratedFDeriv ℝ k a.χ x‖ ≤ 1 * ‖iteratedFDeriv ℝ k a.χ x‖ :=
          mul_le_mul_of_nonneg_right s1 (norm_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact h.gev.2 k x
  unit := h.unit

/-! ### One atom -/

/-- A finite sum of products of three atoms of supremum at most one. -/
structure Sep3 (g H : ℕ) (a b : ℤ) (F : ℝ → ℝ → ℂ) (K e : ℝ) (ι : Type) [Fintype ι] : Prop where
  ex : ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (A B Q : J → Atom ι), ∑ j, ‖c j‖ ≤ K ∧
    (∀ j, Cx g H (A j) ∧ Cx g H (B j) ∧ Cx g H (Q j)) ∧
    (∀ j y, ‖(A j).eval y‖ ≤ 1 ∧ ‖(B j).eval y‖ ≤ 1 ∧ ‖(Q j).eval y‖ ≤ 1) ∧
    ∀ x t, ‖F x t - ∑ j, c j * ((A j).eval (x + a * t) * ((B j).eval (x + b * t) *
      (Q j).eval t))‖ ≤ e

/-- The three factors for a Fourier index in `zbox` have complexity `facC d H n₀`. -/
theorem zbox_factor {g H D n₀ : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {ψ : Atom ι} {q : ℚ}
    (hq : Cramer.BH 9 q) (hC : ψ.C = q • φ.C) {ν : Fin D → ℤ} (hν : ν ∈ zbox D n₀) (e : ι → Fin D)
    (hχ : ψ.χ = wave fun j => ν (e j)) (hc : ψ.c = 1) :
    Cx g (facC (Fintype.card ι) H n₀) ψ := by
  have h0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * 2 ^ (n₀ + 1) := by positivity
  have hsum : ∑ j, |((ν (e j) : ℤ) : ℝ)| ≤ 1 + (Fintype.card ι : ℝ) * 2 ^ (n₀ + 1) := by
    calc ∑ j, |((ν (e j) : ℤ) : ℝ)| ≤ ∑ _j : ι, (2 : ℝ) ^ (n₀ + 1) := sum_le_sum fun j _ =>
          (zbox_mem hν (e j)).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n₀))
      _ = (Fintype.card ι : ℝ) * 2 ^ (n₀ + 1) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by linarith
  refine factor_cx hg hφ hq hC _ hχ hc (by linarith) hsum (Nat.le_add_right _ _) ?_
  rw [cutC_eq]
  unfold facC
  push_cast
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  linarith

/-- **One atom.** -/
theorem one_sep {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ} (hab : a ≠ b)
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (hib : |i - b| ≤ 3) (n₀ : ℕ) :
    Sep3 g (facC (Fintype.card ι) H n₀) a b (fun x t => φ.eval (x + i * t))
      (2 * massC g 2 (Fintype.card ι) H) (2 * massC g 2 (Fintype.card ι) H / 2 ^ n₀) ι := by
  obtain ⟨c, c1, _, c3⟩ := lemma_4_5_one hg hφ hab hba hia
  have hH1 : 1 ≤ H := by have := hφ.base; omega
  set KK := massC g 2 (Fintype.card ι) H with hKK
  have hK0 : 0 ≤ KK := massC_nonneg g 2 (Fintype.card ι) hH1
  have h5 : (0 : ℝ) < 5 ^ Fintype.card ι := by positivity
  have h125 : (0 : ℝ) < 125 ^ Fintype.card ι := by positivity
  set α : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℝ := fun ν => ∑ k ∈ cube ι H ×ˢ cube ι H, ‖c k ν‖ * 125 ^ Fintype.card ι with hα
  have hα0 : ∀ ν, 0 ≤ α ν := fun ν => sum_nonneg fun k _ => by positivity
  have hshell : ∀ n, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, α v.1 ≤ KK / ((2 : ℝ) ^ n) ^ 2 := by
    intro n
    have h1 := shellMass_le (H := H) (q := 2) (fun k n => c1 k 2 n) n
    refine le_trans (le_of_eq ?_) h1
    show ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ∑ k ∈ cube ι H ×ˢ cube ι H, ‖c k v.1‖ * 125 ^ Fintype.card ι =
      ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c k v.1‖ * 125 ^ Fintype.card ι
    exact sum_comm
  have hdom : ∀ x t ν, ‖φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, c k ν * sepTerm φ i a b k ν x t‖ ≤ α ν := by
    intro x t ν
    rw [norm_mul, hφ.unit, one_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (sepTerm_norm φ i a b k ν x t) (norm_nonneg _)
  -- the index set and the normalized factors
  set I := (cube ι H ×ˢ cube ι H) ×ˢ zbox (Fintype.card (T3 ι) + 1) n₀ with hI
  set s : ℝ := 1 / 5 ^ Fintype.card ι with hs
  have s0 : 0 ≤ s := (one_div_pos.2 h5).le
  have s1 : s ≤ 1 := by
    rw [hs, div_le_one h5]
    exact one_le_pow₀ (by norm_num)
  have hnorm : ∀ {ψ : Atom ι} {p : ι → ℤ}, ψ.χ = wave p → ψ.c = 1 → ∀ y,
      ‖(ψ.shrink s).eval y‖ ≤ 1 := by
    intro ψ p h1 h2 y
    rw [eval_shrink, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0]
    calc s * ‖ψ.eval y‖ ≤ s * 5 ^ Fintype.card ι := mul_le_mul_of_nonneg_left (eval_le_five h1 h2 y) s0
      _ = 1 := by rw [hs, one_div, inv_mul_cancel₀ h5.ne']
  have hs3 : (125 : ℝ) ^ Fintype.card ι * (s * (s * s)) = 1 := by
    have e : (125 : ℝ) ^ Fintype.card ι = 5 ^ Fintype.card ι * (5 ^ Fintype.card ι * 5 ^ Fintype.card ι) := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    have e' : (5 : ℝ) ^ Fintype.card ι * s = 1 := by rw [hs, mul_one_div_cancel h5.ne']
    calc (125 : ℝ) ^ Fintype.card ι * (s * (s * s)) = (5 ^ Fintype.card ι * s) * ((5 ^ Fintype.card ι * s) * (5 ^ Fintype.card ι * s)) := by
          rw [e]
          ring
      _ = 1 := by rw [e', one_mul, one_mul]
  refine ⟨I, inferInstance, fun z => φ.c * c z.1.1 z.1.2 * ((125 ^ Fintype.card ι : ℝ) : ℂ),
    fun z => (atomA φ i a b z.1.1.1 fun j => z.1.2 (emb (inA j))).shrink s,
    fun z => (atomB φ i a b z.1.1.1 z.1.1.2 fun j => z.1.2 (emb (inB j))).shrink s,
    fun z => (atomT φ i a b fun j => z.1.2 (emb (inT j))).shrink s, ?_, fun z => ?_,
    fun z y => ⟨hnorm rfl rfl y, hnorm rfl rfl y, hnorm rfl rfl y⟩, fun x t => ?_⟩
  · -- the mass
    have h1 := (trunc_dom hα0 hK0 hshell n₀ (hdom 0 0) (c3 0 0)).1
    refine le_trans (le_of_eq ?_) h1
    have h2 : ∀ z : I, ‖φ.c * c z.1.1 z.1.2 * ((125 ^ Fintype.card ι : ℝ) : ℂ)‖ = ‖c z.1.1 z.1.2‖ * 125 ^ Fintype.card ι :=
      fun z => by
        rw [norm_mul, norm_mul, hφ.unit, one_mul, Complex.norm_real, Real.norm_of_nonneg h125.le]
    rw [sum_congr rfl fun z _ => h2 z, sum_coe_sort I fun z => ‖c z.1 z.2‖ * 125 ^ Fintype.card ι, hI,
      sum_product, sum_comm]
  · have hν : z.1.2 ∈ zbox (Fintype.card (T3 ι) + 1) n₀ := (mem_product.1 z.2).2
    exact ⟨(zbox_factor hg hφ (alA_height hab hba hib) rfl hν (fun j => emb (inA j)) rfl rfl).shrink
        s0 s1,
      (zbox_factor hg hφ (alB_height hab hba hia) rfl hν (fun j => emb (inB j)) rfl rfl).shrink
        s0 s1,
      (zbox_factor hg hφ (alS_height hia hib) rfl hν (fun j => emb (inT j)) rfl rfl).shrink s0 s1⟩
  · have h1 := (trunc_dom hα0 hK0 hshell n₀ (hdom x t) (c3 x t)).2
    have h2 : ∀ z : I, φ.c * c z.1.1 z.1.2 * ((125 ^ Fintype.card ι : ℝ) : ℂ) *
        (((atomA φ i a b z.1.1.1 fun j => z.1.2 (emb (inA j))).shrink s).eval (x + a * t) *
          (((atomB φ i a b z.1.1.1 z.1.1.2 fun j => z.1.2 (emb (inB j))).shrink s).eval (x + b * t) *
            ((atomT φ i a b fun j => z.1.2 (emb (inT j))).shrink s).eval t)) =
              φ.c * (c z.1.1 z.1.2 * sepTerm φ i a b z.1.1 z.1.2 x t) := by
      intro z
      rw [eval_shrink, eval_shrink, eval_shrink]
      have e : ((125 ^ Fintype.card ι : ℝ) : ℂ) * ((s : ℂ) * ((s : ℂ) * (s : ℂ))) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs3,
          Complex.ofReal_one]
      unfold sepTerm
      calc _ = φ.c * (c z.1.1 z.1.2 *
            ((atomA φ i a b z.1.1.1 fun j => z.1.2 (emb (inA j))).eval (x + a * t) *
              ((atomB φ i a b z.1.1.1 z.1.1.2 fun j => z.1.2 (emb (inB j))).eval (x + b * t) *
                (atomT φ i a b fun j => z.1.2 (emb (inT j))).eval t))) *
                  (((125 ^ Fintype.card ι : ℝ) : ℂ) * ((s : ℂ) * ((s : ℂ) * (s : ℂ)))) := by ring
        _ = _ := by rw [e, mul_one]
    have h3 : ∑ z : I, φ.c * c z.1.1 z.1.2 * ((125 ^ Fintype.card ι : ℝ) : ℂ) *
        (((atomA φ i a b z.1.1.1 fun j => z.1.2 (emb (inA j))).shrink s).eval (x + a * t) *
          (((atomB φ i a b z.1.1.1 z.1.1.2 fun j => z.1.2 (emb (inB j))).shrink s).eval (x + b * t) *
            ((atomT φ i a b fun j => z.1.2 (emb (inT j))).shrink s).eval t)) =
        ∑ ν ∈ zbox (Fintype.card (T3 ι) + 1) n₀, φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, c k ν * sepTerm φ i a b k ν x t := by
      rw [sum_congr rfl fun z _ => h2 z,
        sum_coe_sort I fun z => φ.c * (c z.1 z.2 * sepTerm φ i a b z.1 z.2 x t), hI, sum_product,
        sum_comm]
      exact sum_congr rfl fun ν _ => (mul_sum _ _ _).symm
    show ‖φ.eval (x + i * t) - _‖ ≤ _
    rw [h3]
    exact h1

/-- **Two bounded atoms** (Lemma 4.5, truncated). -/
theorem pair_sep {g H H' : ℕ} (hg : 5 ≤ g) {φ : Atom ι} {φ' : Atom κ} {a b : ℤ}
    {F F' : ℝ → ℝ → ℂ} {K e : ℝ} (he : 0 ≤ e) (hF' : ∀ x t, ‖F' x t‖ ≤ 1)
    (h : Sep3 g H a b F K e ι) (h' : Sep3 g H' a b F' K e κ) :
    Sep3 g (4 * H * H') a b (fun x t => F x t * F' x t) (K * K) (e + K * e) (ι ⊕ κ) := by
  obtain ⟨J, hJ, c, A, B, Q, h1, h2, h3, h4⟩ := h.ex
  obtain ⟨J', hJ', c', A', B', Q', h1', h2', h3', h4'⟩ := h'.ex
  have hK0 : 0 ≤ K := (sum_nonneg fun _ _ => norm_nonneg _).trans h1
  have hg1 : 1 ≤ g := by omega
  have em : ∀ {p : Atom ι} {q : Atom κ}, Cx g H p → Cx g H' q → ∀ y,
      (p.mul q).eval y = p.eval y * q.eval y := fun hp hq y => (eval_mul _ _ hp.supp hq.supp y).symm
  have nm : ∀ {p : Atom ι} {q : Atom κ}, Cx g H p → Cx g H' q → ∀ y, ‖p.eval y‖ ≤ 1 →
      ‖q.eval y‖ ≤ 1 → ‖(p.mul q).eval y‖ ≤ 1 := fun hp hq y n1 n2 => by
    rw [em hp hq, norm_mul]
    exact mul_le_one₀ n1 (norm_nonneg _) n2
  refine ⟨J × J', inferInstance, fun j => c j.1 * c' j.2, fun j => (A j.1).mul (A' j.2),
    fun j => (B j.1).mul (B' j.2), fun j => (Q j.1).mul (Q' j.2), ?_, fun j => ?_, fun j y => ?_,
    fun x t => ?_⟩
  · have e1 : ∑ j : J × J', ‖c j.1 * c' j.2‖ = (∑ j, ‖c j‖) * ∑ j, ‖c' j‖ := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => norm_mul _ _
    rw [e1]
    exact mul_le_mul h1 h1' (sum_nonneg fun _ _ => norm_nonneg _) hK0
  · obtain ⟨a1, a2, a3⟩ := h2 j.1
    obtain ⟨b1, b2, b3⟩ := h2' j.2
    exact ⟨a1.mul hg1 b1, a2.mul hg1 b2, a3.mul hg1 b3⟩
  · obtain ⟨a1, a2, a3⟩ := h2 j.1
    obtain ⟨b1, b2, b3⟩ := h2' j.2
    obtain ⟨n1, n2, n3⟩ := h3 j.1 y
    obtain ⟨m1, m2, m3⟩ := h3' j.2 y
    exact ⟨nm a1 b1 y n1 m1, nm a2 b2 y n2 m2, nm a3 b3 y n3 m3⟩
  · set U := ∑ j, c j * ((A j).eval (x + a * t) * ((B j).eval (x + b * t) * (Q j).eval t)) with hU
    set U' := ∑ j, c' j * ((A' j).eval (x + a * t) * ((B' j).eval (x + b * t) * (Q' j).eval t))
      with hU'
    have e1 : ∑ j : J × J', c j.1 * c' j.2 * (((A j.1).mul (A' j.2)).eval (x + a * t) *
        (((B j.1).mul (B' j.2)).eval (x + b * t) * ((Q j.1).mul (Q' j.2)).eval t)) = U * U' := by
      rw [Fintype.sum_prod_type, hU, hU', sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      obtain ⟨a1, a2, a3⟩ := h2 i
      obtain ⟨b1, b2, b3⟩ := h2' j
      show c i * c' j * (((A i).mul (A' j)).eval (x + a * t) *
        (((B i).mul (B' j)).eval (x + b * t) * ((Q i).mul (Q' j)).eval t)) = _
      rw [em a1 b1, em a2 b2, em a3 b3]
      ring
    have hUK : ‖U‖ ≤ K := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans h1)
      rw [norm_mul, norm_mul, norm_mul]
      have n1 := (h3 j (x + a * t)).1
      have n2 := (h3 j (x + b * t)).2.1
      have n3 := (h3 j t).2.2
      exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ n1
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_one₀ n2 (norm_nonneg _) n3))
    show ‖F x t * F' x t - ∑ j : J × J', c j.1 * c' j.2 * (((A j.1).mul (A' j.2)).eval (x + a * t) *
      (((B j.1).mul (B' j.2)).eval (x + b * t) * ((Q j.1).mul (Q' j.2)).eval t))‖ ≤ _
    rw [e1, show F x t * F' x t - U * U' = (F x t - U) * F' x t + U * (F' x t - U') by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc ‖F x t - U‖ * ‖F' x t‖ ≤ e * 1 :=
            mul_le_mul (h4 x t) (hF' x t) (norm_nonneg _) he
        _ = e := mul_one e
    · rw [norm_mul]
      exact mul_le_mul hUK (h4' x t) (norm_nonneg _) hK0

/-- Weakening the constants. -/
theorem Sep3.mono {g H H' : ℕ} {a b : ℤ} {F : ℝ → ℝ → ℂ} {K K' e e' : ℝ} (hH : H ≤ H')
    (hK : K ≤ K') (he : e ≤ e') (h : Sep3 g H a b F K e ι) : Sep3 g H' a b F K' e' ι := by
  obtain ⟨J, hJ, c, A, B, Q, h1, h2, h3, h4⟩ := h.ex
  exact ⟨J, hJ, c, A, B, Q, h1.trans hK, fun j => ⟨(h2 j).1.mono hH, (h2 j).2.1.mono hH,
    (h2 j).2.2.mono hH⟩, h3, fun x t => (h4 x t).trans he⟩

end Shrink

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.12: one separated term with a large form gives a moment (pp. 28–29)

A retained term of Lemma 4.5 is `ψ_a(y_a) ψ_b(y_b) Q(t)`.  If

  `|∬ W(x,t) Q(t) R(y_a) ψ_a(y_a) v(y_b) ψ_b(y_b) dx dt| > η`,

then the first part of Lemma 4.6 forces the Fourier supremum of the cut-off `Q` to be large, the
second part replaces `W(x,t) Q(t)` by finitely many separated characters, and one of the resulting
products of moments is large.

* `ft_small` — the first part of Lemma 4.6 as an implication;
* **`term_moment`** — the conclusion, with explicit parameters.
-/

namespace TrilinearHilbert.Manuscript.Detect

open MeasureTheory Set VonNeumann Decomposition Chart Quasi Weyl
open scoped ENNReal

noncomputable section

/-! ### Bookkeeping -/

theorem toR {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖z‖ₑ ≤ ENNReal.ofReal r) : ‖z‖ ≤ r := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 h

theorem ofR (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm

theorem enorm_le_one {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z‖ₑ ≤ 1 := by
  rw [ofR]
  exact ENNReal.ofReal_le_one.2 h

theorem adm_mono {a r D D' : ℝ} (h : D ≤ D') {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w) :
    Admissible a r D' w :=
  ⟨hw.smooth, hw.supp, fun p => (hw.b0 p).trans h, fun p => (hw.bx p).trans h,
    fun p => (hw.bt p).trans h, fun p => (hw.bxt p).trans h⟩

theorem cx_measurable {ι : Type} [Fintype ι] {g H : ℕ} {ψ : Atom ι} (h : Cx g H ψ) :
    Measurable ψ.eval := (eval_continuous ψ (h.gev.1 0).continuous h.supp).measurable

/-- The Lipschitz constant of the cutoff. -/
def LZ : ℕ := 72000000 ^ 10

/-- An integer above `16 Cq²`. -/
def K1 : ℕ := ⌈16 * Cq ^ 2⌉₊ + 1

theorem K1_ge : 16 * Cq ^ 2 ≤ (K1 : ℝ) := by
  have h := Nat.le_ceil (16 * Cq ^ 2)
  unfold K1
  push_cast
  linarith

theorem bump0_le (x : ℝ) : ‖bump0 x‖ ≤ 1 := by
  unfold bump0
  rw [norm_mul]
  exact mul_le_one₀ (st_norm _) (norm_nonneg _) (st_norm _)

theorem bump0_cont : Continuous bump0 := ((bump0_gev (g := 5) le_rfl).1 0).continuous

theorem bump0_lip (u u' : ℝ) : ‖bump0 u - bump0 u'‖ ≤ (LZ : ℝ) * ‖u - u'‖ := by
  refine (gev_lipschitz (bump0_gev (g := 5) le_rfl) u u').trans (le_of_eq ?_)
  unfold LZ
  norm_num

/-- The two forms of the Fourier transform. -/
theorem ft_eq_exp (Q : ℝ → ℂ) (ξ : ℝ) :
    ft (fun u => bump0 u * Q (1 * u)) ξ =
      ∫ u, Q (1 * u) * bump0 u * Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) := by
  unfold ft
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ep (-inner ℝ u ξ) * (bump0 u * Q (1 * u)) = _
  have hin : inner ℝ u ξ = ξ * u := by
    first
    | rfl
    | (simp only [RCLike.inner_apply, conj_trivial]; done)
    | (simp only [RCLike.inner_apply, conj_trivial]; ring)
  have e : ep (-inner ℝ u ξ) = Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) := by
    rw [hin]
    unfold ep
    congr 1
    push_cast
    ring
  rw [e]
  ring

theorem swap13 (σ : Equiv.Perm (Fin 4)) : ((Equiv.swap (1 : Fin 4) 3).trans σ) 0 = σ 0 ∧
    ((Equiv.swap (1 : Fin 4) 3).trans σ) 1 = σ 3 := by
  refine ⟨?_, ?_⟩
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 3) 0 = 0)
  · exact congrArg σ (by decide : (Equiv.swap (1 : Fin 4) 3) 1 = 3)

section Ft

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16]

/-- **Lemma 4.6, first part**: if the Fourier transform of the cut-off `Q` is at most `A`
everywhere, the form is at most `16 Cq² m³ A`. -/
theorem ft_small {m : ℕ} {W : ℝ → ℝ → ℂ} (hW : Admissible 0 1 m W) (σ : Equiv.Perm (Fin 4))
    {Q : ℝ → ℂ} (mQ : Measurable Q) (hQ : ∀ t, ‖Q t‖ ≤ 1) {f g : ℝ → ℂ} (hf : f ∈ EE) (hg : g ∈ EE)
    (hf2 : N2 f ≤ ENNReal.ofReal m) (hg2 : N2 g ≤ ENNReal.ofReal m) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ ξ, ‖ft (fun u => bump0 u * Q (1 * u)) ξ‖ ≤ A) :
    ‖∫ p : ℝ × ℝ, (W p.1 p.2 * Q p.2) * (f (yy (σ 0) p) * g (yy (σ 3) p))‖ ≤
      16 * Cq ^ 2 * (m : ℝ) ^ 3 * A := by
  obtain ⟨s0, s1⟩ := swap13 σ
  set τ := (Equiv.swap (1 : Fin 4) 3).trans σ with hτ
  set W' : ℝ → ℝ → ℂ := fun x t => W x t * Q t with hW'
  set z := Zs τ f g (fun _ => 1) (fun _ => 1) with hz
  have z0 : z (τ 0) = f := Zs_apply τ f g _ _ 0
  have z1 : z (τ 1) = g := Zs_apply τ f g _ _ 1
  have z2 : z (τ 2) = fun _ => 1 := Zs_apply τ f g _ _ 2
  have z3 : z (τ 3) = fun _ => 1 := Zs_apply τ f g _ _ 3
  have hK := ker_of hW
  have hK' : Ker (ENNReal.ofReal m) W' := by
    refine ⟨hK.meas.mul (mQ.comp measurable_snd), fun x t => ?_, fun x t h0 => ?_⟩
    · show ‖W x t * Q t‖ₑ ≤ _
      rw [enorm_mul]
      calc ‖W x t‖ₑ * ‖Q t‖ₑ ≤ ENNReal.ofReal m * 1 := mul_le_mul' (hK.bd x t) (enorm_le_one (hQ t))
        _ = _ := mul_one _
    · exact hK.supp x t (left_ne_zero_of_mul h0)
  have h1m : Measurable (fun _ : ℝ => (1 : ℂ)) := measurable_const
  have h1f : N2 (fun _ => (1 : ℂ)) < ⊤ :=
    (N2_bdd h1m (B := 1) fun _ => le_of_eq norm_one).trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (Gf (τ 0) (τ 1) (τ 2) (τ 3) W' f g (fun _ => 1) fun _ => 1) := by
    refine ⟨(Gf_measurable hK' (EE_meas hf) (EE_meas hg) h1m h1m).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (G22 hK' (slots_ne τ (by decide : (0 : Fin 4) ≠ 3))
      (slots_ne τ (by decide : (1 : Fin 4) ≠ 2)) (EE_meas hf) (EE_meas hg) h1m h1m) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (EE_fin hf) h1f) (ENNReal.mul_lt_top (EE_fin hg) h1f))
  have e := HI_eq_Fm (W := W') τ z (by rw [z0, z1, z2, z3]; exact hi)
  rw [z0, z1, z2, z3] at e
  have e' : ∫ p : ℝ × ℝ, (W p.1 p.2 * Q p.2) * (f (yy (σ 0) p) * g (yy (σ 3) p)) =
      LocalForm.HI 1 W' z := by
    rw [e, s0, s1]
    unfold Fm
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show (W p.1 p.2 * Q p.2) * (f (yy (σ 0) p) * g (yy (σ 3) p)) =
      (W p.1 p.2 * Q p.2) * (f (yy (σ 0) p) * g (yy (σ 3) p) * 1 * 1)
    rw [mul_one, mul_one]
  have hzm : ∀ j, Measurable (z j) := fun j => by
    have h2 : ∀ k : Fin 4, Measurable (![f, g, fun _ => 1, fun _ => 1] k) := fun k => by
      fin_cases k
      exacts [EE_meas hf, EE_meas hg, h1m, h1m]
    exact h2 (τ.symm j)
  have hvan : ∀ {f : ℝ → ℂ}, f ∈ EE → ∀ x, x ∉ Ico (0 : ℝ) (0 + 1) → f x = 0 := fun hf x hx =>
    EE_van hf x (by rwa [Ico01] at hx)
  have hfin : ∀ {f : ℝ → ℂ}, f ∈ EE →
      eLpNorm (nrm 0 1 f) 2 (volume.restrict (Ico (0 : ℝ) 1)) < ⊤ := fun hf => by
    rw [nrm01]
    exact EE_L2 hf
  have hζ0 : ∀ u : ℝ, u ∉ VonNeumann.box → bump0 u = 0 := by
    intro u hu
    by_contra h0
    obtain ⟨h1, h2⟩ := abs_le.1 (bump0_support h0)
    exact hu ⟨by linarith, by linarith⟩
  have key := lemma_4_6_first one_pos hW mQ bump0_cont.measurable hQ bump0_le
    (fun u hu => bump0_one hu) hζ0 (A := A) (fun ξ => by rw [← ft_eq_exp]; exact hA ξ) τ z hzm
    (by rw [z0]; exact hvan hf) (by rw [z1]; exact hvan hg) (by rw [z0]; exact hfin hf)
    (by rw [z1]; exact hfin hg) z2 z3
  rw [z0, z1, nrm01, nrm01] at key
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [e']
  refine toR (by positivity) (key.trans ?_)
  have k1 : eLpNorm f 2 (volume.restrict (Ico (0 : ℝ) 1)) ≤ ENNReal.ofReal m := by
    rw [← N2_eq (EE_meas hf)]
    exact hf2
  have k2 : eLpNorm g 2 (volume.restrict (Ico (0 : ℝ) 1)) ≤ ENNReal.ofReal m := by
    rw [← N2_eq (EE_meas hg)]
    exact hg2
  calc _ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * m) * (ENNReal.ofReal (A / 16) *
        (ENNReal.ofReal m * ENNReal.ofReal m))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' k1 k2)))
    _ = ENNReal.ofReal (256 * ((Cq ^ 2 * m) * ((A / 16) * ((m : ℝ) * m)))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 256), ENNReal.ofReal_mul (by positivity : 0 ≤ Cq ^ 2 * (m : ℝ)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ A / 16), ENNReal.ofReal_mul hm0,
          ENNReal.ofReal_ofNat]
    _ = _ := by
        congr 1
        ring

/-! ### The moment -/

theorem sl_range (j : Fin 4) : 0 ≤ sl j ∧ sl j ≤ 3 := by
  unfold sl
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h : ((j : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) := by exact_mod_cast (by omega : (j : ℕ) ≤ 3)
  rwa [Nat.cast_ofNat] at h

/-- If two progression points lie in `[0,1)`, then `|x| ≤ 7` and `|t| ≤ 1`. -/
theorem in_box {a d : Fin 4} (had : a ≠ d) {p : ℝ × ℝ} (h1 : yy a p ∈ Ico (0 : ℝ) 1)
    (h2 : yy d p ∈ Ico (0 : ℝ) 1) : |p.1| ≤ 7 ∧ |p.2| ≤ 1 := by
  have hs : sl d - sl a ≠ 0 := sub_ne_zero.2 (sl_ne had).symm
  have h3 := sl_inv had
  obtain ⟨a1, a2⟩ : 0 ≤ p.1 + sl a * p.2 ∧ p.1 + sl a * p.2 < 1 := h1
  obtain ⟨d1, d2⟩ : 0 ≤ p.1 + sl d * p.2 ∧ p.1 + sl d * p.2 < 1 := h2
  have ht : |p.2| ≤ 1 := by
    have e : p.2 = (sl d - sl a)⁻¹ * ((sl d - sl a) * p.2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    have h4 : |(sl d - sl a) * p.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_mul]
    exact mul_le_one₀ h3 (abs_nonneg _) h4
  refine ⟨?_, ht⟩
  obtain ⟨r1, r2⟩ := sl_range a
  have h5 : |sl a * p.2| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg r1]
    calc sl a * |p.2| ≤ 3 * 1 := mul_le_mul r2 ht (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 h5
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An integral over `ℝ` of a function supported on `[0,1)` is at most its `L¹` norm. -/
theorem int_le_N1 {f : ℝ → ℂ} (hf : Free f) : ‖∫ y, f y‖ₑ ≤ N1 f := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  unfold N1
  refine lintegral_congr fun y => ?_
  unfold ind
  by_cases h : y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hf.van y h, enorm_zero]

set_option maxHeartbeats 2000000 in
/-- **A large separated term gives a large moment of `R`.** -/
theorem term_moment {g : ℕ} (hg : 5 ≤ g) :
    ∃ K₀ : ℕ, ∀ {ι : Type} [Fintype ι] {H m : ℕ} {W : ℝ → ℝ → ℂ} (σ : Equiv.Perm (Fin 4))
      {R v : ℝ → ℂ} {ψa ψb Q : Atom ι} {η : ℝ}, Cx g H ψa → Cx g H ψb → Cx g H Q →
      (∀ y, ‖ψa.eval y‖ ≤ 1) → (∀ y, ‖ψb.eval y‖ ≤ 1) → (∀ y, ‖Q.eval y‖ ≤ 1) →
      Admissible 0 1 m W → 1 ≤ m → m ≤ H → LZ ≤ H → R ∈ EE → v ∈ EE → N2 R ≤ ENNReal.ofReal m →
      N2 v ≤ ENNReal.ofReal m → 0 < η → η ≤ 1 →
      η < ‖∫ p : ℝ × ℝ, (W p.1 p.2 * Q.eval p.2) *
        ((R (yy (σ 0) p) * ψa.eval (yy (σ 0) p)) * (v (yy (σ 3) p) * ψb.eval (yy (σ 3) p)))‖ →
      ∃ (X : ℕ) (s : ℝ),
        (X : ℝ) ≤ qp K₀ (Real.log H + Real.log (1 / (η / (K1 * (m : ℝ) ^ 3))) +
          Real.log (1 / (η / (4 * (m : ℝ) ^ 2)))) ∧
        η / (4 * (X + 1) * m) ≤ ‖∫ y, R y * (modAtom ψa s).eval y‖ := by
  obtain ⟨K₀, h46⟩ := lemma_4_6_second hg (ρ := 2) zero_le_two
  refine ⟨K₀, ?_⟩
  intro ι _ H m W σ R v ψa ψb Q η ca cb cQ ba bb bQ hW hm1 hmH hLZ hR hv hR2 hv2 hη hη1 hT
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hHm : (m : ℝ) ≤ H := by exact_mod_cast hmH
  have hH1 : (1 : ℝ) ≤ H := hm.trans hHm
  have had : σ 0 ≠ σ 3 := slots_ne σ (by decide : (0 : Fin 4) ≠ 3)
  have ma := cx_measurable ca
  have mb := cx_measurable cb
  have mQ := cx_measurable cQ
  set T := ∫ p : ℝ × ℝ, (W p.1 p.2 * Q.eval p.2) *
    ((R (yy (σ 0) p) * ψa.eval (yy (σ 0) p)) * (v (yy (σ 3) p) * ψb.eval (yy (σ 3) p))) with hTd
  have hK1 : (1 : ℝ) ≤ K1 := by exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ K1)
  set δ' := η / (K1 * (m : ℝ) ^ 3) with hδ'
  set ε' := η / (4 * (m : ℝ) ^ 2) with hε'
  have hδ0 : 0 < δ' := by positivity
  have hε0 : 0 < ε' := by positivity
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have hδ1 : δ' ≤ 1 := by
    rw [hδ', div_le_one (by positivity)]
    exact hη1.trans (one_le_mul_of_one_le_of_one_le hK1 hm3)
  have hε1 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith
  -- the Fourier transform of the cut-off `Q` is large somewhere
  have hbig : ∃ ξ : ℝ, 3 * δ' / 4 ≤ ‖ft (fun u => bump0 u * Q.eval (1 * u)) ξ‖ := by
    by_contra hcon
    push Not at hcon
    have h1 := ft_small hW σ mQ bQ (EE_mul hR ma ba) (EE_mul hv mb bb) ((N2_mul_le ba).trans hR2)
      ((N2_mul_le bb).trans hv2) hδ0.le fun ξ => (hcon ξ).le.trans (by linarith)
    have h2 : 16 * Cq ^ 2 * (m : ℝ) ^ 3 * δ' ≤ η := by
      have h3 : (K1 : ℝ) * (m : ℝ) ^ 3 * δ' = η := by
        rw [hδ']
        exact mul_div_cancel₀ _ (by positivity)
      rw [← h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K1_ge (by positivity)) hδ0.le
    exact absurd (lt_of_lt_of_le hT (h1.trans h2)) (lt_irrefl _)
  -- the second part of Lemma 4.6
  obtain ⟨X, _, hX, _, _, _, happ⟩ := h46 cQ one_pos (adm_mono hHm hW) bump0_cont
    (fun u => (bump0_le u).trans hH1)
    (fun u u' => (bump0_lip u u').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLZ)
      (norm_nonneg _)))
    (fun u hu => by
      by_contra h0
      have h1 := bump0_support h0
      rw [Real.norm_eq_abs] at hu
      linarith) hδ0 hδ1 hε0 hε1 hbig
  obtain ⟨J, hJ, c, sa, sb, _, hc, hsep⟩ := separated_kernel ba bb (sl_ne had) happ
  refine ⟨X, ?_⟩
  by_contra hcon
  push Not at hcon
  have hP : ∀ s, ‖∫ y, R y * (modAtom ψa s).eval y‖ < η / (4 * (X + 1) * m) := fun s => hcon s hX
  have hXr : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  -- the modulated atoms
  have na : ∀ s y, ‖(modAtom ψa s).eval y‖ ≤ 1 := fun s y => by
    rw [modAtom_eval, norm_mul, ep_norm, mul_one]
    exact ba y
  have nb : ∀ s y, ‖(modAtom ψb s).eval y‖ ≤ 1 := fun s y => by
    rw [modAtom_eval, norm_mul, ep_norm, mul_one]
    exact bb y
  have ma' : ∀ s, Measurable (modAtom ψa s).eval := fun s => cx_measurable (modAtom_cx ca s)
  have mb' : ∀ s, Measurable (modAtom ψb s).eval := fun s => cx_measurable (modAtom_cx cb s)
  have fR := Free.of_EE hR
  have fv := Free.of_EE hv
  have fA : ∀ s, Free fun y => R y * (modAtom ψa s).eval y := fun s => fR.mul (ma' s) (na s)
  have fB : ∀ s, Free fun y => v y * (modAtom ψb s).eval y := fun s => fv.mul (mb' s) (nb s)
  have n1R : N1 R ≤ ENNReal.ofReal m := (N1_le_N2 (EE_meas hR)).trans hR2
  have n1v : N1 v ≤ ENNReal.ofReal m := (N1_le_N2 (EE_meas hv)).trans hv2
  -- the error kernel
  set Kr : ℝ × ℝ → ℂ := fun p => W p.1 p.2 * Q.eval p.2 *
      (ψa.eval (yy (σ 0) p) * ψb.eval (yy (σ 3) p)) -
    ∑ j, c j * ((modAtom ψa (sa j)).eval (yy (σ 0) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p))
    with hKr
  have mW := (ker_of hW).meas
  have mKr : Measurable Kr :=
    ((mW.mul (mQ.comp measurable_snd)).mul ((ma.comp (yy_measurable _)).mul
      (mb.comp (yy_measurable _)))).sub (Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul (((ma' _).comp (yy_measurable _)).mul ((mb' _).comp (yy_measurable _))))
  have hKe : ∀ p, yy (σ 0) p ∈ Ico (0 : ℝ) 1 → yy (σ 3) p ∈ Ico (0 : ℝ) 1 →
      ‖Kr p‖ₑ ≤ ENNReal.ofReal ε' := by
    intro p h1 h2
    have h3 := hsep p.1 p.2 (in_box had h1 h2)
    rw [one_mul, one_mul, zero_add] at h3
    rw [ofR]
    exact ENNReal.ofReal_le_ofReal h3
  have hKi := Kf_integrable had mKr fR fv ENNReal.ofReal_lt_top hKe
  have hKn : ‖Kf (σ 0) (σ 3) Kr R v‖ ≤ η / 4 := by
    refine toR (by positivity) ((Kf_le had fR fv hKe).trans ?_)
    calc ENNReal.ofReal ε' * (N1 R * N1 v)
        ≤ ENNReal.ofReal ε' * (ENNReal.ofReal m * ENNReal.ofReal m) :=
          mul_le_mul' le_rfl (mul_le_mul' n1R n1v)
      _ = ENNReal.ofReal (ε' * ((m : ℝ) * m)) := by
          rw [ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_mul hm0.le]
      _ = ENNReal.ofReal (η / 4) := by
          congr 1
          rw [hε']
          have hne := hm0.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  -- the separated terms
  have hti : ∀ j, Integrable fun p : ℝ × ℝ => c j *
      ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p))) := fun j => by
    refine Kf_integrable (K := fun _ => c j)
      (f := fun y => R y * (modAtom ψa (sa j)).eval y) (g := fun y => v y * (modAtom ψb (sb j)).eval y)
      had measurable_const (fA (sa j)) (fB (sb j))
      (e := ‖c j‖ₑ) enorm_lt_top fun _ _ _ => le_rfl
  have hsplit : T = Kf (σ 0) (σ 3) Kr R v + ∑ j, ∫ p : ℝ × ℝ, c j *
      ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p))) := by
    rw [← integral_finsetSum _ fun j _ => hti j]
    unfold Kf
    rw [← integral_add hKi (integrable_finsetSum _ fun j _ => hti j), hTd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show (W p.1 p.2 * Q.eval p.2) * ((R (yy (σ 0) p) * ψa.eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * ψb.eval (yy (σ 3) p))) =
      (W p.1 p.2 * Q.eval p.2 * (ψa.eval (yy (σ 0) p) * ψb.eval (yy (σ 3) p)) -
        ∑ j, c j * ((modAtom ψa (sa j)).eval (yy (σ 0) p) *
          (modAtom ψb (sb j)).eval (yy (σ 3) p))) * (R (yy (σ 0) p) * v (yy (σ 3) p)) +
        ∑ j, c j * ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
          (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p)))
    have h1 : ∑ j, c j * ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
          (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p))) =
        (∑ j, c j * ((modAtom ψa (sa j)).eval (yy (σ 0) p) *
          (modAtom ψb (sb j)).eval (yy (σ 3) p))) * (R (yy (σ 0) p) * v (yy (σ 3) p)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    ring
  -- each separated term is small
  have hterm : ∀ j, ‖∫ p : ℝ × ℝ, c j *
      ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p)))‖ ≤
          ‖c j‖ * (η / (4 * (X + 1))) := by
    intro j
    rw [integral_const_mul, Kf_prod had (fA (sa j)) (fB (sb j)), norm_mul, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ‖((|(sl (σ 3) - sl (σ 0))⁻¹| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
      exact sl_inv had
    have h2 : ‖∫ y, v y * (modAtom ψb (sb j)).eval y‖ ≤ m :=
      toR hm0.le ((int_le_N1 (fB (sb j))).trans ((N1_mul_le (nb (sb j))).trans n1v))
    calc _ ≤ 1 * (η / (4 * (X + 1) * m) * m) :=
          mul_le_mul h1 (mul_le_mul (hP (sa j)).le h2 (norm_nonneg _) (by positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = η / (4 * (X + 1)) := by
          have hne := hm0.ne'
          have hne' := hXr.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  have hsum : ‖∑ j, ∫ p : ℝ × ℝ, c j *
      ((R (yy (σ 0) p) * (modAtom ψa (sa j)).eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * (modAtom ψb (sb j)).eval (yy (σ 3) p)))‖ ≤ η / 4 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    rw [← Finset.sum_mul]
    calc (∑ j, ‖c j‖) * (η / (4 * (X + 1))) ≤ (X + 1) * (η / (4 * (X + 1))) :=
          mul_le_mul_of_nonneg_right (hc.trans (by linarith)) (by positivity)
      _ = η / 4 := by
          have hne' := hXr.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  have hfin : ‖T‖ ≤ η / 4 + η / 4 := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hKn hsum)
  linarith

end Ft

end

end TrilinearHilbert.Manuscript.Detect

/-!
# Lemma 4.12: an atom pair with a large form gives a moment (p. 28)

**`pair_detect`**: if `|H_I(R, φ₁, φ₂, v)| > δ₀` for bounded atoms `φ₁, φ₂` in two slots, then `R` has
a large moment against a bounded atom.  Lemma 4.5, truncated (`pair_sep`), replaces `φ₁ φ₂` by a
finite sum of separated terms up to a small uniform error; one term is large, and `term_moment`
applies to it.  The parameters are explicit; they are bounded in `Section04/Lemma4_12.lean`.
-/

namespace TrilinearHilbert.Manuscript.Detect

open MeasureTheory Set VonNeumann Decomposition Chart Quasi Weyl
open scoped ENNReal

noncomputable section

theorem slz (j : Fin 4) : ((((j : ℕ) : ℤ)) : ℝ) = sl j := Int.cast_natCast _

theorem slot_gap (i j : Fin 4) : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| ≤ 3 := by
  have h1 := i.isLt
  have h2 := j.isLt
  exact abs_le.2 ⟨by omega, by omega⟩

theorem slot_int_ne {i j : Fin 4} (h : i ≠ j) : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun h' =>
  h (Fin.ext (by exact_mod_cast h'))

/-- A bounded atom over any finite index type is in the class `atoms`. -/
theorem mem_atoms {ι : Type} [Fintype ι] {g H : ℕ} (hg : 1 ≤ g) {ψ : Atom ι} (h : Cx g H ψ)
    (hb : ∀ y, ‖ψ.eval y‖ ≤ 1) : ψ.eval ∈ atoms g H := by
  refine ⟨Fintype.card ι, ψ.reix (Fintype.equivFin ι), h.reix hg _, fun y => ?_, ?_⟩
  · rw [eval_reix]
    exact hb y
  · funext y
    exact (eval_reix _ ψ y).symm

theorem atoms_measurable {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ atoms g H) : Measurable φ := by
  obtain ⟨d, a, ha, _, rfl⟩ := h
  exact cx_measurable ha

theorem atoms_le {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ atoms g H) (y : ℝ) : ‖φ y‖ ≤ 1 := by
  obtain ⟨d, a, _, hb, rfl⟩ := h
  exact hb y

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16]

set_option maxHeartbeats 2000000 in
theorem pair_detect {g : ℕ} (hg : 5 ≤ g) :
    ∃ K₀ Cm Cf : ℕ, ∀ {H₃ m n₀ H₄ : ℕ} {W : ℝ → ℝ → ℂ} (σ : Equiv.Perm (Fin 4)) {R v φ₁ φ₂ : ℝ → ℂ}
      {δ₀ : ℝ}, φ₁ ∈ atoms g H₃ → φ₂ ∈ atoms g H₃ → Admissible 0 1 m W → 1 ≤ m → R ∈ EE → v ∈ EE →
      N2 R ≤ ENNReal.ofReal m → N2 v ≤ ENNReal.ofReal m → 0 < δ₀ → δ₀ ≤ 1 →
      δ₀ < ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R φ₁ φ₂ v‖ →
      12 * qp Cm (Real.log H₃) ^ 2 * (m : ℝ) ^ 3 / δ₀ ≤ 2 ^ n₀ →
      4 * (qp Cf (Real.log H₃) * 2 ^ n₀) ^ 2 + m + LZ ≤ (H₄ : ℝ) →
      ∃ (X : ℕ) (φ : ℝ → ℂ), φ ∈ atoms g H₄ ∧
        (X : ℝ) ≤ qp K₀ (Real.log H₄ +
          Real.log (1 / (δ₀ / (8 * qp Cm (Real.log H₃) ^ 2) / (K1 * (m : ℝ) ^ 3))) +
          Real.log (1 / (δ₀ / (8 * qp Cm (Real.log H₃) ^ 2) / (4 * (m : ℝ) ^ 2)))) ∧
        δ₀ / (8 * qp Cm (Real.log H₃) ^ 2) / (4 * (X + 1) * m) ≤ ‖∫ y, R y * φ y‖ := by
  obtain ⟨K₀, hterm⟩ := term_moment hg
  obtain ⟨Cm, hCm⟩ := mass_quasi g 2
  obtain ⟨Cf, hCf⟩ := facC_quasi
  refine ⟨K₀, Cm, Cf, ?_⟩
  intro H₃ m n₀ H₄ W σ R v φ₁ φ₂ δ₀ h1 h2 hW hm1 hR hv hR2 hv2 hδ hδ1 hbig hn hH4
  obtain ⟨d₁, a₁, c₁, b₁, rfl⟩ := h1
  obtain ⟨d₂, a₂, c₂, b₂, rfl⟩ := h2
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hH3 := c₁.base
  have hx0 : 0 ≤ Real.log H₃ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H₃))
  set q := qp Cm (Real.log H₃) with hq
  have hq1 : 1 ≤ q := one_le_qp Cm hx0
  have hq0 : 0 < q := by linarith
  set Nr : ℝ := 2 ^ n₀ with hNr
  have hN0 : 0 < Nr := by positivity
  -- slots
  have n01 := slots_ne σ (by decide : (0 : Fin 4) ≠ 1)
  have had : σ 0 ≠ σ 3 := slots_ne σ (by decide : (0 : Fin 4) ≠ 3)
  have hbc : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  -- Lemma 4.5 for the two atoms
  have s₁ := one_sep hg c₁ (i := ((σ 1 : ℕ) : ℤ)) (slot_int_ne had) (slot_gap _ _) (slot_gap _ _)
    (slot_gap _ _) n₀
  have s₂ := one_sep hg c₂ (i := ((σ 2 : ℕ) : ℤ)) (slot_int_ne had) (slot_gap _ _) (slot_gap _ _)
    (slot_gap _ _) n₀
  have k₁ : 2 * massC g 2 (Fintype.card (Fin d₁)) H₃ ≤ 2 * q :=
    mul_le_mul_of_nonneg_left (hCm hH3 c₁.dim) zero_le_two
  have k₂ : 2 * massC g 2 (Fintype.card (Fin d₂)) H₃ ≤ 2 * q :=
    mul_le_mul_of_nonneg_left (hCm hH3 c₂.dim) zero_le_two
  set e : ℝ := 2 * q / Nr with he
  have he0 : 0 ≤ e := by positivity
  have t₁ := s₁.mono le_rfl k₁ (div_le_div_of_nonneg_right k₁ hN0.le : _ ≤ e)
  have t₂ := s₂.mono le_rfl k₂ (div_le_div_of_nonneg_right k₂ hN0.le : _ ≤ e)
  have hp := pair_sep (φ := a₁) (φ' := a₂) hg he0 (fun x t => b₂ _) t₁ t₂
  -- the complexity
  have hfac : 4 * facC (Fintype.card (Fin d₁)) H₃ n₀ * facC (Fintype.card (Fin d₂)) H₃ n₀ + m + LZ ≤
      H₄ := by
    have f₁ := hCf hH3 c₁.dim n₀
    have f₂ := hCf hH3 c₂.dim n₀
    have hE0 : 0 ≤ qp Cf (Real.log H₃) * 2 ^ n₀ := mul_nonneg (qp_pos _ _).le (by positivity)
    have f₃ := mul_le_mul f₁ f₂ (Nat.cast_nonneg _) hE0
    have f₄ : ((4 * facC (Fintype.card (Fin d₁)) H₃ n₀ * facC (Fintype.card (Fin d₂)) H₃ n₀ + m + LZ :
        ℕ) : ℝ) ≤ H₄ := by
      have hH4' : 4 * (qp Cf (Real.log H₃) * 2 ^ n₀) ^ 2 + m + LZ ≤ (H₄ : ℝ) := hH4
      push_cast
      rw [pow_two] at hH4'
      linarith
    exact_mod_cast f₄
  obtain ⟨J, hJ, c, A, B, Q, hc, hcx, hbd, happ⟩ := (hp.mono
    (by omega : 4 * facC (Fintype.card (Fin d₁)) H₃ n₀ * facC (Fintype.card (Fin d₂)) H₃ n₀ ≤ H₄)
      le_rfl le_rfl).ex
  have hmH : m ≤ H₄ := by omega
  have hLH : LZ ≤ H₄ := by omega
  have ma₁ := cx_measurable c₁
  have ma₂ := cx_measurable c₂
  have mA : ∀ j, Measurable (A j).eval := fun j => cx_measurable (hcx j).1
  have mB : ∀ j, Measurable (B j).eval := fun j => cx_measurable (hcx j).2.1
  have mQ : ∀ j, Measurable (Q j).eval := fun j => cx_measurable (hcx j).2.2
  have hK := ker_of hW
  have fR := Free.of_EE hR
  have fv := Free.of_EE hv
  have n1R : N1 R ≤ ENNReal.ofReal m := (N1_le_N2 (EE_meas hR)).trans hR2
  have n1v : N1 v ≤ ENNReal.ofReal m := (N1_le_N2 (EE_meas hv)).trans hv2
  -- the error kernel
  set err : ℝ := e + 2 * q * e with herr
  have herr0 : 0 ≤ err := by positivity
  have hesm : (m : ℝ) * err * (m * m) ≤ δ₀ / 2 := by
    have g1 : err ≤ 6 * q ^ 2 / Nr := by
      have g2 : err = (2 * q + 4 * q ^ 2) / Nr := by
        rw [herr, he]
        ring
      rw [g2]
      refine div_le_div_of_nonneg_right ?_ hN0.le
      nlinarith
    have g3 : 12 * q ^ 2 * (m : ℝ) ^ 3 ≤ δ₀ * Nr := by
      rw [div_le_iff₀ hδ] at hn
      linarith
    calc (m : ℝ) * err * (m * m) = (m : ℝ) ^ 3 * err := by ring
      _ ≤ (m : ℝ) ^ 3 * (6 * q ^ 2 / Nr) := mul_le_mul_of_nonneg_left g1 (by positivity)
      _ = 6 * q ^ 2 * (m : ℝ) ^ 3 / Nr := by ring
      _ ≤ δ₀ / 2 := by
          rw [div_le_iff₀ hN0]
          linarith
  set Fp : ℝ × ℝ → ℂ := fun p => a₁.eval (yy (σ 1) p) * a₂.eval (yy (σ 2) p) with hFp
  set Sp : ℝ × ℝ → ℂ := fun p => ∑ j, c j * ((A j).eval (yy (σ 0) p) * ((B j).eval (yy (σ 3) p) *
    (Q j).eval p.2)) with hSp
  have hFS : ∀ p, ‖Fp p - Sp p‖ ≤ err := by
    intro p
    have h3 := happ p.1 p.2
    rw [slz, slz, slz, slz] at h3
    exact h3
  have mFp : Measurable Fp := (ma₁.comp (yy_measurable _)).mul (ma₂.comp (yy_measurable _))
  have mSp : Measurable Sp := Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
    (((mA j).comp (yy_measurable _)).mul (((mB j).comp (yy_measurable _)).mul
      ((mQ j).comp measurable_snd)))
  set Kr : ℝ × ℝ → ℂ := fun p => W p.1 p.2 * (Fp p - Sp p) with hKr
  have mKr : Measurable Kr := hK.meas.mul (mFp.sub mSp)
  have hKe : ∀ p, yy (σ 0) p ∈ Ico (0 : ℝ) 1 → yy (σ 3) p ∈ Ico (0 : ℝ) 1 →
      ‖Kr p‖ₑ ≤ ENNReal.ofReal (m * err) := by
    intro p _ _
    show ‖W p.1 p.2 * (Fp p - Sp p)‖ₑ ≤ _
    rw [enorm_mul, ENNReal.ofReal_mul hm0.le]
    refine mul_le_mul' (hK.bd _ _) ?_
    rw [ofR]
    exact ENNReal.ofReal_le_ofReal (hFS p)
  have hKi := Kf_integrable had mKr fR fv ENNReal.ofReal_lt_top hKe
  have hKn : ‖Kf (σ 0) (σ 3) Kr R v‖ ≤ δ₀ / 2 := by
    refine toR (by positivity) ((Kf_le had fR fv hKe).trans ?_)
    calc ENNReal.ofReal (m * err) * (N1 R * N1 v)
        ≤ ENNReal.ofReal (m * err) * (ENNReal.ofReal m * ENNReal.ofReal m) :=
          mul_le_mul' le_rfl (mul_le_mul' n1R n1v)
      _ = ENNReal.ofReal (m * err * ((m : ℝ) * m)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hm0.le herr0), ENNReal.ofReal_mul (p := (m : ℝ)) (q := (m : ℝ)) hm0.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hesm
  -- the separated terms
  set Tj : J → ℝ × ℝ → ℂ := fun j p => (W p.1 p.2 * (Q j).eval p.2) *
    ((R (yy (σ 0) p) * (A j).eval (yy (σ 0) p)) * (v (yy (σ 3) p) * (B j).eval (yy (σ 3) p))) with hTj
  have fA : ∀ j, Free fun y => R y * (A j).eval y := fun j => fR.mul (mA j) fun y => (hbd j y).1
  have fB : ∀ j, Free fun y => v y * (B j).eval y := fun j => fv.mul (mB j) fun y => (hbd j y).2.1
  have hTi : ∀ j, Integrable (Tj j) := fun j => by
    refine Kf_integrable (K := fun p => W p.1 p.2 * (Q j).eval p.2) (f := fun y => R y * (A j).eval y)
      (g := fun y => v y * (B j).eval y) had
      (hK.meas.mul ((mQ j).comp measurable_snd)) (fA j) (fB j) (e := ENNReal.ofReal m)
        ENNReal.ofReal_lt_top fun p _ _ => ?_
    rw [enorm_mul]
    calc ‖W p.1 p.2‖ₑ * ‖(Q j).eval p.2‖ₑ ≤ ENNReal.ofReal m * 1 :=
          mul_le_mul' (hK.bd _ _) (enorm_le_one (hbd j p.2).2.2)
      _ = _ := mul_one _
  have hsplit : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R a₁.eval a₂.eval v =
      Kf (σ 0) (σ 3) Kr R v + ∑ j, c j * ∫ p, Tj j p := by
    have h5 : ∑ j, c j * ∫ p, Tj j p = ∫ p, ∑ j, c j * Tj j p := by
      rw [integral_finsetSum _ fun j _ => (hTi j).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [h5]
    unfold Kf Fm
    rw [← integral_add hKi (integrable_finsetSum _ fun j _ => (hTi j).const_mul (c j))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h6 : ∑ j, c j * Tj j p = W p.1 p.2 * Sp p * (R (yy (σ 0) p) * v (yy (σ 3) p)) := by
      show ∑ j, c j * ((W p.1 p.2 * (Q j).eval p.2) * ((R (yy (σ 0) p) * (A j).eval (yy (σ 0) p)) *
        (v (yy (σ 3) p) * (B j).eval (yy (σ 3) p)))) = W p.1 p.2 * (∑ j, c j *
          ((A j).eval (yy (σ 0) p) * ((B j).eval (yy (σ 3) p) * (Q j).eval p.2))) *
            (R (yy (σ 0) p) * v (yy (σ 3) p))
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    show W p.1 p.2 * (R (yy (σ 0) p) * a₁.eval (yy (σ 1) p) * a₂.eval (yy (σ 2) p) *
      v (yy (σ 3) p)) = W p.1 p.2 * (a₁.eval (yy (σ 1) p) * a₂.eval (yy (σ 2) p) - Sp p) *
        (R (yy (σ 0) p) * v (yy (σ 3) p)) + ∑ j, c j * Tj j p
    rw [h6]
    ring
  -- one term is large
  set η : ℝ := δ₀ / (8 * q ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hDη : 2 * q * (2 * q) * η = δ₀ / 2 := by
    rw [hη]
    have hne := hq0.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hlarge : 2 * q * (2 * q) * η < ‖∑ j, c j * ∫ p, Tj j p‖ := by
    rw [hDη]
    have h5 : ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R a₁.eval a₂.eval v‖ ≤
        ‖Kf (σ 0) (σ 3) Kr R v‖ + ‖∑ j, c j * ∫ p, Tj j p‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    linarith
  obtain ⟨j, _, hj⟩ := weighted_witness Finset.univ c (fun j => ∫ p, Tj j p) _ η hη0.le hc hlarge
  obtain ⟨X, s, hX, hfin⟩ := hterm σ (hcx j).1 (hcx j).2.1 (hcx j).2.2 (fun y => (hbd j y).1)
    (fun y => (hbd j y).2.1) (fun y => (hbd j y).2.2) hW hm1 hmH hLH hR hv hR2 hv2 hη0 hη1 hj
  refine ⟨X, (modAtom (A j) s).eval, mem_atoms (by omega) (modAtom_cx (hcx j).1 s) fun y => ?_,
    hX, hfin⟩
  rw [modAtom_eval, norm_mul, ep_norm, mul_one]
  exact (hbd j y).1

end

end TrilinearHilbert.Manuscript.Detect

/-!
# Lemma 4.12 (local detection) for bounded inputs, from Theorem 4.7

* `QF` — functions of the integer `m ≥ 2` bounded by `exp(C(1 + log m)^C)`, closed under sums,
  products, powers and composition;
* `decomp` — Lemma 4.10 for an input bounded by `m`, in the form used by `replace_first` and
  `replace_second`;
* **`detect_bounded`** — if all inputs are bounded by `m` (`R` in `L²`) and `|H_I| > 1/m`, then `R`
  has a moment of size at least `1/D` against a bounded atom of complexity at most `D`, with
  `D ≤ exp(C(1 + log m)^C)`.
-/

namespace TrilinearHilbert.Manuscript.Detect

open MeasureTheory Set VonNeumann Decomposition Chart Quasi Weyl
open scoped ENNReal

noncomputable section

/-! ### Quasipolynomial functions of `m` -/

/-- Nonnegative and quasipolynomial for `m ≥ 2`. -/
structure QF (f : ℕ → ℝ) : Prop where
  nn : ∀ m, 2 ≤ m → 0 ≤ f m
  bd : ∃ C : ℕ, ∀ m, 2 ≤ m → f m ≤ qp C (Real.log m)

theorem logm {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.log m :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))

theorem QF.add {f h : ℕ → ℝ} (hf : QF f) (hh : QF h) : QF fun m => f m + h m := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun m hm => add_nonneg (hf.nn m hm) (hh.nn m hm),
    2 + C + C', fun m hm => add_le_qp (logm hm) (hC m hm) (hC' m hm)⟩

theorem QF.mul {f h : ℕ → ℝ} (hf : QF f) (hh : QF h) : QF fun m => f m * h m := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun m hm => mul_nonneg (hf.nn m hm) (hh.nn m hm),
    C + C', fun m hm => mul_le_qp (logm hm) (hC m hm) (hh.nn m hm) (hC' m hm)⟩

theorem qf_const {a : ℝ} (ha : 0 ≤ a) : QF fun _ => a := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact ⟨fun _ _ => ha, n, fun m hm => hn.trans (nat_le_qp n (logm hm))⟩

theorem qf_m : QF fun m => (m : ℝ) :=
  ⟨fun m _ => Nat.cast_nonneg m, 1, fun m hm => le_qp_log (by omega)⟩

theorem QF.pow {f : ℕ → ℝ} (hf : QF f) (n : ℕ) : QF fun m => f m ^ n := by
  induction n with
  | zero =>
    have h := qf_const zero_le_one
    have e : (fun m : ℕ => f m ^ 0) = fun _ => (1 : ℝ) := funext fun m => pow_zero _
    rwa [e]
  | succ n ih =>
    have h := ih.mul hf
    have e : (fun m : ℕ => f m ^ (n + 1)) = fun m => f m ^ n * f m := funext fun m => pow_succ _ _
    rwa [e]

theorem QF.of_le {f h : ℕ → ℝ} (hh : QF h) (h0 : ∀ m, 2 ≤ m → 0 ≤ f m)
    (hle : ∀ m, 2 ≤ m → f m ≤ h m) : QF f := by
  obtain ⟨C, hC⟩ := hh.bd
  exact ⟨h0, C, fun m hm => (hle m hm).trans (hC m hm)⟩

/-- Composition with `qp c ∘ log`. -/
theorem QF.comp {f : ℕ → ℝ} (hf : QF f) (h1 : ∀ m, 2 ≤ m → 1 ≤ f m) (c : ℕ) :
    QF fun m => qp c (Real.log (f m)) := by
  obtain ⟨C, hC⟩ := hf.bd
  refine ⟨fun m _ => (qp_pos _ _).le, c * (C + 1) ^ c + C * c, fun m hm => ?_⟩
  have h2 := h1 m hm
  refine qp_comp C c (logm hm) (Real.log_nonneg h2) ?_
  have h3 := Real.log_le_log (by linarith) (hC m hm)
  unfold qp at h3
  rwa [Real.log_exp] at h3

theorem le_ofR {x : ℝ≥0∞} {r : ℝ} (hx : x ≠ ⊤) (h : x.toReal ≤ r) : x ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal hx]
  exact ENNReal.ofReal_le_ofReal h

/-! ### Lemma 4.10 for an input bounded by `m` -/

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

theorem cir_res01 (f : ℝ → ℂ) : cir (res01 f) = cir f := by
  funext y
  rw [cir_apply, cir_apply]
  by_cases h : rp y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h, res01_of f h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- The restriction of a bounded measurable function, as an element of `EE`. -/
def bE (f : ℝ → ℂ) (mf : Measurable f) (hf : ∀ y, ‖f y‖ ≤ 1) : EE :=
  ⟨res01 f, res01_mem mf ((N2_bdd mf hf).trans_lt ENNReal.ofReal_lt_top)⟩

/-- **Lemma 4.10 in the form used here.**  For `t ≥ 1` (with `τ = 1/t`) the complexity `Hs t` and the
coefficient bound `As t` are quasipolynomial in `t`. -/
theorem decomp (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ (C : ℕ) (Hs : ℝ → ℕ) (As : ℝ → ℝ), ∀ t : ℝ, 1 ≤ t → 2 ≤ Hs t ∧
      (Hs t : ℝ) ≤ qp C (Real.log (t ^ 2)) ∧ 0 ≤ As t ∧ As t ≤ 2 * qp C (Real.log (t ^ 2)) ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ h : EE, (∀ y, ‖h.1 y‖ ≤ m) →
        ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (φ : ι → EE) (ψ : ι → ℝ → ℂ) (e₁ e₂ : EE),
          (∀ i, ψ i ∈ atoms g (Hs t) ∧ (φ i).1 = res01 (ψ i)) ∧ ∑ i, ‖a i‖ ≤ m * As t ∧
            h = (∑ i, a i • φ i) + e₁ + e₂ ∧
              Cube.unorm hm (cir e₁.1) ≤ ENNReal.ofReal (m / t) ∧
                N1 e₂.1 ≤ ENNReal.ofReal (2 * m / t) := by
  obtain ⟨C, hC⟩ := lemma_4_10 hLSS hg
  have hpt : ∀ t : ℝ, ∃ (H : ℕ) (A : ℝ), 1 ≤ t → 2 ≤ H ∧ (H : ℝ) ≤ qp C (Real.log (t ^ 2)) ∧ 0 ≤ A ∧
      A ≤ 2 * qp C (Real.log (t ^ 2)) ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ h : EE, (∀ y, ‖h.1 y‖ ≤ m) →
        ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (φ : ι → EE) (ψ : ι → ℝ → ℂ) (e₁ e₂ : EE),
          (∀ i, ψ i ∈ atoms g H ∧ (φ i).1 = res01 (ψ i)) ∧ ∑ i, ‖a i‖ ≤ m * A ∧
            h = (∑ i, a i • φ i) + e₁ + e₂ ∧
              Cube.unorm hm (cir e₁.1) ≤ ENNReal.ofReal (m / t) ∧
                N1 e₂.1 ≤ ENNReal.ofReal (2 * m / t) := by
    intro t
    by_cases ht : 1 ≤ t
    swap
    · exact ⟨0, 0, fun h => absurd h ht⟩
    have ht0 : 0 < t := by linarith
    have hσ : 0 < 1 / t := one_div_pos.2 ht0
    have hσ1 : 1 / t ≤ 1 := by
      rw [div_le_one ht0]
      exact ht
    obtain ⟨H, A, h1, h2, h3, h4, h5⟩ := hC (1 / t) hσ hσ1
    have hq : quasiBound C ((1 / t) ^ 2) = qp C (Real.log (t ^ 2)) := by
      rw [quasiBound_eq]
      congr 2
      rw [one_div_pow, one_div_one_div]
    rw [hq] at h2 h4
    refine ⟨H, A, fun _ => ⟨h1, h2, h3.le, h4, ?_⟩⟩
    intro m hm1 h hb
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm0 : (0 : ℝ) < m := by linarith
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hmn : ‖(m : ℂ)‖ = m := Complex.norm_natCast m
    -- the normalized input
    set f : ℝ → ℂ := fun y => (m : ℂ)⁻¹ * h.1 y with hf
    have mf : Measurable f := measurable_const.mul (EE_meas h.2)
    have hf1 : ∀ x ∈ Ico (0 : ℝ) (0 + 1), ‖f x‖ ≤ 1 := fun x _ => by
      show ‖(m : ℂ)⁻¹ * h.1 x‖ ≤ 1
      rw [norm_mul, norm_inv, hmn, inv_mul_le_iff₀ hm0, mul_one]
      exact hb x
    obtain ⟨ι, hι, c, φ, u, v, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := h5 one_pos mf hf1
    rw [nrm01] at p5 p6 p8 p9
    have mφ : ∀ i, Measurable (φ i) := fun i => atoms_measurable (p1 i)
    have bφ : ∀ i y, ‖φ i y‖ ≤ 1 := fun i => atoms_le (p1 i)
    have mu' : Measurable fun y => (m : ℂ) * u y := measurable_const.mul p3
    have hu2 : N2 (fun y => (m : ℂ) * u y) < ⊤ := by
      rw [N2_eq mu']
      exact (p5.const_mul (m : ℂ)).eLpNorm_lt_top
    set Φ : ι → EE := fun i => bE (φ i) (mφ i) (bφ i) with hΦ
    set a : ι → ℂ := fun i => (m : ℂ) * (c i : ℂ) with ha
    set e₁ : EE := ⟨res01 fun y => (m : ℂ) * u y, res01_mem mu' hu2⟩ with he₁
    set e₂ : EE := h - (∑ i, a i • Φ i) - e₁ with he₂
    -- the value of `e₂`
    have hsum : ∀ y ∈ Ico (0 : ℝ) 1, (∑ i, a i • Φ i : EE).1 y = (m : ℂ) * ∑ i, (c i : ℂ) * φ i y := by
      intro y hy
      have k1 : (∑ i, a i • Φ i : EE).1 = ∑ i, a i • (Φ i).1 := by
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ => rfl
      rw [k1, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (m : ℂ) * (c i : ℂ) * res01 (φ i) y = _
      rw [res01_of _ hy, mul_assoc]
    have hval : ∀ y ∈ Ico (0 : ℝ) 1, e₂.1 y = (m : ℂ) * v y := by
      intro y hy
      have k1 : e₂.1 y = h.1 y - (∑ i, a i • Φ i : EE).1 y - res01 (fun y => (m : ℂ) * u y) y := rfl
      have k2 := p7 y (by rwa [Ico01])
      rw [sub_zero, div_one] at k2
      have k3 : h.1 y = (m : ℂ) * f y := by
        show h.1 y = (m : ℂ) * ((m : ℂ)⁻¹ * h.1 y)
        rw [← mul_assoc, mul_inv_cancel₀ hmc, one_mul]
      rw [k1, hsum y hy, res01_of _ hy, k3, k2]
      ring
    refine ⟨ι, hι, a, Φ, φ, e₁, e₂, fun i => ⟨p1 i, rfl⟩, ?_, ?_, ?_, ?_⟩
    · have k1 : ∀ i, ‖a i‖ = m * |c i| := fun i => by
        show ‖(m : ℂ) * (c i : ℂ)‖ = _
        rw [norm_mul, hmn, Complex.norm_real, Real.norm_eq_abs]
      rw [Finset.sum_congr rfl fun i _ => k1 i, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left p2 hm0.le
    · rw [he₂]
      abel
    · show Cube.unorm hm (cir (res01 fun y => (m : ℂ) * u y)) ≤ _
      rw [cir_res01]
      have k1 : cir (fun y => (m : ℂ) * u y) = fun T => (m : ℂ) * cir u T :=
        funext fun T => cir_const_mul _ _ _
      have k2 : Cube.unorm hm (cir u) < ⊤ := by
        refine lt_of_le_of_lt (Cube.unorm_ext16_le _ (p3.indicator measurableSet_Ico)
          (cir_measurable p3) fun x hx => indicator_of_notMem hx u) ?_
        refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) p5.eLpNorm_lt_top
        filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
        exact indicator_of_mem hx u
      rw [k1, Cube.unorm_const_mul, ofR, hmn, div_eq_mul_one_div, ENNReal.ofReal_mul hm0.le]
      exact mul_le_mul' le_rfl (le_ofR k2.ne p8)
    · have k1 : N1 e₂.1 = ENNReal.ofReal m * eLpNorm v 1 ν0 := by
        rw [N1_eq, eLpNorm_one_eq_lintegral_enorm p4.aestronglyMeasurable,
          ← lintegral_const_mul _ p4.enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        rw [hval y hy, enorm_mul, ofR (m : ℂ), hmn]
      have k2 : eLpNorm v 1 ν0 < ⊤ :=
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans_lt p6.eLpNorm_lt_top
      rw [k1, show 2 * (m : ℝ) / t = m * (2 * (1 / t)) by ring, ENNReal.ofReal_mul hm0.le]
      exact mul_le_mul' le_rfl (le_ofR k2.ne p9)
  choose Hs As h using hpt
  exact ⟨C, Hs, As, fun t ht => h t ht⟩

/-! ### The theorem for bounded inputs -/

/-- An integer above `25600 (Cq² + 1)`. -/
def K2 : ℕ := 25600 * (⌈Cq ^ 2⌉₊ + 1)

theorem K2_ge : 25600 * Cq ^ 2 ≤ (K2 : ℝ) ∧ (200 : ℝ) ≤ K2 := by
  have h := Nat.le_ceil (Cq ^ 2)
  have h0 : (0 : ℝ) ≤ ((⌈Cq ^ 2⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold K2
  push_cast
  constructor <;> linarith

/-- The two error estimates, as numbers.  `P ≥ 1` is `1` in the first step and `A₁` in the second. -/
theorem err_num {m : ℕ} (hm : 1 ≤ m) {P t : ℝ} (hP : 1 ≤ P) (ht : t = K2 * (m : ℝ) ^ 6 * P) :
    256 * ((Cq ^ 2 * m) * ((m : ℝ) * (m / t) * m * m)) ≤ 1 / m / (100 * P) ∧
      (m : ℝ) * (m * m) * (m * (2 * m / t)) ≤ 1 / m / (100 * P) := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨k1, k2⟩ := K2_ge
  have hK0 : (0 : ℝ) < K2 := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have e1 : 1 / (m : ℝ) / (100 * P) = K2 * (m : ℝ) ^ 5 / (100 * t) := by
    rw [ht]
    have h1 := hm0.ne'
    have h2 := hP0.ne'
    have h3 := hK0.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e1]
  constructor
  · have e2 : 256 * ((Cq ^ 2 * m) * ((m : ℝ) * (m / t) * m * m)) =
        (25600 * Cq ^ 2) * (m : ℝ) ^ 5 / (100 * t) := by
      have h1 := ht0.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (by positivity)) (by positivity)
  · have e2 : (m : ℝ) * (m * m) * (m * (2 * m / t)) = 200 * (m : ℝ) ^ 5 / (100 * t) := by
      have h1 := ht0.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (by positivity)) (by positivity)

/-- **The two decompositions**: a large form gives a large form at an atom pair. -/
theorem to_pair {g : ℕ} {Hs : ℝ → ℕ} {As : ℝ → ℝ} (hd : ∀ t : ℝ, 1 ≤ t → 0 ≤ As t ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ h : EE, (∀ y, ‖h.1 y‖ ≤ m) →
        ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (φ : ι → EE) (ψ : ι → ℝ → ℂ) (e₁ e₂ : EE),
          (∀ i, ψ i ∈ atoms g (Hs t) ∧ (φ i).1 = res01 (ψ i)) ∧ ∑ i, ‖a i‖ ≤ m * As t ∧
            h = (∑ i, a i • φ i) + e₁ + e₂ ∧
              Cube.unorm hm (cir e₁.1) ≤ ENNReal.ofReal (m / t) ∧
                N1 e₂.1 ≤ ENNReal.ofReal (2 * m / t))
    {m : ℕ} (hm1 : 1 ≤ m) {W : ℝ → ℝ → ℂ} (hW : Admissible 0 1 m W) (σ : Equiv.Perm (Fin 4))
    {R v : ℝ → ℂ} (h u : EE) (hR : R ∈ EE) (hv : v ∈ EE) (hR2 : N2 R ≤ ENNReal.ofReal m)
    (hh : ∀ y, ‖h.1 y‖ ≤ m) (hu : ∀ y, ‖u.1 y‖ ≤ m) (hvb : ∀ y, ‖v y‖ ≤ m)
    (hlow : 1 / (m : ℝ) ≤ ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h.1 u.1 v‖) {t₁ A₁ t₂ A₂ : ℝ}
    (ht₁ : t₁ = K2 * (m : ℝ) ^ 6 * 1) (hA₁ : A₁ = m * (As t₁ + 1))
    (ht₂ : t₂ = K2 * (m : ℝ) ^ 6 * A₁) (hA₂ : A₂ = m * (As t₂ + 1)) :
    ∃ φ₁ ∈ atoms g (Hs t₁), ∃ φ₂ ∈ atoms g (Hs t₂),
      1 / (m : ℝ) / (4 * A₁ * A₂) < ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R φ₁ φ₂ v‖ := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hmr
  have hK1 : (1 : ℝ) ≤ K2 := by linarith [K2_ge.2]
  have hK6 : (1 : ℝ) ≤ K2 * (m : ℝ) ^ 6 := one_le_mul_of_one_le_of_one_le hK1 hm6
  have h1t : 1 ≤ t₁ := by
    rw [ht₁, mul_one]
    exact hK6
  obtain ⟨as1, dec1⟩ := hd t₁ h1t
  have hA1 : 1 ≤ A₁ := by
    rw [hA₁]
    exact one_le_mul_of_one_le_of_one_le hmr (by linarith)
  have h2t : 1 ≤ t₂ := by
    rw [ht₂]
    exact one_le_mul_of_one_le_of_one_le hK6 hA1
  obtain ⟨as2, dec2⟩ := hd t₂ h2t
  have hA2 : 1 ≤ A₂ := by
    rw [hA₂]
    exact one_le_mul_of_one_le_of_one_le hmr (by linarith)
  have hA10 : 0 < A₁ := by linarith
  have hA20 : 0 < A₂ := by linarith
  have hK := ker_of hW
  have n1R : N1 R ≤ ENNReal.ofReal m := (N1_le_N2 (EE_meas hR)).trans hR2
  have n01 := slots_ne σ (by decide : (0 : Fin 4) ≠ 1)
  have n02 := slots_ne σ (by decide : (0 : Fin 4) ≠ 2)
  have had : σ 0 ≠ σ 3 := slots_ne σ (by decide : (0 : Fin 4) ≠ 3)
  have hbc : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  have en : ∀ {f : ℝ → ℂ} {B : ℝ}, (∀ y, ‖f y‖ ≤ B) → ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal B := fun hf y => by
    rw [ofR]
    exact ENNReal.ofReal_le_ofReal (hf y)
  -- error estimates with a general bound `B ≤ m` for the companion input
  have E1 : ∀ {t P : ℝ}, 1 ≤ P → t = K2 * (m : ℝ) ^ 6 * P → ∀ (x y : EE) {B : ℝ}, 0 < B → B ≤ m →
      (∀ z, ‖y.1 z‖ ≤ B) → Cube.unorm hm (cir x.1) ≤ ENNReal.ofReal (m / t) →
        ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R x.1 y.1 v‖ ≤ 1 / m / (100 * P) ∧
          ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R y.1 x.1 v‖ ≤ 1 / m / (100 * P) := by
    intro t P hP ht x y B hB0 hB hy hx
    have hnum := (err_num hm1 hP ht).1
    have ht0 : 0 < t := by
      rw [ht]
      positivity
    have key : 256 * (ENNReal.ofReal (Cq ^ 2 * m) * (N2 R * Cube.unorm hm (cir x.1) *
        ENNReal.ofReal B * ENNReal.ofReal m)) ≤ ENNReal.ofReal (1 / m / (100 * P)) := by
      calc _ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * m) * (ENNReal.ofReal m * ENNReal.ofReal (m / t) *
            ENNReal.ofReal m * ENNReal.ofReal m)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' hR2 hx)
              (ENNReal.ofReal_le_ofReal hB)) le_rfl))
        _ = ENNReal.ofReal (256 * ((Cq ^ 2 * m) * ((m : ℝ) * (m / t) * m * m))) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 256),
              ENNReal.ofReal_mul (by positivity : 0 ≤ Cq ^ 2 * (m : ℝ)),
              ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) * (m / t) * m),
              ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) * (m / t)), ENNReal.ofReal_mul hm0.le,
              ENNReal.ofReal_ofNat]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hnum
    have hr0 : 0 ≤ 1 / (m : ℝ) / (100 * P) := by positivity
    exact ⟨toR hr0 ((vn_h hW σ hR x.2 y.2 hv hB0 hm0 hy hvb).trans key),
      toR hr0 ((vn_u hW σ hR y.2 x.2 hv hB0 hm0 hy hvb).trans key)⟩
  have E2 : ∀ {t P : ℝ}, 1 ≤ P → t = K2 * (m : ℝ) ^ 6 * P → ∀ (x y : EE) {B : ℝ}, 0 < B → B ≤ m →
      (∀ z, ‖y.1 z‖ ≤ B) → N1 x.1 ≤ ENNReal.ofReal (2 * m / t) →
        ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R x.1 y.1 v‖ ≤ 1 / m / (100 * P) ∧
          ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R y.1 x.1 v‖ ≤ 1 / m / (100 * P) := by
    intro t P hP ht x y B hB0 hB hy hx
    have hnum := (err_num hm1 hP ht).2
    have ht0 : 0 < t := by
      rw [ht]
      positivity
    have key : ENNReal.ofReal m * (ENNReal.ofReal B * ENNReal.ofReal m) * (N1 R * N1 x.1) ≤
        ENNReal.ofReal (1 / m / (100 * P)) := by
      calc _ ≤ ENNReal.ofReal m * (ENNReal.ofReal m * ENNReal.ofReal m) *
            (ENNReal.ofReal m * ENNReal.ofReal (2 * m / t)) :=
            mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl))
              (mul_le_mul' n1R hx)
        _ = ENNReal.ofReal ((m : ℝ) * (m * m) * (m * (2 * m / t))) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) * (m * m)), ENNReal.ofReal_mul hm0.le,
              ENNReal.ofReal_mul hm0.le, ENNReal.ofReal_mul hm0.le]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hnum
    have hr0 : 0 ≤ 1 / (m : ℝ) / (100 * P) := by positivity
    refine ⟨toR hr0 ((Gh hK n01 (EE_meas hR) (EE_meas x.2) (en hy) (en hvb)).trans key), ?_⟩
    rw [Fm_swap]
    exact toR hr0 ((Gh hK n02 (EE_meas hR) (EE_meas x.2) (en hy) (en hvb)).trans key)
  -- the bilinear map
  set BB := Bl hK ENNReal.ofReal_lt_top had hbc hR hv with hBB
  have hBa : ∀ x y : EE, BB x y = Fm (σ 0) (σ 1) (σ 2) (σ 3) W R x.1 y.1 v := fun x y => rfl
  obtain ⟨ι, hι, a, φ, ψ, e₁, e₂, a1, a2, a3, a4, a5⟩ := dec1 hm1 h hh
  obtain ⟨κ, hκ, b, φ', ψ', g₁, g₂, b1, b2, b3, b4, b5⟩ := dec2 hm1 u hu
  have hδ : 0 < 1 / (m : ℝ) := one_div_pos.2 hm0
  have l1 : 1 / (m : ℝ) / 100 = 1 / m / (100 * 1) := by rw [mul_one]
  have s1 := Detection.replace_first BB (h := h) (s := ∑ i, a i • φ i) (e₁ := e₁) (e₂ := e₂) (u := u)
    hδ a3 (by
      rw [hBa]
      linarith) (by
      rw [hBa, l1]
      exact (E1 le_rfl ht₁ e₁ u hm0 le_rfl hu a4).1) (by
      rw [hBa, l1]
      exact (E2 le_rfl ht₁ e₂ u hm0 le_rfl hu a5).1)
  have hφ1 : ∀ i y, ‖(φ i).1 y‖ ≤ 1 := fun i y => by
    rw [(a1 i).2]
    exact res01_le zero_le_one (atoms_le (a1 i).1) y
  have ha' : ∑ i, ‖a i‖ ≤ A₁ := a2.trans (by
    rw [hA₁]
    exact mul_le_mul_of_nonneg_left (by linarith) hm0.le)
  have hb' : ∑ i, ‖b i‖ ≤ A₂ := b2.trans (by
    rw [hA₂]
    exact mul_le_mul_of_nonneg_left (by linarith) hm0.le)
  have s2 := Detection.replace_second BB Finset.univ a φ (u := u) (t := ∑ k, b k • φ' k) (g₁ := g₁)
    (g₂ := g₂) hδ hA10 ha' b3 s1 (fun i _ => by
      rw [hBa]
      exact (E1 hA1 ht₂ g₁ (φ i) one_pos hmr (hφ1 i) b4).2) (fun i _ => by
      rw [hBa]
      exact (E2 hA1 ht₂ g₂ (φ i) one_pos hmr (hφ1 i) b5).2)
  -- an atom pair
  have e : BB (∑ i, a i • φ i) (∑ k, b k • φ' k) =
      ∑ i, a i * ∑ k, b k * BB (φ i) (φ' k) := by
    rw [Detection.apply_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [Detection.apply_sum_right]
  have hAA : A₁ * (A₂ * (1 / (m : ℝ) / (4 * A₁ * A₂))) = 1 / m / 4 := by
    have h1 := hA10.ne'
    have h2 := hA20.ne'
    have h3 := hm0.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e, ← hAA] at s2
  obtain ⟨i, _, k, _, hik⟩ := weighted_pair_witness Finset.univ Finset.univ a b
    (fun i k => BB (φ i) (φ' k)) A₁ A₂ _ hA10.le hA20.le (by positivity) ha' hb' s2
  refine ⟨ψ i, (a1 i).1, ψ' k, (b1 k).1, ?_⟩
  have hcong : BB (φ i) (φ' k) = Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (ψ i) (ψ' k) v := by
    rw [hBa, (a1 i).2, (b1 k).2]
    exact Fm_congr hK (fun _ _ => rfl) (fun y hy => res01_of _ hy) (fun y hy => res01_of _ hy)
      fun _ _ => rfl
  rw [← hcong]
  exact hik

/-- **Lemma 4.12 for bounded inputs.** -/
theorem detect_bounded (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ {m : ℕ}, 2 ≤ m → ∀ {W : ℝ → ℝ → ℂ}, Admissible 0 1 m W →
      ∀ (σ : Equiv.Perm (Fin 4)) {R h u v : ℝ → ℂ}, R ∈ EE → h ∈ EE → u ∈ EE → v ∈ EE →
      N2 R ≤ ENNReal.ofReal m → (∀ y, ‖h y‖ ≤ m) → (∀ y, ‖u y‖ ≤ m) → (∀ y, ‖v y‖ ≤ m) →
      1 / (m : ℝ) ≤ ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v‖ →
      ∃ (Dd : ℕ) (φ : ℝ → ℂ), 1 ≤ Dd ∧ (Dd : ℝ) ≤ qp C (Real.log m) ∧ φ ∈ atoms g Dd ∧
        1 / (Dd : ℝ) ≤ ‖∫ y, R y * φ y‖ := by
  obtain ⟨C₀, Hs, As, hd⟩ := decomp hLSS hg
  obtain ⟨K₀, Cm, Cf, hpair⟩ := pair_detect hg
  have hK1r : (1 : ℝ) ≤ K1 := by exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ K1)
  have hK2r : (1 : ℝ) ≤ K2 := by linarith [K2_ge.2]
  have hmr : ∀ {m : ℕ}, 2 ≤ m → (1 : ℝ) ≤ m := fun {m} hm => by
    exact_mod_cast (by omega : 1 ≤ m)
  -- the constants as functions of `m`
  set t₁ : ℕ → ℝ := fun m => K2 * (m : ℝ) ^ 6 * 1 with ht₁
  have t1' : ∀ m, 2 ≤ m → 1 ≤ t₁ m := fun m hm => by
    show (1 : ℝ) ≤ K2 * (m : ℝ) ^ 6 * 1
    rw [mul_one]
    exact one_le_mul_of_one_le_of_one_le hK2r (one_le_pow₀ (hmr hm))
  have q6 : QF fun m => (K2 : ℝ) * (m : ℝ) ^ 6 := (qf_const (Nat.cast_nonneg K2)).mul (qf_m.pow 6)
  have qt₁ : QF t₁ := q6.mul (qf_const zero_le_one)
  have hsq : ∀ {f : ℕ → ℝ}, (∀ m, 2 ≤ m → 1 ≤ f m) → ∀ m, 2 ≤ m → 1 ≤ f m ^ 2 := fun hf m hm =>
    one_le_pow₀ (hf m hm)
  have qH₁ : QF fun m => ((Hs (t₁ m) : ℕ) : ℝ) := ((qt₁.pow 2).comp (hsq t1') C₀).of_le
    (fun m _ => Nat.cast_nonneg _) fun m hm => (hd _ (t1' m hm)).2.1
  have qAs₁ : QF fun m => As (t₁ m) := ((qf_const zero_le_two).mul ((qt₁.pow 2).comp (hsq t1') C₀)).of_le
    (fun m hm => (hd _ (t1' m hm)).2.2.1) fun m hm => (hd _ (t1' m hm)).2.2.2.1
  set A₁ : ℕ → ℝ := fun m => m * (As (t₁ m) + 1) with hA₁
  have qA₁ : QF A₁ := qf_m.mul (qAs₁.add (qf_const zero_le_one))
  have a1' : ∀ m, 2 ≤ m → 1 ≤ A₁ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (hmr hm) (by linarith [qAs₁.nn m hm])
  set t₂ : ℕ → ℝ := fun m => K2 * (m : ℝ) ^ 6 * A₁ m with ht₂
  have qt₂ : QF t₂ := q6.mul qA₁
  have t2' : ∀ m, 2 ≤ m → 1 ≤ t₂ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK2r (one_le_pow₀ (hmr hm)))
      (a1' m hm)
  have qH₂ : QF fun m => ((Hs (t₂ m) : ℕ) : ℝ) := ((qt₂.pow 2).comp (hsq t2') C₀).of_le
    (fun m _ => Nat.cast_nonneg _) fun m hm => (hd _ (t2' m hm)).2.1
  have qAs₂ : QF fun m => As (t₂ m) := ((qf_const zero_le_two).mul ((qt₂.pow 2).comp (hsq t2') C₀)).of_le
    (fun m hm => (hd _ (t2' m hm)).2.2.1) fun m hm => (hd _ (t2' m hm)).2.2.2.1
  set A₂ : ℕ → ℝ := fun m => m * (As (t₂ m) + 1) with hA₂
  have qA₂ : QF A₂ := qf_m.mul (qAs₂.add (qf_const zero_le_one))
  have a2' : ∀ m, 2 ≤ m → 1 ≤ A₂ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (hmr hm) (by linarith [qAs₂.nn m hm])
  -- `1/δ₀`
  set i₀ : ℕ → ℝ := fun m => 4 * A₁ m * A₂ m * m with hi₀
  have qi₀ : QF i₀ := (((qf_const (by norm_num : (0 : ℝ) ≤ 4)).mul qA₁).mul qA₂).mul qf_m
  have i0' : ∀ m, 2 ≤ m → 1 ≤ i₀ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (a1' m hm)) (a2' m hm)) (hmr hm)
  set H₃ : ℕ → ℕ := fun m => Hs (t₁ m) + Hs (t₂ m) with hH₃
  have qH₃ : QF fun m => ((H₃ m : ℕ) : ℝ) := (qH₁.add qH₂).of_le (fun m _ => Nat.cast_nonneg _)
    fun m _ => le_of_eq (Nat.cast_add _ _)
  have h3' : ∀ m, 2 ≤ m → (1 : ℝ) ≤ ((H₃ m : ℕ) : ℝ) := fun m hm => by
    have h1 := (hd _ (t1' m hm)).1
    exact_mod_cast (by show 1 ≤ Hs (t₁ m) + Hs (t₂ m); omega : 1 ≤ H₃ m)
  set q : ℕ → ℝ := fun m => qp Cm (Real.log ((H₃ m : ℕ) : ℝ)) with hq
  have qq : QF q := qH₃.comp h3' Cm
  have q1' : ∀ m, 2 ≤ m → 1 ≤ q m := fun m hm => one_le_qp Cm (Real.log_nonneg (h3' m hm))
  set y₁ : ℕ → ℝ := fun m => 12 * q m ^ 2 * (m : ℝ) ^ 3 * i₀ m with hy₁
  have qy₁ : QF y₁ := (((qf_const (by norm_num : (0 : ℝ) ≤ 12)).mul (qq.pow 2)).mul
    (qf_m.pow 3)).mul qi₀
  have y1' : ∀ m, 2 ≤ m → 1 ≤ y₁ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (q1' m hm)))
        (one_le_pow₀ (hmr hm))) (i0' m hm)
  set f₄ : ℕ → ℝ := fun m => 4 * (qp Cf (Real.log ((H₃ m : ℕ) : ℝ)) * (2 * y₁ m)) ^ 2 + m + LZ with hf₄
  have qf₄ : QF f₄ := (((qf_const (by norm_num : (0 : ℝ) ≤ 4)).mul
    (((qH₃.comp h3' Cf).mul ((qf_const zero_le_two).mul qy₁)).pow 2)).add qf_m).add
      (qf_const (Nat.cast_nonneg LZ))
  set H₄ : ℕ → ℕ := fun m => ⌈f₄ m⌉₊ + 1 with hH₄
  have qH₄ : QF fun m => ((H₄ m : ℕ) : ℝ) := (qf₄.add (qf_const zero_le_two)).of_le
    (fun m _ => Nat.cast_nonneg _) fun m hm => by
      show ((⌈f₄ m⌉₊ + 1 : ℕ) : ℝ) ≤ f₄ m + 2
      have h1 := (Nat.ceil_lt_add_one (qf₄.nn m hm)).le
      push_cast
      linarith
  have h4' : ∀ m, 2 ≤ m → (1 : ℝ) ≤ ((H₄ m : ℕ) : ℝ) := fun m _ => by
    exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ H₄ m)
  -- `1/η`
  set iη : ℕ → ℝ := fun m => 8 * q m ^ 2 * i₀ m with hiη
  have qiη : QF iη := ((qf_const (by norm_num : (0 : ℝ) ≤ 8)).mul (qq.pow 2)).mul qi₀
  have iη' : ∀ m, 2 ≤ m → 1 ≤ iη m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (q1' m hm))) (i0' m hm)
  set z₁ : ℕ → ℝ := fun m => K1 * (m : ℝ) ^ 3 * iη m with hz₁
  have qz₁ : QF z₁ := ((qf_const (Nat.cast_nonneg K1)).mul (qf_m.pow 3)).mul qiη
  have z1' : ∀ m, 2 ≤ m → 1 ≤ z₁ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1r (one_le_pow₀ (hmr hm)))
      (iη' m hm)
  set z₂ : ℕ → ℝ := fun m => 4 * (m : ℝ) ^ 2 * iη m with hz₂
  have qz₂ : QF z₂ := ((qf_const (by norm_num : (0 : ℝ) ≤ 4)).mul (qf_m.pow 2)).mul qiη
  have z2' : ∀ m, 2 ≤ m → 1 ≤ z₂ m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (hmr hm))) (iη' m hm)
  set PP : ℕ → ℝ := fun m => ((H₄ m : ℕ) : ℝ) * z₁ m * z₂ m with hPP
  have qPP : QF PP := (qH₄.mul qz₁).mul qz₂
  have pp' : ∀ m, 2 ≤ m → 1 ≤ PP m := fun m hm =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h4' m hm) (z1' m hm)) (z2' m hm)
  set XB : ℕ → ℝ := fun m => qp K₀ (Real.log (PP m)) with hXB
  have qXB : QF XB := qPP.comp pp' K₀
  set fD : ℕ → ℝ := fun m => 4 * (XB m + 1) * m * iη m with hfD
  have qfD : QF fD := (((qf_const (by norm_num : (0 : ℝ) ≤ 4)).mul
    (qXB.add (qf_const zero_le_one))).mul qf_m).mul qiη
  obtain ⟨C, hC⟩ := ((qfD.add (qf_const zero_le_one)).add qH₄).bd
  refine ⟨C, ?_⟩
  -- the argument
  intro m hm W hW σ R h u v hR hh hu hv hR2 hhb hub hvb hlow
  have hm1 : 1 ≤ m := by omega
  have hmr' := hmr hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨φ₁, p1, φ₂, p2, hbig⟩ := to_pair (g := g) (Hs := Hs) (As := As)
    (fun t ht => ⟨(hd t ht).2.2.1, (hd t ht).2.2.2.2⟩) hm1 hW σ ⟨h, hh⟩ ⟨u, hu⟩ hR hv hR2 hhb hub
      hvb hlow (t₁ := t₁ m) (A₁ := A₁ m) (t₂ := t₂ m) (A₂ := A₂ m) rfl rfl rfl rfl
  have hi0 : 0 < i₀ m := by linarith [i0' m hm]
  have hδe : 1 / (m : ℝ) / (4 * A₁ m * A₂ m) = 1 / i₀ m := by
    show _ = 1 / (4 * A₁ m * A₂ m * m)
    rw [div_div, mul_comm]
  rw [hδe] at hbig
  have hδ1 : 1 / i₀ m ≤ 1 := by
    rw [div_le_one hi0]
    exact i0' m hm
  have hv2 : N2 v ≤ ENNReal.ofReal m := N2_bdd (EE_meas hv) hvb
  obtain ⟨n₀, hn1, hn2⟩ := exists_two_pow (y1' m hm)
  have hq0 : 0 < q m := by linarith [q1' m hm]
  obtain ⟨X, φ, r1, r2, r3⟩ := hpair (H₃ := H₃ m) (m := m) (n₀ := n₀) (H₄ := H₄ m) σ
    (atoms_mono (Nat.le_add_right _ _) p1) (atoms_mono (Nat.le_add_left _ _) p2) hW hm1 hR hv hR2 hv2
    (one_div_pos.2 hi0) hδ1 hbig (by
      refine le_trans (le_of_eq ?_) hn1
      show 12 * q m ^ 2 * (m : ℝ) ^ 3 / (1 / i₀ m) = 12 * q m ^ 2 * (m : ℝ) ^ 3 * i₀ m
      rw [div_div_eq_mul_div, div_one]) (by
      have h1 : f₄ m ≤ ((H₄ m : ℕ) : ℝ) := by
        show f₄ m ≤ ((⌈f₄ m⌉₊ + 1 : ℕ) : ℝ)
        have h2 := Nat.le_ceil (f₄ m)
        push_cast
        linarith
      refine le_trans ?_ h1
      show 4 * (qp Cf (Real.log ((H₃ m : ℕ) : ℝ)) * 2 ^ n₀) ^ 2 + (m : ℝ) + LZ ≤
        4 * (qp Cf (Real.log ((H₃ m : ℕ) : ℝ)) * (2 * y₁ m)) ^ 2 + m + LZ
      have h2 : qp Cf (Real.log ((H₃ m : ℕ) : ℝ)) * 2 ^ n₀ ≤
          qp Cf (Real.log ((H₃ m : ℕ) : ℝ)) * (2 * y₁ m) :=
        mul_le_mul_of_nonneg_left hn2 (qp_pos _ _).le
      have h3 := pow_le_pow_left₀ (mul_nonneg (qp_pos Cf (Real.log ((H₃ m : ℕ) : ℝ))).le
        (by positivity)) h2 2
      linarith)
  have hiη0 : 0 < iη m := by linarith [iη' m hm]
  have hηe : 1 / i₀ m / (8 * q m ^ 2) = 1 / iη m := by
    show _ = 1 / (8 * q m ^ 2 * i₀ m)
    rw [div_div, mul_comm (i₀ m)]
  have r2' : (X : ℝ) ≤ XB m := by
    refine r2.trans (le_of_eq ?_)
    show qp K₀ (Real.log ((H₄ m : ℕ) : ℝ) +
      Real.log (1 / (1 / i₀ m / (8 * q m ^ 2) / (K1 * (m : ℝ) ^ 3))) +
        Real.log (1 / (1 / i₀ m / (8 * q m ^ 2) / (4 * (m : ℝ) ^ 2)))) = qp K₀ (Real.log (PP m))
    have l1 : 1 / (1 / iη m / (K1 * (m : ℝ) ^ 3)) = z₁ m := by
      show _ = K1 * (m : ℝ) ^ 3 * iη m
      rw [div_div, one_div_one_div, mul_comm]
    have l2 : 1 / (1 / iη m / (4 * (m : ℝ) ^ 2)) = z₂ m := by
      show _ = 4 * (m : ℝ) ^ 2 * iη m
      rw [div_div, one_div_one_div, mul_comm]
    have n1 : ((H₄ m : ℕ) : ℝ) ≠ 0 := by linarith [h4' m hm]
    have n2 : z₁ m ≠ 0 := by linarith [z1' m hm]
    have n3 : z₂ m ≠ 0 := by linarith [z2' m hm]
    rw [hηe, l1, l2]
    show _ = qp K₀ (Real.log (((H₄ m : ℕ) : ℝ) * z₁ m * z₂ m))
    rw [Real.log_mul (mul_ne_zero n1 n2) n3, Real.log_mul n1 n2]
  have hXB0 : 0 ≤ XB m := (qp_pos _ _).le
  have hfD0 : 0 < fD m := by
    show 0 < 4 * (XB m + 1) * (m : ℝ) * iη m
    positivity
  refine ⟨⌈fD m⌉₊ + H₄ m, φ,
    Nat.le_trans (Nat.le_add_left 1 _ : 1 ≤ H₄ m) (Nat.le_add_left _ _), ?_, atoms_mono (Nat.le_add_left _ _) r1, ?_⟩
  · refine le_trans ?_ (hC m hm)
    have h1 := (Nat.ceil_lt_add_one hfD0.le).le
    show ((⌈fD m⌉₊ + H₄ m : ℕ) : ℝ) ≤ fD m + 1 + ((H₄ m : ℕ) : ℝ)
    rw [Nat.cast_add]
    linarith
  · refine le_trans ?_ r3
    show 1 / ((⌈fD m⌉₊ + H₄ m : ℕ) : ℝ) ≤ 1 / i₀ m / (8 * q m ^ 2) / (4 * (X + 1) * m)
    rw [hηe, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : iη m * (4 * ((X : ℝ) + 1) * m) ≤ fD m := by
      show _ ≤ 4 * (XB m + 1) * (m : ℝ) * iη m
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm0.le) hiη0.le
      linarith
    have h2 := Nat.le_ceil (fD m)
    have h3 : (0 : ℝ) ≤ ((H₄ m : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    linarith

end

end TrilinearHilbert.Manuscript.Detect

/-!
# Lemma 4.12 (local detection), pp. 27–29, from Theorem 4.7

* `HI_nrm` — `H_I` on `I = [a, a+r)` is `H` on `[0,1)` for the normalized kernel and inputs;
* `clip`, `tl` — an input clipped at height `B`, and its tail; `tl_N2`, `tl_N1` — the tail bounds;
* **`lemma_4_12`** — Lemma 4.12 with the paper's quantifiers: for `q > 2` and a kernel bound `D₀`
  there is `Cq` with `D ≤ exp(Cq (1 + log C₁ + log(1/δ))^C)`, where `C` does not depend on `q`, on
  `D₀` or on the inputs.

Clipping: `h` is clipped first, with the exponents `(2,2,2,2)`; then `u` and `v`, with exponents
`(2,∞,1,2)`, at a height that depends on the first one.  The paper clips all three at one height and
uses `(2,q,q',2)`; the outcome is the same.
-/

namespace TrilinearHilbert.Manuscript.Detect

open MeasureTheory Set VonNeumann Decomposition Chart Quasi Weyl
open scoped ENNReal

noncomputable section

/-! ### Normalizing the interval -/

/-- The normalized kernel. -/
def nW (a r : ℝ) (w : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := w (a + r * x) (r * t)

theorem nW_adm {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w) :
    Admissible 0 1 D (nW a r w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.normalize hr
  refine ⟨by exact_mod_cast h1.smooth, fun x t h0 j => ?_, h2, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [zero_add]
    exact h6 x t h0 j
  · rw [one_pow, one_mul]
    exact h3 p
  · rw [one_pow, one_mul]
    exact h4 p
  · rw [one_pow, one_mul]
    exact h5 p

theorem HI_nrm {a r : ℝ} (hr : 0 < r) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z = LocalForm.HI 1 (nW a r w) fun j => nrm a r (z j) := by
  set F : ℝ → ℝ → ℂ := fun x t => w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) with hF
  have e1 : ∀ x t, nW a r w x t * ∏ j : Fin 4, nrm a r (z j) (x + ((j : ℕ) : ℝ) * t) =
      F (a + r * x) (r * t) := by
    intro x t
    show w (a + r * x) (r * t) * ∏ j : Fin 4, z j (a + r * (x + ((j : ℕ) : ℝ) * t)) =
      w (a + r * x) (r * t) * ∏ j : Fin 4, z j (a + r * x + ((j : ℕ) : ℝ) * (r * t))
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  have e2 : ∀ x, ∫ t, F (a + r * x) (r * t) = (r⁻¹ : ℝ) • ∫ t, F (a + r * x) t := by
    intro x
    rw [Measure.integral_comp_mul_left (fun t => F (a + r * x) t) r, abs_of_pos (inv_pos.2 hr)]
  have e3 : ∫ x, ∫ t, F (a + r * x) t = (r⁻¹ : ℝ) • ∫ x, ∫ t, F x t := by
    rw [Measure.integral_comp_mul_left (fun x => ∫ t, F (a + x) t) r, abs_of_pos (inv_pos.2 hr),
      integral_add_left_eq_self (fun x => ∫ t, F x t) a]
  have e4 : ∫ x, ∫ t, nW a r w x t * ∏ j : Fin 4, nrm a r (z j) (x + ((j : ℕ) : ℝ) * t) =
      (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, F x t := by
    calc _ = ∫ x, ∫ t, F (a + r * x) (r * t) :=
          integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => e1 x t))
      _ = ∫ x, (r⁻¹ : ℝ) • ∫ t, F (a + r * x) t := integral_congr_ae (ae_of_all _ e2)
      _ = (r⁻¹ : ℝ) • ∫ x, ∫ t, F (a + r * x) t := integral_smul _ _
      _ = _ := by
          rw [e3, smul_smul, Complex.real_smul]
          congr 2
          rw [pow_two, mul_inv]
  unfold LocalForm.HI
  rw [e4, one_pow, inv_one, Complex.ofReal_one, one_mul]

/-! ### Clipping -/

/-- `f 1{|f| ≤ B}` and `f 1{|f| > B}`. -/
def clip (B : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ := if ‖f y‖ ≤ B then f y else 0
def tl (B : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ := if ‖f y‖ ≤ B then 0 else f y

theorem clip_add (B : ℝ) (f : ℝ → ℂ) : f = clip B f + tl B f := by
  funext y
  show f y = clip B f y + tl B f y
  unfold clip tl
  split_ifs
  · rw [add_zero]
  · rw [zero_add]

theorem clip_measurable {B : ℝ} {f : ℝ → ℂ} (hf : Measurable f) : Measurable (clip B f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

theorem tl_measurable {B : ℝ} {f : ℝ → ℂ} (hf : Measurable f) : Measurable (tl B f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) measurable_const hf

theorem clip_le {B : ℝ} (hB : 0 ≤ B) (f : ℝ → ℂ) (y : ℝ) : ‖clip B f y‖ ≤ B := by
  unfold clip
  split_ifs with h
  · exact h
  · rw [norm_zero]
    exact hB

theorem clip_le_self (B : ℝ) (f : ℝ → ℂ) (y : ℝ) : ‖clip B f y‖ₑ ≤ ‖f y‖ₑ := by
  unfold clip
  split_ifs
  · exact le_rfl
  · rw [enorm_zero]
    exact zero_le

theorem tl_le_self (B : ℝ) (f : ℝ → ℂ) (y : ℝ) : ‖tl B f y‖ₑ ≤ ‖f y‖ₑ := by
  unfold tl
  split_ifs
  · rw [enorm_zero]
    exact zero_le
  · exact le_rfl

theorem N2_mono {f h : ℝ → ℂ} (hle : ∀ y, ‖f y‖ₑ ≤ ‖h y‖ₑ) : N2 f ≤ N2 h := by
  unfold N2 e2
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ (by norm_num))
    (by norm_num)
  show ind f y ≤ ind h y
  unfold ind
  exact indicator_le_indicator (hle y)

theorem EE_of_le {f h : ℝ → ℂ} (hh : h ∈ EE) (mf : Measurable f) (hle : ∀ y, ‖f y‖ₑ ≤ ‖h y‖ₑ) :
    f ∈ EE := by
  refine EE_iff.2 ⟨mf, fun x hx => ?_, memLp_iff.2 ?_⟩
  · have h1 := hle x
    rw [EE_van hh x hx, enorm_zero] at h1
    exact enorm_eq_zero.1 (le_antisymm h1 zero_le)
  · rw [← N2_eq mf]
    exact (N2_mono hle).trans_lt (EE_fin hh)

/-- **The `L¹` tail** of an `L²` function. -/
theorem tl_N1 {f : ℝ → ℂ} (hf : Measurable f) (h2 : N2 f ≤ 1) {B : ℝ} (hB : 0 < B) :
    N1 (tl B f) ≤ ENNReal.ofReal (1 / B) := by
  have hint : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν0 ≤ 1 := by
    rw [N2_eq hf, Cube.eLp2 ν0 hf] at h2
    have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
    rw [half_sq, ENNReal.one_rpow] at h3
    exact h3
  have hpt : ∀ y, ‖tl B f y‖ₑ ≤ ENNReal.ofReal (1 / B) * ‖f y‖ₑ ^ (2 : ℝ) := by
    intro y
    unfold tl
    split_ifs with h
    · rw [enorm_zero]
      exact zero_le
    · have h1 : B < ‖f y‖ := not_le.1 h
      rw [ofR, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (one_div_pos.2 hB).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, one_div_mul_eq_div, le_div_iff₀ hB, pow_two]
      exact mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
  rw [N1_eq]
  calc ∫⁻ y, ‖tl B f y‖ₑ ∂ν0 ≤ ∫⁻ y, ENNReal.ofReal (1 / B) * ‖f y‖ₑ ^ (2 : ℝ) ∂ν0 :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / B) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν0 :=
        lintegral_const_mul _ (hf.enorm.pow_const _)
    _ ≤ ENNReal.ofReal (1 / B) * 1 := mul_le_mul' le_rfl hint
    _ = _ := mul_one _

/-- **The `L²` tail** of an `L^q` function, `q > 2`. -/
theorem tl_N2 {f : ℝ → ℂ} (hf : Measurable f) {q : ℝ} (hq : 2 < q)
    (hint : ∫⁻ y, ‖f y‖ₑ ^ q ∂ν0 ≤ 1) {B : ℝ} (hB : 0 < B) :
    N2 (tl B f) ≤ ENNReal.ofReal (B ^ ((2 - q) / 2)) := by
  have hpt : ∀ y, ‖tl B f y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ (2 - q)) * ‖f y‖ₑ ^ q := by
    intro y
    unfold tl
    split_ifs with h
    · rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
    · have h1 : B < ‖f y‖ := not_le.1 h
      have h0 : 0 < ‖f y‖ := hB.trans h1
      rw [ofR, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖f y‖ ^ (2 : ℝ) = ‖f y‖ ^ (2 - q) * ‖f y‖ ^ q := by
            rw [← Real.rpow_add h0, sub_add_cancel]
        _ ≤ B ^ (2 - q) * ‖f y‖ ^ q := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hB h1.le (by linarith)) (Real.rpow_nonneg h0.le _)
  rw [N2_eq (tl_measurable hf), Cube.eLp2 ν0 (tl_measurable hf)]
  have h3 : ∫⁻ y, Cube.sq2 (tl B f) y ∂ν0 ≤ ENNReal.ofReal (B ^ (2 - q)) := by
    calc ∫⁻ y, Cube.sq2 (tl B f) y ∂ν0
        ≤ ∫⁻ y, ENNReal.ofReal (B ^ (2 - q)) * ‖f y‖ₑ ^ q ∂ν0 := lintegral_mono hpt
      _ = ENNReal.ofReal (B ^ (2 - q)) * ∫⁻ y, ‖f y‖ₑ ^ q ∂ν0 :=
          lintegral_const_mul _ (hf.enorm.pow_const _)
      _ ≤ ENNReal.ofReal (B ^ (2 - q)) * 1 := mul_le_mul' le_rfl hint
      _ = _ := mul_one _
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB.le _) (by norm_num), ← Real.rpow_mul hB.le]
  congr 2
  ring

/-! ### The clipped form -/

/-- **Clipping.**  With `Y = 12 D₀ C₁/δ`, the inputs may be clipped at `B₁ = Y^{2/(q−2)}` and
`B₂ = Y B₁` with total loss at most `δ/4`. -/
theorem clip_form {D₀ : ℝ} (hD : 1 ≤ D₀) {W : ℝ → ℝ → ℂ} (hW : Admissible 0 1 D₀ W)
    (σ : Equiv.Perm (Fin 4)) {R h u v : ℝ → ℂ} (hR : R ∈ EE) (hh : h ∈ EE) (hu : u ∈ EE)
    (hv : v ∈ EE) {C₁ q δ : ℝ} (hC : 1 ≤ C₁) (hq : 2 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR2 : N2 R ≤ ENNReal.ofReal C₁) (hhq : ∫⁻ y, ‖h y‖ₑ ^ q ∂ν0 ≤ 1) (hu2 : N2 u ≤ 1)
    (hv2 : N2 v ≤ 1) (hbig : δ < ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v‖) {Y B₁ B₂ : ℝ}
    (hY : Y = 12 * D₀ * C₁ / δ) (hB₁ : B₁ = Y ^ (2 / (q - 2))) (hB₂ : B₂ = Y * B₁) :
    3 * δ / 4 ≤ ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) (clip B₂ v)‖ := by
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hδ, one_mul]
    have h1 := one_le_mul_of_one_le_of_one_le hD hC
    linarith
  have hY0 : 0 < Y := by linarith
  have hB1 : 0 < B₁ := by
    rw [hB₁]
    exact Real.rpow_pos_of_pos hY0 _
  have hB2 : 0 < B₂ := by
    rw [hB₂]
    exact mul_pos hY0 hB1
  have hD0 : 0 ≤ D₀ := by linarith
  have hC0 : 0 ≤ C₁ := by linarith
  have hYD : D₀ * C₁ / Y = δ / 12 := by
    have h1 : D₀ ≠ 0 := by linarith
    have h2 : C₁ ≠ 0 := by linarith
    have h3 := hδ.ne'
    rw [hY]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hK := ker_of hW
  have had : σ 0 ≠ σ 3 := slots_ne σ (by decide : (0 : Fin 4) ≠ 3)
  have hbc : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  have n02 := slots_ne σ (by decide : (0 : Fin 4) ≠ 2)
  have n32 := slots_ne σ (by decide : (3 : Fin 4) ≠ 2)
  have n23 := slots_ne σ (by decide : (2 : Fin 4) ≠ 3)
  have mR := EE_meas hR
  have mh := EE_meas hh
  have mu := EE_meas hu
  have mv := EE_meas hv
  -- the clipped inputs
  have h1E : clip B₁ h ∈ EE := EE_of_le hh (clip_measurable mh) (clip_le_self _ _)
  have h2E : tl B₁ h ∈ EE := EE_of_le hh (tl_measurable mh) (tl_le_self _ _)
  have u1E : clip B₂ u ∈ EE := EE_of_le hu (clip_measurable mu) (clip_le_self _ _)
  have u2E : tl B₂ u ∈ EE := EE_of_le hu (tl_measurable mu) (tl_le_self _ _)
  have v1E : clip B₂ v ∈ EE := EE_of_le hv (clip_measurable mv) (clip_le_self _ _)
  have v2E : tl B₂ v ∈ EE := EE_of_le hv (tl_measurable mv) (tl_le_self _ _)
  -- the tail of `h`
  have E1 : ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (tl B₁ h) u v‖ ≤ δ / 12 := by
    have hexp : B₁ ^ ((2 - q) / 2) = 1 / Y := by
      rw [hB₁, ← Real.rpow_mul hY0.le]
      have h1 : 2 / (q - 2) * ((2 - q) / 2) = -1 := by
        have h2 : q - 2 ≠ 0 := by linarith
        rw [show (2 - q) = -(q - 2) by ring]
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [h1, Real.rpow_neg_one, one_div]
    refine toR (by positivity) ((Fm_le _ _ _ _ _ _ _ _ _).trans
      ((G22 hK had hbc mR (tl_measurable mh) mu mv).trans ?_))
    calc _ ≤ ENNReal.ofReal D₀ * ((ENNReal.ofReal C₁ * 1) * (ENNReal.ofReal (1 / Y) * 1)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hR2 hv2) (mul_le_mul' (by
            rw [← hexp]
            exact tl_N2 mh hq hhq hB1) hu2))
      _ = ENNReal.ofReal (D₀ * (C₁ * (1 / Y))) := by
          rw [mul_one, mul_one, ENNReal.ofReal_mul hD0, ENNReal.ofReal_mul hC0]
      _ = _ := by
          congr 1
          rw [← hYD]
          ring
  have hnum : D₀ * B₁ * (C₁ * (1 / B₂)) = δ / 12 := by
    rw [← hYD, hB₂]
    have h1 := hB1.ne'
    have h2 := hY0.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hcl : ∀ y, ‖clip B₁ h y‖ₑ ≤ ENNReal.ofReal B₁ := fun y => by
    rw [ofR]
    exact ENNReal.ofReal_le_ofReal (clip_le hB1.le h y)
  have htot : ENNReal.ofReal D₀ * ENNReal.ofReal B₁ * (ENNReal.ofReal C₁ * 1 *
      ENNReal.ofReal (1 / B₂)) = ENNReal.ofReal (δ / 12) := by
    rw [mul_one, ← hnum, ENNReal.ofReal_mul (mul_nonneg hD0 hB1.le), ENNReal.ofReal_mul hD0,
      ENNReal.ofReal_mul hC0]
  -- the tail of `u`
  have E2 : ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (tl B₂ u) v‖ ≤ δ / 12 := by
    refine toR (by positivity) ((Gu hK n02 n32 mR (tl_measurable mu) mv hcl).trans ?_)
    rw [← htot]
    exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hR2 hv2) (tl_N1 mu hu2 hB2))
  -- the tail of `v`
  have E3 : ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) (tl B₂ v)‖ ≤ δ / 12 := by
    refine toR (by positivity) ((Gv hK had n23 mR (clip_measurable mu) (tl_measurable mv) hcl).trans ?_)
    rw [← htot]
    exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hR2 ((N2_mono (clip_le_self _ _)).trans hu2))
      (tl_N1 mv hv2 hB2))
  -- additivity
  have hM : ENNReal.ofReal D₀ < ⊤ := ENNReal.ofReal_lt_top
  have L1 : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) u v +
        Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (tl B₁ h) u v := by
    have k := (Bl hK hM had hbc hR hv).map_add₂ ⟨clip B₁ h, h1E⟩ ⟨tl B₁ h, h2E⟩ ⟨u, hu⟩
    have k' : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h + tl B₁ h) u v =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) u v +
        Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (tl B₁ h) u v := k
    rwa [← clip_add] at k'
  have L2 : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) u v =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) v +
        Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (tl B₂ u) v := by
    have k := map_add (Bl hK hM had hbc hR hv ⟨clip B₁ h, h1E⟩) ⟨clip B₂ u, u1E⟩ ⟨tl B₂ u, u2E⟩
    have k' : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u + tl B₂ u) v =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) v +
        Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (tl B₂ u) v := k
    rwa [← clip_add] at k'
  have L3 : Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) v =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) (clip B₂ v) +
        Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) (tl B₂ v) := by
    unfold Fm
    rw [← integral_add (Gf_integrable hK hM had hbc hR h1E u1E v1E)
      (Gf_integrable hK hM had hbc hR h1E u1E v2E)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have k : v (yy (σ 3) p) = clip B₂ v (yy (σ 3) p) + tl B₂ v (yy (σ 3) p) :=
      congrFun (clip_add B₂ v) _
    show W p.1 p.2 * (R (yy (σ 0) p) * clip B₁ h (yy (σ 1) p) * clip B₂ u (yy (σ 2) p) *
        v (yy (σ 3) p)) =
      W p.1 p.2 * (R (yy (σ 0) p) * clip B₁ h (yy (σ 1) p) * clip B₂ u (yy (σ 2) p) *
        clip B₂ v (yy (σ 3) p)) +
      W p.1 p.2 * (R (yy (σ 0) p) * clip B₁ h (yy (σ 1) p) * clip B₂ u (yy (σ 2) p) *
        tl B₂ v (yy (σ 3) p))
    rw [k]
    ring
  have hN : ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R h u v‖ ≤
      ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) W R (clip B₁ h) (clip B₂ u) (clip B₂ v)‖ + δ / 12 + δ / 12 +
        δ / 12 := by
    rw [L1, L2, L3]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl E3)) E2)) E1)
  linarith

/-! ### The size of the common bound -/

/-- For `L = 1 + log C₁ + log(1/δ)`, all heights are at most `exp(k L)` with `k` depending only on
`q` and `D₀`. -/
theorem height_bound {D₀ q : ℝ} (hD : 1 ≤ D₀) (hq : 2 < q) : ∃ k : ℝ, 0 ≤ k ∧ ∀ {C₁ δ Y B₁ B₂ : ℝ},
    1 ≤ C₁ → 0 < δ → δ ≤ 1 → Y = 12 * D₀ * C₁ / δ → B₁ = Y ^ (2 / (q - 2)) → B₂ = Y * B₁ →
      D₀ + C₁ + B₁ + B₂ + 2 / δ + 3 ≤ Real.exp (k * (1 + Real.log C₁ + Real.log (1 / δ))) := by
  set l := Real.log (12 * D₀) with hl
  have h12 : (1 : ℝ) ≤ 12 * D₀ := by linarith
  have hl0 : 0 ≤ l := Real.log_nonneg h12
  set p := 2 / (q - 2) with hp
  have hp0 : 0 ≤ p := (div_pos two_pos (by linarith)).le
  set k₀ := (l + 1) * (p + 1) with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  refine ⟨k₀ + 3, by linarith, ?_⟩
  intro C₁ δ Y B₁ B₂ hC hδ hδ1 hY hB₁ hB₂
  set L := 1 + Real.log C₁ + Real.log (1 / δ) with hL
  have hlC : 0 ≤ Real.log C₁ := Real.log_nonneg hC
  have hlδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hL1 : 1 ≤ L := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hδi : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).2 hδ1
  -- `Y ≤ exp((l+1)L)`
  have hYe : Y = Real.exp (l + Real.log C₁ + Real.log (1 / δ)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith), Real.exp_log hC0,
      Real.exp_log (one_div_pos.2 hδ), hY]
    ring
  have hexp : l + Real.log C₁ + Real.log (1 / δ) ≤ (l + 1) * L := by
    rw [hL]
    nlinarith [mul_nonneg hl0 hlC, mul_nonneg hl0 hlδ]
  have hYb : Y ≤ Real.exp ((l + 1) * L) := by
    rw [hYe]
    exact Real.exp_le_exp.2 hexp
  have hY0 : 0 < Y := by
    rw [hYe]
    exact Real.exp_pos _
  have hB1b : B₁ ≤ Real.exp ((l + 1) * L * p) := by
    rw [hB₁, Real.exp_mul]
    exact Real.rpow_le_rpow hY0.le hYb hp0
  have hB10 : 0 < B₁ := by
    rw [hB₁]
    exact Real.rpow_pos_of_pos hY0 _
  set E := Real.exp (k₀ * L) with hE
  have hmid : 0 ≤ (l + 1) * L := by positivity
  have hmidp : 0 ≤ (l + 1) * L * p := by positivity
  have ek : k₀ * L = (l + 1) * L + (l + 1) * L * p := by
    rw [hk₀]
    ring
  have b1 : Y ≤ E := hYb.trans (Real.exp_le_exp.2 (by linarith))
  have b2 : B₁ ≤ E := hB1b.trans (Real.exp_le_exp.2 (by linarith))
  have b3 : B₂ ≤ E := by
    rw [hB₂, hE, ek, Real.exp_add]
    exact mul_le_mul hYb hB1b hB10.le (Real.exp_pos _).le
  -- the remaining terms are at most `Y`
  have hYval : Y = 12 * (D₀ * C₁ * (1 / δ)) := by
    rw [hY]
    ring
  have m1 : 1 ≤ D₀ * C₁ := one_le_mul_of_one_le_of_one_le hD hC
  have m2 : D₀ * C₁ ≤ D₀ * C₁ * (1 / δ) := le_mul_of_one_le_right (by linarith) hδi
  have m3 : D₀ ≤ D₀ * C₁ := le_mul_of_one_le_right (by linarith) hC
  have m4 : C₁ ≤ D₀ * C₁ := le_mul_of_one_le_left hC0.le hD
  have m5 : 1 / δ ≤ D₀ * C₁ * (1 / δ) := le_mul_of_one_le_left (by linarith) m1
  have m6 : 2 / δ = 2 * (1 / δ) := by ring
  have hsum : D₀ + C₁ + B₁ + B₂ + 2 / δ + 3 ≤ 3 * E := by
    rw [m6]
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp (3 * L) := by
    have h4 := Real.add_one_le_exp (3 * L)
    linarith
  calc _ ≤ 3 * E := hsum
    _ ≤ Real.exp (3 * L) * E := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((k₀ + 3) * L) := by
        rw [hE, ← Real.exp_add]
        congr 1
        ring

/-! ### The theorem -/

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

theorem lq_int {h : ℝ → ℂ} (mh : Measurable h) {q : ℝ} (hq : 2 < q)
    (hhq : eLpNorm h (ENNReal.ofReal q) ν0 ≤ 1) : ∫⁻ y, ‖h y‖ₑ ^ q ∂ν0 ≤ 1 := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    mh.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hhq
  have h3 := ENNReal.rpow_le_rpow hhq hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h3

/-- **Lemma 4.12 (Local detection)**, from Theorem 4.7.  The exponent `C` is absolute (it depends
only on the Gevrey order `g`); `Cq` depends on `q` and on the kernel bound `D₀`. -/
theorem lemma_4_12 (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ (q D₀ : ℝ), 2 < q → 1 ≤ D₀ → ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ {a r : ℝ}, 0 < r → ∀ {w : ℝ → ℝ → ℂ}, Admissible a r D₀ w →
      ∀ (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ), (∀ j, Measurable (z j)) →
      ∀ {C₁ δ : ℝ}, 1 ≤ C₁ → 0 < δ → δ ≤ 1 →
      eLpNorm (nrm a r (z (σ 0))) 2 ν0 ≤ ENNReal.ofReal C₁ →
      eLpNorm (nrm a r (z (σ 1))) (ENNReal.ofReal q) ν0 ≤ 1 →
      eLpNorm (nrm a r (z (σ 2))) 2 ν0 ≤ 1 → eLpNorm (nrm a r (z (σ 3))) 2 ν0 ≤ 1 →
      δ < ‖LocalForm.HI r w z‖ →
      ∃ (Dd : ℕ) (φ : ℝ → ℂ), 1 ≤ Dd ∧
        (Dd : ℝ) ≤ Real.exp (Cq * (1 + Real.log C₁ + Real.log (1 / δ)) ^ C) ∧ φ ∈ atoms g Dd ∧
        1 / (Dd : ℝ) ≤ ‖∫ y in (0 : ℝ)..1, nrm a r (z (σ 0)) y * φ y‖ := by
  obtain ⟨C, hdet⟩ := detect_bounded hLSS hg
  refine ⟨C, fun q D₀ hq hD => ?_⟩
  obtain ⟨k, hk0, hk⟩ := height_bound hD hq
  refine ⟨C * (1 + k) ^ C, by positivity, ?_⟩
  intro a r hr w hw σ z hz C₁ δ hC hδ hδ1 hR2 hhq hu2 hv2 hbig
  -- normalized inputs, restricted to `[0,1)`
  have hW := nW_adm hr hw
  have hK := ker_of hW
  have mn : ∀ j, Measurable (nrm a r (z j)) := fun j =>
    (hz j).comp (measurable_const.add (measurable_const.mul measurable_id))
  set R := res01 (nrm a r (z (σ 0))) with hRd
  set h := res01 (nrm a r (z (σ 1))) with hhd
  set u := res01 (nrm a r (z (σ 2))) with hud
  set v := res01 (nrm a r (z (σ 3))) with hvd
  have nR : N2 R ≤ ENNReal.ofReal C₁ := by
    rw [hRd, N2_res01, N2_eq (mn _)]
    exact hR2
  have nu : N2 u ≤ 1 := by
    rw [hud, N2_res01, N2_eq (mn _)]
    exact hu2
  have nv : N2 v ≤ 1 := by
    rw [hvd, N2_res01, N2_eq (mn _)]
    exact hv2
  have mem : ∀ j, N2 (nrm a r (z j)) < ⊤ → res01 (nrm a r (z j)) ∈ EE := fun j hj =>
    res01_mem (mn j) hj
  have hRE : R ∈ EE := mem _ (by
    rw [N2_eq (mn _)]
    exact hR2.trans_lt ENNReal.ofReal_lt_top)
  have huE : u ∈ EE := mem _ (by
    rw [N2_eq (mn _)]
    exact hu2.trans_lt ENNReal.one_lt_top)
  have hvE : v ∈ EE := mem _ (by
    rw [N2_eq (mn _)]
    exact hv2.trans_lt ENNReal.one_lt_top)
  have hhE : h ∈ EE := mem _ (by
    rw [N2_eq (mn _)]
    refine lt_of_le_of_lt (eLpNorm_le_eLpNorm_of_exponent_le ?_) (hhq.trans_lt ENNReal.one_lt_top)
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hq.le)
  have hhq' : ∫⁻ y, ‖h y‖ₑ ^ q ∂ν0 ≤ 1 := by
    refine le_trans (lintegral_mono fun y => ?_) (lq_int (mn (σ 1)) hq hhq)
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [hhd]
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [res01_of _ hy]
    · unfold res01
      rw [indicator_of_notMem hy, enorm_zero]
      exact zero_le
  -- the form
  have hform : LocalForm.HI r w z = Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) R h u v := by
    rw [HI_nrm (a := a) hr]
    have hcong : ∀ p, Gf (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) (nrm a r (z (σ 0)))
        (nrm a r (z (σ 1))) (nrm a r (z (σ 2))) (nrm a r (z (σ 3))) p =
          Gf (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) R h u v p := by
      intro p
      unfold Gf
      by_cases h0 : nW a r w p.1 p.2 = 0
      · rw [h0, zero_mul, zero_mul]
      · have hs := hK.supp _ _ h0
        have q0 : R (yy (σ 0) p) = nrm a r (z (σ 0)) (yy (σ 0) p) := res01_of _ (hs _)
        have q1 : h (yy (σ 1) p) = nrm a r (z (σ 1)) (yy (σ 1) p) := res01_of _ (hs _)
        have q2 : u (yy (σ 2) p) = nrm a r (z (σ 2)) (yy (σ 2) p) := res01_of _ (hs _)
        have q3 : v (yy (σ 3) p) = nrm a r (z (σ 3)) (yy (σ 3) p) := res01_of _ (hs _)
        rw [q0, q1, q2, q3]
    have hi := Gf_integrable hK ENNReal.ofReal_lt_top
      (slots_ne σ (by decide : (0 : Fin 4) ≠ 3)) (slots_ne σ (by decide : (1 : Fin 4) ≠ 2))
        hRE hhE huE hvE
    have hi' := hi.congr (ae_of_all _ fun p => (hcong p).symm)
    rw [HI_eq_Fm σ (fun j => nrm a r (z j)) hi']
    exact integral_congr_ae (ae_of_all _ hcong)
  rw [hform] at hbig
  -- clipping
  set Y := 12 * D₀ * C₁ / δ with hY
  set B₁ := Y ^ (2 / (q - 2)) with hB₁
  set B₂ := Y * B₁ with hB₂
  have hcl := clip_form hD hW σ hRE hhE huE hvE hC hq hδ hδ1 nR hhq' nu nv hbig hY hB₁ hB₂
  have hY0 : 0 < Y := by positivity
  have hB10 : 0 < B₁ := Real.rpow_pos_of_pos hY0 _
  have hB20 : 0 < B₂ := mul_pos hY0 hB10
  set S := D₀ + C₁ + B₁ + B₂ + 2 / δ with hS
  have hδ2 : 0 < 2 / δ := by positivity
  have hS0 : 0 < S := by
    rw [hS]
    linarith
  set m : ℕ := ⌈S⌉₊ + 2 with hm
  have hmS : S + 2 ≤ m := by
    rw [hm]
    push_cast
    linarith [Nat.le_ceil S]
  have hmU : (m : ℝ) ≤ S + 3 := by
    rw [hm]
    push_cast
    linarith [(Nat.ceil_lt_add_one hS0.le).le]
  have hm0 : (0 : ℝ) < m := by linarith
  have hlow : 1 / (m : ℝ) ≤ ‖Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) R (clip B₁ h) (clip B₂ u)
      (clip B₂ v)‖ := by
    refine le_trans ?_ hcl
    have h1 : 2 / δ ≤ m := by linarith
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hm0]
    linarith
  obtain ⟨Dd, φ, d1, d2, d3, d4⟩ := hdet (Nat.le_add_left 2 _ : 2 ≤ m)
    (adm_mono (by linarith) hW) σ hRE (EE_of_le hhE (clip_measurable (EE_meas hhE)) (clip_le_self _ _))
    (EE_of_le huE (clip_measurable (EE_meas huE)) (clip_le_self _ _))
    (EE_of_le hvE (clip_measurable (EE_meas hvE)) (clip_le_self _ _))
    (nR.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun y => (clip_le hB10.le h y).trans (by linarith))
    (fun y => (clip_le hB20.le u y).trans (by linarith))
    (fun y => (clip_le hB20.le v y).trans (by linarith)) hlow
  refine ⟨Dd, φ, d1, d2.trans ?_, d3, d4.trans (le_of_eq ?_)⟩
  · -- the logarithm of `m`
    set L := 1 + Real.log C₁ + Real.log (1 / δ) with hL
    have hL1 : 1 ≤ L := by
      have k1 := Real.log_nonneg hC
      have k2 := Real.log_nonneg ((one_le_div hδ).2 hδ1)
      rw [hL]
      linarith
    have hlog : Real.log m ≤ k * L := by
      rw [Real.log_le_iff_le_exp hm0]
      exact hmU.trans (hk hC hδ hδ1 hY hB₁ hB₂)
    have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    unfold qp
    refine Real.exp_le_exp.2 ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ C) (Nat.cast_nonneg C)
    calc 1 + Real.log m ≤ L + k * L := by linarith
      _ = (1 + k) * L := by ring
  · -- the moment
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show res01 (nrm a r (z (σ 0))) y * φ y =
      (Ico (0 : ℝ) 1).indicator (fun y => nrm a r (z (σ 0)) y * φ y) y
    unfold res01
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]

end

end TrilinearHilbert.Manuscript.Detect
