/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_11
import TrilinearHilbert.Section04.Lemma4_4

/-!
# Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`

## Contents

1. Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`
2. Lemma 4.6, second assertion (pp. 21–22)
-/

/-!
# Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`

For a term `ψ_a(y_a) ψ_b(y_b) Q(t)` of (4), the paper puts
`A_r = sup_ξ |∫ Q(r u) ζ(u) e(-ξu) du|` and shows that the local form in the slots `a, b` has norm
at most `C A_r`, by expanding the kernel in a Fourier series and applying Plancherel to the
remaining convolution.  Here this is done on `T₁₆`, where the convolution is diagonal in the
Fourier basis and Parseval's identity is exact:

* `conv_coeff` — `H(x) = ∫ G(x+mt) K(t) dt` has coefficients `Ĝ(n) K̂(-nm)`;
* `l2_le` — comparing Fourier coefficients compares `L²` norms (Parseval);
* `conv_bound` — `|∫∫ K(t) F(x+jt) G(x+it)| ≤ sup|K̂| ‖F‖₂ ‖G‖₂`;
* `mode_conv` — the same with a kernel mode `e(m₁x)e(m₂t)`: the mode only modulates `F` and shifts
  the frequency of `K`;
* `lemma_4_6_first` — **the first assertion of Lemma 4.6**, for an admissible kernel on any
  interval: `|H_I| ≤ 16 Cq² D · A_r · ‖f_a‖_{2,I} ‖f_b‖_{2,I}`.

The bounded factors `ψ_a, ψ_b` are absorbed in `f_a, f_b`.
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Real

noncomputable section

variable [Fact ((0 : ℝ) < 16)]

/-- The circle `T₁₆`. -/
abbrev T16 := AddCircle (16 : ℝ)

/-- Its probability Haar measure. -/
abbrev hm : Measure T16 := AddCircle.haarAddCircle

/-! ### Characters -/

theorem fr_add (n : ℤ) (x y : T16) :
    (fourier n (x + y) : ℂ) = fourier n x * fourier n y := by
  show ((AddCircle.toCircle (n • (x + y)) : Circle) : ℂ) =
    ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (n • y) : Circle) : ℂ)
  rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fr_smul (n m : ℤ) (x : T16) : (fourier n (m • x) : ℂ) = fourier (n * m) x := by
  show ((AddCircle.toCircle (n • m • x) : Circle) : ℂ) =
    ((AddCircle.toCircle ((n * m) • x) : Circle) : ℂ)
  rw [smul_smul]

theorem fr_mul (n m : ℤ) (x : T16) :
    (fourier n x : ℂ) * fourier m x = fourier (n + m) x := by
  show ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (m • x) : Circle) : ℂ) =
    ((AddCircle.toCircle ((n + m) • x) : Circle) : ℂ)
  rw [add_smul, AddCircle.toCircle_add, Circle.coe_mul]

theorem fr_norm (n : ℤ) (x : T16) : ‖(fourier n x : ℂ)‖ = 1 := Circle.norm_coe _

theorem fr_enorm (n : ℤ) (x : T16) : ‖(fourier n x : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm, fr_norm, ENNReal.ofReal_one]

theorem fr_cancel (n : ℤ) (x : T16) : (fourier (-n) x : ℂ) * fourier n x = 1 := by
  rw [fr_mul, neg_add_cancel]
  show ((AddCircle.toCircle ((0 : ℤ) • x) : Circle) : ℂ) = 1
  rw [zero_smul, AddCircle.toCircle_zero, Circle.coe_one]

theorem fr_measurable (n : ℤ) : Measurable fun x : T16 => (fourier n x : ℂ) :=
  (fourier n).continuous.measurable

variable [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16] [MeasurableConstSMul ℤ T16]

/-- Translation invariance on the right. -/
theorem trans_right (f : T16 → ℂ) (s : T16) : ∫ x, f (x + s) ∂hm = ∫ x, f x ∂hm := by
  have e : ∀ x, f (x + s) = f (s + x) := fun x => by rw [add_comm]
  simp only [e]
  exact integral_add_left_eq_self f s

/-- The constant input. -/
def one : T16 → ℂ := fun _ => 1

theorem one_meas : Measurable one := measurable_const

theorem one_le (y : T16) : ‖one y‖ₑ ≤ 1 := by
  show ‖(1 : ℂ)‖ₑ ≤ 1
  rw [enorm_one]

theorem one_L2 : eLpNorm one 2 hm < ⊤ :=
  (MemLp.of_bound one_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    show ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one])).eLpNorm_lt_top

/-! ### The convolution -/

/-- `H(x) = ∫ G(x + m t) K(t) dt`. -/
def conv (G K : T16 → ℂ) (m : ℤ) (x : T16) : ℂ := ∫ t, G (x + m • t) * K t ∂hm

theorem conv_measurable {G K : T16 → ℂ} (hG : Measurable G) (hK : Measurable K) (m : ℤ) :
    Measurable (conv G K m) :=
  meas_param hm (F := fun x t => G (x + m • t) * K t)
    ((hG.comp (slot_measurable m)).mul (hK.comp measurable_snd))

theorem conv_L2 {G K : T16 → ℂ} (hG : Measurable G) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞}
    (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) (hK : Measurable K) (m : ℤ) :
    eLpNorm (conv G K m) 2 hm < ⊤ := by
  have hsm : Measurable fun z : T16 × T16 => Cube.sq2 G (z.1 + m • z.2) :=
    (Cube.sq2_measurable hG).comp (slot_measurable m)
  have hpt : ∀ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ≤
      MK ^ (2 : ℝ) * ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm := by
    intro x
    have hGx : Measurable fun t : T16 => ‖G (x + m • t)‖ₑ :=
      (hG.comp (measurable_const.add (measurable_const_smul m))).enorm
    have h1 : ‖conv G K m x‖ₑ ≤ MK * (∫⁻ t, ‖G (x + m • t)‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := by
      calc ‖conv G K m x‖ₑ ≤ ∫⁻ t, ‖G (x + m • t) * K t‖ₑ ∂hm :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ t, MK * ‖G (x + m • t)‖ₑ ∂hm := by
            have h : ∀ t, ‖G (x + m • t) * K t‖ₑ ≤ MK * ‖G (x + m • t)‖ₑ := fun t => by
              rw [enorm_mul, mul_comm ‖G (x + m • t)‖ₑ]
              exact mul_le_mul' (hKb t) le_rfl
            exact lintegral_mono h
        _ = MK * ∫⁻ t, ‖G (x + m • t)‖ₑ ∂hm := lintegral_const_mul _ hGx
        _ ≤ _ := mul_le_mul' le_rfl (jensen2 hm hGx.aemeasurable)
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rfl
  have hint : ∫⁻ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ∂hm ≤ MK ^ (2 : ℝ) * ∫⁻ y, Cube.sq2 G y ∂hm := by
    calc ∫⁻ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ∂hm
        ≤ ∫⁻ x, MK ^ (2 : ℝ) * ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm ∂hm := lintegral_mono hpt
      _ = MK ^ (2 : ℝ) * ∫⁻ x, ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm ∂hm :=
          lintegral_const_mul _ hsm.lintegral_prod_right'
      _ = MK ^ (2 : ℝ) * ∫⁻ z : T16 × T16, Cube.sq2 G (z.1 + m • z.2) ∂(hm.prod hm) := by
          rw [lintegral_prod _ hsm.aemeasurable]
      _ = _ := by
          rw [Telescope.lintegral_vertex hm hm (F := Cube.sq2 G) (Cube.sq2_measurable hG)
            (s := fun t => m • t) (measurable_const_smul m)]
  have hGfin : ∫⁻ y, Cube.sq2 G y ∂hm < ⊤ := by
    by_contra h
    have h1 := Cube.eLp2 hm hG
    rw [not_lt_top_iff.1 h, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    rw [h1] at hG2
    exact lt_irrefl _ hG2
  rw [Cube.eLp2 hm (conv_measurable hG hK m)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (hint.trans_lt ?_))
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMK.ne) hGfin

/-- **The convolution is diagonal in the Fourier basis.** -/
theorem conv_coeff {G K : T16 → ℂ} (hG : Measurable G) (hG2 : eLpNorm G 2 hm < ⊤)
    {MK : ℝ≥0∞} (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) (hK : Measurable K) (m n : ℤ) :
    fourierCoeff (conv G K m) n = fourierCoeff G n * fourierCoeff K (-(n * m)) := by
  have hI : Integrable (Itg (fun z : T16 × T16 => (fourier (-n) z.1 : ℂ) * K z.2)
      one G one one 0 m 0 0) (hm.prod hm) :=
    Itg_integrable hm (((fr_measurable (-n)).comp measurable_fst).mul (hK.comp measurable_snd))
      one_meas hG one_meas one_meas (W := MK) (fun z => by
        change ‖(fourier (-n) z.1 : ℂ) * K z.2‖ₑ ≤ MK
        rw [enorm_mul, fr_enorm, one_mul]
        exact hKb _) one_le one_le hMK ENNReal.one_lt_top ENNReal.one_lt_top one_L2 hG2 0 m 0 0
  have hI' : Integrable (Function.uncurry fun x t : T16 =>
      (fourier (-n) x : ℂ) * (G (x + m • t) * K t)) (hm.prod hm) := by
    refine hI.congr (ae_of_all _ fun z => ?_)
    simp only [Itg, one, Function.uncurry]
    ring
  have hinner : ∀ t : T16, ∫ x, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm =
      fourierCoeff G n * ((fourier (n * m) t : ℂ) * K t) := by
    intro t
    have e : ∀ x : T16, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) =
        (fun y => (fourier (-n) y : ℂ) * G y) (x + m • t) * ((fourier (n * m) t : ℂ) * K t) := by
      intro x
      show _ = (fourier (-n) (x + m • t) : ℂ) * G (x + m • t) * ((fourier (n * m) t : ℂ) * K t)
      have h1 : (fourier (-n) (m • t) : ℂ) * fourier (n * m) t = 1 := by
        rw [← fr_smul]
        exact fr_cancel n (m • t)
      rw [fr_add]
      calc (fourier (-n) x : ℂ) * (G (x + m • t) * K t)
          = (fourier (-n) x : ℂ) * (G (x + m • t) * K t) *
              ((fourier (-n) (m • t) : ℂ) * fourier (n * m) t) := by rw [h1, mul_one]
        _ = _ := by ring
    simp only [e]
    rw [integral_mul_const, trans_right (fun y => (fourier (-n) y : ℂ) * G y) (m • t)]
    rfl
  calc fourierCoeff (conv G K m) n
      = ∫ x, ∫ t, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm ∂hm :=
        integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
    _ = ∫ t, ∫ x, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm ∂hm :=
        integral_integral_swap hI'
    _ = ∫ t, fourierCoeff G n * ((fourier (n * m) t : ℂ) * K t) ∂hm := by simp only [hinner]
    _ = fourierCoeff G n * ∫ t, (fourier (n * m) t : ℂ) * K t ∂hm := integral_const_mul _ _
    _ = _ := by
        congr 1
        show _ = ∫ t, (fourier (-(-(n * m))) t : ℂ) • K t ∂hm
        rw [neg_neg]
        rfl

/-- Parseval for a function in `L²`. -/
theorem parseval {h : T16 → ℂ} (hh : MemLp h 2 hm) :
    HasSum (fun n => ‖fourierCoeff h n‖ ^ 2) (∫ x, ‖h x‖ ^ 2 ∂hm) := by
  have h1 := hasSum_sq_fourierCoeff hh.toLp
  have hae := MemLp.coeFn_toLp hh
  rw [fourierCoeff_congr_ae hae] at h1
  have e : ∫ x, ‖(hh.toLp h : T16 → ℂ) x‖ ^ 2 ∂hm = ∫ x, ‖h x‖ ^ 2 ∂hm :=
    integral_congr_ae (hae.mono fun x hx => by
      show ‖(hh.toLp h : T16 → ℂ) x‖ ^ 2 = ‖h x‖ ^ 2
      rw [hx])
  rw [e] at h1
  exact h1

theorem L2_eq {h : T16 → ℂ} (hm' : Measurable h) (hh : MemLp h 2 hm) :
    eLpNorm h 2 hm = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ)) := by
  rw [Cube.eLp2 hm hm', ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).1 hh)
    (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  refine lintegral_congr fun x => ?_
  show ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖h x‖ ^ 2)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

/-- **Comparing coefficients compares `L²` norms.** -/
theorem l2_le {h g : T16 → ℂ} (mh : Measurable h) (mg : Measurable g) (hh : MemLp h 2 hm)
    (hg : MemLp g 2 hm) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ n, ‖fourierCoeff h n‖ ≤ A * ‖fourierCoeff g n‖) :
    eLpNorm h 2 hm ≤ ENNReal.ofReal A * eLpNorm g 2 hm := by
  have h1 : ∫ x, ‖h x‖ ^ 2 ∂hm ≤ A ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂hm := by
    refine hasSum_le (fun n => ?_) (parseval hh) ((parseval hg).mul_left (A ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
  rw [L2_eq mh hh, L2_eq mg hg]
  calc ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ))
      ≤ ENNReal.ofReal (A ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by norm_num)
    _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg A),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hA]

theorem memLp_of {h : T16 → ℂ} (h2 : eLpNorm h 2 hm < ⊤) : MemLp h 2 hm := memLp_iff.2 h2

/-- **The multiplier bound**: `|∫∫ K(t) F(x+jt) G(x+it)| ≤ sup|K̂| ‖F‖₂ ‖G‖₂`. -/
theorem conv_bound {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞} (hMK : MK < ⊤)
    (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A) (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A)
    (j i k ℓ : ℤ) :
    ‖Lam hm (fun z => K z.2) F G one one j i k ℓ‖ₑ ≤
      ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm) := by
  have mK2 : Measurable fun z : T16 × T16 => K z.2 := hK.comp measurable_snd
  have hI : ∀ a b : ℤ, Integrable (Itg (fun z : T16 × T16 => K z.2) F G one one a b k ℓ)
      (hm.prod hm) := fun a b =>
    Itg_integrable hm mK2 hF hG one_meas one_meas (fun z => hKb z.2) one_le one_le hMK
      ENNReal.one_lt_top ENNReal.one_lt_top hF2 hG2 a b k ℓ
  -- move `F` to the base point
  have e1 : Lam hm (fun z => K z.2) F G one one j i k ℓ =
      Lam hm (fun z => K z.2) F G one one 0 (i - j) k ℓ := by
    unfold Lam
    rw [integral_prod_symm _ (hI j i), integral_prod_symm _ (hI 0 (i - j))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ∫ x, Itg (fun z : T16 × T16 => K z.2) F G one one j i k ℓ (x, t) ∂hm =
      ∫ x, Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t) ∂hm
    rw [← trans_right (fun x => Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t))
      (j • t)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have a1 : x + j • t + (0 : ℤ) • t = x + j • t := by rw [zero_smul, add_zero]
    have a2 : x + j • t + (i - j) • t = x + i • t := by rw [sub_smul]; abel
    simp only [Itg, one, a1, a2]
  have e2 : Lam hm (fun z => K z.2) F G one one 0 (i - j) k ℓ =
      ∫ x, F x * conv G K (i - j) x ∂hm := by
    unfold Lam
    rw [integral_prod _ (hI 0 (i - j))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ t, Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t) ∂hm =
      F x * ∫ t, G (x + (i - j) • t) * K t ∂hm
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have a1 : x + (0 : ℤ) • t = x := by rw [zero_smul, add_zero]
    simp only [Itg, one, a1]
    ring
  have mH := conv_measurable hG hK (i - j)
  have hH := conv_L2 hG hG2 hMK hKb hK (i - j)
  have hcmp : eLpNorm (conv G K (i - j)) 2 hm ≤ ENNReal.ofReal A * eLpNorm G 2 hm := by
    refine l2_le mH hG (memLp_of hH) (memLp_of hG2) hA fun n => ?_
    rw [conv_coeff hG hG2 hMK hKb hK, norm_mul, mul_comm ‖fourierCoeff G n‖]
    exact mul_le_mul_of_nonneg_right (hAK _) (norm_nonneg _)
  rw [e1, e2]
  have h := enorm_integral_mul_le hm hF mH
  have r1 : eLpNorm F 2 hm = (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := Cube.eLp2 hm hF
  have r2 : eLpNorm (conv G K (i - j)) 2 hm =
      (∫⁻ x, ‖conv G K (i - j) x‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := Cube.eLp2 hm mH
  rw [← r1, ← r2] at h
  calc _ ≤ eLpNorm F 2 hm * eLpNorm (conv G K (i - j)) 2 hm := h
    _ ≤ eLpNorm F 2 hm * (ENNReal.ofReal A * eLpNorm G 2 hm) := mul_le_mul' le_rfl hcmp
    _ = _ := by ring

/-! ### Kernel modes and the kernel series -/

/-- The kernel mode `e(m₁x) e(m₂t) K(t)`. -/
def modeK (K : T16 → ℂ) (m : ℤ × ℤ) (z : T16 × T16) : ℂ :=
  (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 * K z.2

theorem modeK_measurable {K : T16 → ℂ} (hK : Measurable K) (m : ℤ × ℤ) :
    Measurable (modeK K m) :=
  (((fr_measurable m.1).comp measurable_fst).mul ((fr_measurable m.2).comp measurable_snd)).mul
    (hK.comp measurable_snd)

theorem modeK_enorm (K : T16 → ℂ) (m : ℤ × ℤ) (z : T16 × T16) : ‖modeK K m z‖ₑ = ‖K z.2‖ₑ := by
  unfold modeK
  rw [enorm_mul, enorm_mul, fr_enorm, fr_enorm, one_mul, one_mul]

/-- **One kernel mode.** -/
theorem mode_conv {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞} (hMK : MK < ⊤)
    (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A) (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A)
    (m : ℤ × ℤ) (j i k ℓ : ℤ) :
    ‖Lam hm (modeK K m) F G one one j i k ℓ‖ₑ ≤
      ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm) := by
  set F' : T16 → ℂ := fun y => (fourier m.1 y : ℂ) * F y with hF'
  set s : ℤ := m.2 - m.1 * j with hs
  set K' : T16 → ℂ := fun t => (fourier s t : ℂ) * K t with hK'
  have mF' : Measurable F' := (fr_measurable m.1).mul hF
  have nF' : eLpNorm F' 2 hm = eLpNorm F 2 hm :=
    eLpNorm_char hm (fr_measurable m.1) (fr_norm m.1) hF
  have hK'b : ∀ t, ‖K' t‖ₑ ≤ MK := fun t => by
    simp only [hK']
    rw [enorm_mul, fr_enorm, one_mul]
    exact hKb t
  have hcoef : ∀ n, ‖fourierCoeff K' n‖ ≤ A := by
    intro n
    have e : fourierCoeff K' n = fourierCoeff K (n - s) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show (fourier (-n) t : ℂ) * ((fourier s t : ℂ) * K t) = (fourier (-(n - s)) t : ℂ) * K t
      rw [← mul_assoc, fr_mul, show -n + s = -(n - s) by ring]
    rw [e]
    exact hAK _
  have e : Lam hm (modeK K m) F G one one j i k ℓ =
      Lam hm (fun z => K' z.2) F' G one one j i k ℓ := by
    unfold Lam
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h1 : (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 =
        fourier s z.2 * fourier m.1 (z.1 + j • z.2) := by
      rw [fr_add, fr_smul, hs, show m.2 - m.1 * j = m.2 + -(m.1 * j) by ring, ← fr_mul]
      calc (fourier m.1 z.1 : ℂ) * fourier m.2 z.2
          = (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 *
              ((fourier (-(m.1 * j)) z.2 : ℂ) * fourier (m.1 * j) z.2) := by
            rw [fr_cancel, mul_one]
        _ = _ := by ring
    simp only [Itg, modeK, one, hF', hK']
    rw [h1]
    ring
  rw [e, ← nF']
  exact conv_bound mF' hG ((fr_measurable s).mul hK) (by rw [nF']; exact hF2) hG2 hMK hK'b hA
    hcoef j i k ℓ

/-- **The bilinear bound for an absolutely convergent kernel times `K(t)`.** -/
theorem multiplier_bound {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hK : Measurable K) (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞}
    (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A)
    (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A) (a : ℤ × ℤ → ℂ) (ha : Summable fun m => ‖a m‖)
    {W : T16 × T16 → ℂ} (hser : ∀ p, W p = ∑' m, a m * modeK K m p) (j i k ℓ : ℤ) :
    ‖Lam hm W F G one one j i k ℓ‖ₑ ≤
      (∑' m, ‖a m‖ₑ) * (ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm)) := by
  have hKm : ∀ m z, ‖modeK K m z‖ₑ ≤ MK := fun m z => by
    rw [modeK_enorm]
    exact hKb _
  have hI : ∀ m, Integrable (Itg (modeK K m) F G one one j i k ℓ) (hm.prod hm) := fun m =>
    Itg_integrable hm (modeK_measurable hK m) hF hG one_meas one_meas (hKm m) one_le one_le hMK
      ENNReal.one_lt_top ENNReal.one_lt_top hF2 hG2 j i k ℓ
  set Cr : ℝ≥0∞ := MK * 1 * 1 * (eLpNorm F 2 hm * eLpNorm G 2 hm) with hCr
  have hCrfin : Cr ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hMK ENNReal.one_lt_top) ENNReal.one_lt_top)
    (ENNReal.mul_lt_top hF2 hG2)).ne
  have hnorm : ∀ m, ∫ z, ‖Itg (modeK K m) F G one one j i k ℓ z‖ ∂(hm.prod hm) ≤ Cr.toReal := by
    intro m
    rw [integral_norm_eq_lintegral_enorm (hI m).aestronglyMeasurable]
    exact ENNReal.toReal_mono hCrfin (Itg_lint hm hF hG (hKm m) one_le one_le j i k ℓ)
  have hFint : ∀ m, Integrable (fun z => a m * Itg (modeK K m) F G one one j i k ℓ z)
      (hm.prod hm) := fun m => (hI m).const_mul (a m)
  have hsum : Summable fun m =>
      ∫ z, ‖a m * Itg (modeK K m) F G one one j i k ℓ z‖ ∂(hm.prod hm) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun z => norm_nonneg _) (fun m => ?_)
      (ha.mul_right Cr.toReal)
    simp only [norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hnorm m) (norm_nonneg _)
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsum
  have e : Lam hm W F G one one j i k ℓ =
      ∑' m, a m * Lam hm (modeK K m) F G one one j i k ℓ := by
    have e1 : ∀ m, ∫ z, a m * Itg (modeK K m) F G one one j i k ℓ z ∂(hm.prod hm) =
        a m * Lam hm (modeK K m) F G one one j i k ℓ := fun m => integral_const_mul _ _
    simp only [e1] at hHS
    rw [hHS.tsum_eq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show Itg W F G one one j i k ℓ z = ∑' m, a m * Itg (modeK K m) F G one one j i k ℓ z
    simp only [Itg]
    rw [hser z, ← tsum_mul_right]
    exact tsum_congr fun m => mul_assoc _ _ _
  rw [e, ← ENNReal.tsum_mul_right]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun m => ?_)
  rw [enorm_mul]
  exact mul_le_mul' le_rfl (mode_conv hF hG hK hF2 hG2 hMK hKb hA hAK m j i k ℓ)

/-! ### Lemma 4.6 on an interval -/

/-- **Lemma 4.6, first assertion.**  `Q` is the bounded `t`-factor of a term of (4); `ζ` is the
fixed cutoff, equal to one for `|u| ≤ 1` and supported in `(-8, 8]`; `A` bounds
`A_r = sup_ξ |∫ Q(ru) ζ(u) e(-ξu) du|`.  The inputs in slots `σ 0, σ 1` are in `L²(I)` and vanish
off `I`; the other two slots carry the constant one. -/
theorem lemma_4_6_first {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w)
    {Q ζ : ℝ → ℂ} (mQ : Measurable Q) (mζ : Measurable ζ) {MQ Mζ : ℝ} (hQ : ∀ t, ‖Q t‖ ≤ MQ)
    (hζ : ∀ u, ‖ζ u‖ ≤ Mζ) (hζ1 : ∀ u, |u| ≤ 1 → ζ u = 1) (hζ0 : ∀ u, u ∉ box → ζ u = 0)
    {A : ℝ} (hA : ∀ ξ : ℝ,
      ‖∫ u, Q (r * u) * ζ u * Complex.exp (-(2 * π * Complex.I * ξ * u))‖ ≤ A)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hF0 : ∀ x, x ∉ Ico a (a + r) → z (σ 0) x = 0)
    (hG0 : ∀ x, x ∉ Ico a (a + r) → z (σ 1) x = 0)
    (hF2 : eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hG2 : eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (h1 : z (σ 2) = fun _ => 1) (h2 : z (σ 3) = fun _ => 1) :
    ‖LocalForm.HI r (fun x t => w x t * Q t) z‖ₑ ≤
      256 * (ENNReal.ofReal (Cq ^ 2 * D) * (ENNReal.ofReal (A / 16) *
        (eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) *
          eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1))))) := by
  obtain ⟨hG, b0, bx, bt, bxt, hsupp⟩ := hw.normalize hr
  set F : ℝ × ℝ → ℂ := fun p => w (a + r * p.1) (r * p.2) with hF
  obtain ⟨hs, htot⟩ := coeff_sum (A2_bound hG b0 bx bt bxt)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  -- the `t`-factor on the circle
  set K : T16 → ℂ := fun T => Q (r * rep T) * ζ (rep T) with hK
  have mK : Measurable K :=
    (mQ.comp (measurable_const.mul rep_measurable)).mul (mζ.comp rep_measurable)
  have hKb : ∀ t, ‖K t‖ₑ ≤ ENNReal.ofReal (MQ * Mζ) := fun t => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hK]
    rw [norm_mul]
    exact mul_le_mul (hQ _) (hζ _) (norm_nonneg _) ((norm_nonneg _).trans (hQ 0))
  have hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A / 16 := by
    intro n
    have hb : ∫ u, Q (r * u) * ζ u * Complex.exp (-(2 * π * Complex.I * ((n / 16 : ℝ) : ℂ) * u)) =
        16 * fourierCoeff K n := by
      refine integral_box (F := fun T => (fourier (-n) T : ℂ) • K T) (fun u hu => ?_)
        fun u hu => ?_
      · rw [hζ0 u hu, mul_zero, zero_mul]
      · show (fourier (-n) (u : T16) : ℂ) * (Q (r * rep (u : T16)) * ζ (rep (u : T16))) = _
        have hx : 2 * π * Complex.I * ((-n : ℤ) : ℂ) * u / ((16 : ℝ) : ℂ) =
            -(2 * π * Complex.I * ((n / 16 : ℝ) : ℂ) * u) := by
          push_cast
          ring
        rw [rep_coe hu, fourier_coe_apply, hx]
        ring
    have h16 := hA (n / 16)
    rw [hb, norm_mul, Complex.norm_ofNat] at h16
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    linarith
  -- the inputs on the circle
  have hout : ∀ {f : ℝ → ℂ}, (∀ x, x ∉ Ico a (a + r) → f x = 0) →
      ∀ y, y ∉ Ico (0 : ℝ) 1 → nrm a r f y = 0 := by
    intro f hf y hy
    refine hf _ fun hmem => hy ⟨?_, ?_⟩
    · by_contra hle
      have := mul_neg_of_pos_of_neg hr (not_le.1 hle)
      linarith [hmem.1]
    · by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.1 hle) hr.le
      linarith [hmem.2]
  have hzm : ∀ j, Measurable (nrm a r (z j)) := fun j =>
    (hz j).comp (measurable_const.add (measurable_const.mul measurable_id))
  have mz : ∀ j, Measurable (Cube.ext16 (nrm a r (z j))) := fun j => ext16_measurable (hzm j)
  have hFc := Cube.eLpNorm_ext16_le _ (hzm (σ 0)) (mz _) (hout hF0)
  have hGc := Cube.eLpNorm_ext16_le _ (hzm (σ 1)) (mz _) (hout hG0)
  -- the kernel on the circle
  set W : T16 × T16 → ℂ := fun p => F (rep p.1, rep p.2) * K p.2 with hW
  have hser : ∀ p, W p = ∑' m : ℤ × ℤ, A2 F m.1 m.2 * modeK K m p := by
    intro p
    have h := kernel_series hG b0 bx bt bxt (rep_mem p.1) (rep_mem p.2)
    rw [coe_rep, coe_rep] at h
    show F (rep p.1, rep p.2) * K p.2 = _
    rw [h, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    unfold modeK
    ring
  have hWbox : ∀ x ∈ box, ∀ t ∈ box, W ((x : T16), (t : T16)) =
      w (a + r * x) (r * t) * Q (r * t) := by
    intro x hx t ht
    show F (rep (x : T16), rep (t : T16)) * (Q (r * rep (t : T16)) * ζ (rep (t : T16))) = _
    rw [rep_coe hx, rep_coe ht]
    show w (a + r * x) (r * t) * (Q (r * t) * ζ t) = _
    by_cases h0 : w (a + r * x) (r * t) = 0
    · rw [h0, zero_mul, zero_mul]
    · have s0 := hsupp x t h0 0
      have s1 := hsupp x t h0 1
      have a0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
      have a1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
      rw [a0] at s0
      rw [a1] at s1
      rw [hζ1 t (abs_le.2 ⟨by linarith [s0.2, s1.1], by linarith [s0.1, s1.2]⟩), mul_one]
  have hsupp' : ∀ x t, w (a + r * x) (r * t) * Q (r * t) ≠ 0 →
      ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1 :=
    fun x t h => hsupp x t (left_ne_zero_of_mul h)
  have hmain := multiplier_bound (mz (σ 0)) (mz (σ 1)) mK (hFc.trans_lt hF2) (hGc.trans_lt hG2)
    ENNReal.ofReal_lt_top hKb (div_nonneg hA0 (by norm_num)) hAK (fun m => A2 F m.1 m.2) hs hser
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  -- the kernel is bounded, so the double integral is an iterated one
  have mW : Measurable W :=
    (hG.smooth.continuous.measurable.comp ((rep_measurable.comp measurable_fst).prodMk
      (rep_measurable.comp measurable_snd))).mul (mK.comp measurable_snd)
  have hWb : ∀ p, ‖W p‖ₑ ≤ ENNReal.ofReal D * ENNReal.ofReal (MQ * Mζ) := fun p => by
    simp only [hW]
    rw [enorm_mul]
    refine mul_le_mul' ?_ (hKb _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (b0 _)
  have hI := Itg_integrable hm mW (mz (σ 0)) (mz (σ 1)) one_meas one_meas hWb one_le one_le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.one_lt_top
    ENNReal.one_lt_top (hFc.trans_lt hF2) (hGc.trans_lt hG2)
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  have c2 : Cube.ext16 (nrm a r (z (σ 2))) = one := by
    rw [h1]
    rfl
  have c3 : Cube.ext16 (nrm a r (z (σ 3))) = one := by
    rw [h2]
    rfl
  have e : LocalForm.HI r (fun x t => w x t * Q t) z =
      256 * Lam hm W (Cube.ext16 (nrm a r (z (σ 0)))) (Cube.ext16 (nrm a r (z (σ 1)))) one one
        (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) := by
    rw [HI_scale hr a (fun x t => w x t * Q t) z]
    change LocalForm.HI 1 (fun x t => w (a + r * x) (r * t) * Q (r * t)) (fun j => nrm a r (z j)) = _
    rw [
      HI_eq_circle (fun x t => w (a + r * x) (r * t) * Q (r * t)) (fun j => nrm a r (z j)) W
        hsupp' hWbox]
    congr 1
    unfold Lam
    rw [integral_prod _ hI]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show W (x, t) * ∏ j : Fin 4, Cube.ext16 (nrm a r (z j)) (x + ((j : ℕ) : ℤ) • t) =
      W (x, t) * (Cube.ext16 (nrm a r (z (σ 0))) (x + slot σ 0 • t) *
        (Cube.ext16 (nrm a r (z (σ 1))) (x + slot σ 1 • t) * one (x + slot σ 2 • t) *
          one (x + slot σ 3 • t)))
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four, c2, c3]
    unfold slot
    ring
  have h256 : ‖(256 : ℂ)‖ₑ = 256 := by
    rw [← ofReal_norm, Complex.norm_ofNat]
    norm_num
  rw [e, enorm_mul, h256]
  refine mul_le_mul' le_rfl (hmain.trans (mul_le_mul' htot (mul_le_mul' le_rfl ?_)))
  exact mul_le_mul' hFc hGc

end

end TrilinearHilbert.Manuscript.VonNeumann

/-!
# Lemma 4.6, second assertion (pp. 21–22)

If `A_r ≥ δ`, the kernel `w(x,t) Q(t)` is, up to a uniform error `ε`, a finite sum of characters in
`(x,t)`, hence of products of a character in `y_a` and one in `y_b`.  Multiplying by `ψ_a(y_a)
ψ_b(y_b)` only changes the linear phases of these two atoms, so all factors are atoms of the same
complexity; the auxiliary bump of p. 22 is not needed.

* `EApp` — a finite sum of characters approximating a function of `(x,t)`, with count and mass;
  `EApp.mul`, `EApp.sum` — products and finite sums;
* `chart_app` — the chart factor, from `lemma_4_4`; `quad_app` — the phase `e(λt²)`, `|t| ≤ 1`;
  `kernel_app` — the smooth kernel, from `kernel_series`;
* `Par4`, `IsQ4` — the budgets;
* **`lemma_4_6_second`**.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open MeasureTheory Finset Matrix TagPath Cramer Chart Quasi Reduction
open scoped Classical Real

noncomputable section

/-! ### Finite sums of characters -/

/-- On `S`, the function `f` is within `ε` of a sum of at most `N` characters of total mass at most
`A`; the slopes `(p_j, s_j)` satisfy `G`. -/
def EApp (G : ℝ → ℝ → Prop) (S : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℂ) (N : ℕ) (A ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (p s : J → ℝ), Fintype.card J ≤ N ∧ ∑ j, ‖c j‖ ≤ A ∧
    (∀ j, G (p j) (s j)) ∧
      ∀ x t, (x, t) ∈ S → ‖f x t - ∑ j, c j * ep (p j * x + s j * t)‖ ≤ ε

theorem EApp.mono {G G' : ℝ → ℝ → Prop} (hG : ∀ p s, G p s → G' p s) {S : Set (ℝ × ℝ)}
    {f : ℝ → ℝ → ℂ} {N N' : ℕ} {A A' ε ε' : ℝ} (hN : N ≤ N') (hA : A ≤ A') (hε : ε ≤ ε')
    (h : EApp G S f N A ε) : EApp G' S f N' A' ε' := by
  obtain ⟨J, hJ, c, p, s, h1, h2, h3, h4⟩ := h
  exact ⟨J, hJ, c, p, s, h1.trans hN, h2.trans hA, fun j => hG _ _ (h3 j),
    fun x t hx => (h4 x t hx).trans hε⟩

/-- The size of a sum of characters. -/
theorem chsum_le {J : Type} [Fintype J] (c : J → ℂ) (φ : J → ℝ) :
    ‖∑ j, c j * ep (φ j)‖ ≤ ∑ j, ‖c j‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [norm_mul, ep_norm, mul_one])

/-- **Products of approximations.** -/
theorem EApp.mul {G G' G'' : ℝ → ℝ → Prop}
    (hG : ∀ p s p' s', G p s → G' p' s' → G'' (p + p') (s + s')) {S : Set (ℝ × ℝ)}
    {f f' : ℝ → ℝ → ℂ} {N N' : ℕ} {A A' ε ε' B : ℝ} (hA : 0 ≤ A) (hε' : 0 ≤ ε')
    (h : EApp G S f N A ε) (h' : EApp G' S f' N' A' ε')
    (hB : ∀ x t, (x, t) ∈ S → ‖f' x t‖ ≤ B) (hε : 0 ≤ ε) :
    EApp G'' S (fun x t => f x t * f' x t) (N * N') (A * A') (ε * B + A * ε') := by
  obtain ⟨J, hJ, c, p, s, h1, h2, h3, h4⟩ := h
  obtain ⟨J', hJ', c', p', s', h1', h2', h3', h4'⟩ := h'
  refine ⟨J × J', inferInstance, fun j => c j.1 * c' j.2, fun j => p j.1 + p' j.2,
    fun j => s j.1 + s' j.2, ?_, ?_, fun j => hG _ _ _ _ (h3 j.1) (h3' j.2), fun x t hx => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul h1 h1'
  · have e : ∑ j : J × J', ‖c j.1 * c' j.2‖ = (∑ j, ‖c j‖) * ∑ j, ‖c' j‖ := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => norm_mul _ _
    rw [e]
    exact mul_le_mul h2 h2' (sum_nonneg fun _ _ => norm_nonneg _) hA
  · have e : ∑ j : J × J', c j.1 * c' j.2 * ep ((p j.1 + p' j.2) * x + (s j.1 + s' j.2) * t) =
        (∑ j, c j * ep (p j * x + s j * t)) * ∑ j, c' j * ep (p' j * x + s' j * t) := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show (p i + p' j) * x + (s i + s' j) * t = (p i * x + s i * t) + (p' j * x + s' j * t) by
        ring, ep_add]
      ring
    show ‖f x t * f' x t - ∑ j : J × J', c j.1 * c' j.2 *
      ep ((p j.1 + p' j.2) * x + (s j.1 + s' j.2) * t)‖ ≤ _
    rw [e]
    set U := ∑ j, c j * ep (p j * x + s j * t) with hU
    set U' := ∑ j, c' j * ep (p' j * x + s' j * t) with hU'
    have hUA : ‖U‖ ≤ A := (chsum_le c _).trans h2
    have e2 : f x t * f' x t - U * U' = (f x t - U) * f' x t + U * (f' x t - U') := by ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (h4 x t hx) (hB x t hx) (norm_nonneg _) hε
    · rw [norm_mul]
      exact mul_le_mul hUA (h4' x t hx) (norm_nonneg _) hA

/-- **Finite sums of approximations**, with unimodular coefficients. -/
theorem EApp.sum {G : ℝ → ℝ → Prop} {S : Set (ℝ × ℝ)} {I : Type} (T : Finset I) {κ : I → ℂ}
    (hκ : ∀ i ∈ T, ‖κ i‖ = 1) {f : I → ℝ → ℝ → ℂ} {N : ℕ} {A ε : ℝ}
    (h : ∀ i ∈ T, EApp G S (f i) N A ε) :
    EApp G S (fun x t => ∑ i ∈ T, κ i * f i x t) (T.card * N) (T.card * A) (T.card * ε) := by
  choose J hJ c p s h1 h2 h3 h4 using fun i : T => h i.1 i.2
  refine ⟨Σ i : T, J i, inferInstance, fun j => κ j.1.1 * c j.1 j.2, fun j => p j.1 j.2,
    fun j => s j.1 j.2, ?_, ?_, fun j => h3 j.1 j.2, fun x t hx => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  · rw [Fintype.sum_sigma]
    have e : ∀ i : T, ∑ j, ‖κ i.1 * c i j‖ ≤ A := fun i => by
      refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (h2 i)
      rw [norm_mul, hκ i.1 i.2, one_mul]
    refine (sum_le_sum fun i _ => e i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · have e1 : ∑ j : (Σ i : T, J i), κ j.1.1 * c j.1 j.2 * ep (p j.1 j.2 * x + s j.1 j.2 * t) =
        ∑ i : T, κ i.1 * ∑ j, c i j * ep (p i j * x + s i j * t) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_assoc _ _ _
    have e2 : ∑ i ∈ T, κ i * f i x t = ∑ i : T, κ i.1 * f i.1 x t :=
      (sum_coe_sort T fun i => κ i * f i x t).symm
    show ‖∑ i ∈ T, κ i * f i x t -
      ∑ j : (Σ i : T, J i), κ j.1.1 * c j.1 j.2 * ep (p j.1 j.2 * x + s j.1 j.2 * t)‖ ≤ _
    rw [e1, e2, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have e3 : ∀ i : T, ‖κ i.1 * f i.1 x t - κ i.1 * ∑ j, c i j * ep (p i j * x + s i j * t)‖ ≤ ε :=
      fun i => by
        rw [← mul_sub, norm_mul, hκ i.1 i.2, one_mul]
        exact h4 i x t hx
    refine (sum_le_sum fun i _ => e3 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- A truncated character series is an approximation. -/
theorem EApp.of_series {G : ℝ → ℝ → Prop} {S : Set (ℝ × ℝ)} {D : ℕ} {c : (Fin D → ℤ) → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ n, ∑ v : PhaseShell D n, ‖c v.1‖ ≤ K / ((2 : ℝ) ^ n) ^ 2) (n₀ : ℕ)
    (p s κ : (Fin D → ℤ) → ℝ) (hG : ∀ ν ∈ zbox D n₀, G (p ν) (s ν)) {f : ℝ → ℝ → ℂ}
    (hf : ∀ x t, (x, t) ∈ S → HasSum (fun ν => c ν * ep (p ν * x + s ν * t + κ ν)) (f x t)) :
    EApp G S f ((2 * 2 ^ n₀ + 1) ^ D) (2 * K) (2 * K / 2 ^ n₀) := by
  -- the mass does not depend on the point
  have hmass : ∑ ν ∈ zbox D n₀, ‖c ν‖ ≤ 2 * K := by
    have h2n : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ (by norm_num)
    have hall := lattice_summable D c K (1 / 2) hK (by norm_num) le_rfl fun n => by
      refine (h n).trans ?_
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left hK (by positivity) ?_
      calc (2 : ℝ) ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ n) ^ 2 := pow_le_pow_right₀ (h2n n) (by norm_num)
    exact (hall.1.sum_le_tsum _ fun ν _ => norm_nonneg _).trans hall.2
  refine ⟨zbox D n₀, inferInstance, fun ν => c ν.1 * ep (κ ν.1), fun ν => p ν.1, fun ν => s ν.1,
    ?_, ?_, fun ν => hG ν.1 ν.2, fun x t hx => ?_⟩
  · rw [Fintype.card_coe, zbox_card]
  · have e : ∑ ν : zbox D n₀, ‖c ν.1 * ep (κ ν.1)‖ = ∑ ν ∈ zbox D n₀, ‖c ν‖ := by
      rw [← sum_coe_sort (zbox D n₀) fun ν => ‖c ν‖]
      exact sum_congr rfl fun ν _ => by rw [norm_mul, ep_norm, mul_one]
    rw [e]
    exact hmass
  · have h1 := (trunc_series hK h n₀ (fun ν => ep_norm _) (hf x t hx)).2
    have e : ∑ ν : zbox D n₀, c ν.1 * ep (κ ν.1) * ep (p ν.1 * x + s ν.1 * t) =
        ∑ ν ∈ zbox D n₀, c ν * ep (p ν * x + s ν * t + κ ν) := by
      rw [← sum_coe_sort (zbox D n₀) fun ν => c ν * ep (p ν * x + s ν * t + κ ν)]
      refine sum_congr rfl fun ν _ => ?_
      have e0 : p ν.1 * x + s ν.1 * t + κ ν.1 = κ ν.1 + (p ν.1 * x + s ν.1 * t) := by ring
      show _ = c ν.1 * ep (p ν.1 * x + s ν.1 * t + κ ν.1)
      rw [e0, ep_add (κ ν.1), mul_assoc]
    rw [e]
    exact h1

/-! ### The chart factor -/

section ChartApp

variable {ι : Type} [Fintype ι]

/-- The mass constant of one periodized amplitude. -/
def mass4 (g D H K S q₀ L : ℕ) : ℝ := shellK g (ampK D H K S q₀ * L) (D + D) 2

/-- The number of pairs `(k, a)`. -/
def pairs4 (D H K S q₀ L : ℕ) : ℕ := (2 * nk D H K S q₀ + 1) ^ D * L ^ D

/-- The number of characters in the approximation of the chart. -/
def cnt4 (D H K S q₀ L n₀ : ℕ) : ℕ := pairs4 D H K S q₀ L * (2 * 2 ^ n₀ + 1) ^ (D + D + 1)

/-- The height of the frequencies. -/
def hgt4 (D H K S q₀ P L n₀ : ℕ) : ℕ :=
  fden q₀ P L * (fabs D H K (nk D H K S q₀) (2 ^ n₀) + 1)

/-- **The chart along a line.**  For `|t| ≤ 1` and `|Q θ| ≤ S`, the lattice sum at `u = tθ` divided
by its quadratic phase is a sum of characters `e((σ·θ) t)` with `σ` rational of bounded height. -/
theorem chart_app {g H K S q₀ P L : ℕ} (hg : 5 ≤ g) {C Q : Matrix ι ι ℚ}
    (hCH : ∀ i j, BH H (C i j)) (hQ : ∀ i j, BH K (Q i j))
    (hiso : ∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0) (hH : 1 ≤ H) (hq : 1 ≤ q₀)
    (hP : 1 ≤ P) (hqQ : ∀ i j, ∃ z : ℤ, (q₀ : ℚ) * Q i j = z)
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) (hPL : 2 * P ∣ L) (hL : 4 * rad4 S H < L)
    (hS : 1 ≤ S) {χ : (ι → ℝ) → ℂ} (hχ : Gev g H χ) (hs : Supp χ H) {θ : ι → ℝ}
    (hθ : ∀ i, |(rm Q *ᵥ θ) i| ≤ S) (n₀ : ℕ) :
    EApp (fun p s => p = 0 ∧ ∃ σ : ι → ℚ,
        (∀ j, BH (hgt4 (Fintype.card ι) H K S q₀ P L n₀) (σ j)) ∧ s = ∑ j, (σ j : ℝ) * θ j)
      {z | |z.2| ≤ 1}
      (fun _ t => ep (-(t ^ 2 * (1 / 2 * bf C θ θ + 1 / 2 * sk C (θ - rm Q *ᵥ θ) (rm Q *ᵥ θ)))) *
        ∑' n, termU χ C (t • θ) n)
      (cnt4 (Fintype.card ι) H K S q₀ L n₀)
      (pairs4 (Fintype.card ι) H K S q₀ L * (2 * mass4 g (Fintype.card ι) H K S q₀ L))
      (pairs4 (Fintype.card ι) H K S q₀ L *
        (2 * mass4 g (Fintype.card ι) H K S q₀ L / 2 ^ n₀)) := by
  set D := Fintype.card ι with hD
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hA0 : 0 ≤ ampK D H K S q₀ := zero_le_one.trans (one_le_ampK hH hq)
  have hcardJ : Fintype.card (ι ⊕ ι) = D + D := by rw [Fintype.card_sum]
  have hmass : 0 ≤ mass4 g D H K S q₀ L := shellK_nonneg (mul_nonneg hA0 hL0.le) _ _
  -- one pair `(k, a)`
  have hone : ∀ z ∈ kbox ι (nk D H K S q₀) ×ˢ res ι L,
      EApp (fun p s => p = 0 ∧ ∃ σ : ι → ℚ, (∀ j, BH (hgt4 D H K S q₀ P L n₀) (σ j)) ∧
          s = ∑ j, (σ j : ℝ) * θ j) {z | |z.2| ≤ 1}
        (fun _ t => ep (-(1 / 2 * sk C (t • θ - rm Q *ᵥ (t • θ)) ((1 / (q₀ : ℝ)) • lat z.1))) *
          amp4 C Q χ S q₀ z.1 fun j =>
            (L : ℝ) * (pt4 Q L (t • θ) z.2 j - (round (pt4 Q L (t • θ) z.2 j) : ℝ)))
        ((2 * 2 ^ n₀ + 1) ^ (D + D + 1)) (2 * mass4 g D H K S q₀ L)
        (2 * mass4 g D H K S q₀ L / 2 ^ n₀) := by
    rintro ⟨k, a⟩ hka
    obtain ⟨hk, _⟩ := mem_product.1 hka
    have hgev := amp4_gev hg hCH hQ hχ hs hH hS hq k
    obtain ⟨c, c1, c2⟩ := box_expansion (by omega : 1 ≤ g) hA0 hgev
      (R := rad4 S H) (L := L) (fun z hz j => amp4_support hS hs hz j) hL
    have c1' : ∀ n, ∑ v : PhaseShell (Fintype.card (ι ⊕ ι) + 1) n, ‖c v.1‖ ≤
        mass4 g D H K S q₀ L / ((2 : ℝ) ^ n) ^ 2 := by
      intro n
      have h := c1 2 n
      have e : shellK g (ampK D H K S q₀ * L) (Fintype.card (ι ⊕ ι)) 2 = mass4 g D H K S q₀ L := by
        unfold mass4
        rw [hcardJ]
      rw [e] at h
      exact h
    set pp : (Fin (Fintype.card (ι ⊕ ι) + 1) → ℤ) → ι → ℤ := fun ν j => ν (emb (Sum.inl j)) with hpp
    set ll : (Fin (Fintype.card (ι ⊕ ι) + 1) → ℤ) → ι → ℤ := fun ν j => ν (emb (Sum.inr j)) with hll
    have happ := EApp.of_series (S := {z : ℝ × ℝ | |z.2| ≤ 1})
      (G := fun p s => p = 0 ∧ ∃ σ : ι → ℚ, (∀ j, BH (hgt4 D H K S q₀ P L n₀) (σ j)) ∧
        s = ∑ j, (σ j : ℝ) * θ j) hmass c1' n₀ (fun _ => 0)
      (fun ν => ∑ j, ((freq C Q q₀ L k (pp ν) (ll ν) j : ℚ) : ℝ) * θ j)
      (fun ν => -∑ j, (ll ν j : ℝ) * (a j / L))
      (fun ν hν => ⟨rfl, freq C Q q₀ L k (pp ν) (ll ν), fun j =>
        freq_height hCH hQ hq hP hL1 hqQ hC (V := 2 ^ n₀)
          (fun j => by
            have h := mem_kbox.1 hk j
            exact_mod_cast h)
          (fun j => by push_cast; exact zbox_mem hν _)
          (fun j => by push_cast; exact zbox_mem hν _) j, rfl⟩)
      (f := fun _ t => ep (-(1 / 2 * sk C (t • θ - rm Q *ᵥ (t • θ)) ((1 / (q₀ : ℝ)) • lat k))) *
          amp4 C Q χ S q₀ k fun j =>
            (L : ℝ) * (pt4 Q L (t • θ) a j - (round (pt4 Q L (t • θ) a j) : ℝ)))
      (fun x t _ => by
        refine ((c2 (pt4 Q L (t • θ) a)).mul_left _).congr_fun fun ν => ?_
        show c ν * ep (0 * x + (∑ j, ((freq C Q q₀ L k (pp ν) (ll ν) j : ℚ) : ℝ) * θ j) * t +
          -∑ j, (ll ν j : ℝ) * (a j / L)) = _
        rw [ep_sum, mul_left_comm, ← ep_add]
        congr 2
        have hfr := freq_apply C Q q₀ L k (pp ν) (ll ν) (t • θ)
        have e1 : ∑ j, ((freq C Q q₀ L k (pp ν) (ll ν) j : ℚ) : ℝ) * (t • θ) j =
            (∑ j, ((freq C Q q₀ L k (pp ν) (ll ν) j : ℚ) : ℝ) * θ j) * t := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          show _ * (t * θ j) = _
          ring
        have e2 : ∑ j : ι ⊕ ι, (ν (emb j) : ℝ) * pt4 Q L (t • θ) a j =
            ∑ i, (pp ν i : ℝ) * ((rm Q *ᵥ (t • θ)) i / L) +
              (∑ j, (ll ν j : ℝ) * ((t • θ) j / L) - ∑ j, (ll ν j : ℝ) * (a j / L)) := by
          rw [Fintype.sum_sum_type, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          show (ll ν j : ℝ) * (((t • θ) j - a j) / L) = _
          ring
        rw [e2, zero_mul, zero_add, ← e1, hfr]
        ring)
    have hcnt : Fintype.card (ι ⊕ ι) + 1 = D + D + 1 := by rw [hcardJ]
    refine happ.mono (fun _ _ h => h) (le_of_eq ?_) le_rfl le_rfl
    rw [hcnt]
  have hsum := EApp.sum (kbox ι (nk D H K S q₀) ×ˢ res ι L)
    (κ := fun z => ep (-(1 / 2 * bf C (lat z.2) (lat z.2)))) (fun _ _ => ep_norm _) hone
  have hcard : (kbox ι (nk D H K S q₀) ×ˢ res ι L).card = pairs4 D H K S q₀ L := by
    rw [card_product, kbox_card, res_card]
    rfl
  rw [hcard] at hsum
  obtain ⟨J, hJ, c, p, s, h1, h2, h3, h4⟩ := hsum
  refine ⟨J, hJ, c, p, s, h1, h2, h3, fun x t hxt => ?_⟩
  have h5 := h4 x t hxt
  have hu : ∀ i, |(rm Q *ᵥ (t • θ)) i| ≤ S := by
    intro i
    rw [mulVec_smul]
    show |t * (rm Q *ᵥ θ) i| ≤ S
    rw [abs_mul]
    calc |t| * |(rm Q *ᵥ θ) i| ≤ 1 * S := mul_le_mul hxt (hθ i) (abs_nonneg _) zero_le_one
      _ = S := one_mul _
  have hid := lemma_4_4 hQ hiso hq hqQ hC hPL hL hS hs (t • θ) hu
  have hquad : 1 / 2 * bf C (t • θ) (t • θ) +
      1 / 2 * sk C (t • θ - rm Q *ᵥ (t • θ)) (rm Q *ᵥ (t • θ)) =
        t ^ 2 * (1 / 2 * bf C θ θ + 1 / 2 * sk C (θ - rm Q *ᵥ θ) (rm Q *ᵥ θ)) := by
    rw [mulVec_smul, ← smul_sub, bf_smul_left, bf_smul_right, sk_smul_left, sk_smul_right]
    ring
  have heq : ep (-(t ^ 2 * (1 / 2 * bf C θ θ + 1 / 2 * sk C (θ - rm Q *ᵥ θ) (rm Q *ᵥ θ)))) *
      ∑' n, termU χ C (t • θ) n = ∑ z ∈ kbox ι (nk D H K S q₀) ×ˢ res ι L,
        ep (-(1 / 2 * bf C (lat z.2) (lat z.2))) *
          (ep (-(1 / 2 * sk C (t • θ - rm Q *ᵥ (t • θ)) ((1 / (q₀ : ℝ)) • lat z.1))) *
            amp4 C Q χ S q₀ z.1 fun j =>
              (L : ℝ) * (pt4 Q L (t • θ) z.2 j - (round (pt4 Q L (t • θ) z.2 j) : ℝ))) := by
    rw [hid, ← hD, hquad, ← mul_assoc, ← ep_add, neg_add_cancel, ep_zero, one_mul]
    refine Eq.trans ?_ (sum_product _ _ _).symm
    exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => mul_assoc _ _ _
  show ‖ep (-(t ^ 2 * (1 / 2 * bf C θ θ + 1 / 2 * sk C (θ - rm Q *ᵥ θ) (rm Q *ᵥ θ)))) *
    ∑' n, termU χ C (t • θ) n - _‖ ≤ _
  rw [heq]
  exact h5

end ChartApp

/-! ### The quadratic phase -/

/-- The mass constant for `e(λ t²)`, `|λ| ≤ M`. -/
def massQ (g M : ℕ) : ℝ := shellK g (4 * cutC 1 * quadK M 2 * 16) 1 2

theorem quad_app {g M : ℕ} (hg : 5 ≤ g) {lam : ℝ} (hlam : |lam| ≤ M) (n₀ : ℕ) :
    EApp (fun p _ => p = 0) {z | |z.2| ≤ 1} (fun _ t => ep (lam * t ^ 2)) ((2 * 2 ^ n₀ + 1) ^ 2)
      (2 * massQ g M) (2 * massQ g M / 2 ^ n₀) := by
  have hg1 : 1 ≤ g := by omega
  have hc1 := one_le_cutC 1
  -- the bilinear form `λ z z'` on `ℝ^Unit`
  set b : (Unit → ℝ) →ₗ[ℝ] (Unit → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun z z' => lam * (z () * z' ()))
    (fun x y z => by show lam * ((x () + y ()) * z ()) = _; ring)
    (fun s x z => by show lam * (s * x () * z ()) = s * _; ring)
    (fun x y z => by show lam * (x () * (y () + z ())) = _; ring)
    (fun s x z => by show lam * (x () * (s * z ())) = s * _; ring) with hb
  have hbb : ∀ z z', ‖b z z'‖ ≤ M * ‖z‖ * ‖z'‖ := by
    intro z z'
    show ‖lam * (z () * z' ())‖ ≤ _
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hlam (norm_le_pi_norm z ()) (norm_nonneg _) (Nat.cast_nonneg _))
      (norm_le_pi_norm z' ()) (norm_nonneg _) (by positivity)
  set β := b.mkContinuous₂ _ hbb with hβ
  have hβn : ‖β‖ ≤ M := LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg _) _
  have hβa : ∀ z, β z z = lam * (z () * z ()) := fun z => rfl
  have hbump := bump_gev (ι := Unit) hg
  rw [Fintype.card_unit] at hbump
  have hK := one_le_quadK (M := M) (R := 2) (Nat.cast_nonneg _) zero_le_two
  have hΦ : Gev g (4 * cutC 1 * quadK M 2) fun z : Unit → ℝ => bump z * ep (β z z) :=
    hbump.mul_local hg1 hc1 hK (R := 2)
      (fun z hz => (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j => by
        rw [Real.norm_eq_abs]
        exact bump_support hz j)
      (fun n => (ep_contDiff n).comp (quad_contDiff β n))
      (fun z hz n => quad_at hg1 β hβn zero_le_two hz n)
  have hA0 : 0 ≤ 4 * cutC 1 * quadK M 2 := by positivity
  obtain ⟨c, c1, c2⟩ := box_expansion hg1 hA0 hΦ (R := 2) (L := 16)
    (fun z hz j => by
      have h := bump_support (left_ne_zero_of_mul hz) j
      exact_mod_cast h) (by norm_num)
  have hmass : 0 ≤ massQ g M := shellK_nonneg (by positivity) _ _
  have c1' : ∀ n, ∑ v : PhaseShell (Fintype.card Unit + 1) n, ‖c v.1‖ ≤
      massQ g M / ((2 : ℝ) ^ n) ^ 2 := by
    intro n
    have h := c1 2 n
    have e : shellK g (4 * cutC 1 * quadK M 2 * ((16 : ℕ) : ℝ)) (Fintype.card Unit) 2 =
        massQ g M := by
      unfold massQ
      rw [Fintype.card_unit, Nat.cast_ofNat]
    rw [e] at h
    exact h
  have happ := EApp.of_series (S := {z : ℝ × ℝ | |z.2| ≤ 1}) (G := fun p _ => p = 0) hmass c1' n₀
    (fun _ => 0) (fun ν => (ν (emb ()) : ℝ) / 16) (fun _ => 0) (fun _ _ => rfl)
    (f := fun _ t => ep (lam * t ^ 2)) (fun x t ht => by
      have ht1 : |t| ≤ 1 := ht
      obtain ⟨t1, t2⟩ := abs_le.1 ht1
      have h := c2 fun _ => t / 16
      have h0 : round (t / 16) = 0 :=
        round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
      have hval : bump (fun _ : Unit => ((16 : ℕ) : ℝ) * (t / 16 - (round (t / 16) : ℝ))) *
          ep (β (fun _ => ((16 : ℕ) : ℝ) * (t / 16 - (round (t / 16) : ℝ)))
            fun _ => ((16 : ℕ) : ℝ) * (t / 16 - (round (t / 16) : ℝ))) = ep (lam * t ^ 2) := by
        have e : (fun _ : Unit => ((16 : ℕ) : ℝ) * (t / 16 - (round (t / 16) : ℝ))) = fun _ => t := by
          funext _
          rw [h0]
          push_cast
          ring
        rw [e, hβa, bump_one fun _ => ht1, one_mul]
        congr 1
        ring
      have h' : HasSum (fun ν => c ν * ∏ j : Unit, ep ((ν (emb j) : ℝ) * (t / 16)))
          (ep (lam * t ^ 2)) := by
        rw [← hval]
        exact h
      refine h'.congr_fun fun ν => ?_
      rw [Fintype.prod_unique]
      congr 2
      show 0 * x + (ν (emb ()) : ℝ) / 16 * t + 0 = (ν (emb ()) : ℝ) * (t / 16)
      ring)
  exact happ.mono (fun _ _ h => h) (le_of_eq (by rw [Fintype.card_unit])) le_rfl le_rfl

/-! ### The smooth kernel -/

section Kernel

open VonNeumann

/-- `∑ q(n) √|n|`, a fixed constant. -/
def Cq' : ℝ := ∑' n : ℤ, q n * √|(n : ℝ)|

theorem qhalf_summable : Summable fun n : ℤ => q n * √|(n : ℝ)| := by
  have h := (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (q_nonneg n) (Real.sqrt_nonneg _))
    (fun n => ?_) h
  by_cases hn : n = 0
  · subst hn
    rw [Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero]
    positivity
  · have hn1 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    have hq : q n = 16 / (n : ℝ) ^ 2 := if_neg hn
    rw [hq, ← sq_abs, Real.sqrt_eq_rpow, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_sub hn1]
    congr 1
    norm_num

theorem Cq'_nonneg : 0 ≤ Cq' := tsum_nonneg fun n => mul_nonneg (q_nonneg n) (Real.sqrt_nonneg _)

theorem Cq_nonneg : 0 ≤ Cq := tsum_nonneg q_nonneg

/-- The box of kernel modes. -/
def mbox (M : ℕ) : Finset (ℤ × ℤ) := Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M

/-- **The smooth kernel as a finite sum of characters.**  `F` is the kernel in normalized
coordinates; the bounds are those of `Admissible.normalize`. -/
theorem kernel_app [Fact ((0 : ℝ) < 16)] {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {D : ℝ} (hD : 0 ≤ D)
    (h0 : ∀ p, ‖F p‖ ≤ D) (hx : ∀ p, ‖Dxx F p‖ ≤ D) (ht : ∀ p, ‖Dtt F p‖ ≤ D)
    (hxt : ∀ p, ‖Dtt (Dxx F) p‖ ≤ D) {M : ℕ} (hM : 1 ≤ M) :
    EApp (fun _ _ => True) {z | |z.1| ≤ 7 ∧ |z.2| ≤ 1} (fun x t => F (x, t)) ((2 * M + 1) ^ 2)
      (Cq * (Cq * D)) (2 * (Cq * (Cq' * D)) / √M) := by
  have hb := A2_bound hF h0 hx ht hxt
  obtain ⟨hs, _⟩ := coeff_sum hb
  have hM0 : (0 : ℝ) < √M := Real.sqrt_pos.2 (by exact_mod_cast hM)
  -- weights
  have hw : HasSum (fun m : ℤ × ℤ => q m.1 * (q m.2 * D)) (Cq * (Cq * D)) := by
    have h1 := q_summable.hasSum
    have h2 := (q_summable.mul_right D).hasSum
    have h3 := h1.mul h2 (weight_summable D)
    have e : ∑' n, q n * D = Cq * D := tsum_mul_right
    rwa [e] at h3
  have hq0 : ∀ m : ℤ × ℤ, 0 ≤ q m.1 * (q m.2 * D) := fun m =>
    mul_nonneg (q_nonneg _) (mul_nonneg (q_nonneg _) hD)
  have hr : ∀ n : ℤ, 0 ≤ q n * √|(n : ℝ)| := fun n => mul_nonneg (q_nonneg n) (Real.sqrt_nonneg _)
  have hA : Summable fun m : ℤ × ℤ => q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) :=
    qhalf_summable.mul_of_nonneg (q_summable.mul_right D) hr fun n => mul_nonneg (q_nonneg n) hD
  have hB : Summable fun m : ℤ × ℤ => q m.1 * (q m.2 * √|(m.2 : ℝ)| * D) :=
    q_summable.mul_of_nonneg (qhalf_summable.mul_right D) q_nonneg fun n => mul_nonneg (hr n) hD
  have hAs : ∑' m : ℤ × ℤ, q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) = Cq' * (Cq * D) := by
    have h := qhalf_summable.hasSum.mul (q_summable.mul_right D).hasSum hA
    have e : ∑' n, q n * D = Cq * D := tsum_mul_right
    rw [e] at h
    exact h.tsum_eq
  have hBs : ∑' m : ℤ × ℤ, q m.1 * (q m.2 * √|(m.2 : ℝ)| * D) = Cq * (Cq' * D) := by
    have h := q_summable.hasSum.mul (qhalf_summable.mul_right D).hasSum hB
    have e : ∑' n : ℤ, q n * √|(n : ℝ)| * D = Cq' * D := tsum_mul_right
    rw [e] at h
    exact h.tsum_eq
  refine ⟨mbox M, inferInstance, fun m => A2 F m.1.1 m.1.2, fun m => (m.1.1 : ℝ) / 16,
    fun m => (m.1.2 : ℝ) / 16, ?_, ?_, fun _ => trivial, fun x t hxt' => ?_⟩
  · rw [Fintype.card_coe]
    unfold mbox
    rw [card_product, Int.card_Icc, pow_two]
    refine le_of_eq ?_
    congr 1 <;> omega
  · rw [sum_coe_sort (mbox M) fun m => ‖A2 F m.1 m.2‖]
    refine (sum_le_sum fun m _ => hb m.1 m.2).trans ?_
    rw [← hw.tsum_eq]
    exact hw.summable.sum_le_tsum _ fun m _ => hq0 m
  · obtain ⟨hx7, ht1⟩ : |x| ≤ 7 ∧ |t| ≤ 1 := hxt'
    obtain ⟨x1, x2⟩ := abs_le.1 hx7
    obtain ⟨t1, t2⟩ := abs_le.1 ht1
    have hxb : x ∈ VonNeumann.box := ⟨by linarith, by linarith⟩
    have htb : t ∈ VonNeumann.box := ⟨by linarith, by linarith⟩
    have hker := kernel_series hF h0 hx ht hxt hxb htb
    have hch : ∀ (m : ℤ) (y : ℝ), (fourier m (y : AddCircle (16 : ℝ)) : ℂ) = ep ((m : ℝ) / 16 * y) := by
      intro m y
      rw [fourier_coe_apply]
      unfold ep
      congr 1
      push_cast
      ring
    have hterm : ∀ m : ℤ × ℤ, A2 F m.1 m.2 * (fourier m.1 (x : AddCircle (16 : ℝ)) *
        fourier m.2 (t : AddCircle (16 : ℝ))) =
          A2 F m.1 m.2 * ep ((m.1 : ℝ) / 16 * x + (m.2 : ℝ) / 16 * t) := fun m => by
      rw [hch, hch, ← ep_add]
    rw [tsum_congr hterm] at hker
    rw [sum_coe_sort (mbox M) fun m : ℤ × ℤ =>
      A2 F m.1 m.2 * ep ((m.1 : ℝ) / 16 * x + (m.2 : ℝ) / 16 * t)]
    -- the tail
    set f : ℤ × ℤ → ℂ := fun m => A2 F m.1 m.2 * ep ((m.1 : ℝ) / 16 * x + (m.2 : ℝ) / 16 * t) with hf
    have hfn : ∀ m, ‖f m‖ = ‖A2 F m.1 m.2‖ := fun m => by
      simp only [hf]
      rw [norm_mul, ep_norm, mul_one]
    have hfs : Summable f := Summable.of_norm (hs.congr fun m => (hfn m).symm)
    set f' : ℤ × ℤ → ℂ := fun m => if m ∈ mbox M then 0 else f m with hf'
    have hin : HasSum (fun m => if m ∈ mbox M then f m else 0) (∑ m ∈ mbox M, f m) := by
      have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := mbox M)
        (f := fun m => if m ∈ mbox M then f m else 0) fun m hm => if_neg hm
      rwa [sum_congr rfl fun m hm => if_pos hm] at h1
    have hd : HasSum f' (∑' m, f m - ∑ m ∈ mbox M, f m) := by
      refine (hfs.hasSum.sub hin).congr_fun fun m => ?_
      simp only [hf']
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]
    -- each omitted mode has a large index
    have hbd : ∀ m, ‖f' m‖ ≤ (q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) +
        q m.1 * (q m.2 * √|(m.2 : ℝ)| * D)) / √M := by
      intro m
      have hp1 : 0 ≤ q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) :=
        mul_nonneg (hr _) (mul_nonneg (q_nonneg _) hD)
      have hp2 : 0 ≤ q m.1 * (q m.2 * √|(m.2 : ℝ)| * D) :=
        mul_nonneg (q_nonneg _) (mul_nonneg (hr _) hD)
      simp only [hf']
      split_ifs with hm
      · rw [norm_zero]
        positivity
      · rw [hfn, le_div_iff₀ hM0]
        have hb' := hb m.1 m.2
        have hlarge : ∀ n : ℤ, n ∉ Icc (-(M : ℤ)) M → √M ≤ √|(n : ℝ)| := by
          intro n hn
          refine Real.sqrt_le_sqrt ?_
          have h1 : ¬ |n| ≤ (M : ℤ) := fun h => hn (mem_Icc.2 (abs_le.1 h))
          have h2 : (M : ℤ) ≤ |n| := (not_le.1 h1).le
          exact_mod_cast h2
        have hor : m.1 ∉ Icc (-(M : ℤ)) M ∨ m.2 ∉ Icc (-(M : ℤ)) M := by
          by_contra hcon
          push Not at hcon
          exact hm (mem_product.2 hcon)
        rcases hor with h | h
        · have h1 := hlarge _ h
          calc ‖A2 F m.1 m.2‖ * √M ≤ q m.1 * (q m.2 * D) * √|(m.1 : ℝ)| :=
                mul_le_mul hb' h1 hM0.le (hq0 m)
            _ = q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) := by ring
            _ ≤ _ := le_add_of_nonneg_right hp2
        · have h1 := hlarge _ h
          calc ‖A2 F m.1 m.2‖ * √M ≤ q m.1 * (q m.2 * D) * √|(m.2 : ℝ)| :=
                mul_le_mul hb' h1 hM0.le (hq0 m)
            _ = q m.1 * (q m.2 * √|(m.2 : ℝ)| * D) := by ring
            _ ≤ _ := le_add_of_nonneg_left hp1
    have hmaj : Summable fun m : ℤ × ℤ => (q m.1 * √|(m.1 : ℝ)| * (q m.2 * D) +
        q m.1 * (q m.2 * √|(m.2 : ℝ)| * D)) / √M := (hA.add hB).div_const _
    have hns : Summable fun m => ‖f' m‖ :=
      Summable.of_nonneg_of_le (fun m => norm_nonneg _) hbd hmaj
    show ‖F (x, t) - ∑ m ∈ mbox M, f m‖ ≤ _
    rw [hker, ← hd.tsum_eq]
    refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hbd hmaj).trans (le_of_eq ?_))
    rw [tsum_div_const, (hA.hasSum.add hB.hasSum).tsum_eq, hAs, hBs]
    ring

end Kernel

/-! ### Budgets -/

/-- The parameters of the second assertion: `y = log H + log(1/δ) + log(1/ε)`; every integer
parameter is at most `qp c y`. -/
structure Par4 (c : ℕ) where
  D : ℕ
  H : ℕ
  T : ℕ
  q₀ : ℕ
  P : ℕ
  ε : ℝ
  y : ℝ
  hy : 0 ≤ y
  hD : (D : ℝ) ≤ y
  hH : (H : ℝ) ≤ qp c y
  hT : (T : ℝ) ≤ qp c y
  hq : (q₀ : ℝ) ≤ qp c y
  hP : (P : ℝ) ≤ qp c y
  hε : 0 < ε
  hε1 : 1 / ε ≤ qp c y

/-- A nonnegative quasipolynomial function of `Par4`. -/
structure IsQ4 {c : ℕ} (f : Par4 c → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ f p
  bd : ∃ C : ℕ, ∀ p, f p ≤ qp C p.y

/-- An exponent of size `O(1+y)`. -/
def Lin4 {c : ℕ} (n : Par4 c → ℕ) : Prop := ∃ m : ℕ, ∀ p, (n p : ℝ) ≤ m * (1 + p.y)

section Calculus

variable {c : ℕ}

theorem IsQ4.mul {f h : Par4 c → ℝ} (hf : IsQ4 f) (hh : IsQ4 h) : IsQ4 fun p => f p * h p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun p => mul_nonneg (hf.nonneg p) (hh.nonneg p),
    C + C', fun p => mul_le_qp p.hy (hC p) (hh.nonneg p) (hC' p)⟩

theorem IsQ4.add {f h : Par4 c → ℝ} (hf : IsQ4 f) (hh : IsQ4 h) : IsQ4 fun p => f p + h p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun p => add_nonneg (hf.nonneg p) (hh.nonneg p),
    2 + C + C', fun p => add_le_qp p.hy (hC p) (hC' p)⟩

theorem IsQ4.pow {f : Par4 c → ℝ} (hf : IsQ4 f) {n : Par4 c → ℕ} (hn : Lin4 n) :
    IsQ4 fun p => f p ^ n p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨m, hm⟩ := hn
  exact ⟨fun p => pow_nonneg (hf.nonneg p) _,
    m * C + C + 1, fun p => pow_le_qp p.hy (hf.nonneg p) (hC p) (hm p)⟩

theorem IsQ4.of_le {f h : Par4 c → ℝ} (h0 : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ h p) (hh : IsQ4 h) :
    IsQ4 f := by
  obtain ⟨C, hC⟩ := hh.bd
  exact ⟨h0, C, fun p => (hle p).trans (hC p)⟩

theorem q4_const {a : ℝ} (ha : 0 ≤ a) : IsQ4 fun _ : Par4 c => a := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact ⟨fun _ => ha, n, fun p => hn.trans (nat_le_qp n p.hy)⟩

theorem q4_D : IsQ4 fun p : Par4 c => (p.D : ℝ) :=
  ⟨fun _ => Nat.cast_nonneg _, 1, fun p => p.hD.trans self_le_qp⟩

theorem q4_H : IsQ4 fun p : Par4 c => (p.H : ℝ) := ⟨fun _ => Nat.cast_nonneg _, c, fun p => p.hH⟩
theorem q4_T : IsQ4 fun p : Par4 c => (p.T : ℝ) := ⟨fun _ => Nat.cast_nonneg _, c, fun p => p.hT⟩
theorem q4_q : IsQ4 fun p : Par4 c => (p.q₀ : ℝ) := ⟨fun _ => Nat.cast_nonneg _, c, fun p => p.hq⟩
theorem q4_P : IsQ4 fun p : Par4 c => (p.P : ℝ) := ⟨fun _ => Nat.cast_nonneg _, c, fun p => p.hP⟩
theorem q4_ε : IsQ4 fun p : Par4 c => 1 / p.ε :=
  ⟨fun p => (one_div_pos.2 p.hε).le, c, fun p => p.hε1⟩

theorem l4_const (n : ℕ) : Lin4 fun _ : Par4 c => n := ⟨n, fun p => by
  have h1 := p.hy
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith)⟩

theorem l4_D : Lin4 fun p : Par4 c => p.D := ⟨1, fun p => by
  have h1 := p.hD
  rw [Nat.cast_one, one_mul]
  linarith⟩

theorem Lin4.add {n m : Par4 c → ℕ} (hn : Lin4 n) (hm : Lin4 m) : Lin4 fun p => n p + m p := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hm
  refine ⟨a + b, fun p => ?_⟩
  have h1 := ha p
  have h2 := hb p
  push_cast
  linarith

theorem Lin4.mul_const {n : Par4 c → ℕ} (hn : Lin4 n) (g : ℕ) : Lin4 fun p => g * n p := by
  obtain ⟨a, ha⟩ := hn
  refine ⟨g * a, fun p => ?_⟩
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha p) (Nat.cast_nonneg g)

/-- Cast form of a natural-number budget. -/
theorem IsQ4.congr {f h : Par4 c → ℝ} (hf : IsQ4 f) (e : ∀ p, h p = f p) : IsQ4 h := by
  have : h = f := funext e
  rwa [this]

theorem q4_cut : IsQ4 fun p : Par4 c => cutC p.D :=
  ((q4_const (by norm_num : (0 : ℝ) ≤ 144000000)).pow l4_D).congr fun p => by
    show ((4 : ℝ) * 36000000) ^ p.D = (144000000 : ℝ) ^ p.D
    norm_num

/-- The derivative envelope with a quasipolynomial constant and linear order. -/
theorem q4_gB (g : ℕ) {A : Par4 c → ℝ} (hA : IsQ4 A) {n : Par4 c → ℕ} (hn : Lin4 n) :
    IsQ4 fun p => gB g (A p) (n p) := by
  have hN : IsQ4 fun p : Par4 c => (n p : ℝ) := by
    obtain ⟨m, hm⟩ := hn
    refine IsQ4.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_)
      ((q4_const (Nat.cast_nonneg m : (0 : ℝ) ≤ m)).mul ((q4_const zero_le_one).add
        (⟨fun p => p.hy, 1, fun p => self_le_qp⟩ : IsQ4 fun p : Par4 c => p.y)))
    exact hm p
  exact (hA.mul (hN.add (q4_const zero_le_one))).pow ((hn.add (l4_const 1)).mul_const g)

theorem q4_shell (g q : ℕ) {A : Par4 c → ℝ} (hA : IsQ4 A) {n : Par4 c → ℕ} (hn : Lin4 n) :
    IsQ4 fun p => shellK g (A p) (n p) q := by
  have h1 := hn.add (l4_const 1)
  have h2 := h1.add (l4_const q)
  exact ((q4_const (by norm_num : (0 : ℝ) ≤ 5)).pow h1).mul
    ((q4_gB g hA (l4_const 0)).add ((q4_gB g hA h2).mul ((q4_const zero_le_two).pow h2)))

/-- The period `L`. -/
def per4 (H T P : ℕ) : ℕ := 2 * P * (4 * rad4 T H + 1)

theorem q4_rad : IsQ4 fun p : Par4 c => (rad4 p.T p.H : ℝ) :=
  (((q4_const zero_le_two).mul q4_T).add q4_H).congr fun p => by
    unfold rad4
    first
    | (push_cast; done)
    | (push_cast; rfl)
    | (push_cast; ring)

theorem q4_per : IsQ4 fun p : Par4 c => (per4 p.H p.T p.P : ℝ) :=
  (((q4_const zero_le_two).mul q4_P).mul (((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul q4_rad).add
    (q4_const zero_le_one))).congr fun p => by
      unfold per4
      first
      | (push_cast; done)
      | (push_cast; rfl)
      | (push_cast; ring)

theorem q4_quad {M R : Par4 c → ℝ} (hM : IsQ4 M) (hR : IsQ4 R) :
    IsQ4 fun p => quadK (M p) (R p) :=
  (q4_const (by norm_num : (0 : ℝ) ≤ 7)).mul (((q4_const zero_le_two).mul
    ((q4_const zero_le_one).add hM)).mul (((q4_const zero_le_one).add hR).pow (l4_const 2)))

theorem q4_ampK : IsQ4 fun p : Par4 c => ampK p.D p.H p.T p.T p.q₀ := by
  have h4 := q4_const (c := c) (by norm_num : (0 : ℝ) ≤ 4)
  exact (h4.mul ((h4.mul q4_cut).mul ((h4.mul q4_H).mul (q4_cut.mul (q4_q.mul
    ((q4_const zero_le_one).add (q4_D.mul q4_T))))))).mul
      (q4_quad ((q4_const zero_le_two).mul ((q4_D.pow (l4_const 2)).mul q4_H)) q4_rad)

theorem q4_mass (g : ℕ) :
    IsQ4 fun p : Par4 c => mass4 g p.D p.H p.T p.T p.q₀ (per4 p.H p.T p.P) :=
  q4_shell g 2 (q4_ampK.mul q4_per) (l4_D.add l4_D)

theorem q4_nk : IsQ4 fun p : Par4 c => (nk p.D p.H p.T p.T p.q₀ : ℝ) :=
  (q4_q.mul (q4_T.add ((q4_D.mul q4_T).mul q4_H))).congr fun p => by
    unfold nk
    first
    | (push_cast; done)
    | (push_cast; rfl)
    | (push_cast; ring)

theorem q4_pairs :
    IsQ4 fun p : Par4 c => (pairs4 p.D p.H p.T p.T p.q₀ (per4 p.H p.T p.P) : ℝ) :=
  ((((q4_const zero_le_two).mul q4_nk).add (q4_const zero_le_one)).pow l4_D |>.mul
    (q4_per.pow l4_D)).congr fun p => by
      unfold pairs4
      first
      | (push_cast; done)
      | (push_cast; rfl)
      | (push_cast; ring)

theorem q4_massQ (g : ℕ) : IsQ4 fun p : Par4 c => massQ g p.T :=
  q4_shell g 2 ((((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul
    (q4_const (zero_le_one.trans (one_le_cutC 1)))).mul (q4_quad q4_T (q4_const zero_le_two))).mul
      (q4_const (by norm_num : (0 : ℝ) ≤ 16))) (l4_const 1)

end Calculus

/-! ### The approximation of `Q(rt)` and of the kernel -/

section Final

variable {c : ℕ}

/-- The mass of the chart approximation. -/
def pA1 (g : ℕ) (p : Par4 c) : ℝ :=
  pairs4 p.D p.H p.T p.T p.q₀ (per4 p.H p.T p.P) *
    (2 * mass4 g p.D p.H p.T p.T p.q₀ (per4 p.H p.T p.P))

/-- The mass of the approximation of the quadratic phase. -/
def pA2 (g : ℕ) (p : Par4 c) : ℝ := 2 * massQ g p.T

theorem q4_A1 (g : ℕ) : IsQ4 (pA1 (c := c) g) := q4_pairs.mul ((q4_const zero_le_two).mul (q4_mass g))

theorem q4_A2 (g : ℕ) : IsQ4 (pA2 (c := c) g) := (q4_const zero_le_two).mul (q4_massQ g)

/-- The size required of `2^n₀`: the errors of both truncations are then at most `ε/(4H+4)`. -/
def pX (g : ℕ) (p : Par4 c) : ℝ :=
  1 + (4 * (p.H : ℝ) + 4) * (1 / p.ε) * (pA1 g p + pA1 g p * pA2 g p)

theorem q4_X (g : ℕ) : IsQ4 (pX (c := c) g) :=
  (q4_const zero_le_one).add (((((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul q4_H).add
    (q4_const (by norm_num : (0 : ℝ) ≤ 4))).mul q4_ε).mul
      ((q4_A1 g).add ((q4_A1 g).mul (q4_A2 g))))

/-- The size required of `√M` for the smooth kernel. -/
def pY (g : ℕ) (p : Par4 c) : ℝ :=
  1 + 2 * (1 / p.ε) * (pA1 g p * pA2 g p * (2 * (VonNeumann.Cq * (Cq' * p.H))))

theorem q4_Y (g : ℕ) : IsQ4 (pY (c := c) g) :=
  (q4_const zero_le_one).add (((q4_const zero_le_two).mul q4_ε).mul
    (((q4_A1 g).mul (q4_A2 g)).mul ((q4_const zero_le_two).mul ((q4_const Cq_nonneg).mul
      ((q4_const Cq'_nonneg).mul q4_H)))))

/-- **The combined approximation.**  `f₁` is the chart factor, `f₂` the quadratic phase, `lin` a
character times a unimodular constant, and `F` the smooth kernel. -/
theorem combine {G₁ : ℝ → ℝ → Prop} {S : Set (ℝ × ℝ)} {f₁ f₂ lin F : ℝ → ℝ → ℂ} {N₁ N₂ N₄ : ℕ}
    {A₁ A₂ A₄ e₁ e₂ e₄ ε Hr : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (he₄ : 0 ≤ e₄) (h₁ : EApp G₁ S f₁ N₁ A₁ e₁) (h₂ : EApp (fun p _ => p = 0) S f₂ N₂ A₂ e₂)
    (b₂ : ∀ x t, (x, t) ∈ S → ‖f₂ x t‖ ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) {s₀ : ℝ}
    (hlin : ∀ x t, lin x t = ω * ep (s₀ * t)) (h₄ : EApp (fun _ _ => True) S F N₄ A₄ e₄)
    (b₄ : ∀ x t, (x, t) ∈ S → ‖F x t‖ ≤ Hr) (hHr : 0 ≤ Hr)
    (herr : (e₁ + A₁ * e₂) * Hr + A₁ * A₂ * e₄ ≤ ε) :
    EApp (fun _ _ => True) S (fun x t => F x t * (f₁ x t * f₂ x t * lin x t)) (N₁ * N₂ * N₄)
      (A₁ * A₂ * A₄) ε := by
  have k1 := EApp.mul (G'' := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) hA₁ he₂ h₁ h₂ b₂ he₁
  have hl : EApp (fun _ _ => True) S lin 1 1 0 := by
    refine ⟨Unit, inferInstance, fun _ => ω, fun _ => 0, fun _ => s₀, by rw [Fintype.card_unit],
      ?_, fun _ => trivial, fun x t _ => ?_⟩
    · show ∑ _j : Unit, ‖ω‖ ≤ 1
      rw [Fintype.sum_unique, hω]
    · show ‖lin x t - ∑ _j : Unit, ω * ep (0 * x + s₀ * t)‖ ≤ 0
      rw [Fintype.sum_unique, hlin, zero_mul, zero_add, sub_self, norm_zero]
  have bl : ∀ x t, (x, t) ∈ S → ‖lin x t‖ ≤ 1 := fun x t _ => by
    rw [hlin, norm_mul, hω, ep_norm, one_mul]
  have e12 : 0 ≤ e₁ * 1 + A₁ * e₂ := by positivity
  have k2 := EApp.mul (G'' := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (mul_nonneg hA₁ hA₂)
    le_rfl k1 hl bl e12
  have k3 := EApp.mul (G'' := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (by positivity : 0 ≤ A₁ * A₂ * 1) he₄ k2 h₄ b₄ (by positivity)
  have k4 := k3.mono (G' := fun _ _ => True) (fun _ _ h => h) (N' := N₁ * N₂ * N₄)
    (le_of_eq (by ring)) (A' := A₁ * A₂ * A₄) (le_of_eq (by ring)) (ε' := ε) (by
      refine le_trans (le_of_eq ?_) herr
      ring)
  obtain ⟨J, hJ, cc, p, s, h1, h2, h3, h4⟩ := k4
  refine ⟨J, hJ, cc, p, s, h1, h2, h3, fun x t hx => ?_⟩
  have h5 := h4 x t hx
  have e : F x t * (f₁ x t * f₂ x t * lin x t) = f₁ x t * f₂ x t * lin x t * F x t := mul_comm _ _
  show ‖F x t * (f₁ x t * f₂ x t * lin x t) - _‖ ≤ ε
  rw [e]
  exact h5

/-- The ordinary quadratic form, linear form and horizontal map of `u ↦ Q(ru)`. -/
def lineB (lam : ℝ) : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun z e => lam * (z * e))
  (fun x y z => by ring) (fun s x z => by show lam * (s * x * z) = s * (lam * (x * z)); ring)
  (fun x y z => by ring) (fun s x z => by show lam * (x * (s * z)) = s * (lam * (x * z)); ring)

def lineV {ι : Type} [Fintype ι] (θ : ι → ℝ) : ℝ →ₗ[ℝ] (ι → ℝ) := LinearMap.toSpanSingleton ℝ _ θ

def lineb (β : ℝ) : ℝ →ₗ[ℝ] ℝ := LinearMap.toSpanSingleton ℝ ℝ β

/-- `u ↦ Q(ru)` is a chart in the sense of Lemma 4.3. -/
theorem lineB_apply (lam z e : ℝ) : lineB lam z e = lam * (z * e) := rfl

theorem lineV_apply {ι : Type} [Fintype ι] (θ : ι → ℝ) (u : ℝ) : lineV θ u = u • θ := rfl

theorem lineb_apply (β u : ℝ) : lineb β u = u * β := rfl

theorem eval_mchart {ι : Type} [Fintype ι] (Qt : Atom ι) (r u : ℝ) :
    Qt.eval (r * u) = Qt.c * mchart (lineB (r ^ 2 * Qt.lam)) (lineb (r * Qt.β)) (lineV (r • Qt.θ))
      Qt.C Qt.χ u := by
  have h1 : Qt.hv (r * u) = u • (r • Qt.θ) := by
    funext i
    show Qt.θ i * (r * u) = u * (r * Qt.θ i)
    ring
  have h2 : Qt.lam * (r * u) ^ 2 + Qt.β * (r * u) = r ^ 2 * Qt.lam * (u * u) + u * (r * Qt.β) := by
    ring
  unfold Atom.eval mchart
  rw [h1, h2, lineB_apply, lineV_apply, lineb_apply, mul_assoc]

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.6, second assertion.**  Fix the Gevrey order `g` and the radius `ρ` of the support of
`ζ`.  There is a constant `K₀` such that the following holds with
`X = qp K₀ (log H + log(1/δ) + log(1/ε))`.  Let `Qt` be the `t`-factor of a term of (4), of
complexity at most `H`, let `w` be a kernel on `I = [a, a+r)` with constant at most `H`, and suppose
the Fourier transform of `ζ(u) Qt(ru)` is at least `3δ/4` somewhere (`A_r ≥ δ`).  Then:

* `Qt(rt) = c e(Λ t² + r β t) · R(t)`, where `Λ = r² λ*` satisfies `|Λ| ≤ X`, `λ*` is the
  combination of `λ` and `θ ⊗ θ` given by the rational projection `Ps` of height at most `X`, and
  `R` is within `ε` of a sum of at most `X` characters `e(r (σ·θ) t)`, `σ` rational of height at
  most `X`;
* in normalized coordinates, `w(x,t) Qt(t)` is within `ε`, for `|x| ≤ 7`, `|t| ≤ 1`, of a sum of
  at most `X` characters of `(x,t)`, of total mass at most `X`. -/
theorem lemma_4_6_second [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ K₀ : ℕ, ∀ {ι : Type} [Fintype ι] {H : ℕ} {Qt : Atom ι} {ζ : ℝ → ℂ} {a r δ ε : ℝ}
      {w : ℝ → ℝ → ℂ}, Cx g H Qt → 0 < r → VonNeumann.Admissible a r H w → Continuous ζ →
      (∀ u, ‖ζ u‖ ≤ H) → (∀ u u', ‖ζ u - ζ u'‖ ≤ H * ‖u - u'‖) → (∀ u, ρ < ‖u‖ → ζ u = 0) →
      0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
      (∃ ξ : ℝ, 3 * δ / 4 ≤ ‖ft (fun u => ζ u * Qt.eval (r * u)) ξ‖) →
      ∃ (X : ℕ) (Ps : Matrix ι ι ℚ),
        (X : ℝ) ≤ qp K₀ (Real.log H + Real.log (1 / δ) + Real.log (1 / ε)) ∧
        (∀ i j, BH X (Ps i j)) ∧
        |r ^ 2 * (Qt.lam + (1 / 2 * bf Qt.C Qt.θ Qt.θ +
          1 / 2 * sk Qt.C (Qt.θ - rm Ps *ᵥ Qt.θ) (rm Ps *ᵥ Qt.θ)))| ≤ (X : ℝ) ∧
        EApp (fun p s => p = 0 ∧ ∃ σ : ι → ℚ, (∀ j, BH X (σ j)) ∧ s = ∑ j, (σ j : ℝ) * (r * Qt.θ j))
          {z | |z.2| ≤ 1}
          (fun _ t => ep (-(t ^ 2 * (1 / 2 * bf Qt.C (r • Qt.θ) (r • Qt.θ) +
            1 / 2 * sk Qt.C (r • Qt.θ - rm Ps *ᵥ (r • Qt.θ)) (rm Ps *ᵥ (r • Qt.θ))))) *
              ∑' n, termU Qt.χ Qt.C (t • (r • Qt.θ)) n) X X ε ∧
        EApp (fun _ _ => True) {z | |z.1| ≤ 7 ∧ |z.2| ≤ 1}
          (fun x t => w (a + r * x) (r * t) * Qt.eval (r * t)) X X ε := by
  obtain ⟨K₁, h43⟩ := lemma_4_3 ℝ g hρ
  -- the constant bounding all integer parameters
  set c₁ := 2 + K₁ + 1 with hc₁
  set c₂ := 1 * c₁ + c₁ + 1 with hc₂
  set c := 1 * c₂ + c₂ + 1 with hc
  -- the budgets
  obtain ⟨C₁, b1⟩ := ((((q4_pairs (c := c)).mul (((q4_const zero_le_two).mul
    ((q4_const zero_le_two).mul (q4_X g))).add (q4_const zero_le_one) |>.pow
      ((l4_D.add l4_D).add (l4_const 1))))).mul ((((q4_const zero_le_two).mul
        ((q4_const zero_le_two).mul (q4_X g))).add (q4_const zero_le_one)).pow (l4_const 2))).mul
          ((((q4_const zero_le_two).mul (((q4_Y g).pow (l4_const 2)).add (q4_const zero_le_one))).add
            (q4_const zero_le_one)).pow (l4_const 2)) |>.bd
  obtain ⟨C₂, b2⟩ := (((q4_A1 (c := c) g).mul (q4_A2 g)).mul ((q4_const Cq_nonneg).mul
    ((q4_const Cq_nonneg).mul q4_H))).bd
  obtain ⟨C₃, b3⟩ := (((((q4_const (c := c) zero_le_two).mul q4_per).mul (q4_q.mul q4_q)).mul
    q4_P).mul ((((q4_D.mul (((q4_const zero_le_two).mul (q4_X g)).mul q4_T)).add
      ((q4_const zero_le_two).mul (q4_X g))).add (q4_D.mul (((q4_const zero_le_one).add q4_T).mul
        (q4_D.mul (((q4_const zero_le_two).mul q4_H).mul q4_nk))))).add
          (q4_const zero_le_one))).bd
  obtain ⟨C₄, b4⟩ := ((q4_pairs (c := c)).mul (((q4_const zero_le_two).mul
    ((q4_const zero_le_two).mul (q4_X g))).add (q4_const zero_le_one) |>.pow
      ((l4_D.add l4_D).add (l4_const 1)))).bd
  obtain ⟨C₅, b5⟩ := (q4_A1 (c := c) g).bd
  refine ⟨2 + (2 + (2 + (2 + (2 + (2 + C₁ + C₂) + C₃) + C₄) + C₅) + c) + 1, ?_⟩
  intro ι _ H Qt ζ a r δ ε w hQt hr hw cζ hζ hζL hζ0 hδ hδ1 hε hε1 ⟨ξ, hξ⟩
  have hH2 := hQt.base
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  -- Lemma 4.3 for `ζ(u) Q(ru)`
  have hbig : ∃ ξ₀ : ℝ, 3 * δ / 4 ≤ ‖ft (fun z => ζ z * mchart (lineB (r ^ 2 * Qt.lam))
      (lineb (r * Qt.β)) (lineV (r • Qt.θ)) Qt.C Qt.χ z) ξ₀‖ := by
    refine ⟨ξ, hξ.trans (le_of_eq ?_)⟩
    have e : ft (fun u => ζ u * Qt.eval (r * u)) ξ = Qt.c * ft (fun z => ζ z *
        mchart (lineB (r ^ 2 * Qt.lam)) (lineb (r * Qt.β)) (lineV (r • Qt.θ)) Qt.C Qt.χ z) ξ := by
      unfold ft
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ep (-inner ℝ z ξ) * (ζ z * Qt.eval (r * z)) = Qt.c * (ep (-inner ℝ z ξ) * (ζ z * _))
      rw [eval_mchart]
      ring
    rw [e, norm_mul, hQt.unit, one_mul]
  obtain ⟨Ps, H', hH', _, _, hPs, hiso, hslow, heff⟩ := h43 hH2 hQt.dim hQt.height hQt.supp hQt.gev
    (fun x y => by show r ^ 2 * Qt.lam * (x * y) = r ^ 2 * Qt.lam * (y * x); ring) cζ hζ hζL hζ0 hδ
    hδ1 hbig
  set y₀ := Real.log H + Real.log (1 / δ) with hy₀
  set y := y₀ + Real.log (1 / ε) with hy
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hy₀0 : 0 ≤ y₀ := add_nonneg hlogH hlogδ
  have hy0 : 0 ≤ y := add_nonneg hy₀0 hlogε
  have hD : (Fintype.card ι : ℝ) ≤ y := hQt.dim.trans (by rw [hy, hy₀]; linarith)
  -- `T` dominates the output of Lemma 4.3
  set T : ℕ := ⌈qp K₁ y₀⌉₊ with hT
  have hTge : qp K₁ y₀ ≤ T := Nat.le_ceil _
  have hT1 : 1 ≤ T := Nat.one_le_ceil_iff.2 (qp_pos _ _)
  have hqy : qp K₁ y₀ ≤ qp K₁ y := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by linarith) (by rw [hy]; linarith) _
  have hTq : (T : ℝ) ≤ qp c₁ y := by
    refine (Nat.ceil_lt_add_one (qp_pos _ _).le).le.trans ?_
    exact add_le_qp hy0 hqy (one_le_qp 1 hy0)
  have hPsT : ∀ i j, BH T (Ps i j) := fun i j => (hPs i j).mono (by
    have h1 : (H' : ℝ) ≤ T := hH'.trans hTge
    exact_mod_cast h1)
  have hHq : (H : ℝ) ≤ qp 1 y := by
    refine (le_qp_log (by omega)).trans (Real.exp_le_exp.2 ?_)
    rw [Nat.cast_one, one_mul, one_mul, pow_one, pow_one, hy, hy₀]
    linarith
  have hDl : (Fintype.card ι : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + y) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have sq_bound : ∀ {B : ℕ}, (B : ℝ) ≤ qp c₁ y → ∀ {P : ℕ}, P ≤ B ^ Fintype.card (ι × ι) →
      (P : ℝ) ≤ qp c y := by
    intro B hB P hP
    have h1 := pow_le_qp hy0 (Nat.cast_nonneg B) hB hDl
    have h2 := pow_le_qp hy0 (pow_nonneg (Nat.cast_nonneg B) _) h1 hDl
    refine le_trans ?_ h2
    rw [← pow_mul, ← Fintype.card_prod]
    exact_mod_cast hP
  have hc₁c : c₁ ≤ c := by omega
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period hQt.height
  obtain ⟨q₀, hq, hqT, hqQ⟩ := exists_period hPsT
  have hεq : 1 / ε ≤ qp 1 y := by
    have h0 : 0 < 1 / ε := one_div_pos.2 hε
    calc 1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log h0).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_one, one_mul, pow_one, hy]
        linarith
  set p : Par4 c := ⟨Fintype.card ι, H, T, q₀, P, ε, y, hy0, hD,
    hHq.trans (qp_mono (by omega) hy0), hTq.trans (qp_mono hc₁c hy0), sq_bound hTq hqT,
    sq_bound (hHq.trans (qp_mono (by omega) hy0)) hPH, hε, hεq.trans (qp_mono (by omega) hy0)⟩
    with hp
  set D := Fintype.card ι with hDdef
  set L := per4 H T P with hLdef
  have hPL : 2 * P ∣ L := Dvd.intro _ rfl
  have hL : 4 * rad4 T H < L := by
    rw [hLdef]
    show 4 * rad4 T H < 2 * P * (4 * rad4 T H + 1)
    calc 4 * rad4 T H < 1 * (4 * rad4 T H + 1) := by omega
      _ ≤ 2 * P * (4 * rad4 T H + 1) := Nat.mul_le_mul_right _ (by omega)
  -- masses and truncation indices
  set A₁ := pA1 g p with hA₁
  set A₂ := pA2 g p with hA₂
  have hA₁0 : 0 ≤ A₁ := (q4_A1 g).nonneg p
  have hA₂0 : 0 ≤ A₂ := (q4_A2 g).nonneg p
  have hXdef : pX g p = 1 + (4 * (H : ℝ) + 4) * (1 / ε) * (A₁ + A₁ * A₂) := rfl
  have hε0 : 0 ≤ 1 / ε := (one_div_pos.2 hε).le
  have hX1 : 1 ≤ pX g p := by
    rw [hXdef]
    have : 0 ≤ (4 * (H : ℝ) + 4) * (1 / ε) * (A₁ + A₁ * A₂) := by positivity
    linarith
  obtain ⟨n₀, hn1, hn2⟩ := exists_two_pow hX1
  have h2n0 : (0 : ℝ) < 2 ^ n₀ := by positivity
  -- both truncation errors
  have hsplit : (4 * (H : ℝ) + 4) * (A₁ + A₁ * A₂) ≤ ε * 2 ^ n₀ := by
    have h1 : (4 * (H : ℝ) + 4) * (1 / ε) * (A₁ + A₁ * A₂) ≤ 2 ^ n₀ := by
      rw [hXdef] at hn1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : ε * ((4 * (H : ℝ) + 4) * (1 / ε) * (A₁ + A₁ * A₂)) =
        (4 * (H : ℝ) + 4) * (A₁ + A₁ * A₂) * (ε * (1 / ε)) := by ring
    rw [h3, mul_one_div_cancel hε.ne', mul_one] at h2
    exact h2
  have he12 : (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) * (4 * H + 4) ≤ ε := by
    have h1 : (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) * (4 * H + 4) =
        (4 * (H : ℝ) + 4) * (A₁ + A₁ * A₂) / 2 ^ n₀ := by ring
    rw [h1, div_le_iff₀ h2n0]
    exact hsplit
  have he0 : 0 ≤ A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀) := by positivity
  -- the chart
  have hθ : ∀ i, |(rm Ps *ᵥ (r • Qt.θ)) i| ≤ T := by
    intro i
    have h1 := hslow 1 i
    rw [norm_one, mul_one] at h1
    have h2 : slo Ps (lineV (r • Qt.θ)) 1 = rm Ps *ᵥ (r • Qt.θ) := by
      show rm Ps *ᵥ ((1 : ℝ) • (r • Qt.θ)) = _
      rw [one_smul]
    rw [h2] at h1
    exact h1.trans hTge
  have happ1 := chart_app hg hQt.height hPsT hiso (by omega) hq hP hqQ hPC hPL hL hT1 hQt.gev
    hQt.supp hθ n₀
  rw [← hDdef] at happ1
  -- the effective quadratic coefficient
  set Λ := r ^ 2 * (Qt.lam + (1 / 2 * bf Qt.C Qt.θ Qt.θ +
    1 / 2 * sk Qt.C (Qt.θ - rm Ps *ᵥ Qt.θ) (rm Ps *ᵥ Qt.θ))) with hΛ
  set q2 := 1 / 2 * bf Qt.C (r • Qt.θ) (r • Qt.θ) +
    1 / 2 * sk Qt.C (r • Qt.θ - rm Ps *ᵥ (r • Qt.θ)) (rm Ps *ᵥ (r • Qt.θ)) with hq2
  have hΛq : Λ = r ^ 2 * Qt.lam + q2 := by
    rw [hΛ, hq2, mulVec_smul, ← smul_sub, bf_smul_left, bf_smul_right, sk_smul_left, sk_smul_right]
    ring
  have hΛT : |Λ| ≤ T := by
    have h1 := heff 1 1
    rw [norm_one, mul_one, mul_one] at h1
    have h2 : effB (lineB (r ^ 2 * Qt.lam)) Qt.C (lineV (r • Qt.θ)) Ps 1 1 = Λ := by
      have hV : lineV (r • Qt.θ) (1 : ℝ) = r • Qt.θ := one_smul ℝ _
      rw [hΛq]
      unfold effB fas slo
      rw [hV]
      show r ^ 2 * Qt.lam * (1 * 1) + _ + _ = _
      rw [hq2]
      ring
    rw [h2] at h1
    exact h1.trans hTge
  have happ2 := quad_app hg hΛT n₀
  -- the smooth kernel
  set Yr := pY g p with hYr
  have hY1 : 1 ≤ Yr := by
    have h1 : 0 ≤ 2 * (1 / ε) * (A₁ * A₂ * (2 * (VonNeumann.Cq * (Cq' * H)))) := by
      have := Cq_nonneg
      have := Cq'_nonneg
      positivity
    show (1 : ℝ) ≤ 1 + 2 * (1 / ε) * (A₁ * A₂ * (2 * (VonNeumann.Cq * (Cq' * H))))
    linarith
  set M : ℕ := ⌈Yr ^ 2⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.2 (pow_pos (by linarith) 2)
  have hsM : Yr ≤ √M := by
    refine Real.le_sqrt_of_sq_le ?_
    exact Nat.le_ceil _
  have hsM0 : 0 < √(M : ℝ) := by linarith
  obtain ⟨hGd, k0, kx, kt, kxt, _⟩ := hw.normalize hr
  have happ4 := kernel_app hGd (Nat.cast_nonneg H) k0 kx kt kxt hM1
  -- combine
  have hsub : ∀ z : ℝ × ℝ, z ∈ {z : ℝ × ℝ | |z.1| ≤ 7 ∧ |z.2| ≤ 1} → z ∈ {z : ℝ × ℝ | |z.2| ≤ 1} :=
    fun z hz => hz.2
  have restr : ∀ {G : ℝ → ℝ → Prop} {f : ℝ → ℝ → ℂ} {N : ℕ} {A e : ℝ},
      EApp G {z | |z.2| ≤ 1} f N A e → EApp G {z | |z.1| ≤ 7 ∧ |z.2| ≤ 1} f N A e := by
    rintro G f N A e ⟨J, hJ, cc, pp, s, h1, h2, h3, h4⟩
    exact ⟨J, hJ, cc, pp, s, h1, h2, h3, fun x t hx => h4 x t (hsub _ hx)⟩
  have hCq := Cq_nonneg
  have hCq' := Cq'_nonneg
  have he4 : A₁ * A₂ * (2 * (VonNeumann.Cq * (Cq' * H)) / √M) ≤ ε / 2 := by
    set Z := A₁ * A₂ * (2 * (VonNeumann.Cq * (Cq' * H))) with hZ
    have hYZ : 2 * (1 / ε) * Z ≤ √M := by
      have h1 : Yr = 1 + 2 * (1 / ε) * Z := rfl
      linarith
    have h2 := mul_le_mul_of_nonneg_left hYZ hε.le
    have h3 : ε * (2 * (1 / ε) * Z) = 2 * Z * (ε * (1 / ε)) := by ring
    rw [h3, mul_one_div_cancel hε.ne', mul_one] at h2
    have h4 : A₁ * A₂ * (2 * (VonNeumann.Cq * (Cq' * H)) / √M) = Z / √M := by
      rw [hZ]
      ring
    rw [h4, div_le_iff₀ hsM0]
    linarith
  have hE1 : (pairs4 D H T T q₀ L : ℝ) * (2 * mass4 g D H T T q₀ L / 2 ^ n₀) = A₁ / 2 ^ n₀ := by
    have h1 : A₁ = pairs4 D H T T q₀ L * (2 * mass4 g D H T T q₀ L) := rfl
    rw [h1]
    ring
  have hfinal := combine (f₁ := fun _ t => ep (-(t ^ 2 * q2)) *
      ∑' n, termU Qt.χ Qt.C (t • (r • Qt.θ)) n) (f₂ := fun _ t => ep (Λ * t ^ 2))
    (lin := fun _ t => Qt.c * ep (r * Qt.β * t)) (F := fun x t => w (a + r * x) (r * t))
    (ε := ε) (Hr := H) hA₁0 hA₂0 (by rw [hE1]; positivity) (div_nonneg hA₂0 h2n0.le)
    (by positivity)
    (restr happ1) (restr happ2) (fun x t _ => (ep_norm _).le) hQt.unit (s₀ := r * Qt.β)
    (fun x t => rfl) happ4 (fun x t _ => k0 (x, t)) (Nat.cast_nonneg H) (by
      rw [hE1]
      have h1 : (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) * H ≤ ε / 4 := by
        have : (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) * 4 ≥ 0 := by positivity
        linarith
      have h2 : A₂ / 2 ^ n₀ = 2 * massQ g T / 2 ^ n₀ := rfl
      linarith)
  -- the outputs are quasipolynomial
  have n2n : ((2 : ℝ) * 2 ^ n₀ + 1) ≤ 2 * (2 * pX g p) + 1 := by linarith
  have hbase : 0 ≤ 2 * (2 * pX g p) + 1 := by linarith
  have nM : ((2 : ℝ) * M + 1) ≤ 2 * (Yr ^ 2 + 1) + 1 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Yr ^ 2)).le
    linarith
  have o1 : ((cnt4 D H T T q₀ L n₀ * (2 * 2 ^ n₀ + 1) ^ 2 * (2 * M + 1) ^ 2 : ℕ) : ℝ) ≤ qp C₁ y := by
    refine le_trans ?_ (b1 p)
    unfold cnt4
    push_cast
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) n2n _) (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (by positivity) n2n _) (by positivity) ?_)
      (pow_le_pow_left₀ (by positivity) nM _) (by positivity) ?_
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _)) (pow_nonneg hbase _)
  have o2 : A₁ * A₂ * (VonNeumann.Cq * (VonNeumann.Cq * H)) ≤ qp C₂ y := b2 p
  have n2n' : (((2 : ℕ) ^ n₀ : ℕ) : ℝ) ≤ 2 * pX g p := by
    push_cast
    exact hn2
  have o3 : ((hgt4 D H T T q₀ P L n₀ : ℕ) : ℝ) ≤ qp C₃ y := by
    refine le_trans ?_ (b3 p)
    have e : ((hgt4 D H T T q₀ P L n₀ : ℕ) : ℝ) = 2 * (L : ℝ) * ((q₀ : ℝ) * q₀) * P *
        ((D : ℝ) * ((((2 : ℕ) ^ n₀ : ℕ) : ℝ) * T) + (((2 : ℕ) ^ n₀ : ℕ) : ℝ) +
          D * ((1 + (T : ℝ)) * (D * (2 * (H : ℝ) * (nk D H T T q₀ : ℕ)))) + 1) := by
      unfold hgt4 fden fabs
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (D : ℝ) * ((((2 : ℕ) ^ n₀ : ℕ) : ℝ) * T) ≤ D * (2 * pX g p * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2n' (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    exact add_le_add (add_le_add (add_le_add h1 n2n') le_rfl) le_rfl
  have o4 : ((cnt4 D H T T q₀ L n₀ : ℕ) : ℝ) ≤ qp C₄ y := by
    refine le_trans ?_ (b4 p)
    unfold cnt4
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n2n _) (Nat.cast_nonneg _)
  have o5 : A₁ ≤ qp C₅ y := b5 p
  have o6 : (T : ℝ) ≤ qp c y := p.hT
  -- one integer above everything
  set B₀ : ℝ := qp C₁ y + qp C₂ y + qp C₃ y + qp C₄ y + qp C₅ y + qp c y with hB₀
  have p1 := qp_pos C₁ y
  have p2 := qp_pos C₂ y
  have p3 := qp_pos C₃ y
  have p4 := qp_pos C₄ y
  have p5 := qp_pos C₅ y
  have p6 := qp_pos c y
  set X : ℕ := ⌈B₀⌉₊ with hXn
  have hXge : B₀ ≤ X := Nat.le_ceil _
  have hXle : (X : ℝ) ≤ qp (2 + (2 + (2 + (2 + (2 + (2 + C₁ + C₂) + C₃) + C₄) + C₅) + c) + 1) y := by
    have hs0 : 0 ≤ B₀ := by
      rw [hB₀]
      linarith
    refine (Nat.ceil_lt_add_one hs0).le.trans ?_
    exact add_le_qp hy0 (add_le_qp hy0 (add_le_qp hy0 (add_le_qp hy0 (add_le_qp hy0
      (add_le_qp hy0 le_rfl le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (one_le_qp 1 hy0)
  have hTX : T ≤ X := by
    have h1 : (T : ℝ) ≤ X := le_trans (by rw [hB₀]; linarith) hXge
    exact_mod_cast h1
  have hgX : hgt4 D H T T q₀ P L n₀ ≤ X := by
    have h1 : ((hgt4 D H T T q₀ P L n₀ : ℕ) : ℝ) ≤ X := le_trans (by rw [hB₀]; linarith) hXge
    exact_mod_cast h1
  have hc4X : cnt4 D H T T q₀ L n₀ ≤ X := by
    have h1 : ((cnt4 D H T T q₀ L n₀ : ℕ) : ℝ) ≤ X := le_trans (by rw [hB₀]; linarith) hXge
    exact_mod_cast h1
  have hc1X : cnt4 D H T T q₀ L n₀ * (2 * 2 ^ n₀ + 1) ^ 2 * (2 * M + 1) ^ 2 ≤ X := by
    have h1 : ((cnt4 D H T T q₀ L n₀ * (2 * 2 ^ n₀ + 1) ^ 2 * (2 * M + 1) ^ 2 : ℕ) : ℝ) ≤ X :=
      le_trans (by rw [hB₀]; linarith) hXge
    exact_mod_cast h1
  refine ⟨X, Ps, hXle, fun i j => (hPsT i j).mono hTX, ?_, ?_, ?_⟩
  · exact hΛT.trans (by exact_mod_cast hTX)
  · refine happ1.mono ?_ hc4X ?_ ?_
    · rintro pp s ⟨h1, σ, h2, h3⟩
      exact ⟨h1, σ, fun j => (h2 j).mono hgX, h3⟩
    · exact le_trans (by
        show A₁ ≤ B₀
        rw [hB₀]
        linarith) hXge
    · rw [hE1]
      have h1 : 0 ≤ A₁ * (A₂ / 2 ^ n₀) := by positivity
      have h2 : 0 ≤ (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) * (4 * H) := by positivity
      have h3 : 0 ≤ (A₁ / 2 ^ n₀ + A₁ * (A₂ / 2 ^ n₀)) := he0
      linarith
  · have h := hfinal.mono (G' := fun _ _ => True) (fun _ _ h => h) hc1X
      (le_trans (by rw [hB₀]; linarith : A₁ * A₂ * (VonNeumann.Cq * (VonNeumann.Cq * H)) ≤ B₀) hXge)
      (le_refl ε)
    obtain ⟨J, hJ, cc, pp, s, h1, h2, h3, h4⟩ := h
    refine ⟨J, hJ, cc, pp, s, h1, h2, h3, fun x t hx => ?_⟩
    have h5 := h4 x t hx
    have e : Qt.eval (r * t) = ep (-(t ^ 2 * q2)) * (∑' n, termU Qt.χ Qt.C (t • (r • Qt.θ)) n) *
        ep (Λ * t ^ 2) * (Qt.c * ep (r * Qt.β * t)) := by
      rw [eval_mchart]
      unfold mchart
      rw [lineB_apply, lineV_apply, lineb_apply]
      have e1 : r ^ 2 * Qt.lam * (t * t) + t * (r * Qt.β) =
          -(t ^ 2 * q2) + Λ * t ^ 2 + r * Qt.β * t := by
        rw [hΛq]
        ring
      rw [e1, ep_add (-(t ^ 2 * q2) + Λ * t ^ 2), ep_add (-(t ^ 2 * q2))]
      ring
    show ‖w (a + r * x) (r * t) * Qt.eval (r * t) - _‖ ≤ ε
    rw [e]
    exact h5

/-- **The separated form.**  Characters of `(x,t)` are products of characters of
`y_a = x + i_a t` and `y_b = x + i_b t`; multiplying an atom by a character of `y` and a unimodular
constant only changes its linear coefficient and constant. -/
theorem char_split {ia ib : ℝ} (h : ia ≠ ib) (p s x t : ℝ) :
    ep (p * x + s * t) = ep ((p * ib - s) / (ib - ia) * (x + ia * t)) *
      ep ((s - p * ia) / (ib - ia) * (x + ib * t)) := by
  have h0 : ib - ia ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [← ep_add]
  congr 1
  first
  | (field_simp; done)
  | (field_simp; ring)

/-- An atom times a character. -/
def modAtom {ι : Type} [Fintype ι] (ψ : Atom ι) (s : ℝ) : Atom ι := { ψ with β := ψ.β + s }

theorem modAtom_eval {ι : Type} [Fintype ι] (ψ : Atom ι) (s y : ℝ) :
    (modAtom ψ s).eval y = ψ.eval y * ep (s * y) := by
  show ψ.c * ep (ψ.lam * y ^ 2 + (ψ.β + s) * y) * ∑' n, termU ψ.χ ψ.C (ψ.hv y) n =
    ψ.c * ep (ψ.lam * y ^ 2 + ψ.β * y) * (∑' n, termU ψ.χ ψ.C (ψ.hv y) n) * ep (s * y)
  rw [show ψ.lam * y ^ 2 + (ψ.β + s) * y = (ψ.lam * y ^ 2 + ψ.β * y) + s * y by ring, ep_add]
  ring

theorem modAtom_cx {ι : Type} [Fintype ι] {g H : ℕ} {ψ : Atom ι} (h : Cx g H ψ) (s : ℝ) :
    Cx g H (modAtom ψ s) := ⟨h.base, h.dim, h.height, h.supp, h.gev, h.unit⟩

/-- **The kernel of the bilinear form as a separated sum of atoms** (Lemma 4.6).  From the
approximation of `w(x,t) Q(t)` by characters, for all `(x,t)` with `|x| ≤ 7`, `|t| ≤ 1` in
normalized coordinates; `ψ_a, ψ_b` are bounded by one. -/
theorem separated_kernel {ι κ : Type} [Fintype ι] [Fintype κ] {ψa : Atom ι} {ψb : Atom κ}
    (ba : ∀ y, ‖ψa.eval y‖ ≤ 1) (bb : ∀ y, ‖ψb.eval y‖ ≤ 1) {ia ib : ℝ} (hab : ia ≠ ib)
    {S : Set (ℝ × ℝ)} {k : ℝ → ℝ → ℂ} {N : ℕ} {A ε : ℝ}
    (h : EApp (fun _ _ => True) S k N A ε) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (sa sb : J → ℝ), Fintype.card J ≤ N ∧
      ∑ j, ‖c j‖ ≤ A ∧ ∀ x t, (x, t) ∈ S →
        ‖k x t * (ψa.eval (x + ia * t) * ψb.eval (x + ib * t)) -
          ∑ j, c j * ((modAtom ψa (sa j)).eval (x + ia * t) *
            (modAtom ψb (sb j)).eval (x + ib * t))‖ ≤ ε := by
  obtain ⟨J, hJ, c, p, s, h1, h2, _, h4⟩ := h
  refine ⟨J, hJ, c, fun j => (p j * ib - s j) / (ib - ia), fun j => (s j - p j * ia) / (ib - ia),
    h1, h2, fun x t hx => ?_⟩
  set Ya := ψa.eval (x + ia * t) with hYa
  set Yb := ψb.eval (x + ib * t) with hYb
  have e : ∑ j, c j * ((modAtom ψa ((p j * ib - s j) / (ib - ia))).eval (x + ia * t) *
      (modAtom ψb ((s j - p j * ia) / (ib - ia))).eval (x + ib * t)) =
        (∑ j, c j * ep (p j * x + s j * t)) * (Ya * Yb) := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [modAtom_eval, modAtom_eval, char_split hab (p j) (s j) x t]
    ring
  rw [e, ← sub_mul, norm_mul]
  have hY : ‖Ya * Yb‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (ba _) (norm_nonneg _) (bb _)
  calc _ ≤ ‖k x t - ∑ j, c j * ep (p j * x + s j * t)‖ * 1 :=
        mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    _ ≤ ε := by
        rw [mul_one]
        exact h4 x t hx

end Final

end

end TrilinearHilbert.Manuscript.Weyl
