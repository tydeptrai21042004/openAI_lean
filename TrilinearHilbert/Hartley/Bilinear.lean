/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TrilinearHilbert.Hartley.Clarkson

/-!
# Corollaries 11 and 12: consequences of the theorem of Lacey and Thiele

The theorem of Lacey and Thiele on the bilinear Hilbert transform is **not** proved here.  It is the statement `LaceyThiele`, and it is an
explicit hypothesis of the two main results of this file.

* **`hartley_bilinear`** — Corollary 11: the bilinear operator of Hartley type is bounded for `1 < p₁, p₂ ≤ ∞` and `2/3 < r < ∞`;
* **`hartley_wiener`** — Corollary 12: for three functions, with the norm of the Wiener algebra `∫ |𝓕 f₃|` on the third one.  The slopes
  are not ordered, so by `truncHar_perm` the third function can be any of the three.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set FourierTransform
open scoped ENNReal NNReal SchwartzMap

/-- The theorem of Lacey and Thiele (Annals of Math. 149 (1999), Theorem 1), as a statement: for `α ≠ 0, -1` the operator
`p.v. ∫ f₁(x - t) f₂(x + α t) dt / t` is bounded from `L^p₁ × L^p₂` to `L^r` for `1 < p₁, p₂ ≤ ∞`, `1/r = 1/p₁ + 1/p₂`, `2/3 < r < ∞`. -/
def LaceyThiele : Prop := ∀ α : ℝ, α ≠ 0 → α ≠ -1 → ∀ p₁ p₂ r : ℝ≥0∞, 1 < p₁ → 1 < p₂ → p₁⁻¹ + p₂⁻¹ = r⁻¹ → 2 / 3 < r → r ≠ ⊤ →
  ∃ C : ℝ≥0, PVBound (trunc ![1, -α]) ![p₁, p₂] r C

variable {ι : Type*} [Fintype ι]

/-! ### Scaling, reflection and permutation -/

theorem trunc_scale {c : ℝ} (hc : 0 < c) (b : ι → ℝ) (f : ι → ℝ → ℂ) (x δ : ℝ) :
    trunc (fun j => c * b j) f x δ = trunc b f x (c * δ) := by
  unfold trunc
  rw [← integral_indicator (setMeas δ), ← integral_indicator (setMeas (c * δ))]
  have h := Measure.integral_comp_mul_left
    ({t : ℝ | c * δ < |t|}.indicator fun t => (∏ j, f j (x - b j * t)) / (t : ℂ)) c
  rw [abs_of_pos (inv_pos.2 hc)] at h
  have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e : ∀ t, {t : ℝ | δ < |t|}.indicator (fun t => (∏ j, f j (x - c * b j * t)) / (t : ℂ)) t =
      (c : ℂ) * {t : ℝ | c * δ < |t|}.indicator (fun t => (∏ j, f j (x - b j * t)) / (t : ℂ)) (c * t) := by
    intro t
    by_cases ht : δ < |t|
    · have h1 : t ∈ {t : ℝ | δ < |t|} := ht
      have h2 : c * t ∈ {t : ℝ | c * δ < |t|} := by
        show c * δ < |c * t|
        rw [abs_mul, abs_of_pos hc]; exact mul_lt_mul_of_pos_left ht hc
      rw [indicator_of_mem h1, indicator_of_mem h2]
      have e1 : ∏ j, f j (x - b j * (c * t)) = ∏ j, f j (x - c * b j * t) :=
        Finset.prod_congr rfl fun j _ => by congr 1; ring
      rw [e1, Complex.ofReal_mul, mul_div_assoc', mul_div_mul_left _ _ c0]
    · have h1 : t ∉ {t : ℝ | δ < |t|} := ht
      have h2 : c * t ∉ {t : ℝ | c * δ < |t|} := by
        show ¬ c * δ < |c * t|
        rw [abs_mul, abs_of_pos hc]; exact fun h => ht (lt_of_mul_lt_mul_left h hc.le)
      rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]
  simp only [e]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ c0, one_mul]

theorem trunc_neg_slope (b : ι → ℝ) (f : ι → ℝ → ℂ) (x δ : ℝ) : trunc (fun j => -b j) f x δ = -trunc b f x δ := by
  unfold trunc
  rw [← integral_indicator (setMeas δ), ← integral_indicator (setMeas δ), ← integral_neg_eq_self, ← integral_neg]
  congr 1
  funext t
  by_cases ht : δ < |t|
  · have h1 : t ∈ {t : ℝ | δ < |t|} := ht
    have h2 : -t ∈ {t : ℝ | δ < |t|} := by simpa using ht
    rw [indicator_of_mem h1, indicator_of_mem h2]
    push_cast
    simp only [neg_mul_neg, div_neg]
  · have h1 : t ∉ {t : ℝ | δ < |t|} := ht
    have h2 : -t ∉ {t : ℝ | δ < |t|} := by simpa using ht
    rw [indicator_of_notMem h1, indicator_of_notMem h2, neg_zero]

/-- The operator of Hartley type does not change when slopes and functions are permuted together. -/
theorem truncHar_perm (σ : Equiv.Perm ι) (a : ι → ℝ) (f : ι → ℝ → ℂ) (x δ : ℝ) :
    truncHar (fun j => a (σ j)) (fun j => f (σ j)) x δ = truncHar a f x δ := by
  unfold truncHar
  congr 1
  funext t
  congr 1
  exact Equiv.prod_comp σ fun j => tau (f j) (a j * t) x

theorem PVBound.scale {b : ι → ℝ} {p : ι → ℝ≥0∞} {r C : ℝ≥0∞} (h : PVBound (trunc b) p r C) {c : ℝ} (hc : 0 < c) :
    PVBound (trunc fun j => c * b j) p r C := by
  intro f _
  obtain ⟨g, h1, h2⟩ := h f trivial
  refine ⟨g, fun x => ?_, h2⟩
  simp only [trunc_scale hc]
  refine (h1 x).comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h3 : Tendsto (fun δ : ℝ => c * δ) (𝓝 0) (𝓝 (c * 0)) := (continuous_const_mul c).tendsto 0
    rw [mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos hc hδ

theorem PVBound.neg {b : ι → ℝ} {p : ι → ℝ≥0∞} {r C : ℝ≥0∞} (h : PVBound (trunc b) p r C) : PVBound (trunc fun j => -b j) p r C := by
  intro f _
  obtain ⟨g, h1, h2⟩ := h f trivial
  refine ⟨-g, fun x => ?_, ?_⟩
  · simp only [trunc_neg_slope]
    exact (h1 x).neg
  · rwa [eLpNorm_neg]

theorem PVBound.mono {S : (ι → ℝ → ℂ) → ℝ → ℝ → ℂ} {p : ι → ℝ≥0∞} {r C D : ℝ≥0∞} (h : PVBound S p r C) (hCD : C ≤ D) :
    PVBound S p r D := fun f hf => by
  obtain ⟨g, h1, h2⟩ := h f hf
  exact ⟨g, h1, h2.trans (by gcongr)⟩

/-- The theorem of Lacey and Thiele for two arbitrary slopes. -/
theorem LaceyThiele.slopes (LT : LaceyThiele) {b : Fin 2 → ℝ} (hb : ∀ j, b j ≠ 0) (hi : b 0 ≠ b 1) {p₁ p₂ r : ℝ≥0∞} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (hr : p₁⁻¹ + p₂⁻¹ = r⁻¹) (hr1 : 2 / 3 < r) (hr2 : r ≠ ⊤) : ∃ C : ℝ≥0, PVBound (trunc b) ![p₁, p₂] r C := by
  have b0 := hb 0
  have b1 := hb 1
  obtain ⟨C, hC⟩ := LT (-(b 1 / b 0)) (neg_ne_zero.2 (div_ne_zero b1 b0))
    (fun h => hi (by have := neg_injective h; rw [div_eq_one_iff_eq b0] at this; exact this.symm)) p₁ p₂ r h1 h2 hr hr1 hr2
  refine ⟨C, ?_⟩
  rcases lt_or_gt_of_ne b0 with h | h
  · have h3 := (hC.scale (neg_pos.2 h)).neg
    have e : (fun j => -(-b 0 * (![1, - -(b 1 / b 0)] : Fin 2 → ℝ) j)) = b := by
      funext j
      fin_cases j
      · simp
      · simp; field_simp
    rwa [e] at h3
  · have h3 := hC.scale h
    have e : (fun j => b 0 * (![1, - -(b 1 / b 0)] : Fin 2 → ℝ) j) = b := by
      funext j
      fin_cases j
      · simp
      · simp; field_simp
    rwa [e] at h3

/-- **Corollary 11**, from the theorem of Lacey and Thiele. -/
theorem hartley_bilinear (LT : LaceyThiele) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) {p₁ p₂ r : ℝ≥0∞} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (hr : p₁⁻¹ + p₂⁻¹ = r⁻¹) (hr1 : 2 / 3 < r) (hr2 : r ≠ ⊤) :
    ∃ C : ℝ≥0, PVBound (truncHar a) ![p₁, p₂] r C := by
  have h : ∀ s : Finset (Fin 2), ∃ C : ℝ≥0, PVBound (trunc fun j => sg s j * a j) ![p₁, p₂] r C := fun s =>
    LT.slopes (slopes_ne ha s) (fun e => by have := slopes_inj ha hi s e; exact absurd this (by decide)) h1 h2 hr hr1 hr2
  choose C hC using h
  have hp : ∀ j, 1 ≤ (![p₁, p₂] : Fin 2 → ℝ≥0∞) j := by intro j; fin_cases j <;> simp [h1.le, h2.le]
  have r0 : r ≠ 0 := (lt_of_le_of_lt zero_le hr1).ne'
  have hs : ∀ s : Finset (Fin 2), PVBound (trunc fun j => sg s j * a j) ![p₁, p₂] r ((∑ s, C s : ℝ≥0) : ℝ≥0∞) := fun s =>
    (hC s).mono (by exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
  have h := transfer_upper_kappa (fun j => (ha j).ne') hp r0 hr2 hs
  refine ⟨(kappa ![p₁, p₂] r).toNNReal * ∑ s, C s, ?_⟩
  rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal (kappa_ne_top _ _)]

/-! ### Modulation -/

/-- `exp (2 π i y)`. -/
def ex (y : ℝ) : ℂ := Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I)

theorem ex_add (y z : ℝ) : ex (y + z) = ex y * ex z := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_norm (y : ℝ) : ‖ex y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex_continuous : Continuous ex := by unfold ex; fun_prop

theorem ex_lip (y z : ℝ) : ‖ex y - ex z‖ ≤ 2 * Real.pi * |y - z| := by
  have e : ex y - ex z = ex z * (ex (y - z) - 1) := by
    rw [mul_sub, mul_one, ← ex_add]; congr 2; ring
  rw [e, norm_mul, ex_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (y - z))
  rw [mul_comm Complex.I] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

theorem ex_growth (η : ℝ) : (fun y : ℝ => ex (η * y)).HasTemperateGrowth := by
  have h : (fun y : ℝ => 2 * Real.pi * (η * y)).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The modulation of a Schwartz function. -/
def modul (η : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => ex (η * y)) f

theorem modul_apply (η : ℝ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) : modul η f y = ex (η * y) * f y := by
  rw [modul, SchwartzMap.smulLeftCLM_apply_apply (ex_growth η), smul_eq_mul]

theorem eLpNorm_modul (η : ℝ) (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) : eLpNorm (modul η f) p volume = eLpNorm f p volume := by
  refine eLpNorm_congr_norm_ae (modul η f).continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [modul_apply, norm_mul, ex_norm, one_mul]

/-- The product with a character is nice, with a constant of linear growth. -/
theorem nice_ex {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) (c : ℝ) : Nice (K * (1 + 2 * Real.pi * |c|)) fun t => F t * ex (c * t) := by
  have hK := h.nonneg
  have hp : 0 ≤ 2 * Real.pi * |c| := by positivity
  refine ⟨by positivity, fun s t => ?_, fun t => ?_⟩
  · have e : F s * ex (c * s) - F t * ex (c * t) = (F s - F t) * ex (c * s) + F t * (ex (c * s) - ex (c * t)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ex_norm, mul_one]
    have h1 := h.lip s t
    have h2 : ‖F t‖ * ‖ex (c * s) - ex (c * t)‖ ≤ K * (2 * Real.pi * (|c| * |s - t|)) := by
      refine mul_le_mul (h.bdd t) ((ex_lip _ _).trans (le_of_eq ?_)) (norm_nonneg _) hK
      rw [← mul_sub, abs_mul]
    calc _ ≤ K * |s - t| + K * (2 * Real.pi * (|c| * |s - t|)) := add_le_add h1 h2
      _ = _ := by ring
  · rw [norm_mul, ex_norm, mul_one]
    have h2 : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    calc _ ≤ K * (1 + t ^ 2)⁻¹ := h.dec t
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ h2
        nlinarith

/-! ### Minkowski's integral inequality with a weight -/

theorem minkowski_weight {w : ℝ → ℝ≥0∞} (hw : Measurable w) {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : Measurable fun z : ℝ × ℝ => Φ z.1 z.2) {r : ℝ}
    (hr : 1 ≤ r) {D : ℝ≥0∞} (hD : ∀ ξ, (∫⁻ x, Φ x ξ ^ r) ^ (1 / r) ≤ D) :
    (∫⁻ x, (∫⁻ ξ, w ξ * Φ x ξ) ^ r) ^ (1 / r) ≤ (∫⁻ ξ, w ξ) * D := by
  have r0 : 0 < r := by linarith
  set W := ∫⁻ ξ, w ξ
  have hD' : ∀ ξ, ∫⁻ x, Φ x ξ ^ r ≤ D ^ r := fun ξ => by
    have h := ENNReal.rpow_le_rpow (hD ξ) r0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel r0.ne', ENNReal.rpow_one] at h
  have hΦx : ∀ x, Measurable (Φ x) := fun x => hΦ.comp measurable_prodMk_left
  have hold : ∀ x, (∫⁻ ξ, w ξ * Φ x ξ) ^ r ≤ W ^ (r - 1) * ∫⁻ ξ, w ξ * Φ x ξ ^ r := by
    intro x
    rcases hr.eq_or_lt with rfl | hr1
    · simp
    let r' : ℝ := r / (r - 1)
    have hrr : r'.HolderConjugate r := (Real.HolderConjugate.conjExponent hr1).symm
    have r1 : 0 < r - 1 := by linarith
    have r'0 : 0 < r' := div_pos r0 r1
    have e : ∀ ξ, w ξ * Φ x ξ = w ξ ^ (1 / r') * (w ξ ^ (1 / r) * Φ x ξ) := fun ξ => by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), one_div, one_div, hrr.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrr (f := fun ξ => w ξ ^ (1 / r')) (g := fun ξ => w ξ ^ (1 / r) * Φ x ξ)
      (hw.pow_const _).aemeasurable ((hw.pow_const _).mul (hΦx x)).aemeasurable
    have e1 : ∀ ξ, (w ξ ^ (1 / r')) ^ r' = w ξ := fun ξ => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel r'0.ne', ENNReal.rpow_one]
    have e2 : ∀ ξ, (w ξ ^ (1 / r) * Φ x ξ) ^ r = w ξ * Φ x ξ ^ r := fun ξ => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ r0.le, ← ENNReal.rpow_mul, one_div_mul_cancel r0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, e1, e2, ← e] at h
    have h' := ENNReal.rpow_le_rpow h r0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ r0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel r0.ne', ENNReal.rpow_one] at h'
    refine h'.trans (le_of_eq ?_)
    congr 2
    show 1 / (r / (r - 1)) * r = r - 1
    field_simp
  have total : ∫⁻ x, (∫⁻ ξ, w ξ * Φ x ξ) ^ r ≤ (W * D) ^ r := by
    have mj : Measurable fun z : ℝ × ℝ => w z.2 * Φ z.1 z.2 ^ r := (hw.comp measurable_snd).mul (hΦ.pow_const r)
    calc _ ≤ ∫⁻ x, W ^ (r - 1) * ∫⁻ ξ, w ξ * Φ x ξ ^ r := lintegral_mono hold
      _ = W ^ (r - 1) * ∫⁻ x, ∫⁻ ξ, w ξ * Φ x ξ ^ r := lintegral_const_mul _ mj.lintegral_prod_right'
      _ = W ^ (r - 1) * ∫⁻ ξ, ∫⁻ x, w ξ * Φ x ξ ^ r := by rw [lintegral_lintegral_swap mj.aemeasurable]
      _ = W ^ (r - 1) * ∫⁻ ξ, w ξ * ∫⁻ x, Φ x ξ ^ r := by
          congr 1
          exact lintegral_congr fun ξ => lintegral_const_mul _ ((hΦ.comp measurable_prodMk_right).pow_const r)
      _ ≤ W ^ (r - 1) * ∫⁻ ξ, w ξ * D ^ r := by gcongr with ξ; exact hD' ξ
      _ = W ^ (r - 1) * W * D ^ r := by rw [lintegral_mul_const _ hw, mul_assoc]
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ r0.le]
          congr 1
          have h := ENNReal.rpow_add_of_nonneg (x := W) (r - 1) 1 (by linarith) zero_le_one
          rw [sub_add_cancel, ENNReal.rpow_one] at h
          exact h.symm
  calc _ ≤ ((W * D) ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow total (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel r0.ne', ENNReal.rpow_one]

/-! ### The trilinear transform with one function in the Wiener algebra -/

/-- The norm of the Wiener algebra, `∫ |𝓕 f|`. -/
def wnorm (f : 𝓢(ℝ, ℂ)) : ℝ≥0∞ := ∫⁻ ξ, ‖(𝓕 f : 𝓢(ℝ, ℂ)) ξ‖ₑ

theorem inversion (f : 𝓢(ℝ, ℂ)) (y : ℝ) : f y = ∫ ξ, (𝓕 f : 𝓢(ℝ, ℂ)) ξ * ex (y * ξ) := by
  have h : (𝓕⁻ (𝓕 f) : 𝓢(ℝ, ℂ)) y = f y := by rw [fourierInv_fourier_eq]
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  funext ξ
  rw [smul_eq_mul, mul_comm]
  congr 2

/-- The bilinear transform of the modulated functions. -/
def modT (b₀ b₁ b₂ : ℝ) (f₀ f₁ : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : ℂ := pv fun t => f₀ (x - b₀ * t) * f₁ (x - b₁ * t) * ex (-(b₂ * ξ) * t)

theorem modT_eq {b₀ : ℝ} (h0 : b₀ ≠ 0) (b₁ b₂ : ℝ) (f₀ f₁ : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    modT b₀ b₁ b₂ f₀ f₁ x ξ = ex (-(ξ * b₂ / b₀ * x)) * T ![b₀, b₁] (fun j => (![modul (ξ * b₂ / b₀) f₀, f₁] : Fin 2 → 𝓢(ℝ, ℂ)) j) x := by
  unfold modT T pv
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext t
  have e : ∀ t, f₀ (x - b₀ * t) * f₁ (x - b₁ * t) * ex (-(b₂ * ξ) * t) =
      ex (-(ξ * b₂ / b₀ * x)) * ∏ j, (![modul (ξ * b₂ / b₀) f₀, f₁] : Fin 2 → 𝓢(ℝ, ℂ)) j (x - (![b₀, b₁] : Fin 2 → ℝ) j * t) := by
    intro t
    rw [Fin.prod_univ_two]
    show _ = ex (-(ξ * b₂ / b₀ * x)) * (modul (ξ * b₂ / b₀) f₀ (x - b₀ * t) * f₁ (x - b₁ * t))
    rw [modul_apply, show -(b₂ * ξ) * t = -(ξ * b₂ / b₀ * x) + ξ * b₂ / b₀ * (x - b₀ * t) by field_simp; ring, ex_add]
    ring
  beta_reduce
  rw [e t, e (-t)]
  ring

theorem modT_meas (b₀ b₁ b₂ : ℝ) (f₀ f₁ : 𝓢(ℝ, ℂ)) : Measurable fun z : ℝ × ℝ => modT b₀ b₁ b₂ f₀ f₁ z.1 z.2 := by
  let F : (ℝ × ℝ) × ℝ → ℂ := fun z => f₀ (z.1.1 - b₀ * z.2) * f₁ (z.1.1 - b₁ * z.2) * ex (-(b₂ * z.1.2) * z.2)
  have hF : Continuous F := by
    have h0 := f₀.continuous
    have h1 := f₁.continuous
    have h2 := ex_continuous
    show Continuous fun z : (ℝ × ℝ) × ℝ => f₀ (z.1.1 - b₀ * z.2) * f₁ (z.1.1 - b₁ * z.2) * ex (-(b₂ * z.1.2) * z.2)
    fun_prop
  have h : Measurable fun z : (ℝ × ℝ) × ℝ => (F (z.1, z.2) - F (z.1, -z.2)) / (z.2 : ℂ) := by
    refine Measurable.div (Measurable.sub ?_ ?_) (Complex.measurable_ofReal.comp measurable_snd)
    · exact hF.measurable.comp (by fun_prop)
    · exact hF.measurable.comp (by fun_prop)
  exact ((h.stronglyMeasurable.integral_prod_right' (ν := volume)).const_mul _).measurable

/-- The trilinear transform as an average of bilinear transforms. -/
theorem T_eq_average {b : Fin 3 → ℝ} (hb : ∀ j, b j ≠ 0) (f : Fin 3 → 𝓢(ℝ, ℂ)) (x : ℝ) :
    T b (fun j => f j) x = ∫ ξ, (𝓕 (f 2) : 𝓢(ℝ, ℂ)) ξ * ex (x * ξ) * modT (b 0) (b 1) (b 2) (f 0) (f 1) x ξ := by
  obtain ⟨K, hK⟩ := nice_prod ![f 0, f 1] x (b := ![b 0, b 1]) (by intro j; fin_cases j; exacts [hb 0, hb 1])
  let P : ℝ → ℂ := fun t => f 0 (x - b 0 * t) * f 1 (x - b 1 * t)
  have hP : Nice K P := by
    have e : (fun t => ∏ j, (![f 0, f 1] : Fin 2 → 𝓢(ℝ, ℂ)) j (x - (![b 0, b 1] : Fin 2 → ℝ) j * t)) = P := by
      funext t; rw [Fin.prod_univ_two]; rfl
    rwa [e] at hK
  set h : 𝓢(ℝ, ℂ) := 𝓕 (f 2)
  let Q : ℝ → ℝ → ℂ := fun ξ t => P t * ex (-(b 2 * ξ) * t)
  have hQ : ∀ ξ, Nice (K * (1 + 2 * Real.pi * |-(b 2 * ξ)|)) (Q ξ) := fun ξ => nice_ex hP _
  have ih : ∀ c : ℝ, Integrable fun ξ => h ξ * ex (c * ξ) := fun c =>
    h.integrable.mul_bdd (c := 1) (ex_continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => (ex_norm _).le)
  have inner : ∀ t, ∏ j, f j (x - b j * t) = ∫ ξ, h ξ * ex (x * ξ) * Q ξ t := by
    intro t
    rw [Fin.prod_univ_three, inversion (f 2) (x - b 2 * t), ← integral_const_mul]
    congr 1
    funext ξ
    show P t * (h ξ * ex ((x - b 2 * t) * ξ)) = h ξ * ex (x * ξ) * (P t * ex (-(b 2 * ξ) * t))
    rw [show (x - b 2 * t) * ξ = x * ξ + -(b 2 * ξ) * t by ring, ex_add]
    ring
  have iQ : ∀ t, Integrable fun ξ => h ξ * ex (x * ξ) * Q ξ t := fun t => by
    have h1 := (ih (x - b 2 * t)).const_mul (P t)
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    show P t * (h ξ * ex ((x - b 2 * t) * ξ)) = h ξ * ex (x * ξ) * (P t * ex (-(b 2 * ξ) * t))
    rw [show (x - b 2 * t) * ξ = x * ξ + -(b 2 * ξ) * t by ring, ex_add]
    ring
  let R : ℝ → ℝ → ℂ := fun t ξ => h ξ * ex (x * ξ) * ((Q ξ t - Q ξ (-t)) / (t : ℂ))
  have hR : ∀ t, (∏ j, f j (x - b j * t) - ∏ j, f j (x - b j * -t)) / (t : ℂ) = ∫ ξ, R t ξ := by
    intro t
    rw [inner t, inner (-t), ← integral_sub (iQ t) (iQ (-t)), ← integral_div]
    congr 1
    funext ξ
    show _ = h ξ * ex (x * ξ) * ((Q ξ t - Q ξ (-t)) / (t : ℂ))
    ring
  have jR : Integrable (Function.uncurry R) (volume.prod volume) := by
    have cP : Continuous P := hP.continuous
    have cQ : Continuous fun z : ℝ × ℝ => Q z.2 z.1 := by
      have h2 := ex_continuous
      show Continuous fun z : ℝ × ℝ => P z.1 * ex (-(b 2 * z.2) * z.1)
      fun_prop
    have mR : AEStronglyMeasurable (Function.uncurry R) (volume.prod volume) := by
      have m1 : Measurable fun z : ℝ × ℝ => h z.2 * ex (x * z.2) :=
        ((h.continuous.comp continuous_snd).mul (ex_continuous.comp (by fun_prop))).measurable
      have m2 : Measurable fun z : ℝ × ℝ => (Q z.2 z.1 - Q z.2 (-z.1)) / (z.1 : ℂ) := by
        refine Measurable.div (cQ.measurable.sub ?_) (Complex.measurable_ofReal.comp measurable_fst)
        exact (cQ.comp (f := fun z : ℝ × ℝ => (-z.1, z.2)) (by fun_prop)).measurable
      exact (m1.mul m2).aestronglyMeasurable
    have g1 : Integrable fun ξ : ℝ => ‖h ξ‖ * (1 + 2 * Real.pi * |-(b 2 * ξ)|) := by
      have a1 : Integrable fun ξ : ℝ => ‖h ξ‖ := (h.integrable (μ := volume)).norm
      have a2 := (h.integrable_pow_mul (volume : Measure ℝ) 1).const_mul (2 * Real.pi * |b 2|)
      refine (a1.add a2).congr (Eventually.of_forall fun ξ => ?_)
      show ‖h ξ‖ + 2 * Real.pi * |b 2| * (‖ξ‖ ^ 1 * ‖h ξ‖) = ‖h ξ‖ * (1 + 2 * Real.pi * |-(b 2 * ξ)|)
      rw [abs_neg, abs_mul, Real.norm_eq_abs, pow_one]; ring
    have g2 := (dom_integrable K).mul_prod g1
    refine g2.mono' mR (Eventually.of_forall fun z => ?_)
    show ‖h z.2 * ex (x * z.2) * ((Q z.2 z.1 - Q z.2 (-z.1)) / (z.1 : ℂ))‖ ≤
      4 * K * (1 + z.1 ^ 2)⁻¹ * (‖h z.2‖ * (1 + 2 * Real.pi * |-(b 2 * z.2)|))
    rw [norm_mul, norm_mul, ex_norm, mul_one]
    calc _ ≤ ‖h z.2‖ * (4 * (K * (1 + 2 * Real.pi * |-(b 2 * z.2)|)) * (1 + z.1 ^ 2)⁻¹) := by
          gcongr; exact (hQ z.2).pair z.1
      _ = _ := by ring
  unfold T pv
  simp only [hR]
  rw [integral_integral_swap jR, ← integral_const_mul]
  congr 1
  funext ξ
  show (2 : ℂ)⁻¹ * ∫ t, h ξ * ex (x * ξ) * ((Q ξ t - Q ξ (-t)) / (t : ℂ)) = _
  rw [integral_const_mul]
  show _ = h ξ * ex (x * ξ) * ((2 : ℂ)⁻¹ * ∫ t, (Q ξ t - Q ξ (-t)) / (t : ℂ))
  ring

/-- The bound for the trilinear transform with arbitrary slopes. -/
theorem trilinear_wiener (LT : LaceyThiele) {b : Fin 3 → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) {p₁ p₂ r : ℝ≥0∞} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (hr : p₁⁻¹ + p₂⁻¹ = r⁻¹) (hr1 : 1 ≤ r) (hr2 : r ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Fin 3 → 𝓢(ℝ, ℂ), eLpNorm (T b fun j => f j) r volume ≤
      C * (eLpNorm (f 0) p₁ volume * eLpNorm (f 1) p₂ volume * wnorm (f 2)) := by
  have r23 : 2 / 3 < r := lt_of_lt_of_le (by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]; norm_num) hr1
  have hb' : ∀ j, (![b 0, b 1] : Fin 2 → ℝ) j ≠ 0 := by intro j; fin_cases j; exacts [hb 0, hb 1]
  obtain ⟨C, hC⟩ := LT.slopes hb' (fun e => absurd (hi (show b 0 = b 1 from e)) (by decide)) h1 h2 hr r23 hr2
  refine ⟨C, fun f => ?_⟩
  have r0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr1).ne'
  have ρ1 : 1 ≤ r.toReal := by
    have h := ENNReal.toReal_mono hr2 hr1
    simpa using h
  have ρ0 : 0 < r.toReal := by linarith
  set D : ℝ≥0∞ := C * (eLpNorm (f 0) p₁ volume * eLpNorm (f 1) p₂ volume)
  have slice : ∀ ξ, (∫⁻ x, ‖modT (b 0) (b 1) (b 2) (f 0) (f 1) x ξ‖ₑ ^ r.toReal) ^ (1 / r.toReal) ≤ D := by
    intro ξ
    let g : Fin 2 → 𝓢(ℝ, ℂ) := ![modul (ξ * b 2 / b 0) (f 0), f 1]
    obtain ⟨u, u1, u2⟩ := hC g trivial
    have e : u = T ![b 0, b 1] fun j => g j := funext fun x => tendsto_nhds_unique (u1 x) (tendsto_T g hb' x)
    rw [e, eLpNorm_eq_lintegral_rpow_enorm_toReal r0 hr2 (T_meas g _).aestronglyMeasurable, Fin.prod_univ_two] at u2
    have e2 : ∀ x, ‖modT (b 0) (b 1) (b 2) (f 0) (f 1) x ξ‖ₑ = ‖T ![b 0, b 1] (fun j => g j) x‖ₑ := fun x => by
      rw [modT_eq (hb 0), enorm_mul, ← ofReal_norm (ex _), ex_norm, ENNReal.ofReal_one, one_mul]
    simp only [e2]
    refine u2.trans (le_of_eq ?_)
    show (C : ℝ≥0∞) * (eLpNorm (modul (ξ * b 2 / b 0) (f 0)) p₁ volume * eLpNorm (f 1) p₂ volume) = D
    rw [eLpNorm_modul]
  have mw : Measurable fun ξ => ‖(𝓕 (f 2) : 𝓢(ℝ, ℂ)) ξ‖ₑ := (𝓕 (f 2) : 𝓢(ℝ, ℂ)).continuous.enorm.measurable
  have mk := minkowski_weight mw (Φ := fun x ξ => ‖modT (b 0) (b 1) (b 2) (f 0) (f 1) x ξ‖ₑ)
    (modT_meas (b 0) (b 1) (b 2) (f 0) (f 1)).enorm ρ1 slice
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal r0 hr2 (T_meas f b).aestronglyMeasurable]
  calc _ ≤ (∫⁻ x, (∫⁻ ξ, ‖(𝓕 (f 2) : 𝓢(ℝ, ℂ)) ξ‖ₑ * ‖modT (b 0) (b 1) (b 2) (f 0) (f 1) x ξ‖ₑ) ^ r.toReal) ^ (1 / r.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ ρ0.le) (by positivity)
        rw [T_eq_average hb f x]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ξ => ?_))
        rw [enorm_mul, enorm_mul, ← ofReal_norm (ex _), ex_norm, ENNReal.ofReal_one, mul_one]
    _ ≤ wnorm (f 2) * D := mk
    _ = _ := by show _ * (_ * _) = _; ring

/-- The parts of a function have a smaller norm in the Wiener algebra. -/
theorem wnorm_par_le {e : ℝ} (he : e = 1 ∨ e = -1) (f : 𝓢(ℝ, ℂ)) : wnorm (par e f) ≤ wnorm f := by
  have fr : ∀ ξ, (𝓕 (refl f) : 𝓢(ℝ, ℂ)) ξ = (𝓕 f : 𝓢(ℝ, ℂ)) (-ξ) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_neg_eq_self]
    congr 1
    funext v
    rw [refl_apply, neg_neg]
    congr 2
    ring
  have e1 : ∀ ξ, (𝓕 (par e f) : 𝓢(ℝ, ℂ)) ξ = (2 : ℂ)⁻¹ * ((𝓕 f : 𝓢(ℝ, ℂ)) ξ + (e : ℂ) * (𝓕 f : 𝓢(ℝ, ℂ)) (-ξ)) := by
    intro ξ
    have h : (𝓕 (par e f) : 𝓢(ℝ, ℂ)) = (2 : ℂ)⁻¹ • (𝓕 f + (e : ℂ) • 𝓕 (refl f)) := by
      rw [par, FourierTransform.fourier_smul, FourierTransform.fourier_add, FourierTransform.fourier_smul]
    rw [h, ← fr]
    rfl
  have he' : ‖(e : ℂ)‖ₑ = 1 := by rcases he with rfl | rfl <;> simp
  have h2 : ‖(2 : ℂ)⁻¹‖ₑ = 2⁻¹ := by
    rw [enorm_inv (by norm_num)]
    congr 1
    simp [enorm_eq_nnnorm]
  have mw : Measurable fun ξ => ‖(𝓕 f : 𝓢(ℝ, ℂ)) ξ‖ₑ := (𝓕 f : 𝓢(ℝ, ℂ)).continuous.enorm.measurable
  have hn : ∫⁻ ξ, ‖(𝓕 f : 𝓢(ℝ, ℂ)) (-ξ)‖ₑ = wnorm f := lintegral_neg_eq_self fun ξ => ‖(𝓕 f : 𝓢(ℝ, ℂ)) ξ‖ₑ
  calc wnorm (par e f) ≤ ∫⁻ ξ, 2⁻¹ * (‖(𝓕 f : 𝓢(ℝ, ℂ)) ξ‖ₑ + ‖(𝓕 f : 𝓢(ℝ, ℂ)) (-ξ)‖ₑ) := lintegral_mono fun ξ => by
        show ‖(𝓕 (par e f) : 𝓢(ℝ, ℂ)) ξ‖ₑ ≤ _
        rw [e1, enorm_mul, h2]
        gcongr
        refine (enorm_add_le _ _).trans ?_
        rw [enorm_mul, he', one_mul]
    _ = 2⁻¹ * (wnorm f + wnorm f) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left mw, hn]; rfl
    _ = wnorm f := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Corollary 12**, from the theorem of Lacey and Thiele: the bound of the operator of Hartley type for all functions, with the norm of the
Wiener algebra on one of them. -/
theorem hartley_wiener (LT : LaceyThiele) {a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) {p₁ p₂ r : ℝ≥0∞} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (hr : p₁⁻¹ + p₂⁻¹ = r⁻¹) (hr1 : 1 ≤ r) (hr2 : r ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Fin 3 → 𝓢(ℝ, ℂ), ∃ g : ℝ → ℂ,
      (∀ x, Tendsto (fun δ => truncHar a (fun j => f j) x δ) (𝓝[>] (0 : ℝ)) (𝓝 (g x))) ∧
        eLpNorm g r volume ≤ C * (eLpNorm (f 0) p₁ volume * eLpNorm (f 1) p₂ volume * wnorm (f 2)) := by
  choose C hC using fun s : Finset (Fin 3) => trilinear_wiener LT (slopes_ne ha s) (slopes_inj ha hi s) h1 h2 hr hr1 hr2
  refine ⟨∑ s, C s, fun f => ?_⟩
  let F : Finset (Fin 3) → Fin 3 → 𝓢(ℝ, ℂ) := fun s j => par (sg s j) (f j)
  refine ⟨∑ s, T (fun j => sg s j * a j) fun j => F s j, fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine (tendsto_finsetSum _ fun s _ => tendsto_T (F s) (slopes_ne ha s) x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (truncHar_expand f (fun j => (ha j).ne') x hδ).symm
  · refine (eLpNorm_sum_le hr1).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => (hC s (F s)).trans ?_
    gcongr
    · exact eLpNorm_par_le (sg_cases s 0) (f 0) h1.le
    · exact eLpNorm_par_le (sg_cases s 1) (f 1) h2.le
    · exact wnorm_par_le (sg_cases s 2) (f 2)

end TrilinearHilbert.Hartley

end
