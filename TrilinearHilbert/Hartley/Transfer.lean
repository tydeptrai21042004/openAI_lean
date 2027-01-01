/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# The transfer theorem for multilinear Hilbert transforms of Hartley type

The Hartley translation is `τ_y f(x) = (f(x+y) + f(x-y) + f(-x+y) - f(-x-y)) / 2`.  For slopes
`a j > 0`, pairwise distinct, the operator of Hartley type is
`H_a(f)(x) = p.v. ∫ ∏ j, τ_{a j t} (f j) (x) dt / t`.  For `b j ≠ 0` the multilinear Hilbert transform is
`T_b(f)(x) = p.v. ∫ ∏ j, f j (x - b j t) dt / t`.

* `truncHar_of_parity` — on functions of prescribed parities `s`, `H_a` is `T_{s a}`;
* **`bound_of_parity`** — a bound for `T_b` on one class of parities is a bound for all functions, with the same constant;
* **`transfer_lower`** — a bound for `H_a` gives the same bound, with the same constant, for every `T_{s a}`;
* **`transfer_lower_parity`** — it is enough to have the bound for `H_a` on functions of the parities `s`;
* **`transfer_upper`** — bounds for all `T_{s a}` give a bound for `H_a`, with the constant `2 ^ n`.

All functions are Schwartz functions; the principal value is the limit of symmetric truncations at every point.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap ContDiff

variable {ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- The truncated multilinear Hilbert transform with slopes `b`. -/
def trunc (b : ι → ℝ) (f : ι → ℝ → ℂ) (x δ : ℝ) : ℂ :=
  ∫ t in {t : ℝ | δ < |t|}, (∏ j, f j (x - b j * t)) / (t : ℂ)

/-- The Hartley translation. -/
def tau (f : ℝ → ℂ) (y x : ℝ) : ℂ := (f (x + y) + f (x - y) + f (-x + y) - f (-x - y)) / 2

/-- The truncated operator of Hartley type. -/
def truncHar (a : ι → ℝ) (f : ι → ℝ → ℂ) (x δ : ℝ) : ℂ :=
  ∫ t in {t : ℝ | δ < |t|}, (∏ j, tau (f j) (a j * t) x) / (t : ℂ)

/-- For all Schwartz functions in the class `P`, the principal value of `S` exists at every point and is bounded from
`∏ L^(p j)` to `L^r` with constant `C`. -/
def PVBoundOn (P : (ι → ℝ → ℂ) → Prop) (S : (ι → ℝ → ℂ) → ℝ → ℝ → ℂ) (p : ι → ℝ≥0∞) (r C : ℝ≥0∞) : Prop :=
  ∀ f : ι → 𝓢(ℝ, ℂ), P (fun j => f j) → ∃ g : ℝ → ℂ,
    (∀ x, Tendsto (fun δ => S (fun j => f j) x δ) (𝓝[>] (0 : ℝ)) (𝓝 (g x))) ∧
      eLpNorm g r volume ≤ C * ∏ j, eLpNorm (f j) (p j) volume

/-- The same for all Schwartz functions. -/
def PVBound (S : (ι → ℝ → ℂ) → ℝ → ℝ → ℂ) (p : ι → ℝ≥0∞) (r C : ℝ≥0∞) : Prop :=
  PVBoundOn (fun _ => True) S p r C

/-- The sign pattern of a set: `+1` on the set, `-1` outside. -/
def sg (s : Finset ι) (j : ι) : ℝ := open scoped Classical in if j ∈ s then 1 else -1

omit [Fintype ι] in
theorem sg_cases (s : Finset ι) (j : ι) : sg s j = 1 ∨ sg s j = -1 := by
  unfold sg
  split_ifs <;> simp

/-- The functions which are even for `j ∈ s` and odd for `j ∉ s`. -/
def HasParity (s : Finset ι) (f : ι → ℝ → ℂ) : Prop := ∀ j x, f j (-x) = (sg s j : ℂ) * f j x

/-! ### The principal value of a nice function -/

/-- `F` is Lipschitz and decays quadratically, both with constant `K`. -/
structure Nice (K : ℝ) (F : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ K
  lip : ∀ s t, ‖F s - F t‖ ≤ K * |s - t|
  dec : ∀ t, ‖F t‖ ≤ K * (1 + t ^ 2)⁻¹

theorem inv_le_one' (t : ℝ) : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])

theorem Nice.bdd {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) (t : ℝ) : ‖F t‖ ≤ K :=
  (h.dec t).trans (mul_le_of_le_one_right h.nonneg (inv_le_one' t))

theorem Nice.continuous {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K, h.nonneg⟩) fun s t => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  exact h.lip s t

/-- The symmetrized integral. -/
def pv (F : ℝ → ℂ) : ℂ := (2 : ℂ)⁻¹ * ∫ t : ℝ, (F t - F (-t)) / (t : ℂ)

theorem Nice.pair {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) (t : ℝ) : ‖(F t - F (-t)) / (t : ℂ)‖ ≤ 4 * K * (1 + t ^ 2)⁻¹ := by
  have hK := h.nonneg
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  have h0 : 0 < |t| := abs_pos.2 ht
  rw [div_le_iff₀ h0]
  rcases le_total |t| 1 with h1 | h1
  · have e := h.lip t (-t)
    rw [show t - -t = 2 * t by ring, abs_mul, abs_two] at e
    have h2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
    have h3 : (1 : ℝ) / 2 ≤ (1 + t ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hp (by linarith)
    have h4 : 2 * K ≤ 4 * K * (1 + t ^ 2)⁻¹ := by nlinarith
    calc _ ≤ 2 * K * |t| := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 h0.le
  · have e1 := h.dec t
    have e2 := h.dec (-t)
    rw [neg_sq] at e2
    have h5 : 0 ≤ K * (1 + t ^ 2)⁻¹ := by positivity
    calc _ ≤ ‖F t‖ + ‖F (-t)‖ := norm_sub_le _ _
      _ ≤ 4 * K * (1 + t ^ 2)⁻¹ * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem pair_meas {F : ℝ → ℂ} (h : Continuous F) : Measurable fun t : ℝ => (F t - F (-t)) / (t : ℂ) :=
  ((h.measurable).sub (h.comp continuous_neg).measurable).div Complex.measurable_ofReal

theorem dom_integrable (K : ℝ) : Integrable fun t : ℝ => 4 * K * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _

theorem setMeas (δ : ℝ) : MeasurableSet {t : ℝ | δ < |t|} := measurableSet_lt measurable_const continuous_abs.measurable

theorem Nice.cut_integrable {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => F t / (t : ℂ)) {t : ℝ | δ < |t|} := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (K / δ)).integrableOn)
    ((h.continuous.measurable.div Complex.measurable_ofReal).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (setMeas δ)).2 (Eventually.of_forall fun t ht => ?_)
  have ht' : δ < |t| := ht
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (hδ.trans ht')]
  have h5 : 0 ≤ K * (1 + t ^ 2)⁻¹ := mul_nonneg h.nonneg (by positivity)
  have h6 : 1 ≤ |t| / δ := (one_le_div hδ).2 ht'.le
  calc _ ≤ K * (1 + t ^ 2)⁻¹ * 1 := by linarith [h.dec t]
    _ ≤ K * (1 + t ^ 2)⁻¹ * (|t| / δ) := mul_le_mul_of_nonneg_left h6 h5
    _ = _ := by ring

theorem Nice.tendsto_pv {K : ℝ} {F : ℝ → ℂ} (h : Nice K F) :
    Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ < |t|}, F t / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (pv F)) := by
  let P : ℝ → ℂ := fun t => (F t - F (-t)) / (t : ℂ)
  have key : ∀ δ : ℝ, 0 < δ → (2 : ℂ)⁻¹ * ∫ t, {t : ℝ | δ < |t|}.indicator P t = ∫ t in {t : ℝ | δ < |t|}, F t / (t : ℂ) := by
    intro δ hδ
    let k : ℝ → ℂ := {t : ℝ | δ < |t|}.indicator fun t => F t / (t : ℂ)
    have hk : Integrable k := (h.cut_integrable hδ).integrable_indicator (setMeas δ)
    have e : {t : ℝ | δ < |t|}.indicator P = fun t => k t + k (-t) := by
      funext t
      by_cases ht : δ < |t|
      · have h1 : t ∈ {t : ℝ | δ < |t|} := ht
        have h2 : -t ∈ {t : ℝ | δ < |t|} := by simpa using ht
        simp only [k, P, indicator_of_mem h1, indicator_of_mem h2]
        push_cast
        rw [div_neg, sub_div, sub_eq_add_neg]
      · have h1 : t ∉ {t : ℝ | δ < |t|} := ht
        have h2 : -t ∉ {t : ℝ | δ < |t|} := by simpa using ht
        simp only [k, indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
    rw [e, integral_add hk hk.comp_neg, integral_neg_eq_self k volume, ← integral_indicator (setMeas δ)]
    show (2 : ℂ)⁻¹ * ((∫ t, k t) + ∫ t, k t) = ∫ t, k t
    ring
  have lim : Tendsto (fun δ : ℝ => ∫ t, {t : ℝ | δ < |t|}.indicator P t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, P t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * K * (1 + t ^ 2)⁻¹) ?_ ?_ (dom_integrable K) ?_
    · exact Eventually.of_forall fun δ => ((pair_meas h.continuous).indicator (setMeas δ)).aestronglyMeasurable
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_
      exact (norm_indicator_le_norm_self _ _).trans (h.pair t)
    · refine Eventually.of_forall fun t => ?_
      rcases eq_or_ne t 0 with rfl | ht
      · have : ∀ δ : ℝ, {t : ℝ | δ < |t|}.indicator P 0 = P 0 := fun δ => by
          have e : P 0 = 0 := by simp [P]
          by_cases h0 : (0 : ℝ) ∈ {t : ℝ | δ < |t|}
          · rw [indicator_of_mem h0]
          · rw [indicator_of_notMem h0, e]
        simp only [this]
        exact tendsto_const_nhds
      · refine tendsto_const_nhds.congr' ?_
        have : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < |t| := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (abs_pos.2 ht))
        filter_upwards [this] with δ hδ
        exact (indicator_of_mem (show t ∈ {t : ℝ | δ < |t|} from hδ) P).symm
  refine (lim.const_mul (2 : ℂ)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact key δ hδ

theorem pv_tendsto {K : ℝ} {F : ℕ → ℝ → ℂ} {F' : ℝ → ℂ} (h : ∀ m, Nice K (F m))
    (hl : ∀ t, Tendsto (fun m => F m t) atTop (𝓝 (F' t))) : Tendsto (fun m => pv (F m)) atTop (𝓝 (pv F')) := by
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence (fun t => 4 * K * (1 + t ^ 2)⁻¹) ?_ (dom_integrable K) ?_ ?_
  · exact fun m => (pair_meas (h m).continuous).aestronglyMeasurable
  · exact fun m => Eventually.of_forall (h m).pair
  · exact Eventually.of_forall fun t => ((hl t).sub (hl (-t))).div_const _

/-! ### Products of Schwartz functions are nice -/

theorem Nice.mul {K L : ℝ} {F G : ℝ → ℂ} (hF : Nice K F) (hG : Nice L G) : Nice (2 * (K * L)) fun t => F t * G t := by
  have hK := hF.nonneg
  have hL := hG.nonneg
  refine ⟨by positivity, fun s t => ?_, fun t => ?_⟩
  · have e : F s * G s - F t * G t = (F s - F t) * G s + F t * (G s - G t) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖F s - F t‖ * ‖G s‖ ≤ K * |s - t| * L := by gcongr <;> first | exact hF.lip s t | exact hG.bdd s
    have h2 : ‖F t‖ * ‖G s - G t‖ ≤ K * (L * |s - t|) := by gcongr <;> first | exact hF.bdd t | exact hG.lip s t
    linarith
  · rw [norm_mul]
    have h1 : ‖F t‖ * ‖G t‖ ≤ K * (1 + t ^ 2)⁻¹ * L := by gcongr <;> first | exact hF.dec t | exact hG.bdd t
    have h2 : 0 ≤ K * L * (1 + t ^ 2)⁻¹ := by positivity
    linarith

theorem nice_schwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) {b : ℝ} (hb : b ≠ 0) : ∃ K, Nice K fun t => f (x - b * t) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L f := by
    have hd : ∀ y, ‖deriv f y‖ ≤ (SchwartzMap.seminorm ℝ 0 1) f := fun y => by
      have h := SchwartzMap.le_seminorm ℝ 0 1 f y
      rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at h
      exact h
    exact ⟨⟨_, apply_nonneg (SchwartzMap.seminorm ℝ 0 1) f⟩, lipschitzWith_of_nnnorm_deriv_le f.differentiable fun y => hd y⟩
  have h0 := SchwartzMap.norm_le_seminorm ℝ f
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 2
  set S0 := (SchwartzMap.seminorm ℝ 0 0) f
  set S2 := (SchwartzMap.seminorm ℝ 2 0) f
  have p0 : 0 ≤ S0 := (norm_nonneg _).trans (h0 0)
  have p2 : 0 ≤ S2 := le_trans (by positivity) (h2 0)
  have hb2 : 0 < b ^ 2 := by positivity
  let K1 : ℝ := L * |b|
  let K2 : ℝ := (1 + 2 * x ^ 2 / b ^ 2) * S0 + 2 / b ^ 2 * S2
  have k1 : 0 ≤ K1 := by positivity
  have k2 : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2, by positivity, fun s t => ?_, fun t => ?_⟩
  · have h := hL.dist_le_mul (x - b * s) (x - b * t)
    rw [dist_eq_norm, Real.dist_eq, show x - b * s - (x - b * t) = -(b * (s - t)) by ring, abs_neg, abs_mul] at h
    calc _ ≤ K1 * |s - t| := by simpa [K1, mul_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have hp : 0 < 1 + t ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    have e0 := h0 (x - b * t)
    have e2 := h2 (x - b * t)
    rw [Real.norm_eq_abs, sq_abs] at e2
    have h3 : t ^ 2 ≤ 2 * x ^ 2 / b ^ 2 + 2 / b ^ 2 * (x - b * t) ^ 2 := by
      have e : 2 * x ^ 2 / b ^ 2 + 2 / b ^ 2 * (x - b * t) ^ 2 = (2 * x ^ 2 + 2 * (x - b * t) ^ 2) / b ^ 2 := by ring
      rw [e, le_div_iff₀ hb2]
      nlinarith [sq_nonneg (2 * x - b * t)]
    have hn := norm_nonneg (f (x - b * t))
    calc ‖f (x - b * t)‖ * (1 + t ^ 2)
        ≤ ‖f (x - b * t)‖ * (1 + (2 * x ^ 2 / b ^ 2 + 2 / b ^ 2 * (x - b * t) ^ 2)) := by gcongr
      _ = (1 + 2 * x ^ 2 / b ^ 2) * ‖f (x - b * t)‖ + 2 / b ^ 2 * ((x - b * t) ^ 2 * ‖f (x - b * t)‖) := by ring
      _ ≤ K2 := by
        show _ ≤ (1 + 2 * x ^ 2 / b ^ 2) * S0 + 2 / b ^ 2 * S2
        gcongr
      _ ≤ _ := by linarith

theorem nice_prod [Nonempty ι] (f : ι → 𝓢(ℝ, ℂ)) (x : ℝ) {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) :
    ∃ K, Nice K fun t => ∏ j, f j (x - b j * t) := by
  classical
  have h : ∀ s : Finset ι, s.Nonempty → ∃ K, Nice K fun t => ∏ j ∈ s, f j (x - b j * t) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => simpa using nice_schwartz (f j) x (hb j)
    | cons j s hj hs ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨L, hL⟩ := nice_schwartz (f j) x (hb j)
      exact ⟨_, by simpa only [Finset.prod_cons] using hL.mul hK⟩
  exact h Finset.univ Finset.univ_nonempty

/-- The principal value of the multilinear Hilbert transform. -/
def T (b : ι → ℝ) (f : ι → ℝ → ℂ) (x : ℝ) : ℂ := pv fun t => ∏ j, f j (x - b j * t)

theorem tendsto_T [Nonempty ι] (f : ι → 𝓢(ℝ, ℂ)) {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (x : ℝ) :
    Tendsto (fun δ => trunc b (fun j => f j) x δ) (𝓝[>] (0 : ℝ)) (𝓝 (T b (fun j => f j) x)) := by
  obtain ⟨K, hK⟩ := nice_prod f x hb
  exact hK.tendsto_pv

theorem T_meas (f : ι → 𝓢(ℝ, ℂ)) (b : ι → ℝ) : StronglyMeasurable (T b fun j => f j) := by
  have h : Measurable fun z : ℝ × ℝ =>
      ((∏ j, f j (z.1 - b j * z.2)) - ∏ j, f j (z.1 - b j * -z.2)) / (z.2 : ℂ) := by
    refine Measurable.div (Measurable.sub ?_ ?_) (Complex.measurable_ofReal.comp measurable_snd)
    · exact Finset.measurable_fun_prod _ fun j _ => (f j).continuous.measurable.comp (by fun_prop)
    · exact Finset.measurable_fun_prod _ fun j _ => (f j).continuous.measurable.comp (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).const_mul _

/-! ### Parity -/

theorem tau_of_parity {f : ℝ → ℂ} {e : ℝ} (he : e = 1 ∨ e = -1) (hf : ∀ x, f (-x) = (e : ℂ) * f x) (y x : ℝ) :
    tau f y x = f (x - e * y) := by
  have h1 : f (-x + y) = (e : ℂ) * f (x - y) := by rw [← hf]; congr 1; ring
  have h2 : f (-x - y) = (e : ℂ) * f (x + y) := by rw [← hf]; congr 1; ring
  unfold tau
  rw [h1, h2]
  rcases he with rfl | rfl
  · push_cast; rw [one_mul]; ring_nf
  · push_cast; rw [show x - -1 * y = x + y by ring]; ring

/-- On functions of the parities `s` the operator of Hartley type is one multilinear Hilbert transform. -/
theorem truncHar_of_parity {s : Finset ι} {f : ι → ℝ → ℂ} (hf : HasParity s f) (a : ι → ℝ) (x δ : ℝ) :
    truncHar a f x δ = trunc (fun j => sg s j * a j) f x δ := by
  unfold truncHar trunc
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show (∏ j, tau (f j) (a j * t) x) / (t : ℂ) = (∏ j, f j (x - sg s j * a j * t)) / (t : ℂ)
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [tau_of_parity (sg_cases s j) (hf j), mul_assoc]

/-- The reflection of a Schwartz function. -/
def refl (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (g := fun x : ℝ => -x) (by fun_prop)
    (fun x y => by simp [edist_dist, dist_eq_norm, ← norm_neg (x - y), neg_add_eq_sub]) f

theorem refl_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : refl f x = f (-x) := rfl

/-- The part of a function with parity `e`. -/
def par (e : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := (2 : ℂ)⁻¹ • (f + (e : ℂ) • refl f)

theorem par_apply (e : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) : par e f x = (2 : ℂ)⁻¹ * (f x + (e : ℂ) * f (-x)) := rfl

theorem tau_eq (f : 𝓢(ℝ, ℂ)) (y x : ℝ) : tau f y x = par 1 f (x - 1 * y) + par (-1) f (x - -1 * y) := by
  rw [par_apply, par_apply, show -(x - 1 * y) = -x + y by ring, show -(x - -1 * y) = -x - y by ring,
    show x - 1 * y = x - y by ring, show x - -1 * y = x + y by ring]
  unfold tau
  push_cast
  ring

/-- **The expansion** into `2 ^ n` multilinear Hilbert transforms. -/
theorem truncHar_expand [Nonempty ι] (f : ι → 𝓢(ℝ, ℂ)) {a : ι → ℝ} (ha : ∀ j, a j ≠ 0) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    truncHar a (fun j => f j) x δ =
      ∑ s : Finset ι, trunc (fun j => sg s j * a j) (fun j => par (sg s j) (f j)) x δ := by
  classical
  have hb : ∀ (s : Finset ι) j, sg s j * a j ≠ 0 := fun s j =>
    mul_ne_zero (by rcases sg_cases s j with h | h <;> rw [h] <;> norm_num) (ha j)
  have hi : ∀ s ∈ (Finset.univ : Finset (Finset ι)),
      Integrable (fun t : ℝ => (∏ j, par (sg s j) (f j) (x - sg s j * a j * t)) / (t : ℂ))
        (volume.restrict {t : ℝ | δ < |t|}) := fun s _ => by
    obtain ⟨K, hK⟩ := nice_prod (fun j => par (sg s j) (f j)) x (hb s)
    exact hK.cut_integrable hδ
  unfold truncHar trunc
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show (∏ j, tau (f j) (a j * t) x) / (t : ℂ) = ∑ s : Finset ι, (∏ j, par (sg s j) (f j) (x - sg s j * a j * t)) / (t : ℂ)
  rw [← Finset.sum_div]
  congr 1
  simp only [tau_eq]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_prod_compl s fun j => par (sg s j) (f j) (x - sg s j * a j * t), ← Finset.compl_eq_univ_sdiff]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [show sg s j = 1 by simp [sg, hj], mul_assoc]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [show sg s j = -1 by simp [sg, Finset.mem_compl.1 hj], mul_assoc]

theorem eLpNorm_refl (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) : eLpNorm (refl f) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable (Measure.measurePreserving_neg volume)

theorem eLpNorm_par_le {e : ℝ} (he : e = 1 ∨ e = -1) (f : 𝓢(ℝ, ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (par e f) p volume ≤ eLpNorm f p volume := by
  have h1 : (par e f : ℝ → ℂ) = (2 : ℂ)⁻¹ • ((f : ℝ → ℂ) + (e : ℂ) • (refl f : ℝ → ℂ)) := rfl
  have he' : ‖(e : ℂ)‖ₑ = 1 := by rcases he with rfl | rfl <;> simp
  have h2 : ‖(2 : ℂ)⁻¹‖ₑ = 2⁻¹ := by
    rw [enorm_inv (by norm_num)]
    congr 1
    simp [enorm_eq_nnnorm]
  rw [h1]
  calc _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * eLpNorm ((f : ℝ → ℂ) + (e : ℂ) • (refl f : ℝ → ℂ)) p volume := eLpNorm_const_smul_le
    _ ≤ 2⁻¹ * (eLpNorm f p volume + ‖(e : ℂ)‖ₑ * eLpNorm (refl f) p volume) := by
        rw [h2]
        gcongr
        exact (eLpNorm_add_le hp).trans (by gcongr; exact eLpNorm_const_smul_le)
    _ = eLpNorm f p volume := by
        rw [he', one_mul, eLpNorm_refl, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Upper bound of the transfer theorem.** -/
theorem transfer_upper [Nonempty ι] {a : ι → ℝ} (ha : ∀ j, a j ≠ 0) {p : ι → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j) {r C : ℝ≥0∞}
    (hr : 1 ≤ r) (h : ∀ s : Finset ι, PVBound (trunc fun j => sg s j * a j) p r C) :
    PVBound (truncHar a) p r (2 ^ Fintype.card ι * C) := by
  intro f _
  choose g hg hn using fun s : Finset ι => h s (fun j => par (sg s j) (f j)) trivial
  refine ⟨∑ s, g s, fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine (tendsto_finsetSum _ fun s _ => hg s x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (truncHar_expand f ha x hδ).symm
  · refine (eLpNorm_sum_le hr).trans ?_
    calc _ ≤ ∑ _s : Finset ι, C * ∏ j, eLpNorm (f j) (p j) volume := by
          refine Finset.sum_le_sum fun s _ => (hn s).trans ?_
          gcongr with j _
          exact eLpNorm_par_le (sg_cases s j) (f j) (hp j)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
          push_cast
          ring

/-! ### Symmetrization far from the origin -/

/-- `g(x - N) + e g(-x - N)`. -/
def far (e N : ℝ) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ N g + (e : ℂ) • refl (SchwartzMap.compSubConstCLM ℂ N g)

theorem far_apply (e N : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : far e N g x = g (x - N) + (e : ℂ) * g (-x - N) := rfl

theorem far_parity {e : ℝ} (he : e = 1 ∨ e = -1) (N : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : far e N g (-x) = (e : ℂ) * far e N g x := by
  rw [far_apply, far_apply, neg_neg]
  rcases he with rfl | rfl <;> push_cast <;> ring

/-- The support condition. -/
def Supp (A : ℝ) (g : ℝ → ℂ) : Prop := ∀ x, A < |x| → g x = 0

theorem eLpNorm_far {e : ℝ} (he : e = 1 ∨ e = -1) {A N : ℝ} (hN : A < N) {g : 𝓢(ℝ, ℂ)} (hg : Supp A g) {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (far e N g) p volume ≤ 2 ^ (p⁻¹).toReal * eLpNorm g p volume := by
  have he' : ‖(e : ℂ)‖ₑ = 1 := by rcases he with rfl | rfl <;> simp
  have mg : AEStronglyMeasurable g volume := g.continuous.aestronglyMeasurable
  have mf : AEStronglyMeasurable (far e N g) volume := (far e N g).continuous.aestronglyMeasurable
  have one : ∀ x, g (x - N) = 0 ∨ g (-x - N) = 0 := fun x => by
    by_contra h
    rw [not_or] at h
    have h1 : |x - N| ≤ A := not_lt.1 fun h' => h.1 (hg _ h')
    have h2 : |-x - N| ≤ A := not_lt.1 fun h' => h.2 (hg _ h')
    rw [abs_le] at h1 h2
    linarith
  rcases eq_or_ne p ∞ with rfl | ht
  · have hb : ∀ᵐ x ∂(volume : Measure ℝ), ‖g x‖ₑ ≤ eLpNorm g ∞ volume := by
      rw [eLpNorm_exponent_top mg]
      exact enorm_ae_le_eLpNormEssSup g volume
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), ‖g (x - N)‖ₑ ≤ eLpNorm g ∞ volume :=
      (measurePreserving_sub_right volume N).quasiMeasurePreserving.ae hb
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), ‖g (-x - N)‖ₑ ≤ eLpNorm g ∞ volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
    rw [eLpNorm_exponent_top mf]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h1, h2] with x x1 x2
    show ‖far e N g x‖ₑ ≤ _
    rw [far_apply]
    rcases one x with h | h
    · rw [h, zero_add, enorm_mul, he', one_mul]; exact x2
    · rw [h, mul_zero, add_zero]; exact x1
  · have q : 0 < p.toReal := ENNReal.toReal_pos hp ht
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht mg, eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht mf, ENNReal.toReal_inv,
      one_div, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 q.le)]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 q.le)
    have mm : Measurable fun x : ℝ => ‖g x‖ₑ ^ p.toReal := (g.continuous.measurable.enorm).pow_const _
    calc _ ≤ ∫⁻ x, (‖g (x - N)‖ₑ ^ p.toReal + ‖g (-x - N)‖ₑ ^ p.toReal) := by
          refine lintegral_mono fun x => ?_
          show ‖far e N g x‖ₑ ^ p.toReal ≤ _
          rw [far_apply]
          rcases one x with h | h
          · rw [h, zero_add, enorm_mul, he', one_mul]; exact le_add_self
          · rw [h, mul_zero, add_zero]; exact le_self_add
      _ = (∫⁻ x, ‖g (x - N)‖ₑ ^ p.toReal) + ∫⁻ x, ‖g (-x - N)‖ₑ ^ p.toReal :=
          lintegral_add_left (mm.comp (measurable_id.sub_const N)) _
      _ = _ := by
          have h1 : ∫⁻ x, ‖g (x - N)‖ₑ ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal :=
            lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ p.toReal) N
          have h2 : ∫⁻ x, ‖g (-x - N)‖ₑ ^ p.toReal = ∫⁻ x, ‖g (x - N)‖ₑ ^ p.toReal :=
            lintegral_neg_eq_self (fun x => ‖g (x - N)‖ₑ ^ p.toReal)
          rw [h2, h1, two_mul]

/-- Cross terms disappear in a product. -/
theorem prod_cross [Nontrivial ι] {P Q : ι → ℂ} (h1 : ∀ i j, Q i ≠ 0 → P j = 0) (h2 : ∀ i j, i ≠ j → Q i ≠ 0 → Q j = 0) :
    ∏ j, (P j + Q j) = ∏ j, P j := by
  by_cases h : ∃ i, Q i ≠ 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := exists_ne i
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h1 i j hi, h2 i j hj.symm hi, add_zero]),
      Finset.prod_eq_zero (Finset.mem_univ j) (h1 i j hi)]
  · have h0 : ∀ i, Q i = 0 := fun i => not_not.1 fun hi => h ⟨i, hi⟩
    simp only [h0, add_zero]

/-- A distance `N` at which the cross terms vanish for `|u| ≤ L`. -/
theorem exists_far {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ N : ℝ, A < N ∧ L < N ∧ (∀ i j t u, |u| ≤ L → |b i * t - u - 2 * N| ≤ A → ¬ |u - b j * t| ≤ A) ∧
      ∀ i j t u, i ≠ j → |u| ≤ L → |b i * t - u - 2 * N| ≤ A → ¬ |b j * t - u - 2 * N| ≤ A := by
  let R1 : ℝ := ∑ i, ∑ j, |b i| / |b j|
  let R2 : ℝ := ∑ i, ∑ j, |b i| / |b i - b j|
  have r1 : ∀ i j, |b i| / |b j| ≤ R1 := fun i j =>
    (Finset.single_le_sum (f := fun j => |b i| / |b j|) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |b i| / |b j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  have r2 : ∀ i j, |b i| / |b i - b j| ≤ R2 := fun i j =>
    (Finset.single_le_sum (f := fun j => |b i| / |b i - b j|) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |b i| / |b i - b j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  have p1 : 0 ≤ R1 := by positivity
  have p2 : 0 ≤ R2 := by positivity
  let D := A + L
  have hD : 0 ≤ D := by positivity
  have q1 : 0 ≤ D * R1 := by positivity
  have q2 : 0 ≤ D * R2 := by positivity
  refine ⟨D * R1 + 2 * (D * R2) + D + 1, by show A < _ + _ + (A + L) + 1; linarith, by show L < _ + _ + (A + L) + 1; linarith, ?_, ?_⟩
  · intro i j t u hu h1 h2
    have hbj : 0 < |b j| := abs_pos.2 (hb j)
    have e2 : |b j * t| ≤ D := by
      rw [abs_le] at hu h2 ⊢
      constructor <;> show _ ≤ _ <;> simp only [D] <;> linarith [hu.1, hu.2, h2.1, h2.2]
    have ht : |t| ≤ D / |b j| := by rw [le_div_iff₀ hbj, mul_comm, ← abs_mul]; exact e2
    have e3 : |b i * t| ≤ D * R1 := by
      rw [abs_mul]
      calc |b i| * |t| ≤ |b i| * (D / |b j|) := by gcongr
        _ = D * (|b i| / |b j|) := by ring
        _ ≤ _ := by gcongr; exact r1 i j
    have e4 := (abs_le.1 h1).1
    have e5 := (abs_le.1 hu).1
    have e6 := (le_abs_self _).trans e3
    have e7 : D = A + L := rfl
    linarith
  · intro i j t u hij hu h1 h2
    have hbj : 0 < |b i - b j| := abs_pos.2 (sub_ne_zero.2 fun h => hij (hi h))
    have e2 : |(b i - b j) * t| ≤ 2 * D := by
      have e7 : D = A + L := rfl
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, sub_mul (b i) (b j) t]
    have ht : |t| ≤ 2 * D / |b i - b j| := by rw [le_div_iff₀ hbj, mul_comm, ← abs_mul]; exact e2
    have e3 : |b i * t| ≤ 2 * (D * R2) := by
      rw [abs_mul]
      calc |b i| * |t| ≤ |b i| * (2 * D / |b i - b j|) := by gcongr
        _ = 2 * (D * (|b i| / |b i - b j|)) := by ring
        _ ≤ _ := by gcongr; exact r2 i j
    have e4 := (abs_le.1 h1).1
    have e5 := (abs_le.1 hu).1
    have e6 := (le_abs_self _).trans e3
    have e7 : D = A + L := rfl
    linarith

/-- The reflection of the truncated transform on functions with parities. -/
theorem trunc_neg {b : ι → ℝ} {f : ι → ℝ → ℂ} {e : ι → ℝ} (hf : ∀ j x, f j (-x) = (e j : ℂ) * f j x) (x δ : ℝ) :
    trunc b f (-x) δ = -(∏ j, (e j : ℂ)) * trunc b f x δ := by
  unfold trunc
  rw [← integral_indicator (setMeas δ), ← integral_indicator (setMeas δ), ← integral_neg_eq_self, ← integral_const_mul]
  congr 1
  funext t
  by_cases ht : δ < |t|
  · have h1 : t ∈ {t : ℝ | δ < |t|} := ht
    have h2 : -t ∈ {t : ℝ | δ < |t|} := by simpa using ht
    rw [indicator_of_mem h1, indicator_of_mem h2]
    have e1 : ∏ j, f j (-x - b j * -t) = (∏ j, (e j : ℂ)) * ∏ j, f j (x - b j * t) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hf]
      congr 1
      ring
    rw [e1]
    push_cast
    rw [div_neg, mul_div_assoc, neg_mul]
  · have h1 : t ∉ {t : ℝ | δ < |t|} := ht
    have h2 : -t ∉ {t : ℝ | δ < |t|} := by simpa using ht
    rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]

omit [Fintype ι] in
theorem slopes_ne {a : ι → ℝ} (ha : ∀ j, 0 < a j) (s : Finset ι) (j : ι) : sg s j * a j ≠ 0 :=
  mul_ne_zero (by rcases sg_cases s j with h | h <;> rw [h] <;> norm_num) (ha j).ne'

omit [Fintype ι] in
theorem slopes_inj {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) (s : Finset ι) :
    Function.Injective fun j => sg s j * a j := fun i j h => by
  have h' : sg s i * a i = sg s j * a j := h
  have h1 := ha i
  have h2 := ha j
  refine hi ?_
  rcases sg_cases s i with e | e <;> rcases sg_cases s j with e' | e' <;> rw [e, e'] at h' <;> linarith

/-- The lower bound for compactly supported functions, on a bounded interval. -/
theorem lower_local [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0)
    {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹) (s : Finset ι) (h : PVBoundOn (HasParity s) (trunc b) p r C)
    (g : ι → 𝓢(ℝ, ℂ)) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hg : ∀ j, Supp A (g j)) :
    eLpNorm ((Icc (-L) L).indicator (T b fun j => g j)) r volume ≤ C * ∏ j, eLpNorm (g j) (p j) volume := by
  obtain ⟨N, hAN, hLN, c1, c2⟩ := exists_far hb hi hA hL
  let G : ι → 𝓢(ℝ, ℂ) := fun j => far (sg s j) N (g j)
  have hG : HasParity s fun j => G j := fun j x => far_parity (sg_cases s j) N (g j) x
  obtain ⟨w, hw, hn⟩ := h G hG
  have near : ∀ u, |u| ≤ L → w (N + u) = T b (fun j => g j) u := by
    intro u hu
    have e : ∀ δ, trunc b (fun j => G j) (N + u) δ = trunc b (fun j => g j) u δ := by
      intro δ
      unfold trunc
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (∏ j, G j (N + u - b j * t)) / (t : ℂ) = (∏ j, g j (u - b j * t)) / (t : ℂ)
      congr 1
      have e1 : ∀ j, G j (N + u - b j * t) = g j (u - b j * t) + (sg s j : ℂ) * g j (b j * t - u - 2 * N) := fun j => by
        show far (sg s j) N (g j) _ = _
        rw [far_apply, show N + u - b j * t - N = u - b j * t by ring, show -(N + u - b j * t) - N = b j * t - u - 2 * N by ring]
      simp only [e1]
      have q : ∀ i, (sg s i : ℂ) * g i (b i * t - u - 2 * N) ≠ 0 → |b i * t - u - 2 * N| ≤ A := fun i hq =>
        not_lt.1 fun h' => hq (by rw [hg i _ h', mul_zero])
      refine prod_cross (fun i j hq => ?_) fun i j hij hq => ?_
      · exact hg j _ (not_le.1 (c1 i j t u hu (q i hq)))
      · rw [hg j _ (not_le.1 (c2 i j t u hij hu (q i hq))), mul_zero]
    have h1 := hw (N + u)
    simp only [e] at h1
    exact tendsto_nhds_unique h1 (tendsto_T g hb u)
  have refl_w : ∀ x, ‖w (-x)‖ₑ = ‖w x‖ₑ := by
    intro x
    have h1 := hw (-x)
    simp only [trunc_neg (e := sg s) hG] at h1
    have h2 := tendsto_nhds_unique h1 ((hw x).const_mul _)
    have h3 : ‖-(∏ j, (sg s j : ℂ))‖ = 1 := by
      rw [norm_neg, norm_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rcases sg_cases s j with h | h <;> rw [h] <;> simp
    have h4 : ‖-(∏ j, (sg s j : ℂ))‖ₑ = 1 := by rw [← ofReal_norm, h3, ENNReal.ofReal_one]
    rw [h2, enorm_mul, h4, one_mul]
  have mw : AEStronglyMeasurable w volume := by
    have e : w = T b fun j => G j := funext fun x => tendsto_nhds_unique (hw x) (tendsto_T G hb x)
    rw [e]
    exact (T_meas G b).aestronglyMeasurable
  have mT := T_meas g b
  have mI : AEStronglyMeasurable ((Icc (-L) L).indicator (T b fun j => g j)) volume :=
    (mT.indicator measurableSet_Icc).aestronglyMeasurable
  have q : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  let ψ : ℝ → ℝ≥0∞ := fun x => ‖(Icc (-L) L).indicator (T b fun j => g j) x‖ₑ ^ r.toReal
  have mψ : Measurable ψ := ((mT.measurable.indicator measurableSet_Icc).enorm).pow_const _
  have ψ0 : ∀ x, x ∉ Icc (-L) L → ψ x = 0 := fun x hx => by
    show ‖(Icc (-L) L).indicator _ x‖ₑ ^ r.toReal = 0
    rw [indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos q]
  have ψ1 : ∀ x, x ∈ Icc (-L) L → ψ x = ‖w (N + x)‖ₑ ^ r.toReal := fun x hx => by
    show ‖(Icc (-L) L).indicator _ x‖ₑ ^ r.toReal = _
    rw [indicator_of_mem hx, near x (abs_le.2 hx)]
  have point : ∀ x, ψ (x - N) + ψ (-x - N) ≤ ‖w x‖ₑ ^ r.toReal := by
    intro x
    by_cases h1 : x - N ∈ Icc (-L) L
    · have h2 : -x - N ∉ Icc (-L) L := fun h2 => by
        have := h1.1; have := h2.1
        linarith
      rw [ψ0 _ h2, add_zero, ψ1 _ h1, show N + (x - N) = x by ring]
    · rw [ψ0 _ h1, zero_add]
      by_cases h2 : -x - N ∈ Icc (-L) L
      · rw [ψ1 _ h2, show N + (-x - N) = -x by ring, refl_w]
      · rw [ψ0 _ h2]; exact zero_le
  have total : 2 * ∫⁻ x, ψ x ≤ ∫⁻ x, ‖w x‖ₑ ^ r.toReal := by
    have h1 : ∫⁻ x, ψ (x - N) = ∫⁻ x, ψ x := lintegral_sub_right_eq_self ψ N
    have h2 : ∫⁻ x, ψ (-x - N) = ∫⁻ x, ψ (x - N) := lintegral_neg_eq_self (fun x => ψ (x - N))
    calc _ = (∫⁻ x, ψ (x - N)) + ∫⁻ x, ψ (-x - N) := by rw [h2, h1, two_mul]
      _ = ∫⁻ x, (ψ (x - N) + ψ (-x - N)) := (lintegral_add_left (mψ.comp (measurable_id.sub_const N)) _).symm
      _ ≤ _ := lintegral_mono point
  let c : ℝ≥0∞ := 2 ^ (r⁻¹).toReal
  have c0 : c ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have ct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by norm_num)
  have cp : ∏ j, (2 : ℝ≥0∞) ^ ((p j)⁻¹).toReal = c := by
    have h1 : ∀ t : Finset ι, ∏ j ∈ t, (2 : ℝ≥0∞) ^ ((p j)⁻¹).toReal = 2 ^ ∑ j ∈ t, ((p j)⁻¹).toReal := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    rw [h1, ← ENNReal.toReal_sum fun j _ => ENNReal.inv_ne_top.2 (hp j), hpr]
  have left : c * eLpNorm ((Icc (-L) L).indicator (T b fun j => g j)) r volume ≤ eLpNorm w r volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr mI, eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr mw]
    show 2 ^ (r⁻¹).toReal * _ ≤ _
    rw [ENNReal.toReal_inv, one_div, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 q.le)]
    exact ENNReal.rpow_le_rpow total (inv_nonneg.2 q.le)
  have right : eLpNorm w r volume ≤ c * (C * ∏ j, eLpNorm (g j) (p j) volume) := by
    refine hn.trans ?_
    calc _ ≤ C * ∏ j, (2 ^ ((p j)⁻¹).toReal * eLpNorm (g j) (p j) volume) := by
          gcongr with j _
          exact eLpNorm_far (sg_cases s j) hAN (hg j) (hp j)
      _ = _ := by rw [Finset.prod_mul_distrib, cp]; ring
  exact (ENNReal.mul_le_mul_iff_right c0 ct).1 (left.trans right)

/-- The lower bound for compactly supported functions. -/
theorem lower_compact [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0)
    {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹) (s : Finset ι) (h : PVBoundOn (HasParity s) (trunc b) p r C)
    (g : ι → 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 ≤ A) (hg : ∀ j, Supp A (g j)) :
    eLpNorm (T b fun j => g j) r volume ≤ C * ∏ j, eLpNorm (g j) (p j) volume := by
  have mT := T_meas g b
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun m : ℕ => (Icc (-(m : ℝ)) m).indicator (T b fun j => g j)) ?_ ?_ mT.aestronglyMeasurable ?_
  · exact Eventually.of_forall fun m => lower_local hb hi hp hr0 hr hpr s h g hA (Nat.cast_nonneg m) hg
  · exact fun m => (mT.indicator measurableSet_Icc).aestronglyMeasurable
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop m] with k hk
    have : |x| ≤ (k : ℝ) := hm.trans (by exact_mod_cast hk)
    exact (indicator_of_mem (abs_le.1 this) _).symm

/-! ### Cut-off and the lower bound -/

/-- A smooth cut-off function. -/
def chi (x : ℝ) : ℝ := Real.smoothTransition (2 - x ^ 2)

theorem chi_nonneg (x : ℝ) : 0 ≤ chi x := Real.smoothTransition.nonneg _

theorem chi_le (x : ℝ) : chi x ≤ 1 := Real.smoothTransition.le_one _

theorem chi_one {x : ℝ} (h : |x| ≤ 1) : chi x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [← sq_abs]; nlinarith [abs_nonneg x])

theorem chi_zero {x : ℝ} (h : 2 < |x|) : chi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [← sq_abs]; nlinarith [abs_nonneg x])

theorem chi_smooth : ContDiff ℝ ∞ chi := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem chi_lip : ∃ L : ℝ≥0, LipschitzWith L chi :=
  ContDiff.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun x hx => chi_zero (not_le.1 fun h => hx (abs_le.1 h)))
    chi_smooth (by simp)

/-- The cut-off of a Schwartz function at the scale `m + 1`. -/
def cut (m : ℕ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (chi (x / (m + 1)) : ℂ) * f x)
    (HasCompactSupport.intro (isCompact_Icc (a := -(2 * ((m : ℝ) + 1))) (b := 2 * ((m : ℝ) + 1))) fun x hx => by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h : 2 < |x / ((m : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos hm, lt_div_iff₀ hm]
        exact not_le.1 fun h => hx (abs_le.1 h)
      rw [chi_zero h, Complex.ofReal_zero, zero_mul])
    ((Complex.ofRealCLM.contDiff.comp (chi_smooth.comp (contDiff_id.div_const _))).mul (f.smooth ⊤))

theorem cut_apply (m : ℕ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) : cut m f x = (chi (x / (m + 1)) : ℂ) * f x := rfl

theorem cut_supp (m : ℕ) (f : 𝓢(ℝ, ℂ)) : Supp (2 * ((m : ℝ) + 1)) (cut m f) := fun x hx => by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h : 2 < |x / ((m : ℝ) + 1)| := by rwa [abs_div, abs_of_pos hm, lt_div_iff₀ hm]
  rw [cut_apply, chi_zero h, Complex.ofReal_zero, zero_mul]

theorem eLpNorm_cut (m : ℕ) (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) : eLpNorm (cut m f) p volume ≤ eLpNorm f p volume := by
  refine eLpNorm_mono (cut m f).continuous.aestronglyMeasurable fun x => ?_
  rw [cut_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_le _)

omit [Fintype ι] in
theorem prod_sub_le (s : Finset ι) (u v : ι → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∏ j ∈ s, u j - ∏ j ∈ s, v j‖ ≤ ∑ j ∈ s, ‖u j - v j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : u j * ∏ i ∈ s, u i - v j * ∏ i ∈ s, v i = (u j - v j) * ∏ i ∈ s, u i + v j * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    have h1 : ‖∏ i ∈ s, u i‖ ≤ 1 := by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hu i
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) h1) ((mul_le_of_le_one_left (norm_nonneg _) (hv j)).trans ih)

/-- The cut-off products are nice, uniformly in the scale. -/
theorem nice_cut [Nonempty ι] (f : ι → 𝓢(ℝ, ℂ)) (x : ℝ) {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) :
    ∃ K, ∀ m, Nice K fun t => ∏ j, cut m (f j) (x - b j * t) := by
  obtain ⟨K, hK⟩ := nice_prod f x hb
  obtain ⟨L, hL⟩ := chi_lip
  have k0 := hK.nonneg
  let M : ℝ := ∑ j, L * |b j|
  have m0 : 0 ≤ M := by positivity
  refine ⟨K + K * M, fun m => ?_⟩
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  let X : ℝ → ℂ := fun t => ∏ j, (chi ((x - b j * t) / (m + 1)) : ℂ)
  have c1 : ∀ y, ‖(chi y : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg _)]; exact chi_le _
  have X1 : ∀ t, ‖X t‖ ≤ 1 := fun t => by
    show ‖∏ j, _‖ ≤ 1
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => c1 _
  have X2 : ∀ s t, ‖X s - X t‖ ≤ M * |s - t| := fun s t => by
    refine (prod_sub_le Finset.univ _ _ (fun j => c1 _) fun j => c1 _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hL.dist_le_mul ((x - b j * s) / (m + 1)) ((x - b j * t) / (m + 1))
    rw [Real.dist_eq, Real.dist_eq, show (x - b j * s) / ((m : ℝ) + 1) - (x - b j * t) / (m + 1) = -(b j * (s - t)) / (m + 1) by ring,
      abs_div, abs_neg, abs_mul, abs_of_pos hm0] at h
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hm) L.2
  have e : (fun t => ∏ j, cut m (f j) (x - b j * t)) = fun t => X t * ∏ j, f j (x - b j * t) := by
    funext t
    simp only [cut_apply, Finset.prod_mul_distrib]
    rfl
  rw [e]
  refine ⟨by positivity, fun s t => ?_, fun t => ?_⟩
  · set F : ℝ → ℂ := fun t => ∏ j, f j (x - b j * t)
    have e : X s * F s - X t * F t = X s * (F s - F t) + (X s - X t) * F t := by ring
    show ‖X s * F s - X t * F t‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖X s‖ * ‖F s - F t‖ ≤ K * |s - t| := (mul_le_of_le_one_left (norm_nonneg _) (X1 s)).trans (hK.lip s t)
    have h2 : ‖X s - X t‖ * ‖F t‖ ≤ M * |s - t| * K := mul_le_mul (X2 s t) (hK.bdd t) (norm_nonneg _) (by positivity)
    calc _ ≤ K * |s - t| + M * |s - t| * K := add_le_add h1 h2
      _ = _ := by ring
  · rw [norm_mul]
    have h2 : 0 ≤ K * M * (1 + t ^ 2)⁻¹ := by positivity
    calc _ ≤ K * (1 + t ^ 2)⁻¹ := (mul_le_of_le_one_left (norm_nonneg _) (X1 t)).trans (hK.dec t)
      _ ≤ (K + K * M) * (1 + t ^ 2)⁻¹ := by linarith

theorem tendsto_cut [Nonempty ι] (f : ι → 𝓢(ℝ, ℂ)) {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (x : ℝ) :
    Tendsto (fun m => T b (fun j => cut m (f j)) x) atTop (𝓝 (T b (fun j => f j) x)) := by
  obtain ⟨K, hK⟩ := nice_cut f x hb
  refine pv_tendsto hK fun t => tendsto_finsetProd _ fun j _ => ?_
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨m, hm⟩ := exists_nat_ge |x - b j * t|
  filter_upwards [eventually_ge_atTop m] with k hk
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : |(x - b j * t) / ((k : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    have : (m : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [cut_apply, chi_one h1, Complex.ofReal_one, one_mul]

/-- **Restriction to a class of parities does not decrease the norm**: for slopes `b j ≠ 0`, pairwise distinct, and any parities `s`,
a bound for the multilinear Hilbert transform `T_b` on the functions with parities `s` holds for all functions, with the same constant. -/
theorem bound_of_parity [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) {p : ι → ℝ≥0∞}
    (hp : ∀ j, p j ≠ 0) {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹) (s : Finset ι)
    (h : PVBoundOn (HasParity s) (trunc b) p r C) : PVBound (trunc b) p r C := by
  intro f _
  refine ⟨T b fun j => f j, fun x => tendsto_T f hb x, ?_⟩
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m : ℕ => T b fun j => cut m (f j)) ?_ ?_
    (T_meas f _).aestronglyMeasurable (Eventually.of_forall fun x => tendsto_cut f hb x)
  · refine Eventually.of_forall fun m => ?_
    refine (lower_compact hb hi hp hr0 hr hpr s h (fun j => cut m (f j)) (A := 2 * ((m : ℝ) + 1)) (by positivity)
      fun j => cut_supp m (f j)).trans ?_
    gcongr with j _
    exact eLpNorm_cut m (f j) (p j)
  · exact fun m => (T_meas (fun j => cut m (f j)) _).aestronglyMeasurable

/-- **Lower bound of the transfer theorem**, from one class of parities: a bound for the operator of Hartley type on the functions
with parities `s` gives the bound with the same constant for the multilinear Hilbert transform with slopes `s a`, for all functions. -/
theorem transfer_lower_parity [Nontrivial ι] {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) {p : ι → ℝ≥0∞}
    (hp : ∀ j, p j ≠ 0) {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹) (s : Finset ι)
    (h : PVBoundOn (HasParity s) (truncHar a) p r C) : PVBound (trunc fun j => sg s j * a j) p r C := by
  refine bound_of_parity (slopes_ne ha s) (slopes_inj ha hi s) hp hr0 hr hpr s fun f hf => ?_
  obtain ⟨g, h1, h2⟩ := h f hf
  exact ⟨g, fun x => by simpa only [truncHar_of_parity hf] using h1 x, h2⟩

/-- **Lower bound of the transfer theorem.** -/
theorem transfer_lower [Nontrivial ι] {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) {p : ι → ℝ≥0∞}
    (hp : ∀ j, p j ≠ 0) {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹)
    (h : PVBound (truncHar a) p r C) (s : Finset ι) : PVBound (trunc fun j => sg s j * a j) p r C :=
  transfer_lower_parity ha hi hp hr0 hr hpr s fun f _ => h f trivial

/-- Conversely, a bound for one multilinear Hilbert transform is a bound for the operator of Hartley type on one class of parities. -/
theorem parity_of_trunc {a : ι → ℝ} {p : ι → ℝ≥0∞} {r C : ℝ≥0∞} {s : Finset ι}
    (h : PVBound (trunc fun j => sg s j * a j) p r C) : PVBoundOn (HasParity s) (truncHar a) p r C := by
  intro f hf
  obtain ⟨g, h1, h2⟩ := h f trivial
  exact ⟨g, fun x => by simpa only [truncHar_of_parity hf] using h1 x, h2⟩

/-- **The transfer theorem on one class of parities**: the two bounds are equivalent, with the same constant. -/
theorem transfer_parity_iff [Nontrivial ι] {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) {p : ι → ℝ≥0∞}
    (hp : ∀ j, p j ≠ 0) {r C : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) (hpr : ∑ j, (p j)⁻¹ = r⁻¹) (s : Finset ι) :
    PVBoundOn (HasParity s) (truncHar a) p r C ↔ PVBound (trunc fun j => sg s j * a j) p r C :=
  ⟨transfer_lower_parity ha hi hp hr0 hr hpr s, parity_of_trunc⟩

end TrilinearHilbert.Hartley

end
