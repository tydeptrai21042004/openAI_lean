/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_8
import TrilinearHilbert.Section04.Lemma4_9_Chart

/-!
# Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate

## Contents

1. The local form `H_I` (p. 4); Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)`; Lemma 4.11, second bound
2. Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate
3. Lemma 4.11, first bound: from slots and Fourier modes to the circle averages
4. Lemma 4.11, first bound: absolutely convergent kernels and `L²` inputs (p. 27)
5. Lemma 4.11, first bound, for the local form `H_I` (p. 27)
6. Lemma 4.11: the Fourier series of the kernel (p. 27)
-/

/-!
# The local form `H_I` (p. 4); Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)`; Lemma 4.11, second bound

For an interval `I` of length `r` and a kernel `w_I`, the paper (p. 4) defines

  `H_I(z₀, z₁, z₂, z₃) = r⁻² ∫_{ℝ²} w_I(x, t) ∏_{j=0}^{3} z_j(x + j t) dx dt`.

This part proves:

* `lintegral_comp_mul_real` — `∫ g(c t) dt = |c|⁻¹ ∫ g` for `c ≠ 0`.
* `progression_two_L1` — the change of variables `(x, t) ↦ (y_j, y_i)`:
  `∫∫ f(x + j t) g(x + i t) dx dt = |i - j|⁻¹ ∫ f ∫ g` for `i ≠ j`
  (Lebesgue integrals, any measurable `f, g ≥ 0`).
* `enorm_prod_two_slots` — a product of four complex numbers, two of them free and two
  bounded by `B`.
* `HI_two_L1` — **Lemma 2.1 with `p_a = p_b = 1` and the other two exponents `∞`**, which is
  also **the second bound of Lemma 4.11**: for any two distinct slots `a ≠ b`,

  `|H_I(z)| ≤ W · B² · |b - a|⁻¹ · ‖z_a‖_{1,I} ‖z_b‖_{1,I}`,

  when `|w_I| ≤ W`, `w_I(x, t) ≠ 0` only if every `x + j t` lies in `I`, and the two other
  inputs are bounded by `B`. Norms with subscript `I` are normalized: `‖f‖_{1,I} = r⁻¹ ∫_I |f|`.

The kernel enters only through `W` and the support condition, which is admissibility
condition (1) on p. 4 (the margin `c₀ r` is not needed here) together with the supremum bound
from condition (3).
-/

namespace TrilinearHilbert.Manuscript.LocalForm

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

/-- The local form `H_I(z₀, z₁, z₂, z₃)` with kernel `w` at scale `r`. -/
def HI (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) : ℂ :=
  (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)

/-- Dilation of Lebesgue measure. -/
theorem lintegral_comp_mul_real {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (c * t) = ENNReal.ofReal |c⁻¹| * ∫⁻ s, g s := by
  rw [← lintegral_map hg (measurable_const_mul c), Real.map_volume_mul_left hc,
    lintegral_smul_measure, smul_eq_mul]

/-- **Two progression coordinates**: `∫∫ f(x + j t) g(x + i t) = |i - j|⁻¹ ∫ f ∫ g`. -/
theorem progression_two_L1 {i j : ℝ} (hij : i ≠ j) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, ∫⁻ t, f (x + j * t) * g (x + i * t) =
      ENNReal.ofReal |(i - j)⁻¹| * (∫⁻ y, f y) * ∫⁻ y, g y := by
  have hc : i - j ≠ 0 := sub_ne_zero.2 hij
  have hm1 : AEMeasurable (Function.uncurry fun x t => f (x + j * t) * g (x + i * t))
      (volume.prod volume) := by
    have : Measurable fun p : ℝ × ℝ => f (p.1 + j * p.2) * g (p.1 + i * p.2) := by fun_prop
    exact this.aemeasurable
  have hm2 : AEMeasurable (Function.uncurry fun y t => f y * g (y + (i - j) * t))
      (volume.prod volume) := by
    have : Measurable fun p : ℝ × ℝ => f p.1 * g (p.1 + (i - j) * p.2) := by fun_prop
    exact this.aemeasurable
  calc ∫⁻ x, ∫⁻ t, f (x + j * t) * g (x + i * t)
      = ∫⁻ t, ∫⁻ x, f (x + j * t) * g (x + i * t) := lintegral_lintegral_swap hm1
    _ = ∫⁻ t, ∫⁻ y, f y * g (y + (i - j) * t) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_add_right_eq_self (fun y => f y * g (y + (i - j) * t)) (j * t)]
        refine lintegral_congr fun x => ?_
        show f (x + j * t) * g (x + i * t) = f (x + j * t) * g (x + j * t + (i - j) * t)
        rw [show x + j * t + (i - j) * t = x + i * t by ring]
    _ = ∫⁻ y, ∫⁻ t, f y * g (y + (i - j) * t) := (lintegral_lintegral_swap hm2).symm
    _ = ∫⁻ y, f y * (ENNReal.ofReal |(i - j)⁻¹| * ∫⁻ s, g s) := by
        refine lintegral_congr fun y => ?_
        have hgy : Measurable fun s => g (y + s) := hg.comp (measurable_const_add y)
        have hgt : Measurable fun t => g (y + (i - j) * t) :=
          hgy.comp (measurable_const_mul (i - j))
        rw [lintegral_const_mul _ hgt, lintegral_comp_mul_real hc (g := fun s => g (y + s)) hgy,
          lintegral_add_left_eq_self g y]
    _ = ENNReal.ofReal |(i - j)⁻¹| * (∫⁻ y, f y) * ∫⁻ y, g y := by
        rw [lintegral_mul_const _ hf]
        ring

/-- `|∏ u_j| ≤ |u_a| |u_b| B²` when the two other factors are bounded by `B`. -/
theorem enorm_prod_two_slots {a b : Fin 4} (hab : a ≠ b) (u : Fin 4 → ℂ) (B : ℝ≥0∞)
    (hB : ∀ j, j ≠ a → j ≠ b → ‖u j‖ₑ ≤ B) :
    ‖∏ j, u j‖ₑ ≤ ‖u a‖ₑ * ‖u b‖ₑ * B ^ 2 := by
  have e1 : ‖∏ j, u j‖ₑ = ∏ j, ‖u j‖ₑ := by
    rw [← ofReal_norm, Complex.norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hc : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ ({a, b} : Finset (Fin 4)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair_eq_two_iff.2 hab] at h1
    omega
  have e2 : ∏ j, ‖u j‖ₑ ≤
      ∏ j, (({a, b} : Finset (Fin 4)).piecewise (fun j => ‖u j‖ₑ) (fun _ => B)) j := by
    refine Finset.prod_le_prod fun j _ => ?_
    by_cases h : j ∈ ({a, b} : Finset (Fin 4))
    · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hB j h.1 h.2
  have e3 : ∏ j, (({a, b} : Finset (Fin 4)).piecewise (fun j => ‖u j‖ₑ) (fun _ => B)) j =
      ‖u a‖ₑ * ‖u b‖ₑ * B ^ 2 := by
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_pair hab, Finset.prod_const, hc]
  rw [e1]
  exact e2.trans (le_of_eq e3)

/-- **Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)` and Lemma 4.11, second bound**: for two distinct
slots `a ≠ b`,
`|H_I(z)| ≤ W B² |b - a|⁻¹ ‖z_a‖_{1,I} ‖z_b‖_{1,I}`. -/
theorem HI_two_L1 (r : ℝ) (hr : 0 < r) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) (I : Set ℝ)
    (hI : MeasurableSet I) {a b : Fin 4} (hab : a ≠ b) (W B : ℝ≥0∞)
    (hw : ∀ x t, ‖w x t‖ₑ ≤ W)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ I)
    (hB : ∀ j, j ≠ a → j ≠ b → ∀ y, ‖z j y‖ₑ ≤ B)
    (hza : Measurable (z a)) (hzb : Measurable (z b)) :
    ‖HI r w z‖ₑ ≤ W * B ^ 2 * ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
      (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z a y‖ₑ) * (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z b y‖ₑ) := by
  set Fa : ℝ → ℝ≥0∞ := I.indicator fun y => ‖z a y‖ₑ with hFa
  set Fb : ℝ → ℝ≥0∞ := I.indicator fun y => ‖z b y‖ₑ with hFb
  have mFa : Measurable Fa := hza.enorm.indicator hI
  have mFb : Measurable Fb := hzb.enorm.indicator hI
  have hba : ((b : ℕ) : ℝ) ≠ ((a : ℕ) : ℝ) := fun h => hab (Fin.ext (by exact_mod_cast h.symm))
  -- the pointwise bound
  have hpt : ∀ x t, ‖w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ ≤
      (W * B ^ 2 * Fa (x + ((a : ℕ) : ℝ) * t)) * Fb (x + ((b : ℕ) : ℝ) * t) := by
    intro x t
    by_cases h : w x t = 0
    · simp [h]
    have ha := hsupp x t h a
    have hb := hsupp x t h b
    rw [hFa, hFb, Set.indicator_of_mem ha, Set.indicator_of_mem hb, enorm_mul]
    have hp := enorm_prod_two_slots hab (fun j => z j (x + ((j : ℕ) : ℝ) * t)) B
      (fun j h1 h2 => hB j h1 h2 _)
    calc ‖w x t‖ₑ * ‖∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ
        ≤ W * (‖z a (x + ((a : ℕ) : ℝ) * t)‖ₑ * ‖z b (x + ((b : ℕ) : ℝ) * t)‖ₑ * B ^ 2) :=
          mul_le_mul' (hw x t) hp
      _ = W * B ^ 2 * ‖z a (x + ((a : ℕ) : ℝ) * t)‖ₑ * ‖z b (x + ((b : ℕ) : ℝ) * t)‖ₑ := by
          ring
  have hcore := progression_two_L1 hba (f := fun y => W * B ^ 2 * Fa y) (g := Fb)
    (mFa.const_mul _) mFb
  have hr2 : ENNReal.ofReal ((r ^ 2)⁻¹) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), sq, mul_inv]
  have hnorm : ‖(((r ^ 2)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((r ^ 2)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (r ^ 2)⁻¹)]
  unfold HI
  rw [enorm_mul, hnorm]
  calc ENNReal.ofReal ((r ^ 2)⁻¹) *
        ‖∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ
      ≤ ENNReal.ofReal ((r ^ 2)⁻¹) *
          ∫⁻ x, ∫⁻ t, ‖w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ := by
        exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun x => enorm_integral_le_lintegral_enorm _))
    _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) *
          ∫⁻ x, ∫⁻ t, (W * B ^ 2 * Fa (x + ((a : ℕ) : ℝ) * t)) *
            Fb (x + ((b : ℕ) : ℝ) * t) := by
        exact mul_le_mul' le_rfl (lintegral_mono fun x => lintegral_mono fun t => hpt x t)
    _ = ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
          (∫⁻ y, W * B ^ 2 * Fa y) * ∫⁻ y, Fb y) := by
        rw [hcore]
    _ = W * B ^ 2 * ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
          (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z a y‖ₑ) *
            (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z b y‖ₑ) := by
        rw [lintegral_const_mul _ mFa, hFa, hFb, lintegral_indicator hI, lintegral_indicator hI,
          hr2]
        ring

end

end TrilinearHilbert.Manuscript.LocalForm

/-!
# Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate

The paper reduces the first bound of Lemma 4.11 (by the Fourier expansion of the kernel) to
the progression averages on the fixed circle, and proves for them

  `|∫∫ R(y_j) g(y_i) b(y_k) c(y_ℓ) dμ(x) dμ(t)| ≤ ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`,  `y_s = x + s t`,

by three Cauchy–Schwarz steps followed by rescaling the cube parameters.  This part proves that
estimate on any abelian group `G` with a translation-invariant probability measure `μ` on which
multiplication by a nonzero integer preserves `μ` (true on `T₁₆`:
`Measure.measurePreserving_zsmul`), with the paper's argument:

1. `Φ = ∫ R · D₁`, `D₁(x) = ∫ g(x+αt) b(x+βt) c(x+γt) dt`; Cauchy–Schwarz in `x`, and
   `∫ |D₁|² = ∫_h Ψ₁(h)` (`integral_mul_conj_inner`).
2. In `Ψ₁(h)` move the `c`-factor to the base point (`integral_shift`), Cauchy–Schwarz again:
   `|Ψ₁(h)| ≤ ‖Δ_h c‖₂ ‖D₂(h)‖₂ ≤ ‖D₂(h)‖₂`.
3. `∫ |D₂(h)|² = ∫_{h'} Ψ₂(h,h')`, and `Ψ₂(h,h') = (∫ Δ b)(∫ Δ²g)` (`integral_factor`).
4. Two more Cauchy–Schwarz (Jensen) steps and `∫_{h,h'} |∫ Δ_{h,h'} g|² = ‖g‖_U⁸`
   (`gowers8_eq_Z`), after rescaling `h ↦ α h`, `h' ↦ (α-γ) h'`.

Main results:
* `vonNeumann_one` — for `|g|, |b|, |c| ≤ 1`: `|Φ| ≤ ‖R‖₂ ‖g‖_U`.
* `vonNeumann` — for `|g| ≤ M_g`, `|b| ≤ M_b`, `|c| ≤ M_c` (`M > 0`):
  `|Φ| ≤ ‖R‖₂ ‖g‖_U M_b M_c`.
* `vonNeumann_circle` — the statement on `T₁₆`.

`α, β, γ` are the slot differences `i - j, k - j, ℓ - j`; the hypotheses used are
`α ≠ 0`, `α ≠ γ`, `α ≠ β` (all true for four distinct slots).
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Generic helpers -/

theorem nle1 {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

theorem cle1 {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖conj a‖ ≤ 1 := by
  rw [Complex.norm_conj]
  exact ha

theorem en1 {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

theorem int1 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (ν : Measure X)
    [IsFiniteMeasure ν] {F : X → E} (hF : Measurable F) (h1 : ∀ x, ‖F x‖ ≤ 1) :
    Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ h1)

theorem nint1 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → E} (h1 : ∀ x, ‖F x‖ ≤ 1) :
    ‖∫ x, F x ∂ν‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ h1)
  rwa [probReal_univ, mul_one] at h

theorem meas_param {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] {F : X → Y → ℂ} (hF : Measurable fun p : X × Y => F p.1 p.2) :
    Measurable fun x => ∫ y, F x y ∂ν :=
  (StronglyMeasurable.integral_prod_right' (ν := ν) (f := fun p : X × Y => F p.1 p.2)
    hF.stronglyMeasurable).measurable

theorem meas_param_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] {F : X → Y → ℝ} (hF : Measurable fun p : X × Y => F p.1 p.2) :
    Measurable fun x => ∫ y, F x y ∂ν :=
  (StronglyMeasurable.integral_prod_right' (ν := ν) (f := fun p : X × Y => F p.1 p.2)
    hF.stronglyMeasurable).measurable

/-- Cauchy–Schwarz for a Bochner integral of a product. -/
theorem enorm_integral_mul_le {X : Type*} [MeasurableSpace X] (ν : Measure X) {F K : X → ℂ}
    (hF : Measurable F) (hK : Measurable K) :
    ‖∫ x, F x * K x ∂ν‖ₑ ≤
      (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖K x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
  calc ‖∫ x, F x * K x ∂ν‖ₑ ≤ ∫⁻ x, ‖F x * K x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ((fun x => ‖F x‖ₑ) * fun x => ‖K x‖ₑ) x ∂ν :=
        lintegral_congr fun x => enorm_mul _ _
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        hF.enorm.aemeasurable hK.enorm.aemeasurable

/-- Jensen: `∫ f ≤ (∫ f²)^{1/2}` on a probability space. -/
theorem jensen2 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, f x ∂ν ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (aemeasurable_const : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) ν)
  have e1 : ∫⁻ _x, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ν = 1 := by
    simp only [ENNReal.one_rpow, lintegral_const, measure_univ, one_mul]
  rw [e1, ENNReal.one_rpow, mul_one] at h
  calc ∫⁻ x, f x ∂ν = ∫⁻ x, (f * fun _ => (1 : ℝ≥0∞) : X → ℝ≥0∞) x ∂ν :=
        lintegral_congr fun x => (mul_one _).symm
    _ ≤ _ := h

/-- `∫ f^{1/2} ≤ (∫ f)^{1/2}` on a probability space. -/
theorem sqrt_jensen {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) ∂ν ≤ (∫⁻ x, f x ∂ν) ^ (1 / 2 : ℝ) := by
  have h := jensen2 ν (f := fun x => f x ^ (1 / 2 : ℝ)) (hf.pow_const _).aemeasurable
  have e : ∀ x, (f x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = f x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [e] at h
  exact h

theorem lint_sq_le_one {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℂ} (h1 : ∀ x, ‖F x‖ ≤ 1) : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν ≤ 1 :=
  calc ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν :=
        lintegral_mono fun x => ENNReal.rpow_le_one (en1 (h1 x)) (by norm_num)
    _ = 1 := by rw [lintegral_const, measure_univ, one_mul]

/-- Moving the middle factor of a triple product to the front preserves the measure. -/
theorem tau_mp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) [SFinite μa] [SFinite μb] [SFinite μc] :
    MeasurePreserving (fun p : A × B × C => (p.2.1, p.1, p.2.2)) (μa.prod (μb.prod μc))
      (μb.prod (μa.prod μc)) := by
  have h := (measurePreserving_prodAssoc μb μa μc).comp
    (((Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod (MeasurePreserving.id μc)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μb μc)))
  exact h

/-! ### The setting -/

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-- The multiplicative difference `Δ_{n h} f (y) = f(y) · conj f(y + n h)`. -/
def mdiff (n : ℤ) (f : G → ℂ) (h y : G) : ℂ := f y * conj (f (y + n • h))

theorem mdiff_le (n : ℤ) {f : G → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (h y : G) : ‖mdiff n f h y‖ ≤ 1 :=
  nle1 (hf y) (cle1 (hf _))

/-- The three-factor progression integrand. -/
def V3 (g b c : G → ℂ) (α β γ : ℤ) (x t : G) : ℂ :=
  g (x + α • t) * b (x + β • t) * c (x + γ • t)

/-- The two-factor progression integrand. -/
def V2 (u v : G → ℂ) (p q : ℤ) (x t : G) : ℂ := u (x + p • t) * v (x + q • t)

/-- The doubly differenced `g`. -/
def G2 (g : G → ℂ) (α α' : ℤ) (h h' y : G) : ℂ := mdiff α' (mdiff α g h) h' y

/-- The progression average `Φ = ∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)`. -/
def Phi (μ : Measure G) (α β γ : ℤ) (R g b c : G → ℂ) : ℂ :=
  ∫ x, ∫ t, R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)) ∂μ ∂μ

/-! ### Pointwise identities -/

theorem pt3 (g b c : G → ℂ) (α β γ : ℤ) (x t h : G) :
    V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) =
      mdiff γ c h (x + γ • t) *
        (mdiff α g h (x + γ • t + (α - γ) • t) * mdiff β b h (x + γ • t + (β - γ) • t)) := by
  have a1 : x + γ • t + (α - γ) • t = x + α • t := by rw [sub_smul]; abel
  have a2 : x + γ • t + (β - γ) • t = x + β • t := by rw [sub_smul]; abel
  rw [a1, a2]
  simp only [V3, mdiff, map_mul, smul_add, ← add_assoc]
  ring

theorem pt2 (u v : G → ℂ) (p q : ℤ) (x t h : G) :
    V2 u v p q x t * conj (V2 u v p q x (t + h)) =
      mdiff q v h (x + q • t) * mdiff p u h (x + q • t + (p - q) • t) := by
  have a1 : x + q • t + (p - q) • t = x + p • t := by rw [sub_smul]; abel
  rw [a1]
  simp only [V2, mdiff, map_mul, smul_add, ← add_assoc]
  ring

theorem pt_cube (g : G → ℂ) (α α' : ℤ) (y h h' h'' : G) :
    Cube.cubeTerm (fun _ _ _ => g) (y, α • h, α' • h', h'') =
      G2 g α α' h h' y * conj (G2 g α α' h h' (y + h'')) := by
  show Cube.FA (fun _ _ _ => g) y (α • h) (α' • h') h'' *
      Cube.FB (fun _ _ _ => g) y (α • h) (α' • h') h'' = _
  simp only [Cube.FA, Cube.FB, G2, mdiff, map_mul, Complex.conj_conj]
  have e4 : y + h'' + α' • h' + α • h = y + α • h + α' • h' + h'' := by abel
  have e1 : y + α' • h' + α • h = y + α • h + α' • h' := add_right_comm _ _ _
  have e2 : y + h'' + α • h = y + α • h + h'' := add_right_comm _ _ _
  have e3 : y + h'' + α' • h' = y + α' • h' + h'' := add_right_comm _ _ _
  rw [e4, e1, e2, e3]
  ring

/-! ### Integral identities on `(G, μ)` -/

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- `∫ |∫ V(x,t) dt|² dx = ∫_h ∫_x ∫_t V(x,t) conj V(x,t+h)`. -/
theorem integral_mul_conj_inner {V : G → G → ℂ} (hV : Measurable fun p : G × G => V p.1 p.2)
    (h1 : ∀ x t, ‖V x t‖ ≤ 1) :
    ∫ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) ∂μ =
      ∫ h, ∫ x, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hW : Measurable fun q : (G × G) × G => V q.1.1 q.2 * conj (V q.1.1 (q.2 + q.1.2)) :=
    (hV.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hc.comp (hV.comp (measurable_fst.fst.prodMk (measurable_snd.add measurable_fst.snd))))
  have hb : ∀ x t h, ‖V x t * conj (V x (t + h))‖ ≤ 1 := fun x t h =>
    nle1 (h1 _ _) (cle1 (h1 _ _))
  have ha : ∀ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) =
      ∫ t, ∫ h, V x t * conj (V x (t + h)) ∂μ ∂μ := by
    intro x
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show V x t * conj (∫ s, V x s ∂μ) = ∫ h, V x t * conj (V x (t + h)) ∂μ
    rw [integral_const_mul, integral_conj, integral_add_left_eq_self (fun s => V x s) t]
  calc ∫ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) ∂μ
      = ∫ x, ∫ t, ∫ h, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ ha)
    _ = ∫ x, ∫ h, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact integral_integral_swap (int1 _
          (hW.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
          fun p => hb _ _ _)
    _ = ∫ h, ∫ x, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ :=
        integral_integral_swap (int1 _
          (meas_param μ (F := fun (p : G × G) t => V p.1 t * conj (V p.1 (t + p.2))) hW)
          fun p => nint1 μ fun t => hb _ _ _)

/-- Translating the base point by `n t`: `∫∫ F(x + n t, t) = ∫∫ F(x, t)`. -/
theorem integral_shift {F : G → G → ℂ} (hF : Measurable fun p : G × G => F p.1 p.2)
    (h1 : ∀ x t, ‖F x t‖ ≤ 1) (n : ℤ) :
    ∫ x, ∫ t, F (x + n • t) t ∂μ ∂μ = ∫ x, ∫ t, F x t ∂μ ∂μ := by
  have hs : Measurable fun p : G × G => F (p.1 + n • p.2) p.2 :=
    hF.comp ((measurable_fst.add (measurable_snd.const_smul n)).prodMk measurable_snd)
  rw [integral_integral_swap (f := fun x t => F (x + n • t) t) (int1 _ hs fun p => h1 _ _),
    integral_integral_swap (f := fun x t => F x t) (int1 _ hF fun p => h1 _ _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ∫ x, F (x + n • t) t ∂μ = ∫ x, F x t ∂μ
  calc ∫ x, F (x + n • t) t ∂μ = ∫ x, (fun y => F y t) (n • t + x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          show F (x + n • t) t = F (n • t + x) t
          rw [add_comm])
    _ = ∫ y, F y t ∂μ := integral_add_left_eq_self (fun y => F y t) (n • t)

/-- `∫∫ F(x) H(x + n t) = ∫ F ∫ H` when `t ↦ n t` preserves `μ`. -/
theorem integral_factor (Fx : G → ℂ) {H : G → ℂ} (hH : Measurable H) {n : ℤ}
    (hn : MeasurePreserving (fun z : G => n • z) μ μ) :
    ∫ x, ∫ t, Fx x * H (x + n • t) ∂μ ∂μ = (∫ x, Fx x ∂μ) * ∫ y, H y ∂μ := by
  have inner : ∀ x, ∫ t, H (x + n • t) ∂μ = ∫ y, H y ∂μ := by
    intro x
    have hm := integral_map (μ := μ) hn.measurable.aemeasurable (f := fun s => H (x + s))
      (by rw [hn.map_eq]; exact (hH.comp (measurable_const_add x)).aestronglyMeasurable)
    rw [hn.map_eq] at hm
    rw [← hm]
    exact integral_add_left_eq_self H x
  calc ∫ x, ∫ t, Fx x * H (x + n • t) ∂μ ∂μ = ∫ x, Fx x * ∫ y, H y ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show ∫ t, Fx x * H (x + n • t) ∂μ = Fx x * ∫ y, H y ∂μ
        rw [integral_const_mul, inner x]
    _ = (∫ x, Fx x ∂μ) * ∫ y, H y ∂μ := integral_mul_const _ _

/-- `∫_s ∫_y K(y) conj K(y + s) = (∫ K) conj (∫ K)`. -/
theorem integral_mul_conj_shift {K : G → ℂ} (hK : Measurable K) (h1 : ∀ y, ‖K y‖ ≤ 1) :
    ∫ s, ∫ y, K y * conj (K (y + s)) ∂μ ∂μ = (∫ y, K y ∂μ) * conj (∫ y, K y ∂μ) := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hm : Measurable fun p : G × G => K p.2 * conj (K (p.2 + p.1)) :=
    (hK.comp measurable_snd).mul (hc.comp (hK.comp (measurable_snd.add measurable_fst)))
  rw [integral_integral_swap (f := fun s y => K y * conj (K (y + s))) (int1 _ hm fun p => nle1 (h1 _) (cle1 (h1 _))),
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ∫ s, K y * conj (K (y + s)) ∂μ = K y * conj (∫ y, K y ∂μ)
  rw [integral_const_mul, integral_conj, integral_add_left_eq_self K y]

/-! ### The cube identity -/

section cube

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

set_option maxHeartbeats 2000000 in
/-- **The last integral is `‖g‖_U⁸`**: rescaling `h ↦ α h`, `h' ↦ α' h'`. -/
theorem gowers8_eq_G2 (g : G → ℂ) (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) {α α' : ℤ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Cube.gowers8 μ g =
      ∫ h, ∫ h', ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ ∂μ := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hψ : MeasurePreserving
      (fun v : G × G × G × G => (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1))
      (μ.prod (μ.prod (μ.prod μ))) (μ.prod (μ.prod (μ.prod μ))) := by
    have h1 := (MeasurePreserving.id μ).prod ((MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
    have h2 := (MeasurePreserving.id μ).prod (tau_mp μ μ μ)
    have h3 := tau_mp μ μ (μ.prod μ)
    have h4 := (MeasurePreserving.id μ).prod ((hsc α hα).prod
      ((hsc α' hα').prod (MeasurePreserving.id μ)))
    exact h4.comp (h3.comp (h2.comp h1))
  have hT : Measurable (Cube.cubeTerm (fun _ _ _ => g)) :=
    Cube.cubeTerm_measurable _ fun _ _ _ => hg
  have hT1 : ∀ z, ‖Cube.cubeTerm (fun _ _ _ => g) z‖ ≤ 1 := fun z =>
    (Cube.cubeTerm_bound _ zero_le_one (fun _ _ _ x => hg1 x) z).trans (by norm_num)
  have hTψ : Measurable fun v : G × G × G × G =>
      Cube.cubeTerm (fun _ _ _ => g) (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1) :=
    hT.comp hψ.measurable
  have hGm : ∀ h h', Measurable fun y => G2 g α α' h h' y := fun h h' => by
    simp only [G2, mdiff]
    fun_prop
  have hG1 : ∀ h h' y, ‖G2 g α α' h h' y‖ ≤ 1 := fun h h' y =>
    mdiff_le _ (mdiff_le _ hg1 h) h' y
  calc Cube.gowers8 μ g
      = ∫ u, Cube.cubeTerm (fun _ _ _ => g) u ∂(μ.prod (μ.prod (μ.prod μ))) := rfl
    _ = ∫ v, Cube.cubeTerm (fun _ _ _ => g) (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1)
          ∂(μ.prod (μ.prod (μ.prod μ))) := by
        conv_lhs => rw [← hψ.map_eq]
        exact integral_map hψ.measurable.aemeasurable hT.aestronglyMeasurable
    _ = ∫ h, ∫ h', ∫ h'', ∫ y, Cube.cubeTerm (fun _ _ _ => g) (y, α • h, α' • h', h'')
          ∂μ ∂μ ∂μ ∂μ := by
        refine (integral_prod _ (int1 _ hTψ fun v => hT1 _)).trans
          (integral_congr_ae (ae_of_all _ fun h => ?_))
        refine (integral_prod _ (int1 _ (hTψ.comp (measurable_const.prodMk measurable_id))
          fun v => hT1 _)).trans (integral_congr_ae (ae_of_all _ fun h' => ?_))
        exact integral_prod _ (int1 _ (hTψ.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))) fun v => hT1 _)
    _ = ∫ h, ∫ h', ∫ h'', ∫ y, G2 g α α' h h' y * conj (G2 g α α' h h' (y + h''))
          ∂μ ∂μ ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' =>
          integral_congr_ae (ae_of_all _ fun h'' => integral_congr_ae (ae_of_all _ fun y =>
            pt_cube g α α' y h h' h''))))
    _ = ∫ h, ∫ h', (∫ y, G2 g α α' h h' y ∂μ) * conj (∫ y, G2 g α α' h h' y ∂μ) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' =>
          integral_mul_conj_shift μ (hGm h h') (hG1 h h')))
    _ = ∫ h, ∫ h', ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' => by
          show (∫ y, G2 g α α' h h' y ∂μ) * conj (∫ y, G2 g α α' h h' y ∂μ) =
            ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ)
          rw [Complex.mul_conj', Complex.ofReal_pow]))

set_option maxHeartbeats 2000000 in
/-- **`‖g‖_U⁸` as the iterated integral of `|∫ Δ_{h,h'} g|²`.** -/
theorem gowers8_eq_Z (g : G → ℂ) (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) {α α' : ℤ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    ‖Cube.gowers8 μ g‖ₑ =
      ∫⁻ h, ∫⁻ h', ‖∫ y, G2 g α α' h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
  have hjoint : Measurable fun q : (G × G) × G => G2 g α α' q.1.1 q.1.2 q.2 := by
    have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
    simp only [G2, mdiff]
    fun_prop
  have hI : Measurable fun q : G × G => ∫ y, G2 g α α' q.1 q.2 y ∂μ :=
    meas_param μ (F := fun (q : G × G) y => G2 g α α' q.1 q.2 y) hjoint
  have hI1 : ∀ h h', ‖∫ y, G2 g α α' h h' y ∂μ‖ ≤ 1 := fun h h' =>
    nint1 μ fun y => mdiff_le _ (mdiff_le _ hg1 h) h' y
  have hr1 : ∀ h h', ‖(‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ)‖ ≤ 1 := fun h h' => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hI1 h h')
  have hrm : Measurable fun q : G × G => ‖∫ y, G2 g α α' q.1 q.2 y ∂μ‖ ^ 2 :=
    hI.norm.pow_const 2
  have hInner : ∀ h, Integrable (fun h' => ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2) μ := by
    intro h
    have hp : Measurable fun h' : G => (h, h') := measurable_const.prodMk measurable_id
    have a : Measurable fun h' : G => ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 := by
      have b := hrm.comp hp
      exact b
    exact int1 μ a (hr1 h)
  have hOuter : Integrable (fun h => ∫ h', ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 ∂μ) μ :=
    int1 _ (meas_param_real μ (F := fun h h' => ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2) hrm)
      fun h => nint1 μ fun h' => hr1 h h'
  rw [gowers8_eq_G2 μ hsc g hg hg1 hα hα']
  simp only [integral_complex_ofReal]
  rw [← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun h => integral_nonneg fun h' => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hOuter
      (ae_of_all _ fun h => integral_nonneg fun h' => sq_nonneg _)]
  refine lintegral_congr fun h => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hInner h) (ae_of_all _ fun h' => sq_nonneg _)]
  refine lintegral_congr fun h' => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

end cube

/-! ### The three Cauchy–Schwarz steps -/

section steps

variable (g b c : G → ℂ) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
  (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) (hc1 : ∀ y, ‖c y‖ ≤ 1) (α β γ : ℤ)

include hg hb hc hg1 hb1 hc1

/-- Step 1: `∫ |D₁|² ≤ ∫_h |Ψ₁(h)|`. -/
theorem step_one :
    ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ h, ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ∂μ := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hV : Measurable fun p : G × G => V3 g b c α β γ p.1 p.2 := by
    simp only [V3]
    fun_prop
  have hV1 : ∀ x t, ‖V3 g b c α β γ x t‖ ≤ 1 := fun x t =>
    nle1 (nle1 (hg1 _) (hb1 _)) (hc1 _)
  have hD := meas_param μ hV
  calc ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
      = ‖∫ x, (∫ t, V3 g b c α β γ x t ∂μ) * conj (∫ t, V3 g b c α β γ x t ∂μ) ∂μ‖ₑ :=
        (Cube.enorm_integral_mul_conj μ hD 1 fun x => nint1 μ fun t => hV1 x t).symm
    _ = ‖∫ h, ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ ∂μ‖ₑ := by
        rw [integral_mul_conj_inner μ hV hV1]
    _ ≤ _ := enorm_integral_le_lintegral_enorm _

/-- Step 2: `|Ψ₁(h)| ≤ ‖D₂(h)‖₂`. -/
theorem step_two (h : G) :
    ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ≤
      (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^
        (1 / 2 : ℝ) := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hF : Measurable fun p : G × G =>
      mdiff γ c h p.1 * V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hF1 : ∀ x t, ‖mdiff γ c h x * V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t‖ ≤ 1 :=
    fun x t => nle1 (mdiff_le _ hc1 _ _) (nle1 (mdiff_le _ hg1 _ _) (mdiff_le _ hb1 _ _))
  have hW : Measurable fun p : G × G => V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hD2 := meas_param μ hW
  have hCm : Measurable fun x => mdiff γ c h x := by
    simp only [mdiff]
    fun_prop
  have e : ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ =
      ∫ x, mdiff γ c h x * ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ := by
    calc ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ
        = ∫ x, ∫ t, mdiff γ c h (x + γ • t) *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) (x + γ • t) t ∂μ ∂μ :=
          integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t =>
            pt3 g b c α β γ x t h))
      _ = ∫ x, ∫ t, mdiff γ c h x *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ :=
          integral_shift μ (F := fun x t => mdiff γ c h x *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t) hF hF1 γ
      _ = _ := integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)
  rw [e]
  calc ‖∫ x, mdiff γ c h x * ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ‖ₑ
      ≤ (∫⁻ x, ‖mdiff γ c h x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) := enorm_integral_mul_le μ hCm hD2
    _ ≤ 1 * (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ)
          ∂μ) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_one (lint_sq_le_one μ (mdiff_le _ hc1 h))
          (by norm_num)) le_rfl
    _ = _ := one_mul _

/-- Step 3: `‖D₂(h)‖₂² ≤ ∫_{h'} |∫ Δ_{h,h'} g|`. -/
theorem step_three (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (hαβ : (α - γ) - (β - γ) ≠ 0) (h : G) :
    ∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ∂μ := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hW : Measurable fun p : G × G => V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hW1 : ∀ x t, ‖V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t‖ ≤ 1 := fun x t =>
    nle1 (mdiff_le _ hg1 _ _) (mdiff_le _ hb1 _ _)
  have hD2 := meas_param μ hW
  have hΨ : ∀ h', ‖∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
      conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ‖ₑ ≤
      ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ := by
    intro h'
    have hF : Measurable fun p : G × G => mdiff (β - γ) (mdiff β b h) h' p.1 *
        mdiff (α - γ) (mdiff α g h) h' (p.1 + ((α - γ) - (β - γ)) • p.2) := by
      simp only [mdiff]
      fun_prop
    have hF1 : ∀ x t, ‖mdiff (β - γ) (mdiff β b h) h' x *
        mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t)‖ ≤ 1 := fun x t =>
      nle1 (mdiff_le _ (mdiff_le _ hb1 h) _ _) (mdiff_le _ (mdiff_le _ hg1 h) _ _)
    have hGm : Measurable fun y => mdiff (α - γ) (mdiff α g h) h' y := by
      simp only [mdiff]
      fun_prop
    have e : ∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
        conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ =
        (∫ x, mdiff (β - γ) (mdiff β b h) h' x ∂μ) *
          ∫ y, G2 g α (α - γ) h h' y ∂μ := by
      calc _ = ∫ x, ∫ t, mdiff (β - γ) (mdiff β b h) h' (x + (β - γ) • t) *
              mdiff (α - γ) (mdiff α g h) h'
                (x + (β - γ) • t + ((α - γ) - (β - γ)) • t) ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t =>
              pt2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t h'))
        _ = ∫ x, ∫ t, mdiff (β - γ) (mdiff β b h) h' x *
              mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t) ∂μ ∂μ :=
            integral_shift μ (F := fun x t => mdiff (β - γ) (mdiff β b h) h' x *
              mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t)) hF hF1 (β - γ)
        _ = _ := integral_factor μ _ hGm (hsc _ hαβ)
    rw [e, enorm_mul]
    calc ‖∫ x, mdiff (β - γ) (mdiff β b h) h' x ∂μ‖ₑ * ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ
        ≤ 1 * ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ :=
          mul_le_mul' (en1 (nint1 μ fun x => mdiff_le _ (mdiff_le _ hb1 h) h' x)) le_rfl
      _ = _ := one_mul _
  calc ∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
      = ‖∫ x, (∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ) *
          conj (∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ) ∂μ‖ₑ :=
        (Cube.enorm_integral_mul_conj μ hD2 1 fun x => nint1 μ fun t => hW1 x t).symm
    _ = ‖∫ h', ∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
          conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ ∂μ‖ₑ := by
        rw [integral_mul_conj_inner μ hW hW1]
    _ ≤ ∫⁻ h', ‖∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
          conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ _ := lintegral_mono hΨ

end steps

/-! ### Assembly -/

/-- **Lemma 4.11, first bound, on the circle-type group (1-bounded inputs)**:
`|∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)| ≤ ‖R‖₂ ‖g‖_U`. -/
theorem vonNeumann_one (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g) (hb : Measurable b)
    (hc : Measurable c) (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) (hc1 : ∀ y, ‖c y‖ ≤ 1)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi μ α β γ R g b c‖ₑ ≤ eLpNorm R 2 μ * Cube.unorm μ g := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hV : Measurable fun p : G × G => V3 g b c α β γ p.1 p.2 := by
    simp only [V3]
    fun_prop
  have hD := meas_param μ hV
  -- S(h) = ∫_{h'} |∫ Δ_{h,h'} g|²
  have hjoint : Measurable fun q : (G × G) × G => G2 g α (α - γ) q.1.1 q.1.2 q.2 := by
    simp only [G2, mdiff]
    fun_prop
  have hI : Measurable fun q : G × G => ∫ y, G2 g α (α - γ) q.1 q.2 y ∂μ :=
    meas_param μ (F := fun (q : G × G) y => G2 g α (α - γ) q.1 q.2 y) hjoint
  have hS : Measurable fun h => ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ :=
    (hI.enorm.pow_const _).lintegral_prod_right'
  set Z := ∫⁻ h, ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ∂μ with hZ
  have hY1 : ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤ Z ^ (1 / 2 / 2 : ℝ) := by
    calc ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ h, ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ∂μ :=
          step_one μ g b c hg hb hc hg1 hb1 hc1 α β γ
      _ ≤ ∫⁻ h, (∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ∂μ) ^ (1 / 2 : ℝ) ∂μ :=
          lintegral_mono fun h => (step_two μ g b c hg hb hc hg1 hb1 hc1 α β γ h).trans
            (ENNReal.rpow_le_rpow (step_three μ g b c hg hb hc hg1 hb1 hc1 α β γ hsc hαβ h)
              (by norm_num))
      _ ≤ ∫⁻ h, ((∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^
            (1 / 2 : ℝ) ∂μ :=
          lintegral_mono fun h => ENNReal.rpow_le_rpow (jensen2 μ
            (hI.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable) (by norm_num)
      _ ≤ (∫⁻ h, (∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) := sqrt_jensen μ (hS.pow_const _)
      _ ≤ (Z ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (sqrt_jensen μ hS) (by norm_num)
      _ = Z ^ (1 / 2 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]
          norm_num
  have hZu : Z = ‖Cube.gowers8 μ g‖ₑ := (gowers8_eq_Z μ hsc g hg hg1 hα hαγ).symm
  have hr : eLpNorm R 2 μ = (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := Cube.eLp2 μ hR
  have e0 : Phi μ α β γ R g b c = ∫ x, R x * ∫ t, V3 g b c α β γ x t ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)
  rw [e0, hr]
  calc ‖∫ x, R x * ∫ t, V3 g b c α β γ x t ∂μ ∂μ‖ₑ
      ≤ (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        enorm_integral_mul_le μ hR hD
    _ ≤ (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (Z ^ (1 / 2 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hY1 (by norm_num))
    _ = (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * Cube.unorm μ g := by
        congr 1
        rw [← ENNReal.rpow_mul, hZu]
        unfold Cube.unorm
        norm_num

/-- Scaling the three bounded inputs. -/
theorem Phi_smul (R g b c : G → ℂ) (α β γ : ℤ) (k l m : ℂ) :
    Phi μ α β γ R (fun y => k * g y) (fun y => l * b y) (fun y => m * c y) =
      (k * l * m) * Phi μ α β γ R g b c := by
  unfold Phi
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ t, R x * (k * g (x + α • t) * (l * b (x + β • t)) * (m * c (x + γ • t))) ∂μ =
    k * l * m * ∫ t, R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show R x * (k * g (x + α • t) * (l * b (x + β • t)) * (m * c (x + γ • t))) =
    k * l * m * (R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)))
  ring

/-- **Lemma 4.11, first bound** (circle average form):
`|∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)| ≤ ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`, with `‖g‖_∞ ≤ M_g`,
`‖b‖_∞ ≤ M_b`, `‖c‖_∞ ≤ M_c`, all positive. -/
theorem vonNeumann (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g) (hb : Measurable b)
    (hc : Measurable c) {Mg Mb Mc : ℝ} (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi μ α β γ R g b c‖ₑ ≤
      eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc := by
  set g' : G → ℂ := fun y => ((Mg⁻¹ : ℝ) : ℂ) * g y with hg'
  set b' : G → ℂ := fun y => ((Mb⁻¹ : ℝ) : ℂ) * b y with hb'
  set c' : G → ℂ := fun y => ((Mc⁻¹ : ℝ) : ℂ) * c y with hc'
  have scale1 : ∀ {M : ℝ} (hM : 0 < M) {f : G → ℂ} (hf : ∀ y, ‖f y‖ ≤ M) (y : G),
      ‖((M⁻¹ : ℝ) : ℂ) * f y‖ ≤ 1 := by
    intro M hM f hf y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
    calc M⁻¹ * ‖f y‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hf y) (inv_nonneg.2 hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hmain := vonNeumann_one μ hsc R g' b' c' hR (measurable_const.mul hg)
    (measurable_const.mul hb) (measurable_const.mul hc) (scale1 hMg hg1) (scale1 hMb hb1)
    (scale1 hMc hc1) hα hαγ hαβ
  have eg : g = fun y => ((Mg : ℝ) : ℂ) * g' y := by
    funext y
    simp only [hg']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMg.ne', Complex.ofReal_one, one_mul]
  have eb : b = fun y => ((Mb : ℝ) : ℂ) * b' y := by
    funext y
    simp only [hb']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMb.ne', Complex.ofReal_one, one_mul]
  have ec : c = fun y => ((Mc : ℝ) : ℂ) * c' y := by
    funext y
    simp only [hc']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMc.ne', Complex.ofReal_one, one_mul]
  have en : ∀ {M : ℝ}, 0 < M → ‖((M : ℝ) : ℂ)‖ₑ = ENNReal.ofReal M := fun {M} hM => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hU : Cube.unorm μ g = ENNReal.ofReal Mg * Cube.unorm μ g' := by
    conv_lhs => rw [eg]
    rw [Cube.unorm_const_mul, en hMg]
  have hP : Phi μ α β γ R g b c = ((Mg : ℝ) : ℂ) * ((Mb : ℝ) : ℂ) * ((Mc : ℝ) : ℂ) *
      Phi μ α β γ R g' b' c' := by
    conv_lhs => rw [eg, eb, ec]
    exact Phi_smul μ R g' b' c' α β γ _ _ _
  rw [hP, enorm_mul, enorm_mul, enorm_mul, en hMg, en hMb, en hMc, hU]
  calc ENNReal.ofReal Mg * ENNReal.ofReal Mb * ENNReal.ofReal Mc * ‖Phi μ α β γ R g' b' c'‖ₑ
      ≤ ENNReal.ofReal Mg * ENNReal.ofReal Mb * ENNReal.ofReal Mc *
          (eLpNorm R 2 μ * Cube.unorm μ g') := mul_le_mul' le_rfl hmain
    _ = eLpNorm R 2 μ * (ENNReal.ofReal Mg * Cube.unorm μ g') * ENNReal.ofReal Mb *
          ENNReal.ofReal Mc := by ring

end

/-- **Lemma 4.11, first bound, on `T₁₆`** with its probability Haar measure: multiplication by a
nonzero integer preserves Haar measure on the compact divisible group `T₁₆`. -/
theorem vonNeumann_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    (R g b c : AddCircle (16 : ℝ) → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {Mg Mb Mc : ℝ} (hMg : 0 < Mg) (hMb : 0 < Mb)
    (hMc : 0 < Mc) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi AddCircle.haarAddCircle α β γ R g b c‖ₑ ≤
      eLpNorm R 2 AddCircle.haarAddCircle * Cube.unorm AddCircle.haarAddCircle g *
        ENNReal.ofReal Mb * ENNReal.ofReal Mc :=
  vonNeumann _ (fun _ hn => Measure.measurePreserving_zsmul _ hn) R g b c hR hg hb hc hMg hMb
    hMc hg1 hb1 hc1 hα hαγ hαβ

end TrilinearHilbert.Manuscript.VonNeumann

/-!
# Lemma 4.11, first bound: from slots and Fourier modes to the circle averages

The proof on p. 27 has two reductions before the three Cauchy–Schwarz steps:

* **Slots.** With `R` in slot `j`, `g` in slot `i`, `b, c` in slots `k, ℓ`, the substitution
  `x ↦ x - j t` turns the progression integral into `Φ` with `α = i - j`, `β = k - j`,
  `γ = ℓ - j` (`slots_eq_Phi`).
* **Fourier modes of the kernel.** A character `e(n₁x + n₂t)` of `(x, t)` is distributed among
  the slots (`x = y₀`, `t = y₁ - y₀`; `phase_split`). Multiplying an input by a character
  preserves its `L²` and supremum norms and its `U³` norm (`unorm_char`, `eLpNorm_char`).
  So every Fourier term obeys the circle bound, and the bound for a kernel with Fourier
  coefficients `a_m` carries the factor `∑ |a_m|` (`kernel_bound`).

Here the kernel is a finite trigonometric sum; for the paper's absolutely convergent
Fourier series one passes to the limit in `∑ |a_m| < ∞`.
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-! ### Characters -/

/-- A unimodular additive character. -/
def IsChar (χ : G → ℂ) : Prop := (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ x, ‖χ x‖ = 1

theorem IsChar.mul_conj_self {χ : G → ℂ} (hχ : IsChar χ) (x : G) : χ x * conj (χ x) = 1 := by
  rw [Complex.mul_conj', hχ.2 x]
  simp

theorem IsChar.mul_conj {χ ψ : G → ℂ} (hχ : IsChar χ) (hψ : IsChar ψ) :
    IsChar fun x => χ x * conj (ψ x) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · beta_reduce
    rw [hχ.1, hψ.1, map_mul]
    ring
  · rw [norm_mul, Complex.norm_conj, hχ.2, hψ.2, one_mul]

theorem isChar_one : IsChar (fun _ : G => (1 : ℂ)) :=
  ⟨fun _ _ => (one_mul _).symm, fun _ => norm_one⟩

/-- **Distributing a character of `(x, t)` among slots `0` and `1`**:
`χ₁(x) χ₂(t) = (χ₁ conj χ₂)(y₀) · χ₂(y₁)` with `y₀ = x`, `y₁ = x + t`. -/
theorem phase_split {χ₁ χ₂ : G → ℂ} (hχ₂ : IsChar χ₂) (x t : G) :
    χ₁ x * χ₂ t = (χ₁ x * conj (χ₂ x)) * χ₂ (x + t) := by
  rw [hχ₂.1, show χ₁ x * conj (χ₂ x) * (χ₂ x * χ₂ t) = χ₁ x * χ₂ t * (χ₂ x * conj (χ₂ x)) by
    ring, hχ₂.mul_conj_self, mul_one]

/-- A character does not change the cube integrand. -/
theorem cubeTerm_char {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) (x a b c : G) :
    Cube.cubeTerm (fun _ _ _ y => χ y * g y) (x, a, b, c) =
      Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
  calc Cube.cubeTerm (fun _ _ _ y => χ y * g y) (x, a, b, c)
      = ((χ x * conj (χ x)) ^ 4 * (χ a * conj (χ a)) ^ 2 * (χ b * conj (χ b)) ^ 2 *
          (χ c * conj (χ c)) ^ 2) * Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
        simp only [Cube.cubeTerm, Cube.FA, Cube.FB, map_mul, hχ.1]
        ring
    _ = Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
        rw [hχ.mul_conj_self x, hχ.mul_conj_self a, hχ.mul_conj_self b, hχ.mul_conj_self c]
        ring

theorem gowers8_char (μ : Measure G) {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) :
    Cube.gowers8 μ (fun y => χ y * g y) = Cube.gowers8 μ g := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, c⟩ := z
  exact cubeTerm_char hχ g x a b c

/-- **Modulation by a character preserves `‖·‖_U`.** -/
theorem unorm_char (μ : Measure G) {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) :
    Cube.unorm μ (fun y => χ y * g y) = Cube.unorm μ g := by
  unfold Cube.unorm
  rw [gowers8_char μ hχ]

theorem norm_char_mul {ψ : G → ℂ} (hψ : ∀ y, ‖ψ y‖ = 1) (f : G → ℂ) (y : G) :
    ‖ψ y * f y‖ = ‖f y‖ := by
  rw [norm_mul, hψ y, one_mul]

/-- **Modulation by a unimodular function preserves `‖·‖₂`.** -/
theorem eLpNorm_char (μ : Measure G) {ψ f : G → ℂ} (hψm : Measurable ψ)
    (hψ : ∀ y, ‖ψ y‖ = 1) (hf : Measurable f) :
    eLpNorm (fun y => ψ y * f y) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_congr_norm_ae (hψm.mul hf).aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun y => norm_char_mul hψ f y)

/-! ### Slots -/

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- `integral_shift` for any bound `M`. -/
theorem integral_shiftM {F : G → G → ℂ} (hF : Measurable fun p : G × G => F p.1 p.2) (M : ℝ)
    (hM : ∀ x t, ‖F x t‖ ≤ M) (n : ℤ) :
    ∫ x, ∫ t, F (x + n • t) t ∂μ ∂μ = ∫ x, ∫ t, F x t ∂μ ∂μ := by
  have hs : Measurable fun p : G × G => F (p.1 + n • p.2) p.2 :=
    hF.comp ((measurable_fst.add (measurable_snd.const_smul n)).prodMk measurable_snd)
  rw [integral_integral_swap (f := fun x t => F (x + n • t) t) (Integrable.of_bound hs.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _)),
    integral_integral_swap (f := fun x t => F x t) (Integrable.of_bound hF.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ∫ x, F (x + n • t) t ∂μ = ∫ x, F x t ∂μ
  calc ∫ x, F (x + n • t) t ∂μ = ∫ x, (fun y => F y t) (n • t + x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          show F (x + n • t) t = F (n • t + x) t
          rw [add_comm])
    _ = ∫ y, F y t ∂μ := integral_add_left_eq_self (fun y => F y t) (n • t)

/-- **The slot reduction**: `∫∫ R(x+jt) g(x+it) b(x+kt) c(x+ℓt) = Φ_{i-j, k-j, ℓ-j}`. -/
theorem slots_eq_Phi (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 ≤ Mg) (hMb : 0 ≤ Mb)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (j i k ℓ : ℤ) :
    ∫ x, ∫ t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) ∂μ ∂μ =
      Phi μ (i - j) (k - j) (ℓ - j) R g b c := by
  have hF : Measurable fun p : G × G => R p.1 * (g (p.1 + (i - j) • p.2) *
      b (p.1 + (k - j) • p.2) * c (p.1 + (ℓ - j) • p.2)) := by fun_prop
  have hFb : ∀ x t, ‖R x * (g (x + (i - j) • t) * b (x + (k - j) • t) *
      c (x + (ℓ - j) • t))‖ ≤ MR * (Mg * Mb * Mc) := by
    intro x t
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (hR1 _) (mul_le_mul (mul_le_mul (hg1 _) (hb1 _) (norm_nonneg _) hMg)
      (hc1 _) (norm_nonneg _) (mul_nonneg hMg hMb)) (by positivity) hMR
  have e : ∀ x t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) =
      R (x + j • t) * (g (x + j • t + (i - j) • t) * b (x + j • t + (k - j) • t) *
        c (x + j • t + (ℓ - j) • t)) := by
    intro x t
    have a1 : x + j • t + (i - j) • t = x + i • t := by rw [sub_smul]; abel
    have a2 : x + j • t + (k - j) • t = x + k • t := by rw [sub_smul]; abel
    have a3 : x + j • t + (ℓ - j) • t = x + ℓ • t := by rw [sub_smul]; abel
    rw [a1, a2, a3]
  calc ∫ x, ∫ t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) ∂μ ∂μ
      = ∫ x, ∫ t, R (x + j • t) * (g (x + j • t + (i - j) • t) * b (x + j • t + (k - j) • t) *
          c (x + j • t + (ℓ - j) • t)) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => e x t))
    _ = Phi μ (i - j) (k - j) (ℓ - j) R g b c :=
        integral_shiftM μ (F := fun x t => R x * (g (x + (i - j) • t) * b (x + (k - j) • t) *
          c (x + (ℓ - j) • t))) hF _ hFb j

/-! ### One Fourier mode, and a trigonometric kernel -/

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

/-- **One Fourier mode**: if the character `χ₁(x) χ₂(t)` is distributed among the slots as
`ψ_R(y_j) ψ_g(y_i) ψ_b(y_k) ψ_c(y_ℓ)`, the mode obeys the circle bound. -/
theorem mode_bound (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg)
    (hMb : 0 < Mb) (hMc : 0 < Mc) (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg)
    (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc) {j i k ℓ : ℤ} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ ℓ) (χ₁ χ₂ ψR ψg ψb ψc : G → ℂ) (hψR : IsChar ψR) (hψg : IsChar ψg)
    (hψb : IsChar ψb) (hψc : IsChar ψc) (mψR : Measurable ψR) (mψg : Measurable ψg)
    (mψb : Measurable ψb) (mψc : Measurable ψc)
    (hphase : ∀ x t, ψR (x + j • t) * ψg (x + i • t) * ψb (x + k • t) * ψc (x + ℓ • t) =
      χ₁ x * χ₂ t) :
    ‖∫ x, ∫ t, (χ₁ x * χ₂ t) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ‖ₑ ≤
      eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc := by
  set R' : G → ℂ := fun y => ψR y * R y
  set g' : G → ℂ := fun y => ψg y * g y
  set b' : G → ℂ := fun y => ψb y * b y
  set c' : G → ℂ := fun y => ψc y * c y
  have e : ∫ x, ∫ t, (χ₁ x * χ₂ t) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ =
      ∫ x, ∫ t, R' (x + j • t) * (g' (x + i • t) * b' (x + k • t) * c' (x + ℓ • t)) ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => by
      show (χ₁ x * χ₂ t) * (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) =
        ψR (x + j • t) * R (x + j • t) * (ψg (x + i • t) * g (x + i • t) *
          (ψb (x + k • t) * b (x + k • t)) * (ψc (x + ℓ • t) * c (x + ℓ • t)))
      rw [← hphase]
      ring))
  have b1 : ∀ y, ‖R' y‖ ≤ MR := fun y => (norm_char_mul hψR.2 R y).le.trans (hR1 y)
  have b2 : ∀ y, ‖g' y‖ ≤ Mg := fun y => (norm_char_mul hψg.2 g y).le.trans (hg1 y)
  have b3 : ∀ y, ‖b' y‖ ≤ Mb := fun y => (norm_char_mul hψb.2 b y).le.trans (hb1 y)
  have b4 : ∀ y, ‖c' y‖ ≤ Mc := fun y => (norm_char_mul hψc.2 c y).le.trans (hc1 y)
  rw [e, slots_eq_Phi μ R' g' b' c' (mψR.mul hR) (mψg.mul hg) (mψb.mul hb) (mψc.mul hc)
      hMR hMg.le hMb.le b1 b2 b3 b4 j i k ℓ,
    ← eLpNorm_char μ mψR hψR.2 hR, ← unorm_char μ hψg g]
  exact vonNeumann μ hsc R' g' b' c' (mψR.mul hR) (mψg.mul hg) (mψb.mul hb) (mψc.mul hc)
    hMg hMb hMc b2 b3 b4 (by omega) (by omega) (by omega)

/-- **Lemma 4.11, first bound, for a trigonometric kernel**:
`w(x,t) = ∑_m a_m χ₁ₘ(x) χ₂ₘ(t)` with each mode distributed among the slots gives
`|∫∫ w · R(y_j) g(y_i) b(y_k) c(y_ℓ)| ≤ (∑ |a_m|) ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`. -/
theorem kernel_bound {ι : Type*} (S : Finset ι) (a : ι → ℂ) (R g b c : G → ℂ)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) {j i k ℓ : ℤ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (χ₁ χ₂ ψR ψg ψb ψc : ι → G → ℂ) (hχ₁ : ∀ m, IsChar (χ₁ m)) (hχ₂ : ∀ m, IsChar (χ₂ m))
    (mχ₁ : ∀ m, Measurable (χ₁ m)) (mχ₂ : ∀ m, Measurable (χ₂ m))
    (hψR : ∀ m, IsChar (ψR m)) (hψg : ∀ m, IsChar (ψg m)) (hψb : ∀ m, IsChar (ψb m))
    (hψc : ∀ m, IsChar (ψc m)) (mψR : ∀ m, Measurable (ψR m)) (mψg : ∀ m, Measurable (ψg m))
    (mψb : ∀ m, Measurable (ψb m)) (mψc : ∀ m, Measurable (ψc m))
    (hphase : ∀ m x t, ψR m (x + j • t) * ψg m (x + i • t) * ψb m (x + k • t) *
      ψc m (x + ℓ • t) = χ₁ m x * χ₂ m t) :
    ‖∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ‖ₑ ≤
      (∑ m ∈ S, ‖a m‖ₑ) *
        (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  set P : G → G → ℂ := fun x t => R (x + j • t) * (g (x + i • t) * b (x + k • t) *
    c (x + ℓ • t)) with hP
  set f : ι → G → G → ℂ := fun m x t => a m * ((χ₁ m x * χ₂ m t) * P x t) with hf
  have hPm : Measurable fun p : G × G => P p.1 p.2 := by
    simp only [hP]
    fun_prop
  have hPb : ∀ x t, ‖P x t‖ ≤ MR * (Mg * Mb * Mc) := by
    intro x t
    simp only [hP]
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (hR1 _) (mul_le_mul (mul_le_mul (hg1 _) (hb1 _) (norm_nonneg _) hMg.le)
      (hc1 _) (norm_nonneg _) (mul_nonneg hMg.le hMb.le)) (by positivity) hMR
  have hfm : ∀ m, Measurable fun p : G × G => f m p.1 p.2 := fun m => by
    have h1 := mχ₁ m
    have h2 := mχ₂ m
    exact measurable_const.mul (((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul hPm)
  have hfb : ∀ m x t, ‖f m x t‖ ≤ ‖a m‖ * (MR * (Mg * Mb * Mc)) := by
    intro m x t
    simp only [hf]
    rw [norm_mul, norm_mul, norm_mul, (hχ₁ m).2, (hχ₂ m).2, one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (hPb x t) (norm_nonneg _)
  have hinner : ∀ x, ∀ m ∈ S, Integrable (fun t => f m x t) μ := fun x m _ =>
    Integrable.of_bound ((hfm m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      _ (ae_of_all _ fun t => hfb m x t)
  have houter : ∀ m ∈ S, Integrable (fun x => ∫ t, f m x t ∂μ) μ := fun m _ =>
    Integrable.of_bound (meas_param μ (hfm m)).aestronglyMeasurable (‖a m‖ * (MR * (Mg * Mb * Mc)))
      (ae_of_all _ fun x => by
        have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun t => hfb m x t)
        rwa [probReal_univ, mul_one] at h)
  have e1 : ∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ ∂μ =
      ∑ m ∈ S, ∫ x, ∫ t, f m x t ∂μ ∂μ := by
    rw [← integral_finsetSum S houter]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ = ∑ m ∈ S, ∫ t, f m x t ∂μ
    rw [← integral_finsetSum S (hinner x)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t = ∑ m ∈ S, a m * ((χ₁ m x * χ₂ m t) * P x t)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have e2 : ∀ m, ∫ x, ∫ t, f m x t ∂μ ∂μ =
      a m * ∫ x, ∫ t, (χ₁ m x * χ₂ m t) * P x t ∂μ ∂μ := fun m => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact integral_const_mul _ _
  show ‖∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ ∂μ‖ₑ ≤ _
  rw [e1, Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [e2, enorm_mul]
  exact mul_le_mul' le_rfl (mode_bound μ hsc R g b c hR hg hb hc hMR hMg hMb hMc hR1 hg1 hb1
    hc1 hij hik hil (χ₁ m) (χ₂ m) (ψR m) (ψg m) (ψb m) (ψc m) (hψR m) (hψg m) (hψb m) (hψc m)
    (mψR m) (mψg m) (mψb m) (mψc m) (hphase m))

end

end TrilinearHilbert.Manuscript.VonNeumann

/-!
# Lemma 4.11, first bound: absolutely convergent kernels and `L²` inputs (p. 27)

`Lemma411Reduction.kernel_bound` treats a finite trigonometric kernel and bounded `R, g`.
The paper then says: "The argument starts with bounded inputs; the mixed-cube estimate in
Lemma 4.8 and `L²` approximation extend it to the stated class. Summing the kernel's absolutely
convergent Fourier series proves the first bound."  This part carries out both steps for

  `Lam w R g b c = ∫ w(x,t) R(x+jt) g(x+it) b(x+kt) c(x+ℓt) d(μ×μ)`.

* `Itg_lint` — the crude bound `∫ |…| ≤ W ‖R‖₂ ‖g‖₂ ‖b‖_∞ ‖c‖_∞`: each of `R, g` is evaluated at
  a translate of the base point, so Cauchy–Schwarz suffices.
* `Lam_series` — the kernel is `∑' m, a_m χ₁ₘ(x) χ₂ₘ(t)` with `∑ |a_m| < ∞`; `R, g` bounded.
* `Lam_L2` — **the same bound for all `R, g ∈ L²`**, by truncation.
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-- The integrand of the kernel-weighted progression form. -/
def Itg (w : G × G → ℂ) (R g b c : G → ℂ) (j i k ℓ : ℤ) (z : G × G) : ℂ :=
  w z * (R (z.1 + j • z.2) * (g (z.1 + i • z.2) * b (z.1 + k • z.2) * c (z.1 + ℓ • z.2)))

/-- The kernel-weighted progression form. -/
def Lam (μ : Measure G) (w : G × G → ℂ) (R g b c : G → ℂ) (j i k ℓ : ℤ) : ℂ :=
  ∫ z, Itg w R g b c j i k ℓ z ∂(μ.prod μ)

theorem slot_measurable (n : ℤ) : Measurable fun z : G × G => z.1 + n • z.2 :=
  measurable_fst.add (measurable_snd.const_smul n)

theorem Itg_measurable {w : G × G → ℂ} {R g b c : G → ℂ} (hw : Measurable w)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    (j i k ℓ : ℤ) : Measurable (Itg w R g b c j i k ℓ) :=
  hw.mul ((hR.comp (slot_measurable j)).mul
    (((hg.comp (slot_measurable i)).mul (hb.comp (slot_measurable k))).mul
      (hc.comp (slot_measurable ℓ))))

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Two slots: `∫∫ |R(x+jt)| |g(x+it)| ≤ ‖R‖₂ ‖g‖₂`. -/
theorem lint_two {R g : G → ℂ} (hR : Measurable R) (hg : Measurable g) (j i : ℤ) :
    ∫⁻ z : G × G, ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ ∂(μ.prod μ) ≤
      eLpNorm R 2 μ * eLpNorm g 2 μ := by
  have hv : ∀ {f : G → ℂ}, Measurable f → ∀ n : ℤ,
      ∫⁻ z : G × G, ‖f (z.1 + n • z.2)‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) = ∫⁻ y, Cube.sq2 f y ∂μ :=
    fun {f} hf n => Telescope.lintegral_vertex μ μ (F := Cube.sq2 f) (Cube.sq2_measurable hf)
      (s := fun t => n • t) (measurable_const_smul n)
  rw [Cube.eLp2 μ hR, Cube.eLp2 μ hg, ← hv hR j, ← hv hg i]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ)
    (f := fun z : G × G => ‖R (z.1 + j • z.2)‖ₑ) (g := fun z : G × G => ‖g (z.1 + i • z.2)‖ₑ)
    Real.HolderConjugate.two_two
    (hR.comp (slot_measurable j)).enorm.aemeasurable
    (hg.comp (slot_measurable i)).enorm.aemeasurable

/-- **The crude bound.** -/
theorem Itg_lint {w : G × G → ℂ} {R g b c : G → ℂ} (hR : Measurable R) (hg : Measurable g)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (j i k ℓ : ℤ) :
    ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ) ≤
      W * Kb * Kc * (eLpNorm R 2 μ * eLpNorm g 2 μ) := by
  have hpt : ∀ z : G × G, ‖Itg w R g b c j i k ℓ z‖ₑ ≤
      W * Kb * Kc * (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ) := by
    intro z
    unfold Itg
    rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul]
    calc ‖w z‖ₑ * (‖R (z.1 + j • z.2)‖ₑ *
          (‖g (z.1 + i • z.2)‖ₑ * ‖b (z.1 + k • z.2)‖ₑ * ‖c (z.1 + ℓ • z.2)‖ₑ))
        = ‖w z‖ₑ * ‖b (z.1 + k • z.2)‖ₑ * ‖c (z.1 + ℓ • z.2)‖ₑ *
            (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (hW z) (hKb _)) (hKc _)) le_rfl
  have hm : Measurable fun z : G × G => ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ :=
    (hR.comp (slot_measurable j)).enorm.mul (hg.comp (slot_measurable i)).enorm
  calc ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ z : G × G, W * Kb * Kc * (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ)
          ∂(μ.prod μ) := lintegral_mono hpt
    _ = W * Kb * Kc * ∫⁻ z : G × G, ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ ∂(μ.prod μ) :=
        lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (lint_two μ hR hg j i)

theorem Lam_crude {w : G × G → ℂ} {R g b c : G → ℂ} (hR : Measurable R) (hg : Measurable g)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (j i k ℓ : ℤ) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ W * Kb * Kc * (eLpNorm R 2 μ * eLpNorm g 2 μ) :=
  (enorm_integral_le_lintegral_enorm _).trans (Itg_lint μ hR hg hW hKb hKc j i k ℓ)

theorem Itg_integrable {w : G × G → ℂ} {R g b c : G → ℂ} (hw : Measurable w)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (hW' : W < ⊤) (hKb' : Kb < ⊤) (hKc' : Kc < ⊤) (hR2 : eLpNorm R 2 μ < ⊤)
    (hg2 : eLpNorm g 2 μ < ⊤) (j i k ℓ : ℤ) :
    Integrable (Itg w R g b c j i k ℓ) (μ.prod μ) := by
  refine ⟨(Itg_measurable hw hR hg hb hc j i k ℓ).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ) < ⊤
  exact (Itg_lint μ hR hg hW hKb hKc j i k ℓ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hW' hKb') hKc')
      (ENNReal.mul_lt_top hR2 hg2))

/-! ### The kernel as an absolutely convergent series of characters -/

/-- Characters `χ₁ₘ(x) χ₂ₘ(t)`, each distributed among the four slots. -/
structure Modes (ι : Type*) (G : Type*) [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] [MeasurableSub₂ G] [MeasurableConstSMul ℤ G] (j i k ℓ : ℤ) where
  χ₁ : ι → G → ℂ
  χ₂ : ι → G → ℂ
  ψR : ι → G → ℂ
  ψg : ι → G → ℂ
  ψb : ι → G → ℂ
  ψc : ι → G → ℂ
  hχ₁ : ∀ m, IsChar (χ₁ m)
  hχ₂ : ∀ m, IsChar (χ₂ m)
  hψR : ∀ m, IsChar (ψR m)
  hψg : ∀ m, IsChar (ψg m)
  hψb : ∀ m, IsChar (ψb m)
  hψc : ∀ m, IsChar (ψc m)
  mχ₁ : ∀ m, Measurable (χ₁ m)
  mχ₂ : ∀ m, Measurable (χ₂ m)
  mψR : ∀ m, Measurable (ψR m)
  mψg : ∀ m, Measurable (ψg m)
  mψb : ∀ m, Measurable (ψb m)
  mψc : ∀ m, Measurable (ψc m)
  hphase : ∀ m x t, ψR m (x + j • t) * ψg m (x + i • t) * ψb m (x + k • t) *
    ψc m (x + ℓ • t) = χ₁ m x * χ₂ m t

theorem IsChar.enorm_eq {χ : G → ℂ} (hχ : IsChar χ) (x : G) : ‖χ x‖ₑ = 1 := by
  rw [← ofReal_norm, hχ.2 x, ENNReal.ofReal_one]

variable {ι : Type*} {j i k ℓ : ℤ}

/-- One term of the kernel. -/
def kterm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) : ℂ :=
  a m * (Q.χ₁ m z.1 * Q.χ₂ m z.2)

theorem kterm_enorm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) :
    ‖kterm Q a m z‖ₑ = ‖a m‖ₑ := by
  unfold kterm
  rw [enorm_mul, enorm_mul, (Q.hχ₁ m).enorm_eq, (Q.hχ₂ m).enorm_eq, one_mul, mul_one]

theorem kterm_norm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) :
    ‖kterm Q a m z‖ = ‖a m‖ := by
  unfold kterm
  rw [norm_mul, norm_mul, (Q.hχ₁ m).2, (Q.hχ₂ m).2, one_mul, mul_one]

theorem kterm_measurable (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) :
    Measurable (kterm Q a m) :=
  measurable_const.mul (((Q.mχ₁ m).comp measurable_fst).mul ((Q.mχ₂ m).comp measurable_snd))

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

/-- **Lemma 4.11, first bound, for an absolutely convergent kernel**, bounded `R, g`. -/
theorem Lam_series (Q : Modes ι G j i k ℓ) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (a : ι → ℂ) (ha : Summable fun m => ‖a m‖) {w : G × G → ℂ} (hw : Measurable w)
    (hwa : ∀ z, w z = ∑' m, kterm Q a m z) {R g b c : G → ℂ}
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (hR2 : eLpNorm R 2 μ < ⊤) (hg2 : eLpNorm g 2 μ < ⊤) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) *
      (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  have hen : ∀ {f : G → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) → ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M :=
    fun {f M} h y => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h y)
  have hafin : ∑' m, ‖a m‖ₑ ≠ ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_ne_top
  have hsum : ∀ z, Summable fun m => kterm Q a m z := fun z =>
    Summable.of_norm (ha.congr fun m => (kterm_norm Q a m z).symm)
  set wS : Finset ι → G × G → ℂ := fun S z => ∑ m ∈ S, kterm Q a m z with hwS
  have hwSm : ∀ S, Measurable (wS S) := fun S =>
    Finset.measurable_fun_sum S fun m _ => kterm_measurable Q a m
  -- the tail of the kernel
  have htail : ∀ S z, ‖w z - wS S z‖ₑ ≤ ∑' m : {m // m ∉ S}, ‖a m‖ₑ := by
    intro S z
    have hsplit := (hsum z).sum_add_tsum_subtype_compl S
    have e : w z - wS S z = ∑' m : {m // m ∉ S}, kterm Q a m z := by
      rw [hwa z, ← hsplit]
      show (∑ m ∈ S, kterm Q a m z) + _ - ∑ m ∈ S, kterm Q a m z = _
      ring
    rw [e]
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
    exact tsum_congr fun m => kterm_enorm Q a m z
  have hSbd : ∀ S z, ‖wS S z‖ₑ ≤ ∑' m, ‖a m‖ₑ := by
    intro S z
    calc ‖wS S z‖ₑ ≤ ∑ m ∈ S, ‖kterm Q a m z‖ₑ := enorm_sum_le _ _
      _ = ∑ m ∈ S, ‖a m‖ₑ := Finset.sum_congr rfl fun m _ => kterm_enorm Q a m z
      _ ≤ ∑' m, ‖a m‖ₑ := ENNReal.sum_le_tsum S
  have htailfin : ∀ S : Finset ι, ∑' m : {m // m ∉ S}, ‖a m‖ₑ < ⊤ := fun S =>
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun m => ‖a m‖ₑ).trans_lt
      (lt_top_iff_ne_top.2 hafin)
  set K : ℝ≥0∞ := eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc
    with hK
  set E : ℝ≥0∞ := ENNReal.ofReal Mb * ENNReal.ofReal Mc * (eLpNorm R 2 μ * eLpNorm g 2 μ)
    with hE
  have hEfin : E ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hR2 hg2)).ne
  -- the bound at each finite stage
  have hstage : ∀ S : Finset ι, ‖Lam μ w R g b c j i k ℓ‖ₑ ≤
      (∑' m, ‖a m‖ₑ) * K + (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E := by
    intro S
    have hI1 : Integrable (Itg (wS S) R g b c j i k ℓ) (μ.prod μ) :=
      Itg_integrable μ (hwSm S) hR hg hb hc (hSbd S) (hen hb1) (hen hc1)
        (lt_top_iff_ne_top.2 hafin) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hR2 hg2 j i k ℓ
    have hI2 : Integrable (Itg (fun z => w z - wS S z) R g b c j i k ℓ) (μ.prod μ) :=
      Itg_integrable μ (hw.sub (hwSm S)) hR hg hb hc (htail S) (hen hb1) (hen hc1)
        (htailfin S) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hR2 hg2 j i k ℓ
    have hadd : Lam μ w R g b c j i k ℓ =
        Lam μ (wS S) R g b c j i k ℓ + Lam μ (fun z => w z - wS S z) R g b c j i k ℓ := by
      unfold Lam
      rw [← integral_add hI1 hI2]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Itg]
      ring
    have hfin : ‖Lam μ (wS S) R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) * K := by
      have e : Lam μ (wS S) R g b c j i k ℓ =
          ∫ x, ∫ t, (∑ m ∈ S, a m * (Q.χ₁ m x * Q.χ₂ m t)) *
            (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ :=
        integral_prod _ hI1
      rw [e]
      exact (kernel_bound μ hsc S a R g b c hR hg hb hc hMR hMg hMb hMc hR1 hg1 hb1 hc1
        hij hik hil Q.χ₁ Q.χ₂ Q.ψR Q.ψg Q.ψb Q.ψc Q.hχ₁ Q.hχ₂ Q.mχ₁ Q.mχ₂ Q.hψR Q.hψg Q.hψb
        Q.hψc Q.mψR Q.mψg Q.mψb Q.mψc Q.hphase).trans
        (mul_le_mul' (ENNReal.sum_le_tsum S) le_rfl)
    have hrest : ‖Lam μ (fun z => w z - wS S z) R g b c j i k ℓ‖ₑ ≤
        (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E := by
      refine (Lam_crude μ hR hg (htail S) (hen hb1) (hen hc1) j i k ℓ).trans (le_of_eq ?_)
      rw [hE]
      ring
    rw [hadd]
    exact (enorm_add_le _ _).trans (add_le_add hfin hrest)
  have hlim : Tendsto (fun S : Finset ι =>
      (∑' m, ‖a m‖ₑ) * K + (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E) atTop
      (𝓝 ((∑' m, ‖a m‖ₑ) * K)) := by
    have h1 := ENNReal.Tendsto.mul_const (b := E)
      (ENNReal.tendsto_tsum_compl_atTop_zero hafin) (Or.inr hEfin)
    have h2 := (tendsto_const_nhds (x := (∑' m, ‖a m‖ₑ) * K)).add h1
    rw [zero_mul, add_zero] at h2
    exact h2
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hstage

variable [μ.IsNegInvariant]

/-- **Lemma 4.11, first bound (group form), for all `R, g ∈ L²`.** -/
theorem Lam_L2 (Q : Modes ι G j i k ℓ) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (a : ι → ℂ) (ha : Summable fun m => ‖a m‖) {w : G × G → ℂ} (hw : Measurable w)
    (hwa : ∀ z, w z = ∑' m, kterm Q a m z) {R g b c : G → ℂ}
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (hR2 : eLpNorm R 2 μ < ⊤) (hg2 : eLpNorm g 2 μ < ⊤) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) *
      (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  have hen : ∀ {f : G → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) → ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M :=
    fun {f M} h y => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h y)
  have hafin : ∑' m, ‖a m‖ₑ ≠ ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_ne_top
  have hW : ∀ z, ‖w z‖ₑ ≤ ∑' m, ‖a m‖ₑ := fun z => by
    rw [hwa z]
    exact enorm_tsum_le_tsum_enorm.trans
      (le_of_eq (tsum_congr fun m => kterm_enorm Q a m z))
  set S : ℝ≥0∞ := ∑' m, ‖a m‖ₑ with hS
  set H : ℝ≥0∞ := S * ENNReal.ofReal Mb * ENNReal.ofReal Mc with hH
  have hHfin : H ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hafin)
    ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top).ne
  set r : ℝ≥0∞ := eLpNorm R 2 μ with hr
  set γ : ℝ≥0∞ := eLpNorm g 2 μ with hγ
  have hRn : ∀ n : ℕ, eLpNorm (Cube.trunc n R) 2 μ ≤ r := fun n => Cube.eLpNorm_trunc_le μ hR n
  have hgn : ∀ n : ℕ, eLpNorm (Cube.trunc n g) 2 μ ≤ γ := fun n => Cube.eLpNorm_trunc_le μ hg n
  have mRn := fun n : ℕ => Cube.trunc_measurable hR n
  have mgn := fun n : ℕ => Cube.trunc_measurable hg n
  have hint : ∀ {R' g' : G → ℂ}, Measurable R' → Measurable g' → eLpNorm R' 2 μ < ⊤ →
      eLpNorm g' 2 μ < ⊤ → Integrable (Itg w R' g' b c j i k ℓ) (μ.prod μ) :=
    fun {R' g'} h1 h2 h3 h4 => Itg_integrable μ hw h1 h2 hb hc hW (hen hb1) (hen hc1)
      (lt_top_iff_ne_top.2 hafin) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top h3 h4 j i k ℓ
  have hsubR : ∀ n : ℕ, eLpNorm (R - Cube.trunc n R) 2 μ < ⊤ := fun n =>
    (eLpNorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2 ⟨hR2, (hRn n).trans_lt hR2⟩)
  have hsubg : ∀ n : ℕ, eLpNorm (g - Cube.trunc n g) 2 μ < ⊤ := fun n =>
    (eLpNorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2 ⟨hg2, (hgn n).trans_lt hg2⟩)
  have hstage : ∀ n : ℕ, ‖Lam μ w R g b c j i k ℓ‖ₑ ≤
      H * (r * Cube.unorm μ (Cube.trunc n g)) +
        (H * (eLpNorm (R - Cube.trunc n R) 2 μ * γ) +
          H * (r * eLpNorm (g - Cube.trunc n g) 2 μ)) := by
    intro n
    have hI1 := hint (mRn n) (mgn n) ((hRn n).trans_lt hR2) ((hgn n).trans_lt hg2)
    have hI2 := hint (hR.sub (mRn n)) hg (hsubR n) hg2
    have hI3 := hint (mRn n) (hg.sub (mgn n)) ((hRn n).trans_lt hR2) (hsubg n)
    have hadd : Lam μ w R g b c j i k ℓ =
        Lam μ w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ +
          (Lam μ w (R - Cube.trunc n R) g b c j i k ℓ +
            Lam μ w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) := by
      have hI23 := hI2.add hI3
      calc Lam μ w R g b c j i k ℓ
          = ∫ z, Itg w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ z +
              (Itg w (R - Cube.trunc n R) g b c j i k ℓ +
                Itg w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) z ∂(μ.prod μ) :=
            integral_congr_ae (ae_of_all _ fun z => by
              simp only [Itg, Pi.add_apply, Pi.sub_apply]
              ring)
        _ = _ + ∫ z, (Itg w (R - Cube.trunc n R) g b c j i k ℓ +
                Itg w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) z ∂(μ.prod μ) :=
            integral_add hI1 hI23
        _ = _ := congrArg _ (integral_add hI2 hI3)
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ‖Lam μ w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ‖ₑ ≤
        H * (r * Cube.unorm μ (Cube.trunc n g)) := by
      have h := Lam_series μ hsc Q hij hik hil a ha hw hwa (mRn n) (mgn n) hb hc hn0.le hn0 hMb
        hMc (fun y => (Cube.trunc_bound R n y).trans (by linarith))
        (fun y => (Cube.trunc_bound g n y).trans (by linarith)) hb1 hc1
        ((hRn n).trans_lt hR2) ((hgn n).trans_lt hg2)
      refine h.trans ?_
      calc S * (eLpNorm (Cube.trunc n R) 2 μ * Cube.unorm μ (Cube.trunc n g) *
            ENNReal.ofReal Mb * ENNReal.ofReal Mc)
          = H * (eLpNorm (Cube.trunc n R) 2 μ * Cube.unorm μ (Cube.trunc n g)) := by
            rw [hH]
            ring
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hRn n) le_rfl)
    have h2 := Lam_crude μ (hR.sub (mRn n)) hg hW (hen hb1) (hen hc1) j i k ℓ
    have h3 := (Lam_crude μ (mRn n) (hg.sub (mgn n)) hW (hen hb1) (hen hc1) j i k ℓ).trans
      (mul_le_mul' le_rfl (mul_le_mul' (hRn n) le_rfl))
    rw [hadd]
    exact (enorm_add_le _ _).trans (add_le_add h1
      ((enorm_add_le _ _).trans (add_le_add h2 h3)))
  -- let `n → ∞`
  have hgconv : Tendsto (fun n : ℕ => eLpNorm (Cube.trunc n g - g) 2 μ) atTop (𝓝 0) :=
    (Cube.tendsto_trunc μ hg hg2).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hU := Cube.unorm_tendsto μ (F := fun n => Cube.trunc n g) mgn hg hg2 hgn le_rfl hgconv
  have hUfin : Cube.unorm μ g ≠ ⊤ := (Cube.unorm_lt_top μ hg hg2).ne
  have l1 : Tendsto (fun n : ℕ => H * (r * Cube.unorm μ (Cube.trunc n g))) atTop
      (𝓝 (H * (r * Cube.unorm μ g))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hU (Or.inr hR2.ne)) (Or.inr hHfin)
  have l2 : Tendsto (fun n : ℕ => H * (eLpNorm (R - Cube.trunc n R) 2 μ * γ)) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := H)
      (ENNReal.Tendsto.mul_const (Cube.tendsto_trunc μ hR hR2) (Or.inr hg2.ne)) (Or.inr hHfin)
    rwa [zero_mul, mul_zero] at h
  have l3 : Tendsto (fun n : ℕ => H * (r * eLpNorm (g - Cube.trunc n g) 2 μ)) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := H)
      (ENNReal.Tendsto.const_mul (a := r) (Cube.tendsto_trunc μ hg hg2) (Or.inr hR2.ne))
      (Or.inr hHfin)
    rwa [mul_zero, mul_zero] at h
  have hlim := l1.add (l2.add l3)
  rw [add_zero, add_zero] at hlim
  refine (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hstage).trans (le_of_eq ?_)
  rw [hH]
  ring

end

end TrilinearHilbert.Manuscript.VonNeumann

/-!
# Lemma 4.11, first bound, for the local form `H_I` (p. 27)

This part transfers the circle estimate `VonNeumann.Lam_L2` to the local form.

* `HI_scale` — "Normalize `I = [0,1)`": `H_I` at scale `r` with left endpoint `a` equals `H` at
  scale one for the rescaled kernel `w(a + r x, r t)` and inputs `z_j(a + r y)`.
* `integral_box` — a function on `ℝ` vanishing off `(-8, 8]` integrates to `16` times the Haar
  integral of the corresponding function on `T₁₆`.
* `HI_eq_circle` — for a kernel supported where all `x + jt ∈ (0,1)`, `H` at scale one is
  `256` times the kernel form on `T₁₆ × T₁₆` with the inputs extended by zero.
* `circleModes` — the characters `e(m₁x/16) e(m₂t/16)`, distributed among slots `0` and `1`.
* `HI_first_bound` — **Lemma 4.11, first bound**, for `R, g ∈ L²[0,1)` in any two slots and
  bounded functions in the others:
  `|H(z)| ≤ 256 (∑|a_m|) ‖R‖_{2,[0,1)} ‖g‖_U ‖b‖_∞ ‖c‖_∞`.

The hypothesis on the kernel is that on the box `(-8,8]²` it equals an absolutely convergent
Fourier series with coefficients `a_m`. The paper gets this, with `∑|a_m|` bounded by a constant,
from the derivative bounds of an admissible kernel; that step is not proved here.
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Rescaling -/

/-- `∫ K(a + r x) dx = r⁻¹ ∫ K`. -/
theorem integral_affine (K : ℝ → ℂ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, K (a + r * x) = ((r⁻¹ : ℝ) : ℂ) * ∫ x, K x := by
  have h1 : ∫ x, K (a + r * x) = |r⁻¹| • ∫ y, K (a + y) :=
    Measure.integral_comp_mul_left (fun y => K (a + y)) r
  rw [h1, integral_add_left_eq_self K a, abs_of_pos (inv_pos.2 hr), Complex.real_smul]

/-- **Normalization of the interval.** -/
theorem HI_scale {r : ℝ} (hr : 0 < r) (a : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z =
      LocalForm.HI 1 (fun x t => w (a + r * x) (r * t)) (fun j y => z j (a + r * y)) := by
  set f : ℝ → ℝ → ℂ := fun x t => w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) with hf
  have hpt : ∀ x t, w (a + r * x) (r * t) *
      ∏ j : Fin 4, z j (a + r * (x + ((j : ℕ) : ℝ) * t)) = f (a + r * x) (r * t) := by
    intro x t
    simp only [hf]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  have hin : ∀ X : ℝ, ∫ t, f X (r * t) = ((r⁻¹ : ℝ) : ℂ) * ∫ t, f X t := by
    intro X
    have h := integral_affine (f X) 0 hr
    simpa only [zero_add] using h
  have hdouble : ∫ x, ∫ t, f (a + r * x) (r * t) =
      ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f x t) := by
    calc ∫ x, ∫ t, f (a + r * x) (r * t)
        = ∫ x, ((r⁻¹ : ℝ) : ℂ) * ∫ t, f (a + r * x) t :=
          integral_congr_ae (ae_of_all _ fun x => hin (a + r * x))
      _ = ((r⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f (a + r * x) t := integral_const_mul _ _
      _ = _ := by rw [integral_affine (fun X => ∫ t, f X t) a hr]
  show (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f x t =
    ((((1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, w (a + r * x) (r * t) *
      ∏ j : Fin 4, z j (a + r * (x + ((j : ℕ) : ℝ) * t))
  simp only [hpt]
  rw [hdouble]
  push_cast
  ring

/-! ### From the line to the circle -/

variable [Fact ((0 : ℝ) < 16)]

/-- `(-8, 8]`, written as one period. -/
def box : Set ℝ := Ioc (-8 : ℝ) (-8 + 16)

theorem mem_box {x : ℝ} (h1 : -8 < x) (h2 : x ≤ 8) : x ∈ box :=
  ⟨h1, by linarith⟩

theorem integral_box {f : ℝ → ℂ} {F : AddCircle (16 : ℝ) → ℂ} (h0 : ∀ x, x ∉ box → f x = 0)
    (hF : ∀ x ∈ box, F (x : AddCircle (16 : ℝ)) = f x) :
    ∫ x, f x = 16 * ∫ y, F y ∂AddCircle.haarAddCircle := by
  have h16 : (16 : ℂ) * (((16 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    norm_num
  calc ∫ x, f x = ∫ x in box, f x := (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ = ∫ x in box, F (x : AddCircle (16 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx => (hF x hx).symm
    _ = ∫ y, F y := AddCircle.integral_preimage 16 (-8) F
    _ = 16 * ∫ y, F y ∂AddCircle.haarAddCircle := by
        rw [AddCircle.integral_haarAddCircle, Complex.real_smul, ← mul_assoc, h16, one_mul]

/-- The extension by zero is measurable. -/
theorem ext16_measurable {g : ℝ → ℂ} (hg : Measurable g) : Measurable (Cube.ext16 g) := by
  have h : Measurable fun y : AddCircle (16 : ℝ) =>
      g ((AddCircle.measurableEquivIoc (16 : ℝ) 0 y : Ioc (0 : ℝ) (0 + 16)) : ℝ) :=
    hg.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16 : ℝ) 0).measurable)
  exact h

theorem ext16_bound {g : ℝ → ℂ} {M : ℝ} (h : ∀ y, ‖g y‖ ≤ M) (y : AddCircle (16 : ℝ)) :
    ‖Cube.ext16 g y‖ ≤ M :=
  h _

theorem ext16_coe (g : ℝ → ℂ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Cube.ext16 g (y : AddCircle (16 : ℝ)) = g y :=
  AddCircle.liftIoc_coe_apply ⟨hy.1, by linarith [hy.2]⟩

/-- **`H` at scale one as a form on `T₁₆ × T₁₆`.** -/
theorem HI_eq_circle (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ)
    (wc : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) → ℂ)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1)
    (hwc : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) = w x t) :
    LocalForm.HI 1 w z = 256 * ∫ x, ∫ t, wc (x, t) *
      ∏ j : Fin 4, Cube.ext16 (z j) (x + ((j : ℕ) : ℤ) • t)
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
  -- the support of the kernel lies in the box
  have hbox : ∀ x t, w x t ≠ 0 → x ∈ box ∧ t ∈ box := by
    intro x t h
    have h0 := hsupp x t h 0
    have h1 := hsupp x t h 1
    have e0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
    have e1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨mem_box (by linarith [h0.1]) (by linarith [h0.2]),
      mem_box (by linarith [h0.2, h1.1]) (by linarith [h0.1, h1.2])⟩
  have hpt : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) *
      ∏ j : Fin 4, Cube.ext16 (z j)
        ((x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • (t : AddCircle (16 : ℝ))) =
      w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) := by
    intro x hx t ht
    rw [hwc x hx t ht]
    by_cases h : w x t = 0
    · rw [h, zero_mul, zero_mul]
    · congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have e : (x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • (t : AddCircle (16 : ℝ)) =
          ((x + ((j : ℕ) : ℝ) * t : ℝ) : AddCircle (16 : ℝ)) := by
        rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul, Int.cast_natCast]
      rw [e]
      exact ext16_coe (z j) (hsupp x t h j)
  set J : AddCircle (16 : ℝ) → ℂ := fun X => ∫ t, wc (X, t) *
    ∏ j : Fin 4, Cube.ext16 (z j) (X + ((j : ℕ) : ℤ) • t) ∂AddCircle.haarAddCircle with hJ
  have hinner : ∀ x ∈ box, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
      16 * J (x : AddCircle (16 : ℝ)) := by
    intro x hx
    refine integral_box (F := fun T => wc ((x : AddCircle (16 : ℝ)), T) *
      ∏ j : Fin 4, Cube.ext16 (z j) ((x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • T)) ?_ ?_
    · intro t ht
      have h : w x t = 0 := by
        by_contra hne
        exact ht (hbox x t hne).2
      show w x t * _ = 0
      rw [h, zero_mul]
    · intro t ht
      exact hpt x hx t ht
  have houter : ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
      16 * ∫ X, 16 * J X ∂AddCircle.haarAddCircle := by
    refine integral_box (F := fun X => 16 * J X) ?_ ?_
    · intro x hx
      have h : ∀ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0 := by
        intro t
        have h0 : w x t = 0 := by
          by_contra hne
          exact hx (hbox x t hne).1
        rw [h0, zero_mul]
      show ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0
      simp only [h, integral_zero]
    · intro x hx
      exact (hinner x hx).symm
  show ((((1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
    256 * ∫ X, J X ∂AddCircle.haarAddCircle
  rw [houter, integral_const_mul]
  push_cast
  ring

/-! ### The Fourier characters -/

variable [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
  [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]

theorem isChar_fourier (n : ℤ) :
    IsChar (fun x : AddCircle (16 : ℝ) => (fourier n x : ℂ)) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · show ((AddCircle.toCircle (n • (x + y)) : Circle) : ℂ) =
      ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (n • y) : Circle) : ℂ)
    rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  · exact Circle.norm_coe _

theorem fourier_measurable (n : ℤ) :
    Measurable fun x : AddCircle (16 : ℝ) => (fourier n x : ℂ) :=
  (fourier n).continuous.measurable

/-- The factor of `χ₁(x) χ₂(t)` carried by slot `s`: `χ₁ conj χ₂` at `y₀ = x`, `χ₂` at
`y₁ = x + t`, and `1` at `y₂, y₃`. -/
def slotFactor (χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ) (s : Fin 4) : AddCircle (16 : ℝ) → ℂ :=
  if s = 0 then fun x => χ₁ x * conj (χ₂ x) else if s = 1 then χ₂ else fun _ => 1

theorem slotFactor_isChar {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h1 : IsChar χ₁) (h2 : IsChar χ₂)
    (s : Fin 4) : IsChar (slotFactor χ₁ χ₂ s) := by
  unfold slotFactor
  split_ifs
  · exact h1.mul_conj h2
  · exact h2
  · exact isChar_one

theorem slotFactor_measurable {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h1 : Measurable χ₁)
    (h2 : Measurable χ₂) (s : Fin 4) : Measurable (slotFactor χ₁ χ₂ s) := by
  unfold slotFactor
  split_ifs
  · exact h1.mul (Complex.continuous_conj.measurable.comp h2)
  · exact h2
  · exact measurable_const

theorem slotFactor_prod {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h2 : IsChar χ₂)
    (x t : AddCircle (16 : ℝ)) :
    ∏ s : Fin 4, slotFactor χ₁ χ₂ s (x + ((s : ℕ) : ℤ) • t) = χ₁ x * χ₂ t := by
  have e0 : slotFactor χ₁ χ₂ 0 = fun x => χ₁ x * conj (χ₂ x) := if_pos rfl
  have e1 : slotFactor χ₁ χ₂ 1 = χ₂ := by simp [slotFactor]
  have e2 : slotFactor χ₁ χ₂ 2 = fun _ => 1 := by simp [slotFactor]
  have e3 : slotFactor χ₁ χ₂ 3 = fun _ => 1 := by simp [slotFactor]
  have a0 : x + (((0 : Fin 4) : ℕ) : ℤ) • t = x := by simp
  have a1 : x + (((1 : Fin 4) : ℕ) : ℤ) • t = x + t := by simp
  rw [Fin.prod_univ_four, e0, e1, e2, e3, a0, a1, mul_one, mul_one]
  exact (phase_split h2 x t).symm

/-- The slot number occupied by the `r`-th input, as an integer. -/
def slot (σ : Equiv.Perm (Fin 4)) (r : Fin 4) : ℤ := ((σ r : ℕ) : ℤ)

theorem slot_ne (σ : Equiv.Perm (Fin 4)) {r s : Fin 4} (h : r ≠ s) : slot σ r ≠ slot σ s := by
  intro e
  apply h
  apply σ.injective
  apply Fin.ext
  unfold slot at e
  exact_mod_cast e

/-- **The Fourier modes on `T₁₆ × T₁₆`**, for the inputs `R, g, b, c` in slots
`σ 0, σ 1, σ 2, σ 3`. -/
def circleModes (σ : Equiv.Perm (Fin 4)) :
    Modes (ℤ × ℤ) (AddCircle (16 : ℝ)) (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) where
  χ₁ m x := fourier m.1 x
  χ₂ m x := fourier m.2 x
  ψR m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 0)
  ψg m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 1)
  ψb m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 2)
  ψc m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 3)
  hχ₁ m := isChar_fourier m.1
  hχ₂ m := isChar_fourier m.2
  hψR m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψg m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψb m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψc m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  mχ₁ m := fourier_measurable m.1
  mχ₂ m := fourier_measurable m.2
  mψR m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψg m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψb m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψc m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  hphase m x t := by
    have h := slotFactor_prod (χ₁ := fun x => (fourier m.1 x : ℂ)) (isChar_fourier m.2) x t
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four] at h
    exact h

/-- **Lemma 4.11, first bound, for `H_I` with `I` normalized to `[0,1)`.**  The inputs `R, g`
are `z (σ 0), z (σ 1)`; the bounded inputs are `z (σ 2), z (σ 3)`. -/
theorem HI_first_bound [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1)
    (a : ℤ × ℤ → ℂ) (ha : Summable fun m => ‖a m‖)
    {wc : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) → ℂ} (mwc : Measurable wc)
    (hser : ∀ p, wc p = ∑' m : ℤ × ℤ, a m * (fourier m.1 p.1 * fourier m.2 p.2))
    (hwc : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) = w x t)
    (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → z (σ 0) x = 0) (hg0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → z (σ 1) x = 0)
    (hR2 : eLpNorm (z (σ 0)) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (z (σ 1)) 2 (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖LocalForm.HI 1 w z‖ₑ ≤ 256 * ((∑' m, ‖a m‖ₑ) *
      (eLpNorm (z (σ 0)) 2 (volume.restrict (Ico 0 1)) *
        Cube.unorm AddCircle.haarAddCircle (Cube.ext16 (z (σ 1))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  have mz : ∀ j, Measurable (Cube.ext16 (z j)) := fun j => ext16_measurable (hz j)
  have hRc := Cube.eLpNorm_ext16_le (z (σ 0)) (hz _) (mz _) hR0
  have hgc := Cube.eLpNorm_ext16_le (z (σ 1)) (hz _) (mz _) hg0
  have hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun y : AddCircle (16 : ℝ) => n • y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    fun _ hn => Measure.measurePreserving_zsmul _ hn
  have hmain := Lam_L2 AddCircle.haarAddCircle hsc (circleModes σ)
    (slot_ne σ (by decide)) (slot_ne σ (by decide)) (slot_ne σ (by decide)) a ha mwc hser
    (mz (σ 0)) (mz (σ 1)) (mz (σ 2)) (mz (σ 3)) hMb hMc (ext16_bound hb1) (ext16_bound hc1)
    (hRc.trans_lt hR2) (hgc.trans_lt hg2)
  have hW : ∀ p, ‖wc p‖ₑ ≤ ∑' m, ‖a m‖ₑ := fun p => by
    rw [hser p]
    exact enorm_tsum_le_tsum_enorm.trans
      (le_of_eq (tsum_congr fun m => kterm_enorm (circleModes σ) a m p))
  have hafin : ∑' m, ‖a m‖ₑ < ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_lt_top
  have hen : ∀ {f : AddCircle (16 : ℝ) → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) →
      ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M := fun {f M} h y => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h y)
  have hI := Itg_integrable AddCircle.haarAddCircle mwc (mz (σ 0)) (mz (σ 1)) (mz (σ 2))
    (mz (σ 3)) hW (hen (ext16_bound hb1)) (hen (ext16_bound hc1)) hafin ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top (hRc.trans_lt hR2) (hgc.trans_lt hg2)
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  -- `H` is `256` times the circle form
  have e : LocalForm.HI 1 w z = 256 * Lam AddCircle.haarAddCircle wc (Cube.ext16 (z (σ 0)))
      (Cube.ext16 (z (σ 1))) (Cube.ext16 (z (σ 2))) (Cube.ext16 (z (σ 3)))
      (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) := by
    rw [HI_eq_circle w z wc hsupp hwc]
    congr 1
    unfold Lam
    rw [integral_prod _ hI]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show wc (x, t) * ∏ j : Fin 4, Cube.ext16 (z j) (x + ((j : ℕ) : ℤ) • t) =
      wc (x, t) * (Cube.ext16 (z (σ 0)) (x + slot σ 0 • t) *
        (Cube.ext16 (z (σ 1)) (x + slot σ 1 • t) * Cube.ext16 (z (σ 2)) (x + slot σ 2 • t) *
          Cube.ext16 (z (σ 3)) (x + slot σ 3 • t)))
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four]
    unfold slot
    ring
  have h256 : ‖(256 : ℂ)‖ₑ = 256 := by
    rw [← ofReal_norm, Complex.norm_ofNat]
    norm_num
  rw [e, enorm_mul, h256]
  refine mul_le_mul' le_rfl (hmain.trans (mul_le_mul' le_rfl ?_))
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hRc le_rfl) le_rfl) le_rfl

end

end TrilinearHilbert.Manuscript.VonNeumann

/-!
# Lemma 4.11: the Fourier series of the kernel (p. 27)

"Extend the kernel smoothly to a sufficiently large fixed periodic `(x,t)` box, supported where
its real arguments lie in `I`. … Its Fourier coefficient sum is bounded by a constant determined
by the fixed kernel bounds."

* `cf f n = (1/16) ∫_{-8}^{8} e(-nx/16) f(x) dx`, and `cf_two`: two integrations by parts give
  `cf f n = (2πin/16)⁻² cf f'' n` for `n ≠ 0`.
* `A2 F m n` — the double coefficient; `A2_bound`: `|A2 F m n| ≤ q(m) q(n) D` with
  `q(0) = 1`, `q(n) = 16/n²`, where `D` bounds `F, F_xx, F_tt, F_xxtt`.
* `kernel_series` — the double Fourier series converges absolutely to `F` on the box.
* `Admissible` — what is used of the admissible kernels of p. 4: `C⁴`, support where all
  `x + jt` lie inside `I`, and the bounds of condition (3) for `w, w_xx, w_tt, w_xxtt`.
* `lemma_4_11_first` — **Lemma 4.11, first bound**, on any interval `I = [a, a + r)`, with no
  assumption on Fourier series.
-/

namespace TrilinearHilbert.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Real

noncomputable section

/-! ### One-dimensional coefficients -/

/-- `e(-nx/16)`. -/
def E (n : ℤ) (x : ℝ) : ℂ := fourier (-n) (x : AddCircle (16 : ℝ))

/-- `2πin/16`. -/
def om (n : ℤ) : ℂ := ((2 * π * n / 16 : ℝ) : ℂ) * Complex.I

theorem E_norm (n : ℤ) (x : ℝ) : ‖E n x‖ = 1 := Circle.norm_coe _

theorem E_deriv (n : ℤ) (x : ℝ) : HasDerivAt (E n) (-(om n) * E n x) x := by
  have h := hasDerivAt_fourier_neg (16 : ℝ) n x
  refine h.congr_deriv ?_
  show -2 * π * Complex.I * n / ((16 : ℝ) : ℂ) * E n x = -(om n) * E n x
  unfold om
  push_cast
  ring

theorem E_continuous (n : ℤ) : Continuous (E n) :=
  continuous_iff_continuousAt.2 fun x => (E_deriv n x).continuousAt

/-- The Fourier coefficient on `(-8, 8]`. -/
def cf (f : ℝ → ℂ) (n : ℤ) : ℂ := (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E n x * f x

theorem cf_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) : cf (fun x => c * f x) n = c * cf f n := by
  unfold cf
  have e : ∀ x, E n x * (c * f x) = c * (E n x * f x) := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem cf_bound {f : ℝ → ℂ} {D : ℝ} (h : ∀ x, ‖f x‖ ≤ D) (n : ℤ) : ‖cf f n‖ ≤ D := by
  have h1 : ‖∫ x in (-8 : ℝ)..8, E n x * f x‖ ≤ D * |(8 : ℝ) - (-8)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [norm_mul, E_norm, one_mul]
      exact h x
  have h2 : |(8 : ℝ) - (-8)| = 16 := by norm_num
  have h3 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  unfold cf
  rw [norm_mul, h3]
  rw [h2] at h1
  linarith

/-- One integration by parts. -/
theorem cf_deriv {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (h1 : f 8 = 0) (h2 : f (-8) = 0) (n : ℤ) : cf f' n = om n * cf f n := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hder : ∀ x, HasDerivAt (fun y => E n y * f y)
      (-(om n) * (E n x * f x) + E n x * f' x) x := fun x =>
    ((E_deriv n x).mul (hd x)).congr_deriv (by ring)
  have c1 : Continuous fun x => -(om n) * (E n x * f x) :=
    continuous_const.mul ((E_continuous n).mul hf)
  have c2 : Continuous fun x => E n x * f' x := (E_continuous n).mul hf'
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (-8 : ℝ) 8) => hder x) ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h1, h2, mul_zero, mul_zero, sub_zero] at h0
  unfold cf
  linear_combination (1 / 16 : ℂ) * h0

theorem om_norm (n : ℤ) : ‖om n‖ = 2 * π * |(n : ℝ)| / 16 := by
  unfold om
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos (by norm_num : (0 : ℝ) < 16)]

theorem om_ne {n : ℤ} (hn : n ≠ 0) : om n ≠ 0 := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [← norm_pos_iff, om_norm]
  positivity

/-- Two integrations by parts. -/
theorem cf_two {f f' f'' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (h1 : f 8 = 0) (h2 : f (-8) = 0)
    (h1' : f' 8 = 0) (h2' : f' (-8) = 0) {n : ℤ} (hn : n ≠ 0) :
    cf f n = (om n ^ 2)⁻¹ * cf f'' n := by
  have hf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hd' x).continuousAt
  have h0 : om n ^ 2 ≠ 0 := pow_ne_zero 2 (om_ne hn)
  rw [cf_deriv hd' hc h1' h2' n, cf_deriv hd hf' h1 h2 n, eq_inv_mul_iff_mul_eq₀ h0]
  ring

/-- The decay weight. -/
def q (n : ℤ) : ℝ := if n = 0 then 1 else 16 / (n : ℝ) ^ 2

theorem q_nonneg (n : ℤ) : 0 ≤ q n := by
  unfold q
  split_ifs
  · exact zero_le_one
  · positivity

theorem om_inv_le {n : ℤ} (hn : n ≠ 0) : ‖(om n ^ 2)⁻¹‖ ≤ q n := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have h1 : |(n : ℝ)| / 4 ≤ ‖om n‖ := by
    rw [om_norm]
    have hπ := Real.pi_gt_three
    nlinarith [mul_pos (sub_pos.2 hπ) hn']
  have h2 : (|(n : ℝ)| / 4) ^ 2 ≤ ‖om n‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e : (|(n : ℝ)| / 4) ^ 2 = (n : ℝ) ^ 2 / 16 := by
    rw [div_pow, sq_abs]
    norm_num
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 / 16 := by
    rw [← e]
    positivity
  rw [norm_inv, norm_pow]
  unfold q
  rw [if_neg hn]
  calc (‖om n‖ ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2 / 16)⁻¹ := inv_anti₀ hpos (by rw [← e]; exact h2)
    _ = 16 / (n : ℝ) ^ 2 := inv_div _ _

theorem q_summable : Summable q := by
  have h1 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := 
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have h2 : Summable fun n : ℤ => 16 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left 16
  refine Summable.of_nonneg_of_le q_nonneg (fun n => ?_) (h1.add h2)
  show q n ≤ (if n = 0 then (1 : ℝ) else 0) + 16 * (1 / (n : ℝ) ^ 2)
  unfold q
  split_ifs with h
  · have : (0 : ℝ) ≤ 16 * (1 / (n : ℝ) ^ 2) := by positivity
    linarith
  · rw [zero_add, mul_one_div]

/-- The absolute constant `∑ q(n)`. -/
def Cq : ℝ := ∑' n, q n

variable [Fact ((0 : ℝ) < 16)]

theorem fourierCoeff_lift (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (16 : ℝ) (-8) f) n = cf f n := by
  have h : ∫ x in (-8 : ℝ)..(-8 + 16), fourier (-n) (x : AddCircle (16 : ℝ)) •
      AddCircle.liftIoc (16 : ℝ) (-8) f (x : AddCircle (16 : ℝ)) =
      ∫ x in (-8 : ℝ)..8, E n x * f x := by
    have e8 : (-8 : ℝ) + 16 = 8 := by norm_num
    calc _ = ∫ x in (-8 : ℝ)..(-8 + 16), E n x * f x := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
          rw [uIoc_of_le (by norm_num)] at hx
          rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
          rfl
      _ = _ := by rw [e8]
  rw [fourierCoeff_eq_intervalIntegral _ n (-8), h, Complex.real_smul]
  unfold cf
  congr 1
  norm_num

/-- **Pointwise Fourier inversion on the box.** -/
theorem hasSum_box {f : ℝ → ℂ} (hf : Continuous f) (h1 : f 8 = 0) (h2 : f (-8) = 0)
    (hs : Summable (cf f)) {x : ℝ} (hx : x ∈ box) :
    HasSum (fun n => cf f n * fourier n (x : AddCircle (16 : ℝ))) (f x) := by
  have hends : f (-8) = f (-8 + 16) := by
    rw [show (-8 : ℝ) + 16 = 8 by norm_num, h1, h2]
  let g : C(AddCircle (16 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (16 : ℝ) (-8) f, AddCircle.liftIoc_continuous hends hf.continuousOn⟩
  have hc : fourierCoeff g = cf f := funext fun n => fourierCoeff_lift f n
  have hsum : Summable (fourierCoeff g) := by rw [hc]; exact hs
  have h := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (16 : ℝ))
  have hgx : g (x : AddCircle (16 : ℝ)) = f x := AddCircle.liftIoc_coe_apply hx
  rw [hgx, hc] at h
  simpa only [smul_eq_mul] using h

/-! ### Compactly supported functions of `(x, t)` and their directional derivatives -/

omit [Fact ((0 : ℝ) < 16)]

/-- The directional derivative `∂_v F`. -/
def dir (v : ℝ × ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ F p v

def Dxx (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := dir (1, 0) (dir (1, 0) F)

def Dtt (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := dir (0, 1) (dir (0, 1) F)

/-- `C^k` with support in `[-1,1]²`. -/
structure Good (k : ℕ) (F : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ k F
  supp : tsupport F ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

namespace Good

variable {k : ℕ} {F : ℝ × ℝ → ℂ}

theorem dir (h : Good (k + 1) F) (v : ℝ × ℝ) : Good k (VonNeumann.dir v F) where
  smooth := by
    have h1 : ContDiff ℝ k (fderiv ℝ F) := h.smooth.fderiv_right (by exact_mod_cast le_rfl)
    exact h1.clm_apply contDiff_const
  supp := by
    refine (closure_minimal ?_ (isClosed_tsupport F)).trans h.supp
    intro p hp
    refine support_fderiv_subset ℝ (Function.mem_support.2 fun h0 => ?_)
    apply Function.mem_support.1 hp
    show fderiv ℝ F p v = 0
    rw [h0]
    rfl

theorem of_le {l : ℕ} (h : Good k F) (hl : l ≤ k) : Good l F :=
  ⟨h.smooth.of_le (by exact_mod_cast hl), h.supp⟩

theorem zero (h : Good k F) {p : ℝ × ℝ} (hp : p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F p = 0 := by
  by_contra h0
  exact hp (h.supp (subset_tsupport F (Function.mem_support.2 h0)))

theorem x8 (h : Good k F) (t : ℝ) : F (8, t) = 0 :=
  h.zero fun hp => by linarith [hp.1.2]

theorem x8' (h : Good k F) (t : ℝ) : F (-8, t) = 0 :=
  h.zero fun hp => by linarith [hp.1.1]

theorem t8 (h : Good k F) (x : ℝ) : F (x, 8) = 0 :=
  h.zero fun hp => by linarith [hp.2.2]

theorem t8' (h : Good k F) (x : ℝ) : F (x, -8) = 0 :=
  h.zero fun hp => by linarith [hp.2.1]

theorem differentiable (h : Good (k + 1) F) : Differentiable ℝ F :=
  h.smooth.differentiable (by exact_mod_cast Nat.succ_ne_zero k)

end Good

theorem deriv_x {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun y => F (y, t)) (dir (1, 0) F (x, t)) x :=
  HasFDerivAt.comp_hasDerivAt x (f := fun y : ℝ => (y, t)) (hF (x, t)).hasFDerivAt
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

theorem deriv_t {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun y => F (x, y)) (dir (0, 1) F (x, t)) t :=
  HasFDerivAt.comp_hasDerivAt t (f := fun y : ℝ => (x, y)) (hF (x, t)).hasFDerivAt
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem slice_x {F : ℝ × ℝ → ℂ} (hF : Continuous F) (t : ℝ) : Continuous fun x => F (x, t) :=
  hF.comp (continuous_id.prodMk continuous_const)

theorem slice_t {F : ℝ × ℝ → ℂ} (hF : Continuous F) (x : ℝ) : Continuous fun t => F (x, t) :=
  hF.comp (continuous_const.prodMk continuous_id)

theorem cf_x {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (t : ℝ) {m : ℤ} (hm : m ≠ 0) :
    cf (fun x => F (x, t)) m = (om m ^ 2)⁻¹ * cf (fun x => Dxx F (x, t)) m :=
  cf_two (deriv_x hF.differentiable · t) (deriv_x (hF.dir (1, 0)).differentiable · t)
    (slice_x ((hF.dir (1, 0)).dir (k := 0) (1, 0)).smooth.continuous t) (hF.x8 t) (hF.x8' t)
    ((hF.dir (1, 0)).x8 t) ((hF.dir (1, 0)).x8' t) hm

theorem cf_t {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (x : ℝ) {n : ℤ} (hn : n ≠ 0) :
    cf (fun t => F (x, t)) n = (om n ^ 2)⁻¹ * cf (fun t => Dtt F (x, t)) n :=
  cf_two (deriv_t hF.differentiable x) (deriv_t (hF.dir (0, 1)).differentiable x)
    (slice_t ((hF.dir (0, 1)).dir (k := 0) (0, 1)).smooth.continuous x) (hF.t8 x) (hF.t8' x)
    ((hF.dir (0, 1)).t8 x) ((hF.dir (0, 1)).t8' x) hn

/-! ### The double coefficients -/

/-- The double Fourier coefficient. -/
def A2 (F : ℝ × ℝ → ℂ) (m n : ℤ) : ℂ := cf (fun t => cf (fun x => F (x, t)) m) n

/-- Fubini for the double coefficient. -/
theorem A2_swap {F : ℝ × ℝ → ℂ} (hF : Continuous F) (m n : ℤ) :
    A2 F m n = cf (fun x => cf (fun t => F (x, t)) n) m := by
  have hc : Continuous fun p : ℝ × ℝ => E n p.1 * (E m p.2 * F (p.2, p.1)) :=
    ((E_continuous n).comp continuous_fst).mul (((E_continuous m).comp continuous_snd).mul
      (hF.comp (continuous_snd.prodMk continuous_fst)))
  have hsub : uIoc (-8 : ℝ) 8 ×ˢ uIoc (-8 : ℝ) 8 ⊆ Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8 := by
    rw [uIoc_of_le (by norm_num)]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint : IntegrableOn (Function.uncurry fun t x : ℝ => E n t * (E m x * F (x, t)))
      (uIoc (-8 : ℝ) 8 ×ˢ uIoc (-8 : ℝ) 8) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hswap := intervalIntegral_intervalIntegral_swap hint
  have e1 : ∀ t : ℝ, E n t * cf (fun x => F (x, t)) m =
      (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E n t * (E m x * F (x, t)) := fun t => by
    unfold cf
    rw [intervalIntegral.integral_const_mul]
    ring
  have e2 : ∀ x : ℝ, E m x * cf (fun t => F (x, t)) n =
      (1 / 16 : ℂ) * ∫ t in (-8 : ℝ)..8, E n t * (E m x * F (x, t)) := fun x => by
    have e3 : ∀ t : ℝ, E n t * (E m x * F (x, t)) = E m x * (E n t * F (x, t)) :=
      fun t => by ring
    simp only [e3]
    unfold cf
    rw [intervalIntegral.integral_const_mul]
    ring
  show (1 / 16 : ℂ) * ∫ t in (-8 : ℝ)..8, E n t * cf (fun x => F (x, t)) m =
    (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E m x * cf (fun t => F (x, t)) n
  simp only [e1, e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hswap]

theorem A2_x {F : ℝ × ℝ → ℂ} (hF : Good 2 F) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    A2 F m n = (om m ^ 2)⁻¹ * A2 (Dxx F) m n := by
  unfold A2
  rw [← cf_const_mul]
  congr 1
  funext t
  exact cf_x hF t hm

theorem A2_t {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    A2 F m n = (om n ^ 2)⁻¹ * A2 (Dtt F) m n := by
  rw [A2_swap hF.smooth.continuous,
    A2_swap (F := Dtt F) ((hF.dir (0, 1)).dir (k := 0) (0, 1)).smooth.continuous m n, ← cf_const_mul]
  congr 1
  funext x
  exact cf_t hF x hn

theorem A2_triv {F : ℝ × ℝ → ℂ} {D : ℝ} (h : ∀ p, ‖F p‖ ≤ D) (m n : ℤ) : ‖A2 F m n‖ ≤ D :=
  cf_bound (fun t => cf_bound (fun x => h (x, t)) m) n

/-- **Decay of the double coefficients.** -/
theorem A2_bound {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {D : ℝ} (h0 : ∀ p, ‖F p‖ ≤ D)
    (hx : ∀ p, ‖Dxx F p‖ ≤ D) (ht : ∀ p, ‖Dtt F p‖ ≤ D) (hxt : ∀ p, ‖Dtt (Dxx F) p‖ ≤ D)
    (m n : ℤ) : ‖A2 F m n‖ ≤ q m * (q n * D) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (h0 0)
  have hF2 : Good 2 F := hF.of_le (by norm_num)
  have hX2 : Good 2 (Dxx F) := (hF.dir (k := 3) (1, 0)).dir (1, 0)
  have hq0 : q 0 = 1 := if_pos rfl
  -- the `t` variable, for any function with both bounds
  have step : ∀ {H : ℝ × ℝ → ℂ}, Good 2 H → (∀ p, ‖H p‖ ≤ D) → (∀ p, ‖Dtt H p‖ ≤ D) →
      ‖A2 H m n‖ ≤ q n * D := by
    intro H hH b1 b2
    by_cases hn : n = 0
    · rw [hn, hq0, one_mul]
      exact A2_triv b1 m 0
    · rw [A2_t hH m hn, norm_mul]
      exact mul_le_mul (om_inv_le hn) (A2_triv b2 m n) (norm_nonneg _) (q_nonneg n)
  by_cases hm : m = 0
  · have h := step hF2 h0 ht
    rw [hm] at h ⊢
    rw [hq0, one_mul]
    exact h
  · rw [A2_x hF2 hm n, norm_mul]
    exact mul_le_mul (om_inv_le hm) (step hX2 hx hxt) (norm_nonneg _) (q_nonneg m)

theorem weight_summable (D : ℝ) : Summable fun m : ℤ × ℤ => q m.1 * (q m.2 * D) := by
  have h := (q_summable.mul_of_nonneg q_summable q_nonneg q_nonneg).mul_right D
  exact h.congr fun m => mul_assoc _ _ _

variable [Fact ((0 : ℝ) < 16)]

/-- **The double Fourier series converges to `F` on the box.** -/
theorem kernel_series {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {D : ℝ} (h0 : ∀ p, ‖F p‖ ≤ D)
    (hx : ∀ p, ‖Dxx F p‖ ≤ D) (ht : ∀ p, ‖Dtt F p‖ ≤ D) (hxt : ∀ p, ‖Dtt (Dxx F) p‖ ≤ D)
    {x t : ℝ} (hxb : x ∈ box) (htb : t ∈ box) :
    F (x, t) = ∑' m : ℤ × ℤ, A2 F m.1 m.2 *
      (fourier m.1 (x : AddCircle (16 : ℝ)) * fourier m.2 (t : AddCircle (16 : ℝ))) := by
  have hF2 : Good 2 F := hF.of_le (by norm_num)
  have hFc : Continuous F := hF.smooth.continuous
  have hb := A2_bound hF h0 hx ht hxt
  -- the coefficient in `x`, as a function of `t`
  have hBbd : ∀ (m : ℤ) (s : ℝ), ‖cf (fun y => F (y, s)) m‖ ≤ q m * D := by
    intro m s
    by_cases hm : m = 0
    · rw [hm, show q 0 = 1 from if_pos rfl, one_mul]
      exact cf_bound (fun y => h0 (y, s)) 0
    · rw [cf_x hF2 s hm, norm_mul]
      exact mul_le_mul (om_inv_le hm) (cf_bound (fun y => hx (y, s)) m) (norm_nonneg _)
        (q_nonneg m)
  have hBc : ∀ m : ℤ, Continuous fun s => cf (fun y => F (y, s)) m := by
    intro m
    have hcont : Continuous (Function.uncurry fun s y : ℝ => E m y * F (y, s)) :=
      ((E_continuous m).comp continuous_snd).mul
        (hFc.comp (continuous_snd.prodMk continuous_fst))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-8) 8)
  have hB0 : ∀ (m : ℤ) (s : ℝ), (∀ y, F (y, s) = 0) → cf (fun y => F (y, s)) m = 0 := by
    intro m s h
    simp only [h, cf, mul_zero, intervalIntegral.integral_zero]
  -- inner series, in `t`
  have hin : ∀ m : ℤ, HasSum (fun n => A2 F m n * fourier n (t : AddCircle (16 : ℝ)))
      (cf (fun y => F (y, t)) m) := by
    intro m
    refine hasSum_box (hBc m) (hB0 m 8 hF.t8) (hB0 m (-8) hF.t8') ?_ htb
    refine Summable.of_norm_bounded (g := fun n => q m * (q n * D))
      ((q_summable.mul_right D).mul_left (q m)) fun n => hb m n
  -- outer series, in `x`
  have hout : HasSum (fun m => cf (fun y => F (y, t)) m * fourier m (x : AddCircle (16 : ℝ)))
      (F (x, t)) := by
    refine hasSum_box (slice_x hFc t) (hF.x8 t) (hF.x8' t) ?_ hxb
    exact Summable.of_norm_bounded (g := fun m => q m * D) (q_summable.mul_right D)
      fun m => hBbd m t
  have hall : Summable fun m : ℤ × ℤ => A2 F m.1 m.2 *
      (fourier m.1 (x : AddCircle (16 : ℝ)) * fourier m.2 (t : AddCircle (16 : ℝ))) := by
    refine Summable.of_norm_bounded (g := fun m : ℤ × ℤ => q m.1 * (q m.2 * D))
      (weight_summable D) fun m => ?_
    have e1 : ‖(fourier m.1 (x : AddCircle (16 : ℝ)) : ℂ)‖ = 1 := Circle.norm_coe _
    have e2 : ‖(fourier m.2 (t : AddCircle (16 : ℝ)) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [norm_mul, norm_mul, e1, e2, one_mul, mul_one]
    exact hb m.1 m.2
  have hrow : ∀ m : ℤ, HasSum (fun n => A2 F m n *
      (fourier m (x : AddCircle (16 : ℝ)) * fourier n (t : AddCircle (16 : ℝ))))
      (cf (fun y => F (y, t)) m * fourier m (x : AddCircle (16 : ℝ))) := by
    intro m
    have h := (hin m).mul_right (fourier m (x : AddCircle (16 : ℝ)))
    have e : (fun n => A2 F m n *
        (fourier m (x : AddCircle (16 : ℝ)) * fourier n (t : AddCircle (16 : ℝ)))) =
        fun n => A2 F m n * fourier n (t : AddCircle (16 : ℝ)) *
          fourier m (x : AddCircle (16 : ℝ)) := funext fun n => by ring
    rw [e]
    exact h
  exact ((hall.hasSum.prod_fiberwise hrow).unique hout).symm

/-! ### The kernel on the circle -/

/-- The representative of a point of `T₁₆` in `(-8, 8]`. -/
def rep (X : AddCircle (16 : ℝ)) : ℝ :=
  ((AddCircle.measurableEquivIoc (16 : ℝ) (-8) X : Ioc (-8 : ℝ) (-8 + 16)) : ℝ)

theorem rep_measurable : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16 : ℝ) (-8)).measurable

theorem rep_mem (X : AddCircle (16 : ℝ)) : rep X ∈ box :=
  (AddCircle.measurableEquivIoc (16 : ℝ) (-8) X).2

theorem rep_coe {x : ℝ} (hx : x ∈ box) : rep (x : AddCircle (16 : ℝ)) = x :=
  congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (16 : ℝ)) (a := -8) hx)

theorem coe_rep (X : AddCircle (16 : ℝ)) : ((rep X : ℝ) : AddCircle (16 : ℝ)) = X :=
  (AddCircle.equivIoc (16 : ℝ) (-8)).symm_apply_apply X

theorem coeff_sum {F : ℝ × ℝ → ℂ} {D : ℝ}
    (hb : ∀ m n, ‖A2 F m n‖ ≤ q m * (q n * D)) :
    (Summable fun m : ℤ × ℤ => ‖A2 F m.1 m.2‖) ∧
      ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ₑ ≤ ENNReal.ofReal (Cq ^ 2 * D) := by
  have hs : Summable fun m : ℤ × ℤ => ‖A2 F m.1 m.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hb m.1 m.2) (weight_summable D)
  refine ⟨hs, ?_⟩
  have e : ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ₑ = ENNReal.ofReal (∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) hs]
    exact tsum_congr fun m => (ofReal_norm _).symm
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have hqq : HasSum (fun m : ℤ × ℤ => q m.1 * (q m.2 * D)) (Cq * (Cq * D)) := by
    refine HasSum.mul (q_summable.hasSum) (q_summable.hasSum.mul_right D) ?_
    exact weight_summable D
  calc ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ ≤ ∑' m : ℤ × ℤ, q m.1 * (q m.2 * D) :=
        hs.tsum_le_tsum (fun m => hb m.1 m.2) (weight_summable D)
    _ = Cq * (Cq * D) := hqq.tsum_eq
    _ = Cq ^ 2 * D := by ring

/-! ### Admissible kernels -/

omit [Fact ((0 : ℝ) < 16)]

/-- The properties of an admissible kernel on `I = [a, a + r)` used for Lemma 4.11 (p. 4,
conditions (1) and (3)). -/
structure Admissible (a r D : ℝ) (w : ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 4 fun p : ℝ × ℝ => w p.1 p.2
  supp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo a (a + r)
  b0 : ∀ p : ℝ × ℝ, ‖w p.1 p.2‖ ≤ D
  bx : ∀ p, r ^ 2 * ‖Dxx (fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D
  bt : ∀ p, r ^ 2 * ‖Dtt (fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D
  bxt : ∀ p, r ^ 4 * ‖Dtt (Dxx fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D

/-- `(x, t) ↦ (a + r x, r t)`. -/
def aff (a r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a + r * p.1, r * p.2)

theorem aff_contDiff (a r : ℝ) (k : ℕ) : ContDiff ℝ k (aff a r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.mul contDiff_snd)

theorem dir_smul_vec (H : ℝ × ℝ → ℂ) (p v : ℝ × ℝ) (r : ℝ) :
    dir (r • v) H p = (r : ℂ) * dir v H p := by
  unfold dir
  rw [map_smul, Complex.real_smul]

theorem dir_x_aff {H : ℝ × ℝ → ℂ} (hH : Differentiable ℝ H) (a r : ℝ) (c : ℂ) :
    dir (1, 0) (fun p => c * H (aff a r p)) = fun p => (c * r) * dir (1, 0) H (aff a r p) := by
  funext p
  have hφ : Differentiable ℝ (aff a r) := (aff_contDiff a r 1).differentiable (by norm_num)
  have h1 := deriv_x (F := fun p => c * H (aff a r p)) ((hH.comp hφ).const_mul c) p.1 p.2
  have hcurve : HasDerivAt (fun y : ℝ => aff a r (y, p.2)) (r • ((1 : ℝ), (0 : ℝ))) p.1 := by
    have h : HasDerivAt (fun y : ℝ => a + r * y) (r * 1) p.1 :=
      ((hasDerivAt_id' p.1).const_mul r).const_add a
    refine (h.prodMk (hasDerivAt_const p.1 (r * p.2))).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y : ℝ => c * H (aff a r (y, p.2)))
      (c * dir (r • ((1 : ℝ), (0 : ℝ))) H (aff a r p)) p.1 :=
    (HasFDerivAt.comp_hasDerivAt p.1 (hH (aff a r p)).hasFDerivAt hcurve).const_mul c
  have h := h1.unique h2
  rw [dir_smul_vec, ← mul_assoc] at h
  exact h

theorem dir_t_aff {H : ℝ × ℝ → ℂ} (hH : Differentiable ℝ H) (a r : ℝ) (c : ℂ) :
    dir (0, 1) (fun p => c * H (aff a r p)) = fun p => (c * r) * dir (0, 1) H (aff a r p) := by
  funext p
  have hφ : Differentiable ℝ (aff a r) := (aff_contDiff a r 1).differentiable (by norm_num)
  have h1 := deriv_t (F := fun p => c * H (aff a r p)) ((hH.comp hφ).const_mul c) p.1 p.2
  have hcurve : HasDerivAt (fun y : ℝ => aff a r (p.1, y)) (r • ((0 : ℝ), (1 : ℝ))) p.2 := by
    have h : HasDerivAt (fun y : ℝ => r * y) (r * 1) p.2 := (hasDerivAt_id' p.2).const_mul r
    refine ((hasDerivAt_const p.2 (a + r * p.1)).prodMk h).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y : ℝ => c * H (aff a r (p.1, y)))
      (c * dir (r • ((0 : ℝ), (1 : ℝ))) H (aff a r p)) p.2 :=
    (HasFDerivAt.comp_hasDerivAt p.2 (hH (aff a r p)).hasFDerivAt hcurve).const_mul c
  have h := h1.unique h2
  rw [dir_smul_vec, ← mul_assoc] at h
  exact h

theorem dir_smooth {H : ℝ × ℝ → ℂ} {k : ℕ} (hH : ContDiff ℝ (k + 1 : ℕ) H) (v : ℝ × ℝ) :
    ContDiff ℝ k (dir v H) :=
  (hH.fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem Dxx_aff {H : ℝ × ℝ → ℂ} (hH : ContDiff ℝ (2 : ℕ) H) (a r : ℝ) (c : ℂ) :
    Dxx (fun p => c * H (aff a r p)) = fun p => (c * r * r) * Dxx H (aff a r p) := by
  unfold Dxx
  rw [dir_x_aff (hH.differentiable (by norm_num)) a r c,
    dir_x_aff ((dir_smooth (k := 1) hH (1, 0)).differentiable (by norm_num)) a r (c * r)]

theorem Dtt_aff {H : ℝ × ℝ → ℂ} (hH : ContDiff ℝ (2 : ℕ) H) (a r : ℝ) (c : ℂ) :
    Dtt (fun p => c * H (aff a r p)) = fun p => (c * r * r) * Dtt H (aff a r p) := by
  unfold Dtt
  rw [dir_t_aff (hH.differentiable (by norm_num)) a r c,
    dir_t_aff ((dir_smooth (k := 1) hH (0, 1)).differentiable (by norm_num)) a r (c * r)]

/-- The normalized kernel satisfies the hypotheses of `kernel_series`. -/
theorem Admissible.normalize {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ}
    (h : Admissible a r D w) :
    Good 4 (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) ∧
    (∀ p : ℝ × ℝ, ‖w (a + r * p.1) (r * p.2)‖ ≤ D) ∧
    (∀ p, ‖Dxx (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ p, ‖Dtt (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ p, ‖Dtt (Dxx fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ x t, w (a + r * x) (r * t) ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1) := by
  set W : ℝ × ℝ → ℂ := fun p => w p.1 p.2 with hW
  have hW4 : ContDiff ℝ (4 : ℕ) W := by exact_mod_cast h.smooth
  have hW2 : ContDiff ℝ (2 : ℕ) W := hW4.of_le (by norm_num)
  have hWxx : ContDiff ℝ (2 : ℕ) (Dxx W) :=
    dir_smooth (k := 2) (dir_smooth (k := 3) hW4 (1, 0)) (1, 0)
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have e0 : (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) =
      fun p => (1 : ℂ) * W (aff a r p) := by
    funext p
    rw [one_mul]
    rfl
  have hsupp : ∀ x t, w (a + r * x) (r * t) ≠ 0 →
      ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1 := by
    intro x t hne j
    have hj := h.supp _ _ hne j
    have e : a + r * x + ((j : ℕ) : ℝ) * (r * t) = a + r * (x + ((j : ℕ) : ℝ) * t) := by ring
    rw [e] at hj
    constructor
    · by_contra hle
      have := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hle)
      linarith [hj.1]
    · by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.1 hle) hr.le
      linarith [hj.2]
  refine ⟨⟨?_, ?_⟩, fun p => h.b0 (a + r * p.1, r * p.2), ?_, ?_, ?_, hsupp⟩
  · rw [e0]
    exact contDiff_const.mul (hW4.comp (aff_contDiff a r 4))
  · refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
    rintro ⟨x, t⟩ hp
    have hj := hsupp x t (Function.mem_support.1 hp)
    have h0 := hj 0
    have h1 := hj 1
    have a0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
    have a1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
    rw [a0] at h0
    rw [a1] at h1
    exact ⟨⟨by linarith [h0.1], h0.2.le⟩,
      ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩⟩
  · intro p
    rw [e0, Dxx_aff hW2]
    show ‖(1 * (r : ℂ) * r) * Dxx W (aff a r p)‖ ≤ D
    rw [norm_mul, norm_mul, norm_mul, norm_one, hrn]
    calc 1 * r * r * ‖Dxx W (aff a r p)‖ = r ^ 2 * ‖Dxx W (aff a r p)‖ := by ring
      _ ≤ D := h.bx _
  · intro p
    rw [e0, Dtt_aff hW2]
    show ‖(1 * (r : ℂ) * r) * Dtt W (aff a r p)‖ ≤ D
    rw [norm_mul, norm_mul, norm_mul, norm_one, hrn]
    calc 1 * r * r * ‖Dtt W (aff a r p)‖ = r ^ 2 * ‖Dtt W (aff a r p)‖ := by ring
      _ ≤ D := h.bt _
  · intro p
    rw [e0, Dxx_aff hW2, Dtt_aff hWxx]
    show ‖(1 * (r : ℂ) * r * r * r) * Dtt (Dxx W) (aff a r p)‖ ≤ D
    simp only [norm_mul, norm_one, hrn]
    calc 1 * r * r * r * r * ‖Dtt (Dxx W) (aff a r p)‖ =
          r ^ 4 * ‖Dtt (Dxx W) (aff a r p)‖ := by ring
      _ ≤ D := h.bxt _

/-- The input normalized from `I = [a, a + r)` to `[0, 1)`. -/
def nrm (a r : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun y => f (a + r * y)

/-- **Lemma 4.11, first bound.**  For an admissible kernel on `I = [a, a + r)`, with `R, g` in
slots `σ 0, σ 1`, vanishing off `I` and in `L²(I)`, and bounded functions in slots `σ 2, σ 3`:
`|H_I(z)| ≤ 256 Cq² D · ‖R‖_{2,I} ‖g‖_{U(I)} ‖b‖_∞ ‖c‖_∞`.
Norms on `I` are those of the normalized functions, as in the paper. -/
theorem lemma_4_11_first [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ Ico a (a + r) → z (σ 0) x = 0)
    (hg0 : ∀ x, x ∉ Ico a (a + r) → z (σ 1) x = 0)
    (hR2 : eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖LocalForm.HI r w z‖ₑ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * D) *
      (eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) *
        Cube.unorm AddCircle.haarAddCircle (Cube.ext16 (nrm a r (z (σ 1)))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  obtain ⟨hG, b0, bx, bt, bxt, hsupp⟩ := hw.normalize hr
  set F : ℝ × ℝ → ℂ := fun p => w (a + r * p.1) (r * p.2) with hF
  have hbd := A2_bound hG b0 bx bt bxt
  obtain ⟨hs, htot⟩ := coeff_sum hbd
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
  have mwc : Measurable fun p : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) =>
      F (rep p.1, rep p.2) :=
    hG.smooth.continuous.measurable.comp
      ((rep_measurable.comp measurable_fst).prodMk (rep_measurable.comp measurable_snd))
  have hser : ∀ p : AddCircle (16 : ℝ) × AddCircle (16 : ℝ), F (rep p.1, rep p.2) =
      ∑' m : ℤ × ℤ, A2 F m.1 m.2 * (fourier m.1 p.1 * fourier m.2 p.2) := by
    intro p
    have h := kernel_series hG b0 bx bt bxt (rep_mem p.1) (rep_mem p.2)
    rw [coe_rep, coe_rep] at h
    exact h
  have hwc : ∀ x ∈ box, ∀ t ∈ box,
      F (rep (x : AddCircle (16 : ℝ)), rep (t : AddCircle (16 : ℝ))) =
        w (a + r * x) (r * t) := by
    intro x hx t ht
    rw [rep_coe hx, rep_coe ht]
  have hmain := HI_first_bound σ (fun x t => w (a + r * x) (r * t)) (fun j => nrm a r (z j))
    hsupp (fun m => A2 F m.1 m.2) hs mwc hser hwc hzm (hout hR0) (hout hg0) hR2 hg2 hMb hMc
    (fun y => hb1 _) (fun y => hc1 _)
  rw [HI_scale hr a w z]
  exact hmain.trans (mul_le_mul' le_rfl (mul_le_mul' htot le_rfl))

end

end TrilinearHilbert.Manuscript.VonNeumann
