/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TrilinearHilbert.Hartley.Transfer

/-!
# Clarkson's inequalities and the constant of the transfer theorem

* `clarkson_complex`, `clarkson_complex_large` — the two scalar inequalities of Clarkson; the first is proved by the method of Friedrichs;
* **`clarkson_parts`** — Lemma 5: for `1 < p < ∞` and `s = max p p'`, the even and the odd part of `f` satisfy
  `‖f₊‖ ^ s + ‖f₋‖ ^ s ≤ ‖f‖ ^ s`;  `eLpNorm_part_le` is the case `s = ∞`;
* **`transfer_upper_kappa`** — the upper bound of the transfer theorem for every `0 < r < ∞`, with the constant
  `κ = 2 ^ (n * max 1 (1 / r) - ∑ j, min (1 / p j) (1 / p' j))`;
* `kappa_three` — `κ = 4` for the exponents `(3, 3, 3) → 1`.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap

/-! ### The scalar inequalities -/

/-- The function of Friedrichs is decreasing. -/
theorem friedrichs {q x c : ℝ} (hq : 2 ≤ q) (h0 : 0 < x) (h1 : x < 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    (1 + x) * (1 + x) ^ (q - 1) + (1 - x) * (1 - x) ^ (q - 1) ≤
      (1 + c ^ (1 - q) * x) * (1 + c * x) ^ (q - 1) + (1 - c ^ (1 - q) * x) * (1 - c * x) ^ (q - 1) := by
  let φ : ℝ → ℝ := fun c => (1 + c ^ (1 - q) * x) * (1 + c * x) ^ (q - 1) + (1 - c ^ (1 - q) * x) * (1 - c * x) ^ (q - 1)
  have der : ∀ y ∈ Icc c 1, HasDerivAt φ
      ((q - 1) * x * (1 - y ^ (-q)) * ((1 + y * x) ^ (q - 2) - (1 - y * x) ^ (q - 2))) y := by
    intro y hy
    have hy0 : 0 < y := hc.trans_le hy.1
    have hyx : y * x < 1 := by nlinarith [hy.2]
    have hp : 0 < 1 + y * x := by positivity
    have hm : 0 < 1 - y * x := by linarith
    have d1 : HasDerivAt (fun y : ℝ => y ^ (1 - q) * x) ((1 - q) * y ^ (1 - q - 1) * x) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).mul_const x
    have d2 : HasDerivAt (fun y : ℝ => y * x) x y := by simpa using (hasDerivAt_id y).mul_const x
    have d3 := (d2.const_add 1).rpow_const (p := q - 1) (Or.inl hp.ne')
    have d4 := (d2.const_sub 1).rpow_const (p := q - 1) (Or.inl hm.ne')
    have h := ((d1.const_add 1).mul d3).add ((d1.const_sub 1).mul d4)
    refine h.congr_deriv ?_
    have e1 : y ^ (1 - q) = y ^ (-q) * y := by rw [← Real.rpow_add_one hy0.ne']; congr 1; ring
    have e2 : (1 + y * x) ^ (q - 1) = (1 + y * x) ^ (q - 2) * (1 + y * x) := by
      rw [← Real.rpow_add_one hp.ne']; congr 1; ring
    have e3 : (1 - y * x) ^ (q - 1) = (1 - y * x) ^ (q - 2) * (1 - y * x) := by
      rw [← Real.rpow_add_one hm.ne']; congr 1; ring
    rw [show 1 - q - 1 = -q by ring, show q - 1 - 1 = q - 2 by ring, e1, e2, e3]
    ring
  have anti : AntitoneOn φ (Icc c 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y hy => (der y hy).continuousAt.continuousWithinAt)
      (fun y hy => (der y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(der y hy').deriv]
    have hy0 : 0 < y := hc.trans_le hy'.1
    have hyx : y * x < 1 := by nlinarith [hy'.2]
    have hpos : 0 < y * x := by positivity
    have a1 : 1 ≤ y ^ (-q) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy'.2 (by linarith)
    have a2 : (1 - y * x) ^ (q - 2) ≤ (1 + y * x) ^ (q - 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have a3 : 0 ≤ (q - 1) * x := mul_nonneg (by linarith) h0.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a3 (by linarith)) (by linarith)
  have h := anti ⟨le_rfl, hc1⟩ ⟨hc1, le_rfl⟩ hc1
  simpa [φ] using h

theorem clarkson_unit {q x : ℝ} (hq : 2 ≤ q) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 + x) ^ q + (1 - x) ^ q ≤ 2 * (1 + x ^ (q / (q - 1))) ^ (q - 1) := by
  have q1 : 0 < q - 1 := by linarith
  have pw : ∀ y : ℝ, 0 ≤ y → y * y ^ (q - 1) = y ^ q := fun y hy => by
    have h := Real.rpow_add_one' hy (y := q - 1) (by linarith)
    rw [sub_add_cancel] at h
    rw [h, mul_comm]
  rcases h0.eq_or_lt with rfl | h0
  · rw [Real.zero_rpow (by positivity)]
    norm_num
  rcases h1.eq_or_lt with rfl | h1
  · rw [Real.one_rpow, sub_self, Real.zero_rpow (by linarith), add_zero, show (1 : ℝ) + 1 = 2 by norm_num, pw 2 (by norm_num)]
  have c0 : 0 < x ^ (1 / (q - 1)) := Real.rpow_pos_of_pos h0 _
  have h := friedrichs hq h0 h1 c0 (Real.rpow_le_one h0.le h1.le (by positivity))
  rw [pw _ (by linarith), pw _ (by linarith)] at h
  have e1 : (x ^ (1 / (q - 1))) ^ (1 - q) * x = 1 := by
    rw [← Real.rpow_mul h0.le, show 1 / (q - 1) * (1 - q) = -1 by field_simp; ring, Real.rpow_neg_one]
    exact inv_mul_cancel₀ h0.ne'
  have e2 : x ^ (1 / (q - 1)) * x = x ^ (q / (q - 1)) := by
    rw [← Real.rpow_add_one h0.ne']
    congr 1
    field_simp
    ring
  rw [e1, e2] at h
  linarith

theorem clarkson_nonneg {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q + |a - b| ^ q ≤ 2 * (a ^ (q / (q - 1)) + b ^ (q / (q - 1))) ^ (q - 1) := by
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rwa [add_comm b a, abs_sub_comm, add_comm (b ^ _)] at h
  have q1 : 0 < q - 1 := by linarith
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 0 := le_antisymm hab hb
    rw [add_zero, sub_self, abs_zero, Real.zero_rpow (by linarith)]
    rw [add_zero]; positivity
  have h := clarkson_unit hq (div_nonneg hb ha.le) ((div_le_one ha).2 hab)
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le q)
  have d : b / a ≤ 1 := (div_le_one ha).2 hab
  have d0 : 0 ≤ b / a := div_nonneg hb ha.le
  have e1 : a ^ q * (1 + b / a) ^ q = (a + b) ^ q := by
    rw [← Real.mul_rpow ha.le (by positivity)]; congr 1; field_simp
  have e2 : a ^ q * (1 - b / a) ^ q = |a - b| ^ q := by
    rw [← Real.mul_rpow ha.le (by linarith), abs_of_nonneg (by linarith)]; congr 1; field_simp
  have e3 : a ^ q * (1 + (b / a) ^ (q / (q - 1))) ^ (q - 1) = (a ^ (q / (q - 1)) + b ^ (q / (q - 1))) ^ (q - 1) := by
    have e : a ^ q = (a ^ (q / (q - 1))) ^ (q - 1) := by
      rw [← Real.rpow_mul ha.le]; congr 1; field_simp
    have hA : 0 < a ^ (q / (q - 1)) := Real.rpow_pos_of_pos ha _
    rw [e, ← Real.mul_rpow hA.le (by positivity), Real.div_rpow hb ha.le]
    congr 1
    field_simp
  rw [mul_add, e1, e2, mul_left_comm, e3] at h'
  exact h'

/-- Two points between `m` and `M` with the same sum. -/
theorem conv_pair {φ : ℝ → ℝ} (h : ConvexOn ℝ (Ici 0) φ) {m M S D : ℝ} (hm : 0 ≤ m) (h1 : m ≤ S) (h2 : S ≤ M)
    (h3 : S + D = m + M) : φ S + φ D ≤ φ m + φ M := by
  have hS : S ∈ segment ℝ m M := by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
  obtain ⟨a, b, ha, hb, hab, e⟩ := hS
  have hM : 0 ≤ M := hm.trans (h1.trans h2)
  have f1 := h.2 (mem_Ici.2 hm) (mem_Ici.2 hM) ha hb hab
  have f2 := h.2 (mem_Ici.2 hm) (mem_Ici.2 hM) hb ha (by linarith)
  have e2 : b • m + a • M = D := by
    simp only [smul_eq_mul] at e ⊢
    have : D = (a + b) * m + (a + b) * M - S := by rw [hab]; linarith
    rw [this, ← e]; ring
  rw [e] at f1
  rw [e2] at f2
  simp only [smul_eq_mul] at f1 f2
  have g1 : a * φ m + b * φ m = φ m := by rw [← add_mul, hab, one_mul]
  have g2 : a * φ M + b * φ M = φ M := by rw [← add_mul, hab, one_mul]
  linarith

theorem sq_rpow_half {y q : ℝ} (hy : 0 ≤ y) : (y ^ 2) ^ (q / 2) = y ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1
  push_cast
  ring

/-- **Clarkson's inequality** for `q ≥ 2` and the conjugate exponent `q / (q - 1)`. -/
theorem clarkson_complex {q : ℝ} (hq : 2 ≤ q) (u v : ℂ) :
    ‖u + v‖ ^ q + ‖u - v‖ ^ q ≤ 2 * (‖u‖ ^ (q / (q - 1)) + ‖v‖ ^ (q / (q - 1))) ^ (q - 1) := by
  refine le_trans ?_ (clarkson_nonneg hq (norm_nonneg u) (norm_nonneg v))
  have pl : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = |‖u‖ - ‖v‖| ^ 2 + (‖u‖ + ‖v‖) ^ 2 := by
    have h := parallelogram_law_with_norm ℝ u v
    rw [sq_abs]
    nlinarith [h]
  have low : |‖u‖ - ‖v‖| ≤ ‖u + v‖ := by
    have h := abs_norm_sub_norm_le u (-v)
    rwa [norm_neg, sub_neg_eq_add] at h
  have h := conv_pair (convexOn_rpow (p := q / 2) (by linarith)) (sq_nonneg |‖u‖ - ‖v‖|)
    (pow_le_pow_left₀ (abs_nonneg _) low 2) (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2) pl
  simp only [sq_rpow_half (norm_nonneg _), sq_rpow_half (abs_nonneg _),
    sq_rpow_half (add_nonneg (norm_nonneg u) (norm_nonneg v))] at h
  linarith

/-- Clarkson's first inequality. -/
theorem clarkson_complex_large {p : ℝ} (hp : 2 ≤ p) (u v : ℂ) :
    ‖u + v‖ ^ p + ‖u - v‖ ^ p ≤ 2 ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  have h2 : 1 ≤ p / 2 := by linarith
  have pl : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := parallelogram_law_with_norm ℝ u v
    nlinarith [h]
  have a1 := Real.add_rpow_le_rpow_add (sq_nonneg ‖u + v‖) (sq_nonneg ‖u - v‖) h2
  have a2 : (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2 - 1) * ((‖u‖ ^ 2) ^ (p / 2) + (‖v‖ ^ 2) ^ (p / 2)) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow (‖u‖₊ ^ 2) (‖v‖₊ ^ 2) h2
    exact_mod_cast h
  rw [pl, Real.mul_rpow (by norm_num) (by positivity)] at a1
  simp only [sq_rpow_half (norm_nonneg _)] at a1 a2
  refine a1.trans ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_of_eq ?_))
  rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-! ### The even and the odd part -/

/-- The part of a function with parity `e`. -/
def part (e : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (2 : ℂ)⁻¹ * (f x + (e : ℂ) * f (-x))

theorem par_eq_part (e : ℝ) (f : 𝓢(ℝ, ℂ)) : (par e f : ℝ → ℂ) = part e f := rfl

theorem ae_refl {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (fun x => f (-x)) volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem ae_part {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (e : ℝ) : AEStronglyMeasurable (part e f) volume :=
  (hf.add ((ae_refl hf).const_mul _)).const_mul _

theorem norm_half (z : ℂ) : ‖(2 : ℂ)⁻¹ * z‖ = ‖z‖ / 2 := by
  rw [norm_mul, norm_inv, Complex.norm_ofNat]; ring

theorem enorm_rpow (z : ℂ) {p : ℝ} (hp : 0 ≤ p) : ‖z‖ₑ ^ p = ENNReal.ofReal (‖z‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

theorem lintegral_refl_half {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (p : ℝ) :
    ∫⁻ x, 2⁻¹ * (‖f x‖ₑ ^ p + ‖f (-x)‖ₑ ^ p) = ∫⁻ x, ‖f x‖ₑ ^ p := by
  have h : ∫⁻ x, ‖f (-x)‖ₑ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p := lintegral_neg_eq_self fun x => ‖f x‖ₑ ^ p
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (hf.enorm.pow_const p), h, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem parts_large {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x, ‖part 1 f x‖ₑ ^ p) + ∫⁻ x, ‖part (-1) f x‖ₑ ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p := by
  rw [← lintegral_add_left' ((ae_part hf 1).enorm.pow_const p), ← lintegral_refl_half hf p]
  refine lintegral_mono fun x => ?_
  have p0 : 0 ≤ p := by linarith
  have h := clarkson_complex_large hp (f x) (f (-x))
  have key : ‖part 1 f x‖ ^ p + ‖part (-1) f x‖ ^ p ≤ 2⁻¹ * (‖f x‖ ^ p + ‖f (-x)‖ ^ p) := by
    have e1 : ‖part 1 f x‖ = ‖f x + f (-x)‖ / 2 := by rw [part, norm_half]; simp
    have e2 : ‖part (-1) f x‖ = ‖f x - f (-x)‖ / 2 := by rw [part, norm_half]; simp [sub_eq_add_neg]
    rw [e1, e2, Real.div_rpow (norm_nonneg _) (by norm_num), Real.div_rpow (norm_nonneg _) (by norm_num), ← add_div,
      div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_sub_one (by norm_num)]
    ring
  show ‖part 1 f x‖ₑ ^ p + ‖part (-1) f x‖ₑ ^ p ≤ 2⁻¹ * (‖f x‖ₑ ^ p + ‖f (-x)‖ₑ ^ p)
  rw [enorm_rpow _ p0, enorm_rpow _ p0, enorm_rpow _ p0, enorm_rpow _ p0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal key

/-- Minkowski's integral inequality for two functions. -/
theorem minkowski_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {k : ℝ} (hk : 1 < k) :
    (∫⁻ x, X x ∂μ) ^ k + (∫⁻ x, Y x ∂μ) ^ k ≤ (∫⁻ x, (X x ^ k + Y x ^ k) ^ (1 / k) ∂μ) ^ k := by
  have k0 : 0 < k := by linarith
  have k1 : 0 < k - 1 := by linarith
  set A := ∫⁻ x, X x ∂μ
  set B := ∫⁻ x, Y x ∂μ
  set R := ∫⁻ x, (X x ^ k + Y x ^ k) ^ (1 / k) ∂μ
  have back : ∀ z : ℝ≥0∞, (z ^ k) ^ (1 / k) = z := fun z => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel k0.ne', ENNReal.rpow_one]
  have hA : A ≤ R := lintegral_mono fun x => by
    calc X x = (X x ^ k) ^ (1 / k) := (back _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by positivity)
  have hB : B ≤ R := lintegral_mono fun x => by
    calc Y x = (Y x ^ k) ^ (1 / k) := (back _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow le_add_self (by positivity)
  rcases eq_or_ne R ⊤ with hR | hR
  · rw [hR, ENNReal.top_rpow_of_pos k0]; exact le_top
  have tA : A ≠ ⊤ := ne_top_of_le_ne_top hR hA
  have tB : B ≠ ⊤ := ne_top_of_le_ne_top hR hB
  set N := A ^ k + B ^ k
  have tN : N ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg k0.le tA, ENNReal.rpow_ne_top_of_nonneg k0.le tB⟩
  rcases eq_or_ne N 0 with hN | hN
  · rw [hN]; exact zero_le
  let k' : ℝ := k / (k - 1)
  have hkk : k'.HolderConjugate k := (Real.HolderConjugate.conjExponent hk).symm
  have k'0 : 0 < k' := by positivity
  have split : ∀ z : ℝ≥0∞, z ≠ ⊤ → z ^ k = z ^ (k - 1) * z := fun z hz => by
    have h := ENNReal.rpow_add_of_nonneg (x := z) (k - 1) 1 k1.le zero_le_one
    rw [sub_add_cancel, ENNReal.rpow_one] at h
    exact h
  have pw : ∀ z : ℝ≥0∞, (z ^ (k - 1)) ^ k' = z ^ k := fun z => by
    rw [← ENNReal.rpow_mul]; congr 1; show (k - 1) * (k / (k - 1)) = k; field_simp
  have main : N ≤ N ^ (1 / k') * R := by
    calc N = ∫⁻ x, (A ^ (k - 1) * X x + B ^ (k - 1) * Y x) ∂μ := by
          rw [lintegral_add_left' (hX.const_mul _), lintegral_const_mul'' _ hX, lintegral_const_mul'' _ hY, ← split A tA, ← split B tB]
      _ ≤ ∫⁻ x, N ^ (1 / k') * (X x ^ k + Y x ^ k) ^ (1 / k) ∂μ := lintegral_mono fun x => by
          have h := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2)) ![A ^ (k - 1), B ^ (k - 1)] ![X x, Y x] hkk
          simpa [Fin.sum_univ_two, pw] using h
      _ = _ := lintegral_const_mul'' _ (((hX.pow_const k).add (hY.pow_const k)).pow_const _)
  have c0 : N ^ (1 / k') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN) tN).ne'
  have ct : N ^ (1 / k') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) tN
  have e : N = N ^ (1 / k') * N ^ (1 / k) := by
    rw [← ENNReal.rpow_add _ _ hN tN, one_div, one_div, hkk.inv_add_inv_eq_one, ENNReal.rpow_one]
  have h1 : N ^ (1 / k) ≤ R := by
    rw [e] at main
    nth_rewrite 2 [← e] at main
    exact (ENNReal.mul_le_mul_iff_right c0 ct).1 main
  calc N = (N ^ (1 / k)) ^ k := by rw [← ENNReal.rpow_mul, one_div_mul_cancel k0.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h1 k0.le

theorem parts_small {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    (∫⁻ x, ‖part 1 f x‖ₑ ^ p) ^ (1 / (p - 1)) + (∫⁻ x, ‖part (-1) f x‖ₑ ^ p) ^ (1 / (p - 1)) ≤
      (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / (p - 1)) := by
  have p1 : 0 < p - 1 := by linarith
  have p0 : 0 < p := by linarith
  have hk : 1 < 1 / (p - 1) := by rw [lt_div_iff₀ p1]; linarith
  set k := 1 / (p - 1) with hkdef
  have k0 : 0 < k := by linarith
  refine (minkowski_two ((ae_part hf 1).enorm.pow_const p) ((ae_part hf (-1)).enorm.pow_const p) hk).trans ?_
  refine ENNReal.rpow_le_rpow ?_ k0.le
  rw [← lintegral_refl_half hf p]
  refine lintegral_mono fun x => ?_
  let q : ℝ := p / (p - 1)
  have hq : 2 ≤ q := by show 2 ≤ p / (p - 1); rw [le_div_iff₀ p1]; linarith
  have q1 : q - 1 = k := by show p / (p - 1) - 1 = 1 / (p - 1); field_simp; ring
  have qp : q / (q - 1) = p := by rw [q1]; show p / (p - 1) / (1 / (p - 1)) = p; field_simp
  have pk : p * k = q := by show p * (1 / (p - 1)) = p / (p - 1); ring
  have h := clarkson_complex hq (f x) (f (-x))
  rw [qp, q1] at h
  have key : ‖part 1 f x‖ ^ q + ‖part (-1) f x‖ ^ q ≤ (2⁻¹ * (‖f x‖ ^ p + ‖f (-x)‖ ^ p)) ^ k := by
    have e1 : ‖part 1 f x‖ = ‖f x + f (-x)‖ / 2 := by rw [part, norm_half]; simp
    have e2 : ‖part (-1) f x‖ = ‖f x - f (-x)‖ / 2 := by rw [part, norm_half]; simp [sub_eq_add_neg]
    rw [e1, e2, Real.div_rpow (norm_nonneg _) (by norm_num), Real.div_rpow (norm_nonneg _) (by norm_num), ← add_div,
      div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), show q = k + 1 by linarith, Real.rpow_add_one (by norm_num),
      Real.inv_rpow (by norm_num)]
    have : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  show ((‖part 1 f x‖ₑ ^ p) ^ k + (‖part (-1) f x‖ₑ ^ p) ^ k) ^ (1 / k) ≤ 2⁻¹ * (‖f x‖ₑ ^ p + ‖f (-x)‖ₑ ^ p)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, pk, one_div k, ENNReal.rpow_inv_le_iff k0]
  have q0 : 0 ≤ q := by linarith
  rw [enorm_rpow _ q0, enorm_rpow _ q0, enorm_rpow _ p0.le, enorm_rpow _ p0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) k0.le]
  exact ENNReal.ofReal_le_ofReal key

/-- **Lemma 5**, for `1 < p < ∞`: with `s = max p p'`, `‖f₊‖ ^ s + ‖f₋‖ ^ s ≤ ‖f‖ ^ s` in `L^p`. -/
theorem clarkson_parts {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 1 < p) :
    eLpNorm (part 1 f) (ENNReal.ofReal p) volume ^ max p (p / (p - 1)) +
      eLpNorm (part (-1) f) (ENNReal.ofReal p) volume ^ max p (p / (p - 1)) ≤
        eLpNorm f (ENNReal.ofReal p) volume ^ max p (p / (p - 1)) := by
  have p0 : 0 < p := by linarith
  have p1 : 0 < p - 1 := by linarith
  have e : ∀ {g : ℝ → ℂ}, AEStronglyMeasurable g volume → ∀ s : ℝ,
      eLpNorm g (ENNReal.ofReal p) volume ^ s = (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p * s) := fun hg s => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 p0).ne' ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal p0.le,
      ENNReal.rpow_mul]
  rw [e (ae_part hf _), e (ae_part hf _), e hf]
  rcases le_or_gt 2 p with h | h
  · rw [max_eq_left (by rw [div_le_iff₀ p1]; nlinarith), one_div_mul_cancel p0.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
    exact parts_large hf h
  · rw [max_eq_right (by rw [le_div_iff₀ p1]; nlinarith), show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp]
    exact parts_small hf hp h

/-- **Lemma 5**, for `p = 1` and `p = ∞`, where `s = ∞`; the bound holds for every `p ≥ 1`. -/
theorem eLpNorm_part_le {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (part e f) p volume ≤ eLpNorm f p volume := by
  have h1 : part e f = (2 : ℂ)⁻¹ • (f + (e : ℂ) • fun x => f (-x)) := rfl
  have he' : ‖(e : ℂ)‖ₑ = 1 := by rcases he with rfl | rfl <;> simp
  have h2 : ‖(2 : ℂ)⁻¹‖ₑ = 2⁻¹ := by
    rw [enorm_inv (by norm_num)]
    congr 1
    simp [enorm_eq_nnnorm]
  have h3 : eLpNorm (fun x => f (-x)) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_neg volume)
  rw [h1]
  calc _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * eLpNorm (f + (e : ℂ) • fun x => f (-x)) p volume := eLpNorm_const_smul_le
    _ ≤ 2⁻¹ * (eLpNorm f p volume + ‖(e : ℂ)‖ₑ * eLpNorm (fun x => f (-x)) p volume) := by
        rw [h2]
        gcongr
        exact (eLpNorm_add_le hp).trans (by gcongr; exact eLpNorm_const_smul_le)
    _ = eLpNorm f p volume := by
        rw [he', one_mul, h3, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ### The constant `κ` -/

/-- `min (1 / p) (1 / p')`. -/
def mexp (p : ℝ≥0∞) : ℝ := min (p⁻¹).toReal (1 - (p⁻¹).toReal)

theorem two_term {x y : ℝ≥0∞} {s t : ℝ} (ht : 0 < t) (hst : t ≤ s) :
    x ^ t + y ^ t ≤ 2 ^ (1 - t / s) * (x ^ s + y ^ s) ^ (t / s) := by
  have s0 : 0 < s := ht.trans_le hst
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (x ^ t) (y ^ t) (p := s / t) ((one_le_div ht).2 hst)
  have e : t * (s / t) = s := by field_simp
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e] at h
  have h' := ENNReal.rpow_le_rpow h (div_pos ht s0).le
  rw [← ENNReal.rpow_mul, show s / t * (t / s) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (div_pos ht s0).le, ← ENNReal.rpow_mul, show (s / t - 1) * (t / s) = 1 - t / s by field_simp] at h'
  exact h'

/-- The sum of two powers of the norms of the even and of the odd part. -/
theorem parts_pow {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    eLpNorm (part 1 f) p volume ^ t + eLpNorm (part (-1) f) p volume ^ t ≤ 2 ^ (1 - t * mexp p) * eLpNorm f p volume ^ t := by
  have triv : mexp p = 0 → eLpNorm (part 1 f) p volume ^ t + eLpNorm (part (-1) f) p volume ^ t ≤
      2 ^ (1 - t * mexp p) * eLpNorm f p volume ^ t := fun h => by
    rw [h, mul_zero, sub_zero, ENNReal.rpow_one, two_mul]
    gcongr
    · exact eLpNorm_part_le hf (Or.inl rfl) hp
    · exact eLpNorm_part_le hf (Or.inr rfl) hp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · exact triv (by simp [mexp])
  rcases hp.eq_or_lt with rfl | hp1
  · exact triv (by simp [mexp])
  have P1 : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
    simpa using h
  have hpp : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  set P := p.toReal
  have P0 : 0 < P := by linarith
  have Q0 : 0 < P - 1 := by linarith
  have h := clarkson_parts hf P1
  rw [← hpp] at h
  set s := max P (P / (P - 1))
  have hs : 1 ≤ s := P1.le.trans (le_max_left _ _)
  have s0 : 0 < s := by linarith
  have hm : mexp p = 1 / s := by
    have e : (p⁻¹).toReal = 1 / P := by rw [ENNReal.toReal_inv, one_div]
    have e' : 1 - 1 / P = 1 / (P / (P - 1)) := by field_simp
    rw [mexp, e, e']
    rcases le_total P (P / (P - 1)) with h | h
    · rw [show s = P / (P - 1) from max_eq_right h, min_eq_right (one_div_le_one_div_of_le P0 h)]
    · rw [show s = P from max_eq_left h, min_eq_left (one_div_le_one_div_of_le (by positivity) h)]
  rw [hm, mul_one_div]
  refine (two_term ht (ht1.trans hs)).trans ?_
  gcongr
  calc _ ≤ (eLpNorm f p volume ^ s) ^ (t / s) := ENNReal.rpow_le_rpow h (div_pos ht s0).le
    _ = _ := by rw [← ENNReal.rpow_mul]; congr 1; field_simp

/-- The quasi-triangle inequality for a finite sum, with the exponent `q = min 1 r`. -/
theorem eLpNorm_sum_rpow_le {κ : Type*} (s : Finset κ) {g : κ → ℝ → ℂ} (hg : ∀ i, AEStronglyMeasurable (g i) volume) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) :
    eLpNorm (∑ i ∈ s, g i) r volume ^ min 1 r.toReal ≤ ∑ i ∈ s, eLpNorm (g i) r volume ^ min 1 r.toReal := by
  classical
  have ρ0 : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have q0 : 0 < min 1 r.toReal := lt_min one_pos ρ0
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, eLpNorm_zero, ENNReal.zero_rpow_of_pos q0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    have hS : AEStronglyMeasurable (∑ i ∈ s, g i) volume := Finset.aestronglyMeasurable_sum _ fun i _ => hg i
    rcases le_total 1 r.toReal with h | h
    · have h1 : 1 ≤ r := by
        rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h
      rw [min_eq_left h, ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
      exact eLpNorm_add_le h1
    · have e : ∀ {u : ℝ → ℂ}, AEStronglyMeasurable u volume → eLpNorm u r volume ^ r.toReal = ∫⁻ x, ‖u x‖ₑ ^ r.toReal := fun hu => by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr hu, ← ENNReal.rpow_mul, one_div_mul_cancel ρ0.ne', ENNReal.rpow_one]
      rw [min_eq_right h, e ((hg i).add hS), e (hg i), e hS, ← lintegral_add_left' ((hg i).enorm.pow_const _)]
      refine lintegral_mono fun x => ?_
      calc _ ≤ (‖g i x‖ₑ + ‖(∑ i ∈ s, g i) x‖ₑ) ^ r.toReal := ENNReal.rpow_le_rpow (enorm_add_le _ _) ρ0.le
        _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ ρ0.le h

variable {ι : Type*} [Fintype ι]

/-- The constant of the transfer theorem. -/
def kappa (p : ι → ℝ≥0∞) (r : ℝ≥0∞) : ℝ≥0∞ := 2 ^ ((Fintype.card ι : ℝ) * max 1 (r⁻¹).toReal - ∑ j, mexp (p j))

/-- The sum over all sign patterns, for norms. -/
theorem sum_parts_le {f : ι → ℝ → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) {p : ι → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) :
    ∑ s : Finset ι, (∏ j, eLpNorm (part (sg s j) (f j)) (p j) volume) ^ min 1 r.toReal ≤
      (kappa p r * ∏ j, eLpNorm (f j) (p j) volume) ^ min 1 r.toReal := by
  classical
  have ρ0 : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  set q := min 1 r.toReal
  have q0 : 0 < q := lt_min one_pos ρ0
  have q1 : q ≤ 1 := min_le_left _ _
  have hq : max 1 (r⁻¹).toReal = 1 / q := by
    rw [ENNReal.toReal_inv]
    rcases le_total 1 r.toReal with h | h
    · rw [show q = 1 from min_eq_left h, max_eq_left (inv_le_one_of_one_le₀ h), one_div_one]
    · rw [show q = r.toReal from min_eq_right h, max_eq_right ((one_le_inv₀ ρ0).2 h), one_div]
  have e : ∑ s : Finset ι, (∏ j, eLpNorm (part (sg s j) (f j)) (p j) volume) ^ q =
      ∏ j, (eLpNorm (part 1 (f j)) (p j) volume ^ q + eLpNorm (part (-1) (f j)) (p j) volume ^ q) := by
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ENNReal.prod_rpow_of_nonneg q0.le, ← Finset.prod_mul_prod_compl s, ← Finset.compl_eq_univ_sdiff]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [show sg s j = 1 by simp [sg, hj]]
    · exact Finset.prod_congr rfl fun j hj => by rw [show sg s j = -1 by simp [sg, Finset.mem_compl.1 hj]]
  have pw : ∀ (t : Finset ι) (u : ι → ℝ), ∏ j ∈ t, (2 : ℝ≥0∞) ^ u j = 2 ^ ∑ j ∈ t, u j := by
    intro t u
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  rw [e]
  refine (Finset.prod_le_prod fun j _ => parts_pow (hf j) (hp j) q0 q1).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, pw, ENNReal.mul_rpow_of_nonneg _ _ q0.le, ENNReal.prod_rpow_of_nonneg q0.le, kappa, ← ENNReal.rpow_mul]
  congr 2
  rw [hq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The upper bound of the transfer theorem for all `0 < r < ∞`, with the constant `κ`.** -/
theorem transfer_upper_kappa [Nonempty ι] {a : ι → ℝ} (ha : ∀ j, a j ≠ 0) {p : ι → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j) {r C : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) (h : ∀ s : Finset ι, PVBound (trunc fun j => sg s j * a j) p r C) :
    PVBound (truncHar a) p r (kappa p r * C) := by
  intro f _
  have q0 : 0 < min 1 r.toReal := lt_min one_pos (ENNReal.toReal_pos hr0 hr)
  have hb : ∀ (s : Finset ι) j, sg s j * a j ≠ 0 := fun s j =>
    mul_ne_zero (by rcases sg_cases s j with h | h <;> rw [h] <;> norm_num) (ha j)
  let F : Finset ι → ι → 𝓢(ℝ, ℂ) := fun s j => par (sg s j) (f j)
  let g : Finset ι → ℝ → ℂ := fun s => T (fun j => sg s j * a j) fun j => F s j
  have hg : ∀ s x, Tendsto (fun δ => trunc (fun j => sg s j * a j) (fun j => F s j) x δ) (𝓝[>] (0 : ℝ)) (𝓝 (g s x)) :=
    fun s x => tendsto_T (F s) (hb s) x
  have hn : ∀ s, eLpNorm (g s) r volume ≤ C * ∏ j, eLpNorm (F s j) (p j) volume := fun s => by
    obtain ⟨w, h1, h2⟩ := h s (F s) trivial
    have e : w = g s := funext fun x => tendsto_nhds_unique (h1 x) (hg s x)
    rwa [e] at h2
  refine ⟨∑ s, g s, fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine (tendsto_finsetSum _ fun s _ => hg s x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (truncHar_expand f ha x hδ).symm
  · refine (ENNReal.rpow_le_rpow_iff q0).1 ?_
    refine (eLpNorm_sum_rpow_le Finset.univ (fun s => (T_meas (F s) _).aestronglyMeasurable) hr0 hr).trans ?_
    calc _ ≤ ∑ s : Finset ι, C ^ min 1 r.toReal * (∏ j, eLpNorm (part (sg s j) (f j)) (p j) volume) ^ min 1 r.toReal := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ q0.le]
          exact ENNReal.rpow_le_rpow (hn s) q0.le
      _ ≤ C ^ min 1 r.toReal * (kappa p r * ∏ j, eLpNorm (f j) (p j) volume) ^ min 1 r.toReal := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_parts_le (fun j => (f j).continuous.aestronglyMeasurable) hp hr0 hr
      _ = _ := by rw [← ENNReal.mul_rpow_of_nonneg _ _ q0.le]; congr 1; ring

/-- `κ` is finite, so the operator of Hartley type is bounded when all the `T_{s a}` are bounded. -/
theorem kappa_ne_top (p : ι → ℝ≥0∞) (r : ℝ≥0∞) : kappa p r ≠ ⊤ := by
  rw [kappa]; exact ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)

/-- `κ = 4` for the exponents `(3, 3, 3) → 1`. -/
theorem kappa_three : kappa (fun _ : Fin 3 => (3 : ℝ≥0∞)) 1 = 4 := by
  have h : mexp 3 = 1 / 3 := by
    rw [mexp, ENNReal.toReal_inv, ENNReal.toReal_ofNat, min_eq_left (by norm_num)]; norm_num
  rw [kappa]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, inv_one, ENNReal.toReal_one, max_self]
  rw [show ((3 : ℕ) : ℝ) * 1 - 3 • (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  norm_num

end TrilinearHilbert.Hartley

end
