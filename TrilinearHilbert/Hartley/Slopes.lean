/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The four classes of slopes

* **`classes_not_affine`** — Proposition 10 (a): no affine map sends one of the node sets `{0,1,2,3}`, `{0,1,2,-3}`, `{0,1,-2,3}`,
  `{0,-1,2,3}` onto another one;
* **`resonance_eq_span`**, **`finrank_resonance`** — Proposition 10 (b): for four distinct nodes `s j`, the vectors `c` with
  `∑ j, c j * (x - s j * t) ^ 2 = 0` for all `x, t` form the line spanned by `w j = ∏_{l ≠ j} (s j - s l)⁻¹`;
* `weights_*` — the integer weights of the four classes are multiples of `w`.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

/-! ### Affine equivalence -/

/-- A nonconstant affine map of the line sends `s` onto `u`. -/
def AffEquiv (s u : Finset ℝ) : Prop := ∃ α β : ℝ, α ≠ 0 ∧ s.image (fun x => α * x + β) = u

/-- The node sets of the four classes of slopes. -/
def nodes : Fin 4 → Finset ℝ := ![{0, 1, 2, 3}, {0, 1, 2, -3}, {0, 1, -2, 3}, {0, -1, 2, 3}]

/-- A centred power sum of four nodes. -/
def cen (k : ℕ) (s : Finset ℝ) : ℝ := ∑ x ∈ s, (4 * x - ∑ y ∈ s, y) ^ k

theorem cen_image {s : Finset ℝ} (hs : s.card = 4) {α : ℝ} (hα : α ≠ 0) (β : ℝ) (k : ℕ) :
    cen k (s.image fun x => α * x + β) = α ^ k * cen k s := by
  have hi : Set.InjOn (fun x => α * x + β) (s : Set ℝ) := fun x _ y _ h => mul_left_cancel₀ hα (add_right_cancel h)
  have im : ∀ F : ℝ → ℝ, ∑ y ∈ s.image (fun x => α * x + β), F y = ∑ x ∈ s, F (α * x + β) := fun F => Finset.sum_image hi
  have e : ∑ y ∈ s.image (fun x => α * x + β), y = α * (∑ y ∈ s, y) + 4 * β := by
    rw [im fun y => y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hs]
    norm_num
  unfold cen
  rw [e, im fun z => (4 * z - (α * (∑ y ∈ s, y) + 4 * β)) ^ k, Finset.mul_sum s _ (α ^ k)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_pow]
  congr 1
  ring

theorem cen_four (k : ℕ) {a b c d : ℝ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    cen k {a, b, c, d} = (3 * a - b - c - d) ^ k + (3 * b - a - c - d) ^ k + (3 * c - a - b - d) ^ k + (3 * d - a - b - c) ^ k := by
  have m1 : a ∉ ({b, c, d} : Finset ℝ) := by simp [h1, h2, h3]
  have m2 : b ∉ ({c, d} : Finset ℝ) := by simp [h4, h5]
  have m3 : c ∉ ({d} : Finset ℝ) := by simp [h6]
  unfold cen
  simp only [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
  ring

theorem nodes_card (i : Fin 4) : (nodes i).card = 4 := by
  fin_cases i <;> simp only [nodes] <;> norm_num [Finset.card_insert_of_notMem]

/-- **Proposition 10 (a).** -/
theorem classes_not_affine {i j : Fin 4} (hij : i ≠ j) : ¬ AffEquiv (nodes i) (nodes j) := by
  rintro ⟨α, β, hα, h⟩
  have k2 := cen_image (nodes_card i) hα β 2
  have k4 := cen_image (nodes_card i) hα β 4
  rw [h] at k2 k4
  have key : cen 4 (nodes j) * cen 2 (nodes i) ^ 2 = cen 4 (nodes i) * cen 2 (nodes j) ^ 2 := by
    rw [k2, k4]; ring
  have v : ∀ k, cen k (nodes 0) = (-6) ^ k + (-2) ^ k + 2 ^ k + 6 ^ k ∧ cen k (nodes 1) = 0 ^ k + 4 ^ k + 8 ^ k + (-12) ^ k ∧
      cen k (nodes 2) = (-2) ^ k + 2 ^ k + (-10) ^ k + 10 ^ k ∧ cen k (nodes 3) = (-4) ^ k + (-8) ^ k + 4 ^ k + 8 ^ k := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · show cen k {0, 1, 2, 3} = _
      rw [cen_four k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · show cen k {0, 1, 2, -3} = _
      rw [cen_four k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · show cen k {0, 1, -2, 3} = _
      rw [cen_four k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · show cen k {0, -1, 2, 3} = _
      rw [cen_four k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  obtain ⟨a0, a1, a2, a3⟩ := v 2
  obtain ⟨b0, b1, b2, b3⟩ := v 4
  have hne : ¬ cen 4 (nodes j) * cen 2 (nodes i) ^ 2 = cen 4 (nodes i) * cen 2 (nodes j) ^ 2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, a3, b0, b1, b2, b3]; norm_num)
  exact hne key

/-! ### The quadratic identity -/

/-- The vectors `c` with `∑ j, c j * (x - s j * t) ^ 2 = 0` for all `x, t`. -/
def resonance (s : Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {c | ∀ x t : ℝ, ∑ j, c j * (x - s j * t) ^ 2 = 0}
  add_mem' := fun {c d} hc hd x t => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hc x t, hd x t, add_zero]
  zero_mem' := fun x t => by simp
  smul_mem' := fun a c hc x t => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hc x t, mul_zero]

theorem mem_resonance {s c : Fin 4 → ℝ} : c ∈ resonance s ↔ ∀ x t : ℝ, ∑ j, c j * (x - s j * t) ^ 2 = 0 := Iff.rfl

/-- The identity means that three moments vanish. -/
theorem mem_resonance_iff {s c : Fin 4 → ℝ} : c ∈ resonance s ↔
    c 0 + c 1 + c 2 + c 3 = 0 ∧ c 0 * s 0 + c 1 * s 1 + c 2 * s 2 + c 3 * s 3 = 0 ∧
      c 0 * s 0 ^ 2 + c 1 * s 1 ^ 2 + c 2 * s 2 ^ 2 + c 3 * s 3 ^ 2 = 0 := by
  rw [mem_resonance]
  simp only [Fin.sum_univ_four]
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    refine ⟨by linear_combination h1, by linear_combination (h1 + h2 - h3) / 2, by linear_combination h2⟩
  · rintro ⟨h0, h1, h2⟩ x t
    linear_combination x ^ 2 * h0 - 2 * x * t * h1 + t ^ 2 * h2

/-- The weights `w j = ∏_{l ≠ j} (s j - s l)⁻¹`. -/
def wvec (s : Fin 4 → ℝ) (j : Fin 4) : ℝ := ∏ l ∈ Finset.univ.erase j, (s j - s l)⁻¹

theorem wvec_eq (s : Fin 4 → ℝ) : wvec s 0 = ((s 0 - s 1) * (s 0 - s 2) * (s 0 - s 3))⁻¹ ∧
    wvec s 1 = ((s 1 - s 0) * (s 1 - s 2) * (s 1 - s 3))⁻¹ ∧ wvec s 2 = ((s 2 - s 0) * (s 2 - s 1) * (s 2 - s 3))⁻¹ ∧
      wvec s 3 = ((s 3 - s 0) * (s 3 - s 1) * (s 3 - s 2))⁻¹ := by
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wvec, e0, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, mul_inv, mul_inv, mul_assoc]
  · rw [wvec, e1, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, mul_inv, mul_inv, mul_assoc]
  · rw [wvec, e2, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, mul_inv, mul_inv, mul_assoc]
  · rw [wvec, e3, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, mul_inv, mul_inv, mul_assoc]

theorem wvec_ne_zero {s : Fin 4 → ℝ} (hs : Function.Injective s) : wvec s ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have d : ∀ i j : Fin 4, i ≠ j → s i - s j ≠ 0 := fun i j hij => sub_ne_zero.2 fun e => hij (hs e)
  rw [(wvec_eq s).1, Pi.zero_apply, inv_eq_zero] at h0
  exact mul_ne_zero (mul_ne_zero (d 0 1 (by decide)) (d 0 2 (by decide))) (d 0 3 (by decide)) h0

/-- **Proposition 10 (b)**: the solutions are the multiples of `w`. -/
theorem resonance_eq_span {s : Fin 4 → ℝ} (hs : Function.Injective s) : resonance s = Submodule.span ℝ {wvec s} := by
  have d : ∀ i j : Fin 4, i ≠ j → s i - s j ≠ 0 := fun i j hij => sub_ne_zero.2 fun e => hij (hs e)
  have d01 := d 0 1 (by decide)
  have d02 := d 0 2 (by decide)
  have d03 := d 0 3 (by decide)
  have d10 := d 1 0 (by decide)
  have d12 := d 1 2 (by decide)
  have d13 := d 1 3 (by decide)
  have d20 := d 2 0 (by decide)
  have d21 := d 2 1 (by decide)
  have d23 := d 2 3 (by decide)
  have d30 := d 3 0 (by decide)
  have d31 := d 3 1 (by decide)
  have d32 := d 3 2 (by decide)
  obtain ⟨w0, w1, w2, w3⟩ := wvec_eq s
  ext c
  rw [Submodule.mem_span_singleton, mem_resonance_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have q1 : c 0 * ((s 0 - s 1) * (s 0 - s 2) * (s 0 - s 3)) = c 1 * ((s 1 - s 0) * (s 1 - s 2) * (s 1 - s 3)) := by
      linear_combination (s 0 - s 1) * (h2 - (s 2 + s 3) * h1 + s 2 * s 3 * h0)
    have q2 : c 0 * ((s 0 - s 1) * (s 0 - s 2) * (s 0 - s 3)) = c 2 * ((s 2 - s 0) * (s 2 - s 1) * (s 2 - s 3)) := by
      linear_combination (s 0 - s 2) * (h2 - (s 1 + s 3) * h1 + s 1 * s 3 * h0)
    have q3 : c 0 * ((s 0 - s 1) * (s 0 - s 2) * (s 0 - s 3)) = c 3 * ((s 3 - s 0) * (s 3 - s 1) * (s 3 - s 2)) := by
      linear_combination (s 0 - s 3) * (h2 - (s 1 + s 2) * h1 + s 1 * s 2 * h0)
    refine ⟨c 0 * ((s 0 - s 1) * (s 0 - s 2) * (s 0 - s 3)), ?_⟩
    funext j
    fin_cases j
    · show _ * wvec s 0 = c 0
      rw [w0]; exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero d01 d02) d03) _
    · show _ * wvec s 1 = c 1
      rw [w1, q1]; exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero d10 d12) d13) _
    · show _ * wvec s 2 = c 2
      rw [w2, q2]; exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero d20 d21) d23) _
    · show _ * wvec s 3 = c 3
      rw [w3, q3]; exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero d30 d31) d32) _
  · rintro ⟨a, rfl⟩
    have r10 : s 1 - s 0 = -(s 0 - s 1) := by ring
    have r20 : s 2 - s 0 = -(s 0 - s 2) := by ring
    have r21 : s 2 - s 1 = -(s 1 - s 2) := by ring
    have r30 : s 3 - s 0 = -(s 0 - s 3) := by ring
    have r31 : s 3 - s 1 = -(s 1 - s 3) := by ring
    have r32 : s 3 - s 2 = -(s 2 - s 3) := by ring
    simp only [Pi.smul_apply, smul_eq_mul, w0, w1, w2, w3, r10, r20, r21, r30, r31, r32]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Proposition 10 (b)**: the space of solutions has dimension one. -/
theorem finrank_resonance {s : Fin 4 → ℝ} (hs : Function.Injective s) : Module.finrank ℝ (resonance s) = 1 := by
  rw [resonance_eq_span hs]
  exact finrank_span_singleton (wvec_ne_zero hs)

/-! ### The integer weights (21) -/

theorem weights_123 : (![-1, 3, -3, 1] : Fin 4 → ℝ) = (6 : ℝ) • wvec ![0, 1, 2, 3] := by
  obtain ⟨w0, w1, w2, w3⟩ := wvec_eq ![0, 1, 2, 3]
  funext j
  fin_cases j <;> simp [w0, w1, w2, w3] <;> norm_num

theorem weights_12m3 : (![10, -15, 6, -1] : Fin 4 → ℝ) = (60 : ℝ) • wvec ![0, 1, 2, -3] := by
  obtain ⟨w0, w1, w2, w3⟩ := wvec_eq ![0, 1, 2, -3]
  funext j
  fin_cases j <;> simp [w0, w1, w2, w3] <;> norm_num

theorem weights_1m23 : (![5, -5, -1, 1] : Fin 4 → ℝ) = (30 : ℝ) • wvec ![0, 1, -2, 3] := by
  obtain ⟨w0, w1, w2, w3⟩ := wvec_eq ![0, 1, -2, 3]
  funext j
  fin_cases j <;> simp [w0, w1, w2, w3] <;> norm_num

theorem weights_m123 : (![-2, 1, 2, -1] : Fin 4 → ℝ) = (-12 : ℝ) • wvec ![0, -1, 2, 3] := by
  obtain ⟨w0, w1, w2, w3⟩ := wvec_eq ![0, -1, 2, 3]
  funext j
  fin_cases j <;> simp [w0, w1, w2, w3] <;> norm_num

end TrilinearHilbert.Hartley

end
