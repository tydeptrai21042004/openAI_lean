/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Main
import TrilinearHilbert.Hartley.Transfer

/-!
# The trilinear Hilbert transform of Hartley type

* **`hartley_even_odd`** — the bound `L³ × L³ × L³ → L¹` for three even functions, and for three odd functions.  It has no hypothesis:
  it uses `main_theorem`;
* **`hartley_L3_iff`** — the bound for all functions is equivalent to the bounds of the three multilinear Hilbert transforms with
  slopes `(1, 2, -3)`, `(1, -2, 3)` and `(-1, 2, 3)`;
* `resonance_*` — the quadratic identities of the four classes of slopes.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap

/-- The slopes `1, 2, 3`. -/
def slopes : Fin 3 → ℝ := ![1, 2, 3]

/-- Boundedness from `L³ × L³ × L³` to `L¹`, with existence of the principal value at every point. -/
def L3Bounded (S : (Fin 3 → ℝ → ℂ) → ℝ → ℝ → ℂ) : Prop := ∃ C : ℝ≥0, PVBound S (fun _ => 3) 1 C

theorem slopes_pos : ∀ j, 0 < slopes j := by
  intro j
  fin_cases j <;> simp [slopes]

theorem slopes_injective : Function.Injective slopes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [slopes] at h ⊢

theorem exponents : ∑ _j : Fin 3, (3 : ℝ≥0∞)⁻¹ = 1⁻¹ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_one]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem trunc_slopes (f : Fin 3 → ℝ → ℂ) (x δ : ℝ) : trunc slopes f x δ = truncHilbert f x δ := by
  unfold trunc truncHilbert
  simp [Fin.prod_univ_three, slopes]

/-- A common change of the signs of the slopes changes the sign of the operator. -/
theorem trunc_neg_slopes (b : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℂ) (x δ : ℝ) : trunc (fun j => -b j) f x δ = -trunc b f x δ := by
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

theorem L3Bounded.neg {b : Fin 3 → ℝ} (h : L3Bounded (trunc b)) : L3Bounded (trunc fun j => -b j) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f _ => ?_⟩
  obtain ⟨g, h1, h2⟩ := hC f trivial
  refine ⟨-g, fun x => ?_, ?_⟩
  · simp only [trunc_neg_slopes]
    exact (h1 x).neg
  · rwa [eLpNorm_neg]

/-- Theorem 1.1 of the paper in the notation of this file. -/
theorem slopes_bounded : L3Bounded (trunc slopes) := by
  obtain ⟨C, _, h⟩ := Manuscript.main_theorem.1
  refine ⟨C.toNNReal, fun f _ => ?_⟩
  obtain ⟨g, h1, h2⟩ := h f
  exact ⟨g, fun x => by simpa only [trunc_slopes] using h1 x, h2⟩

/-- **The bound for functions of equal parity**, without hypothesis: for Schwartz functions `f 0, f 1, f 2` which are all even or all
odd, the principal value of the operator of Hartley type exists everywhere, and it is bounded from `L³ × L³ × L³` to `L¹`. -/
theorem hartley_even_odd : ∃ C : ℝ≥0, ∀ f : Fin 3 → 𝓢(ℝ, ℂ),
    ((∀ j x, f j (-x) = f j x) ∨ ∀ j x, f j (-x) = -f j x) →
      ∃ g : ℝ → ℂ, (∀ x, Tendsto (fun δ => truncHar slopes (fun j => f j) x δ) (𝓝[>] (0 : ℝ)) (𝓝 (g x))) ∧
        eLpNorm g 1 volume ≤ C * ∏ j, eLpNorm (f j) 3 volume := by
  obtain ⟨C, hC⟩ := slopes_bounded
  obtain ⟨D, hD⟩ := slopes_bounded.neg
  refine ⟨max C D, fun f hf => ?_⟩
  rcases hf with hf | hf
  · have e : (fun j => sg (Finset.univ : Finset (Fin 3)) j * slopes j) = slopes := funext fun j => by simp [sg]
    have h : PVBoundOn (HasParity (Finset.univ : Finset (Fin 3))) (truncHar slopes) (fun _ => 3) 1 C :=
      parity_of_trunc (by rw [e]; exact hC)
    obtain ⟨g, h1, h2⟩ := h f fun j x => by simp [sg, hf j x]
    exact ⟨g, h1, h2.trans (by gcongr; exact le_max_left _ _)⟩
  · have e : (fun j => sg (∅ : Finset (Fin 3)) j * slopes j) = fun j => -slopes j := funext fun j => by simp [sg]
    have h : PVBoundOn (HasParity (∅ : Finset (Fin 3))) (truncHar slopes) (fun _ => 3) 1 D :=
      parity_of_trunc (by rw [e]; exact hD)
    obtain ⟨g, h1, h2⟩ := h f fun j x => by simp [sg, hf j x]
    exact ⟨g, h1, h2.trans (by gcongr; exact le_max_right _ _)⟩

/-- **The full `L³` bound is equivalent to three new classes of slopes.** -/
theorem hartley_L3_iff : L3Bounded (truncHar slopes) ↔
    L3Bounded (trunc ![1, 2, -3]) ∧ L3Bounded (trunc ![1, -2, 3]) ∧ L3Bounded (trunc ![-1, 2, 3]) := by
  constructor
  · rintro ⟨C, hC⟩
    have h := transfer_lower slopes_pos slopes_injective (fun _ => by norm_num) one_ne_zero ENNReal.one_ne_top exponents hC
    have e1 : (fun j => sg ({0, 1} : Finset (Fin 3)) j * slopes j) = ![1, 2, -3] := by
      funext j; fin_cases j <;> simp [sg, slopes]
    have e2 : (fun j => sg ({0, 2} : Finset (Fin 3)) j * slopes j) = ![1, -2, 3] := by
      funext j; fin_cases j <;> simp [sg, slopes]
    have e3 : (fun j => sg ({1, 2} : Finset (Fin 3)) j * slopes j) = ![-1, 2, 3] := by
      funext j; fin_cases j <;> simp [sg, slopes]
    exact ⟨⟨C, e1 ▸ h {0, 1}⟩, ⟨C, e2 ▸ h {0, 2}⟩, ⟨C, e3 ▸ h {1, 2}⟩⟩
  · rintro ⟨h1, h2, h3⟩
    have all : ∀ s : Finset (Fin 3), L3Bounded (trunc fun j => sg s j * slopes j) := by
      intro s
      by_cases a0 : (0 : Fin 3) ∈ s <;> by_cases a1 : (1 : Fin 3) ∈ s <;> by_cases a2 : (2 : Fin 3) ∈ s
      · convert slopes_bounded using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h1 using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h2 using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h3.neg using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h3 using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h2.neg using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert h1.neg using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
      · convert slopes_bounded.neg using 2; funext j; fin_cases j <;> simp [sg, slopes, a0, a1, a2]
    choose C hC using all
    have hs : ∀ s : Finset (Fin 3), PVBound (trunc fun j => sg s j * slopes j) (fun _ => 3) 1 (∑ s, C s : ℝ≥0) := by
      intro s f _
      obtain ⟨g, g1, g2⟩ := hC s f trivial
      refine ⟨g, g1, g2.trans ?_⟩
      gcongr
      exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s)
    refine ⟨2 ^ 3 * ∑ s, C s, ?_⟩
    have h := transfer_upper (fun j => (slopes_pos j).ne') (fun _ => by norm_num) le_rfl hs
    rw [Fintype.card_fin] at h
    convert h using 1
    push_cast
    rfl

/-! ### The quadratic identities -/

theorem resonance_123 (x t : ℝ) : -x ^ 2 + 3 * (x - t) ^ 2 - 3 * (x - 2 * t) ^ 2 + (x - 3 * t) ^ 2 = 0 := by ring

theorem resonance_12m3 (x t : ℝ) : 10 * x ^ 2 - 15 * (x - t) ^ 2 + 6 * (x - 2 * t) ^ 2 - (x + 3 * t) ^ 2 = 0 := by ring

theorem resonance_1m23 (x t : ℝ) : 5 * x ^ 2 - 5 * (x - t) ^ 2 - (x + 2 * t) ^ 2 + (x - 3 * t) ^ 2 = 0 := by ring

theorem resonance_m123 (x t : ℝ) : -2 * x ^ 2 + (x + t) ^ 2 + 2 * (x - 2 * t) ^ 2 - (x - 3 * t) ^ 2 = 0 := by ring

end TrilinearHilbert.Hartley

end
