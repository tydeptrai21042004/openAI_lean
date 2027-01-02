/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Hartley.Main

/-!
# Corollary 8: the best constant

* `opNorm` — the smallest constant of a bound, and `opNorm_bound` — it is attained;
* **`hartley_best_constant`** — for three even functions, and for three odd functions, the best constant of the operator of Hartley type is
  the norm of the trilinear Hilbert transform with slopes `1, 2, 3` on all functions, and this norm is finite.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap

/-- The smallest constant of the bound `L³ × L³ × L³ → L¹` on the functions of the class `P`. -/
def opNorm (P : (Fin 3 → ℝ → ℂ) → Prop) (S : (Fin 3 → ℝ → ℂ) → ℝ → ℝ → ℂ) : ℝ≥0∞ := sInf {C | PVBoundOn P S (fun _ => 3) 1 C}

/-- The smallest constant is attained. -/
theorem opNorm_bound {P : (Fin 3 → ℝ → ℂ) → Prop} {S : (Fin 3 → ℝ → ℂ) → ℝ → ℝ → ℂ} (h : opNorm P S ≠ ⊤) :
    PVBoundOn P S (fun _ => 3) 1 (opNorm P S) := by
  intro f hf
  have ne : ({C | PVBoundOn P S (fun _ => 3) 1 C} : Set ℝ≥0∞).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    exact h (by rw [opNorm, hc, sInf_empty])
  obtain ⟨C₀, h₀⟩ := ne
  obtain ⟨g, g1, _⟩ := h₀ f hf
  refine ⟨g, g1, ?_⟩
  have all : ∀ C, PVBoundOn P S (fun _ => 3) 1 C → eLpNorm g 1 volume ≤ C * ∏ j, eLpNorm (f j) 3 volume := fun C hC => by
    obtain ⟨u, u1, u2⟩ := hC f hf
    have e : u = g := funext fun x => tendsto_nhds_unique (u1 x) (g1 x)
    rwa [e] at u2
  set M := ∏ j, eLpNorm (f j) 3 volume
  have hM : M ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ((f j).memLp 3 volume).ne
  rcases eq_or_ne M 0 with h0 | h0
  · have := all C₀ h₀
    rw [h0, mul_zero] at this ⊢
    exact this
  · rw [← ENNReal.div_le_iff h0 hM]
    exact le_sInf fun C hC => (ENNReal.div_le_iff h0 hM).2 (all C hC)

theorem bound_neg_iff {b : Fin 3 → ℝ} {C : ℝ≥0∞} : PVBound (trunc fun j => -b j) (fun _ => 3) 1 C ↔ PVBound (trunc b) (fun _ => 3) 1 C := by
  have key : ∀ b : Fin 3 → ℝ, PVBound (trunc b) (fun _ => 3) 1 C → PVBound (trunc fun j => -b j) (fun _ => 3) 1 C := by
    intro b h f _
    obtain ⟨g, h1, h2⟩ := h f trivial
    refine ⟨-g, fun x => ?_, ?_⟩
    · simp only [trunc_neg_slopes]
      exact (h1 x).neg
    · rwa [eLpNorm_neg]
  refine ⟨fun h => ?_, key b⟩
  have h' := key _ h
  simpa only [neg_neg] using h'

/-- The constants for three even functions are the constants of `T` for all functions. -/
theorem even_iff {C : ℝ≥0∞} : PVBoundOn (HasParity (Finset.univ : Finset (Fin 3))) (truncHar slopes) (fun _ => 3) 1 C ↔
    PVBound (trunc slopes) (fun _ => 3) 1 C := by
  have h := transfer_parity_iff slopes_pos slopes_injective (p := fun _ => 3) (fun _ => by norm_num) (C := C) one_ne_zero
    ENNReal.one_ne_top exponents (Finset.univ : Finset (Fin 3))
  have e : (fun j => sg (Finset.univ : Finset (Fin 3)) j * slopes j) = slopes := funext fun j => by simp [sg]
  rwa [e] at h

/-- The constants for three odd functions are the constants of `T` for all functions. -/
theorem odd_iff {C : ℝ≥0∞} : PVBoundOn (HasParity (∅ : Finset (Fin 3))) (truncHar slopes) (fun _ => 3) 1 C ↔
    PVBound (trunc slopes) (fun _ => 3) 1 C := by
  have h := transfer_parity_iff slopes_pos slopes_injective (p := fun _ => 3) (fun _ => by norm_num) (C := C) one_ne_zero
    ENNReal.one_ne_top exponents (∅ : Finset (Fin 3))
  have e : (fun j => sg (∅ : Finset (Fin 3)) j * slopes j) = fun j => -slopes j := funext fun j => by simp [sg]
  rw [e] at h
  exact h.trans bound_neg_iff

/-- **Corollary 8, the best constant.** -/
theorem hartley_best_constant :
    opNorm (HasParity (Finset.univ : Finset (Fin 3))) (truncHar slopes) = opNorm (fun _ => True) (trunc slopes) ∧
      opNorm (HasParity (∅ : Finset (Fin 3))) (truncHar slopes) = opNorm (fun _ => True) (trunc slopes) ∧
        opNorm (fun _ => True) (trunc slopes) < ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold opNorm
    congr 1
    ext C
    exact even_iff
  · unfold opNorm
    congr 1
    ext C
    exact odd_iff
  · obtain ⟨C, hC⟩ := slopes_bounded
    exact lt_of_le_of_lt (sInf_le hC) ENNReal.coe_lt_top

end TrilinearHilbert.Hartley

end
