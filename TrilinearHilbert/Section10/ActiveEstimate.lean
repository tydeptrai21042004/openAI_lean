/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section02.Lemma2_1
import TrilinearHilbert.Section05.Lemma5_1
import TrilinearHilbert.Section05.Proposition5_8
import TrilinearHilbert.Section06.SegmentLocalization
import TrilinearHilbert.Section07.Proposition7_5
import TrilinearHilbert.Section08.Lemma8_7_and_8_8
import TrilinearHilbert.Section08.Proposition8_9
import TrilinearHilbert.Section10.BaseExpansion

/-!
# Section 10: restarts and the active estimate

## Contents

1. Section 10.2: the split of the localized forms into cores and sides
2. Sections 10.1 and 10.4: attempts, restarts and the base expansion (pp. 90-93)
3. Section 10: the cells of the final reduction as words and grid cells
4. Section 10.4: the base expansion from the active estimate of 10.3
5. Section 10.2, first step: the group decomposition (14) for one attempt
-/

/-!
# Section 10.2: the split of the localized forms into cores and sides

In every coarse role the whole localized argument is `W_j = A_j + S_j + E_j`: core, side, physical error.

* **`fm_mn4`** — with `B_j = W_j - S_j` the form of the four whole arguments is the form of the four `B_j`, plus the four forms with one side
  and three `B_j`, plus the six forms with two sides **and the whole complementary arguments**, minus twice the four forms with three
  sides, plus three times the form of the four sides.  (The paper replaces the core complements of exactly two sides by the whole
  arguments; the corrections have at least three sides.  This is the exact identity behind that sentence.)
* `fm_near`, `core_near` — `B_j` may be replaced by the core `A_j` at an absolute cost;
* `side_rest` — the terms with at least three sides split at power `p`, with common cuts;
* **`cell_total`** — the cell minimum: core patterns, terms with sides, absolute errors.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal NNReal Classical

noncomputable section

/-- The difference of two inputs. -/
def mn (u s : ℝ → ℂ) : ℝ → ℂ := fun y => u y - s y

theorem ok2_mn {u s : ℝ → ℂ} (hu : Ok2 u) (hs : Ok2 s) : Ok2 (mn u s) := ok2_sub hu hs

section Algebra

variable {l r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- **The exact expansion.** -/
theorem fm_mn4 (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {u₀ u₁ u₂ u₃ s₀ s₁ s₂ s₃ : ℝ → ℂ} (hu0 : Ok2 u₀) (hu1 : Ok2 u₁)
    (hu2 : Ok2 u₂) (hu3 : Ok2 u₃) (hs0 : Ok2 s₀) (hs1 : Ok2 s₁) (hs2 : Ok2 s₂) (hs3 : Ok2 s₃) :
    fm r W e u₀ u₁ u₂ u₃ = fm r W e (mn u₀ s₀) (mn u₁ s₁) (mn u₂ s₂) (mn u₃ s₃) +
      (fm r W e s₀ (mn u₁ s₁) (mn u₂ s₂) (mn u₃ s₃) + fm r W e (mn u₀ s₀) s₁ (mn u₂ s₂) (mn u₃ s₃) +
        fm r W e (mn u₀ s₀) (mn u₁ s₁) s₂ (mn u₃ s₃) + fm r W e (mn u₀ s₀) (mn u₁ s₁) (mn u₂ s₂) s₃) +
      (fm r W e s₀ s₁ u₂ u₃ + fm r W e s₀ u₁ s₂ u₃ + fm r W e s₀ u₁ u₂ s₃ + fm r W e u₀ s₁ s₂ u₃ + fm r W e u₀ s₁ u₂ s₃ +
        fm r W e u₀ u₁ s₂ s₃) -
      2 * (fm r W e u₀ s₁ s₂ s₃ + fm r W e s₀ u₁ s₂ s₃ + fm r W e s₀ s₁ u₂ s₃ + fm r W e s₀ s₁ s₂ u₃) +
      3 * fm r W e s₀ s₁ s₂ s₃ := by
  have hA0 := ok2_mn hu0 hs0
  have hA1 := ok2_mn hu1 hs1
  have hA2 := ok2_mn hu2 hs2
  have hA3 := ok2_mn hu3 hs3
  have p0 : ∀ {b c x : ℝ → ℂ}, Ok2 b → Ok2 c → Ok2 x →
      fm r W e u₀ b c x = fm r W e (mn u₀ s₀) b c x + fm r W e s₀ b c x := fun hb hc hx =>
    (sub_eq_iff_eq_add.1 (fm_sub hw e hu0 hs0 hb hc hx).symm)
  have p1 : ∀ {a c x : ℝ → ℂ}, Ok2 a → Ok2 c → Ok2 x →
      fm r W e a u₁ c x = fm r W e a (mn u₁ s₁) c x + fm r W e a s₁ c x := fun ha hc hx =>
    (sub_eq_iff_eq_add.1 (fm_sub1 hw e ha hu1 hs1 hc hx).symm)
  have p2 : ∀ {a b x : ℝ → ℂ}, Ok2 a → Ok2 b → Ok2 x →
      fm r W e a b u₂ x = fm r W e a b (mn u₂ s₂) x + fm r W e a b s₂ x := fun ha hb hx =>
    (sub_eq_iff_eq_add.1 (fm_sub2 hw e ha hb hu2 hs2 hx).symm)
  have p3 : ∀ {a b c : ℝ → ℂ}, Ok2 a → Ok2 b → Ok2 c →
      fm r W e a b c u₃ = fm r W e a b c (mn u₃ s₃) + fm r W e a b c s₃ := fun ha hb hc =>
    (sub_eq_iff_eq_add.1 (fm_sub3 hw e ha hb hc hu3 hs3).symm)
  linear_combination (p0 hu1 hu2 hu3 + p1 hA0 hu2 hu3 + p1 hs0 hu2 hu3 + p2 hA0 hA1 hu3 + p2 hA0 hs1 hu3 + p2 hs0 hA1 hu3 +
      p2 hs0 hs1 hu3 + p3 hA0 hA1 hA2 + p3 hA0 hA1 hs2 + p3 hA0 hs1 hA2 + p3 hA0 hs1 hs2 + p3 hs0 hA1 hA2 + p3 hs0 hA1 hs2 +
      p3 hs0 hs1 hA2 + p3 hs0 hs1 hs2) -
    (p2 hs0 hs1 hu3 + p3 hs0 hs1 hA2 + p3 hs0 hs1 hs2 + p1 hs0 hs2 hu3 + p3 hs0 hA1 hs2 + p3 hs0 hs1 hs2 + p1 hs0 hu2 hs3 +
      p2 hs0 hA1 hs3 + p2 hs0 hs1 hs3 + p0 hs1 hs2 hu3 + p3 hA0 hs1 hs2 + p3 hs0 hs1 hs2 + p0 hs1 hu2 hs3 + p2 hA0 hs1 hs3 +
      p2 hs0 hs1 hs3 + p0 hu1 hs2 hs3 + p1 hA0 hs2 hs3 + p1 hs0 hs2 hs3) +
    2 * (p0 hs1 hs2 hs3 + p1 hs0 hs2 hs3 + p2 hs0 hs1 hs3 + p3 hs0 hs1 hs2)

/-! ### The forms with the inputs by slot -/

/-- The form with four inputs by slot, as a form by role. -/
theorem f4_eq (r : ℝ) (W : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) : fourLinearLocalForm r W z = fm r W 1 (z 0) (z 1) (z 2) (z 3) :=
  congrArg (fourLinearLocalForm r W) (funext fun k => match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl)

/-- The input `S` in the slots marked by `b`, and `V` in the others. -/
def bx4 (b : Fin 4 → Bool) (S V : Fin 4 → ℝ → ℂ) (k : Fin 4) : ℝ → ℂ := cond (b k) (S k) (V k)

/-- The patterns with two sides. -/
def pb : Fin 6 → Fin 4 → Bool
  | 0 => ![true, true, false, false]
  | 1 => ![true, false, true, false]
  | 2 => ![true, false, false, true]
  | 3 => ![false, true, true, false]
  | 4 => ![false, true, false, true]
  | 5 => ![false, false, true, true]

/-- The side `S_o` in the slot `o`, and the functions `V` in the others. -/
def one4 (o : Fin 4) (S V : Fin 4 → ℝ → ℂ) (k : Fin 4) : ℝ → ℂ := if k = o then S k else V k

/-- The function `V_o` in the slot `o`, and the sides in the others. -/
def tr4 (o : Fin 4) (S V : Fin 4 → ℝ → ℂ) (k : Fin 4) : ℝ → ℂ := if k = o then V k else S k

theorem one4_o (o : Fin 4) (S V : Fin 4 → ℝ → ℂ) : one4 o S V o = S o := if_pos rfl

theorem one4_ne {o k : Fin 4} (h : k ≠ o) (S V : Fin 4 → ℝ → ℂ) : one4 o S V k = V k := if_neg h

theorem tr4_o (o : Fin 4) (S V : Fin 4 → ℝ → ℂ) : tr4 o S V o = V o := if_pos rfl

theorem tr4_ne {o k : Fin 4} (h : k ≠ o) (S V : Fin 4 → ℝ → ℂ) : tr4 o S V k = S k := if_neg h

/-- **The expansion by slots.** -/
theorem f4_split (hw : Admissible l r D₀ W) {U S : Fin 4 → ℝ → ℂ} (hU : ∀ k, Ok2 (U k)) (hS : ∀ k, Ok2 (S k)) :
    fourLinearLocalForm r W U = fourLinearLocalForm r W (fun k => mn (U k) (S k)) +
      ∑ o, fourLinearLocalForm r W (one4 o S fun k => mn (U k) (S k)) + ∑ q, fourLinearLocalForm r W (bx4 (pb q) S U) +
        ((-2) * ∑ o, fourLinearLocalForm r W (tr4 o S U) + 3 * fourLinearLocalForm r W S) := by
  have h := fm_mn4 hw 1 (hU 0) (hU 1) (hU 2) (hU 3) (hS 0) (hS 1) (hS 2) (hS 3)
  obtain ⟨V, hV⟩ : ∃ V : Fin 4 → ℝ → ℂ, V = fun k => mn (U k) (S k) := ⟨_, rfl⟩
  have v : ∀ k, V k = mn (U k) (S k) := fun k => by rw [hV]
  rw [← hV]
  rw [← v 0, ← v 1, ← v 2, ← v 3] at h
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have o0 : fourLinearLocalForm r W (one4 0 S V) = fm r W 1 (S 0) (V 1) (V 2) (V 3) := by
    rw [f4_eq, one4_o, one4_ne n01.symm, one4_ne n02.symm, one4_ne n03.symm]
  have o1 : fourLinearLocalForm r W (one4 1 S V) = fm r W 1 (V 0) (S 1) (V 2) (V 3) := by
    rw [f4_eq, one4_o, one4_ne n01, one4_ne n12.symm, one4_ne n13.symm]
  have o2 : fourLinearLocalForm r W (one4 2 S V) = fm r W 1 (V 0) (V 1) (S 2) (V 3) := by
    rw [f4_eq, one4_o, one4_ne n02, one4_ne n12, one4_ne n23.symm]
  have o3 : fourLinearLocalForm r W (one4 3 S V) = fm r W 1 (V 0) (V 1) (V 2) (S 3) := by
    rw [f4_eq, one4_o, one4_ne n03, one4_ne n13, one4_ne n23]
  have t0 : fourLinearLocalForm r W (tr4 0 S U) = fm r W 1 (U 0) (S 1) (S 2) (S 3) := by
    rw [f4_eq, tr4_o, tr4_ne n01.symm, tr4_ne n02.symm, tr4_ne n03.symm]
  have t1 : fourLinearLocalForm r W (tr4 1 S U) = fm r W 1 (S 0) (U 1) (S 2) (S 3) := by
    rw [f4_eq, tr4_o, tr4_ne n01, tr4_ne n12.symm, tr4_ne n13.symm]
  have t2 : fourLinearLocalForm r W (tr4 2 S U) = fm r W 1 (S 0) (S 1) (U 2) (S 3) := by
    rw [f4_eq, tr4_o, tr4_ne n02, tr4_ne n12, tr4_ne n23.symm]
  have t3 : fourLinearLocalForm r W (tr4 3 S U) = fm r W 1 (S 0) (S 1) (S 2) (U 3) := by
    rw [f4_eq, tr4_o, tr4_ne n03, tr4_ne n13, tr4_ne n23]
  have b0 : fourLinearLocalForm r W (bx4 (pb 0) S U) = fm r W 1 (S 0) (S 1) (U 2) (U 3) := f4_eq r W _
  have b1 : fourLinearLocalForm r W (bx4 (pb 1) S U) = fm r W 1 (S 0) (U 1) (S 2) (U 3) := f4_eq r W _
  have b2 : fourLinearLocalForm r W (bx4 (pb 2) S U) = fm r W 1 (S 0) (U 1) (U 2) (S 3) := f4_eq r W _
  have b3 : fourLinearLocalForm r W (bx4 (pb 3) S U) = fm r W 1 (U 0) (S 1) (S 2) (U 3) := f4_eq r W _
  have b4 : fourLinearLocalForm r W (bx4 (pb 4) S U) = fm r W 1 (U 0) (S 1) (U 2) (S 3) := f4_eq r W _
  have b5 : fourLinearLocalForm r W (bx4 (pb 5) S U) = fm r W 1 (U 0) (U 1) (S 2) (S 3) := f4_eq r W _
  rw [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_four, o0, o1, o2, o3, t0, t1, t2, t3, b0, b1, b2, b3, b4, b5, f4_eq r W U,
    f4_eq r W V, f4_eq r W S, h]
  ring

end Algebra

/-! ### Replacing the complement of the side by the core -/

section Near4

variable {L : GridLattice} {I : GridCell} {D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- The form with one input replaced: the telescoping bound for four inputs of size at most `m`, whose differences have size at
most `ε`. -/
theorem f4_near (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) {z z' : Fin 4 → ℝ → ℂ} (hz : ∀ k, Ok2 (z k)) (hz' : ∀ k, Ok2 (z' k))
    {m ε : ℝ≥0∞} (h1 : ∀ k, s1 L (z k) I ≤ m) (h2 : ∀ k, s1 L (z' k) I ≤ m) (h3 : ∀ k, s1 L (mn (z k) (z' k)) I ≤ ε) :
    ‖fourLinearLocalForm (L.scale I.1) W z - fourLinearLocalForm (L.scale I.1) W z'‖ₑ ≤
      4 * (ENNReal.ofReal D₀ * (ε ^ (1 / 2 : ℝ) * (m ^ (1 / 2 : ℝ)) ^ 3)) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hd : ∀ k, Ok2 (mn (z k) (z' k)) := fun k => ok2_mn (hz k) (hz' k)
  have g1 : ∀ k, s1 L (z k) I ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) := fun k => ENNReal.rpow_le_rpow (h1 k) half
  have g2 : ∀ k, s1 L (z' k) I ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) := fun k => ENNReal.rpow_le_rpow (h2 k) half
  have g3 : ∀ k, s1 L (mn (z k) (z' k)) I ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 2 : ℝ) := fun k => ENNReal.rpow_le_rpow (h3 k) half
  obtain ⟨M, hM⟩ : ∃ M, M = m ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ε ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hM] at g1 g2 ⊢
  rw [← hE] at g3 ⊢
  -- the four steps
  have e0 := fm_sub hw 1 (hz 0) (hz' 0) (hz 1) (hz 2) (hz 3)
  have e1 := fm_sub1 hw 1 (hz' 0) (hz 1) (hz' 1) (hz 2) (hz 3)
  have e2 := fm_sub2 hw 1 (hz' 0) (hz' 1) (hz 2) (hz' 2) (hz 3)
  have e3 := fm_sub3 hw 1 (hz' 0) (hz' 1) (hz' 2) (hz 3) (hz' 3)
  have b0 : ‖fm (L.scale I.1) W 1 (mn (z 0) (z' 0)) (z 1) (z 2) (z 3)‖ₑ ≤ ENNReal.ofReal D₀ * (E * M ^ 3) := by
    refine (fm_le hw 1 (hd 0) (hz 1) (hz 2) (hz 3)).trans (mul_le_mul_right ?_ _)
    refine (mul_le_mul' (mul_le_mul' (g3 0) (g1 1)) (mul_le_mul' (g1 2) (g1 3))).trans (le_of_eq ?_)
    ring
  have b1 : ‖fm (L.scale I.1) W 1 (z' 0) (mn (z 1) (z' 1)) (z 2) (z 3)‖ₑ ≤ ENNReal.ofReal D₀ * (E * M ^ 3) := by
    refine (fm_le hw 1 (hz' 0) (hd 1) (hz 2) (hz 3)).trans (mul_le_mul_right ?_ _)
    refine (mul_le_mul' (mul_le_mul' (g2 0) (g3 1)) (mul_le_mul' (g1 2) (g1 3))).trans (le_of_eq ?_)
    ring
  have b2 : ‖fm (L.scale I.1) W 1 (z' 0) (z' 1) (mn (z 2) (z' 2)) (z 3)‖ₑ ≤ ENNReal.ofReal D₀ * (E * M ^ 3) := by
    refine (fm_le hw 1 (hz' 0) (hz' 1) (hd 2) (hz 3)).trans (mul_le_mul_right ?_ _)
    refine (mul_le_mul' (mul_le_mul' (g2 0) (g2 1)) (mul_le_mul' (g3 2) (g1 3))).trans (le_of_eq ?_)
    ring
  have b3 : ‖fm (L.scale I.1) W 1 (z' 0) (z' 1) (z' 2) (mn (z 3) (z' 3))‖ₑ ≤ ENNReal.ofReal D₀ * (E * M ^ 3) := by
    refine (fm_le hw 1 (hz' 0) (hz' 1) (hz' 2) (hd 3)).trans (mul_le_mul_right ?_ _)
    refine (mul_le_mul' (mul_le_mul' (g2 0) (g2 1)) (mul_le_mul' (g2 2) (g3 3))).trans (le_of_eq ?_)
    ring
  have e : fourLinearLocalForm (L.scale I.1) W z - fourLinearLocalForm (L.scale I.1) W z' =
      fm (L.scale I.1) W 1 (mn (z 0) (z' 0)) (z 1) (z 2) (z 3) + fm (L.scale I.1) W 1 (z' 0) (mn (z 1) (z' 1)) (z 2) (z 3) +
        fm (L.scale I.1) W 1 (z' 0) (z' 1) (mn (z 2) (z' 2)) (z 3) + fm (L.scale I.1) W 1 (z' 0) (z' 1) (z' 2) (mn (z 3) (z' 3)) := by
    have e0' : fm (L.scale I.1) W 1 (mn (z 0) (z' 0)) (z 1) (z 2) (z 3) = _ := e0
    have e1' : fm (L.scale I.1) W 1 (z' 0) (mn (z 1) (z' 1)) (z 2) (z 3) = _ := e1
    have e2' : fm (L.scale I.1) W 1 (z' 0) (z' 1) (mn (z 2) (z' 2)) (z 3) = _ := e2
    have e3' : fm (L.scale I.1) W 1 (z' 0) (z' 1) (z' 2) (mn (z 3) (z' 3)) = _ := e3
    rw [e0', e1', e2', e3', f4_eq _ _ z, f4_eq _ _ z']
    ring
  rw [e]
  refine (enorm_add_le _ _).trans ?_
  refine (add_le_add ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add b0 b1)) b2)) b3).trans (le_of_eq ?_)
  ring

end Near4

/-! ### The group sums -/

section Groups

variable {𝒱 : Type*} [Fintype 𝒱] {L : GridLattice} {Rt : GridCell} {U : 𝒱 → Finset GridCell} {p c0 C0 : ℝ}
  {w : GridCell → ℝ → ℝ → ℂ}

theorem gsm_mul (c : ℂ) (z : 𝒱 → GridCell → ℂ) (I : GridCell) : gsm U (fun g I => c * z g I) I = c * gsm U z I := by
  unfold gsm
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : I ∈ U g
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_zero]

theorem gsm_sum {τ : Type*} (T : Finset τ) (z : τ → 𝒱 → GridCell → ℂ) (I : GridCell) :
    gsm U (fun g I => ∑ q ∈ T, z q g I) I = ∑ q ∈ T, gsm U (z q) I := by
  unfold gsm
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : I ∈ U g
  · rw [if_pos h]
    exact sum_congr rfl fun q _ => (if_pos h).symm
  · rw [if_neg h]
    exact (sum_eq_zero fun q _ => if_neg h).symm

/-- The group sum of absolute errors. -/
theorem gsm_err {z : 𝒱 → GridCell → ℂ} {δ : ℝ≥0∞} (h : ∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ δ) (I : GridCell) :
    ‖gsm U z I‖ₑ ≤ ((univ.filter fun g => I ∈ U g).card : ℝ≥0∞) * δ := by
  unfold gsm
  refine (enorm_sum_le _ _).trans ?_
  have h1 : ∀ g ∈ (univ : Finset 𝒱), ‖if I ∈ U g then z g I else 0‖ₑ ≤ if I ∈ U g then δ else 0 := by
    intro g _
    by_cases hI : I ∈ U g
    · rw [if_pos hI, if_pos hI]
      exact h g I hI
    · rw [if_neg hI, if_neg hI, enorm_zero]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **A form with three sides**, the retained function being in the slot `o`. -/
theorem tri_slot (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I))
    {S V : 𝒱 → GridCell → Fin 4 → ℝ → ℂ}
    (hS : ∀ g I k, Ok2 (S g I k)) (hV : ∀ g I k, Ok2 (V g I k)) {m B : ℝ≥0∞} (hm : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (V g I k) I ≤ m)
    (hB : ∀ k, Bud L Rt U (fun g I => s1 L (S g I k) I) B) (o : Fin 4) :
    Tri L Rt U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I)))
      (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B := by
  have key : ∀ (e : Equiv.Perm (Fin 4)) (i j k : Fin 4), (∀ S V : Fin 4 → ℝ → ℂ, ∀ q, tr4 o S V q = ro (S i) (S j) (S k) (V o) (e q)) →
      Tri L Rt U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I)))
        (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B := by
    intro e i j k he
    have h1 := tri_form (L := L) (Rt := Rt) (U := U) hc0 hC0 hw e (u := fun g I => S g I i) (v := fun g I => S g I j)
      (x := fun g I => S g I k) (y := fun g I => V g I o) (fun g I => hS g I i) (fun g I => hS g I j) (fun g I => hS g I k)
      (fun g I => hV g I o) (m := m) (fun g I hI => hm g I hI o) (hB i) (hB j) (bus_of (hB k))
    have h2 : (fun (g : 𝒱) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) =
        fun g I => fm (L.scale I.1) (w I) e (S g I i) (S g I j) (S g I k) (V g I o) := by
      funext g I
      exact congrArg (fourLinearLocalForm (L.scale I.1) (w I)) (funext fun q => he (S g I) (V g I) q)
    rw [h2]
    exact h1
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  match o, key with
  | 0, key =>
    refine key (Equiv.swap 0 3) 3 1 2 fun S V q => ?_
    match q with
    | 0 => rw [Equiv.swap_apply_left, tr4_o] <;> rfl
    | 1 => rw [Equiv.swap_apply_of_ne_of_ne n01.symm n13, tr4_ne n01.symm] <;> rfl
    | 2 => rw [Equiv.swap_apply_of_ne_of_ne n02.symm n23, tr4_ne n02.symm] <;> rfl
    | 3 => rw [Equiv.swap_apply_right, tr4_ne n03.symm] <;> rfl
  | 1, key =>
    refine key (Equiv.swap 1 3) 0 3 2 fun S V q => ?_
    match q with
    | 0 => rw [Equiv.swap_apply_of_ne_of_ne n01 n03, tr4_ne n01] <;> rfl
    | 1 => rw [Equiv.swap_apply_left, tr4_o] <;> rfl
    | 2 => rw [Equiv.swap_apply_of_ne_of_ne n12.symm n23, tr4_ne n12.symm] <;> rfl
    | 3 => rw [Equiv.swap_apply_right, tr4_ne n13.symm] <;> rfl
  | 2, key =>
    refine key (Equiv.swap 2 3) 0 1 3 fun S V q => ?_
    match q with
    | 0 => rw [Equiv.swap_apply_of_ne_of_ne n02 n03, tr4_ne n02] <;> rfl
    | 1 => rw [Equiv.swap_apply_of_ne_of_ne n12 n13, tr4_ne n12] <;> rfl
    | 2 => rw [Equiv.swap_apply_left, tr4_o] <;> rfl
    | 3 => rw [Equiv.swap_apply_right, tr4_ne n23.symm] <;> rfl
  | 3, key =>
    refine key 1 0 1 2 fun S V q => ?_
    match q with
    | 0 => rw [Equiv.Perm.one_apply, tr4_ne n03] <;> rfl
    | 1 => rw [Equiv.Perm.one_apply, tr4_ne n13] <;> rfl
    | 2 => rw [Equiv.Perm.one_apply, tr4_ne n23] <;> rfl
    | 3 => rw [Equiv.Perm.one_apply, tr4_o] <;> rfl

/-- **One further cut bounds a square budget pointwise**: on the kept cells the size at every single use is at most `t B`. -/
theorem sup_cut {X : 𝒱 → GridCell → ℝ≥0∞} {B t : ℝ≥0∞} (hB : B ≠ 0 ∧ B ≠ ⊤) (ht : t ≠ 0 ∧ t ≠ ⊤) (h : Bud L Rt U X B) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧ ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ ENNReal.ofReal (L.scale Rt.1) / t ∧
      ∀ g, ∀ I ∈ U g, Kp L 𝒟 I → X g I ≤ t * B := by
  obtain ⟨𝒟, h1, h2, h3⟩ := path_cut (univ.biUnion U) (fun I => ∑ g, atU U X I g) hB.1 hB.2 ht.1 ht.2 ((use_sum _ X).trans h)
  refine ⟨𝒟, h1, h2, fun g I hI hK => ?_⟩
  have k1 := h3 {I} (singleton_subset_iff.2 (mem_biUnion.2 ⟨g, mem_univ g, hI⟩)) (fun J hJ => by
    rw [mem_singleton.1 hJ]
    exact hK) (cellLeft L I)
  have k2 : cellLeft L I ∈ cellInterval L I := ⟨le_rfl, lt_add_of_pos_right _ (L.scale_pos I.1)⟩
  have k3 : psum L {I} (fun I => ∑ g, atU U X I g) (cellLeft L I) = ∑ g, atU U X I g := by
    unfold psum
    rw [sum_singleton, Set.indicator_of_mem k2]
  rw [k3] at k1
  have k4 : atU U X I g = X g I := if_pos hI
  rw [← k4]
  exact (single_le_sum (f := fun g => atU U X I g) (fun _ _ => bot_le) (mem_univ g)).trans k1

/-- **The form of the four sides**: after a cut the fourth side is bounded by `t B` on the kept cells, so that no other bound for the sides is needed. -/
theorem four_spl (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hp : 2 / 3 ≤ p) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I))
    (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt) {S : 𝒱 → GridCell → Fin 4 → ℝ → ℂ} (hS : ∀ g I k, Ok2 (S g I k)) {m B t : ℝ≥0∞}
    (hB : ∀ k, Bud L Rt U (fun g I => s1 L (S g I k) I) B) (hB0 : B ≠ 0 ∧ B ≠ ⊤) (ht : t ≠ 0 ∧ t ≠ ⊤) (hm : t * B ≤ m) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧ ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 4 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion U) p (gsm U fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (S g I))) 0
        (cost3 p t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B * ENNReal.ofReal (L.scale Rt.1)) := by
  obtain ⟨𝒟₀, a1, a2, a3⟩ := sup_cut hB0 ht (hB 3)
  obtain ⟨U', hU'⟩ : ∃ U' : 𝒱 → Finset GridCell, U' = fun g => (U g).filter fun I => Kp L 𝒟₀ I := ⟨_, rfl⟩
  have hm' : ∀ g I, I ∈ U' g ↔ I ∈ U g ∧ Kp L 𝒟₀ I := fun g I => by
    rw [hU']
    exact mem_filter
  have hsub : ∀ g, U' g ⊆ U g := fun g I hI => ((hm' g I).1 hI).1
  have hsub' : univ.biUnion U' ⊆ univ.biUnion U := biUnion_mono fun g _ => hsub g
  have hB' : ∀ k, Bud L Rt U' (fun g I => s1 L (S g I k) I) B := fun k =>
    (sum_le_sum fun g _ => sum_le_sum_of_subset (hsub g)).trans (hB k)
  have hsup : ∀ g, ∀ I ∈ U' g, s1 L (S g I 3) I ≤ m := fun g I hI => (a3 g I ((hm' g I).1 hI).1 ((hm' g I).1 hI).2).trans hm
  have key : Tri L Rt U' (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (fun _ => S g I 3)))
      (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B := tri_slot (Rt := Rt) hc0 hC0 (fun g I hI => hw g I (hsub g hI)) hS (V := fun g I _ => S g I 3) (fun g I _ => hS g I 3)
    (fun g I hI _ => hsup g I hI) hB' 3
  have e : ∀ (g : 𝒱) (I : GridCell), tr4 3 (S g I) (fun _ => S g I 3) = tr4 3 (S g I) (S g I) := by
    intro g I
    funext k
    unfold tr4
    by_cases hk : k = 3
    · rw [if_pos hk, if_pos hk, hk]
    · rw [if_neg hk, if_neg hk]
  have e' : (fun (g : 𝒱) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (fun _ => S g I 3))) =
      fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (S g I)) := by
    funext g I
    rw [e]
  rw [e'] at key
  obtain ⟨𝒟₂, b1, b2, b3⟩ := tri_spl (fun g I hI => hR g I (hsub g hI)) hp key hB0 hB0 hB0 ht
  refine ⟨𝒟₀ ∪ 𝒟₂, union_subset a1 (b1.trans hsub'), (union_len _ _ _).trans ((add_le_add a2 b2).trans (le_of_eq ?_)), ?_⟩
  · ring
  · intro T hT hK
    have k0 : ∀ I ∈ T, Kp L 𝒟₀ I := fun I hI => kp_mono subset_union_left (hK I hI)
    have k2 : ∀ I ∈ T, Kp L 𝒟₂ I := fun I hI => kp_mono subset_union_right (hK I hI)
    obtain ⟨Zc, Zp, h1, h2, h3⟩ := b3 T (fun I hI => by
      obtain ⟨g, _, hg⟩ := mem_biUnion.1 (hT hI)
      exact mem_biUnion.2 ⟨g, mem_univ g, (hm' g I).2 ⟨hg, k0 I hI⟩⟩) k2
    refine ⟨Zc, Zp, fun I hI => (sum_congr rfl fun g _ => ?_).trans (h1 I hI), h2, h3⟩
    by_cases hg : I ∈ U g
    · rw [if_pos hg, if_pos ((hm' g I).2 ⟨hg, k0 I hI⟩)]
    · rw [if_neg hg, if_neg fun h => hg (hsub g h)]

/-- The remaining terms of the expansion: at least three sides. -/
def rst (L : GridLattice) (w : GridCell → ℝ → ℝ → ℂ) (S V : 𝒱 → GridCell → Fin 4 → ℝ → ℂ) (g : 𝒱) (I : GridCell) : ℂ :=
  (-2) * ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I)) + 3 * fourLinearLocalForm (L.scale I.1) (w I) (S g I)

/-- **The terms with at least three sides** split at power `p`, after common cuts of total length at most `16 |R| / t`.
The bound `m` is needed for the outputs only: a further cut bounds the sides by `t B`. -/
theorem side_rest (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I))
    (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt) {S V : 𝒱 → GridCell → Fin 4 → ℝ → ℂ} (hS : ∀ g I k, Ok2 (S g I k))
    (hV : ∀ g I k, Ok2 (V g I k)) {m B t : ℝ≥0∞} (hm : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (V g I k) I ≤ m)
    (hmS : t * B ≤ m) (hB : ∀ k, Bud L Rt U (fun g I => s1 L (S g I k) I) B) (hB0 : B ≠ 0 ∧ B ≠ ⊤)
    (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧ ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 16 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion U) p (gsm U (rst L w S V)) 0
        (11 * cost3 p t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B * ENNReal.ofReal (L.scale Rt.1)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cost3 p t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) B B B * ENNReal.ofReal (L.scale Rt.1) := ⟨_, rfl⟩
  choose 𝒟₁ a1 a2 a3 using fun o => tri_spl hR hp (tri_slot (Rt := Rt) hc0 hC0 hw hS hV hm hB o) hB0 hB0 hB0 ht
  obtain ⟨𝒟₂, b1, b2, b3⟩ := four_spl (Rt := Rt) hc0 hC0 hp hw hR hS hB hB0 ht hmS
  rw [← hQ] at b3
  -- the numerical coefficients
  have n2 : ‖(-2 : ℂ)‖ₑ ^ p ≤ 2 := by
    have h1 : ‖(-2 : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm, norm_neg, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
    rw [h1]
    refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp1).trans (le_of_eq (ENNReal.rpow_one _))
  have n3 : ‖(3 : ℂ)‖ₑ ^ p ≤ 3 := by
    have h1 : ‖(3 : ℂ)‖ₑ = 3 := by
      rw [← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
    rw [h1]
    refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp1).trans (le_of_eq (ENNReal.rpow_one _))
  have m1 : ∀ o, 𝒟₁ o ⊆ univ.biUnion 𝒟₁ ∪ 𝒟₂ := fun o D hD => mem_union_left _ (mem_biUnion.2 ⟨o, mem_univ o, hD⟩)
  have a4 : ∀ o ∈ (univ : Finset (Fin 4)), Spl L (univ.biUnion 𝒟₁ ∪ 𝒟₂) (univ.biUnion U) p
      (gsm U fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) 0 Q := fun o _ => by
    rw [hQ]
    exact spl_mono (m1 o) (a3 o)
  have k1 := spl_sum (Z := fun o => gsm U fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I)))
    (Ab := fun _ => 0) (Pw := fun _ => Q) hp0 hp1 (univ : Finset (Fin 4)) a4
  have k2 := spl_smul hp0 k1 (-2)
  have k3 := spl_smul hp0 (spl_mono (𝒟' := univ.biUnion 𝒟₁ ∪ 𝒟₂) subset_union_right b3) 3
  refine ⟨univ.biUnion 𝒟₁ ∪ 𝒟₂, ?_, ?_, ?_⟩
  · intro D hD
    rcases mem_union.1 hD with h | h
    · obtain ⟨o, _, ho⟩ := mem_biUnion.1 h
      exact a1 o ho
    · exact b1 h
  · refine (union_len _ _ _).trans ((add_le_add (biU_len 𝒟₁ a2) b2).trans (le_of_eq ?_))
    rw [Fintype.card_fin, Nat.cast_ofNat]
    ring
  · have k4 := spl_add hp0 hp1 k2 k3
    refine spl_le (spl_congr (fun I _ => ?_) k4) (le_of_eq ?_) ?_
    · -- the group sums
      have h2 : ∀ (g : 𝒱) (I : GridCell), tr4 3 (S g I) (S g I) = S g I := by
        intro g I
        funext k
        unfold tr4
        exact ite_self _
      have h3 : (fun (g : 𝒱) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (S g I))) =
          fun g I => fourLinearLocalForm (L.scale I.1) (w I) (S g I) := by
        funext g I
        rw [h2]
      have h4 := gsm_mul (U := U) (-2) (fun g I => ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) I
      have h5 := gsm_mul (U := U) 3 (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (S g I)) I
      have h6 := gsm_sum (U := U) (univ : Finset (Fin 4))
        (fun o g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) I
      have h1 : gsm U (rst L w S V) I = gsm U (fun g I => (-2) * ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) I +
          gsm U (fun g I => 3 * fourLinearLocalForm (L.scale I.1) (w I) (S g I)) I := gsm_add _ _ I
      show gsm U (rst L w S V) I =
        (-2) * ∑ o, gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I))) I +
          3 * gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (tr4 3 (S g I) (S g I))) I
      rw [h1, h3, h4, h5, h6]
    · rw [sum_const_zero, mul_zero, mul_zero, add_zero]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, ← hQ]
      refine (add_le_add (mul_le_mul_left n2 _) (mul_le_mul_left n3 _)).trans (le_of_eq ?_)
      ring

/-! ### The cell sums -/

/-- **The decomposition of the group sums at a cell**: `V` the whole localized arguments, `S` the sides, `A` the cores. -/
theorem gsm_split (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I))
    {S V A : 𝒱 → GridCell → Fin 4 → ℝ → ℂ}
    (hS : ∀ g I k, Ok2 (S g I k)) (hV : ∀ g I k, Ok2 (V g I k)) (hA : ∀ g I k, Ok2 (A g I k)) {m ε : ℝ≥0∞}
    (mA : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (A g I k) I ≤ m) (mS : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (S g I k) I ≤ m)
    (mV : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (mn (V g I k) (S g I k)) I ≤ m)
    (hE : ∀ g, ∀ I ∈ U g, ∀ k, s1 L (mn (mn (V g I k) (S g I k)) (A g I k)) I ≤ ε) :
    ∃ Ze : GridCell → ℂ,
      (∀ I, gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (V g I)) I =
        gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (A g I)) I +
          ∑ o, gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I))) I +
            ∑ q, gsm U (fun g I => fourLinearLocalForm (L.scale I.1) (w I) (bx4 (pb q) (S g I) (V g I))) I +
              gsm U (rst L w S V) I + Ze I) ∧
        ∀ I, ‖Ze I‖ₑ ≤ ((univ.filter fun g => I ∈ U g).card : ℝ≥0∞) *
          (20 * (ENNReal.ofReal (kernelBound C0) * (ε ^ (1 / 2 : ℝ) * (m ^ (1 / 2 : ℝ)) ^ 3))) := by
  obtain ⟨B, hB⟩ : ∃ B : 𝒱 → GridCell → Fin 4 → ℝ → ℂ, B = fun g I k => mn (V g I k) (S g I k) := ⟨_, rfl⟩
  have hBe : ∀ g I k, B g I k = mn (V g I k) (S g I k) := fun g I k => by rw [hB]
  have hB2 : ∀ g I k, Ok2 (B g I k) := fun g I k => by
    rw [hBe]
    exact ok2_mn (hV g I k) (hS g I k)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 4 * (ENNReal.ofReal (kernelBound C0) * (ε ^ (1 / 2 : ℝ) * (m ^ (1 / 2 : ℝ)) ^ 3)) := ⟨_, rfl⟩
  -- the errors of one group
  obtain ⟨z, hz⟩ : ∃ z : 𝒱 → GridCell → ℂ, z = fun g I =>
      (fourLinearLocalForm (L.scale I.1) (w I) (B g I) - fourLinearLocalForm (L.scale I.1) (w I) (A g I)) +
        ∑ o, (fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (B g I)) -
          fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I))) := ⟨_, rfl⟩
  have hz0 : ∀ g I, z g I =
      (fourLinearLocalForm (L.scale I.1) (w I) (B g I) - fourLinearLocalForm (L.scale I.1) (w I) (A g I)) +
        ∑ o, (fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (B g I)) -
          fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I))) := fun g I => by rw [hz]
  have hz1 : ∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ 5 * δ := by
    intro g I hI
    have hW := admissible_of_gridCell hc0 hC0 (hw g I hI)
    have h1 : ‖fourLinearLocalForm (L.scale I.1) (w I) (B g I) - fourLinearLocalForm (L.scale I.1) (w I) (A g I)‖ₑ ≤ δ := by
      rw [hδ]
      refine f4_near hW (hB2 g I) (hA g I) (fun k => ?_) (mA g I hI) fun k => ?_
      · rw [hBe]
        exact mV g I hI k
      · rw [hBe]
        exact hE g I hI k
    have h2 : ∀ o, ‖fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (B g I)) -
        fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I))‖ₑ ≤ δ := by
      intro o
      rw [hδ]
      refine f4_near hW (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) fun k => ?_
      all_goals by_cases hk : k = o
      · rw [hk, one4_o]
        exact hS g I o
      · rw [one4_ne hk]
        exact hB2 g I k
      · rw [hk, one4_o]
        exact hS g I o
      · rw [one4_ne hk]
        exact hA g I k
      · rw [hk, one4_o]
        exact mS g I hI o
      · rw [one4_ne hk, hBe]
        exact mV g I hI k
      · rw [hk, one4_o]
        exact mS g I hI o
      · rw [one4_ne hk]
        exact mA g I hI k
      · rw [hk, one4_o, one4_o]
        have h3 : s1 L (mn (S g I o) (S g I o)) I = 0 := s1_zero (ae_of_all _ fun _ => rfl)
        rw [h3]
        exact bot_le
      · rw [one4_ne hk, one4_ne hk, hBe]
        exact hE g I hI k
    rw [hz0]
    refine (enorm_add_le _ _).trans ((add_le_add h1 ((enorm_sum_le _ _).trans (sum_le_card_nsmul _ _ δ fun o _ => h2 o))).trans
      (le_of_eq ?_))
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine ⟨gsm U z, fun I => ?_, fun I => ?_⟩
  · -- the identity of one group, summed
    have h1 : ∀ g, ∀ I ∈ U g, fourLinearLocalForm (L.scale I.1) (w I) (V g I) =
        fourLinearLocalForm (L.scale I.1) (w I) (A g I) + ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I)) +
          ∑ q, fourLinearLocalForm (L.scale I.1) (w I) (bx4 (pb q) (S g I) (V g I)) + rst L w S V g I + z g I := by
      intro g I hI
      have h2 := f4_split (admissible_of_gridCell hc0 hC0 (hw g I hI)) (hV g I) (hS g I)
      have h3 : (fun k => mn (V g I k) (S g I k)) = B g I := by rw [hB]
      rw [h3] at h2
      rw [h2, hz0]
      show _ = _ + _ + _ + ((-2) * ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (tr4 o (S g I) (V g I)) +
        3 * fourLinearLocalForm (L.scale I.1) (w I) (S g I)) + _
      rw [sum_sub_distrib]
      ring
    have h4 := gsm_congr (U := U) (z := fun g I => fourLinearLocalForm (L.scale I.1) (w I) (V g I)) (z' := fun g I =>
      fourLinearLocalForm (L.scale I.1) (w I) (A g I) + ∑ o, fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I)) +
        ∑ q, fourLinearLocalForm (L.scale I.1) (w I) (bx4 (pb q) (S g I) (V g I)) + rst L w S V g I + z g I) h1 I
    rw [h4, gsm_add, gsm_add, gsm_add, gsm_add,
      gsm_sum univ (fun o (g : 𝒱) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) (one4 o (S g I) (A g I))) I,
      gsm_sum univ (fun q (g : 𝒱) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) (bx4 (pb q) (S g I) (V g I))) I]
  · refine (gsm_err hz1 I).trans (mul_le_mul_right (le_of_eq ?_) _)
    rw [hδ]
    ring

/-- The cell minimum is subadditive. -/
theorem min_add4 (η a b : ℝ≥0∞) : min η (a + b) ≤ min η a + min η b := by
  rcases le_total η a with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans le_self_add
  · rcases le_total η b with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans le_add_self
    · rw [min_eq_right h, min_eq_right h']
      exact min_le_right _ _

theorem min_esum (η : ℝ≥0∞) {τ : Type*} (T : Finset τ) (z : τ → ℂ) : min η ‖∑ q ∈ T, z q‖ₑ ≤ ∑ q ∈ T, min η ‖z q‖ₑ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, enorm_zero]
    exact min_le_right _ _
  | insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (min_le_min le_rfl (enorm_add_le _ _)).trans ((min_add4 _ _ _).trans (add_le_add le_rfl ih))

/-- **The estimate on retained cells is assembled at the cell**: finitely many patterns `Zc q`, each with its own bound for the sum of
the minima (the core terms, equation (37)), a part `Zs` which splits at power `p` (the side terms, Proposition 7.5), and an
absolute error. -/
theorem cell_total {L : GridLattice} {𝒟 T T' : Finset GridCell} (hp : 0 < p) (hp1 : p ≤ 1) {τ : Type*} (P : Finset τ) {Z Zs Ze : GridCell → ℂ}
    {Zc : τ → GridCell → ℂ} (hT' : T' ⊆ T) (hK : ∀ I ∈ T', Kp L 𝒟 I) (hZ : ∀ I ∈ T', Z I = ∑ q ∈ P, Zc q I + Zs I + Ze I) {η Ab Pw : ℝ≥0∞}
    (hs : Spl L 𝒟 T p Zs Ab Pw) {Bc : τ → ℝ≥0∞} {Er : ℝ≥0∞}
    (hc : ∀ q ∈ P, ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min η ‖Zc q I‖ₑ ≤ Bc q)
    (he : ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * ‖Ze I‖ₑ ≤ Er) :
    ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ∑ q ∈ P, Bc q + (Ab + η ^ (1 - p) * Pw) + Er := by
  have h1 := spl_min hp hp1 hs η hT' hK
  have h2 : ∀ I ∈ T', ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤
      ∑ q ∈ P, ENNReal.ofReal (L.scale I.1) * min η ‖Zc q I‖ₑ + ENNReal.ofReal (L.scale I.1) * min η ‖Zs I‖ₑ +
        ENNReal.ofReal (L.scale I.1) * ‖Ze I‖ₑ := by
    intro I hI
    rw [hZ I hI, ← mul_sum, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    refine (min_le_min le_rfl (enorm_add_le _ _)).trans ((min_add4 _ _ _).trans (add_le_add ?_ (min_le_right _ _)))
    exact (min_le_min le_rfl (enorm_add_le _ _)).trans ((min_add4 _ _ _).trans (add_le_add (min_esum η P _) le_rfl))
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_comm]
  exact add_le_add (add_le_add (sum_le_sum hc) h1) he

end Groups

end

end TrilinearHilbert.Manuscript.Near

/-!
# Sections 10.1 and 10.4: attempts, restarts and the base expansion (pp. 90-93)

* **`restart_sum`** — if every root admits an attempt whose stopped cells have total length at most a quarter of the root, and
  whose retained cells contribute at most `a |root|`, then all cells below a root contribute at most `(4/3) a |root|`;
* **`stop_cells`** — the cells contained in an exceptional set: their maximal cells are disjoint, so their total length is at
  most the measure of the set; the retained cells are those which are not contained in it;
* `AttemptInput` — the statement about **one attempt** for one tuple of the base expansion which is left;
* **`expansion_of_attempts`**, **`remaining_of_attempts`** — it implies the base expansion `BaseExpansionEstimate` and `Remaining`;
* `theorem_1_1_of_attempts` — Theorem 1.1 from Theorem 4.7 and `AttemptInput`.  The main theorem uses the variant
  `ActiveBound` of `Section10/ActiveEstimate.lean`.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-! ### The recursion of the attempts -/

/-- **The attempts and their restarts** (Section 10.1).  `Adm R` says that `R` may be a root.  For every root and every family of
cells below it there is a set `St` of stopped cells, themselves roots, of smaller size, with total length at most a quarter;
the cells below none of them contribute at most `a |R|`.  By induction on the remaining depth, everything contributes at most
`(4/3) a |R|`. -/
theorem restart_sum {C : Type*} (len : C → ℝ) (dep : C → ℤ) (bel : C → C → Prop) (Adm : C → Prop) (cells : Finset C)
    (val : C → ℝ) {a : ℝ} (ha : 0 ≤ a) (hl : ∀ J, 0 ≤ len J) (hv : ∀ I, 0 ≤ val I) {Dm : ℤ} (hD : ∀ I ∈ cells, dep I < Dm)
    (hb : ∀ I J, bel I J → dep J ≤ dep I)
    (att : ∀ R, Adm R → ∀ S ⊆ cells, (∀ I ∈ S, bel I R) → ∃ St : Finset C, (∀ J ∈ St, Adm J ∧ dep R < dep J) ∧
      ∑ J ∈ St, len J ≤ len R / 4 ∧ ∑ I ∈ S.filter (fun I => ¬ ∃ J ∈ St, bel I J), val I ≤ a * len R) :
    ∀ R, Adm R → ∀ S ⊆ cells, (∀ I ∈ S, bel I R) → ∑ I ∈ S, val I ≤ 4 / 3 * a * len R := by
  have key : ∀ n : ℕ, ∀ R, Adm R → Dm ≤ dep R + n → ∀ S ⊆ cells, (∀ I ∈ S, bel I R) → ∑ I ∈ S, val I ≤ 4 / 3 * a * len R := by
    intro n
    induction n with
    | zero =>
      intro R _ hn S hS hSR
      have h1 : S = ∅ := by
        refine eq_empty_of_forall_notMem fun I hI => ?_
        have h2 := hD I (hS hI)
        have h3 := hb I R (hSR I hI)
        omega
      rw [h1, sum_empty]
      exact mul_nonneg (mul_nonneg (by norm_num) ha) (hl R)
    | succ n ih =>
      intro R hR hn S hS hSR
      obtain ⟨St, h1, h2, h3⟩ := att R hR S hS hSR
      -- the cells below a stopped cell
      have h4 : ∑ I ∈ S.filter (fun I => ∃ J ∈ St, bel I J), val I ≤ ∑ J ∈ St, ∑ I ∈ S.filter (fun I => bel I J), val I := by
        have g1 : ∀ I ∈ S.filter (fun I => ∃ J ∈ St, bel I J), val I ≤ ∑ J ∈ St, if bel I J then val I else 0 := by
          intro I hI
          obtain ⟨_, J, hJ, hIJ⟩ := mem_filter.1 hI
          have g2 : (if bel I J then val I else 0) = val I := if_pos hIJ
          refine g2.symm.le.trans (single_le_sum (f := fun J => if bel I J then val I else 0) (fun J _ => ?_) hJ)
          show 0 ≤ if bel I J then val I else 0
          split_ifs
          · exact hv I
          · exact le_refl 0
        have g3 : ∑ J ∈ St, ∑ I ∈ S.filter (fun I => bel I J), val I = ∑ I ∈ S, ∑ J ∈ St, if bel I J then val I else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun J _ => sum_filter _ _
        rw [g3]
        refine (sum_le_sum g1).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ => ?_)
        exact sum_nonneg fun J _ => by
          split_ifs
          · exact hv I
          · exact le_refl 0
      -- the restarts
      have h5 : ∑ J ∈ St, ∑ I ∈ S.filter (fun I => bel I J), val I ≤ ∑ J ∈ St, 4 / 3 * a * len J := by
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨g1, g2⟩ := h1 J hJ
        refine ih J g1 ?_ _ ((filter_subset _ _).trans hS) fun I hI => (mem_filter.1 hI).2
        omega
      rw [← mul_sum] at h5
      have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) ha)
      have h7 : ∑ I ∈ S, val I = ∑ I ∈ S.filter (fun I => ∃ J ∈ St, bel I J), val I +
          ∑ I ∈ S.filter (fun I => ¬ ∃ J ∈ St, bel I J), val I := (sum_filter_add_sum_filter_not S _ _).symm
      have h8 : 4 / 3 * a * (len R / 4) + a * len R = 4 / 3 * a * len R := by ring
      rw [h7, ← h8]
      exact add_le_add (h4.trans (h5.trans h6)) h3
  intro R hR S hS hSR
  exact key (Dm - dep R).toNat R hR (by linarith [Int.self_le_toNat (Dm - dep R)]) S hS hSR

/-! ### The stopped cells of an exceptional set -/

section Stop

open MeanZero Modes

variable {l w : ℝ}

/-- The measure of a cell of the root. -/
theorem cell_meas (hw : 0 < w) {s c : ℕ} (hc : c < 2 ^ s) : (mur l w) (cS l w s (c : ℤ)) = ENNReal.ofReal (gs w s) := by
  have h4 : cS l w s (c : ℤ) ⊆ Ro l w := Modes.cell_root hw (lpt_root hw hc) (gi_lpt hw s (c : ℤ))
  rw [Measure.restrict_apply (cS_meas l w _ _), Set.inter_eq_left.2 h4, Modes.cell_eq hw, Real.volume_Ico, add_sub_cancel_left]

/-- **The stopped cells.**  Among the cells of `S` contained in the exceptional set `E` the maximal ones have total length at
most the measure of `E`, and every cell of `S` contained in `E` lies below one of them. -/
theorem stop_cells (hw : 0 < w) {E : Set ℝ} {v : ℝ} (hv : 0 ≤ v) (hE : (mur l w) E ≤ ENNReal.ofReal v) (S : Finset (ℕ × ℤ))
    (hS : ∀ I ∈ S, ∃ c : ℕ, c < 2 ^ I.1 ∧ I.2 = c) :
    ∃ St ⊆ S, (∀ J ∈ St, cS l w J.1 J.2 ⊆ E) ∧ ∑ J ∈ St, gs w J.1 ≤ v ∧
      ∀ I ∈ S, cS l w I.1 I.2 ⊆ E → ∃ J ∈ St, J.1 ≤ I.1 ∧ cS l w I.1 I.2 ⊆ cS l w J.1 J.2 := by
  obtain ⟨St, hSt⟩ : ∃ St, St = S.filter fun J => cS l w J.1 J.2 ⊆ E ∧
      ∀ J' ∈ S, cS l w J'.1 J'.2 ⊆ E → J'.1 < J.1 → ¬ (cS l w J.1 J.2 ⊆ cS l w J'.1 J'.2) := ⟨_, rfl⟩
  have hmem : ∀ J ∈ St, J ∈ S ∧ cS l w J.1 J.2 ⊆ E ∧
      ∀ J' ∈ S, cS l w J'.1 J'.2 ⊆ E → J'.1 < J.1 → ¬ (cS l w J.1 J.2 ⊆ cS l w J'.1 J'.2) := fun J hJ => by
    rw [hSt] at hJ
    exact mem_filter.1 hJ
  refine ⟨St, fun J hJ => (hmem J hJ).1, fun J hJ => (hmem J hJ).2.1, ?_, fun I hI hIE => ?_⟩
  · -- the maximal cells are disjoint
    have hdis : ∀ J ∈ St, ∀ J' ∈ St, J ≠ J' → Disjoint (cS l w J.1 J.2) (cS l w J'.1 J'.2) := by
      have g0 : ∀ J ∈ St, ∀ J' ∈ St, J.1 ≤ J'.1 → J ≠ J' → ∀ x, x ∈ cS l w J.1 J.2 → x ∉ cS l w J'.1 J'.2 := by
        intro J hJ J' hJ' hle hne x hx hx'
        have g1 : gi l w J.1 x = J.2 := hx
        have g2 : gi l w J'.1 x = J'.2 := hx'
        rcases hle.lt_or_eq with h | h
        · exact (hmem J' hJ').2.2 J (hmem J hJ).1 (hmem J hJ).2.1 h (Modes.cell_inter hw h.le g1 g2)
        · rw [← h, g1] at g2
          exact hne (Prod.ext h g2)
      intro J hJ J' hJ' hne
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases le_total J.1 J'.1 with h | h
      · exact g0 J hJ J' hJ' h hne x hx hx'
      · exact g0 J' hJ' J hJ h hne.symm x hx' hx
    have h1 : (mur l w) (⋃ J ∈ St, cS l w J.1 J.2) = ∑ J ∈ St, (mur l w) (cS l w J.1 J.2) :=
      measure_biUnion_finset (fun J hJ J' hJ' hne => hdis J (mem_coe.1 hJ) J' (mem_coe.1 hJ') hne)
        fun J _ => cS_meas l w J.1 J.2
    have h2 : ∑ J ∈ St, (mur l w) (cS l w J.1 J.2) = ENNReal.ofReal (∑ J ∈ St, gs w J.1) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun J _ => (gs_pos hw J.1).le]
      refine sum_congr rfl fun J hJ => ?_
      obtain ⟨c, hc1, hc2⟩ := hS J (hmem J hJ).1
      rw [hc2]
      exact cell_meas hw hc1
    have h3 : (⋃ J ∈ St, cS l w J.1 J.2) ⊆ E := Set.iUnion₂_subset fun J hJ => (hmem J hJ).2.1
    have h4 := (measure_mono h3).trans hE
    rw [h1, h2] at h4
    exact (ENNReal.ofReal_le_ofReal_iff hv).1 h4
  · -- a cell below a maximal cell
    obtain ⟨J, hJ1, hJ2⟩ := (S.filter fun J => cS l w J.1 J.2 ⊆ E ∧ J.1 ≤ I.1 ∧ cS l w I.1 I.2 ⊆ cS l w J.1 J.2).exists_min_image
      (fun J => J.1) ⟨I, mem_filter.2 ⟨hI, hIE, le_refl _, Set.Subset.refl _⟩⟩
    obtain ⟨g1, g2, g3, g4⟩ := mem_filter.1 hJ1
    refine ⟨J, ?_, g3, g4⟩
    rw [hSt]
    refine mem_filter.2 ⟨g1, g2, fun J' hJ' hE' hlt hsub => ?_⟩
    have g5 := hJ2 J' (mem_filter.2 ⟨hJ', hE', hlt.le.trans g3, g4.trans hsub⟩)
    exact absurd hlt (not_lt.2 g5)

end Stop

/-! ### The accuracy logarithms -/

theorem acc_ge {A k : ℝ} (hA : 2 ≤ A) (hk : 1 ≤ k) : ∀ n, k ≤ accuracyTailAccuracy A k n
  | 0 => le_refl k
  | n + 1 => by
    have h1 := accuracy_at_least_one A k hA hk n
    have h2 := accuracy_square_growth A k hA hk n
    have h3 := acc_ge hA hk n
    have h4 : accuracyTailAccuracy A k n ≤ accuracyTailAccuracy A k n ^ 2 := le_self_pow₀ h1 two_ne_zero
    exact h3.trans (h4.trans h2)

/-- A fixed factor is absorbed by half of the exponent as soon as the initial logarithm is large. -/
theorem absorb {A c θ M : ℝ} (hA : 2 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hM : 1 ≤ M) : ∃ K₁ : ℝ, ∀ k, K₁ ≤ k → 1 ≤ k → ∀ j,
    M * Real.exp (-c * accuracyTailAccuracy A k j ^ θ) ≤ Real.exp (-(c / 2) * accuracyTailAccuracy A k j ^ θ) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 / c * Real.log M := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (div_nonneg zero_le_two hc.le) (Real.log_nonneg hM)
  refine ⟨Y ^ θ⁻¹, fun k hk hk1 j => ?_⟩
  have h1 : Y ≤ accuracyTailAccuracy A k j ^ θ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hY0 θ⁻¹) (hk.trans (acc_ge hA hk1 j)) hθ.le
    rwa [Real.rpow_inv_rpow hY0 hθ.ne'] at h2
  obtain ⟨y, hy⟩ : ∃ y, y = accuracyTailAccuracy A k j ^ θ := ⟨_, rfl⟩
  rw [← hy] at h1 ⊢
  have h2 : Real.log M ≤ c / 2 * y := by
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hc.le zero_le_two)
    have h4 : c / 2 * Y = Real.log M := by
      rw [hY, ← mul_assoc, div_mul_div_comm, mul_comm c 2, div_self (mul_ne_zero two_ne_zero hc.ne'), one_mul]
    rwa [h4] at h3
  have h5 : M ≤ Real.exp (c / 2 * y) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hM)]
    exact Real.exp_le_exp.2 h2
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

/-! ### Cells of the final reduction -/

theorem scale_add (L : GridLattice) (n : ℤ) : ∀ m : ℕ, L.scale (n + m) = L.scale n / 2 ^ m
  | 0 => by rw [Nat.cast_zero, add_zero, pow_zero, div_one]
  | m + 1 => by
    have h1 : n + ((m + 1 : ℕ) : ℤ) = n + m + 1 := by push_cast; ring
    rw [h1, L.half_scale, scale_add L n m, pow_succ, div_div]

/-- A cell contained in another one is at least as deep. -/
theorem depth_le {L : GridLattice} {I J : GridCell} (h : cellInterval L I ⊆ cellInterval L J) : J.1 ≤ I.1 := by
  by_contra hlt
  have h1 := L.scale_pos I.1
  have h2 : L.scale I.1 ≤ L.scale J.1 := by
    have h3 := (Set.Ico_subset_Ico_iff (by linarith : cellLeft L I < cellLeft L I + L.scale I.1)).1 h
    linarith [h3.1, h3.2]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, J.1 = I.1 + ((m + 1 : ℕ) : ℤ) := ⟨(J.1 - I.1 - 1).toNat, by
    have h4 : (((J.1 - I.1 - 1).toNat : ℕ) : ℤ) = J.1 - I.1 - 1 := Int.toNat_of_nonneg (by omega)
    push_cast
    omega⟩
  rw [hm, scale_add] at h2
  have h5 : (1 : ℝ) < 2 ^ (m + 1) := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero m)
  exact absurd h2 (not_le.2 (div_lt_self h1 h5))

/-! ### The remaining statement about one attempt -/

/-- **The estimate of one attempt**, for one tuple `(j + 12, u)` of the base expansion (Sections 5-9 on the retained cells).

For all large initial logarithms `k`, all finite trees and all inputs of the final reduction there are the fits `d` of
Section 5 with the slots `slot`, such that the initial levels cost at most `initial |R|`, the terminal residual tends to zero,
and for every root `Q` in the tree and every family `S'` of cells below `Q` one attempt succeeds: outside stopped cells of total
length at most `|Q|/4` the tuple costs at most `D e^{-c k_j^θ} (1 + C_N) |Q|`.  The estimate used for Theorem 1.1 is `ActiveBound`. -/
def AttemptInput (c0 C0 q A c θ D K : ℝ) : Prop :=
  ∀ k : ℝ, K ≤ k → 1 ≤ k → ∃ initial : ℝ, 0 ≤ initial ∧
    ∀ (N : ℕ) (L : GridLattice) (T S : Finset GridCell) (R : GridCell) (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
      GridRootedTree L T R → S ⊆ T → CellDepthRange S N → (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
      (∀ j, AEStronglyMeasurable (f j) volume) → (∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
      ∃ (slot : ℕ → Fin 4) (d : GridCell → ℕ → ℝ → ℂ),
        (∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ))) ∧
        (∀ I ∈ S, ∀ t u, u < t → Integrable (physicalPair (w I) f slot (d I) t u) (volume : Measure (ℝ × ℝ))) ∧
        (∑ t ∈ range 12, ∑ u ∈ range t, tupleCost L S w f slot d t u) ≤ initial * L.scale R.1 ∧
        Filter.Tendsto (fun n => remainderCost L S w f slot d (12 + n)) Filter.atTop (nhds 0) ∧
        ∀ j u : ℕ, u < j + 12 → ∀ Q : GridCell, cellInterval L Q ⊆ cellInterval L R → ∀ S' ⊆ S,
          (∀ I ∈ S', cellInterval L I ⊆ cellInterval L Q) → ∃ St : Finset GridCell,
            (∀ J ∈ St, cellInterval L J ⊆ cellInterval L R ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ L.scale Q.1 / 4 ∧
              ∑ I ∈ S'.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J),
                L.scale I.1 * ‖tupleIntegral L w f slot d I (j + 12) u‖ ≤
                  D * Real.exp (-c * accuracyTailAccuracy A k j ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal) * L.scale Q.1

/-- **The base expansion from the attempts** (Sections 10.1 and 10.4). -/
theorem expansion_of_attempts {c0 C0 q A c θ D K : ℝ} (hA : 2 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hD : 0 ≤ D)
    (H : AttemptInput c0 C0 q A c θ D K) : ∃ K' : ℝ, BaseExpansionEstimate c0 C0 q A (c / 2) θ 1 K' := by
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 (4 / 3 * D) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hMD : 4 / 3 * D ≤ M := by
    rw [hM]
    exact le_max_right _ _
  obtain ⟨K₁, hK₁⟩ := absorb hA hc hθ hM1
  refine ⟨max K K₁, fun k hk hk1 => ?_⟩
  obtain ⟨initial, hi0, hdata⟩ := H k ((le_max_left _ _).trans hk) hk1
  refine ⟨initial, hi0, fun N L T S R w f htree hsub hdr hw hf hn => ?_⟩
  obtain ⟨slot, d, h1, h2, h3, h4, h5⟩ := hdata N L T S R w f htree hsub hdr hw hf hn
  have hCN : 0 ≤ 1 + (localFormConstant c0 C0 q N).toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
  refine ⟨cutoff_data L S w f slot d A (c / 2) θ k initial (localFormConstant c0 C0 q N).toReal (L.scale R.1) h1 h2 h3
    (fun j u hu => ?_) h4⟩
  -- the restarts of one tuple
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-c * accuracyTailAccuracy A k j ^ θ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (Real.exp_pos _).le
  obtain ⟨n₀, hn₀⟩ := hdr
  have h6 := restart_sum (fun J : GridCell => L.scale J.1) (fun J => J.1) (fun I J => cellInterval L I ⊆ cellInterval L J)
    (fun J => cellInterval L J ⊆ cellInterval L R) S (fun I => L.scale I.1 * ‖tupleIntegral L w f slot d I (j + 12) u‖)
    (a := D * X * (1 + (localFormConstant c0 C0 q N).toReal)) (mul_nonneg (mul_nonneg hD hX0) hCN) (fun J => (L.scale_pos J.1).le)
    (fun I => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _)) (Dm := n₀ + N) (fun I hI => (hn₀ I hI).2)
    (fun I J h => depth_le h) (fun Q hQ S' hS' hS'Q => by
      rw [hX]
      exact h5 j u hu Q hQ S' hS' hS'Q) R (Set.Subset.refl _) S (Subset.refl S) fun I hI => htree.2.1 I (hsub hI)
  have h7 : tupleCost L S w f slot d (j + 12) u =
      ∑ I ∈ S, L.scale I.1 * ‖tupleIntegral L w f slot d I (j + 12) u‖ := rfl
  rw [h7]
  refine h6.trans ?_
  have h8 : M * X ≤ Real.exp (-(c / 2) * accuracyTailAccuracy A k j ^ θ) := by
    rw [hX]
    exact hK₁ k ((le_max_right _ _).trans hk) hk1 j
  have h9 : 4 / 3 * D * X ≤ Real.exp (-(c / 2) * accuracyTailAccuracy A k j ^ θ) :=
    (mul_le_mul_of_nonneg_right hMD hX0).trans h8
  have h10 : 4 / 3 * (D * X * (1 + (localFormConstant c0 C0 q N).toReal)) * L.scale R.1 =
      4 / 3 * D * X * (1 + (localFormConstant c0 C0 q N).toReal) * L.scale R.1 := by ring
  show 4 / 3 * (D * X * (1 + (localFormConstant c0 C0 q N).toReal)) * L.scale R.1 ≤ _
  rw [h10]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hCN) (L.scale_pos R.1).le

/-- **The remaining obligation from the estimates of the single attempts.** -/
theorem remaining_of_attempts (H : LengSahSawhney → ∃ q A c θ D K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧ 0 < θ ∧ 0 ≤ D ∧
    AttemptInput (1 / 6) Native.kernelRegularityConstant q A c θ D K) : Remaining := by
  intro hL
  obtain ⟨q, A, c, θ, D, K, hq, hq3, hA, hc, hθ, hD, hatt⟩ := H hL
  obtain ⟨K', hK'⟩ := expansion_of_attempts hA hc hθ hD hatt
  exact ⟨q, A, c / 2, θ, 1, K', hq, hq3, hA, half_pos hc, hθ, zero_lt_one, hK'⟩

/-- **Theorem 1.1, conditional** on Theorem 4.7 and on the estimates of the single attempts. -/
theorem theorem_1_1_of_attempts (hLSS : LengSahSawhney) (H : LengSahSawhney → ∃ q A c θ D K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧
    0 < θ ∧ 0 ≤ D ∧ AttemptInput (1 / 6) Native.kernelRegularityConstant q A c θ D K) : TrilinearHilbertBound :=
  theorem_1_1 hLSS (remaining_of_attempts H)

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Section 10: the cells of the final reduction as words and grid cells

The final reduction (`GridCell`, a pair of a depth and an index) and Sections 5-9 (words `List Bool` below a root `[a, a + r)`, and
the grid cells `gi`) use different descriptions of the same dyadic intervals.  This part joins them.

* `dw`, `wo` — depth and word of a cell `I` below a cell `V`; `ca_wo`, `cr_wo`, `iv_wo` — left endpoint, length and interval agree;
* `wo_uniq`, `wo_app`, `cell_of` — a word determines the cell; words compose; every word occurs;
* `wT`, `wT_parent` — the words of a rooted tree are closed under passing to the parent;
* `nrm_local`, `nw_local`, `root_mem` — the normalized norms agree;
* `NS`, `JS`, `sum_cells`, **`cells_of`**, `inRoot_of` — a finite family of cells below `V` is a family `Cells` of grid cells;
* `DK`, `krS`, `krS_SK`, `krS_adm` — the kernels.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open MeanZero (SK Cells InRoot wd wd_length lIdx lIdx_wd wd_lIdx cr_gs ca_idx cc_iff cc_sub_root gs gs_pos gi gi_iff Ro root_index
  SK_of_admissible D8 dirs Basic ca_app cr_app cc_app)
open VonNeumann (nrm Admissible dir Dxx Dtt)
open Decomposition (ν0)
open LocalFit (ca cr cr_pos CC nw cc_child)
open scoped Classical ENNReal

noncomputable section

/-! ### Depths, indices and words -/

/-- The depth of `I` below `V`. -/
def dw (V I : GridCell) : ℕ := (I.1 - V.1).toNat

/-- The word of the cell `I` below the cell `V`. -/
def wo (L : GridLattice) (V I : GridCell) : List Bool :=
  wd (dw V I) (gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I))

variable {L : GridLattice} {V I : GridCell}

theorem dw_add (h : V.1 ≤ I.1) : V.1 + ((dw V I : ℕ) : ℤ) = I.1 := by
  have h1 : ((dw V I : ℕ) : ℤ) = I.1 - V.1 := Int.toNat_of_nonneg (sub_nonneg.2 h)
  rw [h1]
  ring

theorem wo_length (L : GridLattice) (V I : GridCell) : (wo L V I).length = dw V I := wd_length _ _

theorem scale_gs (L : GridLattice) (h : V.1 ≤ I.1) : gs (L.scale V.1) (dw V I) = L.scale I.1 := by
  have h2 := scale_add L V.1 (dw V I)
  rw [dw_add h] at h2
  exact h2.symm

theorem gs_inj {r : ℝ} (hr : 0 < r) {m n : ℕ} (h : gs r m = gs r n) : m = n := by
  have key : ∀ {a b : ℕ}, a < b → gs r b < gs r a := by
    intro a b hab
    exact div_lt_div_of_pos_left hr (pow_pos two_pos a) (pow_lt_pow_right₀ one_lt_two hab)
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd h (key h1).ne'
  · exact h1
  · exact absurd h (key h1).ne

/-- The left endpoint of `V` on every finer grid. -/
theorem offset_down (L : GridLattice) (V : GridCell) : ∀ d : ℕ, ∃ z : ℤ,
    cellLeft L V = L.offset (V.1 + (d : ℤ)) + (z : ℝ) * L.scale (V.1 + (d : ℤ))
  | 0 => ⟨V.2, by
    rw [Nat.cast_zero, add_zero]
    rfl⟩
  | d + 1 => by
    obtain ⟨z, hz⟩ := offset_down L V d
    obtain ⟨k, hk⟩ := L.nested_boundary (V.1 + (d : ℤ))
    have h1 : V.1 + ((d + 1 : ℕ) : ℤ) = V.1 + (d : ℤ) + 1 := by
      push_cast
      ring
    have h2 : L.scale (V.1 + (d : ℤ)) = 2 * L.scale (V.1 + (d : ℤ) + 1) := by
      rw [L.half_scale]
      ring
    refine ⟨k + 2 * z, ?_⟩
    rw [h1, hz, hk, h2]
    push_cast
    ring

/-- The index of the cell. -/
theorem left_index (L : GridLattice) (h : V.1 ≤ I.1) : cellLeft L I = cellLeft L V +
    (gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I) : ℝ) * L.scale I.1 := by
  obtain ⟨z, hz⟩ := offset_down L V (dw V I)
  rw [dw_add h] at hz
  have h2 : cellLeft L I = cellLeft L V + ((I.2 - z : ℤ) : ℝ) * L.scale I.1 := by
    rw [hz]
    show L.offset I.1 + (I.2 : ℝ) * L.scale I.1 = _
    push_cast
    ring
  have h4 := L.scale_pos I.1
  have h3 : gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I) = I.2 - z := by
    rw [gi_iff (L.scale_pos V.1), scale_gs L h]
    exact ⟨h2.symm.le, by linarith⟩
  rw [h3]
  exact h2

theorem left_mem_iv (L : GridLattice) (I : GridCell) : cellLeft L I ∈ cellInterval L I :=
  ⟨le_refl _, by linarith [L.scale_pos I.1]⟩

theorem index_range (h : cellInterval L I ⊆ cellInterval L V) :
    0 ≤ gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I) ∧
      gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I) < 2 ^ dw V I := by
  have h1 : cellLeft L I ∈ Ro (cellLeft L V) (L.scale V.1) := h (left_mem_iv L I)
  exact Finset.mem_Ico.1 (root_index (L.scale_pos V.1) (dw V I) h1)

theorem cr_wo (h : cellInterval L I ⊆ cellInterval L V) : cr (L.scale V.1) (wo L V I) = L.scale I.1 := by
  rw [cr_gs, wo_length, scale_gs L (depth_le h)]

theorem ca_wo (h : cellInterval L I ⊆ cellInterval L V) : ca (cellLeft L V) (L.scale V.1) (wo L V I) = cellLeft L I := by
  obtain ⟨h1, h2⟩ := index_range h
  have h3 : lIdx (wo L V I) = gi (cellLeft L V) (L.scale V.1) (dw V I) (cellLeft L I) := lIdx_wd (dw V I) h1 h2
  rw [ca_idx, wo_length, scale_gs L (depth_le h), h3]
  exact (left_index L (depth_le h)).symm

theorem iv_wo (h : cellInterval L I ⊆ cellInterval L V) : CC (cellLeft L V) (L.scale V.1) (wo L V I) = cellInterval L I := by
  unfold LocalFit.CC cellInterval
  rw [ca_wo h, cr_wo h]

/-- **A word determines the cell.** -/
theorem wo_uniq {u : List Bool} (h1 : ca (cellLeft L V) (L.scale V.1) u = cellLeft L I)
    (h2 : cr (L.scale V.1) u = L.scale I.1) : cellInterval L I ⊆ cellInterval L V ∧ wo L V I = u := by
  have hr := L.scale_pos V.1
  have e : CC (cellLeft L V) (L.scale V.1) u = cellInterval L I := by
    unfold LocalFit.CC cellInterval
    rw [h1, h2]
  have h3 : cellInterval L I ⊆ cellInterval L V := by
    rw [← e]
    exact cc_sub_root hr u
  have h4 : u.length = dw V I := by
    refine gs_inj hr ?_
    rw [← cr_gs, h2, scale_gs L (depth_le h3)]
  have h5 : gi (cellLeft L V) (L.scale V.1) u.length (cellLeft L I) = lIdx u := by
    refine (cc_iff hr u _).1 ?_
    rw [e]
    exact left_mem_iv L I
  refine ⟨h3, ?_⟩
  unfold wo
  rw [← h4, h5]
  exact wd_lIdx u

/-- **Words compose.** -/
theorem wo_app {R : GridCell} (hV : cellInterval L V ⊆ cellInterval L R) (hI : cellInterval L I ⊆ cellInterval L V) :
    wo L R I = wo L V I ++ wo L R V := by
  refine (wo_uniq ?_ ?_).2
  · rw [← ca_app, ca_wo hV, cr_wo hV, ca_wo hI]
  · rw [← cr_app, cr_wo hV, cr_wo hI]

/-- **Every word is the word of a cell.** -/
theorem cell_of (L : GridLattice) (V : GridCell) (u : List Bool) :
    ∃ J : GridCell, cellInterval L J ⊆ cellInterval L V ∧ wo L V J = u := by
  obtain ⟨z, hz⟩ := offset_down L V u.length
  have h1 : cr (L.scale V.1) u = L.scale (V.1 + (u.length : ℤ)) := by
    rw [cr_gs, scale_add]
    rfl
  refine ⟨(V.1 + (u.length : ℤ), lIdx u + z), wo_uniq ?_ h1⟩
  show ca (cellLeft L V) (L.scale V.1) u =
    L.offset (V.1 + (u.length : ℤ)) + ((lIdx u + z : ℤ) : ℝ) * L.scale (V.1 + (u.length : ℤ))
  rw [ca_idx, ← cr_gs, h1, hz]
  push_cast
  ring

theorem wo_self (L : GridLattice) (V : GridCell) : wo L V V = [] := by
  refine (wo_uniq (u := []) rfl ?_).2
  rw [cr_gs]
  show L.scale V.1 / 2 ^ 0 = L.scale V.1
  rw [pow_zero, div_one]

/-- Two cells with the same word agree. -/
theorem wo_inj {J : GridCell} (hI : cellInterval L I ⊆ cellInterval L V) (hJ : cellInterval L J ⊆ cellInterval L V)
    (h : wo L V I = wo L V J) : I = J := by
  have h1 : dw V I = dw V J := by rw [← wo_length L V I, ← wo_length L V J, h]
  have h2 : I.1 = J.1 := by rw [← dw_add (depth_le hI), ← dw_add (depth_le hJ), h1]
  have h3 : cellLeft L I = cellLeft L J := by rw [← ca_wo hI, ← ca_wo hJ, h]
  have h4 : L.offset I.1 + (I.2 : ℝ) * L.scale I.1 = L.offset J.1 + (J.2 : ℝ) * L.scale J.1 := h3
  rw [h2] at h4
  have h5 : (I.2 : ℝ) = J.2 := mul_right_cancel₀ (L.scale_pos J.1).ne' (add_left_cancel h4)
  exact Prod.ext h2 (Int.cast_injective h5)

/-! ### The words of a tree -/

/-- The words of the cells of a family. -/
def wT (L : GridLattice) (T : Finset GridCell) (V : GridCell) : Set (List Bool) := {u | ∃ I ∈ T, wo L V I = u}

theorem wT_mem {T : Finset GridCell} (h : I ∈ T) : wo L V I ∈ wT L T V := ⟨I, h, rfl⟩

/-- **The words of a rooted tree are closed under passing to the parent.** -/
theorem wT_parent {T : Finset GridCell} (hT : GridRootedTree L T V) {b : Bool} {u : List Bool} (h : b :: u ∈ wT L T V) :
    u ∈ wT L T V := by
  obtain ⟨I, hI, e⟩ := h
  obtain ⟨J, hJ, eJ⟩ := cell_of L V u
  refine ⟨J, hT.2.2 I hI J ?_ hJ, eJ⟩
  rw [← iv_wo (hT.2.1 I hI), ← iv_wo hJ, e, eJ]
  exact cc_child (L.scale_pos V.1) b u

/-! ### Normalized norms -/

/-- The normalized measure of an interval. -/
theorem map_unit (A : ℝ) {s : ℝ} (hs : 0 < s) : Measure.map (fun y => A + s * y) ν0 =
    (ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).restrict (Set.Ico A (A + s)) := by
  have mφ : Measurable fun y : ℝ => A + s * y := measurable_const.add (measurable_const.mul measurable_id)
  refine Measure.ext fun E hE => ?_
  have h1 : (fun y : ℝ => A + s * y) ⁻¹' E ∩ Set.Ico 0 1 = (fun y : ℝ => A + s * y) ⁻¹' (E ∩ Set.Ico A (A + s)) := by
    ext y
    constructor
    · rintro ⟨g1, g2, g3⟩
      have g4 := mul_nonneg hs.le g2
      have g5 := mul_lt_mul_of_pos_left g3 hs
      exact ⟨g1, by linarith, by linarith⟩
    · rintro ⟨g1, g2, g3⟩
      have g4 : 0 ≤ s * y := by linarith
      have g5 : s * y < s * 1 := by linarith
      exact ⟨g1, nonneg_of_mul_nonneg_right g4 hs, lt_of_mul_lt_mul_left g5 hs.le⟩
  have h2 : ∀ F : Set ℝ, (volume : Measure ℝ) ((fun y : ℝ => A + s * y) ⁻¹' F) = (ENNReal.ofReal s)⁻¹ * volume F := by
    intro F
    have g1 := Real.volume_preimage_mul_left hs.ne' ((fun y : ℝ => A + y) ⁻¹' F)
    rw [measure_preimage_add (volume : Measure ℝ) A F, abs_of_pos (inv_pos.2 hs), ENNReal.ofReal_inv_of_pos hs] at g1
    exact g1
  rw [Measure.map_apply mφ hE, Measure.restrict_apply (mφ hE), h1, h2, Measure.smul_apply, Measure.restrict_apply hE,
    smul_eq_mul]

theorem nrm_local (A : ℝ) {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (mf : Measurable f) (p : ℝ≥0∞) : eLpNorm (nrm A s f) p ν0 =
    eLpNorm f p ((ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).restrict (Set.Ico A (A + s))) := by
  have mφ : Measurable fun y : ℝ => A + s * y := measurable_const.add (measurable_const.mul measurable_id)
  rw [← map_unit A hs]
  exact (eLpNorm_map_measure (g := f) (f := fun y : ℝ => A + s * y) (μ := ν0) mf.aestronglyMeasurable mφ.aemeasurable).symm

/-- **The normalized norm on a cell**, by words and in the final reduction. -/
theorem nw_local (h : cellInterval L I ⊆ cellInterval L V) {f : ℝ → ℂ} (mf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (nw (cellLeft L V) (L.scale V.1) (wo L V I) f) p ν0 = cellNorm L I p f := by
  show eLpNorm (nrm (ca (cellLeft L V) (L.scale V.1) (wo L V I)) (cr (L.scale V.1) (wo L V I)) f) p ν0 = _
  rw [ca_wo h, cr_wo h]
  exact nrm_local _ (L.scale_pos I.1) mf p

theorem local_congr (L : GridLattice) (I : GridCell) (p : ℝ≥0∞) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    cellNorm L I p f = cellNorm L I p g := by
  have h1 : f =ᵐ[Native.cellMeasure L I] g := Native.cell_congr_ae L I f g h
  exact eLpNorm_congr_ae h1

/-- Square integrability on an interval, from the normalized norm. -/
theorem root_mem {q : ℝ} (hq : 2 < q) {f : ℝ → ℂ} (mf : Measurable f)
    (h : cellNorm L V (ENNReal.ofReal q) f ≤ 1) :
    MemLp f 2 ((volume : Measure ℝ).restrict (Ro (cellLeft L V) (L.scale V.1))) := by
  have hs := L.scale_pos V.1
  have h1 : eLpNorm (nrm (cellLeft L V) (L.scale V.1) f) (ENNReal.ofReal q) ν0 ≤ 1 :=
    (nrm_local _ hs mf _).le.trans h
  have h2 := LocalFit.two_of_q hq h1
  rw [nrm_local _ hs mf 2] at h2
  have h3 : MemLp f 2 ((ENNReal.ofReal (L.scale V.1))⁻¹ •
      (volume : Measure ℝ).restrict (Set.Ico (cellLeft L V) (cellLeft L V + L.scale V.1))) :=
    memLp_iff.2 (h2.trans_lt ENNReal.one_lt_top)
  refine MemLp.of_measure_le_smul (c := ENNReal.ofReal (L.scale V.1)) ENNReal.ofReal_ne_top (le_of_eq ?_) h3
  rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_smul]

/-! ### Finite families of cells -/

/-- The depths of a family. -/
def NS (S : Finset GridCell) : Finset ℤ := S.image Prod.fst

/-- The indices at a depth. -/
def JS (S : Finset GridCell) (n : ℤ) : Finset ℤ := (S.filter fun I => I.1 = n).image Prod.snd

theorem mem_JS {S : Finset GridCell} {n k : ℤ} : k ∈ JS S n ↔ (n, k) ∈ S := by
  unfold JS
  constructor
  · intro h
    obtain ⟨I, hI, e⟩ := mem_image.1 h
    obtain ⟨h1, h2⟩ := mem_filter.1 hI
    have h3 : I = (n, k) := Prod.ext h2 e
    rwa [← h3]
  · intro h
    exact mem_image.2 ⟨(n, k), mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem mem_NS {S : Finset GridCell} (h : I ∈ S) : I.1 ∈ NS S := mem_image_of_mem _ h

/-- **A sum over cells, by depths.** -/
theorem sum_cells (S : Finset GridCell) (f : ℤ → ℤ → ℝ) : ∑ I ∈ S, f I.1 I.2 = ∑ n ∈ NS S, ∑ k ∈ JS S n, f n k := by
  have h1 : ∑ n ∈ NS S, ∑ I ∈ S.filter (fun I => I.1 = n), f I.1 I.2 = ∑ I ∈ S, f I.1 I.2 :=
    sum_fiberwise_of_maps_to (fun I hI => mem_NS hI) fun I => f I.1 I.2
  rw [← h1]
  refine sum_congr rfl fun n _ => ?_
  unfold JS
  rw [sum_image]
  · refine sum_congr rfl fun I hI => ?_
    rw [(mem_filter.1 hI).2]
  · intro I hI J hJ h
    have g1 : I.1 = n := (mem_filter.1 (mem_coe.1 hI)).2
    have g2 : J.1 = n := (mem_filter.1 (mem_coe.1 hJ)).2
    exact Prod.ext (g1.trans g2.symm) h

/-- Cells of the same depth are disjoint. -/
theorem iv_disj (L : GridLattice) (n : ℤ) {k k' : ℤ} (h : k ≠ k') :
    Disjoint (Set.Ioo (cellLeft L (n, k)) (cellLeft L (n, k) + L.scale n))
      (Set.Ioo (cellLeft L (n, k')) (cellLeft L (n, k') + L.scale n)) := by
  have hs := L.scale_pos n
  have key : ∀ {i j : ℤ}, i < j → cellLeft L (n, i) + L.scale n ≤ cellLeft L (n, j) := by
    intro i j hij
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [add_mul, one_mul] at h2
    show L.offset n + (i : ℝ) * L.scale n + L.scale n ≤ L.offset n + (j : ℝ) * L.scale n
    linarith
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact absurd (hx.2.trans_le (key h1)) (not_lt.2 hx'.1.le)
  · exact absurd (hx'.2.trans_le (key h1)) (not_lt.2 hx.1.le)

/-- The left endpoints. -/
def aS (L : GridLattice) (n k : ℤ) : ℝ := cellLeft L (n, k)

/-- The depths below `V`. -/
def dS (V : GridCell) (n : ℤ) : ℕ := (n - V.1).toNat

/-- The indices below `V`. -/
def mS (L : GridLattice) (V : GridCell) (n k : ℤ) : ℤ := gi (cellLeft L V) (L.scale V.1) (dS V n) (cellLeft L (n, k))

theorem wd_S (L : GridLattice) (V : GridCell) (n k : ℤ) : wd (dS V n) (mS L V n k) = wo L V (n, k) := rfl

/-- **Cells of the final reduction are grid cells.** -/
theorem cells_of {S : Finset GridCell} (h : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L V) :
    Cells (cellLeft L V) (L.scale V.1) (NS S) (JS S) L.scale (aS L) (dS V) (mS L V) := by
  have hdep : ∀ n ∈ NS S, V.1 ≤ n := by
    intro n hn
    obtain ⟨I, hI, e⟩ := mem_image.1 hn
    rw [← e]
    exact depth_le (h I hI)
  have hsz : ∀ n ∈ NS S, L.scale n = gs (L.scale V.1) (dS V n) := fun n hn =>
    (scale_gs (V := V) (I := (n, 0)) L (hdep n hn)).symm
  refine ⟨hsz, fun n hn k _ => ?_, fun n hn n' hn' e => ?_, fun n k k' hk => iv_disj L n hk⟩
  · rw [← hsz n hn]
    exact left_index (V := V) (I := (n, k)) L (hdep n hn)
  · have h1 : (((n - V.1).toNat : ℕ) : ℤ) = n - V.1 := Int.toNat_of_nonneg (sub_nonneg.2 (hdep n hn))
    have h2 : (((n' - V.1).toNat : ℕ) : ℤ) = n' - V.1 := Int.toNat_of_nonneg (sub_nonneg.2 (hdep n' hn'))
    have h3 : (n - V.1).toNat = (n' - V.1).toNat := e
    rw [h3] at h1
    linarith

theorem inRoot_of {S : Finset GridCell} (h : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L V) :
    InRoot (NS S) (JS S) (dS V) (mS L V) := fun n _ k hk => index_range (V := V) (I := (n, k)) (h _ (mem_JS.1 hk))

theorem half_le (L : GridLattice) (n : ℤ) : L.scale (n + 1) ≤ L.scale n / 2 := (L.half_scale n).le

/-! ### Kernels -/

/-- A common constant for the two kernel classes of Sections 4 and 5. -/
def DK (C0 : ℝ) : ℝ := max (max (D8 C0) (kernelBound C0)) 1

theorem DK_one (C0 : ℝ) : 1 ≤ DK C0 := le_max_right _ _

theorem SK_mono {a r c D D' : ℝ} {w : ℝ → ℝ → ℂ} (hr : 0 < r) (hD : D ≤ D') (h : SK a r c D w) : SK a r c D' w where
  smooth := h.smooth
  supp := h.supp
  marg := h.marg
  bd := fun l h1 h2 p => (h.bd l h1 h2 p).trans (mul_le_mul_of_nonneg_right hD (pow_nonneg (inv_nonneg.2 hr.le) _))

theorem adm_mono {a r D D' : ℝ} {w : ℝ → ℝ → ℂ} (hD : D ≤ D') (h : Admissible a r D w) : Admissible a r D' w where
  smooth := h.smooth
  supp := h.supp
  b0 := fun p => (h.b0 p).trans hD
  bx := fun p => (h.bx p).trans hD
  bt := fun p => (h.bt p).trans hD
  bxt := fun p => (h.bxt p).trans hD

theorem dir_none (v : ℝ × ℝ) : dir v (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
  funext p
  have h : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) p = 0 := fderiv_const_apply 0
  show fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) p v = 0
  rw [h]
  rfl

theorem dirs_none : ∀ l : List (ℝ × ℝ), dirs l (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0
  | [] => rfl
  | v :: l => by
    show dir v (dirs l fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0
    rw [dirs_none l, dir_none]

/-- The zero kernel. -/
theorem SK_none (a : ℝ) {r c D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) : SK a r c D fun _ _ => 0 where
  smooth := fun _ => contDiff_const
  supp := fun _ _ h => absurd rfl h
  marg := fun _ _ => integral_zero _ _
  bd := fun l _ _ p => by
    have h : dirs l (fun _ : ℝ × ℝ => (0 : ℂ)) p = 0 := congrFun (dirs_none l) p
    show ‖dirs l (fun _ : ℝ × ℝ => (0 : ℂ)) p‖ ≤ _
    rw [h, norm_zero]
    exact mul_nonneg hD (pow_nonneg (inv_nonneg.2 hr.le) _)

theorem adm_none (a r : ℝ) {D : ℝ} (hD : 0 ≤ D) : Admissible a r D fun _ _ => 0 := by
  have hx : Dxx (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
    show dir (1, 0) (dir (1, 0) fun _ : ℝ × ℝ => (0 : ℂ)) = _
    rw [dir_none, dir_none]
  have ht : Dtt (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
    show dir (0, 1) (dir (0, 1) fun _ : ℝ × ℝ => (0 : ℂ)) = _
    rw [dir_none, dir_none]
  refine ⟨contDiff_const, fun _ _ h => absurd rfl h, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · show ‖(0 : ℂ)‖ ≤ D
    rw [norm_zero]
    exact hD
  · show r ^ 2 * ‖Dxx (fun _ : ℝ × ℝ => (0 : ℂ)) p‖ ≤ D
    rw [hx, norm_zero, mul_zero]
    exact hD
  · show r ^ 2 * ‖Dtt (fun _ : ℝ × ℝ => (0 : ℂ)) p‖ ≤ D
    rw [ht, norm_zero, mul_zero]
    exact hD
  · show r ^ 4 * ‖Dtt (Dxx fun _ : ℝ × ℝ => (0 : ℂ)) p‖ ≤ D
    rw [hx, ht, norm_zero, mul_zero]
    exact hD

/-- The kernels of a family, extended by zero. -/
def krS (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ) (n k : ℤ) : ℝ → ℝ → ℂ :=
  if (n, k) ∈ S then w (n, k) else fun _ _ => 0

theorem krS_mem {S : Finset GridCell} (w : GridCell → ℝ → ℝ → ℂ) (h : I ∈ S) : krS S w I.1 I.2 = w I := by
  have h1 : (I.1, I.2) ∈ S := h
  exact if_pos h1

variable {S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {c0 C0 : ℝ}

theorem SK_cell (hC : 1 ≤ C0) (h : AdmissibleKernel L I c0 C0 (w I)) : SK (cellLeft L I) (L.scale I.1) c0 (DK C0) (w I) :=
  SK_mono (L.scale_pos I.1) ((le_max_left _ _).trans (le_max_left _ _)) (SK_of_admissible hC h)

theorem adm_cell (hc0 : 0 < c0) (hC : 1 ≤ C0) (h : AdmissibleKernel L I c0 C0 (w I)) :
    Admissible (cellLeft L I) (L.scale I.1) (DK C0) (w I) :=
  adm_mono ((le_max_right _ _).trans (le_max_left _ _)) (admissible_of_gridCell hc0 hC h)

theorem krS_SK (hC : 1 ≤ C0) (h : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (n k : ℤ) :
    SK (aS L n k) (L.scale n) c0 (DK C0) (krS S w n k) := by
  by_cases hk : (n, k) ∈ S
  · have e : krS S w n k = w (n, k) := if_pos hk
    rw [e]
    exact SK_cell hC (h _ hk)
  · have e : krS S w n k = fun _ _ => 0 := if_neg hk
    rw [e]
    exact SK_none _ (L.scale_pos n) (zero_le_one.trans (DK_one C0))

theorem krS_adm (hc0 : 0 < c0) (hC : 1 ≤ C0) (h : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (n k : ℤ) :
    Admissible (aS L n k) (L.scale n) (DK C0) (krS S w n k) := by
  by_cases hk : (n, k) ∈ S
  · have e : krS S w n k = w (n, k) := if_pos hk
    rw [e]
    exact adm_cell hc0 hC (h _ hk)
  · have e : krS S w n k = fun _ _ => 0 := if_neg hk
    rw [e]
    exact adm_none _ _ (zero_le_one.trans (DK_one C0))

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Section 10.4: the base expansion from the active estimate of 10.3

The last display of Section 10.3 bounds, on every segment and for every pattern, the active sum
`∑ |I| min{η, |H_I(z)|}`.  This part proves everything around it:

* `SegSet` — the data of one segment, as produced by Propositions 5.6 and 5.8;  `actF` — the three active patterns;
* `ActiveInput`, `ActiveBound` — the estimate of 10.3 for **one attempt**.  These are statements; the proofs are in `Section10/Parameters.lean`.  The
  exponents `C, c₁, e` of Section 5 are given before `q` is chosen, as in 10.3;
* `active_sum` — the restarts of 10.1 on one segment;
* `seg_bound`, `tuple_sum` — one tuple on a segment and on the root (the segments have total length at most `21 |R|`);
* `poly_exp`, `err_total`, `acc_kk` — the numerical errors, and the comparison of the accuracy logarithms;
* `rem_lim`, `cutoff_split` — the terminal residual tends to zero; the expansion at a finite cutoff;
* **`expansion_of_active`** — the base expansion `BaseExpansionEstimate`, with the leading levels bounded by `lead_levels`;
* **`remaining_of_active`**, `theorem_1_1_of_active` — conditional on Theorem 4.7 and on `ActiveBound`.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open MeanZero (SK Cells InRoot wd dlL rol LevF lvv Ro ca_app cr_app cc_app cc_suffix)
open VonNeumann (nrm Admissible T16 hm)
open Decomposition (ν0)
open LocalFit (FF Opp ca cr cr_pos CC nw cf phys Levels tup inc Rem Pairs slotOf kk kk_ge kk_mono kk_succ)
open Bands (SegD SegOK Bar Yt)
open scoped Classical ENNReal

noncomputable section

/-! ### The estimate of 10.3 -/

/-- The pair smallness `η = e^{-X^{θ₁}}` of Section 5 at the accuracy logarithm `X`. -/
def eta (C : ℕ) (X : ℝ) : ℝ := Real.exp (-(X ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))

theorem eta_nonneg (C : ℕ) (X : ℝ) : 0 ≤ eta C X := (Real.exp_pos _).le

/-- **The data of one segment** with root cell `V`: the base lists with `D_base = e^Λ`, the four arguments and their pair
estimates, and a finite family `S` of active cells within `N` depths, with admissible kernels. -/
structure SegSet (c0 C0 q : ℝ) (g K N : ℕ) (Λ η : ℝ) (L : GridLattice) (V : GridCell) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (Y : Fin 4 → List Bool → ℝ → ℂ)
    (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ)) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) : Prop where
  data : SegD g ⌊Real.exp Λ⌋₊ ⌊Real.exp Λ⌋₊ ⌊Real.exp Λ⌋₊ K (Real.exp K) (Real.exp K) (cellLeft L V) (L.scale V.1) G M M'
    L₂ L₃ f
  parent : ∀ (b : Bool) (u : List Bool), b :: u ∈ G → u ∈ G
  norms : ∀ i, ∀ u ∈ G, eLpNorm (nw (cellLeft L V) (L.scale V.1) u (f i)) (ENNReal.ofReal q) ν0 ≤ 1
  args : ∀ u ∈ G, ∀ y ∈ CC (cellLeft L V) (L.scale V.1) u,
    Y 0 u y = Bar G (cellLeft L V) (L.scale V.1) (f 0) (M 0) (M' 0) u y ∧
    Y 1 u y = Bar G (cellLeft L V) (L.scale V.1) (f 1) (M 1) (M' 1) u y ∧
    Y 2 u y = dlL (cellLeft L V) (L.scale V.1) (f 2) L₂ K u y -
      phys (M' 2 u) (cf (cellLeft L V) (L.scale V.1) (f 2) u (M' 2 u)) y ∧
    Y 3 u y = dlL (cellLeft L V) (L.scale V.1) (f 3) L₃ K u y -
      phys (M' 3 u) (cf (cellLeft L V) (L.scale V.1) (f 3) u (M' 3 u)) y
  pair : ∀ u ∈ G, ∀ {ker : ℝ → ℝ → ℂ} {g₁ g₂ : ℝ → ℂ},
    Opp (ca (cellLeft L V) (L.scale V.1) u) (cr (L.scale V.1) u) (DK C0) ker g₁ g₂ →
    ∀ (τ : Equiv.Perm (Fin 4)) (i j : Fin 4), i ≠ j → ‖FF (cr (L.scale V.1) u) ker τ (Y i u) (Y j u) g₁ g₂‖ ≤ η
  below : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L V
  word : ∀ I ∈ S, wo L V I ∈ G
  depths : CellDepthRange S N
  adm : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)
  mult : ∀ x ∈ cellInterval L V, ((S.filter fun I => x ∈ cellInterval L I).card : ℝ) ≤ Real.exp (4 * Λ)

/-- The form of an active pattern on the cell `I`: all four arguments basic, or one of the two high ones rolling. -/
def actF (L : GridLattice) (V : GridCell) (w : GridCell → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ)
    (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ)) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ)
    (p : Fin 3) (I : GridCell) : ℂ :=
  FF (L.scale I.1) (w I) σ (Bar G (cellLeft L V) (L.scale V.1) (f 0) (M 0) (M' 0) (wo L V I))
    (Bar G (cellLeft L V) (L.scale V.1) (f 1) (M 1) (M' 1) (wo L V I))
    ((![Bar G (cellLeft L V) (L.scale V.1) (f 2) (M 2) (M' 2) (wo L V I), rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K (wo L V I),
      Bar G (cellLeft L V) (L.scale V.1) (f 2) (M 2) (M' 2) (wo L V I)] : Fin 3 → ℝ → ℂ) p)
    ((![Bar G (cellLeft L V) (L.scale V.1) (f 3) (M 3) (M' 3) (wo L V I),
      Bar G (cellLeft L V) (L.scale V.1) (f 3) (M 3) (M' 3) (wo L V I),
      rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K (wo L V I)] : Fin 3 → ℝ → ℂ) p)

/-- **The estimate of 10.3 for one attempt.**  For all large accuracy logarithms `X` and all delays `K` polynomial in `X`, on every
segment, for every pattern and every root `Q` of an attempt: outside stopped cells of total length at most `|Q|/4` the active sum
is at most `D e^{-c X^θ} (1 + C_N) |Q|`.  It is proved in `Section10/Parameters.lean`. -/
def ActiveInput (c0 C0 q : ℝ) (g C c₁ e : ℕ) (c θ D X₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → 1 ≤ X → ∀ K : ℕ, X ^ (3 * C + 2) ≤ K → (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e →
    ∀ (N : ℕ) (L : GridLattice) (V : GridCell) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4))
      (f : Fin 4 → ℝ → ℂ) (Y : Fin 4 → List Bool → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
      (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)),
      SegSet c0 C0 q g K N ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) L V S w σ f Y G M M' L₂ L₃ →
      ∀ (p : Fin 3) (Q : GridCell), cellInterval L Q ⊆ cellInterval L V → ∀ S' ⊆ S,
        (∀ I ∈ S', cellInterval L I ⊆ cellInterval L Q) → ∃ St : Finset GridCell,
          (∀ J ∈ St, cellInterval L J ⊆ cellInterval L V ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ L.scale Q.1 / 4 ∧
            ∑ I ∈ S'.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J),
              L.scale I.1 * min (16 * eta C X) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ ≤
                D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal) * L.scale Q.1

/-- **The remaining obligation**, in the order of 10.3: the exponents of Section 5 are given, then `q ∈ (2, 3)` and the constants
are chosen.  It follows from `ActiveBound`. -/
def ActiveBound : Prop := ∀ C c₁ e : ℕ, 1 ≤ C → ∃ q c θ D X₀ : ℝ, 2 < q ∧ q < 3 ∧ 0 < c ∧ 0 < θ ∧ 0 ≤ D ∧
  ActiveInput (1 / 6) Native.kernelRegularityConstant q 5 C c₁ e c θ D X₀

/-! ### The restarts on one segment -/

section Segment

variable {c0 C0 q c θ D X₀ X : ℝ} {g C c₁ e K N : ℕ} {L : GridLattice}

/-- **All attempts on a segment** (Section 10.1). -/
theorem active_sum (H : ActiveInput c0 C0 q g C c₁ e c θ D X₀) (hD : 0 ≤ D) (hX : X₀ ≤ X) (hX1 : 1 ≤ X)
    (hK1 : X ^ (3 * C + 2) ≤ K) (hK2 : (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e) {V : GridCell} {S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ}
    {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}
    (hs : SegSet c0 C0 q g K N ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) L V S w σ f Y G M M' L₂ L₃) (p : Fin 3) :
    ∑ I ∈ S, L.scale I.1 * min (16 * eta C X) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ ≤
      4 / 3 * (D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal)) * L.scale V.1 := by
  obtain ⟨n₀, hn₀⟩ := hs.depths
  have hCN : 0 ≤ 1 + (localFormConstant c0 C0 q N).toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
  exact restart_sum (fun J : GridCell => L.scale J.1) (fun J => J.1) (fun I J => cellInterval L I ⊆ cellInterval L J)
    (fun J => cellInterval L J ⊆ cellInterval L V) S
    (fun I => L.scale I.1 * min (16 * eta C X) ‖actF L V w σ f G M M' L₂ L₃ K p I‖)
    (a := D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal))
    (mul_nonneg (mul_nonneg hD (Real.exp_pos _).le) hCN) (fun J => (L.scale_pos J.1).le)
    (fun I => mul_nonneg (L.scale_pos I.1).le (le_min (mul_nonneg (by norm_num) (eta_nonneg C X)) (norm_nonneg _)))
    (Dm := n₀ + N) (fun I hI => (hn₀ I hI).2) (fun I J h => depth_le h)
    (fun Q hQ S' hS' hS'Q => H X hX hX1 K hK1 hK2 N L V S w σ f Y G M M' L₂ L₃ hs p Q hQ S' hS' hS'Q)
    V (Set.Subset.refl _) S (Finset.Subset.refl S) hs.below

/-- Words of a segment, seen from the root. -/
theorem ca_two {R V : GridCell} (hV : cellInterval L V ⊆ cellInterval L R) (u : List Bool) :
    ca (cellLeft L V) (L.scale V.1) u = ca (cellLeft L R) (L.scale R.1) (u ++ wo L R V) := by
  have h := ca_app (cellLeft L R) (L.scale R.1) (wo L R V) u
  rw [ca_wo hV, cr_wo hV] at h
  exact h

theorem cr_two {R V : GridCell} (hV : cellInterval L V ⊆ cellInterval L R) (u : List Bool) :
    cr (L.scale V.1) u = cr (L.scale R.1) (u ++ wo L R V) := by
  have h := cr_app (L.scale R.1) (wo L R V) u
  rw [cr_wo hV] at h
  exact h

theorem depth_sub {S S' : Finset GridCell} (h : S' ⊆ S) (hd : CellDepthRange S N) : CellDepthRange S' N := by
  obtain ⟨n, hn⟩ := hd
  exact ⟨n, fun I hI => hn I (h hI)⟩

/-- **One tuple on one segment.** -/
theorem seg_bound (H : ActiveInput c0 C0 q g C c₁ e c θ D X₀) (hD : 0 ≤ D) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hX : X₀ ≤ X)
    (hX1 : 1 ≤ X) (hK1 : X ^ (3 * C + 2) ≤ K) (hK2 : (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e) {R V : GridCell}
    (hV : cellInterval L V ⊆ cellInterval L R) {Tw : Set (List Bool)} {ρ : List Bool → List Bool} {σ : Equiv.Perm (Fin 4)}
    {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ}
    (hnq : ∀ i, ∀ u ∈ Tw, eLpNorm (nw (cellLeft L R) (L.scale R.1) u (f i)) (ENNReal.ofReal q) ν0 ≤ 1)
    (hpair : ∀ u ∈ Tw, ∀ {ker : ℝ → ℝ → ℂ} {g₁ g₂ : ℝ → ℂ},
      Opp (ca (cellLeft L R) (L.scale R.1) u) (cr (L.scale R.1) u) (DK C0) ker g₁ g₂ →
      ∀ (τ : Equiv.Perm (Fin 4)) (i j : Fin 4), i ≠ j → ‖FF (cr (L.scale R.1) u) ker τ (Y i u) (Y j u) g₁ g₂‖ ≤ eta C X)
    (hok : SegOK ℤ g K c0 (DK C0) ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) (cellLeft L R) (L.scale R.1) Tw ρ σ f Y (wo L R V))
    {S : Finset GridCell} (hS : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L V)
    (hT : ∀ I ∈ S, wo L R I ∈ Tw ∧ ρ (wo L R I) = wo L R V) (hdr : CellDepthRange S N) {w : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) :
    ∑ I ∈ S, L.scale I.1 * ‖FF (L.scale I.1) (w I) σ (Y 0 (wo L R I)) (Y 1 (wo L R I)) (Y 2 (wo L R I)) (Y 3 (wo L R I))‖ ≤
      (4 * (D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal)) + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) +
        2 * (eta C X * K)) * L.scale V.1 := by
  obtain ⟨v, hv⟩ : ∃ v, v = wo L R V := ⟨_, rfl⟩
  have e1 : ca (cellLeft L R) (L.scale R.1) v = cellLeft L V := by
    rw [hv]
    exact ca_wo hV
  have e2 : cr (L.scale R.1) v = L.scale V.1 := by
    rw [hv]
    exact cr_wo hV
  rw [← hv] at hok
  obtain ⟨G, M, M', L₂, L₃, hd, ⟨hGT, hGp, hGm⟩, hY, h1⟩ := hok
  rw [e1, e2] at hd hY h1
  have hword : ∀ I ∈ S, wo L V I ++ v = wo L R I := fun I hI => by
    rw [hv]
    exact (wo_app hV (hS I hI)).symm
  have hmem : ∀ I ∈ S, wo L V I ++ v ∈ Tw ∧ ρ (wo L V I ++ v) = v := fun I hI => by
    rw [hword I hI, hv]
    exact hT I hI
  obtain ⟨Ac, hAc, hmult, hsum⟩ := h1 (cells_of hS) (inRoot_of hS) L.scale_pos (half_le L)
    (fun n _ k hk => hmem (n, k) (mem_JS.1 hk)) (krS_SK hC0 hw) (krS_adm hc0 hC0 hw)
  -- the active cells
  have hAcS : ∀ i ∈ Ac, ((i.1, i.2) : GridCell) ∈ S := fun i hi => mem_JS.1 (mem_sigma.1 (hAc hi)).2
  have hinj : Set.InjOn (fun i : (Σ _ : ℤ, ℤ) => ((i.1, i.2) : GridCell)) (Ac : Set (Σ _ : ℤ, ℤ)) := by
    rintro ⟨n, k⟩ _ ⟨n', k'⟩ _ h
    have h' : ((n, k) : ℤ × ℤ) = (n', k') := h
    obtain ⟨g1, g2⟩ := Prod.mk.inj h'
    subst g1
    subst g2
    rfl
  obtain ⟨S', hS'⟩ : ∃ S', S' = Ac.image fun i : (Σ _ : ℤ, ℤ) => ((i.1, i.2) : GridCell) := ⟨_, rfl⟩
  have hS'S : S' ⊆ S := by
    intro I hI
    rw [hS'] at hI
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hI
    exact hAcS i hi
  have hs : SegSet c0 C0 q g K N ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) L V S' w σ f (fun i u => Y i (u ++ v)) G M M' L₂ L₃ := by
    refine ⟨hd, hGp, fun i u hu => ?_, hY, fun u hu {ker g₁ g₂} hO τ i j hij => ?_, fun I hI => hS I (hS'S hI), fun I hI => ?_,
      depth_sub hS'S hdr, fun I hI => hw I (hS'S hI), fun x hx => ?_⟩
    · have h := hnq i _ (hGT u hu)
      show eLpNorm (nrm (ca (cellLeft L V) (L.scale V.1) u) (cr (L.scale V.1) u) (f i)) (ENNReal.ofReal q) ν0 ≤ 1
      rw [ca_two hV, cr_two hV, ← hv]
      exact h
    · rw [ca_two hV, cr_two hV, ← hv] at hO
      rw [cr_two hV, ← hv]
      exact hpair _ (hGT u hu) hO τ i j hij
    · obtain ⟨g1, g2⟩ := hmem I (hS'S hI)
      exact hGm _ g1 g2
    · refine le_trans (Nat.cast_le.2 ?_) (hmult x hx)
      have h2 : S'.filter (fun I => x ∈ cellInterval L I) ⊆ (Ac.filter fun i => x ∈ Set.Ico (aS L i.1 i.2)
          (aS L i.1 i.2 + L.scale i.1)).image fun i : (Σ _ : ℤ, ℤ) => ((i.1, i.2) : GridCell) := by
        intro I hI
        obtain ⟨g1, g2⟩ := mem_filter.1 hI
        rw [hS'] at g1
        obtain ⟨i, hi, rfl⟩ := mem_image.1 g1
        exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, g2⟩, rfl⟩
      exact (card_le_card h2).trans card_image_le
  -- the three patterns
  obtain ⟨A, hA⟩ : ∃ A, A = D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 3 → GridCell → ℝ, F = fun p I =>
    L.scale I.1 * min (16 * eta C X) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ := ⟨_, rfl⟩
  have hp : ∀ p, ∑ I ∈ S', F p I ≤ 4 / 3 * A * L.scale V.1 := by
    intro p
    rw [hF, hA]
    exact active_sum H hD hX hX1 hK1 hK2 hs p
  have hpi : ∀ p, ∑ I ∈ S', F p I = ∑ i ∈ Ac, F p (i.1, i.2) := by
    intro p
    rw [hS']
    exact sum_image hinj
  have h3 : ∑ i ∈ Ac, L.scale i.1 * (min (16 * eta C X) ‖FF (L.scale i.1) (krS S w i.1 i.2) σ
        (Bar G (cellLeft L V) (L.scale V.1) (f 0) (M 0) (M' 0) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 1) (M 1) (M' 1) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 2) (M 2) (M' 2) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 3) (M 3) (M' 3) (wd (dS V i.1) (mS L V i.1 i.2)))‖ +
      min (16 * eta C X) ‖FF (L.scale i.1) (krS S w i.1 i.2) σ
        (Bar G (cellLeft L V) (L.scale V.1) (f 0) (M 0) (M' 0) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 1) (M 1) (M' 1) (wd (dS V i.1) (mS L V i.1 i.2)))
        (rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 3) (M 3) (M' 3) (wd (dS V i.1) (mS L V i.1 i.2)))‖ +
      min (16 * eta C X) ‖FF (L.scale i.1) (krS S w i.1 i.2) σ
        (Bar G (cellLeft L V) (L.scale V.1) (f 0) (M 0) (M' 0) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 1) (M 1) (M' 1) (wd (dS V i.1) (mS L V i.1 i.2)))
        (Bar G (cellLeft L V) (L.scale V.1) (f 2) (M 2) (M' 2) (wd (dS V i.1) (mS L V i.1 i.2)))
        (rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K (wd (dS V i.1) (mS L V i.1 i.2)))‖) =
      ∑ I ∈ S', F 0 I + ∑ I ∈ S', F 1 I + ∑ I ∈ S', F 2 I := by
    rw [hpi 0, hpi 1, hpi 2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e3 : krS S w i.1 i.2 = w (i.1, i.2) := krS_mem w (hAcS i hi)
    rw [e3, mul_add, mul_add, hF]
    rfl
  -- all cells
  have h4 : ∑ I ∈ S, L.scale I.1 * ‖FF (L.scale I.1) (w I) σ (Y 0 (wo L R I)) (Y 1 (wo L R I)) (Y 2 (wo L R I))
      (Y 3 (wo L R I))‖ = ∑ n ∈ NS S, ∑ k ∈ JS S n, L.scale n * ‖FF (L.scale n) (krS S w n k) σ
        (Y 0 (wd (dS V n) (mS L V n k) ++ v)) (Y 1 (wd (dS V n) (mS L V n k) ++ v)) (Y 2 (wd (dS V n) (mS L V n k) ++ v))
        (Y 3 (wd (dS V n) (mS L V n k) ++ v))‖ := by
    refine (sum_congr rfl fun I hI => ?_).trans (sum_cells S fun n k => L.scale n * ‖FF (L.scale n) (krS S w n k) σ
        (Y 0 (wd (dS V n) (mS L V n k) ++ v)) (Y 1 (wd (dS V n) (mS L V n k) ++ v)) (Y 2 (wd (dS V n) (mS L V n k) ++ v))
        (Y 3 (wd (dS V n) (mS L V n k) ++ v))‖)
    show _ = L.scale I.1 * ‖FF (L.scale I.1) (krS S w I.1 I.2) σ (Y 0 (wo L V I ++ v)) (Y 1 (wo L V I ++ v))
      (Y 2 (wo L V I ++ v)) (Y 3 (wo L V I ++ v))‖
    rw [krS_mem w hI, hword I hI]
  rw [h4]
  refine (hsum.trans (le_of_eq (congrArg (fun z : ℝ => z + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) * L.scale V.1 +
    2 * (eta C X * (K * L.scale V.1))) h3))).trans ?_
  show ∑ I ∈ S', F 0 I + ∑ I ∈ S', F 1 I + ∑ I ∈ S', F 2 I + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) * L.scale V.1 +
    2 * (eta C X * (K * L.scale V.1)) ≤ _
  rw [← hA]
  have h5 : (4 * A + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) + 2 * (eta C X * K)) * L.scale V.1 =
      4 / 3 * A * L.scale V.1 + 4 / 3 * A * L.scale V.1 + 4 / 3 * A * L.scale V.1 +
        Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) * L.scale V.1 + 2 * (eta C X * (K * L.scale V.1)) := by ring
  rw [h5]
  exact add_le_add (add_le_add (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2)) le_rfl) le_rfl

/-- **One tuple on the root**: the segments have total length at most `21 |R|`. -/
theorem tuple_sum (H : ActiveInput c0 C0 q g C c₁ e c θ D X₀) (hD : 0 ≤ D) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hX : X₀ ≤ X)
    (hX1 : 1 ≤ X) (hK1 : X ^ (3 * C + 2) ≤ K) (hK2 : (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e) {R : GridCell} {T : Finset GridCell}
    (htree : GridRootedTree L T R) {ρ : List Bool → List Bool} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ}
    {Y : Fin 4 → List Bool → ℝ → ℂ}
    (hnq : ∀ i, ∀ u ∈ wT L T R, eLpNorm (nw (cellLeft L R) (L.scale R.1) u (f i)) (ENNReal.ofReal q) ν0 ≤ 1)
    (hpair : ∀ u ∈ wT L T R, ∀ {ker : ℝ → ℝ → ℂ} {g₁ g₂ : ℝ → ℂ},
      Opp (ca (cellLeft L R) (L.scale R.1) u) (cr (L.scale R.1) u) (DK C0) ker g₁ g₂ →
      ∀ (τ : Equiv.Perm (Fin 4)) (i j : Fin 4), i ≠ j → ‖FF (cr (L.scale R.1) u) ker τ (Y i u) (Y j u) g₁ g₂‖ ≤ eta C X)
    (hρ : ∀ u ∈ wT L T R, ρ u ∈ wT L T R ∧ ρ u <:+ u ∧ ρ (ρ u) = ρ u)
    (hpack : ∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ wT L T R ∧ ρ v = v) →
      ∑ v ∈ F', cr (L.scale R.1) v ≤ 21 * L.scale R.1)
    (hok : ∀ v ∈ wT L T R, ρ v = v → SegOK ℤ g K c0 (DK C0) ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) (cellLeft L R) (L.scale R.1)
      (wT L T R) ρ σ f Y v)
    {S : Finset GridCell} (hS : S ⊆ T) (hdr : CellDepthRange S N) {w : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) :
    ∑ I ∈ S, L.scale I.1 * ‖FF (L.scale I.1) (w I) σ (Y 0 (wo L R I)) (Y 1 (wo L R I)) (Y 2 (wo L R I)) (Y 3 (wo L R I))‖ ≤
      (4 * (D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal)) + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) +
        2 * (eta C X * K)) * (21 * L.scale R.1) := by
  have hr := L.scale_pos R.1
  obtain ⟨β, hβ⟩ : ∃ β, β = 4 * (D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant c0 C0 q N).toReal)) +
      Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) + 2 * (eta C X * K) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    have hCN : 0 ≤ 1 + (localFormConstant c0 C0 q N).toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
    have g1 := mul_nonneg (mul_nonneg hD (Real.exp_pos (-c * X ^ θ)).le) hCN
    have g2 := (Real.exp_pos (-((K : ℝ) ^ (3 * c₁ + 4)))).le
    have g3 := mul_nonneg (eta_nonneg C X) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    rw [hβ]
    linarith
  rw [← hβ]
  obtain ⟨z, hz⟩ : ∃ z : GridCell → ℝ, z = fun I => L.scale I.1 * ‖FF (L.scale I.1) (w I) σ (Y 0 (wo L R I)) (Y 1 (wo L R I))
    (Y 2 (wo L R I)) (Y 3 (wo L R I))‖ := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = S.image fun I => ρ (wo L R I) := ⟨_, rfl⟩
  have hF'T : ∀ v ∈ F', v ∈ wT L T R ∧ ρ v = v := by
    intro v hv
    rw [hF'] at hv
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hv
    obtain ⟨g1, _, g3⟩ := hρ _ (wT_mem (V := R) (hS hI))
    exact ⟨g1, g3⟩
  have h1 : ∑ v ∈ F', ∑ I ∈ S.filter (fun I => ρ (wo L R I) = v), z I = ∑ I ∈ S, z I :=
    sum_fiberwise_of_maps_to (fun I hI => by
      rw [hF']
      exact mem_image_of_mem _ hI) z
  have h2 : ∀ v ∈ F', ∑ I ∈ S.filter (fun I => ρ (wo L R I) = v), z I ≤ β * cr (L.scale R.1) v := by
    intro v hv
    obtain ⟨g1, g2⟩ := hF'T v hv
    obtain ⟨V, hVT, rfl⟩ := g1
    have hV := htree.2.1 V hVT
    rw [cr_wo hV, hz, hβ]
    refine seg_bound H hD hc0 hC0 hX hX1 hK1 hK2 hV hnq hpair (hok _ (wT_mem hVT) g2) (fun I hI => ?_) (fun I hI => ?_)
      (depth_sub (filter_subset _ _) hdr) (fun I hI => hw I (mem_filter.1 hI).1)
    · obtain ⟨g3, g4⟩ := mem_filter.1 hI
      have g5 := (hρ _ (wT_mem (V := R) (hS g3))).2.1
      rw [g4] at g5
      have g6 := cc_suffix (a := cellLeft L R) hr g5
      rwa [iv_wo (htree.2.1 I (hS g3)), iv_wo hV] at g6
    · obtain ⟨g3, g4⟩ := mem_filter.1 hI
      exact ⟨wT_mem (hS g3), g4⟩
  have h3 : ∑ I ∈ S, z I ≤ β * (21 * L.scale R.1) := by
    rw [← h1]
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hpack F' hF'T) hβ0
  rw [hz] at h3
  exact h3

end Segment

/-! ### Numerical errors -/

/-- A power is absorbed by half of the exponent. -/
theorem poly_exp (n : ℕ) {m : ℕ} (hm : m ≠ 0) : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ X : ℝ, 1 ≤ X →
    X ^ n * Real.exp (-(X ^ ((m : ℝ)⁻¹))) ≤ M₁ * Real.exp (-(1 / 2 * X ^ ((m : ℝ)⁻¹))) := by
  refine ⟨2 ^ (m * n) * ((m * n).factorial : ℝ), mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _), fun X hX => ?_⟩
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  obtain ⟨y, hy⟩ : ∃ y, y = X ^ ((m : ℝ)⁻¹) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact Real.rpow_nonneg hX0 _
  have h1 : y ^ m = X := by
    rw [hy]
    exact Real.rpow_inv_natCast_pow hX0 hm
  have h2 : (y / 2) ^ (m * n) / ((m * n).factorial : ℝ) ≤ Real.exp (y / 2) :=
    Real.pow_div_factorial_le_exp (y / 2) (div_nonneg hy0 zero_le_two) (m * n)
  have h3 : y ^ (m * n) ≤ 2 ^ (m * n) * ((m * n).factorial : ℝ) * Real.exp (y / 2) := by
    have g1 : (0 : ℝ) < ((m * n).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have g2 := (div_le_iff₀ g1).1 h2
    rw [div_pow] at g2
    have g3 := (div_le_iff₀ (pow_pos (two_pos : (0 : ℝ) < 2) (m * n))).1 g2
    refine g3.trans (le_of_eq ?_)
    ring
  have h4 : X ^ n = y ^ (m * n) := by rw [← h1, ← pow_mul]
  rw [← hy, h4]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-y)).le).trans (le_of_eq ?_)
  have e : y / 2 + -y = -(1 / 2 * y) := by ring
  rw [mul_assoc, ← Real.exp_add, e]

/-- **All errors of one tuple**, in terms of one power of the accuracy logarithm. -/
theorem err_total (C c₁ e : ℕ) {c θ D : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hD : 0 ≤ D) : ∃ M c' θ' : ℝ, 1 ≤ M ∧ 0 < c' ∧ 0 < θ' ∧
    ∀ X : ℝ, 1 ≤ X → ∀ K : ℕ, X ^ (3 * C + 2) ≤ K → (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e → ∀ Z : ℝ, 0 ≤ Z →
      7 * Real.exp (-(X ^ (3 * C + 2))) + (4 * (D * Real.exp (-c * X ^ θ) * (1 + Z)) + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) +
        2 * (eta C X * K)) * 21 ≤ M * Real.exp (-c' * X ^ θ') * (1 + Z) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * (C + 1) ^ 7 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    have h1 : 0 < (C + 1) ^ 7 := pow_pos (Nat.succ_pos C) 7
    omega
  have hmc : (1 : ℝ) / (2 * ((C + 1 : ℕ) : ℝ) ^ 7) = (m : ℝ)⁻¹ := by
    rw [hm, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨M₁, hM₁, hpe⟩ := poly_exp ((3 * C + 2) * e) (Nat.one_le_iff_ne_zero.1 hm1)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hθ₁ : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm0
  have hθ₂ : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
  have hcm : 0 < min c (1 / 2) := lt_min hc one_half_pos
  refine ⟨7 + (4 * D + 1 + 2 * M₁) * 21, min c (1 / 2), min θ (m : ℝ)⁻¹, by linarith, hcm, lt_min hθ hθ₁, ?_⟩
  intro X hX K hK1 hK2 Z hZ
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  obtain ⟨P, hP⟩ : ∃ P, P = X ^ min θ (m : ℝ)⁻¹ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Real.rpow_nonneg hX0 _
  have hP1 : P ≤ X ^ θ := by
    rw [hP]
    exact Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _)
  have hP2 : P ≤ X ^ (m : ℝ)⁻¹ := by
    rw [hP]
    exact Real.rpow_le_rpow_of_exponent_le hX (min_le_right _ _)
  have hP3 : P ≤ X := by
    refine hP2.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hX hθ₂
    rwa [Real.rpow_one] at h
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(min c (1 / 2)) * P) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  have a1 : Real.exp (-c * X ^ θ) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul (min_le_left c (1 / 2)) hP1 hP0 hc.le
    linarith
  have a2 : ∀ y, X ≤ y → Real.exp (-y) ≤ E := by
    intro y hy
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    have h1 : min c (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h := mul_le_mul_of_nonneg_right h1 hP0
    linarith
  have hXK : X ≤ X ^ (3 * C + 2) := le_self_pow₀ hX (by omega)
  have hK0 : (1 : ℝ) ≤ K := hX.trans (hXK.trans hK1)
  have hKΛ : X ≤ (K : ℝ) ^ (3 * c₁ + 4) := (hXK.trans hK1).trans (le_self_pow₀ hK0 (by omega))
  have a3 : eta C X * K ≤ M₁ * E := by
    have h1 : eta C X = Real.exp (-(X ^ (m : ℝ)⁻¹)) := by
      unfold eta
      rw [hmc]
    have h2 : (K : ℝ) ≤ X ^ ((3 * C + 2) * e) := by
      rw [pow_mul]
      exact hK2
    rw [h1, mul_comm]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ((hpe X hX).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hM₁
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul (min_le_right c (1 / 2)) hP2 hP0 (by norm_num)
    linarith
  rw [← hP, ← hE]
  obtain ⟨W, hW⟩ : ∃ W, W = E * (1 + Z) := ⟨_, rfl⟩
  have hEW : E ≤ W := by
    rw [hW]
    linarith [mul_nonneg hE0 hZ]
  have b1 : D * Real.exp (-c * X ^ θ) * (1 + Z) ≤ D * W := by
    rw [hW, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 (by linarith)) hD
  have b2 := (a2 _ hXK).trans hEW
  have b3 := (a2 _ hKΛ).trans hEW
  have b4 : eta C X * K ≤ M₁ * W := a3.trans (mul_le_mul_of_nonneg_left hEW hM₁)
  have b5 : (7 + (4 * D + 1 + 2 * M₁) * 21) * E * (1 + Z) = 7 * W + (4 * (D * W) + W + 2 * (M₁ * W)) * 21 := by
    rw [hW]
    ring
  rw [b5]
  linarith

/-- The accuracy logarithms of the final reduction are those of Section 5. -/
theorem acc_kk (C : ℕ) (k : ℝ) : ∀ j, accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j = kk k (C + 1) j
  | 0 => by
    unfold LocalFit.kk
    rw [pow_zero, pow_one]
    rfl
  | j + 1 => by
    show (accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j) ^ ((C + 1 : ℕ) : ℝ) = kk k (C + 1) (j + 1)
    rw [acc_kk C k j, kk_succ, Real.rpow_natCast]

/-! ### The expansion at a finite cutoff -/

/-- **The remainder of Lemma 5.5 tends to zero.** -/
theorem rem_lim {a r q D₀ K : ℝ} {C : ℕ} {F : Fin 4 → ℝ → ℂ} {G : ℕ → ℝ → ℂ} {w : ℝ → ℝ → ℂ} (hr : 0 < r)
    (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G) :
    Filter.Tendsto (fun N => Rem r w F G N) Filter.atTop (nhds 0) := by
  have h1 := LocalFit.lemma_5_5_limit hr hw hL
  have h2 := (tendsto_const_nhds (x := LocalForm.HI r w F)).sub h1
  rw [sub_self] at h2
  refine h2.congr fun N => ?_
  show LocalForm.HI r w F - ∑ t ∈ range N, Pairs r w F G t = Rem r w F G N
  rw [LocalFit.form_expansion hr hw hL N, add_sub_cancel_right]

/-- The tuples of a level. -/
def flt (t : ℕ) : Finset ℕ := (range t).filter fun s => slotOf s ≠ slotOf t

theorem flt_card (t : ℕ) : (flt t).card ≤ t := (card_filter_le _ _).trans (card_range t).le

theorem pairs_norm (r : ℝ) (w : ℝ → ℝ → ℂ) (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (t : ℕ) :
    ‖Pairs r w F G t‖ ≤ ∑ s ∈ flt t, ‖LocalForm.HI r w (tup F G t s)‖ := by
  unfold LocalFit.Pairs flt
  rw [sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => le_of_eq ?_)
  by_cases h : slotOf s = slotOf t
  · rw [if_pos h, if_neg (not_not.2 h), norm_zero]
  · rw [if_neg h, if_pos h]

/-- Exchange of the sums over cells and tuples. -/
theorem cutoff_split {κ : Type*} (S : Finset κ) {len val rem : κ → ℝ} (hl : ∀ I, 0 ≤ len I) {z : κ → ℕ → ℕ → ℝ}
    {cst : ℕ → ℕ → ℝ} (hc : ∀ t s, cst t s = ∑ I ∈ S, len I * z I t s) (m : ℕ)
    (h : ∀ I ∈ S, val I ≤ rem I + ∑ t ∈ range m, ∑ s ∈ flt t, z I t s) :
    ∑ I ∈ S, len I * val I ≤ ∑ I ∈ S, len I * rem I + ∑ t ∈ range m, ∑ s ∈ flt t, cst t s := by
  have h1 : ∑ I ∈ S, len I * ∑ t ∈ range m, ∑ s ∈ flt t, z I t s = ∑ t ∈ range m, ∑ s ∈ flt t, cst t s := by
    calc ∑ I ∈ S, len I * ∑ t ∈ range m, ∑ s ∈ flt t, z I t s
        = ∑ I ∈ S, ∑ t ∈ range m, ∑ s ∈ flt t, len I * z I t s := sum_congr rfl fun I _ => by
          rw [mul_sum]
          exact sum_congr rfl fun t _ => mul_sum _ _ _
      _ = ∑ t ∈ range m, ∑ I ∈ S, ∑ s ∈ flt t, len I * z I t s := sum_comm
      _ = ∑ t ∈ range m, ∑ s ∈ flt t, cst t s := sum_congr rfl fun t _ =>
          sum_comm.trans (sum_congr rfl fun s _ => (hc t s).symm)
  rw [← h1, ← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h I hI) (hl I)

/-- The first increment of level zero vanishes. -/
theorem tup_zero (r : ℝ) (w : ℝ → ℝ → ℂ) (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) {t : ℕ} (h : slotOf 0 ≠ slotOf t) :
    LocalForm.HI r w (tup F G t 0) = 0 := by
  have h1 : inc G 0 = fun _ => 0 := by
    funext y
    show LocalFit.gz G 0 y - LocalFit.gz G (0 - 4) y = 0
    exact sub_self _
  unfold LocalFit.tup
  rw [h1, Function.update_comm h]
  exact LocalFit.lam_zero r w _ _

/-! ### The base expansion -/

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **The base expansion from the active estimate** (Section 10.4), given Theorem 4.7. -/
theorem expansion_of_active (hLSS : LengSahSawhney) (H : ActiveBound) : ∃ q A c θ B K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧
    0 < θ ∧ 0 < B ∧ BaseExpansionEstimate (1 / 6) Native.kernelRegularityConstant q A c θ B K := by
  obtain ⟨C0, hC0d⟩ : ∃ C0, C0 = Native.kernelRegularityConstant := ⟨_, rfl⟩
  have hC0 : 1 ≤ C0 := by
    rw [hC0d]
    linarith [Native.regular_constant_ge]
  have hc6 : (0 : ℝ) < 1 / 6 := by norm_num
  have hc62 : (1 : ℝ) / 6 < 1 / 2 := by norm_num
  obtain ⟨C, c₁, e, hC, h58⟩ := Bands.prop_5_8_tuple (κ := ℤ) hLSS (g := 5) le_rfl hc6 hc62
  obtain ⟨q, c, θ, D, X₀, hq, hq3, hc, hθ, hD, hact⟩ := H C c₁ e hC
  rw [← hC0d] at hact ⊢
  obtain ⟨K₀, hK₀, h58⟩ := h58 q (DK C0) hq (DK_one C0)
  obtain ⟨M, c', θ', hM, hc', hθ', herr⟩ := err_total C c₁ e hc hθ hD
  have hA : (2 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hC
  have hC1 : 1 ≤ C + 1 := Nat.succ_le_succ (Nat.zero_le C)
  obtain ⟨K₁, habs⟩ := absorb hA hc' hθ' hM
  refine ⟨q, ((C + 1 : ℕ) : ℝ), c' / 2, θ', 1, max K₀ (max X₀ K₁), hq, hq3, hA, half_pos hc', hθ', one_pos, fun k hk hk1 => ?_⟩
  have k0 : K₀ ≤ k := (le_max_left _ _).trans hk
  have k1 : X₀ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have k2 : K₁ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  obtain ⟨Nn, hNn, h58⟩ := h58 k k0
  obtain ⟨Cl, hCl, hlead⟩ := Bands.lead_levels (κ := ℤ) hLSS (g := 5) le_rfl hc6 hc62 hC hq (DK_one C0) (hK₀.trans k0) hNn 12
  refine ⟨144 * Cl, mul_nonneg (by norm_num) hCl, ?_⟩
  intro N L T S R w f htree hsub hdr hw hf hn
  -- measurable representatives of the inputs
  obtain ⟨F, mF, hfF⟩ : ∃ F : Fin 4 → ℝ → ℂ, (∀ j, Measurable (F j)) ∧ ∀ j, f j =ᵐ[volume] F j :=
    ⟨fun j => (hf j).mk (f j), fun j => (hf j).stronglyMeasurable_mk.measurable, fun j => (hf j).ae_eq_mk⟩
  have hr := L.scale_pos R.1
  have hSR : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L R := fun I hI => htree.2.1 I (hsub hI)
  have hnF : ∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (F j) ≤ 1 := fun I hI j => by
    rw [← local_congr L I _ (hfF j)]
    exact hn I hI j
  have hnq : ∀ i, ∀ u ∈ wT L T R, eLpNorm (nw (cellLeft L R) (L.scale R.1) u (F i)) (ENNReal.ofReal q) ν0 ≤ 1 := by
    rintro i u ⟨I, hI, rfl⟩
    rw [nw_local (htree.2.1 I hI) (mF i)]
    exact hnF I hI i
  have hL2 : ∀ i, MemLp (F i) 2 ((volume : Measure ℝ).restrict (Ro (cellLeft L R) (L.scale R.1))) := fun i =>
    root_mem hq (mF i) (hnF R htree.1 i)
  have hpar : ∀ {b : Bool} {u : List Bool}, b :: u ∈ wT L T R → u ∈ wT L T R := fun {_ _} h => wT_parent htree h
  obtain ⟨𝒜, hLv, h58⟩ := h58 hr (wT L T R) hpar mF hL2 hnq
  have hLI : ∀ I ∈ S, Levels (cellLeft L I) (L.scale I.1) q (DK C0) k C F (lvv 𝒜 (wo L R I)) := fun I hI => by
    have h := hLv _ (wT_mem (V := R) (hsub hI))
    rwa [ca_wo (hSR I hI), cr_wo (hSR I hI)] at h
  have hadm : ∀ I ∈ S, Admissible (cellLeft L I) (L.scale I.1) (DK C0) (w I) := fun I hI => adm_cell hc6 hC0 (hw I hI)
  -- the family of cells
  have hCe := cells_of hSR
  have hRt := inRoot_of hSR
  have hwT : ∀ n ∈ NS S, ∀ i ∈ JS S n, wd (dS R n) (mS L R n i) ∈ wT L T R := fun n _ i hi =>
    wT_mem (V := R) (I := (n, i)) (hsub (mem_JS.1 hi))
  have hkr := krS_SK hC0 hw
  have hka := krS_adm hc6 hC0 hw
  -- the costs
  obtain ⟨cst, hcst⟩ : ∃ cst : ℕ → ℕ → ℝ, ∀ t s, cst t s = ∑ I ∈ S, L.scale I.1 *
    ‖LocalForm.HI (L.scale I.1) (w I) (tup F (lvv 𝒜 (wo L R I)) t s)‖ := 
    ⟨fun t s => ∑ I ∈ S, L.scale I.1 * ‖LocalForm.HI (L.scale I.1) (w I) (tup F (lvv 𝒜 (wo L R I)) t s)‖, fun _ _ => rfl⟩
  have hcost : ∀ t s, cst t s = ∑ n ∈ NS S, ∑ i ∈ JS S n, L.scale n *
      ‖LocalForm.HI (L.scale n) (krS S w n i) (tup F (lvv 𝒜 (wd (dS R n) (mS L R n i))) t s)‖ := by
    intro t s
    rw [hcst]
    refine (sum_congr rfl fun I hI => ?_).trans (sum_cells S fun n i => L.scale n *
      ‖LocalForm.HI (L.scale n) (krS S w n i) (tup F (lvv 𝒜 (wd (dS R n) (mS L R n i))) t s)‖)
    show _ = L.scale I.1 * ‖LocalForm.HI (L.scale I.1) (krS S w I.1 I.2) (tup F (lvv 𝒜 (wo L R I)) t s)‖
    rw [krS_mem w hI]
  have hCN : 0 ≤ (localFormConstant (1 / 6) C0 q N).toReal := ENNReal.toReal_nonneg
  -- the leading levels
  have hlt : ∀ t s, s ∈ flt t → t ≤ 12 → cst t s ≤ Cl * L.scale R.1 := by
    intro t s hs ht
    obtain ⟨g1, g2⟩ := mem_filter.1 hs
    rw [hcost]
    exact hlead hr (wT L T R) hpar mF hL2 hnq 𝒜 hLv (mem_range.1 g1) ht g2 L.scale_pos (half_le L) hCe hRt hwT hkr hka
  have hlow : ∑ t ∈ range 12, ∑ s ∈ flt t, cst t s ≤ 144 * Cl * L.scale R.1 := by
    have hB : 0 ≤ Cl * L.scale R.1 := mul_nonneg hCl hr.le
    have g1 : ∀ t ∈ range 12, ∑ s ∈ flt t, cst t s ≤ 12 * (Cl * L.scale R.1) := by
      intro t ht
      have ht' : t ≤ 12 := (mem_range.1 ht).le
      have g2 := sum_le_card_nsmul (flt t) (cst t) (Cl * L.scale R.1) fun s hs => hlt t s hs ht'
      rw [nsmul_eq_mul] at g2
      refine g2.trans (mul_le_mul_of_nonneg_right ?_ hB)
      exact_mod_cast (flt_card t).trans ht'
    have g3 := sum_le_card_nsmul (range 12) (fun t => ∑ s ∈ flt t, cst t s) (12 * (Cl * L.scale R.1)) g1
    rw [nsmul_eq_mul, card_range] at g3
    refine g3.trans (le_of_eq ?_)
    push_cast
    ring
  -- the later levels
  have hmain : ∀ j s, s ∈ flt (12 + j) → cst (12 + j) s ≤ Real.exp (-(c' / 2) * accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j ^ θ') *
      (1 + (localFormConstant (1 / 6) C0 q N).toReal) * L.scale R.1 := by
    intro j s hs
    obtain ⟨g1, hne⟩ := mem_filter.1 hs
    have hst := mem_range.1 g1
    have hZ : 0 ≤ 1 + (localFormConstant (1 / 6) C0 q N).toReal := add_nonneg zero_le_one hCN
    rcases Nat.eq_zero_or_pos s with h0 | hs1
    · have g2 : cst (12 + j) s = 0 := by
        rw [hcst, h0]
        refine sum_eq_zero fun I _ => ?_
        rw [h0] at hne
        rw [tup_zero _ _ _ _ hne, norm_zero, mul_zero]
      rw [g2]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hZ) hr.le
    obtain ⟨t, htd⟩ : ∃ t, t = 12 + j := ⟨_, rfl⟩
    rw [← htd] at hst hne ⊢
    obtain ⟨σ, sa, sb, K, Pa, Pb, ρ, _, _, _, _, kK2, kK1, r1, r2, r3, hpr, hrep⟩ := h58 (s₀ := s) (t := t) hs1 hst
      (by omega) hne (N := NS S) (q := L.scale) L.scale_pos (half_le L)
    obtain ⟨X, hX⟩ : ∃ X, X = kk k (C + 1) t := ⟨_, rfl⟩
    have hkX : k ≤ X := by
      rw [hX]
      exact kk_ge hk1 hC1 t
    have hX1 : 1 ≤ X := hk1.trans hkX
    rw [← hX] at kK1 kK2 r3 hpr hrep
    have hrep := hrep (Finset.Subset.refl _) hCe hRt hwT hkr hka
    have hsegs := tuple_sum (N := N) (Y := Yt (lvv 𝒜) s t sa sb Pa Pb) hact hD hc6 hC0 (k1.trans hkX) hX1 kK1 kK2 htree
      (fun i => hnq (σ i)) hpr r1 r2 r3 hsub hdr hw
    -- the forms with the arguments (9)
    have h9 : ∑ I ∈ S, L.scale I.1 * ‖FF (L.scale I.1) (w I) σ (Yt (lvv 𝒜) s t sa sb Pa Pb 0 (wo L R I))
        (Yt (lvv 𝒜) s t sa sb Pa Pb 1 (wo L R I)) (Yt (lvv 𝒜) s t sa sb Pa Pb 2 (wo L R I))
        (Yt (lvv 𝒜) s t sa sb Pa Pb 3 (wo L R I))‖ = ∑ n ∈ NS S, ∑ i ∈ JS S n, L.scale n *
          ‖FF (L.scale n) (krS S w n i) σ (Yt (lvv 𝒜) s t sa sb Pa Pb 0 (wd (dS R n) (mS L R n i)))
            (Yt (lvv 𝒜) s t sa sb Pa Pb 1 (wd (dS R n) (mS L R n i))) (Yt (lvv 𝒜) s t sa sb Pa Pb 2 (wd (dS R n) (mS L R n i)))
            (Yt (lvv 𝒜) s t sa sb Pa Pb 3 (wd (dS R n) (mS L R n i)))‖ := by
      refine (sum_congr rfl fun I hI => ?_).trans (sum_cells S fun n i => L.scale n *
          ‖FF (L.scale n) (krS S w n i) σ (Yt (lvv 𝒜) s t sa sb Pa Pb 0 (wd (dS R n) (mS L R n i)))
            (Yt (lvv 𝒜) s t sa sb Pa Pb 1 (wd (dS R n) (mS L R n i))) (Yt (lvv 𝒜) s t sa sb Pa Pb 2 (wd (dS R n) (mS L R n i)))
            (Yt (lvv 𝒜) s t sa sb Pa Pb 3 (wd (dS R n) (mS L R n i)))‖)
      show _ = L.scale I.1 * ‖FF (L.scale I.1) (krS S w I.1 I.2) σ (Yt (lvv 𝒜) s t sa sb Pa Pb 0 (wo L R I))
        (Yt (lvv 𝒜) s t sa sb Pa Pb 1 (wo L R I)) (Yt (lvv 𝒜) s t sa sb Pa Pb 2 (wo L R I))
        (Yt (lvv 𝒜) s t sa sb Pa Pb 3 (wo L R I))‖
      rw [krS_mem w hI]
    rw [h9] at hsegs
    have h10 : cst t s ≤ 7 * (Real.exp (-(X ^ (3 * C + 2))) * L.scale R.1) +
        (4 * (D * Real.exp (-c * X ^ θ) * (1 + (localFormConstant (1 / 6) C0 q N).toReal)) + Real.exp (-((K : ℝ) ^ (3 * c₁ + 4))) +
          2 * (eta C X * K)) * (21 * L.scale R.1) := by
      refine le_trans ?_ (add_le_add hrep hsegs)
      rw [hcost, ← sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => Bands.tri_mul (L.scale_pos n).le _ _
    refine h10.trans ?_
    have h11 := herr X hX1 K kK1 kK2 _ hCN
    have h12 : M * Real.exp (-c' * X ^ θ') ≤ Real.exp (-(c' / 2) * accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j ^ θ') := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (zero_le_one.trans hM)) (habs k k2 hk1 j)
      have g2 : accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j ≤ X := by
        rw [acc_kk, hX, htd]
        exact kk_mono hk1 hC1 (Nat.le_add_left j 12)
      have g3 : 0 ≤ accuracyTailAccuracy ((C + 1 : ℕ) : ℝ) k j := zero_le_one.trans (accuracy_at_least_one _ k hA hk1 j)
      have g4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow g3 g2 hθ'.le) hc'.le
      linarith
    have h13 := h11.trans (mul_le_mul_of_nonneg_right h12 hZ)
    have h14 := mul_le_mul_of_nonneg_right h13 hr.le
    refine le_trans (le_of_eq ?_) h14
    ring
  -- the form on a cell
  have hform : ∀ I ∈ S, ∀ m, ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ ≤
      ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) m‖ + ∑ t ∈ range m, ∑ s ∈ flt t,
        ‖LocalForm.HI (L.scale I.1) (w I) (tup F (lvv 𝒜 (wo L R I)) t s)‖ := by
    intro I hI m
    rw [Native.local_form_congr_ae (L.scale I.1) (w I) f F hfF, ← HI_eq_fourLinear,
      LocalFit.form_expansion (L.scale_pos I.1) (hadm I hI) (hLI I hI) m]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)))
    exact pairs_norm _ _ _ _ t
  refine ⟨{
      tuples := (fun j => flt (12 + j))
      cost := (fun j s => cst (12 + j) s)
      remainder := (fun n => ∑ I ∈ S, L.scale I.1 *
        ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) (12 + n)‖)
      count := (fun j => ?_)
      tuple_bound := (fun j s hs => hmain j s hs)
      cutoff_bound := (fun n => ?_)
      residual_limit := ?_ }⟩
  · have g1 : ((flt (12 + j)).card : ℝ) ≤ ((12 + j : ℕ) : ℝ) := Nat.cast_le.2 (flt_card _)
    rw [one_mul]
    refine g1.trans (le_of_eq ?_)
    push_cast
    ring
  · have g1 : ∑ I ∈ S, L.scale I.1 * ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ ≤
        ∑ I ∈ S, L.scale I.1 * ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) (12 + n)‖ +
          ∑ t ∈ range (12 + n), ∑ s ∈ flt t, cst t s := cutoff_split S (len := fun I => L.scale I.1) (val := fun I => ‖fourLinearLocalForm (L.scale I.1) (w I) f‖)
      (rem := fun I => ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) (12 + n)‖) (fun I => (L.scale_pos I.1).le)
      (z := fun I t s => ‖LocalForm.HI (L.scale I.1) (w I) (tup F (lvv 𝒜 (wo L R I)) t s)‖) hcst (12 + n)
      fun I hI => hform I hI (12 + n)
    have g2 : ∑ t ∈ range (12 + n), ∑ s ∈ flt t, cst t s = ∑ t ∈ range 12, ∑ s ∈ flt t, cst t s +
        ∑ j ∈ range n, ∑ s ∈ flt (12 + j), cst (12 + j) s := sum_range_add (fun t => ∑ s ∈ flt t, cst t s) 12 n
    rw [g2] at g1
    show ∑ I ∈ S, L.scale I.1 * ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ ≤ 144 * Cl * L.scale R.1 +
      (∑ j ∈ range n, ∑ s ∈ flt (12 + j), cst (12 + j) s) +
        ∑ I ∈ S, L.scale I.1 * ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) (12 + n)‖
    refine g1.trans ?_
    linarith
  · have g1 : ∀ I ∈ S, Filter.Tendsto (fun n : ℕ => L.scale I.1 * ‖Rem (L.scale I.1) (w I) F (lvv 𝒜 (wo L R I)) (12 + n)‖)
        Filter.atTop (nhds (L.scale I.1 * ‖(0 : ℂ)‖)) := by
      intro I hI
      have g2 : Filter.Tendsto (fun n : ℕ => 12 + n) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun n => Nat.le_add_left n 12) Filter.tendsto_id
      exact (((rem_lim (L.scale_pos I.1) (hadm I hI) (hLI I hI)).comp g2).norm).const_mul _
    have g3 := tendsto_finsetSum S g1
    have g4 : ∑ I ∈ S, L.scale I.1 * ‖(0 : ℂ)‖ = 0 := sum_eq_zero fun I _ => by rw [norm_zero, mul_zero]
    rw [g4] at g3
    exact g3

end Main

/-- **The remaining obligation from the active estimate.**  The measurability of the torus operations is discharged here. -/
theorem remaining_of_active (H : ActiveBound) : Remaining := by
  intro hLSS
  haveI i1 : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩
  haveI i2 : MeasurableConstSMul ℤ T16 := ⟨fun n => (continuous_zsmul n).measurable⟩
  haveI i3 : (hm : Measure T16).IsNegInvariant := inferInstance
  exact expansion_of_active hLSS H

/-- **Theorem 1.1, conditional** on Theorem 4.7 and on the active estimate of 10.3 for one attempt. -/
theorem theorem_1_1_of_active (hLSS : LengSahSawhney) (H : ActiveBound) : TrilinearHilbertBound :=
  theorem_1_1 hLSS (remaining_of_active H)

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Section 10.2, first step: the group decomposition (14) for one attempt

An attempt on a segment with root `V` starts at a cell `Q`.  The words below `Q` are the words below `V` without the word of `Q`.

* `prt`, `lsT` — the lists of a role with the numbers of the places; `attB` — the base columns by slot; `wW` — the kernels by words; `rl`, `arg` — the four arguments of an active pattern by role; `attz` — the
  arguments as vectors; **`actF_eq`**, `attz_phys`, `attz_norm`;
* `actc_le`, `act_mult` — the number of active cells on a path;
* `stop_words` — words of failing cells as stopped cells of the final reduction;
* **`attempt_loc`** — Proposition 6.8 for an active pattern on one attempt: outside stopped cells of total length at most `ε |Q|` the
  active form is the sum over the leaves and over the current groups, with total error at most `e^{-x} |Q|`.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open MeanZero (wd dlL rol rol_meas rol_mem Lists lst cc_suffix ca_app cr_app)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open Quasi (qp qp_pos one_le_qp)
open LocalFit (diff_two FF L2 ca cr cr_pos CC nw cf phys phys_meas phys_mem ColB cls cls_norm form_eq_FF)
open Bands (SegD Bar hco hco_le dl_zero_two)
open Catalog (Vec Fre crd actc fl fv cntle Lab Sslot)
open Separate (IsRes)
open Sec6 (tgl tgl_snd tgl_pre BCol Ky Vy Vx bv pv bv_phys bv_norm bv_fre pv_phys pv_norm pv_fre fl_cls seg_loc sfx dL dL_facts pM dM nV ret)
open scoped Classical ENNReal

noncomputable section

/-! ### The data of an attempt -/

/-- The two inherited parts of the list `M i`: the predictor columns (`true`) and the further columns (`false`).  Each part grows only at the
end, so the place of a column in its part is permanent on a path. -/
def prt (M : Fin 4 → List Bool → List (ℝ → ℂ)) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (t : Bool) (i : Fin 4) (u : List Bool) :
    List (ℝ → ℂ) := if i = 2 then L₂ t u else if i = 3 then L₃ t u else if t = true then M i u else []

theorem role_low : ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → i = 0 ∨ i = 1
  | 0, _, _ => Or.inl rfl
  | 1, _, _ => Or.inr rfl
  | 2, h, _ => absurd rfl h
  | 3, _, h => absurd rfl h

section Parts

variable {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}

theorem prt_app (e₂ : M 2 = lst L₂) (e₃ : M 3 = lst L₃) (i : Fin 4) (u : List Bool) :
    prt M L₂ L₃ true i u ++ prt M L₂ L₃ false i u = M i u := by
  unfold prt
  by_cases h2 : i = 2
  · rw [if_pos h2, if_pos h2, h2]
    exact (congrFun e₂ u).symm
  · rw [if_neg h2, if_neg h2]
    by_cases h3 : i = 3
    · rw [if_pos h3, if_pos h3, h3]
      exact (congrFun e₃ u).symm
    · rw [if_neg h3, if_neg h3, if_pos (rfl : true = true), if_neg (Bool.false_ne_true : ¬ false = true), List.append_nil]

theorem prt_inh {B₂ B₃ : ℝ} {Q₂ Q₃ : ℕ} (h₂ : Lists L₂ B₂ Q₂) (h₃ : Lists L₃ B₃ Q₃)
    (h₀ : ∀ i, i = 0 ∨ i = 1 → ∀ b u, M i u <+: M i (b :: u)) (t : Bool) (i : Fin 4) (b : Bool) (u : List Bool) :
    prt M L₂ L₃ t i u <+: prt M L₂ L₃ t i (b :: u) := by
  unfold prt
  by_cases h2 : i = 2
  · rw [if_pos h2, if_pos h2]
    exact h₂.inh t b u
  · rw [if_neg h2, if_neg h2]
    by_cases h3 : i = 3
    · rw [if_pos h3, if_pos h3]
      exact h₃.inh t b u
    · rw [if_neg h3, if_neg h3]
      cases t with
      | false =>
        rw [if_neg (Bool.false_ne_true : ¬ false = true), if_neg (Bool.false_ne_true : ¬ false = true)]
      | true =>
        rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
        exact h₀ i (role_low i h2 h3) b u

variable (M M' L₂ L₃) in
/-- **The numbered base columns of a role**: the predictor columns, the further columns, and the columns of the older family. -/
def lsT (i : Fin 4) (u : List Bool) : List (ℕ × (ℝ → ℂ)) :=
  tgl 0 (prt M L₂ L₃ true i u) ++ tgl 1 (prt M L₂ L₃ false i u) ++ tgl 2 (M' i u)

theorem lsT_snd (e₂ : M 2 = lst L₂) (e₃ : M 3 = lst L₃) (i : Fin 4) (u : List Bool) :
    (lsT M M' L₂ L₃ i u).map Prod.snd = M i u ++ M' i u := by
  unfold lsT
  rw [List.map_append, List.map_append, tgl_snd, tgl_snd, tgl_snd, prt_app e₂ e₃]

theorem lsT_len (e₂ : M 2 = lst L₂) (e₃ : M 3 = lst L₃) (i : Fin 4) (u : List Bool) :
    (lsT M M' L₂ L₃ i u).length = (M i u ++ M' i u).length := by
  rw [← lsT_snd e₂ e₃ i u, List.length_map]

theorem lsT_mem (e₂ : M 2 = lst L₂) (e₃ : M 3 = lst L₃) {i : Fin 4} {u : List Bool} {q : ℕ × (ℝ → ℂ)} (hq : q ∈ lsT M M' L₂ L₃ i u) :
    q.2 ∈ M i u ++ M' i u := by
  rw [← lsT_snd e₂ e₃ i u]
  exact List.mem_map.2 ⟨q, hq, rfl⟩

theorem lsT_sub (h : ∀ t i b u, prt M L₂ L₃ t i u <+: prt M L₂ L₃ t i (b :: u)) (h' : ∀ i b u, M' i u <+: M' i (b :: u)) (i : Fin 4)
    (b : Bool) (u : List Bool) : lsT M M' L₂ L₃ i u ⊆ lsT M M' L₂ L₃ i (b :: u) := by
  intro q hq
  unfold lsT at hq ⊢
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (List.mem_append_left _ (tgl_pre 0 (h true i b u) hq))
    · exact List.mem_append_left _ (List.mem_append_right _ (tgl_pre 1 (h false i b u) hq))
  · exact List.mem_append_right _ (tgl_pre 2 (h' i b u) hq)

end Parts

/-- The two parts of the lists on a segment are inherited. -/
theorem seg_prt {g H Q Q' K : ℕ} {Z B a r : ℝ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
    {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {f : Fin 4 → ℝ → ℂ} (h : SegD g H Q Q' K Z B a r G M M' L₂ L₃ f) (t : Bool) (i : Fin 4)
    (b : Bool) (u : List Bool) : prt M L₂ L₃ t i u <+: prt M L₂ L₃ t i (b :: u) := prt_inh h.h₂ h.h₃ h.inh₀ t i b u

/-- **The base columns below the word `q`**, by slot. -/
def attB (g H : ℕ) (Z : ℝ) {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}
    (h : ∀ t i b u, prt M L₂ L₃ t i u <+: prt M L₂ L₃ t i (b :: u)) (h' : ∀ i b u, M' i u <+: M' i (b :: u))
    (σ : Equiv.Perm (Fin 4)) (q : List Bool) : BCol g H Z where
  ls s u := lsT M M' L₂ L₃ (σ.symm s) (u ++ q)
  sub s b u := lsT_sub h h' (σ.symm s) b (u ++ q)

/-- The kernels by words below `Q`. -/
def wW (L : GridLattice) (Q : GridCell) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ) (u : List Bool) : ℝ → ℝ → ℂ :=
  if h : ∃ I ∈ S, wo L Q I = u then w h.choose else fun _ _ => 0

variable {L : GridLattice} {V Q : GridCell} {S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}

theorem wW_eq (hS : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {I : GridCell} (hI : I ∈ S) : wW L Q S w (wo L Q I) = w I := by
  have h : ∃ J ∈ S, wo L Q J = wo L Q I := ⟨I, hI, rfl⟩
  have e : wW L Q S w (wo L Q I) = w h.choose := dif_pos h
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [e, wo_inj (hS _ h1) (hS I hI) h2]

/-- The rolling role of a pattern. -/
def rl (p : Fin 3) (i : Fin 4) : Prop := (i = 2 ∧ p = 1) ∨ (i = 3 ∧ p = 2)

theorem rl_0 (p : Fin 3) : ¬ rl p 0 := by
  rintro (h | h)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

theorem rl_1 (p : Fin 3) : ¬ rl p 1 := by
  rintro (h | h)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

theorem rl_2 {p : Fin 3} (hp : p ≠ 1) : ¬ rl p 2 := by
  rintro (h | h)
  · exact hp h.2
  · exact absurd h.1 (by decide)

theorem rl_3 {p : Fin 3} (hp : p ≠ 2) : ¬ rl p 3 := by
  rintro (h | h)
  · exact absurd h.1 (by decide)
  · exact hp h.2

/-- The rolling argument in the role `i`. -/
def rar (a r : ℝ) (f : Fin 4 → ℝ → ℂ) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (i : Fin 4) (v : List Bool) : ℝ → ℂ :=
  if i = 2 then rol a r (f 2) L₂ K v else rol a r (f 3) L₃ K v

/-- **The arguments of an active pattern by role.** -/
def arg (a r : ℝ) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
    (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (p : Fin 3) (i : Fin 4) (v : List Bool) : ℝ → ℂ :=
  if rl p i then rar a r f L₂ L₃ K i v else Bar G a r (f i) (M i) (M' i) v

variable {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {K : ℕ}

/-- **The active form in terms of the arguments by role.** -/
theorem actF_eq (p : Fin 3) (I : GridCell) : actF L V w σ f G M M' L₂ L₃ K p I = FF (L.scale I.1) (w I) σ
    (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 0 (wo L V I)) (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 1 (wo L V I))
      (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 2 (wo L V I)) (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 3 (wo L V I)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = cellLeft L V := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = L.scale V.1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = wo L V I := ⟨_, rfl⟩
  have hb : ∀ {i : Fin 4}, ¬ rl p i → arg a r f G M M' L₂ L₃ K p i v = Bar G a r (f i) (M i) (M' i) v := fun h => if_neg h
  have e0 : arg a r f G M M' L₂ L₃ K p 0 v = Bar G a r (f 0) (M 0) (M' 0) v := hb (rl_0 p)
  have e1 : arg a r f G M M' L₂ L₃ K p 1 v = Bar G a r (f 1) (M 1) (M' 1) v := hb (rl_1 p)
  have r2 : rar a r f L₂ L₃ K 2 v = rol a r (f 2) L₂ K v := if_pos rfl
  have r3 : rar a r f L₂ L₃ K 3 v = rol a r (f 3) L₃ K v := if_neg (by decide)
  have e2 : arg a r f G M M' L₂ L₃ K p 2 v = (![Bar G a r (f 2) (M 2) (M' 2) v, rol a r (f 2) L₂ K v, Bar G a r (f 2) (M 2) (M' 2) v] :
      Fin 3 → ℝ → ℂ) p := by
    match p with
    | 0 =>
      have h : ¬ rl 0 2 := rl_2 (by decide)
      exact if_neg h
    | 1 =>
      have h : rl 1 2 := Or.inl ⟨rfl, rfl⟩
      have h' : arg a r f G M M' L₂ L₃ K 1 2 v = rar a r f L₂ L₃ K 2 v := if_pos h
      exact h'.trans r2
    | 2 =>
      have h : ¬ rl 2 2 := rl_2 (by decide)
      exact if_neg h
  have e3 : arg a r f G M M' L₂ L₃ K p 3 v = (![Bar G a r (f 3) (M 3) (M' 3) v, Bar G a r (f 3) (M 3) (M' 3) v, rol a r (f 3) L₃ K v] :
      Fin 3 → ℝ → ℂ) p := by
    match p with
    | 0 =>
      have h : ¬ rl 0 3 := rl_3 (by decide)
      exact if_neg h
    | 1 =>
      have h : ¬ rl 1 3 := rl_3 (by decide)
      exact if_neg h
    | 2 =>
      have h : rl 2 3 := Or.inr ⟨rfl, rfl⟩
      have h' : arg a r f G M M' L₂ L₃ K 2 3 v = rar a r f L₂ L₃ K 3 v := if_pos h
      exact h'.trans r3
  unfold actF
  rw [← ha, ← hr, ← hv, e0, e1, e2, e3]

/-! ### The arguments on the segment -/

section Args

variable {c0 C0 qe : ℝ} {g N : ℕ} {Λ η : ℝ} {Y : Fin 4 → List Bool → ℝ → ℂ} {S₀ : Finset GridCell}

/-- **The arguments are square integrable, and the rolling ones have norm at most two.** -/
theorem arg_ok (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (p : Fin 3) (i : Fin 4) {v : List Bool} (hv : v ∈ G) :
    L2 (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v) (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v) ∧
      (rl p i → ‖cls (nrm (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v)
        (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v))‖ ≤ 2) := by
  have hB : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  -- one rolling argument
  have key : ∀ {h : ℝ → ℂ} {L' : Bool → List Bool → List (ℝ → ℂ)} {Q' : ℕ}, Lists L' (Real.exp K) Q' →
      eLpNorm (nw (cellLeft L V) (L.scale V.1) v h) 2 ν0 ≤ 1 →
      eLpNorm (nw (cellLeft L V) (L.scale V.1) v (dlL (cellLeft L V) (L.scale V.1) h L' K v)) 2 ν0 ≤ 1 →
      L2 (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v) (rol (cellLeft L V) (L.scale V.1) h L' K v) ∧
        ‖cls (nrm (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v) (rol (cellLeft L V) (L.scale V.1) h L' K v))‖ ≤ 2 := by
    intro h L' Q' hL h1 h2
    have h3 : L2 (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v) (rol (cellLeft L V) (L.scale V.1) h L' K v) :=
      ⟨rol_meas hL v, rol_mem hL hB v v⟩
    refine ⟨h3, ?_⟩
    have h4 := diff_two h2 (dl_zero_two hB hL h1)
    have h5 : eLpNorm (nrm (ca (cellLeft L V) (L.scale V.1) v) (cr (L.scale V.1) v) (rol (cellLeft L V) (L.scale V.1) h L' K v)) 2 ν0 ≤ 2 := h4
    rw [cls_norm h3.2] at h5
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_two).1 (h5.trans (le_of_eq (ENNReal.ofReal_ofNat 2).symm))
  by_cases h : rl p i
  · have e : arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v := if_pos h
    rw [e]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have e' : rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v = rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K v := if_pos h1
      rw [e']
      obtain ⟨h2, h3⟩ := key hs.data.h₂ (hs.data.two 2 v hv) (hs.data.d₂ v hv)
      exact ⟨h2, fun _ => h3⟩
    · have e' : rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v = rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K v := if_neg (by
        rw [h1]
        decide)
      rw [e']
      obtain ⟨h2, h3⟩ := key hs.data.h₃ (hs.data.two 3 v hv) (hs.data.d₃ v hv)
      exact ⟨h2, fun _ => h3⟩
  · have e : arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) v := if_neg h
    have hc : ∀ ψ ∈ M i v ++ M' i v, ψ ∈ ColB (Real.exp K) := fun ψ hψ =>
      (List.mem_append.1 hψ).elim (hs.data.bdd i v ψ) (hs.data.bdd' i v ψ)
    rw [e]
    exact ⟨⟨phys_meas (fun ψ hψ => (hc ψ hψ).1) _, phys_mem hc _ _ _⟩, fun h' => absurd h' h⟩

/-- **The arguments as vectors**, by slot; zero off the segment. -/
def attz (g H : ℕ) (Z : ℝ) (L : GridLattice) (V Q : GridCell) (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool))
    (M M' : Fin 4 → List Bool → List (ℝ → ℂ)) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (p : Fin 3) (u : List Bool) (s : Fin 4) :
    Vec (Ky g H Z ⊕ ℕ) :=
  if u ++ wo L V Q ∈ G then
    if rl p (σ.symm s) then pv g H Z (cls (nrm (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u)
      (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q))))
    else bv g H Z (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u) s
      (lsT M M' L₂ L₃ (σ.symm s) (u ++ wo L V Q))
        (hco G (cellLeft L V) (L.scale V.1) (f (σ.symm s)) (M (σ.symm s) (u ++ wo L V Q)) (M' (σ.symm s) (u ++ wo L V Q)) (u ++ wo L V Q))
  else 0

variable {H : ℕ} {Z : ℝ}

theorem attz_fre (p : Fin 3) (u : List Bool) (s : Fin 4) : attz g H Z L V Q σ f G M M' L₂ L₃ K p u s ∈ Fre (Ky g H Z) 0 := by
  unfold attz
  by_cases h : u ++ wo L V Q ∈ G
  · rw [if_pos h]
    by_cases h1 : rl p (σ.symm s)
    · rw [if_pos h1]
      exact pv_fre _
    · rw [if_neg h1]
      exact bv_fre _ _ _
  · rw [if_neg h]
    exact Submodule.zero_mem _

/-- The cells below `Q` and below `V`. -/
theorem ca_below (hQ : cellInterval L Q ⊆ cellInterval L V) (u : List Bool) :
    ca (cellLeft L Q) (L.scale Q.1) u = ca (cellLeft L V) (L.scale V.1) (u ++ wo L V Q) ∧
      cr (L.scale Q.1) u = cr (L.scale V.1) (u ++ wo L V Q) := by
  rw [← ca_wo hQ, ← cr_wo hQ]
  exact ⟨ca_app _ _ _ _, cr_app _ _ _⟩

/-- **The size of the vectors.** -/
theorem attz_norm (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (p : Fin 3)
    (u : List Bool) (s : Fin 4) : ‖attz g H Z L V Q σ f G M M' L₂ L₃ K p u s‖ ≤ (⌊Real.exp Λ⌋₊ : ℝ) * (Real.exp K + 1) + 2 := by
  have h0 : (0 : ℝ) ≤ (⌊Real.exp Λ⌋₊ : ℝ) * (Real.exp K + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.exp_pos (K : ℝ)])
  unfold attz
  by_cases h : u ++ wo L V Q ∈ G
  · rw [if_pos h]
    by_cases h1 : rl p (σ.symm s)
    · obtain ⟨e1, e2⟩ := ca_below hQ u
      rw [if_pos h1, pv_norm, e1, e2]
      have h2 := (arg_ok hs p (σ.symm s) h).2 h1
      linarith
    · rw [if_neg h1]
      have hc : ∀ ψ ∈ lsT M M' L₂ L₃ (σ.symm s) (u ++ wo L V Q), ψ.2 ∈ ColB (Real.exp K) := fun ψ hψ =>
        (List.mem_append.1 (lsT_mem hs.data.e₂ hs.data.e₃ hψ)).elim (hs.data.bdd _ _ ψ.2) (hs.data.bdd' _ _ ψ.2)
      refine (bv_norm (Real.exp_pos _).le hc s (fun j => hco_le (hs.data.two _) _ _ _ j) _ _).trans ?_
      have h2 : ((lsT M M' L₂ L₃ (σ.symm s) (u ++ wo L V Q)).length : ℝ) ≤ (⌊Real.exp Λ⌋₊ : ℝ) := by
        rw [lsT_len hs.data.e₂ hs.data.e₃]
        exact_mod_cast hs.data.len _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [Real.exp_pos (K : ℝ)] : (0 : ℝ) ≤ Real.exp K + 1)
      linarith
  · rw [if_neg h, norm_zero]
    linarith

/-- **The physical parts of the vectors are the arguments.** -/
theorem attz_phys (hg : 1 ≤ g) (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (p : Fin 3) {u : List Bool}
    (hu : u ++ wo L V Q ∈ G) (s : Fin 4) : crd (attz g ⌊Real.exp Λ⌋₊ (Real.exp K) L V Q σ f G M M' L₂ L₃ K p u s) none =
      cls (nrm (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u)
        (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q))) := by
  unfold attz
  rw [if_pos hu]
  by_cases h1 : rl p (σ.symm s)
  · rw [if_pos h1]
    exact pv_phys _
  · have e : arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q) =
        Bar G (cellLeft L V) (L.scale V.1) (f (σ.symm s)) (M (σ.symm s)) (M' (σ.symm s)) (u ++ wo L V Q) := if_neg h1
    have h2 := bv_phys (l := lsT M M' L₂ L₃ (σ.symm s) (u ++ wo L V Q)) hg
      (fun ψ hψ => (List.mem_append.1 (lsT_mem hs.data.e₂ hs.data.e₃ hψ)).elim (hs.data.nice _ _ ψ.2) (hs.data.nice' _ _ ψ.2))
      (fun ψ hψ => (List.mem_append.1 (lsT_mem hs.data.e₂ hs.data.e₃ hψ)).elim (hs.data.bdd _ _ ψ.2) (hs.data.bdd' _ _ ψ.2)) s
      (hco G (cellLeft L V) (L.scale V.1) (f (σ.symm s)) (M (σ.symm s) (u ++ wo L V Q)) (M' (σ.symm s) (u ++ wo L V Q)) (u ++ wo L V Q))
      (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u)
    rw [lsT_snd hs.data.e₂ hs.data.e₃] at h2
    rw [if_neg h1, e]
    exact h2

end Args

/-! ### Active cells on a path -/

theorem actc_le {Act : Set (List Bool)} : ∀ (u : List Bool) (E : Finset (List Bool)), (∀ v ∈ Act, v <:+ u → v ∈ E) → actc Act u ≤ E.card
  | [], E, h => by
    show (if ([] : List Bool) ∈ Act then 1 else 0) ≤ E.card
    by_cases h1 : ([] : List Bool) ∈ Act
    · rw [if_pos h1]
      exact card_pos.2 ⟨[], h [] h1 (List.suffix_refl _)⟩
    · rw [if_neg h1]
      exact Nat.zero_le _
  | b :: u, E, h => by
    show (if b :: u ∈ Act then 1 else 0) + actc Act u ≤ E.card
    have h1 : actc Act u ≤ (E.erase (b :: u)).card := actc_le u _ fun v hv hvu => by
      refine mem_erase.2 ⟨fun e => ?_, h v hv (hvu.trans (List.suffix_cons b u))⟩
      have h2 := hvu.length_le
      rw [e, List.length_cons] at h2
      omega
    by_cases h2 : b :: u ∈ Act
    · have h3 := card_erase_add_one (h _ h2 (List.suffix_refl _))
      rw [if_pos h2]
      omega
    · rw [if_neg h2, Nat.zero_add]
      exact h1.trans (card_erase_le)

/-- **The multiplicity of the active cells.** -/
theorem act_mult (hS : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {B : ℝ}
    (hm : ∀ x ∈ cellInterval L Q, ((S.filter fun I => x ∈ cellInterval L I).card : ℝ) ≤ B) (u : List Bool) :
    actc (wT L S Q) u ≤ ⌈B⌉₊ := by
  have hr := L.scale_pos Q.1
  -- a point of the cell of `u`
  obtain ⟨x, hx⟩ : ∃ x, x ∈ CC (cellLeft L Q) (L.scale Q.1) u :=
    ⟨ca (cellLeft L Q) (L.scale Q.1) u, le_refl _, by linarith [cr_pos hr u]⟩
  refine (actc_le u ((S.filter fun I => x ∈ cellInterval L I).image (wo L Q)) ?_).trans (card_image_le.trans ?_)
  · rintro v ⟨I, hI, rfl⟩ hvu
    refine mem_image_of_mem _ (mem_filter.2 ⟨hI, ?_⟩)
    rw [← iv_wo (hS I hI)]
    exact cc_suffix hr hvu hx
  · have hxQ : x ∈ cellInterval L Q := MeanZero.cc_sub_root hr u hx
    exact_mod_cast (hm x hxQ).trans (Nat.le_ceil B)

/-! ### Stopped cells -/

/-- **Failing words as stopped cells** of the final reduction. -/
theorem stop_words {e : ℝ} (he : e < 1) (𝒟 : Finset (List Bool)) (h : ∑ v ∈ 𝒟, cr (L.scale Q.1) v ≤ e * L.scale Q.1) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ e * L.scale Q.1 ∧
      ∀ I : GridCell, cellInterval L I ⊆ cellInterval L Q → (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) → ∀ v ∈ 𝒟, ¬ v <:+ wo L Q I := by
  have hr := L.scale_pos Q.1
  choose cell h1 h2 using fun v => cell_of L Q v
  have hlen : ∀ v, L.scale (cell v).1 = cr (L.scale Q.1) v := fun v => by
    rw [← cr_wo (h1 v), h2]
  have hsum : ∑ J ∈ 𝒟.image cell, L.scale J.1 = ∑ v ∈ 𝒟, cr (L.scale Q.1) v := by
    rw [sum_image]
    · exact sum_congr rfl fun v _ => hlen v
    · intro v _ v' _ hvv
      rw [← h2 v, ← h2 v', hvv]
  refine ⟨𝒟.image cell, ?_, hsum.le.trans h, ?_⟩
  · intro J hJ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hJ
    refine ⟨h1 v, ?_⟩
    have h3 : cr (L.scale Q.1) v ≤ e * L.scale Q.1 :=
      (single_le_sum (f := fun v => cr (L.scale Q.1) v) (fun u _ => (cr_pos hr u).le) hv).trans h
    have h4 : e * L.scale Q.1 < 1 * L.scale Q.1 := mul_lt_mul_of_pos_right he hr
    refine lt_of_le_of_ne (depth_le (h1 v)) fun h5 => ?_
    have h6 := hlen v
    rw [← h5] at h6
    linarith
  · intro I hI hno v hv hvI
    refine hno ⟨cell v, mem_image_of_mem _ hv, ?_⟩
    rw [← iv_wo hI, ← iv_wo (h1 v), h2]
    exact cc_suffix hr hvI

/-! ### The sizes -/

theorem exp_qp {t x : ℝ} {k : ℕ} (h : t ≤ k * (1 + x) ^ k) : Real.exp t ≤ qp k x := Real.exp_le_exp.2 h

/-- The sizes of the base data, for the parameter `x ≥ K`. -/
theorem sizes (m : ℕ) {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : (K : ℝ) ≤ x) :
    2 ≤ ⌊Real.exp ((K : ℝ) ^ m)⌋₊ ∧ ((⌊Real.exp ((K : ℝ) ^ m)⌋₊ : ℕ) : ℝ) ≤ qp (m + 10) x ∧
      ((⌈Real.exp (4 * (K : ℝ) ^ m)⌉₊ : ℕ) : ℝ) ≤ qp (m + 10) x ∧ Real.exp K ≤ qp (m + 10) x ∧ Real.exp x ≤ qp (m + 10) x ∧
        ((⌊Real.exp ((K : ℝ) ^ m)⌋₊ : ℕ) : ℝ) * (Real.exp K + 1) + 2 ≤ qp (m + 10) x := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (K : ℝ) ^ m := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 + x) ^ (m + 10) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    exact one_le_pow₀ hK1
  have t1 : Λ ≤ T := by
    rw [hΛ, hT]
    exact (pow_le_pow_left₀ (by linarith) (by linarith) m).trans (pow_le_pow_right₀ hx1 (Nat.le_add_right _ _))
  have t2 : 1 + x ≤ T := by
    rw [hT]
    exact le_self_pow₀ hx1 (by omega)
  have key : ∀ {t : ℝ}, t ≤ 10 * T → Real.exp t ≤ qp (m + 10) x := by
    intro t ht
    refine exp_qp (ht.trans ?_)
    rw [← hT]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← hΛ]
  have hfl : ((⌊Real.exp Λ⌋₊ : ℕ) : ℝ) ≤ Real.exp Λ := Nat.floor_le (Real.exp_pos _).le
  refine ⟨?_, hfl.trans (key (by linarith)), ?_, key (by linarith), key (by linarith), ?_⟩
  · refine Nat.le_floor ?_
    have h1 := Real.add_one_le_exp Λ
    push_cast
    linarith
  · have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (4 * Λ)).le).le
    have h2 : (1 : ℝ) ≤ Real.exp (4 * Λ) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (4 * Λ + 1) = Real.exp (4 * Λ) * Real.exp 1 := Real.exp_add _ _
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h5 : Real.exp (4 * Λ) * 2 ≤ Real.exp (4 * Λ) * Real.exp 1 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    have h6 : Real.exp (4 * Λ + 1) ≤ qp (m + 10) x := key (by linarith)
    linarith
  · have e1 : (1 : ℝ) ≤ Real.exp Λ := Real.one_le_exp (by linarith)
    have e2 : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (by linarith)
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have h5 : ((⌊Real.exp Λ⌋₊ : ℕ) : ℝ) * (Real.exp K + 1) ≤ Real.exp Λ * (2 * Real.exp K) :=
      mul_le_mul hfl (by linarith) (by linarith) (Real.exp_pos _).le
    have h6 : (1 : ℝ) ≤ Real.exp Λ * Real.exp K := by
      have h7 := mul_le_mul e1 e2 zero_le_one (Real.exp_pos Λ).le
      linarith
    have h7 : Real.exp (Λ + K + 3) = Real.exp Λ * Real.exp K * Real.exp 3 := by rw [Real.exp_add, Real.exp_add]
    have h8 : Real.exp Λ * Real.exp K * 4 ≤ Real.exp Λ * Real.exp K * Real.exp 3 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h9 : Real.exp (Λ + K + 3) ≤ qp (m + 10) x := key (by linarith)
    linarith

/-! ### Proposition 6.8 for one attempt -/

/-- The bound `D_base` for the counts and the complexities of the base columns. -/
def Hs (m K : ℕ) : ℕ := ⌊Real.exp ((K : ℝ) ^ m)⌋₊

/-- The bound for the number of active cells on a path. -/
def Ms (m K : ℕ) : ℕ := ⌈Real.exp (4 * (K : ℝ) ^ m)⌉₊

/-- The bound for the size of the arguments. -/
def Ys (m K : ℕ) : ℝ := (Hs m K : ℝ) * (Real.exp K + 1) + 2

/-- **The data of Proposition 6.8 for one attempt** with root `Q` and the active cells `S`: the base columns below `Q`, the tree of vertices with
the delays `X₁, X₂`, the kernels, the arguments of the pattern `p`, and the active words outside the failing words `𝒟`. -/
def attD (m K P d1 Hed Kd : ℕ) (hd : 10 ≤ dL d1 (Hs m K)) (L : GridLattice) (V Q : GridCell) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ)
    (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool)) {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
    {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} (h : ∀ t i b u, prt M L₂ L₃ t i u <+: prt M L₂ L₃ t i (b :: u))
    (h' : ∀ i b u, M' i u <+: M' i (b :: u)) (p : Fin 3) {b : ℕ}
    (X₁ X₂ : Fin (dL d1 (Hs m K)) → Vx b (nV (Hs m K)) → ℕ) (𝒟 : Finset (List Bool)) :
    Catalog.Dat (Ky 5 (Hs m K) (Real.exp K)) (Vy (3 * Hs m K)) (ℕ × Mask.GroupData) :=
  (attB 5 (Hs m K) (Real.exp K) h h' σ (wo L V Q)).dat
    ((attB 5 (Hs m K) (Real.exp K) h h' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m K)) Hed Kd (pM P (dL d1 (Hs m K))) (dL d1 (Hs m K)) hd)
      X₁ X₂ (cellLeft L Q) (L.scale Q.1) (wW L Q S w) (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (ret (wT L S Q) 𝒟) P

/-- **Proposition 6.8 for one attempt of Section 10.1.**  `Λ = K^m` is the logarithm of `D_base`; `x ≥ K` is the accuracy, and the number `P` of
pads is at most `e^x`.  The constants `d1, Kn, K₁` depend only on `m`, on the constant of the kernels, on `ε` and (only `K₁`) on `Kx`.  On every attempt with root `Q`
there are delays `X₁, X₂`, first failing words `𝒟`, stopped cells `St` of total length at most `ε |Q|`, and a main catalog, such that outside
the stopped cells the active form is the localized sum (14) over the leaves and groups, up to a total error `e^{-x} |Q|`. -/
theorem attempt_loc {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ d1 Kn : ℕ, ∀ Kx : ℕ,
    ∃ K₁ : ℕ,
    ∀ (K P : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x → 0 < P → (P : ℝ) ≤ Real.exp x → ∃ Hed : ℕ, 3 * Hs m K ≤ Hed ∧
      (Hed : ℝ) ≤ qp K₁ x ∧ ∀ (hd : 10 ≤ dL d1 (Hs m K)) (Kd : ℕ), 1 ≤ Kd →
        ∀ {qe η : ℝ} {N : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)}
          {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
          {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} (hs : SegSet c0 C0 qe 5 K N ((K : ℝ) ^ m) η L V S₀ w σ f Y G M M' L₂ L₃),
          cellInterval L Q ⊆ cellInterval L V → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) → ∀ p : Fin 3,
          ∃ (b : ℕ) (X₁ X₂ : Fin (dL d1 (Hs m K)) → Vx b (nV (Hs m K)) → ℕ) (𝒟 : Finset (List Bool)) (St : Finset GridCell),
            (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ ε * L.scale Q.1 ∧
            (∀ I ∈ S, (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) → wo L Q I ∈ ret (wT L S Q) 𝒟) ∧
            (∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ b ∧ ¬ ((attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree
              (L.scale Q.1) (dM (Hs m K)) Hed Kd (pM P (dL d1 (Hs m K))) (dL d1 (Hs m K)) hd).Bad X₁ X₂ u) ∧
            (∀ i : Fin 4, ¬ rl p i → (attD m K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5
              (3 * Hs m K) (Ms m K) (nV (Hs m K)) (DK C0) (max (Real.exp K) 1 ^ 2) (nV (Hs m K)) (Ys m K ^ 4) (pM P (dL d1 (Hs m K)))) ∧
            ∃ (nn : ℕ → ℝ) (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m K) → TagGraph.TagT))),
              nn ((dL d1 (Hs m K)) ^ 30 + 4) ≤ qp K₁ x ∧ 1 ≤ nn ((dL d1 (Hs m K)) ^ 30 + 4) ∧ (∀ b u, cat u <+: cat (b :: u)) ∧
              (∀ u R, (cntle Lab.rank R (cat u) : ℝ) ≤ nn R) ∧
              (∀ u, ((cat u).length : ℝ) ≤ nn ((dL d1 (Hs m K)) ^ 30 + 4)) ∧
              (∀ u, ∀ c ∈ cat u, IsRes c.res ∧ c.vtx.1 ∈ (attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).vl u) ∧
              (∃ τ₂ : ℝ, 0 ≤ τ₂ ∧ τ₂ * (qp Kx x * nn ((dL d1 (Hs m K)) ^ 30 + 4)) ≤ 1 ∧
                Sslot (Subtype.val : Vy (3 * Hs m K) → TagGraph.TagT) 5 (3 * Hs m K) (fun s => L.scale Q.1 * (2 : ℝ) ^ (-s)) (dM (Hs m K)) Hed Kd
                  τ₂ ∧ (attD m K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m K)
                    (nV (Hs m K)) (DK C0) (max (Real.exp K) 1 ^ 2) (nV (Hs m K)) x Kn nn cat τ₂) ∧
              ∑ I ∈ S.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), L.scale I.1 * ‖actF L V w σ f G M M' L₂ L₃ K p I -
                (attD m K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).total (σ 0)
                  (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) (wo L Q I) (cat (wo L Q I))‖ ≤ Real.exp (-x) * L.scale Q.1 := by
  obtain ⟨d1, Kn, H⟩ := seg_loc (g := 5) le_rfl (DK C0) (m + 10) hε
  refine ⟨d1, Kn, ?_⟩
  intro Kx
  obtain ⟨K₁, H⟩ := H Kx
  refine ⟨K₁, ?_⟩
  intro K P x hK hx hP hPx
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes m hK hx
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg K) hx
  have hY1 : 1 ≤ Ys m K := by
    have h1 : (0 : ℝ) ≤ (Hs m K : ℝ) * (Real.exp K + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.exp_pos (K : ℝ)])
    unfold Ys
    linarith
  have hM1 : 1 ≤ Ms m K := Nat.ceil_pos.2 (Real.exp_pos _)
  obtain ⟨Hed, e1, e2, H⟩ := H x (Hs m K) (Hs m K) P (Ms m K) (Real.exp K) (Ys m K) hx0 s1 hP hM1 hY1 s2 s2 (hPx.trans s5) s3 s4 s6
  refine ⟨Hed, e1, e2, ?_⟩
  intro hd Kd hKd qe η N L V Q S₀ S w σ f Y G M M' L₂ L₃ hs hQ hSS hSQ p
  have hr := L.scale_pos Q.1
  -- the depth of the tree
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = S.sup fun I => (wo L Q I).length := ⟨_, rfl⟩
  have hword : ∀ I ∈ S, wo L Q I ++ wo L V Q ∈ G := fun I hI => by
    rw [← wo_app hQ (hSQ I hI)]
    exact hs.word I (hSS hI)
  have hdep : ∀ u ∈ wT L S Q, u.length ≤ b := by
    rintro _ ⟨I, hI, rfl⟩
    rw [hb]
    exact le_sup (f := fun I => (wo L Q I).length) hI
  have hmul : ∀ u, actc (wT L S Q) u ≤ Ms m K := fun u => by
    refine act_mult hSQ (fun y hy => ?_) u
    refine le_trans ?_ (hs.mult y (hQ hy))
    exact_mod_cast card_le_card (filter_subset_filter _ hSS)
  have hker : ∀ u ∈ wT L S Q, Admissible (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u) (DK C0) (wW L Q S w u) := by
    rintro _ ⟨I, hI, rfl⟩
    rw [ca_wo (hSQ I hI), cr_wo (hSQ I hI), wW_eq hSQ hI]
    exact adm_cell hc0 hC0 (hs.adm I (hSS hI))
  have hlen : ∀ i u, ((attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls i u).length ≤ Hs m K := fun i u =>
    (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans (hs.data.len (σ.symm i) (u ++ wo L V Q))
  obtain ⟨X₁, X₂, 𝒟, _, h2, h3, h4⟩ := H hd Kd hKd (a := cellLeft L Q) hr (attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
    hlen b (wT L S Q) hdep hmul (wW L Q S w) hker
  obtain ⟨St, t1, t2, t3⟩ := stop_words (L := L) (Q := Q) hε1 𝒟 h2
  have hret : ∀ I ∈ S, (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) → wo L Q I ∈ ret (wT L S Q) 𝒟 := fun I hI hno =>
    ⟨wT_mem hI, t3 I (hSQ I hI) hno⟩
  -- the arguments
  have hguard : ∀ i : Fin 4, ¬ rl p i → ∀ u ∈ wT L S Q, ∃ (l : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ),
      l ⊆ (attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls (σ i) u ∧
        attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p u (σ i) =
          bv 5 (Hs m K) (Real.exp K) (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u) (σ i) l c := by
    rintro i hi _ ⟨I, hI, rfl⟩
    have h5 : ¬ rl p (σ.symm (σ i)) := by
      rw [σ.symm_apply_apply]
      exact hi
    refine ⟨lsT M M' L₂ L₃ (σ.symm (σ i)) (wo L Q I ++ wo L V Q),
      hco G (cellLeft L V) (L.scale V.1) (f (σ.symm (σ i))) (M (σ.symm (σ i)) (wo L Q I ++ wo L V Q)) (M' (σ.symm (σ i)) (wo L Q I ++ wo L V Q))
        (wo L Q I ++ wo L V Q), fun ψ hψ => hψ, ?_⟩
    unfold attz
    rw [if_pos (hword I hI), if_neg h5]
  have k1 : ∀ i : Fin 4, ¬ rl p i → (attD m K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5
      (3 * Hs m K) (Ms m K) (nV (Hs m K)) (DK C0) (max (Real.exp K) 1 ^ 2) (nV (Hs m K)) (Ys m K ^ 4) (pM P (dL d1 (Hs m K))) := fun i hi =>
    (h4 (σ i) (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (fun u s => attz_fre p u s) (fun u s => attz_norm hs hQ p u s)
      (hguard i hi)).1
  obtain ⟨_, nn, cat, k2, k2', k3, k4, k4', k6', k7', k5⟩ := h4 (σ 0) (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p)
    (fun u s => attz_fre p u s) (fun u s => attz_norm hs hQ p u s) (hguard 0 (rl_0 p))
  have hfail : ∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ b ∧ ¬ ((attB 5 (Hs m K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree
      (L.scale Q.1) (dM (Hs m K)) Hed Kd (pM P (dL d1 (Hs m K))) (dL d1 (Hs m K)) hd).Bad X₁ X₂ u := fun u hu => ⟨hdep u hu.1, by
    have h := h3 u hu u.length le_rfl
    rwa [Sec6.sfx_self u le_rfl] at h⟩
  refine ⟨b, X₁, X₂, 𝒟, St, t1, t2, hret, hfail, k1, nn, cat, k2, k2', k3, k4, k4', k6', k7', ?_⟩
  -- the sum over the cells is a sum over the words
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) := ⟨_, rfl⟩
  have hTS : ∀ I ∈ T, I ∈ S ∧ ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J := fun I hI => by
    rw [hT] at hI
    exact mem_filter.1 hI
  have k6 := k5 (T.image (wo L Q)) fun u hu => by
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hu
    exact hret I (hTS I hI).1 (hTS I hI).2
  rw [← hT]
  rw [sum_image fun I hI J hJ e => wo_inj (hSQ I (hTS I hI).1) (hSQ J (hTS J hJ).1) e] at k6
  refine le_trans (le_of_eq (sum_congr rfl fun I hI => ?_)) k6
  have hIS := (hTS I hI).1
  have hw := hword I hIS
  have hadm : Admissible (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (DK C0) (w I) := by
    rw [ca_wo (hSQ I hIS), cr_wo (hSQ I hIS)]
    exact adm_cell hc0 hC0 (hs.adm I (hSS hIS))
  -- the form at one cell
  have hF : actF L V w σ f G M M' L₂ L₃ K p I = fv (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I))
      (wW L Q S w (wo L Q I)) (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p (wo L Q I)) := by
    obtain ⟨h, hh⟩ : ∃ h : Fin 4 → ℝ → ℂ, h = fun s => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (wo L Q I ++ wo L V Q) :=
      ⟨_, rfl⟩
    have hh' : ∀ s, h s = arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (wo L Q I ++ wo L V Q) := fun s => by rw [hh]
    have h1 : (fun s => crd (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p (wo L Q I) s) none) =
        fun s => cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (h s)) := by
      funext s
      rw [hh']
      exact attz_phys (by norm_num) hs p hw s
    have h2 : ∀ s, L2 (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (h s) := by
      intro s
      obtain ⟨g1, g2⟩ := ca_below hQ (wo L Q I)
      rw [g1, g2, hh']
      exact (arg_ok hs p (σ.symm s) hw).1
    have h3 : ∀ i, h (σ i) = arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (wo L V I) := by
      intro i
      rw [hh', wo_app hQ (hSQ I hIS), σ.symm_apply_apply]
    show _ = fl _ _ _ fun s => crd (attz 5 (Hs m K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p (wo L Q I) s) none
    rw [h1, wW_eq hSQ hIS, fl_cls (cr_pos hr _) hadm h2, form_eq_FF _ _ σ h, h3, h3, h3, h3, cr_wo (hSQ I hIS)]
    exact actF_eq p I
  rw [hF, ← cr_wo (hSQ I hIS)]
  rfl

end

end TrilinearHilbert.Manuscript.Sec10
