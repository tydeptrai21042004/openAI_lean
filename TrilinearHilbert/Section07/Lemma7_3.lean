/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Proposition5_6
import TrilinearHilbert.Section06.Lemma6_5
import TrilinearHilbert.Section06.Lemma6_7

/-!
# Lemma 7.3 (p. 58): variation on certified endpoint cells

## Contents

1. Lemma 7.3 (p. 58): increments of nested projections on a collection of depth intervals
2. Lemma 7.3 (p. 58): restrictions to unions of cells and the direct sums of local projections
3. Lemma 7.3 (p. 58): Lemma 3.4 for direct sums of local projections
4. Lemma 7.3 (p. 58): usable endpoint spaces and Bessel bounds across groups
5. Lemma 7.3 (p. 58): variation on certified endpoint cells
-/

/-!
# Lemma 7.3 (p. 58): increments of nested projections on a collection of depth intervals

The abstract part of the proof.  `P n f` are orthogonal projections, nested in the depth `n` for every layer `f`
(`Catalog.Nest`), and `[r k, t k]` are finitely many depth intervals such that every unit step lies in at most `M` of them.

* `pyth` — Pythagoras for finitely many orthogonal vectors;
* `dl_orth` — unit increments at different depths are orthogonal;
* `Ov r t M` — the overlap multiplicity; `M = 1` for disjoint intervals;
* **`inc_adj`** — `‖∑_k (P_{t k} - P_{r k}) u_k‖² ≤ M ∑_k ‖u_k‖²`: no interval coloring is needed;
* `dual_rows` — a synthesis bound is a Bessel bound for the adjoint rows;
* **`inc_rows`** — `∑_k ‖(P_{t k} - P_{r k}) x‖² ≤ M ‖x‖²`;
* `step_split` — one step of the telescoping of `B'_t - B'_r`: a left contraction, the changed middle factor, and the
  factors to its right evaluated at `r`;
* **`act_var`** — the telescoped sum, from a bound for the middle increments with the right factors inserted.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset
open Catalog (Nest act act_nil act_true act_false nest_energy nest_contract)

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*} {P : ℕ → 𝓕 → X →L[ℂ] X}

/-! ### Orthogonal increments -/

/-- Pythagoras. -/
theorem pyth {ι : Type*} (s : Finset ι) {v : ι → X}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (inner ℂ (v i) (v j) : ℂ) = 0) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, norm_zero, zero_pow two_ne_zero]
  | insert i s hi ih =>
    have h0 : (inner ℂ (v i) (∑ j ∈ s, v j) : ℂ) = 0 := by
      rw [inner_sum]
      refine sum_eq_zero fun j hj => h i (mem_insert_self i s) j (mem_insert_of_mem hj) fun e => hi ?_
      rw [e]
      exact hj
    have h1 := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [sum_insert hi, sum_insert hi, norm_add_sq (𝕜 := ℂ), h0, h1, map_zero, mul_zero, add_zero]

/-- The larger projection fixes the range of the smaller one. -/
theorem nest_up (hP : Nest P) (f : 𝓕) {a b : ℕ} (hab : a ≤ b) (x : X) : P b f (P a f x) = P a f x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [hP.sym b f (P a f x) y, hP.sym a f x (P b f y), hP.nest f a b hab y, ← hP.sym a f x y]

theorem dl_lt (hP : Nest P) (f : 𝓕) {n n' : ℕ} (hn : n < n') (x y : X) :
    (inner ℂ (P (n + 1) f x - P n f x) (P (n' + 1) f y - P n' f y) : ℂ) = 0 := by
  have h1 : P (n + 1) f (P (n' + 1) f y - P n' f y) = 0 := by
    rw [map_sub, hP.nest f (n + 1) (n' + 1) (by omega), hP.nest f (n + 1) n' (by omega), sub_self]
  have h2 : P n f (P (n' + 1) f y - P n' f y) = 0 := by
    rw [map_sub, hP.nest f n (n' + 1) (by omega), hP.nest f n n' (by omega), sub_self]
  rw [inner_sub_left, hP.sym (n + 1) f x, hP.sym n f x, h1, h2, inner_zero_right, sub_self]

/-- **Unit increments at different depths are orthogonal.** -/
theorem dl_orth (hP : Nest P) (f : 𝓕) {n n' : ℕ} (hn : n ≠ n') (x y : X) :
    (inner ℂ (P (n + 1) f x - P n f x) (P (n' + 1) f y - P n' f y) : ℂ) = 0 := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact dl_lt hP f h x y
  · rw [← inner_conj_symm, dl_lt hP f h y x, map_zero]

theorem P_le (hP : Nest P) (n : ℕ) (f : 𝓕) (x : X) : ‖P n f x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (nest_contract hP n f x) (norm_nonneg _)

/-- The complement of a projection is a contraction. -/
theorem Q_le (hP : Nest P) (n : ℕ) (f : 𝓕) (x : X) : ‖x - P n f x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h0 : (inner ℂ (x - P n f x) (P n f x) : ℂ) = 0 := by
    rw [← hP.sym n f (x - P n f x) x, map_sub, hP.idem, sub_self, inner_zero_left]
  have h1 := norm_add_sq (𝕜 := ℂ) (x - P n f x) (P n f x)
  rw [sub_add_cancel, h0, map_zero, mul_zero, add_zero] at h1
  rw [h1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- An increment is a contraction. -/
theorem inc_le (hP : Nest P) (f : 𝓕) {a b : ℕ} (hab : a ≤ b) (x : X) : ‖P b f x - P a f x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [nest_energy hP f hab x]
  linarith [nest_contract hP b f x, sq_nonneg ‖P a f x‖]

/-- Words are contractions. -/
theorem act_le (hP : Nest P) (n : ℕ) (x : X) : ∀ w : List (𝓕 × Bool), ‖act (P n) w x‖ ≤ ‖x‖
  | [] => le_rfl
  | (f, true) :: w => by
    rw [act_true]
    exact (P_le hP n f _).trans (act_le hP n x w)
  | (f, false) :: w => by
    rw [act_false]
    exact (Q_le hP n f _).trans (act_le hP n x w)

/-! ### Collections of depth intervals -/

section Intervals

variable {κ : Type*} [Fintype κ] {r t : κ → ℕ} {M : ℕ}

/-- **Overlap multiplicity**: every unit step of the depth lies in at most `M` of the intervals `[r k, t k]`. -/
def Ov (r t : κ → ℕ) (M : ℕ) : Prop := ∀ n, (univ.filter fun k => r k ≤ n ∧ n < t k).card ≤ M

/-- Disjoint intervals have multiplicity one. -/
theorem ov_disj (h : ∀ k k', k ≠ k' → t k ≤ r k' ∨ t k' ≤ r k) : Ov r t 1 := by
  intro n
  refine card_le_one.2 fun k hk k' hk' => ?_
  have h1 := (mem_filter.1 hk).2
  have h2 := (mem_filter.1 hk').2
  by_contra hne
  rcases h k k' hne with h3 | h3 <;> omega

/-- **The increments on the intervals, with inputs depending on the interval.** -/
theorem inc_adj (hP : Nest P) (f : 𝓕) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) (u : κ → X) :
    ‖∑ k, (P (t k) f (u k) - P (r k) f (u k))‖ ^ 2 ≤ M * ∑ k, ‖u k‖ ^ 2 := by
  classical
  obtain ⟨H, hH⟩ : ∃ H, ∀ k, t k ≤ H := ⟨univ.sup t, fun k => le_sup (mem_univ k)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → X → X, ∀ n x, δ n x = P (n + 1) f x - P n f x :=
    ⟨fun n x => P (n + 1) f x - P n f x, fun _ _ => rfl⟩
  have orth : ∀ n n', n ≠ n' → ∀ x y, (inner ℂ (δ n x) (δ n' y) : ℂ) = 0 := by
    intro n n' hn x y
    rw [hδ, hδ]
    exact dl_orth hP f hn x y
  -- the increments are sums of unit increments
  have tel : ∀ k x, P (t k) f x - P (r k) f x = ∑ n ∈ range H, if r k ≤ n ∧ n < t k then δ n x else 0 := by
    intro k x
    have e : (range H).filter (fun n => r k ≤ n ∧ n < t k) = Ico (r k) (t k) := by
      ext n
      rw [mem_filter, mem_range, mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨h.2.trans_le (hH k), h⟩⟩
    have h1 : ∑ n ∈ Ico (r k) (t k), (P (n + 1) f x - P n f x) = P (t k) f x - P (r k) f x :=
      sum_Ico_sub (fun n => P n f x) (hrt k)
    rw [← sum_filter, e, ← h1]
    exact sum_congr rfl fun n _ => (hδ n x).symm
  obtain ⟨U, hU⟩ : ∃ U : ℕ → X, ∀ n, U n = ∑ k, if r k ≤ n ∧ n < t k then u k else 0 :=
    ⟨fun n => ∑ k, if r k ≤ n ∧ n < t k then u k else 0, fun _ => rfl⟩
  have s2 : ∀ n, δ n (U n) = ∑ k, if r k ≤ n ∧ n < t k then δ n (u k) else 0 := by
    intro n
    rw [hU, hδ, map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : r k ≤ n ∧ n < t k
    · rw [if_pos h, if_pos h, hδ]
    · rw [if_neg h, if_neg h, map_zero, map_zero, sub_zero]
  have s1 : ∑ k, (P (t k) f (u k) - P (r k) f (u k)) = ∑ n ∈ range H, δ n (U n) := by
    rw [sum_congr rfl fun k _ => tel k (u k), sum_comm]
    exact sum_congr rfl fun n _ => (s2 n).symm
  have s3 : ‖∑ n ∈ range H, δ n (U n)‖ ^ 2 = ∑ n ∈ range H, ‖δ n (U n)‖ ^ 2 :=
    pyth _ fun n _ n' _ hn => orth n n' hn _ _
  -- at most `M` intervals contain a unit step
  have s4 : ∀ n, ‖δ n (U n)‖ ^ 2 ≤ M * ∑ k, if r k ≤ n ∧ n < t k then ‖δ n (u k)‖ ^ 2 else 0 := by
    intro n
    rw [s2 n, ← sum_filter, ← sum_filter]
    calc ‖∑ k ∈ univ.filter (fun k => r k ≤ n ∧ n < t k), δ n (u k)‖ ^ 2
        ≤ (∑ k ∈ univ.filter (fun k => r k ≤ n ∧ n < t k), ‖δ n (u k)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((univ.filter fun k => r k ≤ n ∧ n < t k).card : ℝ) *
            ∑ k ∈ univ.filter (fun k => r k ≤ n ∧ n < t k), ‖δ n (u k)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ M * ∑ k ∈ univ.filter (fun k => r k ≤ n ∧ n < t k), ‖δ n (u k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hov n)) (sum_nonneg fun _ _ => sq_nonneg _)
  have s5 : ∀ k, ∑ n ∈ range H, (if r k ≤ n ∧ n < t k then ‖δ n (u k)‖ ^ 2 else 0) ≤ ‖u k‖ ^ 2 := by
    intro k
    have h1 : ∑ n ∈ range H, (if r k ≤ n ∧ n < t k then ‖δ n (u k)‖ ^ 2 else 0) =
        ‖P (t k) f (u k) - P (r k) f (u k)‖ ^ 2 := by
      have h2 : ‖∑ n ∈ range H, (if r k ≤ n ∧ n < t k then δ n (u k) else 0)‖ ^ 2 =
          ∑ n ∈ range H, ‖if r k ≤ n ∧ n < t k then δ n (u k) else 0‖ ^ 2 := by
        refine pyth _ fun n _ n' _ hn => ?_
        by_cases h : r k ≤ n ∧ n < t k
        · by_cases h' : r k ≤ n' ∧ n' < t k
          · rw [if_pos h, if_pos h']
            exact orth n n' hn _ _
          · rw [if_neg h', inner_zero_right]
        · rw [if_neg h, inner_zero_left]
      rw [tel k (u k), h2]
      refine sum_congr rfl fun n _ => ?_
      by_cases h : r k ≤ n ∧ n < t k
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, norm_zero, zero_pow two_ne_zero]
    rw [h1]
    exact inc_le hP f (hrt k) (u k)
  rw [s1, s3]
  calc ∑ n ∈ range H, ‖δ n (U n)‖ ^ 2
      ≤ ∑ n ∈ range H, M * ∑ k, (if r k ≤ n ∧ n < t k then ‖δ n (u k)‖ ^ 2 else 0) := sum_le_sum fun n _ => s4 n
    _ = M * ∑ k, ∑ n ∈ range H, (if r k ≤ n ∧ n < t k then ‖δ n (u k)‖ ^ 2 else 0) := by
        rw [← mul_sum, sum_comm]
    _ ≤ M * ∑ k, ‖u k‖ ^ 2 := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => s5 k) (Nat.cast_nonneg M)

/-- **Duality**: a synthesis bound for the adjoints is a Bessel bound for the rows. -/
theorem dual_rows {T T' : κ → X → X} (hadj : ∀ k x y, (inner ℂ (T k x) y : ℂ) = inner ℂ x (T' k y)) {C : ℝ}
    (hC : 0 ≤ C) (x : X) (h : ‖∑ k, T' k (T k x)‖ ^ 2 ≤ C * ∑ k, ‖T k x‖ ^ 2) :
    ∑ k, ‖T k x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ‖T k x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ k, T' k (T k x) := ⟨_, rfl⟩
  have h0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : RCLike.re (inner ℂ x z : ℂ) = S := by
    rw [hz, inner_sum, map_sum, hS]
    refine sum_congr rfl fun k _ => ?_
    rw [← hadj]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (T k x)
  have h2 : S ≤ ‖x‖ * ‖z‖ := by
    rw [← h1]
    exact re_inner_le_norm (𝕜 := ℂ) x z
  rw [← hS, ← hz] at h
  rw [← hS]
  rcases h0.eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_nonneg hC (sq_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h4
    calc S * S ≤ (‖x‖ * ‖z‖) * (‖x‖ * ‖z‖) := mul_self_le_mul_self h0 h2
      _ = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (C * S) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = C * ‖x‖ ^ 2 * S := by ring

theorem inc_symm (hP : Nest P) (f : 𝓕) (a b : ℕ) (x y : X) :
    (inner ℂ (P b f x - P a f x) y : ℂ) = inner ℂ x (P b f y - P a f y) := by
  rw [inner_sub_left, inner_sub_right, hP.sym b f x y, hP.sym a f x y]

/-- **The increments on the intervals form Bessel rows.** -/
theorem inc_rows (hP : Nest P) (f : 𝓕) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) (x : X) :
    ∑ k, ‖P (t k) f x - P (r k) f x‖ ^ 2 ≤ M * ‖x‖ ^ 2 :=
  dual_rows (T := fun k x => P (t k) f x - P (r k) f x) (T' := fun k x => P (t k) f x - P (r k) f x)
    (fun k x y => inc_symm hP f (r k) (t k) x y) (Nat.cast_nonneg M) x
    (inc_adj hP f hrt hov fun k => P (t k) f x - P (r k) f x)

/-! ### Telescoping a product -/

/-- **One step of the telescoping**: the left factor is a contraction, the changed factor is an increment, and the
factors to its right are evaluated at the left endpoint. -/
theorem step_split (hP : Nest P) (f : 𝓕) (b : Bool) (w : List (𝓕 × Bool)) (z : X) (r t : ℕ) :
    ‖act (P t) ((f, b) :: w) z - act (P r) ((f, b) :: w) z‖ ≤ ‖act (P t) w z - act (P r) w z‖ +
      ‖P t f (act (P r) w z) - P r f (act (P r) w z)‖ := by
  cases b with
  | true =>
    have e : act (P t) ((f, true) :: w) z - act (P r) ((f, true) :: w) z =
        P t f (act (P t) w z - act (P r) w z) + (P t f (act (P r) w z) - P r f (act (P r) w z)) := by
      rw [act_true, act_true, map_sub]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add_left (P_le hP t f _) _)
  | false =>
    have e : act (P t) ((f, false) :: w) z - act (P r) ((f, false) :: w) z =
        ((act (P t) w z - act (P r) w z) - P t f (act (P t) w z - act (P r) w z)) -
          (P t f (act (P r) w z) - P r f (act (P r) w z)) := by
      rw [act_false, act_false, map_sub]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_left (Q_le hP t f _) _)

/-- **The telescoped product.**  If the middle increments with the right factors inserted satisfy a square bound with
constants `c`, the variation of the product over the intervals satisfies one with their sum. -/
theorem act_var (hP : Nest P) (z : X) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (h : ∀ (f : 𝓕) (w : List (𝓕 × Bool)),
      ∑ k, ‖P (t k) f (act (P (r k)) w z) - P (r k) f (act (P (r k)) w z)‖ ^ 2 ≤ c w.length ^ 2) :
    ∀ w : List (𝓕 × Bool), ∑ k, ‖act (P (t k)) w z - act (P (r k)) w z‖ ^ 2 ≤ (∑ j ∈ range w.length, c j) ^ 2
  | [] => by
    have e : ∀ k, ‖act (P (t k)) [] z - act (P (r k)) [] z‖ ^ 2 = 0 := fun k => by
      rw [act_nil, act_nil, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [sum_congr rfl fun k _ => e k, sum_const_zero]
    exact sq_nonneg _
  | (f, b) :: w => by
    have ih := act_var hP z hc h w
    have h3 : ∑ k, (‖act (P (t k)) w z - act (P (r k)) w z‖ +
        ‖P (t k) f (act (P (r k)) w z) - P (r k) f (act (P (r k)) w z)‖) ^ 2 ≤
          (∑ j ∈ range w.length, c j + c w.length) ^ 2 :=
      MeanZero.mink2 univ (f := fun k => ‖act (P (t k)) w z - act (P (r k)) w z‖)
        (g := fun k => ‖P (t k) f (act (P (r k)) w z) - P (r k) f (act (P (r k)) w z)‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (sum_nonneg fun j _ => hc j) (hc _) ih (h f w)
    rw [List.length_cons, sum_range_succ]
    exact (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (step_split hP f b w z (r k) (t k)) 2).trans h3

end Intervals

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.3 (p. 58): restrictions to unions of cells and the direct sums of local projections

`MeanZero.PP hΦ mask h` is the direct sum over the cells of depth `h` of the local projections on the selected columns.

* `uS`, `Cu` — a union of cells of one depth, and the restriction to it;
* `cut_gen_in`, `cut_gen_out` — the restriction of a generator;
* **`PP_Cu`** — the direct sum at depth `h` commutes with the restriction to a union of cells of depth `n ≤ h`;
* `Wo_closed` — on a finite root the spaces are finite dimensional;
* `cell_energy` — `∑_m ‖1_{m} y‖² = ‖y‖²` over the cells of one depth;
* `cov_rows` — restrictions to sets covering every point at most `M` times are Bessel rows with constant `M`.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero

noncomputable section

variable {d : ℕ} {l w : ℝ}

/-! ### Restrictions -/

/-- The union of the cells of depth `n` with indices in `S`. -/
def uS (l w : ℝ) (n : ℕ) (S : Set ℤ) : Set ℝ := {x | gi l w n x ∈ S}

theorem uS_meas (l w : ℝ) (n : ℕ) (S : Set ℤ) : MeasurableSet (uS l w n S) :=
  gi_measurable l w n (MeasurableSet.of_discrete : MeasurableSet S)

/-- **Restriction to a union of cells.** -/
def Cu (d : ℕ) (l w : ℝ) (n : ℕ) (S : Set ℤ) : LV d l w →L[ℂ] LV d l w := RR (uS_meas l w n S)

theorem RR_le {A : Set ℝ} (hA : MeasurableSet A) (F : LV d l w) : ‖RR hA F‖ ≤ ‖F‖ :=
  (rr_norm hA F).trans (le_of_eq (one_mul _))

/-- Restricting to `A` and then to a set which contains `A` on the root changes nothing. -/
theorem RR_sub {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ x ∈ Ro l w, x ∈ A → x ∈ B)
    (F : LV d l w) : RR hB (RR hA F) = RR hA F := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [RR_ae hB (RR hA F), RR_ae hA F, ae_restrict_mem hI] with x a1 a2 a3
  rw [a1]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, a2, Set.indicator_of_notMem fun h1 => hx (h x a3 h1)]

/-- Sets which agree on the root give the same restriction. -/
theorem RR_congr {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ x ∈ Ro l w, x ∈ A ↔ x ∈ B)
    (F : LV d l w) : RR hA F = RR hB F := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [RR_ae hA F, RR_ae hB F, ae_restrict_mem hI] with x a1 a2 a3
  rw [a1, a2]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((h x a3).1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h1 => hx ((h x a3).2 h1)]

/-- A set which does not meet the root gives zero. -/
theorem RR_empty {A : Set ℝ} (hA : MeasurableSet A) (h : ∀ x ∈ Ro l w, x ∉ A) (F : LV d l w) : RR hA F = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [RR_ae hA F, ae_restrict_mem hI,
    Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3
  have a3' : (0 : LV d l w) x = 0 := a3
  rw [a1, a3', Set.indicator_of_notMem (h x a2)]

/-- Restrictions commute. -/
theorem RR_comm {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (F : LV d l w) :
    RR hA (RR hB F) = RR hB (RR hA F) := by
  refine Lp.ext ?_
  filter_upwards [RR_ae hA (RR hB F), RR_ae hB (RR hA F), RR_ae hA F, RR_ae hB F] with x a1 a2 a3 a4
  rw [a1, a2]
  by_cases hx : x ∈ A
  · by_cases hy : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, a3, a4, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, a4, Set.indicator_of_notMem hy]
  · by_cases hy : x ∈ B
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, a3, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

theorem Cu_symm (n : ℕ) (S : Set ℤ) (F G : LV d l w) :
    (inner ℂ (Cu d l w n S F) G : ℂ) = inner ℂ F (Cu d l w n S G) := RR_symm (uS_meas l w n S) F G

theorem Cu_le (n : ℕ) (S : Set ℤ) (F : LV d l w) : ‖Cu d l w n S F‖ ≤ ‖F‖ := RR_le (uS_meas l w n S) F

theorem Cu_idem (n : ℕ) (S : Set ℤ) (F : LV d l w) : Cu d l w n S (Cu d l w n S F) = Cu d l w n S F :=
  RR_sub (uS_meas l w n S) (uS_meas l w n S) (fun _ _ h => h) F

/-! ### Generators -/

section Gen

variable {Φ : Fin d → ℝ → ColumnValue d} (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
  {n h : ℕ} {ρ : ℤ → ℤ}

theorem cut_gen_in (hρ : ∀ x, gi l w n x = ρ (gi l w h x)) {S : Set ℤ} {m : ℤ} (hm : ρ m ∈ S) (i : Fin d) :
    Cu d l w n S (gen hΦ h m i) = gen hΦ h m i := by
  refine Lp.ext ?_
  filter_upwards [RR_ae (uS_meas l w n S) (gen hΦ h m i), gen_ae hΦ h m i] with x a1 a2
  have a1' : Cu d l w n S (gen hΦ h m i) x = (uS l w n S).indicator (fun x => gen hΦ h m i x) x := a1
  rw [a1']
  by_cases hx : gi l w h x = m
  · have h1 : x ∈ uS l w n S := by
      show gi l w n x ∈ S
      rw [hρ, hx]
      exact hm
    rw [Set.indicator_of_mem h1]
  · have h1 : x ∉ cS l w h m := hx
    by_cases h2 : x ∈ uS l w n S
    · rw [Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h2, a2, Set.indicator_of_notMem h1]

theorem cut_gen_out (hρ : ∀ x, gi l w n x = ρ (gi l w h x)) {S : Set ℤ} {m : ℤ} (hm : ρ m ∉ S) (i : Fin d) :
    Cu d l w n S (gen hΦ h m i) = 0 := by
  refine Lp.ext ?_
  filter_upwards [RR_ae (uS_meas l w n S) (gen hΦ h m i), gen_ae hΦ h m i,
    Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3
  have a1' : Cu d l w n S (gen hΦ h m i) x = (uS l w n S).indicator (fun x => gen hΦ h m i x) x := a1
  have a3' : (0 : LV d l w) x = 0 := a3
  rw [a1', a3']
  by_cases hx : x ∈ uS l w n S
  · have h1 : x ∉ cS l w h m := fun e => hm (by
      have e' : gi l w h x = m := e
      have h2 : gi l w n x ∈ S := hx
      rw [hρ, e'] at h2
      exact h2)
    rw [Set.indicator_of_mem hx, a2, Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem hx]

variable (mask : ℕ → ℤ → Finset (Fin d))

/-- **The direct sum of the local projections commutes with restrictions to unions of coarser cells.** -/
theorem PP_Cu (hw : 0 < w) (hn : n ≤ h) (S : Set ℤ) (F : LV d l w) :
    PP hΦ mask h (Cu d l w n S F) = Cu d l w n S (PP hΦ mask h F) := by
  obtain ⟨ρ, hρ⟩ := gi_dep (l := l) hw hn
  have hle : Wo hΦ mask h ≤ (Wo hΦ mask h).comap (Cu d l w n S : LV d l w →ₗ[ℂ] LV d l w) := by
    refine Submodule.span_le.2 ?_
    rintro c ⟨m, i, hi, rfl⟩
    show Cu d l w n S (gen hΦ h m i) ∈ Wo hΦ mask h
    by_cases hm : ρ m ∈ S
    · rw [cut_gen_in hΦ hρ hm i]
      exact Submodule.subset_span ⟨m, i, hi, rfl⟩
    · rw [cut_gen_out hΦ hρ hm i]
      exact Submodule.zero_mem _
  have hmap : ∀ u ∈ Wc hΦ mask h, Cu d l w n S u ∈ Wc hΦ mask h := fun u hu =>
    map_mem_closure (Cu d l w n S).continuous hu fun y hy => hle hy
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmap _ (PP_mem hΦ mask h F)) fun y hy => ?_
  rw [← map_sub, Cu_symm, inner_sub_left, PP_symm, PP_self hΦ mask (hmap y hy), sub_self]

/-- Restriction to one cell. -/
theorem PP_cell (hw : 0 < w) (hn : n ≤ h) (m : ℤ) (F : LV d l w) :
    PP hΦ mask h (RR (cS_meas l w n m) F) = RR (cS_meas l w n m) (PP hΦ mask h F) := by
  have e : ∀ G : LV d l w, RR (cS_meas l w n m) G = Cu d l w n {m} G := fun G =>
    RR_congr (cS_meas l w n m) (uS_meas l w n {m}) (fun _ _ => Iff.rfl) G
  rw [e, e]
  exact PP_Cu hΦ mask hw hn {m} F

/-- Generators of cells outside the root vanish. -/
theorem gen_out (hw : 0 < w) {m : ℤ} (hm : m ∉ Finset.Ico (0 : ℤ) (2 ^ h)) (i : Fin d) : gen hΦ h m i = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [gen_ae hΦ h m i, ae_restrict_mem hI,
    Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3
  have h1 : x ∉ cS l w h m := fun e => hm (by
    have e' : gi l w h x = m := e
    rw [← e']
    exact root_index hw h a2)
  have a3' : (0 : LV d l w) x = 0 := a3
  rw [a1, a3', Set.indicator_of_notMem h1]

/-- **The column spaces of one depth are closed.** -/
theorem Wo_closed (hw : 0 < w) (h : ℕ) : IsClosed (Wo hΦ mask h : Set (LV d l w)) := by
  have hfin : ({c | ∃ m, ∃ i ∈ mask h m, c = gen hΦ h m i} : Set (LV d l w)).Finite := by
    have h1 : (insert (0 : LV d l w) (Set.range fun q : (Finset.Ico (0 : ℤ) (2 ^ h)) × Fin d =>
        gen hΦ h q.1 q.2)).Finite := (Set.finite_range _).insert _
    refine h1.subset ?_
    rintro c ⟨m, i, _, rfl⟩
    by_cases hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)
    · exact Set.mem_insert_of_mem _ ⟨(⟨m, hm⟩, i), rfl⟩
    · rw [gen_out hΦ hw hm i]
      exact Set.mem_insert _ _
  haveI : FiniteDimensional ℂ (Wo hΦ mask h) := FiniteDimensional.span_of_finite ℂ hfin
  exact Submodule.closed_of_finiteDimensional _

theorem PP_mem_Wo (hw : 0 < w) (h : ℕ) (F : LV d l w) : PP hΦ mask h F ∈ Wo hΦ mask h :=
  (Wo_closed hΦ mask hw h).closure_subset (PP_mem hΦ mask h F)

end Gen

/-! ### Energies of restrictions -/

theorem sq_int (y : LV d l w) : Integrable (fun x => ‖y x‖ ^ 2) ((volume : Measure ℝ).restrict (Ro l w)) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable y)).1 (Lp.memLp y)

/-- The energy of a restriction. -/
theorem RR_sq {A : Set ℝ} (hA : MeasurableSet A) (y : LV d l w) :
    ‖RR hA y‖ ^ 2 = ∫ x, A.indicator (fun x => ‖y x‖ ^ 2) x ∂((volume : Measure ℝ).restrict (Ro l w)) := by
  rw [L2_norm_sq_integral]
  refine integral_congr_ae ?_
  filter_upwards [RR_ae hA y] with x hx
  show ‖RR hA y x‖ ^ 2 = A.indicator (fun x => ‖y x‖ ^ 2) x
  rw [hx]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]

/-- **The energy is the sum over the cells of one depth.** -/
theorem cell_energy (hw : 0 < w) (h : ℕ) (y : LV d l w) :
    ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ h), ‖RR (cS_meas l w h m) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have h2 : ∫ x, ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ h), (cS l w h m).indicator (fun x => ‖y x‖ ^ 2) x
      ∂((volume : Measure ℝ).restrict (Ro l w)) = ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ h),
        ∫ x, (cS l w h m).indicator (fun x => ‖y x‖ ^ 2) x ∂((volume : Measure ℝ).restrict (Ro l w)) :=
    integral_finsetSum (Finset.Ico (0 : ℤ) (2 ^ h)) fun m _ => (sq_int y).indicator (cS_meas l w h m)
  rw [sum_congr rfl fun m _ => RR_sq (cS_meas l w h m) y, ← h2, L2_norm_sq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hI] with x hx
  show ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ h), (cS l w h m).indicator (fun x => ‖y x‖ ^ 2) x = ‖y x‖ ^ 2
  rw [sum_eq_single (gi l w h x)]
  · have h1 : x ∈ cS l w h (gi l w h x) := rfl
    rw [Set.indicator_of_mem h1]
  · intro m _ hm
    have h1 : x ∉ cS l w h m := fun e => hm (Eq.symm e)
    rw [Set.indicator_of_notMem h1]
  · exact fun h1 => absurd (root_index hw h hx) h1

/-- **Restrictions to sets of bounded overlap.** -/
theorem cov_rows {κ : Type*} [Fintype κ] {A : κ → Set ℝ} (hA : ∀ k, MeasurableSet (A k)) {M : ℕ}
    (hM : ∀ x ∈ Ro l w, ∀ s : Finset κ, (∀ k ∈ s, x ∈ A k) → s.card ≤ M) (y : LV d l w) :
    ∑ k, ‖RR (hA k) y‖ ^ 2 ≤ M * ‖y‖ ^ 2 := by
  classical
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have h2 : ∫ x, ∑ k, (A k).indicator (fun x => ‖y x‖ ^ 2) x ∂((volume : Measure ℝ).restrict (Ro l w)) =
      ∑ k, ∫ x, (A k).indicator (fun x => ‖y x‖ ^ 2) x ∂((volume : Measure ℝ).restrict (Ro l w)) :=
    integral_finsetSum univ fun k _ => (sq_int y).indicator (hA k)
  have h3 : Integrable (fun x => ∑ k, (A k).indicator (fun x => ‖y x‖ ^ 2) x)
      ((volume : Measure ℝ).restrict (Ro l w)) :=
    integrable_finsetSum univ fun k _ => (sq_int y).indicator (hA k)
  rw [sum_congr rfl fun k _ => RR_sq (hA k) y, ← h2, L2_norm_sq_integral, ← integral_const_mul]
  refine integral_mono_ae h3 ((sq_int y).const_mul _) ?_
  filter_upwards [ae_restrict_mem hI] with x hx
  show ∑ k, (A k).indicator (fun x => ‖y x‖ ^ 2) x ≤ M * ‖y x‖ ^ 2
  have h4 : ∀ k, (A k).indicator (fun x => ‖y x‖ ^ 2) x = if x ∈ A k then ‖y x‖ ^ 2 else 0 := by
    intro k
    by_cases h : x ∈ A k
    · rw [Set.indicator_of_mem h, if_pos h]
    · rw [Set.indicator_of_notMem h, if_neg h]
  rw [sum_congr rfl fun k _ => h4 k, ← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hM x hx _ fun k hk => (mem_filter.1 hk).2)) (sq_nonneg _)

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.3 (p. 58): Lemma 3.4 for direct sums of local projections

Lemma 3.4 is in the project as `lemma_3_4`, for rows which are local to one cell and for the local
projections on that cell.  Here it is put in the form used in Section 7.

* `pf hΦ mk n j` — the direct sum at depth `n` of the local projections of the family `j`; `pf_nest`: they are nested;
* `act_mixed` — the two notations for words of projections and complements;
* `cwD D m` — the constant of Lemma 3.4 for a product of `m` factors;
* **`rows_comp`** — Lemma 3.4: contractive rows, each local to one cell, with the word at the depth of its cell inserted;
* **`ops_comp`** — the same for finitely many operators `T k`, each commuting with the restrictions to the cells of depth
  `dep k`;
* **`word_var`** — the variation of a word over the intervals `[r k, t k]`: the middle increments are Bessel rows, and
  Lemma 3.4 inserts their right factors.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero
open Catalog (Nest act act_nil act_true act_false)

noncomputable section

variable {d : ℕ} {l w : ℝ}

/-! ### The families -/

/-- The projections of several families of columns with common labels. -/
def pf {𝓕 : Type*} {Φ : Fin d → ℝ → ColumnValue d} (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (mk : 𝓕 → ℕ → ℤ → Finset (Fin d)) (n : ℕ) (j : 𝓕) : LV d l w →L[ℂ] LV d l w := PP hΦ (mk j) n

/-- **The families are nested in the depth.** -/
theorem pf_nest {𝓕 : Type*} {Φ : Fin d → ℝ → ColumnValue d} (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {mk : 𝓕 → ℕ → ℤ → Finset (Fin d)} (hw : 0 < w) (hin : ∀ j h m, mk j h (m / 2) ⊆ mk j (h + 1) m) :
    Nest (pf hΦ mk) where
  sym := fun n j F G => PP_symm hΦ (mk j) n F G
  idem := fun n j F => PP_self hΦ (mk j) (PP_mem hΦ (mk j) n F)
  nest := fun j a b hab F => by
    have hmono : Wc hΦ (mk j) a ≤ Wc hΦ (mk j) b := by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b _ ih => exact ih.trans (Wc_mono hΦ hw (hin j) b)
    show PP hΦ (mk j) a (PP hΦ (mk j) b F) = PP hΦ (mk j) a F
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (PP_mem hΦ (mk j) a F) fun y hy => ?_
    rw [inner_sub_left, PP_symm hΦ (mk j) b F y, PP_symm hΦ (mk j) a F y, PP_self hΦ (mk j) (hmono hy),
      PP_self hΦ (mk j) hy, sub_self]

/-! ### Words -/

theorem mw_false {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (P : ℕ → X →L[ℂ] X) (z : X) (i : ℕ)
    (u : List (ℕ × Bool)) : mixedWord P z ((i, false) :: u) = P i (mixedWord P z u) :=
  (if_neg Bool.false_ne_true : (if false = true then mixedWord P z u - P i (mixedWord P z u)
    else P i (mixedWord P z u)) = P i (mixedWord P z u))

theorem mw_true {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (P : ℕ → X →L[ℂ] X) (z : X) (i : ℕ)
    (u : List (ℕ × Bool)) :
    mixedWord P z ((i, true) :: u) = mixedWord P z u - P i (mixedWord P z u) :=
  (if_pos rfl : (if true = true then mixedWord P z u - P i (mixedWord P z u)
    else P i (mixedWord P z u)) = mixedWord P z u - P i (mixedWord P z u))

/-- The two notations: here `true` is a projection, in Section 3 it is a complement. -/
def flp (u : List (ℕ × Bool)) : List (ℕ × Bool) := u.map fun q => (q.1, !q.2)

theorem flp_length (u : List (ℕ × Bool)) : (flp u).length = u.length := List.length_map _

theorem act_mixed {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : ℕ → X →L[ℂ] X) (z : X) :
    ∀ u : List (ℕ × Bool), act P u z = mixedWord P z (flp u)
  | [] => rfl
  | (i, true) :: u => by
    have h : mixedWord P z (flp ((i, true) :: u)) = P i (mixedWord P z (flp u)) := mw_false P z i (flp u)
    rw [act_true, act_mixed P z u, h]
  | (i, false) :: u => by
    have h : mixedWord P z (flp ((i, false) :: u)) = mixedWord P z (flp u) -
        P i (mixedWord P z (flp u)) := mw_true P z i (flp u)
    rw [act_false, act_mixed P z u, h]

/-- Words in localized operators `P = R Q`, seen through the restriction `R`. -/
theorem word_cut {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {P Q : ℕ → X →L[ℂ] X} {R : X →L[ℂ] X}
    (h1 : ∀ i x, P i x = R (Q i x)) (h2 : ∀ i x, Q i (R x) = R (Q i x)) (h3 : ∀ x, R (R x) = R x) (z : X) :
    ∀ u : List (ℕ × Bool), R (act P u z) = R (act Q u z)
  | [] => rfl
  | (i, b) :: u => by
    have ih := word_cut h1 h2 h3 z u
    have e : R (P i (act P u z)) = R (Q i (act Q u z)) := by
      rw [h1, h3, ← h2, ih, h2]
    cases b with
    | true => rw [act_true, act_true, e]
    | false => rw [act_false, act_false, map_sub, map_sub, ih, e]

/-- Words commute with an operator which commutes with the letters. -/
theorem word_comm {𝓕 X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {Q : 𝓕 → X →L[ℂ] X}
    {R : X →L[ℂ] X} (h2 : ∀ i x, Q i (R x) = R (Q i x)) (z : X) :
    ∀ u : List (𝓕 × Bool), act Q u (R z) = R (act Q u z)
  | [] => rfl
  | (i, true) :: u => by
    rw [act_true, act_true, word_comm h2 z u, h2]
  | (i, false) :: u => by
    rw [act_false, act_false, word_comm h2 z u, h2, map_sub]

/-! ### Lemma 3.4 -/

/-- The constant of Lemma 3.4 for a product of `m` factors. -/
def cwD (D : ℝ) (m : ℕ) : ℝ := stageBase D m ^ (2 * (m + 1))

theorem cwD_nonneg {D : ℝ} (hD : 2 ≤ D) (m : ℕ) : 0 ≤ cwD D m := by
  have h := (base_bounds D hD m m le_rfl).1
  exact pow_nonneg (by linarith) _

variable {mk : ℕ → ℕ → ℤ → Finset (Fin d)} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {D : ℝ}

/-- **Lemma 3.4** for rows local to one cell. -/
theorem rows_comp (hw : 0 < w) (hD : 2 ≤ D) (hF : ∀ j, Fam l w D (mk j) birth φ α) {Row : Type*} [Fintype Row]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (dep : Row → ℕ) (c : Row → ℤ)
    (B : Row → (LV d l w →L[ℂ] Y)) (hB : ∀ g, ∑ q, ‖B q g‖ ^ 2 ≤ ‖g‖ ^ 2)
    (hloc : ∀ q g, B q (RR (cS_meas l w (dep q) (c q)) g) = B q g) (u : List (ℕ × Bool)) (z : LV d l w) :
    ∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2 ≤ (cwD D u.length * ‖z‖) ^ 2 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, dep q ≤ M := ⟨univ.sup dep, fun q => le_sup (mem_univ q)⟩
  -- a point in every cell which meets the root
  have hex : ∀ q, ∃ x : ℝ, x ∈ Ro l w ∧ ((∃ y ∈ Ro l w, gi l w (dep q) y = c q) → gi l w (dep q) x = c q) := by
    intro q
    by_cases h : ∃ y ∈ Ro l w, gi l w (dep q) y = c q
    · obtain ⟨x, hx, h2⟩ := h
      exact ⟨x, hx, fun _ => h2⟩
    · exact ⟨l, ⟨le_rfl, by linarith⟩, fun h' => absurd h' h⟩
  obtain ⟨pt, hpt⟩ : ∃ pt : Row → ℝ, ∀ q, pt q ∈ Ro l w ∧
      ((∃ y ∈ Ro l w, gi l w (dep q) y = c q) → gi l w (dep q) (pt q) = c q) :=
    ⟨fun q => (hex q).choose, fun q => (hex q).choose_spec⟩
  obtain ⟨rd, hrd⟩ : ∃ rd : Row → Fin (M + 1), ∀ q, (rd q).val = dep q :=
    ⟨fun q => ⟨dep q, Nat.lt_succ_of_le (hM q)⟩, fun _ => rfl⟩
  -- the masks of words
  obtain ⟨mw, hmw⟩ : ∃ mw : ℕ → ℕ → (Fin (M + 1) → Bool) → Finset (Fin d),
      ∀ e j p, mw e j p = mk j e (wIdx (wordPath p) e) :=
    ⟨fun e j p => mk j e (wIdx (wordPath p) e), fun _ _ _ => rfl⟩
  have hbirth : ∀ e j c i, e ≤ M → i ∈ mw e j c →
      {x | wordAncestor e (realLeaf l w (M + 1) x) = c} ∩ Set.Ico l (l + w) ⊆ birth i := by
    rintro e j c i he hi x ⟨hx1, hx2⟩
    have hx1' : wordAncestor e (realLeaf l w (M + 1) x) = c := hx1
    have h1 : wIdx (wordPath c) e = wIdx (wordPath (realLeaf l w (M + 1) x)) e := by
      rw [← hx1', anc_idx]
    have h2 : gi l w e x = wIdx (wordPath (realLeaf l w (M + 1) x)) e :=
      leaf_idx hw M ⟨e, Nat.lt_succ_of_le he⟩ hx2
    rw [hmw] at hi
    exact (hF j).born e _ i hi x hx2 (h2.trans h1.symm)
  have hinh : ∀ e e', e ≤ e' → ∀ j (p : Fin (M + 1) → Bool), e ≤ M → e' ≤ M →
      mw e j (wordAncestor e p) ⊆ mw e' j (wordAncestor e' p) := by
    intro e e' hee j p hM1 hM2
    clear hM1 hM2
    rw [hmw, hmw, anc_idx, anc_idx]
    induction e', hee using Nat.le_induction with
    | base => exact fun _ h => h
    | succ e' _ ih =>
      refine ih.trans ?_
      have h1 := (hF j).inh e' (wIdx (wordPath p) (e' + 1))
      rw [wIdx_half] at h1
      exact h1
  -- the cells of words
  have hA : ∀ q, MeasurableSet (cellAt l w M (rd q) (pt q)) := fun q => leaf_cell_meas (l := l) hw M (rd q) (pt q)
  have hAm : ∀ q, ∀ x ∈ Ro l w, x ∈ cellAt l w M (rd q) (pt q) ↔ gi l w (dep q) x = gi l w (dep q) (pt q) := by
    intro q x hx
    rw [cell_iff hw M (rd q) hx (hpt q).1, hrd q]
  have hloc' : ∀ q g, B q (RR (hA q) g) = B q g := by
    intro q g
    by_cases h : ∃ y ∈ Ro l w, gi l w (dep q) y = c q
    · have h1 : RR (hA q) g = RR (cS_meas l w (dep q) (c q)) g := RR_congr _ _ (fun x hx => by
        have e1 := hAm q x hx
        rw [(hpt q).2 h] at e1
        exact e1) g
      rw [h1, hloc]
    · have h0 : ∀ g' : LV d l w, B q g' = 0 := fun g' => by
        rw [← hloc q g', RR_empty (cS_meas l w (dep q) (c q)) (fun x hx e => h ⟨x, hx, e⟩) g', map_zero]
      rw [h0, h0]
  -- the local words are the global ones
  have hmask : ∀ q j, mw (rd q).val j (wordAncestor (rd q).val (realLeaf l w (M + 1) (pt q))) =
      mk j (dep q) (gi l w (dep q) (pt q)) := by
    intro q j
    rw [hmw, anc_idx, ← leaf_idx hw M (rd q) (hpt q).1, hrd q]
  have hword : ∀ q, B q (act (fun j => columnProjection (localColumns ((volume : Measure ℝ).restrict (Ro l w))
      (cellAt l w M (rd q) (pt q)) (hA q)
      (fun j => mw (rd q).val j (wordAncestor (rd q).val (realLeaf l w (M + 1) (pt q))))
      (birthColumn birth φ α) ((hF 0).mem hD) j)) u z) =
        B q (act (pf ((hF 0).mem hD) mk (dep q)) u z) := by
    intro q
    have e := word_cut (P := fun j => columnProjection (localColumns ((volume : Measure ℝ).restrict (Ro l w))
        (cellAt l w M (rd q) (pt q)) (hA q)
        (fun j => mw (rd q).val j (wordAncestor (rd q).val (realLeaf l w (M + 1) (pt q))))
        (birthColumn birth φ α) ((hF 0).mem hD) j)) (Q := pf ((hF 0).mem hD) mk (dep q)) (R := RR (hA q))
      (fun j x => local_proj ((hF 0).mem hD) (mask := mk j) (hA q) (hAm q)
        (fun j => mw (rd q).val j (wordAncestor (rd q).val (realLeaf l w (M + 1) (pt q)))) j
        (hmask q j) x)
      (fun j x => by
        have e1 : ∀ G : LV d l w, RR (hA q) G = RR (cS_meas l w (dep q) (gi l w (dep q) (pt q))) G := fun G =>
          RR_congr _ _ (hAm q) G
        rw [e1, e1]
        exact PP_cell ((hF 0).mem hD) (mk j) hw le_rfl _ x)
      (fun x => RR_sub (hA q) (hA q) (fun _ _ h => h) x) z u
    exact (hloc' q _).symm.trans ((congrArg (B q) e).trans (hloc' q _))
  have key := lemma_3_4 (Row := Row) (Y := fun _ => Y) l w hw M
    ((volume : Measure ℝ).restrict (Ro l w)) rfl z mw (fun e _ => e ≤ M) birth (hF 0).bm φ α (hF 0).sm D hD
    (hF 0).low hbirth hinh (hF 0).path (hF 0).col (flp u) rd pt (fun q => Nat.le_of_lt_succ (rd q).isLt) B hB
    (fun q g => hloc' q g)
  have hterm : ∀ q, B q (mixedWord (fun j => columnProjection (localColumns
      ((volume : Measure ℝ).restrict (Ro l w)) (cellAt l w M (rd q) (pt q)) (hA q)
      (fun j => mw (rd q).val j (wordAncestor (rd q).val (realLeaf l w (M + 1) (pt q))))
      (birthColumn birth φ α) ((hF 0).mem hD) j)) z (flp u)) =
        B q (act (pf ((hF 0).mem hD) mk (dep q)) u z) := by
    intro q
    rw [← act_mixed]
    exact hword q
  have key' : Real.sqrt (∑ q, ‖B q (act (pf ((hF 0).mem hD) mk (dep q)) u z)‖ ^ 2) ≤
      stageBase D (flp u).length ^ (2 * ((flp u).length + 1)) * ‖z‖ := by
    refine le_trans (le_of_eq ?_) key
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [← hterm q]
    first
      | done
      | rfl
  rw [flp_length] at key'
  exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans key')).1 key'

/-- **Lemma 3.4 for operators commuting with the restrictions to the cells of their depth.** -/
theorem ops_comp (hw : 0 < w) (hD : 2 ≤ D) (hF : ∀ j, Fam l w D (mk j) birth φ α) {κ : Type*} [Fintype κ]
    (dep : κ → ℕ) (T : κ → (LV d l w →L[ℂ] LV d l w)) {A : ℝ} (hA : 0 < A)
    (hT : ∀ g, ∑ k, ‖T k g‖ ^ 2 ≤ A * ‖g‖ ^ 2)
    (hcut : ∀ k m g, T k (RR (cS_meas l w (dep k) m) g) = RR (cS_meas l w (dep k) m) (T k g))
    (u : List (ℕ × Bool)) (z : LV d l w) :
    ∑ k, ‖T k (act (pf ((hF 0).mem hD) mk (dep k)) u z)‖ ^ 2 ≤ A * (cwD D u.length * ‖z‖) ^ 2 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Real.sqrt A)⁻¹ := ⟨_, rfl⟩
  have hs2 : A * s ^ 2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hA.le]
    exact mul_inv_cancel₀ hA.ne'
  have hs2' : s ^ 2 * A = 1 := by rw [mul_comm, hs2]
  -- one row for every operator and every cell
  obtain ⟨B, hBd⟩ : ∃ B : (Σ k : κ, ↥(Finset.Ico (0 : ℤ) (2 ^ dep k))) → (LV d l w →L[ℂ] LV d l w),
      ∀ q g, B q g = (s : ℂ) • T q.1 (RR (cS_meas l w (dep q.1) q.2.1) g) :=
    ⟨fun q => (s : ℂ) • (T q.1).comp (RR (cS_meas l w (dep q.1) q.2.1)), fun _ _ => rfl⟩
  have hBn : ∀ q g, ‖B q g‖ ^ 2 = s ^ 2 * ‖RR (cS_meas l w (dep q.1) q.2.1) (T q.1 g)‖ ^ 2 := by
    intro q g
    rw [hBd, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hcut]
  have hsum : ∀ g : κ → LV d l w, ∑ q : (Σ k : κ, ↥(Finset.Ico (0 : ℤ) (2 ^ dep k))), ‖B q (g q.1)‖ ^ 2 =
      s ^ 2 * ∑ k, ‖T k (g k)‖ ^ 2 := by
    intro g
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h1 : ∑ m : Finset.Ico (0 : ℤ) (2 ^ dep k), ‖B ⟨k, m⟩ (g k)‖ ^ 2 =
        ∑ m : Finset.Ico (0 : ℤ) (2 ^ dep k), s ^ 2 * ‖RR (cS_meas l w (dep k) m.1) (T k (g k))‖ ^ 2 :=
      sum_congr rfl fun m _ => hBn ⟨k, m⟩ (g k)
    have h2 : ∑ m : Finset.Ico (0 : ℤ) (2 ^ dep k), s ^ 2 * ‖RR (cS_meas l w (dep k) m.1) (T k (g k))‖ ^ 2 =
        ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ dep k), s ^ 2 * ‖RR (cS_meas l w (dep k) m) (T k (g k))‖ ^ 2 :=
      sum_coe_sort (Finset.Ico (0 : ℤ) (2 ^ dep k)) fun m => s ^ 2 * ‖RR (cS_meas l w (dep k) m) (T k (g k))‖ ^ 2
    rw [← cell_energy hw (dep k) (T k (g k)), mul_sum]
    exact h1.trans h2
  have h := rows_comp hw hD hF (fun q : (Σ k : κ, ↥(Finset.Ico (0 : ℤ) (2 ^ dep k))) => dep q.1) (fun q => q.2.1) B
    (fun g => by
      have h1 := hsum fun _ => g
      have h2 : ∑ q, ‖B q g‖ ^ 2 = s ^ 2 * ∑ k, ‖T k g‖ ^ 2 := h1
      rw [h2]
      calc s ^ 2 * ∑ k, ‖T k g‖ ^ 2 ≤ s ^ 2 * (A * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left (hT g) (sq_nonneg _)
        _ = s ^ 2 * A * ‖g‖ ^ 2 := by ring
        _ = ‖g‖ ^ 2 := by rw [hs2', one_mul])
    (fun q g => by
      show B q (RR (cS_meas l w (dep q.1) q.2.1) g) = B q g
      rw [hBd, hBd, RR_sub (cS_meas l w (dep q.1) q.2.1) (cS_meas l w (dep q.1) q.2.1) (fun _ _ h => h)]) u z
  have h3 : s ^ 2 * ∑ k, ‖T k (act (pf ((hF 0).mem hD) mk (dep k)) u z)‖ ^ 2 ≤ (cwD D u.length * ‖z‖) ^ 2 :=
    le_trans (le_of_eq (hsum fun k => act (pf ((hF 0).mem hD) mk (dep k)) u z).symm) h
  calc ∑ k, ‖T k (act (pf ((hF 0).mem hD) mk (dep k)) u z)‖ ^ 2
      = A * s ^ 2 * ∑ k, ‖T k (act (pf ((hF 0).mem hD) mk (dep k)) u z)‖ ^ 2 := by rw [hs2, one_mul]
    _ = A * (s ^ 2 * ∑ k, ‖T k (act (pf ((hF 0).mem hD) mk (dep k)) u z)‖ ^ 2) := by ring
    _ ≤ A * (cwD D u.length * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h3 hA.le

/-! ### The variation of a word -/

/-- The constant of the telescoped product. -/
def vwD (D : ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, cwD D j

theorem vwD_nonneg {D : ℝ} (hD : 2 ≤ D) (m : ℕ) : 0 ≤ vwD D m := sum_nonneg fun j _ => cwD_nonneg hD j

/-- **The variation of a shared product over the intervals** `[r k, t k]`. -/
theorem word_var (hw : 0 < w) (hD : 2 ≤ D) (hF : ∀ j, Fam l w D (mk j) birth φ α) {κ : Type*} [Fintype κ]
    {r t : κ → ℕ} {M : ℕ} (hM : 1 ≤ M) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) (u : List (ℕ × Bool)) (z : LV d l w) :
    ∑ k, ‖act (pf ((hF 0).mem hD) mk (t k)) u z - act (pf ((hF 0).mem hD) mk (r k)) u z‖ ^ 2 ≤
      M * (vwD D u.length * ‖z‖) ^ 2 := by
  have hP : Nest (pf ((hF 0).mem hD) mk) := pf_nest ((hF 0).mem hD) hw fun j => (hF j).inh
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  -- the middle increments with the right factors inserted
  have h1 : ∀ (j : ℕ) (v : List (ℕ × Bool)),
      ∑ k, ‖pf ((hF 0).mem hD) mk (t k) j (act (pf ((hF 0).mem hD) mk (r k)) v z) -
        pf ((hF 0).mem hD) mk (r k) j (act (pf ((hF 0).mem hD) mk (r k)) v z)‖ ^ 2 ≤
          (Real.sqrt M * (cwD D v.length * ‖z‖)) ^ 2 := by
    intro j v
    have h2 := ops_comp hw hD hF r (fun k => pf ((hF 0).mem hD) mk (t k) j - pf ((hF 0).mem hD) mk (r k) j) hM0
      (fun g => inc_rows hP j hrt hov g)
      (fun k m g => by
        show PP ((hF 0).mem hD) (mk j) (t k) (RR (cS_meas l w (r k) m) g) -
          PP ((hF 0).mem hD) (mk j) (r k) (RR (cS_meas l w (r k) m) g) = RR (cS_meas l w (r k) m)
            (PP ((hF 0).mem hD) (mk j) (t k) g - PP ((hF 0).mem hD) (mk j) (r k) g)
        rw [PP_cell ((hF 0).mem hD) (mk j) hw (hrt k) m g, PP_cell ((hF 0).mem hD) (mk j) hw le_rfl m g, map_sub])
      v z
    rw [mul_pow, hsq]
    exact h2
  have h3 := act_var hP z (r := r) (t := t) (c := fun n => Real.sqrt M * (cwD D n * ‖z‖))
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (cwD_nonneg hD n) (norm_nonneg _))) h1 u
  refine h3.trans (le_of_eq ?_)
  show (∑ j ∈ range u.length, Real.sqrt M * (cwD D j * ‖z‖)) ^ 2 = M * ((∑ j ∈ range u.length, cwD D j) * ‖z‖) ^ 2
  rw [← mul_sum, ← sum_mul, mul_pow, hsq]

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.3 (p. 58): usable endpoint spaces and Bessel bounds across groups

Lemma 6.5 is proved for scalar coefficient functions on the cells of binary words (`Endpoint.lemma_6_5`).  Here it is read
in the vector-valued `L²` of the root, and turned by duality into a Bessel bound for rows of different groups.

* `syn_sq` — the norm of a synthesis of private columns at a point;
* `structure Sepd` — the hypotheses of Lemma 6.5: ball masks `bm G h m` (group, depth, cell), certificates `Use G h m`
  which pass to ancestors, separation of overlapping certified cells of different groups, the mismatch bound for separated
  labels, and the smallness of `τ₂` against the count on a path and the private weights;
* `Us hΦ bm Use` — the usable endpoint space of a group: the span of the columns on whole certified cells;
* `Rep`, `us_rep` — its elements have piecewise constant coefficients on certified cells;
* **`us_sep`** — Lemma 6.5: `‖∑_G Y_G‖² ≤ 2 ∑_G ‖Y_G‖²` for `Y_G` in the usable spaces;
* `cu_us`, `cu_us_early` — the ranges of the adjoints: at the right endpoint, and at the earlier left endpoint, where
  the whole ancestor cells are retained;
* **`group_bessel`** — rows whose adjoints have ranges in the usable spaces are jointly Bessel across the groups.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero
open Endpoint (avf zph)
open LocalFit (CC cr ColB)
open scoped ComplexConjugate Classical

noncomputable section

variable {d : ℕ} {l w : ℝ}

/-! ### Synthesis at a point -/

/-- The norm of a combination of private columns. -/
theorem syn_sq (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (c : Fin d → ℂ) (x : ℝ) :
    ‖∑ i, c i • privateColumn φ α i x‖ ^ 2 = ‖∑ i, c i * φ x i‖ ^ 2 + ∑ i, α i ^ 2 * ‖c i‖ ^ 2 := by
  have h : ∀ j, (∑ i, c i • privateColumn φ α i x) j = privateColumnsSynthesis (φ x) α c j :=
    fun j => congrFun (private_synthesis_coords φ α c x) j
  have e0 : ‖(∑ i, c i • privateColumn φ α i x) 0‖ ^ 2 = ‖∑ i, c i * φ x i‖ ^ 2 :=
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (h 0)
  have e1 : ∀ j : Fin d, ‖(∑ i, c i • privateColumn φ α i x) j.succ‖ ^ 2 = α j ^ 2 * ‖c j‖ ^ 2 := by
    intro j
    have e2 : ‖(∑ i, c i • privateColumn φ α i x) j.succ‖ ^ 2 = ‖(α j : ℂ) * c j‖ ^ 2 :=
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (h j.succ)
    rw [e2, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, e0, sum_congr rfl fun j _ => e1 j]

/-! ### Coefficient functions -/

theorem avf_sup {a r : ℝ} {E E' : Finset (List Bool)} (hE : E ⊆ E') {c : List Bool → ℂ} (h0 : ∀ I, I ∉ E → c I = 0)
    (y : ℝ) : avf a r E' c y = avf a r E c y := by
  unfold Endpoint.avf
  refine (sum_subset hE fun I _ hI => ?_).symm
  rw [h0 I hI, ite_self]

theorem avf_add {a r : ℝ} (E : Finset (List Bool)) (c c' : List Bool → ℂ) (y : ℝ) :
    avf a r E (fun I => c I + c' I) y = avf a r E c y + avf a r E c' y := by
  unfold Endpoint.avf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : y ∈ CC a r I
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem avf_smul {a r : ℝ} (E : Finset (List Bool)) (s : ℂ) (c : List Bool → ℂ) (y : ℝ) :
    avf a r E (fun I => s * c I) y = s * avf a r E c y := by
  unfold Endpoint.avf
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : y ∈ CC a r I
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_zero]

/-! ### Usable spaces -/

/-- **The usable endpoint space of a group**: columns with constant coefficients on whole certified cells. -/
def Us {Φ : Fin d → ℝ → ColumnValue d} (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (bm : ℕ → ℤ → Finset (Fin d)) (Use : ℕ → ℤ → Prop) : Submodule ℂ (LV d l w) :=
  Submodule.span ℂ {c | ∃ h m i, Use h m ∧ i ∈ bm h m ∧ c = gen hΦ h m i}

/-- Elements represented by piecewise constant coefficients on certified cells. -/
def Rep (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (bm : ℕ → ℤ → Finset (Fin d)) (Use : ℕ → ℤ → Prop) (y : LV d l w) :
    Prop :=
  ∃ (E : Finset (List Bool)) (c : Fin d → List Bool → ℂ),
    (∀ v I, c v I ≠ 0 → I ∈ E ∧ Use I.length (lIdx I) ∧ v ∈ bm I.length (lIdx I)) ∧
      ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
        y x = ∑ v, avf l w E (c v) x • privateColumn φ α v x

section Rep

variable {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {bm : ℕ → ℤ → Finset (Fin d)}
  {Use : ℕ → ℤ → Prop}

theorem rep_zero : Rep φ α bm Use (0 : LV d l w) := by
  refine ⟨∅, fun _ _ => 0, fun v I h => absurd rfl h, ?_⟩
  filter_upwards [Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x hx
  have hx' : (0 : LV d l w) x = 0 := hx
  rw [hx']
  symm
  refine sum_eq_zero fun v _ => ?_
  have h0 : avf l w ∅ (fun _ => (0 : ℂ)) x = 0 := sum_empty
  rw [h0, zero_smul]

theorem rep_add {y y' : LV d l w} (h : Rep φ α bm Use y) (h' : Rep φ α bm Use y') : Rep φ α bm Use (y + y') := by
  obtain ⟨E, c, h1, h2⟩ := h
  obtain ⟨E', c', h1', h2'⟩ := h'
  refine ⟨E ∪ E', fun v I => c v I + c' v I, fun v I hne => ?_, ?_⟩
  · by_cases hc : c v I = 0
    · have hc' : c' v I ≠ 0 := fun e => hne (by
        show c v I + c' v I = 0
        rw [hc, e, add_zero])
      exact ⟨mem_union_right _ (h1' v I hc').1, (h1' v I hc').2⟩
    · exact ⟨mem_union_left _ (h1 v I hc).1, (h1 v I hc).2⟩
  · filter_upwards [h2, h2', Lp.coeFn_add y y'] with x a1 a2 a3
    rw [a3, Pi.add_apply, a1, a2, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have e1 : avf l w (E ∪ E') (c v) x = avf l w E (c v) x :=
      avf_sup subset_union_left (fun I hI => by_contra fun hne => hI (h1 v I hne).1) x
    have e2 : avf l w (E ∪ E') (c' v) x = avf l w E' (c' v) x :=
      avf_sup subset_union_right (fun I hI => by_contra fun hne => hI (h1' v I hne).1) x
    rw [← e1, ← e2, ← add_smul, ← avf_add]

theorem rep_smul {y : LV d l w} (s : ℂ) (h : Rep φ α bm Use y) : Rep φ α bm Use (s • y) := by
  obtain ⟨E, c, h1, h2⟩ := h
  refine ⟨E, fun v I => s * c v I, fun v I hne => h1 v I fun e => hne (by
    show s * c v I = 0
    rw [e, mul_zero]), ?_⟩
  filter_upwards [h2, Lp.coeFn_smul s y] with x a1 a2
  rw [a2, Pi.smul_apply, a1, smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [smul_smul, ← avf_smul]

/-- A generator on a certified cell. -/
theorem rep_gen (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hborn : ∀ h m, ∀ i ∈ bm h m, ∀ x ∈ Ro l w, gi l w h x = m → x ∈ birth i) {h : ℕ} {m : ℤ} {i : Fin d}
    (hU : Use h m) (hi : i ∈ bm h m) : Rep φ α bm Use (gen hΦ h m i) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  by_cases hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)
  swap
  · rw [gen_out hΦ hw hm i]
    exact rep_zero
  have h0 := Finset.mem_Ico.1 hm
  have hl : lIdx (wd h m) = m := lIdx_wd h h0.1 h0.2
  have hlen : (wd h m).length = h := wd_length h m
  obtain ⟨c, hc⟩ : ∃ c : Fin d → List Bool → ℂ, ∀ v I, c v I = if v = i ∧ I = wd h m then 1 else 0 :=
    ⟨fun v I => if v = i ∧ I = wd h m then 1 else 0, fun _ _ => rfl⟩
  refine ⟨{wd h m}, c, fun v I hne => ?_, ?_⟩
  · by_cases hvI : v = i ∧ I = wd h m
    · rw [hvI.1, hvI.2, hlen, hl]
      exact ⟨mem_singleton_self _, hU, hi⟩
    · exact absurd ((hc v I).trans (if_neg hvI)) hne
  · filter_upwards [gen_ae hΦ h m i, ae_restrict_mem hI] with x a1 a2
    have h1 : x ∈ CC l w (wd h m) ↔ gi l w h x = m := by
      have h2 := cc_iff (a := l) hw (wd h m) x
      rw [hlen, hl] at h2
      exact h2
    have h3 : ∀ v, avf l w {wd h m} (c v) x = if gi l w h x = m then c v (wd h m) else 0 := by
      intro v
      unfold Endpoint.avf
      rw [sum_singleton]
      by_cases hx : gi l w h x = m
      · rw [if_pos (h1.2 hx), if_pos hx]
      · rw [if_neg fun e => hx (h1.1 e), if_neg hx]
    have h4 : c i (wd h m) = 1 := (hc i (wd h m)).trans (if_pos ⟨rfl, rfl⟩)
    have h5 : ∀ v, v ≠ i → c v (wd h m) = 0 := fun v hv => (hc v (wd h m)).trans (if_neg fun e => hv e.1)
    rw [a1, sum_eq_single i]
    · rw [h3 i, h4]
      by_cases hx : gi l w h x = m
      · have h6 : x ∈ cS l w h m := hx
        rw [Set.indicator_of_mem h6, if_pos hx, one_smul]
        exact birth_column_on birth φ α i x (hborn h m i hi x a2 hx)
      · have h6 : x ∉ cS l w h m := hx
        rw [Set.indicator_of_notMem h6, if_neg hx, zero_smul]
    · intro v _ hv
      rw [h3 v, h5 v hv, ite_self, zero_smul]
    · exact fun h' => absurd (mem_univ i) h'

/-- **Elements of the usable space have piecewise constant coefficients on certified cells.** -/
theorem us_rep (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hborn : ∀ h m, ∀ i ∈ bm h m, ∀ x ∈ Ro l w, gi l w h x = m → x ∈ birth i) {y : LV d l w}
    (hy : y ∈ Us hΦ bm Use) : Rep φ α bm Use y := by
  refine Submodule.span_induction (p := fun y _ => Rep φ α bm Use y) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨h, m, i, hU, hi, rfl⟩
    exact rep_gen hw hΦ hborn hU hi
  · exact rep_zero
  · intro y z _ _ h1 h2
    exact rep_add h1 h2
  · intro s y _ h1
    exact rep_smul s h1

end Rep

/-! ### Lemma 6.5 in `L²` -/

variable {𝒢 : Type*} [Fintype 𝒢]

/-- **The hypotheses of Lemma 6.5** for the groups of one slot and color.  `bm G h m` is the ball mask of the group `G` on
the cell `m` of depth `h`; `Use G h m` says that this cell has a downstream actual use certificate for `G`. -/
structure Sepd (l w : ℝ) (birth : Fin d → Set ℝ) (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ)
    (bm : 𝒢 → ℕ → ℤ → Finset (Fin d)) (Use : 𝒢 → ℕ → ℤ → Prop) (Sep : ℕ → Fin d → Fin d → Prop)
    (B W τ Dm : ℝ) : Prop where
  /-- the main columns are bounded -/
  col : ∀ i, (fun x => φ x i) ∈ ColB B
  /-- the masks are inherited -/
  inh : ∀ G h m, bm G h (m / 2) ⊆ bm G (h + 1) m
  /-- the selected columns are available on the cell -/
  born : ∀ G h m, ∀ i ∈ bm G h m, ∀ x ∈ Ro l w, gi l w h x = m → x ∈ birth i
  /-- a certificate for a cell is a certificate for its ancestors -/
  cert : ∀ G h m, Use G (h + 1) m → Use G h (m / 2)
  /-- the inverse private weights are at most `W` -/
  wpos : 0 ≤ W
  wt : ∀ i, 1 ≤ W * α i ^ 2
  /-- the choice of `τ₂` -/
  tpos : 0 ≤ τ
  small : τ * Dm * W ≤ 1
  /-- equal labels are never separated -/
  irr : ∀ s i, ¬ Sep s i i
  /-- Lemma 6.1: the mismatch bound for separated labels -/
  mism : ∀ i j (u : List Bool), Sep u.length i j → ‖∫ y in CC l w u, φ y i * conj (φ y j)‖ ≤ τ * cr w u
  /-- Lemma 6.4 (3): labels of different groups are separated on overlapping certified cells -/
  sep : ∀ G G', G ≠ G' → ∀ i j h m h' m', Use G h m → i ∈ bm G h m → Use G' h' m' → j ∈ bm G' h' m' →
    (∃ x ∈ Ro l w, gi l w h x = m ∧ gi l w h' x = m') → Sep (max h h') i j
  /-- the number of groups and available labels on a path -/
  cnt : ∀ y ∈ Ro l w, ((univ.filter fun p : 𝒢 × Fin d =>
    ∃ h, Use p.1 h (gi l w h y) ∧ p.2 ∈ bm p.1 h (gi l w h y)).card : ℝ) ≤ Dm

section Sep

variable {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)}
  {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ}

/-- Certificates pass to all ancestors. -/
theorem Sepd.cert_le (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) (hw : 0 < w) (G : 𝒢) {r t : ℕ} (hrt : r ≤ t)
    (x : ℝ) : Use G t (gi l w t x) → Use G r (gi l w r x) := by
  induction t, hrt using Nat.le_induction with
  | base => exact id
  | succ t _ ih =>
    intro h
    refine ih ?_
    rw [gi_half hw t x]
    exact hS.cert G t _ h

/-- Comparable cells of words have a common point. -/
theorem word_point (hw : 0 < w) {I J : List Bool} (h : I <:+ J ∨ J <:+ I) :
    ∃ x ∈ Ro l w, gi l w I.length x = lIdx I ∧ gi l w J.length x = lIdx J := by
  have key : ∀ {I J : List Bool}, I <:+ J → ∃ x, x ∈ CC l w I ∧ x ∈ CC l w J := by
    intro I J h
    have hp := LocalFit.cr_pos hw J
    have hx : LocalFit.ca l w J ∈ CC l w J := by
      show LocalFit.ca l w J ≤ LocalFit.ca l w J ∧ LocalFit.ca l w J < LocalFit.ca l w J + cr w J
      exact ⟨le_rfl, by linarith⟩
    exact ⟨_, cc_suffix hw h hx, hx⟩
  have fin : ∀ x, x ∈ CC l w I → x ∈ CC l w J →
      ∃ x ∈ Ro l w, gi l w I.length x = lIdx I ∧ gi l w J.length x = lIdx J := fun x h1 h2 =>
    ⟨x, cc_sub_root hw I h1, (cc_iff hw I x).1 h1, (cc_iff hw J x).1 h2⟩
  rcases h with h | h
  · obtain ⟨x, h1, h2⟩ := key h
    exact fin x h1 h2
  · obtain ⟨x, h1, h2⟩ := key h
    exact fin x h2 h1

/-- **Lemma 6.5 for elements of the usable spaces.** -/
theorem us_sep (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) (Y : 𝒢 → LV d l w) (hY : ∀ G, Y G ∈ Us hΦ (bm G) (Use G)) :
    ‖∑ G, Y G‖ ^ 2 ≤ 2 * ∑ G, ‖Y G‖ ^ 2 := by
  have hr : ∀ G, ∃ (E : Finset (List Bool)) (c : Fin d → List Bool → ℂ),
      (∀ v I, c v I ≠ 0 → I ∈ E ∧ Use G I.length (lIdx I) ∧ v ∈ bm G I.length (lIdx I)) ∧
        ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
          Y G x = ∑ v, avf l w E (c v) x • privateColumn φ α v x := fun G => us_rep hw hΦ (hS.born G) (hY G)
  choose E c hc hae using hr
  -- a common finite family of cells
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Finset (List Bool), ∀ G, E G ⊆ E₀ :=
    ⟨univ.biUnion E, fun G => subset_biUnion_of_mem E (mem_univ G)⟩
  have hav : ∀ G v x, avf l w (E G) (c G v) x = avf l w E₀ (c G v) x := fun G v x =>
    (avf_sup (hE₀ G) (fun I hI => by_contra fun hne => hI (hc G v I hne).1) x).symm
  have hae' : ∀ G, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
      Y G x = ∑ v, avf l w E₀ (c G v) x • privateColumn φ α v x := by
    intro G
    filter_upwards [hae G] with x hx
    rw [hx]
    exact sum_congr rfl fun v _ => by rw [hav G v x]
  -- the energies in coordinates
  have hE1 : ∀ G, ‖Y G‖ ^ 2 = ∫ y in Ro l w, (‖zph l w E₀ (fun v y => φ y v) c G y‖ ^ 2 +
      ∑ v, α v ^ 2 * ‖avf l w E₀ (c G v) y‖ ^ 2) := by
    intro G
    rw [L2_norm_sq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hae' G] with x hx
    show ‖Y G x‖ ^ 2 = ‖zph l w E₀ (fun v y => φ y v) c G x‖ ^ 2 + ∑ v, α v ^ 2 * ‖avf l w E₀ (c G v) x‖ ^ 2
    rw [hx]
    exact syn_sq φ α (fun v => avf l w E₀ (c G v) x) x
  have hall : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ∀ G,
      Y G x = ∑ v, avf l w E₀ (c G v) x • privateColumn φ α v x := ae_all_iff.2 hae'
  have hE2 : ‖∑ G, Y G‖ ^ 2 = ∫ y in Ro l w, (‖∑ G, zph l w E₀ (fun v y => φ y v) c G y‖ ^ 2 +
      ∑ v, α v ^ 2 * ‖∑ G, avf l w E₀ (c G v) y‖ ^ 2) := by
    rw [L2_norm_sq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hall, Lp.coeFn_fun_finsetSum univ Y] with x hx hs
    have e1 : (∑ G, Y G : LV d l w) x = ∑ v, (∑ G, avf l w E₀ (c G v) x) • privateColumn φ α v x := by
      rw [hs, sum_congr rfl fun G _ => hx G, sum_comm]
      exact sum_congr rfl fun v _ => (sum_smul).symm
    have e2 : ∑ v, (∑ G, avf l w E₀ (c G v) x) * φ x v = ∑ G, zph l w E₀ (fun v y => φ y v) c G x := by
      have e3 : ∀ v, (∑ G, avf l w E₀ (c G v) x) * φ x v = ∑ G, avf l w E₀ (c G v) x * φ x v := fun v =>
        sum_mul univ (fun G => avf l w E₀ (c G v) x) (φ x v)
      rw [sum_congr rfl fun v _ => e3 v, sum_comm]
      exact sum_congr rfl fun G _ => rfl
    show ‖(∑ G, Y G : LV d l w) x‖ ^ 2 = ‖∑ G, zph l w E₀ (fun v y => φ y v) c G x‖ ^ 2 +
      ∑ v, α v ^ 2 * ‖∑ G, avf l w E₀ (c G v) x‖ ^ 2
    rw [e1, ← e2]
    exact syn_sq φ α (fun v => ∑ G, avf l w E₀ (c G v) x) x
  rw [hE2, sum_congr rfl fun G _ => hE1 G]
  refine Endpoint.lemma_6_5 hw E₀ (φ := fun v y => φ y v) (B := B) hS.col (ε := fun v => α v ^ 2) (W := W) (τ := τ)
    (D := Dm) hS.wpos hS.wt hS.tpos hS.small (Sep := Sep) hS.irr hS.mism c ?_ ?_
  · intro G G' hne v v' I _ J _ h1 h2 h3
    exact hS.sep G G' hne v v' _ _ _ _ (hc G v I h1).2.1 (hc G v I h1).2.2 (hc G' v' J h2).2.1 (hc G' v' J h2).2.2
      (word_point hw h3)
  · intro y hy
    refine le_trans (Nat.cast_le.2 (card_le_card fun p hp => ?_)) (hS.cnt y hy)
    have hp' := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨mem_univ p, ?_⟩
    by_contra hno
    refine hp' (sum_eq_zero fun I _ => ?_)
    by_cases hyI : y ∈ CC l w I
    · by_cases h0 : c p.1 p.2 I = 0
      · rw [if_pos hyI, h0]
      · refine (hno ⟨I.length, ?_⟩).elim
        show Use p.1 I.length (gi l w I.length y) ∧ p.2 ∈ bm p.1 I.length (gi l w I.length y)
        rw [(cc_iff hw I y).1 hyI]
        exact (hc p.1 p.2 I h0).2
    · exact if_neg hyI

/-! ### Ranges of the adjoints -/

/-- **At the right endpoint**: a projection output restricted to certified cells of its own depth is usable. -/
theorem cu_us {Φ : Fin d → ℝ → ColumnValue d} (hw : 0 < w)
    (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {bm : ℕ → ℤ → Finset (Fin d)}
    {Use : ℕ → ℤ → Prop} {t : ℕ} {S : Set ℤ} (hSU : ∀ m ∈ S, Use t m) (y : LV d l w) :
    PP hΦ bm t (Cu d l w t S y) ∈ Us hΦ bm Use := by
  rw [PP_Cu hΦ bm hw le_rfl S y]
  have hle : Wo hΦ bm t ≤ (Us hΦ bm Use).comap (Cu d l w t S : LV d l w →ₗ[ℂ] LV d l w) := by
    refine Submodule.span_le.2 ?_
    rintro c ⟨m, i, hi, rfl⟩
    show Cu d l w t S (gen hΦ t m i) ∈ Us hΦ bm Use
    by_cases hm : m ∈ S
    · rw [cut_gen_in hΦ (ρ := id) (fun _ => rfl) hm i]
      exact Submodule.subset_span ⟨t, m, i, hSU m hm, hi, rfl⟩
    · rw [cut_gen_out hΦ (ρ := id) (fun _ => rfl) hm i]
      exact Submodule.zero_mem _
  exact hle (PP_mem_Wo hΦ bm hw t y)

/-- **At the left endpoint**: the restriction to certified cells of the right endpoint is on the input side, and the output
is a combination of columns on whole ancestor cells, which are certified. -/
theorem cu_us_early {Φ : Fin d → ℝ → ColumnValue d} (hw : 0 < w)
    (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {bm : ℕ → ℤ → Finset (Fin d)}
    {Use : ℕ → ℤ → Prop} {r t : ℕ} (hUU : ∀ x, Use t (gi l w t x) → Use r (gi l w r x)) {S : Set ℤ}
    (hSU : ∀ m ∈ S, Use t m) (y : LV d l w) : PP hΦ bm r (Cu d l w t S y) ∈ Us hΦ bm Use := by
  have e : Cu d l w r {m | Use r m} (Cu d l w t S y) = Cu d l w t S y :=
    RR_sub (uS_meas l w t S) (uS_meas l w r {m | Use r m}) (fun x _ hx => hUU x (hSU _ hx)) y
  rw [← e]
  exact cu_us hw hΦ (fun _ hm => hm) (Cu d l w t S y)

/-! ### Rows of different groups -/

/-- **Rows across groups.**  If the adjoints of the rows of the group `G` have ranges in its usable space and satisfy a
synthesis bound with constant `M` for every fixed group, then all rows together satisfy a Bessel bound with constant
`2 M`. -/
theorem group_bessel (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) {κ : Type*} [Fintype κ] {T T' : 𝒢 → κ → LV d l w → LV d l w}
    (hadj : ∀ G k x y, (inner ℂ (T G k x) y : ℂ) = inner ℂ x (T' G k y)) {M : ℝ} (hM : 0 ≤ M)
    (hmem : ∀ G k y, T' G k y ∈ Us hΦ (bm G) (Use G))
    (hsyn : ∀ G (y : κ → LV d l w), ‖∑ k, T' G k (y k)‖ ^ 2 ≤ M * ∑ k, ‖y k‖ ^ 2) (x : LV d l w) :
    ∑ G, ∑ k, ‖T G k x‖ ^ 2 ≤ 2 * M * ‖x‖ ^ 2 := by
  have h1 : ∑ p : 𝒢 × κ, ‖T p.1 p.2 x‖ ^ 2 ≤ 2 * M * ‖x‖ ^ 2 := by
    refine dual_rows (T := fun p : 𝒢 × κ => T p.1 p.2) (T' := fun p : 𝒢 × κ => T' p.1 p.2)
      (fun p x y => hadj p.1 p.2 x y) (mul_nonneg zero_le_two hM) x ?_
    have e1 : ∑ p : 𝒢 × κ, T' p.1 p.2 (T p.1 p.2 x) = ∑ G, ∑ k, T' G k (T G k x) :=
      Fintype.sum_prod_type fun p : 𝒢 × κ => T' p.1 p.2 (T p.1 p.2 x)
    have e2 : ∑ p : 𝒢 × κ, ‖T p.1 p.2 x‖ ^ 2 = ∑ G, ∑ k, ‖T G k x‖ ^ 2 :=
      Fintype.sum_prod_type fun p : 𝒢 × κ => ‖T p.1 p.2 x‖ ^ 2
    show ‖∑ p : 𝒢 × κ, T' p.1 p.2 (T p.1 p.2 x)‖ ^ 2 ≤ 2 * M * ∑ p : 𝒢 × κ, ‖T p.1 p.2 x‖ ^ 2
    rw [e1, e2]
    calc ‖∑ G, ∑ k, T' G k (T G k x)‖ ^ 2 ≤ 2 * ∑ G, ‖∑ k, T' G k (T G k x)‖ ^ 2 :=
          us_sep hw hΦ hS (fun G => ∑ k, T' G k (T G k x)) fun G => Submodule.sum_mem _ fun k _ => hmem G k _
      _ ≤ 2 * ∑ G, M * ∑ k, ‖T G k x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => hsyn G fun k => T G k x) zero_le_two
      _ = 2 * M * ∑ G, ∑ k, ‖T G k x‖ ^ 2 := by rw [← mul_sum, mul_assoc]
  exact le_trans (le_of_eq (Fintype.sum_prod_type fun p : 𝒢 × κ => ‖T p.1 p.2 x‖ ^ 2).symm) h1

end Sep

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.3 (p. 58): variation on certified endpoint cells

For a basic coarse output `Z_{G,s} = L_{G,s} B'_s F` of (14) and a collection of depth intervals `[r, t]` with overlap
multiplicity `M`, restrict at each right endpoint to a union `E_{G,r,t}` of `t`-cells with a downstream actual use
certificate for `G`.  Then

  `∑_{G,[r,t]} ‖1_{E_{G,r,t}} (Z_{G,t} - Z_{G,r})‖² ≤ G₀ ‖F‖²`,

and the same holds for a shared history without outer ball, without the group sum.

* `Zg` — a coarse output for one choice of the pads: `L_{G,n}` is the direct sum over the `n`-cells of the ball projections,
  `B'_n` a word of nested main projections and complements;
* `ball_inc`, `ball_one` — the increments of the outer balls, and the outer balls at one endpoint, are jointly Bessel across
  the groups;
* **`choice_bound`** — the estimate for one choice of the pads;
* `avg_rows` — Jensen for a coupled average with signs: only the total variation of the weights enters;
* **`lemma_7_3`** — the lemma for averaged outputs;
* `Zs`, `cover_card`, **`lemma_7_3_shared`** — the shared history; before the start of the attempt it is zero, and the
  intervals crossing the start are treated by one restriction for every point;
* **`over_small`** — the constant is `exp(log^{O(1)}(2k))` when `m ≤ C log(2k)` and `log(2D) ≤ (2k)^C`.

On the statement:
* the zero convention for the group outputs is a property of the masks: before the start the ball mask is empty;
* no interval coloring is used; the multiplicity enters linearly;
* the hypotheses on the groups are those of Lemma 6.5 (`Sepd`), those on the shared products are those of Lemma 3.4
  (`Fam`).
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero
open Catalog (Nest act)

noncomputable section

variable {d : ℕ} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm D : ℝ}

/-! ### Outer balls -/

section Balls

variable {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)} {κ : Type*} [Fintype κ] {r t : κ → ℕ} {M : ℕ}

/-- **The increments of the outer balls** on certified cells are jointly Bessel across the groups. -/
theorem ball_inc (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) {E : 𝒢 → κ → Set ℤ}
    (hE : ∀ G k, ∀ m ∈ E G k, Use G (t k) m) (z : LV d l w) :
    ∑ G, ∑ k, ‖Cu d l w (t k) (E G k) (PP hΦ (bm G) (t k) z - PP hΦ (bm G) (r k) z)‖ ^ 2 ≤ 2 * M * ‖z‖ ^ 2 := by
  have hL : Nest (pf hΦ bm) := pf_nest hΦ hw hS.inh
  refine group_bessel hw hΦ hS
    (T := fun G k x => Cu d l w (t k) (E G k) (PP hΦ (bm G) (t k) x - PP hΦ (bm G) (r k) x))
    (T' := fun G k y => PP hΦ (bm G) (t k) (Cu d l w (t k) (E G k) y) - PP hΦ (bm G) (r k) (Cu d l w (t k) (E G k) y))
    ?_ (Nat.cast_nonneg M) ?_ ?_ z
  · intro G k x y
    exact (Cu_symm (t k) (E G k) _ y).trans (inc_symm hL G (r k) (t k) x (Cu d l w (t k) (E G k) y))
  · intro G k y
    exact Submodule.sub_mem _ (cu_us hw hΦ (hE G k) y)
      (cu_us_early hw hΦ (fun x => hS.cert_le hw G (hrt k) x) (hE G k) y)
  · intro G y
    have h1 := inc_adj hL G hrt hov fun k => Cu d l w (t k) (E G k) (y k)
    refine le_trans h1 (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg M))
    exact pow_le_pow_left₀ (norm_nonneg _) (Cu_le (t k) (E G k) (y k)) 2

/-- **The outer balls at one endpoint** are jointly Bessel across the groups. -/
theorem ball_one (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) {n : ℕ} {E : 𝒢 → Set ℤ} (hE : ∀ G, ∀ m ∈ E G, Use G n m)
    (z : LV d l w) : ∑ G, ‖Cu d l w n (E G) (PP hΦ (bm G) n z)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  have hL : Nest (pf hΦ bm) := pf_nest hΦ hw hS.inh
  have h := group_bessel hw hΦ hS (κ := Fin 1) (T := fun G _ x => Cu d l w n (E G) (PP hΦ (bm G) n x))
    (T' := fun G _ y => PP hΦ (bm G) n (Cu d l w n (E G) y)) (fun G _ x y => by
      show (inner ℂ (Cu d l w n (E G) (PP hΦ (bm G) n x)) y : ℂ) = inner ℂ x (PP hΦ (bm G) n (Cu d l w n (E G) y))
      rw [Cu_symm, PP_symm]) (M := 1) zero_le_one (fun G _ y => cu_us hw hΦ (hE G) y) (fun G y => by
      rw [Fin.sum_univ_one, Fin.sum_univ_one, one_mul]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (P_le hL n G (Cu d l w n (E G) (y 0))).trans (Cu_le n (E G) (y 0))) z
  have e : ∀ G, ∑ _k : Fin 1, ‖Cu d l w n (E G) (PP hΦ (bm G) n z)‖ ^ 2 =
      ‖Cu d l w n (E G) (PP hΦ (bm G) n z)‖ ^ 2 := fun G => Fin.sum_univ_one _
  have h2 : ∑ G, ∑ _k : Fin 1, ‖Cu d l w n (E G) (PP hΦ (bm G) n z)‖ ^ 2 ≤ 2 * 1 * ‖z‖ ^ 2 := h
  rw [sum_congr rfl fun G _ => e G, mul_one] at h2
  exact h2

end Balls

/-! ### One choice of the pads -/

/-- **A coarse output** `Z_{G,n} = L_{G,n} B'_n F` for one choice of the pads. -/
def Zg (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (bm : 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : ℕ → ℕ → ℤ → Finset (Fin d)) (u : List (ℕ × Bool)) (F : LV d l w) (G : 𝒢)
    (n : ℕ) : LV d l w := PP hΦ (bm G) n (act (pf hΦ mk n) u F)

theorem vwD_succ (D : ℝ) (m : ℕ) : vwD D (m + 1) = vwD D m + cwD D m := sum_range_succ _ _

/-- **Lemma 7.3 for one choice of the pads.** -/
theorem choice_bound (hw : 0 < w) (hD : 2 ≤ D) {bm : 𝒢 → ℕ → ℤ → Finset (Fin d)}
    {mk : ℕ → ℕ → ℤ → Finset (Fin d)} (hF : ∀ j, Fam l w D (mk j) birth φ α)
    (hS : Sepd l w birth φ α bm Use Sep B W τ Dm) {κ : Type*} [Fintype κ] {r t : κ → ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) {E : 𝒢 → κ → Set ℤ} (hE : ∀ G k, ∀ m ∈ E G k, Use G (t k) m)
    (u : List (ℕ × Bool)) (F : LV d l w) :
    ∑ p : 𝒢 × κ, ‖Cu d l w (t p.2) (E p.1 p.2) (Zg ((hF 0).mem hD) bm mk u F p.1 (t p.2) -
      Zg ((hF 0).mem hD) bm mk u F p.1 (r p.2))‖ ^ 2 ≤ 2 * M * (vwD D (u.length + 1) * ‖F‖) ^ 2 := by
  obtain ⟨hΦ, hΦe⟩ : ∃ hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)),
      hΦ = (hF 0).mem hD := ⟨_, rfl⟩
  rw [← hΦe]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h2M : (0 : ℝ) < 2 * M := mul_pos zero_lt_two hM0
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (2 * M) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * M := by
    rw [hs]
    exact Real.sq_sqrt h2M.le
  -- the increments of the outer balls, with the shared product at the left endpoint
  have h1 : ∑ p : 𝒢 × κ, ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2) (act (pf hΦ mk (r p.2)) u F) -
      PP hΦ (bm p.1) (r p.2) (act (pf hΦ mk (r p.2)) u F))‖ ^ 2 ≤ (s * (cwD D u.length * ‖F‖)) ^ 2 := by
    have h3 := ops_comp hw hD hF (fun p : 𝒢 × κ => r p.2)
      (fun p : 𝒢 × κ => (Cu d l w (t p.2) (E p.1 p.2)).comp (PP hΦ (bm p.1) (t p.2) - PP hΦ (bm p.1) (r p.2))) h2M
      (fun g => le_trans (le_of_eq (Fintype.sum_prod_type fun p : 𝒢 × κ =>
        ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2) g - PP hΦ (bm p.1) (r p.2) g)‖ ^ 2))
          (ball_inc hw hΦ hS hrt hov hE g))
      (fun p m g => by
        show Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2) (RR (cS_meas l w (r p.2) m) g) -
          PP hΦ (bm p.1) (r p.2) (RR (cS_meas l w (r p.2) m) g)) = RR (cS_meas l w (r p.2) m)
            (Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2) g - PP hΦ (bm p.1) (r p.2) g))
        rw [PP_cell hΦ (bm p.1) hw (hrt p.2) m g, PP_cell hΦ (bm p.1) hw le_rfl m g, ← map_sub]
        exact RR_comm _ _ _) u F
    rw [mul_pow, hs2]
    exact h3
  -- the variation of the shared product, under the outer ball at the right endpoint
  have h2 : ∑ p : 𝒢 × κ, ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2)
      (act (pf hΦ mk (t p.2)) u F - act (pf hΦ mk (r p.2)) u F))‖ ^ 2 ≤ (s * (vwD D u.length * ‖F‖)) ^ 2 := by
    have h3 := word_var hw hD hF hM hrt hov u F
    have h4 : ∑ p : 𝒢 × κ, ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2)
        (act (pf hΦ mk (t p.2)) u F - act (pf hΦ mk (r p.2)) u F))‖ ^ 2 =
          ∑ k, ∑ G, ‖Cu d l w (t k) (E G k) (PP hΦ (bm G) (t k)
            (act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F))‖ ^ 2 :=
      (Fintype.sum_prod_type fun p : 𝒢 × κ => ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2)
        (act (pf hΦ mk (t p.2)) u F - act (pf hΦ mk (r p.2)) u F))‖ ^ 2).trans sum_comm
    rw [h4]
    calc ∑ k, ∑ G, ‖Cu d l w (t k) (E G k) (PP hΦ (bm G) (t k)
          (act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F))‖ ^ 2
        ≤ ∑ k, 2 * ‖act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F‖ ^ 2 :=
          sum_le_sum fun k _ => ball_one hw hΦ hS (fun G => hE G k) _
      _ = 2 * ∑ k, ‖act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F‖ ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 2 * (M * (vwD D u.length * ‖F‖) ^ 2) := mul_le_mul_of_nonneg_left h3 zero_le_two
      _ = (s * (vwD D u.length * ‖F‖)) ^ 2 := by rw [mul_pow s, hs2, mul_assoc]
  have hv := vwD_nonneg hD u.length
  have hc := cwD_nonneg hD u.length
  have h5 := mink2 univ
    (f := fun p : 𝒢 × κ => ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2)
      (act (pf hΦ mk (t p.2)) u F - act (pf hΦ mk (r p.2)) u F))‖)
    (g := fun p : 𝒢 × κ => ‖Cu d l w (t p.2) (E p.1 p.2) (PP hΦ (bm p.1) (t p.2) (act (pf hΦ mk (r p.2)) u F) -
      PP hΦ (bm p.1) (r p.2) (act (pf hΦ mk (r p.2)) u F))‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (mul_nonneg hs0 (mul_nonneg hv (norm_nonneg F)))
    (mul_nonneg hs0 (mul_nonneg hc (norm_nonneg F))) h2 h1
  have h6 : (s * (vwD D u.length * ‖F‖) + s * (cwD D u.length * ‖F‖)) ^ 2 =
      2 * M * (vwD D (u.length + 1) * ‖F‖) ^ 2 := by
    rw [vwD_succ, ← hs2]
    ring
  rw [← h6]
  refine le_trans (sum_le_sum fun p _ => ?_) h5
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have e : Zg hΦ bm mk u F p.1 (t p.2) - Zg hΦ bm mk u F p.1 (r p.2) =
      PP hΦ (bm p.1) (t p.2) (act (pf hΦ mk (t p.2)) u F - act (pf hΦ mk (r p.2)) u F) +
        (PP hΦ (bm p.1) (t p.2) (act (pf hΦ mk (r p.2)) u F) -
          PP hΦ (bm p.1) (r p.2) (act (pf hΦ mk (r p.2)) u F)) := by
    unfold Zg
    rw [map_sub]
    abel
  rw [e, map_add]
  exact norm_add_le _ _

/-! ### Averages over the pads -/

/-- **Jensen for a coupled average**: the weights are the same for all rows, and may carry signs. -/
theorem avg_rows {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝒜 Q : Type*} [Fintype 𝒜] [Fintype Q]
    (θ : 𝒜 → ℂ) {x : 𝒜 → Q → X} {A : ℝ} (h : ∀ a, ∑ q, ‖x a q‖ ^ 2 ≤ A) :
    ∑ q, ‖∑ a, θ a • x a q‖ ^ 2 ≤ (∑ a, ‖θ a‖) ^ 2 * A := by
  have h0 : 0 ≤ ∑ a, ‖θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ q, ‖∑ a, θ a • x a q‖ ^ 2 ≤ (∑ a, ‖θ a‖) * ∑ a, ‖θ a‖ * ‖x a q‖ ^ 2 := by
    intro q
    have h2 : ‖∑ a, θ a • x a q‖ ≤ ∑ a, ‖θ a‖ * ‖x a q‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => norm_smul _ _))
    have h3 : ∀ a ∈ (univ : Finset 𝒜), (‖θ a‖ * ‖x a q‖) ^ 2 = ‖θ a‖ * (‖θ a‖ * ‖x a q‖ ^ 2) := fun a _ => by ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun a => ‖θ a‖ * ‖x a q‖) (f := fun a => ‖θ a‖)
      (g := fun a => ‖θ a‖ * ‖x a q‖ ^ 2) (fun a _ => norm_nonneg _)
      (fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) h3
  calc ∑ q, ‖∑ a, θ a • x a q‖ ^ 2 ≤ ∑ q, (∑ a, ‖θ a‖) * ∑ a, ‖θ a‖ * ‖x a q‖ ^ 2 := sum_le_sum fun q _ => h1 q
    _ = (∑ a, ‖θ a‖) * ∑ a, ‖θ a‖ * ∑ q, ‖x a q‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        exact congrArg (fun y : ℝ => (∑ a, ‖θ a‖) * y) (sum_congr rfl fun a _ => (mul_sum _ _ _).symm)
    _ ≤ (∑ a, ‖θ a‖) * ∑ a, ‖θ a‖ * A :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)) h0
    _ = (∑ a, ‖θ a‖) ^ 2 * A := by rw [← sum_mul, sq, mul_assoc]

theorem vwD_mono (hD : 2 ≤ D) {m n : ℕ} (h : m ≤ n) : vwD D m ≤ vwD D n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => cwD_nonneg hD j

/-- **Lemma 7.3 (variation on certified endpoint cells).**  The output is a coupled average over the choices `a` of the
pads, with weights `θ a` (signs and the expansion of a fixed number of histories are included), of
`L^a_{G,n} B'^a_n F`, where `B'^a_n` has at most `m` factors.  `M` is the overlap multiplicity of the intervals. -/
theorem lemma_7_3 (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)}
    {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} (hF : ∀ a j, Fam l w D (mk a j) birth φ α)
    (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm) {u : 𝒜 → List (ℕ × Bool)} {m : ℕ}
    (hu : ∀ a, (u a).length ≤ m) {κ : Type*} [Fintype κ] {r t : κ → ℕ} {M : ℕ} (hM : 1 ≤ M) (hrt : ∀ k, r k ≤ t k)
    (hov : Ov r t M) {E : 𝒢 → κ → Set ℤ} (hE : ∀ G k, ∀ i ∈ E G k, Use G (t k) i) (F : LV d l w) :
    ∑ G, ∑ k, ‖Cu d l w (t k) (E G k) (∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F G (t k) -
      ∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F G (r k))‖ ^ 2 ≤
        (∑ a, ‖θ a‖) ^ 2 * (2 * M * (vwD D (m + 1) * ‖F‖) ^ 2) := by
  have h1 : ∀ a, ∑ p : 𝒢 × κ, ‖Cu d l w (t p.2) (E p.1 p.2) (Zg hΦ (bm a) (mk a) (u a) F p.1 (t p.2) -
      Zg hΦ (bm a) (mk a) (u a) F p.1 (r p.2))‖ ^ 2 ≤ 2 * M * (vwD D (m + 1) * ‖F‖) ^ 2 := by
    intro a
    refine le_trans (choice_bound hw hD (hF a) (hS a) hM hrt hov hE (u a) F) ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (Nat.cast_nonneg M))
    exact pow_le_pow_left₀ (mul_nonneg (vwD_nonneg hD _) (norm_nonneg F))
      (mul_le_mul_of_nonneg_right (vwD_mono hD (Nat.succ_le_succ (hu a))) (norm_nonneg F)) 2
  have h2 := avg_rows θ h1
  refine le_trans (le_of_eq ?_) h2
  refine (Fintype.sum_prod_type fun p : 𝒢 × κ => ‖Cu d l w (t p.2) (E p.1 p.2)
    (∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F p.1 (t p.2) -
      ∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F p.1 (r p.2))‖ ^ 2).symm.trans ?_
  refine sum_congr rfl fun p _ => ?_
  have e : Cu d l w (t p.2) (E p.1 p.2) (∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F p.1 (t p.2) -
      ∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F p.1 (r p.2)) = ∑ a, θ a • Cu d l w (t p.2) (E p.1 p.2)
        (Zg hΦ (bm a) (mk a) (u a) F p.1 (t p.2) - Zg hΦ (bm a) (mk a) (u a) F p.1 (r p.2)) := by
    rw [← sum_sub_distrib, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← smul_sub, map_smul]
  exact congrArg (fun y : LV d l w => ‖y‖ ^ 2) e

/-! ### The shared history -/

section Shared

/-- **A shared history** without outer ball; before the start of the attempt it is zero.  `Act n` are the active cells of
depth `n`. -/
def Zs (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (Act : ℕ → Set ℤ) (mk : ℕ → ℕ → ℤ → Finset (Fin d)) (u : List (ℕ × Bool)) (F : LV d l w) (n : ℕ) : LV d l w :=
  Cu d l w n (Act n) (act (pf hΦ mk n) u F)

variable {Act : ℕ → Set ℤ}

/-- Activity is inherited by all descendants. -/
theorem act_up (hw : 0 < w) (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1)) {n n' : ℕ} (hn : n ≤ n') (x : ℝ) :
    gi l w n x ∈ Act n → gi l w n' x ∈ Act n' := by
  induction n', hn using Nat.le_induction with
  | base => exact id
  | succ n' _ ih =>
    intro h
    refine hA n' _ ?_
    rw [← gi_half hw n' x]
    exact ih h

/-- **The start of the attempt lies in at most `M` of the intervals** at every point. -/
theorem cover_card (hw : 0 < w) (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1)) {κ : Type*} [Fintype κ] {r t : κ → ℕ}
    {M : ℕ} (hov : Ov r t M) (x : ℝ) (s : Finset κ)
    (hs : ∀ k ∈ s, x ∈ uS l w (t k) (Act (t k)) \ uS l w (r k) (Act (r k))) : s.card ≤ M := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    exact Nat.zero_le M
  · obtain ⟨k₀, hk₀, h0⟩ := exists_max_image s r h
    refine le_trans (card_le_card fun k hk => ?_) (hov (r k₀))
    refine mem_filter.2 ⟨mem_univ k, h0 k hk, ?_⟩
    by_contra hno
    have h1 : gi l w (t k) x ∈ Act (t k) := (hs k hk).1
    exact (hs k₀ hk₀).2 (act_up hw hA (not_lt.1 hno) x h1)

theorem Cu_diff (hw : 0 < w) (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1)) {n n' : ℕ} (hn : n ≤ n') (y : LV d l w) :
    Cu d l w n' (Act n') y = Cu d l w n (Act n) y +
      RR ((uS_meas l w n' (Act n')).diff (uS_meas l w n (Act n))) y := by
  refine Lp.ext ?_
  filter_upwards [RR_ae (uS_meas l w n' (Act n')) y, RR_ae (uS_meas l w n (Act n)) y,
    RR_ae ((uS_meas l w n' (Act n')).diff (uS_meas l w n (Act n))) y,
    Lp.coeFn_add (Cu d l w n (Act n) y) (RR ((uS_meas l w n' (Act n')).diff (uS_meas l w n (Act n))) y)]
    with x a1 a2 a3 a4
  have a1' : Cu d l w n' (Act n') y x = (uS l w n' (Act n')).indicator (fun x => y x) x := a1
  have a2' : Cu d l w n (Act n) y x = (uS l w n (Act n)).indicator (fun x => y x) x := a2
  rw [a4, Pi.add_apply, a1', a2', a3]
  by_cases h : x ∈ uS l w n (Act n)
  · have h' : x ∈ uS l w n' (Act n') := act_up hw hA hn x h
    have h3 : x ∉ uS l w n' (Act n') \ uS l w n (Act n) := fun e => e.2 h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, Set.indicator_of_notMem h3, add_zero]
  · by_cases h' : x ∈ uS l w n' (Act n')
    · have h2 : x ∈ uS l w n' (Act n') \ uS l w n (Act n) := ⟨h', h⟩
      rw [Set.indicator_of_mem h', Set.indicator_of_notMem h, Set.indicator_of_mem h2, zero_add]
    · have h3 : x ∉ uS l w n' (Act n') \ uS l w n (Act n) := fun e => h' e.1
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, Set.indicator_of_notMem h3, add_zero]

/-- The shared history, for one choice of the pads. -/
theorem shared_bound (hw : 0 < w) (hD : 2 ≤ D) {mk : ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ j, Fam l w D (mk j) birth φ α) (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1)) {κ : Type*} [Fintype κ]
    {r t : κ → ℕ} {M : ℕ} (hM : 1 ≤ M) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) (E : κ → Set ℤ)
    (u : List (ℕ × Bool)) (F : LV d l w) :
    ∑ k, ‖Cu d l w (t k) (E k) (Zs ((hF 0).mem hD) Act mk u F (t k) - Zs ((hF 0).mem hD) Act mk u F (r k))‖ ^ 2 ≤
      M * (vwD D (u.length + 1) * ‖F‖) ^ 2 := by
  obtain ⟨hΦ, hΦe⟩ : ∃ hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)),
      hΦ = (hF 0).mem hD := ⟨_, rfl⟩
  rw [← hΦe]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt M := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = M := by
    rw [hs]
    exact Real.sq_sqrt hM0.le
  have hdm : ∀ k, MeasurableSet (uS l w (t k) (Act (t k)) \ uS l w (r k) (Act (r k))) := fun k =>
    (uS_meas l w (t k) (Act (t k))).diff (uS_meas l w (r k) (Act (r k)))
  have h2 : ∑ k, ‖act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F‖ ^ 2 ≤ (s * (vwD D u.length * ‖F‖)) ^ 2 := by
    rw [mul_pow, hs2]
    exact word_var hw hD hF hM hrt hov u F
  -- the intervals crossing the start of the attempt
  have h1 : ∑ k, ‖RR (hdm k) (act (pf hΦ mk (t k)) u F)‖ ^ 2 ≤ (s * (cwD D u.length * ‖F‖)) ^ 2 := by
    rw [mul_pow, hs2]
    exact ops_comp hw hD hF t (fun k => RR (hdm k)) hM0
      (fun g => cov_rows hdm (fun x _ s' hs' => cover_card hw hA hov x s' hs') g)
      (fun k m g => RR_comm _ _ g) u F
  have hv := vwD_nonneg hD u.length
  have hc := cwD_nonneg hD u.length
  have h5 := mink2 univ (f := fun k => ‖act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F‖)
    (g := fun k => ‖RR (hdm k) (act (pf hΦ mk (t k)) u F)‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (mul_nonneg hs0 (mul_nonneg hv (norm_nonneg F)))
    (mul_nonneg hs0 (mul_nonneg hc (norm_nonneg F))) h2 h1
  have h6 : (s * (vwD D u.length * ‖F‖) + s * (cwD D u.length * ‖F‖)) ^ 2 =
      M * (vwD D (u.length + 1) * ‖F‖) ^ 2 := by
    rw [vwD_succ, ← hs2]
    ring
  rw [← h6]
  refine le_trans (sum_le_sum fun k _ => ?_) h5
  refine pow_le_pow_left₀ (norm_nonneg _) ((Cu_le (t k) (E k) _).trans ?_) 2
  have e : Zs hΦ Act mk u F (t k) - Zs hΦ Act mk u F (r k) =
      Cu d l w (r k) (Act (r k)) (act (pf hΦ mk (t k)) u F - act (pf hΦ mk (r k)) u F) +
        RR (hdm k) (act (pf hΦ mk (t k)) u F) := by
    unfold Zs
    rw [Cu_diff hw hA (hrt k) (act (pf hΦ mk (t k)) u F), map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_left (Cu_le (r k) (Act (r k)) _) _)

/-- **Lemma 7.3 for a shared coarse history** with no outer ball, omitting the group sum. -/
theorem lemma_7_3_shared (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ a j, Fam l w D (mk a j) birth φ α) (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1))
    {u : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hu : ∀ a, (u a).length ≤ m) {κ : Type*} [Fintype κ] {r t : κ → ℕ} {M : ℕ}
    (hM : 1 ≤ M) (hrt : ∀ k, r k ≤ t k) (hov : Ov r t M) (E : κ → Set ℤ) (F : LV d l w) :
    ∑ k, ‖Cu d l w (t k) (E k) (∑ a, θ a • Zs hΦ Act (mk a) (u a) F (t k) -
      ∑ a, θ a • Zs hΦ Act (mk a) (u a) F (r k))‖ ^ 2 ≤
        (∑ a, ‖θ a‖) ^ 2 * (M * (vwD D (m + 1) * ‖F‖) ^ 2) := by
  have h1 : ∀ a, ∑ k, ‖Cu d l w (t k) (E k) (Zs hΦ Act (mk a) (u a) F (t k) - Zs hΦ Act (mk a) (u a) F (r k))‖ ^ 2 ≤
      M * (vwD D (m + 1) * ‖F‖) ^ 2 := by
    intro a
    refine le_trans (shared_bound hw hD (hF a) hA hM hrt hov E (u a) F) ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
    exact pow_le_pow_left₀ (mul_nonneg (vwD_nonneg hD _) (norm_nonneg F))
      (mul_le_mul_of_nonneg_right (vwD_mono hD (Nat.succ_le_succ (hu a))) (norm_nonneg F)) 2
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (avg_rows θ h1)
  have e : Cu d l w (t k) (E k) (∑ a, θ a • Zs hΦ Act (mk a) (u a) F (t k) -
      ∑ a, θ a • Zs hΦ Act (mk a) (u a) F (r k)) = ∑ a, θ a • Cu d l w (t k) (E k)
        (Zs hΦ Act (mk a) (u a) F (t k) - Zs hΦ Act (mk a) (u a) F (r k)) := by
    rw [← sum_sub_distrib, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← smul_sub, map_smul]
  exact congrArg (fun y : LV d l w => ‖y‖ ^ 2) e

end Shared

/-! ### The size of the constant -/

theorem two_exp : (2048 : ℝ) ≤ Real.exp 8 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1 8)
  norm_num

/-- **The constant of Lemma 7.3 is a small overhead.**  With `x = log(2k)`: if the histories have length `m + 1 ≤ A x` and
the catalog budget satisfies `log(2D) ≤ (2k)^A = e^{A x}`, then the constant is at most `exp(25 (A x)²)`. -/
theorem over_small (hD : 2 ≤ D) {A x : ℝ} {m : ℕ} (hm : (m : ℝ) + 1 ≤ A * x) (hlog : Real.log (2 * D) ≤ Real.exp (A * x)) :
    vwD D (m + 1) ≤ Real.exp (25 * (A * x) ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y, y = A * x := ⟨_, rfl⟩
  rw [← hy] at hm hlog ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hy1 : 1 ≤ y := by linarith
  have hl0 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
  -- one factor
  have h1 : ∀ j ∈ range (m + 1), cwD D j ≤ Real.exp (24 * y ^ 2) := by
    intro j hj
    have hj1 : (j : ℝ) + 1 ≤ y := by
      have h2 : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h3 : (j : ℝ) ≤ m := Nat.cast_le.2 h2
      linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h3 : ((j : ℝ) + 1) ^ 3 ≤ Real.exp (3 * y) := by
      have h4 : (j : ℝ) + 1 ≤ Real.exp y := hj1.trans (by linarith [Real.add_one_le_exp y])
      have h5 : Real.exp (3 * y) = Real.exp y ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h5]
      exact pow_le_pow_left₀ hj0 h4 3
    have hb : stageBase D j ≤ Real.exp (12 * y) := by
      have h6 : stageBase D j = 2048 * ((j : ℝ) + 1) ^ 3 * Real.log (2 * D) := rfl
      rw [h6]
      calc 2048 * ((j : ℝ) + 1) ^ 3 * Real.log (2 * D) ≤ Real.exp 8 * Real.exp (3 * y) * Real.exp y :=
            mul_le_mul (mul_le_mul two_exp h3 (pow_nonneg hj0 3) (Real.exp_pos _).le) hlog hl0
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (8 + 3 * y + y) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ Real.exp (12 * y) := Real.exp_le_exp.2 (by linarith)
    have hb0 : 0 ≤ stageBase D j := by linarith [(base_bounds D hD j j le_rfl).1]
    calc cwD D j ≤ Real.exp (12 * y) ^ (2 * (j + 1)) := pow_le_pow_left₀ hb0 hb _
      _ = Real.exp (((2 * (j + 1) : ℕ) : ℝ) * (12 * y)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (24 * y ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hj1 (by linarith : (0 : ℝ) ≤ y)]
  have h7 : vwD D (m + 1) ≤ ((m : ℝ) + 1) * Real.exp (24 * y ^ 2) := by
    have h8 : vwD D (m + 1) ≤ ∑ _j ∈ range (m + 1), Real.exp (24 * y ^ 2) := sum_le_sum h1
    rw [sum_const, card_range, nsmul_eq_mul] at h8
    push_cast at h8
    exact h8
  refine h7.trans ?_
  have h9 : (m : ℝ) + 1 ≤ Real.exp (y ^ 2) := by
    refine hm.trans ?_
    have h10 : y ≤ y ^ 2 := by nlinarith
    linarith [Real.add_one_le_exp (y ^ 2)]
  calc ((m : ℝ) + 1) * Real.exp (24 * y ^ 2) ≤ Real.exp (y ^ 2) * Real.exp (24 * y ^ 2) :=
        mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
    _ = Real.exp (25 * y ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

end

end TrilinearHilbert.Manuscript.Side
