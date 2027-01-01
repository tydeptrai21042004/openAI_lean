/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section03.Lemma3_1_and_3_3
import TrilinearHilbert.Section04.Lemma4_5
import TrilinearHilbert.Section06.Lemma6_6

/-!
# Lemma 6.7 (Catalog closure and its budget), pp. 47–49

## Contents

1. Lemma 6.7 (p. 48): squared increments along changing histories
2. Lemma 6.7 (p. 48): the greedy insertion at one cell, and along a tree
3. Lemma 6.7 (p. 49): the trial cap
4. Lemma 6.7 (p. 48): fresh columns at a failed test
5. Lemma 6.7 (Catalog closure and its budget), pp. 47–49
-/

/-!
# Lemma 6.7 (p. 48): squared increments along changing histories

"Although `X` can change when other projections change, its squared increments can still be charged.  Fix a named
history, a target mask, and a trial sequence of at most `T` insertions.  Every individual positive projection in that
history is nested in the insertion index.  Expand complements and use the binary-prefix argument of Lemma 3.4.  The
target increments are orthogonal rows; the right-hand history is evaluated at the old insertion index."

* `act P w x` — a word of projections `(f, true)` and complements `(f, false)`, the outermost letter first;
* `Nest` — projections `P n f`, nested in the insertion index `n` for every filter `f`;
* `pos_rows` — Lemma 3.3 for words of projections; **`word_rows`** — for words with complements, with the constant
  `(1 + L_T)^{|w|}`;
* `incr_rows` — the increments of one filter are orthogonal rows;
* `gain` — a new column with a moment against the old residual gives an increment of that size;
* **`count_steps`** — the number of insertions charged to one history.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*}

/-! ### Words -/

/-- The action of a word; the first letter acts last.  `true` is the projection, `false` its complement. -/
def act (P : 𝓕 → X →L[ℂ] X) : List (𝓕 × Bool) → X → X
  | [], x => x
  | (f, true) :: w, x => P f (act P w x)
  | (f, false) :: w, x => act P w x - P f (act P w x)

theorem act_nil (P : 𝓕 → X →L[ℂ] X) (x : X) : act P [] x = x := rfl

theorem act_true (P : 𝓕 → X →L[ℂ] X) (f : 𝓕) (w : List (𝓕 × Bool)) (x : X) :
    act P ((f, true) :: w) x = P f (act P w x) := rfl

theorem act_false (P : 𝓕 → X →L[ℂ] X) (f : 𝓕) (w : List (𝓕 × Bool)) (x : X) :
    act P ((f, false) :: w) x = act P w x - P f (act P w x) := rfl

theorem act_append (P : 𝓕 → X →L[ℂ] X) (x : X) : ∀ u w : List (𝓕 × Bool),
    act P (u ++ w) x = act P u (act P w x)
  | [], _ => rfl
  | (f, true) :: u, w => by
      rw [List.cons_append, act_true, act_true, act_append P x u w]
  | (f, false) :: u, w => by
      rw [List.cons_append, act_false, act_false, act_append P x u w]

theorem act_sub (P : 𝓕 → X →L[ℂ] X) (x y : X) : ∀ u : List (𝓕 × Bool),
    act P u (x - y) = act P u x - act P u y
  | [] => rfl
  | (f, true) :: u => by
      rw [act_true, act_true, act_true, act_sub P x y u, map_sub]
  | (f, false) :: u => by
      rw [act_false, act_false, act_false, act_sub P x y u, map_sub]
      abel

/-! ### Nested families -/

/-- Orthogonal projections, nested in the first index for every filter. -/
structure Nest (P : ℕ → 𝓕 → X →L[ℂ] X) : Prop where
  sym : ∀ n f u v, inner ℂ (P n f u) v = inner ℂ u (P n f v)
  idem : ∀ n f x, P n f (P n f x) = P n f x
  nest : ∀ f a b, a ≤ b → ∀ x, P a f (P b f x) = P a f x

variable {P : ℕ → 𝓕 → X →L[ℂ] X}

/-- The energy identity. -/
theorem nest_energy (hP : Nest P) (f : 𝓕) {a b : ℕ} (hab : a ≤ b) (x : X) :
    ‖P b f x - P a f x‖ ^ 2 = ‖P b f x‖ ^ 2 - ‖P a f x‖ ^ 2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  exact real_projection_energy (fun n => (P n f).toLinearMap.toAddMonoidHom)
    (fun n u v => by
      change RCLike.re (inner ℂ (P n f u) v) = RCLike.re (inner ℂ u (P n f v))
      rw [hP.sym])
    (fun n x => hP.idem n f x) (fun a b hab x => hP.nest f a b hab x) a b hab x

/-- The projections are contractions. -/
theorem nest_contract (hP : Nest P) (n : ℕ) (f : 𝓕) (x : X) : ‖P n f x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  exact real_projection_contract (P n f).toLinearMap.toAddMonoidHom
    (fun u v => by
      change RCLike.re (inner ℂ (P n f u) v) = RCLike.re (inner ℂ u (P n f v))
      rw [hP.sym]) (fun x => hP.idem n f x) x

/-- **The increments of one filter are orthogonal rows.** -/
theorem incr_rows (hP : Nest P) (f : 𝓕) (T : ℕ) (x : X) :
    ∑ k ∈ range T, ‖P (k + 1) f x - P k f x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ∑ k ∈ range T, ‖P (k + 1) f x - P k f x‖ ^ 2 = ‖P T f x‖ ^ 2 - ‖P 0 f x‖ ^ 2 := by
    rw [← Finset.sum_range_sub (fun k => ‖P k f x‖ ^ 2) T]
    exact sum_congr rfl fun k _ => nest_energy hP f (Nat.le_succ k) x
  rw [h1]
  linarith [nest_contract hP T f x, sq_nonneg ‖P 0 f x‖]

/-! ### Rows of positive words -/

/-- The layers of a word of projections, indexed from the innermost one. -/
def lay (P : ℕ → 𝓕 → X →L[ℂ] X) (T : ℕ) : List 𝓕 → ℕ → Fin (T + 1) → X →+ X
  | [], _, _ => 0
  | f :: q, i, n => if i = q.length then (P n f).toLinearMap.toAddMonoidHom else lay P T q i n

theorem lay_prod (P : ℕ → 𝓕 → X →L[ℂ] X) (T : ℕ) (n : Fin (T + 1)) (x : X) : ∀ q : List 𝓕,
    finiteProduct (lay P T q) n q.length x = act (P n) (q.map fun f => (f, true)) x
  | [] => rfl
  | f :: q => by
      have h : ∀ m ≤ q.length, finiteProduct (lay P T (f :: q)) n m x =
          finiteProduct (lay P T q) n m x := by
        intro m
        induction m with
        | zero =>
          intro _
          rfl
        | succ m ih =>
          intro hm
          have e : lay P T (f :: q) m n = lay P T q m n := if_neg (by omega)
          show lay P T (f :: q) m n (finiteProduct (lay P T (f :: q)) n m x) =
            lay P T q m n (finiteProduct (lay P T q) n m x)
          rw [ih (Nat.le_of_succ_le hm), e]
      have e : lay P T (f :: q) q.length n = (P n f).toLinearMap.toAddMonoidHom := if_pos rfl
      show lay P T (f :: q) q.length n (finiteProduct (lay P T (f :: q)) n q.length x) =
        P n f (act (P n) (q.map fun f => (f, true)) x)
      rw [h q.length le_rfl, lay_prod P T n x q, e]
      rfl

theorem lay_sym (hP : Nest P) (T : ℕ) : ∀ (q : List 𝓕) (i : ℕ) (n : Fin (T + 1)) (u v : X),
    inner ℂ (lay P T q i n u) v = inner ℂ u (lay P T q i n v)
  | [], _, _, u, v => by
      show inner ℂ (0 : X) v = inner ℂ u (0 : X)
      rw [inner_zero_left, inner_zero_right]
  | f :: q, i, n, u, v => by
      by_cases h : i = q.length
      · have e : lay P T (f :: q) i n = (P n f).toLinearMap.toAddMonoidHom := if_pos h
        rw [e]
        exact hP.sym n f u v
      · have e : lay P T (f :: q) i n = lay P T q i n := if_neg h
        rw [e]
        exact lay_sym hP T q i n u v

theorem lay_nest (hP : Nest P) (T : ℕ) : ∀ (q : List 𝓕) (i : ℕ) (a b : Fin (T + 1)), a ≤ b → ∀ x : X,
    lay P T q i a (lay P T q i b x) = lay P T q i a x
  | [], _, _, _, _, _ => rfl
  | f :: q, i, a, b, hab, x => by
      by_cases h : i = q.length
      · have ea : lay P T (f :: q) i a = (P a f).toLinearMap.toAddMonoidHom := if_pos h
        have eb : lay P T (f :: q) i b = (P b f).toLinearMap.toAddMonoidHom := if_pos h
        rw [ea, eb]
        exact hP.nest f a b hab x
      · have ea : lay P T (f :: q) i a = lay P T q i a := if_neg h
        have eb : lay P T (f :: q) i b = lay P T q i b := if_neg h
        rw [ea, eb]
        exact lay_nest hP T q i a b hab x

theorem lay_idem (hP : Nest P) (T : ℕ) (q : List 𝓕) (i : ℕ) (n : Fin (T + 1)) (x : X) :
    lay P T q i n (lay P T q i n x) = lay P T q i n x := lay_nest hP T q i n n le_rfl x

section Rows

variable {R : Type*} [Fintype R] {Y : Type*} [NormedAddCommGroup Y] {T : ℕ} {N : R → ℕ} {B : R → X →+ Y}

/-- **Lemma 3.3 for a word of projections**, the insertion index depending on the row. -/
theorem pos_rows (hP : Nest P) (hN : ∀ r, N r ≤ T) (hrow : ∀ x, ∑ r, ‖B r x‖ ^ 2 ≤ ‖x‖ ^ 2) (q : List 𝓕)
    (x : X) : √(∑ r, ‖B r (act (P (N r)) (q.map fun f => (f, true)) x)‖ ^ 2) ≤
      dyadicLength T ^ q.length * ‖x‖ := by
  have h := lemma_3_3_prefix (𝕜 := ℂ) (m := q.length) (Y := fun _ : R => Y) (lay P T q)
    (lay_sym hP T q) (lay_idem hP T q) (lay_nest hP T q) (fun r => ⟨N r, Nat.lt_succ_of_le (hN r)⟩) B hrow x
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [lay_prod P T ⟨N r, Nat.lt_succ_of_le (hN r)⟩ x q]
  first
    | done
    | rfl

/-- Minkowski's inequality for finitely many rows. -/
theorem l2_tri (a b : R → Y) :
    √(∑ r, ‖a r - b r‖ ^ 2) ≤ √(∑ r, ‖a r‖ ^ 2) + √(∑ r, ‖b r‖ ^ 2) := by
  have hA : 0 ≤ ∑ r, ‖a r‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ r, ‖b r‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ r, ‖a r‖ * ‖b r‖ ≤ √(∑ r, ‖a r‖ ^ 2) * √(∑ r, ‖b r‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => ‖a r‖) fun r => ‖b r‖
  have h2 : ∑ r, ‖a r - b r‖ ^ 2 ≤ ∑ r, ‖a r‖ ^ 2 + 2 * ∑ r, ‖a r‖ * ‖b r‖ + ∑ r, ‖b r‖ ^ 2 := by
    calc ∑ r, ‖a r - b r‖ ^ 2 ≤ ∑ r, (‖a r‖ ^ 2 + 2 * (‖a r‖ * ‖b r‖) + ‖b r‖ ^ 2) := by
          refine sum_le_sum fun r _ => ?_
          have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a r) (b r)) 2
          calc ‖a r - b r‖ ^ 2 ≤ (‖a r‖ + ‖b r‖) ^ 2 := h3
            _ = ‖a r‖ ^ 2 + 2 * (‖a r‖ * ‖b r‖) + ‖b r‖ ^ 2 := by ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, mul_sum]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h4 := Real.sq_sqrt hA
  have h5 := Real.sq_sqrt hB
  nlinarith

/-- **The row bound for words with complements.** -/
theorem word_rows (hP : Nest P) (hN : ∀ r, N r ≤ T) (hrow : ∀ x, ∑ r, ‖B r x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : X) :
    ∀ (w : List (𝓕 × Bool)) (q : List 𝓕),
      √(∑ r, ‖B r (act (P (N r)) ((q.map fun f => (f, true)) ++ w) x)‖ ^ 2) ≤
        dyadicLength T ^ q.length * (1 + dyadicLength T) ^ w.length * ‖x‖
  | [], q => by
      simp only [List.append_nil]
      rw [List.length_nil, pow_zero, mul_one]
      exact pos_rows hP hN hrow q x
  | (f, true) :: w, q => by
      have hL := paper_L_nonneg T
      have e : (q.map fun f => (f, true)) ++ (f, true) :: w = ((q ++ [f]).map fun f => (f, true)) ++ w := by
        rw [List.map_append, List.append_assoc]
        first
          | done
          | rfl
      have h := word_rows hP hN hrow x w (q ++ [f])
      rw [← e] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, zero_add, pow_succ, pow_succ]
      calc dyadicLength T ^ q.length * dyadicLength T * (1 + dyadicLength T) ^ w.length
          = dyadicLength T ^ q.length * (1 + dyadicLength T) ^ w.length * dyadicLength T := by ring
        _ ≤ dyadicLength T ^ q.length * (1 + dyadicLength T) ^ w.length * (1 + dyadicLength T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = dyadicLength T ^ q.length * ((1 + dyadicLength T) ^ w.length * (1 + dyadicLength T)) := by ring
  | (f, false) :: w, q => by
      have hL := paper_L_nonneg T
      have h1 := word_rows hP hN hrow x w q
      have h2 := word_rows hP hN hrow x w (q ++ [f])
      have e : (q.map fun f => (f, true)) ++ (f, true) :: w = ((q ++ [f]).map fun f => (f, true)) ++ w := by
        rw [List.map_append, List.append_assoc]
        first
          | done
          | rfl
      rw [← e] at h2
      have e2 : ∀ r, B r (act (P (N r)) ((q.map fun f => (f, true)) ++ (f, false) :: w) x) =
          B r (act (P (N r)) ((q.map fun f => (f, true)) ++ w) x) -
            B r (act (P (N r)) ((q.map fun f => (f, true)) ++ (f, true) :: w) x) := fun r => by
        rw [act_append, act_append, act_append, act_false, act_true, act_sub, map_sub]
      simp only [e2]
      refine (l2_tri _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, zero_add, pow_succ, pow_succ]
      ring

/-- The bound for one history. -/
theorem hist_rows (hP : Nest P) (hN : ∀ r, N r ≤ T) (hrow : ∀ x, ∑ r, ‖B r x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : X)
    (w : List (𝓕 × Bool)) :
    √(∑ r, ‖B r (act (P (N r)) w x)‖ ^ 2) ≤ (1 + dyadicLength T) ^ w.length * ‖x‖ := by
  have h := word_rows hP hN hrow x w []
  rw [List.length_nil, pow_zero, one_mul] at h
  exact h

end Rows

/-! ### Charging the insertions -/

/-- **A fresh moment pays for the insertion**: a column in the new range, tested against the old residual. -/
theorem gain (hP : Nest P) {k : ℕ} {f : 𝓕} {c : X} (hc : P (k + 1) f c = c) (x : X) :
    ‖inner ℂ c (x - P k f x)‖ ≤ ‖c‖ * ‖P (k + 1) f x - P k f x‖ := by
  have h1 : inner ℂ c (x - P (k + 1) f x) = (0 : ℂ) := by
    have h2 : inner ℂ c (P (k + 1) f x) = inner ℂ c x := by
      rw [← hP.sym, hc]
    rw [inner_sub_right, h2, sub_self]
  have h3 : inner ℂ c (x - P k f x) = inner ℂ c (P (k + 1) f x - P k f x) := by
    have e : x - P k f x = (x - P (k + 1) f x) + (P (k + 1) f x - P k f x) := by abel
    rw [e, inner_add_right, h1, zero_add]
  rw [h3]
  exact norm_inner_le_norm _ _

theorem paperL_mono {a b : ℕ} (h : a ≤ b) : dyadicLength a ≤ dyadicLength b := by
  unfold dyadicLength
  have h1 : Nat.clog 2 (a + 1) ≤ Nat.clog 2 (b + 1) := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  have h2 : ((Nat.clog 2 (a + 1) : ℕ) : ℝ) ≤ ((Nat.clog 2 (b + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- **The number of insertions charged to one history** `(f, w, b)`: "the target increments are orthogonal rows; the
right-hand history is evaluated at the old insertion index". -/
theorem count_steps (hP : Nest P) {T : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, k < T) (f : 𝓕) (w : List (𝓕 × Bool))
    {b : X} (hb : b ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ k ∈ S, ρ * ‖b‖ ≤
      ‖P (k + 1) f (act (P k) w b) - P k f (act (P k) w b)‖) :
    (S.card : ℝ) * ρ ^ 2 ≤ (1 + dyadicLength T) ^ (2 * w.length) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : S → X →+ X, Δ = fun k => (P (k.1 + 1) f - P k.1 f).toLinearMap.toAddMonoidHom := ⟨_, rfl⟩
  have hΔe : ∀ (k : S) (x : X), Δ k x = P (k.1 + 1) f x - P k.1 f x := fun k x => by
    rw [hΔ]
    rfl
  have hrow : ∀ x, ∑ k : S, ‖Δ k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x
    simp only [hΔe]
    rw [Finset.sum_coe_sort S fun k => ‖P (k + 1) f x - P k f x‖ ^ 2]
    exact (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (hS k hk)) fun k _ _ => sq_nonneg _).trans
      (incr_rows hP f T x)
  have h1 := hist_rows (N := fun k : S => k.1) (B := Δ) hP (fun k => (hS k.1 k.2).le) hrow b w
  have hL := paper_L_nonneg T
  have h2 : (S.card : ℝ) * (ρ * ‖b‖) ^ 2 ≤ ∑ k : S, ‖Δ k (act (P k.1) w b)‖ ^ 2 := by
    calc (S.card : ℝ) * (ρ * ‖b‖) ^ 2 = ∑ _k : S, (ρ * ‖b‖) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ k : S, ‖Δ k (act (P k.1) w b)‖ ^ 2 := sum_le_sum fun k _ => by
          rw [hΔe]
          exact pow_le_pow_left₀ (mul_nonneg hρ hb0.le) (h k.1 k.2) 2
  have h3 : ∑ k : S, ‖Δ k (act (P k.1) w b)‖ ^ 2 ≤ ((1 + dyadicLength T) ^ w.length * ‖b‖) ^ 2 :=
    (Real.sqrt_le_iff.1 h1).2
  have h4 : (S.card : ℝ) * ρ ^ 2 * ‖b‖ ^ 2 ≤ (1 + dyadicLength T) ^ (2 * w.length) * ‖b‖ ^ 2 := by
    calc (S.card : ℝ) * ρ ^ 2 * ‖b‖ ^ 2 = (S.card : ℝ) * (ρ * ‖b‖) ^ 2 := by ring
      _ ≤ ((1 + dyadicLength T) ^ w.length * ‖b‖) ^ 2 := h2.trans h3
      _ = (1 + dyadicLength T) ^ (2 * w.length) * ‖b‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm w.length 2]
  exact le_of_mul_le_mul_right h4 (pow_pos hb0 2)

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.7 (p. 48): the greedy insertion at one cell, and along a tree

"Upon a failed test, Lemma 6.6 supplies a bounded physical column with moment at least the threshold in (13) divided
by `H₀`.  Insert a fresh copy at the target rank. … It follows that rank-`r` insertions at a cell are bounded … It
does not include the number of possible triggering source columns. … This argument also accommodates simultaneous
changes of histories caused by insertions at other ranks: all the underlying positive projections remain nested along
the common insertion sequence. …  There are at most `M` active cells on a path."

* `Cell` — the columns at one cell: a finite set of old vectors for each filter, and the vector of a new column, which
  may depend on its position in the list (its fresh private coordinate);
* `Cell.rng`, `Cell.pr` — the range of a filter and the projection; `Cell.pr_nest` — nestedness; `Cell.new_mem`;
* `st` — the list after `k` insertions; `Cell.st_nest`;
* `Hist` — a named history: the target filter, the word and the base vector;
* **`greedy_cell`** — termination at one cell, with the number of insertions charged to each history;
* `grow`, **`greedy_tree`** — the construction on a tree, with inheritance and the counts on a path.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 𝒞 : Type*}

/-! ### The ranges at one cell -/

/-- The columns at one cell.  `old f` are the vectors of the old columns belonging to the filter `f`; `vn n c` is the
vector of the column `c` inserted at the position `n`; `mn f c` says that `c` belongs to `f`. -/
structure Cell (X 𝓕 𝒞 : Type*) where
  old : 𝓕 → Set X
  fin : ∀ f, (old f).Finite
  vn : ℕ → 𝒞 → X
  mn : 𝓕 → 𝒞 → Prop

namespace Cell

variable (S : Cell X 𝓕 𝒞)

/-- The generators of the range of `f`, when the columns `l` have been inserted. -/
def gen (l : List 𝒞) (f : 𝓕) : Set X :=
  S.old f ∪ {x | ∃ (n : ℕ) (c : 𝒞), l[n]? = some c ∧ S.mn f c ∧ x = S.vn n c}

theorem gen_finite (l : List 𝒞) (f : 𝓕) : (S.gen l f).Finite := by
  refine (S.fin f).union (((Set.finite_Iio l.length).image fun n =>
    if h : n < l.length then S.vn n l[n] else 0).subset ?_)
  rintro x ⟨n, c, hn, _, rfl⟩
  obtain ⟨h, hc⟩ := List.getElem?_eq_some_iff.1 hn
  refine ⟨n, h, ?_⟩
  show (if h : n < l.length then S.vn n l[n] else 0) = S.vn n c
  rw [dif_pos h, hc]

/-- The range of the filter `f`. -/
def rng (l : List 𝒞) (f : 𝓕) : Submodule ℂ X := Submodule.span ℂ (S.gen l f)

theorem rng_proj (l : List 𝒞) (f : 𝓕) : (S.rng l f).HasOrthogonalProjection := by
  haveI : Module.Finite ℂ (S.rng l f) := Module.Finite.span_of_finite ℂ (S.gen_finite l f)
  infer_instance

/-- **The individual projection**: onto the span of all available columns of the filter. -/
def pr (l : List 𝒞) (f : 𝓕) : X →L[ℂ] X :=
  haveI := S.rng_proj l f
  (S.rng l f).starProjection

theorem pr_moment (l : List 𝒞) (f : 𝓕) (x : X) {w : X} (hw : w ∈ S.rng l f) :
    inner ℂ (S.pr l f x) w = inner ℂ x w := by
  haveI := S.rng_proj l f
  exact starProjection_moment (S.rng l f) x w hw

theorem pr_mem (l : List 𝒞) (f : 𝓕) (x : X) : S.pr l f x ∈ S.rng l f := by
  haveI := S.rng_proj l f
  exact (S.rng l f).starProjection_apply_mem x

theorem pr_fix {l : List 𝒞} {f : 𝓕} {w : X} (hw : w ∈ S.rng l f) : S.pr l f w = w := by
  haveI := S.rng_proj l f
  exact Submodule.starProjection_eq_self_iff.2 hw

theorem pr_sym (l : List 𝒞) (f : 𝓕) (u v : X) : inner ℂ (S.pr l f u) v = inner ℂ u (S.pr l f v) := by
  haveI := S.rng_proj l f
  exact starProjection_symmetric (S.rng l f) u v

theorem gen_append (l t : List 𝒞) (f : 𝓕) : S.gen l f ⊆ S.gen (l ++ t) f := by
  rintro x (hx | ⟨n, c, hn, hc, rfl⟩)
  · exact Or.inl hx
  · obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.1 hn
    exact Or.inr ⟨n, c, by rw [List.getElem?_append_left h]; exact hn, hc, rfl⟩

theorem rng_append (l t : List 𝒞) (f : 𝓕) : S.rng l f ≤ S.rng (l ++ t) f :=
  Submodule.span_mono (S.gen_append l t f)

/-- The projections are nested along the insertion sequence. -/
theorem pr_nest (l t : List 𝒞) (f : 𝓕) (x : X) : S.pr l f (S.pr (l ++ t) f x) = S.pr l f x := by
  haveI := S.rng_proj l f
  haveI := S.rng_proj (l ++ t) f
  exact starProjection_nested (S.rng l f) (S.rng (l ++ t) f) (S.rng_append l t f) x

/-- The vector of the newly inserted column is in the range of every filter to which the column belongs. -/
theorem new_mem (l : List 𝒞) {c : 𝒞} {f : 𝓕} (h : S.mn f c) : S.vn l.length c ∈ S.rng (l ++ [c]) f :=
  Submodule.subset_span (Or.inr ⟨l.length, c, List.getElem?_concat_length, h, rfl⟩)

end Cell

/-! ### The insertion sequence -/

/-- The list after `k` insertions. -/
def st (l₀ : List 𝒞) (cs : ℕ → 𝒞) (k : ℕ) : List 𝒞 := l₀ ++ (List.range k).map cs

theorem st_zero (l₀ : List 𝒞) (cs : ℕ → 𝒞) : st l₀ cs 0 = l₀ := by
  unfold st
  rw [List.range_zero, List.map_nil, List.append_nil]

theorem st_succ (l₀ : List 𝒞) (cs : ℕ → 𝒞) (k : ℕ) : st l₀ cs (k + 1) = st l₀ cs k ++ [cs k] := by
  unfold st
  rw [List.range_succ, List.map_append, ← List.append_assoc]
  first
    | done
    | rfl

theorem st_le (l₀ : List 𝒞) (cs : ℕ → 𝒞) (a : ℕ) : ∀ d : ℕ, ∃ t, st l₀ cs (a + d) = st l₀ cs a ++ t
  | 0 => ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | d + 1 => by
      obtain ⟨t, ht⟩ := st_le l₀ cs a d
      refine ⟨t ++ [cs (a + d)], ?_⟩
      rw [← Nat.add_assoc, st_succ, ht, List.append_assoc]

theorem st_congr (l₀ : List 𝒞) {cs cs' : ℕ → 𝒞} {k : ℕ} (h : ∀ j < k, cs j = cs' j) :
    st l₀ cs k = st l₀ cs' k := by
  unfold st
  rw [List.map_congr_left fun j hj => h j (List.mem_range.1 hj)]

/-- The projections along the insertion sequence are a nested family. -/
theorem Cell.st_nest (S : Cell X 𝓕 𝒞) (l₀ : List 𝒞) (cs : ℕ → 𝒞) : Nest fun k f => S.pr (st l₀ cs k) f where
  sym n f u v := S.pr_sym _ f u v
  idem n f x := S.pr_fix (S.pr_mem _ f x)
  nest f a b hab x := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨t, ht⟩ := st_le l₀ cs a d
    show S.pr (st l₀ cs a) f (S.pr (st l₀ cs (a + d)) f x) = S.pr (st l₀ cs a) f x
    rw [ht]
    exact S.pr_nest _ t f x

/-! ### One cell -/

/-- A named history: the target filter, the operator word, and the base vector. -/
structure Hist (X 𝓕 : Type*) where
  tgt : 𝓕
  word : List (𝓕 × Bool)
  base : X

/-- The tested state: the word applied to the base. -/
def Hist.arg (h : Hist X 𝓕) (P : 𝓕 → X →L[ℂ] X) : X := act P h.word h.base

/-- The residual which is tested. -/
def Hist.res (h : Hist X 𝓕) (P : 𝓕 → X →L[ℂ] X) : X := h.arg P - P h.tgt (h.arg P)

/-- **The greedy insertion at one cell terminates.**  `Bad l h` is the failure of the test `h` when the columns `l`
have been inserted; `detect` is the insertion of a fresh column with a moment at least `ρ h ‖base‖`.  The number of
insertions charged to the history `h` is at most `(1 + L_T)^{2m}/ρ_h²`, where `T` is any trial cap larger than the sum
of these numbers. -/
theorem greedy_cell {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H] [Nonempty 𝒞] (S : Cell X 𝓕 𝒞)
    (hist : H → Hist X 𝓕) {ρ : H → ℝ} (hρ : ∀ h, 0 < ρ h) {m T : ℕ} (hm : ∀ h, (hist h).word.length ≤ m)
    (hT : ∑ h, (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 < (T : ℝ)) {Inv : List 𝒞 → Prop} {Bad : List 𝒞 → H → Prop}
    {Q : H → 𝒞 → Prop} {l₀ : List 𝒞} (h0 : Inv l₀)
    (detect : ∀ l h, Inv l → Bad l h → (hist h).base ≠ 0 ∧ ∃ c, Inv (l ++ [c]) ∧ Q h c ∧
      ρ h * ‖(hist h).base‖ ≤ ‖S.pr (l ++ [c]) (hist h).tgt ((hist h).arg (S.pr l)) -
        S.pr l (hist h).tgt ((hist h).arg (S.pr l))‖) :
    ∃ (N : ℕ) (cs : ℕ → 𝒞) (hs : ℕ → H), Inv (st l₀ cs N) ∧ (∀ h, ¬ Bad (st l₀ cs N) h) ∧
      (∀ k < N, Q (hs k) (cs k)) ∧
        ∀ h, (((range N).filter fun k => hs k = h).card : ℝ) ≤ (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 := by
  have hLT := paper_L_nonneg T
  -- traces of insertions
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℕ → (ℕ → 𝒞) → (ℕ → H) → Prop, Tr = fun (N : ℕ) cs hs => Inv (st l₀ cs N) ∧
      ∀ k < N, (hist (hs k)).base ≠ 0 ∧ Q (hs k) (cs k) ∧ ρ (hs k) * ‖(hist (hs k)).base‖ ≤
        ‖S.pr (st l₀ cs (k + 1)) (hist (hs k)).tgt ((hist (hs k)).arg (S.pr (st l₀ cs k))) -
          S.pr (st l₀ cs k) (hist (hs k)).tgt ((hist (hs k)).arg (S.pr (st l₀ cs k)))‖ := ⟨_, rfl⟩
  have cnt : ∀ N ≤ T, ∀ cs hs, Tr N cs hs → ∀ h,
      (((range N).filter fun k => hs k = h).card : ℝ) ≤ (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 := by
    intro N hN cs hs ht h
    rw [hTr] at ht
    obtain ⟨_, ht⟩ := ht
    by_cases hb : (hist h).base = 0
    · have he : (range N).filter (fun k => hs k = h) = ∅ := filter_eq_empty_iff.2 fun k hk hh =>
        (ht k (mem_range.1 hk)).1 (by rw [hh]; exact hb)
      rw [he, card_empty, Nat.cast_zero]
      exact div_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
    · have h1 := count_steps (S.st_nest l₀ cs) (T := N) ((range N).filter fun k => hs k = h)
        (fun k hk => mem_range.1 (mem_filter.1 hk).1) (hist h).tgt (hist h).word hb (hρ h).le (fun k hk => by
          have h2 := (ht k (mem_range.1 (mem_filter.1 hk).1)).2.2
          rw [(mem_filter.1 hk).2] at h2
          exact h2)
      rw [le_div_iff₀ (pow_pos (hρ h) 2)]
      refine h1.trans ?_
      have hL := paper_L_nonneg N
      calc (1 + dyadicLength N) ^ (2 * (hist h).word.length) ≤ (1 + dyadicLength T) ^ (2 * (hist h).word.length) :=
            pow_le_pow_left₀ (by linarith) (by linarith [paperL_mono hN]) _
        _ ≤ (1 + dyadicLength T) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by
            have := hm h
            omega)
  by_contra hcon
  -- otherwise the insertions continue up to the cap
  have step : ∀ N, N ≤ T → ∃ cs hs, Tr N cs hs := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨fun _ => Classical.arbitrary 𝒞, fun _ => Classical.arbitrary H, ?_⟩
      rw [hTr]
      refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      rw [st_zero]
      exact h0
    | succ N ih =>
      intro hN
      have hN' : N ≤ T := Nat.le_of_succ_le hN
      obtain ⟨cs, hs, ht⟩ := ih hN'
      have hbad : ∃ h, Bad (st l₀ cs N) h := by
        by_contra hno
        have ht' := ht
        rw [hTr] at ht'
        exact hcon ⟨N, cs, hs, ht'.1, fun h hh => hno ⟨h, hh⟩, fun k hk => (ht'.2 k hk).2.1, cnt N hN' cs hs ht⟩
      obtain ⟨h, hbh⟩ := hbad
      rw [hTr] at ht
      obtain ⟨hi, ht⟩ := ht
      obtain ⟨hb0, c, hc1, hc2, hc3⟩ := detect _ h hi hbh
      have e1 : ∀ k ≤ N, st l₀ (Function.update cs N c) k = st l₀ cs k := fun k hk =>
        st_congr l₀ fun j hj => Function.update_of_ne (by omega : j ≠ N) c cs
      have e2 : st l₀ (Function.update cs N c) (N + 1) = st l₀ cs N ++ [c] := by
        rw [st_succ, e1 N le_rfl, Function.update_self]
      refine ⟨Function.update cs N c, Function.update hs N h, ?_⟩
      rw [hTr]
      refine ⟨by rw [e2]; exact hc1, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | h'
      · rw [Function.update_of_ne h'.ne, Function.update_of_ne h'.ne, e1 k h'.le, e1 (k + 1) h']
        exact ht k h'
      · rw [h', Function.update_self, Function.update_self, e2, e1 N le_rfl]
        exact ⟨hb0, hc2, hc3⟩
  obtain ⟨cs, hs, ht⟩ := step T le_rfl
  have h1 := cnt T le_rfl cs hs ht
  have h2 : (T : ℝ) = ∑ h, (((range T).filter fun k => hs k = h).card : ℝ) := by
    have h3 := Finset.card_eq_sum_card_fiberwise (s := range T) (t := (univ : Finset H)) (f := hs)
      fun k _ => Finset.mem_coe.2 (mem_univ _)
    rw [card_range] at h3
    exact_mod_cast h3
  have h4 : ∑ h, (((range T).filter fun k => hs k = h).card : ℝ) ≤
      ∑ h, (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 := sum_le_sum fun h _ => h1 h
  linarith

/-! ### Counting ranks -/

/-- The number of columns of rank `R` in a list. -/
def cntr (rk : 𝒞 → ℕ) (R : ℕ) (l : List 𝒞) : ℕ := l.countP fun c => decide (rk c = R)

/-- The number of columns of rank at most `R` in a list. -/
def cntle (rk : 𝒞 → ℕ) (R : ℕ) (l : List 𝒞) : ℕ := l.countP fun c => decide (rk c ≤ R)

theorem cntr_append (rk : 𝒞 → ℕ) (R : ℕ) (l t : List 𝒞) : cntr rk R (l ++ t) = cntr rk R l + cntr rk R t :=
  List.countP_append

theorem cntr_one (rk : 𝒞 → ℕ) (R : ℕ) (c : 𝒞) : cntr rk R [c] = if rk c = R then 1 else 0 := by
  have h : cntr rk R [c] = if decide (rk c = R) = true then 1 else 0 := List.countP_singleton
  rw [h]
  by_cases hh : rk c = R
  · rw [if_pos hh, if_pos (decide_eq_true hh)]
  · have h2 : ¬ (decide (rk c = R) = true) := fun h' => hh (of_decide_eq_true h')
    rw [if_neg hh, if_neg h2]

theorem cntr_range (rk : 𝒞 → ℕ) (R : ℕ) (cs : ℕ → 𝒞) : ∀ N : ℕ,
    cntr rk R ((List.range N).map cs) = ((range N).filter fun k => rk (cs k) = R).card
  | 0 => by
      rw [List.range_zero, range_zero, filter_empty, card_empty]
      rfl
  | N + 1 => by
      have ih := cntr_range rk R cs N
      have h1 : cntr rk R (List.map cs [N]) = if rk (cs N) = R then 1 else 0 := cntr_one rk R (cs N)
      rw [List.range_succ, List.map_append, cntr_append, ih, h1, Finset.range_add_one, filter_insert]
      by_cases h : rk (cs N) = R
      · have hN : N ∉ (range N).filter fun k => rk (cs k) = R := fun hh =>
          notMem_range_self (mem_filter.1 hh).1
        rw [if_pos h, if_pos h, card_insert_of_notMem hN]
      · rw [if_neg h, if_neg h, Nat.add_zero]

theorem cntle_succ (rk : 𝒞 → ℕ) (R : ℕ) : ∀ l : List 𝒞,
    cntle rk (R + 1) l = cntle rk R l + cntr rk (R + 1) l
  | [] => rfl
  | c :: l => by
      have ih := cntle_succ rk R l
      have e1 : cntle rk (R + 1) (c :: l) =
          cntle rk (R + 1) l + if decide (rk c ≤ R + 1) = true then 1 else 0 := List.countP_cons
      have e2 : cntle rk R (c :: l) = cntle rk R l + if decide (rk c ≤ R) = true then 1 else 0 :=
        List.countP_cons
      have e3 : cntr rk (R + 1) (c :: l) =
          cntr rk (R + 1) l + if decide (rk c = R + 1) = true then 1 else 0 := List.countP_cons
      rw [e1, e2, e3, ih]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega

/-- There are no columns of rank zero. -/
theorem cntle_zero (rk : 𝒞 → ℕ) {l : List 𝒞} (h : ∀ c ∈ l, 1 ≤ rk c) : cntle rk 0 l = 0 := by
  refine List.countP_eq_zero.2 fun c hc hh => ?_
  have h1 := h c hc
  have h2 : rk c ≤ 0 := of_decide_eq_true hh
  omega

/-! ### The tree -/

/-- The recursion along the tree: the list of a child extends the list of its parent. -/
def grow (ext : List Bool → List 𝒞 → List 𝒞) : List Bool → List 𝒞
  | [] => ext [] []
  | b :: w => ext (b :: w) (grow ext w)

/-- The number of active cells on the path to `w`. -/
def actc (Act : Set (List Bool)) : List Bool → ℕ
  | [] => by classical exact if ([] : List Bool) ∈ Act then 1 else 0
  | b :: w => by classical exact (if b :: w ∈ Act then 1 else 0) + actc Act w

/-- **The closure on a tree.**  At every active cell the insertion is run, starting from the inherited list.  The
number of new columns of rank `R` on a path is at most the number of active cells times the sum of the charges of the
histories of target rank `R`.  `Inv w` is any property of the list at the cell `w` which is inherited. -/
theorem greedy_tree {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H] [Nonempty 𝒞] {Act : Set (List Bool)}
    (S : List Bool → Cell X 𝓕 𝒞) (hist : List Bool → H → Hist X 𝓕) (rkh : H → ℕ) (rk : 𝒞 → ℕ) {ρ : H → ℝ}
    (hρ : ∀ h, 0 < ρ h) {m T : ℕ} (hm : ∀ w h, (hist w h).word.length ≤ m)
    (hT : ∑ h, (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 < (T : ℝ)) {Inv : List Bool → List 𝒞 → Prop}
    {Bad : List Bool → List 𝒞 → H → Prop} {Q : List Bool → H → 𝒞 → Prop} (h0 : Inv [] [])
    (hinh : ∀ b w l, Inv w l → Inv (b :: w) l) (hQ : ∀ w h c, Q w h c → rk c = rkh h)
    (detect : ∀ w ∈ Act, ∀ l h, Inv w l → Bad w l h → (hist w h).base ≠ 0 ∧ ∃ c, Inv w (l ++ [c]) ∧ Q w h c ∧
      ρ h * ‖(hist w h).base‖ ≤ ‖(S w).pr (l ++ [c]) (hist w h).tgt ((hist w h).arg ((S w).pr l)) -
        (S w).pr l (hist w h).tgt ((hist w h).arg ((S w).pr l))‖) :
    ∃ cat : List Bool → List 𝒞, (∀ b w, cat w <+: cat (b :: w)) ∧ (∀ w, Inv w (cat w)) ∧
      (∀ w ∈ Act, ∀ h, ¬ Bad w (cat w) h) ∧ ∀ w R, (cntr rk R (cat w) : ℝ) ≤
        actc Act w * ∑ h ∈ univ.filter (fun h => rkh h = R), (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, C = fun (R : ℕ) =>
    ∑ h ∈ univ.filter (fun h => rkh h = R), (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 := ⟨_, rfl⟩
  -- the extension at one active cell
  have hext : ∀ w ∈ Act, ∀ l, Inv w l → ∃ l', l <+: l' ∧ Inv w l' ∧ (∀ h, ¬ Bad w l' h) ∧
      ∀ R, (cntr rk R l' : ℝ) ≤ cntr rk R l + C R := by
    intro w hw l hl
    obtain ⟨N, cs, hs, h1, h2, h3, h4⟩ := greedy_cell (S w) (hist w) hρ (hm w) hT (Inv := Inv w) (Bad := Bad w)
      (Q := Q w) (l₀ := l) hl (detect w hw)
    refine ⟨st l cs N, ⟨_, rfl⟩, h1, h2, fun R => ?_⟩
    have h5 : cntr rk R (st l cs N) = cntr rk R l + ((range N).filter fun k => rk (cs k) = R).card := by
      unfold st
      rw [cntr_append, cntr_range]
    have h6 : (range N).filter (fun k => rk (cs k) = R) =
        (range N).filter fun k => hs k ∈ univ.filter (fun h => rkh h = R) := by
      refine filter_congr fun k hk => ?_
      rw [hQ w _ _ (h3 k (mem_range.1 hk)), mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    have h7 : ((range N).filter fun k => hs k ∈ univ.filter (fun h => rkh h = R)).card =
        ∑ h ∈ univ.filter (fun h => rkh h = R), ((range N).filter fun k => hs k = h).card := by
      have h8 := Finset.card_eq_sum_card_fiberwise
        (s := (range N).filter fun k => hs k ∈ univ.filter (fun h => rkh h = R))
        (t := univ.filter fun h => rkh h = R) (f := hs)
        fun k hk => Finset.mem_coe.2 (mem_filter.1 (Finset.mem_coe.1 hk)).2
      rw [h8]
      refine sum_congr rfl fun h hh => ?_
      rw [filter_filter]
      congr 1
      exact filter_congr fun k _ => ⟨fun h' => h'.2, fun h' => ⟨by rw [h']; exact hh, h'⟩⟩
    rw [h5, h6, h7, Nat.cast_add, Nat.cast_sum, hC]
    exact add_le_add le_rfl (sum_le_sum fun h _ => h4 h)
  obtain ⟨ext, hE⟩ : ∃ ext : List Bool → List 𝒞 → List 𝒞, ext = fun w l =>
      if h : w ∈ Act ∧ Inv w l then (hext w h.1 l h.2).choose else l := ⟨_, rfl⟩
  have e1 : ∀ w l, w ∈ Act → Inv w l → l <+: ext w l ∧ Inv w (ext w l) ∧ (∀ h, ¬ Bad w (ext w l) h) ∧
      ∀ R, (cntr rk R (ext w l) : ℝ) ≤ cntr rk R l + C R := by
    intro w l hw hl
    have h : ext w l = (hext w hw l hl).choose := by
      rw [hE]
      exact dif_pos ⟨hw, hl⟩
    rw [h]
    exact (hext w hw l hl).choose_spec
  have e2 : ∀ w l, w ∉ Act → ext w l = l := by
    intro w l hw
    rw [hE]
    exact dif_neg fun h => hw h.1
  have hInv : ∀ w, Inv w (grow ext w) := by
    intro w
    induction w with
    | nil =>
      show Inv [] (ext [] [])
      by_cases hw : ([] : List Bool) ∈ Act
      · exact (e1 _ _ hw h0).2.1
      · rw [e2 _ _ hw]
        exact h0
    | cons b w ih =>
      show Inv (b :: w) (ext (b :: w) (grow ext w))
      by_cases hw : b :: w ∈ Act
      · exact (e1 _ _ hw (hinh b w _ ih)).2.1
      · rw [e2 _ _ hw]
        exact hinh b w _ ih
  refine ⟨grow ext, fun b w => ?_, hInv, fun w hw h => ?_, fun w R => ?_⟩
  · show grow ext w <+: ext (b :: w) (grow ext w)
    by_cases hw : b :: w ∈ Act
    · exact (e1 _ _ hw (hinh b w _ (hInv w))).1
    · rw [e2 _ _ hw]
  · cases w with
    | nil => exact (e1 _ _ hw h0).2.2.1 h
    | cons b w => exact (e1 _ _ hw (hinh b w _ (hInv w))).2.2.1 h
  · have hR : ∑ h ∈ univ.filter (fun h => rkh h = R), (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 = C R := by rw [hC]
    rw [hR]
    have hn : cntr rk R ([] : List 𝒞) = 0 := rfl
    induction w with
    | nil =>
      show (cntr rk R (ext [] []) : ℝ) ≤ ((if ([] : List Bool) ∈ Act then 1 else 0 : ℕ) : ℝ) * C R
      by_cases hw : ([] : List Bool) ∈ Act
      · have h1 := (e1 _ _ hw h0).2.2.2 R
        rw [hn, Nat.cast_zero, zero_add] at h1
        rw [if_pos hw, Nat.cast_one, one_mul]
        exact h1
      · rw [e2 _ _ hw, hn, if_neg hw, Nat.cast_zero, zero_mul]
    | cons b w ih =>
      show (cntr rk R (ext (b :: w) (grow ext w)) : ℝ) ≤
        (((if b :: w ∈ Act then 1 else 0) + actc Act w : ℕ) : ℝ) * C R
      by_cases hw : b :: w ∈ Act
      · have h1 := (e1 _ _ hw (hinh b w _ (hInv w))).2.2.2 R
        rw [if_pos hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      · rw [e2 _ _ hw, if_neg hw, Nat.zero_add]
        exact ih

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.7 (p. 49): the trial cap

"Starting with a basic bound `n₀`, choose `n_r/n_{r-1} = exp(k^{C₂})` with `C₂` sufficiently large, and set the global
trial cap to the resulting `n_max`, with spare fixed factors.  Since there are only `L + 5 = k^{O(1)}` ranks,
`log n_max = k^{O(1)}`.  With `T = n_max` the binary-prefix factor is much smaller than the chosen ratio for large `k`.
Thus no trial cap is attained."

Here the ratio itself is taken to be `1 + A (1 + L_T)^{2m}`, with the binary-prefix factor at the cap `T` included, and
the cap is chosen first:

* `paperL_cap` — `L_T ≤ 5 + 2q` if `T ≤ e^q + 1`;
* `poly_cap`, `cap_chain`, `cap_L` — the arithmetic;
* **`cap_exists`** — there is a quasi-polynomial `T` with `n₀ (1 + A (1 + L_T)^{2m})^Λ ≤ T`, if `A` and `n₀` are
  quasi-polynomial and `m`, `Λ` are polynomial in `x`.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Quasi

noncomputable section

/-- The binary-prefix constant of a cap `T ≤ e^q + 1`. -/
theorem paperL_cap {q : ℝ} (hq : 0 ≤ q) {T : ℕ} (hT : (T : ℝ) ≤ Real.exp q + 1) : dyadicLength T ≤ 5 + 2 * q := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈q⌉₊ := ⟨_, rfl⟩
  have h1 : q ≤ j := by
    rw [hj]
    exact Nat.le_ceil q
  have h2 : (j : ℝ) ≤ q + 1 := by
    rw [hj]
    exact (Nat.ceil_lt_add_one hq).le
  have h3 : Real.exp q ≤ (4 : ℝ) ^ j := by
    calc Real.exp q ≤ Real.exp ((j : ℝ) * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact h1)
      _ = Real.exp 1 ^ j := Real.exp_nat_mul 1 j
      _ ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) j
  have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h4 : ((2 ^ (2 * j + 2) : ℕ) : ℝ) = (4 : ℝ) ^ j * 4 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, h22]
  have h5 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h6 : ((T + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * j + 2) : ℕ) : ℝ) := by
    rw [h4, Nat.cast_add, Nat.cast_one]
    linarith
  have h7 : Nat.clog 2 (T + 1) ≤ 2 * j + 2 := Nat.clog_le_of_le_pow (by exact_mod_cast h6)
  have h8 : ((Nat.clog 2 (T + 1) : ℕ) : ℝ) ≤ 2 * (j : ℝ) + 2 := by exact_mod_cast h7
  unfold dyadicLength
  linarith

/-- The polynomial inequality behind the trial cap. -/
theorem poly_cap {k w z c : ℝ} (hk : 0 ≤ k) (hw : 1 ≤ w) (hz : 1 ≤ z) (hc : 1 ≤ c) :
    k * w + k * w * (1 + (k * w + 2 * (k * w) * ((5 + 3 * c) * z))) ≤
      (2 * k + 17 * k ^ 2) * (c * (w * w * z)) := by
  have hw0 : 0 ≤ w := by linarith
  have hz0 : 0 ≤ z := by linarith
  have h1 : w ≤ w * w := le_mul_of_one_le_left hw0 hw
  have h2 : w * w ≤ w * w * z := le_mul_of_one_le_right (mul_nonneg hw0 hw0) hz
  have h3 : w * w * z ≤ c * (w * w * z) := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hw0 hw0) hz0) hc
  have a1 : 2 * k * w ≤ 2 * k * (c * (w * w * z)) :=
    mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (mul_nonneg (by norm_num) hk)
  have a2 : k ^ 2 * (w * w) ≤ k ^ 2 * (c * (w * w * z)) := mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg k)
  have a3 : 10 * k ^ 2 * (w * w * z) ≤ 10 * k ^ 2 * (c * (w * w * z)) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg k))
  calc k * w + k * w * (1 + (k * w + 2 * (k * w) * ((5 + 3 * c) * z))) =
        2 * k * w + k ^ 2 * (w * w) + 10 * k ^ 2 * (w * w * z) + 6 * k ^ 2 * (c * (w * w * z)) := by ring
    _ ≤ 2 * k * (c * (w * w * z)) + k ^ 2 * (c * (w * w * z)) + 10 * k ^ 2 * (c * (w * w * z)) +
        6 * k ^ 2 * (c * (w * w * z)) := by linarith
    _ = (2 * k + 17 * k ^ 2) * (c * (w * w * z)) := by ring

/-- The product of the ratios, with the binary-prefix factor bounded by an exponential. -/
theorem cap_chain {k w z c L A n₀ : ℝ} {m Λ : ℕ} (hk : 0 ≤ k) (hw : 1 ≤ w) (hz : 1 ≤ z) (hc : 0 ≤ c) (hL0 : 0 ≤ L)
    (hL : 1 + L ≤ Real.exp ((5 + 3 * c) * z)) (hA0 : 0 ≤ A) (hA : A ≤ Real.exp (k * w))
    (hn : n₀ ≤ Real.exp (k * w)) (hm : (m : ℝ) ≤ k * w) (hΛ : (Λ : ℝ) ≤ k * w) :
    n₀ * (1 + A * (1 + L) ^ (2 * m)) ^ Λ ≤
      Real.exp (k * w + k * w * (1 + (k * w + 2 * (k * w) * ((5 + 3 * c) * z)))) := by
  have hkw : 0 ≤ k * w := mul_nonneg hk (by linarith)
  have hcz : 0 ≤ (5 + 3 * c) * z := mul_nonneg (by linarith) (by linarith)
  have hL1 : 0 ≤ 1 + L := by linarith
  have h1 : (1 + L) ^ (2 * m) ≤ Real.exp (2 * (k * w) * ((5 + 3 * c) * z)) := by
    calc (1 + L) ^ (2 * m) ≤ Real.exp ((5 + 3 * c) * z) ^ (2 * m) := pow_le_pow_left₀ hL1 hL _
      _ = Real.exp (((2 * m : ℕ) : ℝ) * ((5 + 3 * c) * z)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * (k * w) * ((5 + 3 * c) * z)) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hcz)
          rw [Nat.cast_mul, Nat.cast_ofNat]
          linarith
  obtain ⟨u, hu⟩ : ∃ u, u = k * w + 2 * (k * w) * ((5 + 3 * c) * z) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact add_nonneg hkw (mul_nonneg (mul_nonneg (by norm_num) hkw) hcz)
  have h2 : A * (1 + L) ^ (2 * m) ≤ Real.exp u := by
    calc A * (1 + L) ^ (2 * m) ≤ Real.exp (k * w) * Real.exp (2 * (k * w) * ((5 + 3 * c) * z)) :=
          mul_le_mul hA h1 (pow_nonneg hL1 _) (Real.exp_pos _).le
      _ = Real.exp u := by rw [← Real.exp_add, hu]
  have h3 : 1 + A * (1 + L) ^ (2 * m) ≤ Real.exp (1 + u) := by
    have h4 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have h5 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : 2 * Real.exp u ≤ Real.exp 1 * Real.exp u := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    rw [Real.exp_add]
    linarith
  have h4 : 0 ≤ 1 + A * (1 + L) ^ (2 * m) := add_nonneg zero_le_one (mul_nonneg hA0 (pow_nonneg hL1 _))
  have h5 : (1 + A * (1 + L) ^ (2 * m)) ^ Λ ≤ Real.exp (k * w * (1 + u)) := by
    calc (1 + A * (1 + L) ^ (2 * m)) ^ Λ ≤ Real.exp (1 + u) ^ Λ := pow_le_pow_left₀ h4 h3 Λ
      _ = Real.exp ((Λ : ℝ) * (1 + u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (k * w * (1 + u)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hΛ (by linarith))
  rw [← hu, Real.exp_add]
  exact mul_le_mul hn h5 (pow_nonneg h4 _) (Real.exp_pos _).le

/-- The binary-prefix factor at the cap `e^{C z^C}`. -/
theorem cap_L {C : ℕ} {z q : ℝ} (hz : 1 ≤ z) (hq : q = C * z ^ C) {T : ℕ} (hT : (T : ℝ) ≤ Real.exp q + 1) :
    1 + dyadicLength T ≤ Real.exp ((5 + 3 * (C : ℝ)) * z) := by
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hzC : 1 ≤ z ^ C := one_le_pow₀ hz
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg hC0 (by linarith)
  have h1 := paperL_cap hq0 hT
  have h2 : 6 + 2 * q ≤ (6 + 2 * (C : ℝ)) * z ^ C := by
    have e : (6 + 2 * (C : ℝ)) * z ^ C = 6 * z ^ C + 2 * ((C : ℝ) * z ^ C) := by ring
    rw [e, hq]
    linarith
  have h3 : 6 + 2 * (C : ℝ) ≤ Real.exp (5 + 2 * (C : ℝ)) := by linarith [Real.add_one_le_exp (5 + 2 * (C : ℝ))]
  have h4 : z ^ C ≤ Real.exp ((C : ℝ) * z) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp z]) C
  have h5 : (C : ℝ) ≤ (C : ℝ) * z := le_mul_of_one_le_right hC0 hz
  calc 1 + dyadicLength T ≤ 6 + 2 * q := by linarith
    _ ≤ (6 + 2 * (C : ℝ)) * z ^ C := h2
    _ ≤ Real.exp (5 + 2 * (C : ℝ)) * Real.exp ((C : ℝ) * z) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (5 + 2 * (C : ℝ) + (C : ℝ) * z) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((5 + 3 * (C : ℝ)) * z) := by
        refine Real.exp_le_exp.2 ?_
        have e : (5 + 3 * (C : ℝ)) * z = 5 * z + 3 * ((C : ℝ) * z) := by ring
        rw [e]
        linarith

/-- **The trial cap.** -/
theorem cap_exists (K₀ : ℕ) : ∃ K : ℕ, ∀ {x : ℝ}, 0 ≤ x → ∀ {A n₀ : ℝ} {m Λ : ℕ}, 0 ≤ A → A ≤ qp K₀ x →
    n₀ ≤ qp K₀ x → (m : ℝ) ≤ K₀ * (1 + x) ^ K₀ → (Λ : ℝ) ≤ K₀ * (1 + x) ^ K₀ →
      ∃ T : ℕ, (T : ℝ) ≤ qp K x ∧ n₀ * (1 + A * (1 + dyadicLength T) ^ (2 * m)) ^ Λ ≤ T := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, c₁ = 2 * K₀ + 17 * K₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * K₀ + 1 + c₁ := ⟨_, rfl⟩
  refine ⟨(2 + C + 1) * 2 ^ (2 + C + 1) + 1 * (2 + C + 1), ?_⟩
  intro x hx A n₀ m Λ hA0 hA hn hm hΛ
  obtain ⟨z, hz⟩ : ∃ z, z = 2 + x := ⟨_, rfl⟩
  have hz2 : 2 ≤ z := by
    rw [hz]
    linarith
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 ≤ z := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = C * z ^ C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈Real.exp q⌉₊ := ⟨_, rfl⟩
  have hT1 : Real.exp q ≤ T := by
    rw [hT]
    exact Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ Real.exp q + 1 := by
    rw [hT]
    exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  refine ⟨T, ?_, le_trans ?_ hT1⟩
  · have hx1 : 0 ≤ 1 + x := by linarith
    have e : Real.exp q = qp C (1 + x) := by
      have e1 : 1 + (1 + x) = z := by
        rw [hz]
        ring
      unfold qp
      rw [e1, hq]
    rw [e] at hT2
    have h1 : (T : ℝ) ≤ qp (2 + C + 1) (1 + x) := hT2.trans (add_le_qp hx1 le_rfl (one_le_qp 1 hx1))
    have h2 : 1 + (1 + x) ≤ ((2 : ℕ) : ℝ) * (1 + x) ^ 1 := by
      rw [pow_one, Nat.cast_ofNat]
      linarith
    exact h1.trans (qp_comp (2 + C + 1) 2 1 hx hx1 h2)
  · obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K₀ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = z ^ K₀ := ⟨_, rfl⟩
    have hk0 : 0 ≤ k := by
      rw [hk]
      exact Nat.cast_nonneg _
    have hw1 : 1 ≤ w := by
      rw [hw]
      exact one_le_pow₀ hz1
    have hC1 : (1 : ℝ) ≤ C := by
      have h : 1 ≤ C := by omega
      exact_mod_cast h
    -- the polynomial bounds in terms of `z`
    have hpow : (K₀ : ℝ) * (1 + x) ^ K₀ ≤ k * w := by
      rw [hk, hw]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ K₀) (Nat.cast_nonneg _)
      rw [hz]
      linarith
    have hqp : qp K₀ x ≤ Real.exp (k * w) := Real.exp_le_exp.2 hpow
    have h1 := cap_chain hk0 hw1 hz1 (Nat.cast_nonneg C : (0 : ℝ) ≤ C) (paper_L_nonneg T) (cap_L hz1 hq hT2) hA0
      (hA.trans hqp) (hn.trans hqp) (hm.trans hpow) (hΛ.trans hpow)
    refine h1.trans (Real.exp_le_exp.2 ((poly_cap hk0 hw1 hz1 hC1).trans ?_))
    -- `c₁ z^{2K₀+1} ≤ z^{c₁} z^{2K₀+1}`
    have e1 : 2 * k + 17 * k ^ 2 = c₁ := by
      rw [hc₁, hk]
      push_cast
      first
        | done
        | ring
    have e2 : w * w * z = z ^ (2 * K₀ + 1) := by
      rw [hw]
      ring
    have h2 : (c₁ : ℝ) ≤ z ^ c₁ := by
      have h3 : ((c₁ : ℕ) : ℝ) ≤ ((2 ^ c₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := c₁)).le
      rw [Nat.cast_pow, Nat.cast_ofNat] at h3
      exact h3.trans (pow_le_pow_left₀ (by norm_num) hz2 c₁)
    have h3 : (0 : ℝ) ≤ C * z ^ (2 * K₀ + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)
    have e3 : q = z ^ c₁ * (C * z ^ (2 * K₀ + 1)) := by
      have e4 : z ^ C = z ^ (2 * K₀ + 1) * z ^ c₁ := by rw [← pow_add, ← hC]
      rw [hq, e4]
      ring
    rw [e1, e2, e3]
    exact mul_le_mul_of_nonneg_right h2 h3

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.7 (p. 48): fresh columns at a failed test

"Upon a failed test, Lemma 6.6 supplies a bounded physical column with moment at least the threshold in (13) divided
by `H₀`.  Insert a fresh copy at the target rank.  Its new private coordinate is zero in the old tested state and in
the old projection.  Thus that physical moment equals the vector inner product with the old orthogonal residual. …
Indeed the fresh vector column has uniformly bounded norm, and projection onto its component orthogonal to the old
range gives this inequality.  If the base has zero norm no test fails."

* `Vec P` — vector functions on a normalized cell: the physical coordinate `none` and one private coordinate `some p`
  for each `p : P`; `crd` — the coordinates; `colv φ ε p` — the vector of a column with private weight `ε`;
* `Fre n` — the vectors which vanish in the fresh coordinates from the position `n` on;
* `Fil` — a filter: slot, rank, vertex mask; `Lab` — an inserted label: slot, rank, vertex and template parameters;
* `mkCell` — the columns at a cell; the column inserted at the position `n` has the private coordinate `n`;
* `lft` — a class as a function on the cell; `moment` — moments are inner products;
* `Test66` — the conclusion of Lemma 6.6 with the constant `H₀`; **`detect_new`** — a failed test gives a fresh column
  of the target slot and rank, and an increment of the target projection of size `t₀/(2H₀)`.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory
open TagGraph (TagT)
open VonNeumann (nrm)
open Decomposition (ν0)
open Detect (res01)
open LocalFit (FF Opp L2 cls cls_eq cls_inner cls_norm_le col_mem)
open Separate (tmpl tmpl_norm tmpl_cont IsRes Src Btag mom_int)
open scoped Classical ComplexConjugate ENNReal

noncomputable section

/-! ### Vector functions on a cell -/

/-- Vector functions on a normalized cell, with the private coordinates `P`. -/
abbrev Vec (P : Type*) : Type _ := ↥(lp (fun _ : Option P => ↥(Lp ℂ 2 ν0)) 2)

section Vectors

variable {P : Type*}

/-- The coordinates; `none` is the physical one. -/
def crd (x : Vec P) (i : Option P) : ↥(Lp ℂ 2 ν0) := x i

theorem crd_add (x y : Vec P) (i : Option P) : crd (x + y) i = crd x i + crd y i := rfl

theorem crd_sub (x y : Vec P) (i : Option P) : crd (x - y) i = crd x i - crd y i := rfl

theorem crd_smul (c : ℂ) (x : Vec P) (i : Option P) : crd (c • x) i = c • crd x i := rfl

theorem crd_zero (i : Option P) : crd (0 : Vec P) i = 0 := rfl

theorem crd_norm (x : Vec P) (i : Option P) : ‖crd x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm two_ne_zero x i

/-- A vector with one nonzero coordinate. -/
def sgl (i : Option P) (φ : ↥(Lp ℂ 2 ν0)) : Vec P := lp.single (E := fun _ : Option P => ↥(Lp ℂ 2 ν0)) 2 i φ

theorem sgl_same (i : Option P) (φ : ↥(Lp ℂ 2 ν0)) : crd (sgl i φ) i = φ :=
  lp.single_apply_self (E := fun _ : Option P => ↥(Lp ℂ 2 ν0)) 2 i φ

theorem sgl_ne {i j : Option P} (h : j ≠ i) (φ : ↥(Lp ℂ 2 ν0)) : crd (sgl i φ) j = 0 :=
  lp.single_apply_ne (E := fun _ : Option P => ↥(Lp ℂ 2 ν0)) 2 i φ h

theorem sgl_inner (i : Option P) (φ : ↥(Lp ℂ 2 ν0)) (x : Vec P) :
    inner ℂ (sgl i φ) x = inner ℂ φ (crd x i) :=
  lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Option P => ↥(Lp ℂ 2 ν0)) i φ x

theorem sgl_norm (i : Option P) (φ : ↥(Lp ℂ 2 ν0)) : ‖(sgl i φ : Vec P)‖ = ‖φ‖ :=
  lp.norm_single (E := fun _ : Option P => ↥(Lp ℂ 2 ν0)) (p := 2) (by norm_num : (0 : ℝ≥0∞) < 2) i φ

/-- A function bounded by one has a class of norm at most one. -/
theorem bdd_cls {f : ℝ → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (h : MemLp f 2 ν0) : ‖cls f‖ ≤ 1 := by
  have h1 : eLpNorm f 2 ν0 ≤ ν0 Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
    eLpNorm_le_of_ae_bound h.aestronglyMeasurable (ae_of_all _ hf)
  rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at h1
  exact cls_norm_le h h1

theorem nrm_bdd {f : ℝ → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (a r y : ℝ) : ‖nrm a r f y‖ ≤ 1 := hf _

theorem one_mem : MemLp (fun _ : ℝ => (1 : ℂ)) 2 ν0 := memLp_const 1

theorem one_norm : ‖cls (fun _ : ℝ => (1 : ℂ))‖ ≤ 1 :=
  bdd_cls (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le) one_mem

/-- **The vector of a column**: the physical part `φ`, and the private weight `ε` on the coordinate `p`. -/
def colv (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) : Vec P :=
  sgl none φ + sgl (some p) (ε • cls fun _ : ℝ => (1 : ℂ))

theorem colv_phys (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) : crd (colv φ ε p) none = φ := by
  unfold colv
  rw [crd_add, sgl_same, sgl_ne (Option.some_ne_none p).symm, add_zero]

theorem colv_priv (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) :
    crd (colv φ ε p) (some p) = ε • cls fun _ : ℝ => (1 : ℂ) := by
  unfold colv
  rw [crd_add, sgl_same, sgl_ne (Option.some_ne_none p), zero_add]

theorem colv_ne (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) {p q : P} (h : q ≠ p) : crd (colv φ ε p) (some q) = 0 := by
  have hne : (some q : Option P) ≠ some p := fun hh => h (Option.some_injective P hh)
  unfold colv
  rw [crd_add, sgl_ne (Option.some_ne_none q), sgl_ne hne, add_zero]

theorem colv_inner (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) (x : Vec P) : inner ℂ (colv φ ε p) x =
    inner ℂ φ (crd x none) + conj ε * inner ℂ (cls fun _ : ℝ => (1 : ℂ)) (crd x (some p)) := by
  unfold colv
  rw [inner_add_left, sgl_inner, sgl_inner, inner_smul_left]

theorem colv_norm (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) : ‖colv φ ε p‖ ≤ ‖φ‖ + ‖ε‖ := by
  unfold colv
  refine (norm_add_le _ _).trans ?_
  rw [sgl_norm, sgl_norm, norm_smul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) one_norm)

end Vectors

/-! ### Fresh coordinates -/

section Fresh

/-- The vectors which vanish in the fresh private coordinates from the position `n` on. -/
def Fre (Kp : Type*) (n : ℕ) : Submodule ℂ (Vec (Kp ⊕ ℕ)) where
  carrier := {x | ∀ m : ℕ, n ≤ m → crd x (some (Sum.inr m)) = 0}
  add_mem' := by
    intro x y hx hy m hm
    show crd x (some (Sum.inr m)) + crd y (some (Sum.inr m)) = 0
    rw [hx m hm, hy m hm, add_zero]
  zero_mem' := by
    intro m _
    exact crd_zero _
  smul_mem' := by
    intro c x hx m hm
    show c • crd x (some (Sum.inr m)) = 0
    rw [hx m hm, smul_zero]

variable {Kp : Type*}

theorem mem_fre {n : ℕ} {x : Vec (Kp ⊕ ℕ)} :
    x ∈ Fre Kp n ↔ ∀ m : ℕ, n ≤ m → crd x (some (Sum.inr m)) = 0 := Iff.rfl

theorem fre_mono {m n : ℕ} (h : m ≤ n) {x : Vec (Kp ⊕ ℕ)} (hx : x ∈ Fre Kp m) : x ∈ Fre Kp n :=
  mem_fre.2 fun k hk => mem_fre.1 hx k (h.trans hk)

end Fresh

/-! ### Words and new columns -/

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 𝒞 : Type*}

theorem act_zero (P : 𝓕 → X →L[ℂ] X) (w : List (𝓕 × Bool)) : act P w 0 = 0 := by
  have h := act_sub P 0 0 w
  rw [sub_self, sub_self] at h
  exact h

/-- A subspace containing all ranges is preserved by the words. -/
theorem Cell.act_mem (S : Cell X 𝓕 𝒞) (l : List 𝒞) {V : Submodule ℂ X} (hV : ∀ f, S.rng l f ≤ V) {x : X}
    (hx : x ∈ V) : ∀ w : List (𝓕 × Bool), act (S.pr l) w x ∈ V
  | [] => hx
  | (f, true) :: w => by
      rw [act_true]
      exact hV f (S.pr_mem l f _)
  | (f, false) :: w => by
      rw [act_false]
      exact V.sub_mem (Cell.act_mem S l hV hx w) (hV f (S.pr_mem l f _))

/-- The moment of a new column against the old residual bounds the increment of the projection. -/
theorem Cell.gain_new (S : Cell X 𝓕 𝒞) (l : List 𝒞) {c : 𝒞} {f : 𝓕} (h : S.mn f c) (x : X) :
    ‖inner ℂ (S.vn l.length c) (x - S.pr l f x)‖ ≤
      ‖S.vn l.length c‖ * ‖S.pr (l ++ [c]) f x - S.pr l f x‖ := by
  have e0 : st l (fun _ : ℕ => c) 0 = l := st_zero l _
  have e1 : st l (fun _ : ℕ => c) (0 + 1) = l ++ [c] := by rw [st_succ, e0]
  have h1 := gain (S.st_nest l fun _ => c) (k := 0) (f := f) (c := S.vn l.length c)
    (by
      show S.pr (st l (fun _ : ℕ => c) (0 + 1)) f (S.vn l.length c) = S.vn l.length c
      rw [e1]
      exact S.pr_fix (S.new_mem l h)) x
  have h2 : ‖inner ℂ (S.vn l.length c) (x - S.pr (st l (fun _ : ℕ => c) 0) f x)‖ ≤ ‖S.vn l.length c‖ *
      ‖S.pr (st l (fun _ : ℕ => c) (0 + 1)) f x - S.pr (st l (fun _ : ℕ => c) 0) f x‖ := h1
  rw [e0, e1] at h2
  exact h2

end Abstract

/-! ### Filters and labels -/

/-- A filter: the slot, the rank, and the set of admitted vertices. -/
structure Fil (𝒱 : Type*) where
  slot : Fin 4
  rank : ℕ
  mask : Set 𝒱

/-- An inserted label: the slot, the rank, the original vertex, and the parameters of the template. -/
structure Lab {𝒱 : Type*} (tg : 𝒱 → TagT) where
  slot : Fin 4
  rank : ℕ
  vtx : 𝒱
  β : ℝ
  res : Fin (tg vtx).1 → ℤ

section Labels

variable {𝒱 : Type*} {tg : 𝒱 → TagT}

/-- The physical function of an inserted column. -/
def Lab.fn (c : Lab tg) : ℝ → ℂ := (tmpl (tg c.vtx).2 c.slot c.β c.res).eval

theorem Lab.fn_le (c : Lab tg) (y : ℝ) : ‖c.fn y‖ ≤ 1 := tmpl_norm (tg c.vtx).2 c.slot c.β c.res y

theorem Lab.fn_meas (c : Lab tg) : Measurable c.fn := (tmpl_cont (tg c.vtx).2 c.slot c.β c.res).measurable

theorem Lab.fn_mem (c : Lab tg) (a r : ℝ) : MemLp (nrm a r c.fn) 2 ν0 :=
  col_mem (B := 1) ⟨c.fn_meas, c.fn_le⟩ a r

variable {Kp : Type*}

/-- **The columns at the cell** `[a, a + r)`.  `old f` is the finite set of the old columns belonging to `f`.  A new
column has private weight one, and its position in the list is its private coordinate. -/
def mkCell (a r : ℝ) (old : Fil 𝒱 → Set (Vec (Kp ⊕ ℕ))) (hf : ∀ f, (old f).Finite) :
    Cell (Vec (Kp ⊕ ℕ)) (Fil 𝒱) (Lab tg) where
  old := old
  fin := hf
  vn n c := colv (cls (nrm a r c.fn)) 1 (Sum.inr n)
  mn f c := c.slot = f.slot ∧ c.rank ≤ f.rank ∧ c.vtx ∈ f.mask

/-- The new vectors have norm at most two. -/
theorem vn_norm (a r : ℝ) (c : Lab tg) (n : ℕ) :
    ‖(colv (cls (nrm a r c.fn)) 1 (Sum.inr n) : Vec (Kp ⊕ ℕ))‖ ≤ 2 := by
  have h1 := colv_norm (cls (nrm a r c.fn)) 1 (Sum.inr n : Kp ⊕ ℕ)
  have h2 : ‖cls (nrm a r c.fn)‖ ≤ 1 := bdd_cls (nrm_bdd c.fn_le a r) (c.fn_mem a r)
  rw [norm_one] at h1
  linarith

/-- The ranges have no fresh coordinates beyond the length of the list. -/
theorem rng_fre {a r : ℝ} {old : Fil 𝒱 → Set (Vec (Kp ⊕ ℕ))} {hf : ∀ f, (old f).Finite}
    (h0 : ∀ f, ∀ x ∈ old f, x ∈ Fre Kp 0) (l : List (Lab tg)) (f : Fil 𝒱) :
    (mkCell (tg := tg) a r old hf).rng l f ≤ Fre Kp l.length := by
  refine Submodule.span_le.2 ?_
  rintro x (hx | ⟨n, c, hn, _, rfl⟩)
  · exact SetLike.mem_coe.2 (fre_mono (Nat.zero_le _) (h0 f x hx))
  · obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.1 hn
    refine SetLike.mem_coe.2 (mem_fre.2 fun m hm => ?_)
    show crd (colv (cls (nrm a r c.fn)) 1 (Sum.inr n) : Vec (Kp ⊕ ℕ)) (some (Sum.inr m)) = 0
    have hne : (Sum.inr m : Kp ⊕ ℕ) ≠ Sum.inr n := fun hh => by
      have h3 : m = n := Sum.inr_injective hh
      omega
    exact colv_ne _ _ hne

/-! ### Moments -/

/-- The function on the cell `[a, a + r)` with a given normalized class. -/
def lft (a r : ℝ) (z : ↥(Lp ℂ 2 ν0)) : ℝ → ℂ := fun y => (z : ℝ → ℂ) ((y - a) / r)

theorem nrm_lft {a r : ℝ} (hr : 0 < r) (z : ↥(Lp ℂ 2 ν0)) : nrm a r (lft a r z) = (z : ℝ → ℂ) := by
  funext y
  show (z : ℝ → ℂ) ((a + r * y - a) / r) = (z : ℝ → ℂ) y
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']

theorem cls_self (z : ↥(Lp ℂ 2 ν0)) : cls (z : ℝ → ℂ) = z := by
  rw [cls_eq (Lp.memLp z)]
  exact Lp.toLp_coeFn z (Lp.memLp z)

theorem lft_l2 {a r : ℝ} (hr : 0 < r) (z : ↥(Lp ℂ 2 ν0)) : L2 a r (lft a r z) := by
  have h1 : Measurable fun y : ℝ => (y - a) / r := (measurable_id.sub measurable_const).div_const r
  refine ⟨(Lp.stronglyMeasurable z).measurable.comp h1, ?_⟩
  rw [nrm_lft hr]
  exact Lp.memLp z

/-- The integral over the cell is the normalized inner product. -/
theorem moment {a r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : MemLp (nrm a r f) 2 ν0) (z : ↥(Lp ℂ 2 ν0)) :
    ∫ y in Set.Ico a (a + r), lft a r z y * conj (f y) = (r : ℂ) * inner ℂ (cls (nrm a r f)) z := by
  have h1 := cls_inner hf (Lp.memLp z)
  rw [cls_self z] at h1
  have h2 : ∫ y, (z : ℝ → ℂ) y * conj (nrm a r f y) ∂ν0 =
      ∫ y, (Set.Ico (0 : ℝ) 1).indicator (fun y => (z : ℝ → ℂ) y * conj (nrm a r f y)) y :=
    (integral_indicator measurableSet_Ico).symm
  rw [mom_int hr (lft a r z) f, h1, h2, nrm_lft hr]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (Set.Ico (0 : ℝ) 1).indicator (z : ℝ → ℂ) y * conj (f (a + r * y)) =
    (Set.Ico (0 : ℝ) 1).indicator (fun y => (z : ℝ → ℂ) y * conj (nrm a r f y)) y
  by_cases hy : y ∈ Set.Ico (0 : ℝ) 1
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

/-! ### Detection -/

/-- The conclusion of Lemma 6.6 with the constant `H₀`, for tags bounded by `H`. -/
def Test66 (g H : ℕ) (D₀ H₀ : ℝ) : Prop := ∀ v : TagT, Btag H v.2 → ∀ (σ : Equiv.Perm (Fin 4)) {S R : ℝ → ℂ},
  Src g H v.2 (σ 0) S → ∀ {a r : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ}, Opp a r D₀ W u u' → L2 a r R →
    ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ ‖FF r W σ S R u u'‖ → ∃ (β : ℝ) (n : Fin v.1 → ℤ), IsRes n ∧
      t₀ / H₀ * r ≤ ‖∫ y in Set.Ico a (a + r), R y * conj ((tmpl v.2 (σ 1) β n).eval y)‖

/-- **A failed test gives a fresh column.**  `S` is a source in the slot `σ 0` whose tag is that of a vertex of the
target mask; the tested residual is in the slot `σ 1`.  The new column belongs to the target filter, and the increment
of the target projection on the old tested state is at least `t₀/(2H₀)`. -/
theorem detect_new {g H : ℕ} {D₀ H₀ : ℝ} (hH₀ : 0 < H₀) (h66 : Test66 g H D₀ H₀) (htg : ∀ v, Btag H (tg v).2)
    {a r : ℝ} {old : Fil 𝒱 → Set (Vec (Kp ⊕ ℕ))} {hf : ∀ f, (old f).Finite}
    (h0 : ∀ f, ∀ x ∈ old f, x ∈ Fre Kp 0) (l : List (Lab tg)) (h : Hist (Vec (Kp ⊕ ℕ)) (Fil 𝒱))
    (hb : h.base ∈ Fre Kp 0) (σ : Equiv.Perm (Fin 4))
    (hσ : σ 1 = h.tgt.slot) {v : 𝒱} (hv : v ∈ h.tgt.mask) {S : ℝ → ℂ} (hS : Src g H (tg v).2 (σ 0) S)
    {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ} (hO : Opp a r D₀ W u u') {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hF : t₀ ≤ ‖FF r W σ S (lft a r (crd (h.res ((mkCell (tg := tg) a r old hf).pr l)) none)) u u'‖) :
    ∃ c : Lab tg, c.slot = h.tgt.slot ∧ c.rank = h.tgt.rank ∧ c.vtx = v ∧ IsRes c.res ∧
      t₀ / (2 * H₀) ≤ ‖(mkCell (tg := tg) a r old hf).pr (l ++ [c]) h.tgt
          (h.arg ((mkCell (tg := tg) a r old hf).pr l)) -
        (mkCell (tg := tg) a r old hf).pr l h.tgt (h.arg ((mkCell (tg := tg) a r old hf).pr l))‖ := by
  have hr := hO.hr
  obtain ⟨β, n, hn, hm⟩ := h66 (tg v) (htg v) σ hS hO (lft_l2 hr _) ht₀ hF
  obtain ⟨Z, hZ⟩ : ∃ Z : Cell (Vec (Kp ⊕ ℕ)) (Fil 𝒱) (Lab tg), Z = mkCell a r old hf := ⟨_, rfl⟩
  rw [← hZ] at hm ⊢
  have hrng : ∀ f, Z.rng l f ≤ Fre Kp l.length := by
    rw [hZ]
    exact rng_fre h0 l
  obtain ⟨x, hx⟩ : ∃ x, x = h.arg (Z.pr l) := ⟨_, rfl⟩
  have hxF : x ∈ Fre Kp l.length := by
    rw [hx]
    exact Z.act_mem l hrng (fre_mono (Nat.zero_le _) hb) h.word
  have hres : h.res (Z.pr l) = x - Z.pr l h.tgt x := by
    rw [hx]
    rfl
  rw [hres] at hm
  -- the fresh coordinate of the residual vanishes
  have hz : crd (x - Z.pr l h.tgt x) (some (Sum.inr l.length)) = 0 :=
    mem_fre.1 ((Fre Kp l.length).sub_mem hxF (hrng h.tgt (Z.pr_mem l h.tgt x))) l.length le_rfl
  refine ⟨⟨σ 1, h.tgt.rank, v, β, n⟩, hσ, rfl, rfl, hn, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Lab tg, c = ⟨σ 1, h.tgt.rank, v, β, n⟩ := ⟨_, rfl⟩
  have hfn : c.fn = (tmpl (tg v).2 (σ 1) β n).eval := by rw [hc]; rfl
  have hmn : Z.mn h.tgt c := by
    rw [hZ, hc]
    exact ⟨hσ, le_rfl, hv⟩
  have hvn : Z.vn l.length c = colv (cls (nrm a r c.fn)) 1 (Sum.inr l.length) := by rw [hZ]; rfl
  rw [← hc, ← hx]
  have key := Z.gain_new l hmn x
  rw [hvn, colv_inner, hz, inner_zero_right, mul_zero, add_zero] at key
  rw [← hfn, moment hr (c.fn_mem a r), norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_comm (t₀ / H₀) r] at hm
  have h1 : t₀ / H₀ ≤ ‖inner ℂ (cls (nrm a r c.fn)) (crd (x - Z.pr l h.tgt x) none)‖ := le_of_mul_le_mul_left hm hr
  have h2 : t₀ / H₀ ≤ 2 * ‖Z.pr (l ++ [c]) h.tgt x - Z.pr l h.tgt x‖ :=
    h1.trans (key.trans (mul_le_mul_of_nonneg_right (vn_norm a r c l.length) (norm_nonneg _)))
  have h3 : t₀ / (2 * H₀) = t₀ / H₀ / 2 := by
    rw [div_div, mul_comm H₀ 2]
  rw [h3]
  linarith

end Labels

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.7 (Catalog closure and its budget), pp. 47–49

"The main closure and then the helper closure can be performed at every active cell with path counts satisfying
`log n_max ≤ k^{O(1)}`.  The exponent is fixed independently of `H_ed` and of subsequent linearization precision.  All
fresh columns have the template complexities of Lemma 6.6."

Both closures are instances of one statement.  A `Closure` consists of the cells of a root, the old columns (vectors
for the ranges, and physical functions for the tests), and finitely many named histories; a history has a target
filter, a word of projections and complements, and a base vector.  All old columns have rank zero, and the target
ranks are at least one.

* In the **main closure** the old columns are the original basic columns and the bases are the basic `B` or `U`
  arguments.
* In the **helper closure** the old columns are all main columns, the target rank is one step higher, and the bases are
  the side states.  The type `Kp` of the old private coordinates is arbitrary, so the fresh ones are always distinct.

Results:

* `Closure.Tested` — the test (13) of one history: every available source of lower rank in another slot whose tag lies
  in the target mask, and any two normalized spectators;
* `Closure.Ok` — the hypotheses; `Closure.Closed` — the conclusion: inheritance, the labels, the path counts
  `n₀ + #{labels of rank ≤ R} ≤ n_R`, and all tests with the tolerance `τ/√(D n_{R-1})`;
* `closure_core` — the closure with a trial cap; **`lemma_6_7`** — with `n_Λ` quasi-polynomial;
* `oldOf` — the old vectors given by a finite family of columns.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Quasi
open TagGraph (TagT)
open VonNeumann (nrm)
open LocalFit (FF Opp ca cr cls)
open Separate (IsRes Src Btag qp_log lemma_6_6 tmpl)
open scoped Classical

noncomputable section

/-! ### The data -/

/-- **The data of a closure** on the cells of the root `[a, a + r)`. -/
structure Closure (Kp H : Type*) {𝒱 : Type*} (tg : 𝒱 → TagT) where
  /-- left endpoint of the root -/
  a : ℝ
  /-- length of the root -/
  r : ℝ
  /-- the old columns of a filter at a cell, as vectors -/
  old : List Bool → Fil 𝒱 → Set (Vec (Kp ⊕ ℕ))
  /-- they are finitely many -/
  fin : ∀ w f, (old w f).Finite
  /-- the physical functions of the old sources at a cell, for a slot and a vertex -/
  src : List Bool → Fin 4 → 𝒱 → Set (ℝ → ℂ)
  /-- the named histories at a cell -/
  hist : List Bool → H → Hist (Vec (Kp ⊕ ℕ)) (Fil 𝒱)
  /-- the slot of the target of a history -/
  slh : H → Fin 4
  /-- the rank of the target of a history -/
  rkh : H → ℕ
  /-- the active cells -/
  Act : Set (List Bool)
  /-- the vertices present at a cell -/
  vis : List Bool → Set 𝒱

variable {Kp H 𝒱 : Type*} {tg : 𝒱 → TagT}

namespace Closure

/-- The columns at the cell `w`. -/
def cell (C : Closure Kp H tg) (w : List Bool) : Cell (Vec (Kp ⊕ ℕ)) (Fil 𝒱) (Lab tg) :=
  mkCell (ca C.a C.r w) (cr C.r w) (C.old w) (C.fin w)

/-- `S` is an available pure source of rank below `R`, in the slot `i` and with the tag of `v`. -/
def Avail (C : Closure Kp H tg) (w : List Bool) (l : List (Lab tg)) (i : Fin 4) (R : ℕ) (v : 𝒱)
    (S : ℝ → ℂ) : Prop :=
  S ∈ C.src w i v ∨ ∃ c ∈ l, c.slot = i ∧ c.vtx = v ∧ c.rank < R ∧ S = c.fn

/-- The physical residual of the history `h`, as a function on the cell. -/
def rsd (C : Closure Kp H tg) (w : List Bool) (l : List (Lab tg)) (h : H) : ℝ → ℂ :=
  lft (ca C.a C.r w) (cr C.r w) (crd ((C.hist w h).res ((C.cell w).pr l)) none)

/-- **The test (13)** of the history `h` with the tolerance `t`: the form of the physical residual against any available
source of lower rank whose tag lies in the target mask, and any two normalized spectators. -/
def Tested (C : Closure Kp H tg) (D₀ : ℝ) (t : ℕ → ℝ) (w : List Bool) (l : List (Lab tg)) (h : H) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (v : 𝒱) (S : ℝ → ℂ) (W : ℝ → ℝ → ℂ) (u u' : ℝ → ℂ),
    σ 1 = (C.hist w h).tgt.slot → v ∈ (C.hist w h).tgt.mask → C.Avail w l (σ 0) (C.rkh h) v S →
      Opp (ca C.a C.r w) (cr C.r w) D₀ W u u' →
        ‖FF (cr C.r w) W σ S (C.rsd w l h) u u'‖ ≤ t (C.rkh h) * ‖(C.hist w h).base‖

/-- **The hypotheses of the closure**: tags of height `Hh`; old vectors and bases without fresh coordinates; sources
as in Lemma 6.6; target ranks between `1` and `Λ`; words of length at most `m`; at most `M` active cells on a path;
increasing vertex lists. -/
structure Ok (C : Closure Kp H tg) (g Hh M Λ m : ℕ) : Prop where
  hr : 0 < C.r
  tags : ∀ v, Btag Hh (tg v).2
  fresh : ∀ w f, ∀ x ∈ C.old w f, x ∈ Fre Kp 0
  srcs : ∀ w i v, ∀ S ∈ C.src w i v, Src g Hh (tg v).2 i S
  base : ∀ w h, (C.hist w h).base ∈ Fre Kp 0
  slot : ∀ w h, (C.hist w h).tgt.slot = C.slh h
  rank : ∀ w h, (C.hist w h).tgt.rank = C.rkh h
  one : ∀ h, 1 ≤ C.rkh h
  top : ∀ h, C.rkh h ≤ Λ
  word : ∀ w h, (C.hist w h).word.length ≤ m
  act : ∀ w, actc C.Act w ≤ M
  vmono : ∀ b w, C.vis w ⊆ C.vis (b :: w)
  vmask : ∀ w h, (C.hist w h).tgt.mask ⊆ C.vis w

/-- A legitimate label at the cell `w`: a template, inserted for the target of some history, at a present vertex. -/
def Legit (C : Closure Kp H tg) (w : List Bool) (c : Lab tg) : Prop :=
  IsRes c.res ∧ (∃ h, C.slh h = c.slot ∧ C.rkh h = c.rank) ∧ c.vtx ∈ C.vis w

end Closure

/-! ### The tolerance -/

/-- The tolerance in (13): `τ / √(D n_{R-1})`. -/
def tol (τ Dn : ℝ) (nn : ℕ → ℝ) (R : ℕ) : ℝ := τ / √(Dn * nn (R - 1))

theorem tol_pos {τ Dn : ℝ} {nn : ℕ → ℝ} (hτ : 0 < τ) (hD : 0 < Dn) (hn : ∀ R, 0 < nn R) (R : ℕ) :
    0 < tol τ Dn nn R := div_pos hτ (Real.sqrt_pos.2 (mul_pos hD (hn _)))

/-- The charge of one history. -/
theorem charge {q H₀ Dn τ N : ℝ} (hD : 0 < Dn) (hN : 0 < N) :
    q / (τ / √(Dn * N) / (2 * H₀)) ^ 2 = 4 * H₀ ^ 2 * Dn * q / τ ^ 2 * N := by
  have h1 : √(Dn * N) ^ 2 = Dn * N := Real.sq_sqrt (mul_pos hD hN).le
  have h2 : (τ / √(Dn * N) / (2 * H₀)) ^ 2 = τ ^ 2 / (Dn * N * (2 * H₀) ^ 2) := by
    rw [div_div, div_pow, mul_pow, h1]
  rw [h2, div_div_eq_mul_div]
  ring

/-- **The conclusion of Lemma 6.7**: the numbers `n_R`, the lists of inserted labels, their inheritance and path
counts, and the tests. -/
structure Closure.Closed (C : Closure Kp H tg) (D₀ Dn τ n₀ : ℝ) (nn : ℕ → ℝ)
    (cat : List Bool → List (Lab tg)) : Prop where
  start : nn 0 = n₀
  mono : Monotone nn
  inherit : ∀ b w, cat w <+: cat (b :: w)
  label : ∀ w, ∀ c ∈ cat w, C.Legit w c
  count : ∀ w R, n₀ + (cntle Lab.rank R (cat w) : ℝ) ≤ nn R
  test : ∀ w ∈ C.Act, ∀ h, C.Tested D₀ (tol τ Dn nn) w (cat w) h

/-! ### The closure with a trial cap -/

/-- **A failed test is detected**: the base is not zero, and there is a fresh legitimate label whose insertion gives the
required increment. -/
theorem fail_step {g Hh M Λ m : ℕ} {D₀ H₀ : ℝ} (hH₀ : 0 < H₀) (h66 : Test66 g Hh D₀ H₀) (C : Closure Kp H tg)
    (hC : C.Ok g Hh M Λ m) {t : ℕ → ℝ} (ht0 : ∀ R, 0 < t R) {w : List Bool} {l : List (Lab tg)}
    (hl : ∀ c ∈ l, C.Legit w c) {h : H} (hbad : ¬ C.Tested D₀ t w l h) :
    (C.hist w h).base ≠ 0 ∧ ∃ c : Lab tg, C.Legit w c ∧ c.rank = C.rkh h ∧
      t (C.rkh h) / (2 * H₀) * ‖(C.hist w h).base‖ ≤
        ‖(C.cell w).pr (l ++ [c]) (C.hist w h).tgt ((C.hist w h).arg ((C.cell w).pr l)) -
          (C.cell w).pr l (C.hist w h).tgt ((C.hist w h).arg ((C.cell w).pr l))‖ := by
  have hbad' : ∃ (σ : Equiv.Perm (Fin 4)) (v : 𝒱) (S : ℝ → ℂ) (W : ℝ → ℝ → ℂ) (u u' : ℝ → ℂ),
      σ 1 = (C.hist w h).tgt.slot ∧ v ∈ (C.hist w h).tgt.mask ∧ C.Avail w l (σ 0) (C.rkh h) v S ∧
        Opp (ca C.a C.r w) (cr C.r w) D₀ W u u' ∧
          t (C.rkh h) * ‖(C.hist w h).base‖ < ‖FF (cr C.r w) W σ S (C.rsd w l h) u u'‖ := by
    by_contra hno
    refine hbad fun σ v S W u u' h1 h2 h3 h4 => ?_
    by_contra h5
    exact hno ⟨σ, v, S, W, u, u', h1, h2, h3, h4, not_le.1 h5⟩
  obtain ⟨σ, v, S, W, u, u', h1, h2, h3, h4, h5⟩ := hbad'
  obtain ⟨F, hF⟩ : ∃ F, F = ‖FF (cr C.r w) W σ S (C.rsd w l h) u u'‖ := ⟨_, rfl⟩
  rw [← hF] at h5
  have hFp : 0 < F := (mul_nonneg (ht0 (C.rkh h)).le (norm_nonneg (C.hist w h).base)).trans_lt h5
  have h2H : 0 < 2 * H₀ := by linarith
  have hS : Src g Hh (tg v).2 (σ 0) S := by
    rcases h3 with h3 | ⟨c, hc, e1, e2, _, e3⟩
    · exact hC.srcs w _ v S h3
    · rw [← e1, ← e2, e3]
      exact Or.inr ⟨c.β, c.res, (hl c hc).1, rfl⟩
  obtain ⟨c, d1, d2, d3, d4, d5⟩ := detect_new (a := ca C.a C.r w) (r := cr C.r w) (old := C.old w)
    (hf := C.fin w) hH₀ h66 hC.tags (hC.fresh w) l (C.hist w h) (hC.base w h) σ h1 h2 hS h4 hFp (le_of_eq hF)
  have d6 : F / (2 * H₀) ≤ ‖(C.cell w).pr (l ++ [c]) (C.hist w h).tgt ((C.hist w h).arg ((C.cell w).pr l)) -
      (C.cell w).pr l (C.hist w h).tgt ((C.hist w h).arg ((C.cell w).pr l))‖ := d5
  refine ⟨fun hb => ?_, c, ⟨d4, ⟨h, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · -- a zero base has zero increments
    have e1 : (C.hist w h).arg ((C.cell w).pr l) = 0 := by
      show act ((C.cell w).pr l) (C.hist w h).word (C.hist w h).base = 0
      rw [hb, act_zero]
    rw [e1, map_zero, map_zero, sub_zero, norm_zero] at d6
    exact absurd d6 (not_le.2 (div_pos hFp h2H))
  · rw [d1, hC.slot]
  · rw [d2, hC.rank]
  · rw [d3]
    exact hC.vmask w h h2
  · rw [d2, hC.rank]
  · have e1 : t (C.rkh h) / (2 * H₀) * ‖(C.hist w h).base‖ = t (C.rkh h) * ‖(C.hist w h).base‖ / (2 * H₀) := by
      ring
    rw [e1]
    exact (div_le_div_of_nonneg_right h5.le h2H.le).trans d6

/-- **The closure with a trial cap.**  With the ratio `G = 1 + A (1 + L_T)^{2m}`, `A = 4 M N H₀² D / τ²`, and
`n_R = n₀ G^R`, the insertions terminate at every active cell if `n_Λ ≤ T`. -/
theorem closure_core [Fintype H] [Nonempty H] [Nonempty 𝒱] {g Hh M Λ m T : ℕ} {D₀ H₀ Dn τ n₀ A : ℝ} (hH₀ : 0 < H₀)
    (h66 : Test66 g Hh D₀ H₀) (C : Closure Kp H tg) (hC : C.Ok g Hh M Λ m) (hD : 0 < Dn) (hτ : 0 < τ)
    (hn₀ : 0 < n₀) (hM : 1 ≤ M) (hA : A = M * Fintype.card H * (4 * H₀ ^ 2 * Dn / τ ^ 2))
    (hcap : n₀ * (1 + A * (1 + dyadicLength T) ^ (2 * m)) ^ Λ ≤ T) {nn : ℕ → ℝ}
    (hnn : ∀ R, nn R = n₀ * (1 + A * (1 + dyadicLength T) ^ (2 * m)) ^ R) :
    ∃ cat : List Bool → List (Lab tg), C.Closed D₀ Dn τ n₀ nn cat := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + dyadicLength T) ^ (2 * m) := ⟨_, rfl⟩
  have hL := paper_L_nonneg T
  have hY1 : 0 < Y := by
    rw [hY]
    exact pow_pos (by linarith) _
  have hN0 : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 * H₀ ^ 2 * Dn * Y / τ ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨E, hE⟩ : ∃ E, E = A * Y := ⟨_, rfl⟩
  have hEe : E = M * (Fintype.card H * κ) := by
    rw [hE, hA, hκ]
    ring
  have hE0 : 0 < E := by
    rw [hEe]
    exact mul_pos hMp (mul_pos hN0 hκ0)
  rw [← hY, ← hE] at hcap
  have hnn' : ∀ R, nn R = n₀ * (1 + E) ^ R := fun R => by rw [hnn, ← hY, ← hE]
  have nn0 : ∀ R, 0 < nn R := fun R => by
    rw [hnn']
    exact mul_pos hn₀ (pow_pos (by linarith) R)
  have nnS : ∀ R, nn (R + 1) = nn R * (1 + E) := fun R => by rw [hnn', hnn', pow_succ, mul_assoc]
  have nnM : Monotone nn := monotone_nat_of_le_succ fun R => by
    rw [nnS]
    exact le_mul_of_one_le_right (nn0 R).le (by linarith)
  -- the charges
  obtain ⟨ρ, hρd⟩ : ∃ ρ : H → ℝ, ρ = fun h => tol τ Dn nn (C.rkh h) / (2 * H₀) := ⟨_, rfl⟩
  have hρe : ∀ h, ρ h = tol τ Dn nn (C.rkh h) / (2 * H₀) := fun h => by rw [hρd]
  have hρ : ∀ h, 0 < ρ h := fun h => by
    rw [hρe]
    exact div_pos (tol_pos hτ hD nn0 _) (by linarith)
  have hch : ∀ h, Y / ρ h ^ 2 = κ * nn (C.rkh h - 1) := fun h => by
    rw [hρe, hκ]
    exact charge hD (nn0 _)
  have hsum : ∀ (s : Finset H) {B : ℝ}, 0 ≤ B → (∀ h ∈ s, κ * nn (C.rkh h - 1) ≤ B) →
      ∑ h ∈ s, (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 ≤ Fintype.card H * B := by
    intro s B hB hs
    rw [← hY]
    calc ∑ h ∈ s, Y / ρ h ^ 2 ≤ ∑ _h ∈ s, B := Finset.sum_le_sum fun h hh => by
          rw [hch]
          exact hs h hh
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card H * B := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hB
  have hΛ : 1 ≤ Λ := (hC.one (Classical.arbitrary H)).trans (hC.top _)
  have hT : ∑ h, (1 + dyadicLength T) ^ (2 * m) / ρ h ^ 2 < (T : ℝ) := by
    have h1 := hsum Finset.univ (B := κ * nn (Λ - 1)) (mul_pos hκ0 (nn0 _)).le fun h _ =>
      mul_le_mul_of_nonneg_left (nnM (Nat.sub_le_sub_right (hC.top h) 1)) hκ0.le
    have h2 : nn Λ = nn (Λ - 1) * (1 + E) := by
      have h := nnS (Λ - 1)
      rwa [Nat.sub_add_cancel hΛ] at h
    have h3 : (Fintype.card H : ℝ) * κ ≤ E := by
      rw [hEe]
      exact le_mul_of_one_le_left (mul_pos hN0 hκ0).le hM0
    have h4 : (Fintype.card H : ℝ) * κ * nn (Λ - 1) ≤ E * nn (Λ - 1) := mul_le_mul_of_nonneg_right h3 (nn0 _).le
    have h5 : nn Λ ≤ T := by
      rw [hnn']
      exact hcap
    have h6 := nn0 (Λ - 1)
    rw [h2, mul_add, mul_one] at h5
    calc _ ≤ (Fintype.card H : ℝ) * (κ * nn (Λ - 1)) := h1
      _ = (Fintype.card H : ℝ) * κ * nn (Λ - 1) := (mul_assoc _ _ _).symm
      _ ≤ E * nn (Λ - 1) := h4
      _ < T := by linarith [mul_comm (nn (Λ - 1)) E]
  haveI : Nonempty (Lab tg) := ⟨⟨0, 0, Classical.arbitrary 𝒱, 0, fun _ => 0⟩⟩
  obtain ⟨cat, c1, c2, c3, c4⟩ := greedy_tree (Act := C.Act) C.cell C.hist C.rkh (Lab.rank (tg := tg)) hρ hC.word hT
    (Inv := fun w l => ∀ c ∈ l, C.Legit w c) (Bad := fun w l h => ¬ C.Tested D₀ (tol τ Dn nn) w l h)
    (Q := fun _ h c => c.rank = C.rkh h) (fun _ hc => absurd hc List.not_mem_nil)
    (fun b w l hl c hc => ⟨(hl c hc).1, (hl c hc).2.1, hC.vmono b w (hl c hc).2.2⟩) (fun _ _ _ hh => hh)
    (fun w _ l h hl hbad => by
      obtain ⟨hb, c, hc1, hc2, hc3⟩ := fail_step hH₀ h66 C hC (tol_pos hτ hD nn0) hl hbad
      refine ⟨hb, c, fun c' hc' => ?_, hc2, ?_⟩
      · rcases List.mem_append.1 hc' with h6 | h6
        · exact hl c' h6
        · rw [List.mem_singleton.1 h6]
          exact hc1
      · rw [hρe]
        exact hc3)
  refine ⟨cat, by rw [hnn', pow_zero, mul_one], nnM, c1, c2, ?_, fun w hw h => not_not.1 (c3 w hw h)⟩
  intro w R
  induction R with
  | zero =>
    have e1 : cntle Lab.rank 0 (cat w) = 0 := cntle_zero Lab.rank fun c hc => by
      obtain ⟨h, _, hh⟩ := (c2 w c hc).2.1
      rw [← hh]
      exact hC.one h
    have e2 : nn 0 = n₀ := by rw [hnn', pow_zero, mul_one]
    rw [e1, e2, Nat.cast_zero]
    linarith
  | succ R ih =>
    have h1 := c4 w (R + 1)
    have h2 := hsum (Finset.univ.filter fun h => C.rkh h = R + 1) (B := κ * nn R) (mul_pos hκ0 (nn0 R)).le
      fun h hh => le_of_eq (by rw [(Finset.mem_filter.1 hh).2, Nat.add_sub_cancel])
    have h3 : (cntr Lab.rank (R + 1) (cat w) : ℝ) ≤ nn R * E := by
      have h4 : (actc C.Act w : ℝ) ≤ M := by exact_mod_cast hC.act w
      have h5 : 0 ≤ (Fintype.card H : ℝ) * (κ * nn R) := mul_nonneg hN0.le (mul_pos hκ0 (nn0 R)).le
      calc (cntr Lab.rank (R + 1) (cat w) : ℝ) ≤ (actc C.Act w : ℝ) * (Fintype.card H * (κ * nn R)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ ≤ M * (Fintype.card H * (κ * nn R)) := mul_le_mul_of_nonneg_right h4 h5
        _ = nn R * E := by
            rw [hEe]
            ring
    rw [cntle_succ, Nat.cast_add, nnS, mul_add, mul_one]
    linarith

/-! ### The statement -/

/-- **The basic budgets**, in terms of one parameter `x` (a power of `k`): the tag heights `Hh`, the multiplicity `M`
of active cells, the number `N` of named histories, `D`, `1/τ₃` and the number `n₀` of old columns on a path are at
most `exp(K₀(1+x)^{K₀})`; the number `Λ` of ranks and the length `m` of the words are at most `K₀(1+x)^{K₀}`. -/
structure Sizes (K₀ : ℕ) (x Dn τ n₀ : ℝ) (Hh M Λ m N : ℕ) : Prop where
  hx : 0 ≤ x
  hD : 0 < Dn
  hτ : 0 < τ
  hn : 1 ≤ n₀
  hM : 1 ≤ M
  bH : (Hh : ℝ) ≤ qp K₀ x
  bM : (M : ℝ) ≤ qp K₀ x
  bN : (N : ℝ) ≤ qp K₀ x
  bD : Dn ≤ qp K₀ x
  bτ : 1 / τ ≤ qp K₀ x
  bn : n₀ ≤ qp K₀ x
  bm : (m : ℝ) ≤ K₀ * (1 + x) ^ K₀
  bΛ : (Λ : ℝ) ≤ K₀ * (1 + x) ^ K₀

/-- **Lemma 6.7 (Catalog closure and its budget).**  The closure can be performed at every active cell, with all path
counts bounded by `n_Λ ≤ exp(K(1+x)^K)`.  The exponent `K` depends only on the exponent of the basic budgets (and on
the smoothness class and the kernel constant); in particular it does not depend on the height `H_ed` of the graph. -/
theorem lemma_6_7 {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) (K₀ : ℕ) : ∃ K : ℕ, ∀ {Kp H 𝒱 : Type} [Fintype H] [Nonempty H]
    [Nonempty 𝒱] {tg : 𝒱 → TagT} (C : Closure Kp H tg) {Hh M Λ m : ℕ}, C.Ok g Hh M Λ m →
      ∀ {x Dn τ n₀ : ℝ}, Sizes K₀ x Dn τ n₀ Hh M Λ m (Fintype.card H) →
        ∃ (nn : ℕ → ℝ) (cat : List Bool → List (Lab tg)), C.Closed D₀ Dn τ n₀ nn cat ∧ nn Λ ≤ qp K x := by
  obtain ⟨K₂, h66⟩ := lemma_6_6 hg D₀
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℕ, K₃ = K₂ * (K₀ + 1 + 1) ^ K₂ + (K₀ + 1) * K₂ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = K₀ + K₀ + (4 + K₃ + K₃ + K₀ + K₀ + K₀) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := cap_exists (K₀ + K₁)
  refine ⟨K, ?_⟩
  intro Kp H 𝒱 _ _ _ tg C Hh M Λ m hC x Dn τ n₀ hS
  have hx := hS.hx
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = qp K₂ (Real.log Hh) := ⟨_, rfl⟩
  have hH0 : 0 < H₀ := by
    rw [hH₀]
    exact qp_pos _ _
  have h2 : 2 ≤ Hh := (hC.tags (Classical.arbitrary 𝒱)).base
  have bH₀ : H₀ ≤ qp K₃ x := by
    have h := qp_log K₀ K₂ hx le_rfl hx (by exact_mod_cast (by omega : 1 ≤ Hh)) hS.bH
    rw [add_zero, ← hH₀, ← hK₃] at h
    exact h
  have hT66 : Test66 g Hh D₀ H₀ := by
    intro v hv σ S R hSr a r W u u' hO hR t₀ ht hF
    rw [hH₀]
    exact h66 hv σ hSr hO hR ht hF
  -- the ratio without the binary-prefix factor
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = M * Fintype.card H * (4 * H₀ ^ 2 * Dn / τ ^ 2) := ⟨_, rfl⟩
  have hτi : 0 ≤ 1 / τ := (div_pos one_pos hS.hτ).le
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hS.hD.le) (sq_nonneg _))
  have bA : A ≤ qp K₁ x := by
    have t1 : (M : ℝ) * Fintype.card H ≤ qp (K₀ + K₀) x := mul_le_qp hx hS.bM (Nat.cast_nonneg _) hS.bN
    have t2 : (4 : ℝ) * H₀ ≤ qp (4 + K₃) x := mul_le_qp hx (by exact_mod_cast nat_le_qp 4 hx) hH0.le bH₀
    have t3 : (4 : ℝ) * H₀ * H₀ ≤ qp (4 + K₃ + K₃) x := mul_le_qp hx t2 hH0.le bH₀
    have t4 : (4 : ℝ) * H₀ * H₀ * Dn ≤ qp (4 + K₃ + K₃ + K₀) x := mul_le_qp hx t3 hS.hD.le hS.bD
    have t5 : (4 : ℝ) * H₀ * H₀ * Dn * (1 / τ) ≤ qp (4 + K₃ + K₃ + K₀ + K₀) x := mul_le_qp hx t4 hτi hS.bτ
    have t6 : (4 : ℝ) * H₀ * H₀ * Dn * (1 / τ) * (1 / τ) ≤ qp (4 + K₃ + K₃ + K₀ + K₀ + K₀) x :=
      mul_le_qp hx t5 hτi hS.bτ
    have t0 : 0 ≤ (4 : ℝ) * H₀ * H₀ * Dn * (1 / τ) * (1 / τ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH0.le) hH0.le) hS.hD.le) hτi) hτi
    have t7 := mul_le_qp hx t1 t0 t6
    have e : A = (M : ℝ) * Fintype.card H * (4 * H₀ * H₀ * Dn * (1 / τ) * (1 / τ)) := by
      rw [hA]
      ring
    rw [e, hK₁]
    exact t7
  have m1 : K₀ ≤ K₀ + K₁ := Nat.le_add_right _ _
  have m2 : K₁ ≤ K₀ + K₁ := Nat.le_add_left _ _
  obtain ⟨T, hT1, hT2⟩ := hK (m := m) (Λ := Λ) hx hA0 (bA.trans (qp_mono m2 hx)) (hS.bn.trans (qp_mono m1 hx))
    (hS.bm.trans (exponent_mono m1 m1 hx)) (hS.bΛ.trans (exponent_mono m1 m1 hx))
  obtain ⟨nn, hnn⟩ : ∃ nn : ℕ → ℝ, nn = fun (R : ℕ) => n₀ * (1 + A * (1 + dyadicLength T) ^ (2 * m)) ^ R := ⟨_, rfl⟩
  have hnn' : ∀ R, nn R = n₀ * (1 + A * (1 + dyadicLength T) ^ (2 * m)) ^ R := fun R => by rw [hnn]
  obtain ⟨cat, hcat⟩ := closure_core hH0 hT66 C hC hS.hD hS.hτ (by linarith [hS.hn]) hS.hM hA hT2 hnn'
  refine ⟨nn, cat, hcat, ?_⟩
  rw [hnn']
  exact hT2.trans hT1

/-! ### Old vectors from a family of columns -/

/-- The old vectors of the filter `f`, for a finite family of columns `φ_k` with private weights `ε_k` on the distinct
old coordinates `p_k`. -/
def oldOf {κ : Type*} (a r : ℝ) (I : Finset κ) (sl : κ → Fin 4) (vx : κ → 𝒱) (φ : κ → ℝ → ℂ) (ε : κ → ℂ)
    (p : κ → Kp) (f : Fil 𝒱) : Set (Vec (Kp ⊕ ℕ)) :=
  {x | ∃ k ∈ I, sl k = f.slot ∧ vx k ∈ f.mask ∧ x = colv (cls (nrm a r (φ k))) (ε k) (Sum.inl (p k))}

theorem oldOf_finite {κ : Type*} (a r : ℝ) (I : Finset κ) (sl : κ → Fin 4) (vx : κ → 𝒱) (φ : κ → ℝ → ℂ)
    (ε : κ → ℂ) (p : κ → Kp) (f : Fil 𝒱) : (oldOf a r I sl vx φ ε p f).Finite := by
  refine (I.finite_toSet.image fun k =>
    (colv (cls (nrm a r (φ k))) (ε k) (Sum.inl (p k)) : Vec (Kp ⊕ ℕ))).subset ?_
  rintro x ⟨k, hk, _, _, rfl⟩
  exact ⟨k, Finset.mem_coe.2 hk, rfl⟩

theorem oldOf_fre {κ : Type*} (a r : ℝ) (I : Finset κ) (sl : κ → Fin 4) (vx : κ → 𝒱) (φ : κ → ℝ → ℂ)
    (ε : κ → ℂ) (p : κ → Kp) (f : Fil 𝒱) : ∀ x ∈ oldOf a r I sl vx φ ε p f, x ∈ Fre Kp 0 := by
  rintro x ⟨k, _, _, _, rfl⟩
  refine mem_fre.2 fun m _ => colv_ne _ _ ?_
  exact Sum.inr_ne_inl

/-- The old ranges increase with the vertex mask and the family. -/
theorem oldOf_mono {κ : Type*} {a r : ℝ} {I J : Finset κ} (hIJ : I ⊆ J) {sl : κ → Fin 4} {vx : κ → 𝒱}
    {φ : κ → ℝ → ℂ} {ε : κ → ℂ} {p : κ → Kp} {f f' : Fil 𝒱} (hs : f.slot = f'.slot) (hm : f.mask ⊆ f'.mask) :
    oldOf a r I sl vx φ ε p f ⊆ oldOf a r J sl vx φ ε p f' := by
  rintro x ⟨k, hk, h1, h2, rfl⟩
  exact ⟨k, hIJ hk, h1.trans hs, hm h2, rfl⟩

end

end TrilinearHilbert.Manuscript.Catalog
