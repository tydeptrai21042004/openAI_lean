/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_2

/-!
# Lemma 6.2 and Lemma 6.4

## Contents

1. Lemma 6.2 of the manuscript (p. 41): endpoint bounds along a short path
2. Lemma 6.4 of the manuscript (pp. 42-45): mask inclusion, closure, separation
-/

/-!
# Lemma 6.2 of the manuscript (p. 41): endpoint bounds along a short path

* `Tag`: a normalized curvature tag `(θ, C, λ)` on its own horizontal coordinates.
* `Split`: the assertions (2) for one-variable difference data.  Since `V` is a vector, the
  effective curvature `Λ + ½ VᵀC_sy V + sym(V_fᵀ C_sk V_s)` is a number; with
  `β(x,y) = xᵀCy` one has `VᵀC_sy V = β(V,V)` and
  `V_fᵀC_sk V_s = ½ (β(V_f,V_s) - β(V_s,V_f))`, which is the form used in `eff`.
* `Close r v w H`: the difference data of two tags satisfy (2) at height `H`; an edge of the
  graph of Section 6.1 is `Close` at height `H_ed`.
* `path_endpoints`: tags joined by a path of length `L` are `Close` at height `pathH L N H`.
* `pathH_le`, `log_pathH`: `log pathH` is polynomial in `L`, the dimensions and `log H`.
-/

namespace TrilinearHilbert.Manuscript.TagPath

open Finset Matrix Cramer
open scoped Classical

noncomputable section

/-! ### Bilinear forms -/

section Forms

variable {n : Type*} [Fintype n]

/-- The real matrix of a rational matrix. -/
def rm {a b : Type*} (M : Matrix a b ℚ) : Matrix a b ℝ := M.map (Rat.castHom ℝ)

theorem rm_apply {a b : Type*} (M : Matrix a b ℚ) (i : a) (j : b) :
    rm M i j = ((M i j : ℚ) : ℝ) := rfl

theorem rm_mul {a b : Type*} (M : Matrix a n ℚ) (N : Matrix n b ℚ) :
    rm (M * N) = rm M * rm N := Matrix.map_mul

/-- `β(x,y) = xᵀ C y`. -/
def bf (C : Matrix n n ℚ) (x y : n → ℝ) : ℝ := x ⬝ᵥ (rm C *ᵥ y)

theorem bf_sub_left (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C (x - y) z = bf C x z - bf C y z := sub_dotProduct _ _ _

theorem bf_sub_right (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C x (y - z) = bf C x y - bf C x z := by
  unfold bf
  rw [Matrix.mulVec_sub, dotProduct_sub]

/-- The skew form of `C - Cᵀ`. -/
def sk (C : Matrix n n ℚ) (x y : n → ℝ) : ℝ := bf C x y - bf C y x

/-- The effective curvature with fast component `f`. -/
def eff (Lam : ℝ) (C : Matrix n n ℚ) (V f : n → ℝ) : ℝ :=
  Lam + 1 / 2 * bf C V V + 1 / 2 * sk C f (V - f)

/-- **Replacing the fast component.**  If `f` and `f'` are orthogonal for the skew form, the
effective curvature changes by a pairing with the slow component only; no unbounded fast
coordinate enters. -/
theorem eff_change (Lam : ℝ) (C : Matrix n n ℚ) (V f f' : n → ℝ) (h : sk C f f' = 0) :
    eff Lam C V f' - eff Lam C V f = 1 / 2 * sk C (f' - f) (V - f) := by
  unfold sk at h
  unfold eff sk
  simp only [bf_sub_left, bf_sub_right]
  linear_combination (-(1 / 2) : ℝ) * h

theorem bf_eq_sum (C : Matrix n n ℚ) (x y : n → ℝ) :
    bf C x y = ∑ a, ∑ b, x a * ((C a b : ℝ) * y b) := by
  show ∑ a, x a * ∑ b, (C a b : ℝ) * y b = _
  exact sum_congr rfl fun a _ => mul_sum _ _ _

theorem bf_bound (C : Matrix n n ℚ) {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hC : ∀ a b, |(C a b : ℝ)| ≤ c) {x y : n → ℝ} (hx : ∀ a, |x a| ≤ X) (hy : ∀ a, |y a| ≤ Y) :
    |bf C x y| ≤ (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by
  rw [bf_eq_sum]
  calc |∑ a, ∑ b, x a * ((C a b : ℝ) * y b)|
      ≤ ∑ a, |∑ b, x a * ((C a b : ℝ) * y b)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |x a * ((C a b : ℝ) * y b)| :=
        sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : n, ∑ _b : n, X * (c * Y) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hx a) (mul_le_mul (hC a b) (hy b) (abs_nonneg _) hc)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hX
    _ = (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

theorem sk_bound (C : Matrix n n ℚ) {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hC : ∀ a b, |(C a b : ℝ)| ≤ c) {x y : n → ℝ} (hx : ∀ a, |x a| ≤ X) (hy : ∀ a, |y a| ≤ Y) :
    |sk C x y| ≤ 2 * ((Fintype.card n : ℝ) ^ 2 * (X * (c * Y))) := by
  have h1 := bf_bound C hc hX hC hx hy
  have h2 := bf_bound C hc hY hC hy hx
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  have e : (Fintype.card n : ℝ) ^ 2 * (Y * (c * X)) =
      (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by ring
  rw [e] at h4
  unfold sk
  exact abs_le.mpr ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

/-- The skew form is the bilinear form of `C - Cᵀ`. -/
theorem sk_eq (C : Matrix n n ℚ) (x y : n → ℝ) : sk C x y = x ⬝ᵥ (rm (C - Cᵀ) *ᵥ y) := by
  have h1 : bf C y x = ∑ a, ∑ b, x a * ((C b a : ℝ) * y b) := by
    rw [bf_eq_sum, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : x ⬝ᵥ (rm (C - Cᵀ) *ᵥ y) = ∑ a, ∑ b, x a * (((C - Cᵀ) a b : ℝ) * y b) :=
    bf_eq_sum (C - Cᵀ) x y
  unfold sk
  rw [h1, h2, bf_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h3 : (C - Cᵀ) a b = C a b - C b a := rfl
  rw [h3, Rat.cast_sub]
  ring

/-- An isotropic rational projection kills the skew form on its real range. -/
theorem sk_isotropic {C P : Matrix n n ℚ} (hs : Pᵀ = P) (h : P * (C - Cᵀ) * P = 0)
    (x y : n → ℝ) : sk C (rm P *ᵥ x) (rm P *ᵥ y) = 0 := by
  have h1 : (rm P)ᵀ = rm P := by
    ext i j
    have h2 : P j i = P i j := congrFun (congrFun hs i) j
    show ((P j i : ℚ) : ℝ) = ((P i j : ℚ) : ℝ)
    rw [h2]
  have h3 : rm P * (rm (C - Cᵀ) * rm P) = 0 := by
    rw [← rm_mul, ← rm_mul, ← Matrix.mul_assoc, h]
    ext i j
    exact Rat.cast_zero
  rw [sk_eq, Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, h1, Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec,
    zero_dotProduct]

/-- Block forms split. -/
theorem bf_blocks {k : Type*} [Fintype k] (C : Matrix n n ℚ) (D : Matrix k k ℚ)
    (x y : n → ℝ) (x' y' : k → ℝ) :
    bf (Matrix.fromBlocks C 0 0 (-D)) (Sum.elim x x') (Sum.elim y y') =
      bf C x y - bf D x' y' := by
  rw [bf_eq_sum, bf_eq_sum, bf_eq_sum, Fintype.sum_sum_type]
  have h1 : ∀ a : n, ∑ b : n ⊕ k, Sum.elim x x' (Sum.inl a) *
      (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inl a) b : ℝ) * Sum.elim y y' b) =
        ∑ b, x a * ((C a b : ℝ) * y b) := by
    intro a
    rw [Fintype.sum_sum_type]
    have h2 : ∑ b : k, Sum.elim x x' (Sum.inl a) *
        (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inl a) (Sum.inr b) : ℝ) *
          Sum.elim y y' (Sum.inr b)) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      show x a * (((0 : ℚ) : ℝ) * y' b) = 0
      rw [Rat.cast_zero, zero_mul, mul_zero]
    rw [h2, add_zero]
    rfl
  have h1' : ∀ a : k, ∑ b : n ⊕ k, Sum.elim x x' (Sum.inr a) *
      (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inr a) b : ℝ) * Sum.elim y y' b) =
        -∑ b, x' a * ((D a b : ℝ) * y' b) := by
    intro a
    rw [Fintype.sum_sum_type]
    have h2 : ∑ b : n, Sum.elim x x' (Sum.inr a) *
        (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inr a) (Sum.inl b) : ℝ) *
          Sum.elim y y' (Sum.inl b)) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      show x' a * (((0 : ℚ) : ℝ) * y b) = 0
      rw [Rat.cast_zero, zero_mul, mul_zero]
    rw [h2, zero_add, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    show x' a * (((-(D a b) : ℚ) : ℝ) * y' b) = -(x' a * ((D a b : ℝ) * y' b))
    rw [Rat.cast_neg]
    ring
  rw [sum_congr rfl fun a _ => h1 a, sum_congr rfl fun a _ => h1' a, sum_neg_distrib]
  ring

theorem mulVec_bound {a : Type*} (P : Matrix a n ℚ) {c X : ℝ} (hc : 0 ≤ c)
    (hP : ∀ i j, |(P i j : ℝ)| ≤ c) {x : n → ℝ} (hx : ∀ j, |x j| ≤ X) (i : a) :
    |(rm P *ᵥ x) i| ≤ (Fintype.card n : ℝ) * (c * X) := by
  show |∑ j, (P i j : ℝ) * x j| ≤ _
  calc |∑ j, (P i j : ℝ) * x j| ≤ ∑ j, |(P i j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, c * X := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hP i j) (hx j) (abs_nonneg _) hc
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Forms

/-! ### Heights -/

theorem BH_abs {H : ℕ} {x : ℚ} (h : BH H x) : |(x : ℝ)| ≤ (H : ℝ) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
  have hp : |(p : ℝ)| ≤ (H : ℝ) := by exact_mod_cast h3
  have e : (x : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [h4]
    push_cast
    rfl
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q)]
  exact (div_le_self (abs_nonneg _) hq).trans hp

theorem BH_zero {H : ℕ} (hH : 1 ≤ H) : BH H 0 :=
  ⟨0, 1, one_pos, hH, by rw [abs_zero]; exact Int.natCast_nonneg _, by simp⟩

/-- Entries of `1 - P`. -/
theorem BH_one_sub {n : Type*} {H : ℕ} {P : Matrix n n ℚ} (h : ∀ i j, BH H (P i j)) (i j : n) :
    BH (2 * H) ((1 - P) i j) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h i j
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (q : ℤ) ≤ (H : ℤ) := by exact_mod_cast h2
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast h1
  have h3' := abs_le.mp h3
  have e : (1 - P) i j = (1 : Matrix n n ℚ) i j - P i j := rfl
  by_cases hij : i = j
  · refine ⟨(q : ℤ) - p, q, h1, by omega, ?_, ?_⟩
    · push_cast
      exact abs_le.mpr ⟨by linarith [h3'.1, h3'.2], by linarith [h3'.1, h3'.2]⟩
    · subst hij
      rw [e, Matrix.one_apply_eq, h4]
      push_cast
      field_simp
  · refine ⟨-p, q, h1, by omega, ?_, ?_⟩
    · rw [abs_neg]
      push_cast
      linarith
    · rw [e, Matrix.one_apply_ne hij, h4]
      push_cast
      ring

/-! ### Tags and the splitting (2) -/

/-- A normalized curvature tag. -/
structure Tag (k : Type*) where
  θ : k → ℝ
  C : Matrix k k ℚ
  lam : ℝ

/-- The assertions (2) for one-variable data `(V, C, Λ)`: a rational projection onto an
isotropic subspace, of height at most `H` together with its complement, with slow component
and effective curvature at most `H`. -/
def Split {n : Type*} [Fintype n] (C : Matrix n n ℚ) (V : n → ℝ) (Lam : ℝ) (H : ℕ) : Prop :=
  ∃ P : Matrix n n ℚ, Pᵀ = P ∧ P * P = P ∧ P * (C - Cᵀ) * P = 0 ∧
    (∀ i j, BH H (P i j)) ∧ (∀ i j, BH H ((1 - P) i j)) ∧
    (∀ i, |(V - rm P *ᵥ V) i| ≤ (H : ℝ)) ∧ |eff Lam C V (rm P *ᵥ V)| ≤ (H : ℝ)

/-- The difference data of two tags at interval length `r` satisfy (2) at height `H`. -/
def Close {k k' : Type*} [Fintype k] [Fintype k'] (r : ℝ) (v : Tag k) (w : Tag k') (H : ℕ) :
    Prop :=
  Split (Matrix.fromBlocks v.C 0 0 (-w.C)) (Sum.elim (r • v.θ) (r • w.θ))
    (r ^ 2 * (v.lam - w.lam)) H

/-! ### The joint coordinate space -/

section Joint

variable {κ : ℕ → Type*} [∀ i, Fintype (κ i)] {L : ℕ}

/-- All horizontal coordinates on the path. -/
abbrev J (κ : ℕ → Type*) (L : ℕ) := Σ i : Fin (L + 1), κ i

/-- The coordinates of the pair `(i,j)` inside the joint space. -/
def em {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) : κ i ⊕ κ j → J κ L :=
  Sum.elim (fun a => ⟨⟨i, hi⟩, a⟩) fun a => ⟨⟨j, hj⟩, a⟩

theorem em_injective {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (hij : i ≠ j) :
    Function.Injective (em (κ := κ) hi hj) := by
  rintro (a | a) (b | b) h
  · have h1 : (⟨⟨i, hi⟩, a⟩ : J κ L) = ⟨⟨i, hi⟩, b⟩ := h
    rw [eq_of_heq (Sigma.mk.inj h1).2]
  · have h1 : (⟨⟨i, hi⟩, a⟩ : J κ L) = ⟨⟨j, hj⟩, b⟩ := h
    exact absurd (congrArg (fun z : J κ L => (z.1 : ℕ)) h1) hij
  · have h1 : (⟨⟨j, hj⟩, a⟩ : J κ L) = ⟨⟨i, hi⟩, b⟩ := h
    exact absurd (congrArg (fun z : J κ L => (z.1 : ℕ)) h1) (Ne.symm hij)
  · have h1 : (⟨⟨j, hj⟩, a⟩ : J κ L) = ⟨⟨j, hj⟩, b⟩ := h
    rw [eq_of_heq (Sigma.mk.inj h1).2]

/-- The coordinates of one tag. -/
def sl (x : J κ L → ℝ) (i : ℕ) (a : κ i) : ℝ :=
  if h : i < L + 1 then x ⟨⟨i, h⟩, a⟩ else 0

/-- The coordinates of a pair of tags. -/
def pv (x : J κ L → ℝ) (i j : ℕ) : κ i ⊕ κ j → ℝ := Sum.elim (sl x i) (sl x j)

theorem pv_eq (x : J κ L → ℝ) {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (b : κ i ⊕ κ j) :
    pv x i j b = x (em hi hj b) := by
  rcases b with a | a
  · exact dif_pos hi
  · exact dif_pos hj

theorem pv_sub (x y : J κ L → ℝ) {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) :
    pv (x - y) i j = pv x i j - pv y i j := by
  funext b
  show _ = pv x i j b - pv y i j b
  rw [pv_eq _ hi hj, pv_eq _ hi hj, pv_eq _ hi hj]
  rfl

variable (T : ∀ i, Tag (κ i)) (r : ℝ)

/-- The concatenation of the normalized horizontal vectors. -/
def joint (L : ℕ) : J κ L → ℝ := fun z => r * (T z.1).θ z.2

/-- The curvature matrix of the difference data. -/
def CD (i j : ℕ) : Matrix (κ i ⊕ κ j) (κ i ⊕ κ j) ℚ := Matrix.fromBlocks (T i).C 0 0 (-(T j).C)

theorem pv_joint {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) :
    pv (joint T r L) i j = Sum.elim (r • (T i).θ) (r • (T j).θ) := by
  funext b
  rw [pv_eq _ hi hj]
  rcases b with a | a <;> rfl

theorem bf_pair (x y : J κ L → ℝ) (i j : ℕ) :
    bf (CD T i j) (pv x i j) (pv y i j) =
      bf (T i).C (sl x i) (sl y i) - bf (T j).C (sl x j) (sl y j) := bf_blocks _ _ _ _ _ _

theorem bf_telescope (x y : J κ L → ℝ) :
    ∑ e ∈ range L, bf (CD T e (e + 1)) (pv x e (e + 1)) (pv y e (e + 1)) =
      bf (CD T 0 L) (pv x 0 L) (pv y 0 L) := by
  rw [bf_pair, sum_congr rfl fun e _ => bf_pair T x y e (e + 1)]
  exact sum_range_sub' (fun i => bf (T i).C (sl x i) (sl y i)) L

theorem sk_telescope (x y : J κ L → ℝ) :
    ∑ e ∈ range L, sk (CD T e (e + 1)) (pv x e (e + 1)) (pv y e (e + 1)) =
      sk (CD T 0 L) (pv x 0 L) (pv y 0 L) := by
  unfold sk
  rw [sum_sub_distrib, bf_telescope, bf_telescope]

/-- The difference of quadratic coefficients. -/
def LD (i j : ℕ) : ℝ := r ^ 2 * ((T i).lam - (T j).lam)

/-- **Telescoping of the effective curvatures** for joint fast and slow components. -/
theorem eff_telescope (x f : J κ L → ℝ) :
    ∑ e ∈ range L, eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv x e (e + 1)) (pv f e (e + 1)) =
      eff (LD T r 0 L) (CD T 0 L) (pv x 0 L) (pv f 0 L) := by
  -- the skew pairing of the fast component with itself vanishes
  have hself : ∀ i j : ℕ, eff (LD T r i j) (CD T i j) (pv x i j) (pv f i j) =
      LD T r i j + 1 / 2 * bf (CD T i j) (pv x i j) (pv x i j) +
        1 / 2 * sk (CD T i j) (pv f i j) (pv x i j) := by
    intro i j
    unfold eff sk
    rw [bf_sub_left, bf_sub_right]
    ring
  have hLD : ∑ e ∈ range L, LD T r e (e + 1) = LD T r 0 L := by
    have h := sum_range_sub' (fun i => r ^ 2 * (T i).lam) L
    unfold LD
    rw [mul_sub, ← h]
    exact sum_congr rfl fun e _ => mul_sub _ _ _
  rw [hself 0 L, sum_congr rfl fun e _ => hself e (e + 1), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, bf_telescope, sk_telescope, hLD]

/-- Entries of the difference curvature. -/
theorem CD_bound {H : ℕ} {i j : ℕ} (hi : ∀ a b, |((T i).C a b : ℝ)| ≤ (H : ℝ))
    (hj : ∀ a b, |((T j).C a b : ℝ)| ≤ (H : ℝ)) (a b : κ i ⊕ κ j) :
    |((CD T i j) a b : ℝ)| ≤ (H : ℝ) := by
  have h0 : |(((0 : ℚ) : ℚ) : ℝ)| ≤ (H : ℝ) := by
    rw [Rat.cast_zero, abs_zero]
    exact Nat.cast_nonneg _
  rcases a with a | a <;> rcases b with b | b
  · exact hi a b
  · exact h0
  · exact h0
  · show |((-((T j).C a b) : ℚ) : ℝ)| ≤ (H : ℝ)
    rw [Rat.cast_neg, abs_neg]
    exact hj a b

end Joint

/-! ### The final height -/

/-- The endpoint height; `N` bounds all dimensions, `L` is the length of the path. -/
def pathH (L N H : ℕ) : ℕ :=
  let K1 := projK N H
  let K2 := projK N (2 * K1)
  L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
    N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2

/-- **Quasipolynomial size of the endpoint height.** -/
theorem pathH_le {L N H Z : ℕ} (hH : 1 ≤ H) (hZ : (L + 2) * (N + 2) * (H + 2) ≤ Z) :
    pathH L N H ≤ Z ^ (60 * (N + 1) ^ 4) := by
  have hHZ : H + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc H + 2 = 1 * (H + 2) := (one_mul _).symm
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
  have hNZ : N + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc N + 2 = 1 * (N + 2) * 1 := by ring
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have hLZ : L + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc L + 2 = (L + 2) * 1 * 1 := by ring
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hZ2 : 2 ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = N + 1 := ⟨N + 1, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hN : N = M - 1 := by omega
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM1
  have hNM : N ≤ M := by omega
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hM41 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hN2 : N * N ≤ M ^ 2 := by nlinarith
  set K1 := projK N H with hK1
  set K2 := projK N (2 * K1) with hK2
  -- first projection
  have e1 : K1 ≤ Z ^ (6 * M ^ 2) := by
    refine (projK_le (k := 1) hZ1 (by omega) (by rw [pow_one]; omega)).trans
      (Nat.pow_le_pow_right hZ1 ?_)
    calc 1 + N + (1 + 2 * 1 * N) * N + 1 * N = 1 + 3 * N + 2 * (N * N) := by ring
      _ ≤ 6 * M ^ 2 := by linarith
  have e1' : 2 * K1 ≤ Z ^ (7 * M ^ 2) := by
    calc 2 * K1 ≤ Z * Z ^ (6 * M ^ 2) := Nat.mul_le_mul hZ2 e1
      _ = Z ^ (6 * M ^ 2 + 1) := by ring
      _ ≤ Z ^ (7 * M ^ 2) := Nat.pow_le_pow_right hZ1 (by omega)
  -- second projection
  have e2 : K2 ≤ Z ^ (24 * M ^ 4) := by
    refine (projK_le (k := 7 * M ^ 2) hZ1 (by omega) e1').trans (Nat.pow_le_pow_right hZ1 ?_)
    have a1 : M ^ 2 * (N * N) ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hN2
    have a2 : M ^ 2 * N ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ (hNM.trans hMM)
    have a3 : M ^ 2 * M ^ 2 = M ^ 4 := by ring
    rw [a3] at a1 a2
    calc 1 + N + (1 + 2 * (7 * M ^ 2) * N) * N + 7 * M ^ 2 * N
        = 1 + 2 * N + 14 * (M ^ 2 * (N * N)) + 7 * (M ^ 2 * N) := by ring
      _ ≤ 24 * M ^ 4 := by linarith
  have hH' : H ≤ Z := by omega
  have hN' : N ≤ Z := by omega
  have hL' : L ≤ Z := by omega
  have pw : ∀ {a : ℕ}, a ≤ 59 * M ^ 4 → Z ^ a ≤ Z ^ (59 * M ^ 4) :=
    fun h => Nat.pow_le_pow_right hZ1 h
  -- the pieces
  have p1 : L * H ≤ Z ^ (59 * M ^ 4) := by
    calc L * H ≤ Z * Z := Nat.mul_le_mul hL' hH'
      _ = Z ^ 2 := by ring
      _ ≤ _ := pw (by omega)
  have p2 : L * (N ^ 2 * (H * ((1 + K1) * (H * H)))) ≤ Z ^ (59 * M ^ 4) := by
    have h1 : 1 + K1 ≤ Z * Z ^ (6 * M ^ 2) := by
      have h2 : 1 ≤ Z ^ (6 * M ^ 2) := Nat.one_le_pow _ _ hZ1
      nlinarith
    calc L * (N ^ 2 * (H * ((1 + K1) * (H * H))))
        ≤ Z * (Z ^ 2 * (Z * ((Z * Z ^ (6 * M ^ 2)) * (Z * Z)))) :=
          Nat.mul_le_mul hL' (Nat.mul_le_mul (Nat.pow_le_pow_left hN' 2)
            (Nat.mul_le_mul hH' (Nat.mul_le_mul h1 (Nat.mul_le_mul hH' hH'))))
      _ = Z ^ (6 * M ^ 2 + 7) := by ring
      _ ≤ _ := pw (by omega)
  have p3 : N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) ≤ Z ^ (59 * M ^ 4) := by
    calc N ^ 3 * (H * (H * (H * (K1 * (K1 * K2)))))
        ≤ Z ^ 3 * (Z * (Z * (Z * (Z ^ (6 * M ^ 2) * (Z ^ (6 * M ^ 2) * Z ^ (24 * M ^ 4)))))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN' 3) (Nat.mul_le_mul hH' (Nat.mul_le_mul hH'
            (Nat.mul_le_mul hH' (Nat.mul_le_mul e1 (Nat.mul_le_mul e1 e2)))))
      _ = Z ^ (6 * M ^ 2 + 6 * M ^ 2 + 24 * M ^ 4 + 6) := by ring
      _ ≤ _ := pw (by omega)
  have p4 : (1 + N * K2) * (K1 * H) ≤ Z ^ (59 * M ^ 4) := by
    have h1 : 1 + N * K2 ≤ Z * Z ^ (24 * M ^ 4) := by
      have h2 : 1 ≤ Z ^ (24 * M ^ 4) := Nat.one_le_pow _ _ hZ1
      have h3 : N * K2 ≤ N * Z ^ (24 * M ^ 4) := Nat.mul_le_mul_left _ e2
      have h4 : (N + 1) * Z ^ (24 * M ^ 4) ≤ Z * Z ^ (24 * M ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : (N + 1) * Z ^ (24 * M ^ 4) = N * Z ^ (24 * M ^ 4) + Z ^ (24 * M ^ 4) := by ring
      omega
    calc (1 + N * K2) * (K1 * H) ≤ (Z * Z ^ (24 * M ^ 4)) * (Z ^ (6 * M ^ 2) * Z) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul e1 hH')
      _ = Z ^ (24 * M ^ 4 + 6 * M ^ 2 + 2) := by ring
      _ ≤ _ := pw (by omega)
  have p5 : 2 * K2 ≤ Z ^ (59 * M ^ 4) := by
    calc 2 * K2 ≤ Z * Z ^ (24 * M ^ 4) := Nat.mul_le_mul hZ2 e2
      _ = Z ^ (24 * M ^ 4 + 1) := by ring
      _ ≤ _ := pw (by omega)
  -- five pieces, and `5 ≤ Z`
  have hZ5 : 5 ≤ Z := by
    refine le_trans ?_ hZ
    calc 5 ≤ 2 * 2 * 3 := by norm_num
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hsum : pathH L N H ≤ 5 * Z ^ (59 * M ^ 4) := by
    have e : pathH L N H = L * H + L * (N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := by
      show L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) + _ + _ + _ = _
      rw [mul_add]
    rw [e]
    omega
  rw [← hM]
  calc pathH L N H ≤ 5 * Z ^ (59 * M ^ 4) := hsum
    _ ≤ Z * Z ^ (59 * M ^ 4) := Nat.mul_le_mul_right _ hZ5
    _ = Z ^ (59 * M ^ 4 + 1) := by ring
    _ ≤ Z ^ (60 * M ^ 4) := Nat.pow_le_pow_right hZ1 (by omega)

/-- `log H'` is polynomial in the length, the dimensions and `log H`. -/
theorem log_pathH {L N H : ℕ} (hH : 1 ≤ H) : Real.log (pathH L N H) ≤
    60 * ((N : ℝ) + 1) ^ 4 * Real.log (((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2)) := by
  have h1 := pathH_le (L := L) (N := N) hH le_rfl
  rcases Nat.eq_zero_or_pos (pathH L N H) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2) := by
      clear h1 h0
      have a1 : (1 : ℝ) ≤ ((L : ℝ) + 2) * ((N : ℝ) + 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact one_le_mul_of_one_le_of_one_le a1 (by linarith)
    exact mul_nonneg (by positivity) (Real.log_nonneg h2)
  · have h2 : (pathH L N H : ℝ) ≤
        (((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2)) ^ (60 * (N + 1) ^ 4) := by
      exact_mod_cast h1
    have h3 : (0 : ℝ) < pathH L N H := by exact_mod_cast h0
    have h4 := Real.log_le_log h3 h2
    rw [Real.log_pow] at h4
    push_cast at h4
    exact h4

/-! ### Lemma 6.2 -/

section Main

variable {κ : ℕ → Type*} [∀ i, Fintype (κ i)]

/-- **Lemma 6.2.**  If consecutive tags on a path of length `L` are `Close` at height `H`
(that is, joined by edges), the two endpoints are `Close` at height `pathH L N H`, where `N`
bounds the number of joint and of endpoint coordinates.  By `log_pathH` the logarithm of the
new height is polynomial in `L`, `N` and `log H`. -/
theorem path_endpoints (T : ∀ i, Tag (κ i)) (r : ℝ) (L N H : ℕ) (hH : 1 ≤ H)
    (hN : Fintype.card (J κ L) ≤ N) (hN' : Fintype.card (κ 0 ⊕ κ L) ≤ N)
    (hC : ∀ i ≤ L, ∀ a b, |((T i).C a b : ℝ)| ≤ (H : ℝ))
    (hedge : ∀ e < L, Close r (T e) (T (e + 1)) H) :
    Close r (T 0) (T L) (pathH L N H) := by
  set V : J κ L → ℝ := joint T r L with hVdef
  set K1 := projK N H with hK1
  set K2 := projK N (2 * K1) with hK2
  have hK11 : 1 ≤ K1 := one_le_projK N hH
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hK1R : (1 : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hK11
  have hK2R : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg _
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hedge' : ∀ e : Fin L, ∃ P : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ,
      Pᵀ = P ∧ P * P = P ∧ P * (CD T e (e + 1) - (CD T e (e + 1))ᵀ) * P = 0 ∧
      (∀ i j, BH H (P i j)) ∧ (∀ i j, BH H ((1 - P) i j)) ∧
      (∀ i, |(pv V e (e + 1) - rm P *ᵥ pv V e (e + 1)) i| ≤ (H : ℝ)) ∧
      |eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv V e (e + 1)) (rm P *ᵥ pv V e (e + 1))| ≤
        (H : ℝ) := by
    intro e
    have h := hedge e e.isLt
    rw [hVdef, pv_joint T r (Nat.lt_succ_of_lt e.isLt) (Nat.succ_lt_succ e.isLt)]
    unfold Close Split at h
    convert h <;> rfl
  choose P hPs hPi hPiso hPh hPh' hPV hPeff using hedge'
  have hlt : ∀ e : Fin L, (e : ℕ) < L + 1 := fun e => Nat.lt_succ_of_lt e.isLt
  have hlt' : ∀ e : Fin L, (e : ℕ) + 1 < L + 1 := fun e => Nat.succ_lt_succ e.isLt
  /- The joint linear system: on every edge the slow part of the restriction vanishes. -/
  let S : Matrix (Σ e : Fin L, κ e ⊕ κ (e + 1)) (J κ L) ℚ := Matrix.of fun z i =>
    ∑ b, if em (hlt z.1) (hlt' z.1) b = i then (1 - P z.1) z.2 b else 0
  have hSx : ∀ (x : J κ L → ℝ) (e : Fin L) (a : κ e ⊕ κ (e + 1)),
      (rm S *ᵥ x) ⟨e, a⟩ = (pv x e (e + 1) - rm (P e) *ᵥ pv x e (e + 1)) a := by
    intro x e a
    have h1 : (rm S *ᵥ x) ⟨e, a⟩ =
        ∑ i, ((∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0 : ℚ) : ℝ) * x i := rfl
    have h2 : ∀ i, ((∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0 : ℚ) : ℝ) *
        x i = ∑ b, if em (hlt e) (hlt' e) b = i then (((1 - P e) a b : ℚ) : ℝ) * x i else 0 := by
      intro i
      rw [Rat.cast_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · rw [Rat.cast_zero, zero_mul]
    rw [h1, sum_congr rfl fun i _ => h2 i, sum_comm]
    have h3 : ∀ b, (∑ i, if em (hlt e) (hlt' e) b = i then (((1 - P e) a b : ℚ) : ℝ) * x i
        else 0) = (((1 - P e) a b : ℚ) : ℝ) * pv x e (e + 1) b := by
      intro b
      rw [Finset.sum_ite_eq, if_pos (mem_univ _), pv_eq x (hlt e) (hlt' e) b]
    rw [sum_congr rfl fun b _ => h3 b]
    have h4 : ∀ b, (((1 - P e) a b : ℚ) : ℝ) =
        (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) -
          ((P e a b : ℚ) : ℝ) := fun b => Rat.cast_sub _ _
    have h6 : ∀ b, (((1 - P e) a b : ℚ) : ℝ) * pv x e (e + 1) b =
        (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) * pv x e (e + 1) b -
          ((P e a b : ℚ) : ℝ) * pv x e (e + 1) b := by
      intro b
      rw [h4 b, sub_mul]
    rw [sum_congr rfl fun b _ => h6 b, sum_sub_distrib]
    have h5 : ∑ b, (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) *
        pv x e (e + 1) b = pv x e (e + 1) a := by
      rw [sum_eq_single a]
      · rw [Matrix.one_apply_eq, Rat.cast_one, one_mul]
      · intro b _ hb
        rw [Matrix.one_apply_ne (Ne.symm hb), Rat.cast_zero, zero_mul]
      · intro ha
        exact absurd (mem_univ a) ha
    rw [h5]
    rfl
  have hSh : ∀ z i, BH H (S z i) := by
    rintro ⟨e, a⟩ i
    show BH H (∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0)
    by_cases hex : ∃ b, em (hlt e) (hlt' e) b = i
    · obtain ⟨b, hb⟩ := hex
      have h1 : (∑ b', if em (hlt e) (hlt' e) b' = i then (1 - P e) a b' else 0) =
          (1 - P e) a b := by
        rw [sum_eq_single b]
        · exact if_pos hb
        · intro b' _ hne
          refine if_neg fun h => hne ?_
          exact em_injective (hlt e) (hlt' e) (by omega) (h.trans hb.symm)
        · intro h
          exact absurd (mem_univ b) h
      rw [h1]
      exact hPh' e a b
    · have h1 : (∑ b', if em (hlt e) (hlt' e) b' = i then (1 - P e) a b' else 0) = 0 :=
        sum_eq_zero fun b' _ => if_neg fun h => hex ⟨b', h⟩
      rw [h1]
      exact BH_zero hH
  obtain ⟨Q, _, _, _, hSQ, _, hQh, hQV⟩ := span_projection S hH hSh
  have hKJ : projK (Fintype.card (J κ L)) H ≤ K1 := projK_mono hN hH le_rfl
  have hQh1 : ∀ i j, BH K1 (Q i j) := fun i j => (hQh i j).mono hKJ
  /- The joint fast component of `x` is `x - Q x`; it solves the system. -/
  let F : (J κ L → ℝ) → J κ L → ℝ := fun x => x - rm Q *ᵥ x
  have hFU : ∀ x, rm S *ᵥ F x = 0 := by
    intro x
    show rm S *ᵥ (x - rm Q *ᵥ x) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← rm_mul, hSQ, sub_self]
  have hFe : ∀ x (e : Fin L), pv (F x) e (e + 1) = rm (P e) *ᵥ pv (F x) e (e + 1) := by
    intro x e
    funext a
    have h1 := hSx (F x) e a
    rw [hFU x] at h1
    exact (sub_eq_zero.mp h1.symm)
  /- Bounded slow part of the concatenated vector. -/
  have hslow : ∀ i, |(V - F V) i| ≤ (K1 : ℝ) * H := by
    intro i
    have h1 := hQV V (H : ℝ) (by linarith) (fun z => by
      obtain ⟨e, a⟩ := z
      have h2 := hSx V e a
      have h3 : ∑ i, (S ⟨e, a⟩ i : ℝ) * V i = (rm S *ᵥ V) ⟨e, a⟩ := rfl
      rw [h3, h2]
      exact hPV e a) i
    have h4 : (V - F V) i = ∑ k, (Q i k : ℝ) * V k := by
      show V i - (V i - (rm Q *ᵥ V) i) = _
      rw [sub_sub_cancel]
      rfl
    rw [h4]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast hKJ
  have hslowp : ∀ {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (b : κ i ⊕ κ j),
      |(pv V i j - pv (F V) i j) b| ≤ (K1 : ℝ) * H := by
    intro i j hi hj b
    rw [← pv_sub V (F V) hi hj, pv_eq _ hi hj]
    exact hslow _
  /- Each edge: replace its fast component by the restriction of the joint one. -/
  have hedgeeff : ∀ e ∈ range L,
      |eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv V e (e + 1)) (pv (F V) e (e + 1))| ≤
        (H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H))) := by
    intro e' he'
    obtain ⟨e, rfl⟩ : ∃ e : Fin L, (e : ℕ) = e' := ⟨⟨e', mem_range.mp he'⟩, rfl⟩
    set W := pv V e (e + 1)
    set f := rm (P e) *ᵥ W
    set f' := pv (F V) e (e + 1)
    have hiso : sk (CD T e (e + 1)) f f' = 0 := by
      have h1 : f' = rm (P e) *ᵥ f' := hFe V e
      rw [h1]
      exact sk_isotropic (hPs e) (hPiso e) W f'
    have h2 := eff_change (LD T r e (e + 1)) (CD T e (e + 1)) W f f' hiso
    have hd : ∀ b, |(f' - f) b| ≤ (1 + (K1 : ℝ)) * H := by
      intro b
      have k1 := abs_le.mp (hPV e b)
      have k2 := abs_le.mp (hslowp (hlt e) (hlt' e) b)
      have k3 : (f' - f) b = (W - f) b - (W - f') b := by
        show f' b - f b = (W b - f b) - (W b - f' b)
        ring
      have k1' : -(H : ℝ) ≤ (W - f) b ∧ (W - f) b ≤ (H : ℝ) := k1
      have k2' : -((K1 : ℝ) * H) ≤ (W - f') b ∧ (W - f') b ≤ (K1 : ℝ) * H := k2
      rw [k3]
      exact abs_le.mpr ⟨by linarith [k1'.1, k2'.2], by linarith [k1'.2, k2'.1]⟩
    have h3 := sk_bound (CD T e (e + 1)) (c := (H : ℝ)) (by linarith) (by positivity)
      (by linarith) (CD_bound T (hC e e.isLt.le) (hC (e + 1) e.isLt)) hd (hPV e)
    have hcard : (Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ≤ (N : ℝ) := by
      have k1 := Fintype.card_le_of_injective _
        (em_injective (κ := κ) (hlt e) (hlt' e) (by omega))
      exact_mod_cast k1.trans hN
    have h4 : (Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) ≤
        (N : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    have h5 : (N : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) =
        (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H))) := by ring
    have h6 := abs_le.mp h3
    have h7 : -(H : ℝ) ≤ eff (LD T r e (e + 1)) (CD T e (e + 1)) W f ∧
        eff (LD T r e (e + 1)) (CD T e (e + 1)) W f ≤ (H : ℝ) := abs_le.mp (hPeff e)
    have h6' : -(2 * ((Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 *
        ((1 + (K1 : ℝ)) * H * (H * H)))) ≤ sk (CD T e (e + 1)) (f' - f) (W - f) ∧
        sk (CD T e (e + 1)) (f' - f) (W - f) ≤ 2 * ((Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 *
        ((1 + (K1 : ℝ)) * H * (H * H))) := h6
    exact abs_le.mpr ⟨by linarith [h6'.1, h7.1], by linarith [h6'.2, h7.2]⟩
  /- Sum over the edges. -/
  have hsum : |eff (LD T r 0 L) (CD T 0 L) (pv V 0 L) (pv (F V) 0 L)| ≤
      (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) := by
    rw [← eff_telescope]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hedgeeff).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  /- The endpoint image of the joint fast space is isotropic. -/
  have hisoU : ∀ x y, sk (CD T 0 L) (pv (F x) 0 L) (pv (F y) 0 L) = 0 := by
    intro x y
    rw [← sk_telescope]
    refine sum_eq_zero fun e' he' => ?_
    obtain ⟨e, rfl⟩ : ∃ e : Fin L, (e : ℕ) = e' := ⟨⟨e', mem_range.mp he'⟩, rfl⟩
    rw [hFe x e, hFe y e]
    exact sk_isotropic (hPs e) (hPiso e) _ _
  have h0L : 0 < L + 1 := Nat.succ_pos L
  have hLL : L < L + 1 := Nat.lt_succ_self L
  let S2 : Matrix (J κ L) (κ 0 ⊕ κ L) ℚ := Matrix.of fun k a => (1 - Q) (em h0L hLL a) k
  have hS2h : ∀ k a, BH (2 * K1) (S2 k a) := fun k a => by
    change BH (2 * K1) ((1 - Q) (em h0L hLL a) k)
    convert BH_one_sub hQh1 (em h0L hLL a) k
  have hS2row : ∀ k, (fun a => ((S2 k a : ℚ) : ℝ)) = pv (F (Pi.single k 1)) 0 L := by
    intro k
    funext a
    rw [pv_eq _ h0L hLL]
    show (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k - Q (em h0L hLL a) k : ℚ) : ℝ) =
      (Pi.single k 1 : J κ L → ℝ) (em h0L hLL a) -
        ∑ i, (Q (em h0L hLL a) i : ℝ) * (Pi.single k 1 : J κ L → ℝ) i
    have h1 : ∑ i, (Q (em h0L hLL a) i : ℝ) * (Pi.single k 1 : J κ L → ℝ) i =
        (Q (em h0L hLL a) k : ℝ) := by
      rw [sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h
        exact absurd (mem_univ k) h
    rw [h1, Rat.cast_sub]
    congr 1
    by_cases h : em h0L hLL a = k
    · rw [h, Matrix.one_apply_eq, Pi.single_eq_same, Rat.cast_one]
    · rw [Matrix.one_apply_ne h, Pi.single_eq_of_ne h, Rat.cast_zero]
  have h2K1 : 1 ≤ 2 * K1 := by omega
  obtain ⟨P', M, hP's, hP'i, hP'S, hP'M, hP'h, _⟩ := span_projection S2 h2K1 hS2h
  have hP'h2 : ∀ i j, BH K2 (P' i j) := fun i j => (hP'h i j).mono (projK_mono hN' h2K1 le_rfl)
  have hP'iso : P' * (CD T 0 L - (CD T 0 L)ᵀ) * P' = 0 := by
    have h1 : S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ = 0 := by
      ext k l
      have h2 := hisoU (Pi.single k 1) (Pi.single l 1)
      rw [← hS2row k, ← hS2row l, sk_eq] at h2
      have h3 : (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l =
          ∑ a, S2 k a * ∑ b, (CD T 0 L - (CD T 0 L)ᵀ) a b * S2 l b := by
        rw [Matrix.mul_assoc]
        rfl
      have h4 : (((S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l : ℚ) : ℝ) = 0 := by
        rw [h3, ← h2, Rat.cast_sum]
        show _ = ∑ a, (S2 k a : ℝ) * ∑ b, ((CD T 0 L - (CD T 0 L)ᵀ) a b : ℝ) * (S2 l b : ℝ)
        refine sum_congr rfl fun a _ => ?_
        rw [Rat.cast_mul, Rat.cast_sum]
        congr 1
        exact sum_congr rfl fun b _ => Rat.cast_mul _ _
      show (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l = 0
      exact_mod_cast h4
    have h5 : P' = Mᵀ * S2 := by
      rw [← hP's, hP'M, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc P' * (CD T 0 L - (CD T 0 L)ᵀ) * P'
        = (Mᵀ * S2) * (CD T 0 L - (CD T 0 L)ᵀ) * (S2ᵀ * M) := by
          rw [← h5, ← hP'M]
      _ = Mᵀ * (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) * M := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  /- The restricted joint fast vector lies in the endpoint fast space. -/
  have hfix : rm P' *ᵥ pv (F V) 0 L = pv (F V) 0 L := by
    have h1 : pv (F V) 0 L = (rm S2)ᵀ *ᵥ V := by
      funext a
      rw [pv_eq _ h0L hLL]
      show V (em h0L hLL a) - ∑ i, (Q (em h0L hLL a) i : ℝ) * V i =
        ∑ k, (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k -
          Q (em h0L hLL a) k : ℚ) : ℝ) * V k
      have h2 : ∀ k, (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k -
          Q (em h0L hLL a) k : ℚ) : ℝ) * V k =
          (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k : ℚ) : ℝ) * V k -
            (Q (em h0L hLL a) k : ℝ) * V k := by
        intro k
        rw [Rat.cast_sub, sub_mul]
      rw [sum_congr rfl fun k _ => h2 k, sum_sub_distrib]
      congr 1
      symm
      rw [sum_eq_single (em h0L hLL a)]
      · rw [Matrix.one_apply_eq, Rat.cast_one, one_mul]
      · intro k _ hk
        rw [Matrix.one_apply_ne (Ne.symm hk), Rat.cast_zero, zero_mul]
      · intro h
        exact absurd (mem_univ _) h
    have h3 : rm P' * (rm S2)ᵀ = (rm S2)ᵀ := by
      have h4 : P' * S2ᵀ = S2ᵀ := by
        have h5 := congrArg Matrix.transpose hP'S
        rw [Matrix.transpose_mul, hP's] at h5
        exact h5
      have h6 : (rm S2)ᵀ = rm S2ᵀ := rfl
      rw [h6, ← rm_mul, h4]
    rw [h1, Matrix.mulVec_mulVec, h3]
  set W := pv V 0 L with hW
  set f := pv (F V) 0 L with hf
  set f' := rm P' *ᵥ W with hf'
  have hcard : (Fintype.card (κ 0 ⊕ κ L) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'
  have hWf : ∀ b, |(W - f) b| ≤ (K1 : ℝ) * H := fun b => hslowp h0L hLL b
  have hf'f : f' - f = rm P' *ᵥ (W - f) := by
    rw [Matrix.mulVec_sub, hfix, hf']
  have hdiff : ∀ b, |(f' - f) b| ≤ (N : ℝ) * (K2 * (K1 * H)) := by
    intro b
    rw [hf'f]
    refine (mulVec_bound P' hK2R (fun i j => BH_abs (hP'h2 i j)) hWf b).trans ?_
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  /- The effective curvature at the endpoints. -/
  have hiso2 : sk (CD T 0 L) f f' = 0 := by
    have h1 := sk_isotropic hP's hP'iso f W
    rw [hfix] at h1
    exact h1
  have hchg := eff_change (LD T r 0 L) (CD T 0 L) W f f' hiso2
  have hskb := sk_bound (CD T 0 L) (c := (H : ℝ)) (by linarith) (by positivity) (by positivity)
    (CD_bound T (hC 0 (Nat.zero_le L)) (hC L le_rfl)) hdiff hWf
  have hskb' : (Fintype.card (κ 0 ⊕ κ L) : ℝ) ^ 2 *
      ((N : ℝ) * (K2 * (K1 * H)) * (H * (K1 * H))) ≤
      (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
      (by positivity)).trans (le_of_eq ?_)
    ring
  -- the final height dominates each requirement
  have hHf : (pathH L N H : ℝ) =
      (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) +
        (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) +
        (1 + (N : ℝ) * K2) * (K1 * H) + 2 * K2 := by
    have h1 : pathH L N H = L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := rfl
    rw [h1]
    push_cast
    ring
  have t1 : (0 : ℝ) ≤ (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) := by
    positivity
  have t2 : (0 : ℝ) ≤ (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) := by positivity
  have t3 : (0 : ℝ) ≤ (1 + (N : ℝ) * K2) * (K1 * H) := by positivity
  have hK2le : 2 * K2 ≤ pathH L N H := by
    have h1 : pathH L N H = L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := rfl
    rw [h1]
    exact Nat.le_add_left _ _
  have hmain : Split (CD T 0 L) W (LD T r 0 L) (pathH L N H) := by
    refine ⟨P', hP's, hP'i, hP'iso, fun i j => (hP'h2 i j).mono (by omega),
      fun i j => (BH_one_sub hP'h2 i j).mono hK2le, fun b => ?_, ?_⟩
    · have k1 := abs_le.mp (hWf b)
      have k2 := abs_le.mp (hdiff b)
      have k3 : (W - rm P' *ᵥ W) b = (W - f) b - (f' - f) b := by
        show W b - f' b = (W b - f b) - (f' b - f b)
        ring
      have k4 : (1 + (N : ℝ) * K2) * (K1 * H) = K1 * H + (N : ℝ) * (K2 * (K1 * H)) := by ring
      rw [k3, hHf]
      exact abs_le.mpr ⟨by linarith [k1.1, k2.2], by linarith [k1.2, k2.1]⟩
    · have k1 := abs_le.mp hsum
      have k2 := abs_le.mp hskb
      show |eff (LD T r 0 L) (CD T 0 L) W f'| ≤ _
      rw [hHf]
      exact abs_le.mpr ⟨by linarith [k1.1, k2.1], by linarith [k1.2, k2.2]⟩
  have hWj : W = Sum.elim (r • (T 0).θ) (r • (T L).θ) := pv_joint T r h0L hLL
  rw [hWj] at hmain
  exact hmain

end Main

end

end TrilinearHilbert.Manuscript.TagPath

/-!
# Lemma 6.4 of the manuscript (pp. 42-45): mask inclusion, closure, separation

The file formalizes the frozen-profile construction of Section 6.2 and the
historical ball masks of Section 6.3 along one spatial path, and proves all
three assertions of Lemma 6.4.  It depends on Mathlib only.

Modelling conventions.

* The vertices present on a path are identified with their admission indices
  `1, 2, ...`; at depth `s` the present list is `1, ..., size s`.
* `d s a b` is the graph distance `d_s` *truncated at a finite height*
  `≥ (d₀+6) b₁`.  Truncation keeps the pseudometric axioms and monotonicity in
  `s`, removes the value `∞`, and changes neither the clipped profiles, nor the
  marked winners, nor any inequality `d_s ≤ h` with `h ≤ H_max + 1`.
* The profile `f_a` has the additional competitor value `(g-5) b₁`, which is
  below every clipping level `T_l`; so the clipped profiles are those of the paper,
  including the case of an empty maximum.
* "First" marked round and the change counter play no role in the proof.  A
  group records the round that was used; two groups have the same colour when
  their metadata agree.
* Overlapping cells `I ⊇ J` and a certificate below `J` lie on one path, so the
  separation assertion is a statement about a single path.
-/

namespace TrilinearHilbert.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-! ### Clipping -/

def clip (T U x : ℝ) : ℝ := min U (max T x)

theorem le_clip {T U : ℝ} (h : T ≤ U) (x : ℝ) : T ≤ clip T U x :=
  le_min h (le_max_left _ _)

theorem clip_le (T U x : ℝ) : clip T U x ≤ U := min_le_left _ _

theorem clip_eq_low {T U x : ℝ} (h : T ≤ U) (hx : x ≤ T) : clip T U x = T := by
  unfold clip
  rw [max_eq_left hx, min_eq_right h]

theorem clip_le_add {T U x y r : ℝ} (hr : 0 ≤ r) (h : x ≤ y + r) :
    clip T U x ≤ clip T U y + r := by
  have h1 : clip T U x - r ≤ clip T U y := by
    unfold clip
    refine le_min ?_ ?_
    · linarith [min_le_left U (max T x)]
    · have h2 : max T x ≤ max T y + r :=
        max_le (by linarith [le_max_left T y]) (by linarith [le_max_right T y])
      linarith [min_le_right U (max T x)]
  linarith

theorem clip_lip {T U x y r : ℝ} (hr : 0 ≤ r) (h1 : x ≤ y + r) (h2 : y ≤ x + r) :
    |clip T U x - clip T U y| ≤ r := by
  have a := clip_le_add (T := T) (U := U) hr h1
  have b := clip_le_add (T := T) (U := U) hr h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clip_raise {T T' U : ℝ} (h1 : T ≤ T') (h2 : T' ≤ U) (x : ℝ) :
    clip T' U x = max T' (clip T U x) := by
  unfold clip
  rw [max_min_distrib_left, max_eq_right h2, ← max_assoc, max_eq_left h1]

/-- Raising the lower level contracts clipped differences. -/
theorem clip_raise_dist {T T' U : ℝ} (h1 : T ≤ T') (h2 : T' ≤ U) (x y : ℝ) :
    |clip T' U x - clip T' U y| ≤ |clip T U x - clip T U y| := by
  rw [clip_raise h1 h2, clip_raise h1 h2]
  set u := clip T U x
  set v := clip T U y
  have hu : u - v ≤ |u - v| := le_abs_self _
  have hv : v - u ≤ |u - v| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hn : 0 ≤ |u - v| := abs_nonneg _
  have k1 : max T' u ≤ max T' v + |u - v| :=
    max_le (by linarith [le_max_left T' v]) (by linarith [le_max_right T' v])
  have k2 : max T' v ≤ max T' u + |u - v| :=
    max_le (by linarith [le_max_left T' u]) (by linarith [le_max_right T' u])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem le_of_clip_le {T U x y : ℝ} (h : clip T U x ≤ y) (hy : y < U) : x ≤ y := by
  by_contra hx
  have hx' : y < x := not_le.mp hx
  have h1 : y < clip T U x := lt_min hy (lt_of_lt_of_le hx' (le_max_right _ _))
  linarith

/-! ### Data on one path -/

/-- The data of Section 6.2 along a path. -/
structure PathData (τ : Type*) where
  /-- curvature tag of a vertex -/
  tag : ℕ → τ
  /-- (truncated) graph distance at each absolute depth -/
  d : ℤ → τ → τ → ℝ
  d_nonneg : ∀ s a b, 0 ≤ d s a b
  d_self : ∀ s a, d s a a = 0
  d_symm : ∀ s a b, d s a b = d s b a
  d_tri : ∀ s a b c, d s a c ≤ d s a b + d s b c
  /-- refining a cell only adds edges -/
  d_anti : ∀ s t a b, s ≤ t → d t a b ≤ d s a b
  /-- number of vertices admitted by depth `s` -/
  size : ℤ → ℕ
  size_mono : Monotone size
  d0 : ℕ
  d0_large : 10 ≤ d0
  Hmax : ℕ
  /-- primary delays: round, vertex -/
  D : ℕ → ℕ → ℕ
  D_le : ∀ r v, D r v ≤ d0
  /-- high delays: round, vertex -/
  E : ℕ → ℕ → ℕ
  E_le : ∀ r v, E r v ≤ d0

/-- The colour metadata: primary round and score, equality case (`none`) or
separating length level, `l`, `n`, high round and high score. -/
structure Color where
  round : ℕ
  g : ℤ
  level : Option ℕ
  l : ℕ
  n : ℕ
  hround : ℕ
  g2 : ℤ

/-- A group: the colour, both winning identities, and the cohort block. -/
@[ext]
structure GroupData where
  col : Color
  z : ℕ
  a : ℕ
  block : ℕ

variable {τ : Type*} (p : PathData τ) (G : GroupData)

namespace PathData

/-- `b₂ = 100 (H_max + 1)`. -/
def b2 : ℝ := 100 * ((p.Hmax : ℝ) + 1)

/-- `b₁ = d₀^10 b₂ (H_max + 1)`. -/
def b1 : ℝ := (p.d0 : ℝ) ^ 10 * p.b2 * ((p.Hmax : ℝ) + 1)

/-- `R_l = 10 l (d₀ + 1) b₂`. -/
def R (l : ℕ) : ℝ := 10 * (l : ℝ) * ((p.d0 : ℝ) + 1) * p.b2

/-- The increment `b₁ / (2 d₀)` of the levels `T_l`. -/
def step : ℝ := p.b1 / (2 * (p.d0 : ℝ))

end PathData

/-- The frozen prefix `W`. -/
def GroupData.W : Finset ℕ :=
  match G.col.level with
  | none => Icc 1 G.z
  | some e => Icc 1 ((2 * G.block + 1) * 2 ^ e - 1)

/-- `T_l = (g-3) b₁ + l b₁ / (2 d₀)`. -/
def T (l : ℕ) : ℝ := ((G.col.g : ℝ) - 3) * p.b1 + (l : ℝ) * p.step

/-- `U = (g-2) b₁`. -/
def U : ℝ := ((G.col.g : ℝ) - 2) * p.b1

/-- The rival values together with the harmless base value. -/
def profSet (x : τ) (s : ℤ) : Finset ℝ :=
  insert (((G.col.g : ℝ) - 5) * p.b1)
    ((G.W.erase G.z).image fun w => p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x)

/-- The profile `f_x(s)`. -/
def prof (x : τ) (s : ℤ) : ℝ := (profSet p G x s).max' (insert_nonempty _ _)

/-- The clipped profile `C_l(f_x(s))`. -/
def cprof (l : ℕ) (x : τ) (s : ℤ) : ℝ := clip (T p G l) (U p G) (prof p G x s)

/-- The frozen pseudometric `d^{(l)}`: the supremum over all absolute depths. -/
def dm (l : ℕ) (x y : τ) : ℝ := ⨆ s : ℤ, |cprof p G l x s - cprof p G l y s|

/-- The currently present part of a closed ball of `d^{(l)}`. -/
def ball (l : ℕ) (r : ℝ) (v : ℕ) (s : ℤ) : Finset ℕ :=
  (Icc 1 (p.size s)).filter fun w => dm p G l (p.tag v) (p.tag w) ≤ r

/-- `v` is a central vertex assigned to the group `G` at depth `s`, that is, an
*actual use* of `G` with center `v`. -/
structure Central (s : ℤ) (v : ℕ) : Prop where
  v_mem : v ∈ Icc 1 (p.size s)
  z_mem : G.z ∈ Icc 1 (p.size s)
  a_mem : G.a ∈ Icc 1 (p.size s)
  /-- the primary winner has top score `g` ... -/
  z_score : (p.D G.col.round G.z : ℤ) - ⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ = G.col.g
  /-- ... and beats every other present vertex by at least five -/
  z_gap : ∀ w ∈ Icc 1 (p.size s), w ≠ G.z →
    (p.D G.col.round w : ℤ) - ⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ ≤ G.col.g - 5
  /-- the cohort: equality, or `z` and the list size in the two halves of a block -/
  cohort : match G.col.level with
    | none => p.size s = G.z ∧ G.block = 0
    | some e => G.z / 2 ^ e = 2 * G.block ∧ p.size s / 2 ^ e = 2 * G.block + 1
  l_pos : 1 ≤ G.col.l
  l_lt : G.col.l < p.d0
  /-- both ball cardinalities have floor logarithm `n` to base `3/2` -/
  low_ge : (3 / 2 : ℝ) ^ G.col.n ≤ ((ball p G G.col.l (p.R G.col.l) v s).card : ℝ)
  high_lt : ((ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s).card : ℝ) <
    (3 / 2 : ℝ) ^ (G.col.n + 1)
  /-- the high winner has score `g₂` and beats its rivals by at least five -/
  a_score : (p.E G.col.hround G.a : ℤ) -
    ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ = G.col.g2
  a_gap : ∀ w ∈ Icc 1 (p.size s), w ≠ G.a → (p.E G.col.hround w : ℤ) -
    ⌊dm p G (G.col.l + 1) (p.tag w) (p.tag v) / p.b2⌋ ≤ G.col.g2 - 5

/-- The pad-`h` mask of `G` at depth `s`, formula (12), with a historical witness. -/
def InMask (h : ℝ) (s : ℤ) (b : ℕ) : Prop :=
  b ∈ Icc 1 (p.size s) ∧ ∃ s0 ≤ s, ∃ v0, Central p G s0 v0 ∧
    ((G.col.g : ℝ) - 1) * p.b1 - h ≤
      p.b1 * (p.D G.col.round G.z : ℝ) - p.d s (p.tag G.z) (p.tag b) ∧
    dm p G (G.col.l + 1) (p.tag b) (p.tag v0) ≤ h ∧
    dm p G G.col.l (p.tag b) (p.tag v0) ≤ 10 * p.R G.col.l * h

/-! ### Constants -/

variable {p G}

theorem d0_pos : (10 : ℝ) ≤ p.d0 := by exact_mod_cast p.d0_large

theorem b2_ge : 100 * ((p.Hmax : ℝ) + 1) ≤ p.b2 := le_rfl

theorem b2_pos : 0 < p.b2 := by
  unfold PathData.b2
  positivity

theorem b1_ge : 1000 * ((p.Hmax : ℝ) + 1) ≤ p.b1 := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have h1 : (10 : ℝ) ≤ (p.d0 : ℝ) ^ 10 :=
    h0.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h2 : (100 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have h3 : (1000 : ℝ) ≤ (p.d0 : ℝ) ^ 10 * p.b2 := by
    have := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  unfold PathData.b1
  exact mul_le_mul_of_nonneg_right h3 (by linarith)

theorem b1_pos : 0 < p.b1 := by
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  linarith [b1_ge (p := p)]

theorem step_pos : 0 < p.step := by
  have h0 := d0_pos (p := p)
  unfold PathData.step
  exact div_pos b1_pos (by linarith)

theorem two_d0_step : 2 * (p.d0 : ℝ) * p.step = p.b1 := by
  have h0 := d0_pos (p := p)
  unfold PathData.step
  have h : 2 * (p.d0 : ℝ) ≠ 0 := (mul_pos two_pos (by linarith : (0 : ℝ) < p.d0)).ne'
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

theorem R_ge_one {l : ℕ} (hl : 1 ≤ l) : 1 ≤ p.R l := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : (1 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have h3 : (1 : ℝ) ≤ 10 * (l : ℝ) := by linarith
  have h4 : (1 : ℝ) ≤ 10 * (l : ℝ) * ((p.d0 : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le h3 (by linarith)
  exact one_le_mul_of_one_le_of_one_le h4 h2

theorem R_succ (l : ℕ) : p.R (l + 1) = p.R l + 10 * ((p.d0 : ℝ) + 1) * p.b2 := by
  unfold PathData.R
  push_cast
  ring

/-- The numerical separation `A_h < T_{l+1} - T_l - 10` of p. 44, where
`A_h = 10 R_l h + 2 R_l`. -/
theorem gap {l : ℕ} {h : ℝ} (hl : l < p.d0) (hh0 : 0 ≤ h) (hh : h ≤ p.Hmax) :
    10 * p.R l * h + 2 * p.R l + 10 < p.step := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have hb2 := b2_pos (p := p)
  have hb2' : (100 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hl' : (l : ℝ) ≤ p.d0 := by exact_mod_cast hl.le
  set X : ℝ := p.b2 * ((p.Hmax : ℝ) + 1) with hX
  have hX100 : 100 ≤ X := by
    have := mul_le_mul hb2' (by linarith : (1 : ℝ) ≤ (p.Hmax : ℝ) + 1) (by norm_num) hb2.le
    linarith
  -- upper bound for `R_l`
  have hR : p.R l ≤ 20 * (p.d0 : ℝ) ^ 2 * p.b2 := by
    have h1 : (l : ℝ) * ((p.d0 : ℝ) + 1) ≤ (p.d0 : ℝ) * (2 * (p.d0 : ℝ)) :=
      mul_le_mul hl' (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 10 * p.b2)
    calc p.R l = (l : ℝ) * ((p.d0 : ℝ) + 1) * (10 * p.b2) := by
          unfold PathData.R
          ring
      _ ≤ (p.d0 : ℝ) * (2 * (p.d0 : ℝ)) * (10 * p.b2) := h2
      _ = 20 * (p.d0 : ℝ) ^ 2 * p.b2 := by ring
  have hleft : 10 * p.R l * h + 2 * p.R l ≤ 200 * (p.d0 : ℝ) ^ 2 * X := by
    have h1 : 10 * h + 2 ≤ 10 * ((p.Hmax : ℝ) + 1) := by linarith
    have h2 : p.R l * (10 * h + 2) ≤ 20 * (p.d0 : ℝ) ^ 2 * p.b2 * (10 * ((p.Hmax : ℝ) + 1)) :=
      mul_le_mul hR h1 (by linarith) (by positivity)
    calc 10 * p.R l * h + 2 * p.R l = p.R l * (10 * h + 2) := by ring
      _ ≤ _ := h2
      _ = 200 * (p.d0 : ℝ) ^ 2 * X := by
        rw [hX]
        ring
  -- the step is `d₀^9 X / 2`
  have hstep : p.step = (p.d0 : ℝ) ^ 9 * X / 2 := by
    have hq0 : 2 * (p.d0 : ℝ) ≠ 0 := (mul_pos two_pos (by linarith : (0 : ℝ) < p.d0)).ne'
    unfold PathData.step PathData.b1
    rw [hX, div_eq_div_iff hq0 two_ne_zero]
    ring
  have hq7 : (1000 : ℝ) ≤ (p.d0 : ℝ) ^ 7 := by
    have h1 : (10 : ℝ) ^ 7 ≤ (p.d0 : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h0 7
    linarith [show (1000 : ℝ) ≤ 10 ^ 7 by norm_num]
  have hq2X : 0 < (p.d0 : ℝ) ^ 2 * X :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  have hq2 : (1 : ℝ) ≤ (p.d0 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hXq : X ≤ (p.d0 : ℝ) ^ 2 * X := le_mul_of_one_le_left (by linarith) hq2
  have hbig : 1000 * ((p.d0 : ℝ) ^ 2 * X) ≤ (p.d0 : ℝ) ^ 9 * X := by
    calc 1000 * ((p.d0 : ℝ) ^ 2 * X) ≤ (p.d0 : ℝ) ^ 7 * ((p.d0 : ℝ) ^ 2 * X) :=
          mul_le_mul_of_nonneg_right hq7 hq2X.le
      _ = (p.d0 : ℝ) ^ 9 * X := by ring
  rw [hstep]
  have hassoc : 200 * (p.d0 : ℝ) ^ 2 * X = 200 * ((p.d0 : ℝ) ^ 2 * X) := by ring
  linarith

/-! ### Levels -/

theorem T_succ (l : ℕ) : T p G (l + 1) = T p G l + p.step := by
  unfold T
  push_cast
  ring

theorem T_le_half {l : ℕ} (hl : l ≤ p.d0) :
    T p G l ≤ ((G.col.g : ℝ) - 5 / 2) * p.b1 := by
  have h1 : (l : ℝ) ≤ p.d0 := by exact_mod_cast hl
  have h2 := mul_le_mul_of_nonneg_right h1 (step_pos (p := p)).le
  have h3 := two_d0_step (p := p)
  unfold T
  nlinarith

theorem T_le_U {l : ℕ} (hl : l ≤ p.d0) : T p G l ≤ U p G := by
  have h1 := T_le_half (G := G) hl
  have h2 := b1_pos (p := p)
  unfold U
  nlinarith

theorem base_le_T (l : ℕ) : ((G.col.g : ℝ) - 3) * p.b1 ≤ T p G l := by
  have h1 : 0 ≤ (l : ℝ) * p.step := mul_nonneg (Nat.cast_nonneg _) step_pos.le
  unfold T
  linarith

/-! ### Profiles -/

theorem prof_le {x : τ} {s : ℤ} {r : ℝ} (h0 : ((G.col.g : ℝ) - 5) * p.b1 ≤ r)
    (h : ∀ w ∈ G.W, w ≠ G.z →
      p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x ≤ r) : prof p G x s ≤ r := by
  unfold prof
  refine max'_le _ _ _ ?_
  intro y hy
  rcases mem_insert.mp hy with hy | hy
  · rw [hy]
    exact h0
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)

theorem base_le_prof (x : τ) (s : ℤ) : ((G.col.g : ℝ) - 5) * p.b1 ≤ prof p G x s :=
  le_max' _ _ (mem_insert_self _ _)

theorem term_le_prof (x : τ) (s : ℤ) {w : ℕ} (hw : w ∈ G.W) (hz : w ≠ G.z) :
    p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x ≤ prof p G x s :=
  le_max' (profSet p G x s) _
    (mem_insert_of_mem (mem_image.mpr ⟨w, mem_erase.mpr ⟨hz, hw⟩, rfl⟩))

/-- Profiles are nondecreasing in depth. -/
theorem prof_mono (x : τ) {s t : ℤ} (h : s ≤ t) : prof p G x s ≤ prof p G x t :=
  prof_le (base_le_prof x t) fun w hw hz => by
    linarith [p.d_anti s t (p.tag w) x h, term_le_prof (p := p) x t hw hz]

/-- Profiles are 1-Lipschitz for the current graph distance. -/
theorem prof_lip (x y : τ) (s : ℤ) : prof p G x s ≤ prof p G y s + p.d s x y :=
  prof_le (by linarith [base_le_prof (p := p) (G := G) y s, p.d_nonneg s x y])
    fun w hw hz => by
      linarith [p.d_tri s (p.tag w) x y, term_le_prof (p := p) y s hw hz]

/-! ### The frozen pseudometrics -/

theorem dm_bdd {l : ℕ} (hl : l ≤ p.d0) (x y : τ) :
    BddAbove (Set.range fun s : ℤ => |cprof p G l x s - cprof p G l y s|) := by
  refine ⟨U p G - T p G l, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hT := T_le_U (G := G) hl
  have a1 := le_clip hT (prof p G x s)
  have a2 := clip_le (T p G l) (U p G) (prof p G x s)
  have b1 := le_clip hT (prof p G y s)
  have b2 := clip_le (T p G l) (U p G) (prof p G y s)
  exact abs_le.mpr ⟨by unfold cprof; linarith, by unfold cprof; linarith⟩

theorem le_dm {l : ℕ} (hl : l ≤ p.d0) (x y : τ) (s : ℤ) :
    |cprof p G l x s - cprof p G l y s| ≤ dm p G l x y :=
  le_ciSup (dm_bdd hl x y) s

theorem dm_le {l : ℕ} {x y : τ} {r : ℝ}
    (h : ∀ s, |cprof p G l x s - cprof p G l y s| ≤ r) : dm p G l x y ≤ r :=
  ciSup_le h

theorem dm_nonneg {l : ℕ} (hl : l ≤ p.d0) (x y : τ) : 0 ≤ dm p G l x y :=
  (abs_nonneg _).trans (le_dm hl x y 0)

theorem dm_self (l : ℕ) (x : τ) : dm p G l x x = 0 := by
  simp [dm]

theorem dm_symm (l : ℕ) (x y : τ) : dm p G l x y = dm p G l y x := by
  unfold dm
  exact iSup_congr fun s => abs_sub_comm _ _

theorem dm_tri {l : ℕ} (hl : l ≤ p.d0) (x y z : τ) :
    dm p G l x z ≤ dm p G l x y + dm p G l y z :=
  dm_le fun s => (abs_sub_le _ (cprof p G l y s) _).trans
    (add_le_add (le_dm hl x y s) (le_dm hl y z s))

/-- `d^{(l+1)} ≤ d^{(l)}`. -/
theorem dm_succ_le {l : ℕ} (hl : l + 1 ≤ p.d0) (x y : τ) :
    dm p G (l + 1) x y ≤ dm p G l x y :=
  dm_le fun s => by
    have h1 : T p G l ≤ T p G (l + 1) := by
      rw [T_succ]
      linarith [step_pos (p := p)]
    exact (clip_raise_dist h1 (T_le_U hl) _ _).trans (le_dm (by omega) x y s)

/-- If two profiles are below the clipping level at depth `s` and the graph
distance at `s` is at most `r`, their frozen distance is at most `r`: both are
clipped at every earlier depth, and the graph distance only decreases later. -/
theorem dm_le_of_low {l : ℕ} (hl : l ≤ p.d0) {x y : τ} {s : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hd : p.d s x y ≤ r) (hx : prof p G x s ≤ T p G l) (hy : prof p G y s ≤ T p G l) :
    dm p G l x y ≤ r :=
  dm_le fun t => by
    rcases le_total t s with h | h
    · have h1 := clip_eq_low (T_le_U (G := G) hl) ((prof_mono x h).trans hx)
      have h2 := clip_eq_low (T_le_U (G := G) hl) ((prof_mono y h).trans hy)
      unfold cprof
      rw [h1, h2, sub_self, abs_zero]
      exact hr
    · have h1 := p.d_anti s t x y h
      refine clip_lip hr ?_ ?_
      · linarith [prof_lip (p := p) (G := G) x y t]
      · have h2 := prof_lip (p := p) (G := G) y x t
        rw [p.d_symm t y x] at h2
        linarith

/-! ### Consequences of a marked use -/

theorem mem_of_le {s t : ℤ} (h : s ≤ t) {v : ℕ} (hv : v ∈ Icc 1 (p.size s)) :
    v ∈ Icc 1 (p.size t) := by
  rw [mem_Icc] at hv ⊢
  exact ⟨hv.1, hv.2.trans (p.size_mono h)⟩

/-- The frozen prefix consists of present vertices. -/
theorem W_subset {s : ℤ} {v : ℕ} (hc : Central p G s v) : G.W ⊆ Icc 1 (p.size s) := by
  intro w hw
  have hco := hc.cohort
  unfold GroupData.W at hw
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at hco hw
    rw [hco.1]
    exact hw
  | some e =>
    simp only [hlev] at hco hw
    rw [mem_Icc] at hw ⊢
    have h1 : (2 * G.block + 1) * 2 ^ e ≤ p.size s := by
      rw [← hco.2]
      exact Nat.div_mul_le_self _ _
    exact ⟨hw.1, by omega⟩

/-- A true rival score at a marked center is at most `(g-5) b₁`. -/
theorem prof_center {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    prof p G (p.tag v) s ≤ ((G.col.g : ℝ) - 5) * p.b1 :=
  prof_le le_rfl fun w hw hz => by
    have hb := b1_pos (p := p)
    have h1 := hc.z_gap w (W_subset hc hw) hz
    have h2 : ((p.D G.col.round w : ℤ) : ℝ) -
        (⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ : ℝ) ≤ (G.col.g : ℝ) - 5 := by exact_mod_cast h1
    have h3 : (⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ : ℝ) * p.b1 ≤ p.d s (p.tag w) (p.tag v) :=
      (le_div_iff₀ hb).mp (Int.floor_le _)
    have h4 := mul_le_mul_of_nonneg_right h2 hb.le
    push_cast at h4
    nlinarith

/-- The true winning score at a marked center exceeds `(g-1) b₁`. -/
theorem winner_center {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    ((G.col.g : ℝ) - 1) * p.b1 <
      p.b1 * (p.D G.col.round G.z : ℝ) - p.d s (p.tag G.z) (p.tag v) := by
  have hb := b1_pos (p := p)
  have h2 : ((p.D G.col.round G.z : ℤ) : ℝ) -
      (⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ : ℝ) = (G.col.g : ℝ) := by exact_mod_cast hc.z_score
  have h3 : p.d s (p.tag G.z) (p.tag v) <
      ((⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ : ℝ) + 1) * p.b1 :=
    (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  rw [← h2]
  push_cast
  nlinarith

/-- The marked primary score is nonnegative: the center is itself a competitor. -/
theorem g_nonneg {s : ℤ} {v : ℕ} (hc : Central p G s v) : 0 ≤ G.col.g := by
  by_cases h : v = G.z
  · have h1 := hc.z_score
    rw [← h, p.d_self, zero_div, Int.floor_zero, sub_zero] at h1
    rw [← h1]
    exact Int.natCast_nonneg _
  · have h1 := hc.z_gap v hc.v_mem h
    rw [p.d_self, zero_div, Int.floor_zero, sub_zero] at h1
    have h2 : (0 : ℤ) ≤ (p.D G.col.round v : ℤ) := Int.natCast_nonneg _
    omega

theorem g2_nonneg {s : ℤ} {v : ℕ} (hc : Central p G s v) : 0 ≤ G.col.g2 := by
  by_cases h : v = G.a
  · have h1 := hc.a_score
    rw [← h, dm_self, zero_div, Int.floor_zero, sub_zero] at h1
    rw [← h1]
    exact Int.natCast_nonneg _
  · have h1 := hc.a_gap v hc.v_mem h
    rw [dm_self, zero_div, Int.floor_zero, sub_zero] at h1
    have h2 : (0 : ℤ) ≤ (p.E G.col.hround v : ℤ) := Int.natCast_nonneg _
    omega

/-- The high winner is within `(d₀+1) b₂` of every center of its group. -/
theorem high_winner_near {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) < ((p.d0 : ℝ) + 1) * p.b2 := by
  have hb := b2_pos (p := p)
  have h1 := hc.a_score
  have h2 := g2_nonneg hc
  have h3 : (p.E G.col.hround G.a : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.E_le _ _
  have h4 : ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ ≤ (p.d0 : ℤ) := by omega
  have h5 : (⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ : ℝ) ≤ (p.d0 : ℝ) := by
    exact_mod_cast h4
  have h6 : dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) <
      ((⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ : ℝ) + 1) * p.b2 :=
    (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  exact h6.trans_le (mul_le_mul_of_nonneg_right (by linarith) hb.le)

/-- Two centers of one group on a path are within `2 R_l` in the low metric:
their low balls lie in one high ball that is too small to contain both disjointly. -/
theorem centers_close {s0 s : ℤ} {v0 v : ℕ} (h0 : Central p G s0 v0) (hc : Central p G s v)
    (hs : s0 ≤ s) : dm p G G.col.l (p.tag v0) (p.tag v) ≤ 2 * p.R G.col.l := by
  have hl1 : G.col.l + 1 ≤ p.d0 := hc.l_lt
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hb := b2_pos (p := p)
  have hd := d0_pos (p := p)
  have hRs := R_succ (p := p) G.col.l
  have hinc : 0 ≤ ((p.d0 : ℝ) + 1) * p.b2 := mul_nonneg (by linarith) hb.le
  -- both low balls are contained in the current high ball
  have hs0 : ball p G G.col.l (p.R G.col.l) v0 s0 ⊆
      ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_of_le hs hw1, ?_⟩
    have k1 := dm_tri (G := G) hl1 (p.tag v) (p.tag G.a) (p.tag w)
    have k2 := dm_tri (G := G) hl1 (p.tag G.a) (p.tag v0) (p.tag w)
    have k3 := high_winner_near h0
    have k4 := high_winner_near hc
    rw [dm_symm] at k4
    have k5 := dm_succ_le (G := G) hl1 (p.tag v0) (p.tag w)
    rw [hRs]
    linarith
  have hs1 : ball p G G.col.l (p.R G.col.l) v s ⊆
      ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw1, ?_⟩
    have k5 := dm_succ_le (G := G) hl1 (p.tag v) (p.tag w)
    rw [hRs]
    linarith
  -- hence they intersect
  have hne : ¬ Disjoint (ball p G G.col.l (p.R G.col.l) v0 s0)
      (ball p G G.col.l (p.R G.col.l) v s) := by
    intro hdis
    have h1 := card_le_card (union_subset hs0 hs1)
    rw [card_union_of_disjoint hdis] at h1
    have h2 : ((ball p G G.col.l (p.R G.col.l) v0 s0).card : ℝ) +
        ((ball p G G.col.l (p.R G.col.l) v s).card : ℝ) ≤
        ((ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s).card : ℝ) := by exact_mod_cast h1
    have h3 := h0.low_ge
    have h4 := hc.low_ge
    have h5 := hc.high_lt
    have h6 : (0 : ℝ) < (3 / 2 : ℝ) ^ G.col.n := by positivity
    rw [pow_succ] at h5
    linarith
  obtain ⟨w, hw0, hw1⟩ := not_disjoint_iff.mp hne
  have k0 := (mem_filter.mp hw0).2
  have k1 := (mem_filter.mp hw1).2
  rw [dm_symm] at k1
  have k2 := dm_tri (G := G) hl (p.tag v0) (p.tag w) (p.tag v)
  linarith

/-- The true rival bound of p. 44.  At an actual use, a vertex within `10 R_l h` of
a historical center has profile at most `T_l + A_h`. -/
theorem rival_bound {s0 s : ℤ} {v0 v : ℕ} (h0 : Central p G s0 v0) (hc : Central p G s v)
    (hs : s0 ≤ s) {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ p.Hmax) {b : τ}
    (hb : dm p G G.col.l b (p.tag v0) ≤ 10 * p.R G.col.l * h) :
    prof p G b s ≤ T p G G.col.l + (10 * p.R G.col.l * h + 2 * p.R G.col.l) := by
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hgap := gap (p := p) hc.l_lt hh0 hh
  have hTU := T_le_U (p := p) (G := G) (l := G.col.l + 1) hc.l_lt
  rw [T_succ] at hTU
  have h1 : dm p G G.col.l b (p.tag v) ≤ 10 * p.R G.col.l * h + 2 * p.R G.col.l :=
    (dm_tri hl b (p.tag v0) (p.tag v)).trans (add_le_add hb (centers_close h0 hc hs))
  have h2 := (le_dm (G := G) hl b (p.tag v) s).trans h1
  have h3 : cprof p G G.col.l (p.tag v) s = T p G G.col.l := by
    refine clip_eq_low (T_le_U hl) ((prof_center hc).trans ?_)
    have := base_le_T (p := p) (G := G) G.col.l
    linarith [b1_pos (p := p), mul_pos (two_pos : (0 : ℝ) < 2) (b1_pos (p := p))]
  rw [h3] at h2
  have h4 := (abs_le.mp h2).2
  refine le_of_clip_le (T := T p G G.col.l) (U := U p G) ?_ (by linarith)
  unfold cprof at h4
  linarith

/-- The bound in the form used below: strictly below `T_{l+1} - 10`. -/
theorem mask_profile {s : ℤ} {v b : ℕ} (hc : Central p G s v) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ≤ p.Hmax) (hb : InMask p G h s b) :
    prof p G (p.tag b) s < T p G (G.col.l + 1) - 10 := by
  obtain ⟨_, s0, hs0, v0, hv0, _, _, h3⟩ := hb
  have h1 := rival_bound hv0 hc hs0 hh0 hh h3
  have h2 := gap (p := p) hc.l_lt hh0 hh
  rw [T_succ]
  linarith

/-! ### Lemma 6.4 -/

/-- Inside the cohort the masks increase in depth. -/
theorem mask_mono {h : ℝ} {s t : ℤ} (hst : s ≤ t) {b : ℕ} (hb : InMask p G h s b) :
    InMask p G h t b := by
  obtain ⟨h1, s0, hs0, v0, hv0, h2, h3, h4⟩ := hb
  exact ⟨mem_of_le hst h1, s0, hs0.trans hst, v0, hv0,
    by linarith [p.d_anti s t (p.tag G.z) (p.tag b) hst], h3, h4⟩

/-- **Lemma 6.4 (1).**  At an actual use with current central vertex `v`, every
present vertex at graph distance at most `h` from `v` lies in the pad-`h` mask. -/
theorem mask_inclusion {s : ℤ} {v b : ℕ} (hc : Central p G s v) {h : ℝ} (hh1 : 1 ≤ h)
    (hh : h ≤ p.Hmax) (hb : b ∈ Icc 1 (p.size s)) (hd : p.d s (p.tag b) (p.tag v) ≤ h) :
    InMask p G h s b := by
  have hh0 : 0 ≤ h := by linarith
  have hb1 := b1_ge (p := p)
  have hv := prof_center hc
  have hbv := prof_lip (p := p) (G := G) (p.tag b) (p.tag v) s
  have hlow : ∀ l, prof p G (p.tag b) s ≤ T p G l ∧ prof p G (p.tag v) s ≤ T p G l := by
    intro l
    have h1 := base_le_T (p := p) (G := G) l
    have e : ((G.col.g : ℝ) - 5) * p.b1 = ((G.col.g : ℝ) - 3) * p.b1 - 2 * p.b1 := by ring
    constructor <;> linarith
  refine ⟨hb, s, le_rfl, v, hc, ?_, ?_, ?_⟩
  · have h1 := winner_center hc
    have h2 := p.d_tri s (p.tag G.z) (p.tag v) (p.tag b)
    rw [p.d_symm s (p.tag v) (p.tag b)] at h2
    linarith
  · exact dm_le_of_low hc.l_lt hh0 hd (hlow _).1 (hlow _).2
  · refine (dm_le_of_low hc.l_lt.le hh0 hd (hlow _).1 (hlow _).2).trans ?_
    exact le_mul_of_one_le_left hh0 (by linarith [R_ge_one (p := p) hc.l_pos])

/-- **Lemma 6.4 (2), first part.**  At an actual use every present graph neighbour of
a vertex of the pad-`h` mask belongs to the pad-`h+1` mask, if `h + 1 ≤ H_max`. -/
theorem mask_neighbor_closure {s : ℤ} {v b b' : ℕ} (hc : Central p G s v) {h : ℝ}
    (hh1 : 1 ≤ h) (hh : h + 1 ≤ p.Hmax) (hb : InMask p G h s b)
    (hb' : b' ∈ Icc 1 (p.size s)) (hd : p.d s (p.tag b) (p.tag b') ≤ 1) :
    InMask p G (h + 1) s b' := by
  have hh0 : 0 ≤ h := by linarith
  have hhH : h ≤ p.Hmax := by linarith
  have hprof := mask_profile hc hh0 hhH hb
  obtain ⟨_, s0, hs0, v0, hv0, h1, h2, h3⟩ := hb
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hl1 : G.col.l + 1 ≤ p.d0 := hc.l_lt
  have hd' : p.d s (p.tag b') (p.tag b) ≤ 1 := by
    rw [p.d_symm]
    exact hd
  have hprof' := prof_lip (p := p) (G := G) (p.tag b') (p.tag b) s
  have hR := R_ge_one (p := p) hc.l_pos
  refine ⟨hb', s0, hs0, v0, hv0, ?_, ?_, ?_⟩
  · linarith [p.d_tri s (p.tag G.z) (p.tag b) (p.tag b')]
  · have k1 : dm p G (G.col.l + 1) (p.tag b') (p.tag b) ≤ 1 :=
      dm_le_of_low hl1 zero_le_one hd' (by linarith) (by linarith)
    linarith [dm_tri (G := G) hl1 (p.tag b') (p.tag b) (p.tag v0)]
  · -- the low metric is estimated separately before and after the use
    have hTU := T_le_U (p := p) (G := G) hl
    have r1 := rival_bound hv0 hc hs0 hh0 hhH h3
    have r2 := rival_bound hv0 hc hs0 (le_refl 0) (Nat.cast_nonneg _)
      (b := p.tag v0) (by rw [dm_self]; simp)
    refine dm_le fun t => ?_
    have e : 10 * p.R G.col.l * (h + 1) = 10 * p.R G.col.l * h + 10 * p.R G.col.l := by ring
    have hRh : 0 ≤ 10 * p.R G.col.l * h := mul_nonneg (by linarith) hh0
    rcases le_total t s with ht | ht
    · -- before the use both clipped profiles are close to the lower level
      have m1 := prof_mono (p := p) (G := G) (p.tag b') ht
      have m2 := prof_mono (p := p) (G := G) (p.tag v0) ht
      have lo : clip (T p G G.col.l) (U p G) (T p G G.col.l) = T p G G.col.l :=
        clip_eq_low hTU le_rfl
      have c1 := clip_le_add (T := T p G G.col.l) (U := U p G)
        (x := prof p G (p.tag b') t) (y := T p G G.col.l)
        (r := 10 * p.R G.col.l * h + 2 * p.R G.col.l + 1) (by linarith) (by linarith)
      have c2 := clip_le_add (T := T p G G.col.l) (U := U p G)
        (x := prof p G (p.tag v0) t) (y := T p G G.col.l)
        (r := 2 * p.R G.col.l) (by linarith) (by linarith)
      rw [lo] at c1 c2
      have g1 := le_clip hTU (prof p G (p.tag b') t)
      have g2 := le_clip hTU (prof p G (p.tag v0) t)
      unfold cprof
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · -- after the use the graph distance is at most one
      have k1 := p.d_anti s t (p.tag b') (p.tag b) ht
      have k2 : |cprof p G G.col.l (p.tag b') t - cprof p G G.col.l (p.tag b) t| ≤ 1 := by
        refine clip_lip zero_le_one ?_ ?_
        · linarith [prof_lip (p := p) (G := G) (p.tag b') (p.tag b) t]
        · have k3 := prof_lip (p := p) (G := G) (p.tag b) (p.tag b') t
          rw [p.d_symm t (p.tag b) (p.tag b')] at k3
          linarith
      have k4 := (le_dm (G := G) hl (p.tag b) (p.tag v0) t).trans h3
      have k5 := abs_sub_le (cprof p G G.col.l (p.tag b') t) (cprof p G G.col.l (p.tag b) t)
        (cprof p G G.col.l (p.tag v0) t)
      linarith

/-- **Lemma 6.4 (2), second part.**  A vertex admitted to a mask has, already at that
depth, graph distance at most `(d₀+1) b₁ + h` to the primary center. -/
theorem mask_short_path {s : ℤ} {b : ℕ} {h : ℝ} (hb : InMask p G h s b) :
    p.d s (p.tag G.z) (p.tag b) ≤ ((p.d0 : ℝ) + 1) * p.b1 + h := by
  obtain ⟨_, s0, _, v0, hv0, h1, _, _⟩ := hb
  have h2 : (p.D G.col.round G.z : ℝ) ≤ p.d0 := by exact_mod_cast p.D_le _ _
  have h3 : (0 : ℝ) ≤ G.col.g := by exact_mod_cast g_nonneg hv0
  have h4 := b1_pos (p := p)
  have h5 := mul_le_mul_of_nonneg_left h2 h4.le
  have h6 := mul_nonneg h3 h4.le
  nlinarith

/-- On a path, the primary winner of the group with the earlier or equal witness
belongs to the frozen prefix of the group that is used later. -/
theorem winner_in_later_prefix {G' : GroupData} {s0 u : ℤ} {v0 v : ℕ}
    (h0 : Central p G s0 v0) (hu : Central p G' u v) (hs : s0 ≤ u)
    (hcol : G.col = G'.col) : G.z ∈ G'.W := by
  have hz := mem_Icc.mp h0.z_mem
  have hsize := p.size_mono hs
  have c0 := h0.cohort
  have cu := hu.cohort
  unfold GroupData.W
  rw [← hcol] at cu ⊢
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at c0 cu ⊢
    rw [mem_Icc]
    exact ⟨hz.1, by omega⟩
  | some e =>
    simp only [hlev] at c0 cu ⊢
    have he : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
    -- the blocks are ordered along the path
    have h1 : p.size s0 / 2 ^ e ≤ p.size u / 2 ^ e := Nat.div_le_div_right hsize
    have h2 : G.block ≤ G'.block := by omega
    have h3 : G.z / 2 ^ e < 2 * G'.block + 1 := by omega
    have h4 : G.z < (2 * G'.block + 1) * 2 ^ e := (Nat.div_lt_iff_lt_mul he).mp h3
    rw [mem_Icc]
    exact ⟨hz.1, by omega⟩

/-- Groups of the same colour with the same primary winner have the same block. -/
theorem same_block {G' : GroupData} {s0 s1 : ℤ} {v0 v1 : ℕ} (h0 : Central p G s0 v0)
    (h1 : Central p G' s1 v1) (hcol : G.col = G'.col) (hz : G.z = G'.z) :
    G.block = G'.block := by
  have c0 := h0.cohort
  have c1 := h1.cohort
  rw [← hcol, ← hz] at c1
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at c0 c1
    omega
  | some e =>
    simp only [hlev] at c0 c1
    omega

/-- Distinct high winners in the same frozen context force distant centers. -/
theorem centers_far {a' : ℕ} {s0 s1 : ℤ} {v0 v1 : ℕ} (h0 : Central p G s0 v0)
    (h1 : Central p { G with a := a' } s1 v1) (hs : s0 ≤ s1) (ha : G.a ≠ a') :
    4 * p.b2 < dm p G (G.col.l + 1) (p.tag v0) (p.tag v1) := by
  have hb := b2_pos (p := p)
  have k0 := h0.a_score
  have k1 : (p.E G.col.hround G.a : ℤ) -
      ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v1) / p.b2⌋ ≤ G.col.g2 - 5 :=
    h1.a_gap G.a (mem_of_le hs h0.a_mem) ha
  set x := dm p G (G.col.l + 1) (p.tag G.a) (p.tag v0) with hx
  set y := dm p G (G.col.l + 1) (p.tag G.a) (p.tag v1) with hy
  have k2 : ⌊x / p.b2⌋ + 5 ≤ ⌊y / p.b2⌋ := by omega
  have k3 : (⌊x / p.b2⌋ : ℝ) + 5 ≤ (⌊y / p.b2⌋ : ℝ) := by exact_mod_cast k2
  have k4 : x < ((⌊x / p.b2⌋ : ℝ) + 1) * p.b2 := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  have k5 : (⌊y / p.b2⌋ : ℝ) * p.b2 ≤ y := (le_div_iff₀ hb).mp (Int.floor_le _)
  have k6 := mul_le_mul_of_nonneg_right k3 hb.le
  have k7 := dm_tri (G := G) (l := G.col.l + 1) h0.l_lt (p.tag G.a) (p.tag v0) (p.tag v1)
  rw [← hx, ← hy] at k7
  nlinarith

/-- **Lemma 6.4 (3).**  Let `I ⊇ J` be overlapping cells at depths `sI ≤ sJ`, and let
`u ≥ sJ` be the depth of an actual use of `G'` below `J` (the certificate of the
finer endpoint).  If `G ≠ G'` have the same colour, vertices of their pad masks at `I`
and `J` are at graph distance greater than one at the finer cell `J`.  No later use
of `G` on this branch is required. -/
theorem mask_separation {G' : GroupData} (hne : G ≠ G') (hcol : G.col = G'.col)
    {sI sJ u : ℤ} (hIJ : sI ≤ sJ) (hJu : sJ ≤ u) {v : ℕ} (hu : Central p G' u v)
    {h h' : ℝ} (hh0 : 1 ≤ h) (hh : h ≤ p.Hmax) (hh0' : 1 ≤ h') (hh' : h' ≤ p.Hmax)
    {b b' : ℕ} (hb : InMask p G h sI b) (hb' : InMask p G' h' sJ b') :
    1 < p.d sJ (p.tag b) (p.tag b') := by
  by_contra hcon
  have hadjJ : p.d sJ (p.tag b) (p.tag b') ≤ 1 := not_lt.mp hcon
  -- the adjacency and the mask of `b'` persist to the certificate
  have hadj : p.d u (p.tag b) (p.tag b') ≤ 1 := (p.d_anti sJ u _ _ hJu).trans hadjJ
  have hbu' := mask_mono hJu hb'
  have hprof' := mask_profile hu (by linarith) hh' hbu'
  have hb1 := b1_ge (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  obtain ⟨_, s0, hs0, v0, hv0, w1, w2, _⟩ := hb
  by_cases hz : G.z = G'.z
  · -- the same primary winner: the whole frozen context coincides
    obtain ⟨_, s1, hs1, v1, hv1, _, w2', _⟩ := hb'
    have hblock := same_block hv0 hv1 hcol hz
    have ha : G.a ≠ G'.a := by
      intro ha
      exact hne (GroupData.ext hcol hz ha hblock)
    have hG' : G' = { G with a := G'.a } :=
      GroupData.ext hcol.symm hz.symm rfl hblock.symm
    -- metrics and profiles do not involve the high winner
    have hprofG : prof p G' = prof p G := by
      rw [hG']
      rfl
    have hTG : T p G' = T p G := by
      rw [hG']
      rfl
    have hdmG : dm p G' = dm p G := by
      rw [hG']
      rfl
    have hl : G'.col.l = G.col.l := by rw [hcol]
    have hl1 : G.col.l + 1 ≤ p.d0 := hv0.l_lt
    rw [hprofG, hTG, hl] at hprof'
    rw [hdmG, hl] at w2'
    have hfar : 4 * p.b2 < dm p G (G.col.l + 1) (p.tag v0) (p.tag v1) := by
      rcases le_total s0 s1 with hs | hs
      · have hv1' := hv1
        rw [hG'] at hv1'
        exact centers_far hv0 hv1' hs ha
      · have hG : G = { G' with a := G.a } := GroupData.ext hcol hz rfl hblock
        have hv0' := hv0
        rw [hG] at hv0'
        have k := centers_far (G := G') hv1 hv0' hs (Ne.symm ha)
        rw [hdmG, hl, dm_symm] at k
        exact k
    have hprofb := prof_lip (p := p) (G := G) (p.tag b) (p.tag b') u
    have hnear : dm p G (G.col.l + 1) (p.tag b) (p.tag b') ≤ 1 :=
      dm_le_of_low hl1 zero_le_one hadj (by linarith) (by linarith)
    have t1 := dm_tri (G := G) hl1 (p.tag v0) (p.tag b) (p.tag v1)
    have t2 := dm_tri (G := G) hl1 (p.tag b) (p.tag b') (p.tag v1)
    rw [dm_symm (G := G) (G.col.l + 1) (p.tag v0) (p.tag b)] at t1
    have hb2 := b2_ge (p := p)
    linarith
  · -- distinct primary winners: `z` is a frozen rival of `G'`
    have hW := winner_in_later_prefix hv0 hu (hs0.trans (hIJ.trans hJu)) hcol
    have k1 := term_le_prof (p := p) (G := G') (p.tag b') u hW hz
    have k2 := p.d_tri u (p.tag G.z) (p.tag b) (p.tag b')
    have k3 := p.d_anti sI u (p.tag G.z) (p.tag b) (hIJ.trans hJu)
    have k4 := T_le_half (p := p) (G := G') (l := G'.col.l + 1) hu.l_lt
    rw [← hcol] at k1 hprof' k4
    have e : ((G.col.g : ℝ) - 1) * p.b1 = ((G.col.g : ℝ) - 5 / 2) * p.b1 + 3 / 2 * p.b1 := by
      ring
    linarith

end

end TrilinearHilbert.Manuscript.Mask
