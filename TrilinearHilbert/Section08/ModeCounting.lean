/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section06.Lemma6_6
import TrilinearHilbert.Section06.Proposition6_8
import TrilinearHilbert.Section08.Lemma8_1
import TrilinearHilbert.Section08.Lemma8_3
import TrilinearHilbert.Section09.Equation29
import TrilinearHilbert.Section09.Proposition9_3_Cells

/-!
# Section 8: counting data of the modes

## Contents

1. The size of the block length (table of Section 10.3)
2. Lemma 8.1: one first-match expansion as labelled data
3. Section 8.1: the common gauge of a group
4. Sections 8.2-8.4: from the expansions of Lemma 8.1 to the mode data
5. The conditions `GData.Ok` for the mode construction of Section 8
6. Propositions 8.9 and 8.12 for the mode construction, and the core estimates of Section 9
-/

/-!
# The size of the block length (table of Section 10.3)

* `QP x f`, `PO x f` — the family `f` is at most quasipolynomial, `exp(C(1+x)^C)`, or polynomial, `C(1+x)^C`, in the budget `x`, with a constant
  that does not depend on the member of the family; they are closed under sums, products, powers with polynomial exponents, rounding, and
  the logarithm turns the first class into the second (`QP.c2`, `QP.lg`);
* `Inp.Bd c y` — the budgets of Section 8.3 are quasipolynomial in `y`, the dimension and the number of shells are polynomial;
* **`K_size`** — then the block length `K` is at most `C(1+y)^C`; also `J_size`, `Ξ_size`, `T_size`.

This is the row `K ≤ C_q(1 + k + P)^{C₅}` of the table: the exponent depends only on the exponents of the budgets.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes
open Components
open Cramer (cst)
open Quasi (qp qp_pos one_le_qp qp_mono mul_le_qp add_le_qp nat_le_qp exponent_mono)

noncomputable section

/-! ### Two classes of families -/

section Classes

variable {ι : Type*}

/-- **Quasipolynomial families.** -/
def QP (x f : ι → ℝ) : Prop := ∃ C : ℕ, ∀ i, f i ≤ qp C (x i)

/-- **Polynomial families.** -/
def PO (x f : ι → ℝ) : Prop := ∃ C : ℕ, ∀ i, f i ≤ C * (1 + x i) ^ C

variable {x f g : ι → ℝ}

theorem QP.mono (hf : QP x f) (h : ∀ i, g i ≤ f i) : QP x g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (h i).trans (hC i)⟩

theorem PO.mono (hf : PO x f) (h : ∀ i, g i ≤ f i) : PO x g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (h i).trans (hC i)⟩

theorem QP.const (hx : ∀ i, 0 ≤ x i) (a : ℝ) : QP x fun _ => a :=
  ⟨⌈a⌉₊, fun i => (Nat.le_ceil a).trans (nat_le_qp ⌈a⌉₊ (hx i))⟩

theorem PO.const (hx : ∀ i, 0 ≤ x i) (a : ℝ) : PO x fun _ => a := by
  refine ⟨⌈a⌉₊, fun i => (Nat.le_ceil a).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + x i) ^ ⌈a⌉₊ := one_le_pow₀ (by linarith [hx i])
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

theorem QP.add (hx : ∀ i, 0 ≤ x i) (hf : QP x f) (hg : QP x g) : QP x fun i => f i + g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  exact ⟨2 + C + C', fun i => add_le_qp (hx i) (hC i) (hC' i)⟩

theorem QP.mul (hx : ∀ i, 0 ≤ x i) (hf : QP x f) (hg : QP x g) (g0 : ∀ i, 0 ≤ g i) : QP x fun i => f i * g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  exact ⟨C + C', fun i => mul_le_qp (hx i) (hC i) (g0 i) (hC' i)⟩

theorem QP.max (hx : ∀ i, 0 ≤ x i) (hf : QP x f) (hg : QP x g) : QP x fun i => Max.max (f i) (g i) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  exact ⟨C + C', fun i => max_le ((hC i).trans (qp_mono (Nat.le_add_right _ _) (hx i)))
    ((hC' i).trans (qp_mono (Nat.le_add_left _ _) (hx i)))⟩

theorem PO.add (hx : ∀ i, 0 ≤ x i) (hf : PO x f) (hg : PO x g) : PO x fun i => f i + g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun i => ?_⟩
  have h1 := (hC i).trans (exponent_mono (A := C) (B := C) le_rfl (Nat.le_add_right C C') (hx i))
  have h2 := (hC' i).trans (exponent_mono (A := C') (B := C') le_rfl (Nat.le_add_left C' C) (hx i))
  rw [Nat.cast_add, add_mul]
  exact add_le_add h1 h2

theorem PO.mul (hx : ∀ i, 0 ≤ x i) (hf : PO x f) (hg : PO x g) (g0 : ∀ i, 0 ≤ g i) : PO x fun i => f i * g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C * C' + (C + C'), fun i => ?_⟩
  have h0 : (0 : ℝ) ≤ C * (1 + x i) ^ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hx i]) _)
  have h1 := mul_le_mul (hC i) (hC' i) (g0 i) h0
  refine h1.trans ?_
  have e : (C : ℝ) * (1 + x i) ^ C * (C' * (1 + x i) ^ C') = ((C * C' : ℕ) : ℝ) * (1 + x i) ^ (C + C') := by
    rw [Nat.cast_mul, pow_add]
    ring
  rw [e]
  exact exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) (hx i)

/-- A polynomial family is quasipolynomial. -/
theorem PO.qp (hf : PO x f) : QP x f := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun i => (hC i).trans ?_⟩
  unfold Quasi.qp
  linarith [Real.add_one_le_exp ((C : ℝ) * (1 + x i) ^ C)]

/-- **Powers with polynomial exponents.** -/
theorem QP.pow (hx : ∀ i, 0 ≤ x i) (hf : QP x f) (f0 : ∀ i, 0 ≤ f i) {n : ι → ℕ} (hn : PO x fun i => (n i : ℝ)) :
    QP x fun i => f i ^ n i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hn
  exact ⟨C' * C + (C' + C), fun i => Catalog.pow_le_qp' (hx i) (f0 i) (hC i) (hC' i)⟩

/-- A fixed power. -/
theorem QP.sq (hx : ∀ i, 0 ≤ x i) (hf : QP x f) (f0 : ∀ i, 0 ≤ f i) (n : ℕ) : QP x fun i => f i ^ n :=
  QP.pow hx hf f0 (n := fun _ => n) (PO.const hx (n : ℝ))

theorem QP.ceil (hx : ∀ i, 0 ≤ x i) (hf : QP x f) : QP x fun i => ((⌈f i⌉₊ : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  refine QP.mono (QP.add hx (⟨C, fun i => le_rfl⟩ : QP x fun i => Quasi.qp C (x i)) (QP.const hx 1)) fun i => ?_
  have h1 : ((⌈f i⌉₊ : ℕ) : ℝ) ≤ (⌈Quasi.qp C (x i)⌉₊ : ℝ) := Nat.cast_le.2 (Nat.ceil_mono (hC i))
  exact h1.trans (Nat.ceil_lt_add_one (qp_pos C (x i)).le).le

theorem PO.ceil (hx : ∀ i, 0 ≤ x i) (hf : PO x f) : PO x fun i => ((⌈f i⌉₊ : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  refine PO.mono (PO.add hx (⟨C, fun i => le_rfl⟩ : PO x fun i => (C : ℝ) * (1 + x i) ^ C) (PO.const hx 1)) fun i => ?_
  have h1 : ((⌈f i⌉₊ : ℕ) : ℝ) ≤ (⌈(C : ℝ) * (1 + x i) ^ C⌉₊ : ℝ) := Nat.cast_le.2 (Nat.ceil_mono (hC i))
  exact h1.trans (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hx i]) _))).le

/-- **The logarithm of a quasipolynomial family is polynomial.** -/
theorem QP.lg (hf : QP x f) (f0 : ∀ i, 0 < f i) : PO x fun i => Real.log (f i) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun i => ?_⟩
  have h1 := Real.log_le_log (f0 i) (hC i)
  unfold Quasi.qp at h1
  rwa [Real.log_exp] at h1

/-- **The binary logarithm of a quasipolynomial family is polynomial.** -/
theorem QP.c2 (hx : ∀ i, 0 ≤ x i) (hf : QP x f) : PO x fun i => ((Core.c2 (f i) : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  have h0 : PO x fun i => 2 * ((C : ℝ) * (1 + x i) ^ C) :=
    PO.mul hx (PO.const hx 2) ⟨C, fun i => le_rfl⟩ fun i => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hx i]) _)
  refine PO.mono (PO.ceil hx h0) fun i => Nat.cast_le.2 ?_
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (C : ℝ) * (1 + x i) ^ C := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hx i]) _)
  show Core.c2 (f i) ≤ ⌈2 * ((C : ℝ) * (1 + x i) ^ C)⌉₊
  rw [← ht]
  refine Nat.clog_le_of_le_pow (Nat.ceil_le.2 ?_)
  have h1 : f i ≤ Real.exp t := by
    rw [ht]
    exact hC i
  have h2 : Real.exp t ≤ (2 : ℝ) ^ (2 * t) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 2 * t)
    linarith
  have h5 : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ ((⌈2 * t⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h5
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact h1.trans (h2.trans h5)

/-! ### Natural numbers -/

variable {m n : ι → ℕ}

theorem QP.nadd (hx : ∀ i, 0 ≤ x i) (hm : QP x fun i => (m i : ℝ)) (hn : QP x fun i => (n i : ℝ)) :
    QP x fun i => ((m i + n i : ℕ) : ℝ) :=
  QP.mono (QP.add hx hm hn) fun i => (Nat.cast_add (m i) (n i)).le

theorem QP.nmul (hx : ∀ i, 0 ≤ x i) (hm : QP x fun i => (m i : ℝ)) (hn : QP x fun i => (n i : ℝ)) :
    QP x fun i => ((m i * n i : ℕ) : ℝ) :=
  QP.mono (QP.mul hx hm hn fun _ => Nat.cast_nonneg _) fun i => (Nat.cast_mul (m i) (n i)).le

theorem QP.npow (hx : ∀ i, 0 ≤ x i) (hm : QP x fun i => (m i : ℝ)) (hn : PO x fun i => (n i : ℝ)) :
    QP x fun i => ((m i ^ n i : ℕ) : ℝ) :=
  QP.mono (QP.pow hx hm (fun _ => Nat.cast_nonneg _) hn) fun i => (Nat.cast_pow (m i) (n i)).le

theorem PO.nadd (hx : ∀ i, 0 ≤ x i) (hm : PO x fun i => (m i : ℝ)) (hn : PO x fun i => (n i : ℝ)) :
    PO x fun i => ((m i + n i : ℕ) : ℝ) :=
  PO.mono (PO.add hx hm hn) fun i => (Nat.cast_add (m i) (n i)).le

theorem QP.nat (hx : ∀ i, 0 ≤ x i) (k : ℕ) : QP x fun _ => (k : ℝ) := QP.const hx k

theorem PO.nat (hx : ∀ i, 0 ≤ x i) (k : ℕ) : PO x fun _ => (k : ℝ) := PO.const hx k

end Classes

/-! ### The Cramer constants -/

/-- A bound for all Cramer constants up to the dimension `m`. -/
def cG (m H : ℕ) : ℕ := H ^ m * (H ^ m * ((m + 1) ^ m * ((m + 1) * (H ^ m * H ^ m)) ^ m))

theorem cst_cG {e m H : ℕ} (he : e ≤ m) (hH : 1 ≤ H) : cst e H ≤ cG m H := by
  have h1 : H ^ e ≤ H ^ m := Nat.pow_le_pow_right hH he
  have h2 : e.factorial ≤ (m + 1) ^ m := by
    have g1 : e.factorial ≤ m.factorial := Nat.factorial_le he
    have g2 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    exact g1.trans (g2.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))
  have h3 : (e + 1) * (H ^ e * H ^ e) ≤ (m + 1) * (H ^ m * H ^ m) := Nat.mul_le_mul (Nat.succ_le_succ he) (Nat.mul_le_mul h1 h1)
  have h4 : 1 ≤ (m + 1) * (H ^ m * H ^ m) :=
    Nat.mul_pos (Nat.succ_pos m) (Nat.mul_pos (Nat.pow_pos hH) (Nat.pow_pos hH))
  have h5 : ((e + 1) * (H ^ e * H ^ e)) ^ e ≤ ((m + 1) * (H ^ m * H ^ m)) ^ m :=
    (Nat.pow_le_pow_left h3 e).trans (Nat.pow_le_pow_right h4 he)
  unfold cst cG
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h5))

theorem cst_sum (m : ℕ) {H : ℕ} (hH : 1 ≤ H) : ∑ e ∈ range (m + 1), cst e H ≤ (m + 1) * cG m H := by
  have h1 := sum_le_card_nsmul (range (m + 1)) (fun e => cst e H) (cG m H) fun e he =>
    cst_cG (Nat.lt_succ_iff.1 (mem_range.1 he)) hH
  rwa [card_range, smul_eq_mul] at h1

theorem cG_qp {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {m H : ι → ℕ} (hm : PO x fun i => (m i : ℝ))
    (hH : QP x fun i => (H i : ℝ)) : QP x fun i => ((cG (m i) (H i) : ℕ) : ℝ) := by
  have h1 : QP x fun i => ((H i ^ m i : ℕ) : ℝ) := QP.npow hx hH hm
  have h2 : QP x fun i => ((m i + 1 : ℕ) : ℝ) := (PO.nadd hx hm (PO.nat hx 1)).qp
  have h3 : QP x fun i => (((m i + 1) ^ m i : ℕ) : ℝ) := QP.npow hx h2 hm
  have h4 : QP x fun i => (((m i + 1) * (H i ^ m i * H i ^ m i) : ℕ) : ℝ) := QP.nmul hx h2 (QP.nmul hx h1 h1)
  have h5 : QP x fun i => ((((m i + 1) * (H i ^ m i * H i ^ m i)) ^ m i : ℕ) : ℝ) := QP.npow hx h4 hm
  exact QP.nmul hx h1 (QP.nmul hx h1 (QP.nmul hx h3 h5))

theorem cst_sum_qp {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {m H : ι → ℕ} (hm : PO x fun i => (m i : ℝ))
    (hH : QP x fun i => (H i : ℝ)) (H1 : ∀ i, 1 ≤ H i) : QP x fun i => ((∑ e ∈ range (m i + 1), cst e (H i) : ℕ) : ℝ) := by
  have h2 : QP x fun i => ((m i + 1 : ℕ) : ℝ) := (PO.nadd hx hm (PO.nat hx 1)).qp
  exact QP.mono (QP.nmul hx h2 (cG_qp hx hm hH)) fun i => Nat.cast_le.2 (cst_sum (m i) (H1 i))

/-! ### The parameters of Section 8.3 -/

/-- The inverse of a minimum. -/
theorem inv_min_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / min a b ≤ 1 / a + 1 / b := by
  have h1 : 0 < 1 / a := one_div_pos.2 ha
  have h2 : 0 < 1 / b := one_div_pos.2 hb
  rcases min_choice a b with h | h
  · rw [h]
    linarith
  · rw [h]
    linarith

/-- **The budgets are quasipolynomial in `y`.** -/
structure Inp.Bd (p : Inp) (c : ℕ) (y : ℝ) : Prop where
  D : (p.D : ℝ) ≤ qp c y
  dm : (p.dm : ℝ) ≤ c * (1 + y) ^ c
  I₀ : (p.I₀ : ℝ) ≤ c * (1 + y) ^ c
  M : p.M ≤ qp c y
  W : p.W ≤ qp c y
  Cf : p.Cf ≤ qp c y
  Λ : p.Λ ≤ qp c y
  cr : p.cr ≤ qp c y
  e₀ : 1 / p.e₀ ≤ qp c y
  U₀ : p.U₀ ≤ qp c y
  κ₀ : 1 / p.κ₀ ≤ qp c y

section Param

variable {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ι → Inp} (O : ∀ i, (p i).Ok) {c : ℕ} (B : ∀ i, (p i).Bd c (x i))

include hx O B

theorem pr_size : QP x fun i => 1 / (p i).pr := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hCf : QP x fun i => (p i).Cf := ⟨c, fun i => (B i).Cf⟩
  have he : QP x fun i => 1 / (p i).e₀ := ⟨c, fun i => (B i).e₀⟩
  have Cf0 : ∀ i, 0 ≤ (p i).Cf := fun i => by linarith [(O i).Cf1]
  have h1 : QP x fun i => (p i).Cf ^ 2 * (p i).D := QP.mul hx (QP.sq hx hCf Cf0 2) hD fun _ => Nat.cast_nonneg _
  have h2 : QP x fun i => 3 * ((p i).Cf ^ 2 * (p i).D) + 1 :=
    QP.add hx (QP.mul hx (QP.const hx 3) h1 fun i => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (QP.const hx 1)
  have h3 : QP x fun i => (3 * ((p i).Cf ^ 2 * (p i).D) + 1) * (1 / (p i).e₀) :=
    QP.mul hx h2 he fun i => (one_div_pos.2 (O i).e0).le
  refine QP.mono (QP.add hx (QP.const hx 1) h3) fun i => ?_
  have e0 := (O i).e0
  have hA : 0 ≤ (p i).Cf ^ 2 * (p i).D := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨A, hAe⟩ : ∃ A : ℝ, A = 3 * ((p i).Cf ^ 2 * (p i).D) + 1 := ⟨_, rfl⟩
  have hA1 : 0 < A := by linarith
  unfold Inp.pr
  rw [← hAe]
  refine (inv_min_le one_pos (div_pos (by linarith) hA1)).trans ?_
  rw [one_div_one, one_div_div]
  refine add_le_add le_rfl ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hA1.le e0 (by linarith)

theorem U_size : QP x fun i => (p i).U := by
  have h1 : QP x fun i => (p i).U₀ := ⟨c, fun i => (B i).U₀⟩
  have h2 : QP x fun i => max (max 1 (p i).U₀) (1 / (p i).pr) := QP.max hx (QP.max hx (QP.const hx 1) h1) (pr_size hx O B)
  exact h2

theorem ε_size : QP x fun i => 1 / (p i).ε := by
  refine QP.mono (QP.mul hx (QP.const hx (2 * Real.pi)) (pr_size hx O B) fun i => (one_div_pos.2 (Inp.pr0 (O i))).le) fun i => le_of_eq ?_
  unfold Inp.ε
  rw [one_div_div, mul_one_div]

theorem n₀_size : PO x fun i => ((p i).n₀ : ℝ) := by
  have hCf : QP x fun i => (p i).Cf := ⟨c, fun i => (B i).Cf⟩
  have h1 : QP x fun i => 2 * (p i).Cf / (p i).pr := by
    refine QP.mono (QP.mul hx (QP.mul hx (QP.const hx 2) hCf fun i => by linarith [(O i).Cf1]) (pr_size hx O B)
      fun i => (one_div_pos.2 (Inp.pr0 (O i))).le) fun i => le_of_eq ?_
    rw [mul_one_div]
  exact QP.c2 hx h1

theorem κ_size : QP x fun i => 1 / (p i).κ := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hW : QP x fun i => (p i).W := ⟨c, fun i => (B i).W⟩
  have hk : QP x fun i => 1 / (p i).κ₀ := ⟨c, fun i => (B i).κ₀⟩
  have h1 : QP x fun i => ((p i).D : ℝ) * ((p i).D * (p i).W) + 1 :=
    QP.add hx (QP.mul hx hD (QP.mul hx hD hW fun i => (O i).W0) fun i => mul_nonneg (Nat.cast_nonneg _) (O i).W0) (QP.const hx 1)
  refine QP.mono (QP.add hx hk h1) fun i => ?_
  have h2 : 0 ≤ ((p i).D : ℝ) * ((p i).D * (p i).W) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (O i).W0)
  unfold Inp.κ
  refine (inv_min_le (O i).κ0 (one_div_pos.2 (by linarith))).trans (le_of_eq ?_)
  rw [one_div_one_div]

theorem n₁_size : PO x fun i => ((p i).n₁ : ℝ) := by
  have hCf : QP x fun i => (p i).Cf := ⟨c, fun i => (B i).Cf⟩
  have h1 : QP x fun i => 2 * (p i).Cf / (p i).κ := by
    refine QP.mono (QP.mul hx (QP.mul hx (QP.const hx 2) hCf fun i => by linarith [(O i).Cf1]) (κ_size hx O B)
      fun i => (one_div_pos.2 (Inp.κ_pos (O i))).le) fun i => le_of_eq ?_
    rw [mul_one_div]
  exact QP.c2 hx h1

/-- **The frequency threshold** is quasipolynomial. -/
theorem Ξ_size : QP x fun i => (p i).Ξ := by
  have hCf : QP x fun i => (p i).Cf := ⟨c, fun i => (B i).Cf⟩
  have hcr : QP x fun i => (p i).cr := ⟨c, fun i => (B i).cr⟩
  have hU := U_size hx O B
  have U0 : ∀ i, 0 ≤ (p i).U := fun i => by linarith [Inp.U1 (p := p i)]
  have hI : PO x fun i => ((p i).I₀ : ℝ) := ⟨c, fun i => (B i).I₀⟩
  have h1 : QP x fun i => 16 * (p i).cr * (p i).U := QP.mul hx (QP.mul hx (QP.const hx 16) hcr fun i => (O i).cr0) hU U0
  have h2 : QP x fun i => 40 * (p i).U := QP.mul hx (QP.const hx 40) hU U0
  have h3 : QP x fun i => 12 * (2 : ℝ) ^ (p i).I₀ :=
    QP.mul hx (QP.const hx 12) (QP.pow hx (QP.const hx 2) (fun _ => zero_le_two) hI) fun _ => pow_nonneg zero_le_two _
  have h4 : QP x fun i => 4 * (p i).Cf / (p i).κ := by
    refine QP.mono (QP.mul hx (QP.mul hx (QP.const hx 4) hCf fun i => by linarith [(O i).Cf1]) (κ_size hx O B)
      fun i => (one_div_pos.2 (Inp.κ_pos (O i))).le) fun i => le_of_eq ?_
    rw [mul_one_div]
  have h5 : QP x fun i => 1 + 16 * (p i).cr * (p i).U + 40 * (p i).U + 12 * (2 : ℝ) ^ (p i).I₀ + 4 * (p i).Cf / (p i).κ :=
    QP.add hx (QP.add hx (QP.add hx (QP.add hx (QP.const hx 1) h1) h2) h3) h4
  exact h5

theorem C_size : QP x fun i => ((p i).C : ℝ) := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hd : PO x fun i => ((p i).dm : ℝ) := ⟨c, fun i => (B i).dm⟩
  have h1 : QP x fun i => ((∑ e ∈ range ((p i).dm + 1), cst e (p i).D + (p i).dm + 1 : ℕ) : ℝ) :=
    QP.nadd hx (QP.nadd hx (cst_sum_qp hx hd hD fun i => (O i).D1) hd.qp) (QP.nat hx 1)
  exact h1

/-- The loss of heights at a change of rank is polynomial. -/
theorem R_size : PO x fun i => ((p i).R : ℝ) := by
  have h1 : PO x fun i => ((Nat.clog 2 (p i).C : ℕ) : ℝ) := by
    refine PO.mono (QP.c2 hx (C_size hx O B)) fun i => le_of_eq ?_
    unfold c2
    rw [Nat.ceil_natCast]
  have h2 : PO x fun i => ((Nat.clog 2 (p i).C + 11 : ℕ) : ℝ) := PO.nadd hx h1 (PO.nat hx 11)
  exact h2

theorem lgM_size : PO x fun i => Real.log (p i).M :=
  QP.lg (⟨c, fun i => (B i).M⟩ : QP x fun i => (p i).M) fun i => by linarith [(O i).M1]

/-- **The number of heights is polynomial.** -/
theorem J_size : PO x fun i => ((p i).J : ℝ) := by
  have hd : PO x fun i => ((p i).dm : ℝ) := ⟨c, fun i => (B i).dm⟩
  have hM := lgM_size hx O B
  have M0 : ∀ i, 0 ≤ Real.log (p i).M := fun i => Real.log_nonneg (O i).M1
  have hb : 0 < Real.log (11 / 10) := Real.log_pos (by norm_num)
  have h1 : PO x fun i => ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := by
    refine PO.mono (PO.mul hx (PO.const hx (1 / Real.log (11 / 10))) hM M0) fun i => (Int.floor_le _).trans (le_of_eq ?_)
    unfold Real.logb
    rw [one_div_mul_eq_div]
  have h2 : PO x fun i => harm ⌊(p i).M⌋₊ :=
    PO.mono (PO.add hx (PO.const hx 1) hM) fun i => harmonic_le_one_add_log (p i).M (O i).M1
  have h3 : PO x fun i => (p i).Ah := by
    have g1 : PO x fun i => 2 * ((p i).dm : ℝ) + 1 :=
      PO.add hx (PO.mul hx (PO.const hx 2) hd fun _ => Nat.cast_nonneg _) (PO.const hx 1)
    have g2 : PO x fun i => ((p i).R : ℝ) * (2 * ((p i).dm : ℝ) + 1) :=
      PO.mul hx (R_size hx O B) g1 fun i => by linarith [(Nat.cast_nonneg (p i).dm : (0 : ℝ) ≤ (p i).dm)]
    exact g2
  have A0 : ∀ i, 0 ≤ (p i).Ah := fun i => by
    unfold Inp.Ah
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg (p i).dm : (0 : ℝ) ≤ (p i).dm)])
  have L0 : ∀ i, (0 : ℝ) ≤ ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := fun i => by
    have g1 : 0 ≤ ⌊Real.logb (11 / 10) (p i).M⌋ := Int.floor_nonneg.2 (Real.logb_nonneg (by norm_num) (O i).M1)
    exact Int.cast_nonneg g1
  have h4 : PO x fun i => 10 * (((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) + 1) :=
    PO.mul hx (PO.const hx 10) (PO.add hx h1 (PO.const hx 1)) fun i => by linarith [L0 i]
  have h5 : PO x fun i => (1 / 10 : ℝ)⁻¹ * (p i).Ah * harm ⌊(p i).M⌋₊ :=
    PO.mul hx (PO.mul hx (PO.const hx _) h3 A0) h2 fun _ => harm_nonneg _
  have h50 : ∀ i, 0 ≤ (1 / 10 : ℝ)⁻¹ * (p i).Ah * harm ⌊(p i).M⌋₊ := fun i =>
    mul_nonneg (mul_nonneg (by norm_num) (A0 i)) (harm_nonneg _)
  have h6 : PO x fun i => 8192 * (2 * (10 * (((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) + 1) +
      (1 / 10 : ℝ)⁻¹ * (p i).Ah * harm ⌊(p i).M⌋₊)) :=
    PO.mul hx (PO.const hx 8192) (PO.mul hx (PO.const hx 2) (PO.add hx h4 h5) fun i => by linarith [L0 i, h50 i])
      fun i => by linarith [L0 i, h50 i]
  have h7 : PO x fun i => 2 * (10 * (((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) + 1) +
      (1 / 10 : ℝ)⁻¹ * (p i).Ah * harm ⌊(p i).M⌋₊) / (1 / 8192) := by
    refine PO.mono h6 fun i => le_of_eq ?_
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have h8 : PO x fun i => ((⌈2 * (10 * (((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) + 1) +
      (1 / 10 : ℝ)⁻¹ * (p i).Ah * harm ⌊(p i).M⌋₊) / (1 / 8192)⌉₊ + 2 ^ 15 : ℕ) : ℝ) :=
    PO.nadd hx (PO.ceil hx h7) (PO.nat hx (2 ^ 15))
  exact h8

theorem A₀_size : QP x fun i => ((p i).A₀ : ℝ) := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hd : PO x fun i => ((p i).dm : ℝ) := ⟨c, fun i => (B i).dm⟩
  have hcr : QP x fun i => (p i).cr := ⟨c, fun i => (B i).cr⟩
  have hC := C_size hx O B
  have h1 : QP x fun i => ((2 * 6 ^ (p i).R * ((p i).dm * ((p i).C ^ 3 * (p i).D)) : ℕ) : ℝ) :=
    QP.nmul hx (QP.nmul hx (QP.nat hx 2) (QP.npow hx (QP.nat hx 6) (R_size hx O B)))
      (QP.nmul hx hd.qp (QP.nmul hx (QP.npow hx hC (PO.nat hx 3)) hD))
  have h2 : QP x fun i => (((p i).D * 2 ^ (p i).n₁ : ℕ) : ℝ) := QP.nmul hx hD (QP.npow hx (QP.nat hx 2) (n₁_size hx O B))
  have g1 : QP x fun i => ((p i).D : ℝ) * 2 ^ (p i).n₀ :=
    QP.mul hx hD (QP.pow hx (QP.const hx 2) (fun _ => zero_le_two) (n₀_size hx O B)) fun _ => pow_nonneg zero_le_two _
  have g10 : ∀ i, 0 ≤ ((p i).D : ℝ) * 2 ^ (p i).n₀ := fun i => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have D0 : ∀ i, (0 : ℝ) ≤ (p i).D := fun i => Nat.cast_nonneg _
  have g2 : QP x fun i => 17 * (((p i).D : ℝ) * 2 ^ (p i).n₀ + (p i).D + 1) :=
    QP.mul hx (QP.const hx 17) (QP.add hx (QP.add hx g1 hD) (QP.const hx 1)) fun i => by linarith [g10 i, D0 i]
  have g3 : QP x fun i => 6 ^ 8 * (288 + 4 * (p i).cr) :=
    QP.mul hx (QP.const hx (6 ^ 8)) (QP.add hx (QP.const hx 288) (QP.mul hx (QP.const hx 4) hcr fun i => (O i).cr0))
      fun i => by linarith [(O i).cr0]
  have h3 : QP x fun i => 6 ^ 8 * (288 + 4 * (p i).cr) * (17 * (((p i).D : ℝ) * 2 ^ (p i).n₀ + (p i).D + 1)) :=
    QP.mul hx g3 g2 fun i => by linarith [g10 i, D0 i]
  have h4 : QP x fun i => ((6 + 2 * 6 ^ (p i).R * ((p i).dm * ((p i).C ^ 3 * (p i).D)) + (p i).D * 2 ^ (p i).n₁ +
      ⌈6 ^ 8 * (288 + 4 * (p i).cr) * (17 * (((p i).D : ℝ) * 2 ^ (p i).n₀ + (p i).D + 1))⌉₊ : ℕ) : ℝ) :=
    QP.nadd hx (QP.nadd hx (QP.nadd hx (QP.nat hx 6) h1) h2) (QP.ceil hx h3)
  exact h4

/-- **The rational height** is quasipolynomial. -/
theorem H_size : QP x fun i => ((p i).H : ℝ) := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hJ := J_size hx O B
  have h1 : QP x fun i => (((p i).D * 6 ^ ((p i).J + 2) : ℕ) : ℝ) :=
    QP.nmul hx hD (QP.npow hx (QP.nat hx 6) (PO.nadd hx hJ (PO.nat hx 2)))
  have h2 : QP x fun i => (((p i).D * ((p i).D * (p i).A₀ ^ ((p i).J + 1)) : ℕ) : ℝ) :=
    QP.nmul hx hD (QP.nmul hx hD (QP.npow hx (A₀_size hx O B) (PO.nadd hx hJ (PO.nat hx 1))))
  have h3 : QP x fun i => (((p i).D * 6 ^ ((p i).J + 2) + (p i).D * ((p i).D * (p i).A₀ ^ ((p i).J + 1)) : ℕ) : ℝ) :=
    QP.nadd hx h1 h2
  exact h3

/-- **The gap factor** is quasipolynomial. -/
theorem T_size : QP x fun i => (p i).T := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hd : PO x fun i => ((p i).dm : ℝ) := ⟨c, fun i => (B i).dm⟩
  have H1' : ∀ i, 1 ≤ (p i).H := fun i => by
    have h1 := (Inp.box_H (O i) (h := 16) (by omega) (by have := Inp.J_big (p := p i); omega)).1
    have h2 : 0 < 6 ^ (16 - 10) * 36 := by positivity
    omega
  have h1 : QP x fun i => ((p i).dm : ℝ) * ((∑ e ∈ range ((p i).dm + 1), cst e (p i).H : ℕ) : ℝ) :=
    QP.mul hx hd.qp (cst_sum_qp hx hd (H_size hx O B) H1') fun _ => Nat.cast_nonneg _
  have h2 : QP x fun i => ((p i).D : ℝ) * (p i).Ξ := QP.mul hx hD (Ξ_size hx O B) fun i => by linarith [Inp.Ξ1 (O i)]
  have h3 : QP x fun i => 8000 * (p i).U :=
    QP.mul hx (QP.const hx 8000) (U_size hx O B) fun i => by linarith [Inp.U1 (p := p i)]
  have h4 : QP x fun i => ((p i).dm : ℝ) * ((∑ e ∈ range ((p i).dm + 1), cst e (p i).H : ℕ) : ℝ) + 1 + ((p i).D : ℝ) * (p i).Ξ +
      1 / (p i).ε + 8000 * (p i).U :=
    QP.add hx (QP.add hx (QP.add hx (QP.add hx h1 (QP.const hx 1)) h2) (ε_size hx O B)) h3
  exact h4

theorem fz_size : QP x fun i => (p i).fz := by
  have hD : QP x fun i => ((p i).D : ℝ) := ⟨c, fun i => (B i).D⟩
  have hΞ := Ξ_size hx O B
  have Ξ0 : ∀ i, 0 ≤ (p i).Ξ := fun i => by linarith [Inp.Ξ1 (O i)]
  have DΞ0 : ∀ i, 0 ≤ ((p i).D : ℝ) * (p i).Ξ := fun i => mul_nonneg (Nat.cast_nonneg _) (Ξ0 i)
  have h1 : QP x fun i => ((p i).D : ℝ) * (p i).Ξ + (p i).Ξ / 8 :=
    QP.add hx (QP.mul hx hD hΞ Ξ0) (QP.mono hΞ fun i => by linarith [Ξ0 i])
  have h2 : QP x fun i => 2 * Real.pi * (((p i).D : ℝ) * (p i).Ξ + (p i).Ξ / 8) :=
    QP.mul hx (QP.const hx (2 * Real.pi)) h1 fun i => by linarith [Ξ0 i, DΞ0 i]
  have hp : QP x fun i => 2 * (1 / (p i).pr) :=
    QP.mul hx (QP.const hx 2) (pr_size hx O B) fun i => (one_div_pos.2 (Inp.pr0 (O i))).le
  have p0 : ∀ i, 0 ≤ 2 * (1 / (p i).pr) := fun i => mul_nonneg zero_le_two (one_div_pos.2 (Inp.pr0 (O i))).le
  refine QP.mono (QP.mul hx h2 hp p0) fun i => le_of_eq ?_
  unfold Inp.fz
  rw [div_div_eq_mul_div, mul_one_div, mul_div_assoc]

/-- **The block length is polynomial** in the budget. -/
theorem K_fam : PO x fun i => ((p i).K : ℝ) := by
  have hΛ : QP x fun i => (p i).Λ := ⟨c, fun i => (B i).Λ⟩
  have T0 : ∀ i, 0 ≤ (p i).T := fun i => by linarith [(Inp.T_facts (O i)).2.1]
  have h1 : QP x fun i => (p i).T ^ 3 + (p i).fz + 4 * (p i).Λ + 2 :=
    QP.add hx (QP.add hx (QP.add hx (QP.sq hx (T_size hx O B) T0 3) (fz_size hx O B))
      (QP.mul hx (QP.const hx 4) hΛ fun i => (O i).Λ0)) (QP.const hx 2)
  exact QP.c2 hx h1

end Param

/-- **The row `K` of the table in Section 10.3**: the block length is at most `C(1+y)^C`, where `C` depends only on the exponent of the budgets. -/
theorem K_size (c : ℕ) : ∃ C : ℕ, ∀ (p : Inp) (y : ℝ), p.Ok → 0 ≤ y → p.Bd c y → (p.K : ℝ) ≤ C * (1 + y) ^ C := by
  obtain ⟨C, hC⟩ := K_fam (ι := {q : Inp × ℝ // q.1.Ok ∧ 0 ≤ q.2 ∧ q.1.Bd c q.2}) (x := fun q => q.1.2) (p := fun q => q.1.1)
    (fun q => q.2.2.1) (fun q => q.2.1) (c := c) fun q => q.2.2.2
  exact ⟨C, fun p y O hy B => hC ⟨(p, y), O, hy, B⟩⟩

end

end TrilinearHilbert.Manuscript.Core

/-!
# Lemma 8.1: one first-match expansion as labelled data

* `gau_ζ_meas`, `gau_χ_meas` — the cutoff and the branch phase of a role are measurable;
* `FExp`, `FExp.Ok` — the modes of one primary at its first match: their number, the coefficients, **one** slope, the offsets, with the bounds of
  Lemma 8.1, equation (21), and the error of the expansion in terms of the augmented atoms (20);
* **`fexp_ex`** — such an expansion exists for every column of a normalized tag close to the primary centre of the group.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open TagPath (Close Tag)
open Cramer (BH VH)
open Chart Freq
open Quasi (qp)
open Separate (OfTag cq)
open scoped Classical Real

noncomputable section

/-! ### Measurability -/

section Meas

variable {d : ℕ} (𝒢 : Gau d) (j : Fin 4)

theorem gau_ζ_meas : Measurable (𝒢.ζ j) := by
  have h : Measurable fun y : ℝ => ∏ i, ct 𝒢.δ (Int.fract (𝒢.z.θ i * y - 𝒢.ρ j i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      ct_cont.measurable.comp (measurable_fract.comp ((measurable_const.mul measurable_id).sub measurable_const))
  exact h

theorem gau_χ_meas : Measurable (𝒢.χ j) := by
  have hd : ∀ i, Measurable fun y : ℝ => gaugeD 𝒢.z (𝒢.ρ j) y i := fun i =>
    measurable_const.add (measurable_fract.comp ((measurable_const.mul measurable_id).sub measurable_const))
  have hp : Measurable fun y : ℝ => gaugeP 𝒢.z (𝒢.ρ j) y := by
    unfold gaugeP qf
    refine (measurable_const.mul (measurable_id.pow_const 2)).add ?_
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun k _ =>
      (measurable_const.mul measurable_id).mul (measurable_const.mul (hd k))
  exact measurable_const.mul hp

theorem gau_ζ_one (y : ℝ) : |𝒢.ζ j y| ≤ 1 := zt_abs _ _

end Meas

/-! ### The expansion -/

/-- **The modes of one primary at its first match.** -/
structure FExp where
  n : ℕ
  am : Fin n → ℂ
  slope : ℝ
  off : Fin n → ℝ

/-- **The conclusions of Lemma 8.1** for the column `φ` on the interval `[y₀, y₀ + r]`, with the cutoff `ζ` and the phase `χ` of the group;
`D` bounds the counts, the coefficients, the slope and the heights in (21). -/
structure FExp.Ok (𝔢 : FExp) {m d : ℕ} (φ : ℝ → ℂ) (ζ χ : ℝ → ℝ) (θv : Fin m → ℝ) (ϑ : Fin d → ℝ) (y₀ r : ℝ) (D : ℕ) (ε : ℝ) : Prop where
  cnt : 𝔢.n ≤ D
  mass : ∑ k, ‖𝔢.am k‖ ≤ D
  slo : |𝔢.slope| * r ^ 2 ≤ D
  dif : ∀ k k', ∃ a : (Fin m → ℚ) × (Fin d → ℚ), VH D (Stab.joint (Fin m) (Fin d) a) ∧
    𝔢.off k - 𝔢.off k' = Tiny.ev (Sum.elim θv ϑ) (Stab.joint (Fin m) (Fin d) a)
  err : ∀ x, y₀ ≤ x → x ≤ y₀ + r →
    ‖∑ k, 𝔢.am k * atom ζ χ 𝔢.slope (𝔢.off k) x - ((ζ x ^ 2 : ℝ) : ℂ) * φ x‖ ≤ ε

/-- The budget of one expansion. -/
def fD (X T Q n : ℕ) : ℕ := ((2 * X + 1) * X) ^ n + X + 2 * T + Q * (2 * X ^ 2)

/-- **Lemma 8.1, labelled.**  `a` is a column with the normalized tag `v` in the role `j`, and `v` is close to the primary centre of the group on
intervals of length `r`. -/
theorem fexp_ex {g : ℕ} (hg : 5 ≤ g) (c₁ : ℕ) : ∃ K : ℕ, ∀ {m d : ℕ} {a : Atom (Fin m)} {v : Tag (Fin m)} (𝒢 : Gau d) {X₀ : ℝ} (_ : 𝒢.Ok X₀)
    (j : Fin 4) {H H₀ T : ℕ} {r ε y : ℝ}, Cx g H a → OfTag j v a → 𝒢.c j = cq j → (d : ℝ) ≤ Real.log H →
    (∀ i i', BH H (𝒢.c j * 𝒢.z.C i i')) → (4 * ctA 𝒢.δ) ^ d ≤ H → 0 < r → Close r v 𝒢.z H₀ → H₀ ≤ T →
    |((𝒢.c j : ℚ) : ℝ)| * H₀ ≤ T → 1 ≤ T → (T : ℝ) ≤ qp c₁ y → 0 < ε → 0 ≤ y →
    Real.log (transH (m + d) ((4 * H * H) ^ ((m + d) * (m + d))) (4 * H * H)) ≤ y → 1 / ε ≤ qp c₁ y → ∀ {X : ℕ}, qp K y ≤ X → ∀ y₀ : ℝ,
    ∃ 𝔢 : FExp, 𝔢.Ok a.eval (𝒢.ζ j) (𝒢.χ j) v.θ 𝒢.ϑ y₀ r (fD X T 𝒢.Q0 (m + d)) ε := by
  obtain ⟨K, hK⟩ := lemma_8_1 hg c₁
  refine ⟨K, ?_⟩
  intro m d a v 𝒢 X₀ hG j H H₀ T r ε y ha hv hc hdim hC hA hr hcl hHT hcT hT1 hTq hε hy hlog hεq X hX y₀
  have hcard : Fintype.card (Fin m ⊕ Fin d) = m + d := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcard2 : Fintype.card ((Fin m ⊕ Fin d) × (Fin m ⊕ Fin d)) = (m + d) * (m + d) := by rw [Fintype.card_prod, hcard]
  have a1 : a.lam = ((𝒢.c j : ℚ) : ℝ) * v.lam := by
    rw [hc]
    exact hv.lam
  have a2 : a.C = 𝒢.c j • v.C := by
    rw [hc]
    exact hv.C
  obtain ⟨S, am, Λ, Γ, s1, s2, s3, s4, s5⟩ := hK (z := 𝒢.z) (ρ := 𝒢.ρ j) ha a1 a2 hv.θ hG.δ0 hG.δ1 (hG.ρ01 j)
    (by rw [Fintype.card_fin]; exact hdim) hC (by rw [Fintype.card_fin]; exact hA) hr hcl hHT hcT hT1 hTq hε hy
    (by rw [hcard, hcard2]; exact hlog) hεq hX y₀
  rw [hcard] at s2
  -- the offsets
  obtain ⟨o, ho⟩ : ∃ o : (Fin m ⊕ Fin d → ℚ) → ℝ, o = fun σ => Γ + ∑ i, (σ i : ℝ) * jth v 𝒢.z i := ⟨_, rfl⟩
  have b1 : ((2 * X + 1) * X) ^ (m + d) ≤ fD X T 𝒢.Q0 (m + d) := by
    unfold fD
    omega
  have b2 : X ≤ fD X T 𝒢.Q0 (m + d) := by
    unfold fD
    omega
  have b3 : 2 * T ≤ fD X T 𝒢.Q0 (m + d) := by
    unfold fD
    omega
  have b4 : 𝒢.Q0 * (2 * X ^ 2) ≤ fD X T 𝒢.Q0 (m + d) := Nat.le_add_left _ _
  -- sums over the labels
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : (Fin m ⊕ Fin d → ℚ) → M),
      ∑ k : Fin S.card, f (S.equivFin.symm k).1 = ∑ σ ∈ S, f σ := by
    intro M _ f
    rw [S.equivFin.symm.sum_comp fun s : S => f s.1]
    exact sum_coe_sort S f
  refine ⟨⟨S.card, fun k => am (S.equivFin.symm k).1, 2 * Λ, fun k => o (S.equivFin.symm k).1⟩, ?_, ?_, ?_, fun k k' => ?_, fun x hx1 hx2 => ?_⟩
  · exact s2.trans b1
  · have h1 : ∑ k : Fin S.card, ‖am (S.equivFin.symm k).1‖ = ∑ σ ∈ S, ‖am σ‖ := hsum fun σ => ‖am σ‖
    have h2 : (X : ℝ) ≤ (fD X T 𝒢.Q0 (m + d) : ℝ) := by exact_mod_cast b2
    exact h1.le.trans (s3.trans h2)
  · have h2 : ((2 * T : ℕ) : ℝ) ≤ (fD X T 𝒢.Q0 (m + d) : ℝ) := by exact_mod_cast b3
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    show |2 * Λ| * r ^ 2 ≤ _
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_assoc]
    exact (mul_le_mul_of_nonneg_left s4 zero_le_two).trans h2
  · obtain ⟨b, c1, c2⟩ := freq_diff (v := v) (z := 𝒢.z) (ϑ := 𝒢.ϑ) hG.Q1 hG.hϑ (s1 _ (S.equivFin.symm k).2) (s1 _ (S.equivFin.symm k').2) Γ
    have hb : Stab.joint (Fin m) (Fin d) (fun i => b (Sum.inl i), fun i => b (Sum.inr i)) = b := by
      funext i
      rcases i with i | i <;> rfl
    refine ⟨(fun i => b (Sum.inl i), fun i => b (Sum.inr i)), ?_, ?_⟩
    · rw [hb]
      exact fun i => (c1 i).mono b4
    · rw [hb]
      show o (S.equivFin.symm k).1 - o (S.equivFin.symm k').1 = ∑ i, (b i : ℝ) * Sum.elim v.θ 𝒢.ϑ i
      rw [ho]
      exact c2
  · have h1 := mode_err (gau_ζ_one 𝒢 j) S (am := am) (o := o) (Λ := Λ) (φ := a.eval x) (χ := 𝒢.χ j) (x := x) (ε := ε) (by
      rw [ho]
      exact s5 x hx1 hx2)
    have h2 : ∑ k : Fin S.card, am (S.equivFin.symm k).1 * atom (𝒢.ζ j) (𝒢.χ j) (2 * Λ) (o (S.equivFin.symm k).1) x =
        ∑ σ ∈ S, am σ * atom (𝒢.ζ j) (𝒢.χ j) (2 * Λ) (o σ) x := hsum fun σ => am σ * atom (𝒢.ζ j) (𝒢.χ j) (2 * Λ) (o σ) x
    show ‖∑ k : Fin S.card, am (S.equivFin.symm k).1 * atom (𝒢.ζ j) (𝒢.χ j) (2 * Λ) (o (S.equivFin.symm k).1) x -
      ((𝒢.ζ j x ^ 2 : ℝ) : ℂ) * a.eval x‖ ≤ ε
    rw [h2]
    exact h1

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Section 8.1: the common gauge of a group

* `dlt κ d = 1/(8(d+1)κ)` — the width of the branch cutoffs in dimension `d` for the accuracy `κ`; the paper takes `log κ` to be a power of the
  accuracy logarithm, so that the cutoffs are rarely different from one;
* **`gau_ex`** — for a primary centre `z` with rational entries of height `H` and any four offsets there is a gauge `Gau` with centre `z`, the
  coefficients `(-1, 3, -3, 1)`, the width `dlt κ d` and a common denominator `Q₀ ≤ H^{d²}`; it satisfies `Gau.Ok (3H)`;
* `shell_fam`, **`fouK_size`**, **`cutK_size`** — the Fourier masses of the cutoffs and of the multiplier are quasipolynomial when the dimension
  is polynomial and the height is quasipolynomial.  These are the conditions `fC`, `cC` of the mode construction.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes Freq Chart
open TagPath (Tag)
open Cramer (BH VH clear_denoms)
open Separate (cq cq_vals)
open scoped Classical

noncomputable section

/-- The width of the branch cutoffs in the dimension `d`; `κ ≥ 1` is the accuracy, a quasipolynomial quantity. -/
def dlt (κ : ℝ) (d : ℕ) : ℝ := 1 / (8 * ((d : ℝ) + 1) * κ)

theorem dlt_ok {κ : ℝ} (hκ : 1 ≤ κ) (d : ℕ) : 0 < dlt κ d ∧ dlt κ d ≤ 1 / 4 ∧ dlt κ d ≤ 1 ∧ 8 * dlt κ d * d ≤ 1 / κ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ0 : 0 < κ := by linarith
  have h0 : (0 : ℝ) < 8 * ((d : ℝ) + 1) := by linarith
  have h1 : (0 : ℝ) < 8 * ((d : ℝ) + 1) * κ := mul_pos h0 hκ0
  have h8 : 8 * ((d : ℝ) + 1) ≤ 8 * ((d : ℝ) + 1) * κ := le_mul_of_one_le_right h0.le hκ
  have h2 : dlt κ d ≤ 1 / 4 := by
    unfold dlt
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨one_div_pos.2 h1, h2, by linarith, ?_⟩
  unfold dlt
  have e : 8 * (1 / (8 * ((d : ℝ) + 1) * κ)) * d = 8 * d / (8 * ((d : ℝ) + 1) * κ) := by ring
  have e2 : 1 / κ = 8 * ((d : ℝ) + 1) / (8 * ((d : ℝ) + 1) * κ) := by
    rw [div_mul_eq_div_div, div_self h0.ne']
  rw [e, e2]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

theorem dlt_one {κ : ℝ} (hκ : 1 ≤ κ) (d : ℕ) : 8 * dlt κ d * d ≤ 1 :=
  (dlt_ok hκ d).2.2.2.trans ((div_le_one (by linarith)).2 hκ)

/-- The coefficients of the progression cancel the constant, linear and quadratic terms. -/
theorem cq_mom : Mom cq := by
  obtain ⟨h0, h1, h2, h3⟩ := cq_vals
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1, h2, h3]
    norm_num
  · rw [h1, h2, h3]
    norm_num
  · rw [h1, h2, h3]
    norm_num

/-- The coefficients are integers of size at most `3`. -/
theorem cq_int (j : Fin 4) : ∃ m : ℤ, ((cq j : ℚ) : ℝ) = m ∧ |((cq j : ℚ) : ℝ)| ≤ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := cq_vals
  fin_cases j
  · refine ⟨-1, ?_, ?_⟩
    · show ((cq 0 : ℚ) : ℝ) = _
      rw [h0]
      norm_num
    · show |((cq 0 : ℚ) : ℝ)| ≤ 3
      rw [h0]
      norm_num
  · refine ⟨3, ?_, ?_⟩
    · show ((cq 1 : ℚ) : ℝ) = _
      rw [h1]
      norm_num
    · show |((cq 1 : ℚ) : ℝ)| ≤ 3
      rw [h1]
      norm_num
  · refine ⟨-3, ?_, ?_⟩
    · show ((cq 2 : ℚ) : ℝ) = _
      rw [h2]
      norm_num
    · show |((cq 2 : ℚ) : ℝ)| ≤ 3
      rw [h2]
      norm_num
  · refine ⟨1, ?_, ?_⟩
    · show ((cq 3 : ℚ) : ℝ) = _
      rw [h3]
      norm_num
    · show |((cq 3 : ℚ) : ℝ)| ≤ 3
      rw [h3]
      norm_num

/-- **The gauge of a primary centre.** -/
theorem gau_ex {κ : ℝ} (hκ : 1 ≤ κ) {d : ℕ} (z : Tag (Fin d)) {H : ℕ} (hC : ∀ i i', BH H (z.C i i')) (ρ : Fin 4 → Fin d → ℝ)
    (hρ : ∀ j i, 0 ≤ ρ j i ∧ ρ j i ≤ 1) : ∃ 𝒢 : Gau d, 𝒢.z = z ∧ 𝒢.ρ = ρ ∧ 𝒢.c = cq ∧ 𝒢.δ = dlt κ d ∧ 𝒢.Q0 ≤ H ^ (d * d) ∧
      𝒢.Ok (3 * H) := by
  obtain ⟨Q, m, q1, q2, q3, _⟩ := clear_denoms (I := Fin d × Fin d) (H := H) (v := fun q => z.C q.1 q.2) fun q => hC q.1 q.2
  rw [Fintype.card_prod, Fintype.card_fin] at q2
  have hQ : (Q : ℝ) ≠ 0 := (Nat.cast_pos.2 q1).ne'
  obtain ⟨d0, _, d1, _⟩ := dlt_ok hκ d
  refine ⟨⟨z, fun i => z.θ i / Q, Q, dlt κ d, cq, ρ⟩, rfl, rfl, rfl, rfl, q2, ?_⟩
  exact
    { mom := cq_mom
      δ0 := d0
      δ1 := d1
      ρ01 := hρ
      hϑ := fun i => by
        show z.θ i = Q * (z.θ i / Q)
        exact (mul_div_cancel₀ _ hQ).symm
      Q1 := q1
      X0 := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      C1 := fun j i i' => by
        obtain ⟨_, _, h1⟩ := cq_int j
        have h2 : |((z.C i i' : ℚ) : ℝ)| ≤ H := bh_abs (hC i i')
        show |((cq j : ℚ) : ℝ) * ((z.C i i' : ℚ) : ℝ)| ≤ 3 * H
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      C2 := fun j i i' => by
        obtain ⟨k, h1, _⟩ := cq_int j
        have h2 : (Q : ℚ) * z.C i i' = (m (i, i') : ℚ) := q3 (i, i')
        have h3 : (Q : ℝ) * ((z.C i i' : ℚ) : ℝ) = (m (i, i') : ℝ) := by
          have g1 : (((Q : ℚ) * z.C i i' : ℚ) : ℝ) = (((m (i, i') : ℤ) : ℚ) : ℝ) := by rw [h2]
          rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at g1
          exact g1
        refine ⟨k * m (i, i'), ?_⟩
        show (Q : ℝ) * (((cq j : ℚ) : ℝ) * ((z.C i i' : ℚ) : ℝ)) = _
        rw [Int.cast_mul, ← h3, ← h1]
        ring }

/-! ### The sizes of the Fourier masses -/

section Sizes

variable {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)

include hx

theorem gB_fam (g : ℕ) {A : ι → ℝ} {n : ι → ℕ} (hA : QP x A) (A0 : ∀ i, 0 ≤ A i) (hn : PO x fun i => (n i : ℝ)) :
    QP x fun i => gB g (A i) (n i) := by
  have h1 : PO x fun i => ((n i + 1 : ℕ) : ℝ) := PO.nadd hx hn (PO.nat hx 1)
  have h2 : PO x fun i => ((g * (n i + 1) : ℕ) : ℝ) :=
    PO.mono (PO.mul hx (PO.nat hx g) h1 fun _ => Nat.cast_nonneg _) fun i => (Nat.cast_mul g (n i + 1)).le
  have h3 : QP x fun i => A i * ((n i : ℝ) + 1) :=
    QP.mul hx hA (PO.add hx hn (PO.const hx 1)).qp fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one
  exact QP.pow hx h3 (fun i => mul_nonneg (A0 i) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) h2

theorem shell_fam (g q : ℕ) {A : ι → ℝ} {D : ι → ℕ} (hA : QP x A) (A0 : ∀ i, 0 ≤ A i) (hD : PO x fun i => (D i : ℝ)) :
    QP x fun i => shellK g (A i) (D i) q := by
  have h1 : PO x fun i => ((D i + 1 : ℕ) : ℝ) := PO.nadd hx hD (PO.nat hx 1)
  have h2 : PO x fun i => ((D i + 1 + q : ℕ) : ℝ) := PO.nadd hx h1 (PO.nat hx q)
  have g0 : ∀ i, 0 ≤ gB g (A i) (D i + 1 + q) := fun i => gB_nonneg (A0 i) _
  have g1 : ∀ i, 0 ≤ gB g (A i) 0 := fun i => gB_nonneg (A0 i) _
  have h3 : QP x fun i => gB g (A i) (D i + 1 + q) * (2 : ℝ) ^ (D i + 1 + q) :=
    QP.mul hx (gB_fam hx g hA A0 h2) (QP.pow hx (QP.const hx 2) (fun _ => zero_le_two) h2) fun _ => pow_nonneg zero_le_two _
  have h4 : QP x fun i => gB g (A i) 0 + gB g (A i) (D i + 1 + q) * (2 : ℝ) ^ (D i + 1 + q) :=
    QP.add hx (gB_fam hx g (n := fun _ => 0) hA A0 (PO.nat hx 0)) h3
  exact QP.mul hx (QP.pow hx (QP.const hx 5) (fun _ => by norm_num) h1) h4 fun i =>
    add_nonneg (g1 i) (mul_nonneg (g0 i) (pow_nonneg zero_le_two _))

/-- The Gevrey constant of one cutoff is quasipolynomial. -/
theorem ctA_fam {e : ι → ℝ} (h : QP x fun i => 1 / e i) (h0 : ∀ i, 0 < e i) : QP x fun i => ctA (e i) := by
  have p0 : ∀ i, 0 ≤ 1 / e i := fun i => (one_div_pos.2 (h0 i)).le
  have h1 : QP x fun i => 3000 * (1 / e i) := QP.mul hx (QP.const hx 3000) h p0
  have h10 : ∀ i, 0 ≤ 3000 * (1 / e i) := fun i => mul_nonneg (by norm_num) (p0 i)
  exact QP.mul hx (QP.mul hx (QP.const hx 4) h1 h10) h1 h10

variable {d : ι → ℕ} (hd : PO x fun i => (d i : ℝ)) {κ : ι → ℝ} (hκ : QP x κ) (hκ1 : ∀ i, 1 ≤ κ i)

include hd

include hκ hκ1 in
theorem dlt_fam : QP x fun i => 1 / dlt (κ i) (d i) := by
  have h1 : PO x fun i => 8 * ((d i : ℝ) + 1) :=
    PO.mul hx (PO.const hx 8) (PO.add hx hd (PO.const hx 1)) fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one
  refine QP.mono (QP.mul hx h1.qp hκ fun i => zero_le_one.trans (hκ1 i)) fun i => le_of_eq ?_
  unfold dlt
  rw [one_div_one_div]

/-- The powers of the constant of the cutoff. -/
theorem cta_pow {e : ι → ℝ} (h : QP x fun i => 1 / e i) (h0 : ∀ i, 0 < e i) (h1 : ∀ i, e i ≤ 1) :
    QP x (fun i => (4 * ctA (e i)) ^ d i) ∧ ∀ i, 0 ≤ (4 * ctA (e i)) ^ d i := by
  have c0 : ∀ i, 0 ≤ ctA (e i) := fun i => by linarith [one_le_ctA (h0 i) (h1 i)]
  have g1 : QP x fun i => 4 * ctA (e i) := QP.mul hx (QP.const hx 4) (ctA_fam hx h h0) c0
  exact ⟨QP.pow hx g1 (fun i => mul_nonneg (by norm_num) (c0 i)) hd, fun i => pow_nonneg (mul_nonneg (by norm_num) (c0 i)) _⟩

include hκ hκ1 in
/-- **The Fourier mass of the squares of the cutoffs.** -/
theorem cutK_size (g : ℕ) : QP x fun i => 2 * cutK g (dlt (κ i) (d i)) (d i) := by
  obtain ⟨h1, h2⟩ := cta_pow hx hd (dlt_fam hx hd hκ hκ1) (fun i => (dlt_ok (hκ1 i) (d i)).1) fun i => (dlt_ok (hκ1 i) (d i)).2.2.1
  have h3 : QP x fun i => 4 * (4 * ctA (dlt (κ i) (d i))) ^ d i := QP.mul hx (QP.const hx 4) h1 h2
  have h4 : QP x fun i => 4 * (4 * ctA (dlt (κ i) (d i))) ^ d i * (4 * ctA (dlt (κ i) (d i))) ^ d i := QP.mul hx h3 h1 h2
  have h40 : ∀ i, 0 ≤ 4 * (4 * ctA (dlt (κ i) (d i))) ^ d i * (4 * ctA (dlt (κ i) (d i))) ^ d i := fun i =>
    mul_nonneg (mul_nonneg (by norm_num) (h2 i)) (h2 i)
  have h5 : QP x fun i => shellK g (4 * (4 * ctA (dlt (κ i) (d i))) ^ d i * (4 * ctA (dlt (κ i) (d i))) ^ d i) (d i) 2 :=
    shell_fam hx g 2 h4 h40 hd
  exact QP.mul hx (QP.const hx 2) h5 fun i => cutK_nonneg g (dlt_ok (hκ1 i) (d i)).1 (dlt_ok (hκ1 i) (d i)).2.2.1 (d i)

include hκ hκ1 in
/-- **The Fourier masses of the cutoffs and of the progression multiplier.** -/
theorem fouK_size (g : ℕ) {H Q : ι → ℕ} (hH : QP x fun i => (H i : ℝ)) (hQ : QP x fun i => (Q i : ℝ)) :
    QP x fun i => fouK g (dlt (κ i) (d i)) (3 * H i) (d i) (Q i) := by
  have e0 : ∀ i, 0 < dlt (κ i) (d i) := fun i => (dlt_ok (hκ1 i) (d i)).1
  have e1 : ∀ i, dlt (κ i) (d i) ≤ 1 := fun i => (dlt_ok (hκ1 i) (d i)).2.2.1
  obtain ⟨h1, h2⟩ := cta_pow hx hd (dlt_fam hx hd hκ hκ1) e0 e1
  -- the half width
  have f0 : ∀ i, 0 < dlt (κ i) (d i) / 2 := fun i => half_pos (e0 i)
  have f1 : ∀ i, dlt (κ i) (d i) / 2 ≤ 1 := fun i => by linarith [e1 i, e0 i]
  have hf : QP x fun i => 1 / (dlt (κ i) (d i) / 2) := by
    refine QP.mono (QP.mul hx (QP.const hx 2) (dlt_fam hx hd hκ hκ1) fun i => (one_div_pos.2 (e0 i)).le) fun i => le_of_eq ?_
    rw [one_div_div, mul_one_div]
  obtain ⟨h3, h4⟩ := cta_pow hx hd hf f0 f1
  have Q0 : ∀ i, (0 : ℝ) ≤ 4 * Q i := fun i => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hQ4 : QP x fun i => 4 * (Q i : ℝ) := QP.mul hx (QP.const hx 4) hQ fun _ => Nat.cast_nonneg _
  have h5 : QP x fun i => (4 * ctA (dlt (κ i) (d i) / 2)) ^ d i * (4 * (Q i : ℝ)) := QP.mul hx h3 hQ4 Q0
  have h50 : ∀ i, 0 ≤ (4 * ctA (dlt (κ i) (d i) / 2)) ^ d i * (4 * (Q i : ℝ)) := fun i => mul_nonneg (h4 i) (Q0 i)
  have h6 : QP x fun i => fA (dlt (κ i) (d i)) (d i) (Q i) :=
    QP.sq hx (QP.mul hx (QP.const hx 4) h5 h50) (fun i => mul_nonneg (by norm_num) (h50 i)) 4
  have h60 : ∀ i, 0 ≤ fA (dlt (κ i) (d i)) (d i) (Q i) := fun i => pow_nonneg (mul_nonneg (by norm_num) (h50 i)) 4
  -- the multiplier
  have d0 : ∀ i, (0 : ℝ) ≤ (d i : ℝ) ^ 2 := fun i => sq_nonneg _
  have hd2 : QP x fun i => 192 * (d i : ℝ) ^ 2 := QP.mul hx (QP.const hx 192) (QP.sq hx hd.qp (fun _ => Nat.cast_nonneg _) 2) d0
  have H0 : ∀ i, (0 : ℝ) ≤ 3 * H i := fun i => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h7 : QP x fun i => 192 * (d i : ℝ) ^ 2 * (3 * H i) * Q i :=
    QP.mul hx (QP.mul hx hd2 (QP.mul hx (QP.const hx 3) hH fun _ => Nat.cast_nonneg _) H0) hQ fun _ => Nat.cast_nonneg _
  have h70 : ∀ i, (0 : ℝ) ≤ 192 * (d i : ℝ) ^ 2 * (3 * H i) * Q i := fun i =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (d0 i)) (H0 i)) (Nat.cast_nonneg _)
  have h8 : QP x fun i => 7 * (1 + 192 * (d i : ℝ) ^ 2 * (3 * H i) * Q i) :=
    QP.mul hx (QP.const hx 7) (QP.add hx (QP.const hx 1) h7) fun i => by linarith [h70 i]
  have h80 : ∀ i, (0 : ℝ) ≤ 7 * (1 + 192 * (d i : ℝ) ^ 2 * (3 * H i) * Q i) := fun i => by linarith [h70 i]
  have h9 : QP x fun i => 4 * fA (dlt (κ i) (d i)) (d i) (Q i) * (7 * (1 + 192 * (d i : ℝ) ^ 2 * (3 * H i) * Q i)) :=
    QP.mul hx (QP.mul hx (QP.const hx 4) h6 h60) h8 h80
  have h9' : QP x fun i => mA (dlt (κ i) (d i)) (3 * H i) (d i) (Q i) := h9
  have h90 : ∀ i, 0 ≤ mA (dlt (κ i) (d i)) (3 * H i) (d i) (Q i) := fun i => mul_nonneg (mul_nonneg (by norm_num) (h60 i)) (h80 i)
  have hdd : PO x fun i => ((d i + d i : ℕ) : ℝ) := PO.nadd hx hd hd
  have k1 := shell_fam hx g 2 h1 h2 hd
  have k2 := shell_fam hx g 2 h9' h90 hdd
  have k3 : QP x fun i => 2 * shellK g ((4 * ctA (dlt (κ i) (d i))) ^ d i) (d i) 2 +
      2 * shellK g (mA (dlt (κ i) (d i)) (3 * H i) (d i) (Q i)) (d i + d i) 2 :=
    QP.add hx (QP.mul hx (QP.const hx 2) k1 fun i => shellK_nonneg (h2 i) _ _)
      (QP.mul hx (QP.const hx 2) k2 fun i => shellK_nonneg (h90 i) _ _)
  exact k3

end Sizes

end

end TrilinearHilbert.Manuscript.Core

/-!
# Sections 8.2-8.4: from the expansions of Lemma 8.1 to the mode data

* `stdS`, `stdB` — the schedule of Figure 1: block `i` freezes at `iK`, uses the pre-cells of depth `(i+2)K`, contains the actual
  depths `[(i+4)K, (i+5)K)` and has the CURRENT scale `(i+5)K`; `stdB_ok`;
* `Cat`, `Cat.Ok` — the permanent labels of the modes of one role and one group, with their frequencies, primaries and first
  matches, and the properties given by Lemma 8.1: one quadratic coefficient for each primary, equation (21), the slope bound at the
  first match, and the counts;
* `Cat.md` — the mode data `MData` for the parameters of `Section09/Proposition9_3_Cells.lean`; a primary is exceptional at a block when (23) fails;
* **`Cat.exc_card`** (Lemma 8.2), **`Cat.height`** (Lemma 8.3) and **`Cat.chain`** — the hypotheses `ChainPar` of Proposition 8.9;
* `cut_mono`, **`Cat.mana`** — the hypotheses `MAna` of Lemma 8.7;
* **`Cat.gap`**, `Cat.exh` — equation (23) for the frequency tests.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-! ### The schedule -/

/-- **The schedule of Figure 1**, shifted by four block lengths. -/
def stdS (K : ℕ) : Sched where
  ub := fun i => i * K
  vb := fun i => (i + 2) * K
  tb := fun i => (i + 5) * K
  ubvb := fun _ => Nat.mul_le_mul_right K (by omega)
  vbtb := fun _ => Nat.mul_le_mul_right K (by omega)
  ub_mono := fun _ _ h => Nat.mul_le_mul_right K h
  vb_mono := fun _ _ h => Nat.mul_le_mul_right K (by omega)
  tb_mono := fun _ _ h => Nat.mul_le_mul_right K (by omega)
  class_sep := fun _ _ _ _ => Nat.mul_le_mul_right K (by omega)

/-- The block of an actual depth. -/
def stdB (K s : ℕ) : ℕ := s / K - 4

theorem std_mul {K s : ℕ} (hK : 1 ≤ K) (h : 4 * K ≤ s) : 4 ≤ s / K ∧ s / K * K ≤ s ∧ s < s / K * K + K := by
  have h1 : 4 ≤ s / K := (Nat.le_div_iff_mul_le hK).2 h
  have h2 := Nat.div_add_mod s K
  have h3 := Nat.mod_lt s hK
  have h4 : K * (s / K) = s / K * K := Nat.mul_comm _ _
  refine ⟨h1, ?_, ?_⟩ <;> omega

/-- **The actual depths and their blocks.** -/
theorem stdB_ok {K nB : ℕ} (hK : 1 ≤ K) {S : Finset ℕ} (h1 : ∀ s ∈ S, 4 * K ≤ s) (h2 : ∀ s ∈ S, s < (nB + 4) * K) :
    BkOk (stdS K) (stdB K) S nB where
  lt := fun s hs => by
    have h3 : s / K < nB + 4 := (Nat.div_lt_iff_lt_mul hK).2 (h2 s hs)
    have h4 := (std_mul hK (h1 s hs)).1
    show s / K - 4 < nB
    omega
  lo := fun s hs => by
    obtain ⟨h4, h5, _⟩ := std_mul hK (h1 s hs)
    show (s / K - 4 + 2) * K ≤ s
    exact (Nat.mul_le_mul_right K (by omega : s / K - 4 + 2 ≤ s / K)).trans h5
  hi := fun s hs => by
    obtain ⟨h4, _, h6⟩ := std_mul hK (h1 s hs)
    show s ≤ (s / K - 4 + 5) * K
    have h7 : s / K - 4 + 5 = s / K + 1 := by omega
    rw [h7, Nat.add_mul, Nat.one_mul]
    exact h6.le
  mono := fun s _ s' _ h => Nat.sub_le_sub_right (Nat.div_le_div_right h) 4

/-- The actual depths are at least `K` below the pre-cells. -/
theorem stdB_lag {K s : ℕ} (hK : 1 ≤ K) (h : 4 * K ≤ s) : (stdS K).vb (stdB K s) + K ≤ s := by
  obtain ⟨h4, h5, _⟩ := std_mul hK h
  show (s / K - 4 + 2) * K + K ≤ s
  have h7 : (s / K - 4 + 2) * K + K = (s / K - 4 + 3) * K := by ring
  rw [h7]
  exact (Nat.mul_le_mul_right K (by omega : s / K - 4 + 3 ≤ s / K)).trans h5

theorem scale_eq (w : ℝ) (h : ℕ) : Tiny.scale w (h : ℤ) = gs w h := by
  unfold Tiny.scale gs
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-! ### The labels of the modes -/

/-- **The permanent mode labels of one role and one group.**  `av s c` are the modes whose first match is at the cell `(s, c)` or
above it; `pv q` is the horizontal vector of the vertex of the primary `q`. -/
structure Cat (d' : ℕ) (Prim : Type*) (l w : ℝ) (d : ℕ) where
  prim : Fin d' → Prim
  slope : Fin d' → ℝ
  offset : Fin d' → ℝ
  av : ℕ → ℤ → Finset (Fin d')
  av_mono : ∀ x s t, s ≤ t → av s (gi l w s x) ⊆ av t (gi l w t x)
  pd : Prim → ℕ
  pv : ∀ q, Fin (pd q) → ℝ

variable {d' : ℕ} {Prim : Type*} {l w : ℝ} {d : ℕ}

/-- **The conclusions of Lemma 8.1 for the labels**, with the budgets `p`; `ϑ = θ_z / Q₀`. -/
structure Cat.Ok (𝔠 : Cat d' Prim l w d) (p : Inp) (ϑ : Fin d → ℝ) : Prop where
  dim : ∀ q, 𝔠.pd q + d ≤ p.dm
  /-- all modes of a primary have one quadratic coefficient -/
  slope_eq : ∀ x ∈ Ro l w, ∀ s q, ∀ m ∈ 𝔠.av s (gi l w s x), ∀ m' ∈ 𝔠.av s (gi l w s x), 𝔠.prim m = q → 𝔠.prim m' = q →
    𝔠.slope m = 𝔠.slope m'
  /-- equation (21) -/
  offset_eq : ∀ x ∈ Ro l w, ∀ s q, ∀ m ∈ 𝔠.av s (gi l w s x), ∀ m' ∈ 𝔠.av s (gi l w s x), 𝔠.prim m = q → 𝔠.prim m' = q →
    ∃ a : (Fin (𝔠.pd q) → ℚ) × (Fin d → ℚ), Cramer.VH p.D (Stab.joint (Fin (𝔠.pd q)) (Fin d) a) ∧
      𝔠.offset m - 𝔠.offset m' = Tiny.ev (Sum.elim (𝔠.pv q) ϑ) (Stab.joint (Fin (𝔠.pd q)) (Fin d) a)
  /-- the slopes at the first match -/
  first : ∀ x ∈ Ro l w, ∀ s, ∀ m ∈ 𝔠.av s (gi l w s x), |𝔠.slope m| * gs w s ^ 2 ≤ p.Λ
  card : ∀ x ∈ Ro l w, ∀ s, (𝔠.av s (gi l w s x)).card ≤ p.D
  prims : ∀ x ∈ Ro l w, ∀ s, (((𝔠.av s (gi l w s x)).image 𝔠.prim).card : ℝ) ≤ p.M

/-- **The mode data of the block construction**, with the parameters of Section 8.3. -/
def Cat.md (𝔠 : Cat d' Prim l w d) {p : Inp} (O : p.Ok) (hw : 0 < w) (ϑ : Fin d → ℝ) : MData (stdS p.K) d' Prim l w where
  prim := 𝔠.prim
  slope := 𝔠.slope
  offset := 𝔠.offset
  dim := d
  theta := ϑ
  A0 := p.A₀
  A0_ge := Inp.A₀_facts.1
  lag := 10
  Xi := p.Ξ
  Xi_pos := lt_of_lt_of_le one_pos (Inp.Ξ1 O)
  lst := fun i c => 𝔠.av (i * p.K) c
  lst_mono := fun x _ _ h => 𝔠.av_mono x _ _ (Nat.mul_le_mul_right p.K h)
  exc := fun i q => ¬ Tiny.Gap p.H p.T (gs w ((stdS p.K).vb i)) (gs w ((stdS p.K).tb i)) (Sum.elim (𝔠.pv q) ϑ)
  wpos := hw

section Facts

variable {𝔠 : Cat d' Prim l w d} {p : Inp} {ϑ : Fin d → ℝ} (O : p.Ok) (hw : 0 < w) (H : 𝔠.Ok p ϑ)

include O in
theorem H1 : 1 ≤ p.H := by
  have h1 := (Inp.box_H O (h := 16) (by omega) (by have := Inp.J_big (p := p); omega)).1
  have h2 : 0 < 6 ^ (16 - 10) * 36 := by positivity
  omega

include H in
theorem Cat.Ok.card_I (q : Prim) : Fintype.card (Fin (𝔠.pd q) ⊕ Fin d) ≤ p.dm := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact H.dim q

include H in
/-- **Lemma 8.2 for the schedule**: a primary is exceptional in at most `4 d_max` blocks. -/
theorem Cat.exc_card (q : Prim) {nB : ℕ} (T : Finset ℕ) (hT : T ⊆ range nB) (hq : ∀ j ∈ T, (𝔠.md O hw ϑ).exc j q) :
    (T.card : ℝ) ≤ 4 * p.dm := by
  obtain ⟨t1, t2, _, _, _⟩ := Inp.T_facts O
  have hK : Tiny.sepC (Fin (𝔠.pd q) ⊕ Fin d) p.H * p.T ^ 2 ≤ 2 ^ p.K :=
    (mul_le_mul_of_nonneg_right (t1 (H.card_I q)) (sq_nonneg _)).trans (Inp.K_facts O).2.1
  have h1 := Tiny.exceptional_blocks (H1 O) (Sum.elim (𝔠.pv q) ϑ) hw (lt_of_lt_of_le one_pos t2) ((4 * p.K : ℕ) : ℤ) p.K hK nB
  have h2 : T ⊆ (range nB).filter fun i : ℕ => ¬ Tiny.Gap p.H p.T (Tiny.scale w (((4 * p.K : ℕ) : ℤ) + i * p.K - 2 * p.K))
      (Tiny.scale w (((4 * p.K : ℕ) : ℤ) + i * p.K + p.K)) (Sum.elim (𝔠.pv q) ϑ) := by
    intro i hi
    refine mem_filter.2 ⟨hT hi, ?_⟩
    have e1 : ((4 * p.K : ℕ) : ℤ) + i * p.K - 2 * p.K = (((i + 2) * p.K : ℕ) : ℤ) := by
      push_cast
      ring
    have e2 : ((4 * p.K : ℕ) : ℤ) + i * p.K + p.K = (((i + 5) * p.K : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e1, e2, scale_eq, scale_eq]
    exact hq i hi
  have h3 : T.card ≤ 4 * p.dm := (card_le_card h2).trans (h1.trans (Nat.mul_le_mul_left 4 (H.card_I q)))
  have h4 : ((T.card : ℕ) : ℝ) ≤ ((4 * p.dm : ℕ) : ℝ) := Nat.cast_le.2 h3
  rwa [Nat.cast_mul, Nat.cast_ofNat] at h4

include H in
/-- **Lemma 8.3 for the mode data**: at a nonexceptional block all but `Ah` heights are height-good for the primary. -/
theorem Cat.height {x : ℝ} (hx : x ∈ Ro l w) (i : ℕ) (q : Prim) (hq : ¬ (𝔠.md O hw ϑ).exc i q) :
    (((range (p.J + 1)).filter fun h => ¬ ((𝔠.md O hw ϑ).sy x).HeightGood i h q).card : ℝ) ≤ p.Ah := by
  obtain ⟨t1, t2, t3, _, _⟩ := Inp.T_facts O
  obtain ⟨r1, r2⟩ := Inp.R_facts (p := p)
  obtain ⟨c1, c3⟩ := Inp.cst_le (p := p) (H.card_I q)
  have hsub := (stdS p.K).vbtb i
  let Bk : Stab.PrimaryBlock ((𝔠.md O hw ϑ).fd x) (Fin (𝔠.pd q)) i q p.D p.H p.Ξ p.T (gs w ((stdS p.K).vb i))
      (gs w ((stdS p.K).tb i)) :=
    { θv := 𝔠.pv q
      slope_eq := fun m hm m' hm' h1 h2 => H.slope_eq x hx (i * p.K) q m hm m' hm' h1 h2
      offset_eq := fun m hm m' hm' h1 h2 => H.offset_eq x hx (i * p.K) q m hm m' hm' h1 h2
      gap := not_not.1 hq
      rt_pos := gs_pos hw _
      rt_le := gs_anti hw hsub
      pre_eq := rfl
      cur_eq := rfl
      cell_ne := ⟨x, rfl⟩ }
  have hA : 2 * 6 ^ p.R * (Fintype.card (Fin (𝔠.pd q) ⊕ Fin d) * (p.C ^ 3 * p.D)) ≤ p.A₀ :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (H.card_I q))).trans Inp.A₀_facts.2.1
  have h1 := Stab.height_stabilization ((𝔠.md O hw ϑ).fd x) Bk O.D1 (Inp.Ξ1 O) (H.card x hx (i * p.K)) r1 r2 c1 c3 hA
    Inp.H_witness (t1 (H.card_I q)) t3
  have h2 : (((range (p.J + 1)).filter fun h => ¬ ((𝔠.md O hw ϑ).sy x).HeightGood i h q : Finset ℕ) : Set ℕ) =
      {h | h ≤ p.J ∧ ¬ ((𝔠.md O hw ϑ).fd x).toSystem.HeightGood i h q} := by
    ext h
    rw [mem_coe, mem_filter, mem_range, Nat.lt_add_one_iff]
    rfl
  rw [← h2, Set.ncard_coe_finset] at h1
  refine h1.trans ?_
  have h3 : ((𝔠.pd q : ℕ) : ℝ) + d ≤ p.dm := by exact_mod_cast H.dim q
  have h4 : (Fintype.card (Fin (𝔠.pd q)) : ℝ) = 𝔠.pd q := by rw [Fintype.card_fin]
  have h5 : (0 : ℝ) ≤ 𝔠.pd q := Nat.cast_nonneg _
  show (p.R : ℝ) * ((Fintype.card (Fin (𝔠.pd q)) : ℝ) + d + d + 1) ≤ (p.R : ℝ) * (2 * p.dm + 1)
  rw [h4]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

include H in
/-- **The hypotheses of the chain bound** (Lemma 8.6, Proposition 8.9). -/
theorem Cat.chain (nB : ℕ) : ChainPar (𝔠.md O hw ϑ) nB p.J (1 / 8192) p.M p.Ah (4 * p.dm) where
  δ0 := by norm_num
  δ1 := by norm_num
  lag1 := by
    show 1 ≤ 10
    omega
  lagJ := by
    show 10 ≤ p.J
    have := Inp.J_big (p := p)
    omega
  M1 := O.M1
  A0 := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  card := fun x hx i _ => H.prims x hx (i * p.K)
  exc := fun q T hT hq => Cat.exc_card O hw H q T hT hq
  height := fun x hx i _ q hq => Cat.height O hw H hx i q hq
  Jbig := Inp.J_chain

/-! ### The analytic hypotheses -/

theorem cut_mono {n : ℕ} {ϑ : Fin n → ℝ} {ζ : ℝ → ℝ} {B B' : ℕ} {D D' δ δ' : ℝ} (h : CutExp ϑ ζ B D δ) (hB : B ≤ B') (hD : D ≤ D')
    (hδ : δ ≤ δ') : CutExp ϑ ζ B' D' δ' where
  meas := h.meas
  bd := h.bd
  exp := by
    obtain ⟨S, c, h1, h2, h3⟩ := h.exp
    exact ⟨S, c, fun ν hν k => (h1 ν hν k).trans (by exact_mod_cast hB), h2.trans hD, fun y => (h3 y).trans hδ⟩

include O hw H in
/-- The slopes vary little on the pre-cells: they lie `2K` depths below the first match. -/
theorem Cat.slow {x : ℝ} (hx : x ∈ Ro l w) (i : ℕ) {m : Fin d'} (hm : m ∈ 𝔠.av (i * p.K) (gi l w (i * p.K) x)) :
    |𝔠.slope m| * gs w ((stdS p.K).vb i) ^ 2 ≤ p.Ξ / 4 := by
  have h1 := H.first x hx (i * p.K) m hm
  have hu := gs_pos hw (i * p.K)
  have hv := gs_pos hw ((stdS p.K).vb i)
  have h2 : gs w ((stdS p.K).vb i) / gs w (i * p.K) * 2 ^ p.K ≤ 1 := by
    refine gs_ratio hw ?_
    show i * p.K + p.K ≤ (i + 2) * p.K
    have e : i * p.K + p.K = (i + 1) * p.K := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = gs w ((stdS p.K).vb i) / gs w (i * p.K) := ⟨_, rfl⟩
  rw [← hκ] at h2
  have k0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg hv.le hu.le
  have e1 : gs w ((stdS p.K).vb i) = κ * gs w (i * p.K) := by rw [hκ, div_mul_cancel₀ _ hu.ne']
  have h2n : (1 : ℝ) ≤ 2 ^ p.K := one_le_pow₀ one_le_two
  have k1 : κ ≤ 1 := (le_mul_of_one_le_right k0 h2n).trans h2
  have k2 : κ ^ 2 ≤ κ := by
    have g1 := mul_le_mul_of_nonneg_left k1 k0
    rw [mul_one, ← sq] at g1
    exact g1
  have e2 : |𝔠.slope m| * gs w ((stdS p.K).vb i) ^ 2 = κ ^ 2 * (|𝔠.slope m| * gs w (i * p.K) ^ 2) := by
    rw [e1]
    ring
  rw [e2]
  have h3 := mul_le_mul k2 h1 (mul_nonneg (abs_nonneg _) (sq_nonneg _)) k0
  have h4 := mul_le_mul_of_nonneg_left (Inp.K_facts O).2.2.2 k0
  have h5 := Inp.Ξ1 O
  linarith

include H in
/-- **The analytic hypotheses `MAna`** of Lemma 8.7: the modes are atoms with the branch cutoff and the gauge of the group. -/
theorem Cat.mana {𝒢 : Gau d} {X : ℝ} (hG : 𝒢.Ok X) (hϑ : 𝒢.ϑ = ϑ) (hQ : 𝒢.Q0 ≤ p.D) (hcut : 2 * cutK 5 𝒢.δ d ≤ p.Cf) (j : Fin 4)
    {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} (nB : ℕ)
    (hat : ∀ x ∈ Ro l w, ∀ s, ∀ m ∈ 𝔠.av s (gi l w s x), ∀ y, φ y m = atom (𝒢.ζ j) (𝒢.χ j) (𝔠.slope m) (𝔠.offset m) y)
    (hb : ∀ x ∈ Ro l w, ∀ s, ∀ m ∈ 𝔠.av s (gi l w s x), x ∈ birth m) (hα : ∀ m, 1 ≤ p.W * α m ^ 2) :
    MAna (𝔠.md O hw ϑ) birth φ α nB p.D p.W p.Cf (p.Cf / 2 ^ p.n₁) where
  atoms := by
    subst hϑ
    have h1 := cut_exp (le_refl 5) hG.δ0 hG.δ1 hG.hϑ (𝒢.ρ j) p.n₁
    have h2 : 𝒢.Q0 * 2 ^ p.n₁ ≤ p.A₀ := (Nat.mul_le_mul_right _ hQ).trans Inp.A₀_facts.2.2.1
    refine ⟨𝒢.ζ j, 𝒢.χ j, 𝒢.Q0 * 2 ^ p.n₁, cut_mono h1 le_rfl hcut ?_, h2, fun x hx i _ m hm y => hat x hx (i * p.K) m hm y⟩
    exact div_le_div_of_nonneg_right hcut (pow_nonneg zero_le_two _)
  Dc0 := by linarith [O.Cf1]
  δc0 := div_nonneg (by linarith [O.Cf1]) (pow_nonneg zero_le_two _)
  slow := fun x hx i _ m hm => Cat.slow O hw H hx i hm
  born := fun x hx i _ m hm => hb x hx (i * p.K) m hm
  low := hα
  W0 := O.W0
  card := fun x hx i _ => H.card x hx (i * p.K)
  small := Inp.small O

/-! ### The gap of the group -/

include H in
/-- **Equation (23) for the frequency tests**: a good height supplies a nonexceptional primary, hence the projection. -/
theorem Cat.gap {x : ℝ} {i s h : ℕ} (hvs : (stdS p.K).vb i ≤ s) (hst : s ≤ (stdS p.K).tb i) (h1 : 10 ≤ h) (h2 : h ≤ p.J) {m : Fin d'}
    (hm : m ∈ ((𝔠.md O hw ϑ).sy x).list i) (hg : ((𝔠.md O hw ϑ).sy x).Good i h m) :
    ∃ (k : ℕ) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)), Freq.Gap pr (xiv ϑ (h - 10)) (gs w s) (p.B h + p.B h) p.ε (2 * p.U) := by
  obtain ⟨q, hq⟩ := good_prim hm hg
  obtain ⟨t1, t2, _, t4, t5⟩ := Inp.T_facts O
  obtain ⟨b1, b2, _, b4, _⟩ := Inp.box_H O h1 h2
  have hgap : Tiny.Gap p.H p.T (gs w ((stdS p.K).vb i)) (gs w ((stdS p.K).tb i)) (Sum.elim (𝔠.pv q) ϑ) := not_not.1 hq
  obtain ⟨⟨k, pr, _, h3⟩, _⟩ := gap_prim (gs_pos hw _) (gs_anti hw ((stdS p.K).vbtb i)) (t1 (H.card_I q))
    (lt_of_lt_of_le one_pos t2) hgap (h' := h - 10) b1 b4 b2
  have hU := Inp.U1 (p := p)
  exact ⟨k, pr, h3 (gs w s) p.ε (2 * p.U) (gs_anti hw hst) (gs_anti hw hvs) t4 (by linarith)⟩

include H in
/-- The nonexceptional primaries, in the form used for the label tuples. -/
theorem Cat.exh {i : ℕ} {q : Prim} (hq : ¬ (𝔠.md O hw ϑ).exc i q) : ∃ (κ : ℕ) (θv : Fin κ → ℝ),
    Tiny.sepC (Fin κ ⊕ Fin d) p.H ≤ p.T ∧ Tiny.Gap p.H p.T (gs w ((stdS p.K).vb i)) (gs w ((stdS p.K).tb i)) (Sum.elim θv ϑ) :=
  ⟨𝔠.pd q, 𝔠.pv q, (Inp.T_facts O).1 (H.card_I q), not_not.1 hq⟩

end Facts

end

end TrilinearHilbert.Manuscript.Core

/-!
# The conditions `GData.Ok` for the mode construction of Section 8

* `ModeIn`, `ModeIn.Ok` — the output of the localization and of Lemma 8.1 for the four roles and all groups: gauges with their
  branch cutoffs, mode labels (`Cat`), birth sets and private weights, frozen coefficients, and the active cells;
* `ModeIn.gd`, `ModeIn.bud` — the data `GData` and the budgets for the parameters of Section 8.3;
* **`ModeIn.gd_ok`** — they satisfy all the conditions `GData.Ok` of the core estimates;
* `ModeIn.res4` — the two resolution conditions of `core_four` and `core_three`;
* `ModeIn.chain`, `ModeIn.mana` — the hypotheses of Propositions 8.9 and 8.12.

So the parameters of Section 8.3 can be chosen simultaneously, without a circular choice.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-- **The mode construction for four roles and all groups.**  The labels `Fin d'` are common to all groups; `β` are the coefficients
frozen at the depths `u_i`; `Ac g s c` says that the group `g` has an actual use on the cell `(s, c)`. -/
structure ModeIn (d' : ℕ) (Prim : Type*) (l w : ℝ) (𝒢 : Type*) where
  dg : 𝒢 → ℕ
  gau : ∀ g, Gau (dg g)
  cat : Fin 4 → ∀ g, Cat d' Prim l w (dg g)
  birth : Fin 4 → Fin d' → Set ℝ
  φ : Fin 4 → ℝ → Fin d' → ℂ
  α : Fin 4 → Fin d' → ℝ
  β : Fin 4 → 𝒢 → ℕ → ℤ → Fin d' → ℂ
  Ac : 𝒢 → ℕ → ℤ → Prop

variable {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*}

/-- The properties of the mode construction, with the budgets `p`. -/
structure ModeIn.Ok (𝔦 : ModeIn d' Prim l w 𝒢) (p : Inp) (X : ℝ) (nB : ℕ) (S : Finset ℕ) : Prop where
  w0 : 0 < w
  O : p.Ok
  -- the gauges
  gO : ∀ g, (𝔦.gau g).Ok X
  gδ : ∀ g, 8 * (𝔦.gau g).δ * 𝔦.dg g ≤ 1
  gδ4 : ∀ g, (𝔦.gau g).δ ≤ 1 / 4
  Q0 : ∀ g, (𝔦.gau g).Q0 ≤ p.D
  fC : ∀ g, fouK 5 (𝔦.gau g).δ X (𝔦.dg g) (𝔦.gau g).Q0 ≤ p.Cf
  cC : ∀ g, 2 * cutK 5 (𝔦.gau g).δ (𝔦.dg g) ≤ p.Cf
  dgm : ∀ g, 𝔦.dg g ≤ p.dm
  -- the labels
  cat : ∀ j g, (𝔦.cat j g).Ok p (𝔦.gau g).ϑ
  atm : ∀ j g, ∀ x ∈ Ro l w, ∀ s, ∀ m ∈ (𝔦.cat j g).av s (gi l w s x), ∀ y,
    𝔦.φ j y m = atom ((𝔦.gau g).ζ j) ((𝔦.gau g).χ j) ((𝔦.cat j g).slope m) ((𝔦.cat j g).offset m) y
  brn : ∀ j g, ∀ x ∈ Ro l w, ∀ s, ∀ m ∈ (𝔦.cat j g).av s (gi l w s x), x ∈ 𝔦.birth j m
  low : ∀ j m, 1 ≤ p.W * 𝔦.α j m ^ 2
  mφ : ∀ j m, Measurable fun y => 𝔦.φ j y m
  mΨ : ∀ j m, MemLp (birthColumn (𝔦.birth j) (𝔦.φ j) (𝔦.α j) m) 2 ((volume : Measure ℝ).restrict (Ro l w))
  -- the actual uses
  S1 : ∀ s ∈ S, 4 * p.K ≤ s
  S2 : ∀ s ∈ S, s < (nB + 4) * p.K
  rg : ∀ g s c, 𝔦.Ac g s c → s ∈ S ∧ ∃ c' : ℕ, c' < 2 ^ s ∧ c = c'

/-- The data of the core estimates; `fo` are the Fourier series and `τ` the amplitude threshold. -/
def ModeIn.gd (𝔦 : ModeIn d' Prim l w 𝒢) {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    (fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)) (τ : ℝ) : GData (stdS p.K) d' Prim l w 𝒢 where
  rl := fun j =>
    { 𝔐 := fun g => (𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ
      birth := 𝔦.birth j
      φ := 𝔦.φ j
      α := 𝔦.α j
      hΨ := H.mΨ j
      β := 𝔦.β j }
  dg := 𝔦.dg
  gau := 𝔦.gau
  fo := fo
  bk := stdB p.K
  S := S
  Ac := 𝔦.Ac
  Jm := p.J
  lag := 10
  A₀ := p.A₀
  δ := 1 / 8192
  e₀ := p.e₀
  Ξ := p.Ξ
  B := p.B
  U := p.U
  τ := τ

/-- The budgets of the core estimates. -/
def Inp.bud (p : Inp) (X : ℝ) (nB : ℕ) : Bud where
  nB := nB
  N := p.D
  dm := p.dm
  Bn := p.H
  Hh := p.H
  W := p.W
  Dc := p.Cf
  δc := p.Cf / 2 ^ p.n₁
  X := X
  e := p.Cf / 2 ^ p.n₀
  e' := p.pr / 2
  N₀ := 2 ^ p.n₀
  Cf := p.Cf
  ε := p.ε
  ε' := p.pr
  T := p.T
  Qb := p.Qb

namespace ModeIn

variable {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ}

/-- The Fourier series of the tests exist with the cutoff `2^{n₀}`. -/
theorem fo_ex (H : 𝔦.Ok p X nB S) : ∃ fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g), ∀ g,
    ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ, (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
      (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf :=
  fo_all (le_refl 5) 𝔦.gau H.gO H.fC p.n₀

theorem Ok.xR (H : 𝔦.Ok p X nB S) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝔦.Ac g s (gi l w s x)) : x ∈ Ro l w := by
  obtain ⟨_, c, h1, h2⟩ := H.rg g s _ hx
  exact root_of H.w0 h1 h2

/-- The hypotheses `MAna` of Lemma 8.7 for every role and group. -/
theorem mana (H : 𝔦.Ok p X nB S) (j : Fin 4) (g : 𝒢) : MAna ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.birth j) (𝔦.φ j) (𝔦.α j)
    nB p.D p.W p.Cf (p.Cf / 2 ^ p.n₁) :=
  Cat.mana H.O H.w0 (H.cat j g) (H.gO g) rfl (H.Q0 g) (H.cC g) j nB (H.atm j g) (H.brn j g) (H.low j)

/-- The hypotheses `ChainPar` of Proposition 8.9 for every role and group. -/
theorem chain (H : 𝔦.Ok p X nB S) (j : Fin 4) (g : 𝒢) :
    ChainPar ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) nB p.J (1 / 8192) p.M p.Ah (4 * p.dm) :=
  Cat.chain H.O H.w0 (H.cat j g) nB

/-- **All conditions on the data and the parameters of the core estimates hold** (Section 8.3). -/
theorem gd_ok (H : 𝔦.Ok p X nB S) {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)}
    (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ, (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
      (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf) {τ : ℝ} (hτ : 0 < τ) :
    (𝔦.gd H fo τ).Ok (p.bud X nB) (bandSet p.U p.I₀) := by
  have O := H.O
  obtain ⟨k1, _, _, _⟩ := Inp.K_facts O
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ok
  obtain ⟨p1, p2⟩ := Inp.prec O
  obtain ⟨e0, e1⟩ := Inp.e_le O
  obtain ⟨t1, t2, t3, t4, t5⟩ := Inp.T_facts O
  obtain ⟨x1, x2, x3⟩ := Inp.Ξ_bands O
  have p0 := Inp.pr0 O
  have hU := Inp.U1 (p := p)
  have hT0 : 0 < p.T := lt_of_lt_of_le one_pos t2
  have hbk : BkOk (stdS p.K) (stdB p.K) S nB := stdB_ok k1 H.S1 H.S2
  have hur : ∀ {h : ℕ}, h ∈ hup (1 / 8192) p.J → 10 ≤ h ∧ h ≤ p.J ∧ 16 ≤ h := fun {h} hh => by
    obtain ⟨g1, g2⟩ := Inp.hup_ge (p := p) hh
    exact ⟨by omega, g2, g1⟩
  have hband : ∀ b ∈ bandSet p.U p.I₀, 1 / (2 * p.U) ≤ muB b ∧ nuB b ≤ 2 * p.U ∧ (2 : ℝ) ^ b.2.2 ≤ 2 ^ p.I₀ := fun b hb =>
    band_bd hU hb
  exact
    { w0 := H.w0
      bkO := hbk
      rg := H.rg
      ana := fun j g => mana H j g
      sm := fun _ _ => Inp.small O
      dim := fun _ _ => ⟨rfl, fun _ => rfl⟩
      lagE := fun _ _ => rfl
      A0E := fun _ _ => rfl
      XiE := fun _ _ => rfl
      mφ := H.mφ
      at4 := fun j g s x hAc m hm y => H.atm j g x (H.xR hAc) (stdB p.K s * p.K) m hm y
      δ0 := d0
      δ1 := d1
      J2 := by
        have h1 := Inp.J_big (p := p)
        show 2 ≤ p.J
        omega
      δs := d2
      sm4 := d3
      sm3 := d4
      gO := H.gO
      gδ := H.gδ
      gδ4 := H.gδ4
      fO := hfo
      Cf1 := O.Cf1
      N00 := pow_nonneg zero_le_two _
      ee0 := e0
      ep0 := (half_pos p0).le
      ee := by
        show p.Cf / 2 ^ p.n₀ + p.pr / 2 ≤ 1
        linarith
      pre := fun s hs => Inp.pre_lag O H.w0 (stdB_lag k1 (H.S1 s hs))
      box := fun g h _ => by
        show 16 * (((𝔦.gau g).Q0 : ℝ) * 6 ^ (h - 10) * 2 ^ p.n₀ + p.D * (p.A₀ : ℝ) ^ (h - 10 + 1)) ≤ p.B h
        have h1 : ((𝔦.gau g).Q0 : ℝ) * 6 ^ (h - 10) * 2 ^ p.n₀ ≤ p.D * 6 ^ (h - 10) * 2 ^ p.n₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (H.Q0 g)) (pow_nonneg (by norm_num) _))
            (pow_nonneg zero_le_two _)
        unfold Inp.B
        linarith
      ε0 := (Inp.ε0 O).le
      U1 := hU
      τ0 := hτ
      gap := fun h hh j g s x hAc m hm hg => by
        have hs := (H.rg g s _ hAc).1
        exact Cat.gap O H.w0 (H.cat j g) (hbk.lo s hs) (hbk.hi s hs) (hur hh).1 (hur hh).2.1 hm hg
      h1 := Inp.two_pi_ε O
      h2 := Inp.U_inv O
      h3 := by
        show p.Cf / 2 ^ p.n₀ + p.pr / 2 ≤ p.pr
        linarith
      h4 := p2
      e00 := O.e0.le
      exh := fun j g s x _ q hq => Cat.exh O H.w0 (H.cat j g) hq
      T0 := hT0
      hH := fun h hh => (Inp.box_H O (hur hh).1 (hur hh).2.1).1
      B1 := fun h _ => Inp.B1 O h
      BH := fun h hh => (Inp.box_H O (hur hh).1 (hur hh).2.1).2.2.1
      QH := fun h hh => (Inp.box_H O (hur hh).1 (hur hh).2.1).2.1
      μT := fun b hb => by
        obtain ⟨b1, _, _⟩ := hband b hb
        have h1 := mul_le_mul_of_nonneg_right b1 hT0.le
        have h2 : 1000 < 1 / (2 * p.U) * p.T := by
          rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * p.U)]
          linarith
        exact h2.trans_le h1
      νT := fun b hb => by
        obtain ⟨_, b2, _⟩ := hband b hb
        show 1000 * (4 * nuB b) < p.T
        linarith
      lg := fun h hh => by
        have h1 := (hur hh).1
        show h - 10 + 2 ≤ h
        omega
      QE := fun h hh => Inp.qe O (hur hh).1
      dgm := H.dgm
      Bn1 := H1 O
      BB := fun h hh => (Inp.box_H O (hur hh).1 (hur hh).2.1).2.2.2.2
      BQ := fun h _ => (Inp.BQ O h).1
      νΞ := fun b hb => by
        obtain ⟨_, b2, _⟩ := hband b hb
        show 8 * nuB b ≤ p.Ξ / 2
        linarith
      ΛΞ := fun b hb => by
        obtain ⟨_, b2, b3⟩ := hband b hb
        show 6 * (2 : ℝ) ^ b.2.2 + 2 * nuB b ≤ p.Ξ / 2
        linarith }

/-- **The resolution conditions** of `core_four` and `core_three`, when the constant of Proposition 9.2 is within the budget. -/
theorem res4 (O : p.Ok) {Cres : ℝ} (hc : Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr) :
    (∀ h ∈ hup (1 / 8192) p.J, Cres * ((p.dm : ℝ) + 1) ^ 2 * (4 * p.B h) ≤ p.Qb h) ∧
      Cres * ((p.dm : ℝ) + 1) ^ 2 * (8 * p.U) ≤ p.Ξ / 2 := by
  refine ⟨fun h _ => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hc (by linarith [Inp.B1 O h])).trans (Inp.BQ O h).2
  · exact (mul_le_mul_of_nonneg_right hc (by linarith [Inp.U1 (p := p)])).trans (Inp.Ξ_bands O).1

end ModeIn

end

end TrilinearHilbert.Manuscript.Core

/-!
# Propositions 8.9 and 8.12 for the mode construction, and the core estimates of Section 9

The mode construction `ModeIn` of Section 8 is joined with the frozen outputs of the localization.

* `ModeIn.ret` — the retained pre-cells: those with an actual use of the group in the block;
* `LiftIn`, `LiftIn.Ok` — for one role: the main columns, the localized output `Z_{l,G,n}`, the lift `R_{l,G}` of Lemma 8.1, the
  certificates, and the budgets of coefficients and of multiplicities;
* **`side_energy`** — Proposition 8.9, `tops_energy` — the rows at the first tops, both with explicit constants per unit length;
* **`tops_ex`** — Proposition 8.12 for all roles, heights, types and amplitude bins with one exceptional set;
* `syn_small`, **`am_le`**, `co_le` — the amplitude bound and the coefficient bound at the active cells;
* **`core4_data`**, **`core3_data`** — equation (37) for the actual data: Proposition 9.3 for four and for three core roles on all
  retained cells.  The conditions `GData.Ok` and the tops are no longer hypotheses.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd)
open scoped Classical

noncomputable section

variable {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*}

/-- **A retained pre-cell of the group `g`** in the block `i`: it contains an actual use of the group in that block. -/
def ModeIn.ret (𝔦 : ModeIn d' Prim l w 𝒢) (K : ℕ) (S : Finset ℕ) (g : 𝒢) (i : ℕ) (c : ℤ) : Prop :=
  ∃ s ∈ S, stdB K s = i ∧ ∃ c' : ℕ, 𝔦.Ac g s c' ∧ gi l w ((stdS K).vb i) (lpt l w s (c' : ℤ)) = c

/-- **The localized outputs of one role and their lift.**  `birthΦ, φΦ, αΦ` are the main columns, `θ, bm, mk, u` the coupled search
average of Proposition 6.8, `F` the basic argument, `Use` the certificates, `R` the lifts of the groups. -/
structure LiftIn (d' : ℕ) (l w : ℝ) (𝒢 : Type*) where
  d : ℕ
  birthΦ : Fin d → Set ℝ
  φΦ : ℝ → Fin d → ℂ
  αΦ : Fin d → ℝ
  hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))
  nA : ℕ
  θ : Fin nA → ℂ
  bm : Fin nA → 𝒢 → ℕ → ℤ → Finset (Fin d)
  mkf : Fin nA → ℕ → ℕ → ℤ → Finset (Fin d)
  u : Fin nA → List (ℕ × Bool)
  F : LV d l w
  Use : 𝒢 → ℕ → ℤ → Prop
  R : 𝒢 → (LV d l w →L[ℂ] LV d' l w)

/-- The lifted output `Z̃_{l,G}` frozen at the depth `n`. -/
def LiftIn.Z (𝔩 : LiftIn d' l w 𝒢) (G : 𝒢) (n : ℕ) : LV d' l w := 𝔩.R G (Zfr 𝔩.hΦ 𝔩.θ 𝔩.bm 𝔩.mkf 𝔩.u 𝔩.F G n)

/-- The budgets of the localized outputs. -/
structure LBud where
  D : ℝ
  ρ : ℝ
  Θ : ℝ
  Φ : ℝ
  Bβ : ℝ
  m : ℕ
  NG : ℕ
  NT : ℕ

section Lift

variable {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} [Fintype 𝒢]

/-- **The properties of the localized outputs**: Proposition 6.8 (coupled averages of main ball projections of nested families,
separation of the usable spaces of the groups), Lemma 8.1 (`Rn, Rc, syn, co`), and the multiplicities. -/
structure LiftIn.Ok (𝔩 : LiftIn d' l w 𝒢) (H : 𝔦.Ok p X nB S) (j : Fin 4) (b : LBud) : Prop where
  D2 : 2 ≤ b.D
  fam : ∀ a G, Fam l w b.D (𝔩.bm a G) 𝔩.birthΦ 𝔩.φΦ 𝔩.αΦ
  sepd : ∃ (Sep : ℕ → Fin 𝔩.d → Fin 𝔩.d → Prop) (BΦ WΦ τ Dm : ℝ), ∀ a, Sepd l w 𝔩.birthΦ 𝔩.φΦ 𝔩.αΦ (𝔩.bm a) 𝔩.Use Sep BΦ WΦ τ Dm
  msk : ∀ a i, Fam l w b.D (𝔩.mkf a i) 𝔩.birthΦ 𝔩.φΦ 𝔩.αΦ
  len : ∀ a, (𝔩.u a).length ≤ b.m
  th : ∑ a, ‖𝔩.θ a‖ ≤ b.Θ
  nF : ‖𝔩.F‖ ^ 2 ≤ b.Φ * w
  Φ0 : 0 ≤ b.Φ
  -- the lift
  ρ0 : 0 < b.ρ
  Rn : ∀ G g, ‖𝔩.R G g‖ ≤ b.ρ * ‖g‖
  Rc : ∀ G {E : Set ℝ} (hE : MeasurableSet E) g, 𝔩.R G (RR hE g) = RR hE (𝔩.R G g)
  /-- the certificates of the ancestors of actual uses -/
  use : ∀ g s (c : ℕ), 𝔦.Ac g s c → ∀ n ≤ s, 𝔩.Use g n (gi l w n (lpt l w s (c : ℤ)))
  /-- the frozen output is the mode sum with the coefficients `β` -/
  syn : ∀ g i c, i < nB → 𝔦.ret p.K S g i c → RR (cS_meas l w ((stdS p.K).vb i) c) (𝔩.Z g ((stdS p.K).ub i)) =
    cu (H.mΨ j) ((stdS p.K).vb i) c (Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) i c) (𝔦.β j g i c)
  co : ∀ g i c, i < nB → 𝔦.ret p.K S g i c →
    ∑ m ∈ Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) i c, ‖𝔦.β j g i c m‖ ≤ b.Bβ
  -- the multiplicities
  ng : ∀ x ∈ Ro l w, (univ.filter fun g => ∃ i < nB, 𝔦.ret p.K S g i (gi l w ((stdS p.K).vb i) x)).card ≤ b.NG
  nt : ∀ y, (univ.filter fun q : 𝒢 × Fin d' => ∃ s ∈ S, 𝔦.Ac q.1 s (gi l w s y) ∧
    q.2 ∈ (((𝔦.cat j q.1).md H.O H.w0 (𝔦.gau q.1).ϑ).sy y).list (stdB p.K s)).card ≤ b.NT

/-! ### Retained cells -/

omit [Fintype 𝒢] in
theorem lpt_vb (H : 𝔦.Ok p X nB S) {s : ℕ} (hs : s ∈ S) : (stdS p.K).vb (stdB p.K s) ≤ s :=
  (stdB_ok (Inp.K_facts H.O).1 H.S1 H.S2).lo s hs

omit [Fintype 𝒢] in
/-- The pre-cell of an active cell is retained. -/
theorem ret_of (H : 𝔦.Ok p X nB S) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝔦.Ac g s (gi l w s x)) :
    𝔦.ret p.K S g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) := by
  obtain ⟨hs, c, hc1, hc2⟩ := H.rg g s _ hx
  refine ⟨s, hs, rfl, c, by rw [← hc2]; exact hx, ?_⟩
  exact gi_coarse H.w0 (lpt_vb H hs) (by rw [gi_lpt H.w0, hc2])

/-- The bound for the lengths of the chains of linked events. -/
def Inp.cC (p : Inp) : ℕ :=
  ⌈2 / (1 / 8192 : ℝ) * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * (4 * p.dm) * harm ⌊p.M⌋₊)⌉₊

theorem Inp.cC_le (p : Inp) : 2 / (1 / 8192 : ℝ) * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * (4 * p.dm) *
    harm ⌊p.M⌋₊) ≤ (p.cC : ℝ) + 1 :=
  (Nat.le_ceil _).trans (by
    show (p.cC : ℝ) ≤ (p.cC : ℝ) + 1
    linarith)

/-! ### Propositions 8.9 and 8.12 -/

/-- The energy of the linear sides per unit length. -/
def eSd (p : Inp) (b : LBud) : ℝ := 4 * (b.Θ ^ 2 * (cGo p.cC b.ρ b.D b.m * b.Φ)) +
  4 * (p.κ ^ 2 * (p.D * p.W) * b.Bβ ^ 2 * ((b.NG * (10 * (p.cC + 1) * p.D) : ℕ) : ℝ))

/-- The energy of the rows at the tops per unit length. -/
def eTp (b : LBud) : ℝ := b.Θ ^ 2 * (cTo b.ρ b.D b.m * b.Φ) + 1

theorem cGo_nonneg (C : ℕ) (ρ D : ℝ) (m : ℕ) : 0 ≤ cGo C ρ D m := by
  unfold cGo
  positivity

theorem cTo_nonneg (ρ D : ℝ) (m : ℕ) : 0 ≤ cTo ρ D m := by
  unfold cTo
  positivity

theorem eTp_pos {b : LBud} (hΦ : 0 ≤ b.Φ) : 0 < eTp b := by
  have h := mul_nonneg (sq_nonneg b.Θ) (mul_nonneg (cTo_nonneg b.ρ b.D b.m) hΦ)
  unfold eTp
  linarith

theorem eSd_nonneg (O : p.Ok) {b : LBud} (hΦ : 0 ≤ b.Φ) : 0 ≤ eSd p b := by
  have h1 := mul_nonneg (sq_nonneg b.Θ) (mul_nonneg (cGo_nonneg p.cC b.ρ b.D b.m) hΦ)
  have h2 : 0 ≤ p.κ ^ 2 * (p.D * p.W) * b.Bβ ^ 2 * ((b.NG * (10 * (p.cC + 1) * p.D) : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) O.W0)) (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold eSd
  linarith

theorem th_sq {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) {c : ℝ} (hc : 0 ≤ c) :
    (∑ a, ‖𝔩.θ a‖) ^ 2 * (c * ‖𝔩.F‖ ^ 2) ≤ b.Θ ^ 2 * (c * b.Φ) * w := by
  have h0 : 0 ≤ ∑ a, ‖𝔩.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 := pow_le_pow_left₀ h0 L.th 2
  have h2 := mul_le_mul_of_nonneg_left L.nF hc
  have h3 := mul_le_mul h1 h2 (mul_nonneg hc (sq_nonneg _)) (sq_nonneg b.Θ)
  refine h3.trans (le_of_eq ?_)
  ring

/-- **Proposition 8.9 for the mode construction.** -/
theorem side_energy {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) :
    ∑ G, ∑ i ∈ range nB, ‖Vs ((𝔦.cat j G).md H.O H.w0 (𝔦.gau G).ϑ) (𝔦.ret p.K S G) p.J (1 / 8192) (H.mΨ j) (𝔦.β j G) i‖ ^ 2 ≤
      eSd p b * w := by
  obtain ⟨Sep, BΦ, WΦ, τ, Dm, hS⟩ := L.sepd
  -- the certificates of the retained pre-cells
  have hcert : ∀ G i c, i < nB → c ∈ Finset.Ico (0 : ℤ) (2 ^ (stdS p.K).vb i) → 𝔦.ret p.K S G i c →
      𝔩.Use G ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) (lpt l w ((stdS p.K).vb i) c)) := by
    intro G i c _ _ hR
    obtain ⟨s, hs, rfl, c', hA, rfl⟩ := hR
    have hv := lpt_vb H hs
    have e := gi_coarse (l := l) H.w0 ((stdS p.K).ubvb (stdB p.K s))
      (gi_lpt (l := l) H.w0 ((stdS p.K).vb (stdB p.K s)) (gi l w ((stdS p.K).vb (stdB p.K s)) (lpt l w s (c' : ℤ))))
    rw [e]
    exact L.use G s c' hA _ (((stdS p.K).ubvb _).trans hv)
  have h1 := prop_8_9 (𝔐g := fun G => (𝔦.cat j G).md H.O H.w0 (𝔦.gau G).ϑ) (Rg := 𝔦.ret p.K S) (Jm := p.J) (δ := 1 / 8192)
    (hΨ := H.mΨ j) (β := 𝔦.β j) H.w0 L.D2 𝔩.hΦ 𝔩.θ L.fam hS L.msk L.len 𝔩.F L.ρ0 L.Rn L.Rc hcert
    (ModeIn.chain H j) p.cC_le (ModeIn.mana H j) H.O.W0 (κ := p.κ) (fun _ => Inp.κ_le H.O) (Bβ := b.Bβ) L.co
    (fun G i c hi _ hR => L.syn G i c hi hR) L.ng
  refine h1.trans ?_
  have h2 := th_sq L (cGo_nonneg p.cC b.ρ b.D b.m)
  unfold eSd
  rw [add_mul]
  refine add_le_add ?_ (le_of_eq (by ring))
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
  refine h3.trans (le_of_eq ?_)
  ring

/-- The constant of the count (28). -/
def cTop (p : Inp) (b : LBud) (τ A ε : ℝ) : ℝ :=
  4 * ((((hup (1 / 8192) p.J).card * ((tySet p.D).card * (Icc (bx τ) (bx A)).card) : ℕ) : ℝ) *
    (16 * eTp b + 16 * ((3 * p.K + 1 : ℕ) : ℝ) * eSd p b) / ε)

theorem top_const (N a k s ε : ℝ) {w : ℝ} (hw : w ≠ 0) :
    4 * (N * (16 * (a * w) + 16 * k * (s * w)) / (ε * w)) = 4 * (N * (16 * a + 16 * k * s) / ε) := by
  have e : N * (16 * (a * w) + 16 * k * (s * w)) = N * (16 * a + 16 * k * s) * w := by ring
  rw [e, mul_div_mul_right _ _ hw]

/-- The depths lie below the end of the last block. -/
def dEnd (p : Inp) (nB : ℕ) : ℕ := (nB + 4) * p.K

/-- **Proposition 8.12 for the mode construction**: one exceptional set for all roles, heights, types and amplitude bins.
`thr` says that the energy tolerance is small against the least amplitude `τ`. -/
theorem tops_ex [Nonempty (Fin d')] (H : 𝔦.Ok p X nB S) {𝔩 : Fin 4 → LiftIn d' l w 𝒢} {b : LBud} (L : ∀ j, (𝔩 j).Ok H j b)
    {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)}
    (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ, (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
      (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf) {τ A ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (thr : 32 * ((8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2) ≤ τ ^ 2) :
    ∃ E : Set ℝ, (mur l w) E ≤ ENNReal.ofReal (4 * ε * w) ∧ ∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D,
      ∀ e ∈ Icc (bx τ) (bx A), (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E (cTop p b τ A ε) b.NT j h t e := by
  have O := H.O
  have hG := ModeIn.gd_ok H hfo hτ
  refine top_all (𝔅 := p.bud X nB) H.w0 hε.le _ _ _ fun j => ?_
  -- the smallest threshold dominates the additive errors
  have herr : ∀ e ∈ Icc (bx τ) (bx A), (8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2 ≤ tw (e : ℝ) ^ 2 / 4 / 2 := by
    intro e he
    have h1 : τ ≤ 2 * tw (bx τ : ℝ) := (bin_exp hτ).2
    have h2 : tw (bx τ : ℝ) ≤ tw (e : ℝ) := tw_mono (Int.cast_le.2 (mem_Icc.1 he).1)
    have h3 := pow_le_pow_left₀ hτ.le (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) 2
    have h4 : (2 * tw (e : ℝ)) ^ 2 = 4 * tw (e : ℝ) ^ 2 := by ring
    rw [h4] at h3
    linarith
  obtain ⟨Sep, BΦ, WΦ, τ', Dm', hS⟩ := (L j).sepd
  have hs1 := eTp_pos (L j).Φ0
  have hs2 := eSd_nonneg O (L j).Φ0
  have hK0 : (0 : ℝ) ≤ ((3 * p.K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSp : 0 < 16 * (eTp b * w) + 16 * ((3 * p.K + 1 : ℕ) : ℝ) * (eSd p b * w) := by
    have q1 := mul_pos hs1 H.w0
    have q2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hK0) (mul_nonneg hs2 H.w0.le)
    linarith
  -- the pre-cell of an active cell is retained
  have hRg : ∀ g s (c : ℕ), 𝔦.Ac g s c →
      𝔦.ret p.K S g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) (lpt l w s (c : ℤ))) := fun g s c hA =>
    ⟨s, (H.rg g s _ hA).1, rfl, c, hA, rfl⟩
  have hKd : ∀ i < nB, (stdS p.K).tb i + 1 ≤ (stdS p.K).vb i + (3 * p.K + 1) := by
    intro i _
    show (i + 5) * p.K + 1 ≤ (i + 2) * p.K + (3 * p.K + 1)
    have e : (i + 5) * p.K = (i + 2) * p.K + 3 * p.K := by ring
    omega
  -- the rows at the tops
  have hrow : ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      ∑ k : {u // (mkU (𝔐g := ((𝔦.gd H fo τ).rl j).𝔐) (hΨ := ((𝔦.gd H fo τ).rl j).hΨ) (β := ((𝔦.gd H fo τ).rl j).β)
        (Jm := (𝔦.gd H fo τ).Jm) (δ := (𝔦.gd H fo τ).δ) (e₀ := (𝔦.gd H fo τ).e₀) (Ac := (𝔦.gd H fo τ).Ac) (Dm := dEnd p nB)
        (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hG.bkO).top u},
        ‖rP ((𝔦.gd H fo τ).rl j).hΨ ((mkU hG.bkO).dp k.1) ((mkU hG.bkO).cl k.1 : ℤ) ((mkU hG.bkO).cmp k.1)
          ((𝔩 j).Z ((mkU hG.bkO).grp k.1) ((stdS p.K).ub ((mkU hG.bkO).blk k.1)))‖ ^ 2 ≤ eTp b * w := by
    intro h _ t _ e _
    have hc : ∀ k : Uix ((𝔦.gd H fo τ).rl j).𝔐 ((𝔦.gd H fo τ).rl j).hΨ ((𝔦.gd H fo τ).rl j).β (𝔦.gd H fo τ).Jm (𝔦.gd H fo τ).δ
        (𝔦.gd H fo τ).e₀ (𝔦.gd H fo τ).bk (𝔦.gd H fo τ).S (𝔦.gd H fo τ).Ac (dEnd p nB) h t (tw (e : ℝ) ^ 2 / 4),
        (𝔩 j).Use ((mkU hG.bkO).grp k) ((stdS p.K).ub ((mkU hG.bkO).blk k))
          (gi l w ((stdS p.K).ub ((mkU hG.bkO).blk k)) ((mkU hG.bkO).pt k)) := by
      rintro ⟨⟨g, s, c, F⟩, hq⟩
      have hsS : s.val ∈ S := hq.1.1
      exact (L j).use g s.val c.val hq.1.2.2 _ (((stdS p.K).ubvb _).trans (lpt_vb H hsS))
    have h1 := tops_rows (𝔘 := mkU (𝔐g := ((𝔦.gd H fo τ).rl j).𝔐) (hΨ := ((𝔦.gd H fo τ).rl j).hΨ) (β := ((𝔦.gd H fo τ).rl j).β)
      (Jm := (𝔦.gd H fo τ).Jm) (δ := (𝔦.gd H fo τ).δ) (e₀ := (𝔦.gd H fo τ).e₀) (Ac := (𝔦.gd H fo τ).Ac) (Dm := dEnd p nB) (h := h)
      (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hG.bkO) (hΨ := ((𝔦.gd H fo τ).rl j).hΨ) H.w0 (L j).D2 (𝔩 j).hΦ (𝔩 j).θ (L j).fam hS
      (L j).msk (L j).len (𝔩 j).F (L j).ρ0 (L j).Rn (L j).Rc hc (ModeIn.mana H j)
    refine h1.trans ((th_sq (L j) (cTo_nonneg b.ρ b.D b.m)).trans ?_)
    unfold eTp
    exact mul_le_mul_of_nonneg_right (by linarith) H.w0.le
  obtain ⟨E, hE1, hE2⟩ := top_role (𝔅 := p.bud X nB) hG j (Dm := dEnd p nB) (NT := b.NT) (fun s hs => H.S2 s hs) (L j).nt
    (hup (1 / 8192) p.J) (tySet p.D) (Icc (bx τ) (bx A)) (Rg := 𝔦.ret p.K S) hRg (Bβ := b.Bβ) (L j).co
    (Zl := fun G i => (𝔩 j).Z G ((stdS p.K).ub i)) (L j).syn (Kd := 3 * p.K + 1) hKd (κ := p.κ) (S₁ := eTp b * w)
    (S₂ := eSd p b * w) (ε := ε) (fun _ => Inp.κ_le O) O.W0 herr hrow (side_energy (L j)) hSp hε
  refine ⟨E, hE1, fun h hh t ht e he => ?_⟩
  have h1 := hE2 h hh t ht e he
  have h2 := top_const (((hup (1 / 8192) p.J).card * ((tySet p.D).card * (Icc (bx τ) (bx A)).card) : ℕ) : ℝ) (eTp b)
    ((3 * p.K + 1 : ℕ) : ℝ) (eSd p b) ε H.w0.ne'
  rw [h2] at h1
  exact h1

/-! ### The amplitudes and the coefficients at the active cells -/

/-- Restricting to a set and then to a smaller one. -/
theorem RR_sup {n : ℕ} {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : ∀ x ∈ Ro l w, x ∈ U → x ∈ V) (F : LV n l w) :
    RR hU (RR hV F) = RR hU F := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [RR_ae hU (RR hV F), RR_ae hU F, RR_ae hV F, ae_restrict_mem hI] with x a1 a2 a3 a4
  rw [a1, a2]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a3, Set.indicator_of_mem (h x a4 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The frozen output on an actual cell. -/
theorem syn_small {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) {g : 𝒢} {s : ℕ} {x : ℝ}
    (hx : 𝔦.Ac g s (gi l w s x)) : RR (cS_meas l w s (gi l w s x)) (𝔩.Z g ((stdS p.K).ub (stdB p.K s))) =
      cu (H.mΨ j) s (gi l w s x) ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s))
        (𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x)) := by
  have hs := (H.rg g s _ hx).1
  have hv := lpt_vb H hs
  have hb : stdB p.K s < nB := (stdB_ok (Inp.K_facts H.O).1 H.S1 H.S2).lt s hs
  have h1 := L.syn g (stdB p.K s) _ hb (ret_of H hx)
  have hsub : ∀ y ∈ Ro l w, gi l w s y = gi l w s x →
      gi l w ((stdS p.K).vb (stdB p.K s)) y = gi l w ((stdS p.K).vb (stdB p.K s)) x := fun y _ h => gi_coarse H.w0 hv h
  have h2 := RR_sup (cS_meas l w s (gi l w s x)) (cS_meas l w ((stdS p.K).vb (stdB p.K s))
    (gi l w ((stdS p.K).vb (stdB p.K s)) x)) (fun y hy h => hsub y hy h) (𝔩.Z g ((stdS p.K).ub (stdB p.K s)))
  rw [h1, rr_cu_small hsub, if_pos rfl] at h2
  have h3 : Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) =
      (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) := by
    show (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy (lpt l w ((stdS p.K).vb (stdB p.K s))
      (gi l w ((stdS p.K).vb (stdB p.K s)) x))).list (stdB p.K s) = _
    exact loc_list (gi_lpt H.w0 _ _)
  rw [h3] at h2
  exact h2.symm

/-- The amplitude bound in terms of the mean squares of the frozen output and of the linear side. -/
def aMx (p : Inp) (b : LBud) (A₁ A₂ : ℝ) : ℝ := Real.sqrt (4 * (8 * (A₁ + A₂) + (8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2))

/-- **The amplitudes at the active cells** are bounded (end of the proof of Proposition 8.12). -/
theorem am_le {H : 𝔦.Ok p X nB S} {𝔩 : Fin 4 → LiftIn d' l w 𝒢} {b : LBud} (L : ∀ j, (𝔩 j).Ok H j b)
    (fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)) (τ : ℝ) {A₁ A₂ : ℝ}
    -- the pruning of Section 7 and of Proposition 8.9
    (hZ : ∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j,
      ‖RR (cS_meas l w s (gi l w s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤ A₁ * gs w s)
    (hV : ∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j, ‖cu (H.mΨ j) s (gi l w s x) (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J
      (1 / 8192) (stdB p.K s) x ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
        (𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs w s) :
    ∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) →
      (𝔦.gd H fo τ).am g s x j ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).F (stdB p.K s) h m₀) ≤ aMx p b A₁ A₂ := by
  intro g s x hx j h m₀ hm₀
  have O := H.O
  have hs := (H.rg g s _ hx).1
  have hbk := stdB_ok (Inp.K_facts O).1 H.S1 H.S2
  have hret := ret_of H hx
  have hsm : (2 * p.Cf / p.Ξ + p.Cf / 2 ^ p.n₁) * (p.D * p.W) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ p.D := by exact_mod_cast O.D1
    have h2 : (p.D : ℝ) * p.W ≤ p.D * (p.D * p.W) :=
      le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) O.W0) h1
    exact (mul_le_mul_of_nonneg_left h2 (ModeIn.mana H j g).κ0).trans (Inp.small O)
  have hco : ∑ m ∈ (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s),
      ‖𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) m‖ ≤ b.Bβ := by
    have h1 := (L j).co g (stdB p.K s) _ (hbk.lt s hs) hret
    have h3 : Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) =
        (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) := by
      show (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy (lpt l w ((stdS p.K).vb (stdB p.K s))
        (gi l w ((stdS p.K).vb (stdB p.K s)) x))).list (stdB p.K s) = _
      exact loc_list (gi_lpt H.w0 _ _)
    rw [h3] at h1
    exact h1
  have h4 := amp_bound (hΨ := H.mΨ j) (Jm := p.J) (δ := 1 / 8192) (ModeIn.mana H j g) hsm (hbk.lt s hs) (hbk.lo s hs) (hbk.hi s hs)
    (H.xR hx) h hco (syn_small (L j) hx) hm₀ O.e0.le (hZ g s x hx j) (hV g s x hx j)
  have h5 : (2 * p.Cf / p.Ξ + p.Cf / 2 ^ p.n₁) ^ 2 ≤ p.κ ^ 2 := pow_le_pow_left₀ (ModeIn.mana H j g).κ0 (Inp.κ_le O) 2
  have h6 : (8 * ((2 * p.Cf / p.Ξ + p.Cf / 2 ^ p.n₁) ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2 ≤
      (8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (Nat.cast_nonneg p.D) O.W0)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold GData.am aMx
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact h4.trans (add_le_add le_rfl h6)

/-- The coefficient sums at the active cells. -/
theorem co_le {H : 𝔦.Ok p X nB S} {𝔩 : Fin 4 → LiftIn d' l w 𝒢} {b : LBud} (L : ∀ j, (𝔩 j).Ok H j b) :
    ∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j, ∑ m ∈ (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s),
      ‖𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) m‖ ≤ b.Bβ := by
  intro g s x hx j
  have hs := (H.rg g s _ hx).1
  have hbk := stdB_ok (Inp.K_facts H.O).1 H.S1 H.S2
  have h1 := (L j).co g (stdB p.K s) _ (hbk.lt s hs) (ret_of H hx)
  have h3 : Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) =
      (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) := by
    show (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy (lpt l w ((stdS p.K).vb (stdB p.K s))
      (gi l w ((stdS p.K).vb (stdB p.K s)) x))).list (stdB p.K s) = _
    exact loc_list (gi_lpt H.w0 _ _)
  rw [h3] at h1
  exact h1

end Lift

/-! ### Equation (37) for the actual data -/

/-- The core part of the role `j` of the group `g` on the actual cell of `x`: the frozen coefficient sum over the core modes. -/
def ModeIn.A (𝔦 : ModeIn d' Prim l w 𝒢) {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S) (g : 𝒢) (s : ℕ) (x : ℝ)
    (j : Fin 4) (y : ℝ) : ℂ :=
  ∑ m ∈ coreM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
    ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)),
      𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) m * 𝔦.φ j y m

/-- **Equation (37), four core roles, for the mode construction** on all active cells outside the exceptional set of
Proposition 8.12. -/
theorem core4_data : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' l w 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) {E : Set ℝ} {Dd L : ℕ} {Cp θ η D R A₁ A₂ A : ℝ},
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E Cp b.NT j h t e) →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D → 1 ≤ L → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A →
    -- the pruning
    (∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j,
      ‖RR (cS_meas l w s (gi l w s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤ A₁ * gs w s) →
    (∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j, ‖cu (H.mΨ j) s (gi l w s x) (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J
      (1 / 8192) (stdB p.K s) x ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
        (𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs w s) →
    -- the cells and the kernels
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ), (∀ I ∈ cells, I.1 ∈ S) → (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker L D (nW x (gs w I.1) (ker I)) ∧ Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun q : ℝ × ℝ => ker I q.1 q.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖∑ g ∈ univ.filter (fun g => 𝔦.Ac g I.1 I.2),
        fourLinearLocalForm (gs w I.1) (ker I) (𝔦.A H g I.1 (lpt l w I.1 I.2))‖ ≤
      η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet p.D).card *
        cQ p0 θ (128 * cK L D) (cPl C p.dm p.H) Cp (bx A).toNat Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝔦.Ac g I.1 I.2).card : ℝ) *
        Er4 L D p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ (aMx p b A₁ A₂) b.Bβ (hup (1 / 8192) p.J).card p.D + 0) := by
  obtain ⟨C, Cres, hC, hCr, HP⟩ := core_four
  refine ⟨C, Cres, hC, hCr, ?_⟩
  intro d' Prim l w 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ E Dd L Cp θ η D R A₁ A₂ A HT hCp hNT hθ hθ1 hη hD hL1 hBβ hAA hZ hV
    cells ker hcS hcE hker hkc hkR
  obtain ⟨r1, r2⟩ := ModeIn.res4 H.O hcr
  refine HP (𝒟 := 𝔦.gd H fo τ) (𝔅 := p.bud X nB) (Am := aMx p b A₁ A₂) p.I₀ (ModeIn.gd_ok H hfo hτ) r1 r2 HT hCp hNT
    hθ hθ1 hη hD hL1 cells ker
    (fun I => ∑ g ∈ univ.filter (fun g => 𝔦.Ac g I.1 I.2), fourLinearLocalForm (gs w I.1) (ker I) (𝔦.A H g I.1 (lpt l w I.1 I.2)))
    (fun _ => 0) hcS hcE (fun _ _ => le_rfl) hker hkc hkR (fun I hI x hx => ?_) (Real.sqrt_nonneg _) hAA (am_le hL fo τ hZ hV) hBβ
    (co_le hL)
  -- the expansion into the groups
  refine le_trans ?_ (le_add_of_nonneg_right (le_refl (0 : ℝ)))
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun g hg => ?_))
  have hs := hcS I hI
  have hw := H.w0
  have e0 : gi l w I.1 (lpt l w I.1 I.2) = gi l w I.1 x := by rw [gi_lpt hw, hx]
  have e1 : gi l w ((stdS p.K).vb (stdB p.K I.1)) (lpt l w I.1 I.2) = gi l w ((stdS p.K).vb (stdB p.K I.1)) x :=
    gi_coarse hw (lpt_vb H hs) e0
  have e2 : 𝔦.A H g I.1 (lpt l w I.1 I.2) = 𝔦.A H g I.1 x := by
    funext j y
    unfold ModeIn.A coreM
    rw [loc_list e1, e1]
    refine sum_congr (filter_congr fun m _ => ?_) fun _ _ => rfl
    exact loc_core e1 p.J (1 / 8192) m
  rw [e2]
  rfl

/-- **Equation (37), three core roles, for the mode construction**, with the physical side arguments `sd` in the role `o`. -/
theorem core3_data : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' l w 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) (o : Fin 4) {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (_ : SideO (𝔦.gd H fo τ) sd) {E : Set ℝ} {Dd A₃ : ℕ}
      {Cp θ η D R A₁ A₂ A Sb : ℝ},
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E Cp b.NT j h t e) →
    -- the square budget of the side arguments along a path
    (∀ x, ∑ g, ∑ s ∈ S, (if (𝔦.gd H fo τ).ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) else 0) ≤ Cp) →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A →
    0 ≤ Sb → Sb ≤ A → (∀ g s x, 𝔦.Ac g s (gi l w s x) → sT0 x (gs w s) (sd g s (gi l w s x)) ≤ Sb) →
    -- the pruning
    (∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j,
      ‖RR (cS_meas l w s (gi l w s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤ A₁ * gs w s) →
    (∀ g s x, 𝔦.Ac g s (gi l w s x) → ∀ j, ‖cu (H.mΨ j) s (gi l w s x) (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J
      (1 / 8192) (stdB p.K s) x ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
        (𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs w s) →
    -- the cells and the kernels
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ), (∀ I ∈ cells, I.1 ∈ S) → (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker (A₃ + 1 + (A₃ + 2)) D (nW x (gs w I.1) (ker I)) ∧
      Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun q : ℝ × ℝ => ker I q.1 q.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖∑ g ∈ univ.filter (fun g => 𝔦.Ac g I.1 I.2),
        fourLinearLocalForm (gs w I.1) (ker I) (ins o (sd g I.1 I.2) fun k => 𝔦.A H g I.1 (lpt l w I.1 I.2) (o.succAbove k))‖ ≤
      η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet p.D).card *
        cQ p0 θ (256 * cE3 (A₃ + 1) A₃ D) (cPl C p.dm p.H) Cp (bx A).toNat Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝔦.Ac g I.1 I.2).card : ℝ) *
        Er3 A₃ p.I₀ D p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Sb (aMx p b A₁ A₂) b.Bβ (hup (1 / 8192) p.J).card p.D + 0) := by
  obtain ⟨C, Cres, hC, hCr, HP⟩ := core_three
  refine ⟨C, Cres, hC, hCr, ?_⟩
  intro d' Prim l w 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ o sd HS E Dd A₃ Cp θ η D R A₁ A₂ A Sb HT hsd hCp hNT hθ hθ1 hη hD hBβ
    hAA hSb0 hSA hSb hZ hV cells ker hcS hcE hker hkc hkR
  obtain ⟨r1, r2⟩ := ModeIn.res4 H.O hcr
  refine HP (𝒟 := 𝔦.gd H fo τ) (𝔅 := p.bud X nB) (Am := aMx p b A₁ A₂) p.I₀ (ModeIn.gd_ok H hfo hτ) o HS r1 r2 HT hsd
    hCp hNT hθ hθ1 hη hD cells ker
    (fun I => ∑ g ∈ univ.filter (fun g => 𝔦.Ac g I.1 I.2), fourLinearLocalForm (gs w I.1) (ker I)
      (ins o (sd g I.1 I.2) fun k => 𝔦.A H g I.1 (lpt l w I.1 I.2) (o.succAbove k)))
    (fun _ => 0) hcS hcE (fun _ _ => le_rfl) hker hkc hkR (fun I hI x hx => ?_) (Real.sqrt_nonneg _) hAA (am_le hL fo τ hZ hV) hBβ
    (co_le hL) hSb0 hSA hSb
  refine le_trans ?_ (le_add_of_nonneg_right (le_refl (0 : ℝ)))
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun g hg => ?_))
  have hs := hcS I hI
  have hw := H.w0
  have e0 : gi l w I.1 (lpt l w I.1 I.2) = gi l w I.1 x := by rw [gi_lpt hw, hx]
  have e1 : gi l w ((stdS p.K).vb (stdB p.K I.1)) (lpt l w I.1 I.2) = gi l w ((stdS p.K).vb (stdB p.K I.1)) x :=
    gi_coarse hw (lpt_vb H hs) e0
  have e2 : 𝔦.A H g I.1 (lpt l w I.1 I.2) = 𝔦.A H g I.1 x := by
    funext j y
    unfold ModeIn.A coreM
    rw [loc_list e1, e1]
    refine sum_congr (filter_congr fun m _ => ?_) fun _ _ => rfl
    exact loc_core e1 p.J (1 / 8192) m
  rw [e2]
  rfl

end

end TrilinearHilbert.Manuscript.Core
