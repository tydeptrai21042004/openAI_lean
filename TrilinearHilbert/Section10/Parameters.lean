/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Classical.MaximalTheorems
import TrilinearHilbert.Section08.Leaf
import TrilinearHilbert.Section10.ActiveEstimate

/-!
# Section 10.3: the parameters; Theorem 2.2 and Proposition 2.3

## Contents

1. Section 10.3: the class of the powered costs
2. Section 10.3: the budgets as functions of the accuracy, the delay and the pads
3. Section 10.3: the numerical errors of the core estimates
4. Section 10.3: the tolerances
5. Section 10.3: the size of the powered costs of the core estimates
6. Section 10.3: the order of the parameters (pp. 91-92)
7. Section 10.2: the estimate on retained cells from the numerical conditions
8. Section 10.3: the parameters for one leaf
9. Section 10.3: the size of the free parameters of a leaf
10. Section 10.3: the choice of the parameters
11. Proposition 2.3 and Theorem 2.2 (pp. 4-5)
-/

/-!
# Section 10.3: the class of the powered costs

* `WP ℓ P f` — `f` is at most a small overhead times a fixed power of the number `P` of pads: `f ≤ exp(C (1 + ℓ)^C) P^C`; closed under sums, products and
  fixed powers, also real ones;
* `Ix` — the triples `(x, K, P)` of an accuracy, a delay and a number of pads, with the scales `ℓ = log(1 + x)` and `y = x + P`;
* `Ix.po_wp`, `Ix.po_ov`, `Ix.lg_ov` — a polynomial in `y` is in the class, a polynomial in `x` is a small overhead, and so is the logarithm of a
  quasipolynomial in `x`;
* `Ix.po_y`, `Ix.lgy_ov` — a polynomial in `y` is quasipolynomial in `x`, so that its logarithm is a small overhead.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Quasi (qp qp_mono one_le_qp qp_pos qp_mul nat_le_qp exponent_mono)

noncomputable section

section Cls

variable {ι : Type*} {ℓ P f g : ι → ℝ}

/-- **The class of the powered costs.** -/
def WP (ℓ P f : ι → ℝ) : Prop := ∃ C : ℕ, ∀ i, f i ≤ qp C (ℓ i) * P i ^ C

theorem WP.mono (hf : WP ℓ P f) (h : ∀ i, g i ≤ f i) : WP ℓ P g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (h i).trans (hC i)⟩

/-- The bounds grow with the exponent. -/
theorem wp_mono {C C' : ℕ} (h : C ≤ C') {l p : ℝ} (hl : 0 ≤ l) (hp : 1 ≤ p) : qp C l * p ^ C ≤ qp C' l * p ^ C' :=
  mul_le_mul (qp_mono h hl) (pow_le_pow_right₀ hp h) (pow_nonneg (by linarith) _) (qp_pos _ _).le

theorem wp_nonneg (C : ℕ) (l : ℝ) {p : ℝ} (hp : 1 ≤ p) : 0 ≤ qp C l * p ^ C := mul_nonneg (qp_pos _ _).le (pow_nonneg (by linarith) _)

variable (hℓ : ∀ i, 0 ≤ ℓ i) (hP : ∀ i, 1 ≤ P i)
include hℓ hP

theorem QP.wp (hf : QP ℓ f) : WP ℓ P f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (hC i).trans (le_mul_of_one_le_right (qp_pos _ _).le (one_le_pow₀ (hP i)))⟩

theorem WP.const (a : ℝ) : WP ℓ P fun _ => a := QP.wp hℓ hP (QP.const hℓ a)

theorem WP.pads : WP ℓ P P := by
  refine ⟨1, fun i => ?_⟩
  rw [pow_one]
  exact le_mul_of_one_le_left (by linarith [hP i]) (one_le_qp 1 (hℓ i))

theorem WP.add (hf : WP ℓ P f) (hg : WP ℓ P g) : WP ℓ P fun i => f i + g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨2 + (C + C'), fun i => ?_⟩
  have h1 := (hC i).trans (wp_mono (Nat.le_add_right C C') (hℓ i) (hP i))
  have h2 := (hC' i).trans (wp_mono (Nat.le_add_left C' C) (hℓ i) (hP i))
  have h3 : (2 : ℝ) ≤ qp 2 (ℓ i) := by exact_mod_cast nat_le_qp 2 (hℓ i)
  have h4 := wp_nonneg (C + C') (ℓ i) (hP i)
  have h5 : 2 * (qp (C + C') (ℓ i) * P i ^ (C + C')) ≤ qp 2 (ℓ i) * (qp (C + C') (ℓ i) * P i ^ (C + C')) := mul_le_mul_of_nonneg_right h3 h4
  have h6 : qp 2 (ℓ i) * (qp (C + C') (ℓ i) * P i ^ (C + C')) ≤ qp (2 + (C + C')) (ℓ i) * P i ^ (2 + (C + C')) := by
    rw [← mul_assoc]
    exact mul_le_mul (qp_mul 2 (C + C') (hℓ i)) (pow_le_pow_right₀ (hP i) (Nat.le_add_left _ _)) (pow_nonneg (by linarith [hP i]) _) (qp_pos _ _).le
  linarith

theorem WP.mul (hf : WP ℓ P f) (hg : WP ℓ P g) (g0 : ∀ i, 0 ≤ g i) : WP ℓ P fun i => f i * g i := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun i => ?_⟩
  have h1 := mul_le_mul (hC i) (hC' i) (g0 i) (wp_nonneg C (ℓ i) (hP i))
  refine h1.trans ?_
  have e : qp C (ℓ i) * P i ^ C * (qp C' (ℓ i) * P i ^ C') = qp C (ℓ i) * qp C' (ℓ i) * P i ^ (C + C') := by
    rw [pow_add]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (qp_mul C C' (hℓ i)) (pow_nonneg (by linarith [hP i]) _)

/-- A fixed power. -/
theorem WP.npow (hf : WP ℓ P f) (f0 : ∀ i, 0 ≤ f i) : ∀ n : ℕ, WP ℓ P fun i => f i ^ n
  | 0 => (WP.const hℓ hP 1).mono fun i => le_of_eq (pow_zero _)
  | n + 1 => (WP.mul hℓ hP (WP.npow hf f0 n) hf f0).mono fun i => le_of_eq (pow_succ _ _)

/-- A fixed real power. -/
theorem WP.rpow (hf : WP ℓ P f) (f0 : ∀ i, 0 ≤ f i) {s : ℝ} (hs : 0 ≤ s) : WP ℓ P fun i => f i ^ s := by
  refine (WP.npow hℓ hP (WP.add hℓ hP (WP.const hℓ hP 1) hf) (fun i => by linarith [f0 i]) ⌈s⌉₊).mono fun i => ?_
  have h1 : (1 : ℝ) ≤ 1 + f i := by linarith [f0 i]
  calc f i ^ s ≤ (1 + f i) ^ s := Real.rpow_le_rpow (f0 i) (by linarith) hs
    _ ≤ (1 + f i) ^ ((⌈s⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil s)
    _ = (1 + f i) ^ ⌈s⌉₊ := Real.rpow_natCast _ _

end Cls

/-! ### The accuracy, the delay and the pads -/

/-- **The triples of an accuracy, a delay and a number of pads.** -/
def Ix : Type := {q : ℝ × ℕ × ℕ // 1 ≤ q.2.1 ∧ (q.2.1 : ℝ) ≤ q.1 ∧ 2 ≤ q.2.2 ∧ (q.2.2 : ℝ) ≤ Real.exp q.1}

namespace Ix

/-- The accuracy. -/
def x (i : Ix) : ℝ := i.1.1

/-- The delay. -/
def K (i : Ix) : ℕ := i.1.2.1

/-- The number of pads. -/
def P (i : Ix) : ℕ := i.1.2.2

/-- The number of pads as a real number. -/
def pr (i : Ix) : ℝ := (i.P : ℝ)

/-- The scale of the budgets. -/
def y (i : Ix) : ℝ := i.x + i.P

/-- The scale of the small overheads. -/
def l (i : Ix) : ℝ := Real.log (1 + i.x)

theorem K1 (i : Ix) : 1 ≤ i.K := i.2.1

theorem Kx (i : Ix) : (i.K : ℝ) ≤ i.x := i.2.2.1

theorem P2 (i : Ix) : 2 ≤ i.P := i.2.2.2.1

theorem Px (i : Ix) : (i.P : ℝ) ≤ Real.exp i.x := i.2.2.2.2

theorem x1 (i : Ix) : 1 ≤ i.x := by
  have h : (1 : ℝ) ≤ i.K := by exact_mod_cast i.K1
  exact h.trans i.Kx

theorem x0 (i : Ix) : 0 ≤ i.x := zero_le_one.trans i.x1

theorem pr2 (i : Ix) : 2 ≤ i.pr := by
  have h : (2 : ℝ) ≤ (i.P : ℝ) := by exact_mod_cast i.P2
  exact h

theorem pr1 (i : Ix) : 1 ≤ i.pr := by linarith [i.pr2]

theorem y0 (i : Ix) : 0 ≤ i.y := add_nonneg i.x0 (Nat.cast_nonneg _)

theorem xy (i : Ix) : i.x ≤ i.y := le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem l0 (i : Ix) : 0 ≤ i.l := Real.log_nonneg (by linarith [i.x0])

theorem exp_l (i : Ix) : Real.exp i.l = 1 + i.x := Real.exp_log (by linarith [i.x0])

variable {f : Ix → ℝ}

/-- The accuracy is a small overhead. -/
theorem x_ov : QP l fun i => 1 + i.x := by
  refine ⟨1, fun i => ?_⟩
  show 1 + i.x ≤ qp 1 i.l
  rw [← exp_l i]
  unfold Quasi.qp
  refine Real.exp_le_exp.2 ?_
  rw [Nat.cast_one, one_mul, pow_one]
  linarith

/-- **A polynomial in the accuracy is a small overhead.** -/
theorem po_ov (hf : PO x f) : QP l f := by
  obtain ⟨C, hC⟩ := hf
  exact QP.mono (QP.mul l0 (QP.const l0 (C : ℝ)) (QP.sq l0 x_ov (fun i => by linarith [i.x0]) C) fun i => pow_nonneg (by linarith [i.x0]) C) hC

/-- The logarithm of a quasipolynomial in the accuracy is a small overhead. -/
theorem lg_ov (hf : QP x f) (f0 : ∀ i, 0 < f i) : QP l fun i => Real.log (f i) := po_ov (QP.lg hf f0)

/-- The sum of the accuracy and of the pads against their product. -/
theorem y_le (i : Ix) : 1 + i.y ≤ 2 * ((1 + i.x) * i.pr) := by
  have h1 := i.x0
  have h2 := i.pr1
  have h3 : (1 + i.x) * 1 ≤ (1 + i.x) * i.pr := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 1 * i.pr ≤ (1 + i.x) * i.pr := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : i.y = i.x + i.pr := rfl
  linarith

/-- **A polynomial in `y` is a small overhead times a power of the number of pads.** -/
theorem po_wp (hf : PO y f) : WP l pr f := by
  obtain ⟨C, hC⟩ := hf
  have n1 : ∀ i : Ix, 0 ≤ (1 + i.x) * i.pr := fun i => mul_nonneg (by linarith [i.x0]) (by linarith [i.pr1])
  have h1 : WP l pr fun i => 2 * ((1 + i.x) * i.pr) :=
    WP.mul l0 pr1 (WP.const l0 pr1 2) (WP.mul l0 pr1 (QP.wp l0 pr1 x_ov) (WP.pads l0 pr1) fun i => by linarith [i.pr1]) n1
  have h2 := WP.mul l0 pr1 (WP.const l0 pr1 (C : ℝ)) (WP.npow l0 pr1 h1 (fun i => mul_nonneg zero_le_two (n1 i)) C)
    fun i => pow_nonneg (mul_nonneg zero_le_two (n1 i)) C
  refine h2.mono fun i => (hC i).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.y0]) i.y_le C) (Nat.cast_nonneg _)

theorem ov_wp (hf : QP l f) : WP l pr f := QP.wp l0 pr1 hf

/-- A quasipolynomial in `x` is one in `y`. -/
theorem qp_xy (hf : QP x f) : QP y f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (hC i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.x0]) (by linarith [i.xy]) C)
    (Nat.cast_nonneg C)))⟩

theorem po_xy (hf : PO x f) : PO y f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => (hC i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.x0]) (by linarith [i.xy]) C) (Nat.cast_nonneg C))⟩

/-- **A polynomial in `y` is quasipolynomial in `x`**, since `P ≤ e^x`. -/
theorem po_y (hf : PO y f) : QP x f := by
  obtain ⟨C, hC⟩ := hf
  have h1 : QP x fun i : Ix => 1 + i.x := PO.qp ⟨1, fun i => by
    rw [Nat.cast_one, one_mul, pow_one]⟩
  have h2 : QP x fun i : Ix => i.pr := ⟨1, fun i => i.Px.trans (Real.exp_le_exp.2 (by
    rw [Nat.cast_one, one_mul, pow_one]
    linarith))⟩
  have n1 : ∀ i : Ix, 0 ≤ (1 + i.x) * i.pr := fun i => mul_nonneg (by linarith [i.x0]) (by linarith [i.pr1])
  have h3 := QP.mul x0 (QP.const x0 2) (QP.mul x0 h1 h2 fun i => by linarith [i.pr1]) n1
  have h4 := QP.mul x0 (QP.const x0 (C : ℝ)) (QP.sq x0 h3 (fun i => mul_nonneg zero_le_two (n1 i)) C) fun i => pow_nonneg (mul_nonneg zero_le_two (n1 i)) C
  refine QP.mono h4 fun i => (hC i).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.y0]) i.y_le C) (Nat.cast_nonneg _)

/-- The logarithm of a polynomial in `y` is a small overhead. -/
theorem lgy_ov (hf : PO y f) (f0 : ∀ i, 0 < f i) : QP l fun i => Real.log (f i) := lg_ov (po_y hf) f0

/-- The binary logarithm of a natural number that is quasipolynomial in `x`. -/
theorem clog_po {n : Ix → ℕ} (hn : QP x fun i => (n i : ℝ)) : PO x fun i => ((Nat.clog 2 (n i) : ℕ) : ℝ) := by
  refine PO.mono (QP.c2 x0 hn) fun i => le_of_eq ?_
  unfold c2
  rw [Nat.ceil_natCast]

/-- The same on the scale `ℓ`. -/
theorem clog_pl {n : Ix → ℕ} (hn : QP l fun i => (n i : ℝ)) : PO l fun i => ((Nat.clog 2 (n i) : ℕ) : ℝ) := by
  refine PO.mono (QP.c2 l0 hn) fun i => le_of_eq ?_
  unfold c2
  rw [Nat.ceil_natCast]

end Ix

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the budgets as functions of the accuracy, the delay and the pads

* `Par.N, D, mw, dq, NG, Mt` — the budgets of the main columns: quasipolynomial, or polynomial, in the accuracy `x` alone;
* `Par.W, Az, κ, Bβ, NT` — the budgets which see the number of pads: quasipolynomial in `y = x + P`;
* `Par.bd`, `Par.cr` — the budgets of the localized outputs and the resolution constant;
* **`κ_y`** — the accuracy of the gauges is quasipolynomial in `y`; its exponent is known before the constant of the mode construction.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Quasi (qp qp_mono one_le_qp qp_pos)
open Sec6 (dL dM nV kL d_bound nV_qp)
open Sec7 (cB one_le_cB)
open Sec10 (Hs Ms sizes)

noncomputable section

/-- A square root against its argument. -/
theorem sqrt_le_one_add {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a ≤ 1 + a := by
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h1 := sq_nonneg a
  have h2 : (1 + a) ^ 2 = 1 + 2 * a + a ^ 2 := by ring
  rw [h2]
  linarith

namespace Par

variable (m d1 K₁ c₀ C : ℕ) (Cres : ℝ)

/-- The number of leaves is at most `Ls`. -/
def Ls (i : Ix) : ℕ := (dL d1 (Hs m i.K)) ^ 30

/-- The number of main columns at a cell. -/
def N (i : Ix) : ℝ := 4 * (Hs m i.K : ℝ) + qp K₁ i.x

/-- The budget of the main columns. -/
def D (i : Ix) : ℝ := max (max 2 (cB 5 (Hs m i.K) + 1)) (max (N m K₁ i) (max (Real.exp i.K) 1))

/-- The length of the words. -/
def mw (i : Ix) : ℕ := Nat.clog 2 (Ls m d1 i) + 1

/-- The dimension of the horizontal parameters. -/
def dq (i : Ix) : ℕ := dM (Hs m i.K) + dM (Hs m i.K)

/-- The multiplicity of the separated groups. -/
def NG (i : Ix) : ℕ := 4 * ((dL d1 (Hs m i.K) + nV (Hs m i.K) + 2) ^ 10 * (4 * Hs m i.K + ⌊qp K₁ i.x⌋₊))

/-- The multiplicity of the uses. -/
def Mt (i : Ix) : ℕ := nV (Hs m i.K) * Ms m i.K

/-- The inverse private weights. -/
def W (i : Ix) : ℝ := qp (c₀ + c₀) i.y

/-- The mean square of the frozen outputs. -/
def Az (i : Ix) : ℝ := N m K₁ i * W c₀ i * ((2 : ℝ) ^ 2 * 1) * D m K₁ i ^ 2

/-- The accuracy of the gauges. -/
def κ (i : Ix) : ℝ := 1 + 2 * ((1 + W c₀ i * N m K₁ i) * (Az m K₁ c₀ i * (Mt m i : ℝ)))

/-- The bound for the coefficient sums. -/
def Bβ (i : Ix) : ℝ := Real.sqrt (N m K₁ i * W c₀ i * Az m K₁ c₀ i) * qp C i.y

/-- The multiplicity of the tests. -/
def NT (i : Ix) : ℕ := NG m d1 K₁ i * ⌈qp C i.y⌉₊

/-- The budgets of the localized outputs. -/
def bd (i : Ix) : LBud where
  D := D m K₁ i
  ρ := 2
  Θ := 2
  Φ := 1
  Bβ := Bβ m K₁ c₀ C i
  m := mw m d1 i
  NG := NG m d1 K₁ i
  NT := NT m d1 K₁ C i

/-- The resolution constant. -/
def cr (i : Ix) : ℝ := Cres * ((dq m i : ℝ) + 1) ^ 2

/-! ### Signs -/

theorem Hs2 (i : Ix) : 2 ≤ Hs m i.K := (sizes m i.K1 i.Kx).1

theorem N1 (i : Ix) : 1 ≤ N m K₁ i := by
  have h1 := one_le_qp K₁ i.x0
  have h2 : (0 : ℝ) ≤ (Hs m i.K : ℝ) := Nat.cast_nonneg _
  unfold N
  linarith

theorem D2 (i : Ix) : 2 ≤ D m K₁ i := (le_max_left _ _).trans (le_max_left _ _)

theorem Dc (i : Ix) : cB 5 (Hs m i.K) + 1 ≤ D m K₁ i := (le_max_right _ _).trans (le_max_left _ _)

theorem DN (i : Ix) : N m K₁ i ≤ D m K₁ i := (le_max_left _ _).trans (le_max_right _ _)

theorem De (i : Ix) : max (Real.exp i.K) 1 ≤ D m K₁ i := (le_max_right _ _).trans (le_max_right _ _)

theorem Ls1 (i : Ix) : 1 ≤ Ls m d1 i := Nat.one_le_pow _ _ (by have := (Sec6.dL_facts d1 (Hs m i.K)).2.1; omega)

theorem W1 (i : Ix) : 1 ≤ W c₀ i := one_le_qp _ i.y0

theorem Az0 (i : Ix) : 0 ≤ Az m K₁ c₀ i :=
  mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (N1 m K₁ i)) (zero_le_one.trans (W1 c₀ i))) (by norm_num)) (sq_nonneg _)

theorem κ1 (i : Ix) : 1 ≤ κ m K₁ c₀ i :=
  le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans (W1 c₀ i))
    (zero_le_one.trans (N1 m K₁ i)))) (mul_nonneg (Az0 m K₁ c₀ i) (Nat.cast_nonneg _))))

theorem Bβ0 (i : Ix) : 0 ≤ Bβ m K₁ c₀ C i := mul_nonneg (Real.sqrt_nonneg _) (qp_pos _ _).le

/-! ### Sizes in the accuracy -/

theorem hs_x : QP Ix.x fun i => (Hs m i.K : ℝ) := ⟨m + 10, fun i => (sizes m i.K1 i.Kx).2.1⟩

theorem ms_x : QP Ix.x fun i => (Ms m i.K : ℝ) := ⟨m + 10, fun i => (sizes m i.K1 i.Kx).2.2.1⟩

include m in
theorem ek_x : QP Ix.x fun i => Real.exp (i.K : ℝ) := ⟨m + 10, fun i => (sizes m i.K1 i.Kx).2.2.2.1⟩

theorem nv_x : QP Ix.x fun i => (nV (Hs m i.K) : ℝ) := ⟨m + 10 + 7, fun i => nV_qp i.x0 (sizes m i.K1 i.Kx).2.1⟩

/-- **The number of leaves is polynomial in the accuracy.** -/
theorem ls_x : PO Ix.x fun i => (Ls m d1 i : ℝ) := ⟨kL d1 (m + 10), fun i => d_bound d1 i.x0 (sizes m i.K1 i.Kx).2.1⟩

theorem dl_x : PO Ix.x fun i => (dL d1 (Hs m i.K) : ℝ) :=
  PO.mono (ls_x m d1) fun i => Nat.cast_le.2 (Nat.le_self_pow (by norm_num) _)

theorem N_x : QP Ix.x (N m K₁) :=
  QP.add Ix.x0 (QP.mul Ix.x0 (QP.const Ix.x0 4) (hs_x m) fun _ => Nat.cast_nonneg _) ⟨K₁, fun _ => le_rfl⟩

theorem hsl_x : PO Ix.x fun i => Real.log (Hs m i.K : ℝ) :=
  QP.lg (hs_x m) fun i => Nat.cast_pos.2 (by have := Hs2 m i; omega)

theorem cb_x : QP Ix.x fun i => cB 5 (Hs m i.K) := by
  have h1 : PO Ix.x fun i => ((⌊Real.log (Hs m i.K : ℝ)⌋₊ : ℕ) : ℝ) :=
    PO.mono (hsl_x m) fun i => Nat.floor_le (Real.log_natCast_nonneg _)
  have h2 : QP Ix.x fun i => 2 * (Hs m i.K : ℝ) + 1 :=
    QP.add Ix.x0 (QP.mul Ix.x0 (QP.const Ix.x0 2) (hs_x m) fun _ => Nat.cast_nonneg _) (QP.const Ix.x0 1)
  have h3 : ∀ i : Ix, 0 ≤ 2 * (Hs m i.K : ℝ) + 1 := fun i => add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one
  exact QP.mul Ix.x0 (QP.pow Ix.x0 h2 h3 h1) (QP.sq Ix.x0 (hs_x m) (fun _ => Nat.cast_nonneg _) 5) fun _ => pow_nonneg (Nat.cast_nonneg _) 5

theorem D_x : QP Ix.x (D m K₁) :=
  QP.max Ix.x0 (QP.max Ix.x0 (QP.const Ix.x0 2) (QP.add Ix.x0 (cb_x m) (QP.const Ix.x0 1)))
    (QP.max Ix.x0 (N_x m K₁) (QP.max Ix.x0 (ek_x m) (QP.const Ix.x0 1)))

theorem dq_x : PO Ix.x fun i => (dq m i : ℝ) := by
  have h1 : QP Ix.x fun i => ((3 * Hs m i.K : ℕ) : ℝ) := QP.nmul Ix.x0 (QP.nat Ix.x0 3) (hs_x m)
  have h2 : PO Ix.x fun i => Real.log ((3 * Hs m i.K : ℕ) : ℝ) :=
    QP.lg h1 fun i => Nat.cast_pos.2 (by have := Hs2 m i; omega)
  have h3 : PO Ix.x fun i => (dM (Hs m i.K) : ℝ) := PO.mono h2 fun i => Nat.floor_le (Real.log_natCast_nonneg _)
  exact PO.nadd Ix.x0 h3 h3

theorem NG_x : QP Ix.x fun i => (NG m d1 K₁ i : ℝ) := by
  have h1 : QP Ix.x fun i => ((dL d1 (Hs m i.K) + nV (Hs m i.K) + 2 : ℕ) : ℝ) :=
    QP.nadd Ix.x0 (QP.nadd Ix.x0 (dl_x m d1).qp (nv_x m)) (QP.nat Ix.x0 2)
  have h2 : QP Ix.x fun i => ((⌊qp K₁ i.x⌋₊ : ℕ) : ℝ) := ⟨K₁, fun i => Nat.floor_le (qp_pos _ _).le⟩
  exact QP.nmul Ix.x0 (QP.nat Ix.x0 4) (QP.nmul Ix.x0 (QP.npow Ix.x0 h1 (PO.nat Ix.x0 10))
    (QP.nadd Ix.x0 (QP.nmul Ix.x0 (QP.nat Ix.x0 4) (hs_x m)) h2))

theorem Mt_x : QP Ix.x fun i => (Mt m i : ℝ) := QP.nmul Ix.x0 (nv_x m) (ms_x m)

/-! ### Sizes in `y` -/

theorem W_y : QP Ix.y (W c₀) := ⟨c₀ + c₀, fun _ => le_rfl⟩

theorem Az_y : QP Ix.y (Az m K₁ c₀) :=
  QP.mul Ix.y0 (QP.mul Ix.y0 (QP.mul Ix.y0 (Ix.qp_xy (N_x m K₁)) (W_y c₀) fun i => zero_le_one.trans (W1 c₀ i)) (QP.const Ix.y0 ((2 : ℝ) ^ 2 * 1))
    fun _ => by norm_num) (QP.sq Ix.y0 (Ix.qp_xy (D_x m K₁)) (fun i => by linarith [D2 m K₁ i]) 2) fun i => sq_nonneg _

/-- **The accuracy of the gauges** is quasipolynomial in `y`. -/
theorem κ_y : QP Ix.y (κ m K₁ c₀) := by
  have h1 : QP Ix.y fun i => 1 + W c₀ i * N m K₁ i :=
    QP.add Ix.y0 (QP.const Ix.y0 1) (QP.mul Ix.y0 (W_y c₀) (Ix.qp_xy (N_x m K₁)) fun i => zero_le_one.trans (N1 m K₁ i))
  have h2 : QP Ix.y fun i => Az m K₁ c₀ i * (Mt m i : ℝ) := QP.mul Ix.y0 (Az_y m K₁ c₀) (Ix.qp_xy (Mt_x m)) fun _ => Nat.cast_nonneg _
  have h20 : ∀ i, 0 ≤ Az m K₁ c₀ i * (Mt m i : ℝ) := fun i => mul_nonneg (Az0 m K₁ c₀ i) (Nat.cast_nonneg _)
  have h10 : ∀ i, 0 ≤ 1 + W c₀ i * N m K₁ i := fun i =>
    add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans (W1 c₀ i)) (zero_le_one.trans (N1 m K₁ i)))
  exact QP.add Ix.y0 (QP.const Ix.y0 1) (QP.mul Ix.y0 (QP.const Ix.y0 2) (QP.mul Ix.y0 h1 h2 h20) fun i => mul_nonneg (h10 i) (h20 i))

theorem Bβ_y : QP Ix.y (Bβ m K₁ c₀ C) := by
  have h1 : QP Ix.y fun i => N m K₁ i * W c₀ i * Az m K₁ c₀ i :=
    QP.mul Ix.y0 (QP.mul Ix.y0 (Ix.qp_xy (N_x m K₁)) (W_y c₀) fun i => zero_le_one.trans (W1 c₀ i)) (Az_y m K₁ c₀) fun i => Az0 m K₁ c₀ i
  have h10 : ∀ i, 0 ≤ N m K₁ i * W c₀ i * Az m K₁ c₀ i := fun i =>
    mul_nonneg (mul_nonneg (zero_le_one.trans (N1 m K₁ i)) (zero_le_one.trans (W1 c₀ i))) (Az0 m K₁ c₀ i)
  have h2 : QP Ix.y fun i => Real.sqrt (N m K₁ i * W c₀ i * Az m K₁ c₀ i) := by
    refine QP.mono (QP.add Ix.y0 (QP.const Ix.y0 1) h1) fun i => ?_
    exact sqrt_le_one_add (h10 i)
  exact QP.mul Ix.y0 h2 ⟨C, fun _ => le_rfl⟩ fun _ => (qp_pos _ _).le

theorem cr_y : QP Ix.y (cr m Cres) := by
  have h1 : QP Ix.y fun i => ((dq m i : ℝ) + 1) ^ 2 :=
    QP.sq Ix.y0 (QP.add Ix.y0 (Ix.po_xy (dq_x m)).qp (QP.const Ix.y0 1)) (fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) 2
  exact QP.mul Ix.y0 (QP.const Ix.y0 Cres) h1 fun _ => sq_nonneg _

theorem Dp_y : QP Ix.y fun i => ((⌈qp C i.y⌉₊ : ℕ) : ℝ) := ⟨C + 3, fun i => ceil_qp C i.y0⟩

theorem NT_y : QP Ix.y fun i => (NT m d1 K₁ C i : ℝ) := QP.nmul Ix.y0 (Ix.qp_xy (NG_x m d1 K₁)) (Dp_y C)

/-! ### Small overheads -/

theorem mw_l : PO Ix.l fun i => (mw m d1 i : ℝ) :=
  PO.nadd Ix.l0 (Ix.clog_pl (Ix.po_ov (ls_x m d1))) (PO.nat Ix.l0 1)

theorem logD_l : QP Ix.l fun i => Real.log (2 * D m K₁ i) :=
  Ix.lg_ov (QP.mul Ix.x0 (QP.const Ix.x0 2) (D_x m K₁) fun i => by linarith [D2 m K₁ i]) fun i => by linarith [D2 m K₁ i]

theorem logN_l : QP Ix.l fun i => Real.log (N m K₁ i) := Ix.lg_ov (N_x m K₁) fun i => by linarith [N1 m K₁ i]

theorem K_l : QP Ix.l fun i => (i.K : ℝ) := QP.mono Ix.x_ov fun i => by linarith [i.Kx]

end Par

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the numerical errors of the core estimates

* **`er4_le`**, **`er3_le`** — the errors `Er4`, `Er3` are at most the common tolerance `δ` times a factor which does not contain the tolerances;
* `tol_sq` — the tolerance of almost orthogonality absorbs the coefficient sums;
* `half_exp` — `2 (T + 1) e^{-T} ≤ 4 e^{-T/2}`: the number of shells is absorbed by half of the exponent.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes MeanZero Components Freq

noncomputable section

/-- The factor of the error with four core roles, for one derivative. -/
def F4 (D Cf Am Bβ : ℝ) (Hn N : ℕ) : ℝ :=
  4 * (Hn * ((N : ℝ) ^ 4 * (cK 1 D * Am ^ 4 + cK 1 D * Am ^ 3))) + (124 * D + (16 * Real.pi * D + 4 * D) * Cf ^ 5) * Bβ ^ 4

/-- The factor of the error with three core roles, for `A = 1`. -/
def F3 (D Cf Sb Am Bβ : ℝ) (Hn N : ℕ) : ℝ :=
  8 * (Hn * ((N : ℝ) ^ 3 * (cE3 (1 + 1) 1 D * ((1 + Sb) + 2 * Sb) * Am ^ 3 + cE3 (1 + 1) 1 D * (Sb * Am ^ 2)))) +
    2 * ((62 * D + (8 * Real.pi * D + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1))) * Cf ^ 5) * Sb) * Bβ ^ 3

theorem F4_nonneg {D Cf Am Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hC : 0 ≤ Cf) (hA : 0 ≤ Am) (hB : 0 ≤ Bβ) : 0 ≤ F4 D Cf Am Bβ Hn N := by
  have h1 : 0 ≤ cK 1 D := cK_nonneg hD
  have h2 := Real.pi_pos.le
  unfold F4
  positivity

theorem F3_nonneg {D Cf Sb Am Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hC : 0 ≤ Cf) (hS : 0 ≤ Sb) (hA : 0 ≤ Am) (hB : 0 ≤ Bβ) : 0 ≤ F3 D Cf Sb Am Bβ Hn N := by
  have h1 : 0 ≤ cK (1 + 1 + (1 + 2)) D := cK_nonneg hD
  have h2 := Real.pi_pos.le
  have h3 : 0 ≤ cE3 (1 + 1) 1 D := cE3_nonneg hD
  unfold F3
  positivity

theorem F4_mono {D Cf A A' Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hC : 0 ≤ Cf) (hA : 0 ≤ A) (h : A ≤ A') (hB : 0 ≤ Bβ) :
    F4 D Cf A Bβ Hn N ≤ F4 D Cf A' Bβ Hn N := by
  have h1 : 0 ≤ cK 1 D := cK_nonneg hD
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 4) h1
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 3) h1
  unfold F4
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h4 h3)
    (pow_nonneg (Nat.cast_nonneg _) 4)) (Nat.cast_nonneg _)) (by norm_num)) le_rfl

theorem F3_mono {D Cf Sb A A' Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hC : 0 ≤ Cf) (hS : 0 ≤ Sb) (hA : 0 ≤ A) (h : A ≤ A') (hB : 0 ≤ Bβ) :
    F3 D Cf Sb A Bβ Hn N ≤ F3 D Cf Sb A' Bβ Hn N := by
  have h1 : 0 ≤ cE3 (1 + 1) 1 D := cE3_nonneg hD
  have h2 : 0 ≤ cE3 (1 + 1) 1 D * ((1 + Sb) + 2 * Sb) := mul_nonneg h1 (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 3) h2
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 2) hS) h1
  unfold F3
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h4 h3)
    (pow_nonneg (Nat.cast_nonneg _) 3)) (Nat.cast_nonneg _)) (by norm_num)) le_rfl

/-- **The error with four core roles** against the common tolerance. -/
theorem er4_le {D U ε e Cf τ Am Bβ δ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hε : 0 ≤ ε) (he : 0 ≤ e) (hCf : 1 ≤ Cf) (hτ : 0 ≤ τ) (hA : 0 ≤ Am)
    (hβ : 0 ≤ Bβ) (d1 : 1 / U ≤ δ) (d2 : ε ≤ δ) (d3 : e ≤ δ) (d4 : τ ≤ δ) : |Er4 1 D U ε e Cf τ Am Bβ Hn N| ≤ δ * F4 D Cf Am Bβ Hn N := by
  rw [abs_of_nonneg (Er4_nonneg hD hU hε he hCf hτ hA hβ)]
  have hc : 0 ≤ cK 1 D := cK_nonneg hD
  have hp := Real.pi_pos.le
  have hC5 : 0 ≤ Cf ^ 5 := pow_nonneg (by linarith) 5
  have k1 : cK 1 D / U * Am ^ 4 ≤ δ * (cK 1 D * Am ^ 4) := by
    have g1 : cK 1 D / U * Am ^ 4 = 1 / U * (cK 1 D * Am ^ 4) := by ring
    rw [g1]
    exact mul_le_mul_of_nonneg_right d1 (mul_nonneg hc (pow_nonneg hA 4))
  have k2 : cK 1 D * (τ * Am ^ 3) ≤ δ * (cK 1 D * Am ^ 3) := by
    have g1 : cK 1 D * (τ * Am ^ 3) = τ * (cK 1 D * Am ^ 3) := by ring
    rw [g1]
    exact mul_le_mul_of_nonneg_right d4 (mul_nonneg hc (pow_nonneg hA 3))
  have k3 : (Hn : ℝ) * ((N : ℝ) ^ 4 * (cK 1 D / U * Am ^ 4 + cK 1 D * (τ * Am ^ 3))) ≤
      Hn * ((N : ℝ) ^ 4 * (δ * (cK 1 D * Am ^ 4) + δ * (cK 1 D * Am ^ 3))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add k1 k2) (pow_nonneg (Nat.cast_nonneg _) 4)) (Nat.cast_nonneg _)
  have k4 : 124 * D * e ≤ δ * (124 * D) := by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left d3 (by linarith)
  have k5 : errF 1 D ε U ≤ δ * (16 * Real.pi * D + 4 * D) := by
    have g1 : errF 1 D ε U = ε * (16 * Real.pi * D) + 1 / U * (4 * D) := by
      unfold errF
      rw [pow_one]
      ring
    have g2 : 0 ≤ 16 * Real.pi * D := by positivity
    rw [g1]
    have g3 := mul_le_mul_of_nonneg_right d2 g2
    have g4 := mul_le_mul_of_nonneg_right d1 (by linarith : 0 ≤ 4 * D)
    have g5 : δ * (16 * Real.pi * D + 4 * D) = δ * (16 * Real.pi * D) + δ * (4 * D) := by ring
    rw [g5]
    exact add_le_add g3 g4
  have k6 : (124 * D * e + errF 1 D ε U * Cf ^ 5) * Bβ ^ 4 ≤ (δ * (124 * D) + δ * (16 * Real.pi * D + 4 * D) * Cf ^ 5) * Bβ ^ 4 :=
    mul_le_mul_of_nonneg_right (add_le_add k4 (mul_le_mul_of_nonneg_right k5 hC5)) (pow_nonneg hβ 4)
  have e1 : δ * F4 D Cf Am Bβ Hn N = 4 * (Hn * ((N : ℝ) ^ 4 * (δ * (cK 1 D * Am ^ 4) + δ * (cK 1 D * Am ^ 3)))) +
      (δ * (124 * D) + δ * (16 * Real.pi * D + 4 * D) * Cf ^ 5) * Bβ ^ 4 := by
    unfold F4
    ring
  rw [e1]
  unfold Er4
  exact add_le_add (mul_le_mul_of_nonneg_left k3 (by norm_num)) k6

/-- **The error with three core roles** against the common tolerance, which also absorbs the number `I` of shells. -/
theorem er3_le {D U ε e Cf τ Sb Am Bβ δ : ℝ} {I Hn N : ℕ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hε : 0 ≤ ε) (he : 0 ≤ e) (hCf : 1 ≤ Cf) (hτ : 0 ≤ τ) (hS : 0 ≤ Sb)
    (hA : 0 ≤ Am) (hβ : 0 ≤ Bβ) (d1 : 1 / U ≤ δ) (d2 : ε ≤ δ) (d3 : e ≤ δ) (d5 : (I : ℝ) * (1 / U) ≤ δ) (d6 : (I : ℝ) * τ ≤ δ) (d7 : ((2 : ℝ) ^ I)⁻¹ ≤ δ) :
    |Er3 1 I D U ε e Cf τ Sb Am Bβ Hn N| ≤ δ * F3 D Cf Sb Am Bβ Hn N := by
  rw [abs_of_nonneg (Er3_nonneg hD hU hε he hCf hτ hS hA hβ)]
  have hc : 0 ≤ cE3 (1 + 1) 1 D := cE3_nonneg hD
  have hk : 0 ≤ cK (1 + 1 + (1 + 2)) D := cK_nonneg hD
  have hp := Real.pi_pos.le
  have hC5 : 0 ≤ Cf ^ 5 := pow_nonneg (by linarith) 5
  have hU0 : 0 < U := by linarith
  have k1 : (I : ℝ) * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb ≤ δ * ((1 + Sb) + 2 * Sb) := by
    have g1 : (I : ℝ) * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb = I * τ + I * (1 / U) * Sb + ((2 : ℝ) ^ I)⁻¹ * (2 * Sb) := by ring
    have g2 := mul_le_mul_of_nonneg_right d5 hS
    have g3 := mul_le_mul_of_nonneg_right d7 (by linarith : 0 ≤ 2 * Sb)
    have g4 : δ * ((1 + Sb) + 2 * Sb) = δ + δ * Sb + δ * (2 * Sb) := by ring
    rw [g1, g4]
    linarith
  have k2 : cE3 (1 + 1) 1 D * (I * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb) * Am ^ 3 ≤ cE3 (1 + 1) 1 D * (δ * ((1 + Sb) + 2 * Sb)) * Am ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hc) (pow_nonneg hA 3)
  have k3 : cE3 (1 + 1) 1 D * (I * (Sb * (τ * Am ^ 2))) ≤ cE3 (1 + 1) 1 D * (δ * (Sb * Am ^ 2)) := by
    have g1 : (I : ℝ) * (Sb * (τ * Am ^ 2)) = I * τ * (Sb * Am ^ 2) := by ring
    rw [g1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d6 (mul_nonneg hS (sq_nonneg _))) hc
  have k4 : (Hn : ℝ) * ((N : ℝ) ^ 3 * (cE3 (1 + 1) 1 D * (I * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb) * Am ^ 3 +
      cE3 (1 + 1) 1 D * (I * (Sb * (τ * Am ^ 2))))) ≤
      Hn * ((N : ℝ) ^ 3 * (cE3 (1 + 1) 1 D * (δ * ((1 + Sb) + 2 * Sb)) * Am ^ 3 + cE3 (1 + 1) 1 D * (δ * (Sb * Am ^ 2)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add k2 k3) (pow_nonneg (Nat.cast_nonneg _) 3)) (Nat.cast_nonneg _)
  -- the scalar error
  have hU2 : 1 / U ^ (1 + 1) ≤ δ := by
    refine le_trans ?_ d1
    have g1 : U ≤ U ^ (1 + 1) := le_self_pow₀ hU (by norm_num)
    exact one_div_le_one_div_of_le hU0 g1
  have k5 : erB (1 + 1) 1 D ε U e Cf Sb ≤ δ * ((62 * D + (8 * Real.pi * D + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1))) * Cf ^ 5) * Sb) := by
    have g1 : erB (1 + 1) 1 D ε U e Cf Sb = (e * (62 * D) + (ε * (8 * Real.pi * D) +
        1 / U ^ (1 + 1) * (20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1)))) * Cf ^ 5) * Sb := by
      unfold erB
      ring
    have g2 : 0 ≤ 8 * Real.pi * D := by positivity
    have g3 : 0 ≤ 20 * (2 : ℝ) ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1)) := by positivity
    have g4 : δ * ((62 * D + (8 * Real.pi * D + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1))) * Cf ^ 5) * Sb) =
        (δ * (62 * D) + (δ * (8 * Real.pi * D) + δ * (20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1)))) * Cf ^ 5) * Sb := by ring
    rw [g1, g4]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right d3 (by linarith)) (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right d2 g2) (mul_le_mul_of_nonneg_right hU2 g3)) hC5)) hS
  have k6 : 2 * erB (1 + 1) 1 D ε U e Cf Sb * Bβ ^ 3 ≤
      2 * (δ * ((62 * D + (8 * Real.pi * D + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1))) * Cf ^ 5) * Sb)) * Bβ ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k5 zero_le_two) (pow_nonneg hβ 3)
  have e1 : δ * F3 D Cf Sb Am Bβ Hn N =
      8 * (Hn * ((N : ℝ) ^ 3 * (cE3 (1 + 1) 1 D * (δ * ((1 + Sb) + 2 * Sb)) * Am ^ 3 + cE3 (1 + 1) 1 D * (δ * (Sb * Am ^ 2))))) +
        2 * (δ * ((62 * D + (8 * Real.pi * D + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) D * 4 ^ (1 + 1))) * Cf ^ 5) * Sb)) * Bβ ^ 3 := by
    unfold F3
    ring
  rw [e1]
  unfold Er3
  exact add_le_add (mul_le_mul_of_nonneg_left k4 (by norm_num)) k6

/-- **The tolerance of almost orthogonality.**  With `Z = 512 (1 + u)(1 + v)(1 + n)` and `k ≤ E / Z`, `E ≤ 1`. -/
theorem tol_sq {u v n k E : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 ≤ n) (hk : 0 ≤ k) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (h : k ≤ E / (512 * ((1 + u) * ((1 + v) * (1 + n))))) : 256 * (k ^ 2 * u * v) ≤ E ^ 2 / 2 ∧ 4 * (k ^ 2 * u * v * n) ≤ 1 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 512 * ((1 + u) * ((1 + v) * (1 + n))) := ⟨_, rfl⟩
  rw [← hZ] at h
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have huvn : 0 ≤ u * v * n := mul_nonneg huv hn
  have e1 : Z = 512 * (u * v) + 512 * (u * v * n) + 512 * (1 + u + v + n + u * n + v * n) := by
    rw [hZ]
    ring
  have h1 : 0 ≤ u * n := mul_nonneg hu hn
  have h2 : 0 ≤ v * n := mul_nonneg hv hn
  have z1 : 512 * (u * v) ≤ Z := by linarith
  have z2 : 512 * (u * v * n) ≤ Z := by linarith
  have z3 : 1 ≤ Z := by linarith
  have z0 : 0 < Z := by linarith
  have a1 : k * Z ≤ E := (le_div_iff₀ z0).1 h
  have a2 : k ≤ E := (le_mul_of_one_le_right hk z3).trans a1
  have a3 : k ^ 2 * Z ≤ E ^ 2 := by
    have g : k ^ 2 * Z = k * (k * Z) := by ring
    rw [g, sq]
    exact mul_le_mul a2 a1 (mul_nonneg hk z0.le) hE
  have a4 : E ^ 2 ≤ 1 := pow_le_one₀ hE hE1
  have b1 := mul_le_mul_of_nonneg_left z1 (sq_nonneg k)
  have b2 := mul_le_mul_of_nonneg_left z2 (sq_nonneg k)
  have e2 : k ^ 2 * (512 * (u * v)) = 512 * (k ^ 2 * u * v) := by ring
  have e3 : k ^ 2 * (512 * (u * v * n)) = 512 * (k ^ 2 * u * v * n) := by ring
  have e4 : 0 ≤ k ^ 2 * u * v * n := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hu) hv) hn
  rw [e2] at b1
  rw [e3] at b2
  constructor <;> linarith

/-- The number of shells is absorbed by half of the exponent. -/
theorem half_exp {T : ℝ} (hT : 0 ≤ T) : 2 * (T + 1) * Real.exp (-T) ≤ 4 * Real.exp (-(T / 2)) := by
  have h1 := Real.add_one_le_exp (T / 2)
  have e1 : Real.exp (-(T / 2)) = Real.exp (T / 2) * Real.exp (-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- `2^{-2⌈T⌉} ≤ e^{-T}`. -/
theorem two_ceil {T : ℝ} : ((2 : ℝ) ^ (2 * ⌈T⌉₊))⁻¹ ≤ Real.exp (-T) := by
  have h0 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp T ≤ (2 : ℝ) ^ (2 * ⌈T⌉₊) := by
    calc Real.exp T ≤ Real.exp ((⌈T⌉₊ : ℕ) * 1) := Real.exp_le_exp.2 (by
          rw [mul_one]
          exact Nat.le_ceil T)
      _ = Real.exp 1 ^ ⌈T⌉₊ := Real.exp_nat_mul 1 _
      _ ≤ (4 : ℝ) ^ ⌈T⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le h0 _
      _ = (2 : ℝ) ^ (2 * ⌈T⌉₊) := by
        rw [pow_mul]
        norm_num
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos T) h1

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the tolerances

* `bd_fam` — the budgets of Section 8.3 for families of parameters;
* `Par.pz`, `Par.hc` — the number of heights does not depend on the tolerances;
* `Par.mm`, `Par.Am`, `Par.Ac`, `Par.Sb` — the bounds for the amplitudes; they are quasipolynomial in `y`;
* `Par.FF` — the factor of all errors; `Par.T` — the exponent of the tolerances, a polynomial in `y` with `e^{-T/2} FF ≤ e^{-y}`;
* `Par.pI` — the budgets of Section 8.3; **`pI_bd`**, **`Kb_y`** — the block length is polynomial in `y`;
* **`err_sum`** — the sum of the errors of the core estimates is at most `e^{-y}`;
* `thr_ok`, `ks_ok`, `κW_ok` — the conditions on the tolerance of almost orthogonality.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes MeanZero Components Freq
open Quasi (qp qp_mono one_le_qp qp_pos exponent_mono)
open Sec10 (Hs Ms)

noncomputable section

/-- The exponential of a polynomial. -/
theorem PO.exp {ι : Type*} {x f : ι → ℝ} (hf : PO x f) : QP x fun i => Real.exp (f i) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun i => Real.exp_le_exp.2 (hC i)⟩

/-- **The budgets of Section 8.3 for families of parameters.** -/
theorem bd_fam (C : ℕ) {Mm cr e₀ U₀ κ₀ : Ix → ℝ} {dq I₀ : Ix → ℕ} (h1 : QP Ix.y Mm) (h2 : PO Ix.y fun i => (dq i : ℝ)) (h3 : PO Ix.y fun i => (I₀ i : ℝ))
    (h4 : QP Ix.y cr) (h5 : QP Ix.y fun i => 1 / e₀ i) (h6 : QP Ix.y U₀) (h7 : QP Ix.y fun i => 1 / κ₀ i) :
    ∃ c : ℕ, ∀ i : Ix, (stdI C i.y (Mm i) (dq i) (I₀ i) (cr i) (e₀ i) (U₀ i) (κ₀ i)).Bd c i.y := by
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  obtain ⟨c3, h3⟩ := h3
  obtain ⟨c4, h4⟩ := h4
  obtain ⟨c5, h5⟩ := h5
  obtain ⟨c6, h6⟩ := h6
  obtain ⟨c7, h7⟩ := h7
  refine ⟨C + 3 + c1 + c2 + c3 + c4 + c5 + c6 + c7, fun i => ?_⟩
  have hy := i.y0
  exact {
    D := (ceil_qp C hy).trans (qp_mono (by omega) hy)
    dm := (h2 i).trans (exponent_mono (by omega) (by omega) hy)
    I₀ := (h3 i).trans (exponent_mono (by omega) (by omega) hy)
    M := (h1 i).trans (qp_mono (by omega) hy)
    W := qp_mono (by omega) hy
    Cf := qp_mono (by omega) hy
    Λ := qp_mono (by omega) hy
    cr := (h4 i).trans (qp_mono (by omega) hy)
    e₀ := (h5 i).trans (qp_mono (by omega) hy)
    U₀ := (h6 i).trans (qp_mono (by omega) hy)
    κ₀ := (h7 i).trans (qp_mono (by omega) hy) }

/-- The number of heights depends on `D`, `dm`, `M` only. -/
theorem J_ext {p q : Inp} (h1 : p.D = q.D) (h2 : p.dm = q.dm) (h3 : p.M = q.M) : p.J = q.J := by
  unfold Inp.J Inp.Ah Inp.R Inp.C
  rw [h1, h2, h3]

/-- The length of the chains depends on `dm`, `M` only. -/
theorem cC_ext {p q : Inp} (h2 : p.dm = q.dm) (h3 : p.M = q.M) : p.cC = q.cC := by
  unfold Inp.cC
  rw [h2, h3]

namespace Par

variable (m d1 K₁ c₀ C : ℕ) (Cres C0 : ℝ)

/-- The budgets with trivial tolerances: they have the same number of heights. -/
def pz (i : Ix) : Inp := stdI C i.y (N m K₁ i) (dq m i) 0 (cr m Cres i) 1 1 1

/-- The number of heights in the sampling range. -/
def hc (i : Ix) : ℕ := (hup (1 / 8192) (pz m K₁ C Cres i).J).card

/-- The number of modes on a path. -/
def Dp (i : Ix) : ℕ := ⌈qp C i.y⌉₊

/-- The bound for the squares of all sides. -/
def mm (i : Ix) : ℝ := 3 * (4 + 4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + Real.exp i.y

/-- The bound for the amplitudes of a side. -/
def Sb (i : Ix) : ℝ := 4 * Real.sqrt (mm m K₁ c₀ C i)

/-- The bound for the amplitudes at the active cells. -/
def Am (i : Ix) : ℝ := Real.sqrt (4 * (8 * (4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + 9 * Bβ m K₁ c₀ C i ^ 2))

/-- The bound for all amplitudes. -/
def Ac (i : Ix) : ℝ := Sb m K₁ c₀ C i + Am m K₁ c₀ C i

/-- **The factor of all errors of the core estimates.** -/
def FF (i : Ix) : ℝ := 16 * ((F4 (kD C0 1) (qp C i.y) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) +
  F3 (kD C0 (1 + 1 + (1 + 2))) (qp C i.y) (Sb m K₁ c₀ C i) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i)) * (Mt m i : ℝ))

theorem mm0 (i : Ix) : 12 ≤ mm m K₁ c₀ C i := by
  have h1 := Az0 m K₁ c₀ i
  have h2 := sq_nonneg (Bβ m K₁ c₀ C i)
  have h3 := (Real.exp_pos i.y).le
  unfold mm
  linarith

theorem Sb0 (i : Ix) : 0 ≤ Sb m K₁ c₀ C i := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem Am0 (i : Ix) : 0 ≤ Am m K₁ c₀ C i := Real.sqrt_nonneg _

theorem Sb4 (i : Ix) : 4 ≤ Sb m K₁ c₀ C i := by
  have h1 : 1 ≤ Real.sqrt (mm m K₁ c₀ C i) := Real.one_le_sqrt.2 (by linarith [mm0 m K₁ c₀ C i])
  unfold Sb
  linarith

theorem Ac4 (i : Ix) : 4 ≤ Ac m K₁ c₀ C i := by
  have h1 := Sb4 m K₁ c₀ C i
  have h2 := Am0 m K₁ c₀ C i
  unfold Ac
  linarith

theorem pz_ok (hr : 0 ≤ Cres) (i : Ix) : (pz m K₁ C Cres i).Ok :=
  stdI_ok i.y0 (N1 m K₁ i) (mul_nonneg hr (sq_nonneg _)) one_pos one_pos

/-- **The number of heights is polynomial in `y`.** -/
theorem J_y (hr : 0 ≤ Cres) : PO Ix.y fun i => ((pz m K₁ C Cres i).J : ℝ) := by
  have k1 : QP Ix.y fun _ : Ix => 1 / (1 : ℝ) := QP.const Ix.y0 _
  obtain ⟨c, hc⟩ := bd_fam C (I₀ := fun _ => 0) (e₀ := fun _ => 1) (U₀ := fun _ => 1) (κ₀ := fun _ => 1) (Ix.qp_xy (N_x m K₁)) (Ix.po_xy (dq_x m))
    (PO.nat Ix.y0 0) (cr_y m Cres) k1 (QP.const Ix.y0 1) k1
  exact J_size Ix.y0 (p := pz m K₁ C Cres) (pz_ok m K₁ C Cres hr) hc

theorem hc_y (hr : 0 ≤ Cres) : PO Ix.y fun i => (hc m K₁ C Cres i : ℝ) := by
  refine PO.mono (PO.nadd Ix.y0 (J_y m K₁ C Cres hr) (PO.nat Ix.y0 1)) fun i => Nat.cast_le.2 ?_
  unfold hc hup
  rw [Nat.card_Icc]
  omega

theorem mm_y : QP Ix.y (mm m K₁ c₀ C) := by
  have h1 : QP Ix.y fun i => 4 * Az m K₁ c₀ i := QP.mul Ix.y0 (QP.const Ix.y0 4) (Az_y m K₁ c₀) fun i => Az0 m K₁ c₀ i
  have h2 : QP Ix.y fun i => 4 * Bβ m K₁ c₀ C i ^ 2 :=
    QP.mul Ix.y0 (QP.const Ix.y0 4) (QP.sq Ix.y0 (Bβ_y m K₁ c₀ C) (Bβ0 m K₁ c₀ C) 2) fun i => sq_nonneg _
  have h3 : QP Ix.y fun i => 3 * (4 + 4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) :=
    QP.mul Ix.y0 (QP.const Ix.y0 3) (QP.add Ix.y0 (QP.add Ix.y0 (QP.const Ix.y0 4) h1) h2) fun i => by
      linarith [Az0 m K₁ c₀ i, sq_nonneg (Bβ m K₁ c₀ C i)]
  have h4 : PO Ix.y Ix.y := ⟨1, fun i => by
    show i.y ≤ ((1 : ℕ) : ℝ) * (1 + i.y) ^ 1
    rw [Nat.cast_one, one_mul, pow_one]
    linarith⟩
  exact QP.add Ix.y0 h3 (PO.exp h4)

theorem Sb_y : QP Ix.y (Sb m K₁ c₀ C) := by
  have h1 : QP Ix.y fun i => Real.sqrt (mm m K₁ c₀ C i) :=
    QP.mono (QP.add Ix.y0 (QP.const Ix.y0 1) (mm_y m K₁ c₀ C)) fun i => sqrt_le_one_add (by linarith [mm0 m K₁ c₀ C i])
  exact QP.mul Ix.y0 (QP.const Ix.y0 4) h1 fun _ => Real.sqrt_nonneg _

theorem Am_y : QP Ix.y (Am m K₁ c₀ C) := by
  have h1 : QP Ix.y fun i => 4 * Az m K₁ c₀ i := QP.mul Ix.y0 (QP.const Ix.y0 4) (Az_y m K₁ c₀) fun i => Az0 m K₁ c₀ i
  have b2 := QP.sq Ix.y0 (Bβ_y m K₁ c₀ C) (Bβ0 m K₁ c₀ C) 2
  have h2 : QP Ix.y fun i => 4 * Bβ m K₁ c₀ C i ^ 2 := QP.mul Ix.y0 (QP.const Ix.y0 4) b2 fun i => sq_nonneg _
  have h3 : QP Ix.y fun i => 9 * Bβ m K₁ c₀ C i ^ 2 := QP.mul Ix.y0 (QP.const Ix.y0 9) b2 fun i => sq_nonneg _
  have n1 : ∀ i, 0 ≤ 8 * (4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + 9 * Bβ m K₁ c₀ C i ^ 2 := fun i => by
    linarith [Az0 m K₁ c₀ i, sq_nonneg (Bβ m K₁ c₀ C i)]
  have h4 : QP Ix.y fun i => 4 * (8 * (4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + 9 * Bβ m K₁ c₀ C i ^ 2) :=
    QP.mul Ix.y0 (QP.const Ix.y0 4) (QP.add Ix.y0 (QP.mul Ix.y0 (QP.const Ix.y0 8) (QP.add Ix.y0 h1 h2) fun i => by
      linarith [Az0 m K₁ c₀ i, sq_nonneg (Bβ m K₁ c₀ C i)]) h3) n1
  exact QP.mono (QP.add Ix.y0 (QP.const Ix.y0 1) h4) fun i => sqrt_le_one_add (mul_nonneg (by norm_num) (n1 i))

theorem Ac_y : QP Ix.y (Ac m K₁ c₀ C) := QP.add Ix.y0 (Sb_y m K₁ c₀ C) (Am_y m K₁ c₀ C)

/-- **The factor of the errors** is quasipolynomial in `y`. -/
theorem FF_y (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) : QP Ix.y (FF m K₁ c₀ C Cres C0) := by
  obtain ⟨a, ha⟩ : ∃ a, a = kD C0 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = kD C0 (1 + 1 + (1 + 2)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact kD_nonneg hC0 _
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact kD_nonneg hC0 _
  have y0 := Ix.y0
  have H : QP Ix.y fun i => (hc m K₁ C Cres i : ℝ) := (hc_y m K₁ C Cres hr).qp
  have D := Dp_y C
  have A := Am_y m K₁ c₀ C
  have A0 := Am0 m K₁ c₀ C
  have S := Sb_y m K₁ c₀ C
  have S0 := Sb0 m K₁ c₀ C
  have B := Bβ_y m K₁ c₀ C
  have B0 := Bβ0 m K₁ c₀ C
  have F : QP Ix.y fun i => qp C i.y := ⟨C, fun _ => le_rfl⟩
  have F0 : ∀ i : Ix, 0 ≤ qp C i.y := fun i => (qp_pos _ _).le
  have D0 : ∀ i : Ix, (0 : ℝ) ≤ ((Dp C i : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have p0 := Real.pi_pos.le
  have c1 : 0 ≤ cK 1 a := cK_nonneg ha0
  have c2 : 0 ≤ cE3 (1 + 1) 1 b := cE3_nonneg hb0
  have c3 : 0 ≤ cK (1 + 1 + (1 + 2)) b := cK_nonneg hb0
  have F5 := QP.sq y0 F F0 5
  -- four roles
  have u1 : QP Ix.y fun i => cK 1 a * Am m K₁ c₀ C i ^ 4 + cK 1 a * Am m K₁ c₀ C i ^ 3 :=
    QP.add y0 (QP.mul y0 (QP.const y0 _) (QP.sq y0 A A0 4) fun i => pow_nonneg (A0 i) 4)
      (QP.mul y0 (QP.const y0 _) (QP.sq y0 A A0 3) fun i => pow_nonneg (A0 i) 3)
  have u10 : ∀ i, 0 ≤ cK 1 a * Am m K₁ c₀ C i ^ 4 + cK 1 a * Am m K₁ c₀ C i ^ 3 := fun i =>
    add_nonneg (mul_nonneg c1 (pow_nonneg (A0 i) 4)) (mul_nonneg c1 (pow_nonneg (A0 i) 3))
  have u2 := QP.mul y0 (QP.sq y0 D D0 4) u1 u10
  have u20 : ∀ i : Ix, 0 ≤ ((Dp C i : ℕ) : ℝ) ^ 4 * (cK 1 a * Am m K₁ c₀ C i ^ 4 + cK 1 a * Am m K₁ c₀ C i ^ 3) := fun i =>
    mul_nonneg (pow_nonneg (D0 i) 4) (u10 i)
  have u3 := QP.mul y0 (QP.const y0 4) (QP.mul y0 H u2 u20) fun i => mul_nonneg (Nat.cast_nonneg _) (u20 i)
  have u4 : QP Ix.y fun i => (124 * a + (16 * Real.pi * a + 4 * a) * qp C i.y ^ 5) * Bβ m K₁ c₀ C i ^ 4 :=
    QP.mul y0 (QP.add y0 (QP.const y0 _) (QP.mul y0 (QP.const y0 _) F5 fun i => pow_nonneg (F0 i) 5)) (QP.sq y0 B B0 4) fun i => pow_nonneg (B0 i) 4
  have U : QP Ix.y fun i => F4 a (qp C i.y) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) := QP.add y0 u3 u4
  -- three roles
  have v1 : QP Ix.y fun i => (1 + Sb m K₁ c₀ C i) + 2 * Sb m K₁ c₀ C i :=
    QP.add y0 (QP.add y0 (QP.const y0 1) S) (QP.mul y0 (QP.const y0 2) S S0)
  have v10 : ∀ i, 0 ≤ (1 + Sb m K₁ c₀ C i) + 2 * Sb m K₁ c₀ C i := fun i => by linarith [S0 i]
  have v2 : QP Ix.y fun i => cE3 (1 + 1) 1 b * ((1 + Sb m K₁ c₀ C i) + 2 * Sb m K₁ c₀ C i) * Am m K₁ c₀ C i ^ 3 +
      cE3 (1 + 1) 1 b * (Sb m K₁ c₀ C i * Am m K₁ c₀ C i ^ 2) :=
    QP.add y0 (QP.mul y0 (QP.mul y0 (QP.const y0 _) v1 v10) (QP.sq y0 A A0 3) fun i => pow_nonneg (A0 i) 3)
      (QP.mul y0 (QP.const y0 _) (QP.mul y0 S (QP.sq y0 A A0 2) fun i => sq_nonneg _) fun i => mul_nonneg (S0 i) (sq_nonneg _))
  have v20 : ∀ i, 0 ≤ cE3 (1 + 1) 1 b * ((1 + Sb m K₁ c₀ C i) + 2 * Sb m K₁ c₀ C i) * Am m K₁ c₀ C i ^ 3 +
      cE3 (1 + 1) 1 b * (Sb m K₁ c₀ C i * Am m K₁ c₀ C i ^ 2) := fun i =>
    add_nonneg (mul_nonneg (mul_nonneg c2 (v10 i)) (pow_nonneg (A0 i) 3)) (mul_nonneg c2 (mul_nonneg (S0 i) (sq_nonneg _)))
  have v3 := QP.mul y0 (QP.sq y0 D D0 3) v2 v20
  have v30 : ∀ i : Ix, 0 ≤ ((Dp C i : ℕ) : ℝ) ^ 3 * (cE3 (1 + 1) 1 b * ((1 + Sb m K₁ c₀ C i) + 2 * Sb m K₁ c₀ C i) * Am m K₁ c₀ C i ^ 3 +
      cE3 (1 + 1) 1 b * (Sb m K₁ c₀ C i * Am m K₁ c₀ C i ^ 2)) := fun i => mul_nonneg (pow_nonneg (D0 i) 3) (v20 i)
  have v4 := QP.mul y0 (QP.const y0 8) (QP.mul y0 H v3 v30) fun i => mul_nonneg (Nat.cast_nonneg _) (v30 i)
  have w1 : QP Ix.y fun i => (62 * b + (8 * Real.pi * b + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) b * 4 ^ (1 + 1))) * qp C i.y ^ 5) * Sb m K₁ c₀ C i :=
    QP.mul y0 (QP.add y0 (QP.const y0 _) (QP.mul y0 (QP.const y0 _) F5 fun i => pow_nonneg (F0 i) 5)) S S0
  have w10 : ∀ i : Ix, 0 ≤ (62 * b + (8 * Real.pi * b + 20 * 2 ^ (1 + 2) * (cK (1 + 1 + (1 + 2)) b * 4 ^ (1 + 1))) * qp C i.y ^ 5) * Sb m K₁ c₀ C i := fun i => by
    have g1 := F0 i
    have g2 := S0 i
    positivity
  have w2 := QP.mul y0 (QP.mul y0 (QP.const y0 2) w1 w10) (QP.sq y0 B B0 3) fun i => pow_nonneg (B0 i) 3
  have V : QP Ix.y fun i => F3 b (qp C i.y) (Sb m K₁ c₀ C i) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) := QP.add y0 v4 w2
  have UV := QP.add y0 U V
  have UV0 : ∀ i : Ix, 0 ≤ F4 a (qp C i.y) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) +
      F3 b (qp C i.y) (Sb m K₁ c₀ C i) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) := fun i =>
    add_nonneg (F4_nonneg ha0 (F0 i) (A0 i) (B0 i)) (F3_nonneg hb0 (F0 i) (S0 i) (A0 i) (B0 i))
  have R := QP.mul y0 (QP.const y0 16) (QP.mul y0 UV (Ix.qp_xy (Mt_x m)) fun _ => Nat.cast_nonneg _) fun i => mul_nonneg (UV0 i) (Nat.cast_nonneg _)
  refine QP.mono R fun i => le_of_eq ?_
  rw [ha, hb]
  rfl

/-! ### The exponent of the tolerances -/

variable (B : ℕ)

/-- **The exponent of the tolerances.** -/
def T (i : Ix) : ℝ := 2 * (i.y + pol B i.y)

/-- The common tolerance. -/
def tl (i : Ix) : ℝ := Real.exp (-T B i)

/-- The energy tolerance. -/
def e₀ (i : Ix) : ℝ := tl B i ^ 2 / (64 * (1 + Bβ m K₁ c₀ C i ^ 2))

/-- The number of the frequencies in the sum over the linked events. -/
def nk (i : Ix) : ℕ := NG m d1 K₁ i * (10 * ((pz m K₁ C Cres i).cC + 1) * Dp C i)

/-- The factor in the tolerance of almost orthogonality. -/
def Z (i : Ix) : ℝ := 512 * ((1 + (Dp C i : ℝ) * qp C i.y) * ((1 + Bβ m K₁ c₀ C i ^ 2) * (1 + (nk m d1 K₁ C Cres i : ℝ))))

/-- The tolerance of almost orthogonality. -/
def κ₀ (i : Ix) : ℝ := tl B i / Z m d1 K₁ c₀ C Cres i

/-- **The budgets of Section 8.3.** -/
def pI (i : Ix) : Inp :=
  stdI C i.y (N m K₁ i) (dq m i) (2 * ⌈T B i⌉₊) (cr m Cres i) (e₀ m K₁ c₀ C B i) 1 (κ₀ m d1 K₁ c₀ C Cres B i)

theorem T0 (i : Ix) : 0 ≤ T B i := mul_nonneg zero_le_two (add_nonneg i.y0 (pol_nonneg B i.y0))

theorem tl0 (i : Ix) : 0 < tl B i := Real.exp_pos _

theorem tl1 (i : Ix) : tl B i ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (T0 B i))

theorem e0' (i : Ix) : 0 < e₀ m K₁ c₀ C B i :=
  div_pos (pow_pos (tl0 B i) 2) (mul_pos (by norm_num) (by linarith [sq_nonneg (Bβ m K₁ c₀ C i)]))

theorem Z1 (i : Ix) : 0 < Z m d1 K₁ c₀ C Cres i := by
  have h1 : (0 : ℝ) ≤ (Dp C i : ℝ) * qp C i.y := mul_nonneg (Nat.cast_nonneg _) (qp_pos _ _).le
  have h2 := sq_nonneg (Bβ m K₁ c₀ C i)
  have h3 : (0 : ℝ) ≤ (nk m d1 K₁ C Cres i : ℝ) := Nat.cast_nonneg _
  exact mul_pos (by norm_num) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))

theorem κ0' (i : Ix) : 0 < κ₀ m d1 K₁ c₀ C Cres B i := div_pos (tl0 B i) (Z1 m d1 K₁ c₀ C Cres i)

theorem pI_ok (hr : 0 ≤ Cres) (i : Ix) : (pI m d1 K₁ c₀ C Cres B i).Ok :=
  stdI_ok i.y0 (N1 m K₁ i) (mul_nonneg hr (sq_nonneg _)) (e0' m K₁ c₀ C B i) (κ0' m d1 K₁ c₀ C Cres B i)

/-- The heights and the chains do not depend on the tolerances. -/
theorem pI_J (i : Ix) : (pI m d1 K₁ c₀ C Cres B i).J = (pz m K₁ C Cres i).J := J_ext rfl rfl rfl

theorem pI_cC (i : Ix) : (pI m d1 K₁ c₀ C Cres B i).cC = (pz m K₁ C Cres i).cC := cC_ext rfl rfl

theorem T_y : PO Ix.y (T B) := by
  have h4 : PO Ix.y Ix.y := ⟨1, fun i => by
    show i.y ≤ ((1 : ℕ) : ℝ) * (1 + i.y) ^ 1
    rw [Nat.cast_one, one_mul, pow_one]
    linarith⟩
  have h5 : PO Ix.y fun i => pol B i.y := ⟨B, fun _ => le_rfl⟩
  exact PO.mul Ix.y0 (PO.const Ix.y0 2) (PO.add Ix.y0 h4 h5) fun i => add_nonneg i.y0 (pol_nonneg B i.y0)

/-- The number of linked events is quasipolynomial in `y`. -/
theorem cC_l : QP Ix.l fun i => ((pz m K₁ C Cres i).cC : ℝ) :=
  cC_ov Ix.l0 (p := pz m K₁ C Cres) (N1 m K₁) (logN_l m K₁) (Ix.po_ov (dq_x m))

/-- A small overhead is quasipolynomial in `y`. -/
theorem l_qp {f : Ix → ℝ} (h : QP Ix.l f) : QP Ix.y f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => (hc i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.l0]) ?_ c) (Nat.cast_nonneg c)))⟩
  have h1 : i.l ≤ i.x := by
    have h2 := Real.add_one_le_exp i.l
    rw [Ix.exp_l] at h2
    linarith
  linarith [i.xy]

/-- **The budgets of Section 8.3** are quasipolynomial, and polynomial, in `y`. -/
theorem pI_bd : ∃ c : ℕ, ∀ i : Ix, (pI m d1 K₁ c₀ C Cres B i).Bd c i.y := by
  have y0 := Ix.y0
  have hT : PO Ix.y fun i => ((2 * ⌈T B i⌉₊ : ℕ) : ℝ) :=
    PO.mono (PO.mul y0 (PO.const y0 2) (PO.ceil y0 (T_y B)) fun _ => Nat.cast_nonneg _) fun i => by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hE : QP Ix.y fun i => Real.exp (T B i) := PO.exp (T_y B)
  have hE0 : ∀ i, 0 ≤ Real.exp (T B i) := fun i => (Real.exp_pos _).le
  have hB2 := QP.sq y0 (Bβ_y m K₁ c₀ C) (Bβ0 m K₁ c₀ C) 2
  have hB3 : QP Ix.y fun i => 1 + Bβ m K₁ c₀ C i ^ 2 := QP.add y0 (QP.const y0 1) hB2
  have hB30 : ∀ i, 0 ≤ 1 + Bβ m K₁ c₀ C i ^ 2 := fun i => by linarith [sq_nonneg (Bβ m K₁ c₀ C i)]
  have h5 : QP Ix.y fun i => 1 / e₀ m K₁ c₀ C B i := by
    refine QP.mono (QP.mul y0 (QP.mul y0 (QP.const y0 64) hB3 hB30) (QP.sq y0 hE hE0 2) fun i => sq_nonneg _) fun i => le_of_eq ?_
    unfold e₀ tl
    rw [one_div_div, Real.exp_neg, inv_pow, div_inv_eq_mul]
  have hD := Dp_y C
  have hF : QP Ix.y fun i => qp C i.y := ⟨C, fun _ => le_rfl⟩
  have F0 : ∀ i : Ix, 0 ≤ qp C i.y := fun i => (qp_pos _ _).le
  have hn : QP Ix.y fun i => (nk m d1 K₁ C Cres i : ℝ) :=
    QP.nmul y0 (Ix.qp_xy (NG_x m d1 K₁)) (QP.nmul y0 (QP.nmul y0 (QP.nat y0 10) (QP.nadd y0 (l_qp (cC_l m K₁ C Cres)) (QP.nat y0 1))) hD)
  have z1 : QP Ix.y fun i => 1 + (Dp C i : ℝ) * qp C i.y := QP.add y0 (QP.const y0 1) (QP.mul y0 hD hF F0)
  have z2 : QP Ix.y fun i => 1 + (nk m d1 K₁ C Cres i : ℝ) := QP.add y0 (QP.const y0 1) hn
  have z20 : ∀ i, 0 ≤ 1 + (nk m d1 K₁ C Cres i : ℝ) := fun i => add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hZ : QP Ix.y (Z m d1 K₁ c₀ C Cres) :=
    QP.mul y0 (QP.const y0 512) (QP.mul y0 z1 (QP.mul y0 hB3 z2 z20) fun i => mul_nonneg (hB30 i) (z20 i)) fun i =>
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (F0 i))) (mul_nonneg (hB30 i) (z20 i))
  have h7 : QP Ix.y fun i => 1 / κ₀ m d1 K₁ c₀ C Cres B i := by
    refine QP.mono (QP.mul y0 hZ hE hE0) fun i => le_of_eq ?_
    unfold κ₀ tl
    rw [one_div_div, Real.exp_neg, div_inv_eq_mul]
  exact bd_fam C (Ix.qp_xy (N_x m K₁)) (Ix.po_xy (dq_x m)) hT (cr_y m Cres) h5 (QP.const y0 1) h7

/-- **The block length is polynomial in `y`.** -/
theorem Kb_y (hr : 0 ≤ Cres) : PO Ix.y fun i => ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := by
  obtain ⟨c, hc⟩ := pI_bd m d1 K₁ c₀ C Cres B
  exact K_fam Ix.y0 (p := pI m d1 K₁ c₀ C Cres B) (pI_ok m d1 K₁ c₀ C Cres B hr) hc

theorem H_y (hr : 0 ≤ Cres) : QP Ix.y fun i => ((pI m d1 K₁ c₀ C Cres B i).H : ℝ) := by
  obtain ⟨c, hc⟩ := pI_bd m d1 K₁ c₀ C Cres B
  exact H_size Ix.y0 (p := pI m d1 K₁ c₀ C Cres B) (pI_ok m d1 K₁ c₀ C Cres B hr) hc

/-! ### The precision -/

/-- The precision, the shifts and the inverse of the translation cutoff are at most the common tolerance. -/
theorem pr_tl (hr : 0 ≤ Cres) (i : Ix) : (pI m d1 K₁ c₀ C Cres B i).pr ≤ tl B i ∧ (pI m d1 K₁ c₀ C Cres B i).ε ≤ tl B i ∧
    1 / (pI m d1 K₁ c₀ C Cres B i).U ≤ tl B i := by
  have O := pI_ok m d1 K₁ c₀ C Cres B hr i
  obtain ⟨p, hp⟩ : ∃ p, p = pI m d1 K₁ c₀ C Cres B i := ⟨_, rfl⟩
  rw [← hp] at O ⊢
  have he : p.e₀ = e₀ m K₁ c₀ C B i := by
    rw [hp]
    rfl
  have h0 := Inp.pr0 O
  have h1 : p.pr ≤ 4 * p.e₀ := by
    have g1 : p.pr ≤ 4 * p.e₀ / (3 * (p.Cf ^ 2 * p.D) + 1) := min_le_right _ _
    have g2 : 0 ≤ p.Cf ^ 2 * p.D := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact g1.trans (div_le_self (by linarith [O.e0]) (by linarith))
  have h2 : 4 * e₀ m K₁ c₀ C B i ≤ tl B i := by
    have g1 := sq_nonneg (Bβ m K₁ c₀ C i)
    have g2 := (tl0 B i).le
    have g3 : tl B i ^ 2 ≤ tl B i := by
      rw [sq]
      exact mul_le_of_le_one_right g2 (tl1 B i)
    have g4 : e₀ m K₁ c₀ C B i ≤ tl B i / 64 := by
      unfold e₀
      exact div_le_div₀ g2 g3 (by norm_num) (by linarith)
    linarith
  have h3 : p.pr ≤ tl B i := by
    rw [he] at h1
    exact h1.trans h2
  refine ⟨h3, ?_, ?_⟩
  · have g1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact (div_le_self h0.le g1).trans h3
  · have g1 : 1 / p.pr ≤ p.U := le_max_right _ _
    have g2 : 1 / p.U ≤ p.pr := by
      rw [one_div_le (by linarith [Inp.U1 (p := p)]) h0]
      exact g1
    exact g2.trans h3

theorem κ_facts (hr : 0 ≤ Cres) (i : Ix) : 0 ≤ (pI m d1 K₁ c₀ C Cres B i).κ ∧
    (pI m d1 K₁ c₀ C Cres B i).κ ≤ tl B i / Z m d1 K₁ c₀ C Cres i := by
  have O := pI_ok m d1 K₁ c₀ C Cres B hr i
  have h0 : 0 ≤ ((pI m d1 K₁ c₀ C Cres B i).D : ℝ) * ((pI m d1 K₁ c₀ C Cres B i).D * (pI m d1 K₁ c₀ C Cres B i).W) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) O.W0)
  exact ⟨le_min (κ0' m d1 K₁ c₀ C Cres B i).le (one_div_nonneg.2 (by linarith)), min_le_left _ _⟩

/-- **The conditions on the tolerance of almost orthogonality.** -/
theorem κ_tol (hr : 0 ≤ Cres) (i : Ix) :
    32 * ((8 * ((pI m d1 K₁ c₀ C Cres B i).κ ^ 2 * ((pI m d1 K₁ c₀ C Cres B i).D * (pI m d1 K₁ c₀ C Cres B i).W)) + (pI m d1 K₁ c₀ C Cres B i).e₀) *
      Bβ m K₁ c₀ C i ^ 2) ≤ tl B i ^ 2 ∧
    4 * ((pI m d1 K₁ c₀ C Cres B i).κ ^ 2 * ((pI m d1 K₁ c₀ C Cres B i).D * (pI m d1 K₁ c₀ C Cres B i).W) * Bβ m K₁ c₀ C i ^ 2 *
      ((NG m d1 K₁ i * (10 * ((pI m d1 K₁ c₀ C Cres B i).cC + 1) * (pI m d1 K₁ c₀ C Cres B i).D) : ℕ) : ℝ)) ≤ 1 ∧
    8 * ((pI m d1 K₁ c₀ C Cres B i).κ ^ 2 * ((pI m d1 K₁ c₀ C Cres B i).D * (pI m d1 K₁ c₀ C Cres B i).W)) + (pI m d1 K₁ c₀ C Cres B i).e₀ ≤ 9 := by
  obtain ⟨k0, k1⟩ := κ_facts m d1 K₁ c₀ C Cres B hr i
  obtain ⟨k, hk⟩ : ∃ k, k = (pI m d1 K₁ c₀ C Cres B i).κ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (Dp C i : ℝ) * qp C i.y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Bβ m K₁ c₀ C i ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (nk m d1 K₁ C Cres i : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = tl B i := ⟨_, rfl⟩
  have eu : ((pI m d1 K₁ c₀ C Cres B i).D : ℝ) * (pI m d1 K₁ c₀ C Cres B i).W = u := hu.symm
  have ee : (pI m d1 K₁ c₀ C Cres B i).e₀ = E ^ 2 / (64 * (1 + v)) := by
    rw [hE, hv]
    rfl
  have en : ((NG m d1 K₁ i * (10 * ((pI m d1 K₁ c₀ C Cres B i).cC + 1) * (pI m d1 K₁ c₀ C Cres B i).D) : ℕ) : ℝ) = n := by
    rw [pI_cC]
    exact hn.symm
  have ez : Z m d1 K₁ c₀ C Cres i = 512 * ((1 + u) * ((1 + v) * (1 + n))) := by
    rw [hu, hv, hn]
    rfl
  rw [← hk, ez, ← hE] at k1
  rw [← hk] at k0
  rw [eu, ee, en, ← hk, ← hv, ← hE]
  have u0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (Nat.cast_nonneg _) (qp_pos _ _).le
  have v0 : 0 ≤ v := by
    rw [hv]
    exact sq_nonneg _
  have n0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  have E0 : 0 ≤ E := by
    rw [hE]
    exact (tl0 B i).le
  have E1 : E ≤ 1 := by
    rw [hE]
    exact tl1 B i
  obtain ⟨t1, t2⟩ := tol_sq u0 v0 n0 k0 E0 E1 k1
  have E2 : E ^ 2 ≤ 1 := pow_le_one₀ E0 E1
  have d0 : 0 < 64 * (1 + v) := by linarith
  -- the energy tolerance
  have w1 : E ^ 2 / (64 * (1 + v)) * v ≤ E ^ 2 / 64 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ d0 (by norm_num)]
    have g1 : E ^ 2 * v ≤ E ^ 2 * (1 + v) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg E)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have e1 : 32 * ((8 * (k ^ 2 * u) + E ^ 2 / (64 * (1 + v))) * v) = 256 * (k ^ 2 * u * v) + 32 * (E ^ 2 / (64 * (1 + v)) * v) := by ring
    rw [e1]
    linarith
  · exact t2
  · -- the case `v = 1, n = 0` of the same estimate
    have g1 : E / (512 * ((1 + u) * ((1 + v) * (1 + n)))) ≤ E / (512 * ((1 + u) * ((1 + 0) * (1 + 0)))) := by
      refine div_le_div_of_nonneg_left E0 (mul_pos (by norm_num) (mul_pos (by linarith) (by norm_num))) ?_
      have g2 : (1 : ℝ) + 0 ≤ 1 + v := by linarith
      have g3 : (1 : ℝ) + 0 ≤ 1 + n := by linarith
      have g4 : (1 + 0 : ℝ) * (1 + 0) ≤ (1 + v) * (1 + n) := mul_le_mul g2 g3 (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g4 (by linarith)) (by norm_num)
    have g5 : 512 * (1 + u) * k ≤ E := by
      have g6 := k1.trans g1
      have g7 : (512 : ℝ) * ((1 + u) * ((1 + 0) * (1 + 0))) = 512 * (1 + u) := by ring
      rw [g7, le_div_iff₀ (by linarith)] at g6
      linarith
    have g8 : k * u ≤ 1 := by
      have g9 : 0 ≤ k * u := mul_nonneg k0 u0
      have g10 : 512 * (1 + u) * k = 512 * k + 512 * (k * u) := by ring
      rw [g10] at g5
      linarith
    have g11 : k ≤ 1 := by
      have g9 : 0 ≤ k * u := mul_nonneg k0 u0
      have g10 : 512 * (1 + u) * k = 512 * k + 512 * (k * u) := by ring
      rw [g10] at g5
      linarith
    have g12 : k ^ 2 * u ≤ 1 := by
      have g13 : k ^ 2 * u = k * (k * u) := by ring
      rw [g13]
      exact mul_le_one₀ g11 (mul_nonneg k0 u0) g8
    have g14 : E ^ 2 / (64 * (1 + v)) ≤ 1 := (div_le_one d0).2 (by linarith)
    linarith

/-- **The sum of the errors of the core estimates** is at most `e^{-y}`. -/
theorem err_sum (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) (hB : ∀ i, FF m K₁ c₀ C Cres C0 i ≤ qp B i.y) (i : Ix) {A : ℝ} (hA : 0 ≤ A) (hA' : A ≤ Am m K₁ c₀ C i) :
    |Er4 1 (kD C0 1) (pI m d1 K₁ c₀ C Cres B i).U (pI m d1 K₁ c₀ C Cres B i).ε
        ((pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2) (pI m d1 K₁ c₀ C Cres B i).Cf (tl B i)
        A (Bβ m K₁ c₀ C i) (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card (pI m d1 K₁ c₀ C Cres B i).D| * (Mt m i : ℝ) +
      4 * (|Er3 1 (pI m d1 K₁ c₀ C Cres B i).I₀ (kD C0 (1 + 1 + (1 + 2))) (pI m d1 K₁ c₀ C Cres B i).U (pI m d1 K₁ c₀ C Cres B i).ε
        ((pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2) (pI m d1 K₁ c₀ C Cres B i).Cf (tl B i)
        (Sb m K₁ c₀ C i) A (Bβ m K₁ c₀ C i) (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card (pI m d1 K₁ c₀ C Cres B i).D| * (Mt m i : ℝ)) ≤
      Real.exp (-i.y) := by
  have O := pI_ok m d1 K₁ c₀ C Cres B hr i
  obtain ⟨a1, a2, a3⟩ := pr_tl m d1 K₁ c₀ C Cres B hr i
  have hff := hB i
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 4 * Real.exp (-(T B i / 2)) := ⟨_, rfl⟩
  have hTn := T0 B i
  have hτ0 := (tl0 B i).le
  have hh := half_exp hTn
  rw [← hδ] at hh
  -- the common tolerance
  have b1 : tl B i ≤ δ := by
    refine le_trans ?_ hh
    have g1 : tl B i = 1 * Real.exp (-T B i) := (one_mul _).symm
    rw [g1]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hI : (((pI m d1 K₁ c₀ C Cres B i).I₀ : ℕ) : ℝ) ≤ 2 * (T B i + 1) := by
    have g1 : (((pI m d1 K₁ c₀ C Cres B i).I₀ : ℕ) : ℝ) = 2 * ((⌈T B i⌉₊ : ℕ) : ℝ) := by
      show ((2 * ⌈T B i⌉₊ : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [g1]
    have g2 := (Nat.ceil_lt_add_one hTn).le
    linarith
  have b2 : (((pI m d1 K₁ c₀ C Cres B i).I₀ : ℕ) : ℝ) * tl B i ≤ δ := (mul_le_mul_of_nonneg_right hI hτ0).trans hh
  have b3 : (((pI m d1 K₁ c₀ C Cres B i).I₀ : ℕ) : ℝ) * (1 / (pI m d1 K₁ c₀ C Cres B i).U) ≤ δ :=
    (mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg _)).trans b2
  have b4 : ((2 : ℝ) ^ (pI m d1 K₁ c₀ C Cres B i).I₀)⁻¹ ≤ δ := (two_ceil (T := T B i)).trans b1
  have hU := Inp.U1 (p := pI m d1 K₁ c₀ C Cres B i)
  have hε := (Inp.ε0 O).le
  obtain ⟨e1, e2⟩ := Inp.e_le O
  have hp0 := (Inp.pr0 O).le
  have he0 : 0 ≤ (pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2 := by linarith
  have he1 : (pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2 ≤ δ := by linarith
  have hS := Sb0 m K₁ c₀ C i
  have hBβ := Bβ0 m K₁ c₀ C i
  have k4 := er4_le (Hn := (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card) (N := (pI m d1 K₁ c₀ C Cres B i).D) (kD_nonneg hC0 1) hU hε he0 O.Cf1 hτ0 hA hBβ
    (a3.trans b1) (a2.trans b1) he1 b1
  have hδ0 : 0 ≤ δ := hτ0.trans b1
  have k3 := er3_le (Hn := (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card) (N := (pI m d1 K₁ c₀ C Cres B i).D) (kD_nonneg hC0 (1 + 1 + (1 + 2))) hU hε he0
    O.Cf1 hτ0 hS hA hBβ (a3.trans b1) (a2.trans b1) he1 b3 b2 b4
  have hM : (0 : ℝ) ≤ (Mt m i : ℝ) := Nat.cast_nonneg _
  have hF0 : 0 ≤ (pI m d1 K₁ c₀ C Cres B i).Cf := by linarith [O.Cf1]
  replace k4 := k4.trans (mul_le_mul_of_nonneg_left (F4_mono (kD_nonneg hC0 1) hF0 hA hA' hBβ) hδ0)
  replace k3 := k3.trans (mul_le_mul_of_nonneg_left (F3_mono (kD_nonneg hC0 (1 + 1 + (1 + 2))) hF0 hS hA hA' hBβ) hδ0)
  have c4 := mul_le_mul_of_nonneg_right k4 hM
  have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k3 hM) (by norm_num : (0 : ℝ) ≤ 4)
  refine (add_le_add c4 c3).trans ?_
  rw [pI_J]
  obtain ⟨f4, hf4⟩ : ∃ f4, f4 = F4 (kD C0 1) (qp C i.y) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f3, f3 = F3 (kD C0 (1 + 1 + (1 + 2))) (qp C i.y) (Sb m K₁ c₀ C i) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) := ⟨_, rfl⟩
  have F40 : 0 ≤ f4 := by
    rw [hf4]
    exact F4_nonneg (kD_nonneg hC0 _) (qp_pos _ _).le (Am0 m K₁ c₀ C i) hBβ
  have F30 : 0 ≤ f3 := by
    rw [hf3]
    exact F3_nonneg (kD_nonneg hC0 _) (qp_pos _ _).le hS (Am0 m K₁ c₀ C i) hBβ
  have hff' : 16 * ((f4 + f3) * (Mt m i : ℝ)) ≤ qp B i.y := by
    rw [hf4, hf3]
    exact hff
  show δ * F4 (kD C0 1) (qp C i.y) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) * (Mt m i : ℝ) +
    4 * (δ * F3 (kD C0 (1 + 1 + (1 + 2))) (qp C i.y) (Sb m K₁ c₀ C i) (Am m K₁ c₀ C i) (Bβ m K₁ c₀ C i) (hc m K₁ C Cres i) (Dp C i) * (Mt m i : ℝ)) ≤ _
  rw [← hf4, ← hf3]
  have hE0 := (Real.exp_pos (-(T B i / 2))).le
  have q1 : δ * f4 * (Mt m i : ℝ) + 4 * (δ * f3 * (Mt m i : ℝ)) ≤ Real.exp (-(T B i / 2)) * (16 * ((f4 + f3) * (Mt m i : ℝ))) := by
    have g1 : 0 ≤ Real.exp (-(T B i / 2)) * (f4 * (Mt m i : ℝ)) := mul_nonneg hE0 (mul_nonneg F40 hM)
    have g2 : δ * f4 * (Mt m i : ℝ) + 4 * (δ * f3 * (Mt m i : ℝ)) = 4 * (Real.exp (-(T B i / 2)) * (f4 * (Mt m i : ℝ))) +
        16 * (Real.exp (-(T B i / 2)) * (f3 * (Mt m i : ℝ))) := by
      rw [hδ]
      ring
    have g3 : Real.exp (-(T B i / 2)) * (16 * ((f4 + f3) * (Mt m i : ℝ))) = 16 * (Real.exp (-(T B i / 2)) * (f4 * (Mt m i : ℝ))) +
        16 * (Real.exp (-(T B i / 2)) * (f3 * (Mt m i : ℝ))) := by ring
    rw [g2, g3]
    linarith
  refine q1.trans ((mul_le_mul_of_nonneg_left hff' hE0).trans (le_of_eq ?_))
  rw [qp_pol, ← Real.exp_add]
  congr 1
  unfold T
  ring

end Par

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the size of the powered costs of the core estimates

* `tySet_po`, `bx_po`, `icc_po` — the numbers of types and of amplitude bins are polynomial in the logarithms;
* `wid_po`, **`cPl_po`** — the polynomial loss of the core estimate depends on the rational height through its logarithm;
* `Par.cp` — the bound for the counts at the tops, **`cp_wp`**;
* **`cQ_wp`**, **`Par.main_wp`** — the main terms of the core estimates belong to the class of the powered costs.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes MeanZero Components
open Quasi (qp qp_mono one_le_qp qp_pos)
open Sec10 (Hs Ms)

noncomputable section

section Size

variable {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
include hx

/-- Fixed powers of a polynomial family. -/
theorem PO.npow {f : ι → ℝ} (hf : PO x f) (f0 : ∀ i, 0 ≤ f i) : ∀ n : ℕ, PO x fun i => f i ^ n
  | 0 => PO.mono (PO.const hx 1) fun i => le_of_eq (pow_zero _)
  | n + 1 => PO.mono (PO.mul hx (PO.npow hf f0 n) hf f0) fun i => le_of_eq (pow_succ _ _)

/-- The number of types. -/
theorem tySet_po {n : ι → ℕ} (hn : QP x fun i => (n i : ℝ)) (n1 : ∀ i, 1 ≤ n i) : PO x fun i => ((tySet (n i)).card : ℝ) := by
  have hl : PO x fun i => Real.log (n i : ℝ) := QP.lg hn fun i => Nat.cast_pos.2 (n1 i)
  have l0 : ∀ i, 0 ≤ Real.log (n i : ℝ) := fun i => Real.log_natCast_nonneg _
  have hb : 0 < Real.log (11 / 10) := Real.log_pos (by norm_num)
  have h1 : PO x fun i => 1 / Real.log (11 / 10) * Real.log (n i : ℝ) + 1 :=
    PO.add hx (PO.mul hx (PO.const hx _) hl l0) (PO.const hx 1)
  have h10 : ∀ i, 0 ≤ 1 / Real.log (11 / 10) * Real.log (n i : ℝ) + 1 := fun i =>
    add_nonneg (mul_nonneg (one_div_nonneg.2 hb.le) (l0 i)) zero_le_one
  refine PO.mono (PO.mul hx h1 h1 h10) fun i => ?_
  have e1 : ((Icc (0 : ℤ) (flog (n i))).card : ℝ) ≤ 1 / Real.log (11 / 10) * Real.log (n i : ℝ) + 1 := by
    have g0 : 0 ≤ flog (n i) := Int.floor_nonneg.2 (Real.logb_nonneg (by norm_num) (by exact_mod_cast n1 i))
    have g1 : ((flog (n i) : ℤ) : ℝ) ≤ 1 / Real.log (11 / 10) * Real.log (n i : ℝ) := by
      refine (Int.floor_le _).trans (le_of_eq ?_)
      unfold Real.logb
      rw [one_div_mul_eq_div]
    have g2 : (((Icc (0 : ℤ) (flog (n i))).card : ℕ) : ℤ) = flog (n i) + 1 := by
      rw [Int.card_Icc, sub_zero, Int.toNat_of_nonneg (by omega)]
    have g3 : (((Icc (0 : ℤ) (flog (n i))).card : ℕ) : ℝ) = ((flog (n i) : ℤ) : ℝ) + 1 := by exact_mod_cast g2
    rw [g3]
    linarith
  have e2 : ((tySet (n i)).card : ℝ) = ((Icc (0 : ℤ) (flog (n i))).card : ℝ) * ((Icc (0 : ℤ) (flog (n i))).card : ℝ) := by
    unfold tySet
    rw [card_product, Nat.cast_mul]
  rw [e2]
  exact mul_le_mul e1 e1 (Nat.cast_nonneg _) (h10 i)

omit hx in
/-- A binary logarithm against the natural one. -/
theorem bx_le {a : ℝ} (ha : 1 ≤ a) : ((bx a : ℤ) : ℝ) ≤ 2 * Real.log a := by
  have h1 : ((2 : ℕ) : ℝ) ^ Int.log 2 a ≤ a := Int.zpow_log_le_self one_lt_two (by linarith)
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ Int.log 2 a := zpow_pos (by norm_num) _
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_zpow, Nat.cast_ofNat] at h3
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h5 : (0 : ℤ) ≤ bx a := by
    have h6 : Int.log 2 (1 : ℝ) ≤ Int.log 2 a := Int.log_mono_right one_pos ha
    rwa [Int.log_one_right] at h6
  have h7 : (0 : ℝ) ≤ ((bx a : ℤ) : ℝ) := Int.cast_nonneg h5
  have h8 : ((bx a : ℤ) : ℝ) * Real.log 2 ≤ Real.log a := h3
  have h9 := mul_le_mul_of_nonneg_left h4 h7
  linarith

theorem bx_po {f : ι → ℝ} (hf : QP x f) (f1 : ∀ i, 1 ≤ f i) : PO x fun i => (((bx (f i)).toNat : ℕ) : ℝ) := by
  have h1 : PO x fun i => 2 * Real.log (f i) :=
    PO.mul hx (PO.const hx 2) (QP.lg hf fun i => by linarith [f1 i]) fun i => Real.log_nonneg (f1 i)
  refine PO.mono h1 fun i => ?_
  have h2 : (0 : ℤ) ≤ bx (f i) := by
    have h6 : Int.log 2 (1 : ℝ) ≤ Int.log 2 (f i) := Int.log_mono_right one_pos (f1 i)
    rwa [Int.log_one_right] at h6
  have h3 : ((((bx (f i)).toNat : ℕ) : ℤ) : ℝ) = ((bx (f i) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h2]
  rw [Int.cast_natCast] at h3
  rw [h3]
  exact bx_le (f1 i)

/-- The number of the amplitude bins between `e^{-T}` and `A`. -/
theorem icc_po {f T : ι → ℝ} (hf : QP x f) (f1 : ∀ i, 1 ≤ f i) (hT : PO x T) (T0 : ∀ i, 0 ≤ T i) :
    PO x fun i => ((Icc (bx (Real.exp (-T i))) (bx (f i))).card : ℝ) := by
  have h1 : PO x fun i => 2 * Real.log (f i) + 2 * T i + 2 :=
    PO.add hx (PO.add hx (PO.mul hx (PO.const hx 2) (QP.lg hf fun i => by linarith [f1 i]) fun i => Real.log_nonneg (f1 i))
      (PO.mul hx (PO.const hx 2) hT T0)) (PO.const hx 2)
  refine PO.mono h1 fun i => ?_
  have h2 := bx_le (f1 i)
  have h20 := Real.log_nonneg (f1 i)
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- the lower end
  have h5 : -(2 * T i) - 1 ≤ ((bx (Real.exp (-T i)) : ℤ) : ℝ) := by
    have g1 : Real.exp (-T i) < ((2 : ℕ) : ℝ) ^ (Int.log 2 (Real.exp (-T i)) + 1) := Int.lt_zpow_succ_log_self one_lt_two _
    have g2 := Real.log_le_log (Real.exp_pos _) g1.le
    rw [Real.log_exp, Real.log_zpow, Nat.cast_ofNat, Int.cast_add, Int.cast_one] at g2
    have g3 : -T i ≤ (((bx (Real.exp (-T i)) : ℤ) : ℝ) + 1) * Real.log 2 := g2
    by_contra hc
    have g4 : ((bx (Real.exp (-T i)) : ℤ) : ℝ) + 1 < -(2 * T i) := by linarith [not_le.1 hc]
    have g5 : (((bx (Real.exp (-T i)) : ℤ) : ℝ) + 1) * Real.log 2 < -(2 * T i) * Real.log 2 := mul_lt_mul_of_pos_right g4 (by linarith)
    have g6 : T i * (1 / 2) ≤ T i * Real.log 2 := mul_le_mul_of_nonneg_left h4 (T0 i)
    linarith
  rw [Int.card_Icc]
  have h6 : (((bx (f i) + 1 - bx (Real.exp (-T i))).toNat : ℕ) : ℝ) ≤ max (((bx (f i) + 1 - bx (Real.exp (-T i)) : ℤ)) : ℝ) 0 := by
    rcases le_total (0 : ℤ) (bx (f i) + 1 - bx (Real.exp (-T i))) with h | h
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      have h7 : ((((bx (f i) + 1 - bx (Real.exp (-T i))).toNat : ℕ) : ℤ) : ℝ) = ((bx (f i) + 1 - bx (Real.exp (-T i)) : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      rwa [Int.cast_natCast] at h7
    · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
      exact le_max_right _ _
  refine h6.trans (max_le ?_ (by linarith [T0 i]))
  push_cast
  linarith

/-! ### The loss of the core estimate -/

omit hx in
theorem ratio_mono {d d' H : ℕ} (hd : d ≤ d') (hH : 1 ≤ H) : heightScalarAssemblyRatio d H ≤ heightScalarAssemblyRatio d' H := by
  have h1 : H ^ d ≤ H ^ d' := Nat.pow_le_pow_right hH hd
  have h2 : 2 * (d + 1) * H ^ d + 1 ≤ 2 * (d' + 1) * H ^ d' + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 1)) h1) 1
  have h3 : (2 * (d + 1) * H ^ d + 1) ^ d ≤ (2 * (d' + 1) * H ^ d' + 1) ^ d' :=
    (Nat.pow_le_pow_left h2 d).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  have h4 : ((d * (2 * (d + 1) * H ^ d + 1) ^ d * H ^ d : ℕ) : ℝ) ≤ ((d' * (2 * (d' + 1) * H ^ d' + 1) ^ d' * H ^ d' : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (Nat.mul_le_mul hd h3) h1)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h4
  unfold heightScalarAssemblyRatio
  linarith

/-- The total width constant. -/
theorem wid_po {d H : ι → ℕ} (hd : PO x fun i => (d i : ℝ)) (hH : QP x fun i => (H i : ℝ)) (H1 : ∀ i, 1 ≤ H i) : PO x fun i => wid (d i) (H i) := by
  have d1 : PO x fun i => ((d i + 1 : ℕ) : ℝ) := PO.nadd hx hd (PO.nat hx 1)
  have p1 : QP x fun i => ((H i ^ (d i + 1) : ℕ) : ℝ) := QP.npow hx hH d1
  have p2 : QP x fun i => ((2 * (d i + 1 + 1) * H i ^ (d i + 1) + 1 : ℕ) : ℝ) :=
    QP.nadd hx (QP.nmul hx (QP.nmul hx (QP.nat hx 2) (QP.nadd hx d1.qp (QP.nat hx 1))) p1) (QP.nat hx 1)
  have p3 : QP x fun i => (((2 * (d i + 1 + 1) * H i ^ (d i + 1) + 1) ^ (d i + 1) : ℕ) : ℝ) := QP.npow hx p2 d1
  have p4 : QP x fun i => heightScalarAssemblyRatio (d i + 1) (H i) :=
    QP.add hx (QP.const hx 1) (QP.mul hx (QP.mul hx d1.qp p3 fun _ => Nat.cast_nonneg _) p1 fun _ => Nat.cast_nonneg _)
  have r1 : ∀ i, 1 ≤ heightScalarAssemblyRatio (d i + 1) (H i) := fun i => ratio_ge_one _ _
  have p5 : PO x fun i => Real.log (heightScalarAssemblyRatio (d i + 1) (H i)) := QP.lg p4 fun i => by linarith [r1 i]
  have p6 : PO x fun i => heightScalarAssemblyWidth (d i + 1) (H i) := by
    refine PO.mono (PO.mul hx (PO.const hx (1 / Real.log 2)) p5 fun i => Real.log_nonneg (r1 i)) fun i => le_of_eq ?_
    unfold heightScalarAssemblyWidth
    rw [one_div_mul_eq_div]
  refine PO.mono (PO.mul hx d1 p6 fun i => width_nonneg _ _) fun i => ?_
  have h1 : wid (d i) (H i) ≤ ∑ _k ∈ range (d i + 1), heightScalarAssemblyWidth (d i + 1) (H i) := by
    refine sum_le_sum fun k hk => ?_
    have g1 : k + 1 ≤ d i + 1 := by
      have := mem_range.1 hk
      omega
    unfold heightScalarAssemblyWidth
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ratio_ge_one (k + 1) (H i)]) (ratio_mono g1 (H1 i))) log2_pos.le
  refine h1.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **The polynomial loss of the core estimate.** -/
theorem cPl_po {C : ℝ} (hC : 0 ≤ C) {d H : ι → ℕ} (hd : PO x fun i => (d i : ℝ)) (hH : QP x fun i => (H i : ℝ)) (H1 : ∀ i, 1 ≤ H i) :
    PO x fun i => cPl C (d i) (H i) := by
  have d1 : PO x fun i => (d i : ℝ) + 1 := PO.add hx hd (PO.const hx 1)
  have d10 : ∀ i, 0 ≤ (d i : ℝ) + 1 := fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one
  have w := wid_po hx hd hH H1
  have w0 : ∀ i, 0 ≤ wid (d i) (H i) := fun i => wid_nonneg _ _
  have a1 : PO x fun i => cA (d i) (H i) :=
    PO.mul hx d1 (PO.add hx (PO.mul hx (PO.const hx 2) w w0) (PO.const hx 4)) fun i => by linarith [w0 i]
  have a0 : ∀ i, 0 ≤ cA (d i) (H i) := fun i => zero_le_one.trans (one_le_cA _ _)
  have g1 : PO x fun i => 2 + 8 * ((d i : ℝ) + 1) ^ 2 :=
    PO.add hx (PO.const hx 2) (PO.mul hx (PO.const hx 8) (PO.npow hx d1 d10 2) fun i => sq_nonneg _)
  have g10 : ∀ i, 1 ≤ 2 + 8 * ((d i : ℝ) + 1) ^ 2 := fun i => by linarith [sq_nonneg ((d i : ℝ) + 1)]
  have g2 : PO x fun i => Real.log (2 + 8 * ((d i : ℝ) + 1) ^ 2) := QP.lg g1.qp fun i => by linarith [g10 i]
  have e1 : PO x fun i => cE (d i) := by
    refine PO.mono (PO.add hx (PO.const hx 1) (PO.mul hx (PO.const hx (1 / Real.log 2)) g2 fun i => Real.log_nonneg (g10 i))) fun i => le_of_eq ?_
    unfold cE
    rw [one_div_mul_eq_div]
  have e0 : ∀ i, 0 ≤ cE (d i) := fun i => zero_le_one.trans (one_le_cE _)
  have a29 := PO.npow hx a1 a0 29
  have a290 : ∀ i, 0 ≤ cA (d i) (H i) ^ 29 := fun i => pow_nonneg (a0 i) 29
  have c1 : PO x fun i => cPc C (d i) (H i) := by
    refine PO.mono (PO.add hx (PO.add hx (PO.const hx 1) a1) (PO.mul hx (PO.const hx (1 / cD)) (PO.mul hx (PO.mul hx (PO.const hx C) e1 e0) a29 a290)
      fun i => mul_nonneg (mul_nonneg hC (e0 i)) (a290 i))) fun i => le_of_eq ?_
    unfold cPc
    rw [one_div_mul_eq_div]
  have c0 : ∀ i, 0 ≤ cPc C (d i) (H i) := fun i =>
    add_nonneg (add_nonneg zero_le_one (a0 i)) (div_nonneg (mul_nonneg (mul_nonneg hC (e0 i)) (a290 i)) cD_pos.le)
  exact PO.mul hx (PO.npow hx c1 c0 2) (PO.const hx _) fun _ => by positivity

end Size

/-! ### The main terms -/

section Main

variable {ι : Type*} {ℓ P : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (hP : ∀ i, 1 ≤ P i)
include hℓ hP

/-- **The constant of one height, type and pattern** is in the class of the powered costs. -/
theorem cQ_wp (a b CL : ℝ) {Pl Cp : ι → ℝ} {E D : ι → ℕ} (h1 : WP ℓ P Pl) (h10 : ∀ i, 0 ≤ Pl i) (h2 : WP ℓ P Cp) (h20 : ∀ i, 0 ≤ Cp i)
    (h3 : WP ℓ P fun i => (E i : ℝ)) (h4 : WP ℓ P fun i => (D i : ℝ)) : WP ℓ P fun i => cQ a b CL (Pl i) (Cp i) (E i) (D i) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = |CL ^ (1 - b + b * a) * (96 * cGap a b) * ((1 / (1 - tw (1 / 4 - (1 - b + b * a)))) * (1 / (1 - tw (1 / 4 - (1 - b + b * a)))) *
    (1 / (1 - tw (1 / 4 - (1 - b + b * a)))))| := ⟨_, rfl⟩
  have s1 : WP ℓ P fun i => (E i : ℝ) + D i + 3 := WP.add hℓ hP (WP.add hℓ hP h3 h4) (WP.const hℓ hP 3)
  have s10 : ∀ i, 0 ≤ (E i : ℝ) + D i + 3 := fun i => add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have s2 := WP.mul hℓ hP (WP.mul hℓ hP h1 (WP.npow hℓ hP h2 h20 2) fun i => sq_nonneg _) s1 s10
  have s20 : ∀ i, 0 ≤ Pl i * Cp i ^ 2 * ((E i : ℝ) + D i + 3) := fun i => mul_nonneg (mul_nonneg (h10 i) (sq_nonneg _)) (s10 i)
  refine (WP.mul hℓ hP (WP.const hℓ hP k) s2 s20).mono fun i => ?_
  have e : cQ a b CL (Pl i) (Cp i) (E i) (D i) = CL ^ (1 - b + b * a) * (96 * cGap a b) * ((1 / (1 - tw (1 / 4 - (1 - b + b * a)))) *
      (1 / (1 - tw (1 / 4 - (1 - b + b * a)))) * (1 / (1 - tw (1 / 4 - (1 - b + b * a))))) * (Pl i * Cp i ^ 2 * ((E i : ℝ) + D i + 3)) := by
    unfold cQ
    ring
  rw [e, hk]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (s20 i)

end Main

namespace Par

variable (m d1 K₁ c₀ C : ℕ) (Cres C0 : ℝ) (B : ℕ)

theorem Dp1 (i : Ix) : 1 ≤ Dp C i := Nat.ceil_pos.2 (qp_pos _ _)

theorem H1 (hr : 0 ≤ Cres) (i : Ix) : 1 ≤ (pI m d1 K₁ c₀ C Cres B i).H := by
  have h1 := (Inp.box_H (pI_ok m d1 K₁ c₀ C Cres B hr i) (h := 16) (by omega) (by have := Inp.J_big (p := pI m d1 K₁ c₀ C Cres B i); omega)).1
  have h2 : 0 < 6 ^ (16 - 10) * 36 := by positivity
  omega

/-- The tolerance of the exceptional set of the tops. -/
def εl (i : Ix) : ℝ := 1 / (256 * (Ls m d1 i : ℝ))

/-- The threshold of the cuts of the sides. -/
def tt (i : Ix) : ℝ := 1280 * (Ls m d1 i : ℝ)

/-- The small overhead in the energies of the sides. -/
def vG (i : Ix) : ℝ := gEa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) i.K

/-- The square budget of the sides. -/
def EB (i : Ix) : ℝ := 9 * (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i

/-- **The bound for the counts at the tops.** -/
def cp (i : Ix) : ℝ := cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) +
  16 * (tt m d1 i * EB m d1 K₁ c₀ C Cres B i) + 1

/-- **The overhead of the energies.** -/
theorem vG_l : QP Ix.l (vG m d1 K₁ c₀ C Cres B) :=
  gEa_ov Ix.l0 (p := pI m d1 K₁ c₀ C Cres B) (b := bd m d1 K₁ c₀ C) (D2 m K₁) (logD_l m K₁) (mw_l m d1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (N1 m K₁) (logN_l m K₁) (Ix.po_ov (dq_x m)) K_l

theorem vG4 (i : Ix) : 4 ≤ vG m d1 K₁ c₀ C Cres B i := gEa_one _ (b := bd m d1 K₁ c₀ C i) zero_le_one _

theorem Kb_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr fun i => ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Ix.po_wp (Kb_y m d1 K₁ c₀ C Cres B hr)

theorem EB_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr (EB m d1 K₁ c₀ C Cres B) :=
  WP.mul Ix.l0 Ix.pr1 (WP.mul Ix.l0 Ix.pr1 (WP.const Ix.l0 Ix.pr1 9) (WP.add Ix.l0 Ix.pr1 (Kb_wp m d1 K₁ c₀ C Cres B hr) (WP.const Ix.l0 Ix.pr1 1))
    fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) (Ix.ov_wp (vG_l m d1 K₁ c₀ C Cres B)) fun i => by linarith [vG4 m d1 K₁ c₀ C Cres B i]

theorem EB36 (i : Ix) : 36 ≤ EB m d1 K₁ c₀ C Cres B i := by
  have h1 := vG4 m d1 K₁ c₀ C Cres B i
  have h2 : (0 : ℝ) ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Nat.cast_nonneg _
  have h3 := mul_le_mul (by linarith : (9 : ℝ) ≤ 9 * (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1)) h1 (by norm_num) (by linarith)
  unfold EB
  linarith

theorem Ls_wp : WP Ix.l Ix.pr fun i => (Ls m d1 i : ℝ) := Ix.ov_wp (Ix.po_ov (ls_x m d1))

theorem tt_wp : WP Ix.l Ix.pr (tt m d1) := WP.mul Ix.l0 Ix.pr1 (WP.const Ix.l0 Ix.pr1 1280) (Ls_wp m d1) fun _ => Nat.cast_nonneg _

theorem tt0 (i : Ix) : 0 < tt m d1 i := mul_pos (by norm_num) (Nat.cast_pos.2 (Ls1 m d1 i))

theorem εl0 (i : Ix) : 0 < εl m d1 i := one_div_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 (Ls1 m d1 i)))

/-- The energy of the linear sides is a small overhead. -/
theorem eSd_vG (hr : 0 ≤ Cres) (i : Ix) : eSd (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) ≤ gSd (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) :=
  eSd_le (κ_tol m d1 K₁ c₀ C Cres B hr i).2.1

theorem gSd_vG (i : Ix) : gSd (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) ≤ vG m d1 K₁ c₀ C Cres B i := by
  have h1 := gSd_nonneg (pI m d1 K₁ c₀ C Cres B i) (b := bd m d1 K₁ c₀ C i) zero_le_one
  have h2 := gFz_nonneg (b := bd m d1 K₁ c₀ C i) zero_le_one
  have h3 : 0 ≤ 2 * (bd m d1 K₁ c₀ C i).Θ ^ 2 * (i.K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold vG gEa
  linarith

theorem hup_y (hr : 0 ≤ Cres) : PO Ix.y fun i => ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card : ℝ) := by
  refine PO.mono (hc_y m K₁ C Cres hr) fun i => le_of_eq ?_
  rw [pI_J]
  rfl

theorem ty_y : PO Ix.y fun i => ((tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) := tySet_po Ix.y0 (n := Dp C) (Dp_y C) (Dp1 C)

theorem Ac1 (i : Ix) : 1 ≤ Ac m K₁ c₀ C i := by linarith [Ac4 m K₁ c₀ C i]

/-- The terms of the rows at the tops are a small overhead. -/
theorem eTp_l : QP Ix.l fun i => eTp (bd m d1 K₁ c₀ C i) := by
  have h1 := cTo_ov Ix.l0 (D2 m K₁) (logD_l m K₁) (mw_l m d1)
  have h2 := QP.add Ix.l0 (QP.mul Ix.l0 (QP.const Ix.l0 4) h1 fun i => mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))) (sq_nonneg _))
    (QP.const Ix.l0 1)
  refine QP.mono h2 fun i => le_of_eq ?_
  show (2 : ℝ) ^ 2 * (cTo 2 (D m K₁ i) (mw m d1 i) * 1) + 1 = 4 * cTo 2 (D m K₁ i) (mw m d1 i) + 1
  ring

theorem eTp0 (i : Ix) : 0 ≤ eTp (bd m d1 K₁ c₀ C i) :=
  add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))) (sq_nonneg _)) zero_le_one)) zero_le_one

/-- **The counts at the tops** are in the class of the powered costs. -/
theorem cp_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr (cp m d1 K₁ c₀ C Cres B) := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have n1 := Ix.po_wp (hup_y m d1 K₁ c₀ C Cres B hr)
  have n2 := Ix.po_wp (ty_y m d1 K₁ c₀ C Cres B)
  have n3 := Ix.po_wp (icc_po Ix.y0 (Ac_y m K₁ c₀ C) (Ac1 m K₁ c₀ C) (T_y B) (T0 B))
  have n4 := WP.mul l0 p1 n1 (WP.mul l0 p1 n2 n3 fun _ => Nat.cast_nonneg _) fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have k1 : WP Ix.l Ix.pr fun i => 3 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1 :=
    WP.add l0 p1 (WP.mul l0 p1 (WP.const l0 p1 3) (Kb_wp m d1 K₁ c₀ C Cres B hr) fun _ => Nat.cast_nonneg _) (WP.const l0 p1 1)
  have k10 : ∀ i, 0 ≤ 3 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1 := fun i => add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one
  have g0 : ∀ i, 0 ≤ vG m d1 K₁ c₀ C Cres B i := fun i => by linarith [vG4 m d1 K₁ c₀ C Cres B i]
  have k2 : WP Ix.l Ix.pr fun i => 16 * eTp (bd m d1 K₁ c₀ C i) + 16 * (3 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i :=
    WP.add l0 p1 (WP.mul l0 p1 (WP.const l0 p1 16) (Ix.ov_wp (eTp_l m d1 K₁ c₀ C)) (eTp0 m d1 K₁ c₀ C))
      (WP.mul l0 p1 (WP.mul l0 p1 (WP.const l0 p1 16) k1 k10) (Ix.ov_wp (vG_l m d1 K₁ c₀ C Cres B)) g0)
  have k20 : ∀ i, 0 ≤ 16 * eTp (bd m d1 K₁ c₀ C i) + 16 * (3 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i := fun i =>
    add_nonneg (mul_nonneg (by norm_num) (eTp0 m d1 K₁ c₀ C i)) (mul_nonneg (mul_nonneg (by norm_num) (k10 i)) (g0 i))
  have k3 := WP.mul l0 p1 (WP.mul l0 p1 n4 k2 k20) (WP.mul l0 p1 (WP.const l0 p1 256) (Ls_wp m d1) fun _ => Nat.cast_nonneg _)
    fun _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have k4 := WP.mul l0 p1 (WP.const l0 p1 4) k3 fun i => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _))) (k20 i)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hE := EB_wp m d1 K₁ c₀ C Cres B hr
  have E0 : ∀ i, 0 ≤ EB m d1 K₁ c₀ C Cres B i := fun i => by linarith [EB36 m d1 K₁ c₀ C Cres B i]
  have k5 := WP.mul l0 p1 (WP.const l0 p1 16) (WP.mul l0 p1 (tt_wp m d1) hE E0) fun i => mul_nonneg (tt0 m d1 i).le (E0 i)
  refine (WP.add l0 p1 (WP.add l0 p1 k4 k5) (WP.const l0 p1 1)).mono fun i => ?_
  have hs := (eSd_vG m d1 K₁ c₀ C Cres B hr i).trans (gSd_vG m d1 K₁ c₀ C Cres B i)
  have e1 : cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) ≤
      4 * (((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card : ℝ) * (((tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
        ((Icc (bx (Real.exp (-T B i))) (bx (Ac m K₁ c₀ C i))).card : ℝ)) *
          (16 * eTp (bd m d1 K₁ c₀ C i) + 16 * (3 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i) * (256 * (Ls m d1 i : ℝ))) := by
    unfold cTop εl
    rw [div_div_eq_mul_div, div_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by norm_num) (k10 i)))) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
  unfold cp
  exact add_le_add (add_le_add e1 le_rfl) le_rfl

theorem cTop0 (hr : 0 ≤ Cres) (i : Ix) : 0 ≤ cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) := by
  have h1 := eSd_nonneg (pI_ok m d1 K₁ c₀ C Cres B hr i) (b := bd m d1 K₁ c₀ C i) zero_le_one
  exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (eTp0 m d1 K₁ c₀ C i))
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h1))) (εl0 m d1 i).le)

theorem cp1 (hr : 0 ≤ Cres) (i : Ix) : 1 ≤ cp m d1 K₁ c₀ C Cres B i := by
  have h1 := cTop0 m d1 K₁ c₀ C Cres B hr i
  have h2 := mul_nonneg (tt0 m d1 i).le (by linarith [EB36 m d1 K₁ c₀ C Cres B i] : 0 ≤ EB m d1 K₁ c₀ C Cres B i)
  unfold cp
  linarith

/-- The number of the dyadic steps of the counts. -/
def Dd (i : Ix) : ℕ := c2 (NT m d1 K₁ C i : ℝ)

theorem Dd_y : PO Ix.y fun i => (Dd m d1 K₁ C i : ℝ) := QP.c2 Ix.y0 (NT_y m d1 K₁ C)

/-- **The main terms of the core estimates**, for any number `n` of core roles. -/
theorem main_wp (hr : 0 ≤ Cres) {C' : ℝ} (hC : 0 ≤ C') (n : ℕ) (CL : ℝ) : ∃ g : Ix → ℝ, WP Ix.l Ix.pr g ∧ (∀ i, 0 ≤ g i) ∧ ∀ i,
    ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin n => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
      cQ Freq.p0 (1 / 240) CL (cPl C' (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H) (cp m d1 K₁ c₀ C Cres B i)
        (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i) ≤ g i := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have hpl := Ix.po_wp (cPl_po Ix.y0 hC (d := fun i => (pI m d1 K₁ c₀ C Cres B i).dm) (H := fun i => (pI m d1 K₁ c₀ C Cres B i).H) (Ix.po_xy (dq_x m))
    (H_y m d1 K₁ c₀ C Cres B hr) (H1 m d1 K₁ c₀ C Cres B hr))
  have hpl0 : ∀ i, 0 ≤ cPl C' (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H := fun i => mul_nonneg (sq_nonneg _) (by positivity)
  have q := cQ_wp l0 p1 Freq.p0 (1 / 240) CL hpl hpl0 (cp_wp m d1 K₁ c₀ C Cres B hr) (fun i => zero_le_one.trans (cp1 m d1 K₁ c₀ C Cres B hr i))
    (Ix.po_wp (bx_po Ix.y0 (Ac_y m K₁ c₀ C) (Ac1 m K₁ c₀ C))) (Ix.po_wp (Dd_y m d1 K₁ C))
  have n1 := Ix.po_wp (hup_y m d1 K₁ c₀ C Cres B hr)
  have n2 := Ix.po_wp (PO.npow Ix.y0 (ty_y m d1 K₁ c₀ C Cres B) (fun _ => Nat.cast_nonneg _) n)
  have n3 := WP.mul l0 p1 n1 n2 fun _ => pow_nonneg (Nat.cast_nonneg _) n
  have q' : WP Ix.l Ix.pr fun i => max (cQ Freq.p0 (1 / 240) CL (cPl C' (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H)
      (cp m d1 K₁ c₀ C Cres B i) (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i)) 0 := by
    obtain ⟨c, hc⟩ := q
    exact ⟨c, fun i => max_le (hc i) (wp_nonneg c _ (p1 i))⟩
  refine ⟨_, WP.mul l0 p1 n3 q' fun _ => le_max_right _ _, fun i => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) n))
    (le_max_right _ _), fun i => ?_⟩
  have e : ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin n => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) =
      ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card : ℝ) * ((tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) ^ n := by
    rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [e]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) n))

end Par

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the order of the parameters (pp. 91-92)

Section 10.2 gives, on the retained cells of one attempt, the bound

`C_q [η^ε P^{C₄} + (1 + C_N) P^{-1/2} G₀ (K + 2)^{C₁₉ (q - 2)}] |R| + O(e^{-k} |R|)`

with `K ≤ C_q (1 + k + P)^{C₅}` and `G₀ ≤ exp(C_q (1 + log 2k)^{C₆})`.  The exponents are given before `q`.

* `polylog_le` — a polylogarithm is at most `β X^θ` plus a constant;
* `ceil_bounds` — `P = ⌈η^{-α}⌉` lies between `e^{αY}` and `2 e^{αY}`, where `η = e^{-Y}`;
* **`params`** — the choice of `q` with `C₁₉ C₅ (q - 2) < 1/8` and of `α` with `α C₄ < ε/2`; the bound becomes
  `M η^{c}(1 + C_N)`;
* `RetainedBound` — the estimate of 10.2, proved as `retained_bound` in `Section10/Parameters.lean`;
* **`active_of_retained`**, `theorem_1_1_of_retained` — it implies `ActiveBound`, and with Theorem 4.7 also Theorem 1.1.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- **A polylogarithm against a power.** -/
theorem polylog_le (n : ℕ) {A β θ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hθ : 0 < θ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
    A * (1 + Real.log (2 * X)) ^ n ≤ β * X ^ θ + B := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ / ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos hθ hn
  obtain ⟨a, ha⟩ : ∃ a, a = A * (2 + 1 / δ) ^ n := ⟨_, rfl⟩
  have hu : 0 ≤ 2 + 1 / δ := add_nonneg zero_le_two (one_div_nonneg.2 hδ0.le)
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg hA (pow_nonneg hu n)
  have hq0 : 0 ≤ a / β := div_nonneg ha0 hβ.le
  refine ⟨a * (a / β) ^ n, mul_nonneg ha0 (pow_nonneg hq0 n), fun X hX => ?_⟩
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  obtain ⟨t, ht⟩ : ∃ t, t = X ^ δ := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Real.one_le_rpow hX hδ0.le
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have h1 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have h2 : 1 + Real.log (2 * X) ≤ (2 + 1 / δ) * t := by
    have g1 : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul two_ne_zero hX0.ne'
    have g2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
    have g3 : Real.log X ≤ X ^ δ / δ := Real.log_le_rpow_div hX0.le hδ0
    rw [← ht] at g3
    have g4 : (2 + 1 / δ) * t = 2 * t + t / δ := by ring
    rw [g1, g4]
    linarith
  have h3 : X ^ θ = t ^ (n + 1) := by
    have g1 : θ = δ * ((n + 1 : ℕ) : ℝ) := by
      rw [hδ, div_mul_cancel₀ _ hn.ne']
    rw [ht, g1, Real.rpow_mul hX0.le, Real.rpow_natCast]
  have h4 : A * (1 + Real.log (2 * X)) ^ n ≤ a * t ^ n := by
    have g1 : (1 + Real.log (2 * X)) ^ n ≤ ((2 + 1 / δ) * t) ^ n := pow_le_pow_left₀ (add_nonneg zero_le_one h1) h2 n
    refine (mul_le_mul_of_nonneg_left g1 hA).trans (le_of_eq ?_)
    rw [ha, mul_pow, mul_assoc]
  rw [h3]
  refine h4.trans ?_
  have g0 : 0 ≤ t ^ n := pow_nonneg ht0 n
  rcases le_total (a / β) t with h | h
  · have g1 : a ≤ β * t := by
      have g2 := (div_le_iff₀ hβ).1 h
      linarith
    have g3 := mul_le_mul_of_nonneg_right g1 g0
    have g4 : β * t * t ^ n = β * t ^ (n + 1) := by ring
    rw [g4] at g3
    linarith [mul_nonneg ha0 (pow_nonneg hq0 n)]
  · have g1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 h n) ha0
    linarith [mul_nonneg hβ.le (pow_nonneg ht0 (n + 1))]

/-- `P = ⌈η^{-α}⌉` for `η = e^{-Y}`. -/
theorem ceil_bounds {α Y : ℝ} (hα : 0 < α) (hY : 0 ≤ Y) : Real.exp (α * Y) ≤ (⌈Real.exp (-Y) ^ (-α)⌉₊ : ℝ) ∧
    (⌈Real.exp (-Y) ^ (-α)⌉₊ : ℝ) ≤ 2 * Real.exp (α * Y) := by
  have h1 : Real.exp (-Y) ^ (-α) = Real.exp (α * Y) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [h1]
  refine ⟨Nat.le_ceil _, ?_⟩
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos (α * Y)).le).le
  have h3 : 1 ≤ Real.exp (α * Y) := Real.one_le_exp (mul_nonneg hα.le hY)
  linarith

/-- **The choice of the parameters** (Section 10.3).  First `q` and `α`, depending only on the absolute exponents; then the
constant `C_q`.  With `η = e^{-Y}`, `Y = X^{1/m}`, and `P = ⌈η^{-α}⌉`, the bound of 10.2 is at most `M e^{-cY} (1 + Z)`. -/
theorem params {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (C₄ C₅ C₆ C₁₉ : ℕ) : ∃ q α : ℝ, 2 < q ∧ q < 3 ∧ 0 < α ∧
    ∀ Cq : ℝ, 0 ≤ Cq → ∃ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∀ X : ℝ, 1 ≤ X → ∀ Y : ℝ, Y = X ^ ((m : ℝ)⁻¹) → ∀ P : ℕ,
      P = ⌈Real.exp (-Y) ^ (-α)⌉₊ → ∀ Kb G₀ : ℝ, 0 ≤ Kb → Kb ≤ Cq * (1 + X + P) ^ C₅ → 0 ≤ G₀ →
      G₀ ≤ Real.exp (Cq * (1 + Real.log (2 * X)) ^ C₆) → ∀ Z : ℝ, 0 ≤ Z →
        Cq * (Real.exp (-Y) ^ ε * (P : ℝ) ^ C₄ + (1 + Z) * (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ ((C₁₉ : ℝ) * (q - 2))) +
          Cq * Real.exp (-X) ≤ M * Real.exp (-c * Y) * (1 + Z) := by
  -- the choices
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / (8 * ((C₅ : ℝ) * C₁₉ + 1)) := ⟨_, rfl⟩
  have hCC : 0 ≤ (C₅ : ℝ) * C₁₉ := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hden : 0 < 8 * ((C₅ : ℝ) * C₁₉ + 1) := by linarith
  have hd0 : 0 < d := by
    rw [hd]
    exact one_div_pos.2 hden
  have hd1 : d < 1 := by
    rw [hd, div_lt_one hden]
    linarith
  have hds : (C₅ : ℝ) * (C₁₉ * d) ≤ 1 / 8 := by
    have g1 : (C₅ : ℝ) * (C₁₉ * d) = ((C₅ : ℝ) * C₁₉) / (8 * ((C₅ : ℝ) * C₁₉ + 1)) := by
      rw [hd]
      ring
    rw [g1, div_le_iff₀ hden]
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ε / (2 * ((C₄ : ℝ) + 1)) := ⟨_, rfl⟩
  have hC4 : (0 : ℝ) ≤ C₄ := Nat.cast_nonneg _
  have hden4 : 0 < 2 * ((C₄ : ℝ) + 1) := by linarith
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hε hden4
  have hα4 : (C₄ : ℝ) * α ≤ ε / 2 := by
    have g1 : α * (2 * ((C₄ : ℝ) + 1)) = ε := by
      rw [hα]
      exact div_mul_cancel₀ _ hden4.ne'
    have g2 : α * (2 * ((C₄ : ℝ) + 1)) = 2 * (C₄ * α) + 2 * α := by ring
    linarith
  refine ⟨2 + d, α, by linarith, by linarith, hα0, fun Cq hCq => ?_⟩
  -- the constants
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.1 hm
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hθ : 0 < (m : ℝ)⁻¹ := inv_pos.2 hmr
  have hθ1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  obtain ⟨B, hB, hpoly⟩ := polylog_le C₆ hCq (div_pos hα0 (by norm_num : (0 : ℝ) < 8)) hθ
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, B₂ = (m.factorial : ℝ) / α ^ m := ⟨_, rfl⟩
  have hB₂0 : 0 ≤ B₂ := by
    rw [hB₂]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0.le _)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (Cq + 2) * (2 * B₂ + 1) ^ C₅ := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (C₁₉ : ℝ) * d := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact mul_nonneg (Nat.cast_nonneg _) hd0.le
  have hUs : 0 ≤ U ^ s := Real.rpow_nonneg hU0 s
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (ε / 2) (α / 4)) 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (lt_min (half_pos hε) (div_pos hα0 (by norm_num))) one_pos
  have hc1 : c ≤ ε / 2 := by
    rw [hc]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ α / 4 := by
    rw [hc]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ 1 := by
    rw [hc]
    exact min_le_right _ _
  have hM0 : 0 ≤ Cq * (2 ^ C₄ + Real.exp B * U ^ s) + Cq := by
    have g1 : 0 ≤ (2 : ℝ) ^ C₄ + Real.exp B * U ^ s := add_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (Real.exp_pos B).le hUs)
    exact add_nonneg (mul_nonneg hCq g1) hCq
  refine ⟨Cq * (2 ^ C₄ + Real.exp B * U ^ s) + Cq, c, hM0, hc0, ?_⟩
  intro X hX Y hY P hP Kb G₀ hKb0 hKb hG0 hG Z hZ
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Real.rpow_nonneg hX0 _
  have hYX : Y ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX hθ1
    rw [Real.rpow_one, ← hY] at h
    exact h
  have hYm : Y ^ m = X := by
    rw [hY]
    exact Real.rpow_inv_natCast_pow hX0 hm0
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (α * Y) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (mul_nonneg hα0.le hY0)
  have hE0 : 0 < E := zero_lt_one.trans_le hE1
  obtain ⟨hP1, hP2⟩ := ceil_bounds hα0 hY0
  rw [← hP, ← hE] at hP1 hP2
  have hPp : (0 : ℝ) < P := hE0.trans_le hP1
  have hPo : (1 : ℝ) ≤ P := hE1.trans hP1
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-c * Y) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact (Real.exp_pos _).le
  have toW : ∀ {y : ℝ}, c * Y ≤ y → Real.exp (-y) ≤ W := by
    intro y hy
    rw [hW]
    exact Real.exp_le_exp.2 (by linarith)
  -- the powered estimates
  have t1 : Real.exp (-Y) ^ ε * (P : ℝ) ^ C₄ ≤ 2 ^ C₄ * W := by
    have g1 : (P : ℝ) ^ C₄ ≤ (2 * E) ^ C₄ := pow_le_pow_left₀ hPp.le hP2 C₄
    have g2 : (2 * E) ^ C₄ = 2 ^ C₄ * Real.exp ((C₄ : ℝ) * (α * Y)) := by
      rw [mul_pow, hE, ← Real.exp_nat_mul]
    have g3 : Real.exp (-Y) ^ ε = Real.exp (-Y * ε) := (Real.exp_mul _ _).symm
    rw [g2] at g1
    rw [g3]
    refine (mul_le_mul_of_nonneg_left g1 (Real.exp_pos _).le).trans ?_
    have g4 : Real.exp (-Y * ε) * (2 ^ C₄ * Real.exp ((C₄ : ℝ) * (α * Y))) =
        2 ^ C₄ * Real.exp (-(Y * ε - (C₄ : ℝ) * α * Y)) := by
      have g5 : -(Y * ε - (C₄ : ℝ) * α * Y) = -Y * ε + (C₄ : ℝ) * (α * Y) := by ring
      rw [g5, Real.exp_add]
      ring
    rw [g4]
    refine mul_le_mul_of_nonneg_left (toW ?_) (pow_nonneg zero_le_two _)
    have g6 := mul_le_mul_of_nonneg_right hα4 hY0
    have g7 := mul_le_mul_of_nonneg_right hc1 hY0
    linarith
  -- the block length
  have k1 : X ≤ B₂ * P := by
    have g1 : (α * Y) ^ m / (m.factorial : ℝ) ≤ Real.exp (α * Y) :=
      Real.pow_div_factorial_le_exp (α * Y) (mul_nonneg hα0.le hY0) m
    rw [← hE, mul_pow, hYm, div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos m))] at g1
    have hαm : 0 < α ^ m := pow_pos hα0 m
    have g2 : X ≤ E * (m.factorial : ℝ) / α ^ m := by
      rw [le_div_iff₀ hαm]
      linarith
    have g3 : E * (m.factorial : ℝ) / α ^ m = B₂ * E := by
      rw [hB₂]
      ring
    rw [g3] at g2
    exact g2.trans (mul_le_mul_of_nonneg_left hP1 hB₂0)
  have k2 : 1 + X + P ≤ (2 * B₂ + 1) * P := by
    have g1 : (2 * B₂ + 1) * (P : ℝ) = 2 * (B₂ * P) + P := by ring
    rw [g1]
    linarith
  have k3 : Kb + 2 ≤ U * (P : ℝ) ^ C₅ := by
    have g0 : (1 : ℝ) ≤ 1 + X + P := by linarith
    have g1 : 1 ≤ (1 + X + P) ^ C₅ := one_le_pow₀ g0
    have g2 : (1 + X + (P : ℝ)) ^ C₅ ≤ ((2 * B₂ + 1) * P) ^ C₅ := pow_le_pow_left₀ (by linarith) k2 C₅
    have g3 : Kb + 2 ≤ (Cq + 2) * (1 + X + P) ^ C₅ := by
      rw [add_mul]
      linarith
    refine (g3.trans (mul_le_mul_of_nonneg_left g2 (by linarith))).trans (le_of_eq ?_)
    rw [hU, mul_pow, mul_assoc]
  have k4 : (Kb + 2) ^ s ≤ U ^ s * (P : ℝ) ^ (1 / 8 : ℝ) := by
    have g1 := Real.rpow_le_rpow (by linarith : 0 ≤ Kb + 2) k3 hs0
    rw [Real.mul_rpow hU0 (pow_nonneg hPp.le _), ← Real.rpow_natCast, ← Real.rpow_mul hPp.le] at g1
    refine g1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hPo ?_) hUs)
    rw [hs]
    exact hds
  -- the strong energy factor
  have k5 : G₀ ≤ Real.exp B * (P : ℝ) ^ (1 / 8 : ℝ) := by
    have g1 := hpoly X hX
    rw [← hY] at g1
    have g2 : Real.exp (α / 8 * Y + B) = Real.exp B * E ^ (1 / 8 : ℝ) := by
      have g3 : α / 8 * Y + B = B + α * Y * (1 / 8) := by ring
      rw [g3, Real.exp_add, Real.exp_mul, ← hE]
    refine (hG.trans (Real.exp_le_exp.2 g1)).trans ?_
    rw [g2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE0.le hP1 (by norm_num)) (Real.exp_pos B).le
  have t2 : (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ s ≤ Real.exp B * U ^ s * W := by
    have hPh : 0 ≤ (P : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hPp.le _
    have hP8 : 0 ≤ (P : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hPp.le _
    have g1 : (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ s ≤
        (P : ℝ) ^ (-(1 / 2) : ℝ) * (Real.exp B * (P : ℝ) ^ (1 / 8 : ℝ)) * (U ^ s * (P : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left k5 hPh) k4 (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg hPh (mul_nonneg (Real.exp_pos B).le hP8))
    have g2 : (P : ℝ) ^ (-(1 / 4) : ℝ) = (P : ℝ) ^ (-(1 / 2) : ℝ) * (P : ℝ) ^ (1 / 8 : ℝ) * (P : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hPp, ← Real.rpow_add hPp]
      congr 1
      norm_num
    have g3 : (P : ℝ) ^ (-(1 / 2) : ℝ) * (Real.exp B * (P : ℝ) ^ (1 / 8 : ℝ)) * (U ^ s * (P : ℝ) ^ (1 / 8 : ℝ)) =
        Real.exp B * U ^ s * (P : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [g2]
      ring
    have g4 : (P : ℝ) ^ (-(1 / 4) : ℝ) ≤ E ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hE0 hP1 (by norm_num)
    have g5 : E ^ (-(1 / 4) : ℝ) = Real.exp (-(α / 4 * Y)) := by
      rw [hE, ← Real.exp_mul]
      congr 1
      ring
    rw [g3] at g1
    refine g1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos B).le hUs))
    rw [g5] at g4
    exact g4.trans (toW (mul_le_mul_of_nonneg_right hc2 hY0))
  have t3 : Real.exp (-X) ≤ W := by
    refine toW ?_
    have g1 := mul_le_mul_of_nonneg_right hc3 hY0
    linarith
  -- together
  have hs' : (C₁₉ : ℝ) * (2 + d - 2) = s := by
    rw [hs]
    ring
  rw [hs', ← hW]
  have hZ1 : 0 ≤ 1 + Z := by linarith
  have w1 : W ≤ W * (1 + Z) := by linarith [mul_nonneg hW0 hZ]
  have a1 : Real.exp (-Y) ^ ε * (P : ℝ) ^ C₄ ≤ 2 ^ C₄ * (W * (1 + Z)) :=
    t1.trans (mul_le_mul_of_nonneg_left w1 (pow_nonneg zero_le_two _))
  have a2 : (1 + Z) * (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ s ≤ Real.exp B * U ^ s * (W * (1 + Z)) := by
    have g1 := mul_le_mul_of_nonneg_left t2 hZ1
    have g2 : (1 + Z) * (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ s =
        (1 + Z) * ((P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ s) := by ring
    have g3 : Real.exp B * U ^ s * (W * (1 + Z)) = (1 + Z) * (Real.exp B * U ^ s * W) := by ring
    rw [g2, g3]
    exact g1
  have a3 := t3.trans w1
  have b1 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hCq
  have b2 := mul_le_mul_of_nonneg_left a3 hCq
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  ring

/-! ### The estimate on retained cells -/

/-- **The estimate of Section 10.2**: one attempt on a segment, with the parameters still free.  The exponents `ε, C₄, C₅, C₆, C₁₉`
depend only on those of Section 5; then `q ∈ (2, 3)` and `α > 0` are arbitrary, `P = ⌈η^{-α}⌉`, and the block length `Kb` and the
strong energy factor `G₀` have the sizes of the table in 10.3.  It is proved as `retained_bound` in `Section10/Parameters.lean`. -/
def RetainedBound : Prop := ∀ C c₁ e : ℕ, 1 ≤ C → ∃ (ε : ℝ) (C₄ C₅ C₆ C₁₉ : ℕ), 0 < ε ∧ ∀ q : ℝ, 2 < q → q < 3 →
  ∀ α : ℝ, 0 < α → ∃ Cq X₀ : ℝ, 0 ≤ Cq ∧ ∀ X : ℝ, X₀ ≤ X → 1 ≤ X → ∀ K : ℕ, X ^ (3 * C + 2) ≤ K →
    (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e →
    ∀ (N : ℕ) (L : GridLattice) (V : GridCell) (S : Finset GridCell) (w : GridCell → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4))
      (f : Fin 4 → ℝ → ℂ) (Y : Fin 4 → List Bool → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
      (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)),
      SegSet (1 / 6) Native.kernelRegularityConstant q 5 K N ((K : ℝ) ^ (3 * c₁ + 4)) (eta C X) L V S w σ f Y G M M' L₂ L₃ →
      ∀ (p : Fin 3) (Q : GridCell), cellInterval L Q ⊆ cellInterval L V → ∀ S' ⊆ S,
        (∀ I ∈ S', cellInterval L I ⊆ cellInterval L Q) →
        ∃ Kb G₀ : ℝ, 0 ≤ Kb ∧ Kb ≤ Cq * (1 + X + ⌈eta C X ^ (-α)⌉₊) ^ C₅ ∧ 0 ≤ G₀ ∧
          G₀ ≤ Real.exp (Cq * (1 + Real.log (2 * X)) ^ C₆) ∧ ∃ St : Finset GridCell,
            (∀ J ∈ St, cellInterval L J ⊆ cellInterval L V ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ L.scale Q.1 / 4 ∧
              ∑ I ∈ S'.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J),
                L.scale I.1 * min (16 * eta C X) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ ≤
                  (Cq * (eta C X ^ ε * (⌈eta C X ^ (-α)⌉₊ : ℝ) ^ C₄ + (1 + (localFormConstant (1 / 6) Native.kernelRegularityConstant q N).toReal) *
                    (⌈eta C X ^ (-α)⌉₊ : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ ((C₁₉ : ℝ) * (q - 2))) +
                      Cq * Real.exp (-X)) * L.scale Q.1

/-- **Section 10.3**: the estimate on retained cells implies the active estimate. -/
theorem active_of_retained (H : RetainedBound) : ActiveBound := by
  intro C c₁ e hC
  obtain ⟨ε, C₄, C₅, C₆, C₁₉, hε, H⟩ := H C c₁ e hC
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * (C + 1) ^ 7 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    have h1 : 0 < (C + 1) ^ 7 := pow_pos (Nat.succ_pos C) 7
    omega
  have hmc : (1 : ℝ) / (2 * ((C + 1 : ℕ) : ℝ) ^ 7) = (m : ℝ)⁻¹ := by
    rw [hm, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨q, α, hq, hq3, hα, hpar⟩ := params hm1 hε C₄ C₅ C₆ C₁₉
  obtain ⟨Cq, X₀, hCq, H⟩ := H q hq hq3 α hα
  obtain ⟨M₀, c, hM₀, hc, hpar⟩ := hpar Cq hCq
  refine ⟨q, c, (m : ℝ)⁻¹, M₀, X₀, hq, hq3, hc, inv_pos.2 (Nat.cast_pos.2 hm1), hM₀, ?_⟩
  intro X hX hX1 K hK1 hK2 N L V S w σ f Y G M M' L₂ L₃ hs p Q hQ S' hS' hS'Q
  obtain ⟨Kb, G₀, h1, h2, h3, h4, St, h5, h6, h7⟩ := H X hX hX1 K hK1 hK2 N L V S w σ f Y G M M' L₂ L₃ hs p Q hQ S' hS' hS'Q
  refine ⟨St, h5, h6, h7.trans (mul_le_mul_of_nonneg_right ?_ (L.scale_pos Q.1).le)⟩
  have he : eta C X = Real.exp (-(X ^ ((m : ℝ)⁻¹))) := by
    unfold eta
    rw [hmc]
  rw [he] at h2 ⊢
  exact hpar X hX1 _ rfl _ rfl Kb G₀ h1 h2 h3 h4 _ ENNReal.toReal_nonneg

/-- **Theorem 1.1, conditional** on Theorem 4.7 and on the estimate of 10.2 on retained cells. -/
theorem theorem_1_1_of_retained (hLSS : LengSahSawhney) (H : RetainedBound) : TrilinearHilbertBound :=
  theorem_1_1_of_active hLSS (active_of_retained H)

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Section 10.2: the estimate on retained cells from the numerical conditions

* `NumD` — the parameters of one attempt which are still free; `NumOk` — what they have to satisfy;
* `NumGoal` — such parameters exist, in the order of the quantifiers of Section 10.3; the proof is `num_goal` in `Section10/Parameters.lean`.  It is a statement about
  numbers only: no cells, functions, trees or catalogues occur in it, except the finite list of the words of `srch`;
* **`retained_of_num`** — `NumGoal` implies `RetainedBound`; `theorem_1_1_of_num` — and then Theorem 1.1.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open Core (Inp LBud stdI AttNum att_one offS leaves_real)
open Sec6 (dL dM nV)
open Sec7 (cB)
open Near (L72 l72_ex)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

/-- The free parameters of one attempt: `x` is the accuracy, `κ` that of the gauges, then the budgets of Section 8.3 and of the localized outputs, the power
`pe`, the relative length `a` of the cells stopped by one leaf and the bound `B` of one leaf per unit length. -/
structure NumD where
  x : ℝ
  κ : ℝ
  Mm : ℝ
  dq : ℕ
  I₀ : ℕ
  cr : ℝ
  e₀ : ℝ
  U₀ : ℝ
  κ₀ : ℝ
  bd : LBud
  pe : ℝ
  a : ℝ
  B : ℝ≥0∞

/-- The budgets of Section 8.3 for a choice of the parameters. -/
def NumD.inp (n : NumD) (C P : ℕ) : Inp := stdI C (n.x + P) n.Mm n.dq n.I₀ n.cr n.e₀ n.U₀ n.κ₀

/-- **The conditions on the free parameters.**  `Tot` is the resulting bound per unit length. -/
structure NumOk (C₁ C₂ Cres c0 C0 q : ℝ) (Cq : ℝ≥0∞) (m d1 Kh Kx K₁ c₀ c C K N₁ P : ℕ) (η ηm Tot : ℝ) (n : NumD) : Prop where
  xK : (K : ℝ) ≤ n.x
  xP : (P : ℝ) ≤ Real.exp n.x
  two : 2 ≤ P
  κ1 : 1 ≤ n.κ
  κc : n.κ ≤ qp c (n.x + P)
  M1 : 1 ≤ n.Mm
  Mb : 4 * (Hs m K : ℝ) + qp K₁ n.x ≤ n.Mm
  dq : dM (Hs m K) + dM (Hs m K) ≤ n.dq
  cr0 : 0 ≤ n.cr
  e0 : 0 < n.e₀
  κ0 : 0 < n.κ₀
  Kb : 1 ≤ (n.inp C P).K
  D2 : 2 ≤ n.bd.D
  Dc : cB 5 (Hs m K) + 1 ≤ n.bd.D
  Dn : 4 * (Hs m K : ℝ) + qp K₁ n.x ≤ n.bd.D
  De : max (Real.exp K) 1 ≤ n.bd.D
  bm : Nat.clog 2 ((dL d1 (Hs m K)) ^ 30) + 1 ≤ n.bd.m
  Θ : n.bd.Θ = 2
  Φ : n.bd.Φ = 1
  ρ : n.bd.ρ = 2
  NG : 4 * (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + ⌊qp K₁ n.x⌋₊) : ℕ) : ℝ) ≤ n.bd.NG
  p1 : 2 / 3 ≤ n.pe
  p2 : n.pe ≤ 1
  a0 : 0 ≤ n.a
  /-- the length of the stopped cells -/
  len : 1 / 8 + ((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * n.a ≤ 1 / 4
  /-- the conditions for all leaves -/
  num : AttNum C₁ C₂ Cres c0 C0 n.pe q Cq m d1 Kh Kx K₁ c₀ C K N₁ P η n.x (n.inp C P) n.bd n.κ n.a ηm n.B
  /-- the total bound -/
  tot : ((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * n.B + ENNReal.ofReal (Real.exp (-n.x)) + (4 * (n.inp C P).K : ℕ) * ENNReal.ofReal ηm ≤ ENNReal.ofReal Tot

/-- **The choice of the parameters of Section 10.3**, for the exponents of Section 5: a statement about numbers, proved in `Section10/Parameters.lean`. -/
def NumGoal : Prop := ∀ C c₁ e : ℕ, 1 ≤ C → ∀ (C₁ C₂ Cres : ℝ) (d1 Kh Kx₀ : ℕ), 0 < C₁ → 0 < C₂ → 0 < Cres →
  ∃ Kx : ℕ, Kx₀ ≤ Kx ∧ ∀ K₁ c₀ : ℕ, ∃ c : ℕ, c₀ ≤ c ∧ ∀ C' : ℕ, c ≤ C' → ∃ (ε : ℝ) (C₄ C₅ C₆ C₁₉ : ℕ), 0 < ε ∧
    ∀ q : ℝ, 2 < q → q < 3 → ∀ Cq₀ : ℝ≥0∞, Cq₀ ≠ ⊤ → ∀ α : ℝ, 0 < α → ∃ Cq X₀ : ℝ, 0 ≤ Cq ∧ ∀ X : ℝ, X₀ ≤ X → 1 ≤ X →
      ∀ K : ℕ, X ^ (3 * C + 2) ≤ K → (K : ℝ) ≤ (X ^ (3 * C + 2)) ^ e → ∀ N : ℕ, localFormConstant (1 / 6) Native.kernelRegularityConstant q N ≠ ⊤ →
        ∃ (n : NumD) (G₀ : ℝ), 0 ≤ G₀ ∧ G₀ ≤ Real.exp (Cq * (1 + Real.log (2 * X)) ^ C₆) ∧
          ((n.inp C' ⌈eta C X ^ (-α)⌉₊).K : ℝ) ≤ Cq * (1 + X + ⌈eta C X ^ (-α)⌉₊) ^ C₅ ∧
          NumOk C₁ C₂ Cres (1 / 6) Native.kernelRegularityConstant q Cq₀ (3 * c₁ + 4) d1 Kh Kx K₁ c₀ c C' K N ⌈eta C X ^ (-α)⌉₊ (eta C X) (16 * eta C X)
            (Cq * (eta C X ^ ε * (⌈eta C X ^ (-α)⌉₊ : ℝ) ^ C₄ + (1 + (localFormConstant (1 / 6) Native.kernelRegularityConstant q N).toReal) *
              (⌈eta C X ^ (-α)⌉₊ : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (((n.inp C' ⌈eta C X ^ (-α)⌉₊).K : ℝ) + 2) ^ ((C₁₉ : ℝ) * (q - 2))) + Cq * Real.exp (-X)) n

/-- The words of the segment are closed under ancestors. -/
theorem word_up {G : Set (List Bool)} (h : ∀ (b : Bool) (u : List Bool), b :: u ∈ G → u ∈ G) : ∀ u v : List Bool, u ++ v ∈ G → v ∈ G
  | [], _, hv => hv
  | b :: u, v, hv => word_up h u v (h b (u ++ v) hv)

/-- **The estimate on retained cells** from the choice of the parameters. -/
theorem retained_of_num (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) (H : NumGoal) : RetainedBound := by
  intro C c₁ e hC
  have hc0 : (0 : ℝ) < 1 / 6 := by norm_num
  have hC0 : 1 ≤ Native.kernelRegularityConstant := le_trans (by norm_num) Native.regular_constant_ge
  obtain ⟨C₁, C₂, Cres, d1, Kh, Kx₀, h1, h2, h3, hone⟩ := att_one hc0 hC0 (3 * c₁ + 4) (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Kx, hKx, H⟩ := H C c₁ e hC C₁ C₂ Cres d1 Kh Kx₀ h1 h2 h3
  obtain ⟨K₁, c₀, hone⟩ := hone Kx hKx
  obtain ⟨c, hc, H⟩ := H K₁ c₀
  obtain ⟨C', hC', hone⟩ := hone c hc
  obtain ⟨ε, C₄, C₅, C₆, C₁₉, hε, H⟩ := H C' hC'
  refine ⟨ε, C₄, C₅, C₆, C₁₉, hε, ?_⟩
  intro q hq hq3 α hα
  obtain ⟨Cq₀, hCq₀, h72⟩ := l72_ex hscalar hextrap hq hq3 hc0 hC0
  obtain ⟨Cq, X₀, hCq, H⟩ := H q hq hq3 Cq₀ hCq₀ α hα
  refine ⟨Cq, X₀, hCq, ?_⟩
  intro X hX hX1 K hK hKe N L V S w σ f Y G M M' L₂ L₃ hs p Q hQ S' hSS hSQ
  have hw : 0 < L.scale Q.1 := L.scale_pos Q.1
  have hη : 0 < eta C X := Real.exp_pos _
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈eta C X ^ (-α)⌉₊ := ⟨_, rfl⟩
  obtain ⟨n, G₀, g1, g2, g3, hn⟩ := H X hX hX1 K hK hKe N (Native.CN_finite_native _ _ q hc0 hq.le N).ne
  rw [← hP] at g3 hn ⊢
  have hK1 : 1 ≤ K := by
    have k1 : (1 : ℝ) ≤ K := (one_le_pow₀ hX1).trans hK
    exact_mod_cast k1
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = ((n.inp C' P).K : ℝ) := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by
    rw [hKb]
    exact Nat.cast_nonneg _
  rw [← hKb] at g3 hn
  obtain ⟨Tot, hTot⟩ : ∃ Tot : ℝ, Tot = Cq * (eta C X ^ ε * (P : ℝ) ^ C₄ + (1 + (localFormConstant (1 / 6) Native.kernelRegularityConstant q N).toReal) *
      (P : ℝ) ^ (-(1 / 2) : ℝ) * G₀ * (Kb + 2) ^ ((C₁₉ : ℝ) * (q - 2))) + Cq * Real.exp (-X) := ⟨_, rfl⟩
  have hT0 : 0 ≤ Tot := by
    have k1 : 0 ≤ eta C X ^ ε * (P : ℝ) ^ C₄ := mul_nonneg (Real.rpow_nonneg hη.le _) (pow_nonneg (Nat.cast_nonneg _) _)
    have k2 : 0 ≤ 1 + (localFormConstant (1 / 6) Native.kernelRegularityConstant q N).toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
    have k3 : 0 ≤ (P : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have k4 : 0 ≤ (Kb + 2) ^ ((C₁₉ : ℝ) * (q - 2)) := Real.rpow_nonneg (by linarith) _
    rw [hTot]
    exact add_nonneg (mul_nonneg hCq (add_nonneg k1 (mul_nonneg (mul_nonneg (mul_nonneg k2 k3) g1) k4))) (mul_nonneg hCq (Real.exp_pos _).le)
  refine ⟨Kb, G₀, hKb0, g3, g1, g2, ?_⟩
  rw [← hTot] at hn ⊢
  -- an attempt without cells
  rcases S'.eq_empty_or_nonempty with hS | ⟨I, hI⟩
  · refine ⟨∅, fun J hJ => absurd hJ (notMem_empty J), ?_, ?_⟩
    · rw [sum_empty]
      exact div_nonneg hw.le (by norm_num)
    · rw [hS, filter_empty, sum_empty]
      exact mul_nonneg hT0 hw.le
  -- the root of the attempt is a cell of the segment
  have hG : wo L V Q ∈ G := by
    refine word_up hs.parent (wo L Q I) _ ?_
    rw [← wo_app hQ (hSQ I hI)]
    exact hs.word I (hSS hI)
  obtain ⟨St, k1, k2, k3⟩ := hone K P n.x hK1 hn.xK hn.two hn.xP hn.κ1 hn.κc hn.M1 hn.Mb hn.dq hn.cr0 hn.e0 hn.κ0 hn.Kb hn.D2 hn.Dc hn.Dn hn.De hn.bm hn.Θ hn.Φ hn.ρ
    hn.NG h72 hn.p1 hn.p2 hn.a0 (mul_pos (by norm_num) hη) hn.num hs hQ hG hSS hSQ p
  refine ⟨St, fun J hJ => ⟨(k1 J hJ).1.trans hQ, (k1 J hJ).2⟩, k2.trans ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hn.len hw.le).trans (le_of_eq ?_)
    ring
  · refine leaves_real (mul_nonneg (by norm_num) hη.le) (mul_nonneg hT0 hw.le) (k3.trans ?_)
    rw [ENNReal.ofReal_mul hT0]
    exact mul_le_mul_left hn.tot _

/-- **Theorem 1.1, conditional** on Theorem 4.7, on the two classical theorems which the paper cites in the proof of Lemma 7.1 (the scalar weighted maximal
theorem and the extrapolation of Rubio de Francia), and on the choice of the parameters. -/
theorem theorem_1_1_of_num (hLSS : LengSahSawhney) (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) (H : NumGoal) :
    TrilinearHilbertBound :=
  theorem_1_1_of_retained hLSS (retained_of_num hscalar hextrap H)

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Section 10.3: the parameters for one leaf

* `cost3_le` — the powered cost of three sides, if all its data are at most `F`;
* `Par.nl`, `tp`, `nc`, `jj`, `En`, `Mnn`, `mo` — the free parameters in the estimate of one leaf;
* `Par.Gn` — the small overhead of the near-band terms, `Par.Fd` — a common bound for the data of the powered terms, `Par.epm` — the numerical error of
  Lemma 6.9;
* `bud_facts` — the square budgets of the sides for the actual values of the mode construction;
* `card_tt`, `card_jj` — the numbers of terms and steps of a leaf;
* **`leaf_num`** — the numerical conditions `AttNum` hold for these parameters.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes MeanZero Components
open Catalog (Leaf srch srch_inv srch_init)
open Side (vwD vwD_mono vwD_nonneg nst)
open Near (cost3 nb19 Ucap lgc)
open Side (jw jw_mono jw_nonneg)
open Quasi (qp qp_mono qp_mul one_le_qp qp_pos)
open Sec6 (dL dM nV)
open Sec7 (lnn)
open Sec10 (Hs Ms Ys)
open scoped Classical ENNReal NNReal

noncomputable section

/-! ### Powers in the extended reals -/

theorem sq_half (a : ℝ≥0∞) : (a * a) ^ (1 / 2 : ℝ) = a := by
  have e : a * a = a ^ ((2 : ℕ) : ℝ) := by rw [ENNReal.rpow_natCast, sq]
  rw [e, ← ENNReal.rpow_mul]
  have h : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h, ENNReal.rpow_one]

/-- **The powered cost of three sides**, if all its data are at most `F ≥ 1`. -/
theorem cost3_le {F p : ℝ} (hF : 1 ≤ F) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t D A B C : ℝ≥0∞} (ht : t ≤ ENNReal.ofReal F) (hD : D ≤ ENNReal.ofReal F)
    (hA : A ≤ ENNReal.ofReal F) (hB : B ≤ ENNReal.ofReal F) (hC : C ≤ ENNReal.ofReal F) : cost3 p t D A B C ≤ ENNReal.ofReal (F ^ 4) := by
  obtain ⟨f, hf⟩ : ∃ f, f = ENNReal.ofReal F := ⟨_, rfl⟩
  rw [← hf] at ht hD hA hB hC
  have f1 : 1 ≤ f := by
    rw [hf, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hF
  have h1 : D ^ p ≤ f := by
    calc D ^ p ≤ f ^ p := ENNReal.rpow_le_rpow hD hp0
      _ ≤ f ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le f1 hp1
      _ = f := ENNReal.rpow_one f
  have h2 : t * A * (t * B * (t * C)) ≤ f ^ 6 := by
    have e : f ^ 6 = f * f * (f * f * (f * f)) := by ring
    rw [e]
    exact mul_le_mul' (mul_le_mul' ht hA) (mul_le_mul' (mul_le_mul' ht hB) (mul_le_mul' ht hC))
  have h3 : (t * A * (t * B * (t * C))) ^ (p / 2) ≤ f ^ 3 := by
    have f6 : (1 : ℝ≥0∞) ≤ f ^ 6 := one_le_pow_of_one_le' f1 6
    calc (t * A * (t * B * (t * C))) ^ (p / 2) ≤ (f ^ 6) ^ (p / 2) := ENNReal.rpow_le_rpow h2 (by linarith)
      _ ≤ (f ^ 6) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le f6 (by linarith)
      _ = (f ^ 3 * f ^ 3) ^ (1 / 2 : ℝ) := by rw [show f ^ 6 = f ^ 3 * f ^ 3 by ring]
      _ = f ^ 3 := sq_half _
  have e4 : ENNReal.ofReal (F ^ 4) = f * f ^ 3 := by
    rw [ENNReal.ofReal_pow (by linarith), ← hf]
    ring
  rw [e4]
  exact mul_le_mul' h1 h3

/-- The three equal shares of the relative length. -/
theorem len_id {n : ℝ} (hn : n ≠ 0) (L : ℝ) : 4 * (1 / (256 * L)) + (20 / (1280 * L) + 6 * n / (384 * n * L)) = 3 / (64 * L) := by
  have h1 : 384 * n * L = n * (384 * L) := by ring
  have h2 : 6 * n = n * 6 := by ring
  rw [h1, h2, mul_div_mul_left _ _ hn]
  ring

/-- A square root of a real number in the extended reals. -/
theorem half_le {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 + a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (sqrt_le_one_add ha)

namespace Par

variable (m d1 K₁ c₀ C : ℕ) (Cres C0 : ℝ) (B : ℕ)

/-! ### The parameters -/

/-- The number of the terms of a leaf. -/
def tm (i : Ix) : ℕ := 2 ^ mw m d1 i * 2 ^ mw m d1 i

/-- The number of all cuts of a leaf. -/
def nl (i : Ix) : ℕ := 7 * (tm m d1 i * (2 * mw m d1 i * 5)) + 3 * (tm m d1 i * 2) + 3

/-- The threshold of the cuts of the pairs. -/
def tpn (i : Ix) : ℕ := 384 * nl m d1 i * Ls m d1 i

/-- The number of the configurations of Lemma 7.4. -/
def nc (i : Ix) : ℕ := nst (Nat.clog 2 (pI m d1 K₁ c₀ C Cres B i).K) (Nat.clog 2 (5 * (pI m d1 K₁ c₀ C Cres B i).K))

/-- The constant of the product jumps. -/
def jj (i : Ix) : ℝ := jw (pI m d1 K₁ c₀ C Cres B i).K (2 * mw m d1 i + 1)

/-- The energy of the near-band terms. -/
def Er (i : Ix) : ℝ := (nc m d1 K₁ c₀ C Cres B i : ℝ) * ((nc m d1 K₁ c₀ C Cres B i : ℝ) * ((8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i)) + 1

/-- The multiplicity of the hulls. -/
def Mnn (i : Ix) : ℕ := nc m d1 K₁ c₀ C Cres B i * (nc m d1 K₁ c₀ C Cres B i * Mt m i) + 1

/-- The bound of the fourth slot. -/
def mo (i : Ix) : ℝ := 16 + tt m d1 i * EB m d1 K₁ c₀ C Cres B i

/-- **The small overhead of the near-band terms.** -/
def Gn (i : Ix) : ℝ := (1 + Real.log (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2)) +
  (tpn m d1 i : ℝ) * (2 + Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) / Real.log 2) * Er m d1 K₁ c₀ C Cres B i

/-- The budget of the freeze differences. -/
def bdm (i : Ix) : ℝ := ((i.pr + 1) * 4 + 1) * cpC (D m K₁ i) (2 * mw m d1 i + 1) (pI m d1 K₁ c₀ C Cres B i).K 2 1 + 1

/-- **A common bound for the data of the powered terms.** -/
def Fd (i : Ix) : ℝ := 1 + (tpn m d1 i : ℝ) + tt m d1 i + kernelBound C0 * (16 + mo m d1 K₁ c₀ C Cres B i) + EB m d1 K₁ c₀ C Cres B i +
  (4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)) * bdm m d1 K₁ c₀ C Cres B i + (i.K : ℝ)

/-- **The numerical error of Lemma 6.9.** -/
def epm (i : Ix) : ℝ := (nl m d1 i : ℝ) * ((i.pr + 1) ^ 2 * (12 * Real.exp (-i.x) * Ys m i.K ^ 2))

/-- The relative length of the cells stopped by one leaf. -/
def al (i : Ix) : ℝ := 1 / (16 * (Ls m d1 i : ℝ))

/-- The near-band estimate of one step. -/
def NB (q : ℝ) (Cq CN : ℝ≥0∞) (i : Ix) : ℝ≥0∞ := 4096 * Cq * ((1 + CN) * (((i.P : ℝ≥0) : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
  (ENNReal.ofReal (Gn m d1 K₁ c₀ C Cres B i ^ 2) * ENNReal.ofReal ((((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) ^ (11 * (q - 2))))))

/-- The estimate of the pairs. -/
def Ab (q : ℝ) (Cq CN : ℝ≥0∞) (η : ℝ) (i : Ix) : ℝ≥0∞ := (nl m d1 i : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i +
  ENNReal.ofReal ((epm m d1 i + (nl m d1 i : ℝ) * η) * EB m d1 K₁ c₀ C Cres B i)

/-- The powered terms of the pairs. -/
def Pw (i : Ix) : ℝ≥0∞ := (nl m d1 i : ℝ≥0∞) * ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i ^ 4)

/-- **The bound of one leaf**, where `g` is the main term of the core estimates. -/
def BB (g : Ix → ℝ) (q : ℝ) (Cq CN : ℝ≥0∞) (η ηm : ℝ) (i : Ix) : ℝ≥0∞ :=
  ENNReal.ofReal (ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g i + Real.exp (-i.y)) + (6 * Ab m d1 K₁ c₀ C Cres B q Cq CN η i +
    ENNReal.ofReal ηm ^ (1 - 2 / 3 : ℝ) * (6 * Pw m d1 K₁ c₀ C Cres C0 B i + 11 * ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i ^ 4)))

/-- The free parameters of a leaf. -/
def lp (q : ℝ) (Cq CN : ℝ≥0∞) (η : ℝ) (i : Ix) : LPar where
  τ := tl B i
  ε := εl m d1 i
  θ := 1 / 240
  t := tt m d1 i
  Ac := Ac m K₁ c₀ C i
  Cp := cp m d1 K₁ c₀ C Cres B i
  m := mm m K₁ c₀ C i
  mo := mo m d1 K₁ c₀ C Cres B i
  Dd := Dd m d1 K₁ C i
  Kt := 1
  A₃ := 1
  nc := nc m d1 K₁ c₀ C Cres B i
  nl := nl m d1 i
  E := Real.toNNReal (Er m d1 K₁ c₀ C Cres B i)
  Mn := (Mnn m d1 K₁ c₀ C Cres B i : ℝ≥0)
  tp := (tpn m d1 i : ℝ≥0)
  Ab := Ab m d1 K₁ c₀ C Cres B q Cq CN η i
  Pw := Pw m d1 K₁ c₀ C Cres C0 B i

/-! ### Signs -/

theorem nl3 (i : Ix) : 3 ≤ nl m d1 i := Nat.le_add_left _ _

theorem tpn1 (i : Ix) : 1 ≤ tpn m d1 i := by
  have h1 := nl3 m d1 i
  have h2 := Ls1 m d1 i
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h2

theorem Er1 (i : Ix) : 1 ≤ Er m d1 K₁ c₀ C Cres B i :=
  le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (sq_nonneg _))) (by linarith [vG4 m d1 K₁ c₀ C Cres B i]))))

theorem EB0 (i : Ix) : 0 ≤ EB m d1 K₁ c₀ C Cres B i := by linarith [EB36 m d1 K₁ c₀ C Cres B i]

theorem mo16 (i : Ix) : 16 ≤ mo m d1 K₁ c₀ C Cres B i := le_add_of_nonneg_right (mul_nonneg (tt0 m d1 i).le (EB0 m d1 K₁ c₀ C Cres B i))

theorem cpC0 (D : ℝ) (m K : ℕ) : 0 ≤ cpC D m K 2 1 := cpC_nonneg D m K

theorem bdm1 (i : Ix) : 1 ≤ bdm m d1 K₁ c₀ C Cres B i :=
  le_add_of_nonneg_left (mul_nonneg (by linarith [i.pr1]) (cpC_nonneg _ _ _))

theorem kb0 (hC0 : 1 ≤ C0) : 0 ≤ kernelBound C0 := Real.rpow_nonneg (by linarith) _

/-- The summands of the common bound. -/
theorem Fd_parts (hC0 : 1 ≤ C0) (i : Ix) : 1 ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧ (tpn m d1 i : ℝ) ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧
    tt m d1 i ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧ kernelBound C0 * (16 + mo m d1 K₁ c₀ C Cres B i) ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧
      EB m d1 K₁ c₀ C Cres B i ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧
        (4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)) * bdm m d1 K₁ c₀ C Cres B i ≤ Fd m d1 K₁ c₀ C Cres C0 B i ∧ (i.K : ℝ) ≤ Fd m d1 K₁ c₀ C Cres C0 B i := by
  have h1 : (0 : ℝ) ≤ (tpn m d1 i : ℝ) := Nat.cast_nonneg _
  have h2 := (tt0 m d1 i).le
  have h3 : 0 ≤ kernelBound C0 * (16 + mo m d1 K₁ c₀ C Cres B i) := mul_nonneg (kb0 C0 hC0) (by linarith [mo16 m d1 K₁ c₀ C Cres B i])
  have h4 := EB0 m d1 K₁ c₀ C Cres B i
  have h5 : 0 ≤ (4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)) * bdm m d1 K₁ c₀ C Cres B i :=
    mul_nonneg (add_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith [bdm1 m d1 K₁ c₀ C Cres B i])
  have h6 : (0 : ℝ) ≤ (i.K : ℝ) := Nat.cast_nonneg _
  unfold Fd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The budgets for the actual values -/

/-- **The square budgets of the sides** for the actual values of the mode construction. -/
theorem bud_facts (hr : 0 ≤ Cres) (i : Ix) {ν WΦ δc : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ qp K₁ i.x) (hW0 : 0 ≤ WΦ) (hW : WΦ ≤ qp (c₀ + c₀) i.y) (hδ0 : 0 ≤ δc)
    (hδ : δc ≤ 1 / κ m K₁ c₀ i) : ((4 * Hs m i.K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ N m K₁ i ∧ 0 ≤ MSrc.azB (4 * Hs m i.K + ⌊ν⌋₊) WΦ (bd m d1 K₁ c₀ C i) ∧
      MSrc.azB (4 * Hs m i.K + ⌊ν⌋₊) WΦ (bd m d1 K₁ c₀ C i) ≤ Az m K₁ c₀ i ∧
      0 < eBa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (4 * Hs m i.K + ⌊ν⌋₊) WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K ∧
      eBa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (4 * Hs m i.K + ⌊ν⌋₊) WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K ≤ EB m d1 K₁ c₀ C Cres B i ∧
      0 ≤ eEa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (4 * Hs m i.K + ⌊ν⌋₊) WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K ∧
      eEa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (4 * Hs m i.K + ⌊ν⌋₊) WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K ≤ vG m d1 K₁ c₀ C Cres B i := by
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = 4 * Hs m i.K + ⌊ν⌋₊ := ⟨_, rfl⟩
  rw [← hDm]
  have n1 : (Dm : ℝ) ≤ N m K₁ i := by
    rw [hDm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := (Nat.floor_le hν0).trans hν
    unfold N
    linarith
  have n0 : (0 : ℝ) ≤ Dm := Nat.cast_nonneg _
  have hN1 := N1 m K₁ i
  have hD2 := D2 m K₁ i
  have eaz : MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) = Dm * WΦ * ((2 : ℝ) ^ 2 * 1) * D m K₁ i ^ 2 := rfl
  have az0 : 0 ≤ MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) := by
    rw [eaz]
    exact mul_nonneg (mul_nonneg (mul_nonneg n0 hW0) (by norm_num)) (sq_nonneg _)
  have dw : (Dm : ℝ) * WΦ ≤ N m K₁ i * W c₀ i := mul_le_mul n1 hW hW0 (by linarith)
  have az1 : MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) ≤ Az m K₁ c₀ i := by
    rw [eaz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dw (by norm_num)) (sq_nonneg _)
  have M0 : (0 : ℝ) ≤ (Mt m i : ℝ) := Nat.cast_nonneg _
  have hκ1 := κ1 m K₁ c₀ i
  -- the offsets
  have of1 : MSrc.eOf Dm WΦ δc (κ m K₁ c₀ i) (bd m d1 K₁ c₀ C i) (Mt m i) ≤ 1 := by
    refine eOf_le hκ1 hδ0 hδ hW0 az0 ?_
    have g1 : 1 + WΦ * Dm ≤ 1 + W c₀ i * N m K₁ i := by
      rw [mul_comm WΦ, mul_comm (W c₀ i)]
      linarith
    have g2 := mul_le_mul_of_nonneg_right az1 M0
    have g3 : (1 + WΦ * Dm) * (MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) * (Mt m i : ℝ)) ≤ (1 + W c₀ i * N m K₁ i) * (Az m K₁ c₀ i * (Mt m i : ℝ)) :=
      mul_le_mul g1 g2 (mul_nonneg az0 M0) (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans (W1 c₀ i)) (by linarith)))
    unfold κ
    linarith
  have of0 : 0 ≤ MSrc.eOf Dm WΦ δc (κ m K₁ c₀ i) (bd m d1 K₁ c₀ C i) (Mt m i) :=
    mul_nonneg zero_le_two (mul_nonneg (add_nonneg (one_div_nonneg.2 (by linarith)) (mul_nonneg (mul_nonneg (sq_nonneg _) hW0) n0)) (mul_nonneg az0 M0))
  have hs := eSd_vG m d1 K₁ c₀ C Cres B hr i
  have hs0 := eSd_nonneg (pI_ok m d1 K₁ c₀ C Cres B hr i) (b := bd m d1 K₁ c₀ C i) zero_le_one
  have hf0 : 0 ≤ eFz (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) zero_le_one))
  have hg0 := gFz_nonneg (b := bd m d1 K₁ c₀ C i) zero_le_one
  have k1 : (1 : ℝ) ≤ i.K := by exact_mod_cast i.K1
  have k2 : 0 < 2 * (bd m d1 K₁ c₀ C i).Θ ^ 2 * (i.K : ℝ) := by
    show 0 < 2 * (2 : ℝ) ^ 2 * (i.K : ℝ)
    linarith
  have b0 : (0 : ℝ) ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Nat.cast_nonneg _
  refine ⟨n1, az0, az1, ?_, eBa_le zero_le_one of1 hs, ?_, eEa_le of1 hs⟩
  · have e1 : 0 ≤ MSrc.eSide (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ δc (κ m K₁ c₀ i) (Mt m i) :=
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg hf0 of0) (mul_nonneg b0 hs0))
    have e2 : 0 ≤ 2 * (eFz (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) + (pI m d1 K₁ c₀ C Cres B i).K * (2 *
        (MSrc.eOf Dm WΦ δc (κ m K₁ c₀ i) (bd m d1 K₁ c₀ C i) (Mt m i) + eSd (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i)))) :=
      mul_nonneg zero_le_two (add_nonneg hf0 (mul_nonneg b0 (mul_nonneg zero_le_two (add_nonneg of0 hs0))))
    exact add_pos_of_nonneg_of_pos (add_nonneg e1 e2) k2
  · exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (add_nonneg of0 hs0)) hg0) k2.le

/-! ### The terms of a leaf -/

section Words

variable {m d1} {i : Ix} {u₀ : Fin 4} {lf : Leaf}
  (hlf : lf ∈ srch (Nat.clog 2 (Ls m d1 i)) 1 (Ls m d1 i) u₀ none (fun _ => []))
include hlf

theorem lw_len (k : Fin 4) : (Catalog.Dat.lw lf () k).length ≤ mw m d1 i := by
  have h1 := (srch_inv _ 1 _ u₀ none _ (srch_init (Ls1 m d1 i) (Nat.le_pow_clog one_lt_two _) u₀) lf hlf).len k
  have h2 : (Catalog.Dat.lw lf () k).length = (lf.wd k).length + 1 := by
    show (List.length (_ :: (lf.wd k).map _)) = _
    rw [List.length_cons, List.length_map]
  rw [h2]
  unfold mw
  omega

theorem lnn_len (sl : Bool → Fin 4) : lnn lf sl ≤ 2 * mw m d1 i := by
  have h1 := lw_len hlf (sl false)
  have h2 := lw_len hlf (sl true)
  unfold lnn
  omega

/-- The number of the terms. -/
theorem card_tt (sl : Bool → Fin 4) : Fintype.card (TT lf sl) ≤ tm m d1 i := by
  have h : ∀ k, (Sec7.lsg lf k).length ≤ 2 ^ mw m d1 i := fun k =>
    (Catalog.Trf.sgn_len (Catalog.Dat.lw lf () k)).trans (Nat.pow_le_pow_right (by norm_num) (lw_len hlf k))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul (h _) (h _)

/-- The number of the steps of all terms. -/
theorem card_jj (L : ℕ) (sl : Bool → Fin 4) : Fintype.card (JJ L lf sl) ≤ tm m d1 i * (2 * mw m d1 i * 5) := by
  rw [Fintype.card_sigma]
  have h1 : ∀ a : TT lf sl, Fintype.card (Fin (stS L lf sl a).length × Fin 5) ≤ 2 * mw m d1 i * 5 := fun a => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right 5 ((runS_len _ _ _ _ _).trans (lnn_len hlf sl))
  refine (sum_le_card_nsmul univ _ _ fun a _ => h1 a).trans ?_
  rw [smul_eq_mul, card_univ]
  exact Nat.mul_le_mul_right _ (card_tt hlf sl)

theorem card_nl (L : ℕ) (sl : Bool → Fin 4) : 7 * Fintype.card (JJ L lf sl) + 3 * (Fintype.card (TT lf sl) * 2) ≤ nl m d1 i := by
  have h1 := card_tt hlf sl
  have h2 := card_jj hlf L sl
  unfold nl
  omega

/-- **The numerical error of Lemma 6.9.** -/
theorem eps_le {τ₂ Bc Bh : ℝ} (hb : Bc * Bh * τ₂ ≤ Real.exp (-i.x)) (sl : Bool → Fin 4) :
    epsC lf sl i.P (Real.exp (-i.x)) τ₂ Bc Bh (Ys m i.K) ≤ epm m d1 i := by
  obtain ⟨a, ha⟩ : ∃ a, a = (Catalog.Dat.lw lf () (sl false)).length := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = (Catalog.Dat.lw lf () (sl true)).length := ⟨_, rfl⟩
  have h1 : a ≤ mw m d1 i := by
    rw [ha]
    exact lw_len hlf _
  have h2 : b ≤ mw m d1 i := by
    rw [hb']
    exact lw_len hlf _
  have hn : 2 ^ a * (2 ^ b * (a + b)) ≤ nl m d1 i := by
    have g1 : 2 ^ a * (2 ^ b * (a + b)) ≤ 2 ^ mw m d1 i * (2 ^ mw m d1 i * (mw m d1 i + mw m d1 i)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h2) (Nat.add_le_add h1 h2))
    have g2 : 2 ^ mw m d1 i * (2 ^ mw m d1 i * (mw m d1 i + mw m d1 i)) = tm m d1 i * (2 * mw m d1 i) := by
      unfold tm
      ring
    have g3 : tm m d1 i * (2 * mw m d1 i) ≤ tm m d1 i * (2 * mw m d1 i * 5) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by norm_num))
    rw [g2] at g1
    unfold nl
    omega
  have hE := (Real.exp_pos (-i.x)).le
  have hY : 0 ≤ Ys m i.K ^ 2 := sq_nonneg _
  have hP : 0 ≤ (i.pr + 1) ^ 2 := sq_nonneg _
  have e1 : epsC lf sl i.P (Real.exp (-i.x)) τ₂ Bc Bh (Ys m i.K) = ((2 ^ a * (2 ^ b * (a + b)) : ℕ) : ℝ) *
      ((i.pr + 1) ^ 2 * ((8 * Real.exp (-i.x) + 4 * (Bc * Bh * τ₂)) * Ys m i.K ^ 2)) := by
    unfold epsC errC
    rw [← ha, ← hb', Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    show _ = _ * (((i.P : ℝ) + 1) ^ 2 * _)
    ring
  rw [e1]
  unfold epm
  have g1 : (i.pr + 1) ^ 2 * ((8 * Real.exp (-i.x) + 4 * (Bc * Bh * τ₂)) * Ys m i.K ^ 2) ≤ (i.pr + 1) ^ 2 * (12 * Real.exp (-i.x) * Ys m i.K ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hY) hP
  exact (mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn)
    (mul_nonneg hP (mul_nonneg (mul_nonneg (by norm_num) hE) hY)))

end Words

/-- **The product of the bounds of the two catalogues with the defect of the slots.** -/
theorem cat_small {Kh Kx : ℕ} (hK : 3 + Kh ≤ Kx) (i : Ix) {ν τ₂ : ℝ} (h1 : 1 ≤ ν) (h2 : 0 ≤ τ₂) (h3 : τ₂ * (qp Kx i.x * ν) ≤ 1) :
    √(max (Real.exp i.K) 1 ^ 2 * ν) * √(max (Real.exp i.K) 1 ^ 2 * qp Kh i.x) * τ₂ ≤ Real.exp (-i.x) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (Real.exp (i.K : ℝ)) 1 := ⟨_, rfl⟩
  rw [← hM]
  have x0 := i.x0
  have M1 : 1 ≤ M := by
    rw [hM]
    exact le_max_right _ _
  have M2 : M ≤ Real.exp i.x := by
    rw [hM]
    exact max_le (Real.exp_le_exp.2 i.Kx) (Real.one_le_exp x0)
  have q1 := one_le_qp Kh x0
  have s1 : ∀ {a : ℝ}, 1 ≤ a → √(M ^ 2 * a) ≤ M * a := fun {a} ha => by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    have g1 : (M * a) ^ 2 = M ^ 2 * a ^ 2 := by ring
    rw [g1]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have e3 : Real.exp (3 * i.x) * qp Kh i.x ≤ qp Kx i.x := by
    have g1 : Real.exp (3 * i.x) ≤ qp 3 i.x := by
      refine Real.exp_le_exp.2 ?_
      have g2 : 1 + i.x ≤ (1 + i.x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_right g1 (qp_pos _ _).le).trans ((qp_mul 3 Kh x0).trans (qp_mono hK x0))
  have a1 : √(M ^ 2 * ν) * √(M ^ 2 * qp Kh i.x) ≤ M * ν * (M * qp Kh i.x) :=
    mul_le_mul (s1 h1) (s1 q1) (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have a2 : M * ν * (M * qp Kh i.x) ≤ Real.exp i.x * Real.exp i.x * qp Kh i.x * ν := by
    have g1 : M * M ≤ Real.exp i.x * Real.exp i.x := mul_le_mul M2 M2 (by linarith) (Real.exp_pos _).le
    have g2 : M * ν * (M * qp Kh i.x) = M * M * (qp Kh i.x * ν) := by ring
    have g3 : Real.exp i.x * Real.exp i.x * qp Kh i.x * ν = Real.exp i.x * Real.exp i.x * (qp Kh i.x * ν) := by ring
    rw [g2, g3]
    exact mul_le_mul_of_nonneg_right g1 (mul_nonneg (by linarith) (by linarith))
  have a3 : Real.exp i.x * Real.exp i.x * qp Kh i.x * ν * τ₂ * Real.exp i.x ≤ 1 := by
    have g1 : Real.exp (3 * i.x) = Real.exp i.x * Real.exp i.x * Real.exp i.x := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have g2 : Real.exp i.x * Real.exp i.x * qp Kh i.x * ν * τ₂ * Real.exp i.x = Real.exp (3 * i.x) * qp Kh i.x * (ν * τ₂) := by
      rw [g1]
      ring
    rw [g2]
    refine (mul_le_mul_of_nonneg_right e3 (mul_nonneg (by linarith) h2)).trans (le_of_eq_of_le ?_ h3)
    ring
  rw [Real.exp_neg]
  have a4 : √(M ^ 2 * ν) * √(M ^ 2 * qp Kh i.x) * τ₂ * Real.exp i.x ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (a1.trans a2) h2) (Real.exp_pos _).le).trans a3
  rw [← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).2 a4

/-! ### The numerical conditions -/

/-- The joint cap as a real number. -/
theorem ucap_le (i : Ix) : ((Ucap (tpn m d1 i : ℝ≥0) (Mnn m d1 K₁ c₀ C Cres B i : ℝ≥0) (Real.toNNReal (Er m d1 K₁ c₀ C Cres B i)) : ℝ≥0) : ℝ) ≤
    Gn m d1 K₁ c₀ C Cres B i := by
  have h1 := Er1 m d1 K₁ c₀ C Cres B i
  have h2 : (0 : ℝ) ≤ (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have h4 : 0 ≤ 1 + Real.log (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ))]))
  have e : ((Ucap (tpn m d1 i : ℝ≥0) (Mnn m d1 K₁ c₀ C Cres B i : ℝ≥0) (Real.toNNReal (Er m d1 K₁ c₀ C Cres B i)) : ℝ≥0) : ℝ) =
      (tpn m d1 i : ℝ) * (2 + Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) / Real.log 2) * Er m d1 K₁ c₀ C Cres B i := by
    unfold Ucap lgc
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
  rw [e]
  exact le_add_of_nonneg_left h4

/-- **The estimate of the pairs.** -/
theorem ab_le (hr : 0 ≤ Cres) {i : Ix} {u₀ : Fin 4} {lf : Leaf} (hlf : lf ∈ srch (Nat.clog 2 (Ls m d1 i)) 1 (Ls m d1 i) u₀ none (fun _ => []))
    {q c0 : ℝ} {Cq : ℝ≥0∞} {N₁ : ℕ} {η τ₂ Bc Bh e : ℝ} (hη : 0 ≤ η) (hb : Bc * Bh * τ₂ ≤ Real.exp (-i.x)) (he0 : 0 ≤ e) (he : e ≤ EB m d1 K₁ c₀ C Cres B i)
    (sl : Bool → Fin 4) :
    Fintype.card (JJ (Ls m d1 i) lf sl) * nb19 q c0 C0 (pI m d1 K₁ c₀ C Cres B i).K N₁ Cq (ENNReal.ofReal 4) (i.P : ℝ≥0)
        (Real.toNNReal (Er m d1 K₁ c₀ C Cres B i)) (Mnn m d1 K₁ c₀ C Cres B i : ℝ≥0) (tpn m d1 i : ℝ≥0) +
      (ENNReal.ofReal (epsC lf sl i.P (Real.exp (-i.x)) τ₂ Bc Bh (Ys m i.K)) + Fintype.card (TT lf sl) * ENNReal.ofReal η) *
        (ENNReal.ofReal e * ENNReal.ofReal e) ^ (1 / 2 : ℝ) ≤ Ab m d1 K₁ c₀ C Cres B q Cq (localFormConstant c0 C0 q N₁) η i := by
  have hn := card_nl hlf (Ls m d1 i) sl
  have n1 : Fintype.card (JJ (Ls m d1 i) lf sl) ≤ nl m d1 i := by omega
  have n2 : Fintype.card (TT lf sl) ≤ nl m d1 i := by omega
  have hE := (Er1 m d1 K₁ c₀ C Cres B i)
  have g1 : 1 + Real.log (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) ≤ Gn m d1 K₁ c₀ C Cres B i := by
    refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_two (div_nonneg (Real.log_nonneg ?_)
      (Real.log_nonneg (by norm_num))))) (by linarith))
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (tpn m d1 i)) (Nat.cast_nonneg (α := ℝ) (Mnn m d1 K₁ c₀ C Cres B i))]
  have k1 := nb19_le (q := q) (c0 := c0) (C0 := C0) (N := N₁) (Cq := Cq) (P := (i.P : ℝ≥0)) g1 (ucap_le m d1 K₁ c₀ C Cres B i)
  have hη' : 0 ≤ (nl m d1 i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
  have ep0 : 0 ≤ epm m d1 i := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)))
  have k2 : ENNReal.ofReal (epsC lf sl i.P (Real.exp (-i.x)) τ₂ Bc Bh (Ys m i.K)) + Fintype.card (TT lf sl) * ENNReal.ofReal η ≤
      ENNReal.ofReal (epm m d1 i + (nl m d1 i : ℝ) * η) := by
    rw [ENNReal.ofReal_add ep0 hη', ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact add_le_add (ENNReal.ofReal_le_ofReal (eps_le hlf hb sl)) (mul_le_mul' (Nat.cast_le.2 n2) le_rfl)
  rw [sq_half]
  unfold Ab
  refine add_le_add (mul_le_mul' (Nat.cast_le.2 n1) k1) ?_
  rw [ENNReal.ofReal_mul (add_nonneg ep0 hη')]
  exact mul_le_mul' k2 (ENNReal.ofReal_le_ofReal he)

/-- The budget of the freeze differences of a leaf. -/
theorem bd_le {i : Ix} {n : ℕ} (hn : n ≤ 2 * mw m d1 i) : bdC (D m K₁ i) n (pI m d1 K₁ c₀ C Cres B i).K i.P ≤ bdm m d1 K₁ c₀ C Cres B i := by
  have h1 : cpC (D m K₁ i) (n + 1) (pI m d1 K₁ c₀ C Cres B i).K 2 1 ≤ cpC (D m K₁ i) (2 * mw m d1 i + 1) (pI m d1 K₁ c₀ C Cres B i).K 2 1 := by
    have g1 : vwD (D m K₁ i) (n + 1 + 2) ^ 2 ≤ vwD (D m K₁ i) (2 * mw m d1 i + 1 + 2) ^ 2 :=
      pow_le_pow_left₀ (vwD_nonneg (D2 m K₁ i) _) (vwD_mono (D2 m K₁ i) (by omega)) 2
    unfold cpC
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1 zero_le_one) (Nat.cast_nonneg _))
      (sq_nonneg _)) zero_le_two
  have h2 : (0 : ℝ) ≤ (i.pr + 1) * 4 + 1 := by linarith [i.pr1]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 h2) le_rfl

/-- **The powered terms** with the data of a leaf. -/
theorem cost_le (hC0 : 1 ≤ C0) {i : Ix} {t X A₁ A₂ A₃ : ℝ≥0∞} (ht : t ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i))
    (hX : X ≤ ENNReal.ofReal (16 + mo m d1 K₁ c₀ C Cres B i)) (h1 : A₁ ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i))
    (h2 : A₂ ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i)) (h3 : A₃ ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i)) :
    cost3 (2 / 3) t (ENNReal.ofReal (kernelBound C0) * X) A₁ A₂ A₃ ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i ^ 4) := by
  obtain ⟨f1, _, _, f4, _, _, _⟩ := Fd_parts m d1 K₁ c₀ C Cres C0 B hC0 i
  refine cost3_le f1 (by norm_num) (by norm_num) ht ?_ h1 h2 h3
  refine (mul_le_mul' le_rfl hX).trans ?_
  rw [← ENNReal.ofReal_mul (kb0 C0 hC0)]
  exact ENNReal.ofReal_le_ofReal f4

/-- **The numerical conditions for all leaves of an attempt** hold for the parameters of this section. -/
theorem leaf_num (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) {C₁ C₂ c0 : ℝ} (hB : ∀ i, FF m K₁ c₀ C Cres C0 i ≤ qp B i.y) {Kh Kx : ℕ} (hKx : 3 + Kh ≤ Kx) {g₄ g₃ : Ix → ℝ}
    (hg₄ : ∀ i, 0 ≤ g₄ i) (hg₃ : ∀ i, 0 ≤ g₃ i) (h₄ : ∀ i,
      ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
        cQ Freq.p0 (1 / 240) (128 * Freq.cK 1 (kD C0 1)) (cPl C₁ (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H) (cp m d1 K₁ c₀ C Cres B i)
          (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i) ≤ g₄ i)
    (h₃ : ∀ i, ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
        cQ Freq.p0 (1 / 240) (256 * cE3 (1 + 1) 1 (kD C0 (1 + 1 + (1 + 2)))) (cPl C₂ (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H)
          (cp m d1 K₁ c₀ C Cres B i) (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i) ≤ g₃ i)
    (i : Ix) (hmo : mo m d1 K₁ c₀ C Cres B i ≤ Real.exp i.y) {q : ℝ} {Cq : ℝ≥0∞} {N₁ : ℕ} {η ηm : ℝ} (hη : 0 ≤ η) (hηm : 0 ≤ ηm) :
    AttNum C₁ C₂ Cres c0 C0 (2 / 3) q Cq m d1 Kh Kx K₁ c₀ C i.K N₁ i.P η i.x (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (κ m K₁ c₀ i) (al m d1 i) ηm
      (BB m d1 K₁ c₀ C Cres C0 B (fun i => g₄ i + 4 * g₃ i) q Cq (localFormConstant c0 C0 q N₁) η ηm i) := by
  intro ν τ₂ hν1 hν hτ₂ hτ₂' u₀ lf hlf α₀ Df δc WΦ hδ0 hδ hα hDf hW0 hW
  refine ⟨lp m d1 K₁ c₀ C Cres C0 B q Cq (localFormConstant c0 C0 q N₁) η i, ?_⟩
  have hlf' : lf ∈ srch (Nat.clog 2 (Ls m d1 i)) 1 (Ls m d1 i) u₀ none (fun _ => []) := hlf
  obtain ⟨n1, az0, az1, ea0, ea1, ee0, ee1⟩ := bud_facts m d1 K₁ c₀ C Cres B hr i (by linarith) hν hW0 hW hδ0 hδ
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = 4 * Hs m i.K + ⌊ν⌋₊ := ⟨_, rfl⟩
  show LeafNum C₁ C₂ Cres c0 C0 (2 / 3) q Cq i.K m N₁ i.P (Ls m d1 i) η i.x τ₂ (√(max (Real.exp i.K) 1 ^ 2 * ν)) (√(max (Real.exp i.K) 1 ^ 2 * qp Kh i.x))
    (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (4 * Hs m i.K + ⌊ν⌋₊) (Mt m i) (κ m K₁ c₀ i) α₀ Df δc WΦ lf _ _ _ _
  rw [← hDm] at n1 az0 az1 ea0 ea1 ee0 ee1 ⊢
  obtain ⟨e, he⟩ : ∃ e, e = eBa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ ee, ee = eEa (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ δc (κ m K₁ c₀ i) (Mt m i) i.K := ⟨_, rfl⟩
  rw [← he] at ea0 ea1
  rw [← hee] at ee0 ee1
  obtain ⟨ei, hei⟩ : ∃ ei, ei = eIa (pI m d1 K₁ c₀ C Cres B i).K (bd m d1 K₁ c₀ C i) i.K := ⟨_, rfl⟩
  have Dm0 : (0 : ℝ) ≤ Dm := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Nat.cast_nonneg _
  have k1 : (1 : ℝ) ≤ i.K := by exact_mod_cast i.K1
  have v4 := vG4 m d1 K₁ c₀ C Cres B i
  -- the energy of the invisible uses
  have ei0 : 0 < ei := by
    rw [hei]
    have g1 : 0 < 2 * (bd m d1 K₁ c₀ C i).Θ ^ 2 * (i.K : ℝ) := by
      show 0 < 2 * (2 : ℝ) ^ 2 * (i.K : ℝ)
      linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) zero_le_one))) g1
  have ei1 : ei ≤ EB m d1 K₁ c₀ C Cres B i := by
    have g1 := eIa_le (p := pI m d1 K₁ c₀ C Cres B i) (b := bd m d1 K₁ c₀ C i) (K := i.K) zero_le_one
    rw [← hei] at g1
    refine g1.trans ?_
    have g2 : 0 ≤ (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i := mul_nonneg (by linarith) (by linarith)
    have g3 : EB m d1 K₁ c₀ C Cres B i = 9 * ((((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i) := by
      unfold EB
      ring
    rw [g3]
    show (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 1) * vG m d1 K₁ c₀ C Cres B i ≤ _
    linarith
  -- the amplitudes
  have hBβ := Bβ0 m K₁ c₀ C i
  have hB2 := sq_nonneg (Bβ m K₁ c₀ C i)
  have al2 : (1 + |α₀|) ^ 2 ≤ 4 := by
    have g1 := abs_nonneg α₀
    have g2 : (1 + |α₀|) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have al3 : Bβ m K₁ c₀ C i ^ 2 * (1 + |α₀|) ^ 2 ≤ 4 * Bβ m K₁ c₀ C i ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right al2 hB2
  obtain ⟨t1, t2, t3⟩ := κ_tol m d1 K₁ c₀ C Cres B hr i
  have hA0 : 0 ≤ aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀ := Real.sqrt_nonneg _
  have hA1 : aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀ ≤ Am m K₁ c₀ C i := by
    refine Real.sqrt_le_sqrt ?_
    have g1 := mul_le_mul_of_nonneg_right t3 hB2
    show 4 * (8 * (4 * MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) + Bβ m K₁ c₀ C i ^ 2 * (1 + |α₀|) ^ 2) + (8 * ((pI m d1 K₁ c₀ C Cres B i).κ ^ 2 *
      ((pI m d1 K₁ c₀ C Cres B i).D * (pI m d1 K₁ c₀ C Cres B i).W)) + (pI m d1 K₁ c₀ C Cres B i).e₀) * Bβ m K₁ c₀ C i ^ 2) ≤ _
    linarith
  have hS0 := Sb0 m K₁ c₀ C i
  have hAm0 := Am0 m K₁ c₀ C i
  have hcT := cTop0 m d1 K₁ c₀ C Cres B hr i
  have hE0 := EB0 m d1 K₁ c₀ C Cres B i
  have htt := tt0 m d1 i
  have te : tt m d1 i * e ≤ tt m d1 i * EB m d1 K₁ c₀ C Cres B i := mul_le_mul_of_nonneg_left ea1 htt.le
  have hLs : (1 : ℝ) ≤ (Ls m d1 i : ℝ) := by exact_mod_cast Ls1 m d1 i
  have hEr := Er1 m d1 K₁ c₀ C Cres B i
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := Fd_parts m d1 K₁ c₀ C Cres C0 B hC0 i
  have hmo0 := mo16 m d1 K₁ c₀ C Cres B i
  -- the data of the powered terms
  have c1 : ENNReal.ofReal e ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := ENNReal.ofReal_le_ofReal (ea1.trans f5)
  have c2 : ((tpn m d1 i : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := by
    rw [ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal f2
  have c3 : ENNReal.ofReal (tt m d1 i) ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := ENNReal.ofReal_le_ofReal f3
  have c4 : ENNReal.ofReal (mo m d1 K₁ c₀ C Cres B i) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (16 + mo m d1 K₁ c₀ C Cres B i) :=
    (half_le (by linarith)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have c5 : (4 : ℝ≥0∞) * ENNReal.ofReal 4 ≤ ENNReal.ofReal (16 + mo m d1 K₁ c₀ C Cres B i) := by
    have g1 : (4 : ℝ≥0∞) * ENNReal.ofReal 4 = ENNReal.ofReal 16 := by
      rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      norm_num
    rw [g1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have c6 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (16 + mo m d1 K₁ c₀ C Cres B i) := by
    have g1 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := ENNReal.ofReal_ofNat 4 |>.symm
    rw [g1]
    exact (half_le (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have c7 : ENNReal.ofReal (i.K : ℝ) ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := ENNReal.ofReal_le_ofReal f7
  have c8 : ENNReal.ofReal ei ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := ENNReal.ofReal_le_ofReal (ei1.trans f5)
  have c9 : ∀ β, (ENNReal.ofReal 4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ≥0∞)) *
      ENNReal.ofReal (bdC (D m K₁ i) (lnn lf (slb β)) (pI m d1 K₁ c₀ C Cres B i).K i.P) ≤ ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i) := fun β => by
    have g1 : ENNReal.ofReal 4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ≥0∞) = ENNReal.ofReal (4 + ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)) := by
      rw [ENNReal.ofReal_add (by norm_num) b0, ENNReal.ofReal_natCast]
    rw [g1, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (bd_le m d1 K₁ c₀ C Cres B (lnn_len hlf' (slb β))) (by linarith)).trans f6)
  have w3 := cost_le m d1 K₁ c₀ C Cres C0 B hC0 c2 c4 c1 c1 c1
  have w4 := cost_le m d1 K₁ c₀ C Cres C0 B hC0 c3 c4 c1 c1 c1
  have w5 := cost_le m d1 K₁ c₀ C Cres C0 B hC0 c3 c4 c8 c8 c8
  have nl1 : (1 : ℝ≥0∞) ≤ (nl m d1 i : ℝ≥0∞) := by
    have g1 : 1 ≤ nl m d1 i := le_trans (by norm_num) (nl3 m d1 i)
    exact_mod_cast g1
  have hcat := cat_small hKx i hν1 hτ₂ hτ₂'
  exact {
    res := le_rfl
    bβ := by
      show Real.sqrt (Dm * WΦ * MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i)) * Df ≤ Real.sqrt (N m K₁ i * W c₀ i * Az m K₁ c₀ i) * qp C i.y
      refine mul_le_mul (Real.sqrt_le_sqrt ?_) hDf (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have g1 : (Dm : ℝ) * WΦ ≤ N m K₁ i * W c₀ i := mul_le_mul n1 hW hW0 (by linarith [N1 m K₁ i])
      exact mul_le_mul g1 az1 az0 (mul_nonneg (by linarith [N1 m K₁ i]) (by linarith [W1 c₀ i]))
    bβ0 := hBβ
    nt := le_rfl
    τ0 := tl0 B i
    ε0 := εl0 m d1 i
    thr := t1
    sup := by
      show 3 * ((2 : ℝ) ^ 2 * 1 + 4 * MSrc.azB Dm WΦ (bd m d1 K₁ c₀ C i) + Bβ m K₁ c₀ C i ^ 2 * (1 + |α₀|) ^ 2) ≤
        3 * (4 + 4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + Real.exp i.y
      linarith [Real.exp_pos i.y]
    m16 := hmo0
    mo1 := by
      show mo m d1 K₁ c₀ C Cres B i ≤ 3 * (4 + 4 * Az m K₁ c₀ i + 4 * Bβ m K₁ c₀ C i ^ 2) + Real.exp i.y
      linarith [Az0 m K₁ c₀ i]
    moE := by
      rw [← he]
      show tt m d1 i * e ≤ 16 + tt m d1 i * EB m d1 K₁ c₀ C Cres B i
      linarith
    mA := by
      show Sb m K₁ c₀ C i ≤ Sb m K₁ c₀ C i + Am m K₁ c₀ C i
      linarith
    aA := by
      show _ ≤ Sb m K₁ c₀ C i + Am m K₁ c₀ C i
      linarith
    top := by
      show cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) ≤
        cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) + 16 * (tt m d1 i * EB m d1 K₁ c₀ C Cres B i) + 1
      linarith [mul_nonneg htt.le hE0]
    sq := by
      rw [← he]
      show 16 * (tt m d1 i * e) ≤
        cTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) (tl B i) (Ac m K₁ c₀ C i) (εl m d1 i) + 16 * (tt m d1 i * EB m d1 K₁ c₀ C Cres B i) + 1
      linarith
    Cp1 := cp1 m d1 K₁ c₀ C Cres B hr i
    dd := by
      show (NT m d1 K₁ C i : ℝ) ≤ tw (2 * (Dd m d1 K₁ C i : ℝ))
      have g1 : (NT m d1 K₁ C i : ℝ) ≤ 2 ^ Core.c2 (NT m d1 K₁ C i : ℝ) := c2_le _
      have g2 : (2 : ℝ) ^ Core.c2 (NT m d1 K₁ C i : ℝ) = tw ((Dd m d1 K₁ C i : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      rw [g2] at g1
      exact g1.trans (tw_mono (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Dd m d1 K₁ C i : ℕ) : ℝ))]))
    θ0 := by
      show (0 : ℝ) < 1 / 240
      norm_num
    θ1 := le_rfl
    kt := le_rfl
    e0 := by
      rw [← he]
      exact ea0
    i0 := by
      rw [← hei]
      exact ei0
    t0 := htt
    a1 := by
      show 1 / (16 * (Ls m d1 i : ℝ)) < 1
      rw [div_lt_one (by linarith)]
      linarith
    len := by
      show 4 * (1 / (256 * (Ls m d1 i : ℝ))) + (20 / (1280 * (Ls m d1 i : ℝ)) + 6 * (nl m d1 i : ℝ) / (((tpn m d1 i : ℝ≥0)) : ℝ)) ≤ 1 / (16 * (Ls m d1 i : ℝ))
      have hn : (0 : ℝ) < (nl m d1 i : ℝ) := Nat.cast_pos.2 (by have := nl3 m d1 i; omega)
      have hL : (0 : ℝ) < (Ls m d1 i : ℝ) := by linarith
      have g1 : (((tpn m d1 i : ℝ≥0)) : ℝ) = 384 * (nl m d1 i : ℝ) * (Ls m d1 i : ℝ) := by
        rw [NNReal.coe_natCast]
        unfold tpn
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have g2 : 4 * (1 / (256 * (Ls m d1 i : ℝ))) + (20 / (1280 * (Ls m d1 i : ℝ)) + 6 * (nl m d1 i : ℝ) / (384 * (nl m d1 i : ℝ) * (Ls m d1 i : ℝ))) =
          3 / (64 * (Ls m d1 i : ℝ)) := len_id hn.ne' _
      rw [g1, g2, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    cfg := le_rfl
    E0 := (Real.toNNReal_pos.2 (by linarith)).ne'
    Mn1 := by
      show (1 : ℝ≥0) ≤ ((Mnn m d1 K₁ c₀ C Cres B i : ℕ) : ℝ≥0)
      exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ nc m d1 K₁ c₀ C Cres B i * (nc m d1 K₁ c₀ C Cres B i * Mt m i) + 1)
    tp1 := by
      show (1 : ℝ≥0) ≤ ((tpn m d1 i : ℕ) : ℝ≥0)
      exact_mod_cast tpn1 m d1 i
    En := fun β => by
      rw [← hee]
      show (nc m d1 K₁ c₀ C Cres B i : ℝ) * ((nc m d1 K₁ c₀ C Cres B i : ℝ) * nEa i.P (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β)) 1 ee) ≤
        ((i.P : ℝ≥0) : ℝ) * ((Real.toNNReal (Er m d1 K₁ c₀ C Cres B i) : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_natCast]
      have n0 : (0 : ℝ) ≤ (nc m d1 K₁ c₀ C Cres B i : ℝ) := Nat.cast_nonneg _
      have p1 : (1 : ℝ) ≤ (i.P : ℝ) := i.pr1
      have j0 := jw_nonneg (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β) + 1)
      have j1 : jw (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β) + 1) ≤ jj m d1 K₁ c₀ C Cres B i :=
        jw_mono _ (Nat.add_le_add_right (lnn_len hlf' (slb β)) 1)
      have j2 := pow_le_pow_left₀ j0 j1 2
      have g1 : nEa i.P (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β)) 1 ee ≤
          (i.P : ℝ) * ((8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i) := by
        have e1 : nEa i.P (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β)) 1 ee =
            ((i.P : ℝ) + 1) * ((4 + 4 * jw (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β) + 1) ^ 2) * ee) := by
          unfold nEa
          ring
        have e2 : (i.P : ℝ) * ((8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i) =
            (2 * (i.P : ℝ)) * ((4 + 4 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i) := by ring
        rw [e1, e2]
        refine mul_le_mul (by linarith) (mul_le_mul (by linarith) ee1 ee0 (by linarith [sq_nonneg (jj m d1 K₁ c₀ C Cres B i)]))
          (mul_nonneg (by linarith [sq_nonneg (jw (pI m d1 K₁ c₀ C Cres B i).K (lnn lf (slb β) + 1))]) ee0) (by linarith)
      have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 n0) n0
      refine g2.trans ?_
      have e3 : (i.P : ℝ) * Er m d1 K₁ c₀ C Cres B i = (nc m d1 K₁ c₀ C Cres B i : ℝ) * ((nc m d1 K₁ c₀ C Cres B i : ℝ) *
          ((i.P : ℝ) * ((8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i))) + i.P := by
        unfold Er
        ring
      rw [e3]
      linarith
    Ee := by
      rw [← hee]
      show (nc m d1 K₁ c₀ C Cres B i : ℝ) * ((nc m d1 K₁ c₀ C Cres B i : ℝ) * ee) ≤ ((Real.toNNReal (Er m d1 K₁ c₀ C Cres B i) : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ (by linarith)]
      have n0 : (0 : ℝ) ≤ (nc m d1 K₁ c₀ C Cres B i : ℝ) := Nat.cast_nonneg _
      have g1 : ee ≤ (8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i := by
        refine ee1.trans ?_
        exact le_mul_of_one_le_left (by linarith) (by linarith [sq_nonneg (jj m d1 K₁ c₀ C Cres B i)])
      have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 n0) n0
      unfold Er
      linarith
    mu := by
      show (nc m d1 K₁ c₀ C Cres B i : ℝ) * ((nc m d1 K₁ c₀ C Cres B i : ℝ) * (Mt m i : ℝ)) ≤ ((((Mnn m d1 K₁ c₀ C Cres B i : ℕ) : ℝ≥0)) : ℝ)
      rw [NNReal.coe_natCast]
      unfold Mnn
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
      linarith
    nl := fun β => card_nl hlf' (Ls m d1 i) (slb β)
    nl3 := nl3 m d1 i
    ab := fun β => by
      rw [← he]
      exact ab_le m d1 K₁ c₀ C Cres C0 B hr hlf' hη hcat ea0.le ea1 (slb β)
    pw := fun β => by
      rw [← he]
      have hn := card_nl hlf' (Ls m d1 i) (slb β)
      have w1 := cost_le m d1 K₁ c₀ C Cres C0 B hC0 c2 c5 c1 c1 (c9 β)
      have w2 := cost_le m d1 K₁ c₀ C Cres C0 B hC0 c2 c6 c1 c1 c7
      refine (add_le_add (mul_le_mul' le_rfl w1) (mul_le_mul' le_rfl w2)).trans ?_
      rw [← add_mul]
      refine mul_le_mul' ?_ le_rfl
      have g1 : Fintype.card (JJ (Ls m d1 i) lf (slb β)) + Fintype.card (TT lf (slb β)) * 2 ≤ nl m d1 i := by omega
      exact_mod_cast g1
    pw3 := by
      rw [← he]
      exact w3.trans (le_mul_of_one_le_left' nl1)
    fin := by
      rw [← he]
      have s0 : 0 ≤ ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) := Real.rpow_nonneg hηm _
      have herr := err_sum m d1 K₁ c₀ C Cres C0 B hr hC0 hB i hA0 hA1
      refine add_le_add ?_ (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl w4))))
      obtain ⟨E4, hE4⟩ : ∃ E4, E4 = |Er4 1 (kD C0 1) (pI m d1 K₁ c₀ C Cres B i).U (pI m d1 K₁ c₀ C Cres B i).ε
        ((pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2) (pI m d1 K₁ c₀ C Cres B i).Cf (tl B i)
        (aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀) (Bβ m K₁ c₀ C i) (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card
          (pI m d1 K₁ c₀ C Cres B i).D| * (Mt m i : ℝ) := ⟨_, rfl⟩
      obtain ⟨E3, hE3⟩ : ∃ E3, E3 = |Er3 1 (pI m d1 K₁ c₀ C Cres B i).I₀ (kD C0 (1 + 1 + (1 + 2))) (pI m d1 K₁ c₀ C Cres B i).U (pI m d1 K₁ c₀ C Cres B i).ε
        ((pI m d1 K₁ c₀ C Cres B i).Cf / 2 ^ (pI m d1 K₁ c₀ C Cres B i).n₀ + (pI m d1 K₁ c₀ C Cres B i).pr / 2) (pI m d1 K₁ c₀ C Cres B i).Cf (tl B i)
        (Sb m K₁ c₀ C i) (aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀) (Bβ m K₁ c₀ C i) (hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J).card
          (pI m d1 K₁ c₀ C Cres B i).D| * (Mt m i : ℝ) := ⟨_, rfl⟩
      rw [← hE4, ← hE3] at herr
      have E40 : 0 ≤ E4 := by
        rw [hE4]
        exact mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      have E30 : 0 ≤ E3 := by
        rw [hE3]
        exact mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      have u4 : b4 (pI m d1 K₁ c₀ C Cres B i) C₁ C0 (1 / 240) ηm (cp m d1 K₁ c₀ C Cres B i) (tl B i) (Ac m K₁ c₀ C i)
          (aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀) (Bβ m K₁ c₀ C i) 1 (Dd m d1 K₁ C i) (Mt m i) ≤
          ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₄ i + E4 := by
        rw [hE4]
        exact add_le_add (mul_le_mul_of_nonneg_left (h₄ i) s0) le_rfl
      have u3 : b3 (pI m d1 K₁ c₀ C Cres B i) C₂ C0 (1 / 240) ηm (cp m d1 K₁ c₀ C Cres B i) (tl B i) (Ac m K₁ c₀ C i) (Sb m K₁ c₀ C i)
          (aTop (pI m d1 K₁ c₀ C Cres B i) (bd m d1 K₁ c₀ C i) Dm WΦ α₀) (Bβ m K₁ c₀ C i) 1 (Dd m d1 K₁ C i) (Mt m i) ≤
          ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₃ i + E3 := by
        rw [hE3]
        exact add_le_add (mul_le_mul_of_nonneg_left (h₃ i) s0) le_rfl
      have v4' : 0 ≤ ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₄ i + E4 := add_nonneg (mul_nonneg s0 (hg₄ i)) E40
      have v3' : 0 ≤ ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₃ i + E3 := add_nonneg (mul_nonneg s0 (hg₃ i)) E30
      refine (add_le_add (ENNReal.ofReal_le_ofReal u4) (mul_le_mul' (le_refl (4 : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal u3))).trans ?_
      have g1 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
      rw [g1, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_add v4' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) v3')]
      refine ENNReal.ofReal_le_ofReal ?_
      show ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₄ i + E4 + 4 * (ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₃ i + E3) ≤
        ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * (g₄ i + 4 * g₃ i) + Real.exp (-i.y)
      have g2 : ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₄ i + E4 + 4 * (ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g₃ i + E3) =
          ηm ^ (1 / 240 * (1 - Freq.p0) : ℝ) * (g₄ i + 4 * g₃ i) + (E4 + 4 * E3) := by ring
      rw [g2]
      exact add_le_add le_rfl herr
    inv := by
      rw [← hei]
      have g1 : ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i ^ 4) ≤ 6 * Pw m d1 K₁ c₀ C Cres C0 B i + 11 * ENNReal.ofReal (Fd m d1 K₁ c₀ C Cres C0 B i ^ 4) :=
        (le_mul_of_one_le_left' (by norm_num)).trans le_add_self
      exact ((mul_le_mul' le_rfl (w5.trans g1)).trans le_add_self).trans le_add_self }

end Par

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the size of the free parameters of a leaf

* `Par.nl_l`, `tpn_l`, `nc_l`, `jj_l`, `Er_l`, **`Gn_l`** — the counts, the constant of the product jumps, the energy and the overhead of the near-band terms are
  small overheads;
* `Par.mo_wp`, `bdm_wp`, **`Fd_wp`** — the data of the powered terms are in the class of the powered costs;
* `Par.HH`, **`HH_wp`** — the factor of `η^s` in the bound of an attempt;
* **`Par.sum_le`** — the bound of an attempt is at most `η^s HH` plus the near-band terms;
* **`Par.near_real`** — the near-band terms as real numbers.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Quasi (qp qp_mono one_le_qp qp_pos)
open Side (vwD vwD_nonneg nst)
open Side (jw jw_nonneg)
open Sec10 (Hs Ms Ys)
open scoped Classical ENNReal NNReal

noncomputable section

namespace Par

variable (m d1 K₁ c₀ C : ℕ) (Cres C0 : ℝ) (B : ℕ)

/-- A small overhead is quasipolynomial in the accuracy. -/
theorem l_qx {f : Ix → ℝ} (h : QP Ix.l f) : QP Ix.x f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => (hc i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [i.l0]) ?_ c) (Nat.cast_nonneg c)))⟩
  have h2 := Real.add_one_le_exp i.l
  rw [Ix.exp_l] at h2
  linarith

/-! ### Small overheads -/

theorem mw2_l : PO Ix.l fun i => ((2 * mw m d1 i : ℕ) : ℝ) :=
  PO.mono (PO.mul Ix.l0 (PO.const Ix.l0 2) (mw_l m d1) fun _ => Nat.cast_nonneg _) fun i => by rw [Nat.cast_mul, Nat.cast_ofNat]

theorem tm_l : QP Ix.l fun i => (tm m d1 i : ℝ) := by
  have h : QP Ix.l fun i => ((2 ^ mw m d1 i : ℕ) : ℝ) := QP.npow Ix.l0 (m := fun _ => 2) (QP.nat Ix.l0 2) (mw_l m d1)
  have h2 : QP Ix.l fun i => ((2 ^ mw m d1 i * 2 ^ mw m d1 i : ℕ) : ℝ) := QP.nmul Ix.l0 h h
  exact h2

/-- **The number of the terms of a leaf** is a small overhead. -/
theorem nl_l : QP Ix.l fun i => (nl m d1 i : ℝ) := by
  have h1 := tm_l m d1
  have h2 : QP Ix.l fun i => ((2 * mw m d1 i * 5 : ℕ) : ℝ) := QP.nmul Ix.l0 (mw2_l m d1).qp (QP.nat Ix.l0 5)
  have h3 : QP Ix.l fun i => ((7 * (tm m d1 i * (2 * mw m d1 i * 5)) : ℕ) : ℝ) := QP.nmul Ix.l0 (QP.nat Ix.l0 7) (QP.nmul Ix.l0 h1 h2)
  have h4 : QP Ix.l fun i => ((3 * (tm m d1 i * 2) : ℕ) : ℝ) := QP.nmul Ix.l0 (QP.nat Ix.l0 3) (QP.nmul Ix.l0 h1 (QP.nat Ix.l0 2))
  have h5 : QP Ix.l fun i => ((7 * (tm m d1 i * (2 * mw m d1 i * 5)) + 3 * (tm m d1 i * 2) + 3 : ℕ) : ℝ) := QP.nadd Ix.l0 (QP.nadd Ix.l0 h3 h4) (QP.nat Ix.l0 3)
  exact h5

theorem Ls_l : QP Ix.l fun i => (Ls m d1 i : ℝ) := Ix.po_ov (ls_x m d1)

theorem tpn_l : QP Ix.l fun i => (tpn m d1 i : ℝ) := by
  have h : QP Ix.l fun i => ((384 * nl m d1 i * Ls m d1 i : ℕ) : ℝ) := QP.nmul Ix.l0 (QP.nmul Ix.l0 (QP.nat Ix.l0 384) (nl_l m d1)) (Ls_l m d1)
  exact h

/-- The block length is quasipolynomial in the accuracy. -/
theorem Kb_x (hr : 0 ≤ Cres) : QP Ix.x fun i => ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Ix.po_y (Kb_y m d1 K₁ c₀ C Cres B hr)

/-- The number of the configurations of Lemma 7.4 is a small overhead. -/
theorem nc_l (hr : 0 ≤ Cres) : QP Ix.l fun i => (nc m d1 K₁ c₀ C Cres B i : ℝ) := by
  have l0 := Ix.l0
  have h1 : QP Ix.l fun i => ((Nat.clog 2 (pI m d1 K₁ c₀ C Cres B i).K : ℕ) : ℝ) := Ix.po_ov (Ix.clog_po (Kb_x m d1 K₁ c₀ C Cres B hr))
  have h2 : QP Ix.l fun i => ((Nat.clog 2 (5 * (pI m d1 K₁ c₀ C Cres B i).K) : ℕ) : ℝ) :=
    Ix.po_ov (Ix.clog_po (n := fun i => 5 * (pI m d1 K₁ c₀ C Cres B i).K) (QP.nmul Ix.x0 (QP.nat Ix.x0 5) (Kb_x m d1 K₁ c₀ C Cres B hr)))
  have h3 : QP Ix.l fun i => (((Nat.clog 2 (pI m d1 K₁ c₀ C Cres B i).K * (Nat.clog 2 (5 * (pI m d1 K₁ c₀ C Cres B i).K) + 1) + 1) +
      (Nat.clog 2 (pI m d1 K₁ c₀ C Cres B i).K + 1) : ℕ) : ℝ) :=
    QP.nadd l0 (QP.nadd l0 (QP.nmul l0 h1 (QP.nadd l0 h2 (QP.nat l0 1))) (QP.nat l0 1)) (QP.nadd l0 h1 (QP.nat l0 1))
  exact h3

/-- The constant of the product jumps is a small overhead. -/
theorem jj_l (hr : 0 ≤ Cres) : QP Ix.l (jj m d1 K₁ c₀ C Cres B) := by
  have h2 : QP Ix.l fun i => ((Nat.clog 2 ((pI m d1 K₁ c₀ C Cres B i).K + 1) : ℕ) : ℝ) :=
    Ix.po_ov (Ix.clog_po (n := fun i => (pI m d1 K₁ c₀ C Cres B i).K + 1) (QP.nadd Ix.x0 (Kb_x m d1 K₁ c₀ C Cres B hr) (QP.nat Ix.x0 1)))
  exact jw_ov Ix.l0 (mw2_l m d1) h2

theorem jj0 (i : Ix) : 0 ≤ jj m d1 K₁ c₀ C Cres B i := jw_nonneg _ _

/-- The energy of the near-band terms is a small overhead. -/
theorem Er_l (hr : 0 ≤ Cres) : QP Ix.l (Er m d1 K₁ c₀ C Cres B) := by
  have l0 := Ix.l0
  have h1 := nc_l m d1 K₁ c₀ C Cres B hr
  have h2 : QP Ix.l fun i => 8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2 :=
    QP.add l0 (QP.const l0 8) (QP.mul l0 (QP.const l0 8) (QP.sq l0 (jj_l m d1 K₁ c₀ C Cres B hr) (jj0 m d1 K₁ c₀ C Cres B) 2) fun i => sq_nonneg _)
  have v0 : ∀ i, 0 ≤ vG m d1 K₁ c₀ C Cres B i := fun i => by linarith [vG4 m d1 K₁ c₀ C Cres B i]
  have h3 : QP Ix.l fun i => (8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i := QP.mul l0 h2 (vG_l m d1 K₁ c₀ C Cres B) v0
  have n3 : ∀ i, 0 ≤ (8 + 8 * jj m d1 K₁ c₀ C Cres B i ^ 2) * vG m d1 K₁ c₀ C Cres B i := fun i =>
    mul_nonneg (by linarith [sq_nonneg (jj m d1 K₁ c₀ C Cres B i)]) (v0 i)
  exact QP.add l0 (QP.mul l0 h1 (QP.mul l0 h1 h3 n3) fun i => mul_nonneg (Nat.cast_nonneg _) (n3 i)) (QP.const l0 1)

theorem Mnn_x (hr : 0 ≤ Cres) : QP Ix.x fun i => (Mnn m d1 K₁ c₀ C Cres B i : ℝ) := by
  have h1 := l_qx (nc_l m d1 K₁ c₀ C Cres B hr)
  have h2 : QP Ix.x fun i => ((nc m d1 K₁ c₀ C Cres B i * (nc m d1 K₁ c₀ C Cres B i * Mt m i) + 1 : ℕ) : ℝ) :=
    QP.nadd Ix.x0 (QP.nmul Ix.x0 h1 (QP.nmul Ix.x0 h1 (Mt_x m))) (QP.nat Ix.x0 1)
  exact h2

/-- **The overhead of the near-band terms** is small. -/
theorem Gn_l (hr : 0 ≤ Cres) : QP Ix.l (Gn m d1 K₁ c₀ C Cres B) := by
  have l0 := Ix.l0
  have h1 : QP Ix.l fun i => Real.log (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) :=
    Ix.lgy_ov (f := fun i => ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) (PO.add Ix.y0 (Kb_y m d1 K₁ c₀ C Cres B hr) (PO.const Ix.y0 2))
      fun i => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) two_pos
  have p0 : ∀ i, (0 : ℝ) ≤ (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ) := fun i => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : QP Ix.l fun i => Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) :=
    Ix.lg_ov (f := fun i => 2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) (QP.add Ix.x0 (QP.const Ix.x0 2)
      (QP.mul Ix.x0 (l_qx (tpn_l m d1)) (Mnn_x m d1 K₁ c₀ C Cres B hr) fun _ => Nat.cast_nonneg _)) fun i => by linarith [p0 i]
  have n2 : ∀ i, 0 ≤ Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) := fun i => Real.log_nonneg (by linarith [p0 i])
  have h3 : QP Ix.l fun i => Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) / Real.log 2 :=
    QP.mono (QP.mul l0 (QP.const l0 (1 / Real.log 2)) h2 n2) fun i => le_of_eq (one_div_mul_eq_div _ _).symm
  have n3 : ∀ i, 0 ≤ 2 + Real.log (2 + (tpn m d1 i : ℝ) * (Mnn m d1 K₁ c₀ C Cres B i : ℝ)) / Real.log 2 := fun i =>
    add_nonneg zero_le_two (div_nonneg (n2 i) (Real.log_nonneg (by norm_num)))
  have h4 := QP.mul l0 (QP.mul l0 (tpn_l m d1) (QP.add l0 (QP.const l0 2) h3) n3) (Er_l m d1 K₁ c₀ C Cres B hr) fun i => by
    linarith [Er1 m d1 K₁ c₀ C Cres B i]
  exact QP.add l0 (QP.add l0 (QP.const l0 1) h1) h4

/-! ### The powered costs -/

theorem mo_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr (mo m d1 K₁ c₀ C Cres B) :=
  WP.add Ix.l0 Ix.pr1 (WP.const Ix.l0 Ix.pr1 16) (WP.mul Ix.l0 Ix.pr1 (tt_wp m d1) (EB_wp m d1 K₁ c₀ C Cres B hr) (EB0 m d1 K₁ c₀ C Cres B))

theorem bdm_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr (bdm m d1 K₁ c₀ C Cres B) := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have h1 : PO Ix.l fun i => ((2 * mw m d1 i + 2 : ℕ) : ℝ) := PO.nadd l0 (mw2_l m d1) (PO.nat l0 2)
  have h2 : QP Ix.l fun i => vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) := vw_ov l0 (D2 m K₁) (logD_l m K₁) h1
  have n2 : ∀ i, 0 ≤ vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) := fun i => vwD_nonneg (D2 m K₁ i) _
  have h3 : WP Ix.l Ix.pr fun i => 2 * ((2 : ℝ) ^ 2 * (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) * (vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) ^ 2 * 1))) := by
    have g1 : QP Ix.l fun i => vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) ^ 2 * 1 := QP.mul l0 (QP.sq l0 h2 n2 2) (QP.const l0 1) fun _ => zero_le_one
    have n1 : ∀ i, 0 ≤ vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) ^ 2 * 1 := fun i => mul_nonneg (sq_nonneg _) zero_le_one
    have g2 := WP.mul l0 p1 (Kb_wp m d1 K₁ c₀ C Cres B hr) (Ix.ov_wp g1) n1
    have n3 : ∀ i, 0 ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) * (vwD (D m K₁ i) (2 * mw m d1 i + 2 + 1) ^ 2 * 1) := fun i => mul_nonneg (Nat.cast_nonneg _) (n1 i)
    exact WP.mul l0 p1 (WP.const l0 p1 2) (WP.mul l0 p1 (WP.const l0 p1 _) g2 n3) fun i => mul_nonneg (sq_nonneg _) (n3 i)
  have h4 : WP Ix.l Ix.pr fun i => cpC (D m K₁ i) (2 * mw m d1 i + 1) (pI m d1 K₁ c₀ C Cres B i).K 2 1 := h3
  have h5 : WP Ix.l Ix.pr fun i => (i.pr + 1) * 4 + 1 :=
    WP.add l0 p1 (WP.mul l0 p1 (WP.add l0 p1 (WP.pads l0 p1) (WP.const l0 p1 1)) (WP.const l0 p1 4) fun _ => by norm_num) (WP.const l0 p1 1)
  exact WP.add l0 p1 (WP.mul l0 p1 h5 h4 fun i => cpC_nonneg _ _ _) (WP.const l0 p1 1)

/-- **The data of the powered terms** are in the class of the powered costs. -/
theorem Fd_wp (hr : 0 ≤ Cres) : WP Ix.l Ix.pr (Fd m d1 K₁ c₀ C Cres C0 B) := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have h1 := WP.add l0 p1 (WP.add l0 p1 (WP.const l0 p1 1) (Ix.ov_wp (tpn_l m d1))) (tt_wp m d1)
  have m0 : ∀ i, 0 ≤ 16 + mo m d1 K₁ c₀ C Cres B i := fun i => by linarith [mo16 m d1 K₁ c₀ C Cres B i]
  have h2 := WP.mul l0 p1 (WP.const l0 p1 (kernelBound C0)) (WP.add l0 p1 (WP.const l0 p1 16) (mo_wp m d1 K₁ c₀ C Cres B hr)) m0
  have h3 := WP.mul l0 p1 (WP.add l0 p1 (WP.const l0 p1 4) (Kb_wp m d1 K₁ c₀ C Cres B hr)) (bdm_wp m d1 K₁ c₀ C Cres B hr) fun i => by
    linarith [bdm1 m d1 K₁ c₀ C Cres B i]
  exact WP.add l0 p1 (WP.add l0 p1 (WP.add l0 p1 (WP.add l0 p1 h1 h2) (EB_wp m d1 K₁ c₀ C Cres B hr)) h3) (Ix.ov_wp K_l)

/-! ### The bound of an attempt -/

/-- The factor of `η^s` in the bound of a leaf. -/
def R1 (g : Ix → ℝ) (i : Ix) : ℝ := (16 * g i + 1) + (6 * (((nl m d1 i : ℝ) * ((i.pr + 1) ^ 2 * 12) + (nl m d1 i : ℝ)) * EB m d1 K₁ c₀ C Cres B i) +
  16 * ((6 * (nl m d1 i : ℝ) + 11) * Fd m d1 K₁ c₀ C Cres C0 B i ^ 4))

/-- **The factor of `η^s`** in the bound of an attempt. -/
def HH (g : Ix → ℝ) (i : Ix) : ℝ := 2 * (Ls m d1 i : ℝ) * R1 m d1 K₁ c₀ C Cres C0 B g i + 1 + 64 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)

theorem R1_wp (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) {g : Ix → ℝ} (hg : WP Ix.l Ix.pr g) (g0 : ∀ i, 0 ≤ g i) : WP Ix.l Ix.pr (R1 m d1 K₁ c₀ C Cres C0 B g) := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have hn : WP Ix.l Ix.pr fun i => (nl m d1 i : ℝ) := Ix.ov_wp (nl_l m d1)
  have n0 : ∀ i, (0 : ℝ) ≤ (nl m d1 i : ℝ) := fun _ => Nat.cast_nonneg _
  have F0 : ∀ i, 0 ≤ Fd m d1 K₁ c₀ C Cres C0 B i := fun i => zero_le_one.trans (Fd_parts m d1 K₁ c₀ C Cres C0 B hC0 i).1
  have h1 := WP.add l0 p1 (WP.mul l0 p1 (WP.const l0 p1 16) hg g0) (WP.const l0 p1 1)
  have h2 : WP Ix.l Ix.pr fun i => (i.pr + 1) ^ 2 * 12 :=
    WP.mul l0 p1 (WP.npow l0 p1 (WP.add l0 p1 (WP.pads l0 p1) (WP.const l0 p1 1)) (fun i => by linarith [i.pr1]) 2) (WP.const l0 p1 12) fun _ => by norm_num
  have n2 : ∀ i : Ix, 0 ≤ (i.pr + 1) ^ 2 * 12 := fun i => mul_nonneg (sq_nonneg _) (by norm_num)
  have h3 := WP.mul l0 p1 (WP.add l0 p1 (WP.mul l0 p1 hn h2 n2) hn) (EB_wp m d1 K₁ c₀ C Cres B hr) (EB0 m d1 K₁ c₀ C Cres B)
  have n3 : ∀ i, 0 ≤ ((nl m d1 i : ℝ) * ((i.pr + 1) ^ 2 * 12) + (nl m d1 i : ℝ)) * EB m d1 K₁ c₀ C Cres B i := fun i =>
    mul_nonneg (add_nonneg (mul_nonneg (n0 i) (n2 i)) (n0 i)) (EB0 m d1 K₁ c₀ C Cres B i)
  have h4 := WP.mul l0 p1 (WP.add l0 p1 (WP.mul l0 p1 (WP.const l0 p1 6) hn n0) (WP.const l0 p1 11)) (WP.npow l0 p1 (Fd_wp m d1 K₁ c₀ C Cres C0 B hr) F0 4)
    fun i => pow_nonneg (F0 i) 4
  have n4 : ∀ i, 0 ≤ (6 * (nl m d1 i : ℝ) + 11) * Fd m d1 K₁ c₀ C Cres C0 B i ^ 4 := fun i =>
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (n0 i)) (by norm_num)) (pow_nonneg (F0 i) 4)
  exact WP.add l0 p1 h1 (WP.add l0 p1 (WP.mul l0 p1 (WP.const l0 p1 6) h3 n3) (WP.mul l0 p1 (WP.const l0 p1 16) h4 n4))

theorem R10 (hC0 : 1 ≤ C0) {g : Ix → ℝ} (g0 : ∀ i, 0 ≤ g i) (i : Ix) : 0 ≤ R1 m d1 K₁ c₀ C Cres C0 B g i := by
  have F0 : 0 ≤ Fd m d1 K₁ c₀ C Cres C0 B i := zero_le_one.trans (Fd_parts m d1 K₁ c₀ C Cres C0 B hC0 i).1
  have h1 := EB0 m d1 K₁ c₀ C Cres B i
  have h2 := g0 i
  unfold R1
  positivity

theorem HH_wp (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) {g : Ix → ℝ} (hg : WP Ix.l Ix.pr g) (g0 : ∀ i, 0 ≤ g i) : WP Ix.l Ix.pr (HH m d1 K₁ c₀ C Cres C0 B g) := by
  have l0 := Ix.l0
  have p1 := Ix.pr1
  have h1 := WP.mul l0 p1 (WP.mul l0 p1 (WP.const l0 p1 2) (Ls_wp m d1) fun _ => Nat.cast_nonneg _) (R1_wp m d1 K₁ c₀ C Cres C0 B hr hC0 hg g0)
    (R10 m d1 K₁ c₀ C Cres C0 B hC0 g0)
  exact WP.add l0 p1 (WP.add l0 p1 h1 (WP.const l0 p1 1)) (WP.mul l0 p1 (WP.const l0 p1 64) (Kb_wp m d1 K₁ c₀ C Cres B hr) fun _ => Nat.cast_nonneg _)

/-- **The bound of a leaf**: `η^s` times its factor, plus the near-band terms. -/
theorem BB_le (hC0 : 1 ≤ C0) {g : Ix → ℝ} (g0 : ∀ i, 0 ≤ g i) (i : Ix) (q : ℝ) (Cq CN : ℝ≥0∞) {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : s = 1 / 240 * (1 - Freq.p0)) (h1 : Real.exp (-i.x) ≤ η) (h2 : Real.exp (-i.x) * Ys m i.K ^ 2 ≤ η) :
    BB m d1 K₁ c₀ C Cres C0 B g q Cq CN η (16 * η) i ≤ ENNReal.ofReal (η ^ s * R1 m d1 K₁ c₀ C Cres C0 B g i) +
      6 * ((nl m d1 i : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i) := by
  have s0 : 0 < s := by
    rw [hs]
    exact mul_pos (by norm_num) (by linarith [Freq.p0_lt])
  have s1 : s ≤ 1 - 2 / 3 := by
    rw [hs]
    linarith [Freq.p0_pos]
  obtain ⟨h, hh⟩ : ∃ h, h = η ^ s := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by
    rw [hh]
    exact Real.rpow_nonneg hη.le _
  have hηh : η ≤ h := by
    rw [hh]
    calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
      _ ≤ η ^ s := Real.rpow_le_rpow_of_exponent_ge hη hη1 (by linarith)
  have p16 : ∀ t : ℝ, s ≤ t → t ≤ 1 → (16 * η) ^ t ≤ 16 * h := fun t t0 t1 => by
    rw [Real.mul_rpow (by norm_num) hη.le, hh]
    have g1 : (16 : ℝ) ^ t ≤ 16 := by
      calc (16 : ℝ) ^ t ≤ 16 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) t1
        _ = 16 := Real.rpow_one _
    exact mul_le_mul g1 (Real.rpow_le_rpow_of_exponent_ge hη hη1 t0) (Real.rpow_nonneg hη.le _) (by norm_num)
  have gi := g0 i
  have E0 := EB0 m d1 K₁ c₀ C Cres B i
  have n0 : (0 : ℝ) ≤ (nl m d1 i : ℝ) := Nat.cast_nonneg _
  have F0 : 0 ≤ Fd m d1 K₁ c₀ C Cres C0 B i ^ 4 := pow_nonneg (zero_le_one.trans (Fd_parts m d1 K₁ c₀ C Cres C0 B hC0 i).1) 4
  obtain ⟨F, hF⟩ : ∃ F, F = Fd m d1 K₁ c₀ C Cres C0 B i ^ 4 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = EB m d1 K₁ c₀ C Cres B i := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (nl m d1 i : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (nl m d1 i : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i := ⟨_, rfl⟩
  have en : (nl m d1 i : ℝ≥0∞) = ENNReal.ofReal n := by rw [hn, ENNReal.ofReal_natCast]
  rw [← hF] at F0
  rw [← hE] at E0
  rw [← hn] at n0
  have hR : R1 m d1 K₁ c₀ C Cres C0 B g i = (16 * g i + 1) + (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E) + 16 * ((6 * n + 11) * F)) := by
    unfold R1
    rw [hF, hE, hn]
  -- the main terms
  have u1 : ENNReal.ofReal ((16 * η) ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g i + Real.exp (-i.y)) ≤ ENNReal.ofReal (h * (16 * g i + 1)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have g1 := mul_le_mul_of_nonneg_right (p16 (1 / 240 * (1 - Freq.p0)) hs.le (by linarith)) gi
    have g2 : Real.exp (-i.y) ≤ Real.exp (-i.x) := Real.exp_le_exp.2 (by linarith [i.xy])
    have g3 : h * (16 * g i + 1) = 16 * h * g i + h := by ring
    rw [g3]
    linarith
  -- the errors of the pairs
  have u2 : 6 * ENNReal.ofReal ((epm m d1 i + n * η) * E) ≤ ENNReal.ofReal (h * (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E))) := by
    have g1 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := (ENNReal.ofReal_ofNat 6).symm
    rw [g1, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g2 : epm m d1 i ≤ h * (n * ((i.pr + 1) ^ 2 * 12)) := by
      have g3 : epm m d1 i = n * ((i.pr + 1) ^ 2 * 12) * (Real.exp (-i.x) * Ys m i.K ^ 2) := by
        unfold epm
        rw [hn]
        ring
      rw [g3, mul_comm h]
      exact mul_le_mul_of_nonneg_left (h2.trans hηh) (mul_nonneg n0 (mul_nonneg (sq_nonneg _) (by norm_num)))
    have g4 : n * η ≤ h * n := by
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_left hηh n0
    have g5 := mul_le_mul_of_nonneg_right (add_le_add g2 g4) E0
    have g6 : h * (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E)) = 6 * ((h * (n * ((i.pr + 1) ^ 2 * 12)) + h * n) * E) := by ring
    rw [g6]
    exact mul_le_mul_of_nonneg_left g5 (by norm_num)
  -- the powered terms
  have u3 : ENNReal.ofReal (16 * η) ^ (1 - 2 / 3 : ℝ) * (6 * (ENNReal.ofReal n * ENNReal.ofReal F) + 11 * ENNReal.ofReal F) ≤
      ENNReal.ofReal (h * (16 * ((6 * n + 11) * F))) := by
    have g1 : ENNReal.ofReal (16 * η) ^ (1 - 2 / 3 : ℝ) ≤ ENNReal.ofReal (16 * h) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hη.le) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (p16 _ s1 (by norm_num))
    have g2 : 6 * (ENNReal.ofReal n * ENNReal.ofReal F) + 11 * ENNReal.ofReal F = ENNReal.ofReal ((6 * n + 11) * F) := by
      have k1 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := (ENNReal.ofReal_ofNat 6).symm
      have k2 : (11 : ℝ≥0∞) = ENNReal.ofReal 11 := (ENNReal.ofReal_ofNat 11).symm
      have k3 : (6 * n + 11) * F = 6 * (n * F) + 11 * F := by ring
      rw [k3, ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg n0 F0)) (mul_nonneg (by norm_num) F0), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11), ENNReal.ofReal_mul n0, ← k1, ← k2]
    have g3 : h * (16 * ((6 * n + 11) * F)) = 16 * h * ((6 * n + 11) * F) := by ring
    rw [g2, g3, ENNReal.ofReal_mul (mul_nonneg (by norm_num) h0)]
    exact mul_le_mul' g1 le_rfl
  have r1 : 0 ≤ h * (16 * g i + 1) := mul_nonneg h0 (by linarith)
  have r2 : 0 ≤ h * (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E)) :=
    mul_nonneg h0 (mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (mul_nonneg n0 (mul_nonneg (sq_nonneg _) (by norm_num))) n0) E0))
  have r3 : 0 ≤ h * (16 * ((6 * n + 11) * F)) := mul_nonneg h0 (mul_nonneg (by norm_num) (mul_nonneg (by linarith) F0))
  have eB : BB m d1 K₁ c₀ C Cres C0 B g q Cq CN η (16 * η) i = ENNReal.ofReal ((16 * η) ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g i + Real.exp (-i.y)) +
      (6 * (T + ENNReal.ofReal ((epm m d1 i + n * η) * E)) + ENNReal.ofReal (16 * η) ^ (1 - 2 / 3 : ℝ) *
        (6 * (ENNReal.ofReal n * ENNReal.ofReal F) + 11 * ENNReal.ofReal F)) := by
    unfold BB Ab Pw
    rw [← hF, ← hE, ← hT, ← hn, en]
  have e2 : ENNReal.ofReal (h * R1 m d1 K₁ c₀ C Cres C0 B g i) = ENNReal.ofReal (h * (16 * g i + 1)) +
      (ENNReal.ofReal (h * (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E))) + ENNReal.ofReal (h * (16 * ((6 * n + 11) * F)))) := by
    rw [hR, mul_add h (16 * g i + 1) _, mul_add h (6 * ((n * ((i.pr + 1) ^ 2 * 12) + n) * E)) _, ENNReal.ofReal_add r1 (add_nonneg r2 r3), ENNReal.ofReal_add r2 r3]
  rw [eB, ← hh, ← hT, e2]
  calc _ = ENNReal.ofReal ((16 * η) ^ (1 / 240 * (1 - Freq.p0) : ℝ) * g i + Real.exp (-i.y)) +
        (6 * ENNReal.ofReal ((epm m d1 i + n * η) * E) + ENNReal.ofReal (16 * η) ^ (1 - 2 / 3 : ℝ) *
          (6 * (ENNReal.ofReal n * ENNReal.ofReal F) + 11 * ENNReal.ofReal F)) + 6 * T := by ring
    _ ≤ _ := add_le_add (add_le_add u1 (add_le_add u2 u3)) le_rfl

/-- **The bound of an attempt**: `η^s` times its factor, plus the near-band terms. -/
theorem sum_le (hC0 : 1 ≤ C0) {g : Ix → ℝ} (g0 : ∀ i, 0 ≤ g i) (i : Ix) (q : ℝ) (Cq CN : ℝ≥0∞) {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : s = 1 / 240 * (1 - Freq.p0)) (h1 : Real.exp (-i.x) ≤ η) (h2 : Real.exp (-i.x) * Ys m i.K ^ 2 ≤ η) :
    ((Ls m d1 i * 2 : ℕ) : ℝ≥0∞) * BB m d1 K₁ c₀ C Cres C0 B g q Cq CN η (16 * η) i + ENNReal.ofReal (Real.exp (-i.x)) +
      ((4 * (pI m d1 K₁ c₀ C Cres B i).K : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 * η) ≤
      ENNReal.ofReal (η ^ s * HH m d1 K₁ c₀ C Cres C0 B g i) + ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i := by
  obtain ⟨h, hh⟩ : ∃ h, h = η ^ s := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by
    rw [hh]
    exact Real.rpow_nonneg hη.le _
  have hηh : η ≤ h := by
    have s1 : s ≤ 1 := by
      rw [hs]
      linarith [Freq.p0_pos]
    rw [hh]
    calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
      _ ≤ η ^ s := Real.rpow_le_rpow_of_exponent_ge hη hη1 s1
  have k0 : (0 : ℝ) ≤ ((pI m d1 K₁ c₀ C Cres B i).K : ℝ) := Nat.cast_nonneg _
  have L0 : (0 : ℝ) ≤ (Ls m d1 i : ℝ) := Nat.cast_nonneg _
  have R0 := R10 m d1 K₁ c₀ C Cres C0 B hC0 g0 i
  have b1 := BB_le m d1 K₁ c₀ C Cres C0 B hC0 g0 i q Cq CN hη hη1 hs h1 h2
  rw [← hh] at b1 ⊢
  have a1 : ((Ls m d1 i * 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (h * R1 m d1 K₁ c₀ C Cres C0 B g i) =
      ENNReal.ofReal (h * (2 * (Ls m d1 i : ℝ) * R1 m d1 K₁ c₀ C Cres C0 B g i)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have a2 : ENNReal.ofReal (Real.exp (-i.x)) ≤ ENNReal.ofReal (h * 1) := ENNReal.ofReal_le_ofReal (by linarith)
  have a3 : ((4 * (pI m d1 K₁ c₀ C Cres B i).K : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 * η) ≤ ENNReal.ofReal (h * (64 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have g1 := mul_le_mul_of_nonneg_right hηh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) k0)
    linarith
  have r1 : 0 ≤ h * (2 * (Ls m d1 i : ℝ) * R1 m d1 K₁ c₀ C Cres C0 B g i) := mul_nonneg h0 (mul_nonneg (mul_nonneg zero_le_two L0) R0)
  have r2 : 0 ≤ h * 1 := mul_nonneg h0 zero_le_one
  have r3 : 0 ≤ h * (64 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ)) := mul_nonneg h0 (mul_nonneg (by norm_num) k0)
  have e1 : ENNReal.ofReal (h * HH m d1 K₁ c₀ C Cres C0 B g i) = ENNReal.ofReal (h * (2 * (Ls m d1 i : ℝ) * R1 m d1 K₁ c₀ C Cres C0 B g i)) +
      ENNReal.ofReal (h * 1) + ENNReal.ofReal (h * (64 * ((pI m d1 K₁ c₀ C Cres B i).K : ℝ))) := by
    unfold HH
    rw [mul_add, mul_add, ENNReal.ofReal_add (add_nonneg r1 r2) r3, ENNReal.ofReal_add r1 r2]
  have e2 : ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i =
      ((Ls m d1 i * 2 : ℕ) : ℝ≥0∞) * (6 * ((nl m d1 i : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i)) := by
    push_cast
    ring
  have b2 := mul_le_mul' (le_refl ((Ls m d1 i * 2 : ℕ) : ℝ≥0∞)) b1
  rw [mul_add, a1, ← e2] at b2
  rw [e1]
  refine (add_le_add (add_le_add b2 a2) a3).trans (le_of_eq ?_)
  ring

/-! ### The near-band terms -/

/-- The strong energy factor. -/
def G0 (i : Ix) : ℝ := ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ) * Gn m d1 K₁ c₀ C Cres B i ^ 2

theorem Gn0 (i : Ix) : 0 ≤ Gn m d1 K₁ c₀ C Cres B i := (NNReal.coe_nonneg _).trans (ucap_le m d1 K₁ c₀ C Cres B i)

theorem G00 (i : Ix) : 0 ≤ G0 m d1 K₁ c₀ C Cres B i := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem G0_l (hr : 0 ≤ Cres) : QP Ix.l (G0 m d1 K₁ c₀ C Cres B) :=
  QP.mul Ix.l0 (QP.nmul Ix.l0 (QP.nmul Ix.l0 (QP.nat Ix.l0 12) (Ls_l m d1)) (nl_l m d1)) (QP.sq Ix.l0 (Gn_l m d1 K₁ c₀ C Cres B hr) (Gn0 m d1 K₁ c₀ C Cres B) 2)
    fun _ => sq_nonneg _

/-- **The near-band terms as real numbers.** -/
theorem near_real (i : Ix) (q : ℝ) {Cq CN : ℝ≥0∞} (hq : Cq ≠ ⊤) (hN : CN ≠ ⊤) : ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ≥0∞) * NB m d1 K₁ c₀ C Cres B q Cq CN i =
    ENNReal.ofReal (4096 * Cq.toReal * ((1 + CN.toReal) * (i.P : ℝ) ^ (-(1 / 2) : ℝ) * G0 m d1 K₁ c₀ C Cres B i *
      (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) ^ (11 * (q - 2)))) := by
  have p0 : (0 : ℝ) < (i.P : ℝ) := by
    have h2 := i.pr2
    have e2 : i.pr = (i.P : ℝ) := rfl
    rw [e2] at h2
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (i.P : ℝ) ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Gn m d1 K₁ c₀ C Cres B i ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (((pI m d1 K₁ c₀ C Cres B i).K : ℝ) + 2) ^ (11 * (q - 2)) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by
    rw [ha]
    exact Real.rpow_nonneg p0.le _
  have b0 : 0 ≤ b := by
    rw [hb]
    exact sq_nonneg _
  have k0 : 0 ≤ k := by
    rw [hk]
    exact Nat.cast_nonneg _
  have e1 : (((i.P : ℝ≥0) : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) = ENNReal.ofReal a := by
    rw [ha, ← ENNReal.ofReal_rpow_of_pos p0, ENNReal.ofReal_natCast, ENNReal.coe_natCast]
  have e2 : (4096 : ℝ≥0∞) * Cq = ENNReal.ofReal (4096 * Cq.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4096), ENNReal.ofReal_toReal hq, ENNReal.ofReal_ofNat]
  have e3 : 1 + CN = ENNReal.ofReal (1 + CN.toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hN, ENNReal.ofReal_one]
  have e4 : ((12 * Ls m d1 i * nl m d1 i : ℕ) : ℝ≥0∞) = ENNReal.ofReal k := by rw [hk, ENNReal.ofReal_natCast]
  have n2 : 0 ≤ 4096 * Cq.toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have n3 : 0 ≤ 1 + CN.toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
  unfold NB G0
  rw [← hb, ← hc, ← hk, ← ha, e1, e2, e3, e4, ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul n3, ← ENNReal.ofReal_mul n2,
    ← ENNReal.ofReal_mul k0]
  congr 1
  ring

end Par

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 10.3: the choice of the parameters

* `ov_pol` — a small overhead is at most a small power of `1/η`, up to a constant;
* `scale` — the accuracy `x = A K^{m+1}` and its logarithm;
* `Par.nd` — the parameters of an attempt; **`Par.nd_ok`** — they satisfy the numerical conditions;
* **`num_goal`** — the statement `NumGoal` of Section 10.3;
* **`retained_bound`** — the estimate of Section 10.2 on retained cells; `theorem_1_1_classical` — Theorem 1.1 from Theorem 4.7 and the two classical theorems.
-/

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open Core (Ix WP QP PO LBud)
open Quasi (qp qp_mono one_le_qp qp_pos)
open Sec6 (dL dM nV)
open scoped Classical ENNReal NNReal

noncomputable section

/-! ### Scales -/

/-- The logarithm of the accuracy against that of `X`: the exponent of a small overhead. -/
theorem ov_log {l A X : ℝ} (hl : 0 ≤ l) (h : 1 + l ≤ A * (1 + Real.log (2 * X))) (c : ℕ) :
    qp c l ≤ Real.exp ((c : ℝ) * A ^ c * (1 + Real.log (2 * X)) ^ c) := by
  unfold Quasi.qp
  refine Real.exp_le_exp.2 ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h c) (Nat.cast_nonneg c)

/-- **A small overhead against a power of `1/η`.** -/
theorem ov_pol (c : ℕ) {A β θ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hθ : 0 < θ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X → ∀ l : ℝ, 0 ≤ l →
    1 + l ≤ A * (1 + Real.log (2 * X)) → qp c l ≤ Real.exp (β * X ^ θ + B) := by
  obtain ⟨B, hB, h⟩ := polylog_le c (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg hA c)) hβ hθ
  exact ⟨B, hB, fun X hX l hl h1 => (ov_log hl h1 c).trans (Real.exp_le_exp.2 (h X hX))⟩

/-- The accuracy `x ≤ A X^E` and its logarithm. -/
theorem log_x {A X x : ℝ} {E : ℕ} (hA : 0 ≤ A) (hX : 1 ≤ X) (hx0 : 0 ≤ x) (hx : x ≤ A * X ^ E) :
    1 + Real.log (1 + x) ≤ (1 + Real.log (1 + A) + E) * (1 + Real.log (2 * X)) := by
  have hX0 : 0 < X := by linarith
  have p1 : 1 ≤ X ^ E := one_le_pow₀ hX
  have h1 : 1 + x ≤ (1 + A) * X ^ E := by
    have e : (1 + A) * X ^ E = X ^ E + A * X ^ E := by ring
    rw [e]
    linarith
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  have h3 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
  have h4 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h5 : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have E0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h6 : (E : ℝ) * Real.log X ≤ E * (1 + Real.log (2 * X)) := mul_le_mul_of_nonneg_left (by linarith) E0
  have h7 : (1 + Real.log (1 + A)) * 1 ≤ (1 + Real.log (1 + A)) * (1 + Real.log (2 * X)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : (1 + Real.log (1 + A) + E) * (1 + Real.log (2 * X)) = (1 + Real.log (1 + A)) * (1 + Real.log (2 * X)) + E * (1 + Real.log (2 * X)) := by ring
  rw [e2]
  linarith

/-- The size of the arguments against the accuracy. -/
theorem ys_le (m : ℕ) {K : ℕ} (hK : 1 ≤ K) : Ys m K ≤ Real.exp (2 * (K : ℝ) ^ (m + 1) + 3) := by
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (K : ℝ) ^ (m + 1) := ⟨_, rfl⟩
  have t1 : (K : ℝ) ^ m ≤ T := by
    rw [hT]
    exact pow_le_pow_right₀ k1 (Nat.le_succ m)
  have t2 : (K : ℝ) ≤ T := by
    rw [hT]
    exact le_self_pow₀ k1 (Nat.succ_ne_zero m)
  rw [← hT]
  have h1 : (Hs m K : ℝ) ≤ Real.exp T := (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.2 t1)
  have e1 : 1 ≤ Real.exp T := Real.one_le_exp (by linarith)
  have h2 : Real.exp (K : ℝ) + 1 ≤ 2 * Real.exp T := by
    have g1 : Real.exp (K : ℝ) ≤ Real.exp T := Real.exp_le_exp.2 t2
    linarith
  have h3 : (Hs m K : ℝ) * (Real.exp K + 1) ≤ Real.exp T * (2 * Real.exp T) :=
    mul_le_mul h1 h2 (by linarith [Real.exp_pos (K : ℝ)]) (Real.exp_pos _).le
  have h4 : 1 ≤ Real.exp T * Real.exp T := one_le_mul_of_one_le_of_one_le e1 e1
  have h5 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h6 : Real.exp (2 * T + 3) = Real.exp T * Real.exp T * Real.exp 3 := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Real.exp T * Real.exp T)
  rw [h6]
  unfold Ys
  linarith

end

end TrilinearHilbert.Manuscript.Sec10

namespace TrilinearHilbert.Manuscript.Core.Par

open Finset
open Modes MeanZero Components
open Quasi (qp qp_mono one_le_qp qp_pos)
open Sec6 (dL dM nV)
open Sec10 (Hs Ms Ys NumD NumOk)
open scoped Classical ENNReal NNReal

noncomputable section

variable (m d1 K₁ c₀ C : ℕ) (Cres C0 : ℝ) (B : ℕ)

/-- **The parameters of an attempt.** -/
def nd (g : Ix → ℝ) (q : ℝ) (Cq CN : ℝ≥0∞) (η : ℝ) (i : Ix) : NumD where
  x := i.x
  κ := κ m K₁ c₀ i
  Mm := N m K₁ i
  dq := dq m i
  I₀ := 2 * ⌈T B i⌉₊
  cr := cr m Cres i
  e₀ := e₀ m K₁ c₀ C B i
  U₀ := 1
  κ₀ := κ₀ m d1 K₁ c₀ C Cres B i
  bd := bd m d1 K₁ c₀ C i
  pe := 2 / 3
  a := al m d1 i
  B := BB m d1 K₁ c₀ C Cres C0 B g q Cq CN η (16 * η) i

theorem nd_inp (g : Ix → ℝ) (q : ℝ) (Cq CN : ℝ≥0∞) (η : ℝ) (i : Ix) :
    (nd m d1 K₁ c₀ C Cres C0 B g q Cq CN η i).inp C i.P = pI m d1 K₁ c₀ C Cres B i := rfl

/-- **The numerical conditions** hold for these parameters. -/
theorem nd_ok (hr : 0 ≤ Cres) (hC0 : 1 ≤ C0) {C₁ C₂ c0 : ℝ} (hB : ∀ i, FF m K₁ c₀ C Cres C0 i ≤ qp B i.y) {Kh Kx : ℕ} (hKx : 3 + Kh ≤ Kx) {g₄ g₃ : Ix → ℝ}
    (hg₄ : ∀ i, 0 ≤ g₄ i) (hg₃ : ∀ i, 0 ≤ g₃ i) (h₄ : ∀ i,
      ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
        cQ Freq.p0 (1 / 240) (128 * Freq.cK 1 (kD C0 1)) (cPl C₁ (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H) (cp m d1 K₁ c₀ C Cres B i)
          (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i) ≤ g₄ i)
    (h₃ : ∀ i, ((hup (1 / 8192) (pI m d1 K₁ c₀ C Cres B i).J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet (pI m d1 K₁ c₀ C Cres B i).D).card : ℝ) *
        cQ Freq.p0 (1 / 240) (256 * cE3 (1 + 1) 1 (kD C0 (1 + 1 + (1 + 2)))) (cPl C₂ (pI m d1 K₁ c₀ C Cres B i).dm (pI m d1 K₁ c₀ C Cres B i).H)
          (cp m d1 K₁ c₀ C Cres B i) (bx (Ac m K₁ c₀ C i)).toNat (Dd m d1 K₁ C i) ≤ g₃ i)
    (i : Ix) (hmo : mo m d1 K₁ c₀ C Cres B i ≤ Real.exp i.y) {c : ℕ} (hκ : κ m K₁ c₀ i ≤ qp c i.y) {q : ℝ} {Cq : ℝ≥0∞} {N₁ : ℕ} {η Tot : ℝ} (hη : 0 < η)
    (htot : ((Ls m d1 i * 2 : ℕ) : ℝ≥0∞) * BB m d1 K₁ c₀ C Cres C0 B (fun i => g₄ i + 4 * g₃ i) q Cq (localFormConstant c0 C0 q N₁) η (16 * η) i +
      ENNReal.ofReal (Real.exp (-i.x)) + ((4 * (pI m d1 K₁ c₀ C Cres B i).K : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 * η) ≤ ENNReal.ofReal Tot) :
    NumOk C₁ C₂ Cres c0 C0 q Cq m d1 Kh Kx K₁ c₀ c C i.K N₁ i.P η (16 * η) Tot
      (nd m d1 K₁ c₀ C Cres C0 B (fun i => g₄ i + 4 * g₃ i) q Cq (localFormConstant c0 C0 q N₁) η i) where
  xK := i.Kx
  xP := i.Px
  two := i.P2
  κ1 := κ1 m K₁ c₀ i
  κc := hκ
  M1 := N1 m K₁ i
  Mb := le_refl (N m K₁ i)
  dq := le_refl (dq m i)
  cr0 := mul_nonneg hr (sq_nonneg _)
  e0 := e0' m K₁ c₀ C B i
  κ0 := κ0' m d1 K₁ c₀ C Cres B i
  Kb := (Inp.K_facts (pI_ok m d1 K₁ c₀ C Cres B hr i)).1
  D2 := D2 m K₁ i
  Dc := Dc m K₁ i
  Dn := DN m K₁ i
  De := De m K₁ i
  bm := le_refl (mw m d1 i)
  Θ := rfl
  Φ := rfl
  ρ := rfl
  NG := by
    show _ ≤ ((NG m d1 K₁ i : ℕ) : ℝ)
    unfold NG
    rw [Nat.cast_mul 4, Nat.cast_ofNat]
    all_goals exact le_rfl
  p1 := le_refl (2 / 3 : ℝ)
  p2 := by
    show (2 / 3 : ℝ) ≤ 1
    norm_num
  a0 := one_div_nonneg.2 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  len := by
    show 1 / 8 + ((Ls m d1 i * 2 : ℕ) : ℝ) * (1 / (16 * (Ls m d1 i : ℝ))) ≤ 1 / 4
    have hL : (0 : ℝ) < (Ls m d1 i : ℝ) := Nat.cast_pos.2 (Ls1 m d1 i)
    have e : ((Ls m d1 i * 2 : ℕ) : ℝ) * (1 / (16 * (Ls m d1 i : ℝ))) = 1 / 8 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_one_div, div_eq_div_iff (by linarith) (by norm_num)]
      ring
    rw [e]
    norm_num
  num := leaf_num m d1 K₁ c₀ C Cres C0 B hr hC0 hB hKx hg₄ hg₃ h₄ h₃ i hmo hη.le (mul_nonneg (by norm_num) hη.le)
  tot := htot

end

end TrilinearHilbert.Manuscript.Core.Par

namespace TrilinearHilbert.Manuscript.Sec10

open Finset MeasureTheory
open Core (Ix WP QP PO)
open Core.Par
open Quasi (qp qp_mono one_le_qp qp_pos)
open scoped Classical ENNReal NNReal

noncomputable section

/-- **The choice of the parameters of Section 10.3.** -/
theorem num_goal : NumGoal := by
  intro C c₁ e hC C₁ C₂ Cres d1 Kh Kx₀ hC₁ hC₂ hCr
  obtain ⟨m, hm⟩ : ∃ m, m = 3 * c₁ + 4 := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨C0, hC0e⟩ : ∃ C0, C0 = Native.kernelRegularityConstant := ⟨_, rfl⟩
  have hC0 : 1 ≤ C0 := by
    rw [hC0e]
    exact le_trans (by norm_num) Native.regular_constant_ge
  rw [← hC0e]
  refine ⟨max Kx₀ (3 + Kh), le_max_left _ _, fun K₁ c₀ => ?_⟩
  obtain ⟨cκ, hcκ⟩ := κ_y m K₁ c₀
  refine ⟨max c₀ cκ, le_max_left _ _, fun C' _ => ?_⟩
  have hr := hCr.le
  obtain ⟨B, hB⟩ := FF_y m K₁ c₀ C' Cres C0 hr hC0
  obtain ⟨g₄, w₄, n₄, h₄⟩ := main_wp m d1 K₁ c₀ C' Cres B hr hC₁.le 4 (128 * Freq.cK 1 (Core.kD C0 1))
  obtain ⟨g₃, w₃, n₃, h₃⟩ := main_wp m d1 K₁ c₀ C' Cres B hr hC₂.le 3 (256 * Core.cE3 (1 + 1) 1 (Core.kD C0 (1 + 1 + (1 + 2))))
  obtain ⟨g, hg⟩ : ∃ g : Ix → ℝ, g = fun i => g₄ i + 4 * g₃ i := ⟨_, rfl⟩
  have wg : WP Ix.l Ix.pr g := by
    rw [hg]
    exact WP.add Ix.l0 Ix.pr1 w₄ (WP.mul Ix.l0 Ix.pr1 (WP.const Ix.l0 Ix.pr1 4) w₃ n₃)
  have ng : ∀ i, 0 ≤ g i := fun i => by
    rw [hg]
    exact add_nonneg (n₄ i) (mul_nonneg (by norm_num) (n₃ i))
  -- the exponents
  obtain ⟨c4, h4⟩ := HH_wp m d1 K₁ c₀ C' Cres C0 B hr hC0 wg ng
  obtain ⟨c5, h5⟩ := Kb_y m d1 K₁ c₀ C' Cres B hr
  obtain ⟨c6, h6⟩ := G0_l m d1 K₁ c₀ C' Cres B hr
  obtain ⟨c7, h7⟩ := mo_wp m d1 K₁ c₀ C' Cres B hr
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (3 * C + 2) * e * (m + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / 240 * (1 - Freq.p0) := ⟨_, rfl⟩
  have s0 : 0 < s := by
    rw [hs]
    exact mul_pos (by norm_num) (by linarith [Freq.p0_lt])
  refine ⟨s / 2, c4, (E + 1) * c5, c6, 11, half_pos s0, ?_⟩
  intro q hq hq3 Cq₀ hCq₀ α hα
  -- the constants
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7) := ⟨_, rfl⟩
  have hc1 : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) ^ 7 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.succ_le_succ (Nat.zero_le C)))
  have θ0 : 0 < θ := by
    rw [hθ]
    exact one_div_pos.2 (by linarith)
  have θ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 11 + (2 + (c7 : ℝ)) * (1 + α) := ⟨_, rfl⟩
  have c70 : (0 : ℝ) ≤ c7 := Nat.cast_nonneg _
  have cα : 0 ≤ (c7 : ℝ) * α := mul_nonneg c70 hα.le
  have A1 : A = 13 + 2 * α + c7 + c7 * α := by
    rw [hA]
    ring
  have A0 : 0 ≤ A := by linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 1 + Real.log (1 + A) + E := ⟨_, rfl⟩
  have A₂0 : 0 ≤ A₂ := by
    rw [hA₂]
    have g1 : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
    have g2 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    linarith
  obtain ⟨B4, hB4, o4⟩ := ov_pol c4 A₂0 (half_pos s0) θ0
  obtain ⟨B7, hB7, o7⟩ := ov_pol c7 A₂0 one_pos θ0
  obtain ⟨k5, hk5⟩ : ∃ k5 : ℝ, k5 = (c5 : ℝ) * (1 + A) ^ c5 := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ k6 : ℝ, k6 = (c6 : ℝ) * A₂ ^ c6 := ⟨_, rfl⟩
  have k50 : 0 ≤ k5 := by
    rw [hk5]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have k60 : 0 ≤ k6 := by
    rw [hk6]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg A₂0 _)
  obtain ⟨k7, hk7⟩ : ∃ k7 : ℝ, k7 = 4096 * Cq₀.toReal := ⟨_, rfl⟩
  have k70 : 0 ≤ k7 := by
    rw [hk7]
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have e40 := Real.exp_pos B4
  obtain ⟨Cq, hCq⟩ : ∃ Cq : ℝ, Cq = Real.exp B4 + k7 + k6 + k5 := ⟨_, rfl⟩
  have Cq0 : 0 ≤ Cq := by linarith
  refine ⟨Cq, B7, Cq0, ?_⟩
  intro X hX hX1 K hK hKe N hN
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = X ^ θ := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by
    rw [hY]
    exact Real.one_le_rpow hX1 θ0.le
  have YX : Y ≤ X := by
    rw [hY]
    calc X ^ θ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 θ1
      _ = X := Real.rpow_one X
  have heta : eta C X = Real.exp (-Y) := by
    unfold eta
    rw [← hθ, ← hY]
  obtain ⟨η, hη⟩ : ∃ η, η = eta C X := ⟨_, rfl⟩
  rw [← hη] at heta ⊢
  have η0 : 0 < η := by
    rw [heta]
    exact Real.exp_pos _
  have η1 : η ≤ 1 := by
    rw [heta]
    exact Real.exp_le_one_iff.2 (by linarith)
  -- the pads
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈η ^ (-α)⌉₊ := ⟨_, rfl⟩
  rw [← hP]
  have hPb : Real.exp (α * Y) ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * Real.exp (α * Y) := by
    rw [hP, heta]
    exact ceil_bounds hα (by linarith)
  have P2 : 2 ≤ P := by
    have g1 : (1 : ℝ) < P := (Real.one_lt_exp_iff.2 (mul_pos hα (by linarith))).trans_le hPb.1
    exact_mod_cast g1
  have P1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have αYX : α * Y ≤ α * X := mul_le_mul_of_nonneg_left YX hα.le
  have Pe : (P : ℝ) ≤ Real.exp (1 + α * X) := by
    have g1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    exact hPb.2.trans (mul_le_mul g1 (Real.exp_le_exp.2 αYX) (Real.exp_pos _).le (Real.exp_pos _).le)
  -- the delay
  have XK : X ≤ (K : ℝ) := (le_self_pow₀ hX1 (by omega)).trans hK
  have k1 : (1 : ℝ) ≤ K := hX1.trans XK
  have K1 : 1 ≤ K := by exact_mod_cast k1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (K : ℝ) ^ (m + 1) := ⟨_, rfl⟩
  have KT : (K : ℝ) ≤ T := by
    rw [hT]
    exact le_self_pow₀ k1 (Nat.succ_ne_zero m)
  have T1 : 1 ≤ T := k1.trans KT
  have TX : T ≤ X ^ E := by
    have hXe : X ^ E = ((X ^ (3 * C + 2)) ^ e) ^ (m + 1) := by rw [hE, pow_mul, pow_mul]
    rw [hT, hXe]
    exact pow_le_pow_left₀ (by linarith) hKe (m + 1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = A * T := ⟨_, rfl⟩
  have xT : ∀ a : ℝ, a ≤ A → a * T ≤ x := fun a ha => by
    rw [hx]
    exact mul_le_mul_of_nonneg_right ha (by linarith)
  have αT : α * X ≤ α * T := mul_le_mul_of_nonneg_left (XK.trans KT) hα.le
  have x0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg A0 (by linarith)
  have xK : (K : ℝ) ≤ x := by
    have g1 := xT 1 (by linarith)
    linarith
  have xP : (P : ℝ) ≤ Real.exp x := by
    refine Pe.trans (Real.exp_le_exp.2 ?_)
    have g1 := xT (1 + α) (by linarith)
    have g2 : (1 + α) * T = T + α * T := by ring
    linarith
  -- the index
  obtain ⟨i, hix, hiK, hiP⟩ : ∃ i : Ix, i.x = x ∧ i.K = K ∧ i.P = P := ⟨⟨(x, K, P), K1, xK, P2, xP⟩, rfl, rfl, rfl⟩
  have hpr : i.pr = (P : ℝ) := by
    show (i.P : ℝ) = P
    rw [hiP]
  have hy : i.y = x + P := by
    show i.x + (i.P : ℝ) = x + P
    rw [hix, hiP]
  have hl : 1 + i.l ≤ A₂ * (1 + Real.log (2 * X)) := by
    show 1 + Real.log (1 + i.x) ≤ _
    rw [hix, hA₂]
    refine log_x A0 hX1 x0 ?_
    rw [hx]
    exact mul_le_mul_of_nonneg_left TX A0
  -- the errors
  have ex1 : Real.exp (-i.x) ≤ η := by
    rw [hix, heta]
    exact Real.exp_le_exp.2 (by linarith)
  have ex2 : Real.exp (-i.x) * Ys m i.K ^ 2 ≤ η := by
    rw [hix, hiK, heta]
    have g0 : 0 ≤ Ys m K := by
      unfold Ys
      positivity
    have g1 := ys_le m K1
    rw [← hT] at g1
    have g2 := pow_le_pow_left₀ g0 g1 2
    have g3 : Real.exp (2 * T + 3) ^ 2 = Real.exp (4 * T + 6) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [g3] at g2
    refine (mul_le_mul_of_nonneg_left g2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have g4 := xT 11 (by linarith)
    linarith
  -- the fourth slot
  have hmo : mo m d1 K₁ c₀ C' Cres B i ≤ Real.exp i.y := by
    have g1 := h7 i
    have g2 := o7 X hX1 i.l i.l0 hl
    rw [one_mul, ← hY] at g2
    have g3 : i.pr ^ c7 ≤ Real.exp ((c7 : ℝ) * (1 + α * X)) := by
      rw [hpr, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) Pe c7
    refine g1.trans ((mul_le_mul g2 g3 (pow_nonneg (by linarith [i.pr1]) _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, hy]
    refine Real.exp_le_exp.2 ?_
    have g4 : (c7 : ℝ) * (1 + α * X) ≤ (c7 : ℝ) * (T + α * T) := mul_le_mul_of_nonneg_left (by linarith) c70
    have g5 := xT (2 + c7 + c7 * α) (by linarith)
    have g6 : (2 + (c7 : ℝ) + c7 * α) * T = 2 * T + c7 * (T + α * T) := by ring
    linarith
  -- the powered terms
  have t1 : η ^ s * HH m d1 K₁ c₀ C' Cres C0 B g i ≤ Real.exp B4 * (η ^ (s / 2) * (P : ℝ) ^ c4) := by
    have g1 := h4 i
    have g2 := o4 X hX1 i.l i.l0 hl
    rw [← hY] at g2
    rw [hpr] at g1
    have p0 : 0 ≤ (P : ℝ) ^ c4 := pow_nonneg (by linarith) _
    have g3 := g1.trans (mul_le_mul_of_nonneg_right g2 p0)
    refine (mul_le_mul_of_nonneg_left g3 (Real.rpow_nonneg η0.le _)).trans (le_of_eq ?_)
    have e1 : ∀ t : ℝ, η ^ t = Real.exp (-Y * t) := fun t => by rw [heta, ← Real.exp_mul]
    have e2 : Real.exp (-Y * s) * Real.exp (s / 2 * Y + B4) = Real.exp B4 * Real.exp (-Y * (s / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e1, ← mul_assoc, e2, mul_assoc]
  -- the block length
  have Kbd : ((pI m d1 K₁ c₀ C' Cres B i).K : ℝ) ≤ Cq * (1 + X + P) ^ ((E + 1) * c5) := by
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 1 + X + P := ⟨_, rfl⟩
    have Z1 : 1 ≤ Z := by linarith
    have g1 : 1 + i.y ≤ (1 + A) * Z ^ (E + 1) := by
      have a1 : X ^ E ≤ Z ^ (E + 1) := (pow_le_pow_left₀ hX0 (by linarith) E).trans (pow_le_pow_right₀ Z1 (Nat.le_succ E))
      have a2 : Z ≤ Z ^ (E + 1) := le_self_pow₀ Z1 (Nat.succ_ne_zero E)
      have a3 : x ≤ A * Z ^ (E + 1) := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left (TX.trans a1) A0
      have a4 : (1 + A) * Z ^ (E + 1) = Z ^ (E + 1) + A * Z ^ (E + 1) := by ring
      rw [hy, a4]
      linarith
    have g2 := pow_le_pow_left₀ (by linarith [i.y0]) g1 c5
    have g3 : (c5 : ℝ) * ((1 + A) * Z ^ (E + 1)) ^ c5 = k5 * Z ^ ((E + 1) * c5) := by
      rw [hk5, mul_pow, ← pow_mul, mul_assoc]
    have g4 := (h5 i).trans (mul_le_mul_of_nonneg_left g2 (Nat.cast_nonneg _))
    rw [g3] at g4
    rw [← hZ]
    exact g4.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _))
  -- the strong energy factor
  have Gbd : G0 m d1 K₁ c₀ C' Cres B i ≤ Real.exp (Cq * (1 + Real.log (2 * X)) ^ c6) := by
    refine ((h6 i).trans (ov_log i.l0 hl c6)).trans (Real.exp_le_exp.2 ?_)
    rw [← hk6]
    refine mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ?_ _)
    have g1 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    linarith
  -- the total bound
  obtain ⟨CN, hCN⟩ : ∃ CN, CN = localFormConstant (1 / 6) C0 q N := ⟨_, rfl⟩
  rw [← hCN] at hN ⊢
  have htot := sum_le m d1 K₁ c₀ C' Cres C0 B hC0 ng i q Cq₀ CN η0 η1 hs ex1 ex2
  rw [near_real m d1 K₁ c₀ C' Cres B i q hCq₀ hN, ← hk7, hiP] at htot
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (1 + CN.toReal) * (P : ℝ) ^ (-(1 / 2) : ℝ) * G0 m d1 K₁ c₀ C' Cres B i *
      (((pI m d1 K₁ c₀ C' Cres B i).K : ℝ) + 2) ^ (11 * (q - 2)) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) (Real.rpow_nonneg (by linarith) _))
      (G00 m d1 K₁ c₀ C' Cres B i)) (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)
  rw [← hW] at htot
  have hh0 : 0 ≤ η ^ s * HH m d1 K₁ c₀ C' Cres C0 B g i := by
    refine mul_nonneg (Real.rpow_nonneg η0.le _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (R10 m d1 K₁ c₀ C' Cres C0 B hC0 ng i)) zero_le_one) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have V0 : 0 ≤ η ^ (s / 2) * (P : ℝ) ^ c4 := mul_nonneg (Real.rpow_nonneg η0.le _) (pow_nonneg (by linarith) _)
  have hfin : η ^ s * HH m d1 K₁ c₀ C' Cres C0 B g i + k7 * W ≤ Cq * (η ^ (s / 2) * (P : ℝ) ^ c4 + W) + Cq * Real.exp (-X) := by
    have g1 : Real.exp B4 * (η ^ (s / 2) * (P : ℝ) ^ c4) ≤ Cq * (η ^ (s / 2) * (P : ℝ) ^ c4) := mul_le_mul_of_nonneg_right (by linarith) V0
    have g2 : k7 * W ≤ Cq * W := mul_le_mul_of_nonneg_right (by linarith) W0
    have g3 := mul_nonneg Cq0 (Real.exp_pos (-X)).le
    rw [mul_add]
    linarith
  rw [← ENNReal.ofReal_add hh0 (mul_nonneg k70 W0)] at htot
  have htot' := htot.trans (ENNReal.ofReal_le_ofReal hfin)
  have hκ : κ m K₁ c₀ i ≤ qp (max c₀ cκ) i.y := (hcκ i).trans (qp_mono (le_max_right _ _) i.y0)
  rw [hg, hCN] at htot'
  have hok := nd_ok m d1 K₁ c₀ C' Cres C0 B hr hC0 (c0 := 1 / 6) hB (Kx := max Kx₀ (3 + Kh)) (le_max_right _ _) n₄ n₃ h₄ h₃ i hmo hκ η0 htot'
  have hinp := nd_inp m d1 K₁ c₀ C' Cres C0 B (fun i => g₄ i + 4 * g₃ i) q Cq₀ (localFormConstant (1 / 6) C0 q N) η i
  rw [hiP] at hinp
  rw [hiK, hiP] at hok
  refine ⟨nd m d1 K₁ c₀ C' Cres C0 B (fun i => g₄ i + 4 * g₃ i) q Cq₀ (localFormConstant (1 / 6) C0 q N) η i, G0 m d1 K₁ c₀ C' Cres B i, G00 m d1 K₁ c₀ C' Cres B i,
    Gbd, ?_, ?_⟩
  · rw [hinp]
    exact Kbd
  · rw [hinp, Nat.cast_ofNat, ← hW]
    exact hok

/-- **The estimate of Section 10.2 on retained cells**, from the two classical theorems cited in the proof of Lemma 7.1. -/
theorem retained_bound (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) : RetainedBound :=
  retained_of_num hscalar hextrap num_goal

/-- **Theorem 1.1** from Theorem 4.7 and the two classical theorems cited in the proof of Lemma 7.1; no obligation of the paper itself is left. -/
theorem theorem_1_1_classical (hLSS : LengSahSawhney) (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) : TrilinearHilbertBound :=
  theorem_1_1_of_num hLSS hscalar hextrap num_goal

end

end TrilinearHilbert.Manuscript.Sec10

/-!
# Proposition 2.3 and Theorem 2.2 (pp. 4-5)

The two intermediate results of Section 2, proved in Section 10.4.  Like Theorem 1.1 they are stated under the one hypothesis
`LengSahSawhney` (Theorem 4.7).  The paper fixes the admissibility constants `c₀ > 0` and `C₀ ≥ 1` of the kernels; here they
have the values `1/6` and `kernelRegularityConstant` of the kernels which occur in the decomposition of the transform.

* `base_expansion`: the base expansion of Section 10.4.
* **`proposition_2_3`**: the normalized absorption estimate.
* **`theorem_2_2`**: the constants `C_N(q)` are bounded independently of `N`, for some `q ∈ (2,3)`.
-/

namespace TrilinearHilbert.Manuscript

/-- The base expansion, from Theorem 4.7. -/
theorem base_expansion (hLSS : LengSahSawhney) : ∃ q A c θ B K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧ 0 < θ ∧ 0 < B ∧
    BaseExpansionEstimate (1 / 6) Native.kernelRegularityConstant q A c θ B K :=
  Sec10.remaining_of_active (Sec10.active_of_retained (Sec10.retained_bound Classic.scalar_input Classic.rdf_input)) hLSS

/-- **Proposition 2.3 (normalized absorption estimate).** -/
theorem proposition_2_3 (hLSS : LengSahSawhney) : NormalizedAbsorption (1 / 6) Native.kernelRegularityConstant := by
  obtain ⟨q, A, c, θ, B, K, hq, hq3, hA, hc, hθ, hB, hexp⟩ := base_expansion hLSS
  exact normalized_of_expansion _ _ q A c θ B K (by norm_num) hq hq3 hA hc hθ hB hexp

/-- **Theorem 2.2 (uniform local estimate).** -/
theorem theorem_2_2 (hLSS : LengSahSawhney) : UniformLocalEstimate (1 / 6) Native.kernelRegularityConstant :=
  Native.outer_uniform_of_normalized _ _ (by norm_num) (proposition_2_3 hLSS)

end TrilinearHilbert.Manuscript
