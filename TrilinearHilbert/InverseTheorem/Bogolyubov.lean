/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib

/-!
# Theorem 4.7, step 1: the Bogolyubov theorem with quasipolynomial bounds

## Contents

1. Bounds polynomial in the logarithm
2. Chang's theorem
3. Almost periodicity and the Bogolyubov theorem of Sanders
4. Bohr sets in `ℤ/N`
-/

/-!
# Theorem 4.7: bounds polynomial in the logarithm

The proof of Theorem 4.7 passes through many constants.  All of them have the form `C n^C` or `e^{-C n^C}` with `δ ≥ e^{-n}`.

* `pl C n = C n^C` and `ex C n = e^{-C n^C}`, with the rules for sums, products and compositions.
-/

namespace TrilinearHilbert.InverseU3

/-- The bound `C n^C`. -/
def pl (C n : ℕ) : ℕ := C * n ^ C

theorem pl_mono {C D n m : ℕ} (h : C ≤ D) (hn : 1 ≤ n) (hm : n ≤ m) : pl C n ≤ pl D m :=
  Nat.mul_le_mul h ((Nat.pow_le_pow_right hn h).trans (Nat.pow_le_pow_left hm D))

theorem pl_pos {C n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) : 1 ≤ pl C n := Nat.mul_pos hC (Nat.pow_pos hn)

theorem le_pl {C n : ℕ} (hn : 1 ≤ n) : C ≤ pl C n := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)

theorem mul_le_pl {C n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) : C * n ≤ pl C n :=
  Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hn hC)

theorem self_le_pl {C n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) : n ≤ pl C n := le_trans (Nat.le_mul_of_pos_left _ hC) (mul_le_pl hC hn)

theorem pl_add (C D : ℕ) {n : ℕ} (hn : 1 ≤ n) : pl C n + pl D n ≤ pl (C + D) n := by
  have h1 : pl C n ≤ C * n ^ (C + D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
  have h2 : pl D n ≤ D * n ^ (C + D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
  unfold pl at *
  rw [add_mul]
  omega

theorem pl_mul (C D : ℕ) {n : ℕ} (hn : 1 ≤ n) : pl C n * pl D n ≤ pl (C * D + C + D) n := by
  unfold pl
  calc C * n ^ C * (D * n ^ D) = (C * D) * n ^ (C + D) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn (by nlinarith [Nat.zero_le (C * D)]))

theorem pl_comp (C D : ℕ) {n : ℕ} (hn : 1 ≤ n) : pl C (pl D n) ≤ pl (C * D ^ C + D * C) n := by
  unfold pl
  calc C * (D * n ^ D) ^ C = C * D ^ C * n ^ (D * C) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn (by omega))

/-- `e^{-C n^C}`. -/
noncomputable def ex (C n : ℕ) : ℝ := Real.exp (-(pl C n : ℕ))

theorem ex_pos (C n : ℕ) : 0 < ex C n := Real.exp_pos _

theorem ex_le_one (C n : ℕ) : ex C n ≤ 1 := Real.exp_le_one_iff.2 (by simp)

theorem ex_anti {C D n m : ℕ} (h : pl C n ≤ pl D m) : ex D m ≤ ex C n :=
  Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast h))

theorem ex_mono {C D n : ℕ} (hn : 1 ≤ n) (h : C ≤ D) : ex D n ≤ ex C n := ex_anti (pl_mono h hn le_rfl)

theorem ex_mul (C D : ℕ) {n : ℕ} (hn : 1 ≤ n) : ex (C + D) n ≤ ex C n * ex D n := by
  unfold ex
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : ((pl C n + pl D n : ℕ) : ℝ) ≤ pl (C + D) n := by exact_mod_cast pl_add C D hn
  push_cast at this
  linarith

theorem ex_const {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, 1 ≤ C ∧ ∀ n, 1 ≤ n → ex C n ≤ c := by
  obtain ⟨C, hC⟩ := exists_nat_ge (-Real.log c)
  refine ⟨C + 1, by omega, fun n hn => ?_⟩
  unfold ex
  rw [← Real.log_le_log_iff (Real.exp_pos _) hc, Real.log_exp]
  have : ((C + 1 : ℕ) : ℝ) ≤ pl (C + 1) n := by exact_mod_cast le_pl hn
  push_cast at this
  linarith

theorem ex_pow (C k : ℕ) {n : ℕ} (hn : 1 ≤ n) : ex (C * (k + 1)) n ≤ ex C n ^ k := by
  unfold ex
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have : k * pl C n ≤ pl (C * (k + 1)) n := by
    unfold pl
    calc k * (C * n ^ C) = (C * k) * n ^ C := by ring
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right hn (by nlinarith))
  have h : ((k * pl C n : ℕ) : ℝ) ≤ pl (C * (k + 1)) n := by exact_mod_cast this
  push_cast at h
  linarith

theorem ex_comp (C D : ℕ) {n : ℕ} (hn : 1 ≤ n) : ex (C * D ^ C + D * C) n ≤ ex C (pl D n) := ex_anti (pl_comp C D hn)

/-- `1/(C n^C)` is at least some `e^{-D n^D}`. -/
theorem ex_le_inv (C : ℕ) {n : ℕ} : ex C n * pl C n ≤ 1 := by
  unfold ex
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  linarith [Real.add_one_le_exp ((pl C n : ℕ) : ℝ)]

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: Chang's theorem

* **`chang`** — for a set `T` of density at least `e^{-n}` there are at most `8n` characters such that every character at which the Fourier transform of `T` is
  at least half of its maximum is controlled by them.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `∑_{t ∈ T} ψ(t)`. -/
noncomputable def cs (T : Finset G) (ψ : AddChar G ℂ) : ℂ := ∑ t ∈ T, ψ t

theorem exp_le_cosh_add {u s : ℝ} (hu : |u| ≤ 1) : Real.exp (s * u) ≤ Real.cosh s + u * Real.sinh s := by
  have h := abs_le.1 hu
  have hc := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s)) (show 0 ≤ (1 + u) / 2 by linarith) (show 0 ≤ (1 - u) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  have e : (1 + u) / 2 * s + (1 - u) / 2 * -s = s * u := by ring
  rw [e] at hc
  refine hc.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- A unit `c` with `c z = |z|`. -/
theorem exists_unit (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).re = ‖z‖ := by
  rcases eq_or_ne z 0 with h | h
  · exact ⟨1, by simp, by simp [h]⟩
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    refine ⟨conj z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    · have : conj z / ‖z‖ * z = ((‖z‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hz, mul_one]
      rw [this, Complex.ofReal_re]

/-- **Chang's bound** for a dissociated part of the large spectrum. -/
theorem chang_dissociated {T : Finset G} {n : ℝ} (hT : Real.exp (-n) * Fintype.card G ≤ T.card) (hT0 : T.Nonempty) (S : Finset (AddChar G ℂ))
    (hS : AddDissociated (S : Set (AddChar G ℂ))) (hs : ∀ ψ ∈ S, (T.card : ℝ) / 2 ≤ ‖cs T ψ‖) : (S.card : ℝ) ≤ 8 * n := by
  classical
  choose c hc1 hc2 using fun ψ : AddChar G ℂ => exists_unit (cs T ψ)
  obtain ⟨X, hX⟩ : ∃ X : G → ℝ, X = fun x => ∑ ψ ∈ S, (c ψ * ψ x).re := ⟨_, rfl⟩
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT0.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : (S.card : ℝ) * (T.card / 2) ≤ ∑ t ∈ T, X t := by
    rw [hX, sum_comm]
    calc (S.card : ℝ) * (T.card / 2) = ∑ ψ ∈ S, (T.card : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ S, ∑ t ∈ T, (c ψ * ψ t).re := sum_le_sum fun ψ hψ => by
          rw [← Complex.re_sum, ← mul_sum]
          exact (hs ψ hψ).trans (hc2 ψ).ge
  -- the exponential moment
  have h2 : ∑ x, Real.exp (1 / 2 * X x) ≤ Fintype.card G * Real.exp (S.card / 8) := by
    have hr := AddDissociated.randomisation (G := G) (fun ψ => if ψ ∈ S then Real.cosh (1 / 2) else 1)
      (fun ψ => if ψ ∈ S then (Real.sinh (1 / 2) : ℂ) * c ψ else 0) (hS.subset fun ψ hψ => by
        by_contra h
        exact hψ (if_neg h))
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff hGpos.ne'] at hr
    have h3 : ∀ x, Real.exp (1 / 2 * X x) ≤ ∏ ψ : AddChar G ℂ, ((if ψ ∈ S then Real.cosh (1 / 2) else 1) +
        ((if ψ ∈ S then (Real.sinh (1 / 2) : ℂ) * c ψ else 0) * ψ x).re) := fun x => by
      have h4 : ∀ ψ : AddChar G ℂ, ((if ψ ∈ S then Real.cosh (1 / 2) else 1) + ((if ψ ∈ S then (Real.sinh (1 / 2) : ℂ) * c ψ else 0) * ψ x).re) =
          if ψ ∈ S then Real.cosh (1 / 2) + (c ψ * ψ x).re * Real.sinh (1 / 2) else 1 := fun ψ => by
        split_ifs
        · rw [mul_assoc, Complex.re_ofReal_mul, mul_comm (Real.sinh _)]
        · simp
      rw [prod_congr rfl fun ψ _ => h4 ψ, Finset.prod_ite_mem, univ_inter, hX]
      dsimp only
      rw [mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun ψ _ => exp_le_cosh_add ?_
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hc1, AddChar.norm_apply, one_mul]
    refine (sum_le_sum fun x _ => h3 x).trans ?_
    rw [hr, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hGpos.le
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
    calc Real.cosh (1 / 2) ^ S.card ≤ (Real.exp ((1 / 2) ^ 2 / 2)) ^ S.card :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- convexity on `T`
  have h5 : (T.card : ℝ) * Real.exp (S.card / 4) ≤ ∑ x, Real.exp (1 / 2 * X x) := by
    have h6 : ∀ x, Real.exp (S.card / 4) * (1 + (1 / 2 * X x - S.card / 4)) ≤ Real.exp (1 / 2 * X x) := fun x => by
      have e : Real.exp (1 / 2 * X x) = Real.exp (S.card / 4) * Real.exp (1 / 2 * X x - S.card / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (1 / 2 * X x - S.card / 4)]
    calc (T.card : ℝ) * Real.exp (S.card / 4) ≤ ∑ x ∈ T, Real.exp (S.card / 4) * (1 + (1 / 2 * X x - S.card / 4)) := by
          rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          nlinarith
      _ ≤ ∑ x ∈ T, Real.exp (1 / 2 * X x) := sum_le_sum fun x _ => h6 x
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have h7 : Real.exp (-n) * Real.exp (S.card / 4) ≤ Real.exp (S.card / 8) := by
    have h8 := (mul_le_mul_of_nonneg_right hT (Real.exp_pos ((S.card : ℝ) / 4)).le).trans (h5.trans h2)
    refine le_of_mul_le_mul_left ?_ hGpos
    calc _ = Real.exp (-n) * Fintype.card G * Real.exp (S.card / 4) := by ring
      _ ≤ _ := h8
  rw [← Real.exp_add, Real.exp_le_exp] at h7
  linarith

/-- The characters in the span move a point by at most the sum of the movements. -/
theorem span_near {S : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ} (h : ψ ∈ addSpan S) (y : G) : ‖ψ y - 1‖ ≤ ∑ χ ∈ S, ‖χ y - 1‖ := by
  classical
  obtain ⟨ε, hε, rfl⟩ := mem_addSpan.1 h
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, AddChar.add_apply]
    have h1 := ih (mem_addSpan.2 ⟨ε, hε, rfl⟩)
    have h2 : ‖(ε a • a) y - 1‖ ≤ ‖a y - 1‖ := by
      rcases hε a with h | h | h
      · rw [h, neg_one_zsmul, AddChar.neg_apply, AddChar.map_neg_eq_conj, show conj (a y) - 1 = conj (a y - 1) by rw [map_sub, map_one],
          RCLike.norm_conj]
      · rw [h, zero_zsmul, AddChar.zero_apply, sub_self, norm_zero]; exact norm_nonneg _
      · rw [h, one_zsmul]
    calc _ = ‖(ε a • a) y * ((∑ x ∈ s, ε x • x) y - 1) + ((ε a • a) y - 1)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
          rw [norm_mul, AddChar.norm_apply, one_mul, add_comm]
          exact add_le_add h2 h1

/-- **Chang's theorem.** -/
theorem chang {T : Finset G} {n : ℕ} (hT : Real.exp (-n) * Fintype.card G ≤ T.card) (hT0 : T.Nonempty) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 8 * n ∧ ∀ ψ : AddChar G ℂ, (T.card : ℝ) / 2 ≤ ‖cs T ψ‖ → ∀ y, ‖ψ y - 1‖ ≤ ∑ χ ∈ S, ‖χ y - 1‖ := by
  classical
  obtain ⟨S, -, h1, h2⟩ := exists_subset_addSpan_card_le_of_forall_addDissociated (s := univ.filter fun ψ : AddChar G ℂ => (T.card : ℝ) / 2 ≤ ‖cs T ψ‖)
    (d := 8 * n) fun s' hs' hd => by
      have := chang_dissociated hT hT0 s' hd fun ψ hψ => (mem_filter.1 (hs' hψ)).2
      exact_mod_cast this
  exact ⟨S, h1, fun ψ hψ y => span_near (h2 (mem_filter.2 ⟨mem_univ _, hψ⟩)) y⟩

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: almost periodicity and the Bogolyubov theorem of Sanders

* **`croot_sisask`** — the almost periodicity theorem of Croot and Sisask, by a random choice of `m` points and Hoeffding's inequality.
* **`bogolyubov_num`** — `2A - 2A` contains a Bohr set whose rank is polynomial in the logarithm of the density (Sanders), with explicit numbers.  The proof
  applies `croot_sisask` to the indicator of `A + A`, takes `k` averages over the set of almost periods, and uses `chang` for its large spectrum.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Large deviations -/

/-- The mean of `f` over `A` moved by `x`. -/
noncomputable def mn (A : Finset G) (f : G → ℝ) (x : G) : ℝ := (∑ a ∈ A, f (x + a)) / A.card

/-- The mean of `f` over the points of a tuple. -/
noncomputable def av {m : ℕ} (d : Fin m → G) (f : G → ℝ) (x : G) : ℝ := (∑ i, f (x + d i)) / m

theorem mgf {A : Finset G} (hA : A.Nonempty) {u : G → ℝ} (hu : ∀ a, |u a| ≤ 1) (h0 : ∑ a ∈ A, u a = 0) (s : ℝ) :
    ∑ a ∈ A, Real.exp (s * u a) ≤ A.card * Real.exp (s ^ 2 / 2) := by
  calc _ ≤ ∑ a ∈ A, (Real.cosh s + u a * Real.sinh s) := sum_le_sum fun a _ => exp_le_cosh_add (hu a)
    _ = A.card * Real.cosh s := by rw [sum_add_distrib, ← sum_mul, h0, zero_mul, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq s) (Nat.cast_nonneg _)

theorem tail {A : Finset G} (hA : A.Nonempty) {u : G → ℝ} (hu : ∀ a, |u a| ≤ 1) (h0 : ∑ a ∈ A, u a = 0) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    (((Fintype.piFinset fun _ : Fin m => A).filter fun d => ε * m ≤ ∑ i, u (d i)).card : ℝ) ≤ Real.exp (-(ε ^ 2 * m / 2)) * (A.card : ℝ) ^ m := by
  have h1 : ∑ d ∈ Fintype.piFinset fun _ : Fin m => A, Real.exp (ε * ∑ i, u (d i)) ≤ ((A.card : ℝ) * Real.exp (ε ^ 2 / 2)) ^ m := by
    have : ∀ d : Fin m → G, Real.exp (ε * ∑ i, u (d i)) = ∏ i, Real.exp (ε * u (d i)) := fun d => by rw [mul_sum, Real.exp_sum]
    rw [sum_congr rfl fun d _ => this d, ← Finset.prod_univ_sum (fun _ : Fin m => A) fun _ a => Real.exp (ε * u a), prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (mgf hA hu h0 ε) _
  have h2 : (((Fintype.piFinset fun _ : Fin m => A).filter fun d => ε * m ≤ ∑ i, u (d i)).card : ℝ) * Real.exp (ε * (ε * m)) ≤
      ∑ d ∈ Fintype.piFinset fun _ : Fin m => A, Real.exp (ε * ∑ i, u (d i)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun d hd => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hd).2 hε)
  have h3 := h2.trans h1
  rw [mul_pow, ← Real.exp_nat_mul] at h3
  refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) (Real.exp_pos (ε * (ε * m)))
  rw [mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  ring

theorem tail_abs {A : Finset G} (hA : A.Nonempty) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) (x : G) :
    (((Fintype.piFinset fun _ : Fin m => A).filter fun d => ε ≤ |av d f x - mn A f x|).card : ℝ) ≤ 2 * Real.exp (-(ε ^ 2 * m / 2)) * (A.card : ℝ) ^ m := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hg : 0 ≤ mn A f x ∧ mn A f x ≤ 1 := ⟨div_nonneg (sum_nonneg fun _ _ => (hf _).1) hA0.le, by
    unfold mn
    rw [div_le_one hA0]
    calc _ ≤ ∑ a ∈ A, (1 : ℝ) := sum_le_sum fun _ _ => (hf _).2
      _ = _ := by simp⟩
  have hs : ∑ a ∈ A, (f (x + a) - mn A f x) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold mn
    rw [mul_div_cancel₀ _ hA0.ne', sub_self]
  have hb : ∀ a, |f (x + a) - mn A f x| ≤ 1 := fun a => abs_le.2 ⟨by linarith [(hf (x + a)).1], by linarith [(hf (x + a)).2]⟩
  have t1 := tail hA hb hs hε.le m
  have t2 := tail hA (u := fun a => -(f (x + a) - mn A f x)) (fun a => by rw [abs_neg]; exact hb a) (by rw [sum_neg_distrib, hs, neg_zero]) hε.le m
  have hav : ∀ d : Fin m → G, ∑ i, (f (x + d i) - mn A f x) = m * (av d f x - mn A f x) := fun d => by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    unfold av
    rw [mul_div_cancel₀ _ hm0.ne']
  calc _ ≤ ((((Fintype.piFinset fun _ : Fin m => A).filter fun d => ε * m ≤ ∑ i, (f (x + d i) - mn A f x)) ∪
        ((Fintype.piFinset fun _ : Fin m => A).filter fun d => ε * m ≤ ∑ i, -(f (x + d i) - mn A f x))).card : ℝ) := by
        refine Nat.cast_le.2 (card_le_card fun d hd => ?_)
        obtain ⟨h1, h2⟩ := mem_filter.1 hd
        rw [mem_union, mem_filter, mem_filter, sum_neg_distrib, hav]
        rcases le_abs.1 h2 with h | h
        · exact Or.inl ⟨h1, by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h hm0.le⟩
        · refine Or.inr ⟨h1, ?_⟩
          rw [mul_comm, ← mul_neg]
          exact mul_le_mul_of_nonneg_left h hm0.le
    _ ≤ _ := by
        refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
        push_cast
        linarith

/-! ### Almost periods -/

/-- **Croot–Sisask**: a large set of almost periods of the function `x ↦ mn A f x`. -/
theorem croot_sisask {A : Finset G} (hA : A.Nonempty) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    ∃ (T : Finset G) (q : G → ℝ), ((A.card : ℝ) / Fintype.card G) ^ m / 2 * Fintype.card G ≤ T.card ∧
      ∀ t ∈ T, ((univ.filter fun x => ε ≤ |mn A f (x + t) - q x|).card : ℝ) ≤ 4 * Real.exp (-(ε ^ 2 * m / 2)) * Fintype.card G := by
  classical
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.exp (-(ε ^ 2 * m / 2)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ Real.exp_pos _
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin m → G), P = Fintype.piFinset fun _ => A := ⟨_, rfl⟩
  have hPc : (P.card : ℝ) = (A.card : ℝ) ^ m := by rw [hP, Fintype.card_piFinset_const]; push_cast; rfl
  obtain ⟨bad, hbad⟩ : ∃ bad : (Fin m → G) → Finset G, bad = fun d => univ.filter fun x => ε ≤ |av d f x - mn A f x| := ⟨_, rfl⟩
  have h1 : ∑ d ∈ P, ((bad d).card : ℝ) ≤ 2 * β * (A.card : ℝ) ^ m * Fintype.card G := by
    have : ∀ d, ((bad d).card : ℝ) = ∑ x, if ε ≤ |av d f x - mn A f x| then (1 : ℝ) else 0 := fun d => by rw [hbad]; simp
    rw [sum_congr rfl fun d _ => this d, sum_comm]
    calc _ ≤ ∑ x : G, 2 * β * (A.card : ℝ) ^ m := sum_le_sum fun x _ => by
          have h := tail_abs hA hf hε hm x
          rw [← hP, ← hβ] at h
          refine le_trans (le_of_eq ?_) h
          rw [card_filter]
          push_cast
          rfl
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  obtain ⟨D, hD⟩ : ∃ D, D = P.filter fun d => ((bad d).card : ℝ) ≤ 4 * β * Fintype.card G := ⟨_, rfl⟩
  have h2 : (A.card : ℝ) ^ m / 2 ≤ D.card := by
    have h3 : ((P.filter fun d => ¬ ((bad d).card : ℝ) ≤ 4 * β * Fintype.card G).card : ℝ) * (4 * β * Fintype.card G) ≤ 2 * β * (A.card : ℝ) ^ m * Fintype.card G := by
      refine le_trans ?_ h1
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun d hd => (not_le.1 (mem_filter.1 hd).2).le).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
    have h4 : (D.card : ℝ) + ((P.filter fun d => ¬ ((bad d).card : ℝ) ≤ 4 * β * Fintype.card G).card : ℝ) = (A.card : ℝ) ^ m := by
      rw [hD, ← hPc]
      exact_mod_cast card_filter_add_card_filter_not (s := P) fun d => ((bad d).card : ℝ) ≤ 4 * β * Fintype.card G
    have h5 : ((P.filter fun d => ¬ ((bad d).card : ℝ) ≤ 4 * β * Fintype.card G).card : ℝ) ≤ (A.card : ℝ) ^ m / 2 := by
      refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) (show 0 < 4 * β * (Fintype.card G : ℝ) by positivity)
      ring
    linarith
  -- a popular translate
  have h6 : ∑ c : Fin m → G, ((univ.filter fun t : G => (fun i => c i - t) ∈ D).card : ℝ) = D.card * Fintype.card G := by
    have : ∀ c : Fin m → G, ((univ.filter fun t : G => (fun i => c i - t) ∈ D).card : ℝ) = ∑ t : G, if (fun i => c i - t) ∈ D then (1 : ℝ) else 0 := fun c => by simp
    rw [sum_congr rfl fun c _ => this c, sum_comm]
    have h7 : ∀ t : G, (∑ c : Fin m → G, if (fun i => c i - t) ∈ D then (1 : ℝ) else 0) = D.card := fun t => by
      rw [Fintype.sum_equiv (Equiv.subRight (fun _ : Fin m => t)) (fun c : Fin m → G => if (fun i => c i - t) ∈ D then (1 : ℝ) else 0)
        (fun c => if c ∈ D then (1 : ℝ) else 0) fun c => rfl]
      simp
    rw [sum_congr rfl fun t _ => h7 t, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (Fin m → G)), (D.card : ℝ) * Fintype.card G / (Fintype.card G : ℝ) ^ m ≤
      ((univ.filter fun t : G => (fun i => c i - t) ∈ D).card : ℝ) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [h6, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hG0.ne')]
  refine ⟨univ.filter fun t : G => (fun i => c i - t) ∈ D, fun x => av c f x, le_trans ?_ hc, fun t ht => ?_⟩
  · calc _ = (A.card : ℝ) ^ m / 2 * (Fintype.card G / (Fintype.card G : ℝ) ^ m) := by rw [div_pow]; ring
      _ ≤ D.card * (Fintype.card G / (Fintype.card G : ℝ) ^ m) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · have ht := (mem_filter.1 ht).2
    rw [hD, mem_filter] at ht
    refine le_trans (Nat.cast_le.2 ?_) (ht.2.trans (le_of_eq (by rw [hβ])))
    refine card_le_card_of_injOn (fun x => x + t) (fun x hx => ?_) fun x _ y _ h => add_right_cancel h
    rw [mem_coe, mem_filter] at hx
    rw [hbad, mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have e : av (fun i => c i - t) f (x + t) = av c f x := by
      unfold av
      congr 1
      refine sum_congr rfl fun i _ => ?_
      show f (x + t + (c i - t)) = f (x + c i)
      rw [show x + t + (c i - t) = x + c i by abel]
    rw [e, abs_sub_comm]
    exact hx.2

/-! ### Averaging over differences of almost periods -/

/-- The mean of `F` over the translates by `t - t'`. -/
noncomputable def dm (T : Finset G) (F : G → ℂ) (y : G) : ℂ := (∑ t ∈ T, ∑ t' ∈ T, F (y + (t - t'))) / (T.card : ℂ) ^ 2

theorem dm_sub_le {T : Finset G} (hT : T.Nonempty) {F H : G → ℂ} {η : ℝ} (h : ∀ y, ‖F y - H y‖ ≤ η) (y : G) : ‖dm T F y - dm T H y‖ ≤ η := by
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  unfold dm
  rw [← sub_div, ← sum_sub_distrib, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ t ∈ T, ∑ t' ∈ T, η := (norm_sum_le _ _).trans (sum_le_sum fun t _ => by
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum fun t' _ => h _))
    _ = _ := by simp; ring

theorem dm_char {T : Finset G} (hT : T.Nonempty) (c : AddChar G ℂ → ℂ) (y : G) :
    dm T (fun y => ∑ ψ, c ψ * ψ y) y = ∑ ψ, (c ψ * ((‖cs T ψ‖ / T.card : ℝ) : ℂ) ^ 2) * ψ y := by
  have hT0 : (T.card : ℂ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  unfold dm
  rw [div_eq_iff (pow_ne_zero _ hT0), sum_mul]
  have h1 : ∀ ψ : AddChar G ℂ, ∑ t ∈ T, ∑ t' ∈ T, ψ (t - t') = (‖cs T ψ‖ : ℂ) ^ 2 := fun ψ => by
    rw [← Complex.mul_conj', cs, map_sum, sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  calc _ = ∑ ψ, ∑ t ∈ T, ∑ t' ∈ T, c ψ * ψ (y + (t - t')) := by
        rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    _ = _ := sum_congr rfl fun ψ _ => by
        have : ∀ t t', c ψ * ψ (y + (t - t')) = c ψ * ψ y * ψ (t - t') := fun t t' => by rw [AddChar.map_add_eq_mul]; ring
        simp only [this, ← mul_sum]
        rw [h1]
        push_cast
        field_simp

theorem dm_iter_char {T : Finset G} (hT : T.Nonempty) (c : AddChar G ℂ → ℂ) (k : ℕ) :
    (dm T)^[k] (fun y => ∑ ψ, c ψ * ψ y) = fun y => ∑ ψ, (c ψ * ((‖cs T ψ‖ / T.card : ℝ) : ℂ) ^ (2 * k)) * ψ y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y
    rw [dm_char hT]
    refine sum_congr rfl fun ψ _ => ?_
    rw [mul_assoc (c ψ), ← pow_add, Nat.mul_succ]

theorem dm_iter_near {T : Finset G} (hT : T.Nonempty) {F : G → ℂ} {η : ℝ} (h : ∀ y, ‖dm T F y - F y‖ ≤ η) (k : ℕ) (y : G) :
    ‖(dm T)^[k] F y - F y‖ ≤ k * η := by
  have h1 : ∀ k y, ‖(dm T)^[k + 1] F y - (dm T)^[k] F y‖ ≤ η := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (dm T) k]
      rw [Function.iterate_succ_apply'] at ih
      exact dm_sub_le hT (fun y => by simpa [Function.iterate_succ_apply'] using ih y) y
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ ‖(dm T)^[k + 1] F y - (dm T)^[k] F y‖ + ‖(dm T)^[k] F y - F y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + k * η := add_le_add (h1 k y) ih
      _ = _ := by push_cast; ring

/-! ### The function which detects `2A - 2A` -/

/-- The indicator of a set, with real values. -/
noncomputable def ind (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

theorem ind_le (S : Finset G) (x : G) : 0 ≤ ind S x ∧ ind S x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

/-- `F(y)` is the share of the pairs `(a, a')` of `A²` with `a + y + a' ∈ S`. -/
noncomputable def det (A S : Finset G) (y : G) : ℝ := (∑ a ∈ A, mn A (ind S) (a + y)) / A.card

theorem det_zero {A : Finset G} (hA : A.Nonempty) : det A (univ.filter fun x => ∃ a ∈ A, ∃ b ∈ A, x = a + b) 0 = 1 := by
  have hA0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  unfold det mn
  have : ∀ a ∈ A, (∑ b ∈ A, ind (univ.filter fun x => ∃ a ∈ A, ∃ b ∈ A, x = a + b) (a + 0 + b)) / (A.card : ℝ) = 1 := fun a ha => by
    rw [sum_congr rfl fun b hb => show ind _ (a + 0 + b) = 1 from if_pos (mem_filter.2 ⟨mem_univ _, a, ha, b, hb, by rw [add_zero]⟩)]
    rw [sum_const, nsmul_eq_mul, mul_one, div_self hA0]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, div_self hA0]

theorem det_pos {A : Finset G} {y : G} (h : 0 < det A (univ.filter fun x => ∃ a ∈ A, ∃ b ∈ A, x = a + b) y) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, y = a + b - c - d := by
  by_contra hne
  refine absurd h (not_lt.2 (le_of_eq ?_))
  unfold det mn
  rw [sum_eq_zero, zero_div]
  intro c hc
  rw [sum_eq_zero, zero_div]
  intro d hd
  refine if_neg fun h1 => hne ?_
  obtain ⟨-, a, ha, b, hb, h2⟩ := mem_filter.1 h1
  refine ⟨a, ha, b, hb, c, hc, d, hd, ?_⟩
  rw [← h2]
  abel

theorem parseval (A : Finset G) : ∑ ψ : AddChar G ℂ, ‖cs A ψ‖ ^ 2 = Fintype.card G * A.card := by
  have h1 : ((∑ ψ : AddChar G ℂ, ‖cs A ψ‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card G * A.card : ℝ) : ℂ) := by
    push_cast
    calc _ = ∑ ψ : AddChar G ℂ, ∑ t ∈ A, ∑ t' ∈ A, ψ (t - t') := sum_congr rfl fun ψ _ => by
          rw [← Complex.mul_conj', cs, map_sum, sum_mul_sum]
          refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      _ = ∑ t ∈ A, ∑ t' ∈ A, ∑ ψ : AddChar G ℂ, ψ (t - t') := by
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_comm
      _ = ∑ t ∈ A, (Fintype.card G : ℂ) := sum_congr rfl fun t ht => by
          rw [sum_congr rfl fun t' _ => AddChar.sum_apply_eq_ite (t - t'), sum_eq_single t]
          · rw [if_pos (sub_self t)]
          · intro b _ hb
            rw [if_neg (sub_ne_zero.2 (Ne.symm hb))]
          · exact fun h => absurd ht h
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h1

theorem det_fourier {A : Finset G} (hA : A.Nonempty) (S : Finset G) : ∃ c : AddChar G ℂ → ℂ, (∀ y, (det A S y : ℂ) = ∑ ψ, c ψ * ψ y) ∧
    ∑ ψ, ‖c ψ‖ ≤ Fintype.card G / A.card := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hG1 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG0.ne'
  have hA1 : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  refine ⟨fun ψ => (∑ s ∈ S, ψ (-s)) * cs A ψ ^ 2 / (Fintype.card G * (A.card : ℂ) ^ 2), fun y => ?_, ?_⟩
  · have h1 : ∀ z, (ind S z : ℂ) = (∑ ψ : AddChar G ℂ, ∑ s ∈ S, ψ (z - s)) / Fintype.card G := fun z => by
      rw [eq_div_iff hG1, sum_comm, sum_congr rfl fun s _ => AddChar.sum_apply_eq_ite (z - s)]
      unfold ind
      split_ifs with h
      · rw [sum_eq_single z]
        · rw [if_pos (sub_self z)]; push_cast; ring
        · intro b _ hb
          rw [if_neg (sub_ne_zero.2 (Ne.symm hb))]
        · exact fun h' => absurd h h'
      · rw [sum_eq_zero]
        · push_cast; ring
        · intro s hs
          exact if_neg (sub_ne_zero.2 fun h' => h (by rw [h']; exact hs))
    unfold det mn
    push_cast
    simp only [h1, ← sum_div]
    rw [div_div, div_div, div_eq_iff (mul_ne_zero hG1 (mul_ne_zero hA1 hA1)), sum_mul]
    calc _ = ∑ ψ : AddChar G ℂ, ∑ a ∈ A, ∑ b ∈ A, ∑ s ∈ S, ψ (a + y + b - s) := by
          rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      _ = _ := sum_congr rfl fun ψ _ => by
          have e : ∀ a b s, ψ (a + y + b - s) = ψ a * (ψ b * (ψ (-s) * ψ y)) := fun a b s => by
            rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
          simp only [e, ← mul_sum, ← sum_mul]
          unfold cs
          field_simp
  · have h2 : ∀ ψ : AddChar G ℂ, ‖(∑ s ∈ S, ψ (-s)) * cs A ψ ^ 2 / (Fintype.card G * (A.card : ℂ) ^ 2)‖ ≤ ‖cs A ψ‖ ^ 2 / (A.card : ℝ) ^ 2 := fun ψ => by
      rw [norm_div, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have h3 : ‖∑ s ∈ S, ψ (-s)‖ ≤ Fintype.card G := by
        refine (norm_sum_le _ _).trans ?_
        rw [sum_congr rfl fun s _ => AddChar.norm_apply ψ (-s), sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_univ S
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (Fintype.card G : ℝ) * ‖cs A ψ‖ ^ 2 * (A.card : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    refine (sum_le_sum fun ψ _ => h2 ψ).trans (le_of_eq ?_)
    rw [← sum_div, parseval]
    field_simp

theorem det_move {A T : Finset G} (hA : A.Nonempty) {f : G → ℝ} {S : Finset G} (hf : f = ind S) {q : G → ℝ} {ε b : ℝ} (hε : 0 ≤ ε)
    (hT : ∀ t ∈ T, ((univ.filter fun x => ε ≤ |mn A f (x + t) - q x|).card : ℝ) ≤ b) {t t' : G} (ht : t ∈ T) (ht' : t' ∈ T) (y : G) :
    |det A S (y + (t - t')) - det A S y| ≤ 2 * ε + 2 * b / A.card := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hg : ∀ x, 0 ≤ mn A f x ∧ mn A f x ≤ 1 := fun x => ⟨div_nonneg (sum_nonneg fun _ _ => by rw [hf]; exact (ind_le _ _).1) hA0.le, by
    unfold mn
    rw [div_le_one hA0]
    calc _ ≤ ∑ a ∈ A, (1 : ℝ) := sum_le_sum fun _ _ => by rw [hf]; exact (ind_le _ _).2
      _ = _ := by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : G → Finset G, B = fun t => univ.filter fun x => ε ≤ |mn A f (x + t) - q x| := ⟨_, rfl⟩
  have h1 : ∀ x, |mn A f (x + t) - mn A f (x + t')| ≤ 2 * ε + ((if x ∈ B t then 1 else 0) + if x ∈ B t' then 1 else 0) := fun x => by
    have h2 : |mn A f (x + t) - mn A f (x + t')| ≤ 1 := abs_le.2 ⟨by linarith [(hg (x + t)).1, (hg (x + t')).2], by linarith [(hg (x + t)).2, (hg (x + t')).1]⟩
    by_cases h3 : x ∈ B t
    · rw [if_pos h3]
      split_ifs <;> linarith
    by_cases h4 : x ∈ B t'
    · rw [if_neg h3, if_pos h4]; linarith
    rw [if_neg h3, if_neg h4]
    rw [hB, mem_filter, not_and, not_le] at h3 h4
    have h5 := h3 (mem_univ _)
    have h6 := h4 (mem_univ _)
    calc _ = |(mn A f (x + t) - q x) - (mn A f (x + t') - q x)| := by congr 1; ring
      _ ≤ |mn A f (x + t) - q x| + |mn A f (x + t') - q x| := abs_sub _ _
      _ ≤ _ := by linarith
  have h7 : ∀ t ∈ T, ∑ a ∈ A, (if a + (y - t') ∈ B t then (1 : ℝ) else 0) ≤ b := fun t ht => by
    refine le_trans ?_ (hT t ht)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun a => a + (y - t')) (fun a ha => ?_) fun a _ b _ h => add_right_cancel h)
    have := (mem_filter.1 ha).2
    rw [hB] at this
    exact this
  unfold det
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hA0, div_le_iff₀ hA0, ← hf]
  calc _ ≤ ∑ a ∈ A, |mn A f (a + (y + (t - t'))) - mn A f (a + y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, (2 * ε + ((if a + (y - t') ∈ B t then 1 else 0) + if a + (y - t') ∈ B t' then 1 else 0)) := sum_le_sum fun a _ => by
        have h8 := h1 (a + (y - t'))
        rwa [show a + (y - t') + t = a + (y + (t - t')) by abel, show a + (y - t') + t' = a + y by abel] at h8
    _ ≤ A.card * (2 * ε) + (b + b) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (add_le_add (h7 t ht) (h7 t' ht'))
    _ = _ := by field_simp; ring

/-- **The Bogolyubov theorem with quasipolynomial bounds**, with explicit numbers. -/
theorem bogolyubov_num {A : Finset G} {n k m : ℕ} (hn : 1 ≤ n) (hk : k = 2 * n + 2) (hm : m = 2 * (16 * k) ^ 2 * (n + 64 * k))
    (hA : Real.exp (-n) * Fintype.card G ≤ A.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 8 * (n * m + 1) ∧ ∀ y, ∑ χ ∈ S, ‖χ y - 1‖ ≤ Real.exp (-n) / 8 →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, y = a + b - c - d := by
  classical
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hG0) hA
  have hAne : A.Nonempty := card_pos.1 (by exact_mod_cast hA0)
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset G, S = univ.filter fun x => ∃ a ∈ A, ∃ b ∈ A, x = a + b := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (16 * k) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨T, q, hT, hTq⟩ := croot_sisask hAne (ind_le S) hε0 hm0
  have hrat : Real.exp (-n) ≤ A.card / Fintype.card G := by rwa [le_div_iff₀ hG0]
  have hTc : Real.exp (-((n * m + 1 : ℕ) : ℝ)) * Fintype.card G ≤ T.card := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG0.le) hT
    have e1 : Real.exp (-((n * m + 1 : ℕ) : ℝ)) = Real.exp (-n) ^ m * Real.exp (-1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rw [e1, div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hrat _) e2 (Real.exp_pos _).le (by positivity)
  have hT0 : T.Nonempty := card_pos.1 (by exact_mod_cast lt_of_lt_of_le (mul_pos (Real.exp_pos _) hG0) hTc)
  have hTR : (0 : ℝ) < T.card := by exact_mod_cast hT0.card_pos
  obtain ⟨Λ, hΛ, hspec⟩ := chang hTc hT0
  refine ⟨Λ, hΛ, fun y hy => det_pos (A := A) ?_⟩
  rw [← hS]
  obtain ⟨c, hc, hcs⟩ := det_fourier hAne S
  have hcs' : ∑ ψ, ‖c ψ‖ ≤ Real.exp n := hcs.trans (by
    rw [div_le_iff₀ hA0]
    calc (Fintype.card G : ℝ) = Real.exp n * (Real.exp (-n) * Fintype.card G) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le)
  -- the error of the averages
  have hβ : 4 * Real.exp (-(ε ^ 2 * m / 2)) * Fintype.card G / A.card ≤ 1 / (16 * k) := by
    have e1 : ε ^ 2 * m / 2 = n + 64 * k := by rw [hε, hm]; push_cast; field_simp
    have e2 : Real.exp (-(ε ^ 2 * m / 2)) = Real.exp (-n) * Real.exp (-(64 * k)) := by rw [e1, ← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(64 * k : ℝ)) ≤ 1 / (64 * k) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (64 * k : ℝ)])
    rw [div_le_iff₀ hA0, e2]
    calc _ = 4 * Real.exp (-(64 * k)) * (Real.exp (-n) * Fintype.card G) := by ring
      _ ≤ 4 * (1 / (64 * k)) * A.card := mul_le_mul (by linarith) hA (by positivity) (by positivity)
      _ = _ := by field_simp; norm_num
  obtain ⟨F, hF⟩ : ∃ F : G → ℂ, F = fun y => (det A S y : ℂ) := ⟨_, rfl⟩
  have hnear : ∀ y, ‖dm T F y - F y‖ ≤ 1 / (4 * k) := fun y => by
    have h1 : F y = (∑ t ∈ T, ∑ t' ∈ T, F y) / (T.card : ℂ) ^ 2 := by
      have : (T.card : ℂ) ≠ 0 := by exact_mod_cast hTR.ne'
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      field_simp
    unfold dm
    rw [h1]
    rw [← sub_div, ← sum_sub_distrib, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ t ∈ T, ∑ t' ∈ T, (1 / (4 * k) : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun t ht => by
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun t' ht' => ?_)
          rw [hF]
          dsimp only
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine (det_move hAne rfl hε0.le hTq ht ht' y).trans ?_
          have : 2 * (4 * Real.exp (-(ε ^ 2 * m / 2)) * Fintype.card G) / A.card = 2 * (4 * Real.exp (-(ε ^ 2 * m / 2)) * Fintype.card G / A.card) := by ring
          rw [this]
          calc _ ≤ 2 * (1 / (16 * k : ℝ)) + 2 * (1 / (16 * k)) := by rw [← hε]; rw [← hε] at hβ; linarith
            _ = _ := by field_simp; norm_num)
      _ = _ := by simp; ring
  have hiter : ∀ y, ‖(dm T)^[k] F y - F y‖ ≤ 1 / 4 := fun y => (dm_iter_near hT0 hnear k y).trans (le_of_eq (by field_simp))
  have hFc : F = fun y => ∑ ψ, c ψ * ψ y := by rw [hF]; exact funext hc
  have hdiff : ‖(dm T)^[k] F y - (dm T)^[k] F 0‖ ≤ 1 / 4 := by
    rw [hFc, dm_iter_char hT0]
    dsimp only
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ ψ, ‖c ψ‖ * (Real.exp (-n) / 4) := (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => by
          rw [← mul_sub, norm_mul, norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), AddChar.map_zero_eq_one]
          have hle : ‖cs T ψ‖ / T.card ≤ 1 := by
            rw [div_le_one hTR]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            rw [sum_congr rfl fun s _ => AddChar.norm_apply ψ s, sum_const, nsmul_eq_mul, mul_one]
          by_cases h : (T.card : ℝ) / 2 ≤ ‖cs T ψ‖
          · calc _ ≤ 1 * (Real.exp (-n) / 8) := mul_le_mul (pow_le_one₀ (by positivity) hle) ((hspec ψ h y).trans hy) (norm_nonneg _) zero_le_one
              _ ≤ _ := by linarith [Real.exp_pos (-(n : ℝ))]
          · have h1 : ‖cs T ψ‖ / T.card ≤ 1 / 2 := by rw [div_le_iff₀ hTR]; linarith [not_le.1 h]
            have h2 : ‖ψ y - 1‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [AddChar.norm_apply, norm_one]; norm_num
            calc _ ≤ (1 / 2 : ℝ) ^ (2 * k) * 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 (norm_nonneg _) (by positivity)
              _ ≤ _ := by
                  have e1 : (1 / 2 : ℝ) ^ (2 * k) = (1 / 16) ^ n * (1 / 16) := by
                    rw [hk, show 2 * (2 * n + 2) = 4 * n + 4 by ring, pow_add, pow_mul]; norm_num
                  have e2 : (1 / 16 : ℝ) ^ n ≤ Real.exp (-n) := by
                    have : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
                    rw [this]
                    refine pow_le_pow_left₀ (by norm_num) ?_ _
                    rw [Real.exp_neg, one_div]
                    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
                  rw [e1]
                  linarith [Real.exp_pos (-(n : ℝ))])
      _ = (∑ ψ, ‖c ψ‖) * (Real.exp (-n) / 4) := by rw [sum_mul]
      _ ≤ Real.exp n * (Real.exp (-n) / 4) := mul_le_mul_of_nonneg_right hcs' (by positivity)
      _ = 1 / 4 := by rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hF0 : F 0 = 1 := by rw [hF, hS]; dsimp only; rw [det_zero hAne]; norm_num
  have hfin : ‖F y - 1‖ ≤ 3 / 4 := by
    calc ‖F y - 1‖ = ‖-((dm T)^[k] F y - F y) + ((dm T)^[k] F y - (dm T)^[k] F 0) + ((dm T)^[k] F 0 - F 0)‖ := by rw [hF0]; congr 1; ring
      _ ≤ ‖(dm T)^[k] F y - F y‖ + ‖(dm T)^[k] F y - (dm T)^[k] F 0‖ + ‖(dm T)^[k] F 0 - F 0‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) le_rfl)
          rw [norm_neg]
      _ ≤ _ := by linarith [hiter y, hiter 0]
  rw [hF] at hfin
  dsimp only at hfin
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hfin
  linarith [(abs_le.1 hfin).1]

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: Bohr sets in `ℤ/N`

* `ee` — the character `x ↦ e(x/N)`; `cen` — the centred representative of `x/N`; `nn` — the distance of `x/N` to the integers; `bohr S ρ` — the Bohr set.
* **`bohr_card`** — the lower bound for the size of a Bohr set.
* **`bogolyubov`** — the Bogolyubov theorem for `ℤ/N` with quasipolynomial bounds.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- The standard character of `ℤ/N`. -/
noncomputable def ee (a : ZMod N) : ℂ := ZMod.stdAddChar a

theorem ee_add (a b : ZMod N) : ee (a + b) = ee a * ee b := AddChar.map_add_eq_mul _ _ _
theorem ee_zero : ee (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _
theorem ee_norm (a : ZMod N) : ‖ee a‖ = 1 := AddChar.norm_apply _ _
theorem ee_neg (a : ZMod N) : ee (-a) = conj (ee a) := AddChar.map_neg_eq_conj _ _
theorem ee_sub (a b : ZMod N) : ee (a - b) = ee a * conj (ee b) := by rw [sub_eq_add_neg, ee_add, ee_neg]
theorem ee_ne (a : ZMod N) : ee a ≠ 0 := norm_ne_zero_iff.1 (by rw [ee_norm]; exact one_ne_zero)

/-- The centred representative of `a/N` in `(-1/2, 1/2]`. -/
noncomputable def cen (a : ZMod N) : ℝ := (a.valMinAbs : ℝ) / N

/-- The distance of `a/N` to the integers. -/
noncomputable def nn (a : ZMod N) : ℝ := |cen a|

theorem N_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem ee_eq (a : ZMod N) : ee a = Complex.exp (2 * Real.pi * Complex.I * (cen a : ℂ)) := by
  unfold ee cen
  conv_lhs => rw [← ZMod.coe_valMinAbs a]
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem nn_nonneg (a : ZMod N) : 0 ≤ nn a := abs_nonneg _

theorem nn_eq (a : ZMod N) : nn a = (a.valMinAbs.natAbs : ℝ) / N := by
  unfold nn cen
  rw [abs_div, abs_of_pos (N_pos (N := N)), Nat.cast_natAbs, Int.cast_abs]

theorem nn_le_half (a : ZMod N) : nn a ≤ 1 / 2 := by
  rw [nn_eq, div_le_div_iff₀ N_pos two_pos]
  have h := ZMod.natAbs_valMinAbs_le a
  have h2 : a.valMinAbs.natAbs * 2 ≤ N := by omega
  rw [one_mul]
  exact_mod_cast h2

theorem nn_zero : nn (0 : ZMod N) = 0 := by rw [nn_eq]; simp

theorem nn_neg (a : ZMod N) : nn (-a) = nn a := by rw [nn_eq, nn_eq, ZMod.natAbs_valMinAbs_neg]

theorem nn_add (a b : ZMod N) : nn (a + b) ≤ nn a + nn b := by
  rw [nn_eq, nn_eq, nn_eq, ← add_div]
  refine div_le_div_of_nonneg_right ?_ N_pos.le
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem nn_sub (a b : ZMod N) : nn (a - b) ≤ nn a + nn b := by
  rw [sub_eq_add_neg, ← nn_neg b]; exact nn_add _ _

theorem nn_nsmul (a : ZMod N) (k : ℕ) : nn (k • a) ≤ k * nn a := by
  induction k with
  | zero => simp [nn_zero]
  | succ k ih =>
    rw [succ_nsmul]
    refine (nn_add _ _).trans ?_
    push_cast
    linarith

theorem cen_add {a b : ZMod N} (h : nn a + nn b < 1 / 2) : cen (a + b) = cen a + cen b := by
  unfold cen
  rw [← add_div]
  congr 1
  have h1 : (a + b).valMinAbs = a.valMinAbs + b.valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; simp, ?_⟩
    have h2 : |((a.valMinAbs + b.valMinAbs : ℤ) : ℝ)| * 2 < N := by
      push_cast
      have h3 : |(a.valMinAbs : ℝ)| + |(b.valMinAbs : ℝ)| < 1 / 2 * N := by
        unfold nn cen at h
        rwa [abs_div, abs_div, abs_of_pos (N_pos (N := N)), ← add_div, div_lt_iff₀ N_pos] at h
      linarith [abs_add_le (a.valMinAbs : ℝ) (b.valMinAbs : ℝ)]
    have h4 : |a.valMinAbs + b.valMinAbs| * 2 < (N : ℤ) := by exact_mod_cast h2
    have h5 := abs_lt.1 (show |(a.valMinAbs + b.valMinAbs) * 2| < N by rw [abs_mul]; simpa using h4)
    exact ⟨h5.1, h5.2.le⟩
  rw [h1]
  push_cast
  rfl

theorem ee_near (a : ZMod N) : ‖ee a - 1‖ ≤ 2 * Real.pi * nn a := by
  rw [ee_eq]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * cen a)
  have e : (2 * Real.pi * Complex.I * (cen a : ℂ)) = Complex.I * ((2 * Real.pi * cen a : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  rfl

theorem nn_le_ee (a : ZMod N) : 4 * nn a ≤ ‖ee a - 1‖ := by
  have e : (2 * Real.pi * Complex.I * (cen a : ℂ)) = Complex.I * ((2 * Real.pi * cen a : ℝ) : ℂ) := by push_cast; ring
  rw [ee_eq, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h1 : nn a ≤ 1 / 2 := nn_le_half a
  have h2 : 2 * Real.pi * cen a / 2 = Real.pi * cen a := by ring
  rw [h2, Real.abs_sin_eq_sin_abs_of_abs_le_pi]
  · have h3 : |Real.pi * cen a| = Real.pi * nn a := by rw [abs_mul, abs_of_pos Real.pi_pos]; rfl
    rw [h3]
    have h4 := Real.mul_le_sin (x := Real.pi * nn a) (mul_nonneg Real.pi_pos.le (nn_nonneg a)) (by nlinarith [Real.pi_pos])
    have h5 : 2 / Real.pi * (Real.pi * nn a) = 2 * nn a := by field_simp
    rw [h5] at h4
    linarith
  · rw [abs_mul, abs_of_pos Real.pi_pos]
    have : |cen a| ≤ 1 / 2 := h1
    nlinarith [Real.pi_pos]

/-! ### Bohr sets -/

/-- The Bohr set of the frequencies `S` and radius `ρ`. -/
noncomputable def bohr (S : Finset (ZMod N)) (ρ : ℝ) : Finset (ZMod N) := univ.filter fun x => ∀ s ∈ S, nn (s * x) ≤ ρ

theorem mem_bohr {S : Finset (ZMod N)} {ρ : ℝ} {x : ZMod N} : x ∈ bohr S ρ ↔ ∀ s ∈ S, nn (s * x) ≤ ρ := by
  unfold bohr; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem bohr_zero {S : Finset (ZMod N)} {ρ : ℝ} (h : 0 ≤ ρ) : (0 : ZMod N) ∈ bohr S ρ := mem_bohr.2 fun s _ => by rw [mul_zero, nn_zero]; exact h

theorem bohr_neg {S : Finset (ZMod N)} {ρ : ℝ} {x : ZMod N} (h : x ∈ bohr S ρ) : -x ∈ bohr S ρ := mem_bohr.2 fun s hs => by
  rw [mul_neg, nn_neg]; exact mem_bohr.1 h s hs

theorem bohr_add {S : Finset (ZMod N)} {ρ σ : ℝ} {x y : ZMod N} (h : x ∈ bohr S ρ) (h' : y ∈ bohr S σ) : x + y ∈ bohr S (ρ + σ) :=
  mem_bohr.2 fun s hs => by rw [mul_add]; exact (nn_add _ _).trans (add_le_add (mem_bohr.1 h s hs) (mem_bohr.1 h' s hs))

theorem bohr_sub {S : Finset (ZMod N)} {ρ σ : ℝ} {x y : ZMod N} (h : x ∈ bohr S ρ) (h' : y ∈ bohr S σ) : x - y ∈ bohr S (ρ + σ) := by
  rw [sub_eq_add_neg]; exact bohr_add h (bohr_neg h')

theorem bohr_mono {S S' : Finset (ZMod N)} {ρ σ : ℝ} (hS : S' ⊆ S) (h : ρ ≤ σ) : bohr S ρ ⊆ bohr S' σ := fun _ hx =>
  mem_bohr.2 fun s hs => (mem_bohr.1 hx s (hS hs)).trans h

theorem bohr_nsmul {S : Finset (ZMod N)} {ρ : ℝ} {x : ZMod N} (h : x ∈ bohr S ρ) (k : ℕ) : k • x ∈ bohr S (k * ρ) :=
  mem_bohr.2 fun s hs => by
    rw [show s * k • x = k • (s * x) by simp only [nsmul_eq_mul]; ring]
    exact (nn_nsmul _ _).trans (mul_le_mul_of_nonneg_left (mem_bohr.1 h s hs) (Nat.cast_nonneg _))

theorem natAbs_le_of_int (z : ℤ) : ((z : ZMod N).valMinAbs).natAbs ≤ z.natAbs := by
  exact ZMod.natAbs_min_of_le_div_two N _ z (by simp) (ZMod.natAbs_valMinAbs_le _)

/-- A colouring of `ℤ/N` with `Q` colours whose classes have diameter at most `1/Q`. -/
theorem cell_exists (Q : ℕ) (hQ : 0 < Q) : ∃ κ : ZMod N → Fin Q, ∀ a b, κ a = κ b → nn (a - b) ≤ 1 / Q := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨fun a => ⟨Q * a.val / N, (Nat.div_lt_iff_lt_mul hN).2 (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hQ)⟩, fun a b h => ?_⟩
  have h1 : Q * a.val / N = Q * b.val / N := congrArg Fin.val h
  have e1 := Nat.div_add_mod (Q * a.val) N
  have e2 := Nat.div_add_mod (Q * b.val) N
  have m1 := Nat.mod_lt (Q * a.val) hN
  have m2 := Nat.mod_lt (Q * b.val) hN
  rw [h1] at e1
  have h3 : |((a.val : ℤ) - b.val)| * Q ≤ N := by
    have : |((a.val : ℤ) - b.val) * Q| ≤ N := by
      rw [abs_le]
      zify at e1 e2 m1 m2
      have p1 : 0 ≤ (Q : ℤ) * a.val % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
      have p2 : 0 ≤ (Q : ℤ) * b.val % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
      rw [sub_mul, mul_comm (a.val : ℤ), mul_comm (b.val : ℤ)]
      constructor <;> linarith
    rwa [abs_mul, Nat.abs_cast] at this
  rw [nn_eq, div_le_div_iff₀ N_pos (by exact_mod_cast hQ), one_mul]
  have h4 : ((a - b).valMinAbs.natAbs : ℤ) ≤ |((a.val : ℤ) - b.val)| := by
    have h5 : (a - b) = (((a.val : ℤ) - b.val : ℤ) : ZMod N) := by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h5, ← Int.natCast_natAbs]
    exact_mod_cast natAbs_le_of_int _
  have h6 : ((a - b).valMinAbs.natAbs : ℤ) * Q ≤ N := (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)).trans h3
  exact_mod_cast h6

/-- **The size of a Bohr set.** -/
theorem bohr_card (S : Finset (ZMod N)) (Q : ℕ) (hQ : 0 < Q) : N ≤ Q ^ S.card * (bohr S (1 / Q)).card := by
  classical
  obtain ⟨κ, hκ⟩ := cell_exists (N := N) Q hQ
  have h := card_le_mul_card_image_of_maps_to (s := (univ : Finset (ZMod N))) (t := (univ : Finset (S → Fin Q)))
    (f := fun x => fun s : S => κ (s.1 * x)) (fun _ _ => mem_univ _) (bohr S (1 / Q)).card (fun b _ => ?_)
  · rw [card_univ, ZMod.card, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, mul_comm] at h
    exact h
  · rcases (univ.filter fun x => (fun s : S => κ (s.1 * x)) = b).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · rw [h0, card_empty]; exact Nat.zero_le _
    · refine card_le_card_of_injOn (fun x => x - x0) (fun x hx => ?_) fun a _ b _ h => sub_left_injective h
      refine mem_coe.2 (mem_bohr.2 fun s hs => ?_)
      rw [mul_sub]
      refine hκ _ _ ?_
      have h1 := congrFun (mem_filter.1 hx).2 ⟨s, hs⟩
      have h2 := congrFun (mem_filter.1 hx0).2 ⟨s, hs⟩
      exact h1.trans h2.symm

/-- Every character of `ℤ/N` is `x ↦ ee(ξ x)`. -/
theorem char_eq (ψ : AddChar (ZMod N) ℂ) : ∃ ξ : ZMod N, ∀ x, ψ x = ee (ξ * x) := by
  have h1 : Function.Injective fun ξ : ZMod N => (ZMod.stdAddChar (N := N)).mulShift ξ :=
    AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N)
  have h2 := (Fintype.bijective_iff_injective_and_card _).2 ⟨h1, (AddChar.card_eq (α := ZMod N)).symm⟩
  obtain ⟨ξ, hξ⟩ := h2.2 ψ
  exact ⟨ξ, fun x => by rw [← hξ]; rfl⟩

/-- **The Bogolyubov theorem in `ℤ/N`.** There is a constant `C` such that for each set `A` of density at least `e^{-n}`,
`2A - 2A` contains a Bohr set with at most `C n^C` frequencies and radius `e^{-C n^C}`. -/
theorem bogolyubov : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ [NeZero N], ∀ A : Finset (ZMod N), Real.exp (-n) * N ≤ A.card →
    ∃ S : Finset (ZMod N), S.card ≤ C * n ^ C ∧ ∀ y ∈ bohr S (Real.exp (-(C * n ^ C : ℕ))),
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, y = a + b - c - d := by
  classical
  refine ⟨10 ^ 8, by norm_num, fun n hn N _ A hA => ?_⟩
  obtain ⟨Λ, hΛ, h⟩ := bogolyubov_num (A := A) hn rfl rfl (by rw [ZMod.card]; exact hA)
  choose ξ hξ using fun ψ : AddChar (ZMod N) ℂ => char_eq ψ
  have hpow : ∀ j ≤ 4, n ^ j ≤ n ^ 4 := fun j hj => Nat.pow_le_pow_right hn hj
  have hbig : 8 * (n * (2 * (16 * (2 * n + 2)) ^ 2 * (n + 64 * (2 * n + 2))) + 1) + 2 * n + 10 ≤ 2 * 10 ^ 7 * n ^ 4 := by
    have e : 8 * (n * (2 * (16 * (2 * n + 2)) ^ 2 * (n + 64 * (2 * n + 2))) + 1) + 2 * n + 10
        = 2113536 * n ^ 4 + 6324224 * n ^ 3 + 6307840 * n ^ 2 + 2097152 * n + 2 * n + 18 := by ring
    have h1 := hpow 3 (by norm_num)
    have h2 := hpow 2 (by norm_num)
    have h3 := hpow 1 (by norm_num)
    have h4 := hpow 0 (by norm_num)
    rw [pow_one] at h3
    rw [pow_zero] at h4
    rw [e]
    generalize n ^ 4 = w4 at *
    generalize n ^ 3 = w3 at *
    generalize n ^ 2 = w2 at *
    norm_num
    omega
  have hbig2 : 2 * 10 ^ 7 * n ^ 4 ≤ 10 ^ 8 * n ^ 10 ^ 8 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hn (by norm_num))
  refine ⟨Λ.image ξ, card_image_le.trans (hΛ.trans (by omega)), fun y hy => h y ?_⟩
  have h1 : ∀ χ ∈ Λ, ‖χ y - 1‖ ≤ 7 * Real.exp (-(10 ^ 8 * n ^ 10 ^ 8 : ℕ)) := fun χ hχ => by
    rw [hξ]
    refine (ee_near _).trans ?_
    have := mem_bohr.1 hy (ξ χ) (mem_image_of_mem _ hχ)
    have h7 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    exact mul_le_mul h7 this (nn_nonneg _) (by norm_num)
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Λ.card := ⟨_, rfl⟩
  have h2 : M + 2 * n + 10 ≤ 10 ^ 8 * n ^ 10 ^ 8 := by omega
  rw [← hM]
  have h3 : (M : ℝ) + 2 * n + 10 ≤ (10 ^ 8 * n ^ 10 ^ 8 : ℕ) := by exact_mod_cast h2
  have h4 : Real.exp (-(10 ^ 8 * n ^ 10 ^ 8 : ℕ)) ≤ Real.exp (-M) * Real.exp (-(n : ℝ)) * Real.exp (-10) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h5 : (M : ℝ) * Real.exp (-M) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (M : ℝ)]
  have h6 : Real.exp (-10) ≤ 1 / 56 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith
  calc _ ≤ M * (7 * (Real.exp (-M) * Real.exp (-(n : ℝ)) * Real.exp (-10))) := by gcongr
    _ = (M * Real.exp (-M)) * (7 * Real.exp (-(n : ℝ)) * Real.exp (-10)) := by ring
    _ ≤ 1 * (7 * Real.exp (-(n : ℝ)) * (1 / 56)) := by gcongr
    _ = _ := by ring

end TrilinearHilbert.InverseU3
