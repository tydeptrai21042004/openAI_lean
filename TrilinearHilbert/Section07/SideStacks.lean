/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section02.OuterReduction
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section03.Lemma3_1_and_3_3
import TrilinearHilbert.Section07.Lemma7_1
import TrilinearHilbert.Section09.Lemma9_1

/-!
# Section 7: side stacks and hulls

## Contents

1. Fixed side stacks
2. Independent side signs
3. Higher side moments
4. Group path power
5. Hull sparse charging
6. Hull first crossing
7. Hull logarithmic caps
-/

/-!
# Fixed side stacks

Lemma 7.4, pp. 60–61. Binary positions in an arbitrary additive
space, product jumps on any monotone grid of nested subspaces,
and the common-input rolling energy reduction.

## Main declarations

* Definitions: `timeProduct`.
* Results: `linear_stack_energy`, `weighted_square`, `coupled_average`, `average_jump`, `rolling_jump_sq`, `fixed_side_stacks_rolling_energy`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

theorem binary_difference {X : Type*} [AddCommGroup X]
    (W : ℕ → X) (k : ℕ) : ∀ b n : ℕ, n ≤ 2^k →
    ((finiteDyadicPrefixBlocks k b n).map
      (fun a => W (a.1+a.2)-W a.1)).sum = W (b+n)-W b := by
  induction k with
  | zero =>
    intro b n hn
    have hn' : n ≤ 1 := by simpa using hn
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [finiteDyadicPrefixBlocks]
  | succ k ih =>
    intro b n hn
    by_cases hf : n = 2^(k+1)
    · subst n
      simp [finiteDyadicPrefixBlocks]
    · by_cases hl : n ≤ 2^k
      · simpa [finiteDyadicPrefixBlocks, hf, hl] using ih b n hl
      · have hp : 2^(k+1) = 2^k+2^k := by simp [pow_succ, mul_two]
        have hr : n-2^k ≤ 2^k := by omega
        have he : b+2^k+(n-2^k) = b+n := by omega
        simp only [finiteDyadicPrefixBlocks, if_neg hf, if_neg hl,
          List.map_cons, List.sum_cons]
        rw [ih (b+2^k) (n-2^k) hr, he]
        abel

/-- A base position plus a finite list of fixed block positions. -/
theorem fixed_prefix {X : Type*} [AddCommGroup X]
    (W : ℕ → X) (k b n : ℕ) (hn : n ≤ 2^k) :
    W (b+n) = W b + ((finiteDyadicPrefixBlocks k 0 n).map
      (fun a => W (b+(a.1+a.2))-W (b+a.1))).sum := by
  have h := binary_difference (fun t => W (b+t)) k 0 n hn
  simp only [zero_add] at h
  rw [h]
  abel

/-- Every chosen position ends before its use, with alignment measured
relative to the common block start. At most one per width. -/
theorem prefix_positions (k n : ℕ) (hn : n ≤ 2^k) :
    ((finiteDyadicPrefixBlocks k 0 n).map Prod.snd).Nodup ∧
    (finiteDyadicPrefixBlocks k 0 n).length ≤ k+1 ∧
    ∀ a ∈ finiteDyadicPrefixBlocks k 0 n,
      a.1+a.2 ≤ n ∧ a.2 ∣ a.1 ∧ ∃ j ≤ k, a.2 = 2^j := by
  refine ⟨finite_dyadic_prefix_widths_nodup k 0 n hn,
    finite_dyadic_prefix_length_le k 0 n hn, ?_⟩
  intro a ha
  refine ⟨?_, finite_dyadic_prefix_block_aligned k 0 n hn (dvd_zero _) a ha,
    finite_dyadic_width_is_power_two k 0 n hn a ha⟩
  simpa using (finite_dyadic_prefix_block_inside k 0 n hn a ha).2

section Products
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Ordered products of orthogonal projections indexed by time. -/
noncomputable def timeProduct (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (t : ℕ) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | m+1 => ((V m t).starProjection.toLinearMap.toAddMonoidHom).comp
      (timeProduct V t m)

theorem grid_product {N : ℕ} (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (f : Fin (N+1) → ℕ)
    (n : Fin (N+1)) (m : ℕ) :
    finiteProduct (fun i k => (V i (f k)).starProjection.toLinearMap.toAddMonoidHom)
      n m = timeProduct V (f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finiteProduct, timeProduct, ih]

/-- A whole grid, rather than all unit jumps charged with the grid width. This works for every monotone list of
endpoints, including dyadic grids. -/
theorem product_grid_energy {N : ℕ} (m : ℕ)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f) (x : X) :
    (∑ n : Fin N, ‖timeProduct V (f n.succ) m x -
      timeProduct V (f n.castSucc) m x‖^2) ≤
      (m:ℝ)^2*(dyadicLength N)^(2*(m-1))*‖x‖^2 := by
  have h := submodule_variation (𝕜 := ℂ) m (fun i n => V i (f n))
    (fun i a b hab => hV i (hf hab)) x
  simpa only [grid_product] using h

/-- A bound for the logarithmic grid length in terms of one common
window exponent. No dependence on the grid spacing is introduced. -/
theorem grid_log (N k : ℕ) (h : N+1 ≤ 2^k) :
    dyadicLength N ≤ (k:ℝ)+1 := by
  have hh := clog_minimal N k h
  unfold dyadicLength
  exact add_le_add_left (by exact_mod_cast hh) 1

/-- Restricting a stack via contractions can only decrease its energy. -/
theorem restricted_grid {N : ℕ} (m : ℕ)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f)
    (R : Fin N → X →+ X) (hR : ∀ n x, ‖R n x‖ ≤ ‖x‖) (x : X) :
    (∑ n : Fin N, ‖R n (timeProduct V (f n.succ) m x -
      timeProduct V (f n.castSucc) m x)‖^2) ≤
      (m:ℝ)^2*(dyadicLength N)^(2*(m-1))*‖x‖^2 := by
  refine le_trans (Finset.sum_le_sum ?_) (product_grid_energy m V hV f hf x)
  intro n _
  exact pow_le_pow_left₀ (norm_nonneg _) (hR n _) 2
/-- Nested projection products are contractions, with no
commutation needed. The realification is the same as in RollingEnergy. -/
theorem product_contract (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (t m : ℕ) (x : X) :
    ‖timeProduct V t m x‖ ≤ ‖x‖ := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  have hp (i : ℕ) (y : X) : ‖(V i t).starProjection y‖ ≤ ‖y‖ := by
    have h := real_projection_contract
      ((V i t).starProjection.toLinearMap.toAddMonoidHom)
      (by
        intro u v
        change (inner ℂ ((V i t).starProjection u) v).re =
          (inner ℂ u ((V i t).starProjection v)).re
        rw [starProjection_symmetric])
      (fun z => Submodule.starProjection_eq_self_iff.2
        ((V i t).starProjection_apply_mem z)) y
    change ‖(V i t).starProjection y‖^2 ≤ ‖y‖^2 at h
    nlinarith [norm_nonneg ((V i t).starProjection y), norm_nonneg y]
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change ‖(V m t).starProjection (timeProduct V t m x)‖ ≤ ‖x‖
    exact (hp m _).trans ih

/-- One fixed length configuration, including its base position, on
any grid inside a binary window. -/
theorem linear_stack_energy {N : ℕ} (k m : ℕ) (hk : N+1 ≤ 2^k)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f) (x : X) :
    ‖timeProduct V (f 0) m x‖^2 +
      (∑ n : Fin N, ‖timeProduct V (f n.succ) m x -
        timeProduct V (f n.castSucc) m x‖^2) ≤
      (1+(m:ℝ)^2*((k:ℝ)+1)^(2*(m-1)))*‖x‖^2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (product_contract V (f 0) m x) 2
  have hj := product_grid_energy m V hV f hf x
  have hl : 0 ≤ dyadicLength N := by unfold dyadicLength; positivity
  have hp := pow_le_pow_left₀ hl (grid_log N k hk) (2*(m-1))
  calc
    _ ≤ ‖x‖^2 + (m:ℝ)^2*(dyadicLength N)^(2*(m-1))*‖x‖^2 := add_le_add hb hj
    _ ≤ ‖x‖^2 + (m:ℝ)^2*((k:ℝ)+1)^(2*(m-1))*‖x‖^2 := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (sq_nonneg _)) _
    _ = _ := by ring
end Products

section CoupledAverage
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar Jensen for a probability vector, proved by its variance. -/
theorem weighted_square {A : Type*} [Fintype A]
    (w a : A → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    (∑ j, w j*a j)^2 ≤ ∑ j, w j*(a j)^2 := by
  let z : ℝ := ∑ j, w j*a j
  have h : 0 ≤ ∑ j, w j*(a j-z)^2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
  have he : (∑ j, w j*(a j-z)^2) =
      (∑ j, w j*(a j)^2)-2*z*z+z^2 := by
    calc
      _ = ∑ j, (w j*(a j)^2 - (2*z)*(w j*a j) + z^2*w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hs, mul_one] <;> rfl
  rw [he] at h
  change z^2 ≤ _
  nlinarith

/-- Jensen in the Hilbert-space stack positions, with the SAME weights
at all times. No number-of-pad-choices multiplier. -/
theorem coupled_average {A I : Type*} [Fintype A] [Fintype I]
    (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (D : A → I → X) (B : ℝ) (hB : ∀ j, (∑ i, ‖D j i‖^2) ≤ B) :
    (∑ i, ‖∑ j, w j • D j i‖^2) ≤ B := by
  have hpoint (i : I) : ‖∑ j, w j • D j i‖^2 ≤ ∑ j, w j*‖D j i‖^2 := by
    have hn : ‖∑ j, w j • D j i‖ ≤ ∑ j, w j*‖D j i‖ := by
      calc
        _ ≤ ∑ j, ‖w j • D j i‖ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (weighted_square w (fun j => ‖D j i‖) hw hs)
  calc
    _ ≤ ∑ i, ∑ j, w j*‖D j i‖^2 := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ j, w j*(∑ i, ‖D j i‖^2) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, w j*B := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hB j) (hw j))
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

/-- The coupled average of a difference is exactly the difference of
the two averaged outputs, provided the weights are fixed across time. -/
theorem average_jump {A : Type*} [Fintype A]
    (w : A → ℝ) (U V : A → X) :
    (∑ j, w j • U j)-(∑ j, w j • V j) = ∑ j, w j • (U j-V j) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
end CoupledAverage

section Rolling
variable {X : Type*} [NormedAddCommGroup X]

/-- A selected rolling jump splits into a directly controlled variation
and a product-jump term. The latter is charged using a common input. -/
theorem rolling_jump_sq (Tr Tt : X →+ X)
    (hT : ∀ x, ‖Tt x‖ ≤ ‖x‖) (Zr Zt Zb : X) :
    ‖Tt (Zt-Zb)-Tr (Zr-Zb)‖^2 ≤
      2*‖Zt-Zr‖^2+2*‖Tt (Zr-Zb)-Tr (Zr-Zb)‖^2 := by
  rw [rolling_stack_increment]
  have h := norm_add_le (Tt (Zt-Zr)) (Tt (Zr-Zb)-Tr (Zr-Zb))
  have h' : ‖Tt (Zt-Zr)+(Tt (Zr-Zb)-Tr (Zr-Zb))‖ ≤
      ‖Zt-Zr‖+‖Tt (Zr-Zb)-Tr (Zr-Zb)‖ :=
    h.trans (add_le_add_left (hT _) _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h' 2
  nlinarith [sq_nonneg (‖Zt-Zr‖-‖Tt (Zr-Zb)-Tr (Zr-Zb)‖)]

/-- Sum the two terms over a collection without introducing its size. -/
theorem fixed_side_stacks_rolling_energy {I : Type*} (S : Finset I)
    (Tr Tt : I → X →+ X) (hT : ∀ i x, ‖Tt i x‖ ≤ ‖x‖)
    (Zr Zt Zb : I → X) (A B : ℝ)
    (hA : (∑ i ∈ S, ‖Zt i-Zr i‖^2) ≤ A)
    (hB : (∑ i ∈ S, ‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) ≤ B) :
    (∑ i ∈ S, ‖Tt i (Zt i-Zb i)-Tr i (Zr i-Zb i)‖^2) ≤ 2*A+2*B := by
  calc
    _ ≤ ∑ i ∈ S, (2*‖Zt i-Zr i‖^2+2*‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) :=
      Finset.sum_le_sum (fun i _ => rolling_jump_sq (Tr i) (Tt i) (hT i) _ _ _)
    _ = 2*(∑ i ∈ S, ‖Zt i-Zr i‖^2)+2*(∑ i ∈ S, ‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith
end Rolling
end TrilinearHilbert

/-!
# Independent side signs

Lemma 7.4, p.61: uniform finite sign spaces, exact independent
position/band selection and Hilbert-space second and single-family fourth moments. Higher and iterated fourth
moments,
spatial endpoint locality and the full Eq.

## Main declarations

* Definitions: `signAverage`, `sideSign`, `signFlip`.
* Results: `four_covariance`, `four_majorant`, `sign_second_moment`, `double_second_moment`, `fourth_moment`, `aggregate_bands`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

noncomputable def signAverage {Ω K : Type*} [Fintype Ω] [Field K]
    (f : Ω → K) : K := (Fintype.card Ω : K)⁻¹ * ∑ s, f s

def sideSign {I K : Type*} [One K] [Neg K] (s : I → Bool) (i : I) : K :=
  if s i then 1 else -1

/-- Coordinate flip is an involutive permutation of the entire sign cube. -/
def signFlip {I : Type*} [DecidableEq I] (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun s j := if j = i then !s j else s j
  invFun s j := if j = i then !s j else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

theorem sign_sq {I K : Type*} [Field K] (s : I → Bool) (i : I) :
    (sideSign s i : K) * sideSign s i = 1 := by
  cases h : s i <;> simp [sideSign, h]

theorem flip_sign {I K : Type*} [DecidableEq I] [Field K]
    (s : I → Bool) (i j : I) :
    (sideSign (signFlip i s) j : K) =
      if j = i then -sideSign s j else sideSign s j := by
  by_cases h : j = i
  · subst h
    cases hs : s j <;> simp [sideSign, signFlip, hs]
  · cases hs : s j <;> simp [sideSign, signFlip, h, hs]

theorem avg_const {Ω K : Type*} [Fintype Ω] [Nonempty Ω]
    [Field K] [CharZero K] (c : K) : signAverage (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := Ω)))
  simp [signAverage, nsmul_eq_mul, h, ← mul_assoc]

theorem avg_sum {Ω I K : Type*} [Fintype Ω] [Fintype I] [Field K]
    (f : Ω → I → K) : signAverage (fun s => ∑ i, f s i) =
      ∑ i, signAverage (fun s => f s i) := by
  unfold signAverage
  rw [Finset.sum_comm, Finset.mul_sum]

theorem avg_mul_const {Ω K : Type*} [Fintype Ω] [Field K]
    (f : Ω → K) (c : K) : signAverage (fun s => f s*c) = signAverage f*c := by
  unfold signAverage
  rw [← Finset.sum_mul, mul_assoc]

theorem avg_neg {Ω K : Type*} [Fintype Ω] [Field K] (f : Ω → K) :
    signAverage (fun s => -f s) = -signAverage f := by
  simp [signAverage, Finset.sum_neg_distrib]

/-- An odd integrand under a sign flip has zero uniform average. -/
theorem flip_cancel {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i : I) (f : (I → Bool) → K)
    (hf : ∀ s, f (signFlip i s) = -f s) : signAverage f = 0 := by
  have he : signAverage (fun s => f (signFlip i s)) = signAverage f := by
    unfold signAverage
    rw [Equiv.sum_comp (signFlip i) f]
  simp only [hf, avg_neg] at he
  have hz : (2 : K)*signAverage f = 0 := by
    calc
      _ = signAverage f + signAverage f := by ring
      _ = signAverage f + -signAverage f := congrArg (fun x => signAverage f + x) he.symm
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem sign_covariance {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i j : I) :
    signAverage (fun s => (sideSign s i : K)*sideSign s j) =
      if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl, sign_sq]
    exact avg_const 1
  · rw [if_neg h]
    apply flip_cancel i
    intro s
    simp [flip_sign, h, Ne.symm h, neg_mul]

/-- Expectation selects both independent positions and the matching band. The coefficient tensor may be complex,
and may include arbitrary fixed
cell signs or paired-band coefficients. -/
theorem matched_selector {I J P K : Type*}
    [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J]
    [DecidableEq P] [Field K] [CharZero K]
    (a : I) (b : J) (z : I → J → P → P → K) :
    signAverage (fun (e : I → Bool) => signAverage (fun (h : J → Bool) =>
      signAverage (fun (s : P → Bool) => ∑ i, ∑ j, ∑ p, ∑ q,
        ((sideSign e a : K)*sideSign e i)*
        ((sideSign h b : K)*sideSign h j)*
        ((sideSign s p : K)*sideSign s q)*z i j p q))) =
      ∑ p, z a b p p := by
  have hp (e : I → Bool) (h : J → Bool) (i : I) (j : J) (p q : P) :
      signAverage (fun (s : P → Bool) =>
        ((sideSign e a : K)*sideSign e i)*
        ((sideSign h b : K)*sideSign h j)*
        ((sideSign s p : K)*sideSign s q)*z i j p q) =
      (if p=q then 1 else 0)*
        (((sideSign e a : K)*sideSign e i)*
        ((sideSign h b : K)*sideSign h j)*z i j p q) := by
    rw [show (fun (s : P → Bool) =>
        ((sideSign e a : K)*sideSign e i)*
        ((sideSign h b : K)*sideSign h j)*
        ((sideSign s p : K)*sideSign s q)*z i j p q) =
        (fun s => ((sideSign s p : K)*sideSign s q)*
          (((sideSign e a : K)*sideSign e i)*
          ((sideSign h b : K)*sideSign h j)*z i j p q)) by funext s; ring]
    rw [avg_mul_const, sign_covariance]
  have hj (e : I → Bool) (i : I) (j : J) (p : P) :
      signAverage (fun (h : J → Bool) =>
        ((sideSign e a : K)*sideSign e i)*
        ((sideSign h b : K)*sideSign h j)*z i j p p) =
      (if b=j then 1 else 0)*(((sideSign e a : K)*sideSign e i)*z i j p p) := by
    rw [show (fun (h : J → Bool) =>
      ((sideSign e a : K)*sideSign e i)*
      ((sideSign h b : K)*sideSign h j)*z i j p p) =
      (fun h => ((sideSign h b : K)*sideSign h j)*
        (((sideSign e a : K)*sideSign e i)*z i j p p)) by funext h; ring]
    rw [avg_mul_const, sign_covariance]
  simp only [avg_sum, hp, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hk (x : I) (y : J) (p : P) :
      signAverage (fun (e : I → Bool) => if b = y then ((sideSign e a : K)*sideSign e x)*z x y p p else 0) =
        (if b = y then (if a = x then z x y p p else 0) else 0) := by
    by_cases h : b = y
    · simp only [if_pos h]
      rw [avg_mul_const, sign_covariance]
      simp
    · simp only [if_neg h]
      simp [signAverage]
  simp only [hk]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Fourth sign covariance: an index must appear an even number of
 times. This is the exact pairing rule, including the all-equal case. -/
theorem four_covariance {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i j k l : I) :
    signAverage (fun s => (sideSign s i : K)*sideSign s j*
      sideSign s k*sideSign s l) =
    if i=j then (if k=l then 1 else 0)
    else if i=k then (if j=l then 1 else 0)
    else if i=l then (if j=k then 1 else 0) else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [if_pos rfl, sign_sq, one_mul]
    exact sign_covariance k l
  · by_cases hik : i=k
    · subst k
      simp only [if_neg hij, if_pos rfl]
      rw [show (fun s : I → Bool => (sideSign s i : K)*sideSign s j*
          sideSign s i*sideSign s l) =
          (fun s => sideSign s j*sideSign s l) by
        funext s
        calc
          _ = ((sideSign s i : K)*sideSign s i)*
            (sideSign s j*sideSign s l) := by ring
          _ = _ := by rw [sign_sq, one_mul]]
      exact sign_covariance j l
    · by_cases hil : i=l
      · subst l
        simp only [if_neg hij, if_neg hik, if_pos rfl]
        rw [show (fun s : I → Bool => (sideSign s i : K)*sideSign s j*
            sideSign s k*sideSign s i) =
            (fun s => sideSign s j*sideSign s k) by
          funext s
          calc
            _ = ((sideSign s i : K)*sideSign s i)*
              (sideSign s j*sideSign s k) := by ring
            _ = _ := by rw [sign_sq, one_mul]]
        exact sign_covariance j k
      · simp only [if_neg hij, if_neg hik, if_neg hil]
        apply flip_cancel i
        intro s
        simp [flip_sign, Ne.symm hij, Ne.symm hik, Ne.symm hil, neg_mul]

/-- Pairing majorant, valid without double-counting the all-equal case
in the exact covariance (overcounting in the majorant is harmless). -/
theorem four_majorant {I : Type*} [Fintype I] [DecidableEq I]
    (i j k l : I) (c : ℝ) :
    signAverage (fun s => (sideSign s i : ℝ)*sideSign s j*
      sideSign s k*sideSign s l*c) ≤
    (if i=j ∧ k=l then |c| else 0)+
    (if i=k ∧ j=l then |c| else 0)+
    (if i=l ∧ j=k then |c| else 0) := by
  rw [avg_mul_const, four_covariance]
  by_cases h1 : i=j <;> by_cases h2 : i=k <;> by_cases h3 : i=l <;>
    by_cases h4 : k=l <;> by_cases h5 : j=l <;> by_cases h6 : j=k <;>
    simp [h1,h2,h3,h4,h5,h6] <;> first
      | linarith [abs_nonneg c, le_abs_self c]
      | (split_ifs <;> first | linarith [abs_nonneg c, le_abs_self c] | (exfalso; simp_all; done))

section Moments
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Exact second moment for any real Hilbert-valued sign stack. Complex Hilbert spaces can be realified without
changing their norms. -/
theorem sign_second_moment (x : I → X) :
    signAverage (fun (s : I → Bool) => ‖∑ i, (sideSign s i : ℝ) • x i‖^2) =
      ∑ i, ‖x i‖^2 := by
  have he (s : I → Bool) : ‖∑ i, (sideSign s i : ℝ) • x i‖^2 =
      ∑ i, ∑ j, ((sideSign s i : ℝ)*sideSign s j)*inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    first
      | (ring; done)
      | (rw [real_inner_comm]; ring)
  simp only [he, avg_sum, avg_mul_const, sign_covariance,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    real_inner_self_eq_norm_sq]

/-- The two sign families in a banded side can be iterated without
any additional factor in the second moment. -/
theorem double_second_moment {P : Type*} [Fintype P] [DecidableEq P]
    (x : I → P → X) :
    signAverage (fun (s : P → Bool) => signAverage (fun (e : I → Bool) =>
      ‖∑ i, (sideSign e i : ℝ) • (∑ p, (sideSign s p : ℝ) • x i p)‖^2)) =
      ∑ i, ∑ p, ‖x i p‖^2 := by
  simp only [sign_second_moment, avg_sum]
/-- The fourth moment of a Hilbert-valued sign sum has no dimension
loss. The three pairings each contribute at most the squared energy. -/
theorem fourth_moment (x : I → X) :
    signAverage (fun (s : I → Bool) => ‖∑ i, (sideSign s i : ℝ) • x i‖^4) ≤
      3*(∑ i, ‖x i‖^2)^2 := by
  let a (i j : I) := inner ℝ (x i) (x j)
  let n (i : I) := ‖x i‖
  have he (s : I → Bool) : ‖∑ i, (sideSign s i : ℝ) • x i‖^2 =
      ∑ i, ∑ j, ((sideSign s i : ℝ)*sideSign s j)*a i j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a]
    first
      | (ring; done)
      | (rw [real_inner_comm]; ring)
  have hex (s : I → Bool) : ‖∑ i, (sideSign s i : ℝ) • x i‖^4 =
      ∑ i, ∑ j, ∑ k, ∑ l, (sideSign s i : ℝ)*sideSign s j*
        sideSign s k*sideSign s l*(a i j*a k l) := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, he, pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hn (i j : I) : |a i j| ≤ n i*n j := by
    simpa [a,n, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (x i) (x j))
  have hprod (i j k l : I) : |a i j*a k l| ≤ n i*n j*n k*n l := by
    rw [abs_mul]
    calc
      _ ≤ (n i*n j)*(n k*n l) := mul_le_mul (hn i j) (hn k l)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hpoint (i j k l : I) :
      signAverage (fun s => (sideSign s i : ℝ)*sideSign s j*
        sideSign s k*sideSign s l*(a i j*a k l)) ≤
      (if i=j ∧ k=l then n i*n j*n k*n l else 0)+
      (if i=k ∧ j=l then n i*n j*n k*n l else 0)+
      (if i=l ∧ j=k then n i*n j*n k*n l else 0) := by
    apply (four_majorant i j k l (a i j*a k l)).trans
    apply add_le_add (add_le_add ?_ ?_) ?_
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
  have hsum : (∑ i, ∑ j, n i*n i*n j*n j) = (∑ i, n i^2)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs1 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=j ∧ k=l then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if i=j then n i*n j*n k*n k else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : i=j <;> simp [h]
      _ = ∑ i, ∑ k, n i*n i*n k*n k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp
      _ = _ := hsum
  have hs2 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=k ∧ j=l then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if i=k then n i*n j*n k*n j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : i=k <;> simp [h]
      _ = ∑ i, ∑ j, n i*n i*n j*n j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;> ring
      _ = _ := hsum
  have hs3 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=l ∧ j=k then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if j=k then n i*n j*n k*n i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : j=k <;> simp [h]
      _ = ∑ i, ∑ j, n i*n i*n j*n j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;> ring
      _ = _ := hsum
  simp only [hex, avg_sum]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l,
        ((if i=j ∧ k=l then n i*n j*n k*n l else 0)+
        (if i=k ∧ j=l then n i*n j*n k*n l else 0)+
        (if i=l ∧ j=k then n i*n j*n k*n l else 0)) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hpoint i j k l))))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      simp only [hs1, hs2, hs3]
      dsimp [n]
      ring

theorem aggregate_bands {G P : Type*} [Fintype G] [Fintype P]
    (x : G → P → I → X) (e : G → ℝ) (E R : ℝ)
    (hlocal : ∀ g p, (∑ i, ‖x g p i‖^2) ≤ e g)
    (henergy : (∑ g, e g) ≤ E*R) :
    (∑ g, ∑ p, ∑ i, ‖x g p i‖^2) ≤ (Fintype.card P : ℝ)*E*R := by
  calc
    _ ≤ ∑ g, ∑ _p : P, e g := Finset.sum_le_sum (fun g _ =>
      Finset.sum_le_sum (fun p _ => hlocal g p))
    _ = (Fintype.card P : ℝ)*(∑ g, e g) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (Fintype.card P : ℝ)*(E*R) := mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

end Moments
end TrilinearHilbert

/-!
# Higher side moments

Lemma 7.2 (p.56), Lemma 7.4 (p.61): sixth and eighth sign
moments via one-coordinate symmetrization, and iterated stack moments.

## Main declarations

* Definitions: `higherSideMomentsPartial`.
* Results: `partial_low`, `partial_high`, `eighth_moment`, `weighted_fourth`, `sum_fourth`, `double_eighth`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

section Average
variable {Ω : Type*} [Fintype Ω]

theorem avg_mono (f g : Ω → ℝ) (h : ∀ s, f s ≤ g s) :
    signAverage f ≤ signAverage g := by
  unfold signAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => h s)) (by positivity)

theorem avg_add (f g : Ω → ℝ) :
    signAverage (fun s => f s + g s) = signAverage f + signAverage g := by
  simp [signAverage, Finset.sum_add_distrib, mul_add]

theorem avg_scale (f : Ω → ℝ) (c : ℝ) :
    signAverage (fun s => c*f s) = c*signAverage f := by
  rw [show (fun s => c*f s) = (fun s => f s*c) by funext s; ring,
    avg_mul_const]
  ring

theorem avg_nonneg (f : Ω → ℝ) (h : ∀ s, 0 ≤ f s) :
    0 ≤ signAverage f := by
  unfold signAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _ => h s))
end Average

section Symmetry
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

noncomputable def higherSideMomentsPartial (S : Finset I) (x : I → X) (s : I → Bool) : X :=
  ∑ i ∈ S, (sideSign s i : ℝ) • x i

/-- Averaging over the whole cube is invariant under flipping one sign. -/
theorem avg_flip (i : I) (f : (I → Bool) → ℝ) :
    signAverage (fun s => f (signFlip i s)) = signAverage f := by
  unfold signAverage
  rw [Equiv.sum_comp (signFlip i) f]

theorem partial_flip (S : Finset I) (x : I → X) (i : I)
    (hi : i ∉ S) (s : I → Bool) :
    higherSideMomentsPartial S x (signFlip i s) = higherSideMomentsPartial S x s := by
  unfold higherSideMomentsPartial
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [flip_sign, if_neg h]

/-- No independence premise is needed. -/
theorem insert_moment (S : Finset I) (x : I → X) (i : I)
    (hi : i ∉ S) (k : ℕ) :
    signAverage (fun s => ‖higherSideMomentsPartial (insert i S) x s‖^k) =
    signAverage (fun s => (‖higherSideMomentsPartial S x s + x i‖^k +
      ‖higherSideMomentsPartial S x s - x i‖^k)/2) := by
  let f (s : I → Bool) := ‖higherSideMomentsPartial (insert i S) x s‖^k
  have hpoint (s : I → Bool) : f s + f (signFlip i s) =
      ‖higherSideMomentsPartial S x s + x i‖^k + ‖higherSideMomentsPartial S x s - x i‖^k := by
    dsimp [f]
    simp only [higherSideMomentsPartial, Finset.sum_insert hi]
    change ‖(sideSign s i : ℝ) • x i + higherSideMomentsPartial S x s‖^k +
      ‖(sideSign (signFlip i s) i : ℝ) • x i +
        higherSideMomentsPartial S x (signFlip i s)‖^k =
          ‖higherSideMomentsPartial S x s + x i‖^k + ‖higherSideMomentsPartial S x s - x i‖^k
    rw [partial_flip S x i hi s, flip_sign, if_pos rfl]
    cases h : s i <;> simp [sideSign, h, sub_eq_add_neg, add_comm]
  change signAverage f = _
  calc
    _ = (signAverage f + signAverage (fun s => f (signFlip i s)))/2 := by
      rw [avg_flip]; ring
    _ = signAverage (fun s => (f s + f (signFlip i s))/2) := by
      simp_rw [div_eq_mul_inv, avg_mul_const, avg_add]
    _ = _ := by simp only [hpoint]

/-- Both signs of the squared norm have an explicit inner-product formula. -/
theorem pair_norm (u v : X) :
    ‖u+v‖^2 = ‖u‖^2+‖v‖^2+2*inner ℝ u v ∧
    ‖u-v‖^2 = ‖u‖^2+‖v‖^2-2*inner ℝ u v := by
  constructor
  · rw [norm_add_sq_real]; ring
  · rw [norm_sub_sq_real]; ring

/-- The sixth and eighth symmetrized powers are dominated by the scalar
Rademacher binomial expansion with the two vector norms as coefficients. -/
theorem pair_bounds (u v : X) :
    let a := ‖u‖^2
    let b := ‖v‖^2
    (‖u+v‖^6+‖u-v‖^6)/2 ≤ a^3+15*a^2*b+15*a*b^2+b^3 ∧
    (‖u+v‖^8+‖u-v‖^8)/2 ≤ a^4+28*a^3*b+70*a^2*b^2+28*a*b^3+b^4 := by
  let a := ‖u‖^2
  let b := ‖v‖^2
  let c := inner ℝ u v
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : c^2 ≤ a*b := by
    have h : |c| ≤ ‖u‖*‖v‖ := by
      simpa [c, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) u v)
    have h' := pow_le_pow_left₀ (abs_nonneg c) h 2
    simpa [a,b,mul_pow,sq_abs] using h'
  have hc4 : c^4 ≤ (a*b)^2 := by
    calc c^4 = (c^2)^2 := by ring
      _ ≤ (a*b)^2 := pow_le_pow_left₀ (sq_nonneg c) hc 2
  have h6 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 12*(a+b) by positivity)
  have h8 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 24*(a+b)^2 by positivity)
  have h8' := mul_le_mul_of_nonneg_left hc4 (show (0:ℝ) ≤ 16 by norm_num)
  obtain ⟨hp,hm⟩ := pair_norm u v
  change (‖u+v‖^6+‖u-v‖^6)/2 ≤ _ ∧ (‖u+v‖^8+‖u-v‖^8)/2 ≤ _
  constructor
  · rw [show (6:ℕ)=2*3 by norm_num, pow_mul, pow_mul, hp, hm]
    change ((a+b+2*c)^3+(a+b-2*c)^3)/2 ≤ _
    nlinarith only [h6]
  · rw [show (8:ℕ)=2*4 by norm_num, pow_mul, pow_mul, hp, hm]
    change ((a+b+2*c)^4+(a+b-2*c)^4)/2 ≤ _
    nlinarith only [h8,h8']

/-- Second and fourth moments for an arbitrary subset of the sign cube. The original sign space is unchanged, with
zero coefficients elsewhere. -/
theorem partial_low (S : Finset I) (x : I → X) :
    signAverage (fun s => ‖higherSideMomentsPartial S x s‖^2) = ∑ i ∈ S, ‖x i‖^2 ∧
    signAverage (fun s => ‖higherSideMomentsPartial S x s‖^4) ≤ 3*(∑ i ∈ S, ‖x i‖^2)^2 := by
  classical
  let y (i : I) := if i ∈ S then x i else 0
  have he (s : I → Bool) : (∑ i, (sideSign s i : ℝ) • y i) =
      higherSideMomentsPartial S x s := by
    simp [y, higherSideMomentsPartial, Finset.sum_filter, smul_ite]
  have hn : (∑ i, ‖y i‖^2) = ∑ i ∈ S, ‖x i‖^2 := by
    calc
      _ = ∑ i, if i ∈ S then ‖x i‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [y,hi]
      _ = _ := by rw [← Finset.sum_filter]; simp
  constructor
  · simpa only [he, hn] using sign_second_moment y
  · simpa only [he, hn] using fourth_moment y

/-- Induction on the active set, using the lower moments at the same
partial sum. The constants are the scalar Gaussian even moments. -/
theorem partial_high (S : Finset I) (x : I → X) :
    signAverage (fun s => ‖higherSideMomentsPartial S x s‖^6) ≤ 15*(∑ i ∈ S, ‖x i‖^2)^3 ∧
    signAverage (fun s => ‖higherSideMomentsPartial S x s‖^8) ≤ 105*(∑ i ∈ S, ‖x i‖^2)^4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [higherSideMomentsPartial, avg_const]
  | @insert i S hi ih =>
    let A := ∑ j ∈ S, ‖x j‖^2
    let b := ‖x i‖^2
    let f (s : I → Bool) := ‖higherSideMomentsPartial S x s‖
    have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hb : 0 ≤ b := sq_nonneg _
    obtain ⟨h2,h4⟩ := partial_low S x
    obtain ⟨h6,h8⟩ := ih
    change signAverage (fun s => f s^2) = A at h2
    change signAverage (fun s => f s^4) ≤ 3*A^2 at h4
    change signAverage (fun s => f s^6) ≤ 15*A^3 at h6
    change signAverage (fun s => f s^8) ≤ 105*A^4 at h8
    have h6p (s : I → Bool) := (pair_bounds (higherSideMomentsPartial S x s) (x i)).1
    have h8p (s : I → Bool) := (pair_bounds (higherSideMomentsPartial S x s) (x i)).2
    rw [Finset.sum_insert hi]
    change _ ≤ 15*(b+A)^3 ∧ _ ≤ 105*(b+A)^4
    constructor
    · rw [insert_moment S x i hi]
      calc
        _ ≤ signAverage (fun s => f s^6 + (15*b)*f s^4 + (15*b^2)*f s^2 + b^3) := by
          apply avg_mono
          intro s
          calc
            _ ≤ _ := h6p s
            _ = _ := by dsimp [f,b]; ring
        _ = signAverage (fun s => f s^6) + (15*b)*signAverage (fun s => f s^4) +
            (15*b^2)*signAverage (fun s => f s^2) + b^3 := by
          simp only [avg_add, avg_scale, avg_const]
        _ ≤ 15*A^3 + (15*b)*(3*A^2) + (15*b^2)*A + b^3 := by
          rw [h2]
          exact add_le_add_left (add_le_add_left (add_le_add h6
            (mul_le_mul_of_nonneg_left h4 (by positivity))) _) _
        _ ≤ _ := by
          have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hb0 : 0 ≤ b := sq_nonneg _
          nlinarith only [show 0 ≤ b^3 by positivity, show 0 ≤ b^2*A by positivity]
    · rw [insert_moment S x i hi]
      calc
        _ ≤ signAverage (fun s => f s^8 + (28*b)*f s^6 + (70*b^2)*f s^4 +
            (28*b^3)*f s^2 + b^4) := by
          apply avg_mono
          intro s
          calc
            _ ≤ _ := h8p s
            _ = _ := by dsimp [f,b]; ring
        _ = signAverage (fun s => f s^8) + (28*b)*signAverage (fun s => f s^6) +
            (70*b^2)*signAverage (fun s => f s^4) + (28*b^3)*signAverage (fun s => f s^2) + b^4 := by
          simp only [avg_add, avg_scale, avg_const]
        _ ≤ 105*A^4 + (28*b)*(15*A^3) + (70*b^2)*(3*A^2) + (28*b^3)*A + b^4 := by
          rw [h2]
          exact add_le_add_left (add_le_add_left (add_le_add (add_le_add h8
            (mul_le_mul_of_nonneg_left h6 (by positivity)))
            (mul_le_mul_of_nonneg_left h4 (by positivity))) _) _
        _ ≤ _ := by
          nlinarith only [show 0 ≤ A*b^3 by positivity, show 0 ≤ b^4 by positivity]

theorem eighth_moment (x : I → X) :
    signAverage (fun (s : I → Bool) => ‖∑ i, (sideSign s i : ℝ) • x i‖^8) ≤
      105*(∑ i, ‖x i‖^2)^4 := by
  simpa [higherSideMomentsPartial] using (partial_high Finset.univ x).2

end Symmetry

/-- Fourth-power Jensen from two applications of weighted square Jensen. -/
theorem weighted_fourth {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i*f i)^4 ≤ ∑ i, w i*(f i)^4 := by
  have h1 := weighted_square w f hw hs
  have h2 := weighted_square w (fun i => (f i)^2) hw hs
  calc
    _ = ((∑ i, w i*f i)^2)^2 := by ring
    _ ≤ (∑ i, w i*(f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := by simpa only [← pow_mul] using h2

/-- Summing nonnegative random sizes, with moments scaled by their
individual deterministic energies. Zero energies are handled separately. -/
theorem sum_fourth {Ω I : Type*} [Fintype Ω] [Fintype I]
    [Nonempty Ω] (f : Ω → I → ℝ) (a : I → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (hf : ∀ s i, 0 ≤ f s i)
    (hz : ∀ i, a i = 0 → ∀ s, f s i = 0)
    (hm : ∀ i, signAverage (fun s => (f s i)^4) ≤ C*(a i)^4) :
    signAverage (fun s => (∑ i, f s i)^4) ≤ C*(∑ i, a i)^4 := by
  classical
  let A := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  by_cases h0 : A = 0
  · have hai (i : I) : a i = 0 := by
      have h := Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
      change a i ≤ A at h
      linarith [ha i]
    change signAverage (fun s => (∑ i, f s i)^4) ≤ C*A^4
    simp [show ∀ s i, f s i = 0 from fun s i => hz i (hai i) s, h0, avg_const]
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    let w (i : I) := a i/A
    let g (s : Ω) (i : I) := f s i/a i
    have hw (i : I) : 0 ≤ w i := div_nonneg (ha i) hA
    have hs : ∑ i, w i = 1 := by
      simp only [w, ← Finset.sum_div]
      change A/A = 1
      exact div_self h0
    have he (s : Ω) : (∑ i, w i*g s i) = (∑ i, f s i)/A := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0
      · simp [w,g,hi,hz i hi s]
      · dsimp [w,g]; field_simp [h0,hi]
    have hg (i : I) : signAverage (fun s => (g s i)^4) ≤ C := by
      by_cases hi : a i = 0
      · simpa [g,hi,avg_const] using hC
      · simp only [g, div_eq_mul_inv, mul_pow, inv_pow, avg_mul_const]
        calc
          _ ≤ (C*(a i)^4)*((a i)^4)⁻¹ := mul_le_mul_of_nonneg_right (hm i) (by positivity)
          _ = C := by field_simp [hi]
    have hpoint (s : Ω) : (∑ i, f s i)^4 ≤ A^4*(∑ i, w i*(g s i)^4) := by
      have h := weighted_fourth w (g s) hw hs
      rw [he, div_pow, div_le_iff₀ (pow_pos hpos 4)] at h
      simpa [mul_comm] using h
    calc
      _ ≤ signAverage (fun s => A^4*(∑ i, w i*(g s i)^4)) := avg_mono _ _ hpoint
      _ = A^4*(∑ i, w i*signAverage (fun s => (g s i)^4)) := by
        simp only [avg_scale, avg_sum]
      _ ≤ A^4*(∑ i, w i*C) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hg i) (hw i))) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]; ring

/-- Double-family eighth moment, with no dimension or band-count
loss. This supplies the moment needed by the heavy-slot clipping step. -/
theorem double_eighth {I P X : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : I → P → X) :
    signAverage (fun (s : P → Bool) => signAverage (fun (e : I → Bool) =>
      ‖∑ i, (sideSign e i : ℝ) • (∑ p, (sideSign s p : ℝ) • x i p)‖^8)) ≤
      11025*(∑ i, ∑ p, ‖x i p‖^2)^4 := by
  let y (s : P → Bool) (i : I) := ∑ p, (sideSign s p : ℝ) • x i p
  let a (i : I) := ∑ p, ‖x i p‖^2
  have hzero (i : I) (hi : a i = 0) (s : P → Bool) : ‖y s i‖^2 = 0 := by
    have hz (p : P) : x i p = 0 := by
      have h := Finset.single_le_sum (f := fun p => ‖x i p‖^2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ p)
      change ‖x i p‖^2 ≤ a i at h
      have hnorm : ‖x i p‖ = 0 := by nlinarith [norm_nonneg (x i p)]
      exact norm_eq_zero.mp hnorm
    simp [y,hz]
  have hmoment (i : I) : signAverage (fun s => (‖y s i‖^2)^4) ≤ 105*(a i)^4 := by
    simpa [y,a,← pow_mul] using eighth_moment (x i)
  calc
    _ ≤ signAverage (fun s => 105*(∑ i, ‖y s i‖^2)^4) := by
      apply avg_mono
      intro s
      exact eighth_moment (y s)
    _ = 105*signAverage (fun s => (∑ i, ‖y s i‖^2)^4) := avg_scale _ _
    _ ≤ 105*(105*(∑ i, a i)^4) := mul_le_mul_of_nonneg_left
      (sum_fourth (fun s i => ‖y s i‖^2) a 105 (by norm_num)
        (fun i => Finset.sum_nonneg (fun p _ => sq_nonneg _))
        (fun s i => sq_nonneg _) hzero hmoment) (by norm_num)
    _ = _ := by dsimp [a]; ring

end TrilinearHilbert

/-!
# Group path power

Sections 7.4 and 9.5 (pp.59, 89–90): the group sum is
estimated before the fractional power and the original cell minimum. Spatial measure is used.

## Main declarations

* Definitions: `groupSize`.
* Results: `frozen_flag`, `integrate_path_cap`, `path_filter`, `three_side_spatial`, `group_spatial_power`, `core_spatial_min`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Set

/-- Group-aggregated size, including the zero-energy case. -/
def groupSize {G : Type*} [Fintype G] (a : G → ℝ) : ℝ :=
  Real.sqrt (∑ g, (a g)^2)

theorem group_size_sq {G : Type*} [Fintype G] (a : G → ℝ) :
    (groupSize a)^2 = ∑ g, (a g)^2 := by
  unfold groupSize
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem group_size_point {G : Type*} [Fintype G] (a : G → ℝ) (g : G) :
    a g ≤ groupSize a := by
  classical
  have h : (a g)^2 ≤ ∑ j, (a j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ g)
  rw [← group_size_sq a] at h
  have hn : 0 ≤ groupSize a := Real.sqrt_nonneg _
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < a g + groupSize a by linarith)]

/-- Group Cauchy--Schwarz; no factor depending on the group count. -/
theorem group_pair {G : Type*} [Fintype G] (a b : G → ℝ) :
    (∑ g, a g*b g) ≤ groupSize a*groupSize b := by
  have h := finite_row_cauchy_schwarz a b
  rw [← group_size_sq a, ← group_size_sq b, ← mul_pow] at h
  have hn : 0 ≤ groupSize a*groupSize b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad)
    (show 0 < (∑ g, a g*b g)+groupSize a*groupSize b by linarith)]

/-- Sum the complex group terms before taking any power. `c` is a
shared third size or the aggregate of group-indexed third sizes. `D`
includes the bounded fourth factor and the local form constant. -/
theorem group_three {G : Type*} [Fintype G]
    (z : G → ℂ) (a b : G → ℝ) (c D : ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hz : ∀ g, ‖z g‖ ≤ D*c*(a g*b g)) :
    ‖∑ g, z g‖ ≤ D*(groupSize a*groupSize b*c) := by
  calc
    _ ≤ ∑ g, ‖z g‖ := norm_sum_le _ _
    _ ≤ ∑ g, D*c*(a g*b g) := Finset.sum_le_sum fun g _ => hz g
    _ = D*c*(∑ g, a g*b g) := by rw [Finset.mul_sum]
    _ ≤ D*c*(groupSize a*groupSize b) :=
      mul_le_mul_of_nonneg_left (group_pair a b) (mul_nonneg hD hc)
    _ = _ := by ring

/-- The group-indexed third side is bounded by its aggregate without
introducing a separate multiplicity factor. -/
theorem group_three_indexed {G : Type*} [Fintype G]
    (z : G → ℂ) (a b c : G → ℝ) (D : ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hc : ∀ g, 0 ≤ c g)
    (hD : 0 ≤ D) (hz : ∀ g, ‖z g‖ ≤ D*c g*(a g*b g)) :
    ‖∑ g, z g‖ ≤ D*(groupSize a*groupSize b*groupSize c) := by
  apply group_three z a b (groupSize c) D ha hb (Real.sqrt_nonneg _) hD
  intro g
  exact (hz g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (group_size_point c g) hD)
    (mul_nonneg (ha g) (hb g)))

theorem frozen_flag {X : Type*} [NormedAddCommGroup X]
    (current frozen : X) (C : ℝ) (hC : 0 < C) (hcur : ‖current‖ ≤ C) :
    (if 2*C < ‖frozen‖ then (1:ℝ) else 0) ≤ ‖frozen-current‖^2/C^2 := by
  have htri : ‖frozen‖ ≤ ‖frozen-current‖+‖current‖ := by
    calc
      ‖frozen‖ = ‖frozen-current+current‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  split_ifs with h
  · apply (le_div_iff₀ (sq_pos_of_pos hC)).mpr
    have hd : C < ‖frozen-current‖ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ ‖frozen-current‖+C by positivity)]
  · positivity

/-- Finite measurable spatial cells: integrate a path cap without an
additional integrability premise for the constant-on-cell data. -/
theorem integrate_path_cap {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (K : ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) ≤ K) :
    (∑ i ∈ cells, (μ (J i)).toReal*F i) ≤ K*(μ univ).toReal := by
  exact integrated_core_budget μ cells J F K hm
    (fun i hi => (integrable_const (F i)).indicator (hm i hi)) hpath

/-- Convert indicator sums to the subset of cells containing x. -/
theorem path_filter {Ω Cell : Type*} (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (x : Ω)
    [DecidablePred (fun i : Cell => x ∈ J i)] :
    (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) =
      ∑ i ∈ cells.filter (fun i => x ∈ J i), F i := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ J i <;> simp [h]

/-- Spatial three-side bound from a.e. pathwise square caps. The fourth bounded factor has already been taken
outside. -/
theorem three_side_spatial {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (a b c : Cell → ℝ) (A B C p : ℝ)
    (hp : 2/3 ≤ p) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (ha : ∀ i ∈ cells, 0 ≤ a i) (hb : ∀ i ∈ cells, 0 ≤ b i) (hc : ∀ i ∈ cells, 0 ≤ c i)
    (hpath : ∀ᵐ x ∂μ,
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (a i)^2) x) ≤ A^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (b i)^2) x) ≤ B^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (c i)^2) x) ≤ C^2) :
    (∑ i ∈ cells, (μ (J i)).toReal*(a i*b i*c i)^p) ≤
      3*(A*B*C)^p*(μ univ).toReal := by
  classical
  apply integrate_path_cap μ cells J (fun i => (a i*b i*c i)^p) _ hm
  filter_upwards [hpath] with x hx
  simp only [path_filter] at hx ⊢
  exact three_side_scaled_budget (cells.filter (fun i => x ∈ J i)) a b c A B C p hp hA hB hC
    (fun i hi => ha i (Finset.mem_filter.mp hi).1)
    (fun i hi => hb i (Finset.mem_filter.mp hi).1)
    (fun i hi => hc i (Finset.mem_filter.mp hi).1) hx.1 hx.2.1 hx.2.2

/-- Group summation followed by the spatial powered estimate. In particular no separate cell minimum or power is
applied to groups. -/
theorem group_spatial_power {Ω Cell G : Type*} [MeasurableSpace Ω] [Fintype G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (z : Cell → G → ℂ) (a b c : Cell → G → ℝ)
    (A B C D p : ℝ) (hp : 2/3 ≤ p) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 ≤ D) (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (ha : ∀ i ∈ cells, ∀ g, 0 ≤ a i g) (hb : ∀ i ∈ cells, ∀ g, 0 ≤ b i g)
    (hc : ∀ i ∈ cells, ∀ g, 0 ≤ c i g)
    (hz : ∀ i ∈ cells, ∀ g, ‖z i g‖ ≤ D*c i g*(a i g*b i g))
    (hpath : ∀ᵐ x ∂μ,
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (a i g)^2) x) ≤ A^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (b i g)^2) x) ≤ B^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (c i g)^2) x) ≤ C^2) :
    (∑ i ∈ cells, (μ (J i)).toReal*‖∑ g, z i g‖^p) ≤
      D^p*(3*(A*B*C)^p*(μ univ).toReal) := by
  have hcap := three_side_spatial μ cells J
    (fun i => groupSize (a i)) (fun i => groupSize (b i))
    (fun i => groupSize (c i)) A B C p hp hA hB hC hm
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => Real.sqrt_nonneg _) (by simpa only [group_size_sq] using hpath)
  calc
    _ ≤ ∑ i ∈ cells, (μ (J i)).toReal*
        (D*(groupSize (a i)*groupSize (b i)*groupSize (c i)))^p := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (group_three_indexed (z i) (a i) (b i) (c i) D
          (ha i hi) (hb i hi) (hc i hi) hD (hz i hi)) (by linarith)) ENNReal.toReal_nonneg
    _ = D^p*(∑ i ∈ cells, (μ (J i)).toReal*
        (groupSize (a i)*groupSize (b i)*groupSize (c i))^p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.mul_rpow hD (by unfold groupSize; positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hD _)

/-- Proposition 9.3 last step: take the minimum of the complex
cell total, only then split into powered principal configurations and
absolute errors. -/
theorem core_spatial_min {Ω Cell Config : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (configs : Cell → Finset Config)
    (z : Cell → ℂ) (a : Cell → Config → ℝ) (err : Cell → ℝ)
    (η p K E : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (he : ∀ i ∈ cells, 0 ≤ err i)
    (ha : ∀ i ∈ cells, ∀ c ∈ configs i, 0 ≤ a i c)
    (hz : ∀ i ∈ cells, ‖z i‖ ≤ (∑ c ∈ configs i, a i c)+err i)
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator
      (fun _ : Ω => ∑ c ∈ configs i, (a i c)^p) x) ≤ K)
    (herr : (∑ i ∈ cells, (μ (J i)).toReal*err i) ≤ E*(μ univ).toReal) :
    (∑ i ∈ cells, (μ (J i)).toReal*min η ‖z i‖) ≤
      (η^(1-p)*K+E)*(μ univ).toReal := by
  have hcore := integrate_path_cap μ cells J
    (fun i => ∑ c ∈ configs i, (a i c)^p) K hm hpath
  calc
    _ ≤ ∑ i ∈ cells, (μ (J i)).toReal*min η ((∑ c ∈ configs i, a i c)+err i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (min_le_min (le_refl η) (hz i hi)) ENNReal.toReal_nonneg
    _ ≤ η^(1-p)*(K*(μ univ).toReal)+E*(μ univ).toReal :=
      weighted_core_bound cells configs (fun i => (μ (J i)).toReal) err a η p _ _
        hη hp hp1 (fun _ _ => ENNReal.toReal_nonneg) he ha hcore herr
    _ = _ := by ring

end TrilinearHilbert

end

/-!
# Hull sparse charging

Section 7.7, p.62: measure-weighted sparse hull charging.

## Main declarations

* Results: `disjoint_indicator`, `hull_pair`, `sparse_hull_charge`, `near_band_scale`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Set

/-- At most one good piece of a given configuration contains a point. -/
theorem disjoint_indicator {Ω Q : Type*} [Fintype Q]
    (E : Q → Set Ω) (a : Q → ℝ) (x : Ω) (K : ℝ) (hK : 0 ≤ K)
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (ha : ∀ i, x ∈ E i → a i ≤ K) :
    (∑ i, (E i).indicator (fun _ : Ω => a i) x) ≤ K := by
  classical
  by_cases hx : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i]
    · simpa [hi] using ha i hi
    · intro j _ hj
      have hn : x ∉ E j := fun h => (Set.disjoint_left.mp (hd j i hj)) h hi
      simp [hn]
    · simp
  · have hn : ∀ i, x ∉ E i := fun i hi => hx ⟨i, hi⟩
    simpa [hn] using hK

/-- The groupwise square-maximal caps give a pointwise product cap. -/
theorem hull_pair {G : Type*} [Fintype G]
    (ma mb : G → ℝ) (A B : ℝ)
    (ha : ∀ g, 0 ≤ ma g) (hb : ∀ g, 0 ≤ mb g)
    (hA : ∑ g, ma g ≤ A) (hB : ∑ g, mb g ≤ B) :
    (∑ g, Real.sqrt (ma g)*Real.sqrt (mb g)) ≤ Real.sqrt A*Real.sqrt B := by
  have h := group_pair (fun g => Real.sqrt (ma g)) (fun g => Real.sqrt (mb g))
  unfold groupSize at h
  have ea : (∑ g, (Real.sqrt (ma g))^2) = ∑ g, ma g :=
    Finset.sum_congr rfl fun g _ => Real.sq_sqrt (ha g)
  have eb : (∑ g, (Real.sqrt (mb g))^2) = ∑ g, mb g :=
    Finset.sum_congr rfl fun g _ => Real.sq_sqrt (hb g)
  rw [ea, eb] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Measure charging, with the exact sparse constant 8/7. `Q` is a finite enumeration of pieces; unused pieces can
be empty. The supplied maxima dominate the squared piece-root sizes on good sets. -/
theorem sparse_hull_charge {Ω G Q : Type*} [MeasurableSpace Ω]
    [Fintype G] [Fintype Q] (μ : Measure Ω) [IsFiniteMeasure μ]
    (J E : G → Q → Set Ω) (a b : G → Q → ℝ)
    (ma mb : G → Ω → ℝ) (A B : ℝ)
    (hm : ∀ g i, MeasurableSet (E g i))
    (hsize : ∀ g i, (7/8:ℝ)*(μ (J g i)).toReal ≤ (μ (E g i)).toReal)
    (hd : ∀ g i j, i ≠ j → Disjoint (E g i) (E g j))
    (ha : ∀ g i, 0 ≤ a g i) (hb : ∀ g i, 0 ≤ b g i)
    (hmax : ∀ᵐ x ∂μ,
      (∀ g, 0 ≤ ma g x ∧ 0 ≤ mb g x) ∧
      (∀ g i, x ∈ E g i → (a g i)^2 ≤ ma g x ∧ (b g i)^2 ≤ mb g x) ∧
      (∑ g, ma g x) ≤ A ∧ (∑ g, mb g x) ≤ B) :
    (∑ g, ∑ i, (μ (J g i)).toReal*(a g i*b g i)) ≤
      (8/7:ℝ)*(Real.sqrt A*Real.sqrt B)*(μ univ).toReal := by
  classical
  have hcharge := integrate_path_cap μ (Finset.univ : Finset (G × Q))
    (fun gi => E gi.1 gi.2) (fun gi => a gi.1 gi.2*b gi.1 gi.2)
    (Real.sqrt A*Real.sqrt B) (fun gi _ => hm gi.1 gi.2) (by
      filter_upwards [hmax] with x hx
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ g, Real.sqrt (ma g x)*Real.sqrt (mb g x) := by
          apply Finset.sum_le_sum
          intro g _
          apply disjoint_indicator (E g) (fun i => a g i*b g i) x _
            (by positivity) (hd g)
          intro i hi
          have hh := hx.2.1 g i hi
          have h1 := Real.sqrt_le_sqrt hh.1
          have h2 := Real.sqrt_le_sqrt hh.2
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (ha g i)] at h1
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hb g i)] at h2
          exact mul_le_mul h1 h2 (hb g i) (Real.sqrt_nonneg _)
        _ ≤ _ := hull_pair (fun g => ma g x) (fun g => mb g x) A B
          (fun g => (hx.1 g).1) (fun g => (hx.1 g).2) hx.2.2.1 hx.2.2.2)
  rw [Fintype.sum_prod_type] at hcharge
  calc
    _ ≤ ∑ g, ∑ i, (8/7:ℝ)*((μ (E g i)).toReal*(a g i*b g i)) := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (hsize g i) (mul_nonneg (ha g i) (hb g i))
      linarith
    _ = (8/7:ℝ)*(∑ g, ∑ i, (μ (E g i)).toReal*(a g i*b g i)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcharge (by norm_num)

/-- The band coefficient is outside the *coupled* short-block cost. No independent absolute sum over band labels
is introduced. -/
theorem near_band_scale {G Q : Type*} [Fintype G] [Fintype Q]
    (cost mass : G → Q → ℝ) (P G0 H R : ℝ)
    (hP : 0 < P) (hG : 0 ≤ G0) (hH : 0 ≤ H)
    (hcost : ∀ g i, cost g i ≤ (H/P)*mass g i)
    (hmass : (∑ g, ∑ i, mass g i) ≤ (8/7:ℝ)*
      (Real.sqrt (P*G0)*Real.sqrt G0)*R) :
    (∑ g, ∑ i, cost g i) ≤ (8/7:ℝ)*H*G0/Real.sqrt P*R := by
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hs2 : (Real.sqrt P)^2 = P := Real.sq_sqrt hP.le
  calc
    _ ≤ ∑ g, ∑ i, (H/P)*mass g i := by
      exact Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => hcost g i
    _ = (H/P)*(∑ g, ∑ i, mass g i) := by simp only [Finset.mul_sum]
    _ ≤ (H/P)*((8/7:ℝ)*(Real.sqrt (P*G0)*Real.sqrt G0)*R) :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg hH hP.le)
    _ = _ := by
      have hratio : Real.sqrt P / P = 1 / Real.sqrt P := by
        apply (div_eq_div_iff (ne_of_gt hP) (ne_of_gt hs)).2
        nlinarith [hs2]
      rw [Real.sqrt_mul hP.le]
      calc
        _ = (8/7:ℝ)*H*(Real.sqrt P/P)*(Real.sqrt G0*Real.sqrt G0)*R := by ring
        _ = _ := by rw [hratio, ← pow_two, Real.sq_sqrt hG]; ring

end TrilinearHilbert

end

/-!
# Hull first crossing

Section 7.6, p.61. Finite laminar measured cells. The cut is
computed from the original fixed scores, never from a truncated stack. The joint cap is valid on the whole
root, including removed branches.

## Main declarations

* Definitions: `HullFirstCrossingFirst`, `HullFirstCrossingRetained`, `hullFirstCrossingCuts`, `hullFirstCrossingPartial`, `hullFirstCrossingMax`, `HullFirstCrossingBad`.
* Results: `cut_energy`, `full_max_weak`, `dyadic_laminar`, `partial_le_full`, `cross_event`, `common_cut_charge`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

attribute [local instance] Classical.propDecidable

variable {Ω Cell G : Type*}

def HullFirstCrossingFirst (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) : Prop :=
  bad i ∧ ∀ j, d j < d i → J i ⊆ J j → ¬ bad j

/-- Retention excludes the triggering cell as well as every descendant. -/
def HullFirstCrossingRetained (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) : Prop :=
  ∀ j, d j ≤ d i → J i ⊆ J j → ¬ bad j

/-- Every bad cell has a first bad ancestor, possibly itself. -/
theorem first_exists (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) (hi : bad i) :
    ∃ j, HullFirstCrossingFirst J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
  classical
  have aux : ∀ n : ℕ, ∀ i : Cell, d i = n → bad i →
      ∃ j, HullFirstCrossingFirst J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hn hb
      by_cases h : HullFirstCrossingFirst J d bad i
      · exact ⟨i, h, le_rfl, Set.Subset.rfl⟩
      · have hex : ∃ j, d j < d i ∧ J i ⊆ J j ∧ bad j := by
          by_contra hh
          apply h
          refine ⟨hb, ?_⟩
          intro j hj hs hbad
          exact hh ⟨j, hj, hs, hbad⟩
        obtain ⟨j,hj,hs,hb'⟩ := hex
        obtain ⟨k,hk,hkj,hsub⟩ := ih (d j) (by omega) j rfl hb'
        exact ⟨k,hk,le_trans hkj hj.le,hs.trans hsub⟩
  exact aux (d i) i rfl hi

/-- Distinct intersecting cells must be strictly ordered by ancestry. In a half-open dyadic tree this is its usual
laminarity property. -/
theorem first_disjoint (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop)
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (i j : Cell) (hne : i ≠ j)
    (hi : HullFirstCrossingFirst J d bad i) (hj : HullFirstCrossingFirst J d bad j) :
    Disjoint (J i) (J j) := by
  by_contra h
  rcases hlam i j hne h with h' | h'
  · exact hj.2 i h'.1 h'.2 hi.1
  · exact hi.2 j h'.1 h'.2 hj.1

/-- Removed cells are exactly those below a first crossing. -/
theorem removed_iff (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) :
    ¬ HullFirstCrossingRetained J d bad i ↔
      ∃ j, HullFirstCrossingFirst J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
  classical
  constructor
  · intro h
    have hex : ∃ j, d j ≤ d i ∧ J i ⊆ J j ∧ bad j := by
      by_contra hh
      apply h
      intro j hd hs hb
      exact hh ⟨j,hd,hs,hb⟩
    obtain ⟨j,hd,hs,hb⟩ := hex
    obtain ⟨k,hk,hkd,hks⟩ := first_exists J d bad j hb
    exact ⟨k,hk,hkd.trans hd,hs.trans hks⟩
  · rintro ⟨j,hj,hd,hs⟩ h
    exact h j hd hs hj.1

/-- The finite first-crossing family. -/
def hullFirstCrossingCuts [Fintype Cell] (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) : Finset Cell := by
  classical
  exact Finset.univ.filter (HullFirstCrossingFirst J d bad)

theorem mem_cuts [Fintype Cell] (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) :
    i ∈ hullFirstCrossingCuts J d bad ↔ HullFirstCrossingFirst J d bad i := by
  classical
  simp [hullFirstCrossingCuts]

/-- Original partial ancestor maximum. Zero is the maximum of an empty family. -/
def hullFirstCrossingPartial (S : Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : Cell → ℝ≥0) (i : Cell) : ℝ≥0 := by
  classical
  exact (S.filter (fun j => d j ≤ d i ∧ J i ⊆ J j)).sup a

def hullFirstCrossingMax (S : Finset Cell) (J : Cell → Set Ω) (a : Cell → ℝ≥0)
    (x : Ω) : ℝ≥0 := by
  classical
  exact (S.filter (fun j => x ∈ J j)).sup a

/-- The original maximum is monotone as the path descends. -/
theorem partial_mono (S : Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : Cell → ℝ≥0) (i j : Cell)
    (hd : d i ≤ d j) (hs : J j ⊆ J i) :
    hullFirstCrossingPartial S J d a i ≤ hullFirstCrossingPartial S J d a j := by
  classical
  unfold hullFirstCrossingPartial
  apply Finset.sup_le
  intro k hk
  have h := Finset.mem_filter.mp hk
  exact Finset.le_sup (f := a) (Finset.mem_filter.mpr
    ⟨h.1,h.2.1.trans hd,hs.trans h.2.2⟩)

/-- A nonempty finite collection has a member of greatest depth. -/
theorem hull_first_crossing_deepest (S : Finset Cell) (d : Cell → ℕ) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, d j ≤ d i := by
  classical
  let D := S.image d
  have hD : D.Nonempty := hS.image _
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  refine ⟨i, hi, ?_⟩
  intro j hj
  have hh := Finset.le_max' D (d j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  simpa only [← he] using hh

/-- One common cut: individual and joint partial maxima. -/
def HullFirstCrossingBad [Fintype G] (S : G → Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : G → Cell → ℝ≥0) (T U : ℝ≥0) (i : Cell) : Prop :=
  (∃ g, T < hullFirstCrossingPartial (S g) J d (a g) i) ∨
  U < ∑ g, hullFirstCrossingPartial (S g) J d (a g) i

/-- All retained hull maxima obey both caps at *every* point. The input scores remain fixed after deleting cells. -/
theorem retained_caps [Fintype Cell] [Fintype G]
    (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (T U : ℝ≥0)
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (x : Ω) :
    let m := fun g => hullFirstCrossingMax ((S g).filter (HullFirstCrossingRetained J d (HullFirstCrossingBad S J d a T U))) J (a g) x
    (∀ g, m g ≤ T) ∧ (∑ g, m g) ≤ U := by
  classical
  let bad := HullFirstCrossingBad S J d a T U
  let R := (Finset.univ : Finset Cell).filter (fun i => HullFirstCrossingRetained J d bad i ∧ x ∈ J i)
  let m := fun g => hullFirstCrossingMax ((S g).filter (HullFirstCrossingRetained J d bad)) J (a g) x
  change (∀ g, m g ≤ T) ∧ (∑ g, m g) ≤ U
  by_cases hR : R.Nonempty
  · obtain ⟨i,hi,hmax⟩ := hull_first_crossing_deepest R d hR
    have hi' := (Finset.mem_filter.mp hi).2
    have hgood : ¬ bad i := hi'.1 i le_rfl Set.Subset.rfl
    have hbound : ∀ g, m g ≤ hullFirstCrossingPartial (S g) J d (a g) i := by
      intro g
      unfold m hullFirstCrossingMax hullFirstCrossingPartial
      apply Finset.sup_le
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hj'' := Finset.mem_filter.mp hj'.1
      have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj''.2,hj'.2⟩
      have hd := hmax j hjR
      have hs : J i ⊆ J j := by
        by_cases he : j = i
        · subst j; exact Set.Subset.rfl
        · have ho : ¬ Disjoint (J j) (J i) := fun hh =>
            Set.disjoint_left.mp hh hj'.2 hi'.2
          rcases hlam j i he ho with h | h
          · exact h.2
          · omega
      exact Finset.le_sup (f := a g) (Finset.mem_filter.mpr ⟨hj''.1,hd,hs⟩)
    constructor
    · intro g
      exact (hbound g).trans (le_of_not_gt (fun h => hgood (Or.inl ⟨g,h⟩)))
    · exact (Finset.sum_le_sum (fun g _ => hbound g)).trans
        (le_of_not_gt (fun h => hgood (Or.inr h)))
  · have hz : ∀ g, m g = 0 := by
      intro g
      have he : ((S g).filter (HullFirstCrossingRetained J d bad)).filter (fun j => x ∈ J j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have h := Finset.mem_filter.mp hj
        have h' := Finset.mem_filter.mp h.1
        exact hR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'.2,h.2⟩⟩
      simp [m,hullFirstCrossingMax,he]
    constructor
    · intro g; rw [hz]; exact bot_le
    · simp [hz]

/-- Measure packing from nonnegative stack energy on disjoint
first roots. The threshold is finite and positive. -/
theorem cut_energy [MeasurableSpace Ω] [Fintype Cell]
    (μ : Measure Ω) (J : Cell → Set Ω) (d : Cell → ℕ) (bad : Cell → Prop)
    (f : Ω → ℝ≥0∞) (T : ℝ≥0∞) (hT0 : T ≠ 0) (hTf : T ≠ ⊤)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (hcross : ∀ i, HullFirstCrossingFirst J d bad i → T * μ (J i) ≤ ∫⁻ x in J i, f x ∂μ) :
    (∑ i ∈ hullFirstCrossingCuts J d bad, μ (J i)) ≤ (∫⁻ x, f x ∂μ) / T := by
  classical
  let S := hullFirstCrossingCuts J d bad
  have hdis : Set.PairwiseDisjoint (S : Set Cell) J := by
    intro i hi j hj hne
    exact first_disjoint J d bad hlam i j hne
      ((mem_cuts J d bad i).mp hi) ((mem_cuts J d bad j).mp hj)
  have hmass : (∑ i ∈ S, ∫⁻ x in J i, f x ∂μ) ≤ ∫⁻ x, f x ∂μ := by
    rw [← lintegral_biUnion_finset hdis (fun i _ => hm i)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have h : T * (∑ i ∈ S, μ (J i)) ≤ ∫⁻ x, f x ∂μ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i hi => hcross i ((mem_cuts J d bad i).mp hi))).trans hmass
  exact (ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hTf)).2 (by simpa [mul_comm] using h)

/-- Weak L1 for a finite hull maximum of normalized stack energies. Only the cells in the original hull enter the
high-average event. -/
theorem full_max_weak [MeasurableSpace Ω] [Fintype Cell]
    (μ : Measure Ω) (S : Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : Cell → ℝ≥0) (f : Ω → ℝ≥0∞) (T : ℝ≥0) (hT : T ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ i ∈ S, (a i : ℝ≥0∞) * μ (J i) ≤ ∫⁻ x in J i, f x ∂μ) :
    μ {x | T < hullFirstCrossingMax S J a x} ≤ (∫⁻ x, f x ∂μ) / (T : ℝ≥0∞) := by
  classical
  let bad := fun i => i ∈ S ∧ T < a i
  let B := hullFirstCrossingCuts J d bad
  have hcov : {x | T < hullFirstCrossingMax S J a x} ⊆ ⋃ i ∈ B, J i := by
    intro x hx
    have hex : ∃ i ∈ S, x ∈ J i ∧ T < a i := by
      by_contra hn
      have hh : hullFirstCrossingMax S J a x ≤ T := by
        unfold hullFirstCrossingMax
        apply Finset.sup_le
        intro i hi
        have h := Finset.mem_filter.mp hi
        exact le_of_not_gt (fun ht => hn ⟨i,h.1,h.2,ht⟩)
      exact (not_lt_of_ge hh) hx
    obtain ⟨i,hi,hx',ht⟩ := hex
    obtain ⟨j,hj,hd,hs⟩ := first_exists J d bad i ⟨hi,ht⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨
      (mem_cuts J d bad j).mpr hj,hs hx'⟩⟩
  have hpack := cut_energy μ J d bad f (T : ℝ≥0∞)
    (by exact_mod_cast hT) (by simp) hm hlam (by
      intro i hi
      have ht : (T : ℝ≥0∞) ≤ (a i : ℝ≥0∞) := by exact_mod_cast hi.1.2.le
      exact (_root_.mul_le_mul_left ht (μ (J i))).trans (havg i hi.1.1))
  calc
    _ ≤ μ (⋃ i ∈ B, J i) := measure_mono hcov
    _ ≤ ∑ i ∈ B, μ (J i) := by
      exact measure_biUnion_finset_le _ _
    _ ≤ _ := hpack

/-- The laminar hypothesis holds for the shifted dyadic lattice. Depths of a finite rooted subtree are reindexed
by a common integer offset. -/
theorem dyadic_laminar (L : GridLattice) (cell : Cell → GridCell)
    (hc : Function.Injective cell) (d : Cell → ℕ) (base : ℤ)
    (hd : ∀ i, (d i : ℤ) + base = (cell i).1)
    (i j : Cell) (hne : i ≠ j)
    (ho : ¬ Disjoint (cellInterval L (cell i)) (cellInterval L (cell j))) :
    (d i < d j ∧ cellInterval L (cell j) ⊆ cellInterval L (cell i)) ∨
    (d j < d i ∧ cellInterval L (cell i) ⊆ cellInterval L (cell j)) := by
  classical
  have hex : ∃ x, x ∈ cellInterval L (cell i) ∧ x ∈ cellInterval L (cell j) := by
    by_contra hn
    apply ho
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hex
  have hi := hd i
  have hj := hd j
  rcases lt_trichotomy (d i) (d j) with h | h | h
  · exact Or.inl ⟨h,Native.cell_subset_of_overlap L (cell j) (cell i) (by omega) ⟨x,hy,hx⟩⟩
  · exact False.elim (ho (Native.cell_disjoint L (cell i) (cell j) (by omega)
      (fun he => hne (hc he))))
  · exact Or.inr ⟨h,Native.cell_subset_of_overlap L (cell i) (cell j) (by omega) ⟨x,hx,hy⟩⟩

/-- The cell partial maximum is dominated by the full maximum at each
point of the cell. This uses the original hull, even below a later cut. -/
theorem partial_le_full (S : Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : Cell → ℝ≥0) (i : Cell) (x : Ω) (hx : x ∈ J i) :
    hullFirstCrossingPartial S J d a i ≤ hullFirstCrossingMax S J a x := by
  classical
  unfold hullFirstCrossingPartial hullFirstCrossingMax
  apply Finset.sup_le
  intro j hj
  have h := Finset.mem_filter.mp hj
  exact Finset.le_sup (f := a) (Finset.mem_filter.mpr ⟨h.1,h.2.2 hx⟩)

/-- Domination by the full-tree distributional events used on p.61. -/
theorem cross_event [Fintype G] (S : G → Finset Cell)
    (J : Cell → Set Ω) (d : Cell → ℕ) (a : G → Cell → ℝ≥0)
    (T U : ℝ≥0) (i : Cell) (x : Ω) (hx : x ∈ J i)
    (hb : HullFirstCrossingBad S J d a T U i) :
    (∃ g, T < hullFirstCrossingMax (S g) J (a g) x) ∨
      U < ∑ g, min T (hullFirstCrossingMax (S g) J (a g) x) := by
  classical
  by_cases h : ∃ g, T < hullFirstCrossingMax (S g) J (a g) x
  · exact Or.inl h
  · have ht : ∀ g, hullFirstCrossingMax (S g) J (a g) x ≤ T :=
      fun g => le_of_not_gt (fun hh => h ⟨g,hh⟩)
    rcases hb with ⟨g,hg⟩ | hb
    · exact False.elim (h ⟨g,hg.trans_le (partial_le_full (S g) J d (a g) i x hx)⟩)
    · apply Or.inr
      refine hb.trans_le (Finset.sum_le_sum (fun g _ => ?_))
      rw [min_eq_right (ht g)]
      exact partial_le_full (S g) J d (a g) i x hx

/-- The total length of the common first roots is bounded by the
measure of the two original distributional events. The latter is then
estimated by weak L1 and the truncated-integral Markov bound. -/
theorem common_cut_charge [MeasurableSpace Ω] [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (T U : ℝ≥0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j)) :
    (∑ i ∈ hullFirstCrossingCuts J d (HullFirstCrossingBad S J d a T U), μ (J i)) ≤
      μ {x | (∃ g, T < hullFirstCrossingMax (S g) J (a g) x) ∨
        U < ∑ g, min T (hullFirstCrossingMax (S g) J (a g) x)} := by
  classical
  let bad := HullFirstCrossingBad S J d a T U
  let B := hullFirstCrossingCuts J d bad
  have hd : Set.PairwiseDisjoint (B : Set Cell) J := by
    intro i hi j hj hne
    exact first_disjoint J d bad hlam i j hne
      ((mem_cuts J d bad i).mp hi) ((mem_cuts J d bad j).mp hj)
  have hc : (⋃ i ∈ B, J i) ⊆ {x | (∃ g, T < hullFirstCrossingMax (S g) J (a g) x) ∨
        U < ∑ g, min T (hullFirstCrossingMax (S g) J (a g) x)} := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hB,hx'⟩ := Set.mem_iUnion.mp hi
    exact cross_event S J d a T U i x hx' ((mem_cuts J d bad i).mp hB).1
  have hsum : (∫⁻ x in ⋃ i ∈ B, J i, (1 : ℝ≥0∞) ∂μ) =
      ∑ i ∈ B, ∫⁻ x in J i, (1 : ℝ≥0∞) ∂μ :=
    lintegral_biUnion_finset hd (fun i _ => hm i) (fun _ : Ω => (1 : ℝ≥0∞))
  have he : μ (⋃ i ∈ B, J i) = ∑ i ∈ B, μ (J i) := by
    simpa using hsum
  rw [← he]
  exact measure_mono hc

end TrilinearHilbert

end

/-!
# Hull logarithmic caps

Section 7.6, p.61. A dyadic layer argument for the truncated maximal
integral, followed by the common first-crossing charge.

## Main declarations

* Definitions: `hullLogarithmicCapsTrunc`, `hullLogarithmicCapsHull`.
* Results: `joint_markov`, `hull_measurable`, `hull_support`, `hull_log_trunc`, `common_cut_bound`, `common_log_loss`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

attribute [local instance] Classical.propDecidable

variable {Ω Cell G : Type*} [MeasurableSpace Ω]

/-- A finite hull maximum is measurable on entire hull cells. -/
theorem max_measurable (S : Finset Cell) (J : Cell → Set Ω)
    (a : Cell → ℝ≥0) (hm : ∀ i, MeasurableSet (J i)) :
    Measurable (hullFirstCrossingMax S J a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : hullFirstCrossingMax ∅ J a = fun _ => (0 : ℝ≥0) := by
      funext x
      simp [hullFirstCrossingMax]
    rw [h0]
    exact measurable_const
  | @insert i S hi ih =>
    have he : hullFirstCrossingMax (insert i S) J a = fun x =>
        if x ∈ J i then max (a i) (hullFirstCrossingMax S J a x) else hullFirstCrossingMax S J a x := by
      funext x
      by_cases hx : x ∈ J i <;> simp [hullFirstCrossingMax, Finset.filter_insert, hx, Finset.sup_insert]
    rw [he]
    exact Measurable.ite (hm i) (measurable_const.max ih) ih

/-- One dyadic layer has height at most its lower endpoint. -/
theorem double_point (t z : ℝ≥0∞) :
    min (2*t) z ≤ min t z + (if t < z then t else 0) := by
  by_cases h : t < z
  · simp only [if_pos h, min_eq_left h.le]
    rw [← two_mul]
    exact min_le_left _ _
  · have hz : z ≤ t := le_of_not_gt h
    simpa [if_neg h, min_eq_right hz] using (min_le_right (2*t) z)

/-- The lower layer is supported on the positive set. -/
theorem base_point (t z : ℝ≥0∞) :
    min t z ≤ if 0 < z then t else 0 := by
  by_cases h : 0 < z
  · simpa [h] using (min_le_left t z)
  · have hz : z = 0 := le_antisymm (le_of_not_gt h) bot_le
    simp [hz]

/-- Integrate the constant on a superlevel set, with no infinity subtraction. -/
theorem level_integral (μ : Measure Ω) (m : Ω → ℝ≥0∞)
    (hm : Measurable m) (s t : ℝ≥0∞) :
    (∫⁻ x, (if s < m x then t else 0) ∂μ) = t * μ {x | s < m x} := by
  have hs : MeasurableSet {x | s < m x} := measurableSet_lt measurable_const hm
  have he : (∫⁻ x, (if s < m x then t else 0) ∂μ) =
      ∫⁻ x, {x | s < m x}.indicator (fun _ => t) x ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hx : s < m x <;> simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [he, lintegral_indicator hs]
  simp [lintegral_const, Measure.restrict_apply_univ]

/-- A truncated integral over a finite family of measurable maxima. -/
def hullLogarithmicCapsTrunc [Fintype G] (μ : Measure Ω) (m : G → Ω → ℝ≥0∞)
    (t : ℝ≥0∞) : ℝ≥0∞ := ∑ g, ∫⁻ x, min t (m g x) ∂μ

/-- The base layer uses the total support measure. -/
theorem dyadic_trunc [Fintype G] (μ : Measure Ω)
    (m : G → Ω → ℝ≥0∞) (hm : ∀ g, Measurable (m g))
    (b E : ℝ≥0∞) (hb : b ≠ 0) (hbf : b ≠ ⊤)
    (hbase : b * (∑ g, μ {x | 0 < m g x}) ≤ E)
    (hweak : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
      t * (∑ g, μ {x | t < m g x}) ≤ E) (n : ℕ) :
    hullLogarithmicCapsTrunc μ m (2^n*b) ≤ (n+1 : ℝ≥0∞)*E := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
    calc
      _ ≤ ∑ g, b * μ {x | 0 < m g x} := by
        apply Finset.sum_le_sum
        intro g _
        rw [← level_integral μ (m g) (hm g) 0 b]
        exact lintegral_mono (fun x => base_point b (m g x))
      _ ≤ E := by rw [← Finset.mul_sum]; exact hbase
  | succ n ih =>
    let t : ℝ≥0∞ := 2^n*b
    have ht : t ≠ 0 := by dsimp [t]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
    have htf : t ≠ ⊤ := by dsimp [t]; exact ENNReal.mul_ne_top (by simp) hbf
    have he : 2^(n+1)*b = 2*t := by dsimp [t]; rw [pow_succ]; ac_rfl
    have hl : ∀ g, (∫⁻ x, min (2*t) (m g x) ∂μ) ≤
        (∫⁻ x, min t (m g x) ∂μ) + t * μ {x | t < m g x} := by
      intro g
      calc
        _ ≤ ∫⁻ x, min t (m g x) + (if t < m g x then t else 0) ∂μ :=
          lintegral_mono (fun x => by convert double_point t (m g x))
        _ = _ := by
          rw [lintegral_add_left (measurable_const.min (hm g))]
          congr 1
          convert level_integral μ (m g) (hm g) t t
    rw [he]
    unfold hullLogarithmicCapsTrunc at ih ⊢
    calc
      _ ≤ ∑ g, ((∫⁻ x, min t (m g x) ∂μ) + t * μ {x | t < m g x}) :=
        Finset.sum_le_sum (fun g _ => hl g)
      _ = (∑ g, ∫⁻ x, min t (m g x) ∂μ) + t * (∑ g, μ {x | t < m g x}) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (n+1 : ℝ≥0∞)*E + E := add_le_add ih (hweak t ht htf)
      _ = _ := by push_cast; ring

/-- The logarithmic number of dyadic layers is chosen before any hull
or tree depth enters. -/
theorem log_horizon (C M : ℝ) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    ∃ n : ℕ, C*M ≤ (2:ℝ)^n ∧
      (n:ℝ)+1 ≤ 2 + Real.log (2+C*M)/Real.log 2 := by
  have hb : 1 ≤ C*M := one_le_mul_of_one_le_of_one_le hC hM
  have hb0 : 0 < C*M := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n := Nat.ceil (Real.log (C*M)/Real.log 2)
  have hlog : 0 ≤ Real.log (C*M)/Real.log 2 := div_nonneg (Real.log_nonneg hb) h2.le
  refine ⟨n, ?_, ?_⟩
  · apply (Real.log_le_log_iff hb0 (by positivity : 0 < (2:ℝ)^n)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  · have hn : (n:ℝ) < Real.log (C*M)/Real.log 2+1 := Nat.ceil_lt_add_one hlog
    have hh := div_le_div_of_nonneg_right (Real.log_le_log hb0 (by linarith : C*M ≤ 2+C*M)) h2.le
    linarith

theorem hull_distribution [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞) (t : ℝ≥0) (ht : t ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ) :
    (t : ℝ≥0∞) * (∑ g, μ {x | t < hullFirstCrossingMax (S g) J (a g) x}) ≤
      ∑ g, ∫⁻ x, f g x ∂μ := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  have h := full_max_weak μ (S g) J d (a g) (f g) t ht hm hlam (havg g)
  have hh := (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast ht : (t : ℝ≥0∞) ≠ 0)) (Or.inl ENNReal.coe_ne_top)).mp h
  simpa [mul_comm] using hh

/-- Markov's inequality for the sum of the truncated maxima. -/
theorem joint_markov [Fintype G] (μ : Measure Ω)
    (m : G → Ω → ℝ≥0∞) (hm : ∀ g, Measurable (m g))
    (T U : ℝ≥0∞) (hU : U ≠ 0) (hUf : U ≠ ⊤) :
    μ {x | U < ∑ g, min T (m g x)} ≤ hullLogarithmicCapsTrunc μ m T / U := by
  classical
  let z := fun x => ∑ g, min T (m g x)
  have hz : Measurable z := by
    unfold z
    exact Finset.measurable_sum _ (fun g _ => measurable_const.min (hm g))
  apply (ENNReal.le_div_iff_mul_le (Or.inl hU) (Or.inl hUf)).2
  rw [mul_comm, ← level_integral μ z hz U U]
  calc
    _ ≤ ∫⁻ x, z x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases h : U < z x
      · simpa [h] using h.le
      · simp [h]
    _ = _ := by unfold z hullLogarithmicCapsTrunc; rw [lintegral_finsetSum' _ (fun g _ => (measurable_const.min (hm g)).aemeasurable)]

/-- The hull maximum, viewed as an extended nonnegative function. -/
def hullLogarithmicCapsHull (S : G → Finset Cell) (J : Cell → Set Ω) (a : G → Cell → ℝ≥0)
    (g : G) (x : Ω) : ℝ≥0∞ := (hullFirstCrossingMax (S g) J (a g) x : ℝ≥0∞)

theorem hull_measurable (S : G → Finset Cell) (J : Cell → Set Ω)
    (a : G → Cell → ℝ≥0) (hm : ∀ i, MeasurableSet (J i)) (g : G) :
    Measurable (hullLogarithmicCapsHull S J a g) := by
  have h := max_measurable (S g) J (a g) hm
  unfold hullLogarithmicCapsHull
  exact h.coe_nnreal_ennreal

/-- Positive maxima are supported on the union of original hull cells. -/
theorem hull_support (S : G → Finset Cell) (J : Cell → Set Ω)
    (a : G → Cell → ℝ≥0) (g : G) :
    {x | 0 < hullLogarithmicCapsHull S J a g x} ⊆ ⋃ i ∈ S g, J i := by
  classical
  intro x hx
  by_contra hn
  have hz : hullFirstCrossingMax (S g) J (a g) x = 0 := by
    apply le_antisymm _ bot_le
    unfold hullFirstCrossingMax
    apply Finset.sup_le
    intro i hi
    have hh := Finset.mem_filter.mp hi
    exact False.elim (hn (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hh.1,hh.2⟩⟩))
  simpa [hullLogarithmicCapsHull,hz] using hx

/-- Logarithmic truncation for fixed hulls. The support and energy
budgets come from the fixed stack family; no distribution oracle is needed. Write e=b*M (in the paper choose
b=e/M). -/
theorem hull_log_trunc [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞)
    (b C M : ℝ≥0) (hb : b ≠ 0) (hC : 1 ≤ C) (hM : 1 ≤ M) (R : ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ)
    (hsupp : (∑ g, μ (⋃ i ∈ S g, J i)) ≤ (M : ℝ≥0∞)*R)
    (hE : (∑ g, ∫⁻ x, f g x ∂μ) ≤ ((b*M : ℝ≥0) : ℝ≥0∞)*R) :
    hullLogarithmicCapsTrunc μ (hullLogarithmicCapsHull S J a) (↑(C*b*M) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 + Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) *
        (((b*M : ℝ≥0) : ℝ≥0∞)*R) := by
  classical
  let m := hullLogarithmicCapsHull S J a
  let E : ℝ≥0∞ := ((b*M : ℝ≥0) : ℝ≥0∞)*R
  have hmeas : ∀ g, Measurable (m g) := hull_measurable S J a hm
  have hbase : (b : ℝ≥0∞)*(∑ g, μ {x | 0 < m g x}) ≤ E := by
    calc
      _ ≤ (b : ℝ≥0∞)*(∑ g, μ (⋃ i ∈ S g, J i)) :=
        _root_.mul_le_mul_right (Finset.sum_le_sum (fun g _ => measure_mono (hull_support S J a g))) _
      _ ≤ (b : ℝ≥0∞)*((M : ℝ≥0∞)*R) := _root_.mul_le_mul_right hsupp _
      _ = E := by simp [E, mul_assoc]
  have hweak : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ → t*(∑ g, μ {x | t < m g x}) ≤ E := by
    intro t ht htf
    let u := t.toNNReal
    have hu : (u : ℝ≥0∞) = t := ENNReal.coe_toNNReal htf
    have hu0 : u ≠ 0 := by intro h; apply ht; rw [← hu,h]; simp
    rw [← hu]
    exact (by
      simpa [m,hullLogarithmicCapsHull] using hull_distribution μ S J d a f u hu0 hm hlam havg :
      (u : ℝ≥0∞)*(∑ g, μ {x | (u : ℝ≥0∞) < m g x}) ≤ ∑ g, ∫⁻ x, f g x ∂μ).trans hE
  obtain ⟨n,hn,hlog⟩ := log_horizon C M (by exact_mod_cast hC) (by exact_mod_cast hM)
  have hcap : (↑(C*b*M) : ℝ≥0∞) ≤ 2^n*(b : ℝ≥0∞) := by
    have hh : (C:ℝ)*b*M ≤ (2:ℝ)^n*b := by
      calc
        _ = ((C:ℝ)*M)*b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (show 0 ≤ (b:ℝ) by positivity)
    exact_mod_cast hh
  have hcoeff : (n+1 : ℝ≥0∞) ≤ ENNReal.ofReal (2+Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) := by
    have h := ENNReal.ofReal_le_ofReal hlog
    have e : (n+1 : ℝ≥0∞) = ENNReal.ofReal ((n:ℝ)+1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [e]
    exact h
  calc
    _ ≤ hullLogarithmicCapsTrunc μ m (2^n*(b : ℝ≥0∞)) := by
      apply Finset.sum_le_sum
      intro g _
      exact lintegral_mono (fun x => min_le_min hcap le_rfl)
    _ ≤ (n+1 : ℝ≥0∞)*E := dyadic_trunc μ m hmeas b E (by exact_mod_cast hb) (by simp) hbase hweak n
    _ ≤ _ := _root_.mul_le_mul_left hcoeff E

/-- The quantitative loss of the common first-crossing family is controlled
by the weak L1 energy and the integral of the truncated hulls. -/
theorem common_cut_bound [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞) (T U : ℝ≥0)
    (hT : T ≠ 0) (hU : U ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ) :
    (∑ i ∈ hullFirstCrossingCuts J d (HullFirstCrossingBad S J d a T U), μ (J i)) ≤
      (∑ g, ∫⁻ x, f g x ∂μ)/(T : ℝ≥0∞) +
      hullLogarithmicCapsTrunc μ (hullLogarithmicCapsHull S J a) T / (U : ℝ≥0∞) := by
  classical
  let A := fun g => {x | T < hullFirstCrossingMax (S g) J (a g) x}
  let B := {x | U < ∑ g, min T (hullFirstCrossingMax (S g) J (a g) x)}
  have he : {x | (∃ g, T < hullFirstCrossingMax (S g) J (a g) x) ∨
        U < ∑ g, min T (hullFirstCrossingMax (S g) J (a g) x)} = (⋃ g, A g) ∪ B := by
    ext x; simp [A,B]
  have hA : μ (⋃ g, A g) ≤ (∑ g, ∫⁻ x, f g x ∂μ)/(T : ℝ≥0∞) := by
    calc
      _ ≤ ∑ g, μ (A g) := by
        simpa only [tsum_fintype] using measure_iUnion_le A
      _ ≤ _ := (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hT)) (Or.inl ENNReal.coe_ne_top)).2 (by
        simpa [A,mul_comm] using hull_distribution μ S J d a f T hT hm hlam havg)
  have hB : μ B ≤ hullLogarithmicCapsTrunc μ (hullLogarithmicCapsHull S J a) T / (U : ℝ≥0∞) := by
    have heB : B = {x | (U : ℝ≥0∞) < ∑ g, min (T : ℝ≥0∞) (hullLogarithmicCapsHull S J a g x)} := by
      ext x
      simp only [B,Set.mem_setOf_eq,hullLogarithmicCapsHull]
      norm_cast
    rw [heB]
    exact joint_markov μ _ (hull_measurable S J a hm) T U (by exact_mod_cast hU) (by simp)
  calc
    _ ≤ μ ((⋃ g, A g) ∪ B) := by rw [← he]; exact common_cut_charge μ S J d a T U hm hlam
    _ ≤ μ (⋃ g, A g) + μ B := measure_union_le _ _
    _ ≤ _ := add_le_add hA hB

/-- This combines the logarithmic integral and the first roots. -/
theorem common_log_loss [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞)
    (b C M U : ℝ≥0) (hb : b ≠ 0) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hU : U ≠ 0) (R : ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ)
    (hsupp : (∑ g, μ (⋃ i ∈ S g, J i)) ≤ (M : ℝ≥0∞)*R)
    (hE : (∑ g, ∫⁻ x, f g x ∂μ) ≤ ((b*M : ℝ≥0) : ℝ≥0∞)*R) :
    (∑ i ∈ hullFirstCrossingCuts J d (HullFirstCrossingBad S J d a (C*b*M) U), μ (J i)) ≤
      R/(C : ℝ≥0∞) +
      (ENNReal.ofReal (2 + Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) *
        (((b*M : ℝ≥0) : ℝ≥0∞)*R))/(U : ℝ≥0∞) := by
  have hC0 : C ≠ 0 := by intro h; rw [h] at hC; norm_num at hC
  have hM0 : M ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  have hT : C*b*M ≠ 0 := mul_ne_zero (mul_ne_zero hC0 hb) hM0
  have he : (((b*M : ℝ≥0) : ℝ≥0∞)*R)/(↑(C*b*M) : ℝ≥0∞) ≤ R/(C : ℝ≥0∞) := by
    have hz : ((b*M : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast mul_ne_zero hb hM0
    have hf : ((b*M : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hc : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0
    have hcf : (C : ℝ≥0∞) ≠ ⊤ := by simp
    have hden : (↑(C*b*M) : ℝ≥0∞) = (C : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞) := by
      simp [mul_assoc]
    rw [hden]
    simp only [div_eq_mul_inv]
    have hinv : ((C : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞))⁻¹ =
        (C : ℝ≥0∞)⁻¹*((b*M : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      exact ENNReal.mul_inv (Or.inl hc) (Or.inr hz)
    rw [hinv]
    calc
      _ = (((b*M : ℝ≥0) : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞)⁻¹)*(R*(C : ℝ≥0∞)⁻¹) := by ac_rfl
      _ ≤ _ := by rw [ENNReal.mul_inv_cancel hz hf,one_mul]

  calc
    _ ≤ _ := common_cut_bound μ S J d a f (C*b*M) U hT hU hm hlam havg
    _ ≤ _ := by
      apply add_le_add
      · exact (show (∑ g, ∫⁻ x, f g x ∂μ)/(↑(C*b*M) : ℝ≥0∞) ≤
          (((b*M : ℝ≥0) : ℝ≥0∞)*R)/(↑(C*b*M) : ℝ≥0∞) by
          simpa only [div_eq_mul_inv] using _root_.mul_le_mul_left hE ((↑(C*b*M) : ℝ≥0∞)⁻¹)).trans he
      · simpa only [div_eq_mul_inv] using _root_.mul_le_mul_left
          (hull_log_trunc μ S J d a f b C M hb hC hM R hm hlam havg hsupp hE) ((U : ℝ≥0∞)⁻¹)

end TrilinearHilbert

end
