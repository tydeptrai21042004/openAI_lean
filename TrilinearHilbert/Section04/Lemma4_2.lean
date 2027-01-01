/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Tools

/-!
# Definition 4.1 and Lemma 4.2; Cramer rule

## Contents

1. Chart phase
2. Two step coordinates
3. Two step lattice
4. Quantitative Cramer rule for vectors of bounded height
5. Orthogonal projections onto rational subspaces, with heights
6. Definition 4.1 and Lemma 4.2 of the manuscript (pp. 15-16)
7. Theorem 4.7: the discrete `U³` norm on an interval
-/

/-!
# Chart phase

Lemma 4.3, pp.16–17: the exact chart phase increment behind the
translation identity.

## Main declarations

* Results: `chart_bilinear_increment`, `chart_total_increment`, `chart_increment_mod_integer`.
-/

namespace TrilinearHilbert

/-- For u = Vz, w = u-n and Vh = m+d, the chart phase increment
splits into a frequency term, a small residual, a lattice term and a
constant. The expression is valid for nonsymmetric C. -/
theorem chart_bilinear_increment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u n m d : E) :
    C (u+m+d) (u-n+d) - C u (u-n) =
      C u (m+d) - (C u m - C m u) + C d (u-n) - C m n +
      C m d + C d d := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- Add the symmetric ordinary quadratic and linear phases. The terms
linear in z are precisely Ω(h,m)·z from the manuscript. -/
theorem chart_total_increment {X E : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (z h : X) (n m d : E) (hV : V h = m+d)
    (hB : B h z = B z h) :
    (B (z+h) (z+h) + b (z+h) + C (V (z+h)) (V (z+h)-(n+m))) -
      (B z z + b z + C (V z) (V z-n)) =
      (2*B z h + C (V z) (V h) - (C (V z) m - C m (V z))) +
      C d (V z-n) - C m n + (B h h + b h + C m d + C d d) := by
  simp only [map_add, hV, LinearMap.add_apply, map_sub]
  rw [hB]
  ring

/-- When C(m,n) is integral, this term vanishes in the chart phase
modulo the integer lattice. The witness is the difference. -/
theorem chart_increment_mod_integer {X E : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (z h : X) (n m d : E) (hV : V h = m+d) (hB : B h z = B z h)
    (k : ℤ) (hk : C m n = (k:ℝ)) :
    (B (z+h) (z+h) + b (z+h) + C (V (z+h)) (V (z+h)-(n+m))) -
      (B z z + b z + C (V z) (V z-n)) -
      ((2*B z h + C (V z) (V h) - (C (V z) m - C m (V z))) +
        C d (V z-n) + (B h h + b h + C m d + C d d)) = -(k:ℝ) := by
  rw [chart_total_increment C B V b z h n m d hV hB, hk]
  ring

end TrilinearHilbert

/-!
# Two step coordinates

Lemma 4.9, p.24: the two-step Malcev-coordinate law and right
polynomial differences.

## Main declarations

* Definitions: `stepMul`, `stepInv`, `rightDifference`.
* Results: `step_assoc`, `step_inv_right`, `step_inv_left`, `right_difference_formula`, `second_right_difference`.
-/

namespace TrilinearHilbert
section
variable {H Z : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup Z] [Module ℝ Z]

def stepMul (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (a b : H × Z) : H × Z :=
  (a.1+b.1, a.2+b.2+B a.1 b.1)

def stepInv (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (a : H × Z) : H × Z :=
  (-a.1, -a.2+B a.1 a.1)

theorem step_assoc (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (a b c : H × Z) :
    stepMul B (stepMul B a b) c = stepMul B a (stepMul B b c) := by
  apply Prod.ext <;> simp [stepMul, map_add, LinearMap.add_apply] <;> abel

theorem step_inv_right (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (a : H × Z) :
    stepMul B a (stepInv B a) = (0,0) := by
  apply Prod.ext <;> simp [stepMul, stepInv, map_neg] <;> abel

theorem step_inv_left (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (a : H × Z) :
    stepMul B (stepInv B a) a = (0,0) := by
  apply Prod.ext <;> simp [stepMul, stepInv, map_neg, LinearMap.neg_apply] <;> abel

def rightDifference (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) (g : ℤ → H × Z) (n : ℤ) : H × Z :=
  stepMul B (g (n+1)) (stepInv B (g n))

theorem right_difference_formula (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (g : ℤ → H × Z) (n : ℤ) :
    rightDifference B g n =
      ((g (n+1)).1-(g n).1, (g (n+1)).2-(g n).2-B ((g (n+1)).1-(g n).1) (g n).1) := by
  apply Prod.ext <;> simp [rightDifference, stepMul, stepInv, sub_eq_add_neg,
    map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] <;> abel

/-- The constant horizontal increment θ cancels in the second difference. -/
theorem second_right_difference (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (g : ℤ → H × Z) (θ : H) (hθ : ∀ n, (g (n+1)).1-(g n).1 = θ) (n : ℤ) :
    rightDifference B (rightDifference B g) n =
      (0, (g (n+1+1)).2-(g (n+1)).2-((g (n+1)).2-(g n).2)-B θ θ) := by
  rw [right_difference_formula, right_difference_formula B g (n+1), right_difference_formula B g n]
  simp only [hθ, sub_self, Prod.mk.injEq, map_zero, LinearMap.zero_apply, sub_zero, true_and]
  have h : B θ ((g (n+1)).1-(g n).1) = B θ θ := congrArg (B θ) (hθ n)
  rw [map_sub] at h
  rw [← h]
  abel

end
end TrilinearHilbert

/-!
# Two step lattice

Two-step coordinate infrastructure for the degree-two inverse input. The group law and integral-coordinate
subgroup are explicit.

## Main declarations

* Definitions: `TwoStepCoord`, `integralSubgroup`, `rightCosetSetoid`.
* Results: `pure_central_commutes`, `commutator_horizontal`, `commutator_centralizes`.
-/

namespace TrilinearHilbert

variable {H Z : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup Z] [Module ℝ Z]

/-- The bilinear cocycle defines a central extension of additive groups. -/
@[ext]
structure TwoStepCoord (B : H →ₗ[ℝ] H →ₗ[ℝ] Z) where
  horizontal : H
  central : Z

namespace TwoStepCoord
variable (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)

instance : Group (TwoStepCoord B) where
  mul a b := ⟨a.horizontal + b.horizontal, a.central + b.central + B a.horizontal b.horizontal⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.horizontal, -a.central + B a.horizontal a.horizontal⟩
  mul_assoc a b c := by
    refine TwoStepCoord.ext (add_assoc _ _ _) ?_
    change (a.central + b.central + B a.horizontal b.horizontal) + c.central +
        B (a.horizontal + b.horizontal) c.horizontal =
      a.central + (b.central + c.central + B b.horizontal c.horizontal) +
        B a.horizontal (b.horizontal + c.horizontal)
    simp only [map_add, LinearMap.add_apply]
    abel
  one_mul a := by
    refine TwoStepCoord.ext (zero_add _) ?_
    change 0 + a.central + B 0 a.horizontal = a.central
    simp
  mul_one a := by
    refine TwoStepCoord.ext (add_zero _) ?_
    change a.central + 0 + B a.horizontal 0 = a.central
    simp
  inv_mul_cancel a := by
    refine TwoStepCoord.ext (neg_add_cancel _) ?_
    change (-a.central + B a.horizontal a.horizontal) + a.central +
      B (-a.horizontal) a.horizontal = 0
    simp only [map_neg, LinearMap.neg_apply]
    abel

@[simp] theorem mul_horizontal (a b : TwoStepCoord B) :
    (a*b).horizontal = a.horizontal+b.horizontal := rfl
@[simp] theorem mul_central (a b : TwoStepCoord B) :
    (a*b).central = a.central+b.central+B a.horizontal b.horizontal := rfl
@[simp] theorem inv_horizontal (a : TwoStepCoord B) :
    (a⁻¹).horizontal = -a.horizontal := rfl
@[simp] theorem inv_central (a : TwoStepCoord B) :
    (a⁻¹).central = -a.central+B a.horizontal a.horizontal := rfl

/-- Every pure central coordinate commutes with every group element. -/
theorem pure_central_commutes (z : Z) (a : TwoStepCoord B) :
    (⟨0,z⟩ : TwoStepCoord B)*a = a*⟨0,z⟩ := by
  apply TwoStepCoord.ext <;> simp <;> abel

/-- The commutator has zero horizontal coordinate: a two-step group. -/
theorem commutator_horizontal (a b : TwoStepCoord B) :
    (a*b*a⁻¹*b⁻¹).horizontal = 0 := by
  simp <;> abel

theorem commutator_centralizes (a b c : TwoStepCoord B) :
    (a*b*a⁻¹*b⁻¹)*c = c*(a*b*a⁻¹*b⁻¹) := by
  have h := commutator_horizontal B a b
  apply TwoStepCoord.ext <;> simp [h] <;> abel

/-- Integrality of the cocycle is explicit. -/
def integralSubgroup (LH : AddSubgroup H) (LZ : AddSubgroup Z)
    (hB : ∀ x ∈ LH, ∀ y ∈ LH, B x y ∈ LZ) : Subgroup (TwoStepCoord B) where
  carrier := {a | a.horizontal ∈ LH ∧ a.central ∈ LZ}
  one_mem' := ⟨LH.zero_mem, LZ.zero_mem⟩
  mul_mem' := by
    intro a b ha hb
    change a.horizontal ∈ LH ∧ a.central ∈ LZ at ha
    change b.horizontal ∈ LH ∧ b.central ∈ LZ at hb
    exact ⟨LH.add_mem ha.1 hb.1, LZ.add_mem (LZ.add_mem ha.2 hb.2) (hB _ ha.1 _ hb.1)⟩
  inv_mem' := by
    intro a ha
    change a.horizontal ∈ LH ∧ a.central ∈ LZ at ha
    exact ⟨LH.neg_mem ha.1, LZ.add_mem (LZ.neg_mem ha.2) (hB _ ha.1 _ ha.1)⟩

def rightCosetSetoid (Γ : Subgroup (TwoStepCoord B)) : Setoid (TwoStepCoord B) where
  r a b := a⁻¹*b ∈ Γ
  iseqv := ⟨by intro a; simp,
    by intro a b h; change a⁻¹*b ∈ Γ at h; simpa using Γ.inv_mem h,
    by intro a b c hab hbc
       change a⁻¹*b ∈ Γ at hab
       change b⁻¹*c ∈ Γ at hbc
       have h := Γ.mul_mem hab hbc
       simpa [mul_assoc] using h⟩

end TwoStepCoord
end TrilinearHilbert

/-!
# Quantitative Cramer rule for vectors of bounded height

Used on p. 14 (Lemma 3.5), p. 66 (choice of `C_*`) and p. 68 (Lemma 8.2).  A vector of
height at most `H` in the rational span of a set of vectors of height at most `H` is a
combination of at most `d` of them, with coefficients and a common denominator at most
`cst d H`.  The manuscript chooses a nonsingular minor; here the Gram matrix of the
cleared integer vectors is used instead, so no minor has to be selected.
-/

namespace TrilinearHilbert.Manuscript.Cramer

open Finset
open scoped Classical

noncomputable section

/-- `x` is a quotient of integers of size at most `H`. -/
def BH (H : ℕ) (x : ℚ) : Prop :=
  ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ H ∧ |p| ≤ (H : ℤ) ∧ x = (p : ℚ) / (q : ℚ)

/-- A reduced fraction of height at most `H` satisfies `BH H`. -/
theorem BH.of_height {H : ℕ} {x : ℚ} (h1 : |x.num| ≤ (H : ℤ)) (h2 : x.den ≤ H) : BH H x :=
  ⟨x.num, x.den, x.den_pos, h2, h1, (Rat.num_div_den x).symm⟩

theorem BH.mono {H H' : ℕ} (h : H ≤ H') {x : ℚ} (hx : BH H x) : BH H' x := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := hx
  have h' : (H : ℤ) ≤ (H' : ℤ) := by exact_mod_cast h
  exact ⟨p, q, h1, h2.trans h, h3.trans h', h4⟩

variable {I : Type*} [Fintype I]

/-- A rational vector of height at most `H`. -/
def VH (H : ℕ) (v : I → ℚ) : Prop := ∀ i, BH H (v i)

/-- Clearing denominators. -/
theorem clear_denoms {H : ℕ} {v : I → ℚ} (hv : VH H v) :
    ∃ (D : ℕ) (w : I → ℤ), 0 < D ∧ D ≤ H ^ Fintype.card I ∧
      (∀ i, (D : ℚ) * v i = (w i : ℚ)) ∧ ∀ i, |w i| ≤ (H : ℤ) ^ Fintype.card I := by
  choose p q hq0 hqH hpH hpq using hv
  refine ⟨∏ i, q i, fun i => p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ),
    prod_pos fun i _ => hq0 i, ?_, ?_, ?_⟩
  · have h := prod_le_pow_card univ q H fun i _ => hqH i
    rwa [card_univ] at h
  · intro i
    have h1 : (∏ j ∈ univ.erase i, q j) * q i = ∏ j, q j :=
      prod_erase_mul univ q (mem_univ i)
    have hqi : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq0 i).ne'
    have h2 : ((∏ j, q j : ℕ) : ℚ) = ((∏ j ∈ univ.erase i, q j : ℕ) : ℚ) * (q i : ℚ) := by
      exact_mod_cast h1.symm
    show ((∏ j, q j : ℕ) : ℚ) * v i = ((p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) : ℤ) : ℚ)
    have h3 : (q i : ℚ) * ((p i : ℚ) / (q i : ℚ)) = (p i : ℚ) := by field_simp
    rw [h2, hpq i, Int.cast_mul, Int.cast_natCast, mul_assoc, h3]
    exact mul_comm _ _
  · intro i
    have h1 : ∏ j ∈ univ.erase i, q j ≤ H ^ (Fintype.card I - 1) := by
      have h := prod_le_pow_card (univ.erase i) q H fun i _ => hqH i
      rwa [card_erase_of_mem (mem_univ i), card_univ] at h
    have h2 : ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) ≤ (H : ℤ) ^ (Fintype.card I - 1) := by
      exact_mod_cast h1
    have h3 : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have h4 : (0 : ℤ) ≤ ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) := Int.natCast_nonneg _
    have h5 : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg _
    calc |p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ)|
        = |p i| * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) := by rw [abs_mul, abs_of_nonneg h4]
      _ ≤ (H : ℤ) * (H : ℤ) ^ (Fintype.card I - 1) := mul_le_mul (hpH i) h2 h4 h5
      _ = (H : ℤ) ^ (Fintype.card I - 1 + 1) := by rw [pow_succ]; ring
      _ = (H : ℤ) ^ Fintype.card I := by rw [Nat.sub_add_cancel h3]

/-! ### The Gram matrix -/

/-- The Gram system of independent rational vectors has no kernel. -/
theorem gram_inj {n : ℕ} (v : Fin n → I → ℚ) (hli : LinearIndependent ℚ v) (x : Fin n → ℚ)
    (h : ∀ j, ∑ i, v j i * ∑ k, x k * v k i = 0) : ∀ j, x j = 0 := by
  have h1 : ∑ i, (∑ k, x k * v k i) * (∑ k, x k * v k i) = 0 := by
    calc ∑ i, (∑ k, x k * v k i) * (∑ k, x k * v k i)
        = ∑ i, ∑ j, x j * (v j i * ∑ k, x k * v k i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, x j * (v j i * ∑ k, x k * v k i) := sum_comm
      _ = ∑ j, x j * ∑ i, v j i * ∑ k, x k * v k i :=
          sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      _ = 0 := sum_eq_zero fun j _ => by rw [h j, mul_zero]
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (∑ k, x k * v k i)).mp h1
  have h3 : ∑ k, x k • v k = 0 := by
    funext i
    rw [Finset.sum_apply]
    show ∑ k, x k * v k i = 0
    exact mul_self_eq_zero.mp (h2 i (mem_univ i))
  exact Fintype.linearIndependent_iff.mp hli x h3

/-- The integer Gram matrix. -/
def gram {n : ℕ} (w : Fin n → I → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => ∑ i, w j i * w k i

theorem gram_mulVec {n : ℕ} (w : Fin n → I → ℤ) (x : Fin n → ℤ) (j : Fin n) :
    (gram w).mulVec x j = ∑ i, w j i * ∑ k, x k * w k i := by
  show ∑ k, (∑ i, w j i * w k i) * x k = _
  calc ∑ k, (∑ i, w j i * w k i) * x k = ∑ k, ∑ i, w j i * w k i * x k :=
        sum_congr rfl fun k _ => sum_mul _ _ _
    _ = ∑ i, ∑ k, w j i * w k i * x k := sum_comm
    _ = ∑ i, w j i * ∑ k, x k * w k i := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

theorem gram_det_ne {n : ℕ} (w : Fin n → I → ℤ)
    (hli : LinearIndependent ℚ fun j i => (w j i : ℚ)) : (gram w).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hx
  have h := gram_inj (fun j i => (w j i : ℚ)) hli (fun k => (x k : ℚ)) (by
    intro j
    have h1 : ∑ i, w j i * ∑ k, x k * w k i = 0 := by
      have h2 := congrFun hGx j
      rw [gram_mulVec] at h2
      exact h2
    exact_mod_cast h1)
  funext j
  have h1 := h j
  show x j = 0
  exact_mod_cast h1

/-- Entries of the Gram system are at most `d B²`. -/
theorem pairing_bound {B : ℤ} (hB : 0 ≤ B) {x y : I → ℤ} (hx : ∀ i, |x i| ≤ B)
    (hy : ∀ i, |y i| ≤ B) : |∑ i, x i * y i| ≤ (Fintype.card I : ℤ) * (B * B) := by
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, B * B := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hB
    _ = (Fintype.card I : ℤ) * (B * B) := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem det_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {E : ℤ} (h : ∀ i j, |A i j| ≤ E) :
    |A.det| ≤ (n.factorial : ℤ) * E ^ n := by
  have h1 := Matrix.det_le (A := A) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := E) h
  rw [Fintype.card_fin, nsmul_eq_mul] at h1
  exact h1

/-- Cramer's rule for integer vectors. -/
theorem integer_cramer {n : ℕ} (w : Fin n → I → ℤ)
    (hli : LinearIndependent ℚ fun j i => (w j i : ℚ)) {B : ℤ} (hB : 0 ≤ B)
    (hw : ∀ j i, |w j i| ≤ B) (u : I → ℤ) (hu : ∀ i, |u i| ≤ B) (x : Fin n → ℚ)
    (hx : ∀ i, ∑ j, x j * (w j i : ℚ) = (u i : ℚ)) :
    ∃ (Δ : ℤ) (y : Fin n → ℤ), Δ ≠ 0 ∧ (∀ j, (Δ : ℚ) * x j = (y j : ℚ)) ∧
      |Δ| ≤ (n.factorial : ℤ) * ((Fintype.card I : ℤ) * (B * B)) ^ n ∧
      ∀ j, |y j| ≤ (n.factorial : ℤ) * ((Fintype.card I : ℤ) * (B * B)) ^ n := by
  have hG : ∀ j k, |gram w j k| ≤ (Fintype.card I : ℤ) * (B * B) :=
    fun j k => pairing_bound hB (hw j) (hw k)
  let ρ : Fin n → ℤ := fun k => ∑ i, w k i * u i
  have hρ : ∀ k, |ρ k| ≤ (Fintype.card I : ℤ) * (B * B) := fun k => pairing_bound hB (hw k) hu
  refine ⟨(gram w).det, Matrix.cramer (gram w) ρ, gram_det_ne w hli, ?_, det_bound hG, ?_⟩
  · have hy : ∀ j, ∑ i, w j i * ∑ k, Matrix.cramer (gram w) ρ k * w k i =
        (gram w).det * ρ j := by
      intro j
      have h := congrFun (Matrix.mulVec_cramer (gram w) ρ) j
      rw [gram_mulVec] at h
      exact h
    have hz := gram_inj (fun j i => (w j i : ℚ)) hli
      (fun k => ((gram w).det : ℚ) * x k - (Matrix.cramer (gram w) ρ k : ℚ)) (by
        intro j
        have h1 : ∀ i, ∑ k, (((gram w).det : ℚ) * x k - (Matrix.cramer (gram w) ρ k : ℚ)) *
            (w k i : ℚ) = ((gram w).det : ℚ) * (u i : ℚ) -
              ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ) := by
          intro i
          rw [← hx i, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
        have h2 : ∑ i, (w j i : ℚ) * ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ) =
            ((gram w).det : ℚ) * ∑ i, (w j i : ℚ) * (u i : ℚ) := by
          have h : ∑ i, w j i * ∑ k, Matrix.cramer (gram w) ρ k * w k i =
              (gram w).det * ∑ i, w j i * u i := hy j
          exact_mod_cast h
        calc ∑ i, (w j i : ℚ) * ∑ k, (((gram w).det : ℚ) * x k -
                (Matrix.cramer (gram w) ρ k : ℚ)) * (w k i : ℚ)
            = ∑ i, (((gram w).det : ℚ) * ((w j i : ℚ) * (u i : ℚ)) -
                (w j i : ℚ) * ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ)) := by
              refine sum_congr rfl fun i _ => ?_
              rw [h1 i]
              ring
          _ = 0 := by rw [sum_sub_distrib, h2, ← mul_sum, sub_self])
    intro j
    exact sub_eq_zero.mp (hz j)
  · intro j
    rw [Matrix.cramer_apply]
    refine det_bound fun i k => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hρ i
    · exact hG i k

/-! ### Bounded coefficients in a rational span -/

/-- The constant in dimension `d` and height `H`. -/
def cst (d H : ℕ) : ℕ :=
  H ^ d * (H ^ d * (d.factorial * ((d + 1) * (H ^ d * H ^ d)) ^ d))

/-- **Quantitative Cramer rule.**  `φ` gives the coordinates of the ambient space `V`. -/
theorem bounded_combination {V : Type*} [AddCommGroup V] [Module ℚ V]
    (φ : V →ₗ[ℚ] (I → ℚ)) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H) (S : Set V)
    (hS : ∀ v ∈ S, VH H (φ v)) {a : V} (ha : VH H (φ a)) (haS : a ∈ Submodule.span ℚ S) :
    ∃ (n : ℕ) (v : Fin n → V) (b : Fin n → ℚ) (q : ℕ) (c : Fin n → ℤ),
      n ≤ Fintype.card I ∧ (∀ j, v j ∈ S) ∧ (∑ j, b j • v j) = a ∧ 0 < q ∧
      q ≤ cst (Fintype.card I) H ∧ (∀ j, (q : ℚ) * b j = (c j : ℚ)) ∧
      ∀ j, |b j| ≤ (cst (Fintype.card I) H : ℚ) := by
  haveI : Module.Finite ℚ V := Module.Finite.of_injective φ hφ
  obtain ⟨s, hsS, hspan, hli⟩ := exists_linearIndependent ℚ S
  have hfin : s.Finite := hli.setFinite
  lift s to Finset V using hfin
  rw [← hspan] at haS
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp haS
  -- enumerate the independent subset
  let e := s.equivFin
  let v : Fin s.card → V := fun j => ((e.symm j : s) : V)
  have hvli : LinearIndependent ℚ v := 
    hli.comp (fun j => ⟨((e.symm j : s) : V), Finset.mem_coe.mpr (e.symm j).2⟩) (by
      intro j k hjk
      exact e.symm.injective (Subtype.ext (congrArg Subtype.val hjk)))
  have hvS : ∀ j, v j ∈ S := fun j => hsS (Finset.mem_coe.mpr (e.symm j).2)
  have hsum : ∑ j, f (v j) • v j = a := by
    have h1 : ∑ j, f (v j) • v j = ∑ x : s, f (x : V) • (x : V) :=
      Equiv.sum_comp e.symm fun x : s => f (x : V) • (x : V)
    rw [h1, Finset.sum_coe_sort s fun x => f x • x]
    exact hf
  have hφli : LinearIndependent ℚ fun j => φ (v j) :=
    hvli.map' φ (LinearMap.ker_eq_bot.mpr hφ)
  have hn : s.card ≤ Fintype.card I := by
    have h := hφli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
  -- clear denominators
  have hcl := fun j => clear_denoms (hS (v j) (hvS j))
  choose D w hD0 hDH hDw hwH using hcl
  obtain ⟨Da, u, hDa0, hDaH, hDau, huH⟩ := clear_denoms ha
  have hD0' : ∀ j, (D j : ℚ) ≠ 0 := fun j => by exact_mod_cast (hD0 j).ne'
  have hwli : LinearIndependent ℚ fun j i => (w j i : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := Fintype.linearIndependent_iff.mp hφli (fun j => g j * (D j : ℚ)) (by
      rw [← hg]
      refine sum_congr rfl fun j _ => ?_
      funext i
      show g j * (D j : ℚ) * φ (v j) i = g j * (w j i : ℚ)
      rw [← hDw j i, mul_assoc]) j
    exact (mul_eq_zero.mp h1).resolve_right (hD0' j)
  have hB0 : (0 : ℤ) ≤ (H : ℤ) ^ Fintype.card I := by positivity
  obtain ⟨Δ, y, hΔ0, hΔy, hΔb, hyb⟩ := integer_cramer w hwli hB0 hwH u huH
    (fun j => (Da : ℚ) * f (v j) / (D j : ℚ)) (by
      intro i
      have h1 : φ a i = ∑ j, f (v j) * φ (v j) i := by
        rw [← hsum, map_sum, Finset.sum_apply]
        exact sum_congr rfl fun j _ => congrFun (map_smul φ (f (v j)) (v j)) i
      rw [← hDau i, h1, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← hDw j i, div_mul_eq_mul_div, div_eq_iff (hD0' j)]
      ring)
  -- a uniform bound for the two determinants
  have hFnat : s.card.factorial * (Fintype.card I * (H ^ Fintype.card I * H ^ Fintype.card I)) ^
      s.card ≤ (Fintype.card I).factorial *
        ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ Fintype.card I := by
    have hHd : 1 ≤ H ^ Fintype.card I := Nat.one_le_pow _ _ hH
    have h1 : 1 ≤ (Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHd hHd)
    refine Nat.mul_le_mul (Nat.factorial_le hn) ?_
    calc (Fintype.card I * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ s.card
        ≤ ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ s.card :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
      _ ≤ _ := Nat.pow_le_pow_right h1 hn
  set Fb : ℕ := (Fintype.card I).factorial *
    ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ Fintype.card I with hFb
  have hFint : ((s.card.factorial : ℕ) : ℤ) *
      ((Fintype.card I : ℤ) * ((H : ℤ) ^ Fintype.card I * (H : ℤ) ^ Fintype.card I)) ^ s.card ≤
        (Fb : ℤ) := by exact_mod_cast hFnat
  have hHd : 1 ≤ H ^ Fintype.card I := Nat.one_le_pow _ _ hH
  have hcst : cst (Fintype.card I) H = H ^ Fintype.card I * (H ^ Fintype.card I * Fb) := rfl
  have hΔn : Δ.natAbs ≤ Fb := by
    have h := hΔb.trans hFint
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hyn : ∀ j, (y j).natAbs ≤ Fb := by
    intro j
    have h := (hyb j).trans hFint
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hΔpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ0
  -- the sign of the determinant
  obtain ⟨σ, hσ, hσΔ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ((Δ.natAbs : ℕ) : ℤ) = σ * Δ := by
    rcases Int.natAbs_eq Δ with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have hσabs : |σ| = 1 := by
    rcases hσ with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hqb : ∀ j, ((Δ.natAbs * Da : ℕ) : ℚ) * f (v j) = ((σ * ((D j : ℤ) * y j) : ℤ) : ℚ) := by
    intro j
    have h1 : ((Δ.natAbs : ℕ) : ℚ) = (σ : ℚ) * (Δ : ℚ) := by
      have h := congrArg (fun z : ℤ => (z : ℚ)) hσΔ
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    have h2 : (Δ : ℚ) * ((Da : ℚ) * f (v j)) = (D j : ℚ) * (y j : ℚ) := by
      have h3 : (Δ : ℚ) * ((Da : ℚ) * f (v j) / (D j : ℚ)) = (y j : ℚ) := hΔy j
      have h4 := hD0' j
      rw [← h3]
      field_simp
    rw [Nat.cast_mul, h1, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← h2]
    ring
  have hqpos : 0 < Δ.natAbs * Da := Nat.mul_pos hΔpos hDa0
  refine ⟨s.card, v, fun j => f (v j), Δ.natAbs * Da, fun j => σ * ((D j : ℤ) * y j),
    hn, hvS, hsum, hqpos, ?_, hqb, ?_⟩
  · rw [hcst]
    calc Δ.natAbs * Da ≤ Fb * H ^ Fintype.card I := Nat.mul_le_mul hΔn hDaH
      _ = 1 * (H ^ Fintype.card I * Fb) := by ring
      _ ≤ H ^ Fintype.card I * (H ^ Fintype.card I * Fb) := Nat.mul_le_mul_right _ hHd
  · intro j
    have hq1 : (1 : ℚ) ≤ ((Δ.natAbs * Da : ℕ) : ℚ) := by exact_mod_cast hqpos
    have h1 : |f (v j)| ≤ |((Δ.natAbs * Da : ℕ) : ℚ) * f (v j)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ ((Δ.natAbs * Da : ℕ) : ℚ))]
      exact le_mul_of_one_le_left (abs_nonneg _) hq1
    have h2 : |σ * ((D j : ℤ) * y j)| = ((D j * (y j).natAbs : ℕ) : ℤ) := by
      rw [abs_mul, hσabs, one_mul, abs_mul, Int.abs_eq_natAbs (y j), Nat.cast_mul,
        abs_of_nonneg (Int.natCast_nonneg (D j))]
    have h3 : D j * (y j).natAbs ≤ cst (Fintype.card I) H := by
      rw [hcst]
      calc D j * (y j).natAbs ≤ H ^ Fintype.card I * Fb := Nat.mul_le_mul (hDH j) (hyn j)
        _ = 1 * (H ^ Fintype.card I * Fb) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hHd
    have h4 : |((σ * ((D j : ℤ) * y j) : ℤ) : ℚ)| = ((D j * (y j).natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_abs, h2, Int.cast_natCast]
    show |f (v j)| ≤ _
    rw [hqb j, h4] at h1
    exact h1.trans (by exact_mod_cast h3)

theorem one_le_cst (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ cst d H := by
  have h1 : 1 ≤ H ^ d := Nat.one_le_pow _ _ hH
  have h2 : 1 ≤ ((d + 1) * (H ^ d * H ^ d)) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h1 h1))
  exact Nat.mul_pos h1 (Nat.mul_pos h1 (Nat.mul_pos (Nat.factorial_pos d) h2))

end

end TrilinearHilbert.Manuscript.Cramer

/-!
# Orthogonal projections onto rational subspaces, with heights

The determinant step used in Lemma 6.2 (p. 41) and in Lemma 4.3 (p. 18).  For a rational
matrix `S` with entries of height at most `H`, `span_projection` gives the orthogonal
projection `Q` onto its row space: its height is at most `projK d H`, and a real vector on
which all rows are at most `e` has `|Q V| ≤ projK d H * e` (the right-inverse bound).
`log projK` is polynomial in `d` and `log H`.
-/

namespace TrilinearHilbert.Manuscript.Cramer

open Finset Matrix
open scoped Classical

noncomputable section

/-- Height and right-inverse constant in dimension `n` and height `H`. -/
def projK (n H : ℕ) : ℕ :=
  (n + 1) * (n.factorial * ((n + 1) * (H ^ n * H ^ n)) ^ n) * H ^ n

theorem projK_mono {n n' H H' : ℕ} (hn : n ≤ n') (hH : 1 ≤ H) (h : H ≤ H') :
    projK n H ≤ projK n' H' := by
  have h1 : H ^ n ≤ H' ^ n' :=
    (Nat.pow_le_pow_left h n).trans (Nat.pow_le_pow_right (hH.trans h) hn)
  have h2 : 1 ≤ H' ^ n' := Nat.one_le_pow _ _ (hH.trans h)
  have h3 : (n + 1) * (H ^ n * H ^ n) ≤ (n' + 1) * (H' ^ n' * H' ^ n') :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul h1 h1)
  have h4 : 1 ≤ (n' + 1) * (H' ^ n' * H' ^ n') :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h2 h2)
  have h5 : ((n + 1) * (H ^ n * H ^ n)) ^ n ≤ ((n' + 1) * (H' ^ n' * H' ^ n')) ^ n' :=
    (Nat.pow_le_pow_left h3 n).trans (Nat.pow_le_pow_right h4 hn)
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.factorial_le hn) h5)) h1

theorem one_le_projK (n : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ projK n H := by
  have h1 : 1 ≤ H ^ n := Nat.one_le_pow _ _ hH
  have h2 : 1 ≤ ((n + 1) * (H ^ n * H ^ n)) ^ n :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h1 h1))
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos n) h2)) h1

/-- **The constant is quasipolynomial**: a power of `Z` polynomial in the dimension. -/
theorem projK_le {n H Z k : ℕ} (hZ : 1 ≤ Z) (hn : n + 1 ≤ Z) (hH : H ≤ Z ^ k) :
    projK n H ≤ Z ^ (1 + n + (1 + 2 * k * n) * n + k * n) := by
  have h1 : H ^ n ≤ Z ^ (k * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hH n
  have h2 : n.factorial ≤ Z ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  have h3 : ((n + 1) * (H ^ n * H ^ n)) ^ n ≤ Z ^ ((1 + 2 * k * n) * n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ n
    calc (n + 1) * (H ^ n * H ^ n) ≤ Z * (Z ^ (k * n) * Z ^ (k * n)) :=
          Nat.mul_le_mul hn (Nat.mul_le_mul h1 h1)
      _ = Z ^ (1 + 2 * k * n) := by ring
  calc projK n H ≤ Z * (Z ^ n * Z ^ ((1 + 2 * k * n) * n)) * Z ^ (k * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul h2 h3)) h1
    _ = Z ^ (1 + n + (1 + 2 * k * n) * n + k * n) := by
        rw [pow_add, pow_add, pow_add, pow_one]
        ring

variable {I m : Type*} [Fintype I] [Fintype m]

/-- **Rational orthogonal projection onto a row space.** -/
theorem span_projection (S : Matrix m I ℚ) {H : ℕ} (hH : 1 ≤ H) (hS : ∀ a i, BH H (S a i)) :
    ∃ (Q : Matrix I I ℚ) (M : Matrix m I ℚ), Qᵀ = Q ∧ Q * Q = Q ∧ S * Q = S ∧ Q = Sᵀ * M ∧
      (∀ i k, BH (projK (Fintype.card I) H) (Q i k)) ∧
      ∀ (V : I → ℝ) (e : ℝ), 0 ≤ e → (∀ a, |∑ i, (S a i : ℝ) * V i| ≤ e) →
        ∀ i, |∑ k, (Q i k : ℝ) * V k| ≤ (projK (Fintype.card I) H : ℝ) * e := by
  -- an independent spanning set of rows
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range fun a => S a)
  have hfin : t.Finite := hli.setFinite
  lift t to Finset (I → ℚ) using hfin
  let e := t.equivFin
  let v : Fin t.card → (I → ℚ) := fun j => ((e.symm j : t) : I → ℚ)
  have hvli : LinearIndependent ℚ v :=
    hli.comp (fun j => ⟨((e.symm j : t) : I → ℚ), Finset.mem_coe.mpr (e.symm j).2⟩) (by
      intro j k hjk
      exact e.symm.injective (Subtype.ext (congrArg Subtype.val hjk)))
  have hvS : ∀ j, ∃ a, S a = v j := fun j => htS (Finset.mem_coe.mpr (e.symm j).2)
  choose ro hro using hvS
  have hn : t.card ≤ Fintype.card I := by
    have h := hvli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
  -- clear denominators
  have hcl := fun j => clear_denoms (v := v j) (H := H) (fun i => by
    rw [← hro j]
    exact hS (ro j) i)
  choose D w hD0 hDH hDw hwH using hcl
  have hD0' : ∀ j, (D j : ℚ) ≠ 0 := fun j => by exact_mod_cast (hD0 j).ne'
  have hwli : LinearIndependent ℚ fun j i => (w j i : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := Fintype.linearIndependent_iff.mp hvli (fun j => g j * (D j : ℚ)) (by
      rw [← hg]
      refine sum_congr rfl fun j _ => ?_
      funext i
      show g j * (D j : ℚ) * v j i = g j * (w j i : ℚ)
      rw [← hDw j i, mul_assoc]) j
    exact (mul_eq_zero.mp h1).resolve_right (hD0' j)
  -- every row is a combination of the integer vectors
  have hrow : ∀ a, ∃ g : Fin t.card → ℚ, ∀ i, S a i = ∑ j, g j * (w j i : ℚ) := by
    intro a
    have h1 : S a ∈ Submodule.span ℚ (t : Set (I → ℚ)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp h1
    refine ⟨fun j => f (v j) / (D j : ℚ), fun i => ?_⟩
    have h2 : ∑ j, f (v j) • v j = S a := by
      have h3 : ∑ j, f (v j) • v j = ∑ x : t, f (x : I → ℚ) • (x : I → ℚ) :=
        Equiv.sum_comp e.symm fun x : t => f (x : I → ℚ) • (x : I → ℚ)
      rw [h3, Finset.sum_coe_sort t fun x => f x • x]
      exact hf
    have h4 : S a i = ∑ j, f (v j) * v j i := by
      rw [← h2, Finset.sum_apply]
      rfl
    rw [h4]
    refine sum_congr rfl fun j _ => ?_
    have h5 := hD0' j
    rw [← hDw j i]
    field_simp
  -- Cramer coefficients of the coordinate vectors
  set Δ : ℤ := (gram w).det with hΔdef
  have hΔ : Δ ≠ 0 := gram_det_ne w hwli
  have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  let x : I → Fin t.card → ℤ := fun k => Matrix.cramer (gram w) fun l => w l k
  have hx : ∀ l k, ∑ i, w l i * ∑ j, x k j * w j i = Δ * w l k := by
    intro l k
    have h := congrFun (Matrix.mulVec_cramer (gram w) fun l => w l k) l
    rw [gram_mulVec] at h
    exact h
  let q : I → I → ℤ := fun i k => ∑ j, x k j * w j i
  let Q : Matrix I I ℚ := Matrix.of fun i k => (q i k : ℚ) / (Δ : ℚ)
  have hQ : ∀ i k, Q i k = ∑ j, (x k j : ℚ) / (Δ : ℚ) * (w j i : ℚ) := by
    intro i k
    show ((∑ j, x k j * w j i : ℤ) : ℚ) / (Δ : ℚ) = _
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]
    ring
  have hwQ : ∀ l k, ∑ i, (w l i : ℚ) * Q i k = (w l k : ℚ) := by
    intro l k
    have h1 : ∑ i, (w l i : ℚ) * (q i k : ℚ) = (Δ : ℚ) * (w l k : ℚ) := by
      have h := hx l k
      exact_mod_cast h
    calc ∑ i, (w l i : ℚ) * Q i k = ∑ i, (w l i : ℚ) * (q i k : ℚ) / (Δ : ℚ) :=
          sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
      _ = (Δ : ℚ) * (w l k : ℚ) / (Δ : ℚ) := by rw [← sum_div, h1]
      _ = (w l k : ℚ) := mul_div_cancel_left₀ _ hΔq
  have hQQ : ∀ k l, ∑ i, Q i k * Q i l = Q l k := by
    intro k l
    calc ∑ i, Q i k * Q i l
        = ∑ i, ∑ j, (x k j : ℚ) / (Δ : ℚ) * ((w j i : ℚ) * Q i l) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hQ i k, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, (x k j : ℚ) / (Δ : ℚ) * ((w j i : ℚ) * Q i l) := sum_comm
      _ = ∑ j, (x k j : ℚ) / (Δ : ℚ) * (w j l : ℚ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hwQ j l]
      _ = Q l k := (hQ l k).symm
  have hsym : ∀ i k, Q i k = Q k i := by
    intro i k
    rw [← hQQ k i, ← hQQ i k]
    exact sum_congr rfl fun j _ => mul_comm _ _
  -- determinant bounds
  set n := Fintype.card I with hndef
  have hHn : 1 ≤ H ^ n := Nat.one_le_pow _ _ hH
  have hB0 : (0 : ℤ) ≤ (H : ℤ) ^ n := by positivity
  set Fb : ℕ := n.factorial * ((n + 1) * (H ^ n * H ^ n)) ^ n with hFb
  have hFbnat : t.card.factorial * (n * (H ^ n * H ^ n)) ^ t.card ≤ Fb := by
    have h1 : 1 ≤ (n + 1) * (H ^ n * H ^ n) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHn hHn)
    refine Nat.mul_le_mul (Nat.factorial_le hn) ?_
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right h1 hn)
  have hFint : ((t.card.factorial : ℕ) : ℤ) *
      ((n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n)) ^ t.card ≤ (Fb : ℤ) := by exact_mod_cast hFbnat
  have hG : ∀ j k, |gram w j k| ≤ (n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n) :=
    fun j k => pairing_bound hB0 (hwH j) (hwH k)
  have hΔb : |Δ| ≤ (Fb : ℤ) := (det_bound hG).trans hFint
  -- the right-hand sides are entries of `w`, also below `n B²` since `n ≥ 1`
  have hxb : ∀ k j, |x k j| ≤ (Fb : ℤ) := by
    intro k j
    have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨k⟩
    have hent : ∀ l, |w l k| ≤ (n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n) := by
      intro l
      refine (hwH l k).trans ?_
      have h1 : H ^ n ≤ n * (H ^ n * H ^ n) := by
        calc H ^ n = 1 * (H ^ n * 1) := by ring
          _ ≤ n * (H ^ n * H ^ n) := Nat.mul_le_mul hn1 (Nat.mul_le_mul_left _ hHn)
      exact_mod_cast h1
    have h : |Matrix.cramer (gram w) (fun l => w l k) j| ≤ (t.card.factorial : ℤ) *
        ((n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n)) ^ t.card := by
      rw [Matrix.cramer_apply]
      refine det_bound fun i l => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact hent i
      · exact hG i l
    exact h.trans hFint
  have hK : projK n H = (n + 1) * Fb * H ^ n := rfl
  have hFb1 : 1 ≤ Fb := by
    have h1 : 1 ≤ ((n + 1) * (H ^ n * H ^ n)) ^ n :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHn hHn))
    exact Nat.mul_pos (Nat.factorial_pos n) h1
  have hsumK : (t.card : ℤ) * ((Fb : ℤ) * (H : ℤ) ^ n) ≤ (projK n H : ℤ) := by
    have h1 : t.card * (Fb * H ^ n) ≤ projK n H := by
      rw [hK, mul_assoc (n + 1) Fb]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h1
  let M : Matrix m I ℚ := Matrix.of fun a k =>
    ∑ j, if ro j = a then (x k j : ℚ) / (Δ : ℚ) * (D j : ℚ) else 0
  refine ⟨Q, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i k
    show Q k i = Q i k
    exact hsym k i
  · ext i k
    rw [Matrix.mul_apply]
    calc ∑ j, Q i j * Q j k = ∑ j, Q j i * Q j k :=
          sum_congr rfl fun j _ => by rw [hsym i j]
      _ = Q k i := hQQ i k
      _ = Q i k := hsym k i
  · ext a k
    rw [Matrix.mul_apply]
    obtain ⟨g, hg⟩ := hrow a
    calc ∑ i, S a i * Q i k = ∑ i, ∑ j, g j * ((w j i : ℚ) * Q i k) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hg i, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, g j * ((w j i : ℚ) * Q i k) := sum_comm
      _ = ∑ j, g j * (w j k : ℚ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hwQ j k]
      _ = S a k := (hg k).symm
  · ext i k
    rw [Matrix.mul_apply, hQ i k]
    have h1 : ∀ a, Sᵀ i a * M a k =
        ∑ j, if ro j = a then S a i * ((x k j : ℚ) / (Δ : ℚ) * (D j : ℚ)) else 0 := by
      intro a
      show S a i * (∑ j, if ro j = a then (x k j : ℚ) / (Δ : ℚ) * (D j : ℚ) else 0) = _
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · exact mul_zero _
    rw [sum_congr rfl fun a _ => h1 a, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (mem_univ _), hro j, ← hDw j i]
    ring
  · intro i k
    have h1 : |q i k| ≤ (projK n H : ℤ) := by
      calc |∑ j, x k j * w j i| ≤ ∑ j, |x k j * w j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin t.card, (Fb : ℤ) * (H : ℤ) ^ n := sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hxb k j) (hwH j i) (abs_nonneg _) (Int.natCast_nonneg _)
        _ = (t.card : ℤ) * ((Fb : ℤ) * (H : ℤ) ^ n) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := hsumK
    have h2 : Δ.natAbs ≤ projK n H := by
      have h3 : Δ.natAbs ≤ Fb := by
        rw [Int.abs_eq_natAbs] at hΔb
        exact_mod_cast hΔb
      have h4 : Fb ≤ projK n H := by
        rw [hK]
        calc Fb = 1 * Fb * 1 := by ring
          _ ≤ (n + 1) * Fb * H ^ n := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hHn
      exact h3.trans h4
    -- move the sign of the determinant to the numerator
    rcases le_or_gt 0 Δ with h0 | h0
    · refine ⟨q i k, Δ.natAbs, Int.natAbs_pos.mpr hΔ, h2, h1, ?_⟩
      have h5 : ((Δ.natAbs : ℕ) : ℤ) = Δ := Int.natAbs_of_nonneg h0
      have h6 : ((Δ.natAbs : ℕ) : ℚ) = (Δ : ℚ) := by
        have h := congrArg (fun z : ℤ => (z : ℚ)) h5
        simpa only [Int.cast_natCast] using h
      rw [h6]
      rfl
    · refine ⟨-q i k, Δ.natAbs, Int.natAbs_pos.mpr hΔ, h2, by rwa [abs_neg], ?_⟩
      have h5 : ((Δ.natAbs : ℕ) : ℤ) = -Δ := by omega
      have h6 : ((Δ.natAbs : ℕ) : ℚ) = -(Δ : ℚ) := by
        have h := congrArg (fun z : ℤ => (z : ℚ)) h5
        simpa only [Int.cast_natCast, Int.cast_neg] using h
      rw [h6, Int.cast_neg, neg_div_neg_eq]
      rfl
  · intro V e he hV i
    have hw : ∀ j, |∑ k, (w j k : ℝ) * V k| ≤ (H : ℝ) ^ n * e := by
      intro j
      have h1 : ∀ k, (w j k : ℝ) = (D j : ℝ) * (S (ro j) k : ℝ) := by
        intro k
        have h2 := hDw j k
        rw [← hro j] at h2
        exact_mod_cast h2.symm
      have h3 : ∑ k, (w j k : ℝ) * V k = (D j : ℝ) * ∑ k, (S (ro j) k : ℝ) * V k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [h1 k, mul_assoc]
      have h4 : (D j : ℝ) ≤ (H : ℝ) ^ n := by exact_mod_cast hDH j
      rw [h3, abs_mul, abs_of_nonneg (Nat.cast_nonneg (D j))]
      exact mul_le_mul h4 (hV (ro j)) (abs_nonneg _) (by positivity)
    have hΔ1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
      have h1 : 1 ≤ |Δ| := Int.one_le_abs hΔ
      exact_mod_cast h1
    have h1 : ∑ k, (Q i k : ℝ) * V k =
        ∑ j, (x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k := by
      have h2 : ∀ k, (Q i k : ℝ) = ∑ j, (x i j : ℝ) / (Δ : ℝ) * (w j k : ℝ) := by
        intro k
        have h3 : Q i k = ∑ j, (x i j : ℚ) / (Δ : ℚ) * (w j k : ℚ) := by
          rw [hsym i k]
          exact hQ k i
        rw [h3]
        push_cast
        rfl
      calc ∑ k, (Q i k : ℝ) * V k
          = ∑ k, ∑ j, (x i j : ℝ) / (Δ : ℝ) * ((w j k : ℝ) * V k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [h2 k, sum_mul]
            exact sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = ∑ j, ∑ k, (x i j : ℝ) / (Δ : ℝ) * ((w j k : ℝ) * V k) := sum_comm
        _ = _ := sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    rw [h1]
    calc |∑ j, (x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k|
        ≤ ∑ j, |(x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin t.card, (Fb : ℝ) * ((H : ℝ) ^ n * e) := sum_le_sum fun j _ => by
          rw [abs_mul, abs_div]
          have h2 : |(x i j : ℝ)| ≤ (Fb : ℝ) := by exact_mod_cast hxb i j
          have h3 : |(x i j : ℝ)| / |(Δ : ℝ)| ≤ (Fb : ℝ) :=
            (div_le_self (abs_nonneg _) hΔ1).trans h2
          exact mul_le_mul h3 (hw j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((t.card : ℝ) * ((Fb : ℝ) * (H : ℝ) ^ n)) * e := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (projK n H : ℝ) * e := by
          refine mul_le_mul_of_nonneg_right ?_ he
          exact_mod_cast hsumK

end

end TrilinearHilbert.Manuscript.Cramer

/-!
# Definition 4.1 and Lemma 4.2 of the manuscript (pp. 15-16)

A quadratic chart atom on horizontal coordinates indexed by a finite type `ι`:

  `φ(y) = c e(λy² + βy) ∑_{n ∈ ℤ^ι} χ(θy - n) e((θy)ᵀ C (θy - n))`.

The series is an infinite sum (`tsum`); for compactly supported `χ` only finitely many
terms are nonzero (`term_support`).

Lemma 4.2, exact identities:
* `eval_conj`: complex conjugation;
* `eval_scale`: rescaling of the argument;
* `eval_translate`: translation, with the decomposition `a = m₀ + a₀`, `m₀ ∈ P ℤ^ι`,
  `0 ≤ a₀ < P`, exactly as on p. 16; the new amplitude has support radius `R + P`
  and the same supremum (`translate_support`, `translate_norm`);
* `eval_mul`: the product of two atoms, by the direct sum of the horizontal coordinates
  and the block diagonal matrix;
* `exists_period`: a period `P ≤ H^(d²)` clearing the denominators of `C`.

The Gevrey bounds of the new amplitudes are in `Section04/Theorem4_7.lean`, charts in several variables in
`Section05/Lemma5_7_Scales.lean`.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset Complex
open scoped Classical Real

noncomputable section

/-! ### The phase `e(t) = exp(2πit)` -/

def ep (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * I)

theorem ep_add (s t : ℝ) : ep (s + t) = ep s * ep t := by
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ep_norm (t : ℝ) : ‖ep t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ep_int (z : ℤ) : ep (z : ℝ) = 1 := by
  unfold ep
  have h := Complex.exp_int_mul_two_pi_mul_I z
  rw [← h]
  congr 1
  push_cast
  ring

theorem ep_zero : ep 0 = 1 := by
  have h := ep_int 0
  rwa [Int.cast_zero] at h

theorem ep_neg (t : ℝ) : (starRingEnd ℂ) (ep t) = ep (-t) := by
  unfold ep
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem ep_sub_int (t : ℝ) (z : ℤ) : ep (t - z) = ep t := by
  rw [sub_eq_add_neg, ep_add, ← Int.cast_neg, ep_int, mul_one]

/-! ### Atoms -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `xᵀ C y` for a rational matrix and real vectors. -/
def qf (C : Matrix ι ι ℚ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * ((C i j : ℝ) * y j)

theorem qf_add_left (C : Matrix ι ι ℚ) (x x' y : ι → ℝ) :
    qf C (x + x') y = qf C x y + qf C x' y := by
  unfold qf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show (x i + x' i) * _ = _
  ring

theorem qf_add_right (C : Matrix ι ι ℚ) (x y y' : ι → ℝ) :
    qf C x (y + y') = qf C x y + qf C x y' := by
  unfold qf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show x i * ((C i j : ℝ) * (y j + y' j)) = _
  ring

theorem qf_sub_right (C : Matrix ι ι ℚ) (x y y' : ι → ℝ) :
    qf C x (y - y') = qf C x y - qf C x y' := by
  have h := qf_add_right C x (y - y') y'
  rw [sub_add_cancel] at h
  linarith

theorem qf_neg (C : Matrix ι ι ℚ) (x y : ι → ℝ) : qf (-C) x y = -qf C x y := by
  unfold qf
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  show x i * ((((-C) i j : ℚ)) * y j) = -(x i * ((C i j : ℝ) * y j))
  have e : (-C) i j = -(C i j) := rfl
  rw [e, Rat.cast_neg]
  ring

/-- Lattice points as real vectors. -/
def lat (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)

theorem lat_add (n m : ι → ℤ) : lat (n + m) = lat n + lat m := by
  funext i
  show ((n i + m i : ℤ) : ℝ) = (n i : ℝ) + (m i : ℝ)
  push_cast
  rfl

/-- One summand at horizontal position `u`. -/
def termU (χ : (ι → ℝ) → ℂ) (C : Matrix ι ι ℚ) (u : ι → ℝ) (n : ι → ℤ) : ℂ :=
  χ (u - lat n) * ep (qf C u (u - lat n))

/-- Data of a quadratic chart atom, Definition 4.1. -/
structure Atom (ι : Type*) [Fintype ι] where
  lam : ℝ
  β : ℝ
  θ : ι → ℝ
  C : Matrix ι ι ℚ
  χ : (ι → ℝ) → ℂ
  c : ℂ

/-- The horizontal position `θ y`. -/
def Atom.hv (a : Atom ι) (y : ℝ) : ι → ℝ := fun i => a.θ i * y

/-- The atom as a function. -/
def Atom.eval (a : Atom ι) (y : ℝ) : ℂ :=
  a.c * ep (a.lam * y ^ 2 + a.β * y) * ∑' n, termU a.χ a.C (a.hv y) n

/-- The amplitude vanishes outside the cube of radius `R`. -/
def Supp (χ : (ι → ℝ) → ℂ) (R : ℝ) : Prop := ∀ x, χ x ≠ 0 → ∀ i, |x i| ≤ R

/-- The lattice points within distance `R` of `u`. -/
def box (u : ι → ℝ) (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Icc ⌈u i - R⌉ ⌊u i + R⌋

theorem term_support {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) (n : ι → ℤ) (hn : n ∉ box u R) : termU χ C u n = 0 := by
  by_contra h
  apply hn
  have h1 : χ (u - lat n) ≠ 0 := by
    intro h0
    apply h
    unfold termU
    rw [h0, zero_mul]
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨?_, ?_⟩
  · have h2 := abs_le.mp (hχ _ h1 i)
    have h3 : (u - lat n) i = u i - (n i : ℝ) := rfl
    rw [h3] at h2
    exact Int.ceil_le.mpr (by linarith [h2.2])
  · have h2 := abs_le.mp (hχ _ h1 i)
    have h3 : (u - lat n) i = u i - (n i : ℝ) := rfl
    rw [h3] at h2
    exact Int.le_floor.mpr (by linarith [h2.1])

theorem summable_term {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) : Summable fun n => ‖termU χ C u n‖ :=
  summable_of_ne_finset_zero (s := box u R) fun n hn => by
    rw [term_support hχ C u n hn, norm_zero]

/-- The series is a finite sum. -/
theorem tsum_term {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) : ∑' n, termU χ C u n = ∑ n ∈ box u R, termU χ C u n :=
  tsum_eq_sum fun n hn => term_support hχ C u n hn

/-! ### Conjugation -/

def Atom.conj (a : Atom ι) : Atom ι :=
  { lam := -a.lam, β := -a.β, θ := a.θ, C := -a.C,
    χ := fun x => (starRingEnd ℂ) (a.χ x), c := (starRingEnd ℂ) a.c }

/-- **Lemma 4.2, conjugation.** -/
theorem eval_conj (a : Atom ι) (y : ℝ) : (starRingEnd ℂ) (a.eval y) = a.conj.eval y := by
  have hterm : ∀ n, (starRingEnd ℂ) (termU a.χ a.C (a.hv y) n) =
      termU a.conj.χ a.conj.C (a.conj.hv y) n := by
    intro n
    unfold termU
    rw [map_mul, ep_neg]
    show _ = (starRingEnd ℂ) (a.χ (a.hv y - lat n)) *
      ep (qf (-a.C) (a.hv y) (a.hv y - lat n))
    rw [qf_neg]
  unfold Atom.eval
  rw [map_mul, map_mul, ep_neg, Complex.conj_tsum]
  rw [tsum_congr hterm]
  show (starRingEnd ℂ) a.c * ep (-(a.lam * y ^ 2 + a.β * y)) * _ =
    (starRingEnd ℂ) a.c * ep (-a.lam * y ^ 2 + -a.β * y) * _
  have e : -(a.lam * y ^ 2 + a.β * y) = -a.lam * y ^ 2 + -a.β * y := by ring
  rw [e]

/-! ### Rescaling -/

def Atom.scale (s : ℝ) (a : Atom ι) : Atom ι :=
  { a with lam := s ^ 2 * a.lam, β := s * a.β, θ := fun i => s * a.θ i }

/-- **Lemma 4.2, rescaling** (only the unrestricted parameters change). -/
theorem eval_scale (s : ℝ) (a : Atom ι) (y : ℝ) : (a.scale s).eval y = a.eval (s * y) := by
  have hv : (a.scale s).hv y = a.hv (s * y) := by
    funext i
    show s * a.θ i * y = a.θ i * (s * y)
    ring
  unfold Atom.eval
  rw [hv]
  show a.c * ep (s ^ 2 * a.lam * y ^ 2 + s * a.β * y) * _ =
    a.c * ep (a.lam * (s * y) ^ 2 + a.β * (s * y)) * _
  have e : s ^ 2 * a.lam * y ^ 2 + s * a.β * y = a.lam * (s * y) ^ 2 + a.β * (s * y) := by ring
  rw [e]
  rfl

/-! ### Translation -/

section Translate

variable (a : Atom ι) (h : ℝ) (P : ℕ)

/-- `k = ⌊θh / P⌋`, so that `m₀ = P k`. -/
def kk : ι → ℤ := fun i => ⌊a.θ i * h / P⌋

/-- `m₀ ∈ P ℤ^ι`. -/
def m0 : ι → ℝ := fun i => (P : ℝ) * (kk a h P i : ℝ)

/-- `a₀ = θh - m₀`. -/
def a0 : ι → ℝ := fun i => a.θ i * h - m0 a h P i

theorem a0_bounds (hP : 0 < P) (i : ι) : 0 ≤ a0 a h P i ∧ a0 a h P i < P := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : ((kk a h P i : ℤ) : ℝ) ≤ a.θ i * h / P := Int.floor_le _
  have h2 : a.θ i * h / P < ((kk a h P i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (P : ℝ) * (kk a h P i : ℝ) ≤ a.θ i * h := by
    rw [le_div_iff₀ hP'] at h1
    linarith
  have h4 : a.θ i * h < (P : ℝ) * (kk a h P i : ℝ) + P := by
    rw [div_lt_iff₀ hP'] at h2
    linarith
  unfold a0 m0
  constructor <;> linarith

/-- The linear coefficient `θ·(C a₀) + m₀·(C θ)` that joins `β`. -/
def lin : ℝ := qf a.C a.θ (a0 a h P) + qf a.C (m0 a h P) a.θ

/-- The translated atom. -/
def Atom.translate : Atom ι :=
  { lam := a.lam
    β := a.β + 2 * a.lam * h + lin a h P
    θ := a.θ
    C := a.C
    χ := fun w => a.χ (w + a0 a h P) * ep (qf a.C (a0 a h P) (w + a0 a h P))
    c := a.c * ep (a.lam * h ^ 2 + a.β * h + qf a.C (m0 a h P) (a0 a h P)) }

variable {a h P}

theorem qf_smul_left (C : Matrix ι ι ℚ) (t : ℝ) (x y : ι → ℝ) :
    qf C (fun i => x i * t) y = t * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem qf_smul_right (C : Matrix ι ι ℚ) (t : ℝ) (x y : ι → ℝ) :
    qf C x (fun j => y j * t) = t * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The pairing of `m₀ ∈ P ℤ^ι` with a lattice point is an integer. -/
theorem qf_m0_int (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * a.C i j = z) (n : ι → ℤ) :
    ∃ z : ℤ, qf a.C (m0 a h P) (lat n) = z := by
  choose z hz using hC
  refine ⟨∑ i, ∑ j, kk a h P i * (z i j * n j), ?_⟩
  push_cast
  unfold qf m0 lat
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : ((z i j : ℤ) : ℝ) = (P : ℝ) * (a.C i j : ℝ) := by
    have e1 : ((z i j : ℤ) : ℚ) = (P : ℚ) * a.C i j := (hz i j).symm
    have e2 : (((z i j : ℤ) : ℚ) : ℝ) = (((P : ℚ) * a.C i j : ℚ) : ℝ) := by rw [e1]
    rw [Rat.cast_intCast] at e2
    rw [e2, Rat.cast_mul, Rat.cast_natCast]
  rw [e]
  ring

/-- **Lemma 4.2, translation.**  If `P C` is integral, translating the argument by `h`
gives an atom with the same `θ`, `C`, `λ`; the change is in `β`, in the constant, and in the
amplitude, which is shifted by the bounded vector `a₀` (`0 ≤ a₀ < P`). -/
theorem eval_translate (hP : 0 < P) (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * a.C i j = z) (y : ℝ) :
    a.eval (y + h) = (a.translate h P).eval y := by
  set u := a.hv y with hu
  set A0 := a0 a h P with hA0
  set M0 := m0 a h P with hM0
  have hshift : a.hv (y + h) = u + M0 + A0 := by
    funext i
    show a.θ i * (y + h) = a.θ i * y + m0 a h P i + (a.θ i * h - m0 a h P i)
    ring
  have hM0lat : M0 = lat fun i => (P : ℤ) * kk a h P i := by
    funext i
    show (P : ℝ) * (kk a h P i : ℝ) = (((P : ℤ) * kk a h P i : ℤ) : ℝ)
    push_cast
    rfl
  -- one summand, after reindexing `n = n' + P k`
  have hterm : ∀ n : ι → ℤ, termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a h P i) =
      termU (a.translate h P).χ a.C u n *
        ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0) := by
    intro n
    have e1 : u + M0 + A0 - lat (n + fun i => (P : ℤ) * kk a h P i) = (u - lat n) + A0 := by
      rw [lat_add, ← hM0lat]
      abel
    obtain ⟨z, hz⟩ := qf_m0_int (a := a) (h := h) hC n
    have e2 : qf a.C (u + M0 + A0) ((u - lat n) + A0) =
        qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 +
          qf a.C A0 ((u - lat n) + A0) - (z : ℝ) := by
      rw [← hz]
      simp only [qf_add_left, qf_add_right, qf_sub_right]
      ring
    have e3 : ep (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 +
          qf a.C A0 ((u - lat n) + A0) - (z : ℝ)) =
        ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0) *
          ep (qf a.C A0 ((u - lat n) + A0)) := by
      rw [ep_sub_int,
        ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0)
          (qf a.C A0 ((u - lat n) + A0)),
        ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u)) (qf a.C M0 A0),
        ep_add (qf a.C u (u - lat n)) (qf a.C u A0 + qf a.C M0 u)]
    unfold termU
    rw [e1, e2, e3]
    show a.χ (u - lat n + A0) * (ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) *
        ep (qf a.C M0 A0) * ep (qf a.C A0 ((u - lat n) + A0))) =
      (a.χ (u - lat n + A0) * ep (qf a.C A0 (u - lat n + A0))) *
        ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)
    ring
  have hsum : ∑' n, termU a.χ a.C (a.hv (y + h)) n =
      (∑' n, termU (a.translate h P).χ a.C u n) *
        (ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)) := by
    rw [hshift, ← Equiv.tsum_eq (Equiv.addRight fun i => (P : ℤ) * kk a h P i)
      (termU a.χ a.C (u + M0 + A0))]
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    show termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a h P i) = _
    rw [hterm n, mul_assoc]
  -- the linear phase
  have hlin : qf a.C u A0 + qf a.C M0 u = lin a h P * y := by
    have e1 : qf a.C u A0 = y * qf a.C a.θ A0 := qf_smul_left a.C y a.θ A0
    have e2 : qf a.C M0 u = y * qf a.C M0 a.θ := qf_smul_right a.C y M0 a.θ
    unfold lin
    rw [← hA0, ← hM0, e1, e2]
    ring
  unfold Atom.eval
  rw [hsum, hlin]
  show a.c * ep (a.lam * (y + h) ^ 2 + a.β * (y + h)) * _ =
    (a.c * ep (a.lam * h ^ 2 + a.β * h + qf a.C M0 A0)) *
      ep (a.lam * y ^ 2 + (a.β + 2 * a.lam * h + lin a h P) * y) *
        ∑' n, termU (a.translate h P).χ a.C u n
  have e3 : a.lam * (y + h) ^ 2 + a.β * (y + h) =
      (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) + (a.lam * h ^ 2 + a.β * h) := by ring
  have e4 : a.lam * y ^ 2 + (a.β + 2 * a.lam * h + lin a h P) * y =
      (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) + lin a h P * y := by ring
  rw [e3, e4, ep_add (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) (a.lam * h ^ 2 + a.β * h),
    ep_add (a.lam * h ^ 2 + a.β * h) (qf a.C M0 A0),
    ep_add (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) (lin a h P * y)]
  ring

/-- The translated amplitude: support radius grows by `P`. -/
theorem translate_support (hP : 0 < P) {R : ℝ} (hχ : Supp a.χ R) :
    Supp (a.translate h P).χ (R + P) := by
  intro w hw i
  have h1 : a.χ (w + a0 a h P) ≠ 0 := by
    intro h0
    apply hw
    show a.χ (w + a0 a h P) * _ = 0
    rw [h0, zero_mul]
  have h2 := abs_le.mp (hχ _ h1 i)
  have h3 := a0_bounds a h P hP i
  have h4 : (w + a0 a h P) i = w i + a0 a h P i := rfl
  rw [h4] at h2
  exact abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩

/-- The translated amplitude has the same supremum. -/
theorem translate_norm (w : ι → ℝ) :
    ‖(a.translate h P).χ w‖ = ‖a.χ (w + a0 a h P)‖ := by
  show ‖a.χ (w + a0 a h P) * ep _‖ = _
  rw [norm_mul, ep_norm, mul_one]

end Translate

/-! ### Products -/

section Product

/-- The product atom on the direct sum of the horizontal coordinates. -/
def Atom.mul (a : Atom ι) (b : Atom κ) : Atom (ι ⊕ κ) :=
  { lam := a.lam + b.lam
    β := a.β + b.β
    θ := Sum.elim a.θ b.θ
    C := Matrix.fromBlocks a.C 0 0 b.C
    χ := fun x => a.χ (fun i => x (Sum.inl i)) * b.χ (fun j => x (Sum.inr j))
    c := a.c * b.c }

theorem qf_blocks (C : Matrix ι ι ℚ) (D : Matrix κ κ ℚ) (x y : ι ⊕ κ → ℝ) :
    qf (Matrix.fromBlocks C 0 0 D) x y =
      qf C (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) +
        qf D (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j)) := by
  unfold qf
  rw [Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ j : κ, x (Sum.inl i) *
        (((Matrix.fromBlocks C 0 0 D) (Sum.inl i) (Sum.inr j) : ℚ) * y (Sum.inr j)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Rat.cast_zero, zero_mul, mul_zero]
    rw [h0, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.fromBlocks_apply₁₁]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ j : ι, x (Sum.inr i) *
        (((Matrix.fromBlocks C 0 0 D) (Sum.inr i) (Sum.inl j) : ℚ) * y (Sum.inl j)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Rat.cast_zero, zero_mul, mul_zero]
    rw [h0, zero_add]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.fromBlocks_apply₂₂]

/-- **Lemma 4.2, products.**  For compactly supported amplitudes, the product of two atoms
is the atom of the direct sum. -/
theorem eval_mul (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R) (hb : Supp b.χ S)
    (y : ℝ) : a.eval y * b.eval y = (a.mul b).eval y := by
  set e := Equiv.sumArrowEquivProdArrow ι κ ℤ
  have hterm : ∀ n : ι ⊕ κ → ℤ, termU (a.mul b).χ (a.mul b).C ((a.mul b).hv y) n =
      termU a.χ a.C (a.hv y) (e n).1 * termU b.χ b.C (b.hv y) (e n).2 := by
    intro n
    have e1 : (fun i => ((a.mul b).hv y - lat n) (Sum.inl i)) = a.hv y - lat (e n).1 := rfl
    have e2 : (fun j => ((a.mul b).hv y - lat n) (Sum.inr j)) = b.hv y - lat (e n).2 := rfl
    have e3 : (fun i => (a.mul b).hv y (Sum.inl i)) = a.hv y := rfl
    have e4 : (fun j => (a.mul b).hv y (Sum.inr j)) = b.hv y := rfl
    unfold termU
    show a.χ (fun i => ((a.mul b).hv y - lat n) (Sum.inl i)) *
        b.χ (fun j => ((a.mul b).hv y - lat n) (Sum.inr j)) *
        ep (qf (Matrix.fromBlocks a.C 0 0 b.C) ((a.mul b).hv y) ((a.mul b).hv y - lat n)) = _
    rw [qf_blocks, e1, e2, e3, e4, ep_add (qf a.C (a.hv y) (a.hv y - lat (e n).1))
      (qf b.C (b.hv y) (b.hv y - lat (e n).2))]
    ring
  have hprod := tsum_mul_tsum_of_summable_norm (summable_term ha a.C (a.hv y))
    (summable_term hb b.C (b.hv y))
  unfold Atom.eval
  rw [tsum_congr hterm, Equiv.tsum_eq e (fun z => termU a.χ a.C (a.hv y) z.1 *
    termU b.χ b.C (b.hv y) z.2)]
  rw [← hprod]
  show _ = (a.c * b.c) * ep ((a.lam + b.lam) * y ^ 2 + (a.β + b.β) * y) * _
  have e5 : (a.lam + b.lam) * y ^ 2 + (a.β + b.β) * y =
      (a.lam * y ^ 2 + a.β * y) + (b.lam * y ^ 2 + b.β * y) := by ring
  rw [e5, ep_add (a.lam * y ^ 2 + a.β * y) (b.lam * y ^ 2 + b.β * y)]
  ring

/-- The product amplitude is supported in the larger cube. -/
theorem mul_support (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R) (hb : Supp b.χ S) :
    Supp (a.mul b).χ (max R S) := by
  intro x hx i
  have h1 : a.χ (fun i => x (Sum.inl i)) ≠ 0 := by
    intro h0
    apply hx
    show a.χ _ * b.χ _ = 0
    rw [h0, zero_mul]
  have h2 : b.χ (fun j => x (Sum.inr j)) ≠ 0 := by
    intro h0
    apply hx
    show a.χ _ * b.χ _ = 0
    rw [h0, mul_zero]
  rcases i with i | j
  · exact (ha _ h1 i).trans (le_max_left _ _)
  · exact (hb _ h2 j).trans (le_max_right _ _)

end Product

/-! ### The period clearing the denominators -/

/-- A period `P ≤ H^(d²)` with `P C` integral, for `C` of height at most `H`. -/
theorem exists_period {C : Matrix ι ι ℚ} {H : ℕ} (hC : ∀ i j, Cramer.BH H (C i j)) :
    ∃ P : ℕ, 0 < P ∧ P ≤ H ^ Fintype.card (ι × ι) ∧ ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z := by
  obtain ⟨D, w, hD, hDH, hDw, _⟩ :=
    Cramer.clear_denoms (I := ι × ι) (v := fun p => C p.1 p.2) (fun p => hC p.1 p.2)
  exact ⟨D, hD, hDH, fun i j => ⟨w (i, j), hDw (i, j)⟩⟩

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Theorem 4.7: the discrete `U³` norm on an interval

Theorem 4.7: discrete interval U³ normalization infrastructure only.

## Main declarations

* Definitions: `intervalExtend`, `rawCube`, `intervalCubeRatio`.
-/

namespace TrilinearHilbert

/-- Zero extension of [0,L) into the cyclic group of size 16L. -/
def intervalExtend (L : ℕ) (f : Fin L → ℂ) (x : ZMod (16*L)) : ℂ :=
  if hx : x.val < L then f ⟨x.val,hx⟩ else 0

/-- Raw cube average with conjugation at odd vertices. The normalization
is Haar probability on the four cyclic variables. -/
noncomputable def rawCube (L : ℕ) [NeZero (16*L)]
    (f : ZMod (16*L) → ℂ) : ℂ :=
  (∑ x : ZMod (16*L), ∑ h : Fin 3 → ZMod (16*L),
    ∏ ω : Fin 3 → Fin 2,
      let z := f (x + ∑ i : Fin 3, ((ω i).val : ZMod (16*L))*h i)
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) /
    ((16*L : ℕ) : ℂ)^4

/-- Eighth power of the interval U³ quantity as a normalized raw-cube
ratio. -/
noncomputable def intervalCubeRatio (L : ℕ) [NeZero (16*L)]
    (f : Fin L → ℂ) : ℝ :=
  (rawCube L (intervalExtend L f)).re /
    (rawCube L (intervalExtend L (fun _ => 1))).re

end TrilinearHilbert
