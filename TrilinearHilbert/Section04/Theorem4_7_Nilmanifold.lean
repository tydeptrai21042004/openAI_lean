/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Theorem4_7

/-!
# Theorem 4.7 (Leng–Sah–Sawhney) in the words of the paper

## Contents

1. The definitions
2. Facts on the Lie algebra; the coordinates of the second kind
3. The group law in the coordinates; the structure constants which occur in it are integers
4. Polynomial sequences are affine in the horizontal and quadratic in the vertical coordinates
5. The metric is bounded by the coordinates
6. The Gowers norm on a cyclic group
7. The statement of Theorem 4.7
8. Example: the Heisenberg nilmanifold, so the definition of `Nilmanifold` is not empty
9. The statement of the paper implies the statement in coordinates
10. The nilmanifolds of Theorem 4.7 are nilmanifolds
-/

/-!
# Theorem 4.7 (Leng–Sah–Sawhney) in the words of the paper

The paper (p. 22) states Theorem 4.7 with a degree-two filtered nilmanifold `G/Γ`, a polynomial sequence `g : ℤ → G` adapted to the filtration, and a
Lipschitz function `F : G/Γ → ℂ`.  The proofs of this library use the statement in coordinates, `LengSahSawhney` (`Theorem4_7.lean`).  This file

* states the theorem with these objects: **`LengSahSawhneyNilmanifold`**;
* proves that this statement implies the statement in coordinates: **`lengSahSawhney_of_nilmanifold`**.

`LengSahSawhneyNilmanifold` is a definition of a proposition.  Its proof is `InverseU3.lengSahSawhneyNilmanifold` in `InverseTheorem/Nilmanifold.lean`.

## The definitions, after Leng, Sah and Sawhney (arXiv:2402.17994, Sections 1–3)

* `ExpGroup` — a connected, simply connected nilpotent Lie group of step at most two, given by its Lie algebra: `exp : 𝔤 ≃ G` is a bijection and
  `exp x exp y = exp (x + y + ½⁅x, y⁆)` (Baker–Campbell–Hausdorff).  Mathlib has no exponential map of Lie groups, so this is the definition here.
  The last part of this file proves that these data give a Lie group in the sense of Mathlib, with this Lie algebra and this exponential map.
* `Nilmanifold` — the filtration `G = G₀ = G₁ ⊇ G₂ ⊇ 1` with `[G, G] ⊆ G₂` and `[G, G₂] = 1`; a Malcev basis `X` whose last `r` vectors span the Lie algebra
  of `G₂`; rational structure constants; and `Γ`, the elements with integer coordinates of the second kind.
* `Nilmanifold.ψ` — the coordinates of the second kind, `g = exp(t₁X₁) ⋯ exp(t_dX_d)`.  Existence and uniqueness are proved (`E_surj`, `E_inj`).
* `Nilmanifold.Complexity` — the heights of the structure constants.
* `Nilmanifold.distG`, `Nilmanifold.distQ` — the metrics on `G` and on `G/Γ`; `Nilmanifold.LipNorm` — the Lipschitz norm, with the supremum norm.
* `Nilmanifold.Poly` — polynomial sequences: `∂∂g ∈ G₂`, `∂∂∂g = 1`.
* `intervalU3` — the norm `U³[L]`, computed in a cyclic group `ℤ/N` with `N ≥ 8L`; by `intervalU3_eq` it does not depend on `N`.

The range of `δ` is `0 < δ < 1/2`, as in the original theorem.  The proof extends it to `0 < δ ≤ 1`.
-/

namespace TrilinearHilbert.Manuscript.Nil

open Finset

noncomputable section

/-! ### The group -/

/-- A connected, simply connected nilpotent Lie group `G` of step at most two with Lie algebra `𝔤`, given by the exponential map. -/
structure ExpGroup (𝔤 G : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Group G] where
  /-- the exponential map, a bijection -/
  exp : 𝔤 ≃ G
  /-- the Baker–Campbell–Hausdorff formula in step two -/
  exp_mul : ∀ x y : 𝔤, exp x * exp y = exp (x + y + (1 / 2 : ℝ) • ⁅x, y⁆)

variable {𝔤 G : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Group G]

/-- The product `exp(t₁X₁) ⋯ exp(t_dX_d)`: the element with coordinates `t` of the second kind. -/
def ExpGroup.secondKind (𝔢 : ExpGroup 𝔤 G) {d : ℕ} (X : Module.Basis (Fin d) ℝ 𝔤) (t : Fin d → ℝ) : G :=
  (List.ofFn fun i => 𝔢.exp (t i • X i)).prod

/-- A degree-two filtered nilmanifold `G/Γ` of dimension `p + r` with a rational Malcev basis adapted to the filtration. -/
structure Nilmanifold (p r : ℕ) (𝔤 G : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Group G] extends ExpGroup 𝔤 G where
  /-- the second group of the filtration -/
  G₂ : Subgroup G
  /-- `[G, G] ⊆ G₂` -/
  comm_mem : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ G₂
  /-- `[G, G₂] = 1` -/
  comm_one : ∀ x : G, ∀ y ∈ G₂, x * y * x⁻¹ * y⁻¹ = 1
  /-- the Malcev basis -/
  X : Module.Basis (Fin (p + r)) ℝ 𝔤
  /-- the last `r` vectors of the basis span the Lie algebra of `G₂` -/
  adapted : ∀ v : 𝔤, exp v ∈ G₂ ↔ v ∈ Submodule.span ℝ (Set.range fun k : Fin r => X (Fin.natAdd p k))
  /-- the structure constants -/
  c : Fin (p + r) → Fin (p + r) → Fin (p + r) → ℚ
  /-- `⁅Xᵢ, Xⱼ⁆ = ∑ₖ cᵢⱼₖ Xₖ` -/
  bracket : ∀ i j, ⁅X i, X j⁆ = ∑ k, (c i j k : ℝ) • X k
  /-- the lattice -/
  Γ : Subgroup G
  /-- `Γ` consists of the elements with integer coordinates of the second kind -/
  lattice : ∀ t : Fin (p + r) → ℝ, toExpGroup.secondKind X t ∈ Γ ↔ ∀ i, ∃ m : ℤ, t i = m

namespace Nilmanifold

variable {p r : ℕ} (N : Nilmanifold p r 𝔤 G)

/-- The element with coordinates `t` of the second kind. -/
def E (t : Fin (p + r) → ℝ) : G := N.secondKind N.X t

/-- The coordinates of the second kind. -/
def ψ (g : G) : Fin (p + r) → ℝ := Function.invFun N.E g

/-- The complexity is at most `M`: the structure constants are rational numbers of height at most `M`. -/
def Complexity (M : ℝ) : Prop := ∀ i j k, |((N.c i j k).num : ℝ)| ≤ M ∧ ((N.c i j k).den : ℝ) ≤ M

/-- The length of one step of a chain. -/
def step (x y : G) : ℝ := min ‖N.ψ (x * y⁻¹)‖ ‖N.ψ (y * x⁻¹)‖

/-- The metric on `G`: the infimum of the lengths of chains. -/
def distG (x y : G) : ℝ :=
  sInf {l | ∃ (n : ℕ) (w : ℕ → G), w 0 = x ∧ w n = y ∧ l = ∑ i ∈ range n, N.step (w i) (w (i + 1))}

/-- The metric on `G/Γ`. -/
def distQ (a b : G ⧸ N.Γ) : ℝ :=
  sInf {l | ∃ x y : G, (x : G ⧸ N.Γ) = a ∧ (y : G ⧸ N.Γ) = b ∧ l = N.distG x y}

/-- The Lipschitz norm of `F`, including the supremum norm, is at most `K`. -/
def LipNorm (F : G ⧸ N.Γ → ℂ) (K : ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ B ∧ A + B ≤ K ∧ (∀ a, ‖F a‖ ≤ A) ∧ ∀ a b, ‖F a - F b‖ ≤ B * N.distQ a b

end Nilmanifold

/-- The difference `∂_h g(n) = g(n + h) g(n)⁻¹`. -/
def del (h : ℤ) (g : ℤ → G) (n : ℤ) : G := g (n + h) * (g n)⁻¹

/-- Polynomial sequences adapted to the filtration. -/
def Nilmanifold.Poly {p r : ℕ} (N : Nilmanifold p r 𝔤 G) (g : ℤ → G) : Prop :=
  (∀ h₁ h₂ n, del h₁ (del h₂ g) n ∈ N.G₂) ∧ ∀ h₁ h₂ h₃ n, del h₁ (del h₂ (del h₃ g)) n = 1

/-! ### Lie algebra facts -/

namespace ExpGroup
variable (𝔢 : ExpGroup 𝔤 G)

theorem exp_zero : 𝔢.exp 0 = 1 := by
  have h := 𝔢.exp_mul 0 0
  rw [lie_self, smul_zero, add_zero, add_zero] at h
  exact mul_eq_left.1 h

end ExpGroup

namespace Nilmanifold
variable {p r : ℕ} (N : Nilmanifold p r 𝔤 G)

/-- The Lie algebra of `G₂`. -/
def V : Submodule ℝ 𝔤 := Submodule.span ℝ (Set.range fun k : Fin r => N.X (Fin.natAdd p k))

theorem lie_zero (x : 𝔤) {y : 𝔤} (hy : y ∈ N.V) : ⁅x, y⁆ = 0 := by
  have h := N.comm_one (N.exp x) (N.exp y) ((N.adapted y).2 hy)
  have h1 : N.exp x * N.exp y = N.exp y * N.exp x := by
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  rw [N.exp_mul, N.exp_mul] at h1
  have h2 := N.exp.injective h1
  rw [← lie_skew x y, smul_neg, add_comm y x] at h2
  have h3 := add_left_cancel h2
  have h4 : ⁅y, x⁆ = 0 := by
    have h5 : (1 / 2 : ℝ) • ⁅y, x⁆ + (1 / 2 : ℝ) • ⁅y, x⁆ = 0 := by
      nth_rw 1 [← h3]
      exact neg_add_cancel _
    rwa [← add_smul, add_halves, one_smul] at h5
  rw [← lie_skew, h4, neg_zero]

theorem lie_zero' {x : 𝔤} (y : 𝔤) (hx : x ∈ N.V) : ⁅x, y⁆ = 0 := by
  rw [← lie_skew, N.lie_zero y hx, neg_zero]

theorem lie_mem (x y : 𝔤) : ⁅x, y⁆ ∈ N.V := by
  obtain ⟨z, hz⟩ := N.exp.surjective (N.exp x * N.exp y * (N.exp x)⁻¹ * (N.exp y)⁻¹)
  have hzV : z ∈ N.V := (N.adapted z).1 (hz ▸ N.comm_mem _ _)
  have h1 : N.exp x * N.exp y = N.exp z * (N.exp y * N.exp x) := by rw [hz]; group
  rw [N.exp_mul, N.exp_mul, N.exp_mul, N.lie_zero' _ hzV, smul_zero, add_zero] at h1
  have h2 := N.exp.injective h1
  rw [← lie_skew y x, smul_neg] at h2
  have h3 : z = ⁅x, y⁆ := by
    have h4 : z = (x + y + (1 / 2 : ℝ) • ⁅x, y⁆) - (y + x + -((1 / 2 : ℝ) • ⁅x, y⁆)) := by rw [h2]; abel
    have h5 : ⁅x, y⁆ = (1 / 2 : ℝ) • ⁅x, y⁆ + (1 / 2 : ℝ) • ⁅x, y⁆ := by rw [← add_smul, add_halves, one_smul]
    rw [h4]
    nth_rw 3 [h5]
    abel
  exact h3 ▸ hzV

/-- The quadratic term of the second-kind product. -/
def quad {n : ℕ} (v : Fin n → 𝔤) : 𝔤 := ∑ i, ∑ j, if i < j then ⁅v i, v j⁆ else 0

theorem quad_mem {n : ℕ} (v : Fin n → 𝔤) : quad v ∈ N.V :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => by
    split_ifs
    · exact N.lie_mem _ _
    · exact Submodule.zero_mem _

theorem prod_exp : ∀ {n : ℕ} (v : Fin n → 𝔤), (List.ofFn fun i => N.exp (v i)).prod = N.exp (∑ i, v i + (1 / 2 : ℝ) • quad v)
  | 0, v => by simp [quad, N.toExpGroup.exp_zero]
  | n + 1, v => by
    rw [List.ofFn_succ, List.prod_cons, prod_exp fun i => v i.succ, N.exp_mul]
    congr 1
    have h1 : quad v = ⁅v 0, ∑ i : Fin n, v i.succ⁆ + quad fun i : Fin n => v i.succ := by
      unfold quad
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [lt_self_iff_false, if_false, Fin.succ_pos, if_true, zero_add, Fin.succ_lt_succ_iff, Fin.sum_univ_succ, Fin.not_lt_zero, lie_sum]
    rw [h1, lie_add, lie_smul, N.lie_zero _ (N.quad_mem _), smul_zero, add_zero, Fin.sum_univ_succ, smul_add]
    abel

/-! ### The coordinates -/

def L (t : Fin (p + r) → ℝ) : 𝔤 := ∑ i, t i • N.X i

def Q (t : Fin (p + r) → ℝ) : 𝔤 := quad fun i => t i • N.X i

theorem E_eq (t : Fin (p + r) → ℝ) : N.E t = N.exp (N.L t + (1 / 2 : ℝ) • N.Q t) := N.prod_exp _

theorem X_mem (k : Fin r) : N.X (Fin.natAdd p k) ∈ N.V := Submodule.subset_span ⟨k, rfl⟩

theorem repr_V {v : 𝔤} (hv : v ∈ N.V) (i : Fin p) : N.X.repr v (Fin.castAdd r i) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    intro h
    have := congrArg Fin.val h
    simp at this <;> omega
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

theorem repr_L (t : Fin (p + r) → ℝ) (i : Fin (p + r)) : N.X.repr (N.L t) i = t i := by
  unfold L
  rw [Module.Basis.repr_sum_self]

theorem L_add (t u : Fin (p + r) → ℝ) : N.L (t + u) = N.L t + N.L u := by
  unfold L
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => add_smul _ _ _

/-- A vertical coordinate vector. -/
def Ver (w : Fin (p + r) → ℝ) : Prop := ∀ i : Fin p, w (Fin.castAdd r i) = 0

theorem Q_add {u w : Fin (p + r) → ℝ} (hw : Ver w) : N.Q (u + w) = N.Q u := by
  unfold Q quad
  have key : ∀ i, w i = 0 ∨ N.X i ∈ N.V := fun i =>
    Fin.addCases (fun i => Or.inl (hw i)) (fun k => Or.inr (N.X_mem k)) i
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_lie, lie_smul, smul_lie, lie_smul, Pi.add_apply, Pi.add_apply]
    rcases key i with hi | hi
    · rcases key j with hj | hj
      · rw [hi, hj, add_zero, add_zero]
      · rw [N.lie_zero _ hj]; simp
    · rw [N.lie_zero' _ hi]; simp
  · rfl

theorem L_repr (v : 𝔤) : N.L (fun i => N.X.repr v i) = v := N.X.sum_repr v

theorem E_inj : Function.Injective N.E := by
  intro t u h
  rw [E_eq, E_eq] at h
  have h1 := N.exp.injective h
  have h2 : ∀ i : Fin p, t (Fin.castAdd r i) = u (Fin.castAdd r i) := fun i => by
    have h3 := congrArg (fun v => N.X.repr v (Fin.castAdd r i)) h1
    simpa [repr_L, N.repr_V (N.quad_mem _), Q] using h3
  have h4 : N.Q t = N.Q u := by
    have h5 : t = u + (t - u) := by abel
    rw [h5]
    exact N.Q_add fun i => by rw [Pi.sub_apply, h2, sub_self]
  rw [h4] at h1
  have h6 := add_right_cancel h1
  funext i
  rw [← N.repr_L t i, h6, repr_L]

theorem E_surj : Function.Surjective N.E := by
  intro g
  obtain ⟨v, rfl⟩ := N.exp.surjective g
  obtain ⟨t, ht⟩ : ∃ t : Fin (p + r) → ℝ, t = fun i => N.X.repr v i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin (p + r) → ℝ, w = fun i => N.X.repr (-((1 / 2 : ℝ) • N.Q t)) i := ⟨_, rfl⟩
  have hv : Ver w := fun i => by
    rw [hw]
    exact N.repr_V (Submodule.neg_mem _ (Submodule.smul_mem _ _ (N.quad_mem _))) i
  refine ⟨t + w, ?_⟩
  rw [E_eq, N.Q_add hv, L_add, ht, L_repr, ← ht, hw, L_repr]
  congr 1
  abel

theorem ψ_E (t : Fin (p + r) → ℝ) : N.ψ (N.E t) = t := Function.leftInverse_invFun N.E_inj t

theorem E_ψ (g : G) : N.E (N.ψ g) = g := Function.rightInverse_invFun N.E_surj g

/-! ### The group law in the coordinates -/

/-- The bilinear map of the group law. -/
def bet (t u : Fin (p + r) → ℝ) : Fin (p + r) → ℝ :=
  fun k => ∑ i, ∑ j, if j < i then (N.c i j k : ℝ) * t i * u j else 0

theorem c_eq (i j k : Fin (p + r)) : (N.c i j k : ℝ) = N.X.repr ⁅N.X i, N.X j⁆ k := by
  rw [N.bracket, Module.Basis.repr_sum_self]

theorem c_hor (i j : Fin (p + r)) (k : Fin p) : (N.c i j (Fin.castAdd r k) : ℝ) = 0 := by
  rw [c_eq, N.repr_V (N.lie_mem _ _)]

theorem c_left (i : Fin r) (j k : Fin (p + r)) : (N.c (Fin.natAdd p i) j k : ℝ) = 0 := by
  rw [c_eq, N.lie_zero' _ (N.X_mem i), map_zero, Finsupp.zero_apply]

theorem c_right (i : Fin (p + r)) (j : Fin r) (k : Fin (p + r)) : (N.c i (Fin.natAdd p j) k : ℝ) = 0 := by
  rw [c_eq, N.lie_zero _ (N.X_mem j), map_zero, Finsupp.zero_apply]

theorem bet_ver (t u : Fin (p + r) → ℝ) : Ver (N.bet t u) := fun k =>
  sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [N.c_hor, zero_mul, zero_mul, ite_self]

theorem bet_left {t : Fin (p + r) → ℝ} (ht : Ver t) (u : Fin (p + r) → ℝ) : N.bet t u = 0 := by
  funext k
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [ht i, mul_zero, zero_mul, ite_self]
  · rw [N.c_left, zero_mul, zero_mul, ite_self]

theorem bet_add_left (t t' u : Fin (p + r) → ℝ) : N.bet (t + t') u = N.bet t u + N.bet t' u := by
  funext k
  rw [Pi.add_apply]
  unfold bet
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply]; ring
  · rw [add_zero]

theorem bet_add_right (t u u' : Fin (p + r) → ℝ) : N.bet t (u + u') = N.bet t u + N.bet t u' := by
  funext k
  rw [Pi.add_apply]
  unfold bet
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply]; ring
  · rw [add_zero]

theorem L_bet (t u : Fin (p + r) → ℝ) :
    N.L (N.bet t u) = ∑ i, ∑ j, if j < i then (t i * u j) • ⁅N.X i, N.X j⁆ else 0 := by
  unfold L bet
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [N.bracket, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    ring
  · simp

theorem E_mul (t u : Fin (p + r) → ℝ) : N.E t * N.E u = N.E (t + u + N.bet t u) := by
  have hQ : ∀ v, N.Q v ∈ N.V := fun v => N.quad_mem _
  rw [E_eq, E_eq, E_eq, N.exp_mul, N.Q_add (N.bet_ver t u), L_add, L_add, L_bet]
  rw [add_lie, lie_add, N.lie_zero _ (Submodule.smul_mem _ _ (hQ u)), N.lie_zero' _ (Submodule.smul_mem _ _ (hQ t)), add_zero, add_zero]
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, ∑ j, if j < i then (t i * u j) • ⁅N.X i, N.X j⁆ else 0 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ j, if i < j then (t i * u j) • ⁅N.X i, N.X j⁆ else 0 := ⟨_, rfl⟩
  have h1 : ⁅N.L t, N.L u⁆ = R + S := by
    rw [hR, hS, ← sum_add_distrib]
    unfold L
    rw [sum_lie]
    refine sum_congr rfl fun i _ => ?_
    rw [lie_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_lie, lie_smul, smul_smul]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
    · subst h; simp
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
  have h2 : N.Q (t + u) = N.Q t + N.Q u + S - R := by
    have h3 : R = -∑ i, ∑ j, if i < j then (u i * t j) • ⁅N.X i, N.X j⁆ else 0 := by
      rw [hR, sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [← lie_skew (N.X j) (N.X i), smul_neg, mul_comm]
      · rw [neg_zero]
    rw [h3, hS, sub_neg_eq_add]
    unfold Q quad
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [smul_lie, lie_smul, smul_smul, Pi.add_apply, ← add_smul]
      congr 1
      ring
    · simp
  rw [← hR, h1, h2]
  congr 1
  module

theorem E_div (t u : Fin (p + r) → ℝ) : N.E t * (N.E u)⁻¹ = N.E (t - u - N.bet (t - u) u) := by
  rw [mul_inv_eq_iff_eq_mul, E_mul]
  congr 1
  have h : N.bet (t - u - N.bet (t - u) u) u = N.bet (t - u) u := by
    have h1 := N.bet_add_left (t - u - N.bet (t - u) u) (N.bet (t - u) u) u
    rw [N.bet_left (N.bet_ver _ _), add_zero, sub_add_cancel] at h1
    exact h1.symm
  rw [h]
  abel

/-! ### Integrality -/

theorem c_int (i j k : Fin (p + r)) (hij : j < i) : ∃ m : ℤ, (N.c i j k : ℝ) = m := by
  have h1 : ∀ i, N.E (Pi.single i 1) ∈ N.Γ := fun i => (N.lattice _).2 fun l => by
    rcases eq_or_ne l i with h | h
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  have h2 := N.Γ.mul_mem (h1 i) (h1 j)
  rw [E_mul] at h2
  obtain ⟨m, hm⟩ := (N.lattice _).1 h2 k
  have h3 : N.bet (Pi.single i 1) (Pi.single j 1) k = N.c i j k := by
    unfold bet
    rw [sum_eq_single i, sum_eq_single j]
    · rw [if_pos hij]; simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  rw [Pi.add_apply, Pi.add_apply, h3] at hm
  have h4 : ∀ i l : Fin (p + r), ∃ a : ℤ, (Pi.single i 1 : Fin (p + r) → ℝ) l = a := fun i l => by
    rcases eq_or_ne l i with h | h
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  obtain ⟨a, ha⟩ := h4 i k
  obtain ⟨b, hb⟩ := h4 j k
  refine ⟨m - a - b, ?_⟩
  push_cast
  rw [ha, hb] at hm
  linarith

/-- The integer structure constants. -/
def two : TwoStep p r where
  coeff := fun k i j => if j < i then (N.c (Fin.castAdd r i) (Fin.castAdd r j) (Fin.natAdd p k)).num else 0

theorem two_coeff (k : Fin r) (i j : Fin p) :
    (N.two.coeff k i j : ℝ) = if j < i then (N.c (Fin.castAdd r i) (Fin.castAdd r j) (Fin.natAdd p k) : ℝ) else 0 := by
  unfold two
  dsimp only
  split_ifs with h
  · obtain ⟨m, hm⟩ := N.c_int (Fin.castAdd r i) (Fin.castAdd r j) (Fin.natAdd p k) h
    have h1 : N.c (Fin.castAdd r i) (Fin.castAdd r j) (Fin.natAdd p k) = (m : ℚ) := by exact_mod_cast hm
    rw [h1, Rat.num_intCast]
    push_cast
    rfl
  · exact Int.cast_zero

/-- Horizontal and vertical coordinates together. -/
def join (a : (Fin p → ℝ) × (Fin r → ℝ)) : Fin (p + r) → ℝ := Fin.append a.1 a.2

theorem join_hor (a : (Fin p → ℝ) × (Fin r → ℝ)) (i : Fin p) : join a (Fin.castAdd r i) = a.1 i := Fin.append_left _ _ _

theorem join_ver (a : (Fin p → ℝ) × (Fin r → ℝ)) (k : Fin r) : join a (Fin.natAdd p k) = a.2 k := Fin.append_right _ _ _

theorem bet_eq (t u : Fin (p + r) → ℝ) (k : Fin r) :
    N.bet t u (Fin.natAdd p k) = N.two.B (fun i => t (Fin.castAdd r i)) (fun i => u (Fin.castAdd r i)) k := by
  unfold bet TwoStep.B
  rw [Fin.sum_univ_add, sum_eq_zero (s := univ) (f := fun i : Fin r => _), add_zero]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, sum_eq_zero (s := univ) (f := fun j : Fin r => _), add_zero]
    · refine sum_congr rfl fun j _ => ?_
      rw [two_coeff]
      by_cases h : j < i
      · rw [if_pos h, if_pos (show Fin.castAdd r j < Fin.castAdd r i from h)]
      · rw [if_neg h, if_neg (show ¬ Fin.castAdd r j < Fin.castAdd r i from h), zero_mul, zero_mul]
    · intro j _
      rw [N.c_right, zero_mul, zero_mul, ite_self]
  · intro i _
    refine sum_eq_zero fun j _ => ?_
    rw [N.c_left, zero_mul, zero_mul, ite_self]

theorem join_mul (a b : (Fin p → ℝ) × (Fin r → ℝ)) : N.E (join (N.two.mul a b)) = N.E (join a) * N.E (join b) := by
  rw [E_mul]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · rw [join_hor, Pi.add_apply, Pi.add_apply, N.bet_ver, join_hor, join_hor, add_zero]
    rfl
  · rw [join_ver, Pi.add_apply, Pi.add_apply, bet_eq, join_ver, join_ver]
    simp only [join_hor]
    rfl

/-! ### Polynomial sequences -/

end Nilmanifold

theorem quadratic (a : ℤ → ℝ) (κ : ℝ) (h : ∀ n, a (n + 1 + 1) - a (n + 1) - (a (n + 1) - a n) = κ) (n : ℤ) :
    a n = a 0 + n * (a 1 - a 0 - κ / 2) + (n : ℝ) ^ 2 * (κ / 2) := by
  have key : ∀ n : ℤ, a n = a 0 + n * (a 1 - a 0 - κ / 2) + (n : ℝ) ^ 2 * (κ / 2) ∧
      a (n + 1) = a 0 + ((n + 1 : ℤ) : ℝ) * (a 1 - a 0 - κ / 2) + (((n + 1 : ℤ) : ℝ)) ^ 2 * (κ / 2) := by
    intro n
    induction n using Int.induction_on with
    | zero => constructor <;> · push_cast; ring_nf
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := h n
      have h2 := ih.1
      have h3 := ih.2
      push_cast at h2 h3 ⊢
      rw [h2, h3] at h1
      linear_combination h1
    | pred n ih =>
      have e : (-(n : ℤ) - 1 + 1) = -(n : ℤ) := by ring
      have h1 := h (-(n : ℤ) - 1)
      rw [e] at h1 ⊢
      refine ⟨?_, ih.1⟩
      have h2 := ih.1
      have h3 := ih.2
      push_cast at h2 h3 ⊢
      rw [h2, h3] at h1
      linear_combination h1
  exact (key n).1

namespace Nilmanifold
variable {p r : ℕ} (N : Nilmanifold p r 𝔤 G)

theorem del_E (t : ℤ → Fin (p + r) → ℝ) (n : ℤ) :
    del 1 (fun n => N.E (t n)) n = N.E (t (n + 1) - t n - N.bet (t (n + 1) - t n) (t n)) := N.E_div _ _

theorem ver_of_mem {t : Fin (p + r) → ℝ} (h : N.E t ∈ N.G₂) : Ver t := by
  intro i
  rw [E_eq] at h
  have h1 := N.repr_V ((N.adapted _).1 h) i
  rw [map_add, Finsupp.add_apply, repr_L, N.repr_V (Submodule.smul_mem _ (1 / 2 : ℝ) (show N.Q t ∈ N.V from N.quad_mem _)), add_zero] at h1
  exact h1

theorem poly_orbit {g : ℤ → G} (hg : N.Poly g) : ∃ (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ),
    ∀ n, g n = N.E (join (polyOrbit z0 θ s0 s1 s2 n)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ → Fin (p + r) → ℝ, t = fun n => N.ψ (g n) := ⟨_, rfl⟩
  have hgt : g = fun n => N.E (t n) := by funext n; rw [ht, E_ψ]
  obtain ⟨u, hu⟩ : ∃ u : ℤ → Fin (p + r) → ℝ, u = fun n => t (n + 1) - t n - N.bet (t (n + 1) - t n) (t n) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ → Fin (p + r) → ℝ, w = fun n => u (n + 1) - u n - N.bet (u (n + 1) - u n) (u n) := ⟨_, rfl⟩
  have d1 : del 1 g = fun n => N.E (u n) := by
    funext n
    rw [hgt, del_E, hu]
  have d2 : del 1 (del 1 g) = fun n => N.E (w n) := by
    funext n
    rw [d1, del_E, hw]
  have hwv : ∀ n, Ver (w n) := fun n => N.ver_of_mem (by
    have h := hg.1 1 1 n
    rwa [d2] at h)
  have huv : ∀ n, Ver (u (n + 1) - u n) := fun n i => by
    have h := hwv n i
    rw [hw] at h
    dsimp only at h
    rw [Pi.sub_apply, N.bet_ver, sub_zero] at h
    exact h
  have hw' : ∀ n, w n = u (n + 1) - u n := fun n => by
    rw [hw]
    dsimp only
    rw [N.bet_left (huv n), sub_zero]
  have hwc : ∀ n, w (n + 1) = w n := fun n => by
    have h := hg.2 1 1 1 n
    rw [d2] at h
    exact N.E_inj (mul_inv_eq_one.1 h)
  have hwc' : ∀ n, w n = w 0 := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hwc, ih]
    | pred n ih =>
      have h := hwc (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  -- the horizontal part
  have hz : ∀ (i : Fin p) n, t (n + 1 + 1) (Fin.castAdd r i) - t (n + 1) (Fin.castAdd r i) -
      (t (n + 1) (Fin.castAdd r i) - t n (Fin.castAdd r i)) = 0 := fun i n => by
    have h := huv n i
    rw [hu] at h
    dsimp only at h
    have hb := fun a b => N.bet_ver a b i
    simp only [Pi.sub_apply, hb, sub_zero] at h
    exact h
  have hz1 : ∀ (i : Fin p) n, t n (Fin.castAdd r i) = t 0 (Fin.castAdd r i) + n * (t 1 (Fin.castAdd r i) - t 0 (Fin.castAdd r i)) := fun i n => by
    have h : t n (Fin.castAdd r i) = _ := quadratic (fun n => t n (Fin.castAdd r i)) 0 (hz i) n
    rw [h]
    ring
  -- the vertical part
  obtain ⟨D, hD⟩ : ∃ D : Fin p → ℝ, D = fun i => t 1 (Fin.castAdd r i) - t 0 (Fin.castAdd r i) := ⟨_, rfl⟩
  have hstep : ∀ n, (fun i => t (n + 1) (Fin.castAdd r i) - t n (Fin.castAdd r i)) = D := fun n => by
    funext i
    rw [hz1 i (n + 1), hz1 i n, hD]
    push_cast
    ring
  have hs : ∀ (k : Fin r) n, t (n + 1 + 1) (Fin.natAdd p k) - t (n + 1) (Fin.natAdd p k) -
      (t (n + 1) (Fin.natAdd p k) - t n (Fin.natAdd p k)) = w 0 (Fin.natAdd p k) + N.two.B D D k := fun k n => by
    have h := congrFun ((hwc' n).symm.trans (hw' n)) (Fin.natAdd p k)
    rw [hu] at h
    dsimp only at h
    simp only [Pi.sub_apply, bet_eq, hstep] at h
    have h1 : N.two.B D (fun i => t (n + 1) (Fin.castAdd r i)) k = N.two.B D (fun i => t n (Fin.castAdd r i)) k + N.two.B D D k := by
      have h2 : (fun i => t (n + 1) (Fin.castAdd r i)) = (fun i => t n (Fin.castAdd r i)) + D := by
        funext i
        rw [Pi.add_apply, ← hstep n]
        ring
      rw [h2, TwoStep.B_add_right, Pi.add_apply]
    rw [h1] at h
    linarith
  refine ⟨fun i => t 0 (Fin.castAdd r i), D, fun k => t 0 (Fin.natAdd p k),
    fun k => t 1 (Fin.natAdd p k) - t 0 (Fin.natAdd p k) - (w 0 (Fin.natAdd p k) + N.two.B D D k) / 2,
    fun k => (w 0 (Fin.natAdd p k) + N.two.B D D k) / 2, fun n => ?_⟩
  rw [hgt]
  dsimp only
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · rw [join_hor, hz1 i n, hD]
    rfl
  · rw [join_ver]
    exact quadratic (fun n => t n (Fin.natAdd p k)) _ (hs k) n

/-! ### The metric -/

theorem step_nonneg (x y : G) : 0 ≤ N.step x y := le_min (norm_nonneg _) (norm_nonneg _)

theorem distG_nonneg (x y : G) : 0 ≤ N.distG x y :=
  Real.sInf_nonneg (by rintro l ⟨n, w, -, -, rfl⟩; exact sum_nonneg fun i _ => N.step_nonneg _ _)

theorem distG_le (x y : G) : N.distG x y ≤ ‖N.ψ (x * y⁻¹)‖ := by
  unfold distG
  refine le_trans (csInf_le (a := N.step x y) ?_ ?_) (min_le_left _ _)
  · refine ⟨0, ?_⟩
    rintro l ⟨n, w, -, -, rfl⟩
    exact sum_nonneg fun i _ => N.step_nonneg _ _
  · refine ⟨1, fun n => if n = 0 then x else y, rfl, rfl, ?_⟩
    rw [sum_range_one]
    rfl

theorem distQ_le (x y : G) : N.distQ (x : G ⧸ N.Γ) (y : G ⧸ N.Γ) ≤ ‖N.ψ (x * y⁻¹)‖ := by
  unfold distQ
  refine le_trans (csInf_le (a := N.distG x y) ?_ ?_) (N.distG_le x y)
  · refine ⟨0, ?_⟩
    rintro l ⟨x, y, -, -, rfl⟩
    exact N.distG_nonneg _ _
  · exact ⟨x, y, rfl, rfl, rfl⟩

/-- The coordinates bound the distance on the box. -/
theorem ψ_div_le {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k i j, |(N.two.coeff k i j : ℝ)| ≤ M) (a b : (Fin p → ℝ) × (Fin r → ℝ))
    (hb : ∀ i, |b.1 i| ≤ 2) : ‖N.ψ (N.E (join a) * (N.E (join b))⁻¹)‖ ≤ (1 + 2 * (p : ℝ) ^ 2 * M) * dist a b := by
  have hd : 0 ≤ dist a b := dist_nonneg
  have h1 : ∀ i, |a.1 i - b.1 i| ≤ dist a b := fun i =>
    ((dist_le_pi_dist a.1 b.1 i).trans (le_max_left _ _) : dist (a.1 i) (b.1 i) ≤ _)
  have h2 : ∀ k, |a.2 k - b.2 k| ≤ dist a b := fun k =>
    ((dist_le_pi_dist a.2 b.2 k).trans (le_max_right _ _) : dist (a.2 k) (b.2 k) ≤ _)
  have h0 : 0 ≤ 2 * (p : ℝ) ^ 2 * M := by positivity
  rw [E_div, ψ_E]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hd)).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · rw [Pi.sub_apply, N.bet_ver, sub_zero, Pi.sub_apply, join_hor, join_hor, Real.norm_eq_abs]
    exact (h1 i).trans (le_mul_of_one_le_left hd (by linarith))
  · rw [Pi.sub_apply, bet_eq, Pi.sub_apply, join_ver, join_ver, Real.norm_eq_abs]
    simp only [Pi.sub_apply, join_hor]
    have h3 : |N.two.B (fun i => a.1 i - b.1 i) (fun i => b.1 i) k| ≤ 2 * (p : ℝ) ^ 2 * M * dist a b := by
      unfold TwoStep.B
      calc _ ≤ ∑ i : Fin p, ∑ j : Fin p, M * dist a b * 2 := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hc k i j) (h1 i) (abs_nonneg _) hM) (hb j) (abs_nonneg _) (mul_nonneg hM hd)
        _ = _ := by simp <;> ring
    calc _ ≤ |a.2 k - b.2 k| + |N.two.B (fun i => a.1 i - b.1 i) (fun i => b.1 i) k| := abs_sub _ _
      _ ≤ dist a b + 2 * (p : ℝ) ^ 2 * M * dist a b := add_le_add (h2 k) h3
      _ = _ := by ring

end Nilmanifold

/-! ### The Gowers norm on a cyclic group -/

/-- `Δ_h f(x) = f(x) conj f(x + h)`. -/
def Del {N : ℕ} (h : ZMod N) (f : ZMod N → ℂ) (x : ZMod N) : ℂ := f x * starRingEnd ℂ (f (x + h))

/-- `‖f‖_{U³(ℤ/N)}`. -/
def cyclicU3 (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  ‖(∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Del h₁ (Del h₂ (Del h₃ f)) x) / (N : ℂ) ^ 4‖ ^ (1 / 8 : ℝ)

/-- Extension by zero from `[L]` to `ℤ/N`. -/
def extend (N L : ℕ) (f : ℤ → ℂ) (x : ZMod N) : ℂ := if 1 ≤ x.val ∧ x.val ≤ L then f x.val else 0

/-- `‖f‖_{U³[L]}`, computed in `ℤ/N`. -/
def intervalU3 (N : ℕ) [NeZero N] (L : ℕ) (f : ℤ → ℂ) : ℝ := cyclicU3 N (extend N L f) / cyclicU3 N (extend N L fun _ => 1)

theorem extend_cast {N L : ℕ} (hN : 8 * L ≤ N) (f : ℤ → ℂ) {y : ℤ} (h1 : -4 * (L : ℤ) < y) (h2 : y ≤ 4 * L) :
    extend N L f (y : ZMod N) = cutoffL L f y := by
  have hL : 0 < L := by omega
  haveI : NeZero N := ⟨by omega⟩
  have hv : (((y : ZMod N).val : ℕ) : ℤ) = y % N := ZMod.val_intCast y
  unfold extend cutoffL
  rcases le_or_gt 0 y with h | h
  · have h3 : y % N = y := Int.emod_eq_of_lt h (by omega)
    rw [h3] at hv
    by_cases h4 : 1 ≤ y ∧ y ≤ L
    · rw [if_pos h4, if_pos ⟨by omega, by omega⟩, hv]
    · rw [if_neg h4, if_neg fun h5 => h4 ⟨by omega, by omega⟩]
  · have h3 : y % N = y + N := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h3] at hv
    rw [if_neg fun h4 : 1 ≤ y ∧ y ≤ L => by omega, if_neg fun h5 => by omega]

/-- The product over the eight vertices. -/
def cubeTerm {A : Type} [Add A] (g : A → ℂ) (x a b e : A) : ℂ :=
  g x * starRingEnd ℂ (g (x + a)) * starRingEnd ℂ (g (x + b)) * starRingEnd ℂ (g (x + e)) * g (x + a + b) *
    g (x + a + e) * g (x + b + e) * starRingEnd ℂ (g (x + a + b + e))

theorem Del_cube {N : ℕ} (f : ZMod N → ℂ) (x a b e : ZMod N) : Del a (Del b (Del e f)) x = cubeTerm f x a b e := by
  unfold Del cubeTerm
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_conj]
  ring

theorem cubeSum_eq (L : ℕ) (f : ℤ → ℂ) : cubeSum L f = ∑ x ∈ Icc (1 : ℤ) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L,
    cubeTerm (cutoffL L f) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [sum_product]
  rfl

theorem extend_ne {N L : ℕ} {f : ℤ → ℂ} {x : ZMod N} (h : extend N L f x ≠ 0) : 1 ≤ x.val ∧ x.val ≤ L := by
  by_contra h1
  exact h (if_neg h1)

theorem cube_cast {N L : ℕ} (hN : 8 * L ≤ N) (f : ℤ → ℂ) {x : ℤ × ℤ × ℤ × ℤ}
    (hx : x ∈ Icc (1 : ℤ) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L) :
    cubeTerm (cutoffL L f) x.1 x.2.1 x.2.2.1 x.2.2.2 =
      cubeTerm (extend N L f) (x.1 : ZMod N) (x.2.1 : ZMod N) (x.2.2.1 : ZMod N) (x.2.2.2 : ZMod N) := by
  obtain ⟨x, a, b, e⟩ := x
  simp only [mem_product, mem_Icc] at hx
  unfold cubeTerm
  dsimp only
  simp only [← Int.cast_add]
  rw [extend_cast hN f (y := x) (by omega) (by omega), extend_cast hN f (y := x + a) (by omega) (by omega),
    extend_cast hN f (y := x + b) (by omega) (by omega), extend_cast hN f (y := x + e) (by omega) (by omega),
    extend_cast hN f (y := x + a + b) (by omega) (by omega), extend_cast hN f (y := x + a + e) (by omega) (by omega),
    extend_cast hN f (y := x + b + e) (by omega) (by omega), extend_cast hN f (y := x + a + b + e) (by omega) (by omega)]

theorem cyclic_cube {N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hN : 8 * L ≤ N) (f : ℤ → ℂ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Del h₁ (Del h₂ (Del h₃ (extend N L f))) x = cubeSum L f := by
  rw [cubeSum_eq]
  simp only [Del_cube, ← Fintype.sum_prod_type (f := fun y : ZMod N × ZMod N => _), ← Fintype.sum_prod_type']
  symm
  refine sum_bij_ne_zero (fun x _ _ => ((x.1 : ZMod N), (x.2.1 : ZMod N), (x.2.2.1 : ZMod N), (x.2.2.2 : ZMod N))) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨x, a, b, e⟩ h _ ⟨x', a', b', e'⟩ h' _ heq
    simp only [mem_product, mem_Icc] at h h'
    simp only [Prod.mk.injEq] at heq
    have key : ∀ {u v : ℤ}, -(L : ℤ) ≤ u → u ≤ L → -(L : ℤ) ≤ v → v ≤ L → (u : ZMod N) = (v : ZMod N) → u = v := by
      intro u v h1 h2 h3 h4 h5
      have h6 := (ZMod.intCast_eq_intCast_iff_dvd_sub u v N).1 h5
      have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
      omega
    obtain ⟨e1, e2, e3, e4⟩ := heq
    rw [key (by omega) (by omega) (by omega) (by omega) e1, key (by omega) (by omega) (by omega) (by omega) e2,
      key (by omega) (by omega) (by omega) (by omega) e3, key (by omega) (by omega) (by omega) (by omega) e4]
  · rintro ⟨x, a, b, e⟩ - hne
    dsimp only at hne
    have h1 : extend N L f x ≠ 0 := fun h => hne (by unfold cubeTerm; rw [h]; simp)
    have h2 : extend N L f (x + a) ≠ 0 := fun h => hne (by unfold cubeTerm; rw [h]; simp)
    have h3 : extend N L f (x + b) ≠ 0 := fun h => hne (by unfold cubeTerm; rw [h]; simp)
    have h4 : extend N L f (x + e) ≠ 0 := fun h => hne (by unfold cubeTerm; rw [h]; simp)
    have h1 := extend_ne h1
    have h2 := extend_ne h2
    have h3 := extend_ne h3
    have h4 := extend_ne h4
    have hx : (((x.val : ℤ)) : ZMod N) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hd : ∀ a : ZMod N, ((((x + a).val : ℤ) - (x.val : ℤ) : ℤ) : ZMod N) = a := fun a => by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hm : ((x.val : ℤ), ((x + a).val : ℤ) - x.val, ((x + b).val : ℤ) - x.val, ((x + e).val : ℤ) - x.val) ∈
        Icc (1 : ℤ) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L := by
      simp only [mem_product, mem_Icc]
      omega
    have hv : cubeTerm (cutoffL L f) (x.val : ℤ) (((x + a).val : ℤ) - x.val) (((x + b).val : ℤ) - x.val) (((x + e).val : ℤ) - x.val) =
        cubeTerm (extend N L f) x a b e := by
      have h5 := cube_cast hN f hm
      dsimp only at h5
      rw [h5, hx, hd, hd, hd]
    exact ⟨_, hm, by dsimp only; rw [hv]; exact hne, by dsimp only; rw [hx, hd, hd, hd]⟩
  · rintro x hx -
    exact cube_cast hN f hx

/-- **The norm does not depend on the cyclic group**: it is the norm of the coordinate statement. -/
theorem intervalU3_eq {N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hN : 8 * L ≤ N) (f : ℤ → ℂ) : intervalU3 N L f = gowersU3 L f := by
  have hN0 : ‖(N : ℂ) ^ 4‖ ≠ 0 := norm_ne_zero_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N)))
  unfold intervalU3 cyclicU3 gowersU3
  rw [cyclic_cube hL hN, cyclic_cube hL hN, ← Real.div_rpow (norm_nonneg _) (norm_nonneg _), norm_div, norm_div, div_div_div_cancel_right₀ hN0]

/-! ### Theorem 4.7 -/

/-- The conclusion of Theorem 4.7. -/
def Witness (C L : ℕ) (f : ℤ → ℂ) (δ : ℝ) : Prop :=
  ∃ (p r : ℕ) (𝔤 G : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤) (_ : Group G) (N : Nilmanifold p r 𝔤 G)
    (g : ℤ → G) (F : G ⧸ N.Γ → ℂ) (M K ε : ℝ),
    ((p + r : ℕ) : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧
    N.Complexity M ∧ M ≤ quasiBound C δ ∧
    N.Poly g ∧
    N.LipNorm F K ∧ K ≤ quasiBound C δ ∧
    0 < ε ∧ ε⁻¹ ≤ quasiBound C δ ∧
    ε ≤ ‖(1 / (L : ℂ)) * ∑ n ∈ Icc (1 : ℤ) L, f n * starRingEnd ℂ (F (g n : G ⧸ N.Γ))‖

/-! ### Example: the Heisenberg nilmanifold

The definition of `Nilmanifold` is not empty, and it contains a noncommutative group. -/

/-- The Heisenberg Lie algebra: `⁅X₀, X₁⁆ = X₂`. -/
def Heis : Type := Fin 3 → ℝ

instance : AddCommGroup Heis := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Heis := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

theorem Heis.ext' {u v : Heis} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem Heis.add_apply' (u v : Heis) (i : Fin 3) : (u + v) i = u i + v i := rfl
@[simp] theorem Heis.neg_apply' (u : Heis) (i : Fin 3) : (-u) i = -u i := rfl
@[simp] theorem Heis.zero_apply' (i : Fin 3) : (0 : Heis) i = 0 := rfl
@[simp] theorem Heis.smul_apply' (a : ℝ) (u : Heis) (i : Fin 3) : (a • u) i = a * u i := rfl

instance : Bracket Heis Heis := ⟨fun u v => ![0, 0, u 0 * v 1 - u 1 * v 0]⟩

@[simp] theorem Heis.lie0 (u v : Heis) : ⁅u, v⁆ 0 = 0 := rfl
@[simp] theorem Heis.lie1 (u v : Heis) : ⁅u, v⁆ 1 = 0 := rfl
@[simp] theorem Heis.lie2 (u v : Heis) : ⁅u, v⁆ 2 = u 0 * v 1 - u 1 * v 0 := rfl

instance : LieRing Heis where
  add_lie u v w := Heis.ext' (by simp) (by simp) (by simp <;> ring)
  lie_add u v w := Heis.ext' (by simp) (by simp) (by simp <;> ring)
  lie_self u := Heis.ext' (by simp) (by simp) (by simp <;> ring)
  leibniz_lie u v w := Heis.ext' (by simp) (by simp) (by simp)

instance : LieAlgebra ℝ Heis where
  lie_smul a u v := Heis.ext' (by simp) (by simp) (by simp <;> ring)

/-- The Heisenberg group, in coordinates of the first kind. -/
structure HeisG where
  log : Heis

theorem HeisG.ext' {g h : HeisG} (e : g.log = h.log) : g = h := by
  cases g; cases h; cases e; rfl

instance : Mul HeisG := ⟨fun g h => ⟨g.log + h.log + (1 / 2 : ℝ) • ⁅g.log, h.log⁆⟩⟩
instance : One HeisG := ⟨⟨0⟩⟩
instance : Inv HeisG := ⟨fun g => ⟨-g.log⟩⟩

@[simp] theorem HeisG.mul0 (g h : HeisG) : (g * h).log 0 = g.log 0 + h.log 0 := by
  show g.log 0 + h.log 0 + (1 / 2 : ℝ) * 0 = _
  rw [mul_zero, add_zero]
@[simp] theorem HeisG.mul1 (g h : HeisG) : (g * h).log 1 = g.log 1 + h.log 1 := by
  show g.log 1 + h.log 1 + (1 / 2 : ℝ) * 0 = _
  rw [mul_zero, add_zero]
@[simp] theorem HeisG.mul2 (g h : HeisG) :
    (g * h).log 2 = g.log 2 + h.log 2 + (1 / 2 : ℝ) * (g.log 0 * h.log 1 - g.log 1 * h.log 0) := rfl
@[simp] theorem HeisG.one_apply (i : Fin 3) : (1 : HeisG).log i = 0 := rfl
@[simp] theorem HeisG.inv_apply (g : HeisG) (i : Fin 3) : (g⁻¹).log i = -g.log i := rfl

instance : Group HeisG where
  mul_assoc a b c := HeisG.ext' (Heis.ext' (by simp <;> ring) (by simp <;> ring) (by simp <;> ring))
  one_mul a := HeisG.ext' (Heis.ext' (by simp) (by simp) (by simp))
  mul_one a := HeisG.ext' (Heis.ext' (by simp) (by simp) (by simp))
  inv_mul_cancel a := HeisG.ext' (Heis.ext' (by simp) (by simp) (by simp <;> ring))

/-- The basis `X₀, X₁, X₂`. -/
def Heis.basis : Module.Basis (Fin (2 + 1)) ℝ Heis := Pi.basisFun ℝ (Fin 3)

theorem Heis.basis_apply (i j : Fin 3) : (Heis.basis i : Heis) j = if j = i then 1 else 0 := by
  show (Pi.basisFun ℝ (Fin 3) i) j = _
  rw [Pi.basisFun_apply, Pi.single_apply]

/-- The structure constants. -/
def Heis.const (i j k : Fin (2 + 1)) : ℚ :=
  if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0

def HeisG.expGroup : ExpGroup Heis HeisG where
  exp := ⟨HeisG.mk, HeisG.log, fun _ => rfl, fun _ => rfl⟩
  exp_mul x y := HeisG.ext' rfl

theorem HeisG.secondKind_log (t : Fin (2 + 1) → ℝ) :
    (HeisG.expGroup.secondKind Heis.basis t).log 0 = t 0 ∧ (HeisG.expGroup.secondKind Heis.basis t).log 1 = t 1 ∧
      (HeisG.expGroup.secondKind Heis.basis t).log 2 = t 2 + t 0 * t 1 / 2 := by
  have h : HeisG.expGroup.secondKind Heis.basis t =
      HeisG.mk (t 0 • Heis.basis 0) * (HeisG.mk (t 1 • Heis.basis 1) * (HeisG.mk (t 2 • Heis.basis 2) * 1)) := by
    unfold ExpGroup.secondKind
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil]
    rfl
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Heis.basis_apply] <;> ring

/-- **The Heisenberg nilmanifold.** -/
def heisenberg : Nilmanifold 2 1 Heis HeisG where
  toExpGroup := HeisG.expGroup
  G₂ :=
    { carrier := {g | g.log 0 = 0 ∧ g.log 1 = 0}
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      one_mem' := ⟨HeisG.one_apply 0, HeisG.one_apply 1⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  comm_mem x y := ⟨by simp, by simp⟩
  comm_one x y hy := by
    have h0 : y.log 0 = 0 := hy.1
    have h1 : y.log 1 = 0 := hy.2
    exact HeisG.ext' (Heis.ext' (by simp) (by simp)
      (by simp [h0, h1] <;> ring))
  X := Heis.basis
  adapted v := by
    constructor
    · rintro ⟨h0, h1⟩
      change v 0 = 0 at h0
      change v 1 = 0 at h1
      have e : v = v 2 • Heis.basis (Fin.natAdd 2 (0 : Fin 1)) :=
        Heis.ext' (by rw [h0, Heis.smul_apply', Heis.basis_apply]; simp [Fin.ext_iff]) (by rw [h1, Heis.smul_apply', Heis.basis_apply]; simp [Fin.ext_iff])
          (by rw [Heis.smul_apply', Heis.basis_apply]; simp [Fin.ext_iff])
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · intro h
      show v 0 = 0 ∧ v 1 = 0
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        beta_reduce
        rw [Heis.basis_apply, Heis.basis_apply]
        constructor <;> · rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this <;> omega
      | zero => exact ⟨rfl, rfl⟩
      | add x y _ _ hx hy => exact ⟨by rw [Heis.add_apply', hx.1, hy.1, add_zero], by rw [Heis.add_apply', hx.2, hy.2, add_zero]⟩
      | smul a x _ hx => exact ⟨by rw [Heis.smul_apply', hx.1, mul_zero], by rw [Heis.smul_apply', hx.2, mul_zero]⟩
  c := Heis.const
  bracket i j := by
    have e : ∀ f : Fin (2 + 1) → Heis, ∑ k, f k = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
    rw [e]
    fin_cases i <;> fin_cases j <;>
      refine Heis.ext' ?_ ?_ ?_ <;> simp [Heis.const, Heis.basis_apply]
  Γ :=
    { carrier := {g | (∃ a : ℤ, g.log 0 = a) ∧ (∃ b : ℤ, g.log 1 = b) ∧ ∃ m : ℤ, g.log 2 - g.log 0 * g.log 1 / 2 = m}
      mul_mem' := by
        rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩, m, hm⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, m', hm'⟩
        refine ⟨⟨a + a', by simp [ha, ha']⟩, ⟨b + b', by simp [hb, hb']⟩, m + m' - b * a', ?_⟩
        push_cast
        rw [← hm, ← hm', ← hb, ← ha']
        simp <;> ring
      one_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, 0, by simp⟩
      inv_mem' := by
        rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩, m, hm⟩
        refine ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩, -m - a * b, ?_⟩
        push_cast
        rw [← hm, ← ha, ← hb]
        simp <;> ring }
  lattice t := by
    obtain ⟨h0, h1, h2⟩ := HeisG.secondKind_log t
    show ((∃ a : ℤ, (HeisG.expGroup.secondKind Heis.basis t).log 0 = a) ∧ (∃ b : ℤ, (HeisG.expGroup.secondKind Heis.basis t).log 1 = b) ∧
      ∃ m : ℤ, (HeisG.expGroup.secondKind Heis.basis t).log 2 - (HeisG.expGroup.secondKind Heis.basis t).log 0 *
        (HeisG.expGroup.secondKind Heis.basis t).log 1 / 2 = m) ↔ _
    rw [h0, h1, h2, add_sub_cancel_right]
    constructor
    · rintro ⟨a, b, m⟩ i
      fin_cases i
      · exact a
      · exact b
      · exact m
    · exact fun h => ⟨h 0, h 1, h 2⟩

/-- The Heisenberg group is not commutative. -/
theorem heisenberg_noncomm : ∃ x y : HeisG, x * y ≠ y * x := by
  refine ⟨⟨Heis.basis 0⟩, ⟨Heis.basis 1⟩, fun h => ?_⟩
  have h1 := congrArg (fun g : HeisG => g.log 2) h
  simp [Heis.basis_apply] at h1 <;> norm_num at h1

end
end TrilinearHilbert.Manuscript.Nil

namespace TrilinearHilbert.Manuscript

/-- **Theorem 4.7 (Leng–Sah–Sawhney) in the words of the paper**, as a proposition: there is one constant `C` such that for every 1-bounded
`f : [L] → ℂ` with `‖f‖_{U³[L]} ≥ δ` there are a degree-two filtered nilmanifold `G/Γ`, an adapted polynomial sequence `g : ℤ → G` and `F : G/Γ → ℂ` with
`|(1/L) ∑ f(n) conj F(g(n)Γ)| ≥ ε`.  The dimension is at most `C(1 + log(1/δ))^C`; the complexity, the Lipschitz norm of `F` and `1/ε` are at most
`exp(C(1 + log(1/δ))^C)`. -/
def LengSahSawhneyNilmanifold : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (L N : ℕ) [NeZero N] (f : ℤ → ℂ) (δ : ℝ), 1 ≤ L → 8 * L ≤ N → 0 < δ → δ < 1 / 2 →
    (∀ n : ℤ, 1 ≤ n → n ≤ L → ‖f n‖ ≤ 1) → δ ≤ Nil.intervalU3 N L f → Nil.Witness C L f δ

namespace Nil
open Finset
noncomputable section

/-- The bounds for one witness. -/
theorem Witness.coordinates {C L : ℕ} {f : ℤ → ℂ} {δ₀ : ℝ} (h : Witness C L f δ₀) {W : ℝ}
    (hW : (C : ℝ) * (1 + Real.log (1 / δ₀)) ^ C ≤ W) (hW0 : 0 ≤ W) {C' : ℕ} {δ : ℝ}
    (h' : 4 * W ≤ C' * (1 + Real.log (1 / δ)) ^ C') : InverseWitness C' L f δ := by
  obtain ⟨p, r, 𝔤, G, _, _, _, N, g, F, M, K, ε, hd, hc, hM, hg, ⟨A, B, hB, hAB, hA, hF⟩, hK, hε, hε', hcor⟩ := h
  have hqb : quasiBound C δ₀ ≤ Real.exp W := Real.exp_le_exp.2 hW
  have hqb' : Real.exp (4 * W) ≤ quasiBound C' δ := Real.exp_le_exp.2 h'
  have he : Real.exp W ≤ Real.exp (4 * W) := Real.exp_le_exp.2 (by linarith)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA ((1 : G) : G ⧸ N.Γ))
  have hKe : K ≤ Real.exp W := hK.trans hqb
  obtain ⟨z0, θ, s0, s1, s2, horb⟩ := N.poly_orbit hg
  have hcoef : ∀ k i j, |(N.two.coeff k i j : ℝ)| ≤ Real.exp W := fun k i j => by
    show |(((if j < i then (N.c (Fin.castAdd r i) (Fin.castAdd r j) (Fin.natAdd p k)).num else 0 : ℤ)) : ℝ)| ≤ _
    split_ifs
    · exact (hc _ _ _).1.trans (hM.trans hqb)
    · rw [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
  have hp : (p : ℝ) ≤ W := by
    refine le_trans ?_ (hd.trans hW)
    exact_mod_cast Nat.le_add_right p r
  have hbound : B * (1 + 2 * (p : ℝ) ^ 2 * Real.exp W) ≤ Real.exp (4 * W) := by
    have e1 : (1 : ℝ) ≤ Real.exp W := Real.one_le_exp hW0
    have e2 : (p : ℝ) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2
    have e3 : 1 + 2 * W ^ 2 ≤ Real.exp (2 * W) := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2 * W) (by linarith)
      nlinarith
    have e4 : Real.exp (4 * W) = Real.exp W * (Real.exp W * Real.exp (2 * W)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e4]
    refine mul_le_mul (by linarith) ?_ (by positivity) (Real.exp_pos _).le
    calc 1 + 2 * (p : ℝ) ^ 2 * Real.exp W ≤ Real.exp W + 2 * W ^ 2 * Real.exp W :=
          add_le_add e1 (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      _ = Real.exp W * (1 + 2 * W ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
  refine ⟨p, r, N.two, z0, θ, s0, s1, s2, fun a => starRingEnd ℂ (F (N.E (Nilmanifold.join a) : G ⧸ N.Γ)), Real.exp (4 * W), ε,
    ?_, hqb', fun k i j => (hcoef k i j).trans he, ?_, ?_, ?_, hε, hε'.trans (hqb.trans he), ?_⟩
  · exact (hd.trans hW).trans (le_trans (by linarith) h')
  · intro a m k
    dsimp only
    rw [N.join_mul]
    congr 2
    refine (QuotientGroup.mk_mul_of_mem _ ((N.lattice _).2 fun i => ?_))
    refine Fin.addCases (fun i => ⟨m i, ?_⟩) (fun j => ⟨k j, ?_⟩) i
    · rw [Nilmanifold.join_hor]; rfl
    · rw [Nilmanifold.join_ver]; rfl
  · intro a
    rw [RCLike.norm_conj]
    exact (hA _).trans ((by linarith : A ≤ Real.exp W).trans he)
  · intro a b _ hb
    dsimp only
    rw [← map_sub, RCLike.norm_conj]
    refine (hF _ _).trans ?_
    calc _ ≤ B * ((1 + 2 * (p : ℝ) ^ 2 * Real.exp W) * dist a b) :=
          mul_le_mul_of_nonneg_left ((N.distQ_le _ _).trans (N.ψ_div_le (Real.exp_pos _).le hcoef a b hb)) hB
      _ = B * (1 + 2 * (p : ℝ) ^ 2 * Real.exp W) * dist a b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound dist_nonneg
  · refine hcor.trans (le_of_eq ?_)
    congr 1
    rw [one_div, inv_mul_eq_div]
    congr 1
    exact sum_congr rfl fun n _ => by rw [horb n]

end
end Nil

/-- **The statement in the words of the paper implies the statement in coordinates.** -/
theorem lengSahSawhney_of_nilmanifold (h : LengSahSawhneyNilmanifold) : LengSahSawhney := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨4 * C * 3 ^ C, ?_, fun L f δ hL hδ hδ1 hf hU => ?_⟩
  · have : 0 < 3 ^ C := by positivity
    nlinarith
  haveI : NeZero (8 * L) := ⟨by omega⟩
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + Real.log (1 / δ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by linarith
  have hCC : C ≤ 4 * C * 3 ^ C := by
    have : 0 < 3 ^ C := by positivity
    nlinarith
  -- it suffices to use the statement at `δ₀ ≤ δ` with `1 + log (1/δ₀) ≤ 3 x`
  have key : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 / 2 → δ₀ ≤ δ → 1 + Real.log (1 / δ₀) ≤ 3 * x → InverseWitness (4 * C * 3 ^ C) L f δ := by
    intro δ₀ h1 h2 h3 h4
    have h5 := h L (8 * L) f δ₀ hL le_rfl h1 h2 (fun n _ _ => hf n) (h3.trans (by rw [Nil.intervalU3_eq hL le_rfl]; exact hU))
    have h6 : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg (by rw [le_div_iff₀ h1]; linarith)
    refine h5.coordinates (W := C * (3 * x) ^ C) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h4 C) (Nat.cast_nonneg _)) (by positivity) ?_
    rw [← hx]
    push_cast
    calc 4 * ((C : ℝ) * (3 * x) ^ C) = 4 * C * 3 ^ C * x ^ C := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hCC) (by positivity)
  rcases lt_or_ge δ (1 / 2) with h1 | h1
  · exact key δ hδ h1 le_rfl (by linarith)
  · refine key (1 / 4) (by norm_num) (by norm_num) (by linarith) ?_
    have h2 : Real.log (1 / (1 / 4)) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at this ⊢
      linarith
    linarith

end TrilinearHilbert.Manuscript

/-!
# The nilmanifolds of Theorem 4.7 are nilmanifolds

The first part of this file describes a nilmanifold `G/Γ` by algebraic data: the Lie algebra, a bijection `exp` with the Baker–Campbell–Hausdorff formula,
a Malcev basis, a filtration and a lattice.  This part proves that such data always give a nilmanifold in the usual sense, with the definitions of Mathlib.
`N.Model` is the group `G` in the coordinates of the second kind (`modelEquiv` is an isomorphism of groups).

* `LieGroup` instance — `G` is a real analytic Lie group;
* `model_simplyConnected` — it is simply connected, hence connected;
* `L_bracket`, `L_bijective` — its Lie algebra, as defined in Mathlib by left invariant vector fields, is `𝔤`;
* `exp_add`, `exp_deriv` — `t ↦ exp(tx)` is the one-parameter subgroup with velocity `x`, so `exp` is the exponential map;
* `G₂C_closed` — `G₂` is a closed subgroup;
* `Γ_discrete`, `quotient_compact` — `Γ` is discrete and `G/Γ` is compact;
* `G₂_cocompact` — `Γ ∩ G₂` is cocompact in `G₂`, so the filtration is rational.

The converse, that every connected, simply connected nilpotent Lie group of step two is of this form, is a classical theorem.  It is not proved here.
-/

namespace TrilinearHilbert.Manuscript.Nil
open Finset
open scoped Manifold ContDiff
noncomputable section

variable {𝔤 G : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Group G]

namespace Nilmanifold
variable {p r : ℕ}

/-- The group `G` in the coordinates of the second kind; the underlying space is `ℝ^(p+r)`. -/
def Model (_ : Nilmanifold p r 𝔤 G) : Type := Fin (p + r) → ℝ

variable (N : Nilmanifold p r 𝔤 G)

instance : TopologicalSpace N.Model := inferInstanceAs (TopologicalSpace (Fin (p + r) → ℝ))
instance : ChartedSpace (Fin (p + r) → ℝ) N.Model := inferInstanceAs (ChartedSpace (Fin (p + r) → ℝ) (Fin (p + r) → ℝ))
instance (n : ℕ∞ω) : IsManifold 𝓘(ℝ, Fin (p + r) → ℝ) n N.Model :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Fin (p + r) → ℝ) n (Fin (p + r) → ℝ))
instance : T2Space N.Model := inferInstanceAs (T2Space (Fin (p + r) → ℝ))
instance : ContractibleSpace N.Model := inferInstanceAs (ContractibleSpace (Fin (p + r) → ℝ))

/-- The multiplication in the coordinates. -/
def mulC (t u : Fin (p + r) → ℝ) : Fin (p + r) → ℝ := t + u + N.bet t u
/-- The inverse in the coordinates. -/
def invC (t : Fin (p + r) → ℝ) : Fin (p + r) → ℝ := 0 - t - N.bet (0 - t) t

theorem E_zero : N.E 0 = 1 := by
  have h := N.E_mul 0 0
  rw [N.bet_left (fun _ => rfl), add_zero, add_zero] at h
  exact mul_eq_left.1 h

theorem mulC_assoc (a b c : Fin (p + r) → ℝ) : N.mulC (N.mulC a b) c = N.mulC a (N.mulC b c) := N.E_inj (by
  unfold mulC
  rw [← E_mul, ← E_mul, ← E_mul, ← E_mul, mul_assoc])

theorem zero_mulC (a : Fin (p + r) → ℝ) : N.mulC 0 a = a := N.E_inj (by
  unfold mulC
  rw [← E_mul, E_zero, one_mul])

theorem mulC_zero (a : Fin (p + r) → ℝ) : N.mulC a 0 = a := N.E_inj (by
  unfold mulC
  rw [← E_mul, E_zero, mul_one])

theorem invC_mulC (a : Fin (p + r) → ℝ) : N.mulC (N.invC a) a = 0 := N.E_inj (by
  unfold mulC invC
  rw [← E_mul, ← E_div, E_zero, one_mul, inv_mul_cancel])

instance : Group N.Model where
  mul := N.mulC
  one := (0 : Fin (p + r) → ℝ)
  inv := N.invC
  mul_assoc := N.mulC_assoc
  one_mul := N.zero_mulC
  mul_one := N.mulC_zero
  inv_mul_cancel := N.invC_mulC

/-- **The coordinates are an isomorphism of groups.** -/
def modelEquiv : N.Model ≃* G where
  toFun := N.E
  invFun := N.ψ
  left_inv := N.ψ_E
  right_inv := N.E_ψ
  map_mul' a b := (N.E_mul a b).symm

theorem bet_smooth : ContDiff ℝ ω fun q : (Fin (p + r) → ℝ) × (Fin (p + r) → ℝ) => N.bet q.1 q.2 := by
  refine contDiff_pi.2 fun k => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  split_ifs
  · fun_prop
  · fun_prop

end Nilmanifold

theorem smooth_two {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → V → V} (h : ContDiff ℝ ω fun q : V × V => F q.1 q.2) :
    ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ω fun q : V × V => F q.1 q.2 :=
  h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

theorem mlie_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : (y : V) → TangentSpace 𝓘(ℝ, V) y) (x : V) :
    VectorField.mlieBracket 𝓘(ℝ, V) A B x = VectorField.lieBracket ℝ (A : V → V) (B : V → V) x := by
  have h := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := V) (V := A) (W := B) (s := Set.univ)) x
  rw [VectorField.mlieBracketWithin_univ] at h
  exact h.trans (congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (V := (A : V → V)) (W := (B : V → V))) x)

theorem smooth_one {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → V} (h : ContDiff ℝ ω F) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω F :=
  h.contMDiff

theorem inv_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V → V → V} (h : ContDiff ℝ ω fun q : V × V => B q.1 q.2) :
    ContDiff ℝ ω fun t : V => 0 - t - B (0 - t) t := by
  have h1 : ContDiff ℝ ω fun t : V => 0 - t := contDiff_const.sub contDiff_id
  exact h1.sub (h.comp (h1.prodMk contDiff_id))

theorem add_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] : ContDiff ℝ ω fun q : V × V => q.1 + q.2 :=
  contDiff_fst.add contDiff_snd

namespace Nilmanifold
variable {p r : ℕ} (N : Nilmanifold p r 𝔤 G)

theorem mulC_smooth : ContDiff ℝ ω fun q : (Fin (p + r) → ℝ) × (Fin (p + r) → ℝ) => N.mulC q.1 q.2 := by
  have h : ContDiff ℝ ω fun q : (Fin (p + r) → ℝ) × (Fin (p + r) → ℝ) => q.1 + q.2 + N.bet q.1 q.2 :=
    ContDiff.add add_smooth N.bet_smooth
  exact h

theorem invC_smooth : ContDiff ℝ ω N.invC := inv_smooth (V := Fin (p + r) → ℝ) (B := N.bet) N.bet_smooth

/-- **`G` is a Lie group**: in the coordinates, multiplication and inverse are analytic. -/
instance : LieGroup 𝓘(ℝ, Fin (p + r) → ℝ) ω N.Model where
  contMDiff_mul := smooth_two (V := Fin (p + r) → ℝ) (F := N.mulC) N.mulC_smooth
  contMDiff_inv := smooth_one (V := Fin (p + r) → ℝ) (F := N.invC) N.invC_smooth

/-- **`G` is simply connected.** -/
theorem model_simplyConnected : SimplyConnectedSpace N.Model := inferInstance

/-! ### The Lie algebra -/

/-- The bilinear map as a continuous linear map in the first variable. -/
def betL (u : Fin (p + r) → ℝ) : (Fin (p + r) → ℝ) →L[ℝ] (Fin (p + r) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => N.bet t u
      map_add' := fun t t' => N.bet_add_left t t' u
      map_smul' := fun a t => by
        funext k
        rw [RingHom.id_apply, Pi.smul_apply]
        unfold bet
        rw [smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        · rw [smul_zero] }

/-- The bilinear map as a continuous linear map in the second variable. -/
def betR (t : Fin (p + r) → ℝ) : (Fin (p + r) → ℝ) →L[ℝ] (Fin (p + r) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => N.bet t u
      map_add' := fun u u' => N.bet_add_right t u u'
      map_smul' := fun a u => by
        funext k
        rw [RingHom.id_apply, Pi.smul_apply]
        unfold bet
        rw [smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        · rw [smul_zero] }

theorem left_deriv (g u : Fin (p + r) → ℝ) : HasFDerivAt (N.mulC g) (ContinuousLinearMap.id ℝ (Fin (p + r) → ℝ) + N.betR g) u := by
  have h : HasFDerivAt (fun u => g + u + N.betR g u) (ContinuousLinearMap.id ℝ (Fin (p + r) → ℝ) + N.betR g) u :=
    ((hasFDerivAt_id u).const_add g).add (N.betR g).hasFDerivAt
  exact h

/-- A vector of `ℝ^(p+r)` as an element of the Lie algebra which Mathlib attaches to the Lie group `N.Model`. -/
def toLie (v : Fin (p + r) → ℝ) : GroupLieAlgebra 𝓘(ℝ, Fin (p + r) → ℝ) N.Model := v

/-- An element of the Lie algebra of `N.Model` as a vector of `ℝ^(p+r)`. -/
def ofLie (v : GroupLieAlgebra 𝓘(ℝ, Fin (p + r) → ℝ) N.Model) : Fin (p + r) → ℝ := v

/-- The left invariant vector field of `v` in the coordinates. -/
def fld (v g : Fin (p + r) → ℝ) : Fin (p + r) → ℝ := v + N.bet g v

theorem invariant_field (v : Fin (p + r) → ℝ) : mulInvariantVectorField (N.toLie v) = N.fld v := by
  funext g
  have h : mfderiv 𝓘(ℝ, Fin (p + r) → ℝ) 𝓘(ℝ, Fin (p + r) → ℝ) (N.mulC g) (0 : Fin (p + r) → ℝ) =
      ContinuousLinearMap.id ℝ (Fin (p + r) → ℝ) + N.betR g := by
    rw [mfderiv_eq_fderiv]
    exact (N.left_deriv g 0).fderiv
  exact congrArg (fun T : (Fin (p + r) → ℝ) →L[ℝ] (Fin (p + r) → ℝ) => T v) h

theorem field_deriv (v g : Fin (p + r) → ℝ) : HasFDerivAt (N.fld v) (N.betL v) g := by
  have h : HasFDerivAt (fun g => v + N.betL v g) (N.betL v) g := (N.betL v).hasFDerivAt.const_add v
  exact h

theorem lieBracket_fld (v w : Fin (p + r) → ℝ) : VectorField.lieBracket ℝ (N.fld v) (N.fld w) 0 = N.bet v w - N.bet w v := by
  unfold VectorField.lieBracket
  rw [(N.field_deriv w 0).fderiv, (N.field_deriv v 0).fderiv]
  unfold fld
  rw [N.bet_left (t := 0) (fun _ => rfl), N.bet_left (t := 0) (fun _ => rfl), add_zero, add_zero]
  rfl

/-- The bracket of Mathlib on the Lie algebra of the Lie group `N.Model`, in the coordinates. -/
theorem bracket_model (v w : Fin (p + r) → ℝ) : N.ofLie ⁅N.toLie v, N.toLie w⁆ = N.bet v w - N.bet w v := by
  rw [GroupLieAlgebra.bracket_def, invariant_field, invariant_field, ← lieBracket_fld]
  exact mlie_eq (N.fld v) (N.fld w) 0

theorem L_sub (t u : Fin (p + r) → ℝ) : N.L (t - u) = N.L t - N.L u := by
  rw [eq_sub_iff_add_eq, ← L_add, sub_add_cancel]

/-- **The Lie algebra of the Lie group `N.Model`, as defined in Mathlib, is `𝔤`**: the linear bijection `v ↦ ∑ vᵢ Xᵢ` preserves the bracket. -/
theorem L_bracket (v w : GroupLieAlgebra 𝓘(ℝ, Fin (p + r) → ℝ) N.Model) : N.L (N.ofLie ⁅v, w⁆) = ⁅N.L (N.ofLie v), N.L (N.ofLie w)⁆ := by
  have h := N.bracket_model (N.ofLie v) (N.ofLie w)
  have h' : N.ofLie ⁅v, w⁆ = N.bet (N.ofLie v) (N.ofLie w) - N.bet (N.ofLie w) (N.ofLie v) := h
  rw [h', L_sub, L_bet, L_bet]
  generalize N.ofLie v = t
  generalize N.ofLie w = u
  unfold L
  rw [sum_lie, sum_comm (f := fun i j => if j < i then (u i * t j) • ⁅N.X i, N.X j⁆ else 0), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [lie_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_lie, lie_smul, smul_smul]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, ← lie_skew (N.X i) (N.X j), smul_neg, zero_sub, mul_comm]
  · subst h; simp
  · rw [if_pos h, if_neg (not_lt.2 h.le), sub_zero]

theorem L_bijective : Function.Bijective N.L :=
  ⟨fun t u h => by funext i; rw [← N.repr_L t i, h, repr_L], fun v => ⟨_, N.L_repr v⟩⟩

/-! ### The exponential map -/

/-- `t ↦ exp(tx)` is a one-parameter subgroup. -/
theorem exp_add (x : 𝔤) (s t : ℝ) : N.exp ((s + t) • x) = N.exp (s • x) * N.exp (t • x) := by
  rw [N.exp_mul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, smul_zero, add_zero, add_smul]

/-- The coordinates of `exp(tx)`. -/
theorem ψ_exp (x : 𝔤) (t : ℝ) : N.ψ (N.exp (t • x)) = t • (fun i => N.X.repr x i) - (t ^ 2 / 2) • fun i => N.X.repr (N.Q fun i => N.X.repr x i) i := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (p + r) → ℝ, a = fun i => N.X.repr x i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (p + r) → ℝ, b = fun i => N.X.repr (N.Q a) i := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hx : N.L a = x := by rw [ha]; exact N.L_repr x
  have hy : N.L b = N.Q a := by rw [hb]; exact N.L_repr _
  have hsm : ∀ (c : ℝ) (v : Fin (p + r) → ℝ), N.L (c • v) = c • N.L v := fun c v => by
    unfold L
    rw [smul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  have hbv : Ver (-((t ^ 2 / 2) • b)) := fun i => by
    
    have h0 : b (Fin.castAdd r i) = 0 := by
      rw [hb]
      exact N.repr_V (show N.Q a ∈ N.V from N.quad_mem _) i
    rw [Pi.neg_apply, Pi.smul_apply, h0, smul_zero, neg_zero]
  have hQ : N.Q (t • a) = (t ^ 2) • N.Q a := by
    unfold Q quad
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, smul_lie, lie_smul, smul_smul]
      congr 1
      ring
    · rw [smul_zero]
  have key : N.E (t • a - (t ^ 2 / 2) • b) = N.exp (t • x) := by
    rw [sub_eq_add_neg, E_eq, N.Q_add hbv, hQ, ← sub_eq_add_neg, L_sub, hsm, hsm, hx, hy]
    congr 1
    module
  rw [← key, ψ_E]

/-- **`exp` is the exponential map of the Lie group**: `t ↦ exp(tx)` is a one-parameter subgroup (`exp_add`) whose velocity at `t = 0` is `x`. -/
theorem exp_deriv (x : 𝔤) : HasDerivAt (fun t : ℝ => N.ψ (N.exp (t • x))) (fun i => N.X.repr x i) 0 := by
  have h : (fun t : ℝ => N.ψ (N.exp (t • x))) = fun t : ℝ => t • (fun i => N.X.repr x i) - (t ^ 2 / 2) • fun i => N.X.repr (N.Q fun i => N.X.repr x i) i :=
    funext fun t => N.ψ_exp x t
  rw [h]
  have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (fun i => N.X.repr x i)
  have h2 := (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).smul_const (fun i => N.X.repr (N.Q fun i => N.X.repr x i) i)
  exact (h1.sub h2).congr_deriv (by simp)

/-! ### The subgroups -/

/-- The lattice in the coordinates. -/
def ΓC : Subgroup N.Model := N.Γ.comap N.modelEquiv.toMonoidHom

/-- The second group of the filtration in the coordinates. -/
def G₂C : Subgroup N.Model := N.G₂.comap N.modelEquiv.toMonoidHom

theorem mem_ΓC (t : N.Model) : t ∈ N.ΓC ↔ ∀ i, ∃ m : ℤ, (show Fin (p + r) → ℝ from t) i = m := N.lattice t

theorem mem_of_ver {t : Fin (p + r) → ℝ} (h : Ver t) : N.E t ∈ N.G₂ := by
  have h0 := N.Q_add (u := 0) h
  have h1 : N.Q (0 : Fin (p + r) → ℝ) = 0 := by unfold Q quad; simp
  rw [zero_add, h1] at h0
  rw [E_eq, h0, smul_zero, add_zero]
  refine (N.adapted _).2 (Submodule.sum_mem _ fun i _ => ?_)
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · rw [h i, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (N.X_mem k)

theorem mem_G₂C (t : N.Model) : t ∈ N.G₂C ↔ Ver (show Fin (p + r) → ℝ from t) := ⟨fun h => N.ver_of_mem h, fun h => N.mem_of_ver h⟩

/-- **`G₂` is a closed subgroup**, given by the vanishing of the horizontal coordinates. -/
theorem G₂C_closed : IsClosed (N.G₂C : Set N.Model) := by
  have h : (N.G₂C : Set N.Model) = ⋂ i : Fin p, {t : Fin (p + r) → ℝ | t (Fin.castAdd r i) = 0} := by
    refine Set.ext fun t => (N.mem_G₂C t).trans ?_
    exact ⟨fun h => Set.mem_iInter.2 fun i => h i, fun h i => Set.mem_iInter.1 h i⟩
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply (Fin.castAdd r i)) continuous_const

/-- **`Γ` is discrete.** -/
theorem Γ_discrete : DiscreteTopology N.ΓC := by
  refine discreteTopology_subtype_iff'.2 fun t ht => ⟨Metric.ball (α := Fin (p + r) → ℝ) t 1, Metric.isOpen_ball (α := Fin (p + r) → ℝ), ?_⟩
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    refine funext fun i => ?_
    obtain ⟨m, hm⟩ := (N.mem_ΓC t).1 ht i
    obtain ⟨n, hn⟩ := (N.mem_ΓC u).1 h2 i
    have h3 : |(n : ℝ) - m| < 1 := by
      rw [← hm, ← hn]
      exact lt_of_le_of_lt (dist_le_pi_dist (show Fin (p + r) → ℝ from u) t i) h1
    have h4 : |n - m| < 1 := by exact_mod_cast h3
    have h5 : n = m := by rw [Int.abs_lt_one_iff] at h4; omega
    exact hn.trans ((by rw [h5] : (n : ℝ) = m).trans hm.symm)
  · rintro rfl
    exact ⟨Metric.mem_ball_self (α := Fin (p + r) → ℝ) one_pos, ht⟩

/-- Every element is a product of an element of the unit cube and an element of `Γ`; for an element of `G₂` the second factor is in `G₂`. -/
theorem reduce (t : Fin (p + r) → ℝ) : ∃ u : Fin (p + r) → ℝ, (∀ i, ∃ m : ℤ, u i = m) ∧ (Ver t → Ver u) ∧
    N.mulC t u ∈ Set.Icc (0 : Fin (p + r) → ℝ) 1 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin p → ℝ, m = fun i => -(⌊t (Fin.castAdd r i)⌋ : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin r → ℝ, b = N.two.B (fun i => t (Fin.castAdd r i)) m := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → ℝ, k = fun j => -(⌊t (Fin.natAdd p j) + b j⌋ : ℝ) := ⟨_, rfl⟩
  have e1 : ∀ i, N.mulC t (join (m, k)) (Fin.castAdd r i) = Int.fract (t (Fin.castAdd r i)) := fun i => by
    unfold mulC
    rw [Pi.add_apply, Pi.add_apply, N.bet_ver, join_hor, hm, add_zero]
    exact (sub_eq_add_neg _ _).symm
  have e2 : ∀ j, N.mulC t (join (m, k)) (Fin.natAdd p j) = Int.fract (t (Fin.natAdd p j) + b j) := fun j => by
    unfold mulC
    rw [Pi.add_apply, Pi.add_apply, bet_eq, join_ver]
    simp only [join_hor]
    rw [← hb, hk, Int.fract]
    ring
  refine ⟨join (m, k), fun i => ?_, fun h i => ?_, fun i => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun i => ⟨-⌊t (Fin.castAdd r i)⌋, ?_⟩) (fun j => ⟨-⌊t (Fin.natAdd p j) + b j⌋, ?_⟩) i
    · rw [join_hor, hm, Int.cast_neg]
    · rw [join_ver, hk, Int.cast_neg]
  · rw [join_hor, hm]
    show -(⌊t (Fin.castAdd r i)⌋ : ℝ) = 0
    rw [h i, Int.floor_zero, Int.cast_zero, neg_zero]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [e1]; exact Int.fract_nonneg _
    · rw [e2]; exact Int.fract_nonneg _
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [e1]; exact (Int.fract_lt_one _).le
    · rw [e2]; exact (Int.fract_lt_one _).le

/-- The unit cube of `ℝ^(p+r)`. -/
def cube : Set N.Model := (Set.Icc 0 1 : Set (Fin (p + r) → ℝ))

/-- **`G/Γ` is compact.** -/
theorem quotient_compact : CompactSpace (N.Model ⧸ N.ΓC) := by
  have hc : IsCompact N.cube := isCompact_Icc (α := Fin (p + r) → ℝ)
  have hq : Continuous (QuotientGroup.mk : N.Model → N.Model ⧸ N.ΓC) := continuous_quot_mk
  refine ⟨?_⟩
  have h : (Set.univ : Set (N.Model ⧸ N.ΓC)) = QuotientGroup.mk '' N.cube := by
    symm
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, hu, -, hc⟩ := N.reduce t
    exact ⟨N.mulC t u, hc, QuotientGroup.mk_mul_of_mem (s := N.ΓC) t ((N.mem_ΓC u).2 hu)⟩
  rw [h]
  exact hc.image hq

/-- **`Γ ∩ G₂` is cocompact in `G₂`**: every element of `G₂` is a product of an element of the unit cube and an element of `Γ ∩ G₂`. -/
theorem G₂_cocompact (t : N.Model) (ht : t ∈ N.G₂C) : ∃ u ∈ N.ΓC ⊓ N.G₂C, t * u ∈ N.cube := by
  obtain ⟨u, hu, hv, hc⟩ := N.reduce t
  exact ⟨u, ⟨(N.mem_ΓC u).2 hu, (N.mem_G₂C u).2 (hv ((N.mem_G₂C t).1 ht))⟩, hc⟩

end Nilmanifold
end
end TrilinearHilbert.Manuscript.Nil
