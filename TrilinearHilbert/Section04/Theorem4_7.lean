/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section02.OuterReduction
import TrilinearHilbert.Section04.CubeForms
import TrilinearHilbert.Section04.Lemma4_2
import TrilinearHilbert.Section06.Lemma6_2_and_6_4

/-!
# Theorem 4.7 (Leng-Sah-Sawhney), the statement; Gevrey bounds

## Contents

1. Theorem 4.7 (Leng-Sah-Sawhney), the statement
2. Algebraic identities of Sections 4 and 6
3. Gevrey bounds and the quantitative half of Lemma 4.2 (pp. 15–16)
4. Derivative
5. Extremal
6. Uniform normalization
7. The interface of the inverse theorem
-/

/-!
# Theorem 4.7 (Leng-Sah-Sawhney), the statement

The manuscript quotes the quantitative inverse theorem for the `U³[L]` norm
(Leng, Sah and Sawhney, the case `s = 2` of their Theorem 1.2).  Here it is a
*proposition* `LengSahSawhney`.  Its proof is `InverseU3.lengSahSawhney` in the folder `InverseTheorem/`.
The results of the paper which use it take it as an argument `(hLSS : LengSahSawhney)`, and `Main.lean` supplies the proof.
The statement in the words of the paper, with a filtered nilmanifold, is `LengSahSawhneyNilmanifold` in
`Theorem4_7_Nilmanifold.lean`; `lengSahSawhney_of_nilmanifold` proves that it implies `LengSahSawhney`.

The statement uses the coordinates in which the manuscript applies the theorem
(proof of Lemma 4.9, p. 24).  In second-kind Malcev coordinates adapted to the
central subgroup `G₂`, a degree-two filtered nilmanifold is
`G = ℝ^p × ℝ^r`, `(z,s)(z',s') = (z+z', s+s'+B(z,z'))`, with `Γ = ℤ^p × ℤ^r`.  As
`Γ` is a subgroup, the structure constants of `B` are integers.  An adapted
polynomial sequence has affine `z(n)` and quadratic `s(n)`, with unrestricted real
coefficients.  The Lipschitz bound is recorded in coordinates over the box
`|z|_∞ ≤ 2`; p. 24 explains why this follows from the Malcev metric with a
quasipolynomial loss, which the constant `C` absorbs.

In contrast to `ExternalInverseInput`, the group, the orbit and the
invariance are explicit and `C` is uniform in `L`, `f`, `δ`.  (In that version
"is a nilmanifold" was an arbitrary proposition supplied by the witness, so that
hypothesis carried no information.)
-/

namespace TrilinearHilbert.Manuscript

open Finset

noncomputable section

/-! ### The discrete `U³[L]` norm -/

/-- Extension by zero from `{1, ..., L}`. -/
def cutoffL (L : ℕ) (f : ℤ → ℂ) (x : ℤ) : ℂ := if 1 ≤ x ∧ x ≤ L then f x else 0

/-- The sum of the eight-fold product over all three-dimensional cubes. -/
def cubeSum (L : ℕ) (f : ℤ → ℂ) : ℂ :=
  let g := cutoffL L f
  let c : ℂ → ℂ := starRingEnd ℂ
  ∑ x ∈ Icc (1 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
    ∑ e ∈ Icc (-(L : ℤ)) L,
      g x * c (g (x + a)) * c (g (x + b)) * c (g (x + e)) * g (x + a + b) *
        g (x + a + e) * g (x + b + e) * c (g (x + a + b + e))

/-- `‖f‖_{U³[L]}`, normalized by the indicator of the interval. -/
def gowersU3 (L : ℕ) (f : ℤ → ℂ) : ℝ :=
  (‖cubeSum L f‖ / ‖cubeSum L fun _ => 1‖) ^ (1 / 8 : ℝ)

/-! ### Two-step nilmanifolds in Malcev coordinates -/

/-- Integer structure constants of a two-step group with horizontal dimension `p`
and central dimension `r`. -/
structure TwoStep (p r : ℕ) where
  coeff : Fin r → Fin p → Fin p → ℤ

namespace TwoStep

variable {p r : ℕ} (G : TwoStep p r)

/-- The bilinear map `B`. -/
def B (z z' : Fin p → ℝ) : Fin r → ℝ :=
  fun k => ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * z' j

/-- The group law. -/
def mul (a b : (Fin p → ℝ) × (Fin r → ℝ)) : (Fin p → ℝ) × (Fin r → ℝ) :=
  (a.1 + b.1, a.2 + b.2 + G.B a.1 b.1)

theorem B_add_left (x y z : Fin p → ℝ) : G.B (x + y) z = G.B x z + G.B y z := by
  funext k
  show ∑ i, ∑ j, (G.coeff k i j : ℝ) * (x i + y i) * z j =
    ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * z j + ∑ i, ∑ j, (G.coeff k i j : ℝ) * y i * z j
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem B_add_right (x y z : Fin p → ℝ) : G.B x (y + z) = G.B x y + G.B x z := by
  funext k
  show ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * (y j + z j) =
    ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * y j + ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * z j
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The displayed law is associative, so it is a genuine group law. -/
theorem mul_assoc' (a b c : (Fin p → ℝ) × (Fin r → ℝ)) :
    G.mul (G.mul a b) c = G.mul a (G.mul b c) := by
  refine Prod.ext ?_ ?_
  · exact add_assoc _ _ _
  · show a.2 + b.2 + G.B a.1 b.1 + c.2 + G.B (a.1 + b.1) c.1 =
      a.2 + (b.2 + c.2 + G.B b.1 c.1) + G.B a.1 (b.1 + c.1)
    rw [B_add_left, B_add_right]
    abel

/-- Integer points as real points. -/
def latticePt (m : Fin p → ℤ) (k : Fin r → ℤ) : (Fin p → ℝ) × (Fin r → ℝ) :=
  (fun i => (m i : ℝ), fun j => (k j : ℝ))

/-- `F` is a function on `G/Γ`. -/
def Invariant (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) : Prop :=
  ∀ a m k, F (G.mul a (latticePt m k)) = F a

/-- An invariant function is periodic in the central coordinates. -/
theorem Invariant.central {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} (hF : G.Invariant F)
    (z : Fin p → ℝ) (s : Fin r → ℝ) (k : Fin r → ℤ) :
    F (z, s + fun j => (k j : ℝ)) = F (z, s) := by
  have h := hF (z, s) (fun _ => 0) k
  have e : G.mul (z, s) (latticePt (fun _ => 0) k) = (z, s + fun j => (k j : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext i
      show z i + ((0 : ℤ) : ℝ) = z i
      rw [Int.cast_zero, add_zero]
    · funext j
      show s j + (k j : ℝ) + ∑ i, ∑ l, (G.coeff j i l : ℝ) * z i * ((0 : ℤ) : ℝ) =
        s j + (k j : ℝ)
      simp
  rwa [e] at h

/-- The shift used on p. 24: `F(z,s) = F(z - m, s - B(z,m))` for integral `m`. -/
theorem Invariant.horizontal {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} (hF : G.Invariant F)
    (z : Fin p → ℝ) (s : Fin r → ℝ) (m : Fin p → ℤ) :
    F (z - (fun i => (m i : ℝ)), s - G.B z (fun i => (m i : ℝ))) = F (z, s) := by
  have h := hF (z, s) (fun i => -m i) (fun _ => 0)
  have e : G.mul (z, s) (latticePt (fun i => -m i) (fun _ => 0)) =
      (z - (fun i => (m i : ℝ)), s - G.B z (fun i => (m i : ℝ))) := by
    refine Prod.ext ?_ ?_
    · funext i
      show z i + ((-m i : ℤ) : ℝ) = z i - (m i : ℝ)
      push_cast
      ring
    · funext k
      show s k + ((0 : ℤ) : ℝ) + ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * ((-m j : ℤ) : ℝ) =
        s k - ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * (m j : ℝ)
      have h1 : ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * ((-m j : ℤ) : ℝ) =
          -∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * (m j : ℝ) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [h1, Int.cast_zero, add_zero, sub_eq_add_neg]
  rwa [e] at h

end TwoStep

/-- An adapted degree-two polynomial orbit; all coefficients are unrestricted. -/
def polyOrbit {p r : ℕ} (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ) (n : ℤ) :
    (Fin p → ℝ) × (Fin r → ℝ) :=
  (fun i => z0 i + n * θ i, fun k => s0 k + n * s1 k + (n : ℝ) ^ 2 * s2 k)

/-- The bound `exp(C (1 + log(1/δ))^C)`. -/
def quasiBound (C : ℕ) (δ : ℝ) : ℝ := Real.exp (C * (1 + Real.log (1 / δ)) ^ C)

/-- The conclusion of Theorem 4.7 for one function, with constant `C`. -/
def InverseWitness (C L : ℕ) (f : ℤ → ℂ) (δ : ℝ) : Prop :=
  ∃ (p r : ℕ) (G : TwoStep p r) (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ)
    (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) (M ε : ℝ),
    ((p + r : ℕ) : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧
    M ≤ quasiBound C δ ∧
    (∀ k i j, |(G.coeff k i j : ℝ)| ≤ M) ∧
    G.Invariant F ∧
    (∀ a, ‖F a‖ ≤ M) ∧
    (∀ a b, (∀ i, |a.1 i| ≤ 2) → (∀ i, |b.1 i| ≤ 2) → ‖F a - F b‖ ≤ M * dist a b) ∧
    0 < ε ∧ ε⁻¹ ≤ M ∧
    ε ≤ ‖(∑ n ∈ Icc (1 : ℤ) L, f n * F (polyOrbit z0 θ s0 s1 s2 n)) / (L : ℂ)‖

/-- **Theorem 4.7 (Leng-Sah-Sawhney)**, the statement; proved in `InverseTheorem/Nilmanifold.lean`. -/
def LengSahSawhney : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (f : ℤ → ℂ) (δ : ℝ), 1 ≤ L → 0 < δ → δ ≤ 1 →
    (∀ n, ‖f n‖ ≤ 1) → δ ≤ gowersU3 L f → InverseWitness C L f δ

end

end TrilinearHilbert.Manuscript

/-!
# Algebraic identities of Sections 4 and 6

The exact algebra used inside the proofs of Lemmas 4.3, 4.4, 4.5 and 6.1.
Bilinear forms are `TagPath.bf C x y = xᵀ C y` and `TagPath.sk C x y = xᵀ (C - Cᵀ) y`.

* `return_antisymmetry` (p. 17): `h'ᵀΩ(h,m) - hᵀΩ(h',m') = d_{h'}ᵀ A d_h - m'ᵀ A m`.
* `effective_identity` (p. 18): entrywise
  `2Λ + VᵀCV - VᵀA V_f = 2Λ* + V_sᵀ C_sk V_s`, under isotropy of the fast part.
* `sym_split`, `skew_split` (p. 19): the two splittings at the start of Lemma 4.4.
* `alpha_solution`, `progression_identity` (p. 20): the weights `α` of Lemma 4.5 and the
  exact identity that removes the `i`-phase.
* `kappa_identity`, `kappa_ne_zero` (p. 40): `c_i ξ_i ζ_i = -c_j ξ_j ζ_j ≠ 0` (Lemma 6.1).
-/

namespace TrilinearHilbert.Manuscript.Identities

open Finset Matrix TagPath
open scoped Classical

noncomputable section

variable {n : Type*} [Fintype n]

theorem bf_add_left' (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C (x + y) z = bf C x z + bf C y z := add_dotProduct _ _ _

theorem bf_add_right' (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C x (y + z) = bf C x y + bf C x z := by
  unfold bf
  rw [mulVec_add, dotProduct_add]

/-! ### Lemma 4.3 -/

/-- **Antisymmetrization of two returns** (p. 17).  Here `X = Vh = m + d`, `X' = Vh' =
m' + d'`, and `g = h'ᵀ 2Λ h = hᵀ 2Λ h'` by symmetry of `Λ`. -/
theorem return_antisymmetry (C : Matrix n n ℚ) (g : ℝ) (m d m' d' : n → ℝ) :
    (g + bf C (m' + d') (m + d) - sk C (m' + d') m) -
      (g + bf C (m + d) (m' + d') - sk C (m + d) m') = sk C d' d - sk C m' m := by
  unfold sk
  simp only [bf_add_left', bf_add_right']
  ring

/-- **The effective quadratic identity** (p. 18), entry `(r,s)`, with `p = V e_r`,
`q = V e_s`, fast parts `pf, qf` and slow parts `p - pf, q - qf`. -/
theorem effective_identity (C : Matrix n n ℚ) (L : ℝ) (p q pf qf : n → ℝ)
    (hiso : sk C pf qf = 0) :
    2 * L + bf C p q - sk C p qf =
      2 * (L + 1 / 2 * (1 / 2 * (bf C p q + bf C q p)) +
          1 / 2 * (1 / 2 * sk C pf (q - qf) + 1 / 2 * sk C qf (p - pf))) +
        1 / 2 * sk C (p - pf) (q - qf) := by
  unfold sk at *
  simp only [bf_sub_left, bf_sub_right]
  linear_combination (-1 / 2 : ℝ) * hiso

/-! ### Lemma 4.4 -/

/-- The symmetric splitting `uᵀC_sy(u - n) = ½uᵀC_sy u + ½wᵀC_sy w - ½nᵀC_sy n`. -/
theorem sym_split (C : Matrix n n ℚ) (hs : ∀ x y : n → ℝ, bf C x y = bf C y x)
    (u v : n → ℝ) :
    bf C u (u - v) = 1 / 2 * bf C u u + 1 / 2 * bf C (u - v) (u - v) - 1 / 2 * bf C v v := by
  simp only [bf_sub_left, bf_sub_right]
  rw [hs v u]
  ring

/-- The skew splitting: with `u = u_f + u_s`, `w = w_f + w_s`, `w_s = u_s - P_s n` and
`u_f ⊥ w_f` for the skew form,
`uᵀC_sk w = u_fᵀC_sk u_s - u_fᵀC_sk P_s n + u_sᵀC_sk w`. -/
theorem skew_split (C : Matrix n n ℚ) (uf us wf N : n → ℝ) (hiso : sk C uf wf = 0) :
    sk C (uf + us) (wf + (us - N)) =
      sk C uf us - sk C uf N + sk C us (wf + (us - N)) := by
  unfold sk at *
  simp only [bf_add_left', bf_add_right', bf_sub_left, bf_sub_right]
  linear_combination hiso

/-! ### Lemma 4.5 -/

/-- The weights: `α_i = 1`, `α_k = 0` and `α_a, α_b` solve `Σα = 0`, `Σ jα = 0`. -/
theorem alpha_solution (pi pk pa pb : ℝ) (hab : pa ≠ pb) :
    1 + 0 + (pi - pb) / (pb - pa) + (pa - pi) / (pb - pa) = 0 ∧
      pi * 1 + pk * 0 + pa * ((pi - pb) / (pb - pa)) + pb * ((pa - pi) / (pb - pa)) = 0 := by
  have h : pb - pa ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  constructor
  · first
      | (field_simp; done)
      | (field_simp; ring)
  · first
      | (field_simp; done)
      | (field_simp; ring)

/-- **The identity removing the `i`-phase** (p. 20).  Positions `p_l`, weights `α_l` with
`Σα = 0` and `Σαp = 0`, `S = Σαp²`, points `x + p_l t`, lifts
`d_l = d_a + (p_l - p_a) d + k_l`. -/
theorem progression_identity {ι L : Type*} (s : Finset L) (α p : L → ℝ) (pa x t lam : ℝ)
    (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (θ da d : ι → ℝ) (k : L → ι → ℝ)
    (h0 : ∑ l ∈ s, α l = 0) (h1 : ∑ l ∈ s, α l * p l = 0) :
    ∑ l ∈ s, α l * (lam * (x + p l * t) ^ 2 + B ((x + p l * t) • θ) (da + (p l - pa) • d + k l)) =
      (∑ l ∈ s, α l * p l ^ 2) * (lam * t ^ 2 + B (t • θ) d) +
        ∑ l ∈ s, α l * B ((x + p l * t) • θ) (k l) := by
  have e : ∀ l, α l * (lam * (x + p l * t) ^ 2 +
      B ((x + p l * t) • θ) (da + (p l - pa) • d + k l)) =
      α l * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) +
        α l * p l * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) +
        α l * p l ^ 2 * (lam * t ^ 2 + t * B θ d) +
        α l * B ((x + p l * t) • θ) (k l) := by
    intro l
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have s1 : ∑ l ∈ s, α l * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) =
      (∑ l ∈ s, α l) * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) := (sum_mul _ _ _).symm
  have s2 : ∑ l ∈ s, α l * p l * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) =
      (∑ l ∈ s, α l * p l) * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) :=
    (sum_mul _ _ _).symm
  have s3 : ∑ l ∈ s, α l * p l ^ 2 * (lam * t ^ 2 + t * B θ d) =
      (∑ l ∈ s, α l * p l ^ 2) * (lam * t ^ 2 + t * B θ d) := (sum_mul _ _ _).symm
  have e2 : B (t • θ) d = t * B θ d := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun l _ => e l, sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2,
    s3, h0, h1, e2]
  ring

/-! ### Lemma 6.1 -/

/-- The coefficients `c = (-1, 3, -3, 1)`. -/
def cc : Fin 4 → ℝ := ![-1, 3, -3, 1]

/-- `ξ_l = (b - l)/(b - a)`. -/
def xi (a b l : Fin 4) : ℝ := (((b : ℕ) : ℝ) - ((l : ℕ) : ℝ)) / (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))

/-- `ζ_l = (l - a)/(b - a)`. -/
def ze (a b l : Fin 4) : ℝ := (((l : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))

theorem cast_ne {a b : Fin 4} (h : a ≠ b) : ((a : ℕ) : ℝ) ≠ ((b : ℕ) : ℝ) := by
  intro e
  exact h (Fin.ext (by exact_mod_cast e))

/-- `Σ_l c_l (b - l)(l - a) = 0`: the three moment identities `Σ c_l l^u = 0`. -/
theorem moment_sum (a b : ℝ) :
    ∑ l : Fin 4, cc l * (b - ((l : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - a) = 0 := by
  have c0 : cc 0 = -1 := rfl
  have c1 : cc 1 = 3 := rfl
  have c2 : cc 2 = -3 := rfl
  have c3 : cc 3 = 1 := rfl
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four, c0, c1, c2, c3, v0, v1, v2, v3]
  push_cast
  ring

/-- **Lemma 6.1, the coefficient identity**: `c_i ξ_i ζ_i + c_j ξ_j ζ_j = 0`. -/
theorem kappa_identity (i j a b : Fin 4) (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    cc i * xi a b i * ze a b i + cc j * xi a b j * ze a b j = 0 := by
  have huniv : (univ : Finset (Fin 4)) = {i, j, a, b} := by
    symm
    refine eq_univ_of_card _ ?_
    rw [Fintype.card_fin, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton]
    · simpa using hab
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hja, hjb⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hij, hia, hib⟩
  have hsum := moment_sum ((a : ℕ) : ℝ) ((b : ℕ) : ℝ)
  rw [huniv, sum_insert, sum_insert, sum_insert, sum_singleton] at hsum
  · have hba : ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hab))
    have e : ∀ l : Fin 4, cc l * xi a b l * ze a b l =
        cc l * (((b : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - ((a : ℕ) : ℝ)) /
          (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) ^ 2 := by
      intro l
      unfold xi ze
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [e i, e j, ← add_div]
    have ha0 : cc a * (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) * (((a : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = 0 := by
      rw [sub_self, mul_zero]
    have hb0 : cc b * (((b : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = 0 := by
      rw [sub_self, mul_zero, zero_mul]
    rw [ha0, hb0, add_zero, add_zero] at hsum
    rw [hsum, zero_div]
  · simpa using hab
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hja, hjb⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hij, hia, hib⟩

theorem cc_ne_zero (l : Fin 4) : cc l ≠ 0 := by
  fin_cases l <;> simp [cc]

/-- `κ = c_i ξ_i ζ_i ≠ 0` for a source slot `i`. -/
theorem kappa_ne_zero (i a b : Fin 4) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    cc i * xi a b i * ze a b i ≠ 0 := by
  have hba : ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hab))
  have h1 : ((b : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hib))
  have h2 : ((i : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne hia)
  unfold xi ze
  exact mul_ne_zero (mul_ne_zero (cc_ne_zero i) (div_ne_zero h1 hba)) (div_ne_zero h2 hba)

end

end TrilinearHilbert.Manuscript.Identities

/-!
# Gevrey bounds and the quantitative half of Lemma 4.2 (pp. 15–16)

`Gev g A f` says that `f` is smooth and `‖D^k f‖ ≤ (A (k+1))^(g (k+1))` for every `k`, which is the
derivative condition of Definition 4.1 for a fixed integer order `g`.  The norm is the operator
norm of the full derivative on `ℝ^ι` with the maximum norm; it dominates every partial derivative.

* closure: `Gev.conj`, `Gev.mul` (constant `4AB`), `Gev.prod`, `Gev.comp_affine`;
* examples: a linear phase (`ep_linear`), the smooth step (`step_gev`), a partition of unity
  `rho` by integer translates (`rho_sum`), a wider bump `bump`;
* `Cx g H a`: the atom `a` has complexity at most `H` (Definition 4.1);
* **Lemma 4.2 with its complexity bounds**: `Cx.conj`, `Cx.scale`, `Cx.mul`, `Cx.translate`;
* `Cx.eval_bound`: the supremum bound `(2H+1)^d H^g` for an atom.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Smooth with `‖D^k f‖ ≤ (A (k+1))^(g (k+1))`. -/
def Gev (g : ℕ) (A : ℝ) (f : E → ℂ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n f) ∧
    ∀ (k : ℕ) (x : E), ‖iteratedFDeriv ℝ k f x‖ ≤ (A * ((k : ℝ) + 1)) ^ (g * (k + 1))

theorem Gev.mono {g : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) {f : E → ℂ} (h : Gev g A f) :
    Gev g B f := by
  refine ⟨h.1, fun k x => (h.2 k x).trans ?_⟩
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  exact pow_le_pow_left₀ (mul_nonneg hA hk) (mul_le_mul_of_nonneg_right hAB hk) _

theorem Gev.order_mono {g g' : ℕ} (hg : g ≤ g') {A : ℝ} (hA : 1 ≤ A) {f : E → ℂ}
    (h : Gev g A f) : Gev g' A f := by
  refine ⟨h.1, fun k x => (h.2 k x).trans ?_⟩
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : 1 ≤ A * ((k : ℝ) + 1) := by nlinarith
  exact pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ hg)

/-- The supremum bound. -/
theorem Gev.bound {g : ℕ} {A : ℝ} {f : E → ℂ} (h : Gev g A f) (x : E) : ‖f x‖ ≤ A ^ g := by
  have h0 := h.2 0 x
  rw [norm_iteratedFDeriv_zero] at h0
  have e : (A * (((0 : ℕ) : ℝ) + 1)) ^ (g * (0 + 1)) = A ^ g := by
    rw [Nat.cast_zero, zero_add, zero_add, mul_one, mul_one]
  rwa [e] at h0

theorem Gev.conj {g : ℕ} {A : ℝ} {f : E → ℂ} (h : Gev g A f) :
    Gev g A fun x => (starRingEnd ℂ) (f x) := by
  refine ⟨fun n => Complex.conjLIE.contDiff.comp (h.1 n), fun k x => ?_⟩
  have e := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) Complex.conjLIE f x k
  exact (le_of_eq e).trans (h.2 k x)

theorem gev_one (g : ℕ) : Gev g 1 fun _ : E => (1 : ℂ) := by
  refine ⟨fun n => contDiff_const, fun k x => ?_⟩
  have hk : (1 : ℝ) ≤ 1 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (1 : ℝ) ≤ (1 * ((k : ℝ) + 1)) ^ (g * (k + 1)) := one_le_pow₀ hk
  by_cases h : k = 0
  · subst h
    rw [norm_iteratedFDeriv_zero, norm_one]
    exact h1
  · rw [iteratedFDeriv_const_of_ne h]
    show ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)‖ ≤ _
    rw [norm_zero]
    linarith

/-- The Leibniz rule for Gevrey bounds at one point. -/
theorem mul_at {g : ℕ} (hg : 1 ≤ g) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {f h : E → ℂ}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hh : ∀ n : ℕ, ContDiff ℝ n h) {x : E}
    (bf : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ (A * ((k : ℝ) + 1)) ^ (g * (k + 1)))
    (bh : ∀ k : ℕ, ‖iteratedFDeriv ℝ k h x‖ ≤ (B * ((k : ℝ) + 1)) ^ (g * (k + 1))) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y * h y) x‖ ≤
      (4 * A * B * ((n : ℝ) + 1)) ^ (g * (n + 1)) := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : 0 ≤ N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hAB : 1 ≤ A * B := by nlinarith
  have hterm : ∀ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) h x‖ ≤
        (n.choose i : ℝ) * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have b1 : ‖iteratedFDeriv ℝ i f x‖ ≤ (A * N) ^ (g * (i + 1)) := by
      refine (bf i).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      exact mul_le_mul_of_nonneg_left (by linarith) hA0
    have b2 : ‖iteratedFDeriv ℝ (n - i) h x‖ ≤ (B * N) ^ (g * (n - i + 1)) := by
      refine (bh (n - i)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
      exact mul_le_mul_of_nonneg_left (by linarith) hB0
    have c1 : A ^ (g * (i + 1)) ≤ A ^ (g * (n + 1)) :=
      pow_le_pow_right₀ hA (Nat.mul_le_mul_left _ (by omega))
    have c2 : B ^ (g * (n - i + 1)) ≤ B ^ (g * (n + 1)) :=
      pow_le_pow_right₀ hB (Nat.mul_le_mul_left _ (by omega))
    have e : g * (i + 1) + g * (n - i + 1) = g * (n + 2) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) h x‖
        ≤ (A * N) ^ (g * (i + 1)) * (B * N) ^ (g * (n - i + 1)) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      _ = (A ^ (g * (i + 1)) * B ^ (g * (n - i + 1))) * N ^ (g * (n + 2)) := by
          rw [mul_pow, mul_pow, ← e, pow_add]
          ring
      _ ≤ (A ^ (g * (n + 1)) * B ^ (g * (n + 1))) * N ^ (g * (n + 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 (by positivity) (by positivity))
            (by positivity)
      _ = _ := by rw [mul_pow]
  have hsum : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hN2 : N ≤ 2 ^ (n + 1) := by
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h2
    exact h2
  calc ‖iteratedFDeriv ℝ n (fun y => f y * h y) x‖
      ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (n - i) h x‖ :=
        norm_iteratedFDeriv_mul_le (hf n) (hh n) x le_rfl
    _ ≤ ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := sum_le_sum hterm
    _ = 2 ^ n * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := by rw [← sum_mul, hsum]
    _ = (A * B) ^ (g * (n + 1)) * N ^ (g * (n + 1)) * (2 ^ n * N ^ g) := by
        rw [show g * (n + 2) = g * (n + 1) + g by ring, pow_add]
        ring
    _ ≤ (A * B) ^ (g * (n + 1)) * N ^ (g * (n + 1)) *
          (2 ^ (g * (n + 1)) * 2 ^ (g * (n + 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          (by positivity)
        · refine pow_le_pow_right₀ (by norm_num) ?_
          calc n ≤ 1 * (n + 1) := by omega
            _ ≤ g * (n + 1) := Nat.mul_le_mul_right _ hg
        · calc N ^ g ≤ (2 ^ (n + 1)) ^ g := pow_le_pow_left₀ hN0 hN2 g
            _ = 2 ^ (g * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ = (4 * A * B * N) ^ (g * (n + 1)) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        ring

/-- **Closure under products**, from the Leibniz rule. -/
theorem Gev.mul {g : ℕ} (hg : 1 ≤ g) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {f h : E → ℂ}
    (hf : Gev g A f) (hh : Gev g B h) : Gev g (4 * A * B) fun x => f x * h x :=
  ⟨fun n => (hf.1 n).mul (hh.1 n), fun n x =>
    mul_at hg hA hB hf.1 hh.1 (fun k => hf.2 k x) (fun k => hh.2 k x) n⟩

theorem le_exponent {g : ℕ} (hg : 1 ≤ g) (k : ℕ) : k ≤ g * (k + 1) := by
  calc k ≤ 1 * (k + 1) := by omega
    _ ≤ g * (k + 1) := Nat.mul_le_mul_right _ hg

/-- Finite products. -/
theorem Gev.prod {ι : Type*} {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 1 ≤ A) (s : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i ∈ s, Gev g A (f i)) :
    Gev g ((4 * A) ^ s.card) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    have e : (fun x : E => ∏ i ∈ (∅ : Finset ι), f i x) = fun _ => (1 : ℂ) := by
      funext x
      exact prod_empty
    rw [e]
    exact gev_one g
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi => hf i (mem_insert_of_mem hi)
    have h3 := h1.mul hg hA (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 4 * A)) h2
    have e : (fun x : E => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x
      exact prod_insert ha
    rw [e, card_insert_of_notMem ha, pow_succ, mul_comm ((4 * A) ^ s.card)]
    exact h3

/-- **Closure under affine substitutions.** -/
theorem Gev.comp_affine {g : ℕ} (hg : 1 ≤ g) {A K : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K) {f : E → ℂ}
    (hf : Gev g A f) (L : F →L[ℝ] E) (hL : ‖L‖ ≤ K) (b : E) :
    Gev g (A * K) fun x => f (L x + b) := by
  set f' : E → ℂ := fun y => f (y + b) with hf'
  have hs : ∀ n : ℕ, ContDiff ℝ n f' := fun n => (hf.1 n).comp (contDiff_id.add contDiff_const)
  refine ⟨fun n => (hs n).comp L.contDiff, fun k x => ?_⟩
  have e : iteratedFDeriv ℝ k (fun x => f (L x + b)) x =
      (iteratedFDeriv ℝ k f' (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (hs k) x (i := k) le_rfl
  have e2 : iteratedFDeriv ℝ k f' (L x) = iteratedFDeriv ℝ k f (L x + b) :=
    iteratedFDeriv_comp_add_right k b (L x)
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [e2, prod_const, card_univ, Fintype.card_fin]
  have hK0 : 0 ≤ K := by linarith
  have h1 : ‖L‖ ^ k ≤ K ^ (g * (k + 1)) :=
    (pow_le_pow_left₀ (norm_nonneg _) hL k).trans
      (pow_le_pow_right₀ hK (le_exponent hg k))
  calc ‖iteratedFDeriv ℝ k f (L x + b)‖ * ‖L‖ ^ k
      ≤ (A * ((k : ℝ) + 1)) ^ (g * (k + 1)) * K ^ (g * (k + 1)) :=
        mul_le_mul (hf.2 k _) h1 (by positivity) (by positivity)
    _ = _ := by
        rw [← mul_pow]
        congr 1
        ring

/-! ### Phases -/

theorem ep_contDiff (n : ℕ) : ContDiff ℝ n ep := by
  have h1 : ContDiff ℝ n fun t : ℝ => ((2 * π * t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (h1.mul contDiff_const).cexp

theorem ep_hasDerivAt (t : ℝ) : HasDerivAt ep (((2 * π : ℝ) : ℂ) * Complex.I * ep t) t := by
  have h0 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    have h := (hasDerivAt_id t).const_mul (2 * π)
    rw [mul_one] at h
    exact h
  have h1 := (h0.ofReal_comp.mul_const Complex.I).cexp
  have e : ((2 * π : ℝ) : ℂ) * Complex.I * ep t =
      Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * (((2 * π : ℝ) : ℂ) * Complex.I) := by
    unfold ep
    ring
  rw [e]
  exact h1

theorem ep_iteratedDeriv (k : ℕ) :
    iteratedDeriv k ep = fun t => (((2 * π : ℝ) : ℂ) * Complex.I) ^ k * ep t := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    rw [pow_zero, one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((ep_hasDerivAt t).const_mul _).deriv, pow_succ]
    ring

theorem ep_gev {g : ℕ} (hg : 1 ≤ g) : Gev g 7 ep := by
  refine ⟨ep_contDiff, fun k t => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ep_iteratedDeriv]
  show ‖(((2 * π : ℝ) : ℂ) * Complex.I) ^ k * ep t‖ ≤ _
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [norm_mul, ep_norm, mul_one, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hπ]
  have h7 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (2 * π) ^ k ≤ (7 * ((k : ℝ) + 1)) ^ k :=
        pow_le_pow_left₀ hπ (h7.trans (by linarith)) k
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_exponent hg k)

/-- A linear phase of slope at most `K`. -/
theorem ep_linear {g : ℕ} (hg : 1 ≤ g) (ℓ : E →L[ℝ] ℝ) {K : ℝ} (hK : 1 ≤ K) (hℓ : ‖ℓ‖ ≤ K)
    (c : ℝ) : Gev g (7 * K) fun x => ep (ℓ x + c) :=
  (ep_gev hg).comp_affine hg (by norm_num) hK ℓ hℓ c

end General

/-! ### One-variable cutoffs from the smooth step -/

/-- The smooth step: `0` for `x ≤ 0`, `1` for `x ≥ 1`. -/
def st (x : ℝ) : ℂ := ((Native.cutoffStep x : ℝ) : ℂ)

theorem st_zero {x : ℝ} (hx : x ≤ 0) : st x = 0 := by
  have h : Native.cutoffStep x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold st
  rw [h, Complex.ofReal_zero]

theorem st_one {x : ℝ} (hx : 1 ≤ x) : st x = 1 := by
  have h : Native.cutoffStep x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  unfold st
  rw [h, Complex.ofReal_one]

theorem transition_symm (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have h := Real.smoothTransition.pos_denom x
  have e : 1 - (1 - x) = x := by ring
  rw [e, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h.ne']

theorem st_symm (x : ℝ) : st x + st (1 - x) = 1 := by
  have h : Native.cutoffStep x + Native.cutoffStep (1 - x) = 1 := by
    have h1 := transition_symm (3 * x - 1)
    have e : 1 - (3 * x - 1) = 3 * (1 - x) - 1 := by ring
    rw [e] at h1
    exact h1
  unfold st
  rw [← Complex.ofReal_add, h, Complex.ofReal_one]

/-- The step is Gevrey of order five. -/
theorem step_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 3000 st := by
  have h5 : Gev 5 3000 st := by
    refine ⟨fun n => Complex.ofRealCLM.contDiff.comp (Native.step_smooth n), fun k x => ?_⟩
    have e : ‖iteratedFDeriv ℝ k st x‖ = |Native.stepJet k x| := by
      have e1 : ‖iteratedFDeriv ℝ k st x‖ = ‖iteratedFDeriv ℝ k Native.cutoffStep x‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (Native.step_smooth k).contDiffAt (i := k) le_rfl
      rw [e1, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rw [e]
    refine (Native.step_horizon k k le_rfl x).trans ?_
    set N : ℝ := (k : ℝ) + 1 with hN
    have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : Real.exp 2 ≤ 9 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      calc Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
        _ = 9 := by norm_num
    have hR : 6 * Native.recipBase k ≤ 3000 * N ^ 5 := by
      have e2 : 6 * Native.recipBase k = 192 * N ^ 5 * Real.exp 2 := by
        unfold Native.recipBase Native.bumpBase
        rw [← hN, show 2 * (k : ℝ) + 2 = 2 * N by rw [hN]; ring]
        ring
      rw [e2]
      have hp : 0 ≤ N ^ 5 := by positivity
      have h1 := mul_le_mul_of_nonneg_left he hp
      linarith
    have hR0 : 0 ≤ 6 * Native.recipBase k := by
      have := Native.recip_base_ge k
      have := Native.bump_base_ge k
      linarith
    have hN5 : N ≤ N ^ 5 := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    calc Real.exp 2 * N * (6 * Native.recipBase k) ^ k
        ≤ (3000 * N ^ 5) * (3000 * N ^ 5) ^ k := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ hR0 hR k) (pow_nonneg hR0 k) (by positivity)
          have h1 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ N)
          linarith
      _ = (3000 * N ^ 5) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ ((3000 * N) ^ 5) ^ (k + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (3000 * N) ^ (5 * (k + 1)) := by rw [← pow_mul]
  exact h5.order_mono hg (by norm_num)

/-- `ρ₀(x) = s(1+x) s(1-x)`: support in `[-1,1]`, integer translates summing to one. -/
def rho0 (x : ℝ) : ℂ := st (1 + x) * st (1 - x)

/-- `b₀(x) = s(2+x) s(2-x)`: one on `[-1,1]`, support in `[-2,2]`. -/
def bump0 (x : ℝ) : ℂ := st (2 + x) * st (2 - x)

theorem st_shift {g : ℕ} (hg : 5 ≤ g) (c : ℝ) : Gev g 3000 fun x => st (c + x) := by
  have h := (step_gev hg).comp_affine (by omega) (by norm_num) le_rfl
    (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le c
  rw [mul_one] at h
  have e : (fun x => st (ContinuousLinearMap.id ℝ ℝ x + c)) = fun x => st (c + x) := by
    funext x
    show st (x + c) = _
    rw [add_comm]
  rwa [e] at h

theorem st_reflect {g : ℕ} (hg : 5 ≤ g) (c : ℝ) : Gev g 3000 fun x => st (c - x) := by
  have hn : ‖-ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have h := (step_gev hg).comp_affine (by omega) (by norm_num) le_rfl
    (-ContinuousLinearMap.id ℝ ℝ) hn c
  rw [mul_one] at h
  have e : (fun x => st ((-ContinuousLinearMap.id ℝ ℝ) x + c)) = fun x => st (c - x) := by
    funext x
    show st (-x + c) = _
    congr 1
    ring
  rwa [e] at h

theorem rho0_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 36000000 rho0 := by
  have h := (st_shift hg 1).mul (by omega) (by norm_num) (by norm_num) (st_reflect hg 1)
  have e : (4 * 3000 * 3000 : ℝ) = 36000000 := by norm_num
  rw [e] at h
  exact h

theorem bump0_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 36000000 bump0 := by
  have h := (st_shift hg 2).mul (by omega) (by norm_num) (by norm_num) (st_reflect hg 2)
  have e : (4 * 3000 * 3000 : ℝ) = 36000000 := by norm_num
  rw [e] at h
  exact h

theorem rho0_support {x : ℝ} (hx : rho0 x ≠ 0) : |x| < 1 := by
  refine abs_lt.2 ⟨?_, ?_⟩
  · by_contra h
    exact hx (by unfold rho0; rw [st_zero (by linarith [not_lt.1 h]), zero_mul])
  · by_contra h
    exact hx (by unfold rho0; rw [st_zero (x := 1 - x) (by linarith [not_lt.1 h]), mul_zero])

theorem rho0_zero : rho0 0 = 1 := by
  unfold rho0
  rw [st_one (by norm_num), st_one (by norm_num), mul_one]

theorem rho0_int {z : ℤ} (hz : z ≠ 0) : rho0 (z : ℝ) = 0 := by
  by_contra h
  have h1 := rho0_support h
  have h2 : |z| < 1 := by exact_mod_cast h1
  exact hz (Int.abs_lt_one_iff.1 h2)

theorem bump0_support {x : ℝ} (hx : bump0 x ≠ 0) : |x| ≤ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · by_contra h
    exact hx (by unfold bump0; rw [st_zero (by linarith [not_le.1 h]), zero_mul])
  · by_contra h
    exact hx (by unfold bump0; rw [st_zero (x := 2 - x) (by linarith [not_le.1 h]), mul_zero])

theorem bump0_one {x : ℝ} (hx : |x| ≤ 1) : bump0 x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold bump0
  rw [st_one (by linarith), st_one (by linarith), mul_one]

/-- The integer translates of `ρ₀` sum to one; any finite set containing the active ones works. -/
theorem rho0_sum (x : ℝ) (s : Finset ℤ) (hs : ∀ n : ℤ, rho0 (x - n) ≠ 0 → n ∈ s) :
    ∑ n ∈ s, rho0 (x - n) = 1 := by
  classical
  have hf1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hf2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hne : ⌊x⌋ ≠ ⌊x⌋ + 1 := by omega
  have hout : ∀ n : ℤ, n ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) → rho0 (x - n) = 0 := by
    intro n hn
    by_contra h
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support h)
    apply hn
    have a1 : (n : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
    have a2 : (⌊x⌋ : ℝ) - 1 < n := by linarith
    have a3 : n < ⌊x⌋ + 2 := by exact_mod_cast a1
    have a4 : ⌊x⌋ - 1 < n := by exact_mod_cast a2
    rw [mem_insert, mem_singleton]
    omega
  have e1 : ∑ n ∈ s, rho0 (x - n) = ∑ n ∈ s ∪ {⌊x⌋, ⌊x⌋ + 1}, rho0 (x - n) :=
    sum_subset subset_union_left fun n _ hn => by
      by_contra h
      exact hn (hs n h)
  have e2 : ∑ n ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), rho0 (x - n) =
      ∑ n ∈ s ∪ {⌊x⌋, ⌊x⌋ + 1}, rho0 (x - n) :=
    sum_subset subset_union_right fun n _ hn => hout n hn
  rw [e1, ← e2, sum_pair hne]
  set r : ℝ := x - ⌊x⌋ with hr
  have hc : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = r - 1 := by
    rw [hr]
    push_cast
    ring
  rw [hc]
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  unfold rho0
  rw [st_one (x := 1 + r) (by linarith), st_one (x := 1 - (r - 1)) (by linarith), one_mul, mul_one,
    show 1 + (r - 1) = r by ring, add_comm]
  exact st_symm r

/-! ### Products over the horizontal coordinates -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `ρ(u) = ∏ ρ₀(uᵢ)`. -/
def rho (u : ι → ℝ) : ℂ := ∏ i, rho0 (u i)

/-- `B(u) = ∏ b₀(uᵢ)`. -/
def bump (u : ι → ℝ) : ℂ := ∏ i, bump0 (u i)

/-- The Gevrey constant of `ρ` and `B` in dimension `d`. -/
def cutC (d : ℕ) : ℝ := (4 * 36000000) ^ d

theorem one_le_cutC (d : ℕ) : 1 ≤ cutC d := one_le_pow₀ (by norm_num)

theorem proj_norm (i : ι) :
    ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_le_pi_norm x i

theorem coord_gev {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℂ} (hf : Gev g A f) (i : ι) :
    Gev g A fun u : ι → ℝ => f (u i) := by
  have h := hf.comp_affine hg hA le_rfl (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
    (proj_norm i) 0
  rw [mul_one] at h
  have e : (fun u : ι → ℝ => f ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) u + 0)) =
      fun u => f (u i) := by
    funext u
    show f (u i + 0) = _
    rw [add_zero]
  rwa [e] at h

theorem rho_gev {g : ℕ} (hg : 5 ≤ g) :
    Gev g (cutC (Fintype.card ι)) (rho : (ι → ℝ) → ℂ) := by
  have h := Gev.prod (E := ι → ℝ) (g := g) (by omega) (by norm_num) (univ : Finset ι)
    (f := fun i u => rho0 (u i))
    fun i _ => coord_gev (by omega) (by norm_num) (rho0_gev hg) i
  rw [card_univ] at h
  exact h

theorem bump_gev {g : ℕ} (hg : 5 ≤ g) :
    Gev g (cutC (Fintype.card ι)) (bump : (ι → ℝ) → ℂ) := by
  have h := Gev.prod (E := ι → ℝ) (g := g) (by omega) (by norm_num) (univ : Finset ι)
    (f := fun i u => bump0 (u i))
    fun i _ => coord_gev (by omega) (by norm_num) (bump0_gev hg) i
  rw [card_univ] at h
  exact h

theorem rho_support {u : ι → ℝ} (hu : rho u ≠ 0) (i : ι) : |u i| < 1 :=
  rho0_support (prod_ne_zero_iff.1 hu i (mem_univ i))

theorem bump_support {u : ι → ℝ} (hu : bump u ≠ 0) (i : ι) : |u i| ≤ 2 :=
  bump0_support (prod_ne_zero_iff.1 hu i (mem_univ i))

theorem bump_one {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) : bump u = 1 :=
  prod_eq_one fun i _ => bump0_one (hu i)

theorem rho_zero : rho (0 : ι → ℝ) = 1 := prod_eq_one fun _ _ => rho0_zero

/-- **The equality cutoff**: `ρ` vanishes at every nonzero integer vector. -/
theorem rho_lat {n : ι → ℤ} (hn : n ≠ 0) : rho (lat n) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have hi' : n i ≠ 0 := hi
  exact prod_eq_zero (mem_univ i) (rho0_int hi')

/-- **The partition of unity** by lattice translates of `ρ`. -/
theorem rho_sum (u : ι → ℝ) {R : ℝ} (hR : 1 ≤ R) : ∑ n ∈ box u R, rho (u - lat n) = 1 := by
  classical
  have h := prod_univ_sum (fun i => Icc ⌈u i - R⌉ ⌊u i + R⌋) fun i n => rho0 (u i - (n : ℝ))
  have h1 : ∏ i, ∑ n ∈ Icc ⌈u i - R⌉ ⌊u i + R⌋, rho0 (u i - (n : ℝ)) = 1 := by
    refine prod_eq_one fun i _ => rho0_sum (u i) _ fun n hn => ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support hn)
    exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  rw [h1] at h
  exact h.symm

/-! ### Complexity of an atom, and Lemma 4.2 -/

/-- Definition 4.1: complexity at most `H`, with Gevrey order `g`; the overall constant is
unimodular. -/
structure Cx (g H : ℕ) (a : Atom ι) : Prop where
  base : 2 ≤ H
  dim : (Fintype.card ι : ℝ) ≤ Real.log H
  height : ∀ i j, Cramer.BH H (a.C i j)
  supp : Supp a.χ H
  gev : Gev g H a.χ
  unit : ‖a.c‖ = 1

theorem bh_zero {H : ℕ} (hH : 1 ≤ H) : Cramer.BH H 0 :=
  ⟨0, 1, one_pos, hH, by rw [abs_zero]; exact Int.natCast_nonneg H, by norm_num⟩

theorem bh_neg {H : ℕ} {x : ℚ} (h : Cramer.BH H x) : Cramer.BH H (-x) := by
  obtain ⟨p, q, hq, hqH, hp, rfl⟩ := h
  refine ⟨-p, q, hq, hqH, by rwa [abs_neg], ?_⟩
  rw [Int.cast_neg, neg_div]

theorem bh_mul {H K : ℕ} {x y : ℚ} (hx : Cramer.BH H x) (hy : Cramer.BH K y) :
    Cramer.BH (H * K) (x * y) := by
  obtain ⟨p, q, hq, hqH, hp, rfl⟩ := hx
  obtain ⟨p', q', hq', hqK, hp', rfl⟩ := hy
  refine ⟨p * p', q * q', Nat.mul_pos hq hq', Nat.mul_le_mul hqH hqK, ?_, ?_⟩
  · rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul hp hp' (abs_nonneg _) (Int.natCast_nonneg H)
  · rw [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- A rational number of height at most `H` has absolute value at most `H`. -/
theorem bh_abs {H : ℕ} {x : ℚ} (h : Cramer.BH H x) : |(x : ℝ)| ≤ H := by
  obtain ⟨p, q, hq, _, hp, rfl⟩ := h
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp1 : |(p : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hp
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < q)]
  exact (div_le_self (abs_nonneg _) hq1).trans hp1

theorem Cx.mono {g H H' : ℕ} (hH : H ≤ H') {a : Atom ι} (h : Cx g H a) : Cx g H' a := by
  have h2 := h.base
  have hc : (H : ℝ) ≤ H' := by exact_mod_cast hH
  have h0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  exact ⟨h2.trans hH, h.dim.trans (Real.log_le_log h0 hc), fun i j => (h.height i j).mono hH,
    fun x hx i => (h.supp x hx i).trans hc, h.gev.mono h0.le hc, h.unit⟩

/-- **Lemma 4.2, conjugation, with bounds.** -/
theorem Cx.conj {g H : ℕ} {a : Atom ι} (h : Cx g H a) : Cx g H a.conj where
  base := h.base
  dim := h.dim
  height i j := bh_neg (h.height i j)
  supp x hx := h.supp x fun h0 => hx (by
    show (starRingEnd ℂ) (a.χ x) = 0
    rw [h0, map_zero])
  gev := h.gev.conj
  unit := by
    show ‖(starRingEnd ℂ) a.c‖ = 1
    rw [Complex.norm_conj]
    exact h.unit

/-- **Lemma 4.2, rescaling**: the complexity does not change. -/
theorem Cx.scale {g H : ℕ} {a : Atom ι} (h : Cx g H a) (s : ℝ) : Cx g H (a.scale s) :=
  ⟨h.base, h.dim, h.height, h.supp, h.gev, h.unit⟩

/-- Restriction to some of the coordinates. -/
def resL (φ : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (φ j)

theorem resL_norm (φ : κ → ι) : ‖resL φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => norm_le_pi_norm x (φ j)

theorem pull_gev {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {f : (κ → ℝ) → ℂ} (hf : Gev g A f)
    (φ : κ → ι) : Gev g A fun x : ι → ℝ => f fun j => x (φ j) := by
  have h := hf.comp_affine hg hA le_rfl (resL φ) (resL_norm φ) 0
  rw [mul_one] at h
  have e : (fun x : ι → ℝ => f (resL φ x + 0)) = fun x => f fun j => x (φ j) := by
    funext x
    rw [add_zero]
    rfl
  rwa [e] at h

/-- **Lemma 4.2, products, with bounds**: complexity at most `4 H K`. -/
theorem Cx.mul {g H K : ℕ} (hg : 1 ≤ g) {a : Atom ι} {b : Atom κ} (ha : Cx g H a)
    (hb : Cx g K b) : Cx g (4 * H * K) (a.mul b) := by
  have h1 := ha.base
  have h2 := hb.base
  have hHK : H ≤ 4 * H * K := by nlinarith
  have hKH : K ≤ 4 * H * K := by nlinarith
  have r1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have r2 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  refine ⟨h1.trans hHK, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hl : Real.log (((4 : ℕ) : ℝ) * H * K) = Real.log 4 + Real.log H + Real.log K := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      norm_num
    rw [hl]
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith [ha.dim, hb.dim]
  · intro i j
    have hz : Cramer.BH (4 * H * K) 0 := bh_zero (by omega)
    rcases i with i | i <;> rcases j with j | j
    · exact (ha.height i j).mono hHK
    · exact hz
    · exact hz
    · exact (hb.height i j).mono hKH
  · intro x hx i
    refine (mul_support a b ha.supp hb.supp x hx i).trans (max_le ?_ ?_)
    · exact_mod_cast hHK
    · exact_mod_cast hKH
  · have h := (pull_gev hg (by linarith) ha.gev (Sum.inl : ι → ι ⊕ κ)).mul hg r1 r2
      (pull_gev hg (by linarith) hb.gev (Sum.inr : κ → ι ⊕ κ))
    have e : ((4 * H * K : ℕ) : ℝ) = 4 * (H : ℝ) * K := by push_cast; ring
    rw [e]
    exact h
  · show ‖a.c * b.c‖ = 1
    rw [norm_mul, ha.unit, hb.unit, mul_one]

/-- The linear functional `w ↦ x·(C w)`. -/
def qfL (C : Matrix ι ι ℚ) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * (C i j : ℝ)) • ContinuousLinearMap.proj j

theorem qfL_apply (C : Matrix ι ι ℚ) (x w : ι → ℝ) : qfL C x w = qf C x w := by
  unfold qfL qf
  rw [ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  show x i * (C i j : ℝ) * w j = _
  ring

theorem qfL_norm {C : Matrix ι ι ℚ} {H : ℕ} (hC : ∀ i j, Cramer.BH H (C i j)) {x : ι → ℝ} {P : ℝ}
    (hP : 0 ≤ P) (hx : ∀ i, |x i| ≤ P) :
    ‖qfL C x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * P * H := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [qfL_apply, Real.norm_eq_abs]
  unfold qf
  have ht : ∀ i j, |x i * ((C i j : ℝ) * w j)| ≤ P * H * ‖w‖ := by
    intro i j
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul (hx i) (mul_le_mul (bh_abs (hC i j)) ?_ (abs_nonneg _) (Nat.cast_nonneg _))
      (by positivity) hP
    exact norm_le_pi_norm w j
  calc |∑ i, ∑ j, x i * ((C i j : ℝ) * w j)|
      ≤ ∑ i, |∑ j, x i * ((C i j : ℝ) * w j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * ((C i j : ℝ) * w j)| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, P * H * ‖w‖ := sum_le_sum fun i _ => sum_le_sum fun j _ => ht i j
    _ = _ := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- The complexity of a translate. -/
def transH (d P H : ℕ) : ℕ := 28 * H * (1 + d ^ 2 * P * H) + P

/-- **Lemma 4.2, translation, with bounds.** -/
theorem Cx.translate {g H P : ℕ} (hg : 1 ≤ g) {a : Atom ι} (ha : Cx g H a) (hP : 0 < P) (h : ℝ) :
    Cx g (transH (Fintype.card ι) P H) (a.translate h P) := by
  set d := Fintype.card ι with hd
  have h1 := ha.base
  have hHT : 28 * H * (1 + d ^ 2 * P * H) + P = transH d P H := rfl
  have hge : H + P ≤ transH d P H := by
    rw [← hHT]
    have : H * 1 ≤ 28 * H * (1 + d ^ 2 * P * H) :=
      Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    omega
  have hH : H ≤ transH d P H := by omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hPr : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hm := ha.mono hH
  refine ⟨hm.base, hm.dim, hm.height, ?_, ?_, ?_⟩
  · intro x hx i
    refine (translate_support hP ha.supp x hx i).trans ?_
    exact_mod_cast hge
  · set A0 := a0 a h P with hA0
    set K : ℝ := 1 + (d : ℝ) ^ 2 * P * H with hK
    have hK1 : 1 ≤ K := by
      have : 0 ≤ (d : ℝ) ^ 2 * P * H := by positivity
      linarith
    have hA0b : ∀ i, |A0 i| ≤ P := fun i => by
      obtain ⟨b1, b2⟩ := a0_bounds a h P hP i
      rw [abs_of_nonneg b1]
      exact b2.le
    have hn : ‖qfL a.C A0‖ ≤ K := by
      have := qfL_norm ha.height hPr hA0b
      rw [hK]
      linarith
    have g1 : Gev g H fun w => a.χ (w + A0) := by
      have h := ha.gev.comp_affine hg (by linarith) le_rfl (ContinuousLinearMap.id ℝ (ι → ℝ))
        ContinuousLinearMap.norm_id_le A0
      rw [mul_one] at h
      exact h
    have g2 := ep_linear hg (qfL a.C A0) hK1 hn (qf a.C A0 A0)
    have g3 := g1.mul hg hHr (by linarith) g2
    have e : (a.translate h P).χ =
        fun w => a.χ (w + A0) * ep (qfL a.C A0 w + qf a.C A0 A0) := by
      funext w
      show a.χ (w + A0) * ep (qf a.C A0 (w + A0)) = _
      rw [qfL_apply, qf_add_right]
    rw [e]
    refine g3.mono (by positivity) ?_
    rw [← hHT, hK]
    push_cast
    linarith
  · show ‖a.c * ep _‖ = 1
    rw [norm_mul, ep_norm, ha.unit, mul_one]

/-- **Lemma 4.2, translation**: the translate by any real `h` is again an atom with the same
`λ, θ, C`, of complexity `transH d (H^(d²)) H`, independent of `h`. -/
theorem translate_exists {g H : ℕ} (hg : 1 ≤ g) {a : Atom ι} (ha : Cx g H a) (h : ℝ) :
    ∃ b : Atom ι, b.lam = a.lam ∧ b.θ = a.θ ∧ b.C = a.C ∧ (∀ y, a.eval (y + h) = b.eval y) ∧
      Cx g (transH (Fintype.card ι) (H ^ Fintype.card (ι × ι)) H) b := by
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period ha.height
  refine ⟨a.translate h P, rfl, rfl, rfl, fun y => eval_translate hP hPC y,
    (ha.translate hg hP h).mono ?_⟩
  unfold transH
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPH)) _)) hPH

/-! ### The supremum bound -/

/-- At most `(2R+1)^d` lattice points are within distance `R` of a point. -/
theorem box_card (u : ι → ℝ) (R : ℕ) : (box u R).card ≤ (2 * R + 1) ^ Fintype.card ι := by
  classical
  unfold box
  rw [Fintype.card_piFinset]
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_).trans_eq (by rw [prod_const, card_univ])
  show (Icc ⌈u i - R⌉ ⌊u i + R⌋).card ≤ 2 * R + 1
  have h1 : (⌊u i + R⌋ : ℝ) ≤ u i + R := Int.floor_le _
  have h2 : u i - R ≤ (⌈u i - R⌉ : ℝ) := Int.le_ceil _
  have h3 : (⌊u i + R⌋ : ℝ) ≤ (⌈u i - R⌉ : ℝ) + 2 * (R : ℝ) := by linarith
  have h4 : ⌊u i + R⌋ ≤ ⌈u i - R⌉ + 2 * (R : ℤ) := by exact_mod_cast h3
  rw [Int.card_Icc]
  omega

theorem term_norm (χ : (ι → ℝ) → ℂ) (C : Matrix ι ι ℚ) (u : ι → ℝ) (n : ι → ℤ) :
    ‖termU χ C u n‖ = ‖χ (u - lat n)‖ := by
  unfold termU
  rw [norm_mul, ep_norm, mul_one]

/-- **An atom is bounded** by the number of active lattice points times the amplitude bound. -/
theorem eval_bound (a : Atom ι) {R : ℕ} (hs : Supp a.χ R) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖a.χ x‖ ≤ M) (y : ℝ) :
    ‖a.eval y‖ ≤ ‖a.c‖ * ((2 * (R : ℝ) + 1) ^ Fintype.card ι * M) := by
  unfold Atom.eval
  rw [norm_mul, norm_mul, ep_norm, mul_one, tsum_term hs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖∑ n ∈ box (a.hv y) R, termU a.χ a.C (a.hv y) n‖
      ≤ ∑ n ∈ box (a.hv y) R, ‖termU a.χ a.C (a.hv y) n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ box (a.hv y) R, M := sum_le_sum fun n _ => by
        rw [term_norm]
        exact hb _
    _ = ((box (a.hv y) R).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact_mod_cast box_card (a.hv y) R

theorem Cx.eval_bound {g H : ℕ} {a : Atom ι} (h : Cx g H a) (y : ℝ) :
    ‖a.eval y‖ ≤ (2 * (H : ℝ) + 1) ^ Fintype.card ι * (H : ℝ) ^ g := by
  have h1 := Chart.eval_bound a h.supp (by positivity) h.gev.bound y
  rwa [h.unit, one_mul] at h1

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Derivative

Quantitative first reduction for the degree-two inverse input. The normalized interval hypothesis implies a
nontrivial second multiplicative
 derivative correlation. No nilsequence or frequency coherence is assumed.

## Main declarations

* Results: `large_face_mean`, `interval_inverse_first_step`, `energy_good_count`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- A large cube energy forces a large individual second-derivative mean. -/
theorem large_face_mean (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : ZMod (16*L) → ℂ) (q : ℝ) (hq : 0 ≤ q)
    (hlarge : q^2 ≤ (rawCube L f).re) :
    ∃ a b : ZMod (16*L), q * ((16*L : ℕ) : ℝ) ≤
      ‖∑ x : ZMod (16*L), energyFace f a b x‖ := by
  classical
  let N : ℝ := ((16*L : ℕ) : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 16) hL
  let E (a b : ZMod (16*L)) : ℝ := ‖∑ x, energyFace f a b x‖^2
  have hsum : q^2 * N^4 ≤ ∑ a, ∑ b, E a b := by
    rw [raw_cube_energy, Complex.ofReal_re] at hlarge
    exact (le_div_iff₀ (pow_pos hN 4)).mp hlarge
  by_contra! h
  have hb (a b : ZMod (16*L)) : E a b < (q*N)^2 := by
    dsimp [E]
    have hh := h a b
    have hz := norm_nonneg (∑ x, energyFace f a b x)
    have hp := mul_pos (sub_pos.mpr hh) (show 0 < q*N + ‖∑ x, energyFace f a b x‖ by linarith)
    nlinarith
  have hrow (a : ZMod (16*L)) : (∑ b, E a b) < N * (q*N)^2 := by
    calc
      _ < ∑ _b : ZMod (16*L), (q*N)^2 := by
        apply Finset.sum_lt_sum
        · intro b _; exact (hb a b).le
        · exact ⟨0, Finset.mem_univ _, hb a 0⟩
      _ = _ := by simp [N, ZMod.card]
  have hall : (∑ a, ∑ b, E a b) < N * (N * (q*N)^2) := by
    calc
      _ < ∑ _a : ZMod (16*L), N * (q*N)^2 := by
        apply Finset.sum_lt_sum
        · intro a _; exact (hrow a).le
        · exact ⟨0, Finset.mem_univ _, hrow 0⟩
      _ = _ := by simp [N, ZMod.card]
  rw [show N * (N * (q*N)^2) = q^2*N^4 by ring] at hall
  exact (not_lt_of_ge hsum) hall

/-- Apply the preceding reduction to the interval-normalized U³
hypothesis. -/
theorem interval_inverse_first_step (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : Fin L → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hU : δ^8 ≤ intervalCubeRatio L f) :
    ∃ a b : ZMod (16*L),
      δ^4 * Real.sqrt ((rawCube L (intervalExtend L (fun _ => 1))).re) *
        ((16*L : ℕ) : ℝ) ≤
      ‖∑ x : ZMod (16*L), energyFace (intervalExtend L f) a b x‖ := by
  let D := (rawCube L (intervalExtend L (fun _ => 1))).re
  have hD : 0 < D := indicator_cube_positive L hL
  change δ^8 ≤ (rawCube L (intervalExtend L f)).re / D at hU
  have h := (le_div_iff₀ hD).mp hU
  apply large_face_mean L hL _ (δ^4 * Real.sqrt D) (by positivity)
  calc
    (δ^4 * Real.sqrt D)^2 = δ^8 * D := by
      rw [mul_pow, Real.sq_sqrt hD.le]; ring
    _ ≤ _ := h

/-- A density bound, applicable to normalized squared derivative means. -/
theorem energy_good_count {I : Type*} [Fintype I] (u : I → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hmean : η * (Fintype.card I : ℝ) ≤ ∑ i, u i) :
    η / 2 * (Fintype.card I : ℝ) ≤
      ((Finset.univ.filter (fun i => η/2 ≤ u i)).card : ℝ) := by
  classical
  let good := Finset.univ.filter (fun i : I => η/2 ≤ u i)
  have hs : (∑ i : I, u i) ≤ (∑ i : I, ((if η/2 ≤ u i then (1 : ℝ) else 0) + η/2)) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · linarith [(hu i).2]
    · linarith [lt_of_not_ge hi]
  have hcard : (∑ i : I, if η/2 ≤ u i then (1 : ℝ) else 0) = (good.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [good]
  rw [Finset.sum_add_distrib, hcard] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change η / 2 * (Fintype.card I : ℝ) ≤ (good.card : ℝ)
  linarith

end TrilinearHilbert

/-!
# Extremal

Endpoint inverse theorem on the interval: at normalized U³=1,
all supported cubes saturate, giving a quadratic phase with perfect correlation.

## Main declarations

* Definitions: `extremalVertex`, `cubeFactor`, `extremalCubeTerm`, `cubeMask`, `extremalTri`, `quadraticPhase`.
* Results: `cube_recurrence`, `quadratic_norm`, `quadratic_recurrence`, `quadratic_uniqueness`, `extremal_interval_quadratic`, `extremal_interval_correlation`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

noncomputable def extremalVertex (L : ℕ) (x : ZMod (16*L))
    (h : Fin 3 → ZMod (16*L)) (ω : Fin 3 → Fin 2) : ZMod (16*L) :=
  x + ∑ i : Fin 3, ((ω i).val : ZMod (16*L))*h i

noncomputable def cubeFactor (L : ℕ) (f : Fin L → ℂ)
    (x : ZMod (16*L)) (h : Fin 3 → ZMod (16*L)) (ω : Fin 3 → Fin 2) : ℂ :=
  let z := intervalExtend L f (extremalVertex L x h ω)
  if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z

noncomputable def extremalCubeTerm (L : ℕ) (f : Fin L → ℂ)
    (x : ZMod (16*L)) (h : Fin 3 → ZMod (16*L)) : ℂ :=
  ∏ ω : Fin 3 → Fin 2, cubeFactor L f x h ω

noncomputable def cubeMask (L : ℕ) (x : ZMod (16*L))
    (h : Fin 3 → ZMod (16*L)) : ℝ := by
  classical
  exact if ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L then 1 else 0

theorem factor_norm_le_one (L : ℕ) (f : Fin L → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (x : ZMod (16*L))
    (h : Fin 3 → ZMod (16*L)) (ω : Fin 3 → Fin 2) :
    ‖cubeFactor L f x h ω‖ ≤ 1 := by
  have hb : ‖intervalExtend L f (extremalVertex L x h ω)‖ ≤ 1 := by
    unfold intervalExtend
    split
    · exact hf _
    · simp
  unfold cubeFactor
  dsimp only
  split
  · exact hb
  · simpa using hb

theorem indicator_term (L : ℕ) (x : ZMod (16*L))
    (h : Fin 3 → ZMod (16*L)) :
    extremalCubeTerm L (fun _ => 1) x h = (cubeMask L x h : ℂ) := by
  classical
  by_cases hs : ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L
  · simp [extremalCubeTerm, cubeMask, cubeFactor, intervalExtend, hs]
  · push_neg at hs
    obtain ⟨ω, hω⟩ := hs
    have hz : cubeFactor L (fun _ => 1) x h ω = 0 := by
      simp [cubeFactor, intervalExtend, not_lt.mpr hω]
    have hns : ¬ ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L :=
      fun ht => (not_lt.mpr hω) (ht ω)
    simp [extremalCubeTerm, cubeMask, hns, Finset.prod_eq_zero (Finset.mem_univ ω) hz]

theorem term_norm_le_mask (L : ℕ) (f : Fin L → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (x : ZMod (16*L))
    (h : Fin 3 → ZMod (16*L)) :
    ‖extremalCubeTerm L f x h‖ ≤ cubeMask L x h := by
  classical
  by_cases hs : ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L
  · rw [cubeMask, if_pos hs, extremalCubeTerm, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => factor_norm_le_one L f hf x h i)
  · have hns := hs
    push_neg at hs
    obtain ⟨ω, hω⟩ := hs
    have hz : cubeFactor L f x h ω = 0 := by
      simp [cubeFactor, intervalExtend, not_lt.mpr hω]
    rw [cubeMask, if_neg hns, extremalCubeTerm, Finset.prod_eq_zero (Finset.mem_univ ω) hz]
    simp

/-- Equality of sums of nonnegative deficits forces each deficit to vanish. -/
theorem zero_deficit {I : Type*} [Fintype I] (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 0) (i : I) : d i = 0 := by
  have h := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  rw [hs] at h
  exact le_antisymm h (hd i)

/-- The only point in the closed complex unit disk with real part one is one. -/
theorem unit_disk_real_one (z : ℂ) (hn : ‖z‖ ≤ 1) (hr : z.re = 1) : z = 1 := by
  have hs : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr] at hs
  have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [hr, hi]

/-- Extremal normalized cube ratio forces each supported cube term to be one. -/
theorem maximal_cube_terms (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : Fin L → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hU : intervalCubeRatio L f = 1)
    (x : ZMod (16*L)) (h : Fin 3 → ZMod (16*L))
    (hs : ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L) :
    extremalCubeTerm L f x h = 1 := by
  classical
  let G := ZMod (16*L)
  let D := (rawCube L (intervalExtend L (fun _ => 1))).re
  have hD : 0 < D := indicator_cube_positive L hL
  have hre : (rawCube L (intervalExtend L f)).re = D := by
    change (rawCube L (intervalExtend L f)).re / D = 1 at hU
    have hh := (div_eq_iff hD.ne').mp hU
    simpa using hh
  have hraw : rawCube L (intervalExtend L f) =
      rawCube L (intervalExtend L (fun _ => 1)) := by
    apply Complex.ext
    · exact hre
    · rw [raw_cube_real, raw_cube_real]
  let N : ℂ := ((16*L : ℕ) : ℂ)^4
  have hN : N ≠ 0 := by
    dsimp [N]
    have hpos : 0 < 16*L := Nat.mul_pos (by decide) hL
    exact pow_ne_zero 4 (by exact_mod_cast (ne_of_gt hpos))
  have hnum : (∑ y : G, ∑ k : Fin 3 → G, extremalCubeTerm L f y k) =
      ∑ y : G, ∑ k : Fin 3 → G, extremalCubeTerm L (fun _ => 1) y k := by
    have hh : (∑ y : G, ∑ k : Fin 3 → G, extremalCubeTerm L f y k) / N =
        (∑ y : G, ∑ k : Fin 3 → G, extremalCubeTerm L (fun _ => 1) y k) / N := hraw
    have hh' := congrArg (fun z : ℂ => z * N) hh
    simpa [div_mul_cancel₀ _ hN] using hh'
  let d (y : G) (k : Fin 3 → G) := cubeMask L y k - (extremalCubeTerm L f y k).re
  have hd (y : G) (k : Fin 3 → G) : 0 ≤ d y k :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (term_norm_le_mask L f hf y k))
  have hsum : (∑ y : G, ∑ k : Fin 3 → G, d y k) = 0 := by
    have hh := congrArg Complex.re hnum
    simp only [map_sum, Complex.re_sum, indicator_term, Complex.ofReal_re] at hh
    dsimp [d]
    simp only [Finset.sum_sub_distrib]
    linarith
  have hrow : (∑ k : Fin 3 → G, d x k) = 0 :=
    zero_deficit (fun y : G => ∑ k : Fin 3 → G, d y k)
      (fun y => Finset.sum_nonneg (fun k _ => hd y k)) hsum x
  have hx := zero_deficit (d x) (hd x) hrow h
  have hm : cubeMask L x h = 1 := by simp [cubeMask, hs]
  apply unit_disk_real_one
  · simpa [hm] using term_norm_le_mask L f hf x h
  · dsimp [d] at hx; linarith

/-- A supported saturated cube cannot contain a non-unit-modulus factor. -/
theorem saturated_factor (L : ℕ) (f : Fin L → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (x : ZMod (16*L)) (h : Fin 3 → ZMod (16*L))
    (heq : extremalCubeTerm L f x h = 1) (ω : Fin 3 → Fin 2) :
    ‖cubeFactor L f x h ω‖ = 1 := by
  classical
  have hprod : (∏ v : Fin 3 → Fin 2, ‖cubeFactor L f x h v‖) = 1 := by
    rw [← norm_prod, ← extremalCubeTerm, heq, norm_one]
  let S := (Finset.univ : Finset (Fin 3 → Fin 2)).erase ω
  have hrest : (∏ v ∈ S, ‖cubeFactor L f x h v‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => factor_norm_le_one L f hf x h i)
  have he : (∏ v ∈ S, ‖cubeFactor L f x h v‖) * ‖cubeFactor L f x h ω‖ = 1 := by
    rw [show S = Finset.univ.erase ω from rfl, Finset.prod_erase_mul _ _ (Finset.mem_univ ω), hprod]
  have hh := mul_le_mul_of_nonneg_right hrest (norm_nonneg (cubeFactor L f x h ω))
  rw [he, one_mul] at hh
  exact le_antisymm (factor_norm_le_one L f hf x h ω) hh

/-- Natural labels inside [0,L) are unchanged by the cyclic embedding. -/
theorem interval_cast (L : ℕ) (f : Fin L → ℂ) (n : ℕ) (hn : n < L) :
    intervalExtend L f (n : ZMod (16*L)) = f ⟨n,hn⟩ := by
  have hval : (n : ZMod (16*L)).val = n := ZMod.val_natCast_of_lt (by omega)
  simp [intervalExtend, hval, hn]

/-- The degenerate cube yields unit modulus at every input point. -/
theorem maximal_unit_modulus (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : Fin L → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hU : intervalCubeRatio L f = 1)
    (i : Fin L) : ‖f i‖ = 1 := by
  let x : ZMod (16*L) := i.val
  let h : Fin 3 → ZMod (16*L) := fun _ => 0
  have hs : ∀ ω : Fin 3 → Fin 2, (extremalVertex L x h ω).val < L := by
    intro ω
    have hv : x.val = i.val := ZMod.val_natCast_of_lt (by have := i.isLt; omega)
    simpa [extremalVertex, h, hv] using i.isLt
  have he := maximal_cube_terms L hL f hf hU x h hs
  have hu := saturated_factor L f hf x h he (fun _ => 0)
  simpa [cubeFactor, extremalVertex, h, x, interval_cast L f i.val i.isLt] using hu

/-- Explicit vertex value for an ordinary consecutive cube, with no wrap. -/
theorem consecutive_vertex (L n : ℕ) (ω : Fin 3 → Fin 2) :
    extremalVertex L (n : ZMod (16*L)) (fun _ => 1) ω =
      ((n + ∑ i : Fin 3, (ω i).val : ℕ) : ZMod (16*L)) := by
  simp [extremalVertex, Nat.cast_add, Nat.cast_sum]

/-- The unit-step cube is the third multiplicative derivative. -/
theorem consecutive_cube (L n : ℕ) (hn : n+3 < L) (f : Fin L → ℂ) :
    extremalCubeTerm L f (n : ZMod (16*L)) (fun _ => 1) =
      f ⟨n, by omega⟩ * (star (f ⟨n+1, by omega⟩))^3 *
        (f ⟨n+2, by omega⟩)^3 * star (f ⟨n+3, hn⟩) := by
  classical
  have hu : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold extremalCubeTerm
  rw [hu]
  simp (disch := first | decide | omega) [Finset.prod_insert, cubeFactor, consecutive_vertex,
    Fin.sum_univ_three, interval_cast, hn] <;> ring
  have c (k : ℕ) (hk : k + n < L) :
      intervalExtend L f ((k : ZMod (16*L)) + (n : ZMod (16*L))) = f ⟨k + n, hk⟩ := by
    rw [← Nat.cast_add]
    exact interval_cast L f (k + n) hk
  have c1 := c 1 (by omega)
  have c2 := c 2 (by omega)
  have c3 := c 3 (by omega)
  push_cast at c1 c2 c3
  rw [c1, c2, c3]

/-- Cancellation of unit-modulus factors converts the saturated cube to
an ordinary polynomial recurrence; no division by a possibly zero input. -/
theorem cube_recurrence (a b c d : ℂ) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (h : a * (star b)^3 * c^3 * star d = 1) : d*b^3 = a*c^3 := by
  have hb' : b * star b = 1 := by rw [energy_star_self, hb]; norm_num
  have hd' : d * star d = 1 := by rw [energy_star_self, hd]; norm_num
  calc
    d*b^3 = (a*(star b)^3*c^3*star d)*(d*b^3) := by rw [h, one_mul]
    _ = a*c^3*(b*star b)^3*(d*star d) := by ring
    _ = a*c^3 := by rw [hb', hd']; simp

/-- Natural triangular exponents implement a quadratic polynomial orbit. -/
def extremalTri : ℕ → ℕ
  | 0 => 0
  | n+1 => extremalTri n + n

def quadraticPhase (A B C : ℂ) (n : ℕ) : ℂ := A * B^n * C^(extremalTri n)

theorem quadratic_norm (A B C : ℂ) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hC : ‖C‖ = 1) (n : ℕ) : ‖quadraticPhase A B C n‖ = 1 := by
  simp [quadraticPhase, norm_mul, norm_pow, hA, hB, hC]

theorem quadratic_recurrence (A B C : ℂ) (n : ℕ) :
    quadraticPhase A B C (n+3) * (quadraticPhase A B C (n+1))^3 =
      quadraticPhase A B C n * (quadraticPhase A B C (n+2))^3 := by
  simp [quadraticPhase, extremalTri, pow_add, pow_succ] <;> ring

/-- Any two sequences obeying the recurrence and agreeing at 0,1,2
agree throughout the interval, provided their common factors are nonzero. -/
theorem quadratic_uniqueness (L : ℕ) (f g : ℕ → ℂ)
    (hg : ∀ n, g n ≠ 0) (hbase : ∀ n, n < L → n < 3 → f n = g n)
    (hfrec : ∀ n, n+3 < L → f (n+3)*f (n+1)^3 = f n*f (n+2)^3)
    (hgrec : ∀ n, g (n+3)*g (n+1)^3 = g n*g (n+2)^3) :
    ∀ n, n < L → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 3
    · exact hbase n hn hsmall
    · let m := n-3
      have hm : m+3 = n := by dsimp [m]; omega
      have h0 := ih m (by omega) (by omega)
      have h1 := ih (m+1) (by omega) (by omega)
      have h2 := ih (m+2) (by omega) (by omega)
      have hr := hfrec m (by omega)
      rw [h0,h1,h2, ← hgrec m, hm] at hr
      exact mul_right_cancel₀ (pow_ne_zero 3 (hg (m+1))) hr

/-- The phase is explicit, with three unit complex parameters; its degree-two
abelian orbit can subsequently be realized on a torus. -/
theorem extremal_interval_quadratic (L : ℕ) [NeZero (16*L)] (hL : 3 ≤ L)
    (f : Fin L → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hU : intervalCubeRatio L f = 1) :
    ∃ A B C : ℂ, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧
      ∀ i : Fin L, f i = quadraticPhase A B C i.val := by
  let F (n : ℕ) : ℂ := if hn : n < L then f ⟨n,hn⟩ else 0
  have hF (n : ℕ) (hn : n < L) : ‖F n‖ = 1 := by
    simpa [F, hn] using maximal_unit_modulus L (by omega) f hf hU ⟨n,hn⟩
  have hunit (n : ℕ) (hn : n < L) : F n * star (F n) = 1 := by
    rw [energy_star_self, hF n hn]; norm_num
  let A := F 0
  let B := F 1 * star (F 0)
  let C := F 2 * F 0 * (star (F 1))^2
  have hA : ‖A‖ = 1 := hF 0 (by omega)
  have hB : ‖B‖ = 1 := by simp [B, norm_mul, hF 0 (by omega), hF 1 (by omega)]
  have hC : ‖C‖ = 1 := by
    simp [C, norm_mul, norm_pow, hF 0 (by omega), hF 1 (by omega), hF 2 (by omega)]
  let g := quadraticPhase A B C
  have hg (n : ℕ) : g n ≠ 0 := by
    have hh := quadratic_norm A B C hA hB hC n
    change ‖g n‖ = 1 at hh
    exact fun hz => by simp [hz] at hh
  have hbase (n : ℕ) (hn : n < L) (hs : n < 3) : F n = g n := by
    have h0 := hunit 0 (by omega)
    have h1 := hunit 1 (by omega)
    interval_cases n
    · simp [g,quadraticPhase,extremalTri,A]
    · dsimp [g,quadraticPhase,extremalTri,A,B,C]
      calc
        F 1 = F 1*(F 0*star (F 0)) := by rw [h0,mul_one]
        _ = _ := by simp only [Complex.star_def]; ring
    · dsimp [g,quadraticPhase,extremalTri,A,B,C]
      calc
        F 2 = F 2*(F 0*star (F 0))^2*(F 1*star (F 1))^2 := by rw [h0,h1]; simp
        _ = _ := by simp only [Complex.star_def]; ring
  have hrec (n : ℕ) (hn : n+3 < L) : F (n+3)*F (n+1)^3 = F n*F (n+2)^3 := by
    have hs : ∀ ω : Fin 3 → Fin 2,
        (extremalVertex L (n : ZMod (16*L)) (fun _ => 1) ω).val < L := by
      intro ω
      have h0 : (ω 0).val ≤ 1 := by have := (ω 0).isLt; omega
      have h1 : (ω 1).val ≤ 1 := by have := (ω 1).isLt; omega
      have h2 : (ω 2).val ≤ 1 := by have := (ω 2).isLt; omega
      have hk : n + ∑ i : Fin 3, (ω i).val < L := by rw [Fin.sum_univ_three]; omega
      rw [consecutive_vertex, ZMod.val_natCast_of_lt (by omega)]
      exact hk
    have he := maximal_cube_terms L (by omega) f hf hU _ _ hs
    rw [consecutive_cube L n hn f] at he
    apply cube_recurrence _ _ _ _ (hF (n+1) (by omega)) (hF (n+3) hn)
    simpa [F, show n < L by omega, show n+1 < L by omega, show n+2 < L by omega, hn] using he
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro i
  have he := quadratic_uniqueness L F g hg hbase hrec
    (quadratic_recurrence A B C) i.val i.isLt
  simpa [F,i.isLt,g] using he

theorem extremal_interval_correlation (L : ℕ) [NeZero (16*L)] (hL : 3 ≤ L)
    (f : Fin L → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hU : intervalCubeRatio L f = 1) :
    ∃ A B C : ℂ, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧
      (∑ i : Fin L, f i * star (quadraticPhase A B C i.val)) = (L : ℂ) := by
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := extremal_interval_quadratic L hL f hf hU
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  calc
    _ = ∑ _i : Fin L, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i, energy_star_self, quadratic_norm A B C hA hB hC]; norm_num
    _ = _ := by simp

end TrilinearHilbert

/-!
# Uniform normalization

Uniform normalization for the interval U³ domain.

## Main declarations

* Definitions: `smallEmbedding`.
* Results: `uniform_normalization_box_mass`, `short_cube_supported`, `indicator_mask_sum`, `indicator_cube_uniform`, `uniform_inverse_first_step`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- A finite collection on which a nonnegative weight is one contributes
at least its cardinality to the full mass. -/
theorem uniform_normalization_box_mass {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ i, w (e i) = 1) : (Fintype.card I : ℝ) ≤ ∑ j, w j := by
  classical
  calc
    (Fintype.card I : ℝ) = ∑ i : I, w (e i) := by simp [he]
    _ = ∑ j ∈ (Finset.univ : Finset I).map e, w j := by rw [Finset.sum_map]
    _ ≤ ∑ j, w j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => hw j)

/-- Explicit embedding of the short integer interval into the cyclic group. -/
def smallEmbedding (L K : ℕ) [NeZero (16*L)] (hK : K ≤ 16*L) :
    Fin K ↪ ZMod (16*L) where
  toFun i := (i.val : ZMod (16*L))
  inj' := by
    intro i j hij
    apply Fin.ext
    have hi : i.val < 16*L := lt_of_lt_of_le i.isLt hK
    have hj : j.val < 16*L := lt_of_lt_of_le j.isLt hK
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using
      congrArg ZMod.val hij

/-- All eight vertices of the positive short cube stay in the interval. -/
theorem short_cube_supported (L K : ℕ) [NeZero (16*L)]
    (hL : 0 < L) (hK : 4*K ≤ L+3)
    (x : Fin K) (h : Fin 3 → Fin K) (ω : Fin 3 → Fin 2) :
    (extremalVertex L (x.val : ZMod (16*L))
      (fun i => (h i).val) ω).val < L := by
  let n := x.val + ∑ i : Fin 3, (ω i).val * (h i).val
  have hb (i : Fin 3) : (ω i).val * (h i).val < K := by
    have hv := (ω i).isLt
    have hh := (h i).isLt
    have he : (ω i).val = 0 ∨ (ω i).val = 1 := by omega
    rcases he with he | he <;> simp [he] <;> omega
  have hn : n < L := by
    dsimp [n]
    rw [Fin.sum_univ_three]
    have hx := x.isLt
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    omega
  have hv : extremalVertex L (x.val : ZMod (16*L))
      (fun i => (h i).val) ω = (n : ZMod (16*L)) := by
    simp only [extremalVertex, n, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  rw [hv, ZMod.val_natCast_of_lt (by omega)]
  exact hn

/-- The indicator's raw U³ energy is the normalized count of supported
cubes. -/
theorem indicator_mask_sum (L : ℕ) [NeZero (16*L)] :
    (rawCube L (intervalExtend L (fun _ => 1))).re =
      (∑ x : ZMod (16*L), ∑ h : Fin 3 → ZMod (16*L), cubeMask L x h) /
        ((16*L : ℕ) : ℝ)^4 := by
  have hc : rawCube L (intervalExtend L (fun _ => 1)) =
      (((∑ x : ZMod (16*L), ∑ h : Fin 3 → ZMod (16*L), cubeMask L x h) /
        ((16*L : ℕ) : ℝ)^4 : ℝ) : ℂ) := by
    push_cast
    change (∑ x : ZMod (16*L), ∑ h : Fin 3 → ZMod (16*L),
      extremalCubeTerm L (fun _ => 1) x h) / _ = _
    simp only [indicator_term, Nat.cast_mul, Nat.cast_ofNat]
  rw [hc, Complex.ofReal_re]

/-- Uniform lower bound independent of interval length, for the actual
normalization denominator used by Theorem 4.7's formalization. -/
theorem indicator_cube_uniform (L : ℕ) [NeZero (16*L)] (hL : 0 < L) :
    (1:ℝ)/64^4 ≤ (rawCube L (intervalExtend L (fun _ => 1))).re := by
  classical
  let K := (L+3)/4
  have hK : 4*K ≤ L+3 := by dsimp [K]; omega
  have hKlo : L ≤ 4*K := by dsimp [K]; omega
  have hKb : K ≤ 16*L := by omega
  let G := ZMod (16*L)
  let e := smallEmbedding L K hKb
  let eh : (Fin 3 → Fin K) ↪ (Fin 3 → G) :=
    ⟨fun h i => e (h i), by intro a b he; funext i; exact e.injective (congrFun he i)⟩
  let E : (Fin K × (Fin 3 → Fin K)) ↪ (G × (Fin 3 → G)) :=
    ⟨fun p => (e p.1, eh p.2), by
      intro a b hab
      exact Prod.ext (e.injective (congrArg Prod.fst hab))
        (eh.injective (congrArg Prod.snd hab))⟩
  let w : G × (Fin 3 → G) → ℝ := fun p => cubeMask L p.1 p.2
  have hw (p : G × (Fin 3 → G)) : 0 ≤ w p := by
    dsimp [w, cubeMask]; split <;> norm_num
  have he (p : Fin K × (Fin 3 → Fin K)) : w (E p) = 1 := by
    change cubeMask L (p.1.val : G) (fun i => (p.2 i).val) = 1
    unfold cubeMask
    rw [if_pos (short_cube_supported L K hL hK p.1 p.2)]
  have hm := uniform_normalization_box_mass E w hw he
  have hmass : (K:ℝ)^4 ≤ ∑ x : G, ∑ h : Fin 3 → G, cubeMask L x h := by
    simpa [w, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fun, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hm
  have hLr : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  have hkR : (L:ℝ) ≤ 4*(K:ℝ) := by exact_mod_cast hKlo
  have hp : ((L:ℝ)/4)^4 ≤ (K:ℝ)^4 := by
    gcongr <;> linarith
  rw [indicator_mask_sum]
  have hN : (0:ℝ) < ((16*L:ℕ):ℝ)^4 := by positivity
  apply (le_div_iff₀ hN).2
  calc
    _ = ((L:ℝ)/4)^4 := by push_cast; ring
    _ ≤ (K:ℝ)^4 := hp
    _ ≤ _ := hmass

/-- A length-independent inverse first step: some second derivative has
normalized mean at least δ⁴/4096. -/
theorem uniform_inverse_first_step (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : Fin L → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hU : δ^8 ≤ intervalCubeRatio L f) :
    ∃ a b : ZMod (16*L), (δ^4/4096)*((16*L : ℕ):ℝ) ≤
      ‖∑ x : ZMod (16*L), energyFace (intervalExtend L f) a b x‖ := by
  let D := (rawCube L (intervalExtend L (fun _ => 1))).re
  have hD : 0 < D := indicator_cube_positive L hL
  change δ^8 ≤ (rawCube L (intervalExtend L f)).re / D at hU
  have h := (le_div_iff₀ hD).mp hU
  have hlow : (1:ℝ)/64^4 ≤ D := indicator_cube_uniform L hL
  apply large_face_mean L hL _ (δ^4/4096) (by positivity)
  calc
    (δ^4/4096)^2 = δ^8*(1/64^4) := by ring
    _ ≤ δ^8*D := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ _ := h

end TrilinearHilbert

/-!
# The interface of the inverse theorem

The data of a structured witness for a large `U³` norm.

## Main declarations

* Definitions: `ExternalInverseWitness`, `ExternalInverseInput`.
* Results: `apply_lss_external_input`.
-/

namespace TrilinearHilbert

/-- Abstract data returned by the external degree-two inverse theorem. The correlation uses the conjugated test
function, as in the source PDF. -/
structure ExternalInverseWitness (L : ℕ) (f : Fin L → ℂ) (δ : ℝ) where
  Model : Type
  isDegreeTwoFilteredNilmanifold : Prop
  nilmanifold_certificate : isDegreeTwoFilteredNilmanifold
  orbit : Fin L → Model
  isAdaptedDegreeTwoPolynomialOrbit : Prop
  orbit_certificate : isAdaptedDegreeTwoPolynomialOrbit
  F : Model → ℂ
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  dimension : ℕ
  complexity : ℝ
  lipschitzNorm : ℝ
  growthConstant : ℝ
  growthPower : ℕ
  growthConstant_nonneg : 0 ≤ growthConstant
  correlation_lower :
    epsilon ≤ ‖(∑ n : Fin L, f n * star (F (orbit n))) / (L : ℂ)‖
  dimension_bound :
    (dimension : ℝ) ≤ growthConstant * (1 + Real.log (1/δ))^growthPower
  complexity_bound :
    complexity ≤ Real.exp (growthConstant * (1 + Real.log (1/δ))^growthPower)
  lipschitz_bound : lipschitzNorm ≤ complexity
  epsilon_inverse_bound : epsilon⁻¹ ≤ complexity

/-- Explicit external-input contract for Theorem 4.7 on the interval
normalization used in this project. -/
def ExternalInverseInput : Prop :=
  ∀ (L : ℕ) [NeZero (16*L)] (f : Fin L → ℂ) (δ : ℝ),
    0 < L → 0 < δ → δ ≤ 1 →
    (∀ n, ‖f n‖ ≤ 1) →
    δ^8 ≤ intervalCubeRatio L f →
    Nonempty (ExternalInverseWitness L f δ)

/-- Apply the explicit external theorem input. This theorem proves no
inverse theorem itself; it makes the dependency visible to downstream
continuous-interval arguments. -/
theorem apply_lss_external_input
    (hLSS : ExternalInverseInput)
    (L : ℕ) [NeZero (16*L)] (f : Fin L → ℂ) (δ : ℝ)
    (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : ∀ n, ‖f n‖ ≤ 1)
    (hU : δ^8 ≤ intervalCubeRatio L f) :
    Nonempty (ExternalInverseWitness L f δ) :=
  hLSS L f δ hL hδ hδ1 hf hU

end TrilinearHilbert
