/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_1
import TrilinearHilbert.Section05.Lemma5_7_Scales
import TrilinearHilbert.Section06.Lemma6_5
import TrilinearHilbert.Section08.Lemma8_7_and_8_8
import TrilinearHilbert.Section08.Proposition8_9

/-!
# Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift

## Contents

1. Lemma 8.1 (pp. 64-65): the expansion at a first match
2. Lemma 8.1 (pp. 64-65): the branch cutoff and the gauge atom
3. Lemma 8.1 (pp. 65-66): the bounded pointwise lift
4. Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift
-/

/-!
# Lemma 8.1 (pp. 64-65): the expansion at a first match

* `merge`, `merge_mass` — terms with equal frequencies are combined;
* `bhs`, `bhs_card` — the number of rational vectors of bounded height, hence the number of modes;
* `split_joint` — the splitting (2) of two tags is the splitting of the product atom, with the fixed factor `c_l`;
* **`first_expand`** — on an interval `[y₀, y₀ + r]` on which the splitting (2) holds, an atom is, up to `ε`, a finite sum
  of characters `e(Λ y² + (Γ + σ·θ) y)`: one quadratic coefficient `Λ` with `|Λ| r² ≤ T`, rational vectors `σ` of bounded
  height, a bounded number of modes and a bounded coefficient sum.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset Matrix
open TagPath (rm rm_apply bf sk eff Split Close Tag)
open Cramer (BH)
open Chart Weyl
open Quasi (qp)
open scoped Classical Real

noncomputable section

/-! ### Combining equal frequencies -/

section Merge

variable {J T : Type*}

theorem merge [DecidableEq T] (s : Finset J) (c : J → ℂ) (pr : J → T) (e : T → ℂ) :
    ∑ j ∈ s, c j * e (pr j) = ∑ t ∈ s.image pr, (∑ j ∈ s.filter (fun j => pr j = t), c j) * e t := by
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pr hj) fun j => c j * e (pr j)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

theorem merge_mass [DecidableEq T] (s : Finset J) (c : J → ℂ) (pr : J → T) :
    ∑ t ∈ s.image pr, ‖∑ j ∈ s.filter (fun j => pr j = t), c j‖ ≤ ∑ j ∈ s, ‖c j‖ := by
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pr hj) fun j => ‖c j‖]
  exact sum_le_sum fun t _ => norm_sum_le _ _

end Merge

/-! ### Rational vectors of bounded height -/

/-- The rational numbers of height at most `X`. -/
def bhs (X : ℕ) : Finset ℚ := ((Finset.Icc (-(X : ℤ)) X) ×ˢ (Finset.Icc 1 X)).image fun p : ℤ × ℕ => (p.1 : ℚ) / p.2

theorem mem_bhs {X : ℕ} {x : ℚ} (h : BH X x) : x ∈ bhs X := by
  obtain ⟨p, q, hq, hqX, hp, rfl⟩ := h
  have h1 := abs_le.1 hp
  exact mem_image.2 ⟨(p, q), mem_product.2 ⟨Finset.mem_Icc.2 h1, Finset.mem_Icc.2 ⟨hq, hqX⟩⟩, rfl⟩

theorem bhs_card (X : ℕ) : (bhs X).card ≤ (2 * X + 1) * X := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, Int.card_Icc, Nat.card_Icc]
  congr 1 <;> omega

/-- The number of vectors of height at most `X`. -/
theorem vec_card {ι : Type*} [Fintype ι] {X : ℕ} {S : Finset (ι → ℚ)} (hS : ∀ σ ∈ S, ∀ i, BH X (σ i)) :
    S.card ≤ ((2 * X + 1) * X) ^ Fintype.card ι := by
  have h1 : S ⊆ Fintype.piFinset fun _ => bhs X := fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => mem_bhs (hS σ hσ i)
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ]
  exact Nat.pow_le_pow_left (bhs_card X) _

/-! ### The splitting of the product atom -/

section SplitScale

variable {n : Type*} [Fintype n]

theorem bf_smul_mat (c : ℚ) (C : Matrix n n ℚ) (x y : n → ℝ) : bf (c • C) x y = (c : ℝ) * bf C x y := by
  rw [TagPath.bf_eq_sum, TagPath.bf_eq_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have e : ((c • C) a b : ℚ) = c * C a b := rfl
  rw [e, Rat.cast_mul]
  ring

theorem sk_smul_mat (c : ℚ) (C : Matrix n n ℚ) (x y : n → ℝ) : sk (c • C) x y = (c : ℝ) * sk C x y := by
  show bf (c • C) x y - bf (c • C) y x = (c : ℝ) * (bf C x y - bf C y x)
  rw [bf_smul_mat, bf_smul_mat]
  ring

/-- The splitting (2) with all curvatures multiplied by a fixed rational factor. -/
theorem split_factor {C : Matrix n n ℚ} {V : n → ℝ} {L : ℝ} {H T : ℕ} (h : Split C V L H) (c : ℚ) (hHT : H ≤ T)
    (hcT : |(c : ℝ)| * H ≤ T) : Split (c • C) V ((c : ℝ) * L) T := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : (H : ℝ) ≤ T := by exact_mod_cast hHT
  refine ⟨P, h1, h2, ?_, fun i j => (h4 i j).mono hHT, fun i j => (h5 i j).mono hHT, fun i => (h6 i).trans hr, ?_⟩
  · have e : c • C - (c • C)ᵀ = c • (C - Cᵀ) := by rw [transpose_smul, smul_sub]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, h3, smul_zero]
  · have e : eff ((c : ℝ) * L) (c • C) V (rm P *ᵥ V) = (c : ℝ) * eff L C V (rm P *ᵥ V) := by
      show (c : ℝ) * L + 1 / 2 * bf (c • C) V V + 1 / 2 * sk (c • C) (rm P *ᵥ V) (V - rm P *ᵥ V) =
        (c : ℝ) * (L + 1 / 2 * bf C V V + 1 / 2 * sk C (rm P *ᵥ V) (V - rm P *ᵥ V))
      rw [bf_smul_mat, sk_smul_mat]
      ring
    rw [e, abs_mul]
    exact (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans hcT

end SplitScale

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The joint difference data.**  The atom `a` has the curvature `c` times the tag `v`, the gauge atom `b` the curvature
`-c` times the tag `z`; if `v` and `z` are close at length `r`, the product atom satisfies (2). -/
theorem split_joint {a : Atom ι} {b : Atom κ} {v : Tag ι} {z : Tag κ} {r : ℝ} {H T : ℕ} (h : Close r v z H) (c : ℚ)
    (hHT : H ≤ T) (hcT : |(c : ℝ)| * H ≤ T) (ha1 : a.lam = c * v.lam) (ha2 : a.C = c • v.C) (ha3 : a.θ = v.θ)
    (hb1 : b.lam = -(c * z.lam)) (hb2 : b.C = -(c • z.C)) (hb3 : b.θ = z.θ) :
    Split (a.mul b).C (r • (a.mul b).θ) (r ^ 2 * (a.mul b).lam) T := by
  have h1 := split_factor h c hHT hcT
  have eC : (a.mul b).C = c • Matrix.fromBlocks v.C 0 0 (-z.C) := by
    show Matrix.fromBlocks a.C 0 0 b.C = _
    rw [ha2, hb2, Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_neg]
  have eV : r • (a.mul b).θ = Sum.elim (r • v.θ) (r • z.θ) := by
    funext i
    rcases i with i | i
    · show r * a.θ i = r * v.θ i
      rw [ha3]
    · show r * b.θ i = r * z.θ i
      rw [hb3]
  have eL : r ^ 2 * (a.mul b).lam = (c : ℝ) * (r ^ 2 * (v.lam - z.lam)) := by
    show r ^ 2 * (a.lam + b.lam) = _
    rw [ha1, hb1]
    ring
  rw [eC, eV, eL]
  exact h1

/-! ### The expansion -/

/-- **The expansion at a first match.** -/
theorem first_expand {g : ℕ} (hg : 5 ≤ g) (c₁ : ℕ) : ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {H T : ℕ} {P : Atom ι}
    {r ε y : ℝ}, Cx g H P → 0 < r → Split P.C (r • P.θ) (r ^ 2 * P.lam) T → 1 ≤ T → (T : ℝ) ≤ qp c₁ y → 0 < ε →
    0 ≤ y → Real.log (transH (Fintype.card ι) (H ^ Fintype.card (ι × ι)) H) ≤ y → 1 / ε ≤ qp c₁ y →
    ∀ {X : ℕ}, qp K y ≤ X → ∀ y₀ : ℝ,
    ∃ (S : Finset (ι → ℚ)) (am : (ι → ℚ) → ℂ) (Λ Γ : ℝ), (∀ σ ∈ S, ∀ i, BH X (σ i)) ∧
      S.card ≤ ((2 * X + 1) * X) ^ Fintype.card ι ∧ ∑ σ ∈ S, ‖am σ‖ ≤ X ∧ |Λ| * r ^ 2 ≤ T ∧
      ∀ x, y₀ ≤ x → x ≤ y₀ + r →
        ‖P.eval x - ∑ σ ∈ S, am σ * ep (Λ * x ^ 2 + (Γ + ∑ i, (σ i : ℝ) * P.θ i) * x)‖ ≤ ε := by
  obtain ⟨K, hK⟩ := chart_level hg c₁
  refine ⟨K, ?_⟩
  intro ι _ H T P r ε y hP hr hsp hT1 hTq hε hy hlog hεq X hX y₀
  -- recenter at `y₀`
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := translate_exists (by omega : 1 ≤ g) hP y₀
  obtain ⟨Pf, p1, p2, p3, p4, p5, p6, p7⟩ := hsp
  obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = 1 - Pf := ⟨_, rfl⟩
  -- the slow projection
  have hslow : ∀ x : ι → ℝ, rm Ps *ᵥ x = x - rm Pf *ᵥ x := by
    intro x
    have e : rm Ps = 1 - rm Pf := by
      rw [hPs]
      ext i j
      show (((1 - Pf) i j : ℚ) : ℝ) = (1 : Matrix ι ι ℝ) i j - ((Pf i j : ℚ) : ℝ)
      rw [Matrix.sub_apply, Rat.cast_sub, Matrix.one_apply, Matrix.one_apply]
      by_cases h : i = j
      · rw [if_pos h, if_pos h, Rat.cast_one]
      · rw [if_neg h, if_neg h, Rat.cast_zero]
    rw [e, sub_mulVec, one_mulVec]
  have hfast : ∀ x : ι → ℝ, x - rm Ps *ᵥ x = rm Pf *ᵥ x := fun x => by rw [hslow, sub_sub_cancel]
  -- the fast range is isotropic
  have hiso : ∀ x x' : ι → ℝ, sk P.C (x - rm Ps *ᵥ x) (x' - rm Ps *ᵥ x') = 0 := by
    intro x x'
    rw [hfast, hfast, TagPath.sk_eq]
    have e1 : (rm Pf *ᵥ x) ⬝ᵥ (rm (P.C - P.Cᵀ) *ᵥ (rm Pf *ᵥ x')) =
        x ⬝ᵥ (((rm Pf)ᵀ * rm (P.C - P.Cᵀ) * rm Pf) *ᵥ x') := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (rm Pf)ᵀ, vecMul_transpose]
    have e2 : (rm Pf)ᵀ * rm (P.C - P.Cᵀ) * rm Pf = 0 := by
      have e3 : (rm Pf)ᵀ = rm Pf := by
        ext i j
        show ((Pf j i : ℚ) : ℝ) = ((Pf i j : ℚ) : ℝ)
        have e4 : Pf j i = Pf i j := congrFun (congrFun p1 i) j
        rw [e4]
      have e5 : rm Pf * rm (P.C - P.Cᵀ) * rm Pf = rm (Pf * (P.C - P.Cᵀ) * Pf) := by
        unfold TagPath.rm
        rw [Matrix.map_mul, Matrix.map_mul]
      rw [e3, e5, p3]
      ext i j
      exact Rat.cast_zero
    rw [e1, e2, zero_mulVec, dotProduct_zero]
  obtain ⟨J, hJ, c, σ, k1, k2, k3⟩ := hK (C := P.C) (Ps := Ps) (χ := Q.χ) (ε := ε) (y := y) q5.base q5.dim
    (fun i j => by
      rw [← q3]
      exact q5.height i j) q5.supp q5.gev (fun i j => by rw [hPs]; exact p5 i j) hiso hT1 hTq hε hy hlog hεq hX
  -- the effective quadratic coefficient
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 / 2 * bf P.C P.θ P.θ + 1 / 2 * sk P.C (P.θ - rm Ps *ᵥ P.θ) (rm Ps *ᵥ P.θ) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = P.lam + μ := ⟨_, rfl⟩
  have hΛr : |Λ| * r ^ 2 ≤ T := by
    have e1 : eff (r ^ 2 * P.lam) P.C (r • P.θ) (rm Pf *ᵥ (r • P.θ)) = r ^ 2 * Λ := by
      rw [mulVec_smul, TagGraph.eff_smul, hΛ, hμ, hfast, hslow]
      unfold TagPath.eff
      ring
    rw [e1, abs_mul, abs_of_nonneg (sq_nonneg r)] at p7
    linarith
  -- the expansion in the recentered variable
  have hloc : ∀ t, 0 ≤ t → t ≤ r →
      ‖Q.eval t - Q.c * ep (Λ * t ^ 2 + Q.β * t) * ∑ j, c j * ep ((∑ i, (σ j i : ℝ) * P.θ i) * t)‖ ≤ ε := by
    intro t ht0 htr
    have hu : Q.hv t = t • P.θ := by
      funext i
      show Q.θ i * t = t * P.θ i
      rw [q2, mul_comm]
    have hsl : ∀ i, |(rm Ps *ᵥ (t • P.θ)) i| ≤ T := by
      intro i
      have e1 : rm Ps *ᵥ (t • P.θ) = (t / r) • (rm Ps *ᵥ (r • P.θ)) := by
        rw [mulVec_smul, mulVec_smul, smul_smul, div_mul_cancel₀ _ hr.ne']
      have e2 : |(rm Ps *ᵥ (r • P.θ)) i| ≤ T := by
        rw [hslow]
        exact p6 i
      rw [e1]
      show |t / r * (rm Ps *ᵥ (r • P.θ)) i| ≤ T
      rw [abs_mul, abs_of_nonneg (div_nonneg ht0 hr.le)]
      have h1 : t / r ≤ 1 := (div_le_one hr).2 htr
      calc t / r * |(rm Ps *ᵥ (r • P.θ)) i| ≤ 1 * T := mul_le_mul h1 e2 (abs_nonneg _) zero_le_one
        _ = T := one_mul _
    have h1 := k3 (t • P.θ) hsl
    have e3 : 1 / 2 * bf P.C (t • P.θ) (t • P.θ) +
        1 / 2 * sk P.C (t • P.θ - rm Ps *ᵥ (t • P.θ)) (rm Ps *ᵥ (t • P.θ)) = μ * t ^ 2 := by
      rw [hμ, mulVec_smul, ← smul_sub, TagGraph.sk_smul, TagGraph.bf_smul_left, TagGraph.bf_smul_right]
      ring
    have e4 : ∀ j, ∑ i, (σ j i : ℝ) * (t • P.θ) i = (∑ i, (σ j i : ℝ) * P.θ i) * t := by
      intro j
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      show (σ j i : ℝ) * (t * P.θ i) = (σ j i : ℝ) * P.θ i * t
      ring
    have e4' : ∑ j, c j * ep (∑ i, (σ j i : ℝ) * (t • P.θ) i) =
        ∑ j, c j * ep ((∑ i, (σ j i : ℝ) * P.θ i) * t) := sum_congr rfl fun j _ => by rw [e4 j]
    rw [e3, e4'] at h1
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑' n, termU Q.χ P.C (t • P.θ) n := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ j, c j * ep ((∑ i, (σ j i : ℝ) * P.θ i) * t) := ⟨_, rfl⟩
    rw [← hZ, ← hE] at h1
    have e5 : Q.eval t = Q.c * ep (P.lam * t ^ 2 + Q.β * t) * Z := by
      unfold Atom.eval
      rw [hu, q1, q3, hZ]
    have e6 : ep (P.lam * t ^ 2 + Q.β * t) = ep (Λ * t ^ 2 + Q.β * t) * ep (-(μ * t ^ 2)) := by
      rw [← ep_add, hΛ]
      congr 1
      ring
    rw [← hE, e5, e6]
    have e7 : Q.c * (ep (Λ * t ^ 2 + Q.β * t) * ep (-(μ * t ^ 2))) * Z - Q.c * ep (Λ * t ^ 2 + Q.β * t) * E =
        Q.c * ep (Λ * t ^ 2 + Q.β * t) * (ep (-(μ * t ^ 2)) * Z - E) := by ring
    rw [e7, norm_mul, norm_mul, q5.unit, ep_norm, one_mul, one_mul]
    exact h1
  -- back to the original variable, and combination of equal frequencies
  obtain ⟨τ, hτ⟩ : ∃ τ : (ι → ℚ) → ℝ, ∀ s, τ s = ∑ i, (s i : ℝ) * P.θ i := ⟨_, fun _ => rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = Q.β - 2 * Λ * y₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : J → ℂ, ∀ j, b j = Q.c * ep (Λ * y₀ ^ 2 - Q.β * y₀ - τ (σ j) * y₀) * c j :=
    ⟨_, fun _ => rfl⟩
  have hbn : ∀ j, ‖b j‖ = ‖c j‖ := fun j => by rw [hb, norm_mul, norm_mul, q5.unit, ep_norm, one_mul, one_mul]
  refine ⟨univ.image σ, fun s => ∑ j ∈ univ.filter (fun j => σ j = s), b j, Λ, Γ, fun s hs i => ?_, ?_, ?_, hΛr,
    fun x hx1 hx2 => ?_⟩
  · obtain ⟨j, _, rfl⟩ := mem_image.1 hs
    exact k1 j i
  · refine vec_card fun s hs i => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.1 hs
    exact k1 j i
  · refine (merge_mass univ b σ).trans ?_
    rw [sum_congr rfl fun j _ => hbn j]
    exact k2
  · have h1 := hloc (x - y₀) (by linarith) (by linarith)
    rw [← q4, sub_add_cancel] at h1
    have e1 : ∑ s ∈ univ.image σ, (∑ j ∈ univ.filter (fun j => σ j = s), b j) *
        ep (Λ * x ^ 2 + (Γ + ∑ i, (s i : ℝ) * P.θ i) * x) =
          Q.c * ep (Λ * (x - y₀) ^ 2 + Q.β * (x - y₀)) *
            ∑ j, c j * ep ((∑ i, (σ j i : ℝ) * P.θ i) * (x - y₀)) := by
      rw [← merge univ b σ fun s => ep (Λ * x ^ 2 + (Γ + ∑ i, (s i : ℝ) * P.θ i) * x), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      show b j * ep (Λ * x ^ 2 + (Γ + ∑ i, (σ j i : ℝ) * P.θ i) * x) = Q.c *
        ep (Λ * (x - y₀) ^ 2 + Q.β * (x - y₀)) * (c j * ep ((∑ i, (σ j i : ℝ) * P.θ i) * (x - y₀)))
      rw [hb, ← hτ (σ j)]
      have e2 : ep (Λ * y₀ ^ 2 - Q.β * y₀ - τ (σ j) * y₀) * ep (Λ * x ^ 2 + (Γ + τ (σ j)) * x) =
          ep (Λ * (x - y₀) ^ 2 + Q.β * (x - y₀)) * ep (τ (σ j) * (x - y₀)) := by
        rw [← ep_add, ← ep_add, hΓ]
        congr 1
        ring
      calc Q.c * ep (Λ * y₀ ^ 2 - Q.β * y₀ - τ (σ j) * y₀) * c j * ep (Λ * x ^ 2 + (Γ + τ (σ j)) * x)
          = Q.c * c j * (ep (Λ * y₀ ^ 2 - Q.β * y₀ - τ (σ j) * y₀) * ep (Λ * x ^ 2 + (Γ + τ (σ j)) * x)) := by ring
        _ = Q.c * c j * (ep (Λ * (x - y₀) ^ 2 + Q.β * (x - y₀)) * ep (τ (σ j) * (x - y₀))) := by rw [e2]
        _ = Q.c * ep (Λ * (x - y₀) ^ 2 + Q.β * (x - y₀)) * (c j * ep (τ (σ j) * (x - y₀))) := by ring
    rw [e1]
    exact h1

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 8.1 (pp. 64-65): the branch cutoff and the gauge atom

* `ct δ` — the cutoff on the unit interval: zero within `δ` of the ends, one outside `2δ`;
* `zt δ ρ u = ∏ᵢ ct δ {uᵢ - ρᵢ}` — the cutoff `ζ^ρ`, periodic in `u - ρ`;
* `frac_gev` — its factors are smooth and periodic with Gevrey bounds;
* **`cut_exp`** — the Fourier expansion of `(ζ^ρ)²` on the `ϑ`-torus, truncated: the hypothesis `CutExp` of Lemma 8.7;
* `gaugeP`, `gaugeA`, **`gauge_eval`** — `ζ^ρ(y) e(-c p_ρ(y))` is a quadratic chart atom, `gauge_cx` with its complexity.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory Matrix
open TagPath (rm bf Tag)
open Cramer (BH)
open Chart Weyl
open scoped Classical Real

noncomputable section

/-! ### The cutoff on the unit interval -/

theorem step_nonneg (x : ℝ) : 0 ≤ Native.cutoffStep x := Real.smoothTransition.nonneg _

theorem step_le_one (x : ℝ) : Native.cutoffStep x ≤ 1 := Real.smoothTransition.le_one _

theorem step_zero {x : ℝ} (hx : x ≤ 0) : Native.cutoffStep x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_one {x : ℝ} (hx : 1 ≤ x) : Native.cutoffStep x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- Zero within `δ` of `0` and `1` and outside `[0, 1]`, one on `[2δ, 1 - 2δ]`. -/
def ct (δ s : ℝ) : ℝ := Native.cutoffStep (s / δ - 1) * Native.cutoffStep ((1 - s) / δ - 1)

variable {δ : ℝ}

theorem ct_nonneg (s : ℝ) : 0 ≤ ct δ s := mul_nonneg (step_nonneg _) (step_nonneg _)

theorem ct_le_one (s : ℝ) : ct δ s ≤ 1 := mul_le_one₀ (step_le_one _) (step_nonneg _) (step_le_one _)

theorem ct_left (hδ : 0 < δ) {s : ℝ} (hs : s ≤ δ) : ct δ s = 0 := by
  have h : s / δ - 1 ≤ 0 := by
    have := (div_le_one hδ).2 hs
    linarith
  unfold ct
  rw [step_zero h, zero_mul]

theorem ct_right (hδ : 0 < δ) {s : ℝ} (hs : 1 - δ ≤ s) : ct δ s = 0 := by
  have h : (1 - s) / δ - 1 ≤ 0 := by
    have := (div_le_one hδ).2 (by linarith : 1 - s ≤ δ)
    linarith
  unfold ct
  rw [step_zero h, mul_zero]

theorem ct_one (hδ : 0 < δ) {s : ℝ} (h1 : 2 * δ ≤ s) (h2 : s ≤ 1 - 2 * δ) : ct δ s = 1 := by
  have h3 : 1 ≤ s / δ - 1 := by
    have := (le_div_iff₀ hδ).2 h1
    linarith
  have h4 : 1 ≤ (1 - s) / δ - 1 := by
    have := (le_div_iff₀ hδ).2 (by linarith : 2 * δ ≤ 1 - s)
    linarith
  unfold ct
  rw [step_one h3, step_one h4, one_mul]

theorem ct_cont : Continuous (ct δ) := by
  have h : Continuous Native.cutoffStep := (Native.step_smooth 0).continuous
  exact (h.comp ((continuous_id.div_const δ).sub continuous_const)).mul
    (h.comp (((continuous_const.sub continuous_id).div_const δ).sub continuous_const))

/-- The Gevrey constant of the cutoff. -/
def ctA (δ : ℝ) : ℝ := 4 * (3000 * (1 / δ)) * (3000 * (1 / δ))

theorem ct_gev {g : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Gev g (ctA δ) fun s => ((ct δ s : ℝ) : ℂ) := by
  have hK : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
  have hK0 : 0 ≤ 1 / δ := by linarith
  have hn : ‖(1 / δ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 / δ := by
    rw [norm_smul, Real.norm_of_nonneg hK0]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hK0).trans (le_of_eq (mul_one _))
  have hn' : ‖-((1 / δ) • ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 / δ := by
    rw [norm_neg]
    exact hn
  have h1 := (step_gev hg).comp_affine (by omega) (by norm_num) hK ((1 / δ) • ContinuousLinearMap.id ℝ ℝ) hn (-1)
  have h2 := (step_gev hg).comp_affine (by omega) (by norm_num) hK (-((1 / δ) • ContinuousLinearMap.id ℝ ℝ)) hn'
    (1 / δ - 1)
  have hA : (1 : ℝ) ≤ 3000 * (1 / δ) := by linarith
  have h3 := h1.mul (by omega) hA hA h2
  have e : (fun s : ℝ => st (((1 / δ) • ContinuousLinearMap.id ℝ ℝ) s + -1) *
      st ((-((1 / δ) • ContinuousLinearMap.id ℝ ℝ)) s + (1 / δ - 1))) = fun s => ((ct δ s : ℝ) : ℂ) := by
    funext s
    have e1 : ((1 / δ) • ContinuousLinearMap.id ℝ ℝ) s + -1 = s / δ - 1 := by
      show 1 / δ * s + -1 = s / δ - 1
      ring
    have e2 : (-((1 / δ) • ContinuousLinearMap.id ℝ ℝ)) s + (1 / δ - 1) = (1 - s) / δ - 1 := by
      show -(1 / δ * s) + (1 / δ - 1) = (1 - s) / δ - 1
      ring
    show st (((1 / δ) • ContinuousLinearMap.id ℝ ℝ) s + -1) *
      st ((-((1 / δ) • ContinuousLinearMap.id ℝ ℝ)) s + (1 / δ - 1)) = ((ct δ s : ℝ) : ℂ)
    rw [e1, e2]
    unfold ct Chart.st
    rw [Complex.ofReal_mul]
  rw [e] at h3
  exact h3

theorem one_le_ctA (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ ctA δ := by
  have hK : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
  have hA : (1 : ℝ) ≤ 3000 * (1 / δ) := by linarith
  unfold ctA
  nlinarith

/-! ### Periodic extension -/

/-- Near a point the periodic extension of the cutoff is one translate. -/
theorem frac_local (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t₀ : ℝ) :
    (fun t : ℝ => ((ct δ (Int.fract t) : ℝ) : ℂ)) =ᶠ[nhds t₀] fun t => ((ct δ (t + -(⌊t₀⌋ : ℝ)) : ℝ) : ℂ) := by
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have hd : |t - t₀| < δ := by
    rw [← Real.dist_eq]
    exact ht
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  have f1 := Int.floor_le t₀
  have f2 := Int.lt_floor_add_one t₀
  have g1 := Int.floor_le t
  have g2 := Int.lt_floor_add_one t
  have e : Int.fract t = t - ⌊t⌋ := rfl
  refine congrArg (fun x : ℝ => (x : ℂ)) ?_
  rw [e]
  rcases lt_trichotomy ⌊t⌋ ⌊t₀⌋ with h | h | h
  · -- `t` is just below the integer `⌊t₀⌋`
    have h1 : (⌊t⌋ : ℝ) + 1 ≤ ⌊t₀⌋ := by exact_mod_cast h
    have e1 : ct δ (t - ⌊t⌋) = 0 := ct_right hδ (by linarith)
    have e2 : ct δ (t + -(⌊t₀⌋ : ℝ)) = 0 := ct_left hδ (by linarith)
    rw [e1, e2]
  · rw [h, sub_eq_add_neg]
  · have h1 : (⌊t₀⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    have e1 : ct δ (t - ⌊t⌋) = 0 := ct_left hδ (by linarith)
    have e2 : ct δ (t + -(⌊t₀⌋ : ℝ)) = 0 := ct_right hδ (by linarith)
    rw [e1, e2]

/-- **The periodic extension has the same Gevrey bounds.** -/
theorem frac_gev {g : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Gev g (ctA δ) fun t : ℝ => ((ct δ (Int.fract t) : ℝ) : ℂ) := by
  have h := ct_gev hg hδ hδ1
  constructor
  · intro n
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    have h1 : ContDiff ℝ n fun t : ℝ => ((ct δ (t + -(⌊t₀⌋ : ℝ)) : ℝ) : ℂ) :=
      (h.1 n).comp (contDiff_id.add contDiff_const)
    exact h1.contDiffAt.congr_of_eventuallyEq (frac_local hδ hδ1 t₀)
  · intro k t₀
    have e := ((frac_local hδ hδ1 t₀).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    have e2 : iteratedFDeriv ℝ k (fun t : ℝ => ((ct δ (t + -(⌊t₀⌋ : ℝ)) : ℝ) : ℂ)) t₀ =
        iteratedFDeriv ℝ k (fun s : ℝ => ((ct δ s : ℝ) : ℂ)) (t₀ + -(⌊t₀⌋ : ℝ)) :=
      iteratedFDeriv_comp_add_right (f := fun s : ℝ => ((ct δ s : ℝ) : ℂ)) k (-(⌊t₀⌋ : ℝ)) t₀
    rw [e, e2]
    exact h.2 k _

/-! ### The product cutoff -/

section Product

variable {κ : Type*} [Fintype κ]

/-- **The branch cutoff** `ζ^ρ` at the horizontal position `u`. -/
def zt (δ : ℝ) (ρ u : κ → ℝ) : ℝ := ∏ i, ct δ (Int.fract (u i - ρ i))

theorem zt_nonneg (ρ u : κ → ℝ) : 0 ≤ zt δ ρ u := prod_nonneg fun _ _ => ct_nonneg _

theorem zt_le_one (ρ u : κ → ℝ) : zt δ ρ u ≤ 1 :=
  prod_le_one₀ (fun _ _ => ct_nonneg _) fun _ _ => ct_le_one _

theorem zt_abs (ρ u : κ → ℝ) : |zt δ ρ u| ≤ 1 := by
  rw [abs_of_nonneg (zt_nonneg ρ u)]
  exact zt_le_one ρ u

/-- The Gevrey constant of `(ζ^ρ)²`. -/
def ztA (δ : ℝ) (d : ℕ) : ℝ := 4 * (4 * ctA δ) ^ d * (4 * ctA δ) ^ d

theorem zt_gev {g : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ρ : κ → ℝ) :
    Gev g ((4 * ctA δ) ^ Fintype.card κ) fun u : κ → ℝ => ((zt δ ρ u : ℝ) : ℂ) := by
  have hA := one_le_ctA hδ hδ1
  have h1 : ∀ i ∈ (univ : Finset κ), Gev g (ctA δ) fun u : κ → ℝ => ((ct δ (Int.fract (u i - ρ i)) : ℝ) : ℂ) := by
    intro i _
    have h2 := (frac_gev hg hδ hδ1).comp_affine (by omega) (by linarith) le_rfl (ContinuousLinearMap.id ℝ ℝ)
      ContinuousLinearMap.norm_id_le (-ρ i)
    rw [mul_one] at h2
    have e0 : (fun t : ℝ => ((ct δ (Int.fract ((ContinuousLinearMap.id ℝ ℝ) t + -ρ i)) : ℝ) : ℂ)) =
        fun t => ((ct δ (Int.fract (t - ρ i)) : ℝ) : ℂ) := by
      funext t
      show ((ct δ (Int.fract (t + -ρ i)) : ℝ) : ℂ) = ((ct δ (Int.fract (t - ρ i)) : ℝ) : ℂ)
      rw [← sub_eq_add_neg]
    have h2' : Gev g (ctA δ) fun t : ℝ => ((ct δ (Int.fract (t - ρ i)) : ℝ) : ℂ) := by
      rw [← e0]
      exact h2
    exact coord_gev (by omega) (by linarith) h2' i
  have h3 := Gev.prod (by omega : 1 ≤ g) hA univ h1
  rw [card_univ] at h3
  have e : (fun u : κ → ℝ => ∏ i, ((ct δ (Int.fract (u i - ρ i)) : ℝ) : ℂ)) = fun u => ((zt δ ρ u : ℝ) : ℂ) := by
    funext u
    unfold zt
    rw [Complex.ofReal_prod]
  rw [e] at h3
  exact h3

theorem zt_sq_gev {g : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ρ : κ → ℝ) :
    Gev g (ztA δ (Fintype.card κ)) fun u : κ → ℝ => ((zt δ ρ u ^ 2 : ℝ) : ℂ) := by
  have h := zt_gev hg hδ hδ1 ρ
  have hA : 1 ≤ (4 * ctA δ) ^ Fintype.card κ := one_le_pow₀ (by linarith [one_le_ctA hδ hδ1])
  have h1 := h.mul (by omega) hA hA h
  have e : (fun u : κ → ℝ => ((zt δ ρ u : ℝ) : ℂ) * ((zt δ ρ u : ℝ) : ℂ)) = fun u => ((zt δ ρ u ^ 2 : ℝ) : ℂ) := by
    funext u
    rw [← Complex.ofReal_mul, sq]
  rw [e] at h1
  exact h1

theorem zt_periodic (ρ u : κ → ℝ) (m : κ → ℤ) : zt δ ρ (fun i => u i + (m i : ℝ)) = zt δ ρ u := by
  unfold zt
  refine prod_congr rfl fun i _ => ?_
  have e : u i + (m i : ℝ) - ρ i = u i - ρ i + (m i : ℝ) := by ring
  rw [e, Int.fract_add_intCast]

end Product

/-! ### The truncated Fourier expansion -/

/-- The coefficient sum of the expansion. -/
def cutK (g : ℕ) (δ : ℝ) (d : ℕ) : ℝ := shellK g (ztA δ d) d 2

theorem cutK_nonneg (g : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) : 0 ≤ cutK g δ d := by
  have h : 0 ≤ (4 * ctA δ) ^ d := pow_nonneg (by linarith [one_le_ctA hδ hδ1]) d
  exact shellK_nonneg (mul_nonneg (mul_nonneg (by norm_num) h) h) _ _

/-- **The expansion of `(ζ^ρ)²` on the `ϑ`-torus**, `ϑ = θ_z / Q₀`, truncated at the frequency `Q₀ 2^{n₀}`. -/
theorem cut_exp {n : ℕ} {g : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {θz ϑ : Fin n → ℝ} {Q0 : ℕ}
    (hϑ : ∀ k, θz k = Q0 * ϑ k) (ρ : Fin n → ℝ) (n₀ : ℕ) :
    CutExp ϑ (fun y => zt δ ρ fun i => θz i * y) (Q0 * 2 ^ n₀) (2 * cutK g δ n) (2 * cutK g δ n / 2 ^ n₀) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hA0 : 0 ≤ ztA δ (Fintype.card (Fin n)) := by
    have h : 0 ≤ (4 * ctA δ) ^ Fintype.card (Fin n) := pow_nonneg (by linarith [one_le_ctA hδ hδ1]) _
    exact mul_nonneg (mul_nonneg (by norm_num) h) h
  obtain ⟨c, c1, _, c3⟩ := fourier_expansion (by omega : 1 ≤ g) hA0 (zt_sq_gev hg hδ hδ1 ρ) fun x m => by
    show ((zt δ ρ (fun i => x i + (m i : ℝ)) ^ 2 : ℝ) : ℂ) = ((zt δ ρ x ^ 2 : ℝ) : ℂ)
    rw [zt_periodic]
  have hK : 0 ≤ cutK g δ n := cutK_nonneg g hδ hδ1 n
  have c1' : ∀ N, ∑ v : PhaseShell (Fintype.card (Fin n) + 1) N, ‖c v.1‖ ≤ cutK g δ n / ((2 : ℝ) ^ N) ^ 2 := by
    intro N
    have e : shellK g (ztA δ (Fintype.card (Fin n))) (Fintype.card (Fin n)) 2 = cutK g δ n := by
      unfold cutK
      rw [hcard]
    have h := c1 2 N
    rw [e] at h
    exact h
  -- the frequencies on the `ϑ`-torus
  obtain ⟨pr, hpr⟩ : ∃ pr : (Fin (Fintype.card (Fin n) + 1) → ℤ) → Fin n → ℤ, ∀ ν j, pr ν j = Q0 * ν (emb j) :=
    ⟨_, fun _ _ => rfl⟩
  have hchar : ∀ ν y, ∏ j, ep ((ν (emb j) : ℝ) * (θz j * y)) = ep ((∑ k, (pr ν k : ℝ) * ϑ k) * y) := by
    intro ν y
    rw [ep_sum, sum_mul]
    refine congrArg ep (sum_congr rfl fun j _ => ?_)
    rw [hpr, hϑ, Int.cast_mul, Int.cast_natCast]
    ring
  refine ⟨?_, fun y => zt_abs ρ _, ?_⟩
  · -- measurability
    show Measurable fun y : ℝ => ∏ i, ct δ (Int.fract (θz i * y - ρ i))
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    exact ct_cont.measurable.comp (measurable_fract.comp ((measurable_const.mul measurable_id).sub_const (ρ i)))
  · refine ⟨(zbox (Fintype.card (Fin n) + 1) n₀).image pr,
      fun t => ∑ ν ∈ (zbox (Fintype.card (Fin n) + 1) n₀).filter (fun ν => pr ν = t), c ν, ?_, ?_, fun y => ?_⟩
    · intro t ht k
      obtain ⟨ν, hν, rfl⟩ := mem_image.1 ht
      have h1 := zbox_mem hν (emb k)
      have h2 : |ν (emb k)| ≤ 2 ^ n₀ := by exact_mod_cast h1
      rw [hpr, abs_mul, abs_of_nonneg (Int.natCast_nonneg Q0)]
      push_cast
      exact mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg Q0)
    · have h1 := trunc_series hK c1' n₀ (e := fun ν => ∏ j, ep ((ν (emb j) : ℝ) * (θz j * 0)))
        (fun ν => by rw [hchar, ep_norm]) (c3 fun j => θz j * 0)
      exact (merge_mass _ c pr).trans h1.1
    · have h1 := trunc_series hK c1' n₀ (e := fun ν => ∏ j, ep ((ν (emb j) : ℝ) * (θz j * y)))
        (fun ν => by rw [hchar, ep_norm]) (c3 fun j => θz j * y)
      have e1 : ∑ ν ∈ zbox (Fintype.card (Fin n) + 1) n₀, c ν * ∏ j, ep ((ν (emb j) : ℝ) * (θz j * y)) =
          ∑ t ∈ (zbox (Fintype.card (Fin n) + 1) n₀).image pr,
            (∑ ν ∈ (zbox (Fintype.card (Fin n) + 1) n₀).filter (fun ν => pr ν = t), c ν) *
              ep ((∑ k, (t k : ℝ) * ϑ k) * y) := by
        have e2 : ∑ ν ∈ zbox (Fintype.card (Fin n) + 1) n₀, c ν * ∏ j, ep ((ν (emb j) : ℝ) * (θz j * y)) =
            ∑ ν ∈ zbox (Fintype.card (Fin n) + 1) n₀, c ν * ep ((∑ k, (pr ν k : ℝ) * ϑ k) * y) :=
          sum_congr rfl fun ν _ => by rw [hchar ν y]
        rw [e2]
        exact merge _ c pr fun t => ep ((∑ k, (t k : ℝ) * ϑ k) * y)
      have h2 := h1.2
      rw [e1] at h2
      exact h2

/-! ### The gauge atom -/

section Gauge

variable {κ : Type*} [Fintype κ]

/-- `d_ρ(y) = ρ + {θ_z y - ρ}`. -/
def gaugeD (z : Tag κ) (ρ : κ → ℝ) (y : ℝ) : κ → ℝ := fun i => ρ i + Int.fract (z.θ i * y - ρ i)

/-- `p_ρ(y) = λ_z y² + (θ_z y)ᵀ C_z d_ρ(y)`. -/
def gaugeP (z : Tag κ) (ρ : κ → ℝ) (y : ℝ) : ℝ := z.lam * y ^ 2 + qf z.C (fun i => z.θ i * y) (gaugeD z ρ y)

/-- The atom `ζ^ρ(y) e(-c p_ρ(y))`. -/
def gaugeA (δ : ℝ) (c : ℚ) (z : Tag κ) (ρ : κ → ℝ) : Atom κ where
  lam := -(c * z.lam)
  β := 0
  θ := z.θ
  C := -(c • z.C)
  χ := fun x => ∏ i, ((ct δ (x i - ρ i) : ℝ) : ℂ)
  c := 1

theorem qf_gauge (c : ℚ) (C : Matrix κ κ ℚ) (x y : κ → ℝ) : qf (-(c • C)) x y = -((c : ℝ) * qf C x y) := by
  rw [qf_neg, qf_eq_bf, qf_eq_bf, bf_smul_mat]

/-- **The branch cutoff makes the conjugating factor a smooth quadratic chart.** -/
theorem gauge_eval (hδ : 0 < δ) (hδ1 : δ ≤ 1) (c : ℚ) (z : Tag κ) (ρ : κ → ℝ) (y : ℝ) :
    (gaugeA δ c z ρ).eval y = ((zt δ ρ fun i => z.θ i * y : ℝ) : ℂ) * ep (-((c : ℝ) * gaugeP z ρ y)) := by
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, ∀ i, u i = z.θ i * y := ⟨_, fun _ => rfl⟩
  have hu' : (fun i => z.θ i * y) = u := funext fun i => (hu i).symm
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : κ → ℤ, ∀ i, n₀ i = ⌊u i - ρ i⌋ := ⟨_, fun _ => rfl⟩
  have hv : (gaugeA δ c z ρ).hv y = u := hu'
  -- the active lattice point
  have hd : u - lat n₀ = gaugeD z ρ y := by
    funext i
    show u i - (n₀ i : ℝ) = ρ i + Int.fract (z.θ i * y - ρ i)
    rw [hn₀, ← hu, ← Int.self_sub_floor (u i - ρ i)]
    ring
  have hone : ∑' n, termU (gaugeA δ c z ρ).χ (gaugeA δ c z ρ).C u n =
      termU (gaugeA δ c z ρ).χ (gaugeA δ c z ρ).C u n₀ := by
    refine tsum_eq_single n₀ fun n hn => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have h0 : ct δ ((u - lat n) i - ρ i) = 0 := by
      show ct δ (u i - (n i : ℝ) - ρ i) = 0
      have f1 := Int.floor_le (u i - ρ i)
      have f2 := Int.lt_floor_add_one (u i - ρ i)
      rw [← hn₀] at f1 f2
      rcases lt_or_gt_of_ne hi with h | h
      · have h1 : (n i : ℝ) + 1 ≤ n₀ i := by exact_mod_cast h
        exact ct_right hδ (by linarith)
      · have h1 : (n₀ i : ℝ) + 1 ≤ n i := by exact_mod_cast h
        exact ct_left hδ (by linarith)
    have h5 : ∏ j, ((ct δ ((u - lat n) j - ρ j) : ℝ) : ℂ) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [h0, Complex.ofReal_zero])
    show (∏ j, ((ct δ ((u - lat n) j - ρ j) : ℝ) : ℂ)) * _ = 0
    rw [h5, zero_mul]
  have hχ : (gaugeA δ c z ρ).χ (gaugeD z ρ y) = ((zt δ ρ u : ℝ) : ℂ) := by
    show ∏ i, ((ct δ (ρ i + Int.fract (z.θ i * y - ρ i) - ρ i) : ℝ) : ℂ) = _
    unfold zt
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [hu, add_sub_cancel_left]
  have hq : qf (gaugeA δ c z ρ).C u (gaugeD z ρ y) = -((c : ℝ) * qf z.C u (gaugeD z ρ y)) := qf_gauge c z.C _ _
  unfold Atom.eval
  rw [hv, hone, hu']
  unfold termU
  rw [hd, hχ, hq]
  show (1 : ℂ) * ep (-((c : ℝ) * z.lam) * y ^ 2 + 0 * y) * _ = _
  have e : -((c : ℝ) * gaugeP z ρ y) = (-((c : ℝ) * z.lam) * y ^ 2 + 0 * y) + -((c : ℝ) * qf z.C u (gaugeD z ρ y)) := by
    unfold gaugeP
    rw [hu']
    ring
  rw [e, ep_add (-((c : ℝ) * z.lam) * y ^ 2 + 0 * y) (-((c : ℝ) * qf z.C u (gaugeD z ρ y))), one_mul]
  ring

/-- The complexity of the gauge atom. -/
theorem gauge_cx {g H : ℕ} (hg : 5 ≤ g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {c : ℚ} {z : Tag κ} {ρ : κ → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hH : 2 ≤ H) (hdim : (Fintype.card κ : ℝ) ≤ Real.log H)
    (hC : ∀ i j, BH H (c * z.C i j)) (hA : (4 * ctA δ) ^ Fintype.card κ ≤ H) : Cx g H (gaugeA δ c z ρ) where
  base := hH
  dim := hdim
  height := fun i j => bh_neg (hC i j)
  supp := by
    intro x hx i
    have h1 : ct δ (x i - ρ i) ≠ 0 := fun h0 => hx (prod_eq_zero (mem_univ i) (by rw [h0, Complex.ofReal_zero]))
    have h2 : δ < x i - ρ i := not_le.1 fun h => h1 (ct_left hδ h)
    have h3 : x i - ρ i < 1 - δ := not_le.1 fun h => h1 (ct_right hδ h)
    have h4 : (2 : ℝ) ≤ H := by exact_mod_cast hH
    obtain ⟨r1, r2⟩ := hρ i
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  gev := by
    have hA1 := one_le_ctA hδ hδ1
    have h1 : ∀ i ∈ (univ : Finset κ), Gev g (ctA δ) fun u : κ → ℝ => ((ct δ (u i - ρ i) : ℝ) : ℂ) := by
      intro i _
      have h2 := (ct_gev hg hδ hδ1).comp_affine (by omega) (by linarith) le_rfl (ContinuousLinearMap.id ℝ ℝ)
        ContinuousLinearMap.norm_id_le (-ρ i)
      rw [mul_one] at h2
      have e0 : (fun t : ℝ => ((ct δ ((ContinuousLinearMap.id ℝ ℝ) t + -ρ i) : ℝ) : ℂ)) =
          fun t => ((ct δ (t - ρ i) : ℝ) : ℂ) := by
        funext t
        show ((ct δ (t + -ρ i) : ℝ) : ℂ) = ((ct δ (t - ρ i) : ℝ) : ℂ)
        rw [← sub_eq_add_neg]
      have h2' : Gev g (ctA δ) fun t : ℝ => ((ct δ (t - ρ i) : ℝ) : ℂ) := by
        rw [← e0]
        exact h2
      exact coord_gev (by omega) (by linarith) h2' i
    have h3 := Gev.prod (by omega : 1 ≤ g) hA1 univ h1
    rw [card_univ] at h3
    exact h3.mono (pow_nonneg (by linarith) _) hA
  unit := norm_one

end Gauge

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 8.1 (pp. 65-66): the bounded pointwise lift

* `structure PtOp T C`, `ptL` — a measurable field `T x` of linear maps `ℂ^{1+d} → ℂ^{1+d'}` with norm at most `C` as an
  operator on `L²` of the root; `ptL_ae`, `ptL_norm`, `ptL_comm` — it is pointwise, bounded and cell-local;
* `structure LData` — the data of the explicit lift of p. 65: the cutoff `ζ^ρ`, the modes `m` with their primaries `own m`,
  the intervals `E m` of their first matches, the coefficients `a_{Φ,m}` and the private weights;
* `qer` — the error `q_Φ = ∑ₘ a_{Φ,m} (ψₘ)_phys - (ζ^ρ)² φ_Φ` of the expansion;
* `lf` — the lift at a point; **`lf_le`** — its norm is at most `2`; **`lf_syn`** — it maps `∑ β_Φ Φ` to
  `∑ β_Φ a_{Φ,m} ψₘ`;
* `RG`, **`lift_cell`** — the operator `R_{l,G}` and the synthesis identity on a cell.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero
open scoped Classical

noncomputable section

variable {d d' : ℕ} {l w : ℝ}

/-! ### Pointwise operators -/

/-- A field of linear maps, bounded by `C` and measurable. -/
structure PtOp (T : ℝ → ColumnValue d → ColumnValue d') (C : ℝ) : Prop where
  add : ∀ x u v, T x (u + v) = T x u + T x v
  smul : ∀ x (c : ℂ) v, T x (c • v) = c • T x v
  bd : ∀ x v, ‖T x v‖ ≤ C * ‖v‖
  meas : ∀ {μ : Measure ℝ} {F : ℝ → ColumnValue d}, AEStronglyMeasurable F μ →
    AEStronglyMeasurable (fun x => T x (F x)) μ

variable {T : ℝ → ColumnValue d → ColumnValue d'} {C : ℝ}

theorem PtOp.mem (H : PtOp T C) (F : LV d l w) :
    MemLp (fun x => T x (F x)) 2 ((volume : Measure ℝ).restrict (Ro l w)) :=
  (Lp.memLp F).of_le_mul (H.meas (Lp.aestronglyMeasurable F)) (ae_of_all _ fun x => H.bd x (F x))

/-- The operator as a linear map. -/
def ptLin (l w : ℝ) (H : PtOp T C) : LV d l w →ₗ[ℂ] LV d' l w where
  toFun F := (H.mem F).toLp fun x => T x (F x)
  map_add' F G := by
    refine Lp.ext ?_
    filter_upwards [(H.mem (F + G)).coeFn_toLp, (H.mem F).coeFn_toLp, (H.mem G).coeFn_toLp, Lp.coeFn_add F G,
      Lp.coeFn_add ((H.mem F).toLp fun x => T x (F x)) ((H.mem G).toLp fun x => T x (G x))] with x a1 a2 a3 a4 a5
    rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply, H.add]
  map_smul' c F := by
    refine Lp.ext ?_
    filter_upwards [(H.mem (c • F)).coeFn_toLp, (H.mem F).coeFn_toLp, Lp.coeFn_smul c F,
      Lp.coeFn_smul c ((H.mem F).toLp fun x => T x (F x))] with x a1 a2 a3 a4
    rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply, H.smul]

theorem ptLin_ae (H : PtOp T C) (F : LV d l w) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ptLin l w H F x = T x (F x) := (H.mem F).coeFn_toLp

theorem ptLin_norm (H : PtOp T C) (F : LV d l w) : ‖ptLin l w H F‖ ≤ C * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ptLin_ae H F] with x hx
  rw [hx]
  exact H.bd x (F x)

/-- **A pointwise operator on `L²`.** -/
def ptL (l w : ℝ) (H : PtOp T C) : LV d l w →L[ℂ] LV d' l w := (ptLin l w H).mkContinuous C (ptLin_norm H)

theorem ptL_ae (H : PtOp T C) (F : LV d l w) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ptL l w H F x = T x (F x) := ptLin_ae H F

theorem ptL_norm (H : PtOp T C) (F : LV d l w) : ‖ptL l w H F‖ ≤ C * ‖F‖ := ptLin_norm H F

theorem PtOp.zero (H : PtOp T C) (x : ℝ) : T x 0 = 0 := by
  have h := H.smul x 0 0
  rwa [zero_smul, zero_smul] at h

/-- **It commutes with all restrictions.** -/
theorem ptL_comm (H : PtOp T C) {E : Set ℝ} (hE : MeasurableSet E) (F : LV d l w) :
    ptL l w H (RR hE F) = RR hE (ptL l w H F) := by
  refine Lp.ext ?_
  filter_upwards [ptL_ae H (RR hE F), RR_ae hE F, RR_ae hE (ptL l w H F), ptL_ae H F] with x a1 a2 a3 a4
  rw [a1, a2, a3]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a4]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, H.zero]

/-- Measurability of a vector-valued function from its coordinates. -/
theorem vec_meas {μ : Measure ℝ} {f : ℝ → ColumnValue d'} (h : ∀ j, AEMeasurable (fun x => f x j) μ) :
    AEStronglyMeasurable f μ := by
  have h1 : AEMeasurable (fun x => fun j => f x j) μ := AEMeasurable.of_eval h
  have h2 : Measurable (WithLp.toLp 2 : (Fin (d' + 1) → ℂ) → ColumnValue d') := (PiLp.continuous_toLp 2 _).measurable
  have h3 : AEMeasurable (fun x => (WithLp.toLp 2 fun j => f x j : ColumnValue d')) μ := h2.comp_aemeasurable h1
  exact h3.aestronglyMeasurable

theorem coord_meas {μ : Measure ℝ} {F : ℝ → ColumnValue d} (hF : AEStronglyMeasurable F μ) (j : Fin (d + 1)) :
    AEMeasurable (fun x => F x j) μ :=
  ((prj d j).continuous.comp_aestronglyMeasurable hF).aemeasurable

/-! ### The data of the lift -/

/-- **The data of the lift of one group and role.**  `Mt Φ` is the set on which the primary `Φ` is matched, `E m` the
interval of the first match of the mode `m`. -/
structure LData (d d' : ℕ) (φΦ : ℝ → Fin d → ℂ) (φ' : ℝ → Fin d' → ℂ) (αΦ : Fin d → ℝ) (α' : Fin d' → ℝ) where
  ζ : ℝ → ℝ
  own : Fin d' → Fin d
  am : Fin d' → ℂ
  E : Fin d' → Set ℝ
  Mt : Fin d → Set ℝ
  ζm : Measurable ζ
  ζ1 : ∀ x, |ζ x| ≤ 1
  Em : ∀ m, MeasurableSet (E m)
  Mm : ∀ i, MeasurableSet (Mt i)
  φm : ∀ i, Measurable fun x => φΦ x i
  φm' : ∀ m, Measurable fun x => φ' x m
  /-- a mode is active only where its primary is matched -/
  sub : ∀ m, E m ⊆ Mt (own m)
  αpos : ∀ i, 0 < αΦ i

variable {φΦ : ℝ → Fin d → ℂ} {φ' : ℝ → Fin d' → ℂ} {αΦ : Fin d → ℝ} {α' : Fin d' → ℝ}
  (𝔏 : LData d d' φΦ φ' αΦ α')

/-- The active modes of a primary at a point. -/
def LData.act (x : ℝ) (i : Fin d) : Finset (Fin d') := univ.filter fun m => 𝔏.own m = i ∧ x ∈ 𝔏.E m

/-- **The error of the expansion** `q_Φ`. -/
def LData.qer (x : ℝ) (i : Fin d) : ℂ := ∑ m ∈ 𝔏.act x i, 𝔏.am m * φ' x m - ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * φΦ x i

/-- The physical part of the lift. -/
def LData.phy (x : ℝ) (v : ColumnValue d) : ℂ :=
  ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * v 0 + ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ)

/-- The mode coordinate of the lift. -/
def LData.mco (x : ℝ) (v : ColumnValue d) (m : Fin d') : ℂ :=
  (𝔏.E m).indicator (fun _ => (α' m : ℂ) * 𝔏.am m) x * ((αΦ (𝔏.own m) : ℂ)⁻¹ * v (𝔏.own m).succ)

/-- **The lift at a point.** -/
def LData.lf (x : ℝ) (v : ColumnValue d) : ColumnValue d' :=
  WithLp.toLp 2 (Fin.cases (𝔏.phy x v) fun m => 𝔏.mco x v m)

variable {𝔏}

theorem lf_zero (x : ℝ) (v : ColumnValue d) : 𝔏.lf x v 0 = 𝔏.phy x v := rfl

theorem lf_succ (x : ℝ) (v : ColumnValue d) (m : Fin d') : 𝔏.lf x v m.succ = 𝔏.mco x v m := rfl

theorem vext {u v : ColumnValue d'} (h0 : u 0 = v 0) (h1 : ∀ m : Fin d', u m.succ = v m.succ) : u = v := by
  ext j
  refine Fin.cases ?_ (fun m => ?_) j
  · exact h0
  · exact h1 m

theorem lf_add (x : ℝ) (u v : ColumnValue d) : 𝔏.lf x (u + v) = 𝔏.lf x u + 𝔏.lf x v := by
  refine vext ?_ fun m => ?_
  · show 𝔏.phy x (u + v) = 𝔏.phy x u + 𝔏.phy x v
    unfold LData.phy
    have h : ∀ i : Fin d, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * (u + v) i.succ) =
        (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * u i.succ) +
          (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ) := by
      intro i
      show _ * (_ * (u i.succ + v i.succ)) = _
      ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
    show ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * (u 0 + v 0) + _ = _
    ring
  · show 𝔏.mco x (u + v) m = 𝔏.mco x u m + 𝔏.mco x v m
    unfold LData.mco
    show _ * (_ * (u (𝔏.own m).succ + v (𝔏.own m).succ)) = _
    ring

theorem lf_smul (x : ℝ) (c : ℂ) (v : ColumnValue d) : 𝔏.lf x (c • v) = c • 𝔏.lf x v := by
  refine vext ?_ fun m => ?_
  · show 𝔏.phy x (c • v) = c * 𝔏.phy x v
    unfold LData.phy
    have h : ∀ i : Fin d, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * (c • v) i.succ) =
        c * ((𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ)) := by
      intro i
      show _ * (_ * (c * v i.succ)) = _
      ring
    rw [sum_congr rfl fun i _ => h i, ← mul_sum]
    show ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * (c * v 0) + _ = _
    ring
  · show 𝔏.mco x (c • v) m = c * 𝔏.mco x v m
    unfold LData.mco
    show _ * (_ * (c * v (𝔏.own m).succ)) = _
    ring

/-! ### The norm of the lift -/

/-- The parameter inequalities for the bound: `q_Φ` is at most `δc` on the matched set, at most `Dm` primaries are matched
at a point, the inverse weights are at most `W`, and the mode weights are small against the coefficients. -/
structure LBound (𝔏 : LData d d' φΦ φ' αΦ α') (δc Dm W : ℝ) : Prop where
  err : ∀ x i, x ∈ 𝔏.Mt i → ‖𝔏.qer x i‖ ≤ δc
  cnt : ∀ x, ((univ.filter fun i => x ∈ 𝔏.Mt i).card : ℝ) ≤ Dm
  wt : ∀ i, 1 ≤ W * αΦ i ^ 2
  δ0 : 0 ≤ δc
  small : δc ^ 2 * W * Dm ≤ 1
  modes : ∀ x i, ∑ m ∈ 𝔏.act x i, (|α' m| * ‖𝔏.am m‖ / αΦ i) ^ 2 ≤ 1

theorem nsq (v : ColumnValue d) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ∑ i : Fin d, ‖v i.succ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The correction of the physical part. -/
theorem phy_le {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (x : ℝ) (v : ColumnValue d) :
    ‖𝔏.phy x v‖ ^ 2 ≤ 2 * ‖v 0‖ ^ 2 + 2 * ∑ i : Fin d, ‖v i.succ‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d), S = univ.filter fun i => x ∈ 𝔏.Mt i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ) := ⟨_, rfl⟩
  have h1 : ‖Q‖ ≤ ∑ i ∈ S, δc * ((αΦ i)⁻¹ * ‖v i.succ‖) := by
    rw [hQ, hS, sum_filter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hx : x ∈ 𝔏.Mt i
    · rw [if_pos hx, Set.indicator_of_mem hx, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (𝔏.αpos i).le]
      exact mul_le_mul_of_nonneg_right (H.err x i hx)
        (mul_nonneg (inv_nonneg.2 (𝔏.αpos i).le) (norm_nonneg _))
    · rw [if_neg hx, Set.indicator_of_notMem hx, zero_mul, norm_zero]
  have hinv : ∀ i, (αΦ i)⁻¹ ^ 2 ≤ W := by
    intro i
    have hp : 0 < αΦ i ^ 2 := pow_pos (𝔏.αpos i) 2
    rw [inv_pow, inv_le_iff_one_le_mul₀ hp]
    exact H.wt i
  have h2 : (∑ i ∈ S, δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 := by
    have hv : 0 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hc : (S.card : ℝ) ≤ Dm := by
      rw [hS]
      exact H.cnt x
    calc (∑ i ∈ S, δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2
        ≤ S.card * ∑ i ∈ S, (δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ S.card * ∑ i ∈ S, δc ^ 2 * W * ‖v i.succ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          calc (δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2 = δc ^ 2 * (αΦ i)⁻¹ ^ 2 * ‖v i.succ‖ ^ 2 := by ring
            _ ≤ δc ^ 2 * W * ‖v i.succ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinv i) (sq_nonneg _)) (sq_nonneg _)
      _ = δc ^ 2 * W * S.card * ∑ i ∈ S, ‖v i.succ‖ ^ 2 := by
          rw [← mul_sum]
          ring
      _ ≤ 1 * ∑ i : Fin d, ‖v i.succ‖ ^ 2 := by
          refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _)
            (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          by_cases hd : Nonempty (Fin d)
          · obtain ⟨i⟩ := hd
            have hW : 0 ≤ W := (sq_nonneg _).trans (hinv i)
            exact (mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) hW)).trans H.small
          · have h0 : S = ∅ := by
              rw [hS]
              exact filter_eq_empty_iff.2 fun i => absurd ⟨i⟩ hd
            rw [h0, card_empty, Nat.cast_zero, mul_zero]
            exact zero_le_one
      _ = ∑ i : Fin d, ‖v i.succ‖ ^ 2 := one_mul _
  have h3 : ‖((𝔏.ζ x ^ 2 : ℝ) : ℂ) * v 0‖ ≤ ‖v 0‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (𝔏.ζ1 x))
  have h4 : ‖𝔏.phy x v‖ ≤ ‖v 0‖ + ‖Q‖ := by
    have e : 𝔏.phy x v = ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * v 0 + Q := by
      rw [hQ]
      rfl
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h3 le_rfl)
  have h5 : ‖Q‖ ^ 2 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖v 0‖ - ‖Q‖)]

/-- The mode coordinates. -/
theorem mco_le {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (x : ℝ) (v : ColumnValue d) :
    ∑ m, ‖𝔏.mco x v m‖ ^ 2 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 := by
  have h1 : ∀ m, ‖𝔏.mco x v m‖ ^ 2 = if x ∈ 𝔏.E m then
      (|α' m| * ‖𝔏.am m‖ / αΦ (𝔏.own m)) ^ 2 * ‖v (𝔏.own m).succ‖ ^ 2 else 0 := by
    intro m
    unfold LData.mco
    by_cases hx : x ∈ 𝔏.E m
    · rw [if_pos hx, Set.indicator_of_mem hx, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (𝔏.αpos _).le, Real.norm_eq_abs, div_eq_mul_inv]
      ring
    · rw [if_neg hx, Set.indicator_of_notMem hx, zero_mul, norm_zero, zero_pow two_ne_zero]
  rw [sum_congr rfl fun m _ => h1 m, ← sum_filter]
  have h2 : ∑ m ∈ univ.filter (fun m => x ∈ 𝔏.E m),
      (|α' m| * ‖𝔏.am m‖ / αΦ (𝔏.own m)) ^ 2 * ‖v (𝔏.own m).succ‖ ^ 2 =
        ∑ i, ∑ m ∈ (univ.filter fun m => x ∈ 𝔏.E m).filter (fun m => 𝔏.own m = i),
          (|α' m| * ‖𝔏.am m‖ / αΦ (𝔏.own m)) ^ 2 * ‖v (𝔏.own m).succ‖ ^ 2 :=
    (sum_fiberwise_of_maps_to (fun m _ => mem_univ (𝔏.own m)) _).symm
  rw [h2]
  refine sum_le_sum fun i _ => ?_
  have h3 : ∑ m ∈ (univ.filter fun m => x ∈ 𝔏.E m).filter (fun m => 𝔏.own m = i),
      (|α' m| * ‖𝔏.am m‖ / αΦ (𝔏.own m)) ^ 2 * ‖v (𝔏.own m).succ‖ ^ 2 =
        (∑ m ∈ 𝔏.act x i, (|α' m| * ‖𝔏.am m‖ / αΦ i) ^ 2) * ‖v i.succ‖ ^ 2 := by
    rw [sum_mul]
    have e : (univ.filter fun m => x ∈ 𝔏.E m).filter (fun m => 𝔏.own m = i) = 𝔏.act x i := by
      ext m
      unfold LData.act
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h => ⟨mem_univ m, h.2, h.1.2⟩, fun h => ⟨⟨mem_univ m, h.2.2⟩, h.2.1⟩⟩
    rw [e]
    refine sum_congr rfl fun m hm => ?_
    have h4 : 𝔏.own m = i := (mem_filter.1 hm).2.1
    rw [h4]
  rw [h3]
  exact mul_le_of_le_one_left (sq_nonneg _) (H.modes x i)

/-- **The lift has norm at most `2`.** -/
theorem lf_le {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (x : ℝ) (v : ColumnValue d) : ‖𝔏.lf x v‖ ≤ 2 * ‖v‖ := by
  have h1 : ‖𝔏.lf x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have e1 : ‖𝔏.lf x v‖ ^ 2 = ‖𝔏.phy x v‖ ^ 2 + ∑ m, ‖𝔏.mco x v m‖ ^ 2 := nsq (𝔏.lf x v)
    rw [e1, mul_pow, nsq v]
    have h2 := phy_le H x v
    have h3 := mco_le H x v
    have h4 : 0 ≤ ‖v 0‖ ^ 2 := sq_nonneg _
    have h5 : 0 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  exact le_of_sq_le_sq h1 (mul_nonneg zero_le_two (norm_nonneg _))

/-! ### The operator `R_{l,G}` -/

theorem qer_meas (i : Fin d) : Measurable fun x => (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x := by
  refine Measurable.indicator ?_ (𝔏.Mm i)
  have e : (fun x => 𝔏.qer x i) = fun x => ∑ m ∈ univ.filter (fun m => 𝔏.own m = i),
      (𝔏.E m).indicator (fun x => 𝔏.am m * φ' x m) x - ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * φΦ x i := by
    funext x
    unfold LData.qer LData.act
    refine congrArg (fun y => y - ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * φΦ x i) ?_
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hx : x ∈ 𝔏.E m
    · rw [if_pos hx, Set.indicator_of_mem hx]
    · rw [if_neg hx, Set.indicator_of_notMem hx]
  rw [e]
  refine Measurable.sub (Finset.measurable_fun_sum _ fun m _ => ?_)
    ((Complex.measurable_ofReal.comp (𝔏.ζm.pow_const 2)).mul (𝔏.φm i))
  exact (measurable_const.mul (𝔏.φm' m)).indicator (𝔏.Em m)

/-- **The lift is a pointwise operator of norm at most `2`.** -/
theorem lf_op {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) : PtOp 𝔏.lf 2 where
  add := lf_add
  smul := lf_smul
  bd := lf_le H
  meas := by
    intro μ F hF
    refine vec_meas fun j => ?_
    refine Fin.cases ?_ (fun m => ?_) j
    · show AEMeasurable (fun x => ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * F x 0 +
        ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * F x i.succ)) μ
      refine AEMeasurable.add ?_ (Finset.aemeasurable_fun_sum _ fun i _ => ?_)
      · exact (Complex.measurable_ofReal.comp (𝔏.ζm.pow_const 2)).aemeasurable.mul (coord_meas hF 0)
      · exact (qer_meas i).aemeasurable.mul (aemeasurable_const.mul (coord_meas hF i.succ))
    · show AEMeasurable (fun x => (𝔏.E m).indicator (fun _ => (α' m : ℂ) * 𝔏.am m) x *
        ((αΦ (𝔏.own m) : ℂ)⁻¹ * F x (𝔏.own m).succ)) μ
      exact (measurable_const.indicator (𝔏.Em m)).aemeasurable.mul
        (aemeasurable_const.mul (coord_meas hF (𝔏.own m).succ))

/-- **The operator `R_{l,G}`.** -/
def RG (l w : ℝ) {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) : LV d l w →L[ℂ] LV d' l w := ptL l w (lf_op H)

/-! ### The synthesis identity -/

/-- The coordinates of a combination of private columns. -/
theorem col_coords (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (β : Fin d → ℂ) (x : ℝ) :
    (∑ i, β i • privateColumn φ α i x) 0 = ∑ i, β i * φ x i ∧
      ∀ j : Fin d, (∑ i, β i • privateColumn φ α i x) j.succ = (α j : ℂ) * β j := by
  have h : ∀ j, (∑ i, β i • privateColumn φ α i x) j = privateColumnsSynthesis (φ x) α β j :=
    fun j => congrFun (private_synthesis_coords φ α β x) j
  exact ⟨h 0, fun j => h j.succ⟩

/-- **The lift maps a ball output to the corresponding mode sum.**  All primaries with nonzero coefficient are matched. -/
theorem lf_syn (x : ℝ) {β : Fin d → ℂ} (hβ : ∀ i, β i ≠ 0 → x ∈ 𝔏.Mt i) :
    𝔏.lf x (∑ i, β i • privateColumn φΦ αΦ i x) =
      ∑ m, (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) • privateColumn φ' α' m x := by
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i, β i • privateColumn φΦ αΦ i x := ⟨_, rfl⟩
  obtain ⟨c1, c2⟩ := col_coords φΦ αΦ β x
  have g1 : (∑ m, (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) • privateColumn φ' α' m x) 0 =
      ∑ m, (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) * φ' x m :=
    (col_coords φ' α' (fun m => if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) x).1
  have g2 : ∀ j : Fin d', (∑ m, (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) • privateColumn φ' α' m x) j.succ =
      (α' j : ℂ) * (if x ∈ 𝔏.E j then β (𝔏.own j) * 𝔏.am j else 0) :=
    (col_coords φ' α' (fun m => if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) x).2
  rw [← hv] at c1 c2 ⊢
  have hα : ∀ i, (αΦ i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (𝔏.αpos i).ne'
  have hcan : ∀ i, (αΦ i : ℂ)⁻¹ * v i.succ = β i := fun i => by
    rw [c2, ← mul_assoc, inv_mul_cancel₀ (hα i), one_mul]
  refine vext ?_ fun m => ?_
  · rw [g1, lf_zero]
    unfold LData.phy
    have h0 : ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ) =
        ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * β i := sum_congr rfl fun i _ => by rw [hcan i]
    rw [c1, h0, mul_sum, ← sum_add_distrib]
    -- one primary
    have h1 : ∀ i, ((𝔏.ζ x ^ 2 : ℝ) : ℂ) * (β i * φΦ x i) + (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * β i =
        ∑ m ∈ univ.filter (fun m => 𝔏.own m = i), (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) * φ' x m := by
      intro i
      have h2 : ∑ m ∈ univ.filter (fun m => 𝔏.own m = i),
          (if x ∈ 𝔏.E m then β (𝔏.own m) * 𝔏.am m else 0) * φ' x m =
            β i * ∑ m ∈ 𝔏.act x i, 𝔏.am m * φ' x m := by
        unfold LData.act
        rw [← filter_filter, sum_filter (fun m => x ∈ 𝔏.E m), mul_sum]
        refine sum_congr rfl fun m hm => ?_
        have h3 : 𝔏.own m = i := (mem_filter.1 hm).2
        by_cases hx : x ∈ 𝔏.E m
        · rw [if_pos hx, if_pos hx, h3, mul_assoc]
        · rw [if_neg hx, if_neg hx, zero_mul, mul_zero]
      rw [h2]
      by_cases h0 : β i = 0
      · rw [h0, zero_mul, zero_mul, mul_zero, mul_zero, add_zero]
      · rw [Set.indicator_of_mem (hβ i h0)]
        unfold LData.qer
        ring
    rw [sum_congr rfl fun i _ => h1 i]
    exact sum_fiberwise_of_maps_to (fun m _ => mem_univ (𝔏.own m)) _
  · rw [g2, lf_succ]
    unfold LData.mco
    rw [hcan]
    by_cases hx : x ∈ 𝔏.E m
    · rw [Set.indicator_of_mem hx, if_pos hx]
      ring
    · rw [Set.indicator_of_notMem hx, if_neg hx, zero_mul, mul_zero]

/-- **The synthesis identity on a cell**: on the cell `c` of depth `h` the output `F` is `∑ β_Φ Φ` over primaries matched
on the cell; the lift is the mode sum `∑ β_Φ a_{Φ,m} ψₘ` over the modes `L` active on the cell. -/
theorem lift_cell {birthΦ : Fin d → Set ℝ} {birth' : Fin d' → Set ℝ}
    {hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))}
    {hΨ : ∀ i, MemLp (birthColumn birth' φ' α' i) 2 ((volume : Measure ℝ).restrict (Ro l w))} {δc Dm W : ℝ}
    (H : LBound 𝔏 δc Dm W) {h : ℕ} {c : ℤ} {M : Finset (Fin d)} {L : Finset (Fin d')}
    (hbΦ : Born l w birthΦ h c M) (hbΨ : Born l w birth' h c L)
    (hM : ∀ i ∈ M, ∀ x ∈ Ro l w, gi l w h x = c → x ∈ 𝔏.Mt i)
    (hL : ∀ m, ∀ x ∈ Ro l w, gi l w h x = c → (x ∈ 𝔏.E m ↔ m ∈ L)) {β : Fin d → ℂ} {F : LV d l w}
    (hF : RR (cS_meas l w h c) F = cu hΦ h c M β) (hβ : ∀ i, i ∉ M → β i = 0) :
    RR (cS_meas l w h c) (RG l w H F) = cu hΨ h c L fun m => β (𝔏.own m) * 𝔏.am m := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have e1 : RR (cS_meas l w h c) (RG l w H F) = RG l w H (cu hΦ h c M β) := by
    rw [← hF]
    exact (ptL_comm (lf_op H) (cS_meas l w h c) F).symm
  rw [e1]
  refine Lp.ext ?_
  filter_upwards [ptL_ae (lf_op H) (cu hΦ h c M β), cu_ae (hΦ := hΦ) hbΦ β,
    cu_ae (hΦ := hΨ) hbΨ fun m => β (𝔏.own m) * 𝔏.am m, ae_restrict_mem hI] with x a1 a2 a3 a4
  have a1' : RG l w H (cu hΦ h c M β) x = 𝔏.lf x (cu hΦ h c M β x) := a1
  rw [a1', a2, a3]
  by_cases hx : x ∈ cS l w h c
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have h1 : ∑ i, (if i ∈ M then β i else 0) • privateColumn φΦ αΦ i x =
        ∑ i, β i • privateColumn φΦ αΦ i x := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ M
      · rw [if_pos hi]
      · rw [if_neg hi, hβ i hi]
    rw [h1, lf_syn x fun i hi => hM i (by_contra fun h2 => hi (hβ i h2)) x a4 hx]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ L
    · rw [if_pos hm, if_pos ((hL m x a4 hx).2 hm)]
    · rw [if_neg hm, if_neg fun h2 => hm ((hL m x a4 hx).1 h2)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, (lf_op H).zero]

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift

* **`lemma_8_1`** — at a first match `[y₀, y₀ + r]` the function `ζ^ρ φ_Φ e(-c_l p_ρ)` is, up to `ε`, a sum of at most
  `((2X+1)X)^d` modes `a_m e(Λ y² + γ_m y)` with one quadratic coefficient, `|Λ| r² ≤ T` and `∑ |a_m| ≤ X`; all budgets are
  quasipolynomial in the main budget and `1/ε`;
* **`freq_diff`** — equation (21): the differences `γ_m - γ_m'` are rational combinations of `(θ_v, ϑ)` of bounded height;
* `mode_err` — for the augmented atoms (20), `∑ₘ a_m (ψ_m)_phys - (ζ^ρ)² φ_Φ` is at most `ε`: this is the hypothesis on
  `q_Φ` in the lift;
* `slope_slow` — on a cell `2^{2K}` times shorter than the first match the slopes satisfy the hypothesis of Lemma 8.7;
* `wo_cell`, `zfr_cell` — an averaged ball output has constant coefficients on every smaller cell;
* **`frozen_lift`** — the lifted frozen output is the mode sum with coefficients `β_Φ a_{Φ,m}` on every such cell: this is
  the hypothesis of Proposition 8.9.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory Matrix
open MeanZero Side
open TagPath (Close Tag)
open Cramer (BH)
open Chart Weyl
open Quasi (qp)
open scoped Classical Real

noncomputable section

/-! ### The expansion -/

/-- The joint horizontal vector `(θ_v, θ_z)`. -/
def jth {ι κ : Type*} (v : Tag ι) (z : Tag κ) : ι ⊕ κ → ℝ := Sum.elim v.θ z.θ

/-- **Lemma 8.1, the expansion at a first match.**  The primary `a` has the curvature `c` times the tag `v`; the group has
the primary center `z`, and `v`, `z` satisfy the endpoint version (2) on the interval of length `r`. -/
theorem lemma_8_1 {g : ℕ} (hg : 5 ≤ g) (c₁ : ℕ) : ∃ K : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {a : Atom ι}
    {v : Tag ι} {z : Tag κ} {c : ℚ} {H H₀ T : ℕ} {r δ ε y : ℝ} {ρ : κ → ℝ},
    -- the main atom
    Cx g H a → a.lam = c * v.lam → a.C = c • v.C → a.θ = v.θ →
    -- the gauge and the branch cutoff
    0 < δ → δ ≤ 1 → (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → (Fintype.card κ : ℝ) ≤ Real.log H → (∀ i j, BH H (c * z.C i j)) →
    (4 * ctA δ) ^ Fintype.card κ ≤ H →
    -- the joint difference data (2)
    0 < r → Close r v z H₀ → H₀ ≤ T → |(c : ℝ)| * H₀ ≤ T → 1 ≤ T →
    -- the budgets
    (T : ℝ) ≤ qp c₁ y → 0 < ε → 0 ≤ y →
    Real.log (transH (Fintype.card (ι ⊕ κ)) ((4 * H * H) ^ Fintype.card ((ι ⊕ κ) × (ι ⊕ κ))) (4 * H * H)) ≤ y →
    1 / ε ≤ qp c₁ y → ∀ {X : ℕ}, qp K y ≤ X → ∀ y₀ : ℝ,
    ∃ (S : Finset (ι ⊕ κ → ℚ)) (am : (ι ⊕ κ → ℚ) → ℂ) (Λ Γ : ℝ), (∀ σ ∈ S, ∀ i, BH X (σ i)) ∧
      S.card ≤ ((2 * X + 1) * X) ^ Fintype.card (ι ⊕ κ) ∧ ∑ σ ∈ S, ‖am σ‖ ≤ X ∧ |Λ| * r ^ 2 ≤ T ∧
      ∀ x, y₀ ≤ x → x ≤ y₀ + r →
        ‖((zt δ ρ fun i => z.θ i * x : ℝ) : ℂ) * a.eval x * ep (-((c : ℝ) * gaugeP z ρ x)) -
          ∑ σ ∈ S, am σ * ep (Λ * x ^ 2 + (Γ + ∑ i, (σ i : ℝ) * jth v z i) * x)‖ ≤ ε := by
  obtain ⟨K, hK⟩ := first_expand hg c₁
  refine ⟨K, ?_⟩
  intro ι κ _ _ a v z c H H₀ T r δ ε y ρ ha a1 a2 a3 hδ hδ1 hρ hdim hC hA hr hcl hHT hcT hT1 hTq hε hy hlog hεq X hX y₀
  have hb : Cx g H (gaugeA δ c z ρ) := gauge_cx hg hδ hδ1 hρ ha.base hdim hC hA
  have hP : Cx g (4 * H * H) (a.mul (gaugeA δ c z ρ)) := ha.mul (by omega) hb
  have hsp := split_joint (a := a) (b := gaugeA δ c z ρ) hcl c hHT hcT a1 a2 a3 rfl rfl rfl
  obtain ⟨S, am, Λ, Γ, s1, s2, s3, s4, s5⟩ := hK hP hr hsp hT1 hTq hε hy hlog hεq hX y₀
  refine ⟨S, am, Λ, Γ, s1, s2, s3, s4, fun x hx1 hx2 => ?_⟩
  have h1 := s5 x hx1 hx2
  have e1 : (a.mul (gaugeA δ c z ρ)).eval x =
      ((zt δ ρ fun i => z.θ i * x : ℝ) : ℂ) * a.eval x * ep (-((c : ℝ) * gaugeP z ρ x)) := by
    rw [← eval_mul a (gaugeA δ c z ρ) ha.supp hb.supp x, gauge_eval hδ hδ1 c z ρ x]
    ring
  have e2 : ∀ i, (a.mul (gaugeA δ c z ρ)).θ i = jth v z i := by
    intro i
    rcases i with i | i
    · show a.θ i = v.θ i
      rw [a3]
    · rfl
  have e3 : ∑ σ ∈ S, am σ * ep (Λ * x ^ 2 + (Γ + ∑ i, (σ i : ℝ) * (a.mul (gaugeA δ c z ρ)).θ i) * x) =
      ∑ σ ∈ S, am σ * ep (Λ * x ^ 2 + (Γ + ∑ i, (σ i : ℝ) * jth v z i) * x) := by
    refine sum_congr rfl fun σ _ => ?_
    have e4 : ∑ i, (σ i : ℝ) * (a.mul (gaugeA δ c z ρ)).θ i = ∑ i, (σ i : ℝ) * jth v z i :=
      sum_congr rfl fun i _ => by rw [e2 i]
    rw [e4]
  rw [e1, e3] at h1
  exact h1

/-! ### Equation (21) -/

/-- **Equation (21)**: with `θ_z = Q₀ ϑ`, the difference of two frequencies of one primary is a rational combination of
`(θ_v, ϑ)` of bounded height. -/
theorem freq_diff {ι κ : Type*} [Fintype ι] [Fintype κ] {v : Tag ι} {z : Tag κ} {ϑ : κ → ℝ} {Q0 : ℕ} (hQ : 1 ≤ Q0)
    (hϑ : ∀ k, z.θ k = Q0 * ϑ k) {X : ℕ} {σ σ' : ι ⊕ κ → ℚ} (h : ∀ i, BH X (σ i)) (h' : ∀ i, BH X (σ' i)) (Γ : ℝ) :
    ∃ b : ι ⊕ κ → ℚ, (∀ i, BH (Q0 * (2 * X ^ 2)) (b i)) ∧
      (Γ + ∑ i, (σ i : ℝ) * jth v z i) - (Γ + ∑ i, (σ' i : ℝ) * jth v z i) =
        ∑ i, (b i : ℝ) * Sum.elim v.θ ϑ i := by
  have hd : ∀ i, BH (2 * X ^ 2) (σ i - σ' i) := fun i => SquareFunction.BH_sub (h i) (h' i)
  have hQ' : BH Q0 (Q0 : ℚ) := ⟨(Q0 : ℤ), 1, one_pos, hQ, by rw [abs_of_nonneg (Int.natCast_nonneg _)], by
    rw [Int.cast_natCast, Nat.cast_one, div_one]⟩
  refine ⟨Sum.elim (fun i => σ (Sum.inl i) - σ' (Sum.inl i)) fun k => (Q0 : ℚ) * (σ (Sum.inr k) - σ' (Sum.inr k)),
    fun i => ?_, ?_⟩
  · rcases i with i | k
    · exact (hd (Sum.inl i)).mono (Nat.le_mul_of_pos_left _ hQ)
    · exact bh_mul hQ' (hd (Sum.inr k))
  · rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases i with i | k
    · show (σ (Sum.inl i) : ℝ) * v.θ i - (σ' (Sum.inl i) : ℝ) * v.θ i = ((σ (Sum.inl i) - σ' (Sum.inl i) : ℚ) : ℝ) * v.θ i
      rw [Rat.cast_sub, sub_mul]
    · show (σ (Sum.inr k) : ℝ) * z.θ k - (σ' (Sum.inr k) : ℝ) * z.θ k =
        (((Q0 : ℚ) * (σ (Sum.inr k) - σ' (Sum.inr k)) : ℚ) : ℝ) * ϑ k
      rw [hϑ, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
      ring

/-! ### The augmented atoms -/

/-- **The error of the expansion for the augmented atoms (20)**: the modes have slope `2Λ` and offset `γ_m`. -/
theorem mode_err {ζ χ : ℝ → ℝ} (hζ : ∀ x, |ζ x| ≤ 1) {S : Type*} (s : Finset S) {am : S → ℂ} {o : S → ℝ} {Λ ε x : ℝ}
    {φ : ℂ} (h : ‖(ζ x : ℂ) * φ * ep (-(χ x)) - ∑ σ ∈ s, am σ * ep (Λ * x ^ 2 + o σ * x)‖ ≤ ε) :
    ‖∑ σ ∈ s, am σ * atom ζ χ (2 * Λ) (o σ) x - ((ζ x ^ 2 : ℝ) : ℂ) * φ‖ ≤ ε := by
  have h1 : ep (χ x) * ep (-(χ x)) = 1 := by rw [← ep_add, add_neg_cancel, ep_zero]
  have h2 : ∑ σ ∈ s, am σ * atom ζ χ (2 * Λ) (o σ) x =
      (ζ x : ℂ) * ep (χ x) * ∑ σ ∈ s, am σ * ep (Λ * x ^ 2 + o σ * x) := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    unfold atom
    have e : 2 * Λ / 2 * x ^ 2 + o σ * x = Λ * x ^ 2 + o σ * x := by ring
    rw [e]
    ring
  have h3 : ((ζ x ^ 2 : ℝ) : ℂ) * φ = (ζ x : ℂ) * ep (χ x) * ((ζ x : ℂ) * φ * ep (-(χ x))) := by
    rw [Complex.ofReal_pow]
    calc (ζ x : ℂ) ^ 2 * φ = (ζ x : ℂ) ^ 2 * φ * 1 := (mul_one _).symm
      _ = (ζ x : ℂ) ^ 2 * φ * (ep (χ x) * ep (-(χ x))) := by rw [h1]
      _ = _ := by ring
  rw [h2, h3, ← mul_sub, norm_mul, norm_mul, ep_norm, mul_one, Complex.norm_real, norm_sub_rev]
  exact (mul_le_mul (hζ x) h (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul ε))

/-- The slopes are small on cells far below the first match. -/
theorem slope_slow {Λ r s T Xi : ℝ} {K : ℕ} (hs : 0 ≤ s) (hr : 2 ^ (2 * K) * s ≤ r) (hΛ : |Λ| * r ^ 2 ≤ T)
    (hT : 8 * T ≤ Xi * (2 ^ (2 * K)) ^ 2) : |2 * Λ| * s ^ 2 ≤ Xi / 4 := by
  have hp : (0 : ℝ) < 2 ^ (2 * K) := by positivity
  have h1 : (2 ^ (2 * K) * s) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (mul_nonneg hp.le hs) hr 2
  have h2 : |Λ| * (2 ^ (2 * K) * s) ^ 2 ≤ T := (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans hΛ
  have hp2 : (0 : ℝ) < (2 ^ (2 * K)) ^ 2 := pow_pos hp 2
  refine le_of_mul_le_mul_right ?_ hp2
  have e : |2 * Λ| = 2 * |Λ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [e]
  calc 2 * |Λ| * s ^ 2 * (2 ^ (2 * K)) ^ 2 = 2 * (|Λ| * (2 ^ (2 * K) * s) ^ 2) := by ring
    _ ≤ 2 * T := by linarith
    _ ≤ Xi / 4 * (2 ^ (2 * K)) ^ 2 := by linarith

/-! ### Ball outputs on smaller cells -/

section Balls

variable {d : ℕ} {l w : ℝ} {Φ : Fin d → ℝ → ColumnValue d}
  {hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

/-- The combination of columns, for general columns. -/
def cg (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (h : ℕ) (c : ℤ) (M : Finset (Fin d))
    (β : Fin d → ℂ) : LV d l w := ∑ m ∈ M, β m • gen hΦ h c m

theorem cg_ext {h : ℕ} {c : ℤ} {M M' : Finset (Fin d)} (hM : M ⊆ M') {β : Fin d → ℂ} (hβ : ∀ i, i ∉ M → β i = 0) :
    cg hΦ h c M β = cg hΦ h c M' β :=
  sum_subset hM fun i _ hi => by rw [hβ i hi, zero_smul]

/-- A generator restricted to a smaller cell. -/
theorem rr_gen_small {n h : ℕ} {c₀ c : ℤ} (hsub : ∀ x ∈ Ro l w, gi l w h x = c → gi l w n x = c₀) (m : ℤ) (i : Fin d) :
    RR (cS_meas l w h c) (gen hΦ n m i) = if m = c₀ then gen hΦ h c i else 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  by_cases hm : m = c₀
  · rw [if_pos hm]
    refine Lp.ext ?_
    filter_upwards [RR_ae (cS_meas l w h c) (gen hΦ n m i), gen_ae hΦ n m i, gen_ae hΦ h c i, ae_restrict_mem hI]
      with x a1 a2 a3 a4
    rw [a1, a3]
    by_cases hx : x ∈ cS l w h c
    · have h1 : x ∈ cS l w n m := (hsub x a4 hx).trans hm.symm
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a2, Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  · rw [if_neg hm]
    refine Lp.ext ?_
    filter_upwards [RR_ae (cS_meas l w h c) (gen hΦ n m i), gen_ae hΦ n m i, ae_restrict_mem hI,
      Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3 a4
    have a4' : (0 : LV d l w) x = 0 := a4
    rw [a1, a4']
    by_cases hx : x ∈ cS l w h c
    · have h1 : x ∉ cS l w n m := fun e => hm ((show gi l w n x = m from e).symm.trans (hsub x a3 hx))
      rw [Set.indicator_of_mem hx, a2, Set.indicator_of_notMem h1]
    · rw [Set.indicator_of_notMem hx]

/-- **An element of the span at depth `n` has constant coefficients on every smaller cell.** -/
theorem wo_cell {mask : ℕ → ℤ → Finset (Fin d)} {n h : ℕ} {c₀ c : ℤ}
    (hsub : ∀ x ∈ Ro l w, gi l w h x = c → gi l w n x = c₀) {y : LV d l w} (hy : y ∈ Wo hΦ mask n) :
    ∃ β : Fin d → ℂ, (∀ i, i ∉ mask n c₀ → β i = 0) ∧
      RR (cS_meas l w h c) y = cg hΦ h c (mask n c₀) β := by
  refine Submodule.span_induction (p := fun y _ => ∃ β : Fin d → ℂ, (∀ i, i ∉ mask n c₀ → β i = 0) ∧
    RR (cS_meas l w h c) y = cg hΦ h c (mask n c₀) β) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨m, i, hi, rfl⟩
    rw [rr_gen_small hsub m i]
    by_cases hm : m = c₀
    · rw [hm] at hi
      refine ⟨fun j => if j = i then 1 else 0, fun j hj => if_neg fun e => hj (by rw [e]; exact hi), ?_⟩
      rw [if_pos hm]
      have e1 : ∑ j ∈ mask n c₀, (if j = i then (1 : ℂ) else 0) • gen hΦ h c j = gen hΦ h c i := by
        rw [sum_eq_single i]
        · rw [if_pos rfl, one_smul]
        · intro j _ hj
          rw [if_neg hj, zero_smul]
        · exact fun h0 => absurd hi h0
      exact e1.symm
    · refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
      rw [if_neg hm]
      exact (sum_eq_zero fun j _ => zero_smul ℂ _).symm
  · refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    rw [map_zero]
    exact (sum_eq_zero fun j _ => zero_smul ℂ _).symm
  · rintro y z _ _ ⟨β, h1, h2⟩ ⟨γ, h3, h4⟩
    refine ⟨fun i => β i + γ i, fun i hi => by beta_reduce; rw [h1 i hi, h3 i hi, add_zero], ?_⟩
    rw [map_add, h2, h4]
    unfold cg
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_smul _ _ _).symm
  · rintro s y _ ⟨β, h1, h2⟩
    refine ⟨fun i => s * β i, fun i hi => by beta_reduce; rw [h1 i hi, mul_zero], ?_⟩
    rw [map_smul, h2]
    unfold cg
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_smul _ _ _

end Balls

/-! ### The lift of the frozen outputs -/

section Frozen

variable {d d' : ℕ} {l w : ℝ} {birthΦ : Fin d → Set ℝ} {φΦ : ℝ → Fin d → ℂ} {αΦ : Fin d → ℝ} {birth' : Fin d' → Set ℝ}
  {φ' : ℝ → Fin d' → ℂ} {α' : Fin d' → ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝒜 : Type*} [Fintype 𝒜]

/-- The primaries available to the maximal pad on a cell. -/
def pads (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (G : 𝒢) (n : ℕ) (c : ℤ) : Finset (Fin d) :=
  univ.biUnion fun a => bm a G n c

/-- **The averaged frozen output on a smaller cell.** -/
theorem zfr_cell (hw : 0 < w) (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d))
    (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) {n h : ℕ} {c₀ c : ℤ}
    (hsub : ∀ x ∈ Ro l w, gi l w h x = c → gi l w n x = c₀) :
    ∃ β : Fin d → ℂ, (∀ i, i ∉ pads bm G n c₀ → β i = 0) ∧
      RR (cS_meas l w h c) (Zfr hΦ θ bm mk u F G n) = cu hΦ h c (pads bm G n c₀) β := by
  have h1 : ∀ a, ∃ β : Fin d → ℂ, (∀ i, i ∉ bm a G n c₀ → β i = 0) ∧
      RR (cS_meas l w h c) (Zg hΦ (bm a) (mk a) (u a) F G n) = cg hΦ h c (bm a G n c₀) β := fun a =>
    wo_cell (mask := bm a G) hsub (PP_mem_Wo hΦ (bm a G) hw n _)
  choose β hβ hZ using h1
  have hpad : ∀ a, bm a G n c₀ ⊆ pads bm G n c₀ := fun a =>
    subset_biUnion_of_mem (fun a => bm a G n c₀) (mem_univ a)
  refine ⟨fun i => ∑ a, θ a * β a i, fun i hi => ?_, ?_⟩
  · refine sum_eq_zero fun a _ => ?_
    rw [hβ a i fun h2 => hi (hpad a h2), mul_zero]
  · unfold Zfr cu
    rw [map_sum]
    have h2 : ∀ a, RR (cS_meas l w h c) (θ a • Zg hΦ (bm a) (mk a) (u a) F G n) =
        ∑ i ∈ pads bm G n c₀, (θ a * β a i) • gen hΦ h c i := by
      intro a
      rw [map_smul, hZ a, cg_ext (hpad a) (hβ a)]
      unfold cg
      rw [smul_sum]
      exact sum_congr rfl fun i _ => smul_smul _ _ _
    rw [sum_congr rfl fun a _ => h2 a, sum_comm]
    exact sum_congr rfl fun i _ => (sum_smul).symm

variable {𝔏 : LData d d' φΦ φ' αΦ α'}

/-- **The lifted frozen output is a mode sum on every retained smaller cell.**  `L` is the list of the modes active on the
`u_b`-cell `c₀`; every primary available there is matched. -/
theorem frozen_lift (hw : 0 < w)
    (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (hΨ : ∀ i, MemLp (birthColumn birth' φ' α' i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d))
    (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)) (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) {n h : ℕ} {c₀ c : ℤ}
    {L : Finset (Fin d')} (hsub : ∀ x ∈ Ro l w, gi l w h x = c → gi l w n x = c₀)
    (hbΦ : Born l w birthΦ h c (pads bm G n c₀)) (hbΨ : Born l w birth' h c L)
    (hM : ∀ i ∈ pads bm G n c₀, ∀ x ∈ Ro l w, gi l w h x = c → x ∈ 𝔏.Mt i)
    (hL : ∀ m, ∀ x ∈ Ro l w, gi l w h x = c → (x ∈ 𝔏.E m ↔ m ∈ L)) :
    ∃ β : Fin d → ℂ, RR (cS_meas l w h c) (Zfr hΦ θ bm mk u F G n) = cu hΦ h c (pads bm G n c₀) β ∧
      RR (cS_meas l w h c) (RG l w H (Zfr hΦ θ bm mk u F G n)) =
        cu hΨ h c L fun m => β (𝔏.own m) * 𝔏.am m := by
  obtain ⟨β, h1, h2⟩ := zfr_cell hw hΦ θ bm mk u F G hsub
  exact ⟨β, h2, lift_cell (hΦ := hΦ) (hΨ := hΨ) H hbΦ hbΨ hM hL h2 h1⟩

/-- **The coefficient sum of the lifted output**, from the private lower bound on the smaller cell and the bound for the
coefficient sums of the expansions. -/
theorem frozen_coeff {β : Fin d → ℂ} {L : Finset (Fin d')} {M : Finset (Fin d)} {A X : ℝ}
    (hown : ∀ m ∈ L, 𝔏.own m ∈ M) (hA : ∑ i ∈ M, ‖β i‖ ≤ A) (hX0 : 0 ≤ X)
    (hX : ∀ i ∈ M, ∑ m ∈ L.filter (fun m => 𝔏.own m = i), ‖𝔏.am m‖ ≤ X) :
    ∑ m ∈ L, ‖β (𝔏.own m) * 𝔏.am m‖ ≤ A * X := by
  rw [← sum_fiberwise_of_maps_to hown fun m => ‖β (𝔏.own m) * 𝔏.am m‖]
  calc ∑ i ∈ M, ∑ m ∈ L.filter (fun m => 𝔏.own m = i), ‖β (𝔏.own m) * 𝔏.am m‖
      ≤ ∑ i ∈ M, ‖β i‖ * X := by
        refine sum_le_sum fun i hi => ?_
        have h1 : ∑ m ∈ L.filter (fun m => 𝔏.own m = i), ‖β (𝔏.own m) * 𝔏.am m‖ =
            ‖β i‖ * ∑ m ∈ L.filter (fun m => 𝔏.own m = i), ‖𝔏.am m‖ := by
          rw [mul_sum]
          refine sum_congr rfl fun m hm => ?_
          rw [norm_mul, (mem_filter.1 hm).2]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hX i hi) (norm_nonneg _)
    _ = (∑ i ∈ M, ‖β i‖) * X := (sum_mul _ _ _).symm
    _ ≤ A * X := mul_le_mul_of_nonneg_right hA hX0

end Frozen

end

end TrilinearHilbert.Manuscript.Modes
