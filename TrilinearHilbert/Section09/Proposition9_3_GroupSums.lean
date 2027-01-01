/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section09.Lemma9_1

/-!
# Proposition 9.3: the group sums

## Contents

1. Proposition 9.3 (p. 89): interpolation and the sum over groups
2. Section 9.5 (pp. 88-90): the sums over groups, amplitude bins and frequency bands
-/

/-!
# Proposition 9.3 (p. 89): interpolation and the sum over groups

* `group_sum` — "For nonnegative sequences `m_i^G` and exponents `β_i ≥ 0` with `∑ β_i ≥ 1`,
  `∑_G ∏_i (m_i^G)^{β_i} ≤ ∏_i (∑_G m_i^G)^{β_i}`."
* `interpolate` — "Hölder interpolation between the two inequalities in (34)":
  `∑ N^p ≤ (∑ N)^{1-θ} (∑ N^{p₀})^θ` for `p = 1 - θ + θ p₀`.
* `core_groups` — both combined, with the maximum `M'` expanded over the four roles: from (34) in
  every group, `∑_G ∑_s (N_s^G)^p` is bounded by `L₀^{1-θ} K^θ` times four products of the sums
  `∑_G M_i^G`.

The amplitude-gap sums and the final cell minimum are in
`Section09/Lemma9_1_Counting.lean` and `Section07/SideStacks.lean`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset

noncomputable section

/-- **Summation over groups.** -/
theorem group_sum {ι Γ : Type*} (I : Finset ι) (S : Finset Γ) (m : ι → Γ → ℝ) (β : ι → ℝ)
    (hm : ∀ i ∈ I, ∀ g ∈ S, 0 ≤ m i g) (hβ : ∀ i ∈ I, 0 ≤ β i) (hsum : 1 ≤ ∑ i ∈ I, β i) :
    ∑ g ∈ S, ∏ i ∈ I, m i g ^ β i ≤ ∏ i ∈ I, (∑ g ∈ S, m i g) ^ β i := by
  set M : ι → ℝ := fun i => ∑ g ∈ S, m i g with hM
  set b : ℝ := ∑ i ∈ I, β i with hb
  have hb0 : 0 < b := by linarith
  have hM0 : ∀ i ∈ I, 0 ≤ M i := fun i hi => Finset.sum_nonneg (hm i hi)
  have hle : ∀ i ∈ I, ∀ g ∈ S, m i g ≤ M i := fun i hi g hg =>
    Finset.single_le_sum (hm i hi) hg
  set x : ι → Γ → ℝ := fun i g => m i g / M i with hx
  have hx0 : ∀ i ∈ I, ∀ g ∈ S, 0 ≤ x i g := fun i hi g hg => div_nonneg (hm i hi g hg) (hM0 i hi)
  have hx1 : ∀ i ∈ I, ∀ g ∈ S, x i g ≤ 1 := fun i hi g hg =>
    div_le_one_of_le₀ (hle i hi g hg) (hM0 i hi)
  have hxsum : ∀ i ∈ I, ∑ g ∈ S, x i g ≤ 1 := by
    intro i _
    show ∑ g ∈ S, m i g / M i ≤ 1
    rw [← Finset.sum_div]
    exact div_self_le_one (M i)
  -- `m = M x`, also when `M = 0`
  have hmx : ∀ i ∈ I, ∀ g ∈ S, m i g ^ β i = M i ^ β i * x i g ^ β i := by
    intro i hi g hg
    rw [← Real.mul_rpow (hM0 i hi) (hx0 i hi g hg)]
    congr 1
    show m i g = M i * (m i g / M i)
    by_cases h0 : M i = 0
    · have h1 : m i g = 0 := le_antisymm ((hle i hi g hg).trans h0.le) (hm i hi g hg)
      rw [h1, h0]
      simp
    · rw [mul_div_cancel₀ _ h0]
  -- weights `β_i / b`
  have hw0 : ∀ i ∈ I, 0 ≤ β i / b := fun i hi => div_nonneg (hβ i hi) hb0.le
  have hw1 : ∑ i ∈ I, β i / b = 1 := by
    rw [← Finset.sum_div]
    exact div_self hb0.ne'
  have hpt : ∀ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ ∑ i ∈ I, β i / b * x i g := by
    intro g hg
    calc ∏ i ∈ I, x i g ^ β i ≤ ∏ i ∈ I, x i g ^ (β i / b) :=
          Finset.prod_le_prod₀ (fun i hi => Real.rpow_nonneg (hx0 i hi g hg) _) fun i hi =>
            Real.rpow_le_rpow_of_exponent_ge' (hx0 i hi g hg) (hx1 i hi g hg) (hw0 i hi)
              (div_le_self (hβ i hi) hsum)
      _ ≤ ∑ i ∈ I, β i / b * x i g :=
          Real.geom_mean_le_arith_mean_weighted I _ _ hw0 hw1 fun i hi => hx0 i hi g hg
  have hone : ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ 1 := by
    calc ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ ∑ g ∈ S, ∑ i ∈ I, β i / b * x i g :=
          Finset.sum_le_sum hpt
      _ = ∑ i ∈ I, β i / b * ∑ g ∈ S, x i g := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ I, β i / b * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hxsum i hi) (hw0 i hi)
      _ = 1 := by simp only [mul_one, hw1]
  have hP0 : 0 ≤ ∏ i ∈ I, M i ^ β i :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hM0 i hi) _
  calc ∑ g ∈ S, ∏ i ∈ I, m i g ^ β i
      = ∑ g ∈ S, (∏ i ∈ I, M i ^ β i) * ∏ i ∈ I, x i g ^ β i := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i hi => hmx i hi g hg
    _ = (∏ i ∈ I, M i ^ β i) * ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i := (Finset.mul_sum _ _ _).symm
    _ ≤ (∏ i ∈ I, M i ^ β i) * 1 := mul_le_mul_of_nonneg_left hone hP0
    _ = _ := mul_one _

/-- **Hölder interpolation between the two counts of (34).** -/
theorem interpolate {Sc : Type*} (S : Finset Sc) (N : Sc → ℝ) (hN : ∀ s ∈ S, 0 ≤ N s)
    {p₀ θ : ℝ} (hp₀ : 0 ≤ p₀) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ s ∈ S, N s ^ (1 - θ + θ * p₀) ≤
      (∑ s ∈ S, N s) ^ (1 - θ) * (∑ s ∈ S, N s ^ p₀) ^ θ := by
  have h := group_sum (univ : Finset (Fin 2)) S ![N, fun s => N s ^ p₀] ![1 - θ, θ]
    (by
      intro i _ s hs
      fin_cases i
      · exact hN s hs
      · exact Real.rpow_nonneg (hN s hs) _)
    (by
      intro i _
      fin_cases i
      · exact sub_nonneg.2 hθ1
      · exact hθ)
    (by
      rw [Fin.sum_univ_two]
      show 1 ≤ 1 - θ + θ
      linarith)
  simp only [Fin.prod_univ_two] at h
  have e : ∀ s ∈ S, N s ^ (1 - θ + θ * p₀) = N s ^ (1 - θ) * (N s ^ p₀) ^ θ := by
    intro s hs
    rw [Real.rpow_add_of_nonneg (hN s hs) (sub_nonneg.2 hθ1) (mul_nonneg hθ hp₀),
      ← Real.rpow_mul (hN s hs), mul_comm p₀ θ]
  rw [Finset.sum_congr rfl e]
  exact h

/-- **The sum over groups in Proposition 9.3.**  `N g s` are the tuple counts, `m i g = M_i^G`,
and `h₁, h₂` are the two inequalities of (34) for the pair of roles `i₁, i₂`, with
`M' = max_i M_i^G` attained at a role `j g`. -/
theorem core_groups {Γ Sc : Type*} (G : Finset Γ) (S : Finset Sc) (N : Γ → Sc → ℝ)
    (m : Fin 4 → Γ → ℝ) (i₁ i₂ : Fin 4) (j : Γ → Fin 4) {L₀ K p₀ θ : ℝ}
    (hN : ∀ g ∈ G, ∀ s ∈ S, 0 ≤ N g s) (hm : ∀ i, ∀ g ∈ G, 0 ≤ m i g) (hL₀ : 0 ≤ L₀) (hK : 0 ≤ K)
    (hp₀ : 0 ≤ p₀) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (h₁ : ∀ g ∈ G, ∑ s ∈ S, N g s ≤ L₀ * (m i₁ g * m i₂ g))
    (h₂ : ∀ g ∈ G, ∑ s ∈ S, N g s ^ p₀ ≤ K * m (j g) g ^ (2 * p₀)) :
    ∑ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀) ≤
      L₀ ^ (1 - θ) * K ^ θ * ∑ i : Fin 4,
        (∑ g ∈ G, m i₁ g) ^ (1 - θ) * (∑ g ∈ G, m i₂ g) ^ (1 - θ) *
          (∑ g ∈ G, m i g) ^ (2 * p₀ * θ) := by
  have hθ1' : θ ≤ 1 := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hC : 0 ≤ L₀ ^ (1 - θ) * K ^ θ := mul_nonneg (Real.rpow_nonneg hL₀ _) (Real.rpow_nonneg hK _)
  -- one group
  have hone : ∀ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀) ≤ L₀ ^ (1 - θ) * K ^ θ *
      ∑ i : Fin 4, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) := by
    intro g hg
    have a1 : 0 ≤ m i₁ g := hm i₁ g hg
    have a2 : 0 ≤ m i₂ g := hm i₂ g hg
    have a3 : 0 ≤ m (j g) g := hm (j g) g hg
    have n1 : 0 ≤ ∑ s ∈ S, N g s := Finset.sum_nonneg (hN g hg)
    have n2 : 0 ≤ ∑ s ∈ S, N g s ^ p₀ :=
      Finset.sum_nonneg fun s hs => Real.rpow_nonneg (hN g hg s hs) _
    calc ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀)
        ≤ (∑ s ∈ S, N g s) ^ (1 - θ) * (∑ s ∈ S, N g s ^ p₀) ^ θ :=
          interpolate S (N g) (hN g hg) hp₀ hθ hθ1'
      _ ≤ (L₀ * (m i₁ g * m i₂ g)) ^ (1 - θ) * (K * m (j g) g ^ (2 * p₀)) ^ θ :=
          mul_le_mul (Real.rpow_le_rpow n1 (h₁ g hg) h1θ) (Real.rpow_le_rpow n2 (h₂ g hg) hθ)
            (Real.rpow_nonneg n2 _)
            (Real.rpow_nonneg (mul_nonneg hL₀ (mul_nonneg a1 a2)) _)
      _ = L₀ ^ (1 - θ) * K ^ θ *
            (m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m (j g) g ^ (2 * p₀ * θ)) := by
          rw [Real.mul_rpow hL₀ (mul_nonneg a1 a2), Real.mul_rpow a1 a2,
            Real.mul_rpow hK (Real.rpow_nonneg a3 _), ← Real.rpow_mul a3]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact Finset.single_le_sum
            (f := fun i : Fin 4 => m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ))
            (fun i _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg a2 _))
              (Real.rpow_nonneg (hm i g hg) _)) (Finset.mem_univ (j g))
  -- the group sum for each role
  have hrole : ∀ i : Fin 4,
      ∑ g ∈ G, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) ≤
        (∑ g ∈ G, m i₁ g) ^ (1 - θ) * (∑ g ∈ G, m i₂ g) ^ (1 - θ) *
          (∑ g ∈ G, m i g) ^ (2 * p₀ * θ) := by
    intro i
    have h := group_sum (univ : Finset (Fin 3)) G ![m i₁, m i₂, m i] ![1 - θ, 1 - θ, 2 * p₀ * θ]
      (by
        intro l _ g hg
        fin_cases l
        · exact hm i₁ g hg
        · exact hm i₂ g hg
        · exact hm i g hg)
      (by
        intro l _
        fin_cases l
        · exact h1θ
        · exact h1θ
        · exact mul_nonneg (mul_nonneg (by norm_num) hp₀) hθ)
      (by
        rw [Fin.sum_univ_three]
        show 1 ≤ 1 - θ + (1 - θ) + 2 * p₀ * θ
        have : 0 ≤ 2 * p₀ * θ := mul_nonneg (mul_nonneg (by norm_num) hp₀) hθ
        linarith)
    simp only [Fin.prod_univ_three] at h
    exact h
  calc ∑ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀)
      ≤ ∑ g ∈ G, L₀ ^ (1 - θ) * K ^ θ *
          ∑ i : Fin 4, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) :=
        Finset.sum_le_sum hone
    _ = L₀ ^ (1 - θ) * K ^ θ * ∑ i : Fin 4, ∑ g ∈ G,
          m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrole i) hC

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 9.5 (pp. 88-90): the sums over groups, amplitude bins and frequency bands

The bins are `σ_i = 2^{e_i}`, the bands `μ = 2^{-u}`, `ν = 2^v`, `Λ = 2^λ`.

* `pair_size` — the product of the group sums for the two largest amplitudes, with the count cap in the core member;
* `abel` — the exponents have sum zero: only the gaps and the largest exponent remain;
* **`one_bin`** — the bound for one ordered vector of bins;
* `shift_sum` — the sum over the common shift of the bins;
* **`bins_sum`** — the sum over all vectors of bins, through the 24 orderings and the three gaps;
* `band_sum` — the sum over the frequency bands;
* **`path_sum`** — the path sum of the `p`-th powers of the principal core contributions, for one height, type and pattern.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset

noncomputable section

/-- The power `2^x`. -/
abbrev tw (x : ℝ) : ℝ := (2 : ℝ) ^ x

theorem tw_pos (x : ℝ) : 0 < tw x := Real.rpow_pos_of_pos two_pos x

theorem tw_add (x y : ℝ) : tw (x + y) = tw x * tw y := Real.rpow_add two_pos x y

theorem tw_mul (x y : ℝ) : tw (x * y) = tw x ^ y := Real.rpow_mul zero_le_two x y

theorem tw_mono {x y : ℝ} (h : x ≤ y) : tw x ≤ tw y := Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem tw_zero : tw 0 = 1 := Real.rpow_zero 2

/-- The loss factor `min(1, D_* σ²)`. -/
def hf (Ds x : ℝ) : ℝ := min 1 (Ds * tw (2 * x))

theorem hf_nonneg {Ds : ℝ} (hD : 0 ≤ Ds) (x : ℝ) : 0 ≤ hf Ds x := le_min zero_le_one (mul_nonneg hD (tw_pos _).le)

theorem hf_le_one (Ds x : ℝ) : hf Ds x ≤ 1 := min_le_left _ _

theorem hf_mono {Ds : ℝ} (hD : 0 ≤ Ds) {x y : ℝ} (h : x ≤ y) : hf Ds x ≤ hf Ds y :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (tw_mono (by linarith)) hD)

/-- A core role with both bounds. -/
theorem core_size {A Cp Ds x : ℝ} (hCp : 1 ≤ Cp) (hD : 0 ≤ Ds) (h1 : A ≤ Cp * tw (-2 * x)) (h2 : A ≤ Ds) :
    A ≤ Cp * tw (-2 * x) * hf Ds x := by
  unfold hf
  rcases le_total 1 (Ds * tw (2 * x)) with h | h
  · rw [min_eq_left h, mul_one]
    exact h1
  · rw [min_eq_right h]
    have e : tw (-2 * x) * tw (2 * x) = 1 := by
      rw [← tw_add, show -2 * x + 2 * x = 0 by ring, tw_zero]
    calc A ≤ Ds := h2
      _ = 1 * Ds := (one_mul _).symm
      _ ≤ Cp * Ds := mul_le_mul_of_nonneg_right hCp hD
      _ = Cp * Ds * (tw (-2 * x) * tw (2 * x)) := by rw [e, mul_one]
      _ = Cp * tw (-2 * x) * (Ds * tw (2 * x)) := by ring

/-- **The two largest amplitudes**: at least one of the two roles is a core role. -/
theorem pair_size {A₀ A₁ Cp Ds x₀ x₁ : ℝ} (hCp : 1 ≤ Cp) (hD : 0 ≤ Ds) (hx : x₁ ≤ x₀) (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁)
    (a₀ : A₀ ≤ Cp * tw (-2 * x₀)) (a₁ : A₁ ≤ Cp * tw (-2 * x₁)) (hc : A₀ ≤ Ds ∨ A₁ ≤ Ds) :
    A₀ * A₁ ≤ Cp ^ 2 * tw (-2 * (x₀ + x₁)) * hf Ds x₀ := by
  have hC0 : 0 ≤ Cp := zero_le_one.trans hCp
  have p0 : 0 ≤ Cp * tw (-2 * x₀) := mul_nonneg hC0 (tw_pos _).le
  have p1 : 0 ≤ Cp * tw (-2 * x₁) := mul_nonneg hC0 (tw_pos _).le
  have e : Cp ^ 2 * tw (-2 * (x₀ + x₁)) * hf Ds x₀ = (Cp * tw (-2 * x₀)) * (Cp * tw (-2 * x₁)) * hf Ds x₀ := by
    rw [show -2 * (x₀ + x₁) = -2 * x₀ + -2 * x₁ by ring, tw_add]
    ring
  rw [e]
  rcases hc with h | h
  · calc A₀ * A₁ ≤ (Cp * tw (-2 * x₀) * hf Ds x₀) * (Cp * tw (-2 * x₁)) :=
          mul_le_mul (core_size hCp hD a₀ h) a₁ h₁ (mul_nonneg p0 (hf_nonneg hD _))
      _ = _ := by ring
  · have h2 : A₁ ≤ Cp * tw (-2 * x₁) * hf Ds x₀ :=
      (core_size hCp hD a₁ h).trans (mul_le_mul_of_nonneg_left (hf_mono hD hx) p1)
    calc A₀ * A₁ ≤ (Cp * tw (-2 * x₀)) * (Cp * tw (-2 * x₁) * hf Ds x₀) := mul_le_mul a₀ h2 h₁ p0
      _ = _ := by ring

/-- **Summation by parts for the exponents**, whose total is zero. -/
theorem abel (p₀ θ x₀ x₁ x₂ x₃ : ℝ) :
    (1 - θ + θ * p₀) * (x₀ + x₁ + x₂ + x₃) - 2 * (1 - θ) * (x₀ + x₁) - 4 * p₀ * θ * x₃ =
      ((1 - θ + θ * p₀) - 2 * (1 - θ)) * (x₀ - x₁) +
        (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ))) * (x₁ - x₂) +
          (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ)) + (1 - θ + θ * p₀)) * (x₂ - x₃) := by
  ring

/-- **One vector of bins**, in decreasing order `x₀ ≥ x₁ ≥ x₂ ≥ x₃`.  `A i` is the group sum of the sizes in the role with the
`i`-th largest amplitude, and `Y` the group and depth sum of the powers of the counts. -/
theorem one_bin {A : Fin 4 → ℝ} {x : Fin 4 → ℝ} {Cp Ds p₀ θ Y W : ℝ} (hCp : 1 ≤ Cp) (hD : 0 ≤ Ds) (hp₀ : 0 < p₀)
    (hp₁ : p₀ < 1) (hθ : 0 < θ) (hθ1 : θ < 1 / 4) (hx01 : x 1 ≤ x 0) (hx3 : ∀ i, x 3 ≤ x i) (hA0 : ∀ i, 0 ≤ A i)
    (hA : ∀ i, A i ≤ Cp * tw (-2 * x i)) (hc : A 0 ≤ Ds ∨ A 1 ≤ Ds) (hW : 0 ≤ W)
    (hY : Y ≤ W * ∑ i, A 0 ^ (1 - θ) * A 1 ^ (1 - θ) * A i ^ (2 * p₀ * θ)) :
    tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) * Y ≤
      4 * W * Cp ^ 2 * (hf Ds (x 0) ^ (1 - θ) *
        (tw ((1 - θ + θ * p₀) - 2 * (1 - θ)) ^ (x 0 - x 1) *
          tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ))) ^ (x 1 - x 2) *
            tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ)) + (1 - θ + θ * p₀)) ^ (x 2 - x 3))) := by
  have hC0 : 0 < Cp := zero_lt_one.trans_le hCp
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h2θ : 0 ≤ 2 * p₀ * θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h, h = hf Ds (x 0) := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by
    rw [hh]
    exact hf_nonneg hD _
  -- each of the four terms
  have key : ∀ i, A 0 ^ (1 - θ) * A 1 ^ (1 - θ) * A i ^ (2 * p₀ * θ) ≤
      Cp ^ 2 * (tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)) * h ^ (1 - θ)) := by
    intro i
    have k1 : A 0 ^ (1 - θ) * A 1 ^ (1 - θ) ≤ (Cp ^ 2) ^ (1 - θ) * (tw (-2 * (x 0 + x 1)) ^ (1 - θ) * h ^ (1 - θ)) := by
      rw [← Real.mul_rpow (hA0 0) (hA0 1)]
      refine (Real.rpow_le_rpow (mul_nonneg (hA0 0) (hA0 1))
        (pair_size hCp hD hx01 (hA0 0) (hA0 1) (hA 0) (hA 1) hc) h1θ).trans (le_of_eq ?_)
      rw [← hh, Real.mul_rpow (mul_nonneg (sq_nonneg _) (tw_pos _).le) hh0, Real.mul_rpow (sq_nonneg _) (tw_pos _).le,
        mul_assoc]
    have k2 : A i ^ (2 * p₀ * θ) ≤ Cp ^ (2 * p₀ * θ) * tw (-2 * x 3) ^ (2 * p₀ * θ) := by
      rw [← Real.mul_rpow hC0.le (tw_pos _).le]
      refine Real.rpow_le_rpow (hA0 i) ((hA i).trans (mul_le_mul_of_nonneg_left (tw_mono ?_) hC0.le)) h2θ
      linarith [hx3 i]
    have k3 : (Cp ^ 2) ^ (1 - θ) * Cp ^ (2 * p₀ * θ) ≤ Cp ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC0.le, ← Real.rpow_add hC0]
      refine Real.rpow_le_rpow_of_exponent_le hCp ?_
      push_cast
      nlinarith [mul_pos hθ (sub_pos.2 hp₁)]
    have k4 : tw (-2 * (x 0 + x 1)) ^ (1 - θ) * tw (-2 * x 3) ^ (2 * p₀ * θ) =
        tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)) := by
      rw [← tw_mul, ← tw_mul, ← tw_add]
      congr 1
      ring
    have n1 : 0 ≤ h ^ (1 - θ) := Real.rpow_nonneg hh0 _
    calc A 0 ^ (1 - θ) * A 1 ^ (1 - θ) * A i ^ (2 * p₀ * θ)
        ≤ ((Cp ^ 2) ^ (1 - θ) * (tw (-2 * (x 0 + x 1)) ^ (1 - θ) * h ^ (1 - θ))) *
            (Cp ^ (2 * p₀ * θ) * tw (-2 * x 3) ^ (2 * p₀ * θ)) :=
          mul_le_mul k1 k2 (Real.rpow_nonneg (hA0 i) _) (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
            (mul_nonneg (Real.rpow_nonneg (tw_pos _).le _) n1))
      _ = ((Cp ^ 2) ^ (1 - θ) * Cp ^ (2 * p₀ * θ)) *
            ((tw (-2 * (x 0 + x 1)) ^ (1 - θ) * tw (-2 * x 3) ^ (2 * p₀ * θ)) * h ^ (1 - θ)) := by ring
      _ ≤ Cp ^ 2 * ((tw (-2 * (x 0 + x 1)) ^ (1 - θ) * tw (-2 * x 3) ^ (2 * p₀ * θ)) * h ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_right k3 (mul_nonneg (mul_nonneg (Real.rpow_nonneg (tw_pos _).le _)
            (Real.rpow_nonneg (tw_pos _).le _)) n1)
      _ = _ := by rw [k4]
  have hsum : ∑ i : Fin 4, A 0 ^ (1 - θ) * A 1 ^ (1 - θ) * A i ^ (2 * p₀ * θ) ≤
      4 * (Cp ^ 2 * (tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)) * h ^ (1 - θ))) := by
    refine (sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hT : 0 ≤ tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) := (tw_pos _).le
  have hT2 : tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) *
      tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)) =
        tw ((1 - θ + θ * p₀) - 2 * (1 - θ)) ^ (x 0 - x 1) *
          tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ))) ^ (x 1 - x 2) *
            tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ)) + (1 - θ + θ * p₀)) ^ (x 2 - x 3) := by
    have h5 := abel p₀ θ (x 0) (x 1) (x 2) (x 3)
    have h6 : (1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3) + -(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3) =
        (1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3) - 2 * (1 - θ) * (x 0 + x 1) - 4 * p₀ * θ * x 3 := by ring
    rw [← tw_add, h6, h5, tw_add, tw_add, tw_mul, tw_mul, tw_mul]
  calc tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) * Y
      ≤ tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) *
          (W * (4 * (Cp ^ 2 * (tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)) * h ^ (1 - θ))))) :=
        mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_left hsum hW)) hT
    _ = 4 * W * Cp ^ 2 * (h ^ (1 - θ) * (tw ((1 - θ + θ * p₀) * (x 0 + x 1 + x 2 + x 3)) *
          tw (-(2 * (1 - θ) * (x 0 + x 1) + 4 * p₀ * θ * x 3)))) := by ring
    _ = _ := by rw [hT2, hh]

/-! ### The sum over the bins -/

/-- A geometric sum over negative integers. -/
theorem neg_geom (X : Finset ℤ) (h : ∀ x ∈ X, x < 0) : ∑ x ∈ X, (1 / 2 : ℝ) ^ (-x).toNat ≤ 2 := by
  have hinj : Set.InjOn (fun x : ℤ => (-x).toNat) (X : Set ℤ) := by
    intro x hx y hy hxy
    have h1 := h x (mem_coe.1 hx)
    have h2 := h y (mem_coe.1 hy)
    have h3 : (-x).toNat = (-y).toNat := hxy
    omega
  have e : ∑ x ∈ X, (1 / 2 : ℝ) ^ (-x).toNat = ∑ n ∈ X.image (fun x : ℤ => (-x).toNat), (1 / 2 : ℝ) ^ n :=
    (sum_image hinj).symm
  rw [e]
  obtain ⟨N, hN⟩ := (X.image fun x : ℤ => (-x).toNat).bddAbove
  have hsub : X.image (fun x : ℤ => (-x).toNat) ⊆ range (N + 1) := fun n hn =>
    mem_range.2 (Nat.lt_succ_of_le (hN (mem_coe.2 hn)))
  exact (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity).trans (sum_geometric_two_le (N + 1))

/-- **The common shift of the bins.**  If `D_* ≤ 4^{Dd}` and all exponents are at most `E₀`, the cost is `E₀ + Dd + 3`. -/
theorem shift_sum {Ds θ : ℝ} (hD : 0 ≤ Ds) {Dd E₀ : ℕ} (hDd : Ds ≤ tw (2 * Dd)) (hθ : θ ≤ 1 / 2) (hθ0 : 0 ≤ θ)
    (X : Finset ℤ) (hX : ∀ x ∈ X, x ≤ E₀) : ∑ x ∈ X, hf Ds (x : ℝ) ^ (1 - θ) ≤ E₀ + Dd + 3 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  rw [← sum_filter_add_sum_filter_not X fun x : ℤ => -(Dd : ℤ) ≤ x]
  have h1 : ∑ x ∈ X.filter (fun x : ℤ => -(Dd : ℤ) ≤ x), hf Ds (x : ℝ) ^ (1 - θ) ≤ E₀ + Dd + 1 := by
    calc ∑ x ∈ X.filter (fun x : ℤ => -(Dd : ℤ) ≤ x), hf Ds (x : ℝ) ^ (1 - θ)
        ≤ ∑ _x ∈ X.filter (fun x : ℤ => -(Dd : ℤ) ≤ x), (1 : ℝ) :=
          sum_le_sum fun x _ => Real.rpow_le_one (hf_nonneg hD _) (hf_le_one _ _) h1θ
      _ = ((X.filter fun x : ℤ => -(Dd : ℤ) ≤ x).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ E₀ + Dd + 1 := by
          have h2 : X.filter (fun x : ℤ => -(Dd : ℤ) ≤ x) ⊆ Finset.Icc (-(Dd : ℤ)) E₀ := fun x hx =>
            Finset.mem_Icc.2 ⟨(mem_filter.1 hx).2, hX x (mem_filter.1 hx).1⟩
          have h3 := card_le_card h2
          rw [Int.card_Icc] at h3
          have h4 : ((E₀ : ℤ) + 1 - -(Dd : ℤ)).toNat = E₀ + Dd + 1 := by omega
          rw [h4] at h3
          exact_mod_cast h3
  have h5 : ∑ x ∈ X.filter (fun x : ℤ => ¬ -(Dd : ℤ) ≤ x), hf Ds (x : ℝ) ^ (1 - θ) ≤ 2 := by
    have h6 : ∀ x ∈ X.filter (fun x : ℤ => ¬ -(Dd : ℤ) ≤ x), hf Ds (x : ℝ) ^ (1 - θ) ≤ (1 / 2 : ℝ) ^ (-(x + Dd)).toNat := by
      intro x hx
      have h7 : x + Dd < 0 := by
        have := (mem_filter.1 hx).2
        omega
      obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (-(x + Dd)).toNat := ⟨_, rfl⟩
      have h8 : ((n : ℕ) : ℤ) = -(x + Dd) := by omega
      have h9 : (n : ℝ) = -((x : ℝ) + Dd) := by exact_mod_cast h8
      rw [← hn]
      have h10 : hf Ds (x : ℝ) ≤ tw (-(2 * (n : ℝ))) := by
        refine (min_le_right _ _).trans ?_
        calc Ds * tw (2 * (x : ℝ)) ≤ tw (2 * Dd) * tw (2 * (x : ℝ)) := mul_le_mul_of_nonneg_right hDd (tw_pos _).le
          _ = tw (-(2 * (n : ℝ))) := by
              rw [← tw_add, h9]
              congr 1
              ring
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc hf Ds (x : ℝ) ^ (1 - θ) ≤ tw (-(2 * (n : ℝ))) ^ (1 - θ) := Real.rpow_le_rpow (hf_nonneg hD _) h10 h1θ
        _ = tw (-(2 * (n : ℝ)) * (1 - θ)) := (tw_mul _ _).symm
        _ ≤ tw (-(n : ℝ)) := tw_mono (by nlinarith)
        _ = (1 / 2 : ℝ) ^ n := by
            show (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    refine (sum_le_sum h6).trans ?_
    have hinj : Set.InjOn (fun x : ℤ => x + (Dd : ℤ)) ((X.filter fun x : ℤ => ¬ -(Dd : ℤ) ≤ x : Finset ℤ) : Set ℤ) :=
      fun x _ y _ h => add_right_cancel h
    have h11 := neg_geom ((X.filter fun x : ℤ => ¬ -(Dd : ℤ) ≤ x).image fun x => x + (Dd : ℤ)) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have := (mem_filter.1 hx).2
      omega
    rw [sum_image hinj] at h11
    exact h11
  linarith

/-- An ordering of the bins from the largest to the smallest. -/
def Ord (e : Fin 4 → ℤ) (τ : Equiv.Perm (Fin 4)) : Prop := e (τ 1) ≤ e (τ 0) ∧ e (τ 2) ≤ e (τ 1) ∧ e (τ 3) ≤ e (τ 2)

theorem exists_ord (e : Fin 4 → ℤ) : ∃ τ, Ord e τ := by
  have h := Tuple.monotone_sort fun i => -e i
  refine ⟨Tuple.sort fun i => -e i, ?_, ?_, ?_⟩
  · have h1 : -e (Tuple.sort (fun i => -e i) 0) ≤ -e (Tuple.sort (fun i => -e i) 1) := h (by decide)
    linarith
  · have h1 : -e (Tuple.sort (fun i => -e i) 1) ≤ -e (Tuple.sort (fun i => -e i) 2) := h (by decide)
    linarith
  · have h1 : -e (Tuple.sort (fun i => -e i) 2) ≤ -e (Tuple.sort (fun i => -e i) 3) := h (by decide)
    linarith

/-- **The sum over all vectors of bins.**  `F e` is bounded, for every ordering of `e`, by a function of the largest exponent
and of the three gaps. -/
theorem bins_sum (𝓔 : Finset (Fin 4 → ℤ)) (F : (Fin 4 → ℤ) → ℝ) {H : ℝ → ℝ} {r₁ r₂ r₃ Z S₀ : ℝ} (hH : ∀ x, 0 ≤ H x)
    (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃) (h₁' : r₁ < 1) (h₂' : r₂ < 1) (h₃' : r₃ < 1) (hZ : 0 ≤ Z)
    (hF : ∀ e ∈ 𝓔, ∀ τ, Ord e τ → F e ≤ Z * (H (e (τ 0)) * (r₁ ^ (e (τ 0) - e (τ 1)).toNat *
      r₂ ^ (e (τ 1) - e (τ 2)).toNat * r₃ ^ (e (τ 2) - e (τ 3)).toNat)))
    (hS : ∀ i, ∑ x ∈ 𝓔.image (fun e : Fin 4 → ℤ => (e i : ℤ)), H (x : ℤ) ≤ S₀) :
    ∑ e ∈ 𝓔, F e ≤ 24 * (Z * (S₀ * ((1 / (1 - r₁)) * (1 / (1 - r₂)) * (1 / (1 - r₃))))) := by
  classical
  obtain ⟨Gc, hGc⟩ : ∃ Gc, Gc = (1 / (1 - r₁)) * (1 / (1 - r₂)) * (1 / (1 - r₃)) := ⟨_, rfl⟩
  rw [← hGc]
  -- one ordering
  have one : ∀ τ : Equiv.Perm (Fin 4), ∑ e ∈ 𝓔.filter (fun e => Ord e τ), Z * (H (e (τ 0)) *
      (r₁ ^ (e (τ 0) - e (τ 1)).toNat * r₂ ^ (e (τ 1) - e (τ 2)).toNat * r₃ ^ (e (τ 2) - e (τ 3)).toNat)) ≤ Z * (S₀ * Gc) := by
    intro τ
    obtain ⟨X, hX⟩ : ∃ X : Finset ℤ, X = 𝓔.image fun e => e (τ 0) := ⟨_, rfl⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 4 → ℤ) → ℤ × ℕ × ℕ × ℕ, ∀ e, ψ e =
        (e (τ 0), (e (τ 0) - e (τ 1)).toNat, (e (τ 1) - e (τ 2)).toNat, (e (τ 2) - e (τ 3)).toNat) := ⟨_, fun _ => rfl⟩
    obtain ⟨f, hf'⟩ : ∃ f : ℤ × ℕ × ℕ × ℕ → ℝ, ∀ q, f q = H q.1 * (r₁ ^ q.2.1 * r₂ ^ q.2.2.1 * r₃ ^ q.2.2.2) :=
      ⟨_, fun _ => rfl⟩
    have hf0 : ∀ q, 0 ≤ f q := fun q => by
      rw [hf']
      exact mul_nonneg (hH _) (mul_nonneg (mul_nonneg (pow_nonneg h₁ _) (pow_nonneg h₂ _)) (pow_nonneg h₃ _))
    have hinj : Set.InjOn ψ ((𝓔.filter fun e => Ord e τ : Finset _) : Set (Fin 4 → ℤ)) := by
      intro e he e' he' h
      obtain ⟨a1, a2, a3⟩ := (mem_filter.1 (mem_coe.1 he)).2
      obtain ⟨b1, b2, b3⟩ := (mem_filter.1 (mem_coe.1 he')).2
      rw [hψ, hψ, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨c0, c1, c2, c3⟩ := h
      have d0 : e (τ 0) = e' (τ 0) := c0
      have d1 : e (τ 1) = e' (τ 1) := by omega
      have d2 : e (τ 2) = e' (τ 2) := by omega
      have d3 : e (τ 3) = e' (τ 3) := by omega
      funext i
      obtain ⟨j, rfl⟩ := τ.surjective i
      fin_cases j
      · exact d0
      · exact d1
      · exact d2
      · exact d3
    -- a box containing the image
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ e ∈ 𝓔, (e (τ 0) - e (τ 1)).toNat < N ∧ (e (τ 1) - e (τ 2)).toNat < N ∧
        (e (τ 2) - e (τ 3)).toNat < N := by
      obtain ⟨N, hN⟩ := (𝓔.image fun e => (e (τ 0) - e (τ 1)).toNat + (e (τ 1) - e (τ 2)).toNat +
        (e (τ 2) - e (τ 3)).toNat).bddAbove
      refine ⟨N + 1, fun e he => ?_⟩
      have h := hN (mem_coe.2 (mem_image_of_mem _ he))
      exact ⟨by omega, by omega, by omega⟩
    have hbox : (𝓔.filter fun e => Ord e τ).image ψ ⊆ X ×ˢ (range N ×ˢ (range N ×ˢ range N)) := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := mem_image.1 hq
      have he' := (mem_filter.1 he).1
      obtain ⟨n1, n2, n3⟩ := hN e he'
      rw [hψ, mem_product, mem_product, mem_product, hX]
      exact ⟨mem_image_of_mem _ he', mem_range.2 n1, mem_range.2 n2, mem_range.2 n3⟩
    have hsumX : ∑ x ∈ X, H x ≤ S₀ := by
      rw [hX]
      exact hS (τ 0)
    have hX0 : 0 ≤ ∑ x ∈ X, H x := sum_nonneg fun x _ => hH x
    have hG0 : 0 ≤ Gc := by
      rw [hGc]
      exact mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_pos.2 h₁').le) (one_div_nonneg.2 (sub_pos.2 h₂').le))
        (one_div_nonneg.2 (sub_pos.2 h₃').le)
    calc ∑ e ∈ 𝓔.filter (fun e => Ord e τ), Z * (H (e (τ 0)) *
          (r₁ ^ (e (τ 0) - e (τ 1)).toNat * r₂ ^ (e (τ 1) - e (τ 2)).toNat * r₃ ^ (e (τ 2) - e (τ 3)).toNat))
        = Z * ∑ e ∈ 𝓔.filter (fun e => Ord e τ), f (ψ e) := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by rw [hf', hψ]
      _ = Z * ∑ q ∈ (𝓔.filter fun e => Ord e τ).image ψ, f q := by rw [sum_image hinj]
      _ ≤ Z * ∑ q ∈ X ×ˢ (range N ×ˢ (range N ×ˢ range N)), f q :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hbox fun q _ _ => hf0 q) hZ
      _ = Z * ((∑ x ∈ X, H x) * ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, r₁ ^ i * r₂ ^ j * r₃ ^ k) := by
          rw [sum_product, sum_mul]
          refine congrArg _ (sum_congr rfl fun x _ => ?_)
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun k _ => hf' _
      _ ≤ Z * (S₀ * Gc) := by
          refine mul_le_mul_of_nonneg_left ?_ hZ
          rw [hGc] at hG0 ⊢
          exact mul_le_mul hsumX (three_gap_sum r₁ r₂ r₃ h₁ h₂ h₃ h₁' h₂' h₃' N N N)
            (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
              mul_nonneg (mul_nonneg (pow_nonneg h₁ _) (pow_nonneg h₂ _)) (pow_nonneg h₃ _)) (hX0.trans hsumX)
  -- choose an ordering for each vector
  choose ord hord using exists_ord
  calc ∑ e ∈ 𝓔, F e = ∑ τ : Equiv.Perm (Fin 4), ∑ e ∈ 𝓔.filter (fun e => ord e = τ), F e :=
        (sum_fiberwise_of_maps_to (fun e _ => mem_univ (ord e)) F).symm
    _ ≤ ∑ _τ : Equiv.Perm (Fin 4), Z * (S₀ * Gc) := by
        refine sum_le_sum fun τ _ => le_trans ?_ (one τ)
        have hsub : 𝓔.filter (fun e => ord e = τ) ⊆ 𝓔.filter fun e => Ord e τ := fun e he =>
          mem_filter.2 ⟨(mem_filter.1 he).1, by rw [← (mem_filter.1 he).2]; exact hord e⟩
        refine (sum_le_sum fun e he => hF e (mem_filter.1 he).1 τ (mem_filter.1 (hsub he)).2).trans ?_
        refine sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg hZ (mul_nonneg (hH _) ?_)
        exact mul_nonneg (mul_nonneg (pow_nonneg h₁ _) (pow_nonneg h₂ _)) (pow_nonneg h₃ _)
    _ = 24 * (Z * (S₀ * Gc)) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        norm_num [Nat.factorial]

/-! ### The sum over the bands and the path sum -/

/-- The frequency band `(u, v, λ)`: `μ = 2^{-u}`, `ν = 2^v`, `Λ = 2^λ`. -/
abbrev Band : Type := ℕ × ℕ × ℕ

/-- The total exponent of a band. -/
def bn (b : Band) : ℝ := (b.1 : ℝ) + b.2.1 + b.2.2

theorem bn_nonneg (b : Band) : 0 ≤ bn b := by
  unfold bn
  positivity

/-- **The sum over the bands** converges. -/
theorem band_sum (𝓑 : Finset Band) {κ : ℝ} (hκ : κ < 0) :
    ∑ b ∈ 𝓑, tw (κ * bn b) ≤ (1 / (1 - tw κ)) * (1 / (1 - tw κ)) * (1 / (1 - tw κ)) := by
  have hr0 : 0 ≤ tw κ := (tw_pos _).le
  have hr1 : tw κ < 1 := by
    have h := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) hκ
    exact h
  have e : ∀ b : Band, tw (κ * bn b) = tw κ ^ b.1 * tw κ ^ b.2.1 * tw κ ^ b.2.2 := by
    intro b
    unfold bn
    rw [show κ * ((b.1 : ℝ) + b.2.1 + b.2.2) = κ * b.1 + κ * b.2.1 + κ * b.2.2 by ring, tw_add, tw_add, tw_mul, tw_mul,
      tw_mul, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ b ∈ 𝓑, b.1 < n ∧ b.2.1 < n ∧ b.2.2 < n := by
    obtain ⟨n, hn⟩ := (𝓑.image fun b => b.1 + b.2.1 + b.2.2).bddAbove
    refine ⟨n + 1, fun b hb => ?_⟩
    have h := hn (mem_coe.2 (mem_image_of_mem _ hb))
    exact ⟨by omega, by omega, by omega⟩
  have hsub : 𝓑 ⊆ range n ×ˢ (range n ×ˢ range n) := fun b hb => by
    obtain ⟨h1, h2, h3⟩ := hn b hb
    exact mem_product.2 ⟨mem_range.2 h1, mem_product.2 ⟨mem_range.2 h2, mem_range.2 h3⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => (tw_pos _).le).trans ?_
  have h1 : ∑ b ∈ range n ×ˢ (range n ×ˢ range n), tw (κ * bn b) =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, tw κ ^ i * tw κ ^ j * tw κ ^ k := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_product]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => e _
  rw [h1]
  exact three_gap_sum _ _ _ hr0 hr0 hr0 hr1 hr1 hr1 n n n

/-- A gap of an ordered pair of integers as a natural number. -/
theorem gap_pow {r : ℝ} {a b : ℤ} (h : b ≤ a) : r ^ ((a : ℝ) - (b : ℝ)) = r ^ (a - b).toNat := by
  rw [← Real.rpow_natCast]
  congr 1
  have h1 : (((a - b).toNat : ℕ) : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
  have h2 : (((a - b).toNat : ℕ) : ℝ) = (a : ℝ) - b := by exact_mod_cast h1
  exact h2.symm

/-- The constant of the three gap sums. -/
def cGap (p₀ θ : ℝ) : ℝ :=
  (1 / (1 - tw ((1 - θ + θ * p₀) - 2 * (1 - θ)))) *
    (1 / (1 - tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ))))) *
      (1 / (1 - tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ)) + (1 - θ + θ * p₀))))

/-- **The path sum for one height, type and role pattern.**

`N e b g s` is the number of tested tuples in the bins `e`, the band `b`, the group `g` and the depth `s`; `m e b i g` are
the sizes `M_i^G`; `co` is the set of core roles.  `h34a, h34b` are the inequalities (34), `hsz, hcap` the bounds (28) and the
side square budget, `hE` the upper amplitude bound, and `hloss` says that the interpolated losses of (34) grow slowly. -/
theorem path_sum {Γ Sc : Type*} (G : Finset Γ) (S : Finset Sc) (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band)
    (N : (Fin 4 → ℤ) → Band → Γ → Sc → ℝ) (m : (Fin 4 → ℤ) → Band → Fin 4 → Γ → ℝ) (jm : (Fin 4 → ℤ) → Band → Γ → Fin 4)
    (co : Finset (Fin 4)) (hco : ∀ i j, i ≠ j → i ∈ co ∨ j ∈ co) {L₀ Kb : Band → ℝ} {p₀ θ κ Cp Ds Pl CL : ℝ} {Lk Dd E₀ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ : 0 < θ) (hθ1 : θ < 1 / 4) (hN : ∀ e b g s, 0 ≤ N e b g s)
    (hm : ∀ e b i g, 0 ≤ m e b i g) (hL₀ : ∀ b, 0 ≤ L₀ b) (hKb : ∀ b, 0 ≤ Kb b)
    (h34a : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ i j, i ≠ j → ∑ s ∈ S, N e b g s ≤ L₀ b * (m e b i g * m e b j g))
    (h34b : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∑ s ∈ S, N e b g s ^ p₀ ≤ Kb b * m e b (jm e b g) g ^ (2 * p₀))
    (hCp : 1 ≤ Cp) (hDs : 0 ≤ Ds) (hsz : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i, ∑ g ∈ G, m e b i g ≤ Cp * tw (-2 * (e i : ℝ)))
    (hcap : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i ∈ co, ∑ g ∈ G, m e b i g ≤ Ds) (hDd : Ds ≤ tw (2 * Dd))
    (hE : ∀ e ∈ 𝓔, ∀ i, e i ≤ E₀) (hPl : 0 ≤ Pl) (hloss : ∀ b ∈ 𝓑, L₀ b ^ (1 - θ) * Kb b ^ θ ≤ Pl * tw (κ * bn b))
    (hκ : κ < 1 - θ + θ * p₀) (hCL : 0 ≤ CL) (hLk : 1 ≤ Lk) :
    ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g ∈ G, ∑ s ∈ S,
      (CL * (tw (-((b.1 : ℝ) + Lk * b.2.1 + Lk * b.2.2)) * (tw ((e 0 : ℝ) + e 1 + e 2 + e 3) * N e b g s))) ^
        (1 - θ + θ * p₀) ≤
      CL ^ (1 - θ + θ * p₀) * (96 * Pl * Cp ^ 2 * ((E₀ + Dd + 3) * cGap p₀ θ)) *
        ((1 / (1 - tw (κ - (1 - θ + θ * p₀)))) * (1 / (1 - tw (κ - (1 - θ + θ * p₀)))) *
          (1 / (1 - tw (κ - (1 - θ + θ * p₀))))) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - θ + θ * p₀ := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    nlinarith [mul_pos hθ hp₀]
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin 4 → ℤ) → Band → ℝ, ∀ e b, Y e b = ∑ g ∈ G, ∑ s ∈ S, N e b g s ^ p := ⟨_, fun _ _ => rfl⟩
  have hY0 : ∀ e b, 0 ≤ Y e b := fun e b => by
    rw [hY]
    exact sum_nonneg fun g _ => sum_nonneg fun s _ => Real.rpow_nonneg (hN _ _ _ _) _
  have hratio := amplitude_gap_ratios p₀ θ hp₀ hp₁ hθ hθ1
  obtain ⟨⟨ra0, ra1⟩, ⟨rb0, rb1⟩, ⟨rc0, rc1⟩⟩ := hratio
  have h1θ : 0 ≤ 1 - θ := by linarith
  -- one band
  have band : ∀ b ∈ 𝓑, ∑ e ∈ 𝓔, tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b ≤
      24 * ((4 * (Pl * tw (κ * bn b)) * Cp ^ 2) * ((E₀ + Dd + 3) * cGap p₀ θ)) := by
    intro b hb
    have hW : 0 ≤ Pl * tw (κ * bn b) := mul_nonneg hPl (tw_pos _).le
    refine bins_sum 𝓔 (fun e => tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b) (H := fun x => hf Ds x ^ (1 - θ))
      (fun x => Real.rpow_nonneg (hf_nonneg hDs x) _) ra0 rb0 rc0 ra1 rb1 rc1
      (mul_nonneg (mul_nonneg (by norm_num) hW) (sq_nonneg _)) (fun e he τ hτ => ?_) (fun i => ?_)
    · obtain ⟨o1, o2, o3⟩ := hτ
      have o1' : (e (τ 1) : ℝ) ≤ e (τ 0) := by exact_mod_cast o1
      have o2' : (e (τ 2) : ℝ) ≤ e (τ 1) := by exact_mod_cast o2
      have o3' : (e (τ 3) : ℝ) ≤ e (τ 2) := by exact_mod_cast o3
      have hne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
      -- interpolation and the group sum
      have hg := core_groups G S (N e b) (m e b) (τ 0) (τ 1) (jm e b) (fun g _ s _ => hN e b g s) (fun i g _ => hm e b i g)
        (hL₀ b) (hKb b) hp₀.le hθ.le (by linarith) (fun g hg => h34a e he b hb g hg _ _ hne) (h34b e he b hb)
      have hA0 : ∀ i, 0 ≤ ∑ g ∈ G, m e b i g := fun i => sum_nonneg fun g _ => hm e b i g
      have hYb : Y e b ≤ Pl * tw (κ * bn b) * ∑ i : Fin 4, (∑ g ∈ G, m e b (τ 0) g) ^ (1 - θ) *
          (∑ g ∈ G, m e b (τ 1) g) ^ (1 - θ) * (∑ g ∈ G, m e b (τ i) g) ^ (2 * p₀ * θ) := by
        rw [hY, hp, Equiv.sum_comp τ fun i => (∑ g ∈ G, m e b (τ 0) g) ^ (1 - θ) *
          (∑ g ∈ G, m e b (τ 1) g) ^ (1 - θ) * (∑ g ∈ G, m e b i g) ^ (2 * p₀ * θ)]
        refine hg.trans (mul_le_mul_of_nonneg_right (hloss b hb) (sum_nonneg fun i _ => ?_))
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hA0 _) _) (Real.rpow_nonneg (hA0 _) _)) (Real.rpow_nonneg (hA0 _) _)
      have h1 := one_bin (A := fun i => ∑ g ∈ G, m e b (τ i) g) (x := fun i => (e (τ i) : ℝ)) hCp hDs hp₀ hp₁ hθ hθ1 o1'
        (fun i => by
          show (e (τ 3) : ℝ) ≤ e (τ i)
          fin_cases i
          · exact o3'.trans (o2'.trans o1')
          · exact o3'.trans o2'
          · exact o3'
          · exact le_rfl)
        (fun i => hA0 (τ i)) (fun i => hsz e he b hb (τ i))
        ((hco _ _ hne).imp (fun h => hcap e he b hb _ h) fun h => hcap e he b hb _ h) hW hYb
      have hperm : (e 0 : ℝ) + e 1 + e 2 + e 3 = (e (τ 0) : ℝ) + e (τ 1) + e (τ 2) + e (τ 3) := by
        have h2 := Equiv.sum_comp τ fun i => (e i : ℝ)
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at h2
        exact h2.symm
      show tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b ≤ _
      rw [hperm, hp]
      refine h1.trans (le_of_eq ?_)
      show 4 * (Pl * tw (κ * bn b)) * Cp ^ 2 * (hf Ds (e (τ 0) : ℝ) ^ (1 - θ) *
        (tw ((1 - θ + θ * p₀) - 2 * (1 - θ)) ^ ((e (τ 0) : ℝ) - (e (τ 1) : ℝ)) *
          tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ))) ^ ((e (τ 1) : ℝ) - (e (τ 2) : ℝ)) *
            tw (((1 - θ + θ * p₀) - 2 * (1 - θ)) + ((1 - θ + θ * p₀) - 2 * (1 - θ)) + (1 - θ + θ * p₀)) ^
              ((e (τ 2) : ℝ) - (e (τ 3) : ℝ)))) = _
      rw [gap_pow o1, gap_pow o2, gap_pow o3]
    · refine shift_sum hDs hDd (by linarith) hθ.le _ fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact hE e he i
  -- one term
  have term : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∑ g ∈ G, ∑ s ∈ S,
      (CL * (tw (-((b.1 : ℝ) + Lk * b.2.1 + Lk * b.2.2)) * (tw ((e 0 : ℝ) + e 1 + e 2 + e 3) * N e b g s))) ^ p ≤
        CL ^ p * (tw (-p * bn b) * (tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b)) := by
    intro e _ b _
    rw [hY, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hn := hN e b g s
    have hLR : (1 : ℝ) ≤ Lk := by exact_mod_cast hLk
    rw [Real.mul_rpow hCL (mul_nonneg (tw_pos _).le (mul_nonneg (tw_pos _).le hn)),
      Real.mul_rpow (tw_pos _).le (mul_nonneg (tw_pos _).le hn), Real.mul_rpow (tw_pos _).le hn, ← tw_mul, ← tw_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCL _)
    have e1 : ((e 0 : ℝ) + e 1 + e 2 + e 3) * p = p * ((e 0 : ℝ) + e 1 + e 2 + e 3) := mul_comm _ _
    rw [e1]
    refine mul_le_mul_of_nonneg_right (tw_mono ?_) (mul_nonneg (tw_pos _).le (Real.rpow_nonneg hn _))
    unfold bn
    have g1 : (b.2.1 : ℝ) ≤ Lk * b.2.1 := le_mul_of_one_le_left (Nat.cast_nonneg _) hLR
    have g2 : (b.2.2 : ℝ) ≤ Lk * b.2.2 := le_mul_of_one_le_left (Nat.cast_nonneg _) hLR
    nlinarith [mul_le_mul_of_nonneg_left g1 hp0.le, mul_le_mul_of_nonneg_left g2 hp0.le]
  rw [← hp]
  have hCp0 : 0 ≤ CL ^ p := Real.rpow_nonneg hCL _
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 96 * Pl * Cp ^ 2 * ((E₀ + Dd + 3) * cGap p₀ θ) := ⟨_, rfl⟩
  have hcG : 0 ≤ cGap p₀ θ := mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_pos.2 ra1).le)
    (one_div_nonneg.2 (sub_pos.2 rb1).le)) (one_div_nonneg.2 (sub_pos.2 rc1).le)
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPl) (sq_nonneg _)) (mul_nonneg (by positivity) hcG)
  rw [← hZ]
  calc _ ≤ ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, CL ^ p * (tw (-p * bn b) * (tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b)) :=
        sum_le_sum fun e he => sum_le_sum fun b hb => term e he b hb
    _ = ∑ b ∈ 𝓑, CL ^ p * (tw (-p * bn b) * ∑ e ∈ 𝓔, tw (p * ((e 0 : ℝ) + e 1 + e 2 + e 3)) * Y e b) := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, mul_sum]
    _ ≤ ∑ b ∈ 𝓑, CL ^ p * (Z * tw ((κ - p) * bn b)) := by
        refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ hCp0
        refine (mul_le_mul_of_nonneg_left (band b hb) (tw_pos _).le).trans (le_of_eq ?_)
        have e2 : tw ((κ - p) * bn b) = tw (-p * bn b) * tw (κ * bn b) := by
          rw [← tw_add]
          congr 1
          ring
        rw [e2, hZ]
        ring
    _ = CL ^ p * Z * ∑ b ∈ 𝓑, tw ((κ - p) * bn b) := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (band_sum 𝓑 (by rw [hp]; linarith)) (mul_nonneg hCp0 hZ0)

end

end TrilinearHilbert.Manuscript.Core
