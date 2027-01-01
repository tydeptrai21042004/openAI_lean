/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.Lemma8_11_and_8_12
import TrilinearHilbert.Section08.Proposition8_9
import TrilinearHilbert.Section09.Equation29
import TrilinearHilbert.Section09.Proposition9_2
import TrilinearHilbert.Section09.Proposition9_3_GroupSums

/-!
# Proposition 9.3: the statement; configurations and top counts

## Contents

1. Proposition 9.3 (pp. 89-90): the powered estimate for the core terms
2. Equation (33) (p. 81): from the frequency tests to the binned expansion
3. The label tuples of (33) satisfy the hypotheses of Proposition 9.2 (pp. 79-82, 87)
4. Proposition 8.12 and Proposition 9.2 in Proposition 9.3 (pp. 88-90)
-/

/-!
# Proposition 9.3 (pp. 89-90): the powered estimate for the core terms

* `poly_exp`, `loss_bound` — the losses in (34) are absorbed by the kernel factor `(μ ν^{-L} Λ^{-L})^p`;
* `powered_max` — the second inequality of (34) with `M' = max_i M_i^G` attained at a role;
* `core_spatial` — the cell minimum, the powers and the path integral; the base point of a cell is arbitrary;
* **`prop_9_3`** — equation (37).
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory

noncomputable section

/-! ### The losses -/

/-- A power of `1 + n` against a small exponential. -/
theorem poly_exp (c : ℕ) {n : ℝ} (hn : 0 ≤ n) : (1 + n) ^ c ≤ (16 * (c : ℝ) + 1) ^ c * tw (1 / 8 * n) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 16 * c + 1 := ⟨_, rfl⟩
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hM1 : 1 ≤ M := by
    rw [hM]
    linarith
  have hM0 : 0 < M := by linarith
  rw [← hM]
  have h1 : 1 + n ≤ M * tw (2 * n / M) := by
    have h2 : 1 + n / M ≤ Real.exp (n / M) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h3 : Real.exp (n / M) ≤ tw (2 * n / M) := by
      show Real.exp (n / M) ≤ (2 : ℝ) ^ (2 * n / M)
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.2 ?_
      have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h5 : 0 ≤ 2 * n / M := div_nonneg (by linarith) hM0.le
      calc n / M = 1 / 2 * (2 * n / M) := by ring
        _ ≤ Real.log 2 * (2 * n / M) := mul_le_mul_of_nonneg_right h4 h5
    calc 1 + n ≤ M + n := by linarith
      _ = M * (1 + n / M) := by rw [mul_add, mul_one, mul_div_cancel₀ n hM0.ne']
      _ ≤ M * tw (2 * n / M) := mul_le_mul_of_nonneg_left (h2.trans h3) hM0.le
  calc (1 + n) ^ c ≤ (M * tw (2 * n / M)) ^ c := pow_le_pow_left₀ (by linarith) h1 c
    _ = M ^ c * tw (2 * n / M * c) := by rw [mul_pow, tw_mul, Real.rpow_natCast]
    _ ≤ M ^ c * tw (1 / 8 * n) := by
        refine mul_le_mul_of_nonneg_left (tw_mono ?_) (pow_nonneg hM0.le c)
        have h6 : 2 * n / M * c = 2 * n * c / M := by ring
        rw [h6, div_le_iff₀ hM0, hM]
        nlinarith [mul_nonneg hn hc]

/-- **The interpolated loss.**  `L₀ ≤ P (1 + n)^c` and `K ≤ P 2^{c n}` for the band exponent `n = u + v + λ`; if
`c θ ≤ 1/8` the interpolated loss is at most `P² (16 c + 1)^c 2^{n/4}`. -/
theorem loss_bound {L₀ Kb Pc θ n : ℝ} {c : ℕ} (hPc : 1 ≤ Pc) (hn : 0 ≤ n) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hcθ : (c : ℝ) * θ ≤ 1 / 8) (h0 : 0 ≤ L₀) (h0' : 0 ≤ Kb) (hL : L₀ ≤ Pc * (1 + n) ^ c) (hK : Kb ≤ Pc * tw (c * n)) :
    L₀ ^ (1 - θ) * Kb ^ θ ≤ Pc ^ 2 * (16 * (c : ℝ) + 1) ^ c * tw (1 / 4 * n) := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hPc0 : 0 ≤ Pc := zero_le_one.trans hPc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (16 * (c : ℝ) + 1) ^ c := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact one_le_pow₀ (by linarith)
  have h1 := poly_exp c hn
  rw [← hM] at h1 ⊢
  have ht : 1 ≤ tw (1 / 8 * n) := by
    rw [← tw_zero]
    exact tw_mono (by positivity)
  obtain ⟨X, hX⟩ : ∃ X, X = Pc * (M * tw (1 / 8 * n)) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le hPc (one_le_mul_of_one_le_of_one_le hM1 ht)
  have h2 : L₀ ^ (1 - θ) ≤ X := by
    have h3 : L₀ ≤ X := by
      rw [hX]
      exact hL.trans (mul_le_mul_of_nonneg_left h1 hPc0)
    calc L₀ ^ (1 - θ) ≤ X ^ (1 - θ) := Real.rpow_le_rpow h0 h3 (by linarith)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have h4 : Kb ^ θ ≤ Pc * tw (1 / 8 * n) := by
    calc Kb ^ θ ≤ (Pc * tw (c * n)) ^ θ := Real.rpow_le_rpow h0' hK hθ
      _ = Pc ^ θ * tw (c * n * θ) := by rw [Real.mul_rpow hPc0 (tw_pos _).le, ← tw_mul]
      _ ≤ Pc * tw (1 / 8 * n) := by
          refine mul_le_mul ?_ (tw_mono ?_) (tw_pos _).le hPc0
          · calc Pc ^ θ ≤ Pc ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPc hθ1
              _ = Pc := Real.rpow_one Pc
          · calc (c : ℝ) * n * θ = c * θ * n := by ring
              _ ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hcθ hn
  calc L₀ ^ (1 - θ) * Kb ^ θ ≤ X * (Pc * tw (1 / 8 * n)) :=
        mul_le_mul h2 h4 (Real.rpow_nonneg h0' _) (zero_le_one.trans hX1)
    _ = Pc ^ 2 * M * (tw (1 / 8 * n) * tw (1 / 8 * n)) := by
        rw [hX]
        ring
    _ = Pc ^ 2 * M * tw (1 / 4 * n) := by
        rw [← tw_add]
        congr 2
        ring

/-- **The maximum is attained at a role**, and it is at least one unless all counts vanish. -/
theorem powered_max {Sc : Type*} (S : Finset Sc) (N : Sc → ℝ) (hN : ∀ s ∈ S, 0 ≤ N s) {sz : Fin 4 → ℝ} {L₀ Kb p₀ : ℝ}
    (hp₀ : 0 < p₀) (hsz : ∀ i, 0 ≤ sz i) (hKb : 0 ≤ Kb)
    -- a core role: its size is a natural number
    (hint : ∃ i, ∃ n : ℕ, sz i = n) (h₁ : ∀ i j, i ≠ j → ∑ s ∈ S, N s ≤ L₀ * (sz i * sz j))
    (h₂ : ∀ M : ℝ, 1 ≤ M → (∀ i, sz i ≤ M) → ∑ s ∈ S, N s ^ p₀ ≤ Kb * (M ^ 2) ^ p₀) :
    ∃ j, ∑ s ∈ S, N s ^ p₀ ≤ Kb * sz j ^ (2 * p₀) := by
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin 4)) sz ⟨0, mem_univ 0⟩
  refine ⟨j, ?_⟩
  rcases le_or_gt 1 (sz j) with h | h
  · refine (h₂ (sz j) h fun i => hj i (mem_univ i)).trans (le_of_eq ?_)
    rw [Real.rpow_mul (hsz j), Real.rpow_two]
  · obtain ⟨i, n, hn⟩ := hint
    have h3 : sz i = 0 := by
      have h4 : (n : ℝ) < 1 := by
        rw [← hn]
        exact (hj i (mem_univ i)).trans_lt h
      have h5 : n = 0 := by
        have h6 : n < 1 := by exact_mod_cast h4
        omega
      rw [hn, h5, Nat.cast_zero]
    obtain ⟨i', hi'⟩ : ∃ i' : Fin 4, i ≠ i' := by
      by_cases h0 : i = 0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, h0⟩
    have h7 := h₁ i i' hi'
    rw [h3, zero_mul, mul_zero] at h7
    have h8 : ∀ s ∈ S, N s = 0 := (sum_eq_zero_iff_of_nonneg hN).1 (le_antisymm h7 (sum_nonneg hN))
    have h9 : ∑ s ∈ S, N s ^ p₀ = 0 := sum_eq_zero fun s hs => by rw [h8 s hs, Real.zero_rpow hp₀.ne']
    rw [h9]
    exact mul_nonneg hKb (Real.rpow_nonneg (hsz j) _)

/-! ### The cell minimum and the path integral -/

/-- **From the path bound to the spatial sum.**  At every point `x` of a cell `I` one has `|z_I| ≤ ∑_q a_I(x, q) + err_I`; the
principal contributions may depend on the base point, and no measurability of them is needed. -/
theorem core_spatial {Ω Cell Q : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (qs : Finset Q) (z : Cell → ℂ) (a : Cell → Ω → Q → ℝ) (err : Cell → ℝ) {η p K : ℝ} (hη : 0 < η)
    (hp : 0 < p) (hp1 : p ≤ 1) (hm : ∀ i ∈ cells, MeasurableSet (J i)) (he : ∀ i ∈ cells, 0 ≤ err i)
    (ha : ∀ i ∈ cells, ∀ x ∈ J i, ∀ q ∈ qs, 0 ≤ a i x q) (hK : 0 ≤ K)
    (hz : ∀ i ∈ cells, ∀ x ∈ J i, ‖z i‖ ≤ ∑ q ∈ qs, a i x q + err i)
    (hpath : ∀ᵐ x ∂μ, ∀ S : Finset Cell, S ⊆ cells → (∀ i ∈ S, x ∈ J i) → ∑ i ∈ S, ∑ q ∈ qs, a i x q ^ p ≤ K) :
    ∑ i ∈ cells, (μ (J i)).toReal * min η ‖z i‖ ≤
      η ^ (1 - p) * K * (μ Set.univ).toReal + ∑ i ∈ cells, (μ (J i)).toReal * err i := by
  classical
  have hη' : 0 < η ^ (1 - p) := Real.rpow_pos_of_pos hη _
  -- the part of a cell value paid by the principal contributions
  obtain ⟨v, hv⟩ : ∃ v : Cell → ℝ, ∀ i, v i = max 0 (min η ‖z i‖ - err i) / η ^ (1 - p) := ⟨_, fun _ => rfl⟩
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    rw [hv]
    exact div_nonneg (le_max_left _ _) hη'.le
  have h1 : ∀ i ∈ cells, ∀ x ∈ J i, v i ≤ ∑ q ∈ qs, a i x q ^ p := by
    intro i hi x hx
    have h2 : min η ‖z i‖ ≤ η ^ (1 - p) * (∑ q ∈ qs, a i x q ^ p) + err i :=
      (min_le_min le_rfl (hz i hi x hx)).trans
        (cell_powered qs (a i x) η p (err i) hη hp hp1 (ha i hi x hx) (he i hi))
    have h3 : 0 ≤ ∑ q ∈ qs, a i x q ^ p := sum_nonneg fun q hq => Real.rpow_nonneg (ha i hi x hx q hq) _
    rw [hv, div_le_iff₀ hη', mul_comm]
    exact max_le (mul_nonneg hη'.le h3) (by linarith)
  have h4 : ∀ᵐ x ∂μ, ∑ i ∈ cells, (J i).indicator (fun _ : Ω => v i) x ≤ K := by
    filter_upwards [hpath] with x hx
    have h5 := hx (cells.filter fun i => x ∈ J i) (filter_subset _ _) fun i hi => (mem_filter.1 hi).2
    refine le_trans ?_ h5
    rw [sum_filter]
    refine sum_le_sum fun i hi => ?_
    by_cases h : x ∈ J i
    · rw [Set.indicator_of_mem h, if_pos h]
      exact h1 i hi x h
    · rw [Set.indicator_of_notMem h, if_neg h]
  have h6 := integrated_core_budget μ cells J v K hm
    (fun i hi => (integrable_const (v i)).indicator (hm i hi)) h4
  calc ∑ i ∈ cells, (μ (J i)).toReal * min η ‖z i‖
      ≤ ∑ i ∈ cells, (η ^ (1 - p) * ((μ (J i)).toReal * v i) + (μ (J i)).toReal * err i) := by
        refine sum_le_sum fun i hi => ?_
        have h7 : min η ‖z i‖ ≤ η ^ (1 - p) * v i + err i := by
          rw [hv, mul_div_cancel₀ _ hη'.ne']
          linarith [le_max_right 0 (min η ‖z i‖ - err i)]
        calc (μ (J i)).toReal * min η ‖z i‖ ≤ (μ (J i)).toReal * (η ^ (1 - p) * v i + err i) :=
              mul_le_mul_of_nonneg_left h7 ENNReal.toReal_nonneg
          _ = _ := by ring
    _ = η ^ (1 - p) * ∑ i ∈ cells, (μ (J i)).toReal * v i + ∑ i ∈ cells, (μ (J i)).toReal * err i := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ η ^ (1 - p) * (K * (μ Set.univ).toReal) + ∑ i ∈ cells, (μ (J i)).toReal * err i :=
        add_le_add (mul_le_mul_of_nonneg_left h6 hη'.le) le_rfl
    _ = _ := by ring

/-- The constant of one height, type and pattern. -/
def cQ (p₀ θ CL Pl Cp : ℝ) (E₀ Dd : ℕ) : ℝ :=
  CL ^ (1 - θ + θ * p₀) * (96 * Pl * Cp ^ 2 * ((E₀ + Dd + 3) * cGap p₀ θ)) *
    ((1 / (1 - tw (1 / 4 - (1 - θ + θ * p₀)))) * (1 / (1 - tw (1 / 4 - (1 - θ + θ * p₀)))) *
      (1 / (1 - tw (1 / 4 - (1 - θ + θ * p₀)))))

/-- **The data at one path point** for one height, type and role pattern: the counts and sizes in all bins, bands and groups,
with (34), (28), the side square budget and the losses. -/
structure Pt {Γ : Type*} (G : Finset Γ) (S : Finset ℕ) (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band) (p₀ θ Cp Ds Pl : ℝ)
    (E₀ Dd : ℕ) (N : (Fin 4 → ℤ) → Band → Γ → ℕ → ℝ) : Prop where
  N0 : ∀ e b g s, 0 ≤ N e b g s
  ex : ∃ (co : Finset (Fin 4)) (m : (Fin 4 → ℤ) → Band → Fin 4 → Γ → ℝ) (jm : (Fin 4 → ℤ) → Band → Γ → Fin 4)
    (L₀ Kb : Band → ℝ), (∀ i j, i ≠ j → i ∈ co ∨ j ∈ co) ∧ (∀ e b i g, 0 ≤ m e b i g) ∧ (∀ b, 0 ≤ L₀ b) ∧ (∀ b, 0 ≤ Kb b) ∧
      (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ i j, i ≠ j → ∑ s ∈ S, N e b g s ≤ L₀ b * (m e b i g * m e b j g)) ∧
      (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∑ s ∈ S, N e b g s ^ p₀ ≤ Kb b * m e b (jm e b g) g ^ (2 * p₀)) ∧
      (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i, ∑ g ∈ G, m e b i g ≤ Cp * tw (-2 * (e i : ℝ))) ∧
      (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i ∈ co, ∑ g ∈ G, m e b i g ≤ Ds) ∧
      (∀ b ∈ 𝓑, L₀ b ^ (1 - θ) * Kb b ^ θ ≤ Pl * tw (1 / 4 * bn b))

/-- The principal contribution (33) of one configuration. -/
def prin (CL : ℝ) (Lk : ℕ) (N : (Fin 4 → ℤ) → Band → ℕ → ℝ) (e : Fin 4 → ℤ) (b : Band) (s : ℕ) : ℝ :=
  CL * (tw (-((b.1 : ℝ) + Lk * b.2.1 + Lk * b.2.2)) * (tw ((e 0 : ℝ) + e 1 + e 2 + e 3) * N e b s))

theorem prin_nonneg {CL : ℝ} (hCL : 0 ≤ CL) {Lk : ℕ} {N : (Fin 4 → ℤ) → Band → ℕ → ℝ} {e : Fin 4 → ℤ} {b : Band} {s : ℕ}
    (hN : 0 ≤ N e b s) : 0 ≤ prin CL Lk N e b s :=
  mul_nonneg hCL (mul_nonneg (tw_pos _).le (mul_nonneg (tw_pos _).le hN))

/-- **Proposition 9.3**, equation (37).  `Ty` is the finite set of heights, types, role patterns and retained leaves; the cells
of one depth are disjoint; `N t x e b g s` is the number of tested tuples at the point `x`.  With `ε = θ (1 - p₀)` the sum of
`|I| min(η, |z_I|)` is at most `η^ε #Ty cQ |R|` plus the errors, which are not powered. -/
theorem prop_9_3 {Ω Cell Ty Γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (dep : Cell → ℕ) (tys : Finset Ty) (G : Finset Γ) (S : Finset ℕ) (𝓔 : Finset (Fin 4 → ℤ))
    (𝓑 : Finset Band) (N : Ty → Ω → (Fin 4 → ℤ) → Band → Γ → ℕ → ℝ) (z : Cell → ℂ) (err : Cell → ℝ)
    {η p₀ θ CL Cp Ds Pl : ℝ} {Lk E₀ Dd : ℕ} (hη : 0 < η) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ : 0 < θ) (hθ1 : θ < 1 / 4)
    (hCL : 0 ≤ CL) (hCp : 1 ≤ Cp) (hDs : 0 ≤ Ds) (hPl : 0 ≤ Pl) (hLk : 1 ≤ Lk) (hDd : Ds ≤ tw (2 * Dd))
    (hE : ∀ e ∈ 𝓔, ∀ i, e i ≤ E₀) (hm : ∀ i ∈ cells, MeasurableSet (J i)) (he : ∀ i ∈ cells, 0 ≤ err i)
    (hdS : ∀ i ∈ cells, dep i ∈ S)
    -- two cells of one depth with a common point coincide
    (hdis : ∀ i ∈ cells, ∀ i' ∈ cells, ∀ x, x ∈ J i → x ∈ J i' → dep i = dep i' → i = i')
    (hN : ∀ t ∈ tys, ∀ x, Pt G S 𝓔 𝓑 p₀ θ Cp Ds Pl E₀ Dd (N t x))
    -- the frequency tests and the binning, equation (33)
    (hz : ∀ i ∈ cells, ∀ x ∈ J i, ‖z i‖ ≤ ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g ∈ G,
      prin CL Lk (fun e b s => N t x e b g s) e b (dep i) + err i) :
    ∑ i ∈ cells, (μ (J i)).toReal * min η ‖z i‖ ≤
      η ^ (θ * (1 - p₀)) * (tys.card * cQ p₀ θ CL Pl Cp E₀ Dd) * (μ Set.univ).toReal +
        ∑ i ∈ cells, (μ (J i)).toReal * err i := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - θ + θ * p₀ := ⟨_, rfl⟩
  have hexp := amplitude_exponents p₀ θ hp₀ hp₁ hθ hθ1
  have hp23 : 2 / 3 < p := by
    rw [hp]
    exact hexp.2.2.2.2
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by
    rw [hp]
    nlinarith [mul_pos hθ (sub_pos.2 hp₁)]
  -- the bound for one type at one point
  have one : ∀ t ∈ tys, ∀ x, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g ∈ G, ∑ s ∈ S, prin CL Lk (fun e b s => N t x e b g s) e b s ^ p ≤
      cQ p₀ θ CL Pl Cp E₀ Dd := by
    intro t ht x
    obtain ⟨N0, co, m, jm, L₀, Kb, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hN t ht x
    rw [hp]
    exact path_sum G S 𝓔 𝓑 (N t x) m jm co a1 hp₀ hp₁ hθ hθ1 N0 a2 a3 a4 a5 a6 hCp hDs a7 a8 hDd hE hPl a9
      (by rw [← hp]; linarith) hCL hLk
  -- the constant is nonnegative as soon as there is a type
  have hK : 0 ≤ (tys.card : ℝ) * cQ p₀ θ CL Pl Cp E₀ Dd := by
    rcases tys.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    · by_cases hΩ : Nonempty Ω
      · obtain ⟨x⟩ := hΩ
        refine mul_nonneg (Nat.cast_nonneg _) (le_trans ?_ (one t ht x))
        exact sum_nonneg fun e _ => sum_nonneg fun b _ => sum_nonneg fun g _ => sum_nonneg fun s _ =>
          Real.rpow_nonneg (prin_nonneg hCL ((hN t ht x).N0 e b g s)) _
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        obtain ⟨⟨_, ra1⟩, ⟨_, rb1⟩, ⟨_, rc1⟩⟩ := amplitude_gap_ratios p₀ θ hp₀ hp₁ hθ hθ1
        have hG : 0 ≤ cGap p₀ θ := mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_pos.2 ra1).le)
          (one_div_nonneg.2 (sub_pos.2 rb1).le)) (one_div_nonneg.2 (sub_pos.2 rc1).le)
        have hb : 0 ≤ 1 / (1 - tw (1 / 4 - (1 - θ + θ * p₀))) := by
          refine one_div_nonneg.2 (sub_pos.2 ?_).le
          refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
          rw [← hp]
          linarith
        unfold cQ
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hCL _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPl)
          (sq_nonneg _)) (mul_nonneg (by positivity) hG))) (mul_nonneg (mul_nonneg hb hb) hb)
  -- the configurations
  obtain ⟨qs, hqs⟩ : ∃ qs : Finset (Ty × (Fin 4 → ℤ) × Band × Γ), qs = tys ×ˢ (𝓔 ×ˢ (𝓑 ×ˢ G)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Cell → Ω → (Ty × (Fin 4 → ℤ) × Band × Γ) → ℝ, ∀ i x q, a i x q =
      prin CL Lk (fun e b s => N q.1 x e b q.2.2.2 s) q.2.1 q.2.2.1 (dep i) := ⟨_, fun _ _ _ => rfl⟩
  have hqsum : ∀ f : (Ty × (Fin 4 → ℤ) × Band × Γ) → ℝ, ∑ q ∈ qs, f q =
      ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g ∈ G, f (t, e, b, g) := by
    intro f
    rw [hqs, sum_product]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_product]
  have h := core_spatial μ cells J qs z a err hη hp0 hp1 hm he (fun i _ x _ q hq => by
      rw [ha]
      rw [hqs, mem_product] at hq
      exact prin_nonneg hCL ((hN q.1 hq.1 x).N0 _ _ _ _)) hK (fun i hi x hx => by
      refine (hz i hi x hx).trans (le_of_eq ?_)
      rw [hqsum]
      refine congrArg (· + err i) (sum_congr rfl fun t _ => sum_congr rfl fun e _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun g _ => ?_)
      rw [ha]) (Filter.Eventually.of_forall fun x T hT hx => by
      -- the cells through `x` are determined by their depths
      have hinj : Set.InjOn dep (T : Set Cell) := fun i hi i' hi' h =>
        hdis i (hT hi) i' (hT hi') x (hx i hi) (hx i' hi') h
      have hsub : T.image dep ⊆ S := fun s hs => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
        exact hdS i (hT hi)
      calc ∑ i ∈ T, ∑ q ∈ qs, a i x q ^ p = ∑ q ∈ qs, ∑ i ∈ T, a i x q ^ p := sum_comm
        _ ≤ ∑ q ∈ qs, ∑ s ∈ S, prin CL Lk (fun e b s => N q.1 x e b q.2.2.2 s) q.2.1 q.2.2.1 s ^ p := by
            refine sum_le_sum fun q hq => ?_
            rw [hqs, mem_product] at hq
            have h1 : ∑ i ∈ T, a i x q ^ p =
                ∑ s ∈ T.image dep, prin CL Lk (fun e b s => N q.1 x e b q.2.2.2 s) q.2.1 q.2.2.1 s ^ p := by
              rw [sum_image hinj]
              exact sum_congr rfl fun i _ => by rw [ha]
            rw [h1]
            exact sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
              Real.rpow_nonneg (prin_nonneg hCL ((hN q.1 hq.1 x).N0 _ _ _ _)) _
        _ = ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g ∈ G, ∑ s ∈ S, prin CL Lk (fun e b s => N t x e b g s) e b s ^ p := hqsum _
        _ ≤ ∑ _t ∈ tys, cQ p₀ θ CL Pl Cp E₀ Dd := sum_le_sum fun t ht => one t ht x
        _ = tys.card * cQ p₀ θ CL Pl Cp E₀ Dd := by rw [sum_const, nsmul_eq_mul])
  have e1 : 1 - p = θ * (1 - p₀) := by
    rw [hp]
    ring
  rw [e1] at h
  exact h

end

end TrilinearHilbert.Manuscript.Core

/-!
# Equation (33) (p. 81): from the frequency tests to the binned expansion

* `weight_n` — the weight of a pure tuple at a fixed number of failures;
* **`eq_33`** — the first-success rule, the tests of all component tuples and the moments of the masks: the form is bounded by the
  sum over final heights and component tuples of `C κ_F ∏ σ_{F_j}`, plus the absolute errors, which do not pay for the number
  of failure masks;
* `bin_exp` — the dyadic bin of a positive number;
* **`bin_sum`** — the grouping of the component tuples into amplitude bins and frequency bands.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Mask1
open scoped Classical

noncomputable section

/-! ### The first-success expansion -/

variable {m : ℕ} {Hh : Type*} {Hs : Finset Hh}

/-- The total weight of a tuple among the terms with `n` failures. -/
theorem weight_n (hne : Hs.Nonempty) (n : ℕ) (good : Fin m → Hh → Prop) :
    ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs, wt Hs n * ∏ j, mk (good j) φ η h j =
      (frac Hs fun h => ¬ ∀ j, good j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good j h) := by
  have hw : wt Hs n * ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (∏ i, ind (¬ ∀ j, good j (η i))) * ind (∀ j, good j h) =
      (frac Hs fun h => ¬ ∀ j, good j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good j h) :=
    success_weight hne n fun h => ∀ j, good j h
  rw [← hw, sum_comm, mul_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mask_split, mul_sum]

/-- **Equation (33), before the binning.**

* `S` is the finite set of pure tuples of core modes, `Gv τ` the value of the form on `τ`, `Gm τ` its absolute coefficient;
* at a final height `h` the tuples are grouped into component tuples `F ∈ Fs h` by `cl h`;
* `htest` is the frequency test of the tuple `F` for a fixed assignment and history, with amplitudes `a`;
* `ha2` is the second moment bound of the amplitudes, from (30) and the coherence of the predicates. -/
theorem eq_33 (hne : Hs.Nonempty) (hm : 2 ≤ m) {Tt Fc : Type*} (S : Finset Tt) (good : Tt → Fin m → Hh → Prop)
    (Gv : Tt → ℂ) (Gm : Tt → ℝ) (hGm : ∀ τ ∈ S, 0 ≤ Gm τ) (hlt : ∀ τ ∈ S, (frac Hs fun h => ¬ ∀ j, good τ j h) < 1)
    (Fs : Hh → Finset Fc) (cl : Hh → Tt → Fc) (hcl : ∀ h ∈ Hs, ∀ τ ∈ S, cl h τ ∈ Fs h) {Ct ε δ : ℝ} (hCt : 0 ≤ Ct)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hsm : (m : ℝ) * δ ^ ((1 : ℝ) / m) ≤ 1 / 2) (κ : Hh → Fc → ℝ) (hκ : ∀ h F, 0 ≤ κ h F)
    (σ : Hh → Fc → Fin m → ℝ) (hσ : ∀ h F j, 0 ≤ σ h F j)
    (a : ∀ n : ℕ, (Fin n → Fin m) → Hh → Fc → Fin m → (Fin n → Hh) → ℝ)
    (ha0 : ∀ n φ h F j, ∀ η ∈ hist Hs n, 0 ≤ a n φ h F j η)
    (ha1 : ∀ n φ, ∀ h ∈ Hs, ∀ F ∈ Fs h, ∀ j, ∀ η ∈ hist Hs n, a n φ h F j η ≤ σ h F j)
    (ha2 : ∀ n φ, ∀ h ∈ Hs, ∀ F ∈ Fs h, ∀ j,
      ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, a n φ h F j η ^ 2 ≤ δ ^ nj φ j * σ h F j ^ 2)
    (htest : ∀ n φ, ∀ h ∈ Hs, ∀ F ∈ Fs h, ∀ η ∈ hist Hs n,
      ‖∑ τ ∈ S.filter (fun τ => cl h τ = F), ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * Gv τ‖ ≤
        Ct * κ h F * ∏ j, a n φ h F j η + ε * ∑ τ ∈ S.filter (fun τ => cl h τ = F), (∏ j, mk (good τ j) φ η h j) * Gm τ) :
    ‖∑ τ ∈ S, Gv τ‖ ≤ 2 * Ct * ((Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, ∑ F ∈ Fs h, κ h F * ∏ j, σ h F j) + ε * ∑ τ ∈ S, Gm τ := by
  have hc0 : 0 ≤ (Hs.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hsum := first_success hne S good Gv hlt
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ, ∀ n, X n = ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
      (wt Hs n : ℂ) * ∑ τ ∈ S, ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * Gv τ := ⟨_, fun _ => rfl⟩
  have hsum' : HasSum X (∑ τ ∈ S, Gv τ) := hsum.congr_fun fun n => hX n
  -- it suffices to bound the partial sums
  refine le_of_tendsto (hsum'.tendsto_sum_nat.norm) (Filter.Eventually.of_forall fun Nn => ?_)
  have hwt : ∀ n, 0 ≤ wt Hs n := fun n => pow_nonneg hc0 _
  -- the two parts of one term
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℕ → ℝ, ∀ n, Mn n = ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
      wt Hs n * ∑ F ∈ Fs h, Ct * κ h F * ∏ j, a n φ h F j η := ⟨_, fun _ => rfl⟩
  obtain ⟨En, hEn⟩ : ∃ En : ℕ → ℝ, ∀ n, En n = ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
      wt Hs n * (ε * ∑ τ ∈ S, (∏ j, mk (good τ j) φ η h j) * Gm τ) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ n, ‖X n‖ ≤ Mn n + En n := by
    intro n
    rw [hX, hMn, hEn, ← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun φ _ => ?_)
    rw [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun η hη => ?_)
    rw [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt n), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hwt n)
    have g1 : ∑ τ ∈ S, ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * Gv τ =
        ∑ F ∈ Fs h, ∑ τ ∈ S.filter (fun τ => cl h τ = F), ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * Gv τ :=
      (sum_fiberwise_of_maps_to (hcl h hh) _).symm
    have g2 : ∑ τ ∈ S, (∏ j, mk (good τ j) φ η h j) * Gm τ =
        ∑ F ∈ Fs h, ∑ τ ∈ S.filter (fun τ => cl h τ = F), (∏ j, mk (good τ j) φ η h j) * Gm τ :=
      (sum_fiberwise_of_maps_to (hcl h hh) _).symm
    rw [g1, g2, mul_sum, ← sum_add_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun F hF => htest n φ h hh F hF η hη)
  -- the main part
  have h2 : ∑ n ∈ range Nn, Mn n ≤ 2 * Ct * ((Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, ∑ F ∈ Fs h, κ h F * ∏ j, σ h F j) := by
    have g3 : ∀ n, Mn n ≤ ∑ h ∈ Hs, ∑ F ∈ Fs h, (Hs.card : ℝ)⁻¹ * (Ct * κ h F) *
        ∑ _φ : Fin n → Fin m, (δ ^ ((1 : ℝ) / m)) ^ n * ∏ j, σ h F j := by
      intro n
      have g4 : Mn n = ∑ h ∈ Hs, ∑ F ∈ Fs h, (Hs.card : ℝ)⁻¹ * (Ct * κ h F) *
          ∑ φ : Fin n → Fin m, (((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ j, a n φ h F j η) := by
        rw [hMn]
        have g5 : ∀ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs, wt Hs n * ∑ F ∈ Fs h, Ct * κ h F * ∏ j, a n φ h F j η =
            ∑ h ∈ Hs, ∑ F ∈ Fs h, (Hs.card : ℝ)⁻¹ * (Ct * κ h F) *
              (((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ j, a n φ h F j η) := by
          intro φ
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          have g6 : ∀ η ∈ hist Hs n, wt Hs n * ∑ F ∈ Fs h, Ct * κ h F * ∏ j, a n φ h F j η =
              ∑ F ∈ Fs h, wt Hs n * (Ct * κ h F * ∏ j, a n φ h F j η) := fun η _ => mul_sum _ _ _
          rw [sum_congr rfl g6, sum_comm]
          refine sum_congr rfl fun F _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun η _ => ?_
          unfold wt
          rw [pow_succ]
          ring
        rw [sum_congr rfl fun φ _ => g5 φ, sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun F _ => (mul_sum _ _ _).symm
      rw [g4]
      refine sum_le_sum fun h hh => sum_le_sum fun F hF => ?_
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun φ _ => ?_) (mul_nonneg hc0 (mul_nonneg hCt (hκ h F)))
      exact mask_holder hm φ (a n φ h F) (σ h F) hδ (ha0 n φ h F) (ha1 n φ h hh F hF) (hσ h F) (ha2 n φ h hh F hF)
    refine (sum_le_sum fun n _ => g3 n).trans ?_
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun h _ => ?_
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun F _ => ?_
    rw [← mul_sum]
    have hY : 0 ≤ ∏ j, σ h F j := prod_nonneg fun j _ => hσ h F j
    calc (Hs.card : ℝ)⁻¹ * (Ct * κ h F) * ∑ n ∈ range Nn, ∑ _φ : Fin n → Fin m, (δ ^ ((1 : ℝ) / m)) ^ n * ∏ j, σ h F j
        ≤ (Hs.card : ℝ)⁻¹ * (Ct * κ h F) * (2 * ∏ j, σ h F j) :=
          mul_le_mul_of_nonneg_left (mask_total hδ hY hsm Nn) (mul_nonneg hc0 (mul_nonneg hCt (hκ h F)))
      _ = 2 * Ct * ((Hs.card : ℝ)⁻¹ * (κ h F * ∏ j, σ h F j)) := by ring
  -- the errors: every tuple has total weight at most one
  have h3 : ∑ n ∈ range Nn, En n ≤ ε * ∑ τ ∈ S, Gm τ := by
    have g7 : ∀ n, En n = ε * ∑ τ ∈ S, ((frac Hs fun h => ¬ ∀ j, good τ j h) ^ n *
        (1 - frac Hs fun h => ¬ ∀ j, good τ j h)) * Gm τ := by
      intro n
      rw [hEn]
      have g8 : ∀ φ : Fin n → Fin m, ∀ η ∈ hist Hs n, ∀ h ∈ Hs,
          wt Hs n * (ε * ∑ τ ∈ S, (∏ j, mk (good τ j) φ η h j) * Gm τ) =
            ∑ τ ∈ S, ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) := by
        intro φ η _ h _
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun τ _ => by ring
      have g9 : ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
          wt Hs n * (ε * ∑ τ ∈ S, (∏ j, mk (good τ j) φ η h j) * Gm τ) =
            ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
              ∑ τ ∈ S, ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) :=
        sum_congr rfl fun φ _ => sum_congr rfl fun η hη => sum_congr rfl fun h hh => g8 φ η hη h hh
      have g10 : ∀ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ τ ∈ S,
          ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) =
            ∑ τ ∈ S, ∑ η ∈ hist Hs n, ∑ h ∈ Hs, ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) := by
        intro φ
        have g11 : ∀ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ τ ∈ S, ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) =
            ∑ τ ∈ S, ∑ h ∈ Hs, ε * ((wt Hs n * ∏ j, mk (good τ j) φ η h j) * Gm τ) := fun η _ => sum_comm
        rw [sum_congr rfl g11]
        exact sum_comm
      rw [g9, sum_congr rfl fun φ _ => g10 φ, sum_comm, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [← weight_n hne n (good τ), sum_mul, mul_sum]
      refine sum_congr rfl fun φ _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [sum_mul, mul_sum]
    have g12 : ∑ n ∈ range Nn, En n = ε * ∑ τ ∈ S, (∑ n ∈ range Nn, (frac Hs fun h => ¬ ∀ j, good τ j h) ^ n *
        (1 - frac Hs fun h => ¬ ∀ j, good τ j h)) * Gm τ := by
      rw [sum_congr rfl fun n _ => g7 n, ← mul_sum, sum_comm]
      exact congrArg _ (sum_congr rfl fun τ _ => (sum_mul _ _ _).symm)
    rw [g12]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun τ hτ => mul_le_of_le_one_left (hGm τ hτ) ?_) hε
    obtain ⟨f, hf⟩ : ∃ f, f = frac Hs fun h => ¬ ∀ j, good τ j h := ⟨_, rfl⟩
    have hf0 : 0 ≤ f := by
      rw [hf]
      exact frac_nonneg _
    have hf1 : f < 1 := by
      rw [hf]
      exact hlt τ hτ
    rw [← hf, ← sum_mul]
    calc (∑ n ∈ range Nn, f ^ n) * (1 - f) ≤ 1 / (1 - f) * (1 - f) :=
          mul_le_mul_of_nonneg_right (geom_bound f hf0 hf1 Nn) (sub_pos.2 hf1).le
      _ = 1 := one_div_mul_cancel (sub_pos.2 hf1).ne'
  calc ‖∑ n ∈ range Nn, X n‖ ≤ ∑ n ∈ range Nn, (Mn n + En n) := (norm_sum_le _ _).trans (sum_le_sum fun n _ => h1 n)
    _ = ∑ n ∈ range Nn, Mn n + ∑ n ∈ range Nn, En n := sum_add_distrib
    _ ≤ _ := add_le_add h2 h3

/-! ### The bins -/

/-- The dyadic exponent of a positive number: `2^e ≤ x < 2^{e+1}`. -/
def bx (x : ℝ) : ℤ := Int.log 2 x

theorem bin_exp {x : ℝ} (hx : 0 < x) : tw (bx x : ℝ) ≤ x ∧ x ≤ 2 * tw (bx x : ℝ) := by
  have h1 : ((2 : ℕ) : ℝ) ^ Int.log 2 x ≤ x := Int.zpow_log_le_self one_lt_two hx
  have h2 : x < ((2 : ℕ) : ℝ) ^ (Int.log 2 x + 1) := Int.lt_zpow_succ_log_self one_lt_two x
  have e1 : tw (bx x : ℝ) = ((2 : ℕ) : ℝ) ^ Int.log 2 x := by
    show (2 : ℝ) ^ ((Int.log 2 x : ℤ) : ℝ) = ((2 : ℕ) : ℝ) ^ Int.log 2 x
    rw [Real.rpow_intCast, Nat.cast_ofNat]
  rw [e1]
  refine ⟨h1, h2.le.trans (le_of_eq ?_)⟩
  rw [zpow_add_one₀ (by norm_num), Nat.cast_ofNat]
  ring

/-- **Grouping into bins and bands.**  A component tuple `F` has positive sizes `σ F j`, and test parameters `μ F ∈ (0, 1]`,
`ν F ≥ 1`, `Λ F ≥ 1`.  The sum of `μ ν^{-L} Λ^{-L} ∏ σ_j` is at most `32` times the sum over the bins of the principal
contributions (33), with the numbers of tuples in the bins. -/
theorem bin_sum {Fc : Type*} (Ff : Finset Fc) (σ : Fc → Fin 4 → ℝ) (μ ν Λ : Fc → ℝ) (hσ : ∀ F ∈ Ff, ∀ j, 0 < σ F j)
    (hμ : ∀ F ∈ Ff, 0 < μ F ∧ μ F ≤ 1) (hν : ∀ F ∈ Ff, 1 ≤ ν F) (hΛ : ∀ F ∈ Ff, 1 ≤ Λ F) (Lk : ℕ)
    (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band) (h𝓔 : ∀ F ∈ Ff, (fun j => bx (σ F j)) ∈ 𝓔)
    (h𝓑 : ∀ F ∈ Ff, ((-bx (μ F)).toNat, (bx (ν F)).toNat, (bx (Λ F)).toNat) ∈ 𝓑) :
    ∑ F ∈ Ff, μ F * (ν F ^ Lk)⁻¹ * (Λ F ^ Lk)⁻¹ * ∏ j, σ F j ≤
      ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, prin 32 Lk (fun e b _ => ((Ff.filter fun F => (fun j => bx (σ F j)) = e ∧
        ((-bx (μ F)).toNat, (bx (ν F)).toNat, (bx (Λ F)).toNat) = b).card : ℝ)) e b 0 := by
  -- a number at least one
  have big : ∀ x : ℝ, 1 ≤ x → 0 ≤ bx x ∧ (x ^ Lk)⁻¹ ≤ tw (-(Lk * ((bx x).toNat : ℝ))) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have g0 : 0 ≤ bx x := by
      have g1 := (bin_exp hx0).2
      by_contra hneg
      have g2 : (bx x : ℝ) ≤ -1 := by
        have : bx x ≤ -1 := by omega
        exact_mod_cast this
      have g3 : tw (bx x : ℝ) ≤ tw (-1) := tw_mono g2
      have g4 : tw (-1) = 1 / 2 := by
        show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2
        rw [Real.rpow_neg_one, one_div]
      have g5 := (Int.lt_zpow_succ_log_self (b := 2) one_lt_two x)
      have g6 : ((2 : ℕ) : ℝ) ^ (Int.log 2 x + 1) ≤ 1 := by
        refine zpow_le_one_of_nonpos₀ (by norm_num) ?_
        have : Int.log 2 x < 0 := not_le.1 hneg
        omega
      linarith
    refine ⟨g0, ?_⟩
    have g7 := (bin_exp hx0).1
    have g8 : (((bx x).toNat : ℕ) : ℝ) = (bx x : ℝ) := by
      have : (((bx x).toNat : ℕ) : ℤ) = bx x := Int.toNat_of_nonneg g0
      exact_mod_cast this
    have g9 : tw (-(Lk * ((bx x).toNat : ℝ))) = (tw (bx x : ℝ) ^ Lk)⁻¹ := by
      rw [g8]
      show (2 : ℝ) ^ (-(Lk * (bx x : ℝ))) = (((2 : ℝ) ^ (bx x : ℝ)) ^ Lk)⁻¹
      rw [Real.rpow_neg zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [g9]
    exact inv_anti₀ (pow_pos (tw_pos _) _) (pow_le_pow_left₀ (tw_pos _).le g7 _)
  -- one tuple
  have one : ∀ F ∈ Ff, μ F * (ν F ^ Lk)⁻¹ * (Λ F ^ Lk)⁻¹ * ∏ j, σ F j ≤
      32 * (tw (-((((-bx (μ F)).toNat : ℕ) : ℝ) + Lk * ((bx (ν F)).toNat : ℝ) + Lk * ((bx (Λ F)).toNat : ℝ))) *
        tw ((bx (σ F 0) : ℝ) + bx (σ F 1) + bx (σ F 2) + bx (σ F 3))) := by
    intro F hF
    obtain ⟨m0, m1⟩ := hμ F hF
    have a1 : μ F ≤ 2 * tw (-(((-bx (μ F)).toNat : ℕ) : ℝ)) := by
      have g1 := bin_exp m0
      have g2 : bx (μ F) ≤ 0 := by
        by_contra hpos
        have g3 : (1 : ℝ) ≤ bx (μ F) := by
          have : 1 ≤ bx (μ F) := by omega
          exact_mod_cast this
        have g4 : tw 1 ≤ tw (bx (μ F) : ℝ) := tw_mono g3
        have g5 : tw 1 = 2 := Real.rpow_one 2
        linarith [g1.1]
      have g6 : (((-bx (μ F)).toNat : ℕ) : ℝ) = -(bx (μ F) : ℝ) := by
        have : (((-bx (μ F)).toNat : ℕ) : ℤ) = -bx (μ F) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [g6, neg_neg]
      exact g1.2
    have a2 := (big (ν F) (hν F hF)).2
    have a3 := (big (Λ F) (hΛ F hF)).2
    have a4 : ∏ j, σ F j ≤ 16 * tw ((bx (σ F 0) : ℝ) + bx (σ F 1) + bx (σ F 2) + bx (σ F 3)) := by
      have g1 : ∏ j, σ F j ≤ ∏ j, 2 * tw (bx (σ F j) : ℝ) :=
        prod_le_prod₀ (fun j _ => (hσ F hF j).le) fun j _ => (bin_exp (hσ F hF j)).2
      refine g1.trans (le_of_eq ?_)
      rw [Fin.prod_univ_four, tw_add, tw_add, tw_add]
      ring
    have n1 : 0 ≤ (ν F ^ Lk)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hν F hF)) _)
    have n2 : 0 ≤ (Λ F ^ Lk)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hΛ F hF)) _)
    have n3 : 0 ≤ ∏ j, σ F j := prod_nonneg fun j _ => (hσ F hF j).le
    have p1 := tw_pos (-(((-bx (μ F)).toNat : ℕ) : ℝ))
    have p2 := tw_pos (-(Lk * ((bx (ν F)).toNat : ℝ)))
    have p3 := tw_pos (-(Lk * ((bx (Λ F)).toNat : ℝ)))
    calc μ F * (ν F ^ Lk)⁻¹ * (Λ F ^ Lk)⁻¹ * ∏ j, σ F j
        ≤ 2 * tw (-(((-bx (μ F)).toNat : ℕ) : ℝ)) * tw (-(Lk * ((bx (ν F)).toNat : ℝ))) *
            tw (-(Lk * ((bx (Λ F)).toNat : ℝ))) *
              (16 * tw ((bx (σ F 0) : ℝ) + bx (σ F 1) + bx (σ F 2) + bx (σ F 3))) :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 n1 (by positivity)) a3 n2 (by positivity)) a4 n3 (by positivity)
      _ = 32 * (tw (-(((-bx (μ F)).toNat : ℕ) : ℝ)) * tw (-(Lk * ((bx (ν F)).toNat : ℝ))) *
            tw (-(Lk * ((bx (Λ F)).toNat : ℝ))) * tw ((bx (σ F 0) : ℝ) + bx (σ F 1) + bx (σ F 2) + bx (σ F 3))) := by ring
      _ = _ := by
          rw [← tw_add, ← tw_add]
          have g2 : -(((-bx (μ F)).toNat : ℕ) : ℝ) + -(Lk * ((bx (ν F)).toNat : ℝ)) + -(Lk * ((bx (Λ F)).toNat : ℝ)) =
              -((((-bx (μ F)).toNat : ℕ) : ℝ) + Lk * ((bx (ν F)).toNat : ℝ) + Lk * ((bx (Λ F)).toNat : ℝ)) := by ring
          rw [g2]
  refine (sum_le_sum one).trans (le_of_eq ?_)
  -- group by the bins
  rw [← sum_fiberwise_of_maps_to h𝓔]
  refine sum_congr rfl fun e _ => ?_
  have h5 : ∀ F ∈ Ff.filter (fun F => (fun j => bx (σ F j)) = e),
      ((-bx (μ F)).toNat, (bx (ν F)).toNat, (bx (Λ F)).toNat) ∈ 𝓑 := fun F hF => h𝓑 F (mem_filter.1 hF).1
  rw [← sum_fiberwise_of_maps_to h5]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  unfold prin
  have h6 : ∀ F ∈ Ff.filter (fun F => (fun j => bx (σ F j)) = e ∧
      ((-bx (μ F)).toNat, (bx (ν F)).toNat, (bx (Λ F)).toNat) = b),
      32 * (tw (-((((-bx (μ F)).toNat : ℕ) : ℝ) + Lk * ((bx (ν F)).toNat : ℝ) + Lk * ((bx (Λ F)).toNat : ℝ))) *
        tw ((bx (σ F 0) : ℝ) + bx (σ F 1) + bx (σ F 2) + bx (σ F 3))) =
        32 * (tw (-((b.1 : ℝ) + Lk * b.2.1 + Lk * b.2.2)) * tw ((e 0 : ℝ) + e 1 + e 2 + e 3)) := by
    intro F hF
    obtain ⟨g1, g2⟩ := (mem_filter.1 hF).2
    rw [← g1, ← g2]
  rw [sum_congr rfl h6, sum_const, nsmul_eq_mul]
  ring

end

end TrilinearHilbert.Manuscript.Core

/-!
# The label tuples of (33) satisfy the hypotheses of Proposition 9.2 (pp. 79-82, 87)

* `osc_cell` — the slope oscillation on a pre-cell;
* **`sep_path`**, `sep_path'` — equation (25) for the representatives of two successful components on one path, from
  Lemma 8.10;
* `good_prim` — a good height supplies a nonexceptional primary; `emH`, **`gap_prim`** — its alternative (23) gives the
  projection of the frequency tests and the pure-shift gap;
* `structure Lbl` — the tested tuples of representatives of one group; `Lbl.cfg` — the corresponding `Cfg`;
* `val_inj`, `tup_card`, `lab_card` — representatives and frequencies count the same;
* **`side_inc`** — the incidence budget from the shells (32);
* **`cfg_ok`** — `Cfg.Ok`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Modes MeanZero Components Cramer
open scoped Classical

noncomputable section

/-! ### Equation (25) on a path -/

section Path

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝔐 : MData Sc d' Prim l w}

/-- **The slope oscillation on a pre-cell** is negligible against the comparison threshold. -/
theorem osc_cell {x : ℝ} {j : ℕ} {a : Fin d'} (hs : |𝔐.slope a| * gs w (Sc.vb j) ^ 2 ≤ 𝔐.Xi / 4) {y : ℝ}
    (hy : y ∈ (𝔐.fd x).cell j) :
    |(𝔐.fd x).omega a y - (𝔐.fd x).omega a x| ≤ 𝔐.Xi / gs w (Sc.tb j) / 4 := by
  have hg := gs_pos 𝔐.wpos (Sc.vb j)
  have ht := gs_pos 𝔐.wpos (Sc.tb j)
  have h1 : y ∈ cS l w (Sc.vb j) (gi l w (Sc.vb j) x) := hy
  have h2 : x ∈ cS l w (Sc.vb j) (gi l w (Sc.vb j) x) := rfl
  rw [Modes.cell_eq 𝔐.wpos] at h1 h2
  have h3 : |y - x| ≤ gs w (Sc.vb j) := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have e : (𝔐.fd x).omega a y - (𝔐.fd x).omega a x = 𝔐.slope a * (y - x) := by
    show 𝔐.slope a * y + 𝔐.offset a - (𝔐.slope a * x + 𝔐.offset a) = _
    ring
  have h4 : |𝔐.slope a| * gs w (Sc.vb j) ≤ 𝔐.Xi / gs w (Sc.vb j) / 4 := by
    rw [div_div, le_div_iff₀ (mul_pos hg (by norm_num))]
    calc |𝔐.slope a| * gs w (Sc.vb j) * (gs w (Sc.vb j) * 4) = 4 * (|𝔐.slope a| * gs w (Sc.vb j) ^ 2) := by ring
      _ ≤ 4 * (𝔐.Xi / 4) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 𝔐.Xi := by ring
  have h5 : 𝔐.Xi / gs w (Sc.vb j) ≤ 𝔐.Xi / gs w (Sc.tb j) :=
    div_le_div_of_nonneg_left 𝔐.Xi_pos.le ht (gs_anti 𝔐.wpos (Sc.vbtb j))
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans (h4.trans ?_)
  linarith

/-- **Equation (25)**: the representatives of two successful components of one type on the path of `x`, at actual cells of
depths `s ≤ t_i`, `t ≤ t_j`. -/
theorem sep_path [Nonempty (Fin d')] {x : ℝ} {K : ℕ → Fin d' → Prop} {h : ℕ} {ty : ℤ × ℤ} {i j : ℕ} (hij : i ≤ j)
    {s t : ℕ} (hs : s ≤ Sc.tb i) (ht : t ≤ Sc.tb j) {m m' : Fin d'} (hm : m ∈ (𝔐.sy x).list i)
    (hm' : m' ∈ (𝔐.sy x).list j) (hg : (𝔐.sy x).Good i h m) (hg' : (𝔐.sy x).Good j h m') (hK : K i m) (hK' : K j m')
    (hty : (𝔐.sy x).typ h i m = ty) (hty' : (𝔐.sy x).typ h j m' = ty)
    (hslow : ∀ a ∈ (𝔐.sy x).list j, |𝔐.slope a| * gs w (Sc.vb j) ^ 2 ≤ 𝔐.Xi / 4) {a a' : Fin d'}
    (ha : a = (𝔐.sy x).rep K h ty ((𝔐.sy x).E i (h - 𝔐.lag) m))
    (ha' : a' = (𝔐.sy x).rep K h ty ((𝔐.sy x).E j (h - 𝔐.lag) m')) (hne : a ≠ a') (n : Fin 𝔐.dim → ℤ)
    (hn : progressionShiftBound n ((𝔐.A0 : ℝ) ^ (h + 1))) :
    𝔐.Xi / 2 * max (1 / gs w s) (1 / gs w t) <
      |𝔐.slope a * x + 𝔐.offset a - (𝔐.slope a' * x + 𝔐.offset a') + progressionShift n (xiv 𝔐.theta h)| := by
  have p1 : (𝔐.sy x).Pred K h ty i ((𝔐.sy x).E i (h - 𝔐.lag) m) := ⟨m, hm, hg, hK, hty, rfl⟩
  have p2 : (𝔐.sy x).Pred K h ty j ((𝔐.sy x).E j (h - 𝔐.lag) m') := ⟨m', hm', hg', hK', hty', rfl⟩
  have m1 := System.rep_mem p1
  have m2 := System.rep_mem p2
  rw [← ha] at m1
  rw [← ha'] at m2
  obtain ⟨l1, c1⟩ := mem_comp.1 m1
  obtain ⟨l2, c2⟩ := mem_comp.1 m2
  have f1 : a ∈ (𝔐.sy x).F i h m := mem_comp.2 ⟨l1, System.conn_pre_cur (le_refl i) (Nat.sub_le h 𝔐.lag) c1⟩
  have f2 : a' ∈ (𝔐.sy x).F j h m' := mem_comp.2 ⟨l2, System.conn_pre_cur (le_refl j) (Nat.sub_le h 𝔐.lag) c2⟩
  have hne' : (𝔐.sy x).rep K h ty ((𝔐.sy x).E i (h - (𝔐.sy x).lag) m) ≠
      (𝔐.sy x).rep K h ty ((𝔐.sy x).E j (h - (𝔐.sy x).lag) m') := fun e => hne (ha.trans (e.trans ha'.symm))
  have hna := (System.rep_nonadjacent hij hm hm' hg hg' hK hK' hty hty' hne' a f1 a' f2).2
  have hr := gs_pos 𝔐.wpos (Sc.tb j)
  have r1 : gs w (Sc.tb j) ≤ gs w s := gs_anti 𝔐.wpos (hs.trans (Sc.tb_mono i j hij))
  have r2 : gs w (Sc.tb j) ≤ gs w t := gs_anti 𝔐.wpos ht
  have la : a ∈ (𝔐.sy x).list j := (𝔐.sy x).list_mono i j hij l1
  have hosc : ∀ y ∈ (𝔐.fd x).cell j, |((𝔐.fd x).omega a y - (𝔐.fd x).omega a' y) -
      ((𝔐.fd x).omega a x - (𝔐.fd x).omega a' x)| ≤ 𝔐.Xi / gs w (Sc.tb j) / 2 := by
    intro y hy
    have o1 := osc_cell (hslow a la) hy
    have o2 := osc_cell (hslow a' l2) hy
    have e : ((𝔐.fd x).omega a y - (𝔐.fd x).omega a' y) - ((𝔐.fd x).omega a x - (𝔐.fd x).omega a' x) =
        ((𝔐.fd x).omega a y - (𝔐.fd x).omega a x) + -((𝔐.fd x).omega a' y - (𝔐.fd x).omega a' x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have hn' : ∀ k, |n k| ≤ (((𝔐.fd x).A0 : ℕ) : ℤ) ^ (h + 1) := fun k => by
    have h1 := hn k
    exact_mod_cast h1
  have h25 := FreqData.rep_separated (Φ := 𝔐.fd x) 𝔐.Xi_pos.le hr rfl r1 r2 hna hosc n hn'
  rw [one_div, one_div]
  have e := shift_xiv (𝔐.fd x) h n
  rw [← e] at h25
  exact h25

/-- **Equation (25) in the common coordinates of a group**, for components in any order. -/
theorem sep_path' [Nonempty (Fin d')] {d : ℕ} {ϑ : Fin d → ℝ} (hd : 𝔐.dim = d) (hϑ : ∀ i, ϑ (Fin.cast hd i) = 𝔐.theta i)
    {x : ℝ} {K : ℕ → Fin d' → Prop} {h : ℕ} {ty : ℤ × ℤ} {i j : ℕ} {s t : ℕ} (hs : s ≤ Sc.tb i) (ht : t ≤ Sc.tb j)
    {m m' : Fin d'} (hm : m ∈ (𝔐.sy x).list i) (hm' : m' ∈ (𝔐.sy x).list j) (hg : (𝔐.sy x).Good i h m)
    (hg' : (𝔐.sy x).Good j h m') (hK : K i m) (hK' : K j m') (hty : (𝔐.sy x).typ h i m = ty)
    (hty' : (𝔐.sy x).typ h j m' = ty)
    (hslow : ∀ k, (k = i ∨ k = j) → ∀ a ∈ (𝔐.sy x).list k, |𝔐.slope a| * gs w (Sc.vb k) ^ 2 ≤ 𝔐.Xi / 4) {a a' : Fin d'}
    (ha : a = (𝔐.sy x).rep K h ty ((𝔐.sy x).E i (h - 𝔐.lag) m))
    (ha' : a' = (𝔐.sy x).rep K h ty ((𝔐.sy x).E j (h - 𝔐.lag) m')) (hne : a ≠ a') (n : Fin d → ℤ)
    (hn : progressionShiftBound n ((𝔐.A0 : ℝ) ^ (h + 1))) :
    𝔐.Xi / 2 * max (1 / gs w s) (1 / gs w t) <
      |𝔐.slope a * x + 𝔐.offset a - (𝔐.slope a' * x + 𝔐.offset a') + progressionShift n (xiv ϑ h)| := by
  subst hd
  have e : ϑ = 𝔐.theta := funext fun i => hϑ i
  rw [e]
  rcases le_total i j with hij | hij
  · exact sep_path hij hs ht hm hm' hg hg' hK hK' hty hty' (hslow j (Or.inr rfl)) ha ha' hne n hn
  · have hn' : progressionShiftBound (-n) ((𝔐.A0 : ℝ) ^ (h + 1)) := fun k => by
      rw [Pi.neg_apply, Int.cast_neg, abs_neg]
      exact hn k
    have h1 := sep_path hij ht hs hm' hm hg' hg hK' hK hty' hty (hslow i (Or.inl rfl)) ha' ha (Ne.symm hne) (-n) hn'
    rw [max_comm] at h1
    refine lt_of_lt_of_eq h1 ?_
    rw [sh_neg, ← abs_neg]
    congr 1
    ring

/-- **A good height supplies a nonexceptional primary.** -/
theorem good_prim {x : ℝ} {i h : ℕ} {m : Fin d'} (hm : m ∈ (𝔐.sy x).list i) (hg : (𝔐.sy x).Good i h m) :
    ∃ q, ¬ 𝔐.exc i q := by
  have h1 : m ∈ (𝔐.sy x).F i h m := self_mem_comp _ hm
  have h2 : 0 < ((𝔐.sy x).prims ((𝔐.sy x).F i h m)).card :=
    card_pos.2 ⟨(𝔐.sy x).prim m, mem_image_of_mem _ h1⟩
  have h3 := hg.2.2
  have h4 : 0 < ((𝔐.sy x).goodPrims i h m).card := by omega
  obtain ⟨q, hq⟩ := card_pos.1 h4
  exact ⟨q, (mem_filter.1 hq).2.1⟩

end Path

/-! ### The gap of the group -/

section GapPrim

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The horizontal coordinates in the parameter space of a primary. -/
def emH (ι : Type*) (d : ℕ) : (Fin d → ℚ) →ₗ[ℚ] (ι ⊕ Fin d → ℚ) where
  toFun := fun v => Sum.elim (fun _ => 0) v
  map_add' := fun v v' => by
    funext s
    rcases s with i | i
    · exact (add_zero (0 : ℚ)).symm
    · rfl
  map_smul' := fun c v => by
    funext s
    rcases s with i | i
    · exact (mul_zero c).symm
    · rfl

theorem emH_inj : Function.Injective (emH ι d) := fun v v' h => funext fun i => congrFun h (Sum.inr i)

theorem emH_ev (θv : ι → ℝ) (ϑ : Fin d → ℝ) (Lq : ℕ) (n : Fin d → ℤ) :
    Tiny.ev (Sum.elim θv ϑ) (emH ι d (rv Lq n)) = progressionShift n fun i => ϑ i / Lq := by
  unfold Tiny.ev progressionShift
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : ι, ((emH ι d (rv Lq n) (Sum.inl i) : ℚ) : ℝ) * Sum.elim θv ϑ (Sum.inl i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    show ((0 : ℚ) : ℝ) * θv i = 0
    rw [Rat.cast_zero, zero_mul]
  rw [h1, zero_add]
  refine sum_congr rfl fun i _ => ?_
  show (((n i : ℚ) / (Lq : ℚ) : ℚ) : ℝ) * ϑ i = (n i : ℝ) * (ϑ i / Lq)
  push_cast
  ring

theorem emH_ht {H Lq : ℕ} (hL : 0 < Lq) (hLH : Lq ≤ H) {B : ℝ} (hB : B ≤ H) (n : Fin d → ℤ) (hn : progressionShiftBound n B) :
    VH H (emH ι d (rv Lq n)) := by
  intro s
  rcases s with i | i
  · refine ⟨0, 1, one_pos, hL.trans_le hLH, by rw [abs_zero]; exact Int.natCast_nonneg H, ?_⟩
    show (0 : ℚ) = ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
    rw [Int.cast_zero, zero_div]
  · refine ⟨n i, Lq, hL, hLH, ?_, rfl⟩
    have h1 : |((n i : ℤ) : ℝ)| ≤ (H : ℝ) := (hn i).trans hB
    exact_mod_cast h1

/-- **The gap of a nonexceptional primary at the depths of its block**: the projection for the frequency tests in the box
`B`, and the pure-shift gap in the box `Qb` for `ζ = ξ/36`, `ξ = ϑ/6^{h'}`. -/
theorem gap_prim {H : ℕ} {T rV rT : ℝ} {θv : ι → ℝ} {ϑ : Fin d → ℝ} (hrT : 0 < rT) (hrV : rT ≤ rV)
    (hT : Tiny.sepC (ι ⊕ Fin d) H ≤ T) (hT0 : 0 < T) (hgap : Tiny.Gap H T rV rT (Sum.elim θv ϑ)) {h' : ℕ}
    (hH : 6 ^ h' * 36 ≤ H) {B Qb : ℝ} (hB : B ≤ H) (hQ : Qb ≤ H) :
    (∃ (k : ℕ) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)), Function.Surjective pr ∧
      ∀ r ε U : ℝ, rT ≤ r → r ≤ rV → T⁻¹ ≤ ε → U < T → Gap pr (xiv ϑ h') r B ε U) ∧
      ∀ r μ ν : ℝ, rT ≤ r → r ≤ rV → 1000 < μ * T → 1000 * ν < T → ∀ n : Fin d → ℤ, progressionShiftBound n Qb →
        ¬ (μ * (1 / r) / 1000 ≤ |progressionShift n (ze (xiv ϑ h'))| ∧ |progressionShift n (ze (xiv ϑ h'))| ≤ 1000 * ν * (1 / r)) := by
  have h6 : 0 < 6 ^ h' := by positivity
  have hH1 : 1 ≤ H := le_trans (by omega) hH
  have hL1 : 6 ^ h' ≤ H := le_trans (by omega) hH
  have e1 : ∀ n : Fin d → ℤ, Tiny.ev (Sum.elim θv ϑ) (emH ι d (rv (6 ^ h') n)) = progressionShift n (xiv ϑ h') := by
    intro n
    rw [emH_ev]
    unfold progressionShift xiv
    exact sum_congr rfl fun i _ => by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ∀ n : Fin d → ℤ, Tiny.ev (Sum.elim θv ϑ) (emH ι d (rv (6 ^ h' * 36) n)) = progressionShift n (ze (xiv ϑ h')) := by
    intro n
    rw [emH_ev]
    unfold progressionShift ze xiv
    exact sum_congr rfl fun i _ => by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_div]
  constructor
  · exact hor_gap (emH ι d) emH_inj hH1 hrT hrV hT hT0 hgap e1 fun n hn => emH_ht h6 hL1 hB n hn
  · intro r μ ν h1 h2 h3 h4
    exact pure_gap (emH ι d) hrT hgap e2 (fun n hn => emH_ht (by omega) hH hQ n hn) h1 h2 hT0 h3 h4

end GapPrim

/-! ### The labels -/

/-- **The tested tuples of representatives of one group** at a point of a path. `f i a` is the instantaneous frequency of the
representative `a` of the role `i` at the point. -/
structure Lbl (d' : ℕ) where
  core : Finset (Fin 4)
  f : Fin 4 → Fin d' → ℝ
  scl : Finset ℕ
  Tp : ℕ → Finset (Fin 4 → Fin d')
  bS : ℕ → ℝ

variable {d d' : ℕ}

/-- The frequency tuple of a tuple of representatives. -/
def Lbl.val (𝓛 : Lbl d') (a : Fin 4 → Fin d') : ProgressionTuple := fun i => if i ∈ 𝓛.core then 𝓛.f i (a i) else 0

/-- The representatives which occur in the role `i`. -/
def Lbl.reps (𝓛 : Lbl d') (i : Fin 4) : Finset (Fin d') := 𝓛.scl.biUnion fun s => (𝓛.Tp s).image fun a => a i

/-- The configuration of Lemma 9.1. -/
def Lbl.cfg (𝓛 : Lbl d') (d : ℕ) : Cfg d where
  core := 𝓛.core
  lab := fun i => (𝓛.reps i).image (𝓛.f i)
  scl := 𝓛.scl
  tup := fun s => (𝓛.Tp s).image 𝓛.val
  bS := 𝓛.bS

/-- **The conditions on the tuples of representatives**, with the shift vector `ξ = ϑ/6^{h'}`, `h' = h - Δ`. -/
structure Lbl.Ok (𝓛 : Lbl d') (w : ℝ) (ϑ : Fin d → ℝ) (h h' : ℕ) (Ξ E μ ν B Qb : ℝ) : Prop where
  cores : 𝓛.core = univ ∨ ∃ l, 𝓛.core = univ.erase l
  w0 : 0 < w
  Ξ0 : 0 < Ξ
  E0 : 0 ≤ E
  μ0 : 0 < μ
  μ1 : μ ≤ 1
  ν1 : 1 ≤ ν
  B1 : 1 ≤ B
  /-- the pre-lag -/
  lag : h' + 2 ≤ h
  QE : 6 ^ (h - (h' + 2)) * Qb ≤ E
  /-- the coordinate of a side role carries no information -/
  side : ∀ i ∉ 𝓛.core, ∀ s ∈ 𝓛.scl, ∀ t ∈ 𝓛.scl, ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp t, a i = b i
  /-- equation (25) -/
  h25 : ∀ i ∈ 𝓛.core, ∀ s ∈ 𝓛.scl, ∀ t ∈ 𝓛.scl, ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp t, a i ≠ b i →
    ∀ n : Fin d → ℤ, progressionShiftBound n E →
      Ξ / 2 * max (1 / gs w s) (1 / gs w t) < |𝓛.f i (a i) - 𝓛.f i (b i) + progressionShift n (xiv ϑ h)|
  /-- the tests (31), four core roles -/
  four : 𝓛.core = univ → ∀ s ∈ 𝓛.scl, ∀ a ∈ 𝓛.Tp s, ∃ n m : Fin d → ℤ, progressionShiftBound n B ∧ progressionShiftBound m B ∧
    μ ≤ dl4 (gs w s * (∑ j, 𝓛.val a j + progressionShift n (xiv ϑ h')))
      (gs w s * (∑ j : Fin 4, (j.val : ℝ) * 𝓛.val a j + progressionShift m (xiv ϑ h'))) ∧
    nu (gs w s * (∑ j, 𝓛.val a j + progressionShift n (xiv ϑ h')))
      (gs w s * (∑ j : Fin 4, (j.val : ℝ) * 𝓛.val a j + progressionShift m (xiv ϑ h'))) ≤ ν
  /-- the test of the second frequency, three core roles -/
  three : ∀ l, 𝓛.core = univ.erase l → ∀ s ∈ 𝓛.scl, ∀ a ∈ 𝓛.Tp s, ∃ m : Fin d → ℤ, progressionShiftBound m B ∧
    μ ≤ |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * 𝓛.val a j + progressionShift m (xiv ϑ h'))| ∧
    |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * 𝓛.val a j + progressionShift m (xiv ϑ h'))| ≤ ν
  /-- the pure-shift gap at the occupied depths, `gap_prim` -/
  gap : ∀ s ∈ 𝓛.scl, (𝓛.Tp s).Nonempty → ∀ n : Fin d → ℤ, progressionShiftBound n Qb →
    ¬ (μ * (1 / gs w s) / 1000 ≤ |progressionShift n (ze (xiv ϑ h'))| ∧
      |progressionShift n (ze (xiv ϑ h'))| ≤ 1000 * (4 * ν) * (1 / gs w s))
  b0 : ∀ s ∈ 𝓛.scl, 0 ≤ 𝓛.bS s
  /-- the incidence budget of the side role, `side_inc` -/
  inc : ∀ l, 𝓛.core = univ.erase l → ∀ s ∈ 𝓛.scl, ∀ i ∈ 𝓛.core, ∀ a : Fin d',
    (((𝓛.Tp s).filter fun t => t i = a).card : ℝ) ≤ 𝓛.bS s

variable {𝓛 : Lbl d'} {w : ℝ} {ϑ : Fin d → ℝ} {h h' : ℕ} {Ξ E μ ν B Qb : ℝ}

theorem val_core {i : Fin 4} (hi : i ∈ 𝓛.core) (a : Fin 4 → Fin d') : 𝓛.val a i = 𝓛.f i (a i) := if_pos hi

theorem val_side {i : Fin 4} (hi : i ∉ 𝓛.core) (a : Fin 4 → Fin d') : 𝓛.val a i = 0 := if_neg hi

/-- Distinct representatives which occur have distinct frequencies. -/
theorem f_inj (H : 𝓛.Ok w ϑ h h' Ξ E μ ν B Qb) {i : Fin 4} (hi : i ∈ 𝓛.core) {s t : ℕ} (hs : s ∈ 𝓛.scl) (ht : t ∈ 𝓛.scl)
    {a b : Fin 4 → Fin d'} (ha : a ∈ 𝓛.Tp s) (hb : b ∈ 𝓛.Tp t) (e : 𝓛.f i (a i) = 𝓛.f i (b i)) : a i = b i := by
  by_contra hne
  have h1 := H.h25 i hi s hs t ht a ha b hb hne 0 fun k => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    exact H.E0
  have h2 : progressionShift (0 : Fin d → ℤ) (xiv ϑ h) = 0 := by
    unfold progressionShift
    exact sum_eq_zero fun k _ => by rw [Pi.zero_apply, Int.cast_zero, zero_mul]
  rw [e, h2, sub_self, zero_add, abs_zero] at h1
  have h3 : 0 < max (1 / gs w s) (1 / gs w t) := lt_max_of_lt_left (one_div_pos.2 (gs_pos H.w0 s))
  exact absurd h1 (not_lt.2 (mul_nonneg (half_pos H.Ξ0).le h3.le))

/-- **The frequency tuple determines the tuple of representatives.** -/
theorem val_inj (H : 𝓛.Ok w ϑ h h' Ξ E μ ν B Qb) {s : ℕ} (hs : s ∈ 𝓛.scl) {a b : Fin 4 → Fin d'} (ha : a ∈ 𝓛.Tp s)
    (hb : b ∈ 𝓛.Tp s) (e : 𝓛.val a = 𝓛.val b) : a = b := by
  funext i
  by_cases hi : i ∈ 𝓛.core
  · have h1 := congrFun e i
    rw [val_core hi, val_core hi] at h1
    exact f_inj H hi hs hs ha hb h1
  · exact H.side i hi s hs s hs a ha b hb

/-- The number of tested tuples. -/
theorem tup_card (H : 𝓛.Ok w ϑ h h' Ξ E μ ν B Qb) {s : ℕ} (hs : s ∈ 𝓛.scl) : (𝓛.cfg d).N s = ((𝓛.Tp s).card : ℝ) := by
  show (((𝓛.Tp s).image 𝓛.val).card : ℝ) = _
  have hi : Set.InjOn 𝓛.val (𝓛.Tp s : Set (Fin 4 → Fin d')) := fun a ha b hb e =>
    val_inj H hs (mem_coe.1 ha) (mem_coe.1 hb) e
  rw [card_image_of_injOn hi]

/-- The number of labels is at most the number of representatives. -/
theorem lab_card (i : Fin 4) : ((𝓛.cfg d).lab i).card ≤ (𝓛.reps i).card := card_image_le

/-- **The label tuples of (33) satisfy the hypotheses of Proposition 9.2.** -/
theorem cfg_ok (H : 𝓛.Ok w ϑ h h' Ξ E μ ν B Qb) : (𝓛.cfg d).Ok w (xiv ϑ h') μ ν B Qb (Ξ / 2) where
  cores := H.cores
  w0 := H.w0
  μ0 := H.μ0
  μ1 := H.μ1
  ν1 := H.ν1
  B1 := H.B1
  lab := by
    intro s hs a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    refine ⟨fun i hi => ?_, fun i hi => val_side hi t⟩
    rw [val_core hi]
    exact mem_image_of_mem _ (mem_biUnion.2 ⟨s, hs, mem_image_of_mem (fun a : Fin 4 → Fin d' => a i) ht⟩)
  sep := by
    intro i hi s hs t ht a ha b hb hne n hn
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    rw [val_core hi, val_core hi] at hne ⊢
    have hne' : a' i ≠ b' i := fun e => hne (congrArg (𝓛.f i) e)
    have h1 := sep_of_25 H.QE (H.h25 i hi s hs t ht a' ha' b' hb' hne') n hn
    have h2 : (fun i => (6 : ℝ) ^ (h - (h' + 2)) * (ϑ i / 6 ^ h)) = ze (xiv ϑ h') := by
      funext i
      unfold ze xiv
      have h3 : (6 : ℝ) ^ h = 6 ^ (h - (h' + 2)) * (6 ^ h' * 36) := by
        have h4 : h = (h - (h' + 2)) + (h' + 2) := (Nat.sub_add_cancel H.lag).symm
        have h5 : (6 : ℝ) ^ h = 6 ^ ((h - (h' + 2)) + (h' + 2)) := congrArg (fun k : ℕ => (6 : ℝ) ^ k) h4
        rw [h5, pow_add, pow_add]
        norm_num
      have h6 : (6 : ℝ) ^ (h - (h' + 2)) ≠ 0 := by positivity
      rw [h3, ← mul_div_assoc, mul_div_mul_left _ _ h6, div_div]
    rw [h2] at h1
    exact h1
  four := by
    intro hc s hs a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    exact H.four hc s hs t ht
  three := by
    intro l hl s hs a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    exact H.three l hl s hs t ht
  gap := by
    intro s hs hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨t, ht, _⟩ := mem_image.1 ha
    exact H.gap s hs ⟨t, ht⟩
  b0 := H.b0
  inc := by
    intro l hl s hs i hi x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨s', hs', ha'⟩ := mem_biUnion.1 ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha'
    refine le_trans ?_ (H.inc l hl s hs i hi (b i))
    have h1 : (((𝓛.Tp s).image 𝓛.val).filter fun t => t i = 𝓛.f i (b i)) ⊆
        ((𝓛.Tp s).filter fun t => t i = b i).image 𝓛.val := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      obtain ⟨a, ha, rfl⟩ := mem_image.1 ht1
      rw [val_core hi] at ht2
      exact mem_image_of_mem _ (mem_filter.2 ⟨ha, f_inj H hi hs hs' ha hb ht2⟩)
    have h2 := (card_le_card h1).trans card_image_le
    exact_mod_cast h2

/-! ### The incidence budget -/

set_option maxHeartbeats 2000000 in
/-- **The incidence budget of the side role** from the shells (32): the windows of tested tuples with a common core label are
disjoint, and each of them carries at least `σ²` of the mean square of the Fourier coefficients of the side argument. -/
theorem side_inc {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) {l : Fin 4} (hl : 𝓛.core = univ.erase l) {s : ℕ}
    (hw : 0 < w) (hΞ : 0 ≤ Ξ) (hB : 0 ≤ B) (hQb : 288 * B ≤ Qb) (hlag : h' + 2 ≤ h) (hQE : 6 ^ (h - (h' + 2)) * Qb ≤ E)
    {Λ : ℝ} (hΛ : 6 * Λ + 2 * ν ≤ Ξ / 2)
    (hside : ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp s, a l = b l)
    (h25 : ∀ i ∈ 𝓛.core, ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp s, a i ≠ b i → ∀ n : Fin d → ℤ, progressionShiftBound n E →
      Ξ / 2 * max (1 / gs w s) (1 / gs w s) < |𝓛.f i (a i) - 𝓛.f i (b i) + progressionShift n (xiv ϑ h)|)
    (hinj : ∀ i ∈ 𝓛.core, ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp s, 𝓛.f i (a i) = 𝓛.f i (b i) → a i = b i)
    (h3 : ∀ a ∈ 𝓛.Tp s, ∃ m : Fin d → ℤ, progressionShiftBound m B ∧
      |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * 𝓛.val a j + progressionShift m (xiv ϑ h'))| ≤ ν)
    {c : Ω → ℤ → ℂ} (hc : ∀ ω, Summable fun m => ‖c ω m‖ ^ 2) {σ2 Sz : ℝ} (hσ : 0 < σ2)
    (hi : ∀ a ∈ 𝓛.Tp s, Integrable (fun ω => wmass (xiv ϑ h') (gs w s) (∑ j, 𝓛.val a j) B Λ (c ω)) Pr)
    (hi' : Integrable (fun ω => ∑' m, ‖c ω m‖ ^ 2) Pr)
    (hlow : ∀ a ∈ 𝓛.Tp s, σ2 ≤ ∫ ω, wmass (xiv ϑ h') (gs w s) (∑ j, 𝓛.val a j) B Λ (c ω) ∂Pr)
    (hup : ∫ ω, ∑' m, ‖c ω m‖ ^ 2 ∂Pr ≤ Sz) {i : Fin 4} (hi0 : i ∈ 𝓛.core) (x : Fin d') :
    (((𝓛.Tp s).filter fun t => t i = x).card : ℝ) ≤ Sz / σ2 := by
  have hg := gs_pos hw s
  -- separation in the coordinates of Lemma 9.1
  have hsep : ∀ j ∈ 𝓛.core, ∀ a ∈ 𝓛.Tp s, ∀ b ∈ 𝓛.Tp s, 𝓛.val a j ≠ 𝓛.val b j → ∀ n : Fin d → ℤ, progressionShiftBound n Qb →
      Ξ / 2 * (1 / gs w s) < |𝓛.val a j - 𝓛.val b j + progressionShift n (ze (xiv ϑ h'))| := by
    intro j hj a ha b hb hne n hn
    rw [val_core hj, val_core hj] at hne ⊢
    have hne' : a j ≠ b j := fun e => hne (congrArg (𝓛.f j) e)
    have h1 := sep_of_25 hQE (h25 j hj a ha b hb hne') n hn
    have h2 : (fun i => (6 : ℝ) ^ (h - (h' + 2)) * (ϑ i / 6 ^ h)) = ze (xiv ϑ h') := by
      funext i
      unfold ze xiv
      have h3 : (6 : ℝ) ^ h = 6 ^ (h - (h' + 2)) * (6 ^ h' * 36) := by
        have h4 : h = (h - (h' + 2)) + (h' + 2) := (Nat.sub_add_cancel hlag).symm
        have h5 : (6 : ℝ) ^ h = 6 ^ ((h - (h' + 2)) + (h' + 2)) := congrArg (fun k : ℕ => (6 : ℝ) ^ k) h4
        rw [h5, pow_add, pow_add]
        norm_num
      have h6 : (6 : ℝ) ^ (h - (h' + 2)) ≠ 0 := by positivity
      rw [h3, ← mul_div_assoc, mul_div_mul_left _ _ h6, div_div]
    rw [h2, max_self] at h1
    exact h1
  -- the two core roles different from `i`
  obtain ⟨j, k, hjk, hij, hik, hjl, hkl, hall⟩ : ∃ j k : Fin 4, j ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∀ q : Fin 4, q = i ∨ q = j ∨ q = k ∨ q = l := by
    have hil : i ≠ l := by
      rw [hl] at hi0
      exact ne_of_mem_erase hi0
    have hdec : ∀ i l : Fin 4, i ≠ l → ∃ j k : Fin 4, j ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        ∀ q : Fin 4, q = i ∨ q = j ∨ q = k ∨ q = l := by decide
    exact hdec i l hil
  have hil : i ≠ l := by
    rw [hl] at hi0
    exact ne_of_mem_erase hi0
  have hjc : j ∈ 𝓛.core := by
    rw [hl]
    exact mem_erase.2 ⟨hjl, mem_univ j⟩
  have hkc : k ∈ 𝓛.core := by
    rw [hl]
    exact mem_erase.2 ⟨hkl, mem_univ k⟩
  have hlc : l ∉ 𝓛.core := by
    rw [hl]
    exact notMem_erase l univ
  refine side_count Pr ((𝓛.Tp s).filter fun t => t i = x) (fun a => ∑ j, 𝓛.val a j) ?_ hc hσ
    (fun a ha => hi a (mem_filter.1 ha).1) hi' (fun a ha => hlow a (mem_filter.1 ha).1) hup
  intro a ha b hb hne z hz hz'
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  have hvi : 𝓛.val a i = 𝓛.val b i := by rw [val_core hi0, val_core hi0, ha2, hb2]
  have hvl : 𝓛.val a l = 𝓛.val b l := by rw [val_side hlc, val_side hlc]
  -- sums over the four roles
  have hsum : ∀ g : Fin 4 → ℝ, g i = 0 → g l = 0 → ∑ q, g q = g j + g k := by
    intro g hgi hgl
    have hu : (univ : Finset (Fin 4)) = {i, j, k, l} := by
      ext q
      constructor
      · intro _
        rw [mem_insert, mem_insert, mem_insert, mem_singleton]
        exact hall q
      · exact fun _ => mem_univ q
    have n1 : i ∉ ({j, k, l} : Finset (Fin 4)) := by
      rw [mem_insert, mem_insert, mem_singleton]
      exact fun hh => hh.elim hij fun hh => hh.elim hik hil
    have n2 : j ∉ ({k, l} : Finset (Fin 4)) := by
      rw [mem_insert, mem_singleton]
      exact fun hh => hh.elim hjk hjl
    have n3 : k ∉ ({l} : Finset (Fin 4)) := by
      rw [mem_singleton]
      exact hkl
    rw [hu, sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton, hgi, hgl]
    ring
  have hQ : ∑ q, 𝓛.val a q - ∑ q, 𝓛.val b q = (𝓛.val a j - 𝓛.val b j) + (𝓛.val a k - 𝓛.val b k) := by
    rw [← sum_sub_distrib]
    exact hsum (fun q => 𝓛.val a q - 𝓛.val b q) (sub_eq_zero.2 hvi) (sub_eq_zero.2 hvl)
  have hTe : ∑ q : Fin 4, ((q.val : ℝ) - (l.val : ℝ)) * 𝓛.val a q - ∑ q : Fin 4, ((q.val : ℝ) - (l.val : ℝ)) * 𝓛.val b q =
      ((j.val : ℝ) - (l.val : ℝ)) * (𝓛.val a j - 𝓛.val b j) + ((k.val : ℝ) - (l.val : ℝ)) * (𝓛.val a k - 𝓛.val b k) := by
    rw [← sum_sub_distrib]
    rw [hsum (fun q => ((q.val : ℝ) - (l.val : ℝ)) * 𝓛.val a q - ((q.val : ℝ) - (l.val : ℝ)) * 𝓛.val b q)
      (by rw [hvi, sub_self]) (by rw [hvl, sub_self])]
    ring
  obtain ⟨m, hm, hβ⟩ := h3 a ha1
  obtain ⟨m', hm', hβ'⟩ := h3 b hb1
  have ej : 𝓛.val a j = 𝓛.val b j :=
    win_disjoint hg hjk hQ hTe hm hm' hβ hβ' hz hz' hB hQb hΛ fun hv n hn => hsep j hjc a ha1 b hb1 hv n hn
  have ek : 𝓛.val a k = 𝓛.val b k :=
    win_disjoint hg hjk.symm (hQ.trans (add_comm _ _)) (hTe.trans (add_comm _ _)) hm hm' hβ hβ' hz hz' hB hQb hΛ
      fun hv n hn => hsep k hkc a ha1 b hb1 hv n hn
  refine hne (funext fun q => ?_)
  rcases hall q with e | e | e | e
  · rw [e, ha2, hb2]
  · rw [e]
    rw [val_core hjc, val_core hjc] at ej
    exact hinj j hjc a ha1 b hb1 ej
  · rw [e]
    rw [val_core hkc, val_core hkc] at ek
    exact hinj k hkc a ha1 b hb1 ek
  · rw [e]
    exact hside a ha1 b hb1

end

end TrilinearHilbert.Manuscript.Freq

/-!
# Proposition 8.12 and Proposition 9.2 in Proposition 9.3 (pp. 88-90)

* `pairs_card`, **`reps_28`** — the representatives of all groups which occur at a point are counted by (28);
* `side_28` — the total incidence budget of a side role;
* `muB`, `nuB` — the frequency parameters of a dyadic band; `hb_band`, `cp_band` — the losses of Proposition 9.2 in a band
  are polynomial in the band numbers;
* **`pt_labels`** — the pointwise hypothesis `Pt` of Proposition 9.3 from the label tuples.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Freq Modes MeanZero
open scoped Classical

noncomputable section

/-! ### Equation (28) summed over the groups -/

/-- Representatives of different groups are different pairs. -/
theorem pairs_card {Γ A : Type*} (G : Finset Γ) (R : Γ → Finset A) (P : Finset (Γ × A))
    (hR : ∀ g ∈ G, ∀ a ∈ R g, (g, a) ∈ P) : ∑ g ∈ G, (R g).card ≤ P.card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p : (_ : Γ) × A => (p.1, p.2)) (fun p hp => ?_) fun p _ q _ e => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hp)
    exact mem_coe.2 (hR p.1 h1 p.2 h2)
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    have h1 : p1 = q1 := congrArg Prod.fst e
    have h2 : p2 = q2 := congrArg Prod.snd e
    rw [h1, h2]

section Reps

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔐g : 𝒢 → MData Sc d' Prim l w}
  {nB h : ℕ} {𝒰 : Type*} [Fintype 𝒰] {𝔘 : Uses 𝔐g nB h 𝒰}

/-- **Equation (28)** for the representatives of a core role which occur at the point `x` in the amplitude bin `2^e`. -/
theorem reps_28 {x : ℝ} {NT : ℕ} {A : Finset (𝒢 × Fin d')} (hA : A.card ≤ NT)
    (hrep : ∀ u, gi l w (𝔘.dp u) x = 𝔘.cl u → (𝔘.grp u, 𝔘.rep u) ∈ A) {C : ℝ} {e : ℤ}
    (hC : (((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u)).card : ℝ) ≤
      C / tw (e : ℝ) ^ 2)
    (G : Finset 𝒢) (R : 𝒢 → Finset (Fin d'))
    (hR : ∀ g ∈ G, ∀ a ∈ R g, ∃ u, gi l w (𝔘.dp u) x = 𝔘.cl u ∧ 𝔘.grp u = g ∧ 𝔘.rep u = a) :
    ∑ g ∈ G, ((R g).card : ℝ) ≤ min (NT : ℝ) (C * tw (-2 * (e : ℝ))) := by
  have h1 := pairs_card G R ((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u))
    fun g hg a ha => by
      obtain ⟨u, h1, h2, h3⟩ := hR g hg a ha
      refine mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, h1⟩, ?_⟩
      rw [h2, h3]
  have h2 := top_count_min (𝔘 := 𝔘) hA hrep hC
  have h3 : C / tw (e : ℝ) ^ 2 = C * tw (-2 * (e : ℝ)) := by
    have h4 : tw (-2 * (e : ℝ)) * tw (e : ℝ) ^ 2 = 1 := by
      rw [pow_two, ← tw_add, ← tw_add]
      have h5 : -2 * (e : ℝ) + ((e : ℝ) + e) = 0 := by ring
      rw [h5, tw_zero]
    have h6 : tw (e : ℝ) ^ 2 ≠ 0 := (pow_pos (tw_pos _) 2).ne'
    rw [div_eq_iff h6, mul_assoc, h4, mul_one]
  rw [h3] at h2
  refine le_trans ?_ h2
  exact_mod_cast h1

end Reps

/-- **The total incidence budget of the side role**: with the budgets `Sz g s / σ²` of `side_inc`. -/
theorem side_28 {Γ : Type*} (G : Finset Γ) (S : Finset ℕ) (Sz : Γ → ℕ → ℝ) {C : ℝ} (e : ℤ)
    (hS : ∑ g ∈ G, ∑ s ∈ S, Sz g s ≤ C) :
    ∑ g ∈ G, ∑ s ∈ S, Sz g s / tw (e : ℝ) ^ 2 ≤ C * tw (-2 * (e : ℝ)) := by
  have h4 : tw (-2 * (e : ℝ)) * tw (e : ℝ) ^ 2 = 1 := by
    rw [pow_two, ← tw_add, ← tw_add]
    have h5 : -2 * (e : ℝ) + ((e : ℝ) + e) = 0 := by ring
    rw [h5, tw_zero]
  have h6 : tw (e : ℝ) ^ 2 ≠ 0 := (pow_pos (tw_pos _) 2).ne'
  have h7 : ∀ y : ℝ, y / tw (e : ℝ) ^ 2 = y * tw (-2 * (e : ℝ)) := fun y => by
    rw [div_eq_iff h6, mul_assoc, h4, mul_one]
  have h8 : ∑ g ∈ G, ∑ s ∈ S, Sz g s / tw (e : ℝ) ^ 2 = (∑ g ∈ G, ∑ s ∈ S, Sz g s) * tw (-2 * (e : ℝ)) := by
    rw [sum_mul]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun s _ => h7 _
  rw [h8]
  exact mul_le_mul_of_nonneg_right hS (tw_pos _).le

/-! ### The losses in a band -/

/-- The lower frequency parameter of a band. -/
def muB (b : Band) : ℝ := tw (-(b.1 : ℝ))

/-- The upper frequency parameter of a band. -/
def nuB (b : Band) : ℝ := tw ((b.2.1 : ℝ) + 1)

theorem muB_pos (b : Band) : 0 < muB b := tw_pos _

theorem muB_le (b : Band) : muB b ≤ 1 := by
  rw [← tw_zero]
  exact tw_mono (neg_nonpos.2 (Nat.cast_nonneg _))

theorem one_le_nuB (b : Band) : 1 ≤ nuB b := by
  rw [← tw_zero]
  exact tw_mono (by positivity)

theorem log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem log_tw (x : ℝ) : Real.log (tw x) = x * Real.log 2 := Real.log_rpow two_pos x

theorem tw_two : tw 2 = 4 := by
  have h : tw 2 = tw 1 * tw 1 := by
    rw [← tw_add]
    norm_num
  have h1 : tw 1 = 2 := Real.rpow_one 2
  rw [h, h1]
  norm_num

/-- `4 ν` is a power of two. -/
theorem four_nu (b : Band) : 4 * nuB b = tw ((b.2.1 : ℝ) + 3) := by
  unfold nuB
  rw [← tw_two, ← tw_add]
  congr 1
  ring

/-- The total width constant for the dimensions `≤ dm`. -/
def wid (dm Bn : ℕ) : ℝ := ∑ k ∈ range (dm + 1), heightScalarAssemblyWidth (k + 1) Bn

theorem wid_nonneg (dm Bn : ℕ) : 0 ≤ wid dm Bn := sum_nonneg fun k _ => width_nonneg (k + 1) Bn

theorem width_le {d dm : ℕ} (hd : d ≤ dm) (Bn : ℕ) : heightScalarAssemblyWidth (d + 1) Bn ≤ wid dm Bn :=
  single_le_sum (f := fun k => heightScalarAssemblyWidth (k + 1) Bn) (fun k _ => width_nonneg (k + 1) Bn)
    (mem_range.2 (Nat.lt_succ_of_le hd))

/-- The constant of the pair multiplicity. -/
def cA (dm Bn : ℕ) : ℝ := ((dm : ℝ) + 1) * (2 * wid dm Bn + 4)

theorem one_le_cA (dm Bn : ℕ) : 1 ≤ cA dm Bn := by
  have h1 := wid_nonneg dm Bn
  have h2 : (0 : ℝ) ≤ dm := Nat.cast_nonneg _
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

/-- **The pair multiplicity in a band.** -/
theorem hb_band {d dm Bn : ℕ} (hd : d ≤ dm) (b : Band) :
    heightBudget d Bn (muB b) (4 * nuB b) ≤ cA dm Bn * (1 + bn b) := by
  have h1 := wid_nonneg dm Bn
  have hn := bn_nonneg b
  have hA := one_le_cA dm Bn
  unfold heightBudget
  refine max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le hA (by linarith)
  · have e1 : (Real.log (4 * nuB b) - Real.log (muB b)) / Real.log 2 = (b.2.1 : ℝ) + 3 + b.1 := by
      rw [four_nu]
      unfold muB
      rw [log_tw, log_tw, ← sub_mul, mul_div_assoc, div_self log2_pos.ne', mul_one]
      ring
    rw [e1]
    have h2 := width_le hd Bn
    have h3 : ((d + 1 : ℕ) : ℝ) ≤ (dm : ℝ) + 1 := by
      have : (d : ℝ) ≤ dm := by exact_mod_cast hd
      push_cast
      linarith
    have hb1 : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg _
    have hb2 : (0 : ℝ) ≤ b.2.1 := Nat.cast_nonneg _
    have hb3 : (0 : ℝ) ≤ b.2.2 := Nat.cast_nonneg _
    have hwd := width_nonneg (d + 1) Bn
    have h4 : 2 * heightScalarAssemblyWidth (d + 1) Bn + ((b.2.1 : ℝ) + 3 + b.1) + 1 ≤ (2 * wid dm Bn + 4) * (1 + bn b) := by
      have h5 : (b.1 : ℝ) + b.2.1 ≤ bn b := by
        unfold bn
        linarith
      have h6 : 0 ≤ (2 * wid dm Bn + 3) * bn b := mul_nonneg (by linarith) hn
      nlinarith
    unfold cA
    rw [mul_assoc]
    exact mul_le_mul h3 h4 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) dm])

/-- The denominator of the powered count. -/
def cD : ℝ :=
  (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ) * (1 - (1 / 2 : ℝ) ^ (1 / 2080 : ℝ) / (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ))

theorem cD_pos : 0 < cD := by
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (1 / 2 : ℝ) ^ (1 / 2080 : ℝ) < (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ (1 / 2080 : ℝ) / (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ) < 1 := (div_lt_one h1).2 h2
  exact mul_pos h1 (by linarith)

/-- The logarithmic constant. -/
def cE (dm : ℕ) : ℝ := 1 + Real.log (2 + 8 * ((dm : ℝ) + 1) ^ 2) / Real.log 2

theorem one_le_cE (dm : ℕ) : 1 ≤ cE dm := by
  have h1 : 0 ≤ Real.log (2 + 8 * ((dm : ℝ) + 1) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ((dm : ℝ) + 1)])
  exact le_add_of_nonneg_right (div_nonneg h1 log2_pos.le)

/-- **The constant of the powered count in a band.** -/
theorem cp_band {C : ℝ} (hC : 0 < C) {d dm Bn : ℕ} (hd : d ≤ dm) (b : Band) :
    cP C d (muB b) (nuB b) (cA dm Bn * (1 + bn b)) ≤ C * cE dm * cA dm Bn ^ 29 / cD * (1 + bn b) ^ 30 := by
  have hn := bn_nonneg b
  have hA := one_le_cA dm Bn
  have hE := one_le_cE dm
  have hD := cD_pos
  have hdR : (d : ℝ) ≤ dm := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hb1 : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg _
  have hb2 : (0 : ℝ) ≤ b.2.1 := Nat.cast_nonneg _
  have hb3 : (0 : ℝ) ≤ b.2.2 := Nat.cast_nonneg _
  -- the logarithm
  obtain ⟨Tb, hTb⟩ : ∃ Tb, Tb = tw ((b.1 : ℝ) + b.2.1) := ⟨_, rfl⟩
  have hT1 : 1 ≤ Tb := by
    rw [hTb, ← tw_zero]
    exact tw_mono (by linarith)
  have e1 : 4 * nuB b / muB b = 8 * Tb := by
    have h1 : muB b ≠ 0 := (muB_pos b).ne'
    rw [div_eq_iff h1, four_nu, hTb]
    unfold muB
    have h2 : tw 3 = 8 := by
      have h3 : tw 3 = tw 2 * tw 1 := by
        rw [← tw_add]
        norm_num
      have h4 : tw 1 = 2 := Real.rpow_one 2
      rw [h3, tw_two, h4]
      norm_num
    rw [← h2, ← tw_add, ← tw_add]
    congr 1
    ring
  have hsq : ((d : ℝ) + 1) ^ 2 ≤ ((dm : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h5 : 2 + ((d : ℝ) + 1) ^ 2 * (4 * nuB b) / muB b ≤ (2 + 8 * ((dm : ℝ) + 1) ^ 2) * Tb := by
    rw [mul_div_assoc, e1]
    have h6 : ((d : ℝ) + 1) ^ 2 * (8 * Tb) ≤ ((dm : ℝ) + 1) ^ 2 * (8 * Tb) := mul_le_mul_of_nonneg_right hsq (by linarith)
    linarith
  have h6 : 0 < 2 + ((d : ℝ) + 1) ^ 2 * (4 * nuB b) / muB b := by
    rw [mul_div_assoc, e1]
    have : 0 ≤ ((d : ℝ) + 1) ^ 2 * (8 * Tb) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hK0 : 0 < 2 + 8 * ((dm : ℝ) + 1) ^ 2 := by
    have := sq_nonneg ((dm : ℝ) + 1)
    linarith
  have h7 : Real.log (2 + ((d : ℝ) + 1) ^ 2 * (4 * nuB b) / muB b) / Real.log 2 ≤ cE dm - 1 + bn b := by
    have h8 := Real.log_le_log h6 h5
    have hT0 : Tb ≠ 0 := (lt_of_lt_of_le one_pos hT1).ne'
    rw [Real.log_mul hK0.ne' hT0, hTb, log_tw] at h8
    have h9 : cE dm - 1 = Real.log (2 + 8 * ((dm : ℝ) + 1) ^ 2) / Real.log 2 := add_sub_cancel_left _ _
    rw [h9]
    have h10 := div_le_div_of_nonneg_right h8 log2_pos.le
    have e3 : (Real.log (2 + 8 * ((dm : ℝ) + 1) ^ 2) + ((b.1 : ℝ) + b.2.1) * Real.log 2) / Real.log 2 =
        Real.log (2 + 8 * ((dm : ℝ) + 1) ^ 2) / Real.log 2 + ((b.1 : ℝ) + b.2.1) := by
      rw [add_div, mul_div_cancel_right₀ _ log2_pos.ne']
    rw [e3] at h10
    have h11 : (b.1 : ℝ) + b.2.1 ≤ bn b := by
      unfold bn
      linarith
    linarith
  have h8 : 1 + Real.log (2 + ((d : ℝ) + 1) ^ 2 * (4 * nuB b) / muB b) / Real.log 2 ≤ cE dm * (1 + bn b) := by
    have h9 : 0 ≤ (cE dm - 1) * bn b := mul_nonneg (by linarith) hn
    nlinarith
  have h9 : 0 ≤ C * (cA dm Bn * (1 + bn b)) ^ 29 / cD :=
    div_nonneg (mul_nonneg hC.le (pow_nonneg (mul_nonneg (by linarith) (by linarith)) 29)) hD.le
  have e2 : cP C d (muB b) (nuB b) (cA dm Bn * (1 + bn b)) =
      (1 + Real.log (2 + ((d : ℝ) + 1) ^ 2 * (4 * nuB b) / muB b) / Real.log 2) *
        (C * (cA dm Bn * (1 + bn b)) ^ 29 / cD) := by
    unfold cP
    show _ / cD = _
    ring
  rw [e2]
  refine (mul_le_mul_of_nonneg_right h8 h9).trans (le_of_eq ?_)
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + bn b := ⟨_, rfl⟩
  rw [← hy, mul_pow]
  ring

/-- `1 + n ≤ 2^n` for the band number. -/
theorem bn_exp (b : Band) : (1 + bn b) ^ 30 ≤ tw (((30 : ℕ) : ℝ) * bn b) := by
  have e : bn b = ((b.1 + b.2.1 + b.2.2 : ℕ) : ℝ) := by
    unfold bn
    push_cast
    ring
  have h1 : 1 + bn b ≤ tw (bn b) := by
    rw [e]
    have h2 : tw ((b.1 + b.2.1 + b.2.2 : ℕ) : ℝ) = 2 ^ (b.1 + b.2.1 + b.2.2) := Real.rpow_natCast 2 _
    rw [h2]
    have h3 : 1 + (b.1 + b.2.1 + b.2.2) ≤ 2 ^ (b.1 + b.2.1 + b.2.2) := by
      have := Nat.lt_two_pow_self (n := b.1 + b.2.1 + b.2.2)
      omega
    exact_mod_cast h3
  have h4 : tw (((30 : ℕ) : ℝ) * bn b) = tw (bn b) ^ 30 := by
    rw [mul_comm, tw_mul, Real.rpow_natCast]
  rw [h4]
  exact pow_le_pow_left₀ (by linarith [bn_nonneg b]) h1 30

/-- The common constant of the losses. -/
def cPc (C : ℝ) (dm Bn : ℕ) : ℝ := 1 + cA dm Bn + C * cE dm * cA dm Bn ^ 29 / cD

/-- The polynomial loss of the core estimate. -/
def cPl (C : ℝ) (dm Bn : ℕ) : ℝ := cPc C dm Bn ^ 2 * (16 * ((30 : ℕ) : ℝ) + 1) ^ 30

/-! ### The hypothesis of Proposition 9.3 -/

/-- **The pointwise hypothesis of Proposition 9.3.**  For every bin, band and group a family of tested label tuples with the
properties of `Lbl.Ok` is given; (28) bounds the representatives of the core roles over all groups, and the total incidence
budget of a side role is at most `Cp 2^{-2e}`.  Then `Pt` holds for the numbers of tuples. -/
theorem pt_labels : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Γ : Type*} (G : Finset Γ) (S : Finset ℕ)
    (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band) (𝓛 : (Fin 4 → ℤ) → Band → Γ → Lbl d') (co : Finset (Fin 4))
    (d : Γ → ℕ) (ϑ : ∀ g, Fin (d g) → ℝ) {w Ξ E B Qb θ Cp Ds : ℝ} {h h' dm Bn E₀ Dd : ℕ},
    (co = univ ∨ ∃ l, co = univ.erase l) → (∀ e b g, (𝓛 e b g).core = co) → (∀ e b g, (𝓛 e b g).scl = S) →
    -- the label tuples
    (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, (𝓛 e b g).Ok w (ϑ g) h h' Ξ E (muB b) (nuB b) B Qb) → (∀ g ∈ G, d g ≤ dm) →
    -- the boxes and the resolution
    1 ≤ Bn → 4 * B ≤ Bn → 288 * B ≤ Qb → (∀ b ∈ 𝓑, 8 * nuB b ≤ Ξ / 2) → Cres * ((dm : ℝ) + 1) ^ 2 * (4 * B) ≤ Qb →
    (∀ b ∈ 𝓑, Cres * ((dm : ℝ) + 1) ^ 2 * (4 * nuB b) ≤ Ξ / 2) → 0 ≤ B →
    -- equation (28) and the side budget
    (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i ∈ co, ∑ g ∈ G, (((𝓛 e b g).reps i).card : ℝ) ≤ min Ds (Cp * tw (-2 * (e i : ℝ)))) →
    (∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i ∉ co, ∑ g ∈ G, ∑ s ∈ S, (𝓛 e b g).bS s ≤ Cp * tw (-2 * (e i : ℝ))) →
    0 ≤ θ → θ ≤ 1 / 240 →
      Pt G S 𝓔 𝓑 p0 θ Cp Ds (cPl C dm Bn) E₀ Dd fun e b g s => (((𝓛 e b g).Tp s).card : ℝ) := by
  obtain ⟨C, Cres, hC, hres, H92⟩ := prop_9_2
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro d' Γ G S 𝓔 𝓑 𝓛 co d ϑ w Ξ E B Qb θ Cp Ds h h' dm Bn E₀ Dd hco hcore hscl hOk hdim hBn hBB hQ hS hQr hSr hB0 h28 hsd
    hθ hθ1
  have hA := one_le_cA dm Bn
  have hE := one_le_cE dm
  have hK1 : 0 ≤ C * cE dm * cA dm Bn ^ 29 / cD :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith)) (pow_nonneg (by linarith) 29)) cD_pos.le
  have hPc : 1 ≤ cPc C dm Bn := by
    unfold cPc
    linarith
  -- the sizes
  obtain ⟨sz, hszd⟩ : ∃ sz : (Fin 4 → ℤ) → Band → Fin 4 → Γ → ℝ, ∀ e b i g, sz e b i g = |((𝓛 e b g).cfg (d g)).sz i| :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hsz0 : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ i, 0 ≤ ((𝓛 e b g).cfg (d g)).sz i := by
    intro e he b hb g hg i
    unfold Cfg.sz
    split_ifs with hi
    · exact Nat.cast_nonneg _
    · exact sum_nonneg (hOk e he b hb g hg).b0
  have hszE : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ i, sz e b i g = ((𝓛 e b g).cfg (d g)).sz i := fun e he b hb g hg i => by
    rw [hszd, abs_of_nonneg (hsz0 e he b hb g hg i)]
  -- the counts
  have hNs : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ f : ℝ → ℝ, ∑ s ∈ S, f (((𝓛 e b g).Tp s).card : ℝ) =
      ∑ s ∈ ((𝓛 e b g).cfg (d g)).scl, f (((𝓛 e b g).cfg (d g)).N s) := by
    intro e he b hb g hg f
    have h1 : ((𝓛 e b g).cfg (d g)).scl = S := hscl e b g
    rw [h1]
    refine sum_congr rfl fun s hs => ?_
    rw [tup_card (hOk e he b hb g hg) (by rw [hscl e b g]; exact hs)]
  -- Proposition 9.2 for one group
  have key : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ g ∈ G, ∀ M : ℝ, 1 ≤ M → (∀ i, ((𝓛 e b g).cfg (d g)).sz i ≤ M) →
      (∀ i j, i ≠ j → ∑ s ∈ ((𝓛 e b g).cfg (d g)).scl, ((𝓛 e b g).cfg (d g)).N s ≤
        cA dm Bn * (1 + bn b) * (((𝓛 e b g).cfg (d g)).sz i * ((𝓛 e b g).cfg (d g)).sz j)) ∧
        ∑ s ∈ ((𝓛 e b g).cfg (d g)).scl, ((𝓛 e b g).cfg (d g)).N s ^ p0 ≤
          C * cE dm * cA dm Bn ^ 29 / cD * (1 + bn b) ^ 30 * (M ^ 2) ^ p0 := by
    intro e he b hb g hg M hM hMs
    have hdR : ((d g : ℕ) : ℝ) ≤ dm := by exact_mod_cast hdim g hg
    have hd0 : (0 : ℝ) ≤ (d g : ℕ) := Nat.cast_nonneg _
    have hsq : ((d g : ℝ) + 1) ^ 2 ≤ ((dm : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have g1 : Cres * ((d g : ℝ) + 1) ^ 2 * (4 * B) ≤ Qb :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hres.le) (by linarith)).trans hQr
    have g2 : Cres * ((d g : ℝ) + 1) ^ 2 * (4 * nuB b) ≤ Ξ / 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hres.le) (by linarith [one_le_nuB b])).trans (hSr b hb)
    obtain ⟨p1, p2⟩ := H92 (d g) ((𝓛 e b g).cfg (d g)) w (xiv (ϑ g) h') (muB b) (nuB b) B Qb (Ξ / 2) M (cA dm Bn * (1 + bn b)) Bn
      (cfg_ok (hOk e he b hb g hg)) hBn hBB hQ (hS b hb) (hb_band (hdim g hg) b) hM hMs g1 g2
    exact ⟨p1, p2.trans (mul_le_mul_of_nonneg_right (cp_band hC (hdim g hg) b)
      (Real.rpow_nonneg (sq_nonneg M) _))⟩
  -- the largest size
  have hcm : ∃ j, j ∈ co := by
    rcases hco with h1 | ⟨l, h1⟩
    · exact ⟨0, by rw [h1]; exact mem_univ 0⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ l := exists_ne l
      exact ⟨j, by rw [h1]; exact mem_erase.2 ⟨hj, mem_univ j⟩⟩
  have hmax : ∀ e b g, ∃ j : Fin 4, e ∈ 𝓔 → b ∈ 𝓑 → g ∈ G → ∑ s ∈ S, (((𝓛 e b g).Tp s).card : ℝ) ^ p0 ≤
      C * cE dm * cA dm Bn ^ 29 / cD * (1 + bn b) ^ 30 * sz e b j g ^ (2 * p0) := by
    intro e b g
    by_cases hc : e ∈ 𝓔 ∧ b ∈ 𝓑 ∧ g ∈ G
    · obtain ⟨he, hb, hg⟩ := hc
      have hn := bn_nonneg b
      obtain ⟨M₀, hM₀1, hM₀⟩ : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ i, ((𝓛 e b g).cfg (d g)).sz i ≤ M₀ := by
        refine ⟨1 + ∑ i, ((𝓛 e b g).cfg (d g)).sz i, le_add_of_nonneg_right (sum_nonneg fun i _ => hsz0 e he b hb g hg i),
          fun i => ?_⟩
        have h1 := single_le_sum (f := fun i => ((𝓛 e b g).cfg (d g)).sz i) (fun i _ => hsz0 e he b hb g hg i) (mem_univ i)
        linarith
      obtain ⟨j, hj⟩ := powered_max ((𝓛 e b g).cfg (d g)).scl ((𝓛 e b g).cfg (d g)).N (fun s _ => Cfg.N_nonneg _ s)
        (sz := ((𝓛 e b g).cfg (d g)).sz) (L₀ := cA dm Bn * (1 + bn b))
        (Kb := C * cE dm * cA dm Bn ^ 29 / cD * (1 + bn b) ^ 30) p0_pos (hsz0 e he b hb g hg)
        (mul_nonneg hK1 (pow_nonneg (by linarith) 30))
        (by
          obtain ⟨i, hi⟩ := hcm
          have hi' : i ∈ ((𝓛 e b g).cfg (d g)).core := by
            show i ∈ (𝓛 e b g).core
            rw [hcore]
            exact hi
          exact ⟨i, (((𝓛 e b g).cfg (d g)).lab i).card, if_pos hi'⟩)
        (key e he b hb g hg M₀ hM₀1 hM₀).1 fun M hM hMs => (key e he b hb g hg M hM hMs).2
      refine ⟨j, fun _ _ _ => ?_⟩
      rw [hszE e he b hb g hg j]
      exact le_trans (le_of_eq (hNs e he b hb g hg fun x => x ^ p0)) hj
    · exact ⟨0, fun he hb hg => absurd ⟨he, hb, hg⟩ hc⟩
  choose jm hjm using hmax
  refine ⟨fun _ _ _ _ => Nat.cast_nonneg _, co, sz, jm, fun b => cA dm Bn * (1 + bn b),
    fun b => C * cE dm * cA dm Bn ^ 29 / cD * (1 + bn b) ^ 30, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hco with h1 | ⟨l, h1⟩
    · left
      rw [h1]
      exact mem_univ i
    · by_cases hi : i = l
      · right
        rw [h1]
        exact mem_erase.2 ⟨fun hj => hij (hi.trans hj.symm), mem_univ j⟩
      · left
        rw [h1]
        exact mem_erase.2 ⟨hi, mem_univ i⟩
  · intro e b i g
    rw [hszd]
    exact abs_nonneg _
  · intro b
    exact mul_nonneg (by linarith) (by linarith [bn_nonneg b])
  · intro b
    exact mul_nonneg hK1 (pow_nonneg (by linarith [bn_nonneg b]) 30)
  · -- the first inequality of (34)
    intro e he b hb g hg i j hij
    have hM₀ : ∀ i, ((𝓛 e b g).cfg (d g)).sz i ≤ 1 + ∑ i, ((𝓛 e b g).cfg (d g)).sz i := fun i => by
      have h1 := single_le_sum (f := fun i => ((𝓛 e b g).cfg (d g)).sz i) (fun i _ => hsz0 e he b hb g hg i) (mem_univ i)
      linarith
    have h1 := (key e he b hb g hg _ (le_add_of_nonneg_right (sum_nonneg fun i _ => hsz0 e he b hb g hg i)) hM₀).1 i j hij
    rw [hszE e he b hb g hg i, hszE e he b hb g hg j]
    exact le_trans (le_of_eq (hNs e he b hb g hg fun x => x)) h1
  · -- the second inequality of (34)
    intro e he b hb g hg
    exact hjm e b g he hb hg
  · -- the sizes over the groups
    intro e he b hb i
    by_cases hi : i ∈ co
    · refine le_trans (sum_le_sum fun g hg => ?_) ((h28 e he b hb i hi).trans (min_le_right _ _))
      rw [hszE e he b hb g hg i]
      have hi' : i ∈ ((𝓛 e b g).cfg (d g)).core := by
        show i ∈ (𝓛 e b g).core
        rw [hcore]
        exact hi
      have h1 : ((𝓛 e b g).cfg (d g)).sz i = ((((𝓛 e b g).cfg (d g)).lab i).card : ℝ) := if_pos hi'
      rw [h1]
      exact_mod_cast lab_card (𝓛 := 𝓛 e b g) (d := d g) i
    · refine le_trans (sum_le_sum fun g hg => ?_) (hsd e he b hb i hi)
      rw [hszE e he b hb g hg i]
      have hi' : i ∉ ((𝓛 e b g).cfg (d g)).core := by
        show i ∉ (𝓛 e b g).core
        rw [hcore]
        exact hi
      have h1 : ((𝓛 e b g).cfg (d g)).sz i = ∑ s ∈ ((𝓛 e b g).cfg (d g)).scl, ((𝓛 e b g).cfg (d g)).bS s := if_neg hi'
      have h2 : ((𝓛 e b g).cfg (d g)).scl = S := hscl e b g
      rw [h1, h2]
      exact le_refl _
  · intro e he b hb i hi
    refine le_trans (sum_le_sum fun g hg => ?_) ((h28 e he b hb i hi).trans (min_le_left _ _))
    rw [hszE e he b hb g hg i]
    have hi' : i ∈ ((𝓛 e b g).cfg (d g)).core := by
      show i ∈ (𝓛 e b g).core
      rw [hcore]
      exact hi
    have h1 : ((𝓛 e b g).cfg (d g)).sz i = ((((𝓛 e b g).cfg (d g)).lab i).card : ℝ) := if_pos hi'
    rw [h1]
    exact_mod_cast lab_card (𝓛 := 𝓛 e b g) (d := d g) i
  · -- the losses
    intro b _
    have hn := bn_nonneg b
    have h1 : (1 : ℝ) ≤ 1 + bn b := by linarith
    have h2 : 1 + bn b ≤ (1 + bn b) ^ 30 := le_self_pow₀ h1 (by norm_num)
    have h3 : 0 ≤ (1 + bn b) ^ 30 := by linarith
    have hc1 : cA dm Bn ≤ cPc C dm Bn := by
      unfold cPc
      linarith
    have hc2 : C * cE dm * cA dm Bn ^ 29 / cD ≤ cPc C dm Bn := by
      unfold cPc
      linarith
    refine loss_bound (c := 30) hPc hn hθ (by linarith) (by push_cast; linarith) (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg hK1 h3) ?_ ?_
    · exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right hc1 h3)
    · exact (mul_le_mul_of_nonneg_right hc2 h3).trans (mul_le_mul_of_nonneg_left (bn_exp b) (by linarith))

end

end TrilinearHilbert.Manuscript.Core
