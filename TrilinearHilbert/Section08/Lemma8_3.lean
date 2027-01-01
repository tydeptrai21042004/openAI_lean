/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.Lemma8_1
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6
import TrilinearHilbert.Section09.Proposition9_2

/-!
# Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent

## Contents

1. Section 8.3 (p. 66): the common progression multiplier
2. Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent
3. Lemma 8.3 of the manuscript, full statement (pp. 68-69)
-/

/-!
# Section 8.3 (p. 66): the common progression multiplier

The four roles carry the gauge phases `c_j p_{ρ_j}(y_j)` with different offsets `ρ_j`, along a progression `y_j = y_0 + j t`.
The coefficients satisfy `∑ c_j = ∑ j c_j = ∑ j² c_j = 0`.

* `mulM` — the multiplier: the slightly enlarged cutoffs times `e(∑ c_j (θ_z y_j)ᵀ C_z d_{ρ_j}(y_j))`;
* **`gauge_prod`** — on the supports of the four cutoffs the product of the gauge phases is the multiplier;
* `mulM_per` — it is periodic on the `ϑ`-torus, `ϑ = θ_z / Q₀`;
* `mulM_local`, **`mulM_gev`** — near each point it is the cutoff times an ordinary character, hence it has Gevrey bounds;
* `per_exp` — the truncated Fourier expansion of a periodic Gevrey function;
* `tor_val` — a trigonometric sum at a point of the torus `H` is its value at a real point: the supremum on `H`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open Finset MeasureTheory
open TagPath (Tag)
open Chart Weyl Modes
open scoped Classical Real

noncomputable section

variable {κ : Type*} [Fintype κ]

/-! ### Bilinear identities -/

theorem qf_lin2 (C : Matrix κ κ ℚ) (a b p q : κ → ℝ) (s t : ℝ) :
    qf C (fun i => a i + s * b i) (fun i => p i + t * q i) = qf C a p + t * qf C a q + s * qf C b p + s * t * qf C b q := by
  have e1 : (fun i => a i + s * b i) = a + fun i => b i * s := by
    funext i
    show a i + s * b i = a i + b i * s
    ring
  have e2 : (fun i => p i + t * q i) = p + fun i => q i * t := by
    funext i
    show p i + t * q i = p i + q i * t
    ring
  rw [e1, e2, qf_add_left, qf_add_right, qf_add_right, qf_smul_left, qf_smul_left, qf_smul_right, qf_smul_right]
  ring

/-- **The moment conditions** `∑ c_j = ∑ j c_j = ∑ j² c_j = 0`. -/
structure Mom (c : Fin 4 → ℚ) : Prop where
  m0 : (c 0 : ℝ) + c 1 + c 2 + c 3 = 0
  m1 : (c 1 : ℝ) + 2 * c 2 + 3 * c 3 = 0
  m2 : (c 1 : ℝ) + 4 * c 2 + 9 * c 3 = 0

variable {c : Fin 4 → ℚ}

/-- **Cancellation of the common terms** along the progression. -/
theorem cross4 (hc : Mom c) (C : Matrix κ κ ℚ) (a b p q : κ → ℝ) :
    ∑ j : Fin 4, (c j : ℝ) * qf C (fun i => a i + (j.val : ℝ) * b i) (fun i => p i + (j.val : ℝ) * q i) = 0 := by
  have h : ∀ j : Fin 4, (c j : ℝ) * qf C (fun i => a i + (j.val : ℝ) * b i) (fun i => p i + (j.val : ℝ) * q i) =
      (c j : ℝ) * (qf C a p + (j.val : ℝ) * qf C a q + (j.val : ℝ) * qf C b p + (j.val : ℝ) * (j.val : ℝ) * qf C b q) :=
    fun j => by rw [qf_lin2]
  rw [sum_congr rfl fun j _ => h j, Fin.sum_univ_four]
  have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : (((1 : Fin 4).val : ℕ) : ℝ) = 1 := Nat.cast_one
  have e2 : (((2 : Fin 4).val : ℕ) : ℝ) = 2 := by
    show ((2 : ℕ) : ℝ) = 2
    norm_num
  have e3 : (((3 : Fin 4).val : ℕ) : ℝ) = 3 := by
    show ((3 : ℕ) : ℝ) = 3
    norm_num
  rw [e0, e1, e2, e3]
  linear_combination (qf C a p) * hc.m0 + (qf C a q + qf C b p) * hc.m1 + (qf C b q) * hc.m2

/-- The quadratic terms `λ_z y_j²` cancel. -/
theorem quad4 (hc : Mom c) (lam y t : ℝ) : ∑ j : Fin 4, (c j : ℝ) * (lam * (y + (j.val : ℝ) * t) ^ 2) = 0 := by
  rw [Fin.sum_univ_four]
  have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : (((1 : Fin 4).val : ℕ) : ℝ) = 1 := Nat.cast_one
  have e2 : (((2 : Fin 4).val : ℕ) : ℝ) = 2 := by
    show ((2 : ℕ) : ℝ) = 2
    norm_num
  have e3 : (((3 : Fin 4).val : ℕ) : ℝ) = 3 := by
    show ((3 : ℕ) : ℝ) = 3
    norm_num
  rw [e0, e1, e2, e3]
  linear_combination (lam * y ^ 2) * hc.m0 + (2 * lam * y * t) * hc.m1 + (lam * t ^ 2) * hc.m2

/-! ### The multiplier -/

/-- The horizontal position `θ_z y_j = Q₀ (ϑ y_0 + j ϑ t)` as a function on the double torus. -/
def uj (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (j : Fin 4) : κ → ℝ :=
  fun i => (Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * ((Q0 : ℝ) * x (Sum.inr i))

/-- `d_ρ` as a function of the horizontal position. -/
def dj (ρ u : κ → ℝ) : κ → ℝ := fun i => ρ i + Int.fract (u i - ρ i)

/-- The remaining phase. -/
def Sph (c : Fin 4 → ℚ) (C : Matrix κ κ ℚ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) : ℝ :=
  ∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (dj (ρ j) (uj Q0 x j))

/-- The four enlarged cutoffs. -/
def Fct (δ : ℝ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) : ℂ :=
  ∏ j : Fin 4, ((zt (δ / 2) (ρ j) (uj Q0 x j) : ℝ) : ℂ)

/-- **The common progression multiplier.** -/
def mulM (δ : ℝ) (c : Fin 4 → ℚ) (C : Matrix κ κ ℚ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) : ℂ :=
  Fct δ ρ Q0 x * ep (Sph c C ρ Q0 x)

/-- The multiplier is bounded by one. -/
theorem mulM_le (δ : ℝ) (c : Fin 4 → ℚ) (C : Matrix κ κ ℚ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) :
    ‖mulM δ c C ρ Q0 x‖ ≤ 1 := by
  unfold mulM Fct
  rw [norm_mul, ep_norm, mul_one, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [Complex.norm_real]
  exact zt_abs _ _

/-- The enlarged cutoff is one on the support of the cutoff. -/
theorem zt_enl {δ : ℝ} (hδ : 0 < δ) {ρ u : κ → ℝ} (h : zt δ ρ u ≠ 0) : zt (δ / 2) ρ u = 1 := by
  unfold zt at h ⊢
  refine prod_eq_one fun i _ => ?_
  have h1 : ct δ (Int.fract (u i - ρ i)) ≠ 0 := fun h0 => h (prod_eq_zero (mem_univ i) h0)
  have h2 : δ < Int.fract (u i - ρ i) := not_le.1 fun h3 => h1 (ct_left hδ h3)
  have h3 : Int.fract (u i - ρ i) < 1 - δ := not_le.1 fun h3 => h1 (ct_right hδ h3)
  exact ct_one (half_pos hδ) (by linarith) (by linarith)

/-- **On the supports of the four cutoffs the gauge phases multiply to the common multiplier.** -/
theorem gauge_prod (hc : Mom c) {δ : ℝ} (hδ : 0 < δ) (z : Tag κ) (ρ : Fin 4 → κ → ℝ) {ϑ : κ → ℝ} {Q0 : ℕ}
    (hϑ : ∀ i, z.θ i = Q0 * ϑ i) (y t : ℝ) :
    ∏ j : Fin 4, ((zt δ (ρ j) (fun i => z.θ i * (y + (j.val : ℝ) * t)) : ℝ) : ℂ) *
        ep ((c j : ℝ) * gaugeP z (ρ j) (y + (j.val : ℝ) * t)) =
      mulM δ c z.C ρ Q0 (Sum.elim (fun i => ϑ i * y) fun i => ϑ i * t) *
        ∏ j : Fin 4, ((zt δ (ρ j) (fun i => z.θ i * (y + (j.val : ℝ) * t)) : ℝ) : ℂ) := by
  obtain ⟨x, hx⟩ : ∃ x : κ ⊕ κ → ℝ, x = Sum.elim (fun i => ϑ i * y) fun i => ϑ i * t := ⟨_, rfl⟩
  rw [← hx]
  have hu : ∀ j : Fin 4, (fun i => z.θ i * (y + (j.val : ℝ) * t)) = uj Q0 x j := by
    intro j
    funext i
    rw [hx]
    show z.θ i * (y + (j.val : ℝ) * t) = (Q0 : ℝ) * (ϑ i * y) + (j.val : ℝ) * ((Q0 : ℝ) * (ϑ i * t))
    rw [hϑ]
    ring
  have hg : ∀ j : Fin 4, gaugeP z (ρ j) (y + (j.val : ℝ) * t) =
      z.lam * (y + (j.val : ℝ) * t) ^ 2 + qf z.C (uj Q0 x j) (dj (ρ j) (uj Q0 x j)) := by
    intro j
    have e : gaugeD z (ρ j) (y + (j.val : ℝ) * t) = dj (ρ j) (uj Q0 x j) := by
      rw [← hu j]
      rfl
    unfold gaugeP
    rw [e, hu j]
  rw [prod_mul_distrib, ep_sum]
  have hS : ∑ j : Fin 4, (c j : ℝ) * gaugeP z (ρ j) (y + (j.val : ℝ) * t) = Sph c z.C ρ Q0 x := by
    have h1 : ∀ j : Fin 4, (c j : ℝ) * gaugeP z (ρ j) (y + (j.val : ℝ) * t) =
        (c j : ℝ) * (z.lam * (y + (j.val : ℝ) * t) ^ 2) + (c j : ℝ) * qf z.C (uj Q0 x j) (dj (ρ j) (uj Q0 x j)) :=
      fun j => by rw [hg j, mul_add]
    rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, quad4 hc, zero_add]
    rfl
  rw [hS]
  by_cases h0 : ∏ j : Fin 4, ((zt δ (ρ j) (fun i => z.θ i * (y + (j.val : ℝ) * t)) : ℝ) : ℂ) = 0
  · rw [h0, zero_mul, mul_zero]
  · have h2 : Fct δ ρ Q0 x = 1 := by
      unfold Fct
      refine prod_eq_one fun j _ => ?_
      have h3 : ((zt δ (ρ j) (fun i => z.θ i * (y + (j.val : ℝ) * t)) : ℝ) : ℂ) ≠ 0 := fun h4 =>
        h0 (prod_eq_zero (mem_univ j) h4)
      rw [hu j] at h3
      rw [zt_enl hδ fun h4 => h3 (by rw [h4, Complex.ofReal_zero]), Complex.ofReal_one]
    unfold mulM
    rw [h2, one_mul, mul_comm]

/-! ### Carries -/

/-- The integer parts. -/
def nfl (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (j : Fin 4) : κ → ℤ := fun i => ⌊uj Q0 x j i - ρ j i⌋

/-- The carry vector `k_j` of a family of integer vectors. -/
def carry (n : Fin 4 → κ → ℤ) (j : Fin 4) : κ → ℤ := fun i => n j i - (n 0 i + (j.val : ℤ) * (n 1 i - n 0 i))

theorem dj_eq (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (j : Fin 4) :
    dj (ρ j) (uj Q0 x j) = uj Q0 x j - lat (nfl ρ Q0 x j) := by
  funext i
  show ρ j i + Int.fract (uj Q0 x j i - ρ j i) = uj Q0 x j i - ((⌊uj Q0 x j i - ρ j i⌋ : ℤ) : ℝ)
  rw [← Int.self_sub_floor (uj Q0 x j i - ρ j i)]
  ring

/-- **Only the carries remain in the phase.** -/
theorem Sph_carry (hc : Mom c) (C : Matrix κ κ ℚ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (n : Fin 4 → κ → ℤ) :
    ∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (uj Q0 x j - lat (n j)) =
      -∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (lat (carry n j)) := by
  obtain ⟨a, ha⟩ : ∃ a : κ → ℝ, ∀ i, a i = (Q0 : ℝ) * x (Sum.inl i) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : κ → ℝ, ∀ i, b i = (Q0 : ℝ) * x (Sum.inr i) := ⟨_, fun _ => rfl⟩
  have hu : ∀ j, uj Q0 x j = fun i => a i + (j.val : ℝ) * b i := fun j => funext fun i => by
    rw [ha, hb]
    rfl
  -- the common part, affine in `j`
  obtain ⟨p, hp⟩ : ∃ p : κ → ℝ, ∀ i, p i = a i - (n 0 i : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : κ → ℝ, ∀ i, q i = b i - ((n 1 i : ℝ) - (n 0 i : ℝ)) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j : Fin 4, uj Q0 x j - lat (n j) = (fun i => p i + (j.val : ℝ) * q i) - lat (carry n j) := by
    intro j
    funext i
    rw [hu]
    show a i + (j.val : ℝ) * b i - (n j i : ℝ) =
      p i + (j.val : ℝ) * q i - ((n j i - (n 0 i + (j.val : ℤ) * (n 1 i - n 0 i)) : ℤ) : ℝ)
    rw [hp, hq]
    push_cast
    ring
  have h2 : ∀ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (uj Q0 x j - lat (n j)) =
      (c j : ℝ) * qf C (fun i => a i + (j.val : ℝ) * b i) (fun i => p i + (j.val : ℝ) * q i) -
        (c j : ℝ) * qf C (uj Q0 x j) (lat (carry n j)) := by
    intro j
    rw [h1 j, qf_sub_right, mul_sub]
    rw [← hu j]
  rw [sum_congr rfl fun j _ => h2 j, sum_sub_distrib, cross4 hc, zero_sub]

theorem Sph_eq (hc : Mom c) (C : Matrix κ κ ℚ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) :
    Sph c C ρ Q0 x = -∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (lat (carry (nfl ρ Q0 x) j)) := by
  rw [← Sph_carry hc]
  unfold Sph
  exact sum_congr rfl fun j _ => by rw [dj_eq]

/-! ### Periodicity -/

theorem uj_shift (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (m : κ ⊕ κ → ℤ) (j : Fin 4) :
    uj Q0 (fun s => x s + (m s : ℝ)) j = fun i => uj Q0 x j i +
      (((Q0 : ℤ) * (m (Sum.inl i) + (j.val : ℤ) * m (Sum.inr i)) : ℤ) : ℝ) := by
  funext i
  show (Q0 : ℝ) * (x (Sum.inl i) + (m (Sum.inl i) : ℝ)) + (j.val : ℝ) * ((Q0 : ℝ) * (x (Sum.inr i) + (m (Sum.inr i) : ℝ))) =
    (Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * ((Q0 : ℝ) * x (Sum.inr i)) + _
  push_cast
  ring

/-- **The multiplier is periodic on the `ϑ`-torus**, since `Q₀` clears the entries of `c_j C_z`. -/
theorem mulM_per (hc : Mom c) {δ : ℝ} {C : Matrix κ κ ℚ} {ρ : Fin 4 → κ → ℝ} {Q0 : ℕ}
    (hQ : ∀ j i i', ∃ z : ℤ, (Q0 : ℝ) * ((c j : ℝ) * (C i i' : ℝ)) = z) (x : κ ⊕ κ → ℝ) (m : κ ⊕ κ → ℤ) :
    mulM δ c C ρ Q0 (fun s => x s + (m s : ℝ)) = mulM δ c C ρ Q0 x := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → κ → ℤ, ∀ j i, g j i = (Q0 : ℤ) * (m (Sum.inl i) + (j.val : ℤ) * m (Sum.inr i)) :=
    ⟨_, fun _ _ => rfl⟩
  have hu : ∀ j, uj Q0 (fun s => x s + (m s : ℝ)) j = fun i => uj Q0 x j i + (g j i : ℝ) := fun j => by
    rw [uj_shift]
    exact funext fun i => by rw [hg]
  have hF : Fct δ ρ Q0 (fun s => x s + (m s : ℝ)) = Fct δ ρ Q0 x := by
    unfold Fct
    exact prod_congr rfl fun j _ => by rw [hu, zt_periodic]
  -- the integer parts move by `g`, the carries do not
  have hn : ∀ j i, nfl ρ Q0 (fun s => x s + (m s : ℝ)) j i = nfl ρ Q0 x j i + g j i := by
    intro j i
    show ⌊uj Q0 (fun s => x s + (m s : ℝ)) j i - ρ j i⌋ = ⌊uj Q0 x j i - ρ j i⌋ + g j i
    rw [hu, ← Int.floor_add_intCast]
    congr 1
    ring
  have hk : ∀ j, carry (nfl ρ Q0 (fun s => x s + (m s : ℝ))) j = carry (nfl ρ Q0 x) j := by
    intro j
    funext i
    unfold carry
    rw [hn, hn, hn, hg, hg, hg]
    have e0 : (((0 : Fin 4).val : ℕ) : ℤ) = 0 := Nat.cast_zero
    have e1 : (((1 : Fin 4).val : ℕ) : ℤ) = 1 := Nat.cast_one
    rw [e0, e1]
    ring
  -- the change of the phase is an integer
  have hS : ∃ zz : ℤ, Sph c C ρ Q0 (fun s => x s + (m s : ℝ)) = Sph c C ρ Q0 x - zz := by
    choose zc hzc using hQ
    refine ⟨∑ j : Fin 4, ∑ i, ∑ i', (m (Sum.inl i) + (j.val : ℤ) * m (Sum.inr i)) * (zc j i i' * carry (nfl ρ Q0 x) j i'), ?_⟩
    rw [Sph_eq hc, Sph_eq hc]
    have h1 : ∀ j : Fin 4, (c j : ℝ) * qf C (uj Q0 (fun s => x s + (m s : ℝ)) j)
        (lat (carry (nfl ρ Q0 (fun s => x s + (m s : ℝ))) j)) =
          (c j : ℝ) * qf C (uj Q0 x j) (lat (carry (nfl ρ Q0 x) j)) +
            ((∑ i, ∑ i', (m (Sum.inl i) + (j.val : ℤ) * m (Sum.inr i)) * (zc j i i' * carry (nfl ρ Q0 x) j i') : ℤ) : ℝ) := by
      intro j
      have h2 : (fun i => uj Q0 x j i + (g j i : ℝ)) = uj Q0 x j + lat (g j) := rfl
      rw [hk, hu, h2, qf_add_left, mul_add]
      congr 1
      unfold qf
      rw [mul_sum, Int.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, Int.cast_sum]
      refine sum_congr rfl fun i' _ => ?_
      show (c j : ℝ) * ((g j i : ℝ) * ((C i i' : ℝ) * ((carry (nfl ρ Q0 x) j i' : ℤ) : ℝ))) = _
      rw [hg]
      push_cast
      rw [← hzc j i i']
      ring
    rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, Int.cast_sum]
    ring
  obtain ⟨zz, hzz⟩ := hS
  unfold mulM
  rw [hF, hzz, ep_sub_int]

/-! ### Gevrey bounds -/

/-- Where the periodic cutoff does not vanish, the integer part is locally constant. -/
theorem floor_loc {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t₀ : ℝ) :
    ∀ᶠ t in nhds t₀, ct δ (Int.fract t) ≠ 0 → ⌊t⌋ = ⌊t₀⌋ := by
  filter_upwards [frac_local hδ hδ1 t₀] with t ht h
  have h1 : ct δ (Int.fract t) = ct δ (t + -(⌊t₀⌋ : ℝ)) := Complex.ofReal_injective ht
  rw [h1] at h
  have h2 : δ < t + -(⌊t₀⌋ : ℝ) := not_le.1 fun h3 => h (ct_left hδ h3)
  have h3 : t + -(⌊t₀⌋ : ℝ) < 1 - δ := not_le.1 fun h3 => h (ct_right hδ h3)
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

theorem uj_cont (Q0 : ℕ) (j : Fin 4) (i : κ) : Continuous fun x : κ ⊕ κ → ℝ => uj Q0 x j i :=
  (continuous_const.mul (continuous_apply (Sum.inl i))).add
    (continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inr i))))

/-- **Near each point the phase is linear on the support of the cutoffs.** -/
theorem mulM_local (hc : Mom c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (C : Matrix κ κ ℚ) (ρ : Fin 4 → κ → ℝ) (Q0 : ℕ)
    (x₀ : κ ⊕ κ → ℝ) : mulM δ c C ρ Q0 =ᶠ[nhds x₀] fun x =>
      Fct δ ρ Q0 x * ep (-∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (lat (carry (nfl ρ Q0 x₀) j))) := by
  have h1 : ∀ᶠ x in nhds x₀, ∀ (j : Fin 4) (i : κ), ct (δ / 2) (Int.fract (uj Q0 x j i - ρ j i)) ≠ 0 →
      ⌊uj Q0 x j i - ρ j i⌋ = ⌊uj Q0 x₀ j i - ρ j i⌋ := by
    refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => ?_
    have h2 : Filter.Tendsto (fun x : κ ⊕ κ → ℝ => uj Q0 x j i - ρ j i) (nhds x₀) (nhds (uj Q0 x₀ j i - ρ j i)) :=
      ((uj_cont Q0 j i).sub continuous_const).tendsto x₀
    exact h2.eventually (floor_loc (half_pos hδ) (by linarith) _)
  filter_upwards [h1] with x hx
  unfold mulM
  by_cases h0 : Fct δ ρ Q0 x = 0
  · rw [h0, zero_mul, zero_mul]
  · have h3 : ∀ j, nfl ρ Q0 x j = nfl ρ Q0 x₀ j := by
      intro j
      funext i
      refine hx j i fun h4 => h0 ?_
      unfold Fct
      refine prod_eq_zero (mem_univ j) ?_
      have h5 : zt (δ / 2) (ρ j) (uj Q0 x j) = 0 := prod_eq_zero (mem_univ i) h4
      rw [h5, Complex.ofReal_zero]
    have h4 : nfl ρ Q0 x = nfl ρ Q0 x₀ := funext h3
    rw [Sph_eq hc, h4]

/-- The carries are bounded. -/
theorem carry_le {ρ : Fin 4 → κ → ℝ} (hρ : ∀ j i, 0 ≤ ρ j i ∧ ρ j i ≤ 1) (Q0 : ℕ) (x : κ ⊕ κ → ℝ) (j : Fin 4) (i : κ) :
    |((carry (nfl ρ Q0 x) j i : ℤ) : ℝ)| ≤ 12 := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℝ, ∀ j, f j = ρ j i + Int.fract (uj Q0 x j i - ρ j i) := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ j, 0 ≤ f j ∧ f j ≤ 2 := fun j => by
    rw [hf]
    have h1 := Int.fract_nonneg (uj Q0 x j i - ρ j i)
    have h2 := Int.fract_lt_one (uj Q0 x j i - ρ j i)
    exact ⟨by linarith [(hρ j i).1], by linarith [(hρ j i).2]⟩
  have hn : ∀ j, ((nfl ρ Q0 x j i : ℤ) : ℝ) = uj Q0 x j i - f j := fun j => by
    rw [hf]
    show ((⌊uj Q0 x j i - ρ j i⌋ : ℤ) : ℝ) = _
    rw [← Int.self_sub_floor (uj Q0 x j i - ρ j i)]
    ring
  have hu : ∀ j : Fin 4, uj Q0 x j i = (Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * ((Q0 : ℝ) * x (Sum.inr i)) := fun _ => rfl
  have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : (((1 : Fin 4).val : ℕ) : ℝ) = 1 := Nat.cast_one
  have e : ((carry (nfl ρ Q0 x) j i : ℤ) : ℝ) = -f j + f 0 + (j.val : ℝ) * (f 1 - f 0) := by
    unfold carry
    push_cast
    rw [hn, hn, hn, hu j, hu 0, hu 1, e0, e1]
    ring
  have hj3 : (j.val : ℝ) ≤ 3 := by
    have : j.val ≤ 3 := Nat.lt_succ_iff.1 j.isLt
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  rw [e, abs_le]
  have a1 := hf0 j
  have a2 := hf0 0
  have a3 := hf0 1
  have b1 : (j.val : ℝ) * (f 1 - f 0) ≤ 6 := by nlinarith
  have b2 : -6 ≤ (j.val : ℝ) * (f 1 - f 0) := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- The linear phase of a carry family as a continuous functional. -/
def carL (c : Fin 4 → ℚ) (C : Matrix κ κ ℚ) (Q0 : ℕ) (k : Fin 4 → κ → ℤ) : (κ ⊕ κ → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 4, ∑ i, ∑ i', (-((c j : ℝ) * (C i i' : ℝ) * (k j i' : ℝ))) •
    ((Q0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inl i) +
      ((j.val : ℝ) * (Q0 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inr i))

theorem carL_apply (c : Fin 4 → ℚ) (C : Matrix κ κ ℚ) (Q0 : ℕ) (k : Fin 4 → κ → ℤ) (x : κ ⊕ κ → ℝ) :
    carL c C Q0 k x = -∑ j : Fin 4, (c j : ℝ) * qf C (uj Q0 x j) (lat (k j)) := by
  unfold carL
  rw [ContinuousLinearMap.sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.sum_apply]
  unfold qf
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sum_apply, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i' _ => ?_
  show -((c j : ℝ) * (C i i' : ℝ) * (k j i' : ℝ)) * ((Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i)) =
    -((c j : ℝ) * (((Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * ((Q0 : ℝ) * x (Sum.inr i))) * ((C i i' : ℝ) * (k j i' : ℝ))))
  ring

theorem carL_norm {C : Matrix κ κ ℚ} {Q0 : ℕ} {k : Fin 4 → κ → ℤ} {X : ℝ} (hX : 0 ≤ X)
    (hC : ∀ j i i', |(c j : ℝ) * (C i i' : ℝ)| ≤ X) (hk : ∀ j i, |(k j i : ℝ)| ≤ 12) :
    ‖carL c C Q0 k‖ ≤ 192 * (Fintype.card κ : ℝ) ^ 2 * X * Q0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hterm : ∀ (j : Fin 4) (i i' : κ), ‖((-((c j : ℝ) * (C i i' : ℝ) * (k j i' : ℝ))) •
      ((Q0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inl i) +
        ((j.val : ℝ) * (Q0 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inr i))) x‖ ≤
        48 * X * Q0 * ‖x‖ := by
    intro j i i'
    have hj3 : (j.val : ℝ) ≤ 3 := by
      have : j.val ≤ 3 := Nat.lt_succ_iff.1 j.isLt
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hQ0 : (0 : ℝ) ≤ Q0 := Nat.cast_nonneg _
    show ‖-((c j : ℝ) * (C i i' : ℝ) * (k j i' : ℝ)) * ((Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i))‖ ≤ _
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have x1 : |x (Sum.inl i)| ≤ ‖x‖ := norm_le_pi_norm x (Sum.inl i)
    have x2 : |x (Sum.inr i)| ≤ ‖x‖ := norm_le_pi_norm x (Sum.inr i)
    have h1 : |(Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i)| ≤ 4 * Q0 * ‖x‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hQ0, abs_of_nonneg hj0]
      calc (Q0 : ℝ) * |x (Sum.inl i)| + (j.val : ℝ) * Q0 * |x (Sum.inr i)| ≤ Q0 * ‖x‖ + 3 * Q0 * ‖x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left x1 hQ0)
              (mul_le_mul (mul_le_mul_of_nonneg_right hj3 hQ0) x2 (abs_nonneg _) (by positivity))
        _ = 4 * Q0 * ‖x‖ := by ring
    calc |(c j : ℝ) * (C i i' : ℝ)| * |(k j i' : ℝ)| * |(Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i)|
        ≤ (X * 12) * (4 * Q0 * ‖x‖) :=
          mul_le_mul (mul_le_mul (hC j i i') (hk j i') (abs_nonneg _) hX) h1 (abs_nonneg _) (by positivity)
      _ = 48 * X * Q0 * ‖x‖ := by ring
  unfold carL
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin 4, ∑ _i : κ, ∑ _i' : κ, 48 * X * Q0 * ‖x‖ := by
        refine sum_le_sum fun j _ => ?_
        rw [ContinuousLinearMap.sum_apply]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [ContinuousLinearMap.sum_apply]
        exact (norm_sum_le _ _).trans (sum_le_sum fun i' _ => hterm j i i')
    _ = 192 * (Fintype.card κ : ℝ) ^ 2 * X * Q0 * ‖x‖ := by
        rw [sum_const, sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
          nsmul_eq_mul]
        push_cast
        ring

/-- The linear map `x ↦ θ_z y_j`. -/
def ujL (Q0 : ℕ) (j : Fin 4) : (κ ⊕ κ → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => (Q0 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inl i) +
    ((j.val : ℝ) * (Q0 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inr i)

theorem ujL_apply (Q0 : ℕ) (j : Fin 4) (x : κ ⊕ κ → ℝ) : ujL Q0 j x = uj Q0 x j := by
  funext i
  show (Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i) =
    (Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * ((Q0 : ℝ) * x (Sum.inr i))
  ring

theorem ujL_norm (Q0 : ℕ) (j : Fin 4) : ‖ujL (κ := κ) Q0 j‖ ≤ 4 * Q0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hj3 : (j.val : ℝ) ≤ 3 := by
    have : j.val ≤ 3 := Nat.lt_succ_iff.1 j.isLt
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q0 := Nat.cast_nonneg _
  have x1 : |x (Sum.inl i)| ≤ ‖x‖ := norm_le_pi_norm x (Sum.inl i)
  have x2 : |x (Sum.inr i)| ≤ ‖x‖ := norm_le_pi_norm x (Sum.inr i)
  show ‖(Q0 : ℝ) * x (Sum.inl i) + (j.val : ℝ) * (Q0 : ℝ) * x (Sum.inr i)‖ ≤ 4 * Q0 * ‖x‖
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hQ0, abs_of_nonneg hj0]
  calc (Q0 : ℝ) * |x (Sum.inl i)| + (j.val : ℝ) * Q0 * |x (Sum.inr i)| ≤ Q0 * ‖x‖ + 3 * Q0 * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left x1 hQ0)
          (mul_le_mul (mul_le_mul_of_nonneg_right hj3 hQ0) x2 (abs_nonneg _) (by positivity))
    _ = 4 * Q0 * ‖x‖ := by ring

/-- The Gevrey constant of the four cutoffs. -/
def fA (δ : ℝ) (d Q0 : ℕ) : ℝ := (4 * ((4 * ctA (δ / 2)) ^ d * (4 * Q0))) ^ 4

/-- The Gevrey constant of the multiplier. -/
def mA (δ X : ℝ) (d Q0 : ℕ) : ℝ := 4 * fA δ d Q0 * (7 * (1 + 192 * (d : ℝ) ^ 2 * X * Q0))

theorem one_le_cta {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) : 1 ≤ (4 * ctA (δ / 2)) ^ d :=
  one_le_pow₀ (by linarith [one_le_ctA (half_pos hδ) (by linarith : δ / 2 ≤ 1)])

theorem one_le_fA {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) {Q0 : ℕ} (hQ : 1 ≤ Q0) : 1 ≤ fA δ d Q0 := by
  have h1 := one_le_cta hδ hδ1 d
  have h2 : (1 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  have h3 : 1 ≤ (4 * ctA (δ / 2)) ^ d * (4 * (Q0 : ℝ)) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  exact one_le_pow₀ (by linarith)

theorem Fct_gev {g : ℕ} (hg : 5 ≤ g) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ρ : Fin 4 → κ → ℝ) {Q0 : ℕ} (hQ : 1 ≤ Q0) :
    Gev g (fA δ (Fintype.card κ) Q0) (Fct δ ρ Q0) := by
  have h1 := one_le_cta hδ hδ1 (Fintype.card κ)
  have h2 : (1 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  have h3 : 1 ≤ (4 * ctA (δ / 2)) ^ Fintype.card κ * (4 * (Q0 : ℝ)) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have h4 : ∀ j ∈ (univ : Finset (Fin 4)), Gev g ((4 * ctA (δ / 2)) ^ Fintype.card κ * (4 * (Q0 : ℝ)))
      fun x : κ ⊕ κ → ℝ => ((zt (δ / 2) (ρ j) (uj Q0 x j) : ℝ) : ℂ) := by
    intro j _
    have h5 := (zt_gev hg (half_pos hδ) (by linarith : δ / 2 ≤ 1) (ρ j)).comp_affine (by omega) (zero_le_one.trans h1)
      (by linarith : (1 : ℝ) ≤ 4 * Q0) (ujL (κ := κ) Q0 j) (ujL_norm Q0 j) 0
    have e : (fun x : κ ⊕ κ → ℝ => ((zt (δ / 2) (ρ j) (ujL Q0 j x + 0) : ℝ) : ℂ)) =
        fun x => ((zt (δ / 2) (ρ j) (uj Q0 x j) : ℝ) : ℂ) := funext fun x => by rw [add_zero, ujL_apply]
    rw [← e]
    exact h5
  have h6 := Gev.prod (by omega : 1 ≤ g) h3 univ h4
  rw [card_univ, Fintype.card_fin] at h6
  exact h6

/-- **Gevrey bounds for the multiplier**, uniform in the offsets. -/
theorem mulM_gev (hc : Mom c) {g : ℕ} (hg : 5 ≤ g) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {C : Matrix κ κ ℚ}
    {ρ : Fin 4 → κ → ℝ} (hρ : ∀ j i, 0 ≤ ρ j i ∧ ρ j i ≤ 1) {Q0 : ℕ} (hQ : 1 ≤ Q0) {X : ℝ} (hX : 0 ≤ X)
    (hC : ∀ j i i', |(c j : ℝ) * (C i i' : ℝ)| ≤ X) : Gev g (mA δ X (Fintype.card κ) Q0) (mulM δ c C ρ Q0) := by
  have hloc : ∀ x₀ : κ ⊕ κ → ℝ, Gev g (mA δ X (Fintype.card κ) Q0) fun x =>
      Fct δ ρ Q0 x * ep (carL c C Q0 (carry (nfl ρ Q0 x₀)) x + 0) := by
    intro x₀
    have hK : (1 : ℝ) ≤ 1 + 192 * (Fintype.card κ : ℝ) ^ 2 * X * Q0 := le_add_of_nonneg_right (by positivity)
    have h1 : ‖carL c C Q0 (carry (nfl ρ Q0 x₀))‖ ≤ 1 + 192 * (Fintype.card κ : ℝ) ^ 2 * X * Q0 :=
      (carL_norm hX hC fun j i => carry_le hρ Q0 x₀ j i).trans (by linarith)
    exact (Fct_gev hg hδ hδ1 ρ hQ).mul (by omega) (one_le_fA hδ hδ1 _ hQ) (by linarith)
      (ep_linear (by omega) (carL c C Q0 (carry (nfl ρ Q0 x₀))) hK h1 0)
  have hev : ∀ x₀ : κ ⊕ κ → ℝ, mulM δ c C ρ Q0 =ᶠ[nhds x₀] fun x =>
      Fct δ ρ Q0 x * ep (carL c C Q0 (carry (nfl ρ Q0 x₀)) x + 0) := by
    intro x₀
    filter_upwards [mulM_local hc hδ hδ1 C ρ Q0 x₀] with x hx
    rw [hx, carL_apply, add_zero]
  constructor
  · intro n
    exact contDiff_iff_contDiffAt.2 fun x₀ => ((hloc x₀).1 n).contDiffAt.congr_of_eventuallyEq (hev x₀)
  · intro k x₀
    rw [((hev x₀).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact (hloc x₀).2 k x₀

/-! ### Truncated expansions -/

/-- **The truncated Fourier expansion of a periodic function with Gevrey bounds.** -/
theorem per_exp {J : Type*} [Fintype J] {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {G : (J → ℝ) → ℂ} (hG : Gev g A G)
    (hper : ∀ x (m : J → ℤ), G (fun j => x j + (m j : ℝ)) = G x) (n₀ : ℕ) :
    ∃ (S : Finset (J → ℤ)) (b : (J → ℤ) → ℂ), (∀ ν ∈ S, ∀ j, |(ν j : ℝ)| ≤ 2 ^ n₀) ∧
      ∑ ν ∈ S, ‖b ν‖ ≤ 2 * shellK g A (Fintype.card J) 2 ∧
        ∀ x, ‖G x - ∑ ν ∈ S, b ν * ep (∑ j, (ν j : ℝ) * x j)‖ ≤ 2 * shellK g A (Fintype.card J) 2 / 2 ^ n₀ := by
  obtain ⟨c, c1, _, c3⟩ := fourier_expansion hg hA hG hper
  have hK : 0 ≤ shellK g A (Fintype.card J) 2 := shellK_nonneg hA _ _
  obtain ⟨pr, hpr⟩ : ∃ pr : (Fin (Fintype.card J + 1) → ℤ) → J → ℤ, ∀ ν j, pr ν j = ν (emb j) := ⟨_, fun _ _ => rfl⟩
  have hchar : ∀ (ν : Fin (Fintype.card J + 1) → ℤ) (x : J → ℝ), ∏ j, ep ((ν (emb j) : ℝ) * x j) =
      ep (∑ j, (pr ν j : ℝ) * x j) := by
    intro ν x
    rw [ep_sum]
    exact congrArg ep (sum_congr rfl fun j _ => by rw [hpr])
  have htr : ∀ x : J → ℝ, ∑ ν ∈ zbox (Fintype.card J + 1) n₀, ‖c ν‖ ≤ 2 * shellK g A (Fintype.card J) 2 ∧
      ‖G x - ∑ ν ∈ zbox (Fintype.card J + 1) n₀, c ν * ∏ j, ep ((ν (emb j) : ℝ) * x j)‖ ≤
        2 * shellK g A (Fintype.card J) 2 / 2 ^ n₀ := fun x =>
    trunc_series hK (c1 2) n₀ (fun ν => by rw [hchar, ep_norm]) (c3 x)
  refine ⟨(zbox (Fintype.card J + 1) n₀).image pr,
    fun t => ∑ ν ∈ (zbox (Fintype.card J + 1) n₀).filter (fun ν => pr ν = t), c ν, ?_, ?_, fun x => ?_⟩
  · intro t ht j
    obtain ⟨ν, hν, rfl⟩ := mem_image.1 ht
    rw [hpr]
    have h1 := zbox_mem hν (emb j)
    exact_mod_cast h1
  · exact (merge_mass _ c pr).trans (htr 0).1
  · have e2 : ∑ ν ∈ zbox (Fintype.card J + 1) n₀, c ν * ∏ j, ep ((ν (emb j) : ℝ) * x j) =
        ∑ ν ∈ zbox (Fintype.card J + 1) n₀, c ν * ep (∑ j, (pr ν j : ℝ) * x j) :=
      sum_congr rfl fun ν _ => by rw [hchar ν x]
    have h2 := (htr x).2
    rw [e2, merge _ c pr fun t => ep (∑ j, (t j : ℝ) * x j)] at h2
    exact h2

/-! ### The supremum on the torus `H` -/

/-- Every complex number of modulus one is a value of `e`. -/
theorem ep_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ x : ℝ, ep x = z := by
  refine ⟨z.arg / (2 * π), ?_⟩
  unfold ep
  have h1 : 2 * π * (z.arg / (2 * π)) = z.arg := mul_div_cancel₀ _ Real.two_pi_pos.ne'
  rw [h1]
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h2
  exact h2

/-- **A point of `H` acts on the characters as a real point.** -/
theorem tor_val {d k : ℕ} (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (u : Tor k) :
    ∃ x : Fin d → ℝ, ∀ n : Fin d → ℤ, ch (pr n) u = ep (∑ i, (n i : ℝ) * x i) := by
  have h1 : ∀ i : Fin d, ∃ x : ℝ, ep x = ch (pr (Pi.single i 1)) u := fun i => ep_surj (ch_norm _ _)
  choose x hx using h1
  refine ⟨x, fun n => ?_⟩
  -- integer powers
  have hz : ∀ (a : ℤ) (lam : Fin k → ℤ) (y : ℝ), ep y = ch lam u → ch (a • lam) u = ep ((a : ℝ) * y) := by
    intro a lam y hy
    induction a using Int.induction_on with
    | zero => rw [zero_smul, ch_zero, Int.cast_zero, zero_mul, ep_zero]
    | succ i ih =>
      rw [add_smul, one_smul, ch_add, ih, ← hy, ← ep_add]
      congr 1
      push_cast
      ring
    | pred i ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg, ch_add, ih, ch_neg, ← hy, ep_neg, ← ep_add]
      congr 1
      push_cast
      ring
  have hn : n = ∑ i, n i • (Pi.single i 1 : Fin d → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    have h2 : ∀ i ∈ (univ : Finset (Fin d)), i ≠ j → (n i • (Pi.single i 1 : Fin d → ℤ)) j = 0 := fun i _ hij => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
    rw [sum_eq_single_of_mem j (mem_univ j) h2, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h3 : pr n = ∑ i, n i • pr (Pi.single i 1) := by
    conv_lhs => rw [hn]
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_smul pr _ _
  rw [h3, ch_sum, ← ep_sum]
  exact prod_congr rfl fun i _ => hz (n i) _ (x i) (hx i)

end

end TrilinearHilbert.Manuscript.Freq

/-!
# Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent

Let `K` be the rational tiny-frequency space of a nonexceptional primary, in the
coordinates `(θ_v, ϑ)`, and `KB = {w : (0,w) ∈ K}`.  This part proves

* `descent`: at a height `h = r + R` at which neither of the two spaces `V`, `U`
  of the manuscript changes between `r` and `h`, a relation
  `a + (0, m / 6^h) ∈ K` with `|m| ≤ D E_h` can be replaced by
  `a + (0, m' / 6^(h-Δ)) ∈ K` with `|m'| ≤ E_(h-Δ)`;
* `discarded_heights`: at most `R (dim (θ_v,ϑ) + dim ϑ)` heights are lost.

Two inputs are kept visible.  `CramerExp` is the output of Cramer's rule in the
choice of `C_*` (p. 66): a bounded-height vector of the span is a combination of
generators with coefficients and common denominator at most `C`.  The hypotheses
`hB`, `hE` are the two "permitted fixed-power choices of `A₀`".  Passing from
`K`-membership to the edge inequality (22) is Lemma 8.2 and is not part of this part.
-/

namespace TrilinearHilbert.Manuscript.Stab

open Finset
open scoped Classical

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The inclusion `w ↦ (0, w)`. -/
abbrev hor (ι κ : Type*) : (κ → ℚ) →ₗ[ℚ] ((ι → ℚ) × (κ → ℚ)) :=
  LinearMap.inr ℚ (ι → ℚ) (κ → ℚ)

/-- An integer vector viewed as a rational one. -/
def ic (m : κ → ℤ) : κ → ℚ := fun k => (m k : ℚ)

theorem ic_apply (m : κ → ℤ) (k : κ) : ic m k = (m k : ℚ) := rfl

/-- `KB = {w : (0,w) ∈ K}`. -/
def KB (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) : Submodule ℚ (κ → ℚ) := K.comap (hor ι κ)

theorem mem_KB {K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))} {w : κ → ℚ} :
    w ∈ KB K ↔ hor ι κ w ∈ K := Iff.rfl

/-- `m` is a witness for `q` at height `i`: `|m| ≤ D E_i` and `q + (0, m/6^i) ∈ K`. -/
def Wit (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (Z : ℕ → ℚ) (i : ℕ)
    (q : (ι → ℚ) × (κ → ℚ)) (m : κ → ℤ) : Prop :=
  (∀ k, |(m k : ℚ)| ≤ Z i) ∧ q + hor ι κ (((6 : ℚ) ^ i)⁻¹ • ic m) ∈ K

/-- Generators of `V_i`: vectors of the bounded-height family `𝒬` with a witness. -/
def genV (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z : ℕ → ℚ) (i : ℕ) : Set ((ι → ℚ) × (κ → ℚ)) :=
  {q | q ∈ 𝒬 ∧ ∃ m, Wit K Z i q m}

/-- Generators of `U_i`: integer vectors of `KB` of size at most `B_i`. -/
def genU (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (B : ℕ → ℚ) (i : ℕ) : Set (κ → ℚ) :=
  {w | w ∈ KB K ∧ ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B i}

/-- The output of Cramer's rule: `a` is a combination of at most `d` members of `S`
whose coefficients are at most `C` and have a common denominator at most `C`. -/
def CramerExp (S : Set ((ι → ℚ) × (κ → ℚ))) (a : (ι → ℚ) × (κ → ℚ)) (d : ℕ) (C : ℚ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → (ι → ℚ) × (κ → ℚ)) (b : Fin n → ℚ) (q : ℕ) (c : Fin n → ℤ),
    n ≤ d ∧ (∀ j, v j ∈ S) ∧ (∑ j, b j • v j) = a ∧ 0 < q ∧ (q : ℚ) ≤ C ∧
      (∀ j, (q : ℚ) * b j = (c j : ℚ)) ∧ ∀ j, |b j| ≤ C

/-! ### Arithmetic of the denominator -/

/-- A number below `2^k` is a divisor of `6^k` times a number prime to six. -/
theorem coprime_split (k : ℕ) : ∀ q : ℕ, 0 < q → q < 2 ^ k →
    ∃ g q' g' : ℕ, q = g * q' ∧ 6 ^ k = g * g' ∧ Nat.Coprime q' 6 := by
  induction k with
  | zero =>
    intro q h0 h1
    rw [pow_zero] at h1
    omega
  | succ k ih =>
    intro q h0 h1
    rw [pow_succ] at h1
    by_cases h2 : 2 ∣ q
    · obtain ⟨q1, rfl⟩ := h2
      obtain ⟨g, q', g', e1, e2, e3⟩ := ih q1 (by omega) (by omega)
      refine ⟨2 * g, q', 3 * g', ?_, ?_, e3⟩
      · rw [e1]
        ring
      · rw [pow_succ, e2]
        ring
    · by_cases h3 : 3 ∣ q
      · obtain ⟨q1, rfl⟩ := h3
        obtain ⟨g, q', g', e1, e2, e3⟩ := ih q1 (by omega) (by omega)
        refine ⟨3 * g, q', 2 * g', ?_, ?_, e3⟩
        · rw [e1]
          ring
        · rw [pow_succ, e2]
          ring
      · refine ⟨1, q, 6 ^ (k + 1), by ring, by ring, ?_⟩
        have c2 : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
        have c3 : Nat.Coprime q 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
        have h := Nat.Coprime.mul_right c2 c3
        exact h

/-- `U ∩ ℤ^κ` is saturated. -/
theorem saturated (U : Submodule ℚ (κ → ℚ)) (n : ℤ) (hn : n ≠ 0) (w : κ → ℤ)
    (h : ic (fun k => n * w k) ∈ U) : ic w ∈ U := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e : ic w = (n : ℚ)⁻¹ • ic (fun k => n * w k) := by
    funext k
    show (w k : ℚ) = (n : ℚ)⁻¹ * ((n * w k : ℤ) : ℚ)
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  rw [e]
  exact U.smul_mem _ h

/-! ### Rounding along a small spanning set -/

/-- If an integer vector `x` differs from a rational target `t` by an element of the
span of integer vectors of size at most `B`, some integer vector `y ≡ x` modulo that
span is within `dim · B` of `t`.  No lattice basis, and hence no covolume, is used. -/
theorem small_rep (S : Set (κ → ℚ)) (B : ℚ) (hB : 0 ≤ B)
    (hS : ∀ w ∈ S, ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B)
    (x : κ → ℤ) (t : κ → ℚ) (h : ic x - t ∈ Submodule.span ℚ S) :
    ∃ y : κ → ℤ, ic x - ic y ∈ Submodule.span ℚ S ∧
      ∀ k, |(y k : ℚ) - t k| ≤ (Fintype.card κ : ℚ) * B := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ S
  have hfin : b.Finite := hli.setFinite
  lift b to Finset (κ → ℚ) using hfin
  have hcard : b.card ≤ Fintype.card κ := by
    have h1 := LinearIndependent.finset_card_le_finrank hli
    rwa [Module.finrank_fintype_fun_eq_card] at h1
  rw [← hspan] at h
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp h
  have hn : ∀ w ∈ b, ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B :=
    fun w hw => hS w (hbS (Finset.mem_coe.mpr hw))
  choose! n hn1 hn2 using hn
  refine ⟨fun k => x k - ∑ w ∈ b, ⌊f w⌋ * n w k, ?_, ?_⟩
  · have e : ic x - ic (fun k => x k - ∑ w ∈ b, ⌊f w⌋ * n w k) =
        ∑ w ∈ b, ((⌊f w⌋ : ℤ) : ℚ) • w := by
      funext k
      rw [Pi.sub_apply, Finset.sum_apply, ic_apply, ic_apply]
      push_cast
      rw [sub_sub_cancel]
      refine sum_congr rfl fun w hw => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (congrFun (hn1 w hw) k).symm
    rw [e]
    exact Submodule.sum_mem _ fun w hw =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hbS (Finset.mem_coe.mpr hw)))
  · intro k
    have hk : (x k : ℚ) - t k = ∑ w ∈ b, f w * (n w k : ℚ) := by
      have h1 := congrFun hf k
      rw [Finset.sum_apply, Pi.sub_apply, ic_apply] at h1
      rw [← h1]
      refine sum_congr rfl fun w hw => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      congr 1
      exact congrFun (hn1 w hw) k
    have e : ((x k - ∑ w ∈ b, ⌊f w⌋ * n w k : ℤ) : ℚ) - t k =
        ∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ) := by
      have h2 : ∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ) =
          ∑ w ∈ b, f w * (n w k : ℚ) - ∑ w ∈ b, ((⌊f w⌋ : ℤ) : ℚ) * (n w k : ℚ) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [h2, ← hk]
      push_cast
      ring
    show |((x k - ∑ w ∈ b, ⌊f w⌋ * n w k : ℤ) : ℚ) - t k| ≤ _
    rw [e]
    calc |∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ)|
        ≤ ∑ w ∈ b, |(f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ b, B := by
          refine sum_le_sum fun w hw => ?_
          rw [abs_mul]
          have h1 : |f w - ((⌊f w⌋ : ℤ) : ℚ)| ≤ 1 := by
            have a1 := Int.floor_le (f w)
            have a2 := Int.lt_floor_add_one (f w)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc |f w - ((⌊f w⌋ : ℤ) : ℚ)| * |(n w k : ℚ)| ≤ 1 * B :=
                mul_le_mul h1 (hn2 w hw k) (abs_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = (b.card : ℚ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card κ : ℚ) * B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-! ### The descent -/

/-- **Lemma 8.3, descent at a retained height.** -/
theorem descent (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z B E : ℕ → ℚ) (C : ℚ) (d r R lag : ℕ) (hlag : lag ≤ R)
    (hZ : 0 ≤ Z r) (hB0 : 0 ≤ B r) (hC : 0 ≤ C)
    -- neither space changes between the heights `r` and `r + R`
    (hV : Submodule.span ℚ (genV 𝒬 K Z (r + R)) = Submodule.span ℚ (genV 𝒬 K Z r))
    (hU : Submodule.span ℚ (genU K B (r + R)) = Submodule.span ℚ (genU K B r))
    -- Cramer's rule for bounded-height vectors in the span at height `r`
    (hCr : ∀ a ∈ 𝒬, a ∈ Submodule.span ℚ (genV 𝒬 K Z r) → CramerExp (genV 𝒬 K Z r) a d C)
    -- parameter choices: `R' > log₂ C_* + Δ`, and the choice of `A₀`
    (hC2 : C < 2 ^ (R - lag))
    (hBsize : C * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r)) ≤ B (r + R))
    (hEsize : 6 ^ (R - lag) * ((d : ℚ) * (C * Z r)) + (Fintype.card κ : ℚ) * B r ≤
      E (r + R - lag))
    {a : (ι → ℚ) × (κ → ℚ)} (ha : a ∈ 𝒬) {m : κ → ℤ} (hm : Wit K Z (r + R) a m) :
    ∃ m' : κ → ℤ, (∀ k, |(m' k : ℚ)| ≤ E (r + R - lag)) ∧
      a + hor ι κ (((6 : ℚ) ^ (r + R - lag))⁻¹ • ic m') ∈ K := by
  classical
  have h6 : (6 : ℚ) ≠ 0 := by norm_num
  have haV : a ∈ Submodule.span ℚ (genV 𝒬 K Z r) := by
    rw [← hV]
    exact Submodule.subset_span ⟨ha, m, hm⟩
  obtain ⟨n, v, b, q, c, hnd, hv, hsum, hq0, hqC, hc, hbC⟩ := hCr a ha haV
  have hw : ∀ j, ∃ m, Wit K Z r (v j) m := fun j => (hv j).2
  choose mj hmj using hw
  have hnd' : (n : ℚ) ≤ d := by exact_mod_cast hnd
  -- the target vector
  set T : κ → ℚ := fun k => ∑ j, b j * (mj j k : ℚ) with hT
  have hTbound : ∀ k, |T k| ≤ (d : ℚ) * (C * Z r) := by
    intro k
    calc |T k| ≤ ∑ j, |b j * (mj j k : ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, C * Z r := sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hbC j) ((hmj j).1 k) (abs_nonneg _) hC
      _ = (n : ℚ) * (C * Z r) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hnd' (mul_nonneg hC hZ)
  -- Step 1: subtract the relations of the generators
  have s1 : ((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T ∈ KB K := by
    rw [mem_KB]
    have h1 : ∑ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) ∈ K :=
      K.sum_mem fun j _ => K.smul_mem _ (hmj j).2
    have h2 : ∑ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) =
        a + hor ι κ (((6 : ℚ) ^ r)⁻¹ • T) := by
      have h3 : ∀ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) =
          b j • v j + hor ι κ (b j • (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) := by
        intro j
        rw [smul_add, map_smul (hor ι κ) (b j)]
      have h4 : ∑ j, b j • (((6 : ℚ) ^ r)⁻¹ • ic (mj j)) = ((6 : ℚ) ^ r)⁻¹ • T := by
        funext k
        rw [Finset.sum_apply]
        show ∑ j, b j * (((6 : ℚ) ^ r)⁻¹ * (mj j k : ℚ)) = ((6 : ℚ) ^ r)⁻¹ * T k
        show _ = ((6 : ℚ) ^ r)⁻¹ * ∑ j, b j * (mj j k : ℚ)
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl fun j _ => h3 j, sum_add_distrib, hsum, ← map_sum (hor ι κ), h4]
    rw [h2] at h1
    have h5 := K.sub_mem hm.2 h1
    have h6' : a + hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m) -
        (a + hor ι κ (((6 : ℚ) ^ r)⁻¹ • T)) =
        hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T) := by
      rw [map_sub]
      abel
    rwa [h6'] at h5
  have s1' : ic m - (6 : ℚ) ^ R • T ∈ KB K := by
    have h1 := (KB K).smul_mem ((6 : ℚ) ^ (r + R)) s1
    have h2 : (6 : ℚ) ^ (r + R) • (((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T) =
        ic m - (6 : ℚ) ^ R • T := by
      funext k
      show (6 : ℚ) ^ (r + R) * (((6 : ℚ) ^ (r + R))⁻¹ * (m k : ℚ) - ((6 : ℚ) ^ r)⁻¹ * T k) =
        (m k : ℚ) - (6 : ℚ) ^ R * T k
      have p1 : (6 : ℚ) ^ r ≠ 0 := pow_ne_zero _ h6
      have p2 : (6 : ℚ) ^ (r + R) ≠ 0 := pow_ne_zero _ h6
      have p3 : (6 : ℚ) ^ (r + R) * ((6 : ℚ) ^ r)⁻¹ = (6 : ℚ) ^ R := by
        rw [pow_add, mul_comm ((6 : ℚ) ^ r), mul_assoc, mul_inv_cancel₀ p1, mul_one]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ p2, one_mul, p3]
    rwa [h2] at h1
  -- Step 2: clear the common denominator
  set N : κ → ℤ := fun k => ∑ j, c j * mj j k with hN
  have hqT : ∀ k, (q : ℚ) * T k = (N k : ℚ) := by
    intro k
    show (q : ℚ) * ∑ j, b j * (mj j k : ℚ) = ((∑ j, c j * mj j k : ℤ) : ℚ)
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, hc j]
  set W : κ → ℤ := fun k => (q : ℤ) * m k - 6 ^ R * N k with hW
  have hWe : ic W = (q : ℚ) • (ic m - (6 : ℚ) ^ R • T) := by
    funext k
    show ((((q : ℤ) * m k - 6 ^ R * N k : ℤ)) : ℚ) =
      (q : ℚ) * ((m k : ℚ) - (6 : ℚ) ^ R * T k)
    push_cast
    rw [← hqT k]
    ring
  have hWK : ic W ∈ KB K := by
    rw [hWe]
    exact (KB K).smul_mem _ s1'
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hWsize : ∀ k, |(W k : ℚ)| ≤ B (r + R) := by
    intro k
    have e : (W k : ℚ) = (q : ℚ) * (m k : ℚ) - 6 ^ R * (N k : ℚ) := by
      show (((q : ℤ) * m k - 6 ^ R * N k : ℤ) : ℚ) = _
      first
        | (push_cast; ring)
        | push_cast
    have t1 : |(q : ℚ) * (m k : ℚ)| ≤ C * Z (r + R) := by
      rw [abs_mul, abs_of_pos hq0']
      exact mul_le_mul hqC (hm.1 k) (abs_nonneg _) hC
    have t2 : |(N k : ℚ)| ≤ (d : ℚ) * (C * C * Z r) := by
      rw [← hqT k, abs_mul, abs_of_pos hq0']
      calc (q : ℚ) * |T k| ≤ C * ((d : ℚ) * (C * Z r)) :=
            mul_le_mul hqC (hTbound k) (abs_nonneg _) hC
        _ = _ := by ring
    have h6R : (0 : ℚ) < 6 ^ R := by positivity
    have t3 : |6 ^ R * (N k : ℚ)| ≤ 6 ^ R * ((d : ℚ) * (C * C * Z r)) := by
      rw [abs_mul, abs_of_pos h6R]
      exact mul_le_mul_of_nonneg_left t2 h6R.le
    rw [e]
    have t4 : |(q : ℚ) * (m k : ℚ) - 6 ^ R * (N k : ℚ)| ≤
        |(q : ℚ) * (m k : ℚ)| + |6 ^ R * (N k : ℚ)| := by
      have h := abs_add_le ((q : ℚ) * (m k : ℚ)) (-(6 ^ R * (N k : ℚ)))
      rwa [abs_neg, ← sub_eq_add_neg] at h
    linarith
  -- both spaces `U` coincide, so `W` belongs to the one at height `r`
  set U : Submodule ℚ (κ → ℚ) := Submodule.span ℚ (genU K B r) with hUdef
  have hUK : U ≤ KB K := by
    rw [hUdef]
    exact Submodule.span_le.mpr fun w hw => hw.1
  have hWU : ic W ∈ U := by
    have h1 : ic W ∈ Submodule.span ℚ (genU K B (r + R)) :=
      Submodule.subset_span ⟨hWK, W, rfl, hWsize⟩
    rw [hU] at h1
    exact h1
  -- Step 3: divide by `6^Δ` in the torsion-free quotient
  have hqlt : q < 2 ^ (R - lag) := by exact_mod_cast hqC.trans_lt hC2
  obtain ⟨g, q', g', e1, e2, e3⟩ := coprime_split (R - lag) q hq0 hqlt
  have hg : (g : ℤ) ≠ 0 := by
    intro h0
    have h1 : g = 0 := by exact_mod_cast h0
    rw [h1, zero_mul] at e1
    omega
  have hpow : (6 : ℤ) ^ R = 6 ^ lag * ((g : ℤ) * g') := by
    have h1 : (6 : ℤ) ^ (R - lag) = (g : ℤ) * g' := by exact_mod_cast e2
    rw [← h1, ← pow_add, Nat.add_sub_cancel' hlag]
  have s3 : ic (fun k => (q' : ℤ) * m k - 6 ^ lag * (g' * N k)) ∈ U := by
    refine saturated U g hg _ ?_
    have h1 : (fun k => (g : ℤ) * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k))) = W := by
      funext k
      show (g : ℤ) * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k)) = (q : ℤ) * m k - 6 ^ R * N k
      rw [hpow, e1]
      push_cast
      ring
    rw [h1]
    exact hWU
  have hcop : IsCoprime (q' : ℤ) ((6 : ℤ) ^ lag) := by
    have h1 : IsCoprime (q' : ℤ) (6 : ℤ) := by
      have h2 := Nat.isCoprime_iff_coprime.mpr e3
      exact_mod_cast h2
    exact h1.pow_right
  obtain ⟨u, w, huw⟩ := hcop
  set M : κ → ℤ := fun k => u * (g' * N k) + w * m k with hM
  have s4 : ic (fun k => m k - 6 ^ lag * M k) ∈ U := by
    have h1 : ic (fun k => m k - 6 ^ lag * M k) =
        (u : ℚ) • ic (fun k => (q' : ℤ) * m k - 6 ^ lag * (g' * N k)) := by
      funext k
      show ((m k - 6 ^ lag * M k : ℤ) : ℚ) =
        (u : ℚ) * (((q' : ℤ) * m k - 6 ^ lag * (g' * N k) : ℤ) : ℚ)
      rw [← Int.cast_mul]
      congr 1
      show m k - 6 ^ lag * (u * (g' * N k) + w * m k) =
        u * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k))
      linear_combination -(m k) * huw
    rw [h1]
    exact U.smul_mem _ s3
  have hq0'' : (q : ℚ) ≠ 0 := hq0'.ne'
  have s5 : ic m - (6 : ℚ) ^ R • T ∈ U := by
    have h1 : ic m - (6 : ℚ) ^ R • T = (q : ℚ)⁻¹ • ic W := by
      rw [hWe, smul_smul, inv_mul_cancel₀ hq0'', one_smul]
    rw [h1]
    exact U.smul_mem _ hWU
  have hL : (6 : ℚ) ^ lag ≠ 0 := pow_ne_zero _ h6
  have hR6 : (6 : ℚ) ^ R = 6 ^ lag * 6 ^ (R - lag) := by
    rw [← pow_add, Nat.add_sub_cancel' hlag]
  have s6 : ic M - (6 : ℚ) ^ (R - lag) • T ∈ U := by
    have h1 : ic M - (6 : ℚ) ^ (R - lag) • T =
        ((6 : ℚ) ^ lag)⁻¹ • ((ic m - (6 : ℚ) ^ R • T) - ic (fun k => m k - 6 ^ lag * M k)) := by
      funext k
      show (M k : ℚ) - (6 : ℚ) ^ (R - lag) * T k = ((6 : ℚ) ^ lag)⁻¹ *
        (((m k : ℚ) - (6 : ℚ) ^ R * T k) - ((m k - 6 ^ lag * M k : ℤ) : ℚ))
      have h2 : ((m k : ℚ) - (6 : ℚ) ^ R * T k) - ((m k - 6 ^ lag * M k : ℤ) : ℚ) =
          6 ^ lag * ((M k : ℚ) - (6 : ℚ) ^ (R - lag) * T k) := by
        rw [hR6]
        push_cast
        ring
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
    rw [h1]
    exact U.smul_mem _ (U.sub_mem s5 s4)
  -- Step 4: a small integer representative
  obtain ⟨y, hy1, hy2⟩ := small_rep (genU K B r) (B r) hB0 (fun w hw => hw.2) M
    ((6 : ℚ) ^ (R - lag) • T) s6
  refine ⟨y, ?_, ?_⟩
  · intro k
    have h1 : |(y k : ℚ) - (6 : ℚ) ^ (R - lag) * T k| ≤ (Fintype.card κ : ℚ) * B r := hy2 k
    have hp : (0 : ℚ) < 6 ^ (R - lag) := by positivity
    have h2 : |(6 : ℚ) ^ (R - lag) * T k| ≤ 6 ^ (R - lag) * ((d : ℚ) * (C * Z r)) := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hTbound k) hp.le
    have h3 := abs_add_le ((y k : ℚ) - (6 : ℚ) ^ (R - lag) * T k) ((6 : ℚ) ^ (R - lag) * T k)
    rw [sub_add_cancel] at h3
    linarith
  · -- Step 5: return to `K`
    have h1 : ic m - (6 : ℚ) ^ lag • ic y ∈ KB K := by
      have h2 : ic m - (6 : ℚ) ^ lag • ic y =
          ic (fun k => m k - 6 ^ lag * M k) + (6 : ℚ) ^ lag • (ic M - ic y) := by
        funext k
        show (m k : ℚ) - (6 : ℚ) ^ lag * (y k : ℚ) =
          ((m k - 6 ^ lag * M k : ℤ) : ℚ) + (6 : ℚ) ^ lag * ((M k : ℚ) - (y k : ℚ))
        push_cast
        ring
      rw [h2]
      exact (KB K).add_mem (hUK s4) ((KB K).smul_mem _ (hUK hy1))
    have h3 := (KB K).smul_mem ((6 : ℚ) ^ (r + R))⁻¹ h1
    rw [mem_KB] at h3
    have h4 := K.sub_mem hm.2 h3
    have h5 : ((6 : ℚ) ^ (r + R))⁻¹ • ic m -
        ((6 : ℚ) ^ (r + R))⁻¹ • (ic m - (6 : ℚ) ^ lag • ic y) =
        ((6 : ℚ) ^ (r + R - lag))⁻¹ • ic y := by
      funext k
      show ((6 : ℚ) ^ (r + R))⁻¹ * (m k : ℚ) -
        ((6 : ℚ) ^ (r + R))⁻¹ * ((m k : ℚ) - (6 : ℚ) ^ lag * (y k : ℚ)) =
        ((6 : ℚ) ^ (r + R - lag))⁻¹ * (y k : ℚ)
      have p1 : (6 : ℚ) ^ (r + R) = 6 ^ (r + R - lag) * 6 ^ lag := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have p2 : ((6 : ℚ) ^ (r + R))⁻¹ * (6 : ℚ) ^ lag = ((6 : ℚ) ^ (r + R - lag))⁻¹ := by
        rw [p1, mul_inv, mul_assoc, inv_mul_cancel₀ hL, mul_one]
      rw [← p2]
      ring
    have h6' : a + hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m) -
        hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • (ic m - (6 : ℚ) ^ lag • ic y)) =
        a + hor ι κ (((6 : ℚ) ^ (r + R - lag))⁻¹ • ic y) := by
      rw [add_sub_assoc, ← map_sub, h5]
    rwa [h6'] at h4

/-! ### The number of discarded heights -/

/-- An increasing chain of subspaces changes over a window of length `R` at no more
than `R · dim` starting heights. -/
theorem chain_changes {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (X : ℕ → Submodule ℚ V) (hX : Monotone X) (R H : ℕ) :
    (((range H).filter fun r => X (r + R) ≠ X r).card : ℝ) ≤
      (R : ℝ) * (Module.finrank ℚ V : ℝ) := by
  classical
  have h1 : (((range H).filter fun r => X (r + R) ≠ X r).card : ℝ) ≤
      ∑ r ∈ range H, ((Module.finrank ℚ (X (r + R)) : ℝ) - (Module.finrank ℚ (X r) : ℝ)) := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun r _ => ?_
    have hle : X r ≤ X (r + R) := hX (Nat.le_add_right r R)
    have hf : Module.finrank ℚ (X r) ≤ Module.finrank ℚ (X (r + R)) := Submodule.finrank_mono hle
    by_cases h : X (r + R) ≠ X r
    · rw [if_pos h]
      have hlt : Module.finrank ℚ (X r) + 1 ≤ Module.finrank ℚ (X (r + R)) := by
        by_contra hcon
        have he : Module.finrank ℚ (X r) = Module.finrank ℚ (X (r + R)) := by omega
        exact h (Submodule.eq_of_le_of_finrank_eq hle he).symm
      have hlt' : (Module.finrank ℚ (X r) : ℝ) + 1 ≤ (Module.finrank ℚ (X (r + R)) : ℝ) := by
        exact_mod_cast hlt
      linarith
    · rw [if_neg h]
      have hf' : (Module.finrank ℚ (X r) : ℝ) ≤ (Module.finrank ℚ (X (r + R)) : ℝ) := by
        exact_mod_cast hf
      linarith
  refine h1.trans (lag_telescope (fun r => (Module.finrank ℚ (X r) : ℝ)) R H _
    (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_)
  exact_mod_cast Submodule.finrank_le (X (H + h))

/-- **Lemma 8.3, exceptional heights.**  Apart from the first `R` heights, at most
`R (dim(θ_v,ϑ) + dim ϑ)` heights fail the hypotheses of `descent`. -/
theorem discarded_heights (𝒬 : Set ((ι → ℚ) × (κ → ℚ)))
    (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (Z B : ℕ → ℚ) (hB : Monotone B)
    (hVmono : ∀ i j, i ≤ j →
      Submodule.span ℚ (genV 𝒬 K Z i) ≤ Submodule.span ℚ (genV 𝒬 K Z j)) (R H : ℕ) :
    (Set.ncard {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} : ℝ) ≤
      (R : ℝ) * (((Fintype.card ι : ℝ) + Fintype.card κ) + Fintype.card κ) := by
  classical
  have hUmono : Monotone fun i => Submodule.span ℚ (genU K B i) := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro w ⟨hw, n, hn, hs⟩
    exact ⟨hw, n, hn, fun k => (hs k).trans (hB hij)⟩
  have c1 := chain_changes (fun i => Submodule.span ℚ (genV 𝒬 K Z i))
    (fun i j hij => hVmono i j hij) R H
  have c2 := chain_changes (fun i => Submodule.span ℚ (genU K B i)) hUmono R H
  have d1 : Module.finrank ℚ ((ι → ℚ) × (κ → ℚ)) = Fintype.card ι + Fintype.card κ := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
  rw [d1] at c1
  rw [Module.finrank_fintype_fun_eq_card] at c2
  push_cast at c1
  set A1 := (range H).filter fun r =>
    Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r)
  set A2 := (range H).filter fun r =>
    Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r)
  have hset : {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} ⊆
      ((A1 ∪ A2 : Finset ℕ) : Set ℕ) := by
    rintro r ⟨hr, h | h⟩
    · exact mem_coe.mpr (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hr, h⟩))
    · exact mem_coe.mpr (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hr, h⟩))
  have hn := Set.ncard_le_ncard hset (finite_toSet _)
  rw [Set.ncard_coe_finset] at hn
  have hn' := hn.trans (card_union_le A1 A2)
  have hn'' : (Set.ncard {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} : ℝ) ≤
      (A1.card : ℝ) + A2.card := by exact_mod_cast hn'
  linarith

/-- The spaces `V_i` increase: an old witness `m` is replaced by `6^(j-i) m`.  Only
`6 Z_i ≤ Z_(i+1)` is used, which holds for `Z_i = D A₀^(i+1)` with `A₀ ≥ 6`. -/
theorem spanV_mono (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z : ℕ → ℚ) (hZ : ∀ i, 6 * Z i ≤ Z (i + 1)) (i j : ℕ) (hij : i ≤ j) :
    Submodule.span ℚ (genV 𝒬 K Z i) ≤ Submodule.span ℚ (genV 𝒬 K Z j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine ih.trans (Submodule.span_mono ?_)
    rintro q ⟨hq, m, hm1, hm2⟩
    refine ⟨hq, fun k => 6 * m k, fun k => ?_, ?_⟩
    · push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 6)]
      linarith [hm1 k, hZ j]
    · have e : ((6 : ℚ) ^ (j + 1))⁻¹ • ic (fun k => 6 * m k) = ((6 : ℚ) ^ j)⁻¹ • ic m := by
        funext k
        show ((6 : ℚ) ^ (j + 1))⁻¹ * ((6 * m k : ℤ) : ℚ) = ((6 : ℚ) ^ j)⁻¹ * (m k : ℚ)
        push_cast
        rw [pow_succ, mul_inv, mul_assoc, ← mul_assoc ((6 : ℚ)⁻¹),
          inv_mul_cancel₀ (by norm_num : (6 : ℚ) ≠ 0), one_mul]
      rw [e]
      exact hm2

end

end TrilinearHilbert.Manuscript.Stab

/-!
# Lemma 8.3 of the manuscript, full statement (pp. 68-69)

`height_stabilization`: for a nonexceptional primary, all but
`R (dim (θ_v,ϑ) + dim ϑ + 1)` heights `h ≤ J` are height-good, in the sense of
`System.HeightGood` for the actual graphs (22).

The hypotheses are the data of equation (21), the gap (23) and explicit parameter
inequalities, all of the kind chosen on pp. 66-67.  The Cramer bound that was an
assumption of `Stab.descent` is supplied by `Cramer.bounded_combination`.
-/

namespace TrilinearHilbert.Manuscript.Stab

open Finset Cramer Tiny Components
open scoped Classical

noncomputable section

/-! ### Coordinates of the parameter space `(θ_v, ϑ)` -/

section Coordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinates of a pair. -/
def joint (ι κ : Type*) : ((ι → ℚ) × (κ → ℚ)) →ₗ[ℚ] (ι ⊕ κ → ℚ) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by
    funext i
    rcases i with i | i <;> rfl
  map_smul' c p := by
    funext i
    rcases i with i | i <;> rfl

theorem joint_injective : Function.Injective (joint ι κ) := by
  intro p q h
  refine Prod.ext ?_ ?_
  · funext i
    exact congrFun h (Sum.inl i)
  · funext i
    exact congrFun h (Sum.inr i)

theorem ev_joint (θ : ι → ℝ) (ϑ : κ → ℝ) (p : (ι → ℚ) × (κ → ℚ)) :
    ev (Sum.elim θ ϑ) (joint ι κ p) =
      ∑ i, (p.1 i : ℝ) * θ i + ∑ k, (p.2 k : ℝ) * ϑ k := by
  unfold ev
  rw [Fintype.sum_sum_type]
  rfl

/-- `CramerExp` holds with the explicit constant. -/
theorem cramerExp_of_height {D C : ℕ} (hD : 1 ≤ D)
    (hC : cst (Fintype.card (ι ⊕ κ)) D ≤ C) (S : Set ((ι → ℚ) × (κ → ℚ)))
    (hS : ∀ v ∈ S, VH D (joint ι κ v)) {a : (ι → ℚ) × (κ → ℚ)} (ha : VH D (joint ι κ a))
    (haS : a ∈ Submodule.span ℚ S) :
    CramerExp S a (Fintype.card (ι ⊕ κ)) (C : ℚ) := by
  obtain ⟨n, v, b, q, c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    bounded_combination (joint ι κ) joint_injective hD S hS ha haS
  have hC' : (cst (Fintype.card (ι ⊕ κ)) D : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have h5' : (q : ℚ) ≤ (C : ℚ) := by exact_mod_cast h5.trans hC
  exact ⟨n, v, b, q, c, h1, h2, h3, h4, h5', h6, fun j => (h7 j).trans hC'⟩

/-- Heights of `a + (0, m / 6^h)`. -/
theorem shifted_height {D H h M : ℕ} (hD : 1 ≤ D) {a : (ι → ℚ) × (κ → ℚ)}
    (ha : VH D (joint ι κ a)) {m : κ → ℤ} (hm : ∀ k, |m k| ≤ (M : ℤ))
    (hH : D * 6 ^ h + D * M ≤ H) :
    VH H (joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m))) := by
  have h6 : 1 ≤ 6 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have hDH : D ≤ H := by
    have h1 : D * 1 ≤ D * 6 ^ h := Nat.mul_le_mul_left _ h6
    omega
  intro i
  rcases i with i | k
  · have e : joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m)) (Sum.inl i) =
        joint ι κ a (Sum.inl i) := by
      show a.1 i + 0 = a.1 i
      exact add_zero _
    rw [e]
    exact (ha (Sum.inl i)).mono hDH
  · obtain ⟨x, q, hq0, hqD, hxD, hxq⟩ := ha (Sum.inr k)
    have e : joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m)) (Sum.inr k) =
        joint ι κ a (Sum.inr k) + ((6 : ℚ) ^ h)⁻¹ * (m k : ℚ) := rfl
    have hq : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have h6q : (6 : ℚ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
    refine ⟨x * 6 ^ h + m k * q, q * 6 ^ h, Nat.mul_pos hq0 h6, ?_, ?_, ?_⟩
    · have h1 : q * 6 ^ h ≤ D * 6 ^ h := Nat.mul_le_mul_right _ hqD
      omega
    · have p1 : |x * 6 ^ h| ≤ (D : ℤ) * 6 ^ h := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 6 ^ h)]
        exact mul_le_mul_of_nonneg_right hxD (by positivity)
      have hqD' : (q : ℤ) ≤ (D : ℤ) := by exact_mod_cast hqD
      have p2 : |m k * (q : ℤ)| ≤ (M : ℤ) * (D : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
        exact mul_le_mul (hm k) hqD' (Int.natCast_nonneg q) (Int.natCast_nonneg M)
      have p3 : (D : ℤ) * 6 ^ h + (D : ℤ) * (M : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
      have p4 := abs_add_le (x * 6 ^ h) (m k * (q : ℤ))
      linarith
    · rw [e, hxq]
      push_cast
      rw [eq_div_iff (mul_ne_zero hq h6q)]
      have a1 : (x : ℚ) / (q : ℚ) * (q : ℚ) = (x : ℚ) := div_mul_cancel₀ _ hq
      have a2 : ((6 : ℚ) ^ h)⁻¹ * (6 : ℚ) ^ h = 1 := inv_mul_cancel₀ h6q
      linear_combination (6 : ℚ) ^ h * a1 + (m k : ℚ) * (q : ℚ) * a2

end Coordinates

/-! ### Summing edge witnesses along a simple path -/

section Paths

variable {Mode Prim : Type*} {Φ : FreqData Mode Prim}

theorem shift_neg (h : ℕ) (n : Fin Φ.dim → ℤ) : Φ.shift h (fun k => -n k) = -Φ.shift h n := by
  unfold FreqData.shift
  rw [← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem shift_add (h : ℕ) (n n' : Fin Φ.dim → ℤ) :
    Φ.shift h (fun k => n k + n' k) = Φ.shift h n + Φ.shift h n' := by
  unfold FreqData.shift
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem shift_zero (h : ℕ) : Φ.shift h (fun _ => 0) = 0 := by
  unfold FreqData.shift
  simp

/-- Adjacency (22) is symmetric. -/
theorem adj_symm {i h : ℕ} {θ : ℝ} {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i h θ m' m := by
  obtain ⟨n, hn, hx⟩ := H
  refine ⟨fun k => -n k, fun k => ?_, fun x hxi => ?_⟩
  · show |-n k| ≤ _
    rw [abs_neg]
    exact hn k
  · have e : Φ.omega m' x - Φ.omega m x + Φ.shift h (fun k => -n k) =
        -(Φ.omega m x - Φ.omega m' x + Φ.shift h n) := by
      rw [shift_neg]
      ring
    rw [e, abs_neg]
    exact hx x hxi

/-- The simple graph of edges inside the list `M`. -/
def edgeGraph (Φ : FreqData Mode Prim) (M : Finset Mode) (i h : ℕ) (θ : ℝ) : SimpleGraph Mode :=
  SimpleGraph.fromRel fun a b => a ∈ M ∧ b ∈ M ∧ Φ.Adj i h θ a b

theorem edgeGraph_adj {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (H : (edgeGraph Φ M i h θ).Adj a b) : a ∈ M ∧ b ∈ M ∧ Φ.Adj i h θ a b := by
  rcases ((SimpleGraph.fromRel_adj _ a b).mp H).2 with h | h
  · exact h
  · exact ⟨h.2.1, h.1, adj_symm h.2.2⟩

theorem conn_reachable {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (H : Conn M (Φ.Adj i h θ) a b) : (edgeGraph Φ M i h θ).Reachable a b := by
  unfold Conn at H
  induction H with
  | rel x y hxy =>
    by_cases e : x = y
    · subst e
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ x y).mpr ⟨e, Or.inl hxy⟩)
  | refl x => exact SimpleGraph.Reachable.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Along a walk of length `ℓ` the witnesses add up to one witness of size `ℓ E_h`. -/
theorem walk_sum {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (w : (edgeGraph Φ M i h θ).Walk a b) : a ∈ M →
    (∀ x ∈ w.support, x ∈ M) ∧ ∃ n : Fin Φ.dim → ℤ,
      (∀ k, |n k| ≤ (w.length : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) ∧
      ∀ x ∈ Φ.cell i, |Φ.omega a x - Φ.omega b x + Φ.shift h n| ≤ (w.length : ℝ) * θ := by
  induction w with
  | nil =>
    intro ha
    refine ⟨fun x hx => ?_, fun _ => 0, fun k => ?_, fun x _ => ?_⟩
    · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx]
      exact ha
    · simp
    · rw [shift_zero, sub_self, add_zero, abs_zero, SimpleGraph.Walk.length_nil]
      simp
  | cons hadj p ih =>
    intro ha
    obtain ⟨_, hv, n1, hn1, hx1⟩ := edgeGraph_adj hadj
    obtain ⟨hs, n2, hn2, hx2⟩ := ih hv
    refine ⟨fun x hx => ?_, fun k => n1 k + n2 k, fun k => ?_, fun x hxi => ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]
        exact ha
      · exact hs x hx
    · rw [SimpleGraph.Walk.length_cons]
      push_cast
      have h1 := abs_add_le (n1 k) (n2 k)
      have h2 := hn1 k
      have h3 := hn2 k
      linarith
    · rw [SimpleGraph.Walk.length_cons, shift_add]
      push_cast
      have h2 := hx1 x hxi
      have h3 := hx2 x hxi
      have h1 := (abs_add_le _ _).trans (add_le_add h2 h3)
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
      congr 1
      ring

/-- Two connected modes have a total witness of size `D E_h`, where `D` bounds the
number of modes in the list. -/
theorem connected_witness {M : Finset Mode} {i h D : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : M.card ≤ D) {a b : Mode} (ha : a ∈ M) (H : Conn M (Φ.Adj i h θ) a b) :
    ∃ n : Fin Φ.dim → ℤ, (∀ k, |n k| ≤ (D : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) ∧
      ∀ x ∈ Φ.cell i, |Φ.omega a x - Φ.omega b x + Φ.shift h n| ≤ (D : ℝ) * θ := by
  obtain ⟨w, hw⟩ := (conn_reachable H).exists_isPath
  obtain ⟨hs, n, hn, hx⟩ := walk_sum w ha
  have hlen : w.length ≤ D := by
    have h1 : w.support.toFinset ⊆ M := fun x hx => hs x (List.mem_toFinset.mp hx)
    have h2 := card_le_card h1
    rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support] at h2
    omega
  have hlen1 : (w.length : ℤ) ≤ (D : ℤ) := by exact_mod_cast hlen
  have hlen2 : (w.length : ℝ) ≤ (D : ℝ) := by exact_mod_cast hlen
  exact ⟨n, fun k => (hn k).trans (mul_le_mul_of_nonneg_right hlen1 (by positivity)),
    fun x hxi => (hx x hxi).trans (mul_le_mul_of_nonneg_right hlen2 hθ)⟩

end Paths

/-! ### The final statement -/

variable {Mode Prim ι : Type*} [Fintype ι]

/-- The data of one primary at one block: (21), its gap (23), and the thresholds. -/
structure PrimaryBlock (Φ : FreqData Mode Prim) (ι : Type*) [Fintype ι] (i : ℕ) (q : Prim)
    (D H : ℕ) (Xi T rv rt : ℝ) where
  /-- horizontal vector of the primary's vertex -/
  θv : ι → ℝ
  /-- all its modes have one effective quadratic coefficient -/
  slope_eq : ∀ m ∈ Φ.list i, ∀ m' ∈ Φ.list i, Φ.prim m = q → Φ.prim m' = q →
    Φ.slope m = Φ.slope m'
  /-- equation (21) -/
  offset_eq : ∀ m ∈ Φ.list i, ∀ m' ∈ Φ.list i, Φ.prim m = q → Φ.prim m' = q →
    ∃ a : (ι → ℚ) × (Fin Φ.dim → ℚ), VH D (joint ι (Fin Φ.dim) a) ∧
      Φ.offset m - Φ.offset m' = ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim) a)
  /-- nonexceptional block -/
  gap : Gap H T rv rt (Sum.elim θv Φ.theta)
  rt_pos : 0 < rt
  rt_le : rt ≤ rv
  pre_eq : Φ.preThr i = Xi / rv
  cur_eq : Φ.curThr i = Xi / rt
  cell_ne : (Φ.cell i).Nonempty

/-- Evaluation of a shifted vector. -/
theorem ev_shifted (Φ : FreqData Mode Prim) (θv : ι → ℝ) (a : (ι → ℚ) × (Fin Φ.dim → ℚ))
    (h : ℕ) (m : Fin Φ.dim → ℤ) :
    ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim)
      (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m))) =
      ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim) a) + Φ.shift h m := by
  rw [ev_joint, ev_joint]
  have e1 : ∀ j, (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).1 j = a.1 j :=
    fun j => add_zero _
  have e2 : ∀ k, (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).2 k =
      a.2 k + ((6 : ℚ) ^ h)⁻¹ * (m k : ℚ) := fun k => rfl
  have e3 : ∑ k, (((a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).2 k : ℚ) : ℝ) * Φ.theta k =
      ∑ k, (a.2 k : ℝ) * Φ.theta k + Φ.shift h m := by
    unfold FreqData.shift
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [e2 k]
    push_cast
    rw [div_eq_mul_inv]
    ring
  have e4 : ∑ j, (((a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).1 j : ℚ) : ℝ) * θv j =
      ∑ j, (a.1 j : ℝ) * θv j := sum_congr rfl fun j _ => by rw [e1 j]
  rw [e4, e3]
  ring

/-- **Lemma 8.3 (Height stabilization).** -/
theorem height_stabilization (Φ : FreqData Mode Prim) {i : ℕ} {q : Prim} {D H C J R : ℕ}
    {Xi T rv rt : ℝ} (B : PrimaryBlock Φ ι i q D H Xi T rv rt)
    (hD : 1 ≤ D) (hXi : 1 ≤ Xi) (hlist : (Φ.list i).card ≤ D)
    -- the lag and the choice `R > log₂ C + Δ`
    (hlag : Φ.lag < R) (hCR : C < 2 ^ (R - Φ.lag))
    -- the constant `C_*`
    (hC : cst (Fintype.card (ι ⊕ Fin Φ.dim)) D ≤ C) (hC1 : Fintype.card (ι ⊕ Fin Φ.dim) + 1 ≤ C)
    -- `A₀` is large
    (hA0 : 2 * 6 ^ R * (Fintype.card (ι ⊕ Fin Φ.dim) * (C ^ 3 * D)) ≤ Φ.A0)
    -- the rational height `H` and the gap factor `T`
    (hH : D * 6 ^ J + D * (D * Φ.A0 ^ (J + 1)) ≤ H)
    (hT : sepC (ι ⊕ Fin Φ.dim) H ≤ T) (hT2 : (D : ℝ) * Xi < T) :
    (Set.ncard {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} : ℝ) ≤
      (R : ℝ) * ((Fintype.card ι : ℝ) + Φ.dim + Φ.dim + 1) := by
  -- notation
  set d := Fintype.card (ι ⊕ Fin Φ.dim) with hd
  let K := tinySpan (joint ι (Fin Φ.dim)) H T rv (Sum.elim B.θv Φ.theta)
  let 𝒬 : Set ((ι → ℚ) × (Fin Φ.dim → ℚ)) := {p | VH D (joint ι (Fin Φ.dim) p)}
  let E : ℕ → ℚ := fun h => (Φ.A0 : ℚ) ^ (h + 1)
  let Z : ℕ → ℚ := fun h => (D : ℚ) * E h
  let Bd : ℕ → ℚ := fun h => (C : ℚ) ^ 3 * Z h
  have hrv0 : 0 < rv := B.rt_pos.trans_le B.rt_le
  have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDX : 1 ≤ (D : ℝ) * Xi := one_le_mul_of_one_le_of_one_le hDr hXi
  have hT0 : 0 < T := by linarith
  have hA6 : (6 : ℚ) ≤ (Φ.A0 : ℚ) := by exact_mod_cast Φ.A0_ge
  have hA1 : 1 ≤ Φ.A0 := le_trans (by norm_num) Φ.A0_ge
  have hE0 : ∀ h, 0 < E h := fun h => pow_pos (by linarith) _
  have hZ0 : ∀ h, 0 ≤ Z h := fun h => mul_nonneg (by linarith) (hE0 h).le
  have hBd0 : ∀ h, 0 ≤ Bd h := fun h => by
    show (0 : ℚ) ≤ (C : ℚ) ^ 3 * Z h
    exact mul_nonneg (by positivity) (hZ0 h)
  have hC1' : (d : ℚ) + 1 ≤ (C : ℚ) := by exact_mod_cast hC1
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg _
  have hC0 : (1 : ℚ) ≤ (C : ℚ) := by linarith
  have hH1 : 1 ≤ H := by
    have h1 : 1 ≤ D * 6 ^ J := Nat.mul_pos hD (Nat.pos_of_ne_zero (by positivity))
    omega
  have hEadd : ∀ r s, E (r + s) = (Φ.A0 : ℚ) ^ s * E r := by
    intro r s
    show (Φ.A0 : ℚ) ^ (r + s + 1) = (Φ.A0 : ℚ) ^ s * (Φ.A0 : ℚ) ^ (r + 1)
    rw [← pow_add]
    congr 1
    omega
  -- heights of the shifted vectors
  have hheight : ∀ h ≤ J, ∀ a ∈ 𝒬, ∀ m : Fin Φ.dim → ℤ,
      (∀ k, |m k| ≤ (D : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) →
      VH H (joint ι (Fin Φ.dim) (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m))) := by
    intro h hh a ha m hm
    refine shifted_height (M := D * Φ.A0 ^ (h + 1)) hD ha (fun k => ?_) ?_
    · have h1 := hm k
      push_cast
      exact h1
    · have h1 : 6 ^ h ≤ 6 ^ J := Nat.pow_le_pow_right (by norm_num) hh
      have h2 : Φ.A0 ^ (h + 1) ≤ Φ.A0 ^ (J + 1) := Nat.pow_le_pow_right hA1 (by omega)
      have h3 := Nat.mul_le_mul_left D h1
      have h4 := Nat.mul_le_mul_left D (Nat.mul_le_mul_left D h2)
      omega
  -- parameter inequalities for the descent
  have hBsize : ∀ r, (C : ℚ) * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r)) ≤ Bd (r + R) := by
    intro r
    have h1 : (6 : ℚ) ^ R * Z r ≤ Z (r + R) := by
      show (6 : ℚ) ^ R * ((D : ℚ) * E r) ≤ (D : ℚ) * E (r + R)
      rw [hEadd r R]
      have h2 : (6 : ℚ) ^ R ≤ (Φ.A0 : ℚ) ^ R := pow_le_pow_left₀ (by norm_num) hA6 R
      have h3 := mul_le_mul_of_nonneg_right h2 (hZ0 r)
      calc (6 : ℚ) ^ R * ((D : ℚ) * E r) ≤ (Φ.A0 : ℚ) ^ R * ((D : ℚ) * E r) := h3
        _ = (D : ℚ) * ((Φ.A0 : ℚ) ^ R * E r) := by ring
    have h4 : 0 ≤ (d : ℚ) * (C * C) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h4
    have h6 : (C : ℚ) + (d : ℚ) * (C * C) ≤ (C : ℚ) ^ 3 := by
      have k1 : (d : ℚ) * (C * C) ≤ ((C : ℚ) - 1) * (C * C) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have k2 : (C : ℚ) * 1 ≤ C * C := mul_le_mul_of_nonneg_left hC0 (by linarith)
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (hZ0 (r + R))
    show _ ≤ (C : ℚ) ^ 3 * Z (r + R)
    calc (C : ℚ) * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r))
        = (C : ℚ) * Z (r + R) + (d : ℚ) * (C * C) * (6 ^ R * Z r) := by ring
      _ ≤ (C : ℚ) * Z (r + R) + (d : ℚ) * (C * C) * Z (r + R) := by linarith
      _ = ((C : ℚ) + (d : ℚ) * (C * C)) * Z (r + R) := by ring
      _ ≤ _ := h7
  have hEsize : ∀ r, (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) +
      (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ E (r + R - Φ.lag) := by
    intro r
    have hκ : (Fintype.card (Fin Φ.dim) : ℚ) ≤ (d : ℚ) := by
      have h1 : Fintype.card (Fin Φ.dim) ≤ d := by
        rw [hd, Fintype.card_sum]
        omega
      exact_mod_cast h1
    have e0 : r + R - Φ.lag = r + (R - Φ.lag) := by omega
    rw [e0, hEadd r (R - Φ.lag)]
    -- both terms are at most `6^R d C³ D E_r`
    have h6R : (6 : ℚ) ^ (R - Φ.lag) ≤ 6 ^ R := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h6R1 : (1 : ℚ) ≤ 6 ^ R := one_le_pow₀ (by norm_num)
    have hC3 : (C : ℚ) ≤ (C : ℚ) ^ 3 := le_self_pow₀ hC0 (by norm_num)
    have hC30 : (0 : ℚ) ≤ (C : ℚ) ^ 3 := by positivity
    have t1 : (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) ≤
        6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) := by
      refine mul_le_mul h6R ?_ ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC3 (hZ0 r)) hd0
      · exact mul_nonneg hd0 (mul_nonneg (by linarith) (hZ0 r))
    have t2 : (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) := by
      have h0 : 0 ≤ (C : ℚ) ^ 3 * Z r := mul_nonneg hC30 (hZ0 r)
      calc (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ (d : ℚ) * (C ^ 3 * Z r) :=
            mul_le_mul_of_nonneg_right hκ h0
        _ ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) :=
            le_mul_of_one_le_left (mul_nonneg hd0 h0) h6R1
    have hA0' : 2 * (6 : ℚ) ^ R * ((d : ℚ) * ((C : ℚ) ^ 3 * D)) ≤ (Φ.A0 : ℚ) := by
      exact_mod_cast hA0
    have t3 : (Φ.A0 : ℚ) ≤ (Φ.A0 : ℚ) ^ (R - Φ.lag) :=
      le_self_pow₀ (by linarith) (by omega)
    have t4 := mul_le_mul_of_nonneg_right (hA0'.trans t3) (hE0 r).le
    calc (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) +
          (Fintype.card (Fin Φ.dim) : ℚ) * Bd r
        ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) + 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) :=
          add_le_add t1 t2
      _ = 2 * (6 : ℚ) ^ R * ((d : ℚ) * ((C : ℚ) ^ 3 * D)) * E r := by
          show 6 ^ R * ((d : ℚ) * (C ^ 3 * ((D : ℚ) * E r))) +
            6 ^ R * ((d : ℚ) * (C ^ 3 * ((D : ℚ) * E r))) = _
          ring
      _ ≤ _ := t4
  -- the retained heights are height-good
  have hgood : ∀ r, r + R ≤ J →
      Submodule.span ℚ (genV 𝒬 K Z (r + R)) = Submodule.span ℚ (genV 𝒬 K Z r) →
      Submodule.span ℚ (genU K Bd (r + R)) = Submodule.span ℚ (genU K Bd r) →
      Φ.toSystem.HeightGood i (r + R) q := by
    intro r hrJ hV hU m hm m' hm' hq hq' hconn
    right
    -- the total witness along a simple path
    have hθ0 : 0 ≤ Φ.curThr i := by
      rw [B.cur_eq]
      exact div_nonneg (by linarith) B.rt_pos.le
    obtain ⟨n, hn, hx⟩ := connected_witness (Φ := Φ) (M := Φ.list i) (i := i)
      (h := r + R) (D := D) (θ := Φ.curThr i) hθ0 hlist hm hconn
    obtain ⟨a, haD, haoff⟩ := B.offset_eq m hm m' hm' hq hq'
    have hslope := B.slope_eq m hm m' hm' hq hq'
    have hconst : ∀ x, Φ.omega m x - Φ.omega m' x = ev (Sum.elim B.θv Φ.theta) (joint ι (Fin Φ.dim) a) := by
      intro x
      have h1 : Φ.omega m x - Φ.omega m' x = Φ.offset m - Φ.offset m' := by
        unfold FreqData.omega
        rw [hslope]
        ring
      rw [h1]
      exact haoff
    obtain ⟨x0, hx0⟩ := B.cell_ne
    have h1 := hx x0 hx0
    rw [hconst x0, ← ev_shifted Φ B.θv a (r + R) n, B.cur_eq] at h1
    -- the gap turns this into tininess
    have hVH := hheight (r + R) hrJ a haD n hn
    have htiny : |ev (Sum.elim B.θv Φ.theta) (joint ι (Fin Φ.dim)
        (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ (r + R))⁻¹ • ic n)))| ≤ T⁻¹ / rv := by
      rcases B.gap _ hVH with h | h
      · exact h
      · exfalso
        have h2 : (D : ℝ) * (Xi / rt) < T / rt := by
          rw [← mul_div_assoc]
          exact div_lt_div_of_pos_right hT2 B.rt_pos
        exact absurd (h.trans h1) (not_le.mpr h2)
    have hWit : Wit K Z (r + R) a n := by
      refine ⟨fun k => ?_, mem_tinySpan hVH htiny⟩
      show |(n k : ℚ)| ≤ (D : ℚ) * (Φ.A0 : ℚ) ^ (r + R + 1)
      exact_mod_cast hn k
    -- the descent of Lemma 8.3
    obtain ⟨m1, hm1, hm1K⟩ := descent 𝒬 K Z Bd E (C : ℚ) d r R Φ.lag hlag.le (hZ0 r)
      (hBd0 r) (by linarith) hV hU
      (fun b hb hbS => cramerExp_of_height hD hC _ (fun v hv => (show _ ∧ _ from hv).1) hb hbS)
      (by exact_mod_cast hCR) (hBsize r) (hEsize r) haD hWit
    -- Lemma 8.2 and the PRE threshold
    have hm1' : ∀ k, |m1 k| ≤ (Φ.A0 : ℤ) ^ (r + R - Φ.lag + 1) := by
      intro k
      have h2 : |(m1 k : ℚ)| ≤ (Φ.A0 : ℚ) ^ (r + R - Φ.lag + 1) := hm1 k
      exact_mod_cast h2
    have hVH1 := hheight (r + R - Φ.lag) (by omega) a haD m1 (by
      intro k
      refine (hm1' k).trans ?_
      have h2 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
      exact le_mul_of_one_le_left (by positivity) h2)
    have htiny1 := tiny_of_mem (joint ι (Fin Φ.dim)) joint_injective hH1 B.rt_pos B.rt_le hT
      B.gap hVH1 hm1K
    show Φ.Adj i (r + R - Φ.lag) (Φ.preThr i) m m'
    refine ⟨m1, hm1', fun x _ => ?_⟩
    rw [hconst x, ← ev_shifted Φ B.θv a (r + R - Φ.lag) m1, B.pre_eq]
    refine htiny1.trans ?_
    have hT1 : 1 ≤ T := by linarith
    have h3 : T⁻¹ ≤ Xi := (inv_le_one_of_one_le₀ hT1).trans hXi
    exact div_le_div_of_nonneg_right h3 hrv0.le
  -- counting the remaining heights
  have hZstep : ∀ h, 6 * Z h ≤ Z (h + 1) := by
    intro h
    show 6 * ((D : ℚ) * E h) ≤ (D : ℚ) * E (h + 1)
    rw [hEadd h 1, pow_one]
    have h1 := mul_le_mul_of_nonneg_right hA6 (hZ0 h)
    calc 6 * ((D : ℚ) * E h) ≤ (Φ.A0 : ℚ) * ((D : ℚ) * E h) := h1
      _ = (D : ℚ) * ((Φ.A0 : ℚ) * E h) := by ring
  have hZmono : Monotone Z := monotone_nat_of_le_succ fun h => by
    linarith [hZstep h, hZ0 h]
  have hBmono : Monotone Bd := fun x y hxy =>
    mul_le_mul_of_nonneg_left (hZmono hxy) (by positivity)
  have hdisc := discarded_heights 𝒬 K Z Bd hBmono (fun x y hxy => spanV_mono 𝒬 K Z hZstep x y hxy)
    R (J + 1 - R)
  let W : Set ℕ := {r | r < J + 1 - R ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K Bd (r + R)) ≠ Submodule.span ℚ (genU K Bd r))}
  have hdisc' : (W.ncard : ℝ) ≤ (R : ℝ) * (((Fintype.card ι : ℝ) +
      Fintype.card (Fin Φ.dim)) + Fintype.card (Fin Φ.dim)) := hdisc
  have hWfin : W.Finite := (Set.finite_lt_nat (J + 1 - R)).subset fun r hr => hr.1
  have hsub : {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} ⊆
      ((range R : Finset ℕ) : Set ℕ) ∪ (fun r => r + R) '' W := by
    rintro h ⟨hhJ, hbad⟩
    rcases Nat.lt_or_ge h R with hlt | hge
    · exact Or.inl (mem_coe.mpr (mem_range.mpr hlt))
    · right
      refine ⟨h - R, ⟨by omega, ?_⟩, by
        show h - R + R = h
        omega⟩
      by_contra hno
      apply hbad
      have h1 := hgood (h - R) (by omega) (not_not.mp fun h2 => hno (Or.inl h2))
        (not_not.mp fun h2 => hno (Or.inr h2))
      have e : h - R + R = h := by omega
      rwa [e] at h1
  have hc1 := Set.ncard_le_ncard hsub ((finite_toSet _).union (hWfin.image _))
  have hc2 := hc1.trans (Set.ncard_union_le _ _)
  have hc3 : ((fun r => r + R) '' W).ncard ≤ W.ncard := Set.ncard_image_le hWfin
  rw [Set.ncard_coe_finset, card_range] at hc2
  have hc4 := hc2.trans (Nat.add_le_add_left hc3 R)
  have hc5 : (Set.ncard {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} : ℝ) ≤
      (R : ℝ) + (W.ncard : ℝ) := by exact_mod_cast hc4
  rw [Fintype.card_fin] at hdisc'
  have hfin : (R : ℝ) + (R : ℝ) * (((Fintype.card ι : ℝ) + Φ.dim) + Φ.dim) =
      (R : ℝ) * ((Fintype.card ι : ℝ) + Φ.dim + Φ.dim + 1) := by ring
  linarith

end

end TrilinearHilbert.Manuscript.Stab
