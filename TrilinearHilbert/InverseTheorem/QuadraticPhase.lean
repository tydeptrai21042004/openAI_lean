/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.InverseTheorem.Bogolyubov
import TrilinearHilbert.InverseTheorem.LocalHomomorphism
import TrilinearHilbert.Section04.Lemma4_3

/-!
# Theorem 4.7, step 3: the symmetry argument, integration and linearisation

## Contents

1. Fourier analysis on `ℤ/N` and additive quadruples
2. The symmetry argument
3. The integration of the frequency map
4. A homomorphism on a Bohr set is a bracket linear form
-/

/-!
# Theorem 4.7: Fourier analysis on `ℤ/N` and additive quadruples

* `ft` — the Fourier transform; `ft_parseval`, `conv_sq`, `autocorr`.
* **`corr_quad`** — if many derivatives `f(x) conj f(x + h)` have a large Fourier coefficient at `φ(h)`, then the graph of `φ` has many additive quadruples (Gowers).
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- The Fourier transform. -/
noncomputable def ft (g : ZMod N → ℂ) (ξ : ZMod N) : ℂ := ∑ x, g x * ee (-(ξ * x))

theorem ee_orth (a : ZMod N) : ∑ ξ : ZMod N, ee (ξ * a) = if a = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod N) (R' := ℂ) (ψ := ZMod.stdAddChar) a (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  exact_mod_cast h

theorem sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by rw [Complex.mul_conj']; push_cast; rfl

theorem ft_parseval (g : ZMod N → ℂ) : ∑ ξ, ‖ft g ξ‖ ^ 2 = N * ∑ x, ‖g x‖ ^ 2 := by
  have h1 : ((∑ ξ, ‖ft g ξ‖ ^ 2 : ℝ) : ℂ) = ((N * ∑ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp only [sq_eq]
    calc _ = ∑ ξ : ZMod N, ∑ x, ∑ y, g x * conj (g y) * ee (ξ * (y - x)) := sum_congr rfl fun ξ _ => by
          unfold ft
          rw [map_sum, sum_mul_sum]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [map_mul, ← ee_neg, neg_neg, show ξ * (y - x) = -(ξ * x) + ξ * y by ring, ee_add]
          ring
      _ = ∑ x, ∑ y, g x * conj (g y) * ∑ ξ : ZMod N, ee (ξ * (y - x)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      _ = ∑ x, g x * conj (g x) * N := sum_congr rfl fun x _ => by
          rw [sum_eq_single x]
          · rw [ee_orth, if_pos (sub_self x)]
          · intro y _ hy
            rw [ee_orth, if_neg (sub_ne_zero.2 hy), mul_zero]
          · exact fun h => absurd (mem_univ x) h
      _ = _ := by rw [← sum_mul, mul_comm]; norm_cast
  exact_mod_cast h1

theorem ft_le {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (ξ : ZMod N) : ‖ft g ξ‖ ≤ N := by
  calc _ ≤ ∑ _x : ZMod N, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun x _ => by rw [norm_mul, ee_norm, mul_one]; exact hg x)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]

theorem ft_conv (F G : ZMod N → ℂ) (ξ : ZMod N) : ft (fun x => ∑ h, F (x + h) * G h) ξ = ft F ξ * ft G (-ξ) := by
  unfold ft
  rw [sum_mul_sum, sum_comm]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight h) (fun z => F z * ee (-(ξ * z)) * (G h * ee (-(-ξ * h))))]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addRight, show -(ξ * x) = -(ξ * (x + h)) + -(-ξ * h) by ring, ee_add]
  ring

theorem conv_sq (F G : ZMod N → ℂ) : N * ∑ x, ‖∑ h, F (x + h) * G h‖ ^ 2 = ∑ ξ, ‖ft F ξ‖ ^ 2 * ‖ft G (-ξ)‖ ^ 2 := by
  rw [← ft_parseval]
  refine sum_congr rfl fun ξ _ => ?_
  rw [ft_conv, norm_mul, mul_pow]

theorem ft_four {F : ZMod N → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) : ∑ ξ, ‖ft F ξ‖ ^ 4 ≤ (N : ℝ) ^ 4 := by
  have h1 : ∑ ξ, ‖ft F ξ‖ ^ 2 ≤ (N : ℝ) * N := by
    rw [ft_parseval]
    refine mul_le_mul_of_nonneg_left ?_ N_pos.le
    calc _ ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hF x)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  calc _ ≤ ∑ ξ, (N : ℝ) ^ 2 * ‖ft F ξ‖ ^ 2 := sum_le_sum fun ξ _ => by
        rw [show 4 = 2 + 2 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ft_le hF ξ) 2) (by positivity)
    _ = (N : ℝ) ^ 2 * ∑ ξ, ‖ft F ξ‖ ^ 2 := by rw [mul_sum]
    _ ≤ (N : ℝ) ^ 2 * (N * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem conv_le {F : ZMod N → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (G : ZMod N → ℂ) :
    ∑ x, ‖∑ h, F (x + h) * G h‖ ^ 2 ≤ N * Real.sqrt (∑ ξ, ‖ft G ξ‖ ^ 4) := by
  have hN0 : (0 : ℝ) < N := N_pos
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun ξ => ‖ft F ξ‖ ^ 2) fun ξ => ‖ft G (-ξ)‖ ^ 2
  rw [← conv_sq] at h1
  have h2 : Real.sqrt (∑ ξ, (‖ft F ξ‖ ^ 2) ^ 2) ≤ (N : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ = ∑ ξ, ‖ft F ξ‖ ^ 4 := sum_congr rfl fun ξ _ => by ring
      _ ≤ _ := ft_four hF
      _ = _ := by ring
  have h3 : ∑ ξ, (‖ft G (-ξ)‖ ^ 2) ^ 2 = ∑ ξ, ‖ft G ξ‖ ^ 4 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) fun ξ => ‖ft G ξ‖ ^ 4]
    exact sum_congr rfl fun ξ _ => by rw [Equiv.neg_apply]; ring
  rw [h3] at h1
  refine le_of_mul_le_mul_left ?_ hN0
  calc _ ≤ _ := h1
    _ ≤ (N : ℝ) ^ 2 * Real.sqrt (∑ ξ, ‖ft G ξ‖ ^ 4) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The two-dimensional norm is controlled by the largest Fourier coefficient. -/
theorem autocorr (g : ZMod N → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) : ∃ ξ, ∑ a, ‖∑ x, g x * conj (g (x + a))‖ ^ 2 ≤ N * ‖ft g ξ‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := N_pos
  obtain ⟨ξ, -, hξ⟩ := exists_max_image (univ : Finset (ZMod N)) (fun ξ => ‖ft g ξ‖) univ_nonempty
  refine ⟨ξ, ?_⟩
  have h0 : ∀ a, ∑ x, g x * conj (g (x + a)) = ∑ x, (fun y => conj (g y)) (a + x) * g x := fun a =>
    sum_congr rfl fun x _ => by rw [add_comm a x]; ring
  simp only [h0]
  have h1 := conv_sq (fun y => conj (g y)) g
  have h2 : ∀ η, ‖ft (fun y => conj (g y)) η‖ ≤ ‖ft g ξ‖ := fun η => by
    have : ft (fun y => conj (g y)) η = conj (ft g (-η)) := by
      unfold ft
      rw [map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [map_mul, ← ee_neg]; congr 2; ring
    rw [this, RCLike.norm_conj]
    exact hξ _ (mem_univ _)
  have h3 : ∑ η, ‖ft g (-η)‖ ^ 2 ≤ (N : ℝ) * N := by
    rw [show ∑ η, ‖ft g (-η)‖ ^ 2 = ∑ η, ‖ft g η‖ ^ 2 from Equiv.sum_comp (Equiv.neg (ZMod N)) fun η => ‖ft g η‖ ^ 2, ft_parseval]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    calc _ ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  refine le_of_mul_le_mul_left ?_ hN0
  rw [h1]
  calc _ ≤ ∑ η, ‖ft g ξ‖ ^ 2 * ‖ft g (-η)‖ ^ 2 := sum_le_sum fun η _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 η) 2) (by positivity)
    _ = ‖ft g ξ‖ ^ 2 * ∑ η, ‖ft g (-η)‖ ^ 2 := by rw [mul_sum]
    _ ≤ ‖ft g ξ‖ ^ 2 * (N * N) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The additive quadruples as a mean of fourth powers. -/
theorem quad_eq (A : Finset (ZMod N × ZMod N)) :
    ∑ k : ZMod N, ∑ ξ : ZMod N, ‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 4 = (N : ℝ) ^ 2 * ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ) := by
  classical
  have e1 : ∀ k ξ : ZMod N, ((‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 4 : ℝ) : ℂ) =
      ∑ u ∈ A ×ˢ A, ∑ v ∈ A ×ˢ A, ee (k * ((u.1 - u.2) - (v.1 - v.2)).2) * ee (ξ * ((u.1 - u.2) - (v.1 - v.2)).1) := fun k ξ => by
    have h1 : ((‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 2 : ℝ) : ℂ) = ∑ u ∈ A ×ˢ A, ee (k * (u.1 - u.2).2 + ξ * (u.1 - u.2).1) := by
      rw [sq_eq, map_sum, sum_mul_sum, sum_product]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [← ee_sub]; congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [show ‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 4 = ‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 2 * ‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 2 by ring]
    rw [Complex.ofReal_mul]
    nth_rw 2 [← Complex.conj_ofReal]
    rw [h1, map_sum, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← ee_sub, ← ee_add]; congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have h2 : ((∑ k : ZMod N, ∑ ξ : ZMod N, ‖∑ p ∈ A, ee (k * p.2 + ξ * p.1)‖ ^ 4 : ℝ) : ℂ) =
      (((N : ℝ) ^ 2 * ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_sum, e1]
    calc _ = ∑ u ∈ A ×ˢ A, ∑ v ∈ A ×ˢ A, (∑ k : ZMod N, ee (k * ((u.1 - u.2) - (v.1 - v.2)).2)) * ∑ ξ : ZMod N, ee (ξ * ((u.1 - u.2) - (v.1 - v.2)).1) := by
          rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_mul_sum]
      _ = ∑ u ∈ A ×ˢ A, ∑ v ∈ A ×ˢ A, if v.1 - v.2 = u.1 - u.2 then (N : ℂ) ^ 2 else 0 := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          rw [ee_orth, ee_orth]
          by_cases h : v.1 - v.2 = u.1 - u.2
          · rw [if_pos h, h, sub_self, if_pos Prod.snd_zero, if_pos Prod.fst_zero, sq]
          · rw [if_neg h]
            by_cases h1 : ((u.1 - u.2) - (v.1 - v.2)).2 = 0
            · rw [if_neg (c := ((u.1 - u.2) - (v.1 - v.2)).1 = 0), mul_zero]
              exact fun h2 => h (sub_eq_zero.1 (Prod.ext h2 h1)).symm
            · rw [if_neg h1, zero_mul]
      _ = _ := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, rep, mul_comm]
          push_cast; rfl
  exact_mod_cast h2

/-- **Large correlations of the derivatives give many additive quadruples of the frequencies.** -/
theorem corr_quad {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset (ZMod N)) (φ : ZMod N → ZMod N) {c : ℝ} (hc : 0 ≤ c)
    (h : c * (N : ℝ) ^ 3 ≤ ∑ h ∈ H, ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖ ^ 2) :
    c ^ 4 * (N : ℝ) ^ 3 ≤ ∑ p ∈ (H.image fun h => (h, φ h)) ×ˢ (H.image fun h => (h, φ h)), (rep (H.image fun h => (h, φ h)) (p.1 - p.2) : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := N_pos
  obtain ⟨A, hA⟩ : ∃ A, A = H.image fun h => (h, φ h) := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ) := ⟨_, rfl⟩
  rw [← hE]
  obtain ⟨G, hG⟩ : ∃ G : ZMod N → ZMod N → ℂ, G = fun k h => if h ∈ H then ee (φ h * k) else 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ZMod N → ZMod N → ℂ, F = fun k z => conj (f z) * f (z + k) := ⟨_, rfl⟩
  have hF1 : ∀ k z, ‖F k z‖ ≤ 1 := fun k z => by
    rw [hF]; dsimp only
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ h ∈ H, ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at h
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod N → ℝ, Q = fun k => ∑ ξ, ‖ft (G k) ξ‖ ^ 4 := ⟨_, rfl⟩
  have hQ0 : ∀ k, 0 ≤ Q k := fun k => by rw [hQ]; positivity
  -- expand the squares
  have h1 : (S : ℂ) = ∑ k, ∑ x, f x * conj (f (x + k)) * ∑ h, F k (x + h) * G k h := by
    rw [hS, Complex.ofReal_sum]
    calc _ = ∑ h ∈ H, ∑ k, ∑ x, f x * conj (f (x + k)) * (F k (x + h) * ee (φ h * k)) := sum_congr rfl fun h _ => by
          rw [sq_eq]
          unfold ft
          rw [map_sum, sum_mul_sum]
          rw [sum_comm (s := (univ : Finset (ZMod N))) (t := (univ : Finset (ZMod N))) (f := fun k x => f x * conj (f (x + k)) * (F k (x + h) * ee (φ h * k)))]
          refine sum_congr rfl fun x _ => ?_
          rw [← Equiv.sum_comp (Equiv.addLeft x)]
          refine sum_congr rfl fun k _ => ?_
          rw [Equiv.coe_addLeft, hF]
          dsimp only
          rw [show φ h * k = -(φ h * x) - -(φ h * (x + k)) by ring, ee_sub, show x + h + k = x + k + h by ring]
          simp only [map_mul, Complex.conj_conj]
          ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, hG]
          dsimp only
          congr 1
          rw [← sum_subset (subset_univ H) (f := fun h => F k (x + h) * if h ∈ H then ee (φ h * k) else 0)]
          · exact sum_congr rfl fun h hh => by rw [if_pos hh]
          · intro h _ hh; rw [if_neg hh, mul_zero]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h2 : S ≤ ∑ k, ∑ x, ‖∑ h, F k (x + h) * G k h‖ := by
    calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
      _ ≤ ∑ k, ∑ x, ‖f x * conj (f (x + k)) * ∑ h, F k (x + h) * G k h‖ := by
          rw [h1]
          exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => norm_sum_le _ _)
      _ ≤ _ := sum_le_sum fun k _ => sum_le_sum fun x _ => by
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hf _) (norm_nonneg _) (hf _))
  have h3 : S ^ 2 ≤ (N : ℝ) ^ 2 * ∑ k, ∑ x, ‖∑ h, F k (x + h) * G k h‖ ^ 2 := by
    refine (pow_le_pow_left₀ hS0 h2 2).trans ?_
    rw [← sum_product', ← sum_product' (f := fun k x => ‖∑ h, F k (x + h) * G k h‖ ^ 2)]
    refine (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N)) ×ˢ (univ : Finset (ZMod N)))).trans (le_of_eq ?_)
    rw [card_product, card_univ, ZMod.card]; push_cast; ring
  have h4 : S ^ 2 ≤ (N : ℝ) ^ 3 * ∑ k, Real.sqrt (Q k) := by
    calc _ ≤ _ := h3
      _ ≤ (N : ℝ) ^ 2 * ∑ k, N * Real.sqrt (Q k) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
          rw [hQ]
          exact conv_le (hF1 k) _
      _ = _ := by rw [← mul_sum]; ring
  have h5 : (∑ k, Real.sqrt (Q k)) ^ 2 ≤ N * ∑ k, Q k := by
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [card_univ, ZMod.card, sum_congr rfl fun k _ => Real.sq_sqrt (hQ0 k)]
  have h6 : ∑ k, Q k = (N : ℝ) ^ 2 * E := by
    rw [hE, ← quad_eq, hQ]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    refine sum_congr rfl fun ξ _ => ?_
    congr 2
    rw [hA, sum_image fun a _ b _ h => congrArg Prod.fst h, hG]
    unfold ft
    rw [← sum_subset (subset_univ H)]
    · refine sum_congr rfl fun h hh => ?_
      dsimp only
      rw [if_pos hh, ← ee_add, Equiv.neg_apply]; congr 1; ring
    · intro h _ hh
      dsimp only
      rw [if_neg hh, zero_mul]
  have h7 : S ^ 4 ≤ (N : ℝ) ^ 9 * E := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ 3 * ∑ k, Real.sqrt (Q k)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = (N : ℝ) ^ 6 * (∑ k, Real.sqrt (Q k)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 6 * (N * ((N : ℝ) ^ 2 * E)) := by rw [← h6]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have h8 : (c * (N : ℝ) ^ 3) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by positivity) h 4
  refine le_of_mul_le_mul_left ?_ (pow_pos hN0 9)
  calc _ = (c * (N : ℝ) ^ 3) ^ 4 := by ring
    _ ≤ _ := h8.trans h7

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: the symmetry argument

* `wt` — the tent weight of a Bohr set, with its Lipschitz bound; `LocHom` — homomorphisms on a Bohr set.
* **`bias_small`** — a homomorphism with a large mean on a Bohr set is small on a smaller Bohr set.
* **`symmetry`** — the symmetry argument of Green and Tao: the skew form `ψ(h)t - ψ(t)h` has a large mean for many `t`.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- The tent function. -/
noncomputable def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _
theorem tent_le_one (t : ℝ) : tent t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])
theorem tent_lip (s t : ℝ) : |tent s - tent t| ≤ |s - t| := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  rw [show 1 - |s| - (1 - |t|) = -(|s| - |t|) by ring, abs_neg]
  exact abs_abs_sub_abs_le _ _
theorem tent_zero {t : ℝ} (h : 1 ≤ |t|) : tent t = 0 := max_eq_left (by linarith)

theorem prod_lip {ι : Type*} (I : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ I, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ I, a i - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have h1 := ih (fun i hi => ha i (mem_insert_of_mem hi)) fun i hi => hb i (mem_insert_of_mem hi)
    have h2 : 0 ≤ ∏ i ∈ I, a i := prod_nonneg fun i hi => (ha i (mem_insert_of_mem hi)).1
    have h3 : ∏ i ∈ I, a i ≤ 1 := prod_le_one₀ (fun i hi => (ha i (mem_insert_of_mem hi)).1) fun i hi => (ha i (mem_insert_of_mem hi)).2
    obtain ⟨h4, h5⟩ := hb j (mem_insert_self _ _)
    calc _ = |(a j - b j) * ∏ i ∈ I, a i + b j * (∏ i ∈ I, a i - ∏ i ∈ I, b i)| := by congr 1; ring
      _ ≤ |a j - b j| * ∏ i ∈ I, a i + b j * |∏ i ∈ I, a i - ∏ i ∈ I, b i| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h4]
      _ ≤ |a j - b j| * 1 + 1 * |∏ i ∈ I, a i - ∏ i ∈ I, b i| := by gcongr
      _ ≤ _ := by linarith

/-- The tent weight of a Bohr set. -/
noncomputable def wt (S : Finset (ZMod N)) (ρ : ℝ) (h : ZMod N) : ℝ := ∏ s ∈ S, tent (cen (s * h) / ρ)

theorem wt_nonneg (S : Finset (ZMod N)) (ρ : ℝ) (h : ZMod N) : 0 ≤ wt S ρ h := prod_nonneg fun _ _ => tent_nonneg _
theorem wt_le_one (S : Finset (ZMod N)) (ρ : ℝ) (h : ZMod N) : wt S ρ h ≤ 1 := prod_le_one₀ (fun _ _ => tent_nonneg _) fun _ _ => tent_le_one _

theorem wt_supp {S : Finset (ZMod N)} {ρ : ℝ} (hρ : 0 < ρ) {h : ZMod N} (hw : wt S ρ h ≠ 0) : h ∈ bohr S ρ := mem_bohr.2 fun s hs => by
  by_contra hcon
  refine hw (prod_eq_zero hs (tent_zero ?_))
  rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ, one_mul]
  exact (not_le.1 hcon).le

theorem wt_big {S : Finset (ZMod N)} {ρ : ℝ} (hρ : 0 < ρ) {h : ZMod N} (hh : h ∈ bohr S (ρ / 2)) : (1 / 2 : ℝ) ^ S.card ≤ wt S ρ h := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => by norm_num) fun s hs => ?_
  have h1 := mem_bohr.1 hh s hs
  refine le_max_of_le_right ?_
  rw [abs_div, abs_of_pos hρ]
  have : |cen (s * h)| / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    have : nn (s * h) = |cen (s * h)| := rfl
    linarith
  linarith

theorem wt_lip {S : Finset (ZMod N)} {ρ σ : ℝ} (hρ : 0 < ρ) (h : ZMod N) {u : ZMod N} (hu : u ∈ bohr S σ) :
    |wt S ρ (h + u) - wt S ρ h| ≤ S.card * (σ / ρ) := by
  have e : ∀ x, wt S ρ x = ∏ s ∈ S, tent (nn (s * x) / ρ) := fun x => prod_congr rfl fun s _ => by
    unfold tent nn
    rw [abs_div, abs_div, abs_abs]
  rw [e, e]
  refine (prod_lip _ _ _ (fun _ _ => ⟨tent_nonneg _, tent_le_one _⟩) fun _ _ => ⟨tent_nonneg _, tent_le_one _⟩).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => (tent_lip _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hρ]
  refine div_le_div_of_nonneg_right ?_ hρ.le
  have h1 := mem_bohr.1 hu s hs
  rw [mul_add]
  have h2 := nn_add (s * h) (s * u)
  have h3 := nn_sub (s * h + s * u) (s * u)
  rw [add_sub_cancel_right] at h3
  rw [abs_le]
  constructor <;> linarith

/-- The property of a homomorphism on a Bohr set. -/
def LocHom (S : Finset (ZMod N)) (ρ : ℝ) (ψ : ZMod N → ZMod N) : Prop :=
  ∀ x ∈ bohr S ρ, ∀ y ∈ bohr S ρ, x + y ∈ bohr S ρ → ψ (x + y) = ψ x + ψ y

theorem LocHom.zero {S : Finset (ZMod N)} {ρ : ℝ} {ψ : ZMod N → ZMod N} (h : LocHom S ρ ψ) (hρ : 0 ≤ ρ) : ψ 0 = 0 := by
  have h0 : (0 : ZMod N) ∈ bohr S ρ := bohr_zero hρ
  have := h 0 h0 0 h0 (by rw [add_zero]; exact h0)
  rwa [add_zero, left_eq_add] at this

theorem LocHom.sub {S : Finset (ZMod N)} {ρ : ℝ} {ψ : ZMod N → ZMod N} (h : LocHom S ρ ψ) {x y : ZMod N}
    (hx : x ∈ bohr S ρ) (hy : y ∈ bohr S ρ) (hxy : x - y ∈ bohr S ρ) : ψ (x - y) = ψ x - ψ y := by
  have := h _ hxy _ hy (by rw [sub_add_cancel]; exact hx)
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem LocHom.mono {S S' : Finset (ZMod N)} {ρ σ : ℝ} {ψ : ZMod N → ZMod N} (h : LocHom S ρ ψ) (hB : bohr S' σ ⊆ bohr S ρ) : LocHom S' σ ψ :=
  fun x hx y hy hxy => h x (hB hx) y (hB hy) (hB hxy)

/-- **A homomorphism with a large mean on a Bohr set is small on a smaller Bohr set.** -/
theorem bias_small {S : Finset (ZMod N)} {ρ σ β : ℝ} (hρ : 0 < ρ) (hσ : σ ≤ ρ) {θ : ZMod N → ZMod N} (hθ : LocHom S (2 * ρ) θ)
    (hβ : β * N ≤ ‖∑ h, (wt S ρ h : ℂ) * ee (θ h)‖) {u : ZMod N} (hu : u ∈ bohr S σ) : 4 * nn (θ u) * β ≤ S.card * (σ / ρ) := by
  have hN0 : (0 : ℝ) < N := N_pos
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ h, (wt S ρ h : ℂ) * ee (θ h) := ⟨_, rfl⟩
  rw [← hA] at hβ
  have h1 : (ee (θ u) - 1) * A = ∑ h, ((wt S ρ h - wt S ρ (h + u) : ℝ) : ℂ) * ee (θ (h + u)) := by
    have h2 : A = ∑ h, (wt S ρ (h + u) : ℂ) * ee (θ (h + u)) := by
      rw [hA]; exact (Equiv.sum_comp (Equiv.addRight u) fun h => (wt S ρ h : ℂ) * ee (θ h)).symm
    have h3 : ee (θ u) * A = ∑ h, (wt S ρ h : ℂ) * ee (θ (h + u)) := by
      rw [hA, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      by_cases hw : wt S ρ h = 0
      · rw [hw]; simp
      · have h4 := wt_supp hρ hw
        have h5 := bohr_add h4 hu
        rw [hθ h (bohr_mono subset_rfl (by linarith) h4) u (bohr_mono subset_rfl (by linarith) hu) (bohr_mono subset_rfl (by linarith) h5), ee_add]
        ring
    rw [sub_mul, one_mul, h3]
    nth_rw 1 [h2]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    push_cast; ring
  have h2 : ‖(ee (θ u) - 1) * A‖ ≤ N * (S.card * (σ / ρ)) := by
    rw [h1]
    calc _ ≤ ∑ _h : ZMod N, (S.card * (σ / ρ) : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun h _ => by
          rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact wt_lip hρ h hu)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [norm_mul] at h2
  have h3 := nn_le_ee (θ u)
  have h4 : 4 * nn (θ u) * (β * N) ≤ ‖ee (θ u) - 1‖ * ‖A‖ :=
    (mul_le_mul_of_nonneg_left hβ (mul_nonneg (by norm_num) (nn_nonneg _))).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

/-- The skew form of a map. -/
def om (ψ : ZMod N → ZMod N) (h t : ZMod N) : ZMod N := ψ h * t - ψ t * h

theorem om_skew (ψ : ZMod N → ZMod N) (h t : ZMod N) : om ψ t h = -om ψ h t := by unfold om; ring

/-- The mean of the skew form. -/
noncomputable def Wom (S : Finset (ZMod N)) (ρ : ℝ) (ψ : ZMod N → ZMod N) (t : ZMod N) : ℂ := ∑ h, (wt S ρ h : ℂ) * ee (om ψ h t)

theorem Wom_le (S : Finset (ZMod N)) (ρ : ℝ) (ψ : ZMod N → ZMod N) (t : ZMod N) : ‖Wom S ρ ψ t‖ ≤ N := by
  calc _ ≤ ∑ _h : ZMod N, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun h _ => by
        rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- **The symmetry argument of Green and Tao.** -/
theorem symmetry {f₁ f₂ : ZMod N → ℂ} (h₁ : ∀ x, ‖f₁ x‖ ≤ 1) (h₂ : ∀ x, ‖f₂ x‖ ≤ 1) {S : Finset (ZMod N)} {ρ η γ : ℝ} (hρ : 0 < ρ)
    {ψ : ZMod N → ZMod N} (hψ : LocHom S (2 * ρ) ψ) {D : Finset (ZMod N)} (hD : D ⊆ bohr S (ρ / 2)) (hη : 0 < η) (hγ : 0 < γ)
    (hDc : γ * N ≤ D.card) (hc : ∀ h ∈ D, η * N ≤ ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖) :
    ∃ E ⊆ bohr S ρ, η ^ 8 * γ ^ 2 * (1 / 2) ^ S.card / 2 * N ≤ E.card ∧ ∀ t ∈ E, η ^ 8 * γ * (1 / 2) ^ S.card / 2 * N ≤ ‖Wom S ρ ψ t‖ := by
  classical
  have hN0 : (0 : ℝ) < N := N_pos
  have hD0 : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) hDc
  have hDne : D.Nonempty := card_pos.1 (by exact_mod_cast hD0)
  obtain ⟨c, hcd⟩ : ∃ c : ZMod N → ZMod N → ℂ, c = fun x k => ∑ h ∈ D, conj (f₂ (x + h)) * f₂ (x + h + k) * ee (ψ h * k) := ⟨_, rfl⟩
  -- first Cauchy-Schwarz
  have a1 : (((∑ h ∈ D, ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖ ^ 2 : ℝ)) : ℂ) = ∑ x, ∑ k, f₁ x * conj (f₁ (x + k)) * c x k := by
    rw [Complex.ofReal_sum]
    calc _ = ∑ h ∈ D, ∑ x, ∑ k, f₁ x * conj (f₁ (x + k)) * (conj (f₂ (x + h)) * f₂ (x + h + k) * ee (ψ h * k)) := sum_congr rfl fun h _ => by
          rw [sq_eq]
          unfold ft
          rw [map_sum, sum_mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [← Equiv.sum_comp (Equiv.addLeft x)]
          refine sum_congr rfl fun k _ => ?_
          rw [Equiv.coe_addLeft, show ψ h * k = -(ψ h * x) - -(ψ h * (x + k)) by ring, ee_sub, show x + h + k = x + k + h by ring]
          simp only [map_mul, Complex.conj_conj]
          ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [hcd]; dsimp only
          rw [mul_sum]
  have a2 : η ^ 2 * N ^ 2 * D.card ≤ ∑ h ∈ D, ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖ ^ 2 := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun h hh => by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hc h hh) 2
  have a3 : η ^ 2 * N ^ 2 * D.card ≤ ∑ x, ∑ k, ‖c x k‖ := by
    refine a2.trans ?_
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ h ∈ D, ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖ ^ 2 := ⟨_, rfl⟩
    rw [← hZ] at a1 ⊢
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    calc Z = ‖(Z : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hZ0]
      _ ≤ _ := by
          rw [a1]
          refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (h₁ _) (norm_nonneg _) (h₁ _))
  have a4 : (η ^ 2 * N ^ 2 * D.card) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ x, ∑ k, ‖c x k‖ ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) a3 2).trans ?_
    rw [← sum_product', ← sum_product' (f := fun x k => ‖c x k‖ ^ 2)]
    refine (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N)) ×ˢ (univ : Finset (ZMod N)))).trans (le_of_eq ?_)
    rw [card_product, card_univ, ZMod.card]; push_cast; ring
  -- the change of variables
  obtain ⟨a, ha⟩ : ∃ a : ZMod N → ZMod N → ZMod N → ℂ, a = fun x m h => conj (f₂ (x + h)) * conj (f₂ (x + m - h)) * ee (ψ h * (m - h)) := ⟨_, rfl⟩
  have ha1 : ∀ x m h, ‖a x m h‖ ≤ 1 := fun x m h => by
    rw [ha]; dsimp only
    rw [norm_mul, norm_mul, ee_norm, mul_one, RCLike.norm_conj, RCLike.norm_conj]
    exact mul_le_one₀ (h₂ _) (norm_nonneg _) (h₂ _)
  have a5 : ((∑ x, ∑ k, ‖c x k‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ m, ∑ h ∈ D, ∑ h' ∈ D, a x m h * conj (a x m h') * ee (om ψ h' h) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum]
    calc _ = ∑ k, ∑ h ∈ D, ∑ h' ∈ D, (conj (f₂ (x + h)) * f₂ (x + h + k) * ee (ψ h * k)) * conj (conj (f₂ (x + h')) * f₂ (x + h' + k) * ee (ψ h' * k)) :=
          sum_congr rfl fun k _ => by rw [sq_eq, hcd]; dsimp only; rw [map_sum, sum_mul_sum]
      _ = ∑ h ∈ D, ∑ h' ∈ D, ∑ k, (conj (f₂ (x + h)) * f₂ (x + h + k) * ee (ψ h * k)) * conj (conj (f₂ (x + h')) * f₂ (x + h' + k) * ee (ψ h' * k)) := by
          rw [sum_comm]; exact sum_congr rfl fun h _ => sum_comm
      _ = ∑ h ∈ D, ∑ h' ∈ D, ∑ m, a x m h * conj (a x m h') * ee (om ψ h' h) := sum_congr rfl fun h _ => sum_congr rfl fun h' _ => by
          rw [← Equiv.sum_comp (Equiv.subRight (h + h'))]
          refine sum_congr rfl fun m _ => ?_
          rw [Equiv.subRight_apply, ha]
          dsimp only
          have e : ee (ψ h * (m - (h + h'))) * conj (ee (ψ h' * (m - (h + h')))) = ee (ψ h * (m - h)) * conj (ee (ψ h' * (m - h'))) * ee (om ψ h' h) := by
            rw [← ee_sub, ← ee_sub, ← ee_add]; congr 1; unfold om; ring
          rw [show x + h + (m - (h + h')) = x + m - h' by ring, show x + h' + (m - (h + h')) = x + m - h by ring]
          simp only [map_mul, Complex.conj_conj]
          linear_combination (conj (f₂ (x + h)) * f₂ (x + m - h') * f₂ (x + h') * conj (f₂ (x + m - h))) * e
      _ = _ := by
          rw [sum_comm]
          rw [sum_congr rfl fun h' _ => sum_comm, sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [sum_comm]
  obtain ⟨x, m, hxm⟩ : ∃ x m, η ^ 4 * (D.card : ℝ) ^ 2 ≤ ‖∑ h ∈ D, a x m h * ∑ h' ∈ D, conj (a x m h') * ee (om ψ h' h)‖ := by
    by_contra hcon
    push Not at hcon
    have b1 : (∑ x, ∑ k, ‖c x k‖ ^ 2) < (N : ℝ) ^ 2 * (η ^ 4 * (D.card : ℝ) ^ 2) := by
      have hZ0 : 0 ≤ ∑ x, ∑ k, ‖c x k‖ ^ 2 := by positivity
      calc _ = ‖((∑ x, ∑ k, ‖c x k‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hZ0]
        _ ≤ ∑ x, ∑ m, ‖∑ h ∈ D, a x m h * ∑ h' ∈ D, conj (a x m h') * ee (om ψ h' h)‖ := by
            rw [a5]
            refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ => le_of_eq ?_))
            congr 1
            refine sum_congr rfl fun h _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ < ∑ _x : ZMod N, ∑ _m : ZMod N, η ^ 4 * (D.card : ℝ) ^ 2 :=
            sum_lt_sum_of_nonempty univ_nonempty fun x _ => sum_lt_sum_of_nonempty univ_nonempty fun m _ => hcon x m
        _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
    have b2 := mul_lt_mul_of_pos_left b1 (pow_pos hN0 2)
    nlinarith [a4]
  -- second Cauchy-Schwarz
  obtain ⟨X, hX⟩ : ∃ X : ZMod N → ℂ, X = fun h => ∑ h' ∈ D, conj (a x m h') * ee (om ψ h' h) := ⟨_, rfl⟩
  have c1 : (η ^ 4 * (D.card : ℝ) ^ 2) ^ 2 ≤ D.card * ∑ h ∈ D, ‖X h‖ ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans sq_sum_le_card_mul_sum_sq
    refine hxm.trans ((norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_))
    rw [norm_mul, hX]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha1 _ _ _)
  have c2 : (1 / 2 : ℝ) ^ S.card * ∑ h ∈ D, ‖X h‖ ^ 2 ≤ ∑ h, wt S ρ h * ‖X h‖ ^ 2 := by
    rw [mul_sum]
    refine (sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (wt_big hρ (hD hh)) (by positivity)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ => mul_nonneg (wt_nonneg _ _ _) (by positivity)
  have c3 : ((∑ h, wt S ρ h * ‖X h‖ ^ 2 : ℝ) : ℂ) = ∑ t ∈ D, ∑ t' ∈ D, conj (a x m t) * a x m t' * conj (Wom S ρ ψ (t - t')) := by
    rw [Complex.ofReal_sum]
    calc _ = ∑ h, ∑ t ∈ D, ∑ t' ∈ D, conj (a x m t) * a x m t' * ((wt S ρ h : ℂ) * (ee (om ψ t h) * conj (ee (om ψ t' h)))) := sum_congr rfl fun h _ => by
          rw [Complex.ofReal_mul, sq_eq, hX]
          dsimp only
          rw [map_sum, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun t' _ => ?_
          rw [map_mul, Complex.conj_conj]; ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun t ht => ?_
          rw [sum_comm]
          refine sum_congr rfl fun t' ht' => ?_
          rw [← mul_sum]
          congr 1
          unfold Wom
          rw [map_sum]
          refine sum_congr rfl fun h _ => ?_
          have h3 := hψ.sub (bohr_mono subset_rfl (by linarith) (hD ht)) (bohr_mono subset_rfl (by linarith) (hD ht'))
            (bohr_mono subset_rfl (by linarith) (bohr_sub (hD ht) (hD ht')))
          rw [← ee_sub, map_mul, Complex.conj_ofReal, ← ee_neg]
          congr 2
          unfold om
          rw [h3]; ring
  have c4 : ∑ h, wt S ρ h * ‖X h‖ ^ 2 ≤ ∑ t ∈ D, ∑ t' ∈ D, ‖Wom S ρ ψ (t - t')‖ := by
    have hZ0 : 0 ≤ ∑ h, wt S ρ h * ‖X h‖ ^ 2 := sum_nonneg fun h _ => mul_nonneg (wt_nonneg _ _ _) (by positivity)
    calc _ = ‖((∑ h, wt S ρ h * ‖X h‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hZ0]
      _ ≤ _ := by
          rw [c3]
          refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => (norm_sum_le _ _).trans (sum_le_sum fun t' _ => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
          exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (ha1 _ _ _) (norm_nonneg _) (ha1 _ _ _))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = η ^ 8 * (1 / 2) ^ S.card := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have c5 : κ * (D.card : ℝ) ^ 3 ≤ ∑ t' ∈ D, ∑ t ∈ D, ‖Wom S ρ ψ (t - t')‖ := by
    rw [sum_comm]
    refine le_trans ?_ (c2.trans c4)
    refine le_of_mul_le_mul_left ?_ hD0
    calc _ = (1 / 2) ^ S.card * (η ^ 4 * (D.card : ℝ) ^ 2) ^ 2 := by rw [hκ]; ring
      _ ≤ (1 / 2) ^ S.card * (D.card * ∑ h ∈ D, ‖X h‖ ^ 2) := mul_le_mul_of_nonneg_left c1 (by positivity)
      _ = _ := by ring
  obtain ⟨t', ht', hbig⟩ : ∃ t' ∈ D, κ * (D.card : ℝ) ^ 2 ≤ ∑ t ∈ D, ‖Wom S ρ ψ (t - t')‖ := by
    refine exists_le_of_sum_le hDne ?_
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) c5
    ring
  have hκD : κ * γ / 2 * N ≤ κ * D.card / 2 := by
    calc _ = κ / 2 * (γ * N) := by ring
      _ ≤ κ / 2 * D.card := mul_le_mul_of_nonneg_left hDc (by positivity)
      _ = _ := by ring
  refine ⟨(D.filter fun t => κ * D.card / 2 ≤ ‖Wom S ρ ψ (t - t')‖).image fun t => t - t', fun u hu => ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
    exact bohr_mono subset_rfl (by linarith) (bohr_sub (hD (mem_filter.1 ht).1) (hD ht'))
  · rw [card_image_of_injective _ sub_left_injective]
    have d1 : ∑ t ∈ D, ‖Wom S ρ ψ (t - t')‖ ≤ (D.filter fun t => κ * D.card / 2 ≤ ‖Wom S ρ ψ (t - t')‖).card * N + D.card * (κ * D.card / 2) := by
      rw [card_filter, Nat.cast_sum, sum_mul, ← nsmul_eq_mul (D.card), ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases h : κ * D.card / 2 ≤ ‖Wom S ρ ψ (t - t')‖
      · rw [if_pos h]
        have := Wom_le S ρ ψ (t - t')
        push_cast
        linarith [show 0 ≤ κ * D.card / 2 by positivity]
      · rw [if_neg h]
        push_cast
        linarith [not_le.1 h]
    refine le_of_mul_le_mul_right ?_ hN0
    calc _ = κ / 2 * (γ * N) ^ 2 := by rw [hκ]; ring
      _ ≤ κ / 2 * (D.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDc 2) (by positivity)
      _ ≤ _ := by linarith
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
    refine le_trans (le_trans (le_of_eq ?_) hκD) (mem_filter.1 ht).2
    rw [hκ]; ring

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: the integration of the frequency map

* **`quad_corr`** — if the derivatives of `f` correlate with `ψ(h)x` and `ψ` is nearly symmetric, then `f` correlates with the phase `ψ(k)k/2` on a Bohr set.
* **`recentre`** — a dense set of shifts has a dense part in one translate of a Bohr set.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- **From a symmetric frequency map to a quadratic phase.** -/
theorem quad_corr {f₁ f₂ : ZMod N → ℂ} (h₁ : ∀ x, ‖f₁ x‖ ≤ 1) (h₂ : ∀ x, ‖f₂ x‖ ≤ 1) {S S' : Finset (ZMod N)} {ρ ρ' η τ : ℝ} (hρ' : 0 < ρ')
    {ψ : ZMod N → ZMod N} (hψ : LocHom S ρ ψ) {θ : ZMod N} (hθ : 2 * θ = 1) {D : Finset (ZMod N)} (hDne : D.Nonempty)
    (hD : ∀ h ∈ D, h ∈ bohr S (ρ / 2) ∧ θ * h ∈ bohr S (ρ / 2)) (hw : bohr S' ρ' ⊆ bohr S (ρ / 2)) (hρ : 0 ≤ ρ)
    (hτ : ∀ h ∈ D, ∀ k ∈ bohr S' ρ', nn (om ψ (θ * h) k) ≤ τ)
    (hc : ∀ h ∈ D, η * N ≤ ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖) :
    ∃ y ξ, (η - 7 * τ) * (∑ k, wt S' ρ' k) * D.card ≤ N * ‖∑ k, (wt S' ρ' k : ℂ) * f₁ (y + k) * ee (θ * ψ k * k - ξ * k)‖ := by
  classical
  have hN0 : (0 : ℝ) < N := N_pos
  have hD0 : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  obtain ⟨w, hwd⟩ : ∃ w, w = wt S' ρ' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ k, wt S' ρ' k := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := by rw [hW]; exact sum_nonneg fun k _ => wt_nonneg _ _ _
  obtain ⟨g, hg⟩ : ∃ g : ZMod N → ZMod N → ℂ, g = fun y k => (w k : ℂ) * f₁ (y + k) * ee (θ * ψ k * k) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ZMod N → ZMod N → ℂ, g' = fun y k => conj (f₂ (y + k) * ee (θ * ψ k * k)) := ⟨_, rfl⟩
  have hg'1 : ∀ y k, ‖g' y k‖ ≤ 1 := fun y k => by rw [hg']; dsimp only; rw [RCLike.norm_conj, norm_mul, ee_norm, mul_one]; exact h₂ _
  obtain ⟨c, hcd⟩ : ∃ c : ZMod N → ZMod N → ℂ, c = fun y h => ∑ k, g' y (h + k) * g y k := ⟨_, rfl⟩
  have key : ∀ h ∈ D, (η - 7 * τ) * W * N ≤ ∑ y, ‖c y h‖ := fun h hh => by
    obtain ⟨hh1, hh2⟩ := hD h hh
    have hhalf : ∀ x ∈ bohr S (ρ / 2), x ∈ bohr S ρ := fun x hx => bohr_mono subset_rfl (by linarith) hx
    have hψh : ψ h = 2 * ψ (θ * h) := by
      have h3 : θ * h + θ * h = h := by linear_combination h * hθ
      have := hψ _ (hhalf _ hh2) _ (hhalf _ hh2) (by rw [h3]; exact hhalf _ hh1)
      rw [h3] at this
      rw [this]; ring
    have e1 : (W : ℂ) * ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h) = ∑ y, ∑ k, (w k : ℂ) * (f₁ (y + k) * conj (f₂ (y + k + h)) * ee (-(ψ h * (y + k)))) := by
      rw [sum_comm, hW, Complex.ofReal_sum, sum_mul, hwd]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum]
      congr 1
      exact (Equiv.sum_comp (Equiv.addRight k) fun x => f₁ x * conj (f₂ (x + h)) * ee (-(ψ h * x))).symm
    have e2 : ∀ y, ‖∑ k, (w k : ℂ) * (f₁ (y + k) * conj (f₂ (y + k + h)) * ee (-(ψ h * (y + k))))‖ ≤ ‖c y h‖ + 7 * τ * W := fun y => by
      have e3 : ∑ k, (w k : ℂ) * (f₁ (y + k) * conj (f₂ (y + k + h)) * ee (-(ψ h * (y + k)))) =
          ee (-(ψ h * y) + θ * ψ h * h) * (c y h + ∑ k, (w k : ℂ) * (f₁ (y + k) * ee (θ * ψ k * k) * g' y (h + k) * (ee (-om ψ (θ * h) k) - 1))) := by
        rw [hcd]
        dsimp only
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : w k = 0
        · rw [hg]; dsimp only; rw [hk]; simp
        · have hk1 : k ∈ bohr S (ρ / 2) := hw (wt_supp hρ' (by rw [← hwd]; exact hk))
          have h4 : ψ (h + k) = ψ h + ψ k := hψ _ (hhalf _ hh1) _ (hhalf _ hk1) (bohr_mono subset_rfl (by linarith) (bohr_add hh1 hk1))
          have h5 : ee (-(ψ h * (y + k))) = ee (-(ψ h * y) + θ * ψ h * h) * ee (θ * ψ k * k) * conj (ee (θ * ψ (h + k) * (h + k))) * ee (-om ψ (θ * h) k) := by
            rw [← ee_neg, ← ee_add, ← ee_add, ← ee_add]
            congr 1
            unfold om
            rw [h4, hψh]
            linear_combination (ψ (θ * h) * k) * hθ
          rw [h5, hg, hg']
          dsimp only
          rw [map_mul, show y + (h + k) = y + k + h by ring]
          ring
      rw [e3, norm_mul, ee_norm, one_mul]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [hW, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      by_cases hk : w k = 0
      · rw [← hwd, hk]; simp
      · have hk1 := wt_supp hρ' (by rw [← hwd]; exact hk)
        have h6 : ‖ee (-om ψ (θ * h) k) - 1‖ ≤ 7 * τ := by
          refine (ee_near _).trans ?_
          rw [nn_neg]
          have h7 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
          exact mul_le_mul h7 (hτ h hh k hk1) (nn_nonneg _) (by norm_num)
        have h8 : 0 ≤ wt S' ρ' k := wt_nonneg _ _ _
        rw [hwd, norm_mul, Complex.norm_real, Real.norm_of_nonneg h8, mul_comm (7 * τ)]
        refine mul_le_mul_of_nonneg_left ?_ h8
        rw [norm_mul, norm_mul, norm_mul, ee_norm, mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (h₁ _) (norm_nonneg _) (hg'1 _ _))).trans h6
    have e4 : W * (η * N) ≤ ∑ y, (‖c y h‖ + 7 * τ * W) := by
      calc _ ≤ W * ‖ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖ := mul_le_mul_of_nonneg_left (hc h hh) hW0
        _ = ‖(W : ℂ) * ft (fun x => f₁ x * conj (f₂ (x + h))) (ψ h)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW0]
        _ ≤ _ := by
            rw [e1]
            exact (norm_sum_le _ _).trans (sum_le_sum fun y _ => e2 y)
    rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at e4
    linarith
  -- choose the translate
  by_cases hneg : (η - 7 * τ) * W < 0
  · exact ⟨0, 0, le_trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hD0.le) (by positivity)⟩
  have hpos := not_lt.1 hneg
  obtain ⟨y, hy⟩ : ∃ y, (η - 7 * τ) * W * D.card ≤ ∑ h ∈ D, ‖c y h‖ := by
    have h1 : ∑ _y : ZMod N, (η - 7 * τ) * W * D.card ≤ ∑ y, ∑ h ∈ D, ‖c y h‖ := by
      rw [sum_comm, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      calc _ = ∑ _h ∈ D, (η - 7 * τ) * W * N := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum key
    obtain ⟨y, -, hy⟩ := exists_le_of_sum_le univ_nonempty h1
    exact ⟨y, hy⟩
  obtain ⟨ξ, -, hξ⟩ := exists_max_image (univ : Finset (ZMod N)) (fun ξ => ‖ft (g y) ξ‖) univ_nonempty
  refine ⟨y, ξ, ?_⟩
  have h3 : ∑ k, (wt S' ρ' k : ℂ) * f₁ (y + k) * ee (θ * ψ k * k - ξ * k) = ft (g y) ξ := by
    unfold ft
    refine sum_congr rfl fun k _ => ?_
    rw [hg, hwd]; dsimp only
    rw [sub_eq_add_neg, ee_add]; ring
  rw [h3]
  refine hy.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  calc (∑ h ∈ D, ‖c y h‖) ^ 2 ≤ D.card * ∑ h ∈ D, ‖c y h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ h, ‖c y h‖ ^ 2 := by
        refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity) (by positivity) hN0.le
        have := card_le_univ D
        rw [ZMod.card] at this
        exact_mod_cast this
    _ = ∑ ξ, ‖ft (g' y) ξ‖ ^ 2 * ‖ft (g y) (-ξ)‖ ^ 2 := by rw [hcd]; exact conv_sq _ _
    _ ≤ ∑ η, ‖ft (g' y) η‖ ^ 2 * ‖ft (g y) ξ‖ ^ 2 := sum_le_sum fun η _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ _ (mem_univ _)) 2) (by positivity)
    _ = N * (∑ x, ‖g' y x‖ ^ 2) * ‖ft (g y) ξ‖ ^ 2 := by rw [← sum_mul, ft_parseval]
    _ ≤ N * N * ‖ft (g y) ξ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hN0.le) (by positivity)
        calc _ ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hg'1 y x)
          _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    _ = _ := by ring

/-- **Recentring**: many shifts lie in one translate of a Bohr set. -/
theorem recentre {f : ZMod N → ℂ} {H : Finset (ZMod N)} (hH : H.Nonempty) (φ : ZMod N → ZMod N) {S' : Finset (ZMod N)} {ρ' η : ℝ} {ψ : ZMod N → ZMod N}
    (hφ : ∀ h ∈ H, ∀ h' ∈ H, h - h' ∈ bohr S' (ρ' + ρ') → φ h - φ h' = ψ (h - h'))
    (hc : ∀ h ∈ H, η * N ≤ ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖) :
    ∃ h₀ ∈ H, ∃ D ⊆ bohr S' (ρ' + ρ'), H.card * (bohr S' ρ').card ≤ N * D.card ∧
      ∀ h ∈ D, η * N ≤ ‖ft (fun x => (f x * ee (-(φ h₀ * x))) * conj (f (x + h₀ + h))) (ψ h)‖ := by
  classical
  have h1 : ∑ y, (H.filter fun h => h - y ∈ bohr S' ρ').card = H.card * (bohr S' ρ').card := by
    simp only [card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun h _ => ?_
    rw [← card_filter]
    exact card_bij (fun y _ => h - y) (fun y hy => (mem_filter.1 hy).2) (fun a _ b _ h => sub_right_injective h)
      fun b hb => ⟨h - b, mem_filter.2 ⟨mem_univ _, by rw [sub_sub_cancel]; exact hb⟩, sub_sub_cancel _ _⟩
  obtain ⟨y, hy⟩ : ∃ y, H.card * (bohr S' ρ').card ≤ N * (H.filter fun h => h - y ∈ bohr S' ρ').card := by
    by_contra hcon
    push Not at hcon
    have h2 : ∑ y : ZMod N, N * (H.filter fun h => h - y ∈ bohr S' ρ').card < ∑ _y : ZMod N, H.card * (bohr S' ρ').card :=
      sum_lt_sum_of_nonempty univ_nonempty fun y _ => hcon y
    rw [← mul_sum, h1, sum_const, card_univ, ZMod.card, smul_eq_mul] at h2
    exact lt_irrefl _ h2
  rcases (H.filter fun h => h - y ∈ bohr S' ρ').eq_empty_or_nonempty with h0 | ⟨h₀, hh₀⟩
  · obtain ⟨h₀, hh₀⟩ := hH
    rw [h0, card_empty] at hy
    exact ⟨h₀, hh₀, ∅, empty_subset _, by rw [card_empty]; exact hy, fun h hh => absurd hh (notMem_empty _)⟩
  · obtain ⟨g1, g2⟩ := mem_filter.1 hh₀
    refine ⟨h₀, g1, (H.filter fun h => h - y ∈ bohr S' ρ').image fun h => h - h₀, fun u hu => ?_, ?_, fun u hu => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hu
      have := bohr_sub (mem_filter.1 hh).2 g2
      rwa [sub_sub_sub_cancel_right] at this
    · rwa [card_image_of_injective _ sub_left_injective]
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hu
      have h3 := bohr_sub (mem_filter.1 hh).2 g2
      rw [sub_sub_sub_cancel_right] at h3
      have h4 := hφ h (mem_filter.1 hh).1 h₀ g1 h3
      refine (hc h (mem_filter.1 hh).1).trans (le_of_eq ?_)
      congr 1
      unfold ft
      refine sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← h4, show x + h₀ + (h - h₀) = x + h by ring, show -(φ h * x) = -(φ h₀ * x) + -((φ h - φ h₀) * x) by ring, ee_add]
      ring

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: a homomorphism on a Bohr set is a bracket linear form

* **`reduced`** — a lattice has a basis such that each vector and its dual vector have a bounded product of lengths; by the reduction steps of Lemma 4.3.
* **`linearise`** — a homomorphism on a Bohr set has the form `h ↦ ∑ b_s {s h / N}` modulo `1` on a smaller Bohr set.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript.Reduction
open scoped BigOperators

/-- **A reduced basis**: each vector of the basis and its dual vector have a bounded product of lengths. -/
theorem reduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ∀ (n : ℕ) (L : AddSubgroup E), FB L →
    Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ n →
      ∃ (m : ℕ) (c q : Fin m → E), m ≤ n ∧ Red L c q ∧ ∀ i, ‖q i‖ * ‖c i‖ ≤ dC n := by
  intro n
  induction n with
  | zero =>
    intro L _ hn
    exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, red_trivial (trivial_of_finrank hn), fun i => i.elim0⟩
  | succ n ih =>
    intro L hL hn
    by_cases h0 : ∃ x ∈ L, x ≠ 0
    · obtain ⟨v, hv⟩ := exists_shortest hL h0
      have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv.ne
      obtain ⟨m, c', q', hm, hred, hq'⟩ := ih (L.map (pr v).toAddMonoidHom) (hv.proj_FB hL) (finrank_proj L hv hn)
      have hcv : ∀ i, ‖v‖ / 2 ≤ ‖c' i‖ := fun i => hv.proj_norm (hred.mem i) fun h => by
        have := hred.dual i i
        rw [h, inner_zero_right, if_pos rfl] at this
        exact zero_ne_one this
      obtain ⟨c, q, hr, hc0, hqs, hcs, hq0⟩ := step hv hred
      refine ⟨m + 1, c, q, by omega, hr, ?_⟩
      have hd1 : (1 : ℝ) ≤ dC n := by exact_mod_cast one_le_dC n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hcast : ((dC (n + 1) : ℕ) : ℝ) = 1 + ((n : ℝ) + 2) * dC n := by
        show ((1 + (n + 2) * dC n : ℕ) : ℝ) = _
        push_cast
        ring
      intro i
      rw [hcast]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hc0]
        have h1 : ∑ i, ‖q' i‖ * ‖v‖ ≤ n * (2 * dC n) := by
          calc _ ≤ ∑ _i : Fin m, 2 * (dC n : ℝ) := sum_le_sum fun i _ => by
                have := mul_le_mul_of_nonneg_left (hcv i) (norm_nonneg (q' i))
                linarith [hq' i]
            _ = m * (2 * dC n) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right hq0 hv0.le
        rw [add_mul, one_div_mul_cancel hv0.ne', mul_assoc, sum_mul] at h2
        nlinarith
      · rw [hqs]
        have h1 := mul_le_mul_of_nonneg_left ((hcs j).trans (add_le_add le_rfl (hcv j))) (norm_nonneg (q' j))
        nlinarith [hq' j]
    · have h0' : ∀ x ∈ L, x = 0 := fun x hx => by
        by_contra hne
        exact h0 ⟨x, hx, hne⟩
      exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, red_trivial h0', fun i => i.elim0⟩

variable {N : ℕ} [NeZero N]

/-- A local homomorphism respects short sums. -/
theorem local_sum {S : Finset (ZMod N)} {ρ : ℝ} {ψ : ZMod N → ZMod N} (hρ : 0 ≤ ρ)
    (hψ : ∀ x ∈ bohr S ρ, ∀ y ∈ bohr S ρ, x + y ∈ bohr S ρ → ψ (x + y) = ψ x + ψ y) {ι : Type*} (I : Finset ι) (h : ι → ZMod N) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hh : ∀ i ∈ I, h i ∈ bohr S (r i)) (hsum : ∑ i ∈ I, r i ≤ ρ) :
    ∑ i ∈ I, h i ∈ bohr S (∑ i ∈ I, r i) ∧ ψ (∑ i ∈ I, h i) = ∑ i ∈ I, ψ (h i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h0 : (0 : ZMod N) ∈ bohr S ρ := bohr_zero hρ
    have := hψ 0 h0 0 h0 (by rw [add_zero]; exact h0)
    rw [add_zero, left_eq_add] at this
    exact ⟨by rw [sum_empty, sum_empty]; exact bohr_zero le_rfl, by rw [sum_empty, sum_empty, this]⟩
  | insert a I ha ih =>
    rw [sum_insert ha] at hsum
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    have hra := hr a (mem_insert_self _ _)
    have hrI : 0 ≤ ∑ i ∈ I, r i := sum_nonneg fun i hi => hr i (mem_insert_of_mem hi)
    obtain ⟨h1, h2⟩ := ih (fun i hi => hr i (mem_insert_of_mem hi)) (fun i hi => hh i (mem_insert_of_mem hi)) (by linarith)
    have h3 := bohr_add (hh a (mem_insert_self _ _)) h1
    refine ⟨h3, ?_⟩
    rw [hψ _ (bohr_mono subset_rfl (by linarith) (hh a (mem_insert_self _ _))) _ (bohr_mono subset_rfl (by linarith) h1) (bohr_mono subset_rfl hsum h3), h2]

theorem local_zsmul {S : Finset (ZMod N)} {ρ : ℝ} {ψ : ZMod N → ZMod N} (hρ : 0 ≤ ρ)
    (hψ : ∀ x ∈ bohr S ρ, ∀ y ∈ bohr S ρ, x + y ∈ bohr S ρ → ψ (x + y) = ψ x + ψ y) {h : ZMod N} {r : ℝ} (z : ℤ) (hr : 0 ≤ r)
    (hh : h ∈ bohr S r) (hz : |(z : ℝ)| * r ≤ ρ) : z • h ∈ bohr S (|(z : ℝ)| * r) ∧ ψ (z • h) = z • ψ h := by
  have h0 : ψ 0 = 0 := by simpa using (local_sum hρ hψ (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simpa using hρ)).2
  have key : ∀ k : ℕ, (k : ℝ) * r ≤ ρ → k • h ∈ bohr S (k * r) ∧ ψ (k • h) = k • ψ h := fun k hk => by
    have := local_sum hρ hψ (range k) (fun _ => h) (fun _ => r) (fun _ _ => hr) (fun _ _ => hh) (by simpa using hk)
    simpa using this
  have h1 : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨h2, h3⟩ := key z.natAbs (by rw [h1]; exact hz)
  rw [h1] at h2
  rcases Int.natAbs_eq z with h4 | h4
  · rw [h4, natCast_zsmul, natCast_zsmul, ← h4]; exact ⟨h2, h3⟩
  · have h5 : z • h = -(z.natAbs • h) := by conv_lhs => rw [h4, neg_smul, natCast_zsmul]
    have h6 : z • ψ h = -(z.natAbs • ψ h) := by conv_lhs => rw [h4, neg_smul, natCast_zsmul]
    rw [h5, h6, ← h3]
    refine ⟨bohr_neg h2, ?_⟩
    have h7 := hψ _ (bohr_mono subset_rfl hz h2) _ (bohr_mono subset_rfl hz (bohr_neg h2)) (by rw [add_neg_cancel]; exact bohr_zero hρ)
    rw [add_neg_cancel, h0] at h7
    exact (neg_eq_of_add_eq_zero_right h7.symm).symm

/-- The lattice of a Bohr set. -/
def blat (S : Finset (ZMod N)) : AddSubgroup (EuclideanSpace ℝ S) where
  carrier := {x | ∃ r : ZMod N, ∀ s : S, ∃ k : ℤ, x s = k / N ∧ (k : ZMod N) = s.1 * r}
  zero_mem' := ⟨0, fun s => ⟨0, by simp, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨t, ht⟩
    refine ⟨r + t, fun s => ?_⟩
    obtain ⟨k, h1, h2⟩ := hr s
    obtain ⟨l, h3, h4⟩ := ht s
    exact ⟨k + l, by rw [PiLp.add_apply, h1, h3]; push_cast; ring, by push_cast; rw [h2, h4]; ring⟩
  neg_mem' := by
    rintro x ⟨r, hr⟩
    refine ⟨-r, fun s => ?_⟩
    obtain ⟨k, h1, h2⟩ := hr s
    exact ⟨-k, by rw [PiLp.neg_apply, h1]; push_cast; ring, by push_cast; rw [h2]; ring⟩

theorem blat_FB (S : Finset (ZMod N)) : FB (blat S) := by
  intro ρ
  have hN0 : (0 : ℝ) < N := N_pos
  refine Set.Finite.of_finite_image (f := fun x : EuclideanSpace ℝ S => fun s : S => x s) ?_ (fun x _ y _ h => PiLp.ext fun s => congrFun h s)
  refine (Set.Finite.pi' (t := fun _ : S => (fun k : ℤ => (k : ℝ) / N) '' Set.Icc (-⌈ρ * N⌉) ⌈ρ * N⌉) fun _ => (Set.finite_Icc _ _).image _).subset ?_
  rintro _ ⟨x, ⟨⟨r, hr⟩, hx⟩, rfl⟩ s
  obtain ⟨k, h1, -⟩ := hr s
  have h2 : |x s| ≤ ρ := (PiLp.norm_apply_le x s).trans hx
  rw [h1, abs_div, abs_of_pos hN0, div_le_iff₀ hN0] at h2
  have h3 := Int.le_ceil (ρ * N)
  refine ⟨k, ⟨?_, ?_⟩, h1.symm⟩
  · have : (-(⌈ρ * N⌉ : ℤ) : ℝ) ≤ k := by linarith [(abs_le.1 h2).1]
    exact_mod_cast this
  · have : (k : ℝ) ≤ (⌈ρ * N⌉ : ℤ) := by linarith [(abs_le.1 h2).2]
    exact_mod_cast this

/-- **A local homomorphism is a bracket linear form.** -/
theorem linearise {S : Finset (ZMod N)} (h1 : (1 : ZMod N) ∈ S) {ρ : ℝ} (hρ : 0 ≤ ρ) {ψ : ZMod N → ZMod N}
    (hψ : ∀ x ∈ bohr S ρ, ∀ y ∈ bohr S ρ, x + y ∈ bohr S ρ → ψ (x + y) = ψ x + ψ y) :
    ∃ b : ZMod N → ℝ, ∀ r : ℝ, 0 ≤ r → S.card * (dC S.card * (S.card * r)) ≤ ρ → ∀ h ∈ bohr S r,
      ∃ m : ℤ, cen (ψ h) = ∑ s ∈ S, b s * cen (s * h) + m := by
  classical
  have hN0 : (0 : ℝ) < N := N_pos
  obtain ⟨m, c, q, hm, hred, hcq⟩ := reduced S.card (blat S) (blat_FB S) ((Submodule.finrank_le _).trans (by simp))
  choose R hR using hred.mem
  choose k hk1 hk2 using hR
  have hRb : ∀ i, R i ∈ bohr S ‖c i‖ := fun i => mem_bohr.2 fun s hs => by
    have h2 := PiLp.norm_apply_le (c i) ⟨s, hs⟩
    rw [hk1, Real.norm_eq_abs, abs_div, abs_of_pos hN0] at h2
    rw [nn_eq, ← hk2 i ⟨s, hs⟩]
    refine le_trans (div_le_div_of_nonneg_right ?_ hN0.le) h2
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast natAbs_le_of_int _
  refine ⟨fun s => if hs : s ∈ S then ∑ i, cen (ψ (R i)) * (q i) ⟨s, hs⟩ else 0, fun r hr0 hr h hh => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ S, ∀ s : S, x s = cen (s.1 * h) := ⟨WithLp.toLp 2 fun s => cen (s.1 * h), fun s => rfl⟩
  have hxL : x ∈ blat S := ⟨h, fun s => ⟨(s.1 * h).valMinAbs, by rw [hx]; rfl, ZMod.coe_valMinAbs _⟩⟩
  obtain ⟨z, hz⟩ := hred.gen x hxL
  have hzq : ∀ i, (z i : ℝ) = inner ℝ (q i) x := fun i => by
    rw [hz, inner_sum, sum_congr rfl fun j _ => show inner ℝ (q i) (z j • c j) = if i = j then (z j : ℝ) else 0 from by
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hred.dual]; split_ifs <;> simp]
    simp
  have hxn : ‖x‖ ≤ S.card * r := by
    have h2 : x = ∑ s : S, EuclideanSpace.single s (x s) := by
      ext t
      simp
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _s : S, r := sum_le_sum fun s _ => by
          rw [show ‖EuclideanSpace.single s (x s)‖ = ‖x s‖ by simp, hx]; exact mem_bohr.1 hh s.1 s.2
      _ = _ := by simp
  have hzc : ∀ i, |(z i : ℝ)| * ‖c i‖ ≤ dC S.card * (S.card * r) := fun i => by
    calc _ ≤ ‖q i‖ * ‖x‖ * ‖c i‖ := mul_le_mul_of_nonneg_right (by rw [hzq]; exact abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖q i‖ * ‖c i‖ * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul (hcq i) hxn (norm_nonneg _) (Nat.cast_nonneg _)
  have hsum : ∑ i, |(z i : ℝ)| * ‖c i‖ ≤ ρ := by
    calc _ ≤ ∑ _i : Fin m, (dC S.card * (S.card * r) : ℝ) := sum_le_sum fun i _ => hzc i
      _ = m * (dC S.card * (S.card * r)) := by simp
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)) hr
  have hle : ∀ i, |(z i : ℝ)| * ‖c i‖ ≤ ρ := fun i => (single_le_sum (f := fun i => |(z i : ℝ)| * ‖c i‖) (fun _ _ => by positivity) (mem_univ i)).trans hsum
  have hhs : h = ∑ i, z i • R i := by
    have h2 : ((h.valMinAbs : ℤ) : ℝ) = ((∑ i, z i * k i ⟨1, h1⟩ : ℤ) : ℝ) := by
      have h3 := hx ⟨1, h1⟩
      rw [hz] at h3
      have h4 : (∑ i, z i • c i) ⟨1, h1⟩ = ∑ i, (z i : ℝ) * (k i ⟨1, h1⟩ / N) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, hk1, smul_eq_mul]
      rw [h4, one_mul, cen, eq_div_iff hN0.ne', sum_mul] at h3
      push_cast
      rw [← h3]
      refine sum_congr rfl fun i _ => ?_
      field_simp
    have h3 : h.valMinAbs = ∑ i, z i * k i ⟨1, h1⟩ := by exact_mod_cast h2
    have h4 := congrArg (fun z : ℤ => (z : ZMod N)) h3
    rw [ZMod.coe_valMinAbs] at h4
    rw [h4]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [hk2, one_mul, zsmul_eq_mul]
  have hψh : ψ h = ∑ i, z i • ψ (R i) := by
    conv_lhs => rw [hhs]
    rw [(local_sum hρ hψ univ (fun i => z i • R i) (fun i => |(z i : ℝ)| * ‖c i‖) (fun i _ => by positivity)
      (fun i _ => (local_zsmul hρ hψ (z i) (norm_nonneg _) (hRb i) (hle i)).1) hsum).2]
    exact sum_congr rfl fun i _ => (local_zsmul hρ hψ (z i) (norm_nonneg _) (hRb i) (hle i)).2
  have hform : ∑ s ∈ S, (if hs : s ∈ S then ∑ i, cen (ψ (R i)) * (q i) ⟨s, hs⟩ else 0) * cen (s * h) = ∑ i, cen (ψ (R i)) * z i := by
    rw [← sum_coe_sort S]
    calc _ = ∑ s : S, ∑ i, cen (ψ (R i)) * ((q i) s * x s) := sum_congr rfl fun s _ => by
          rw [dif_pos s.2, sum_mul, hx]
          exact sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, hzq, PiLp.inner_apply]
          congr 1
          exact sum_congr rfl fun s _ => by simp [mul_comm]
  dsimp only
  rw [hform]
  have h5 : ((ψ h).valMinAbs - ∑ i, (ψ (R i)).valMinAbs * z i : ℤ) = ((ψ h).valMinAbs - ∑ i, (ψ (R i)).valMinAbs * z i : ℤ) := rfl
  obtain ⟨t, ht⟩ : (N : ℤ) ∣ (ψ h).valMinAbs - ∑ i, (ψ (R i)).valMinAbs * z i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.coe_valMinAbs]
    rw [hψh, sub_eq_zero]
    exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul, mul_comm]
  refine ⟨t, ?_⟩
  have h6 : ((ψ h).valMinAbs : ℝ) = ∑ i, ((ψ (R i)).valMinAbs : ℝ) * z i + N * t := by
    have := congrArg (fun z : ℤ => (z : ℝ)) ht
    push_cast at this
    linarith
  unfold cen
  rw [h6, add_div, sum_div, mul_div_cancel_left₀ _ hN0.ne']
  congr 1
  exact sum_congr rfl fun i _ => by ring

end TrilinearHilbert.InverseU3
