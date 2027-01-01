/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.InverseTheorem.LocalHomomorphism
import TrilinearHilbert.InverseTheorem.QuadraticPhase
import TrilinearHilbert.Section04.Theorem4_7_Nilmanifold

/-!
# Theorem 4.7, step 4: the correlation with a bracket quadratic phase

## Contents

1. The frequencies of a function with a large norm
2. The correlation with a bracket quadratic phase
-/

/-!
# Theorem 4.7: the frequencies of a function with a large norm

* `ball_card`, `half_pow`, `dim_cost` — sizes of Bohr sets with the bounds of `Bogolyubov.lean`.
* **`shifts`** — a large `U³` norm gives a dense set of shifts whose frequencies come from a homomorphism on a Bohr set.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript
open TrilinearHilbert.Manuscript.Reduction (dC dC_le)
open scoped BigOperators ComplexConjugate

section sizes

variable {N : ℕ} [NeZero N]

theorem ball_card (C D : ℕ) : ∃ E : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ [NeZero N], ∀ S : Finset (ZMod N), S.card ≤ pl D n →
    ex E n * N ≤ (bohr S (ex C n)).card := by
  refine ⟨C * D + C + D + D, fun n hn N _ S hS => ?_⟩
  have hN0 : (0 : ℝ) < N := N_pos
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌈Real.exp (pl C n : ℕ)⌉₊ := ⟨_, rfl⟩
  have hQ1 : Real.exp (pl C n : ℕ) ≤ Q := by rw [hQ]; exact Nat.le_ceil _
  have h1e : 1 ≤ Real.exp (pl C n : ℕ) := Real.one_le_exp (Nat.cast_nonneg _)
  have hQ0 : 0 < Q := by
    have : (0 : ℝ) < Q := by linarith
    exact_mod_cast this
  have hQ2 : (Q : ℝ) ≤ Real.exp ((pl C n : ℕ) + 1) := by
    have h1 : (Q : ℝ) ≤ Real.exp (pl C n : ℕ) + 1 := by rw [hQ]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 := bohr_card S Q hQ0
  have h2 : bohr S (1 / Q) ⊆ bohr S (ex C n) := bohr_mono subset_rfl (by
    unfold ex
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hQ1)
  have h3 : (N : ℝ) ≤ (Q : ℝ) ^ S.card * (bohr S (ex C n)).card := by
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (card_le_card h2))
  have h4 : (Q : ℝ) ^ S.card ≤ Real.exp (pl (C * D + C + D + D) n : ℕ) := by
    calc (Q : ℝ) ^ S.card ≤ Real.exp ((pl C n : ℕ) + 1) ^ S.card := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ2 _
      _ = Real.exp (S.card * ((pl C n : ℕ) + 1)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h5 : S.card * (pl C n + 1) ≤ pl (C * D + C + D + D) n := by
            calc _ ≤ pl D n * (pl C n + 1) := Nat.mul_le_mul_right _ hS
              _ = pl C n * pl D n + pl D n := by ring
              _ ≤ pl (C * D + C + D) n + pl D n := Nat.add_le_add_right (pl_mul C D hn) _
              _ ≤ _ := pl_add _ _ hn
          exact_mod_cast h5
  unfold ex
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h3.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))

theorem half_pow {D n d : ℕ} (hd : d ≤ pl D n) : ex D n ≤ (1 / 2 : ℝ) ^ d := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc ex D n ≤ Real.exp (-1) ^ d := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : (d : ℝ) ≤ pl D n := by exact_mod_cast hd
        linarith
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _

theorem dim_cost (D : ℕ) : ∃ E : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, d ≤ pl D n → (d : ℝ) * (dC d * (d * ex E n)) ≤ 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (D + 3) * (D + 3) + (D + 3) + (D + 3) := ⟨_, rfl⟩
  refine ⟨F, fun n hn d hd => ?_⟩
  have h1 : d * (dC d * d) ≤ (d + 2) ^ (d + 3) := by
    calc _ ≤ (d + 2) * ((d + 2) ^ (d + 1) * (d + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (dC_le d) (by omega))
      _ = _ := by ring
  have h2 : ((d : ℝ) + 2) ≤ Real.exp (d + 3) := by linarith [Real.add_one_le_exp ((d : ℝ) + 3)]
  have h3 : ((d + 3) * (d + 3) : ℕ) ≤ pl F n := by
    have h4 : d + 3 ≤ pl (D + 3) n := (Nat.add_le_add hd (le_pl (C := 3) hn)).trans (pl_add _ _ hn)
    rw [hF]
    exact (Nat.mul_le_mul h4 h4).trans (pl_mul _ _ hn)
  have h5 : ((d * (dC d * d) : ℕ) : ℝ) ≤ Real.exp (pl F n : ℕ) := by
    calc _ ≤ (((d + 2) ^ (d + 3) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((d : ℝ) + 2) ^ (d + 3) := by push_cast; ring
      _ ≤ Real.exp (d + 3) ^ (d + 3) := pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (((d + 3) * (d + 3) : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (by exact_mod_cast h3)
  unfold ex
  rw [Real.exp_neg]
  calc _ = ((d * (dC d * d) : ℕ) : ℝ) * (Real.exp (pl F n : ℕ))⁻¹ := by push_cast; ring
    _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h5

end sizes

/-- **The first half of the proof**: a large norm gives a dense set of shifts whose frequencies come from a local homomorphism. -/
theorem shifts : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ [NeZero N], N.Prime → 3 ≤ N → ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-n) * (N : ℝ) ^ 4 ≤ ‖∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ f)) x‖ →
    ∃ (H S : Finset (ZMod N)) (φ ψ : ZMod N → ZMod N), ex C n * N ≤ H.card ∧ S.card ≤ pl C n ∧ LocHom S (ex C n) ψ ∧
      (∀ h ∈ H, ∀ h' ∈ H, h - h' ∈ bohr S (ex C n) → φ h - φ h' = ψ (h - h')) ∧
      ∀ h ∈ H, Real.exp (-n) * N ≤ ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖ := by
  classical
  obtain ⟨C, hC, hlh⟩ := local_hom
  refine ⟨C * 8 ^ C + 8 * C, le_trans (by omega : 1 ≤ 8 * C) (Nat.le_add_left _ _), fun n hn N _ hp hN f hf hU => ?_⟩
  have hN0 : (0 : ℝ) < N := N_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : ∀ h x, ‖f x * conj (f (x + h))‖ ≤ 1 := fun h x => by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
  choose φ hφ using fun h => autocorr (fun x => f x * conj (f (x + h))) (hg h)
  obtain ⟨M, hM⟩ : ∃ M : ZMod N → ℝ, M = fun h => ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖ ^ 2 := ⟨_, rfl⟩
  have hM1 : ∀ h, M h ≤ (N : ℝ) ^ 2 := fun h => by rw [hM]; exact pow_le_pow_left₀ (norm_nonneg _) (ft_le (hg h) _) 2
  have h1 : ‖∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ f)) x‖ ≤ ∑ h, N * M h := by
    have e1 : ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ f)) x =
        ∑ h, ∑ a, ((‖∑ x, (f x * conj (f (x + h))) * conj (f (x + a) * conj (f (x + a + h)))‖ ^ 2 : ℝ) : ℂ) := by
      calc _ = ∑ h₃, ∑ h₂, ∑ x, ∑ h₁, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ f)) x := by
            rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
            rw [sum_congr rfl fun h₂ _ => sum_congr rfl fun x _ => sum_comm]
            rw [sum_congr rfl fun h₂ _ => sum_comm, sum_comm]
        _ = _ := sum_congr rfl fun h _ => sum_congr rfl fun a _ => by
            rw [sq_eq, map_sum, sum_mul_sum]
            refine sum_congr rfl fun x _ => ?_
            rw [← Equiv.sum_comp (Equiv.addLeft x) fun y => (f x * conj (f (x + h)) * conj (f (x + a) * conj (f (x + a + h)))) *
              conj (f y * conj (f (y + h)) * conj (f (y + a) * conj (f (y + a + h))))]
            refine sum_congr rfl fun b _ => ?_
            rw [Equiv.coe_addLeft]
            rfl
    rw [e1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => (norm_sum_le _ _).trans ?_)
    rw [hM]
    refine le_trans (le_of_eq ?_) (hφ h)
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨H, hH⟩ : ∃ H, H = (univ : Finset (ZMod N)).filter fun h => Real.exp (-n) / 2 * (N : ℝ) ^ 2 ≤ M h := ⟨_, rfl⟩
  have h2 : Real.exp (-n) / 2 * (N : ℝ) ^ 3 ≤ ∑ h ∈ H, M h := by
    have h3 : ∑ h, M h ≤ ∑ h ∈ H, M h + N * (Real.exp (-n) / 2 * (N : ℝ) ^ 2) := by
      rw [← sum_filter_add_sum_filter_not univ (fun h => Real.exp (-n) / 2 * (N : ℝ) ^ 2 ≤ M h) M, ← hH]
      refine add_le_add le_rfl ?_
      calc _ ≤ ∑ _h ∈ univ.filter (fun h => ¬ Real.exp (-n) / 2 * (N : ℝ) ^ 2 ≤ M h), Real.exp (-n) / 2 * (N : ℝ) ^ 2 :=
            sum_le_sum fun h hh => (not_le.1 (mem_filter.1 hh).2).le
        _ ≤ ∑ _h : ZMod N, Real.exp (-n) / 2 * (N : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have h4 := hU.trans h1
    rw [← mul_sum] at h4
    have h5 : Real.exp (-n) * (N : ℝ) ^ 3 ≤ ∑ h, M h := by
      refine le_of_mul_le_mul_left ?_ hN0
      linarith
    linarith
  have h6 : Real.exp (-((8 * n : ℕ) : ℝ)) * (N : ℝ) ^ 3 ≤ ∑ p ∈ (H.image fun h => (h, φ h)) ×ˢ (H.image fun h => (h, φ h)), (rep (H.image fun h => (h, φ h)) (p.1 - p.2) : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (corr_quad hf H φ (c := Real.exp (-n) / 2) (by positivity) (by rw [hM] at h2; exact h2))
    have h7 : Real.exp (-(2 * n)) ≤ Real.exp (-n) / 2 := by
      have : Real.exp (-(2 * n : ℝ)) = Real.exp (-n) * Real.exp (-n) := by rw [← Real.exp_add]; congr 1; ring
      rw [this, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (n : ℝ)])
    calc _ = Real.exp (-(2 * n)) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h7 4
  have hgr : ∀ p ∈ H.image fun h => (h, φ h), p.1 ∈ H ∧ p.2 = φ p.1 := fun p hp => by
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
    exact ⟨hh, rfl⟩
  obtain ⟨D, hDA, S, ψ, hD, hS, hhom, hdiff⟩ := hlh (8 * n) (by omega) N hp hN (H.image fun h => (h, φ h))
    (fun p hp q hq h => Prod.ext h (by rw [(hgr p hp).2, (hgr q hq).2, h])) h6
  have hpl : pl C (8 * n) ≤ pl (C * 8 ^ C + 8 * C) n := (pl_mono le_rfl (by omega) (mul_le_pl (by norm_num) hn)).trans (pl_comp C 8 hn)
  have hex := ex_anti hpl
  refine ⟨D.image Prod.fst, S, φ, ψ, ?_, hS.trans hpl, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn fun p hp q hq h => Prod.ext h (by rw [(hgr p (hDA hp)).2, (hgr q (hDA hq)).2, show p.1 = q.1 from h])]
    exact (mul_le_mul_of_nonneg_right hex hN0.le).trans hD
  · exact LocHom.mono hhom (bohr_mono subset_rfl hex)
  · intro h hh h' hh' hb
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hh
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hh'
    rw [← (hgr p (hDA hp)).2, ← (hgr q (hDA hq)).2]
    exact hdiff p hp q hq (bohr_mono subset_rfl hex hb)
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hh
    have h8 := (hgr p (hDA hp)).1
    rw [hH] at h8
    have h9 := (mem_filter.1 h8).2
    rw [hM] at h9
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    refine le_trans ?_ h9
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (n : ℝ)])

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: the correlation with a bracket quadratic phase

* **`bohr_corr`** — a function on `ℤ/N` with a large `U³` norm correlates with a phase `χ(k)k - ξk` on a translate of a Bohr set, where `χ` is a bracket linear
  form.  All bounds are quasipolynomial.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript
open TrilinearHilbert.Manuscript.Reduction (dC dC_le)
open scoped BigOperators ComplexConjugate

theorem ex_one (n : ℕ) : ex 1 n = Real.exp (-n) := by unfold ex pl; simp

/-- **A large norm gives a correlation with a bracket quadratic phase on a Bohr set.** -/
theorem bohr_corr : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ [NeZero N], N.Prime → 3 ≤ N → ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-n) * (N : ℝ) ^ 4 ≤ ‖∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ f)) x‖ →
    ∃ (S : Finset (ZMod N)) (ρ : ℝ) (χ : ZMod N → ZMod N) (b : ZMod N → ℝ) (y ξ : ZMod N), S.card ≤ pl C n ∧ ex C n ≤ ρ ∧ ρ ≤ 1 / 4 ∧
      (∀ k ∈ bohr S ρ, ∃ m : ℤ, cen (χ k) = ∑ s ∈ S, b s * cen (s * k) + m) ∧
      ex C n * N ≤ ‖∑ k, (wt S ρ k : ℂ) * f (y + k) * ee (χ k * k - ξ * k)‖ := by
  classical
  obtain ⟨a, ha, hshift⟩ := shifts
  obtain ⟨cb, hcb, hbog⟩ := bogolyubov
  obtain ⟨k64, -, h64⟩ := ex_const (c := 1 / 64) (by norm_num)
  obtain ⟨k14, -, h14⟩ := ex_const (c := 1 / 14) (by norm_num)
  obtain ⟨g, hg⟩ := ball_card (a + k64) a
  -- `b` is the size of the bias
  obtain ⟨b, hbd⟩ : ∃ b, b = 1 * (8 + 1) + (a + g) * (2 + 1) + a + k64 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = cb * b ^ cb + b * cb := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = 1 + k14 := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = a + a + b + t + k64 := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = a + c2 + a + 1 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = a + k64 + c2 + s := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ := ball_card (r + k64) d
  obtain ⟨e, he⟩ := dim_cost d
  obtain ⟨g3, hg3⟩ := ball_card (r + e + k64 + k64) d
  obtain ⟨z, hzd⟩ : ∃ z, z = 1 + k14 + (d + g3) + (a + g2) + (d + (r + e + k64)) := ⟨_, rfl⟩
  refine ⟨z, by omega, fun n hn N _ hp hN f hf hU => ?_⟩
  have hN0 : (0 : ℝ) < N := N_pos
  haveI := Fact.mk hp
  obtain ⟨H, S, φ, ψ, hHc, hSc, hψ, hφ, hcor⟩ := hshift n hn N hp hN f hf hU
  have hmono : ∀ {C D : ℕ}, C ≤ D → ex D n ≤ ex C n := fun h => ex_mono hn h
  have e64 := h64 n hn
  have e14 := h14 n hn
  have hpos : ∀ C, 0 < ex C n := fun C => ex_pos C n
  have hH0 : (0 : ℝ) < H.card := lt_of_lt_of_le (mul_pos (hpos a) hN0) hHc
  have hHne : H.Nonempty := card_pos.1 (by exact_mod_cast hH0)
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = ex a n := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρd]; exact hpos a
  have hr1 : ex (a + k64) n ≤ ρ / 64 := by
    calc _ ≤ ex a n * ex k64 n := ex_mul _ _ hn
      _ ≤ ex a n * (1 / 64) := mul_le_mul_of_nonneg_left e64 (hpos a).le
      _ = _ := by rw [hρd]; ring
  rw [← hρd] at hψ hφ
  have hη : ∀ h ∈ H, ex 1 n * N ≤ ‖ft (fun x => f x * conj (f (x + h))) (φ h)‖ := fun h hh => by rw [ex_one]; exact hcor h hh
  have hf1 : ∀ h₀ x, ‖f x * ee (-(φ h₀ * x))‖ ≤ 1 := fun h₀ x => by rw [norm_mul, ee_norm, mul_one]; exact hf x
  -- the symmetry of the frequency map
  obtain ⟨h₀, -, D, hD, hDc, hDcor⟩ := recentre hHne φ (S' := S) (ρ' := ex (a + k64) n) (ψ := ψ)
    (fun h hh h' hh' hb => hφ h hh h' hh' (bohr_mono subset_rfl (by linarith) hb)) hη
  have hDγ : ex (a + g) n * N ≤ D.card := by
    refine le_of_mul_le_mul_left ?_ hN0
    calc _ ≤ N * (ex a n * ex g n * N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ex_mul _ _ hn) hN0.le) hN0.le
      _ = (ex a n * N) * (ex g n * N) := by ring
      _ ≤ H.card * (bohr S (ex (a + k64) n)).card := mul_le_mul hHc (hg n hn N S hSc) (mul_pos (hpos _) hN0).le (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast hDc
  obtain ⟨E, hE, hEc, hEb⟩ := symmetry (hf1 h₀) (fun x => hf (x + h₀)) (S := S) (ρ := ρ / 16) (η := ex 1 n) (γ := ex (a + g) n) (by positivity)
    (ψ := ψ) (hψ.mono (bohr_mono subset_rfl (by linarith))) (D := D) (hD.trans (bohr_mono subset_rfl (by linarith))) (hpos _) (hpos _) hDγ
    (fun h hh => by simpa only [add_right_comm _ h h₀] using hDcor h hh)
  have hβ1 : ex b n ≤ ex 1 n ^ 8 * ex (a + g) n ^ 2 * (1 / 2) ^ S.card / 2 := by
    have q1 := ex_pow 1 8 hn
    have q2 := ex_pow (a + g) 2 hn
    have q3 := half_pow hSc
    calc ex b n ≤ ex (1 * (8 + 1)) n * ex ((a + g) * (2 + 1)) n * ex a n * ex k64 n := by
          rw [hbd]
          refine (ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_right ((ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_right (ex_mul _ _ hn) (hpos _).le)) (hpos _).le)
      _ ≤ ex 1 n ^ 8 * ex (a + g) n ^ 2 * (1 / 2) ^ S.card * (1 / 2) := by
          have := hpos 1; have := hpos (a + g); have := hpos a; have := hpos k64
          have := hpos (1 * (8 + 1)); have := hpos ((a + g) * (2 + 1))
          gcongr
          linarith
      _ = _ := by ring
  have hβ2 : ex b n ≤ ex 1 n ^ 8 * ex (a + g) n * (1 / 2) ^ S.card / 2 := by
    refine hβ1.trans ?_
    have q1 : ex (a + g) n ^ 2 ≤ ex (a + g) n := pow_le_of_le_one (hpos _).le (ex_le_one _ _) two_ne_zero
    have := hpos 1
    gcongr
  -- the frequencies of the difference set
  have hb0 : 1 ≤ b := by omega
  obtain ⟨S2, hS2, hdiff⟩ := hbog (pl b n) (pl_pos hb0 hn) N E ((mul_le_mul_of_nonneg_right hβ1 hN0.le).trans hEc)
  have hc2pl : pl cb (pl b n) ≤ pl c2 n := by rw [hc2]; exact pl_comp cb b hn
  -- the smallness of the skew form
  have hsmall : ∀ u ∈ bohr S (ex s n), ∀ t' ∈ E, nn (om ψ u t') ≤ ex t n / 4 := fun u hu t' ht' => by
    have htB := hE ht'
    have hθ : LocHom S (2 * (ρ / 16)) fun h => om ψ h t' := fun x hx y hy hxy => by
      dsimp only
      unfold om
      rw [hψ x (bohr_mono subset_rfl (by linarith) hx) y (bohr_mono subset_rfl (by linarith) hy) (bohr_mono subset_rfl (by linarith) hxy)]
      ring
    have hsρ : ex s n ≤ ρ / 16 := by
      refine (hmono (C := a + k64) (by omega)).trans (by linarith)
    have h1 := bias_small (by positivity) hsρ hθ ((mul_le_mul_of_nonneg_right hβ2 hN0.le).trans (hEb t' ht')) hu
    have h2 : (S.card : ℝ) * (ex s n / (ρ / 16)) ≤ ex t n * ex b n := by
      have q1 : (S.card : ℝ) * ex a n ≤ 1 := by
        have := ex_le_inv a (n := n)
        have h3 : (S.card : ℝ) ≤ pl a n := by exact_mod_cast hSc
        nlinarith [hpos a]
      have q2 : ex s n ≤ ex a n * ex a n * ex b n * ex t n * ex k64 n := by
        rw [hsd]
        refine (ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_right ((ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_right ((ex_mul _ _ hn).trans
          (mul_le_mul_of_nonneg_right (ex_mul _ _ hn) (hpos _).le)) (hpos _).le)) (hpos _).le)
      have q3 : ex s n / (ρ / 16) ≤ ex a n * ex b n * ex t n := by
        rw [div_le_iff₀ (by positivity), hρd]
        refine q2.trans ?_
        calc _ ≤ ex a n * ex a n * ex b n * ex t n * (1 / 64) := mul_le_mul_of_nonneg_left e64 (by have := hpos a; have := hpos b; have := hpos t; positivity)
          _ ≤ _ := by
              have : 0 ≤ ex a n * ex a n * ex b n * ex t n := by have := hpos a; have := hpos b; have := hpos t; positivity
              linarith
      calc _ ≤ S.card * (ex a n * ex b n * ex t n) := mul_le_mul_of_nonneg_left q3 (Nat.cast_nonneg _)
        _ = (S.card * ex a n) * (ex t n * ex b n) := by ring
        _ ≤ 1 * (ex t n * ex b n) := mul_le_mul_of_nonneg_right q1 (mul_pos (hpos _) (hpos _)).le
        _ = _ := one_mul _
    have h3 : 4 * nn (om ψ u t') ≤ ex t n := le_of_mul_le_mul_right (h1.trans h2) (hpos b)
    linarith
  have hsmall2 : ∀ u ∈ bohr S (ex s n), ∀ k ∈ bohr S2 (ex c2 n), nn (om ψ u k) ≤ ex t n := fun u hu k hk => by
    obtain ⟨p, hp', q, hq, u', hu', v, hv, rfl⟩ := hdiff k (bohr_mono subset_rfl (ex_anti hc2pl) hk)
    have b1 := hE hp'
    have b2 := hE hq
    have b3 := hE hu'
    have b4 := hE hv
    have c1 := bohr_add b1 b2
    have c2' := bohr_sub c1 b3
    have c3 := bohr_sub c2' b4
    have m : ∀ {σ : ℝ} {x : ZMod N}, σ ≤ ρ → x ∈ bohr S σ → x ∈ bohr S ρ := fun h hx => bohr_mono subset_rfl h hx
    have hψk : ψ (p + q - u' - v) = ψ p + ψ q - ψ u' - ψ v := by
      rw [hψ.sub (m (by linarith) c2') (m (by linarith) b4) (m (by linarith) c3), hψ.sub (m (by linarith) c1) (m (by linarith) b3) (m (by linarith) c2'),
        hψ _ (m (by linarith) b1) _ (m (by linarith) b2) (m (by linarith) c1)]
    have hom : om ψ u (p + q - u' - v) = om ψ u p + om ψ u q - om ψ u u' - om ψ u v := by unfold om; rw [hψk]; ring
    rw [hom]
    have d1 := hsmall u hu p hp'
    have d2 := hsmall u hu q hq
    have d3 := hsmall u hu u' hu'
    have d4 := hsmall u hu v hv
    have := nn_sub (om ψ u p + om ψ u q - om ψ u u') (om ψ u v)
    have := nn_sub (om ψ u p + om ψ u q) (om ψ u u')
    have := nn_add (om ψ u p) (om ψ u q)
    linarith
  -- the final set of frequencies
  obtain ⟨θ, hθ⟩ : ∃ θ : ZMod N, 2 * θ = 1 := by
    refine ⟨2⁻¹, mul_inv_cancel₀ ?_⟩
    intro h
    have h1 : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
    have h2 := (ZMod.natCast_eq_zero_iff 2 N).1 h1
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  obtain ⟨S4, hS4⟩ : ∃ S4, S4 = insert 1 (S ∪ S2 ∪ S.image fun s => s * θ) := ⟨_, rfl⟩
  have hS4c : S4.card ≤ pl d n := by
    have c1 : S4.card ≤ S.card + S2.card + S.card + 1 := by
      rw [hS4]
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
    calc _ ≤ pl a n + pl c2 n + pl a n + pl 1 n := by
          have := hS2.trans hc2pl
          have := le_pl (C := 1) hn
          omega
      _ ≤ pl (a + c2) n + pl a n + pl 1 n := by have := pl_add a c2 hn; omega
      _ ≤ pl (a + c2 + a) n + pl 1 n := Nat.add_le_add_right (pl_add _ _ hn) _
      _ ≤ _ := by rw [hdd]; exact pl_add _ _ hn
  have hsub1 : S ⊆ S4 := by rw [hS4]; exact (subset_union_left.trans subset_union_left).trans (subset_insert _ _)
  have hsub2 : S2 ⊆ S4 := by rw [hS4]; exact (subset_union_right.trans subset_union_left).trans (subset_insert _ _)
  have h1S : (1 : ZMod N) ∈ S4 := by rw [hS4]; exact mem_insert_self _ _
  have hhalf : ∀ {σ : ℝ} {x : ZMod N}, x ∈ bohr S4 σ → θ * x ∈ bohr S σ := fun {σ x} hx => mem_bohr.2 fun s hs => by
    rw [← mul_assoc]
    exact mem_bohr.1 hx _ (by rw [hS4]; exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs)))
  have hr2 : ex (r + k64) n ≤ ex r n / 64 := by
    refine (ex_mul _ _ hn).trans ?_
    have := mul_le_mul_of_nonneg_left e64 (hpos r).le
    linarith
  have hr0 := hpos r
  have hrρ : ex r n ≤ ρ / 64 := (hmono (by omega)).trans hr1
  have hrs : ex r n ≤ ex s n := hmono (by omega)
  have hrc : ex r n ≤ ex c2 n := hmono (by omega)
  obtain ⟨h₁, -, D', hD', hD'c, hD'cor⟩ := recentre hHne φ (S' := S4) (ρ' := ex (r + k64) n) (ψ := ψ)
    (fun h hh h' hh' hb => hφ h hh h' hh' (bohr_mono hsub1 (by linarith) hb)) hη
  have hD'γ : ex (a + g2) n * N ≤ D'.card := by
    refine le_of_mul_le_mul_left ?_ hN0
    calc _ ≤ N * (ex a n * ex g2 n * N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ex_mul _ _ hn) hN0.le) hN0.le
      _ = (ex a n * N) * (ex g2 n * N) := by ring
      _ ≤ H.card * (bohr S4 (ex (r + k64) n)).card := mul_le_mul hHc (hg2 n hn N S4 hS4c) (mul_pos (hpos _) hN0).le (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast hD'c
  have hD'ne : D'.Nonempty := card_pos.1 (by exact_mod_cast lt_of_lt_of_le (mul_pos (hpos _) hN0) hD'γ)
  have hD'' : ∀ h ∈ D', h ∈ bohr S4 (ex r n) := fun h hh => bohr_mono subset_rfl (by linarith) (hD' hh)
  obtain ⟨R, hR⟩ : ∃ R, R = ex (r + e + k64) n := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact hpos _
  have hRr : R ≤ ex r n := by rw [hR]; exact hmono (by omega)
  obtain ⟨y, ξ, hyξ⟩ := quad_corr (hf1 h₁) (fun x => hf (x + h₁)) (S := S) (S' := S4) (ρ := ρ) (ρ' := R) (η := ex 1 n) (τ := ex t n) hR0 hψ hθ hD'ne
    (fun h hh => ⟨bohr_mono hsub1 (by linarith) (hD'' h hh), bohr_mono subset_rfl (by linarith) (hhalf (hD'' h hh))⟩)
    (bohr_mono hsub1 (by linarith)) hρ0.le
    (fun h hh k hk => hsmall2 _ (bohr_mono subset_rfl hrs (hhalf (hD'' h hh))) k (bohr_mono hsub2 (hRr.trans hrc) hk))
    (fun h hh => by simpa only [add_right_comm _ h h₁] using hD'cor h hh)
  -- the linear form of the frequency map
  have hχ : LocHom S4 (ex r n) fun k => θ * ψ k := fun x hx y hy hxy => by
    dsimp only
    rw [hψ x (bohr_mono hsub1 (by linarith) hx) y (bohr_mono hsub1 (by linarith) hy) (bohr_mono hsub1 (by linarith) hxy), mul_add]
  obtain ⟨β, hβ⟩ := linearise (ψ := fun k => θ * ψ k) h1S hr0.le hχ
  have hzR : ex z n ≤ R := by rw [hR]; exact hmono (by omega)
  refine ⟨S4, R, fun k => θ * ψ k, β, y, ξ + φ h₁, hS4c.trans (pl_mono (by omega) hn le_rfl), hzR, ?_, fun k hk => ?_, ?_⟩
  · have := ex_le_one a n
    rw [← hρd] at this
    linarith
  · refine hβ R hR0.le ?_ k hk
    have h1 := he n hn S4.card hS4c
    have h2 : R ≤ ex r n * ex e n := by rw [hR]; exact (hmono (by omega)).trans (ex_mul _ _ hn)
    calc _ ≤ (S4.card : ℝ) * (dC S4.card * (S4.card * (ex r n * ex e n))) := by gcongr
      _ = ex r n * (S4.card * (dC S4.card * (S4.card * ex e n))) := by ring
      _ ≤ ex r n * 1 := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = _ := mul_one _
  · have hsumeq : ‖∑ k, (wt S4 R k : ℂ) * (f (y + k) * ee (-(φ h₁ * (y + k)))) * ee (θ * ψ k * k - ξ * k)‖ =
        ‖∑ k, (wt S4 R k : ℂ) * f (y + k) * ee (θ * ψ k * k - (ξ + φ h₁) * k)‖ := by
      have : ∑ k, (wt S4 R k : ℂ) * (f (y + k) * ee (-(φ h₁ * (y + k)))) * ee (θ * ψ k * k - ξ * k) =
          ee (-(φ h₁ * y)) * ∑ k, (wt S4 R k : ℂ) * f (y + k) * ee (θ * ψ k * k - (ξ + φ h₁) * k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have : ee (-(φ h₁ * (y + k))) * ee (θ * ψ k * k - ξ * k) = ee (-(φ h₁ * y)) * ee (θ * ψ k * k - (ξ + φ h₁) * k) := by
          rw [← ee_add, ← ee_add]; congr 1; ring
        linear_combination ((wt S4 R k : ℂ) * f (y + k)) * this
      rw [this, norm_mul, ee_norm, one_mul]
    rw [hsumeq] at hyξ
    refine le_of_mul_le_mul_left ?_ hN0
    refine le_trans ?_ hyξ
    have q1 : ex (1 + k14) n ≤ ex 1 n - 7 * ex t n := by
      have h1 : ex t n ≤ ex 1 n * (1 / 14) := by
        rw [htd]; exact (ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_left e14 (hpos 1).le)
      rw [← htd]
      linarith [hpos 1]
    have q2 : ex (d + g3) n * N ≤ ∑ k, wt S4 R k := by
      have h1 : ex (r + e + k64 + k64) n ≤ R / 2 := by
        rw [hR]
        refine (ex_mul _ _ hn).trans ?_
        have := mul_le_mul_of_nonneg_left e64 (hpos (r + e + k64)).le
        linarith [hpos (r + e + k64)]
      calc _ ≤ ex d n * (ex g3 n * N) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ex_mul _ _ hn) hN0.le
        _ ≤ (1 / 2) ^ S4.card * (bohr S4 (ex (r + e + k64 + k64) n)).card :=
            mul_le_mul (half_pow hS4c) (hg3 n hn N S4 hS4c) (mul_pos (hpos _) hN0).le (by positivity)
        _ = ∑ _k ∈ bohr S4 (ex (r + e + k64 + k64) n), (1 / 2 : ℝ) ^ S4.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ bohr S4 (ex (r + e + k64 + k64) n), wt S4 R k := sum_le_sum fun k hk => wt_big hR0 (bohr_mono subset_rfl h1 hk)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => wt_nonneg _ _ _
    calc N * (ex z n * N) ≤ N * (ex (1 + k14) n * ex (d + g3) n * ex (a + g2) n * N) := by
          have : ex z n ≤ ex (1 + k14) n * ex (d + g3) n * ex (a + g2) n := by
            refine (hmono (C := 1 + k14 + (d + g3) + (a + g2)) (by omega)).trans ?_
            exact (ex_mul _ _ hn).trans (mul_le_mul_of_nonneg_right (ex_mul _ _ hn) (hpos _).le)
          gcongr
      _ = ex (1 + k14) n * (ex (d + g3) n * N) * (ex (a + g2) n * N) := by ring
      _ ≤ (ex 1 n - 7 * ex t n) * (∑ k, wt S4 R k) * D'.card := by
          have h1 := (hpos (1 + k14)).le
          have h2 := (mul_pos (hpos (d + g3)) hN0).le
          exact mul_le_mul (mul_le_mul q1 q2 h2 (h1.trans q1)) hD'γ (mul_pos (hpos _) hN0).le (mul_nonneg (h1.trans q1) (h2.trans q2))

end TrilinearHilbert.InverseU3
