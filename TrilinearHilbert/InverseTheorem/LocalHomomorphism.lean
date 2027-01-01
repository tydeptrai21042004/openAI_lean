/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.InverseTheorem.Bogolyubov
import TrilinearHilbert.Section09.Lemma9_1_Counting

/-!
# Theorem 4.7, step 2: from additive quadruples to a homomorphism on a Bohr set

## Contents

1. The Balog–Szemerédi–Gowers theorem
2. From a small difference set to a Freiman homomorphism
3. A homomorphism on a Bohr set
-/

/-!
# Theorem 4.7: the Balog–Szemerédi–Gowers theorem

* `rep A d` — the number of representations of `d` as a difference of two points of `A`.
* **`bsg`** — a set with many additive quadruples has a large part with a small difference set.  The paths of length four come from `dense_colored_paths`,
  the graph lemma which the paper uses for Lemma 9.1.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators Pointwise

variable {H : Type} [AddCommGroup H] [DecidableEq H]

/-- The number of representations of `d` as a difference of two points of `A`. -/
def rep (A : Finset H) (d : H) : ℕ := ((A ×ˢ A).filter fun p => p.1 - p.2 = d).card

theorem rep_le (A : Finset H) (d : H) : rep A d ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) fun p hp q hq h => ?_
  have h1 := (mem_filter.1 hp).2
  have h2 := (mem_filter.1 hq).2
  refine Prod.ext h ?_
  have : p.1 - p.2 = q.1 - q.2 := h1.trans h2.symm
  rw [show p.1 = q.1 from h] at this
  exact sub_right_injective this

/-- **The Balog–Szemerédi–Gowers theorem**: a set with many additive quadruples has a large part with a small difference set. -/
theorem bsg {A : Finset H} {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (hA : (A.card : ℝ) ≤ M)
    (hE : c * M ^ 3 ≤ ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ)) :
    ∃ B ⊆ A, c / 10 * M ≤ B.card ∧ ((B - B).card : ℝ) ≤ 2 ^ 34 / c ^ 9 * M := by
  classical
  obtain ⟨η, hη⟩ : ∃ η, η = c / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨P, hP⟩ : ∃ P : Finset H, P = (A - A).filter fun d => η * M ≤ rep A d := ⟨_, rfl⟩
  have hPc : (P.card : ℝ) ≤ M / η := by
    have h1 : ∑ d ∈ P, (rep A d : ℝ) ≤ (A.card : ℝ) * A.card := by
      have : ∑ d ∈ P, rep A d ≤ (A ×ˢ A).card := by
        unfold rep
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun d _ => filter_subset _ _)
        · intro a _ b _ hab
          exact disjoint_filter.2 fun p _ h1 h2 => hab (h1.symm.trans h2)
      rw [card_product] at this
      exact_mod_cast this
    have h2 : (P.card : ℝ) * (η * M) ≤ ∑ d ∈ P, (rep A d : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun d hd => by rw [hP] at hd; exact (mem_filter.1 hd).2
    have h3 : (A.card : ℝ) * A.card ≤ M * M := mul_le_mul hA hA (Nat.cast_nonneg _) hM.le
    rw [le_div_iff₀ hη0]
    refine le_of_mul_le_mul_right ?_ hM
    linarith
  -- the popular difference graph
  obtain ⟨R, hR⟩ : ∃ R : BipartiteProperColoring A A H, R = ⟨fun u v => u.1 - v.1 ∈ P, fun u v => u.1 - v.1,
    fun u v w _ _ h => Subtype.ext (sub_right_injective h), fun v u w _ _ h => Subtype.ext (sub_left_injective h)⟩ := ⟨_, rfl⟩
  have hU : (Fintype.card A : ℝ) ≤ M := by rwa [Fintype.card_coe]
  have hedge : η * M ^ 2 ≤ ∑ v, sparseNeighborhoodDegree (graphMatrix R) v := by
    have h1 : ∑ v, sparseNeighborhoodDegree (graphMatrix R) v = ∑ p ∈ A ×ˢ A, if p.1 - p.2 ∈ P then (1 : ℝ) else 0 := by
      unfold sparseNeighborhoodDegree graphMatrix
      rw [sum_comm, sum_product, ← sum_coe_sort A]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_coe_sort A]
      refine sum_congr rfl fun v _ => ?_
      rw [hR]
      dsimp only
      congr
    have h2 : ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ) ≤ ∑ p ∈ A ×ˢ A, (M * (if p.1 - p.2 ∈ P then (1 : ℝ) else 0) + η * M) :=
      sum_le_sum fun p hp => by
        split_ifs with h
        · have : (rep A (p.1 - p.2) : ℝ) ≤ A.card := by exact_mod_cast rep_le _ _
          nlinarith
        · have h' : ¬ η * M ≤ rep A (p.1 - p.2) := fun h' => h (by
            rw [hP]; exact mem_filter.2 ⟨sub_mem_sub (mem_product.1 hp).1 (mem_product.1 hp).2, h'⟩)
          linarith [not_le.1 h']
    rw [sum_add_distrib, ← mul_sum, ← h1, sum_const, card_product, nsmul_eq_mul] at h2
    have h3 : (A.card : ℝ) * A.card ≤ M * M := mul_le_mul hA hA (Nat.cast_nonneg _) hM.le
    push_cast at h2
    have h4 : (A.card : ℝ) * A.card * (η * M) ≤ M * M * (η * M) := mul_le_mul_of_nonneg_right h3 (by positivity)
    refine le_of_mul_le_mul_left ?_ hM
    have h5 : c * M ^ 3 = 2 * η * M ^ 3 := by rw [hη]; ring
    nlinarith
  obtain ⟨B, hB, hpath⟩ := dense_colored_paths R M η hM hη0 hU (by linarith) hedge
  refine ⟨B.map ⟨Subtype.val, Subtype.val_injective⟩, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · rw [card_map]
    calc _ = η * M / 5 := by rw [hη]; ring
      _ ≤ _ := hB
  · obtain ⟨κ, hκ⟩ : ∃ κ, κ = η ^ 5 * M ^ 3 / (8 * 1600 ^ 2) := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    obtain ⟨D, hD⟩ : ∃ D, D = B.map ⟨Subtype.val, Subtype.val_injective⟩ - B.map ⟨Subtype.val, Subtype.val_injective⟩ := ⟨_, rfl⟩
    rw [← hD]
    -- each difference has many popular colour sequences
    have h1 : ∀ d ∈ D, κ ≤ (((P ×ˢ P ×ˢ P ×ˢ P).filter fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d).card : ℝ) := fun d hd => by
      rw [hD] at hd
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.1 hd
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      rw [hκ]
      refine (hpath u hu w hw).trans (Nat.cast_le.2 (card_le_card fun q hq => ?_))
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨-, e1, e2, e3, e4⟩ := mem_filter.1 hp
      rw [hR] at e1 e2 e3 e4 ⊢
      refine mem_filter.2 ⟨mem_product.2 ⟨e1, mem_product.2 ⟨e2, mem_product.2 ⟨e3, e4⟩⟩⟩, ?_⟩
      show u.1 - p.2.1.1 - (p.1.1 - p.2.1.1) + (p.1.1 - p.2.2.1) - (w.1 - p.2.2.1) = u.1 - w.1
      abel
    have h2 : (D.card : ℝ) * κ ≤ (P.card : ℝ) ^ 4 := by
      have h3 : ∑ d ∈ D, ((P ×ˢ P ×ˢ P ×ˢ P).filter fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d).card ≤ (P ×ˢ P ×ˢ P ×ˢ P).card := by
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun d _ => filter_subset _ _)
        · intro a _ b _ hab
          exact disjoint_filter.2 fun p _ h1 h2 => hab (h1.symm.trans h2)
      calc _ = ∑ d ∈ D, κ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum h1
        _ ≤ (((P ×ˢ P ×ˢ P ×ˢ P).card : ℕ) : ℝ) := by exact_mod_cast h3
        _ = _ := by simp only [card_product]; push_cast; ring
    have h4 : (P.card : ℝ) ^ 4 ≤ (M / η) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc 4
    have h5 : (D.card : ℝ) ≤ (M / η) ^ 4 / κ := by rw [le_div_iff₀ hκ0]; linarith
    refine h5.trans (le_of_eq_of_le (b := 8 * 1600 ^ 2 * 512 / c ^ 9 * M) ?_ ?_)
    · rw [hκ, hη]; field_simp; norm_num
    · gcongr; norm_num

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: from a small difference set to a Freiman homomorphism

* `multipliers` — few dilations separate a finite set of nonzero residues from `0`.
* **`freiman_part`** — a graph with a small difference set has a large part on which it is a Freiman homomorphism of order six; by the Plünnecke–Ruzsa inequality.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators Pointwise

theorem sum_mem_nsmul' {H : Type} [AddCommGroup H] [DecidableEq H] (B : Finset H) (n : ℕ) (a : Fin n → H) (h : ∀ i, a i ∈ B) :
    ∑ i, a i ∈ n • B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, succ_nsmul]
    exact add_mem_add (ih _ fun i => h _) (h _)

variable {N : ℕ} [NeZero N]

theorem nn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) : nn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nn_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (nn_add _ _).trans (add_le_add le_rfl ih)

/-- At most half of the points of `ℤ/N` are `1/8`-close to `0`. -/
theorem small_half (hN : 3 ≤ N) : 2 * ((univ : Finset (ZMod N)).filter fun x => nn x ≤ 1 / 8).card ≤ N := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = (univ : Finset (ZMod N)).filter fun x => nn x ≤ 1 / 8 := ⟨_, rfl⟩
  rw [← hX]
  have hN0 : (0 : ℝ) < N := N_pos
  have hh : 1 / 4 < nn (((N / 2 : ℕ) : ZMod N)) := by
    rw [nn_eq, ZMod.valMinAbs_natCast_of_le_half le_rfl, Int.natAbs_natCast, lt_div_iff₀ hN0]
    have h : N ≤ 2 * (N / 2) + 1 := by omega
    have h' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hd : Disjoint X (X.image fun x => x + ((N / 2 : ℕ) : ZMod N)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    rw [hX, mem_filter] at hx hy
    have := nn_sub (y + ((N / 2 : ℕ) : ZMod N)) y
    rw [add_sub_cancel_left] at this
    linarith [hx.2, hy.2]
  have h1 := card_le_univ (X ∪ X.image fun x => x + ((N / 2 : ℕ) : ZMod N))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective _), ZMod.card] at h1
  omega

/-- Few multipliers push each point of a finite set away from `0`. -/
theorem multipliers (hp : N.Prime) (hN : 3 ≤ N) : ∀ (m : ℕ) (V : Finset (ZMod N)), (0 : ZMod N) ∉ V → V.card < 2 ^ m →
    ∃ T : Fin m → ZMod N, ∀ v ∈ V, ∃ i, 1 / 8 < nn (T i * v) := by
  classical
  haveI := Fact.mk hp
  intro m
  induction m with
  | zero => exact fun V _ h => ⟨Fin.elim0, fun v hv => absurd (card_pos.2 ⟨v, hv⟩) (by omega)⟩
  | succ m ih =>
    intro V h0 hV
    obtain ⟨t, ht⟩ : ∃ t : ZMod N, 2 * (V.filter fun v => nn (t * v) ≤ 1 / 8).card ≤ V.card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ t : ZMod N, (V.filter fun v => nn (t * v) ≤ 1 / 8).card = ∑ v ∈ V, ((univ : Finset (ZMod N)).filter fun t => nn (t * v) ≤ 1 / 8).card := by
        simp only [card_filter]
        exact sum_comm
      have h2 : ∀ v ∈ V, 2 * ((univ : Finset (ZMod N)).filter fun t => nn (t * v) ≤ 1 / 8).card ≤ N := fun v hv => by
        have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
        refine le_trans (Nat.mul_le_mul_left 2 ?_) (small_half hN)
        refine card_le_card_of_injOn (fun t => t * v) (fun t ht => ?_) fun a _ b _ h => mul_right_cancel₀ hv0 h
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩)
      have h3 : ∑ t : ZMod N, V.card < ∑ t : ZMod N, 2 * (V.filter fun v => nn (t * v) ≤ 1 / 8).card :=
        sum_lt_sum_of_nonempty univ_nonempty fun t _ => hcon t
      rw [← mul_sum, h1, mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul] at h3
      have h4 := sum_le_sum h2
      rw [sum_const, smul_eq_mul, mul_comm] at h4
      omega
    obtain ⟨T, hT⟩ := ih (V.filter fun v => nn (t * v) ≤ 1 / 8) (fun h => h0 (mem_filter.1 h).1) (by rw [pow_succ] at hV; omega)
    refine ⟨Fin.cons t T, fun v hv => ?_⟩
    by_cases h : nn (t * v) ≤ 1 / 8
    · obtain ⟨i, hi⟩ := hT v (mem_filter.2 ⟨hv, h⟩)
      exact ⟨i.succ, by rw [Fin.cons_succ]; exact hi⟩
    · exact ⟨0, by rw [Fin.cons_zero]; exact not_le.1 h⟩

/-- **A graph with a small difference set has a large part on which it is a Freiman homomorphism of order six.** -/
theorem freiman_part (hp : N.Prime) (hN : 3 ≤ N) {B : Finset (ZMod N × ZMod N)} (hB : B.Nonempty)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) {K : ℝ} (hK : ((B - B).card : ℝ) ≤ K * B.card) :
    ∃ D ⊆ B, (B.card : ℝ) ≤ (2 * K ^ 13) ^ 6 * D.card ∧
      ∀ a b : Fin 6 → ZMod N × ZMod N, (∀ i, a i ∈ D) → (∀ i, b i ∈ D) → ∑ i, (a i).1 = ∑ i, (b i).1 → ∑ i, (a i).2 = ∑ i, (b i).2 := by
  classical
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  obtain ⟨V, hV⟩ : ∃ V, V = (univ : Finset (ZMod N)).filter fun v => ((0 : ZMod N), v) ∈ 6 • B - 6 • B := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hB0
    linarith [Nat.cast_nonneg (α := ℝ) (B - B).card]
  have hVc : (V.card : ℝ) ≤ K ^ 13 := by
    have h1 : B.card * V.card ≤ (7 • B - 6 • B).card := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun x => x.1 + ((0 : ZMod N), x.2)) (fun x hx => ?_) fun x hx y hy h => ?_
      · obtain ⟨h1, h2⟩ := mem_product.1 hx
        rw [hV] at h2
        obtain ⟨u, hu, w, hw, h3⟩ := mem_sub.1 (mem_filter.1 h2).2
        refine mem_coe.2 (mem_sub.2 ⟨u + x.1, ?_, w, hw, ?_⟩)
        · rw [succ_nsmul]; exact add_mem_add hu h1
        · show u + x.1 - w = x.1 + (0, x.2)
          rw [← h3]; abel
      · have h1 : x.1.1 + 0 = y.1.1 + 0 := congrArg Prod.fst h
        rw [add_zero, add_zero] at h1
        have h2 := hinj _ (mem_product.1 hx).1 _ (mem_product.1 hy).1 h1
        have h3 : x.1.2 + x.2 = y.1.2 + y.2 := congrArg Prod.snd h
        rw [h2] at h3
        exact Prod.ext h2 (add_left_cancel h3)
    have h2 := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 7 6
    have h3 : ((7 • B - 6 • B).card : ℝ) ≤ ((B - B).card / B.card : ℝ) ^ (7 + 6) * B.card := by
      have h2' := (NNRat.cast_le (K := ℝ)).2 h2
      push_cast at h2'
      exact h2'
    have h4 : ((B - B).card / B.card : ℝ) ≤ K := by rwa [div_le_iff₀ hB0]
    have h5 : ((B - B).card / B.card : ℝ) ^ (7 + 6) ≤ K ^ 13 := pow_le_pow_left₀ (by positivity) h4 13
    have h6 : (B.card : ℝ) * V.card ≤ (7 • B - 6 • B).card := by exact_mod_cast h1
    refine le_of_mul_le_mul_left ?_ hB0
    calc _ ≤ _ := h6.trans h3
      _ ≤ K ^ 13 * B.card := mul_le_mul_of_nonneg_right h5 hB0.le
      _ = _ := mul_comm _ _
  have hV1 : V.Nonempty := by
    obtain ⟨p, hp⟩ := hB
    refine ⟨0, ?_⟩
    rw [hV]
    refine mem_filter.2 ⟨mem_univ _, mem_sub.2 ⟨∑ _i : Fin 6, p, sum_mem_nsmul' _ _ _ fun _ => hp, ∑ _i : Fin 6, p, sum_mem_nsmul' _ _ _ fun _ => hp, sub_self _⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 2 V.card + 1 := ⟨_, rfl⟩
  have hm1 : V.card < 2 ^ m := by rw [hm]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hm2 : 2 ^ m ≤ 2 * V.card := by
    rw [hm, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hV1.card_pos.ne')
  obtain ⟨T, hT⟩ := multipliers hp hN m (V.erase 0) (notMem_erase _ _) (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hm1)
  obtain ⟨κ, hκ⟩ := cell_exists (N := N) 64 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin 64, B.card ≤ 64 ^ m * (B.filter fun p => (fun i => κ (T i * p.2)) = c).card := by
    by_contra hcon
    push Not at hcon
    have h1 := card_eq_sum_card_fiberwise (s := B) (t := (univ : Finset (Fin m → Fin 64))) (f := fun p => fun i => κ (T i * p.2)) fun _ _ => mem_univ _
    have h2 : ∑ c : Fin m → Fin 64, 64 ^ m * (B.filter fun p => (fun i => κ (T i * p.2)) = c).card < ∑ c : Fin m → Fin 64, B.card :=
      sum_lt_sum_of_nonempty univ_nonempty fun c _ => hcon c
    rw [← mul_sum, ← h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at h2
    exact lt_irrefl _ h2
  refine ⟨B.filter fun p => (fun i => κ (T i * p.2)) = c, filter_subset _ _, ?_, ?_⟩
  · have h1 : (64 : ℕ) ^ m ≤ (2 * V.card) ^ 6 := by
      calc (64 : ℕ) ^ m = (2 ^ m) ^ 6 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ _ := Nat.pow_le_pow_left hm2 6
    have h2 : (B.card : ℝ) ≤ ((2 * V.card) ^ 6 * (B.filter fun p => (fun i => κ (T i * p.2)) = c).card : ℕ) := by
      exact_mod_cast hc.trans (Nat.mul_le_mul_right _ h1)
    refine h2.trans ?_
    push_cast
    gcongr
  · intro a b ha hb hab
    by_contra hne
    obtain ⟨w, hw⟩ : ∃ w, w = ∑ i, (a i).2 - ∑ i, (b i).2 := ⟨_, rfl⟩
    have hwV : w ∈ V.erase 0 := by
      refine mem_erase.2 ⟨by rw [hw]; exact sub_ne_zero.2 hne, ?_⟩
      rw [hV]
      refine mem_filter.2 ⟨mem_univ _, mem_sub.2 ⟨∑ i, a i, sum_mem_nsmul' _ _ _ fun i => (mem_filter.1 (ha i)).1, ∑ i, b i, sum_mem_nsmul' _ _ _ fun i => (mem_filter.1 (hb i)).1, ?_⟩⟩
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sub, Prod.fst_sum, Prod.fst_sum, hab, sub_self]
      · rw [Prod.snd_sub, Prod.snd_sum, Prod.snd_sum, hw]
    obtain ⟨i, hi⟩ := hT w hwV
    have h1 : T i * w = ∑ j, (T i * (a j).2 - T i * (b j).2) := by rw [hw, sum_sub_distrib, ← mul_sum, ← mul_sum, mul_sub]
    have h2 : nn (T i * w) ≤ ∑ _j : Fin 6, (1 / (64 : ℕ) : ℝ) := by
      rw [h1]
      refine (nn_sum _ _).trans (sum_le_sum fun j _ => hκ _ _ ?_)
      exact (congrFun (mem_filter.1 (ha j)).2 i).trans (congrFun (mem_filter.1 (hb j)).2 i).symm
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    norm_num at h2 hi
    linarith

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: a homomorphism on a Bohr set

* **`local_hom`** — a graph with many additive quadruples agrees, on a dense part, with a homomorphism defined on a Bohr set.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

/-- **From many additive quadruples to a homomorphism on a Bohr set.** -/
theorem local_hom : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ [NeZero N], N.Prime → 3 ≤ N → ∀ A : Finset (ZMod N × ZMod N),
    (∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p = q) → Real.exp (-n) * (N : ℝ) ^ 3 ≤ ∑ p ∈ A ×ˢ A, (rep A (p.1 - p.2) : ℝ) →
    ∃ D ⊆ A, ∃ S : Finset (ZMod N), ∃ ψ : ZMod N → ZMod N, ex C n * N ≤ D.card ∧ S.card ≤ pl C n ∧
      (∀ x ∈ bohr S (ex C n), ∀ y ∈ bohr S (ex C n), x + y ∈ bohr S (ex C n) → ψ (x + y) = ψ x + ψ y) ∧
      ∀ p ∈ D, ∀ q ∈ D, p.1 - q.1 ∈ bohr S (ex C n) → p.2 - q.2 = ψ (p.1 - q.1) := by
  classical
  obtain ⟨C, hC, hbog⟩ := bogolyubov
  refine ⟨C * 3720 ^ C + 3720 * C + 3720, by omega, fun n hn N _ hp hN A hinj hE => ?_⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = C * 3720 ^ C + 3720 * C + 3720 := ⟨_, rfl⟩
  rw [← hEd]
  have hN0 : (0 : ℝ) < N := N_pos
  have hAN : (A.card : ℝ) ≤ N := by
    have := card_le_card_of_injOn (s := A) (t := univ) Prod.fst (fun _ _ => mem_univ _) fun p hp q hq h => hinj p hp q hq h
    rw [card_univ, ZMod.card] at this
    exact_mod_cast this
  obtain ⟨B, hBA, hB1, hB2⟩ := bsg hN0 (Real.exp_pos _) hAN hE
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB1
  have hBne : B.Nonempty := card_pos.1 (by exact_mod_cast hBpos)
  have h10 : (10 : ℝ) ≤ Real.exp 3 := by
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : ((B - B).card : ℝ) ≤ Real.exp (47 * n) * B.card := by
    calc _ ≤ 2 ^ 34 / Real.exp (-n) ^ 9 * N := hB2
      _ = 2 ^ 34 * 10 * Real.exp (10 * n) * (Real.exp (-n) / 10 * N) := by
          have : Real.exp (10 * n) = (Real.exp (-n))⁻¹ ^ 10 := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [this]; field_simp
      _ ≤ Real.exp 1 ^ 34 * Real.exp 3 * Real.exp (10 * n) * B.card := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hBpos.le
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          push_cast
          linarith
  obtain ⟨D, hDB, hD1, hD2⟩ := freiman_part hp hN hBne (fun p hp q hq h => hinj p (hBA hp) q (hBA hq) h) hK
  have hDc : Real.exp (-((3720 * n : ℕ) : ℝ)) * N ≤ D.card := by
    have h1 : (2 * Real.exp (47 * n) ^ 13) ^ 6 ≤ Real.exp (3672 * n) := by
      calc _ ≤ (Real.exp 1 * Real.exp (47 * n) ^ 13) ^ 6 := by gcongr
        _ = Real.exp (6 + 3666 * n) := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-n) / 10 * N ≤ Real.exp (3672 * n) * D.card := hB1.trans (hD1.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)))
    have h4 : Real.exp (-(4 * n)) ≤ Real.exp (-n) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      calc _ ≤ Real.exp (-(4 * n)) * Real.exp (3 * n) := mul_le_mul_of_nonneg_left (h10.trans (Real.exp_le_exp.2 (by linarith))) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ Real.exp (-(3672 * n)) * (Real.exp (-(4 * n)) * N) := by
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN0.le
          push_cast; linarith
      _ ≤ Real.exp (-(3672 * n)) * (Real.exp (3672 * n) * D.card) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h4 hN0.le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hinjD : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q := fun p hp q hq h => hinj p (hBA (hDB hp)) q (hBA (hDB hq)) h
  obtain ⟨S, hS, hbo⟩ := hbog (pl 3720 n) (pl_pos (by norm_num) hn) N (D.image Prod.fst) (by
    rw [card_image_of_injOn fun p hp q hq h => hinjD p hp q hq h]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hN0.le) hDc
    exact_mod_cast mul_le_pl (by norm_num) hn)
  have hpl : pl C (pl 3720 n) ≤ pl E n := (pl_comp C 3720 hn).trans (pl_mono (by omega) hn le_rfl)
  have hbo' : ∀ y : ZMod N, ∃ p q r s : ZMod N × ZMod N, y ∈ bohr S (ex E n) → p ∈ D ∧ q ∈ D ∧ r ∈ D ∧ s ∈ D ∧ y = p.1 + q.1 - r.1 - s.1 := fun y => by
    by_cases hy : y ∈ bohr S (ex E n)
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := hbo y (bohr_mono subset_rfl (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hpl))) hy)
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hc
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hd
      exact ⟨p, q, r, s, fun _ => ⟨hp, hq, hr, hs, h⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hy⟩
  choose P Q R T hP using hbo'
  -- the homomorphism property for twelve points
  have h12 : ∀ a1 ∈ D, ∀ a2 ∈ D, ∀ a3 ∈ D, ∀ a4 ∈ D, ∀ a5 ∈ D, ∀ a6 ∈ D, ∀ b1 ∈ D, ∀ b2 ∈ D, ∀ b3 ∈ D, ∀ b4 ∈ D, ∀ b5 ∈ D, ∀ b6 ∈ D,
      a1.1 + a2.1 + a3.1 + a4.1 + a5.1 + a6.1 = b1.1 + b2.1 + b3.1 + b4.1 + b5.1 + b6.1 →
      a1.2 + a2.2 + a3.2 + a4.2 + a5.2 + a6.2 = b1.2 + b2.2 + b3.2 + b4.2 + b5.2 + b6.2 := by
    intro a1 ha1 a2 ha2 a3 ha3 a4 ha4 a5 ha5 a6 ha6 b1 hb1 b2 hb2 b3 hb3 b4 hb4 b5 hb5 b6 hb6 h
    have := hD2 ![a1, a2, a3, a4, a5, a6] ![b1, b2, b3, b4, b5, b6] (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_succ, ← add_assoc] using h)
    simpa [Fin.sum_univ_succ, ← add_assoc] using this
  refine ⟨D, hDB.trans hBA, S, fun y => (P y).2 + (Q y).2 - (R y).2 - (T y).2, ?_, hS.trans hpl, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hN0.le) hDc
    exact_mod_cast (mul_le_pl (by norm_num) hn).trans (pl_mono (C := 3720) (by omega) hn le_rfl)
  · intro x hx y hy hxy
    obtain ⟨p1, q1, r1, t1, e1⟩ := hP x hx
    obtain ⟨p2, q2, r2, t2, e2⟩ := hP y hy
    obtain ⟨p3, q3, r3, t3, e3⟩ := hP (x + y) hxy
    have := h12 _ p1 _ q1 _ p2 _ q2 _ r3 _ t3 _ r1 _ t1 _ r2 _ t2 _ p3 _ q3 (by linear_combination e3 - e1 - e2)
    linear_combination -this
  · intro p hp q hq h
    obtain ⟨p1, q1, r1, t1, e1⟩ := hP _ h
    have := h12 _ hp _ r1 _ t1 _ hp _ hp _ hp _ hq _ p1 _ q1 _ hp _ hp _ hp (by linear_combination e1)
    linear_combination this

end TrilinearHilbert.InverseU3
