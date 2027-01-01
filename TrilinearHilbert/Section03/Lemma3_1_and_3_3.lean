/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.FiniteTools

/-!
# Lemmas 3.1 and 3.3: packing, nested projections

## Contents

1. Generic dyadic groups
2. Normed dyadic prefix
3. Normed prefix products
4. Hilbert prefix energy
5. Projection products with a finite horizon
6. Lemma 3.1: scalar finite-generation packing
7. Lemma 3.4 (pp. 12–13): the coefficient errors of vector rows
8. Attempt tree packing
9. Lemma 3.1: packing
10. `L2` projection
11. Compression refit
12. Hilbert log bound
13. Lemma 3.3: statement
14. Lemma 3.3: submodules
15. Lemma 3.3: assembly
16. Refining cuts
17. Compression moments
18. Compression measure bridge
19. Compression energy split
20. Stopping energy
21. Stopping partition
22. Section 3.1 (pp. 6-7): spatial packing, and the remark after Lemma 3.1
-/

/-!
# Generic dyadic groups

Generic additive dyadic blocks, independent of coordinates.

## Main declarations

* Definitions: `genericDyadicGroupsGrouped`, `blockPairs`.
* Results: `grouped_sum`, `grouped_zero_of_absent`, `grouped_of_unique`, `block_pairs_sum`, `width_prefix`, `width_choice`.
-/

namespace TrilinearHilbert

def genericDyadicGroupsGrouped {X : Type*} [AddCommGroup X]
    (blocks : List (ℕ × X)) (label : ℕ) : X :=
  (blocks.map (fun p => if p.1 = label then p.2 else 0)).sum

/-- This general
statement is also useful outside the specific dyadic construction. -/
theorem grouped_sum {X : Type*} [AddCommGroup X]
    (labels : Finset ℕ) (blocks : List (ℕ × X))
    (hsupport : ∀ p ∈ blocks, p.1 ∈ labels) :
    (∑ w ∈ labels, genericDyadicGroupsGrouped blocks w) =
      (blocks.map Prod.snd).sum := by
  classical
  induction blocks with
  | nil => simp [genericDyadicGroupsGrouped]
  | cons p rest ih =>
      obtain ⟨w, F⟩ := p
      have hw : w ∈ labels := hsupport (w, F) (by simp)
      have hrest : ∀ q ∈ rest, q.1 ∈ labels := by
        intro q hq
        exact hsupport q (by simp [hq])
      have ih' := ih hrest
      simp only [genericDyadicGroupsGrouped, List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib]
      have hsingle :
          (∑ t ∈ labels, if w = t then F else (0 : X)) = F := by
        simp [hw]
      rw [hsingle]
      exact congrArg (fun z : X => F + z) ih'

theorem grouped_zero_of_absent {X : Type*} [AddCommGroup X]
    (pairs : List (ℕ × X)) (w : ℕ)
    (habsent : w ∉ pairs.map Prod.fst) :
    genericDyadicGroupsGrouped pairs w = 0 := by
  induction pairs with
  | nil => simp [genericDyadicGroupsGrouped]
  | cons p rest ih =>
      obtain ⟨v, F⟩ := p
      have hv : v ≠ w := by
        intro h
        apply habsent
        simp [h]
      have htail : w ∉ rest.map Prod.fst := by
        intro h
        apply habsent
        simp [h]
      simpa [genericDyadicGroupsGrouped, hv] using ih htail

theorem grouped_of_unique {X : Type*} [AddCommGroup X] :
    ∀ (pairs : List (ℕ × X)) (w : ℕ)
      (F : X),
      (w, F) ∈ pairs → (pairs.map Prod.fst).Nodup →
      genericDyadicGroupsGrouped pairs w = F := by
  intro pairs
  induction pairs with
  | nil =>
      intro w F hmem _
      simp at hmem
  | cons p ps ih =>
      intro w F hmem hnodup
      have hcons : (p.1 :: ps.map Prod.fst).Nodup := by
        simpa using hnodup
      obtain ⟨habsent, htailnodup⟩ := List.nodup_cons.mp hcons
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        have hz := grouped_zero_of_absent ps w habsent
        change (if w = w then F else 0) + genericDyadicGroupsGrouped ps w = F
        simp [hz]
      · have hneq : p.1 ≠ w := by
          intro heq
          apply habsent
          have hw : w ∈ ps.map Prod.fst := by
            exact List.mem_map.mpr ⟨(w, F), htail, rfl⟩
          simpa [heq] using hw
        change (if p.1 = w then p.2 else 0) +
          genericDyadicGroupsGrouped ps w = F
        simp [hneq, ih w F htail htailnodup]

/-- Block contributions are differences of cumulative vectors. -/
def blockPairs {X : Type*} [AddCommGroup X] (F : ℕ → X)
    (k start length : ℕ) : List (ℕ × X) :=
  (finiteDyadicPrefixBlocks k start length).map
    (fun b => (b.2, F (b.1 + b.2) - F b.1))

theorem block_pairs_sum {X : Type*} [AddCommGroup X] (F : ℕ → X)
    (k : ℕ) : ∀ s n : ℕ, n ≤ 2^k →
      ((blockPairs F k s n).map Prod.snd).sum = F (s+n) - F s := by
  induction k with
  | zero =>
    intro s n hn
    have h : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases h with h | h <;> subst n <;> simp [blockPairs, finiteDyadicPrefixBlocks]
  | succ k ih =>
    intro s n hn
    by_cases hf : n = 2^(k+1)
    · simp [blockPairs, finiteDyadicPrefixBlocks, hf]
    · by_cases hl : n ≤ 2^k
      · simpa [blockPairs, finiteDyadicPrefixBlocks, hf, hl] using ih s n hl
      · have hp : 2^(k+1) = 2^k + 2^k := by simp [pow_succ, mul_two]
        have ht : n - 2^k ≤ 2^k := by omega
        have he : s + 2^k + (n-2^k) = s+n := by omega
        have htail := ih (s+2^k) (n-2^k) ht
        change ((blockPairs F (k+1) s n).map Prod.snd).sum = _
        simp only [blockPairs, finiteDyadicPrefixBlocks, if_neg hf, if_neg hl,
          List.map_cons, List.sum_cons]
        change (F (s+2^k)-F s) + ((blockPairs F k (s+2^k) (n-2^k)).map Prod.snd).sum = _
        rw [htail, he]
        abel

theorem width_prefix {X : Type*} [AddCommGroup X] (F : ℕ → X)
    (k n : ℕ) (hn : n ≤ 2^k) :
    (∑ w ∈ finiteDyadicWidthSet k, genericDyadicGroupsGrouped (blockPairs F k 0 n) w) = F n - F 0 := by
  have hs : ∀ p ∈ blockPairs F k 0 n, p.1 ∈ finiteDyadicWidthSet k := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact finite_dyadic_width_mem_set k 0 n hn b hb
  rw [grouped_sum _ _ hs]
  simpa using block_pairs_sum F k 0 n hn

theorem width_choice {X : Type*} [AddCommGroup X] (F : ℕ → X)
    (k n w : ℕ) (hn : n ≤ 2^k) :
    ∃ a : Bool, ∃ j : Fin (2^k),
      genericDyadicGroupsGrouped (blockPairs F k 0 n) w =
        if a then F ((j.val+1)*w) - F (j.val*w) else 0 := by
  classical
  let bs := finiteDyadicPrefixBlocks k 0 n
  by_cases h : ∃ b : ℕ × ℕ, b ∈ bs ∧ b.2 = w
  · obtain ⟨b,hb,hw⟩ := h
    obtain ⟨j,hj⟩ := finite_dyadic_zero_base_blocks_aligned k n hn b hb
    have hj' : b.1 = j*b.2 := by simpa [Nat.mul_comm] using hj
    have hlt := finite_dyadic_aligned_block_index_lt k n hn b hb j hj'
    have hm : (b.2,F (b.1+b.2)-F b.1) ∈ blockPairs F k 0 n :=
      List.mem_map.mpr ⟨b,hb,rfl⟩
    have hd : ((blockPairs F k 0 n).map Prod.fst).Nodup := by
      simpa [blockPairs, List.map_map, Function.comp_def] using
        finite_dyadic_prefix_widths_nodup k 0 n hn
    refine ⟨true,⟨j,hlt⟩,?_⟩
    rw [← hw, grouped_of_unique _ _ _ hm hd]
    simp [hj', Nat.add_mul]
  · have hz : w ∉ (blockPairs F k 0 n).map Prod.fst := by
      intro hm
      have hm' : w ∈ bs.map Prod.snd := by
        simpa [bs, blockPairs, List.map_map, Function.comp_def] using hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm'
      exact h ⟨b,hb,he⟩
    refine ⟨false,⟨0,by positivity⟩,?_⟩
    simp [grouped_zero_of_absent _ _ hz]

end TrilinearHilbert

/-!
# Normed dyadic prefix

Dimension-free dyadic prefix bound. Only the Pythagorean
energy identity and contraction of a cumulative family are required. Rows may take values in different normed
spaces.

## Main declarations

* Results: `aligned_energy`, `masked_row_energy`, `normed_level_energy`, `normed_one_layer`.
-/

namespace TrilinearHilbert

/-- Cumulative projection energy telescopes for every aligned block grid. -/
theorem aligned_energy {X : Type*} [NormedAddCommGroup X]
    (F : ℕ → X) (hF : ∀ a b, a ≤ b →
      ‖F b - F a‖^2 = ‖F b‖^2 - ‖F a‖^2)
    (w count : ℕ) :
    (∑ j ∈ Finset.range count, ‖F ((j+1)*w) - F (j*w)‖^2) =
      ‖F (count*w)‖^2 - ‖F 0‖^2 := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, ih, hF _ _ (Nat.mul_le_mul_right w (Nat.le_succ count))]
    ring

/-- Group rows by their chosen block, allowing different row codomains
and an arbitrary common row-energy constant. -/
theorem masked_row_energy {X : Type*} [NormedAddCommGroup X]
    {R J : Type*} [Fintype R] [Fintype J]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (B : (r : R) → X → Y r) (C E : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ C * ‖x‖^2)
    (hzero : ∀ r, B r 0 = 0)
    (S : J → X) (j : R → J) (active : R → Bool)
    (hS : (∑ b, ‖S b‖^2) ≤ E) :
    (∑ r, ‖B r (if active r then S (j r) else 0)‖^2) ≤ C*E := by
  classical
  calc
    _ = ∑ r, ∑ b, if b = j r ∧ active r = true then ‖B r (S b)‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      cases h : active r <;> simp [h, hzero]
    _ = ∑ b, ∑ r, if b = j r ∧ active r = true then ‖B r (S b)‖^2 else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ b, ∑ r, ‖B r (S b)‖^2 := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro r _
      split_ifs <;> simp [sq_nonneg]
    _ ≤ ∑ b, C*‖S b‖^2 := Finset.sum_le_sum (fun b _ => hrow (S b))
    _ ≤ C*E := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hS hC

/-- Cauchy--Schwarz over levels in arbitrary normed row codomains. -/
theorem normed_level_energy {R L : Type*} [Fintype R] [Fintype L]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (A : (r : R) → L → Y r) (E : ℝ)
    (hA : ∀ l, (∑ r, ‖A r l‖^2) ≤ E) :
    (∑ r, ‖∑ l, A r l‖^2) ≤ (Fintype.card L : ℝ)^2*E := by
  classical
  calc
    _ ≤ ∑ r, (∑ l, ‖A r l‖)^2 := by
      apply Finset.sum_le_sum
      intro r _
      have h := norm_sum_le (Finset.univ : Finset L) (A r)
      have hn : 0 ≤ ‖∑ l, A r l‖ := norm_nonneg _
      have hs : 0 ≤ ∑ l, ‖A r l‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      exact pow_le_pow_left₀ hn h 2
    _ ≤ _ := finite_level_row_square_bound (fun l r => ‖A r l‖) E hA

/-- Prefix bound in a normed group with a cumulative energy law. No block selector or binary decomposition is a
premise. -/
theorem normed_one_layer {X : Type*} [NormedAddCommGroup X]
    {R : Type*} [Fintype R] {Y : R → Type*}
    [∀ r, NormedAddCommGroup (Y r)]
    (F : ℕ → X) (hzero : F 0 = 0)
    (hF : ∀ a b, a ≤ b → ‖F b-F a‖^2 = ‖F b‖^2-‖F a‖^2)
    (E C : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (htop : ∀ n, ‖F n‖^2 ≤ E)
    (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ C*‖x‖^2)
    (N : R → ℕ) (k : ℕ) (hN : ∀ r, N r ≤ 2^k) :
    (∑ r, ‖B r (F (N r))‖^2) ≤ (k+1 : ℝ)^2*(C*E) := by
  classical
  let W := {w : ℕ // w ∈ finiteDyadicWidthSet k}
  letI : Fintype W := inferInstanceAs (Fintype {w : ℕ // w ∈ finiteDyadicWidthSet k})
  let A : R → W → X := fun r w => genericDyadicGroupsGrouped (blockPairs F k 0 (N r)) w.val
  have hprefix (r : R) : (∑ w : W, A r w) = F (N r) := by
    have h := width_prefix F k (N r) (hN r)
    rw [hzero, sub_zero] at h
    exact (Finset.sum_attach (finiteDyadicWidthSet k)
      (fun w => genericDyadicGroupsGrouped (blockPairs F k 0 (N r)) w)).trans h
  have hlevel (w : W) : (∑ r, ‖B r (A r w)‖^2) ≤ C*E := by
    have hex (r : R) := width_choice F k (N r) w.val (hN r)
    choose active j hj using hex
    let S : Fin (2^k) → X := fun b => F ((b.val+1)*w.val) - F (b.val*w.val)
    have hS : (∑ b, ‖S b‖^2) ≤ E := by
      have h := aligned_energy F hF w.val (2^k)
      simp [hzero] at h
      have hh := htop ((2^k)*w.val)
      exact (Fin.sum_univ_eq_sum_range
        (fun j => ‖F ((j+1)*w.val) - F (j*w.val)‖^2) (2^k)).le.trans (h.le.trans hh)
    have hb := masked_row_energy (fun r x => B r x) C E hC hrow
      (fun r => map_zero (B r)) S j active hS
    change (∑ r, ‖B r (genericDyadicGroupsGrouped (blockPairs F k 0 (N r)) w.val)‖^2) ≤ C*E
    simp_rw [hj]
    exact hb
  have h := normed_level_energy (fun r w => B r (A r w)) (C*E) hlevel
  have heq (r : R) : (∑ w : W, B r (A r w)) = B r (F (N r)) := by
    rw [← map_sum, hprefix]
  simp_rw [heq] at h
  have hc : Fintype.card W ≤ k+1 := by
    exact (Fintype.card_coe (finiteDyadicWidthSet k)).le.trans
      (finite_dyadic_width_set_card_le k)
  have hc' : (Fintype.card W : ℝ) ≤ k+1 := by exact_mod_cast hc
  have hp : (Fintype.card W : ℝ)^2 ≤ (k+1 : ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) hc' 2
  exact h.trans (mul_le_mul_of_nonneg_right hp (mul_nonneg hC hE))

end TrilinearHilbert

/-!
# Normed prefix products

Dimension-free ordered products. The cumulative family begins at zero,
so its index n+1 is the paper's prefix n. The energy law is proved for
real inner product projections in HilbertPrefixEnergy.

## Main declarations

* Definitions: `prefixProduct`.
* Results: `normed_product_prefix`, `weighted_norm_add`, `increment_rows`, `normed_product_variation`.
-/

namespace TrilinearHilbert

variable {X : Type*} [NormedAddCommGroup X]

def prefixProduct (P : ℕ → ℕ → X →+ X) (n : ℕ) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | m+1 => (P m n).comp (prefixProduct P n m)

/-- Arbitrarily many layers and heterogeneous row codomains. No finite
coordinate representation or commutation across layers is required. -/
theorem normed_product_prefix {R : Type*} [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (P : ℕ → ℕ → X →+ X)
    (hz : ∀ i, P i 0 = 0)
    (henergy : ∀ i a b, a ≤ b → ∀ x,
      ‖P i b x-P i a x‖^2 = ‖P i b x‖^2-‖P i a x‖^2)
    (hcontract : ∀ i n x, ‖P i n x‖^2 ≤ ‖x‖^2)
    (N : R → ℕ) (k : ℕ) (hN : ∀ r, N r ≤ 2^k)
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ C*‖x‖^2) (x : X) :
    (∑ r, ‖B r (prefixProduct P (N r) m x)‖^2) ≤
      (k+1 : ℝ)^(2*m)*(C*‖x‖^2) := by
  induction m generalizing B C with
  | zero => simpa [prefixProduct] using hrow x
  | succ m ih =>
    let D : (r : R) → X →+ Y r := fun r => (B r).comp (P m (N r))
    let C' : ℝ := (k+1 : ℝ)^2*C
    have hC' : 0 ≤ C' := by dsimp [C']; positivity
    have hD (y : X) : (∑ r, ‖D r y‖^2) ≤ C'*‖y‖^2 := by
      have h := normed_one_layer (fun n => P m n y)
        (by simp [hz]) (fun a b hab => henergy m a b hab y)
        (‖y‖^2) C (sq_nonneg _) hC (fun n => hcontract m n y) B hrow N k hN
      simpa [D, C', mul_assoc] using h
    have h := ih C' hC' D hD
    have hp : 2*(m+1) = 2*m+2 := by omega
    rw [hp, pow_add]
    simpa [prefixProduct, D, C', mul_assoc] using h

/-- Weighted norm inequality, requiring only the triangle inequality. -/
theorem weighted_norm_add (a : ℝ) (ha : 0 ≤ a) (u v : X) :
    a*‖u+v‖^2 ≤ (a+1)*‖u‖^2+a*(a+1)*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (u+v)) (norm_add_le u v) 2
  calc
    _ ≤ a*(‖u‖+‖v‖)^2 := mul_le_mul_of_nonneg_left h ha
    _ ≤ _ := by nlinarith [sq_nonneg (‖u‖-a*‖v‖)]

/-- The single-family consecutive increment rows form a contraction. -/
theorem increment_rows (Q : ℕ → X →+ X)
    (henergy : ∀ a b, a ≤ b → ∀ x,
      ‖Q b x-Q a x‖^2 = ‖Q b x‖^2-‖Q a x‖^2)
    (hcontract : ∀ n x, ‖Q n x‖^2 ≤ ‖x‖^2)
    (T : ℕ) (x : X) :
    (∑ n : Fin T, ‖Q (n.val+2) x-Q (n.val+1) x‖^2) ≤ ‖x‖^2 := by
  have h := aligned_energy (fun n => Q (n+1) x)
    (fun a b hab => henergy (a+1) (b+1) (Nat.add_le_add_right hab 1) x) 1 T
  have he : (∑ n : Fin T, ‖Q (n.val+2) x-Q (n.val+1) x‖^2) =
      ‖Q (T+1) x‖^2-‖Q 1 x‖^2 := by
    have h' : (∑ n ∈ Finset.range T, ‖Q (n+2) x-Q (n+1) x‖^2) =
        ‖Q (T+1) x‖^2-‖Q 1 x‖^2 := by
      simpa [Nat.add_assoc] using h
    exact (Fin.sum_univ_eq_sum_range (fun n => ‖Q (n+2) x-Q (n+1) x‖^2) T).trans h'
  rw [he]
  linarith [hcontract (T+1) x, sq_nonneg ‖Q 1 x‖]

/-- Square variation for m+1 layers, with the exact exponent 2m. This is the paper's second estimate in the
cumulative convention. -/
theorem normed_product_variation
    (P : ℕ → ℕ → X →+ X) (hz : ∀ i, P i 0 = 0)
    (henergy : ∀ i a b, a ≤ b → ∀ x,
      ‖P i b x-P i a x‖^2 = ‖P i b x‖^2-‖P i a x‖^2)
    (hcontract : ∀ i n x, ‖P i n x‖^2 ≤ ‖x‖^2)
    (T k : ℕ) (hT : T+1 ≤ 2^k) (m : ℕ) (x : X) :
    (∑ n : Fin T, ‖prefixProduct P (n.val+2) (m+1) x -
      prefixProduct P (n.val+1) (m+1) x‖^2) ≤
      (m+1 : ℝ)^2*(k+1 : ℝ)^(2*m)*‖x‖^2 := by
  classical
  induction m with
  | zero =>
    simpa [prefixProduct] using
      increment_rows (P 0) (henergy 0) (hcontract 0) T x
  | succ m ih =>
    let a : ℝ := (m:ℝ)+1
    let L : ℝ := (k:ℝ)+1
    let E : ℝ := L^(2*(m+1))*‖x‖^2
    have ha : 0 < a := by dsimp [a]; positivity
    let D : Fin T → X →+ X := fun n => P (m+1) (n.val+2)-P (m+1) (n.val+1)
    let U : Fin T → X := fun n => P (m+1) (n.val+2)
      (prefixProduct P (n.val+2) (m+1) x-prefixProduct P (n.val+1) (m+1) x)
    let V : Fin T → X := fun n => D n (prefixProduct P (n.val+1) (m+1) x)
    have hd (y : X) : (∑ n, ‖D n y‖^2) ≤ (1:ℝ)*‖y‖^2 := by
      simpa [D] using increment_rows (P (m+1)) (henergy (m+1)) (hcontract (m+1)) T y
    have hV : (∑ n, ‖V n‖^2) ≤ E := by
      have h := normed_product_prefix P hz henergy hcontract
        (fun n : Fin T => n.val+1) k (fun n => by have := n.isLt; omega)
        (m+1) 1 (by norm_num) D hd x
      simpa [V,E,L] using h
    have hp : L^(2*m) ≤ L^(2*(m+1)) := by
      have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hL2 : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
      have he : 2*(m+1) = 2*m+2 := by omega
      rw [he,pow_add]
      simpa using mul_le_mul_of_nonneg_left hL2 (pow_nonneg (by linarith) (2*m))
    have hU : (∑ n, ‖U n‖^2) ≤ a^2*E := by
      calc
        _ ≤ ∑ n : Fin T, ‖prefixProduct P (n.val+2) (m+1) x -
            prefixProduct P (n.val+1) (m+1) x‖^2 :=
          Finset.sum_le_sum (fun n _ => hcontract (m+1) (n.val+2) _)
        _ ≤ a^2*L^(2*m)*‖x‖^2 := by simpa [a,L] using ih
        _ ≤ a^2*E := by
          simpa [E,mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp (sq_nonneg a)) (sq_nonneg ‖x‖)
    have he (n : Fin T) : prefixProduct P (n.val+2) (m+2) x -
      prefixProduct P (n.val+1) (m+2) x = U n+V n := by
      simp only [prefixProduct, AddMonoidHom.comp_apply,U,V,D,AddMonoidHom.sub_apply,map_sub]
      abel
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T)))
      (fun n _ => weighted_norm_add a ha.le (U n) (V n))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hb : a*(∑ n, ‖U n+V n‖^2) ≤ a*((a+1)^2*E) := by
      calc
        _ ≤ (a+1)*(∑ n, ‖U n‖^2)+a*(a+1)*(∑ n, ‖V n‖^2) := hs
        _ ≤ (a+1)*(a^2*E)+a*(a+1)*E :=
          add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
            (mul_le_mul_of_nonneg_left hV (by positivity))
        _ = _ := by ring
    have hf := le_of_mul_le_mul_left hb ha
    simp_rw [he]
    convert hf using 1 <;> simp [a,E,L,Nat.cast_add,Nat.cast_one] <;> ring

end TrilinearHilbert

/-!
# Hilbert prefix energy

Real Hilbert-space specialization of the dimension-free prefix machinery.

## Main declarations

* Results: `real_projection_energy`, `real_projection_contract`, `real_hilbert_prefix`, `real_hilbert_variation`.
-/

namespace TrilinearHilbert

open scoped InnerProductSpace RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The exact Pythagorean energy law follows from self-adjointness,
idempotence and nesting. No coordinate model or finite dimension is used. -/
theorem real_projection_energy (Q : ℕ → X →+ X)
    (hsym : ∀ n u v, ⟪Q n u,v⟫_ℝ = ⟪u,Q n v⟫_ℝ)
    (hid : ∀ n x, Q n (Q n x) = Q n x)
    (hnest : ∀ a b, a ≤ b → ∀ x, Q a (Q b x) = Q a x)
    (a b : ℕ) (hab : a ≤ b) (x : X) :
    ‖Q b x-Q a x‖^2 = ‖Q b x‖^2-‖Q a x‖^2 := by
  have hself : ⟪Q a x,Q a x⟫_ℝ = ⟪x,Q a x⟫_ℝ := by
    rw [hsym a x (Q a x), hid a x]
  have hcross : ⟪Q a x,Q b x⟫_ℝ = ‖Q a x‖^2 := by
    rw [hsym a x (Q b x), hnest a b hab x, ← hself, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, real_inner_comm (Q a x) (Q b x), hcross]
  ring

/-- Orthogonal projections are contractions, directly from Pythagoras. -/
theorem real_projection_contract (Q : X →+ X)
    (hsym : ∀ u v, ⟪Q u,v⟫_ℝ = ⟪u,Q v⟫_ℝ)
    (hid : ∀ x, Q (Q x) = Q x) (x : X) : ‖Q x‖^2 ≤ ‖x‖^2 := by
  have hcross : ⟪x,Q x⟫_ℝ = ‖Q x‖^2 := by
    calc
      _ = ⟪x,Q (Q x)⟫_ℝ := by rw [hid]
      _ = ⟪Q x,Q x⟫_ℝ := (hsym x (Q x)).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have h := norm_sub_sq_real x (Q x)
  rw [hcross] at h
  nlinarith [sq_nonneg ‖x-Q x‖]

/-- Real Hilbert prefix inequality for arbitrary products, given a
zero-augmented nested family. -/
theorem real_hilbert_prefix {R : Type*} [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (P : ℕ → ℕ → X →+ X) (hz : ∀ i, P i 0 = 0)
    (hsym : ∀ i n u v, ⟪P i n u,v⟫_ℝ = ⟪u,P i n v⟫_ℝ)
    (hid : ∀ i n x, P i n (P i n x) = P i n x)
    (hnest : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x)
    (N : R → ℕ) (k : ℕ) (hN : ∀ r, N r ≤ 2^k) (m : ℕ)
    (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    (∑ r, ‖B r (prefixProduct P (N r) m x)‖^2) ≤
      (k+1 : ℝ)^(2*m)*‖x‖^2 := by
  have h := normed_product_prefix P hz
    (fun i => real_projection_energy (P i) (hsym i) (hid i) (hnest i))
    (fun i n => real_projection_contract (P i n) (hsym i n) (hid i n))
    N k hN m 1 (by norm_num) B (by simpa using hrow) x
  simpa using h

/-- Real Hilbert-space square variation with the same paper constant. -/
theorem real_hilbert_variation
    (P : ℕ → ℕ → X →+ X) (hz : ∀ i, P i 0 = 0)
    (hsym : ∀ i n u v, ⟪P i n u,v⟫_ℝ = ⟪u,P i n v⟫_ℝ)
    (hid : ∀ i n x, P i n (P i n x) = P i n x)
    (hnest : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x)
    (T k : ℕ) (hT : T+1 ≤ 2^k) (m : ℕ) (x : X) :
    (∑ n : Fin T, ‖prefixProduct P (n.val+2) (m+1) x -
      prefixProduct P (n.val+1) (m+1) x‖^2) ≤
      (m+1 : ℝ)^2*(k+1 : ℝ)^(2*m)*‖x‖^2 :=
  normed_product_variation P hz
    (fun i => real_projection_energy (P i) (hsym i) (hid i) (hnest i))
    (fun i n => real_projection_contract (P i n) (hsym i n) (hid i n)) T k hT m x

end TrilinearHilbert

/-!
# Projection products with a finite horizon

Exact finite-horizon bridge: append a zero before the paper's P₀,
and repeat P_T beyond T.

## Main declarations

* Definitions: `horizonHilbertClamp`, `horizonHilbertAugment`, `finiteProduct`.
* Results: `augment_sym`, `augment_idem`, `augment_nested`, `augmented_product_eq`, `finite_horizon_prefix`, `finite_horizon_variation`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped InnerProductSpace RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Finite index obtained by clamping to the final generation. -/
def horizonHilbertClamp (T n : ℕ) : Fin (T+1) := ⟨min n T, by have := Nat.min_le_right n T; omega⟩

def horizonHilbertAugment {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X) (i : ℕ) : ℕ → X →+ X
  | 0 => 0
  | n+1 => P i (horizonHilbertClamp T n)

theorem clamp_original {T : ℕ} (n : Fin (T+1)) : horizonHilbertClamp T n.val = n := by
  apply Fin.ext
  have h : n.val ≤ T := by have := n.isLt; omega
  simp [horizonHilbertClamp, Nat.min_eq_left h]

theorem augment_sym {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, ⟪P i n u,v⟫_ℝ = ⟪u,P i n v⟫_ℝ) :
    ∀ i n u v, ⟪horizonHilbertAugment P i n u,v⟫_ℝ = ⟪u,horizonHilbertAugment P i n v⟫_ℝ := by
  intro i n u v
  cases n with
  | zero => simp [horizonHilbertAugment]
  | succ n => exact hs i (horizonHilbertClamp T n) u v

theorem augment_idem {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X)
    (hi : ∀ i n x, P i n (P i n x) = P i n x) :
    ∀ i n x, horizonHilbertAugment P i n (horizonHilbertAugment P i n x) = horizonHilbertAugment P i n x := by
  intro i n x
  cases n with
  | zero => simp [horizonHilbertAugment]
  | succ n => exact hi i (horizonHilbertClamp T n) x

theorem augment_nested {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x) :
    ∀ i a b, a ≤ b → ∀ x, horizonHilbertAugment P i a (horizonHilbertAugment P i b x) = horizonHilbertAugment P i a x := by
  intro i a b hab x
  cases a with
  | zero => simp [horizonHilbertAugment]
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have h : horizonHilbertClamp T a ≤ horizonHilbertClamp T b := by
        change min a T ≤ min b T
        exact min_le_min (by omega) le_rfl
      exact hn i _ _ h x

/-- Ordered finite family, with index n exactly as in the paper. -/
def finiteProduct {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X) (n : Fin (T+1)) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | m+1 => (P m n).comp (finiteProduct P n m)

theorem augmented_product_eq {T : ℕ} (P : ℕ → Fin (T+1) → X →+ X)
    (n : Fin (T+1)) (m : ℕ) :
    prefixProduct (horizonHilbertAugment P) (n.val+1) m = finiteProduct P n m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [prefixProduct,finiteProduct,horizonHilbertAugment,clamp_original,ih]

/-- Lemma 3.3 first estimate, finite horizon and arbitrary real Hilbert
space, in squared form. k can be any binary envelope exponent. -/
theorem finite_horizon_prefix {T k m : ℕ} (hT : T+1 ≤ 2^k)
    {R : Type*} [Fintype R] {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, ⟪P i n u,v⟫_ℝ = ⟪u,P i n v⟫_ℝ)
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x)
    (N : R → Fin (T+1)) (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2) ≤
      (k+1 : ℝ)^(2*m)*‖x‖^2 := by
  have h := real_hilbert_prefix (horizonHilbertAugment P) (fun _ => rfl)
    (augment_sym P hs) (augment_idem P hi) (augment_nested P hn)
    (fun r => (N r).val+1) k (fun r => by have := (N r).isLt; omega) m B hrow x
  simpa only [augmented_product_eq] using h

/-- The square-variation estimate, finite horizon and nonempty product. -/
theorem finite_horizon_variation {T k m : ℕ} (hT : T+1 ≤ 2^k)
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, ⟪P i n u,v⟫_ℝ = ⟪u,P i n v⟫_ℝ)
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x) (x : X) :
    (∑ n : Fin T, ‖finiteProduct P n.succ (m+1) x -
      finiteProduct P n.castSucc (m+1) x‖^2) ≤
      (m+1 : ℝ)^2*(k+1 : ℝ)^(2*m)*‖x‖^2 := by
  have h := real_hilbert_variation (horizonHilbertAugment P) (fun _ => rfl)
    (augment_sym P hs) (augment_idem P hi) (augment_nested P hn) T k hT m x
  have he (n : Fin T) : prefixProduct (horizonHilbertAugment P) (n.val+2) (m+1) =
      finiteProduct P n.succ (m+1) := by
    simpa [Nat.add_assoc] using augmented_product_eq P n.succ (m+1)
  have he' (n : Fin T) : prefixProduct (horizonHilbertAugment P) (n.val+1) (m+1) =
      finiteProduct P n.castSucc (m+1) := by
    simpa using augmented_product_eq P n.castSucc (m+1)
  simpa only [he,he'] using h

end TrilinearHilbert

/-!
# Lemma 3.1: scalar finite-generation packing

This formalizes the complete *scalar consequence* of a one-step
root-mass contraction.

## Main declarations

* Results: `geometric_sum_uniform`, `packing_of_contracted_generations`, `cost_of_packed_generations`.
-/

namespace TrilinearHilbert

theorem geometric_sum_uniform (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, ρ ^ n) ≤ 1 / (1-ρ) := by
  have hpos : 0 < 1-ρ := by linarith
  have hgeom : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ρ ^ k) * (1-ρ) = 1-ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith [ih]
  apply (le_div_iff₀ hpos).2
  have hpow : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  nlinarith [hgeom N]

/-- The generation-by-generation packing estimate with a uniform
bound independent of the number of generations. -/
theorem packing_of_contracted_generations
    (mass : ℕ → ℝ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hroot : 0 ≤ mass 0)
    (hstep : ∀ n, mass (n+1) ≤ ρ*mass n)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, mass n) ≤ mass 0 / (1-ρ) := by
  have hpoint := decay_of_contraction mass ρ hρ0 hstep
  calc
    (∑ n ∈ Finset.range N, mass n)
        ≤ ∑ n ∈ Finset.range N, ρ ^ n * mass 0 := by
            apply Finset.sum_le_sum
            intro n _
            exact hpoint n
    _ = (∑ n ∈ Finset.range N, ρ ^ n) * mass 0 := by
            rw [Finset.sum_mul]
    _ ≤ (1/(1-ρ)) * mass 0 :=
            mul_le_mul_of_nonneg_right
              (geometric_sum_uniform ρ hρ0 hρ1 N) hroot
    _ = mass 0 / (1-ρ) := by ring

/-- If the cost of a generation is at most `A` times its mass,
the total cost is bounded by `A` times the root packing constant. -/
theorem cost_of_packed_generations
    (mass cost : ℕ → ℝ) (A ρ : ℝ)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hroot : 0 ≤ mass 0)
    (hstep : ∀ n, mass (n+1) ≤ ρ*mass n)
    (hcost : ∀ n, cost n ≤ A*mass n)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, cost n) ≤ A*mass 0/(1-ρ) := by
  calc
    (∑ n ∈ Finset.range N, cost n)
        ≤ (∑ n ∈ Finset.range N, A*mass n) := by
          apply Finset.sum_le_sum
          intro n _
          exact hcost n
    _ = A*(∑ n ∈ Finset.range N, mass n) := by
          rw [Finset.mul_sum]
    _ ≤ A*(mass 0 / (1-ρ)) :=
          mul_le_mul_of_nonneg_left
            (packing_of_contracted_generations mass ρ hρ0 hρ1 hroot hstep N) hA
    _ = A*mass 0/(1-ρ) := by ring

end TrilinearHilbert

/-!
# Lemma 3.4 (pp. 12–13): the coefficient errors of vector rows

The coefficient error of a row, and the sum of the two packed budgets.

## Main declarations

* Results: `complex_vector_cs`, `complex_row_error`, `attempt_compression`, `integrated_column_budget`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Finite Cauchy–Schwarz for a sum of complex multiples of vectors. -/
theorem complex_vector_cs {V Y : Type*} [Fintype V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (c : V → ℂ) (v : V → Y) :
    ‖∑ i, c i • v i‖^2 ≤ (∑ i, ‖c i‖^2)*(∑ i, ‖v i‖^2) := by
  classical
  have h : ‖∑ i, c i • v i‖ ≤ ∑ i, ‖c i‖*‖v i‖ := by
    simpa only [norm_smul] using (norm_sum_le (Finset.univ : Finset V) (fun i => c i • v i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (finite_row_cauchy_schwarz (fun i => ‖c i‖) (fun i => ‖v i‖))

/-- The paper's error rows have heterogeneous Hilbert (or normed) codomains. Linearity identifies the error with
the sum of the individually tested
columns. -/
theorem complex_row_error {R V X : Type*} [Fintype R] [Fintype V]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (B : (r : R) → X →L[ℂ] Y r) (φ : V → X) (e : R → V → ℂ)
    (τ : ℝ) (hsmall : ∀ r, (∑ v, ‖e r v‖^2) ≤ τ^2)
    (hB : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2) :
    (∑ r, ‖B r (∑ v, e r v • φ v)‖^2) ≤ τ^2*(∑ v, ‖φ v‖^2) := by
  classical
  calc
    _ ≤ ∑ r, τ^2*(∑ v, ‖B r (φ v)‖^2) := by
      apply Finset.sum_le_sum
      intro r _
      simp only [map_sum, map_smul]
      exact (complex_vector_cs (e r) (fun v => B r (φ v))).trans
        (mul_le_mul_of_nonneg_right (hsmall r) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = τ^2*(∑ r, ∑ v, ‖B r (φ v)‖^2) := by rw [Finset.mul_sum]
    _ = τ^2*(∑ v, ∑ r, ‖B r (φ v)‖^2) := by rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun v _ => hB (φ v))) (sq_nonneg τ)

/-- Apply the two separately contracted attempt budgets of the paper. This is the final squared-norm estimate for
a single size segment once
anchor and error bounds on its attempt generations have been obtained. -/
theorem attempt_compression (mass energy anchor err : ℕ → ℝ)
    (ρ A B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm0 : 0 ≤ mass 0) (he0 : 0 ≤ energy 0)
    (hm : ∀ n, mass (n+1) ≤ ρ*mass n)
    (he : ∀ n, energy (n+1) ≤ ρ*energy n)
    (ha : ∀ n, anchor n ≤ A*energy n)
    (hb : ∀ n, err n ≤ B*mass n) (N : ℕ) :
    (∑ n ∈ Finset.range N, anchor n) ≤ A*energy 0/(1-ρ) ∧
    (∑ n ∈ Finset.range N, err n) ≤ B*mass 0/(1-ρ) := by
  exact ⟨cost_of_packed_generations energy anchor A ρ hA hρ0 hρ1 he0 he ha N,
    cost_of_packed_generations mass err B ρ hB hρ0 hρ1 hm0 hm hb N⟩

/-- The functions are already extended by zero outside the attempt root. Integrability of their squared norms is
explicit. -/
theorem integrated_column_budget {Ω V H : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] [NormedAddCommGroup H]
    (μ : MeasureTheory.Measure Ω) (R : Set Ω) (φ : V → Ω → H)
    (active : Ω → Finset V) (D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ x, ((active x).card : ℝ) ≤ D)
    (hbound : ∀ x v, v ∈ active x → ‖φ v x‖ ≤ D)
    (hzero : ∀ x v, v ∉ active x → φ v x = 0)
    (hout : ∀ x v, x ∉ R → φ v x = 0)
    (hR : MeasurableSet R)
    (hi : ∀ v, MeasureTheory.Integrable (fun x => ‖φ v x‖^2) μ)
    (hc : MeasureTheory.Integrable (R.indicator (fun _ : Ω => D^3)) μ) :
    (∑ v, ∫ x, ‖φ v x‖^2 ∂μ) ≤ (μ R).toReal*D^3 := by
  classical
  have hp (x : Ω) : (∑ v, ‖φ v x‖^2) ≤ R.indicator (fun _ : Ω => D^3) x := by
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      have he : (∑ v ∈ active x, ‖φ v x‖^2) = ∑ v, ‖φ v x‖^2 := by
        apply Finset.sum_subset (Finset.subset_univ (active x))
        intro v _ hv
        simp [hzero x v hv]
      rw [← he]
      exact finite_path_label_energy (active x) (fun v => φ v x) D hD (hcard x) (hbound x)
    · rw [Set.indicator_of_notMem hx]
      have hz : ∀ v, φ v x = 0 := fun v => hout x v hx
      simp [hz]
  have hs : MeasureTheory.Integrable (fun x => ∑ v, ‖φ v x‖^2) μ :=
    MeasureTheory.integrable_finsetSum _ (fun v _ => hi v)
  have h := MeasureTheory.integral_mono hs hc hp
  rw [MeasureTheory.integral_finsetSum _ (fun v _ => hi v), MeasureTheory.integral_indicator hR] at h
  simpa [MeasureTheory.integral_const, MeasureTheory.Measure.real, smul_eq_mul, mul_comm] using h

end TrilinearHilbert

/-!
# Attempt tree packing

Lemma 3.1, finite rooted attempt families. The local child condition
is the input of the paper's lemma. The generation contraction is derived
from the parent assignment, rather than taken as another hypothesis.

## Main declarations

* Results: `generation_contraction`, `attempt_tree_packing`.
-/

namespace TrilinearHilbert
open scoped BigOperators

variable {R : Type*} [DecidableEq R]

theorem generation_contraction (level : ℕ → Finset R)
    (parent : R → R) (len : R → ℝ) (ρ : ℝ)
    (hp : ∀ n r, r ∈ level (n+1) → parent r ∈ level n)
    (hc : ∀ n r, r ∈ level n →
      (∑ s ∈ (level (n+1)).filter (fun s => parent s = r), len s) ≤ ρ * len r)
    (n : ℕ) :
    (∑ s ∈ level (n+1), len s) ≤ ρ * ∑ r ∈ level n, len r := by
  classical
  calc
    _ = ∑ s ∈ level (n+1), ∑ r ∈ level n, (if parent s = r then len s else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      symm
      rw [Finset.sum_eq_single (parent s)]
      · simp
      · intro r hr hne
        simp [Ne.symm hne]
      · intro hn
        exact (hn (hp n s hs)).elim
    _ = ∑ r ∈ level n, ∑ s ∈ level (n+1), (if parent s = r then len s else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ r ∈ level n, ∑ s ∈ (level (n+1)).filter (fun s => parent s = r), len s := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_filter]
    _ ≤ ∑ r ∈ level n, ρ * len r := Finset.sum_le_sum (hc n)
    _ = _ := by rw [Finset.mul_sum]

/-- Both conclusions of Lemma 3.1 for finite generation lists. The root
length and each local contribution are supplied as node data. -/
theorem attempt_tree_packing (level : ℕ → Finset R) (parent : R → R)
    (root : R) (len cost : R → ℝ) (A ρ : ℝ)
    (hroot : level 0 = {root}) (hlen : ∀ r, 0 ≤ len r)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : ∀ n r, r ∈ level (n+1) → parent r ∈ level n)
    (hc : ∀ n r, r ∈ level n →
      (∑ s ∈ (level (n+1)).filter (fun s => parent s = r), len s) ≤ ρ * len r)
    (hcost : ∀ r, cost r ≤ A * len r) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ r ∈ level n, len r) ≤ len root / (1-ρ) ∧
    (∑ n ∈ Finset.range N, ∑ r ∈ level n, cost r) ≤ A * len root / (1-ρ) := by
  let M : ℕ → ℝ := fun n => ∑ r ∈ level n, len r
  let C : ℕ → ℝ := fun n => ∑ r ∈ level n, cost r
  have hM : M 0 = len root := by simp [M, hroot]
  have hm0 : 0 ≤ M 0 := hM.symm ▸ hlen root
  have hs : ∀ n, M (n+1) ≤ ρ * M n :=
    generation_contraction level parent len ρ hp hc
  have hC : ∀ n, C n ≤ A * M n := by
    intro n
    dsimp [C, M]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hcost r)
  constructor
  · have h := packing_of_contracted_generations M ρ hρ0 hρ1 hm0 hs N
    rw [hM] at h
    exact h
  · have h := cost_of_packed_generations M C A ρ hA hρ0 hρ1 hm0 hs hC N
    rw [hM] at h
    exact h

end TrilinearHilbert

/-!
# Lemma 3.1: packing

Paper Lemma 3.1, finite interval roots, summed exactly once. The input is the finite attempt tree described by
the paper; no bound on
its depth or cardinality enters the result.

## Main declarations

* Definitions: `intervalLength`, `Lemma3_1Statement`.
* Results: `sum_generations`, `lemma_3_1`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Partition a finite set by its generation, and sum every root once. -/
theorem sum_generations {R : Type*} [DecidableEq R]
    (S : Finset R) (depth : R → ℕ) (N : ℕ)
    (hN : ∀ r ∈ S, depth r < N) (f : R → ℝ) :
    (∑ n ∈ Finset.range N, ∑ r ∈ S.filter (fun r => depth r = n), f r) =
      ∑ r ∈ S, f r := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single (depth r)]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hn
    exact (hn (Finset.mem_range.mpr (hN r hr))).elim

/-- Lebesgue length of the half-open real interval. -/
def intervalLength (r : ℝ × ℝ) : ℝ :=
  (MeasureTheory.volume (Set.Ico r.1 r.2)).toReal

/-- The paper-facing packing statement, for the finite set of all attempt
roots. The finite tree can be encoded by endpoint pairs because every attempt
root in the construction is distinct. The child-root hypothesis is
required only on roots. -/
def Lemma3_1Statement : Prop :=
  ∀ (S : Finset (ℝ × ℝ)) (root : ℝ × ℝ)
    (depth : ℝ × ℝ → ℕ) (parent : ℝ × ℝ → ℝ × ℝ)
    (cost : ℝ × ℝ → ℝ) (A ρ : ℝ) (N : ℕ),
    (∀ r, (r ∈ S ∧ depth r = 0) ↔ r = root) →
    (∀ r ∈ S, depth r < N) →
    (∀ r ∈ S, 0 < depth r → parent r ∈ S ∧ depth (parent r) + 1 = depth r) →
    0 ≤ A → 0 ≤ ρ → ρ < 1 →
    (∀ r ∈ S, (∑ s ∈ S.filter (fun s => depth s = depth r + 1 ∧ parent s = r),
      intervalLength s) ≤ ρ * intervalLength r) →
    (∀ r ∈ S, cost r ≤ A * intervalLength r) →
    (∑ r ∈ S, intervalLength r) ≤ intervalLength root / (1-ρ) ∧
    (∑ r ∈ S, cost r) ≤ A * intervalLength root / (1-ρ)

/-- Both length and assigned-cost conclusions of Lemma 3.1. No
pre-assumed generation contraction, packing estimate or numerical cutoff
bound is used. The cutoff N merely enumerates the given finite tree. -/
theorem lemma_3_1 : Lemma3_1Statement := by
  classical
  intro S root depth parent cost A ρ N hroot hN hp hA hρ0 hρ1 hc hcost
  let level : ℕ → Finset (ℝ × ℝ) := fun n => S.filter (fun r => depth r = n)
  have hlevel0 : level 0 = {root} := by
    ext r
    simpa [level, Finset.mem_filter] using hroot r
  have hparent : ∀ n r, r ∈ level (n+1) → parent r ∈ level n := by
    intro n r hr
    have h := Finset.mem_filter.mp hr
    have hd0 := h.2
    have hpos : 0 < depth r := by omega
    obtain ⟨hs, hd⟩ := hp r h.1 hpos
    exact Finset.mem_filter.mpr ⟨hs, by omega⟩
  have hchild : ∀ n r, r ∈ level n →
      (∑ s ∈ (level (n+1)).filter (fun s => parent s = r), intervalLength s)
        ≤ ρ * intervalLength r := by
    intro n r hr
    have h := Finset.mem_filter.mp hr
    have he : (level (n+1)).filter (fun s => parent s = r) =
        S.filter (fun s => depth s = depth r + 1 ∧ parent s = r) := by
      ext s
      simp [level, h.2, and_assoc]
    rw [he]
    exact hc r h.1
  have hlen : ∀ r, 0 ≤ intervalLength r := fun _ => ENNReal.toReal_nonneg
  let cost' : ℝ × ℝ → ℝ := fun r => if r ∈ S then cost r else 0
  have hcost' : ∀ r, cost' r ≤ A * intervalLength r := by
    intro r
    by_cases hr : r ∈ S
    · simpa [cost', hr] using hcost r hr
    · simpa [cost', hr] using mul_nonneg hA (hlen r)
  obtain ⟨hL,hC⟩ := attempt_tree_packing level parent root intervalLength cost'
    A ρ hlevel0 hlen hA hρ0 hρ1 hparent hchild hcost' N
  change (∑ n ∈ Finset.range N, ∑ r ∈ S.filter (fun r => depth r = n),
    intervalLength r) ≤ _ at hL
  change (∑ n ∈ Finset.range N, ∑ r ∈ S.filter (fun r => depth r = n), cost' r) ≤ _ at hC
  rw [sum_generations S depth N hN intervalLength] at hL
  rw [sum_generations S depth N hN cost'] at hC
  have he : (∑ r ∈ S, cost' r) = ∑ r ∈ S, cost r := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [cost', hr]
  rw [he] at hC
  exact ⟨hL,hC⟩

end TrilinearHilbert

end

/-!
# `L2` projection

Continuous Hilbert-space construction for the finite-column refits in
Sections 3.2–3.4. Finite-dimensionality applies only to the selected
column span, never to the ambient space or to the number of spatial branches.

## Main declarations

* Definitions: `columnSpan`, `columnProjection`, `l2Columns`.
* Results: `projection_energy`, `projection_unique_coeff`, `span_refinement`, `l2_sum_ae`, `L2_refit`, `L2_energy`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section Span
variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [Fintype ι]

def columnSpan (Φ : ι → X) : Submodule ℂ X := Submodule.span ℂ (Set.range Φ)

instance spanFinite (Φ : ι → X) : Module.Finite ℂ (columnSpan Φ) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range Φ)

instance spanProjection (Φ : ι → X) : (columnSpan Φ).HasOrthogonalProjection := by
  infer_instance

def columnProjection (Φ : ι → X) : X →L[ℂ] X := (columnSpan Φ).starProjection

theorem projection_repr (Φ : ι → X) (z : X) :
    ∃ c : ι → ℂ, (∑ i, c i • Φ i) = columnProjection Φ z := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  exact (columnSpan Φ).starProjection_apply_mem z

/-- Orthogonality with the projection on the left, using Mathlib's
conjugate-linear-first convention. -/
theorem projection_moment (Φ : ι → X) (z w : X) (hw : w ∈ columnSpan Φ) :
    inner ℂ (columnProjection Φ z) w = inner ℂ z w := by
  have h := Submodule.starProjection_inner_eq_zero (K := columnSpan Φ) z w hw
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

theorem projection_energy (Φ : ι → X) (z : X) :
    inner ℂ (columnProjection Φ z) (columnProjection Φ z) =
      inner ℂ z (columnProjection Φ z) :=
  projection_moment Φ z _ ((columnSpan Φ).starProjection_apply_mem z)

/-- If the private coordinates give injective synthesis, the actual
orthogonal projection has unique constant coefficients. -/
theorem projection_unique_coeff (Φ : ι → X) (z : X)
    (hinj : Function.Injective (fun c : ι → ℂ => ∑ i, c i • Φ i)) :
    ∃! c : ι → ℂ, (∑ i, c i • Φ i) = columnProjection Φ z := by
  obtain ⟨c, hc⟩ := projection_repr Φ z
  exact ⟨c, hc, fun d hd => hinj (hd.trans hc.symm)⟩

/-- A column family that refits on a finer partition yields nested spans
once each coarse column is expressed as a sum of finer columns. -/
theorem span_refinement {κ : Type*} [Fintype κ]
    (Φ : ι → X) (Ψ : κ → X)
    (h : ∀ i, ∃ c : κ → ℂ, (∑ j, c j • Ψ j) = Φ i) :
    columnSpan Φ ≤ columnSpan Ψ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr (h i)

end Span

section L2
variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype ι]

/-- Lift each measurable column into the Bochner L² space. -/
def l2Columns (μ : Measure Ω) (φ : ι → Ω → H)
    (hφ : ∀ i, MemLp (φ i) 2 μ) : ι → Lp H 2 μ :=
  fun i => (hφ i).toLp (φ i)

/-- Evaluation of a finite linear combination in L² agrees almost everywhere
with the finite pointwise combination of representatives. -/
theorem l2_sum_ae (μ : Measure Ω) (φ : ι → Ω → H)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (c : ι → ℂ) :
    (fun x => (∑ i, c i • l2Columns μ φ hφ i) x) =ᵐ[μ]
      fun x => ∑ i, c i • φ i x := by
  classical
  have hs (s : Finset ι) :
      (fun x => (∑ i ∈ s, c i • l2Columns μ φ hφ i) x) =ᵐ[μ]
        fun x => ∑ i ∈ s, c i • φ i x := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero H 2 μ
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (c i • l2Columns μ φ hφ i)
          (∑ j ∈ s, c j • l2Columns μ φ hφ j),
          Lp.coeFn_smul (c i) (l2Columns μ φ hφ i),
          MemLp.coeFn_toLp (hφ i), ih] with x h1 h2 h3 h4
        change ((c i • l2Columns μ φ hφ i) +
          ∑ j ∈ s, c j • l2Columns μ φ hφ j) x = _
        rw [h1]
        change (c i • l2Columns μ φ hφ i) x +
          (∑ j ∈ s, c j • l2Columns μ φ hφ j) x = _
        rw [h2, h4]
        change c i • ((hφ i).toLp (φ i)) x + _ = _
        rw [h3]
  exact hs Finset.univ

/-- Continuous L² refit with constant coefficients, and all its integrated
normal equations. No assumed projection or normal equations. -/
theorem L2_refit (μ : Measure Ω) (φ : ι → Ω → H)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (z : Lp H 2 μ) :
    ∃ c : ι → ℂ,
      (fun x => columnProjection (l2Columns μ φ hφ) z x) =ᵐ[μ]
        (fun x => ∑ i, c i • φ i x) ∧
      (∀ i, (∫ x, inner ℂ (φ i x) (z x) ∂μ) =
        ∫ x, inner ℂ (φ i x) (∑ j, c j • φ j x) ∂μ) := by
  let Φ := l2Columns μ φ hφ
  obtain ⟨c, hc⟩ := projection_repr Φ z
  have hre : (fun x => columnProjection Φ z x) =ᵐ[μ]
      (fun x => ∑ i, c i • φ i x) := by
    rw [← hc]
    exact l2_sum_ae μ φ hφ c
  refine ⟨c, hre, ?_⟩
  intro i
  have hm := projection_moment Φ z (Φ i)
    (Submodule.subset_span (Set.mem_range_self i))
  have hm' : inner ℂ (Φ i) z = inner ℂ (Φ i) (columnProjection Φ z) := by
    have h := congrArg (starRingEnd ℂ) hm.symm
    simpa only [inner_conj_symm] using h
  simp only [MeasureTheory.L2.inner_def] at hm'
  calc
    _ = ∫ x, inner ℂ (Φ i x) (z x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hφ i)] with x hx
      change inner ℂ (φ i x) (z x) = inner ℂ (((hφ i).toLp (φ i)) x) (z x)
      rw [hx]
    _ = _ := hm'.trans (integral_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp (hφ i), hre] with x hx hy
      change inner ℂ (((hφ i).toLp (φ i)) x) (columnProjection Φ z x) = _
      rw [hx, hy]))

/-- The paper's normalized local measure can be passed as μ; the integrated
energy equality holds on any measure space, even without normalization. -/
theorem L2_energy (μ : Measure Ω) (φ : ι → Ω → H)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (z : Lp H 2 μ) :
    (∫ x, inner ℂ (columnProjection (l2Columns μ φ hφ) z x)
      (columnProjection (l2Columns μ φ hφ) z x) ∂μ) =
    ∫ x, inner ℂ (z x) (columnProjection (l2Columns μ φ hφ) z x) ∂μ := by
  simpa only [MeasureTheory.L2.inner_def] using
    projection_energy (l2Columns μ φ hφ) z

end L2
end TrilinearHilbert

end

/-!
# Compression refit

Quantitative refit estimate in Lemma 3.2 and Lemma 3.4.

## Main declarations

* Results: `refit_coefficient`, `refit_bound`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Scalar core of the normalized refit bound. -/
theorem refit_coefficient (c D U F E : ℝ)
    (hc : 0 ≤ c) (hD : 0 < D)
    (hlower : c^2 / D^2 ≤ E) (hupper : E ≤ U*c*F) :
    c ≤ D^2*U*F ∨ c = 0 := by
  by_cases h : c = 0
  · exact Or.inr h
  · left
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    have hd2 : 0 < D^2 := sq_pos_of_pos hD
    have h1 := (div_le_iff₀ hd2).mp (hlower.trans hupper)
    refine le_of_mul_le_mul_left ?_ hcpos
    calc
      c*c = c^2 := by ring
      _ ≤ U*c*F*D^2 := h1
      _ = c*(D^2*U*F) := by ring

/-- The refitted function obeys the paper's D^5 normalized L¹-to-L∞
bound once its coefficient coercivity, upper synthesis bound and
orthogonality energy inequality are supplied. -/
theorem refit_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (D c : ℝ) (hD : 0 < D) (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ f x)
    (hlower : ∀ x, c^2/D^2 ≤ (g x)^2)
    (hupper : ∀ x, g x ≤ D*Real.sqrt D*c)
    (hfi : Integrable f μ) (hgi : Integrable (fun x => (g x)^2) μ)
    (hfg : Integrable (fun x => f x*g x) μ)
    (hmoment : (∫ x, (g x)^2 ∂μ) ≤ ∫ x, f x*g x ∂μ) :
    ∀ x, g x ≤ D^5*(∫ y, f y ∂μ) := by
  let U := D*Real.sqrt D
  let F := ∫ x, f x ∂μ
  let E := ∫ x, (g x)^2 ∂μ
  have hU : 0 ≤ U := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hF : 0 ≤ F := integral_nonneg hf
  have hlo : c^2/D^2 ≤ E := by
    have h := integral_mono (integrable_const (c^2/D^2)) hgi hlower
    simpa [E] using h
  have hup : E ≤ U*c*F := by
    apply hmoment.trans
    have h := integral_mono hfg (hfi.const_mul (U*c)) (fun x => by
      calc
        f x*g x ≤ f x*(U*c) := mul_le_mul_of_nonneg_left (hupper x) (hf x)
        _ = U*c*f x := by ring)
    simpa [F, integral_const_mul] using h
  have hcoef : c ≤ D^2*U*F := by
    rcases refit_coefficient c D U F E hc hD hlo hup with h | h
    · exact h
    · rw [h]
      exact mul_nonneg (mul_nonneg (sq_nonneg D) hU) hF
  have hU2 : U^2 = D^3 := by
    dsimp [U]
    rw [mul_pow, Real.sq_sqrt hD.le]
    ring
  intro x
  calc
    g x ≤ U*c := hupper x
    _ ≤ U*(D^2*U*F) := mul_le_mul_of_nonneg_left hcoef hU
    _ = D^2*U^2*F := by ring
    _ = D^5*F := by rw [hU2]; ring

end TrilinearHilbert

/-!
# Hilbert log bound

Lemma 3.3, exact binary envelope, over real or complex Hilbert spaces. Realification preserves the norm,
addition and self-adjointness. No
finite-dimensional restriction and no cross-layer commutation.

## Main declarations

* Definitions: `dyadicLength`.
* Results: `clog_envelope`, `clog_minimal`, `hilbert_prefix_clog`, `hilbert_variation_clog`.
-/

namespace TrilinearHilbert

/-- The real-valued logarithmic envelope in Lemma 3.3. -/
noncomputable def dyadicLength (T : ℕ) : ℝ := (Nat.clog 2 (T+1) : ℝ) + 1

theorem dyadicLength_nonneg (T : ℕ) : 0 ≤ dyadicLength T := by
  unfold dyadicLength
  positivity

theorem clog_envelope (T : ℕ) : T+1 ≤ 2^(Nat.clog 2 (T+1)) :=
  Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (T+1)

theorem clog_minimal (T k : ℕ) (hk : T+1 ≤ 2^k) :
    Nat.clog 2 (T+1) ≤ k := Nat.clog_le_of_le_pow hk

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- Squared first assertion, with exact L_T and heterogeneous row spaces. Additive maps suffice; bounded linear
operators in the paper specialize them. -/
theorem hilbert_prefix_clog {T m : ℕ}
    {R : Type*} [Fintype R] {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, inner 𝕜 (P i n u) v = inner 𝕜 u (P i n v))
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x)
    (N : R → Fin (T+1)) (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2) ≤
      (dyadicLength T)^(2*m)*‖x‖^2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal 𝕜 X
  have hr : ∀ i n u v, inner ℝ (P i n u) v = inner ℝ u (P i n v) := by
    intro i n u v
    change RCLike.re (inner 𝕜 (P i n u) v) = RCLike.re (inner 𝕜 u (P i n v))
    rw [hs]
  simpa only [dyadicLength] using
    finite_horizon_prefix (m := m) (clog_envelope T) P hr hi hn N B hrow x

/-- Exact square variation, including the empty product. -/
theorem hilbert_variation_clog {T : ℕ} (m : ℕ)
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, inner 𝕜 (P i n u) v = inner 𝕜 u (P i n v))
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x) (x : X) :
    (∑ n : Fin T, ‖finiteProduct P n.succ m x -
      finiteProduct P n.castSucc m x‖^2) ≤
      (m : ℝ)^2*(dyadicLength T)^(2*(m-1))*‖x‖^2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal 𝕜 X
  have hr : ∀ i n u v, inner ℝ (P i n u) v = inner ℝ u (P i n v) := by
    intro i n u v
    change RCLike.re (inner 𝕜 (P i n u) v) = RCLike.re (inner 𝕜 u (P i n v))
    rw [hs]
  cases m with
  | zero => simp [finiteProduct]
  | succ m =>
    simpa [dyadicLength, Nat.cast_succ] using
      finite_horizon_variation (m := m) (clog_envelope T) P hr hi hn x

end TrilinearHilbert

/-!
# Lemma 3.3: statement

The first assertion is written in
its original square-root form. The second retains the square variation. The underlying self-adjoint idempotent
additive maps include orthogonal
linear projections; no commutation between layers is required.

## Main declarations

* Results: `paper_L_nonneg`, `lemma_3_3_prefix`, `lemma_3_3_variation`.
-/

namespace TrilinearHilbert

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

theorem paper_L_nonneg (T : ℕ) : 0 ≤ dyadicLength T := by
  unfold dyadicLength
  positivity

theorem lemma_3_3_prefix {T m : ℕ}
    {R : Type*} [Fintype R] {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, inner 𝕜 (P i n u) v = inner 𝕜 u (P i n v))
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x)
    (N : R → Fin (T+1)) (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    Real.sqrt (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2) ≤
      (dyadicLength T)^m*‖x‖ := by
  have h := hilbert_prefix_clog (𝕜 := 𝕜) (m := m) P hs hi hn N B hrow x
  have hS : 0 ≤ (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2) :=
    Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hL : 0 ≤ (dyadicLength T)^m*‖x‖ :=
    mul_nonneg (pow_nonneg (paper_L_nonneg T) m) (norm_nonneg _)
  have hsq : (Real.sqrt (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2))^2 ≤
      ((dyadicLength T)^m*‖x‖)^2 := by
    rw [Real.sq_sqrt hS, mul_pow, ← pow_mul]
    simpa [Nat.mul_comm] using h
  nlinarith [Real.sqrt_nonneg (∑ r, ‖B r (finiteProduct P (N r) m x)‖^2)]

theorem lemma_3_3_variation {T : ℕ} (m : ℕ)
    (P : ℕ → Fin (T+1) → X →+ X)
    (hs : ∀ i n u v, inner 𝕜 (P i n u) v = inner 𝕜 u (P i n v))
    (hi : ∀ i n x, P i n (P i n x) = P i n x)
    (hn : ∀ i a b, a ≤ b → ∀ x, P i a (P i b x) = P i a x) (x : X) :
    (∑ n : Fin T, ‖finiteProduct P n.succ m x -
      finiteProduct P n.castSucc m x‖^2) ≤
      (m : ℝ)^2*(dyadicLength T)^(2*(m-1))*‖x‖^2 :=
  hilbert_variation_clog (𝕜 := 𝕜) m P hs hi hn x

end TrilinearHilbert

/-!
# Lemma 3.3: submodules

Lemma 3.3 specialized to orthogonal projections onto nested
submodules, rather than maps supplied with algebraic identities.

## Main declarations

* Results: `starProjection_moment`, `starProjection_symmetric`, `starProjection_nested`, `submodule_prefix`, `submodule_variation`.
-/

namespace TrilinearHilbert

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

theorem starProjection_moment (V : Submodule 𝕜 X) [V.HasOrthogonalProjection]
    (x w : X) (hw : w ∈ V) : inner 𝕜 (V.starProjection x) w = inner 𝕜 x w := by
  have h := Submodule.starProjection_inner_eq_zero (K := V) x w hw
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

theorem starProjection_symmetric (V : Submodule 𝕜 X) [V.HasOrthogonalProjection]
    (x y : X) : inner 𝕜 (V.starProjection x) y = inner 𝕜 x (V.starProjection y) := by
  have h1 := starProjection_moment V x (V.starProjection y) (V.starProjection_apply_mem y)
  have h2 := starProjection_moment V y (V.starProjection x) (V.starProjection_apply_mem x)
  have h2' := congrArg (starRingEnd 𝕜) h2
  have h3 : inner 𝕜 (V.starProjection x) (V.starProjection y) =
      inner 𝕜 (V.starProjection x) y := by
    simpa only [inner_conj_symm] using h2'
  exact h3.symm.trans h1

theorem starProjection_nested (U V : Submodule 𝕜 X)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hUV : U ≤ V) (x : X) :
    U.starProjection (V.starProjection x) = U.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (U.starProjection_apply_mem x)
  intro w hw
  rw [inner_sub_left, starProjection_moment V x w (hUV hw), starProjection_moment U x w hw, sub_self]

/-- Ordered products of nested orthogonal projections, with the
same indexing and logarithmic bound as in the paper. -/
theorem submodule_prefix {T m : ℕ} {R : Type*} [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (V : ℕ → Fin (T+1) → Submodule 𝕜 X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hn : ∀ i a b, a ≤ b → V i a ≤ V i b)
    (N : R → Fin (T+1)) (B : (r : R) → X →+ Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    Real.sqrt (∑ r, ‖B r (finiteProduct
      (fun i n => (V i n).starProjection.toLinearMap.toAddMonoidHom) (N r) m x)‖^2) ≤
        (dyadicLength T)^m*‖x‖ := by
  apply lemma_3_3_prefix (𝕜 := 𝕜) _ _ _ _ N B hrow x
  · intro i n u v
    exact starProjection_symmetric (V i n) u v
  · intro i n z
    exact Submodule.starProjection_eq_self_iff.mpr ((V i n).starProjection_apply_mem z)
  · intro i a b hab z
    exact starProjection_nested (V i a) (V i b) (hn i a b hab) z

/-- Square variation of nested orthogonal projections. -/
theorem submodule_variation {T : ℕ} (m : ℕ)
    (V : ℕ → Fin (T+1) → Submodule 𝕜 X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hn : ∀ i a b, a ≤ b → V i a ≤ V i b) (x : X) :
    (∑ n : Fin T, ‖finiteProduct
      (fun i k => (V i k).starProjection.toLinearMap.toAddMonoidHom) n.succ m x -
      finiteProduct (fun i k => (V i k).starProjection.toLinearMap.toAddMonoidHom) n.castSucc m x‖^2) ≤
      (m : ℝ)^2*(dyadicLength T)^(2*(m-1))*‖x‖^2 := by
  apply lemma_3_3_variation (𝕜 := 𝕜) m _ _ _ _ x
  · intro i n u v
    exact starProjection_symmetric (V i n) u v
  · intro i n z
    exact Submodule.starProjection_eq_self_iff.mpr ((V i n).starProjection_apply_mem z)
  · intro i a b hab z
    exact starProjection_nested (V i a) (V i b) (hn i a b hab) z

end TrilinearHilbert

/-!
# Lemma 3.3: assembly

Paper Lemma 3.3: joint statement for nested orthogonal
projections and bounded linear rows. Both conclusions use the precise
binary envelope L_T. No cross-layer commutation is assumed.

## Main declarations

* Definitions: `Lemma3_3Statement`.
* Results: `lemma_3_3`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
variable {T : ℕ} {R : Type*} [Fintype R]
variable {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace 𝕜 (Y r)]

/-- Both inequalities are packaged in one statement. An infinite index
of projection families is a convenient extension of the first m families;
the finite ordered product only uses those first m families. -/
def Lemma3_3Statement (m : ℕ)
    (V : ℕ → Fin (T+1) → Submodule 𝕜 X) [∀ i n, (V i n).HasOrthogonalProjection]
    (N : R → Fin (T+1)) (B : (r : R) → X →L[𝕜] Y r) (x : X) : Prop :=
    Real.sqrt (∑ r, ‖B r (finiteProduct
      (fun i n => (V i n).starProjection.toLinearMap.toAddMonoidHom) (N r) m x)‖^2) ≤
        (dyadicLength T)^m*‖x‖ ∧
    (∑ n : Fin T, ‖finiteProduct
      (fun i k => (V i k).starProjection.toLinearMap.toAddMonoidHom) n.succ m x -
      finiteProduct (fun i k => (V i k).starProjection.toLinearMap.toAddMonoidHom) n.castSucc m x‖^2) ≤
      (m : ℝ)^2*(dyadicLength T)^(2*(m-1))*‖x‖^2

/-- The paper's row estimate and square variation, simultaneously. -/
theorem lemma_3_3 (m : ℕ)
    (V : ℕ → Fin (T+1) → Submodule 𝕜 X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hn : ∀ i a b, a ≤ b → V i a ≤ V i b)
    (N : R → Fin (T+1)) (B : (r : R) → X →L[𝕜] Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    Lemma3_3Statement m V N B x := by
  constructor
  · exact submodule_prefix (𝕜 := 𝕜) (m := m) V hn N
      (fun r => (B r).toLinearMap.toAddMonoidHom) hrow x
  · exact submodule_variation (𝕜 := 𝕜) m V hn x

end TrilinearHilbert

end

/-!
# Refining cuts

An inherited coarse column splits into its restrictions on the finer cut.

## Main declarations

* Results: `cut_indicator_sum`, `l2_span_refinement`, `nested_refit`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

variable {Ω H Q : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Q]

/-- The indicator decomposition of a column over a finite measurable
partition, proved pointwise from the unique containing atom. -/
theorem cut_indicator_sum (A : Q → Set Ω) (S : Set Ω) (f : Ω → H)
    (hpartition : ∀ x ∈ S, ∃! q, x ∈ A q)
    (hsub : ∀ q, A q ⊆ S) (x : Ω) :
    (∑ q, (A q).indicator f x) = S.indicator f x := by
  classical
  by_cases hx : x ∈ S
  · obtain ⟨q, hq, hu⟩ := hpartition x hx
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single q]
    · rw [Set.indicator_of_mem hq]
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro h
      exact hr (hu r h)
    · simp
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro q _
    exact Set.indicator_of_notMem (fun h => hx (hsub q h)) _

/-- Refinement inclusion in the L² space follows from a coarse
column's partition identity and inheritance of the corresponding finer
columns. The refinement may have arbitrary finite size. -/
theorem l2_span_refinement {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (φ : ι → Ω → H) (ψ : κ → Ω → H)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hψ : ∀ j, MemLp (ψ j) 2 μ)
    (h : ∀ i, ∃ c : κ → ℂ, ∀ᵐ x ∂μ, (∑ j, c j • ψ j x) = φ i x) :
    columnSpan (l2Columns μ φ hφ) ≤ columnSpan (l2Columns μ ψ hψ) := by
  apply span_refinement
  intro i
  obtain ⟨c, hc⟩ := h i
  refine ⟨c, ?_⟩
  apply Lp.ext
  filter_upwards [l2_sum_ae μ ψ hψ c, MemLp.coeFn_toLp (hφ i), hc] with x h1 h2 h3
  change (∑ j, c j • l2Columns μ ψ hψ j) x = ((hφ i).toLp (φ i)) x
  rw [h1, h2, h3]

/-- Nested projections on the common ambient L², with the
algebraic relation required by the nested-prefix lemma. -/
theorem nested_refit {X ι κ : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [Fintype ι] [Fintype κ]
    (Φ : ι → X) (Ψ : κ → X) (h : columnSpan Φ ≤ columnSpan Ψ) (z : X) :
    columnProjection Φ (columnProjection Ψ z) = columnProjection Φ z := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((columnSpan Φ).starProjection_apply_mem z)
  intro w hw
  rw [inner_sub_left, projection_moment Ψ z w (h hw)]
  exact sub_eq_zero.mpr (projection_moment Φ z w hw).symm

end TrilinearHilbert

end

/-!
# Compression moments

Lemma 3.4, pp. 10–12. Abstract moment-patching and energy closure.

## Main declarations

* Results: `patch_moments`, `moment_projection_energy`, `moment_energy_absorb`, `moment_representative_energy`, `anchor_restart_budgets`.
-/

namespace TrilinearHilbert

/-- Patch local moment equalities on any finite cut partition. The moments
are additive functionals, so this works also for complex-valued moments. -/
theorem patch_moments {Q X F : Type*} [Fintype Q]
    [AddCommMonoid X] [AddCommMonoid F]
    (moment : X →+ F) (g z : Q → X)
    (h : ∀ q, moment (g q) = moment (z q)) :
    moment (∑ q, g q) = moment (∑ q, z q) := by
  classical
  simp only [map_sum, h]

/-- A moment representative obtained by an orthogonal projection satisfies
its energy/pairing identity, without a coordinate expansion. -/
theorem moment_projection_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (P : X →+ X)
    (hs : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (hi : ∀ x, P (P x) = P x) (z : X) :
    ‖P z‖^2 = inner ℝ z (P z) := by
  calc
    _ = inner ℝ (P z) (P z) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ z (P (P z)) := hs z (P z)
    _ = _ := by rw [hi]

/-- Quadratic absorption used for the sum S of representative energies. S ≤ A+B√S implies S ≤ 2A+B². No depth or
label count enters. -/
theorem moment_energy_absorb (S A B : ℝ) (hS : 0 ≤ S)
    (h : S ≤ A+B*Real.sqrt S) : S ≤ 2*A+B^2 := by
  have hs := Real.sq_sqrt hS
  nlinarith [sq_nonneg (Real.sqrt S-B)]

/-- Paper p.11: after the low/high stopping-root estimates, the moment
representative energy is at most (8 D⁻² + L_D) ‖z‖². Here L_D is a
nonnegative real upper bound for the large-root multiplicity. -/
theorem moment_representative_energy (S D L Z : ℝ)
    (hS : 0 ≤ S)
    (h : S ≤ 4*D⁻¹^2*Z^2 + Real.sqrt L*Z*Real.sqrt S)
    (hL : 0 ≤ L) : S ≤ (8*D⁻¹^2+L)*Z^2 := by
  have h' := moment_energy_absorb S (4*D⁻¹^2*Z^2) (Real.sqrt L*Z) hS h
  calc
    S ≤ 2*(4*D⁻¹^2*Z^2)+(Real.sqrt L*Z)^2 := h'
    _ = (8*D⁻¹^2+L)*Z^2 := by rw [mul_pow, Real.sq_sqrt hL]; ring

/-- The two anchor restart estimates follow from one energy lower bound
and the bounded representative. E = V G² / (T D⁻² τ²) in the paper. -/
theorem anchor_restart_budgets (mass parentMass energy childEnergy a G cost V : ℝ)
    (hc : 0 < cost) (ha : 0 < a) (hV : 0 ≤ V)
    (hstep : cost*a^2*mass ≤ V*energy)
    (hbounded : energy ≤ G^2*a^2*parentMass)
    (hchild : childEnergy ≤ G^2*a^2*mass) :
    mass ≤ (V*G^2/cost)*parentMass ∧ childEnergy ≤ (V*G^2/cost)*energy := by
  have hscale : 0 < cost*a^2 := mul_pos hc (sq_pos_of_pos ha)
  have hmass : cost*a^2*mass ≤ V*(G^2*a^2*parentMass) :=
    hstep.trans (mul_le_mul_of_nonneg_left hbounded hV)
  constructor
  · have h1 : a^2*(cost*mass) ≤ a^2*(V*G^2*parentMass) := by
      convert hmass using 1 <;> ring
    have h2 := le_of_mul_le_mul_left h1 (sq_pos_of_pos ha)
    calc
      mass ≤ V*G^2*parentMass/cost := (le_div_iff₀ hc).2 (by simpa [mul_comm] using h2)
      _ = (V*G^2/cost)*parentMass := by ring
  · have h1 : cost*childEnergy ≤ cost*(G^2*a^2*mass) :=
      mul_le_mul_of_nonneg_left hchild hc.le
    have h2 : cost*(G^2*a^2*mass) ≤ G^2*(V*energy) := by
      convert mul_le_mul_of_nonneg_left hstep (sq_nonneg G) using 1 <;> ring
    have h3 := h1.trans h2
    calc
      childEnergy ≤ G^2*(V*energy)/cost := (le_div_iff₀ hc).2 (by simpa [mul_comm] using h3)
      _ = (V*G^2/cost)*energy := by ring

end TrilinearHilbert

/-!
# Compression measure bridge

Two measure-theoretic pieces of Lemma 3.4: the normalized leaf
Jensen estimate and the restart lower bound from squared
increments.

## Main declarations

* Results: `normalized_leaf_jensen`, `restart_increment_lower`, `restart_from_variation`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Jensen's square inequality on each probability-normalized leaf. -/
theorem normalized_leaf_jensen {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hi : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hnon : 0 ≤ ∫ x, (f x)^2-2*a*f x+a^2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ (f x)^2-2*a*f x+a^2
    nlinarith [sq_nonneg (f x-a)]
  have h1 : Integrable (fun x => 2*a*f x) μ := hi.const_mul (2*a)
  have h2 : Integrable (fun x => (f x)^2-2*a*f x) μ := hs.sub h1
  rw [integral_add h2 (integrable_const (a^2)),
      integral_sub hs h1, integral_const_mul] at hnon
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnon
  change 0 ≤ (∫ x, (f x)^2 ∂μ)-2*a*a+a^2 at hnon
  change a^2 ≤ _
  nlinarith

/-- This derives the integrated cost without assuming the scalar cost bound. -/
theorem restart_increment_lower {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] (μ : Measure Ω) (R : Set Ω)
    (T : ℕ) (d : ℕ → Ω → H) (b : ℝ) (hR : MeasurableSet R)
    (hi : ∀ n ∈ Finset.range T, Integrable (fun x => ‖d n x‖^2) μ)
    (hconst : Integrable (R.indicator (fun _ : Ω => b^2)) μ)
    (hlarge : ∀ x ∈ R, ∀ n ∈ Finset.range T, b^2 ≤ ‖d n x‖^2) :
    (T:ℝ)*b^2*(μ R).toReal ≤ ∑ n ∈ Finset.range T, ∫ x, ‖d n x‖^2 ∂μ := by
  have hstep (n : ℕ) (hn : n ∈ Finset.range T) :
      b^2*(μ R).toReal ≤ ∫ x, ‖d n x‖^2 ∂μ := by
    have h := integral_mono hconst (hi n hn) (fun x => by
      by_cases hx : x ∈ R
      · rw [Set.indicator_of_mem hx]
        exact hlarge x hx n hn
      · rw [Set.indicator_of_notMem hx]
        positivity)
    rw [integral_indicator hR, integral_const] at h
    simpa [Measure.real, smul_eq_mul, mul_comm] using h
  calc
    _ = ∑ _n ∈ Finset.range T, b^2*(μ R).toReal := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum hstep

/-- Combining the derived lower bound with the nested-prefix variation
and the representative pointwise energy caps gives both restart budgets. The variation estimate V and the
input energy caps are explicit. -/
theorem restart_from_variation {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] (μ : Measure Ω) (R : Set Ω)
    (T : ℕ) (d : ℕ → Ω → H) (a D τ G V parentMass energy childEnergy : ℝ)
    (hT : 0 < T) (ha : 0 < a) (hD : 0 < D) (hτ : 0 < τ) (hV : 0 ≤ V)
    (hR : MeasurableSet R)
    (hi : ∀ n ∈ Finset.range T, Integrable (fun x => ‖d n x‖^2) μ)
    (hconst : Integrable (R.indicator (fun _ : Ω => (D⁻¹*τ*a)^2)) μ)
    (hlarge : ∀ x ∈ R, ∀ n ∈ Finset.range T, (D⁻¹*τ*a)^2 ≤ ‖d n x‖^2)
    (hvar : (∑ n ∈ Finset.range T, ∫ x, ‖d n x‖^2 ∂μ) ≤ V*energy)
    (hbounded : energy ≤ G^2*a^2*parentMass)
    (hchild : childEnergy ≤ G^2*a^2*(μ R).toReal) :
    (μ R).toReal ≤ (V*G^2/((T:ℝ)*(D⁻¹*τ)^2))*parentMass ∧
    childEnergy ≤ (V*G^2/((T:ℝ)*(D⁻¹*τ)^2))*energy := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hb : 0 < D⁻¹*τ := mul_pos (inv_pos.mpr hD) hτ
  have hc : 0 < (T:ℝ)*(D⁻¹*τ)^2 := mul_pos ht (sq_pos_of_pos hb)
  have h := (restart_increment_lower μ R T d (D⁻¹*τ*a) hR hi hconst hlarge).trans hvar
  have hstep : ((T:ℝ)*(D⁻¹*τ)^2)*a^2*(μ R).toReal ≤ V*energy := by
    convert h using 1 <;> ring
  exact anchor_restart_budgets (μ R).toReal parentMass energy childEnergy a G
    ((T:ℝ)*(D⁻¹*τ)^2) V hc ha hV hstep hbounded hchild

end TrilinearHilbert

/-!
# Compression energy split

The logarithmic representative-energy argument on p.11, in two
steps: doubling along a path, and integrating the low/high split.

## Main declarations

* Definitions: `CompressionEnergySplitDoubling`.
* Results: `doubling_sum`, `doubling_length`, `split_pointwise`, `integrated_representative_energy`.
-/

namespace TrilinearHilbert
open MeasureTheory

/-- Descending stopping averages (read a spatial path backwards). -/
inductive CompressionEnergySplitDoubling : List ℝ → Prop
  | nil : CompressionEnergySplitDoubling []
  | single (a : ℝ) (ha : 0 ≤ a) : CompressionEnergySplitDoubling [a]
  | cons (a b : ℝ) (l : List ℝ) (hb : 0 ≤ b) (hab : 2*b ≤ a)
      (h : CompressionEnergySplitDoubling (b::l)) : CompressionEnergySplitDoubling (a::b::l)

/-- Sum of the descending doubling chain is at most twice its head. -/
theorem doubling_sum (l : List ℝ) (h : CompressionEnergySplitDoubling l) :
    l.sum ≤ 2*l.headD 0 := by
  induction h with
  | nil => simp
  | single a ha => simp <;> linarith
  | cons a b l hb hab h ih =>
      simp only [List.sum_cons, List.headD_cons] at ih ⊢
      linarith

/-- If every entry is at least t, a chain of length n+1 has head at
least 2^n t. This yields the high-root count by logarithms. -/
theorem doubling_length (l : List ℝ) (h : CompressionEnergySplitDoubling l)
    (t : ℝ) (ht : ∀ a ∈ l, t ≤ a) :
    (2:ℝ)^(l.length-1)*t ≤ l.headD 0 ∨ l = [] := by
  induction h with
  | nil => exact Or.inr rfl
  | single a ha =>
      left
      simpa using ht a (by simp)
  | cons a b l hb hab h ih =>
      left
      have ht' : ∀ x ∈ b::l, t ≤ x := fun x hx => ht x (by simp [hx])
      rcases ih ht' with hsmall | hempty
      · have h0 : (2:ℝ)^l.length*t ≤ b := by simpa using hsmall
        simp only [List.length_cons, Nat.add_sub_cancel, List.headD_cons]
        rw [pow_succ]
        linarith
      · simp at hempty

/-- A pointwise split over all representatives. Low roots cost an
absolute sum; for each high root use ab ≤ (a²+b²)/2. The high subset
may depend on the spatial point. -/
theorem split_pointwise {K : Type*} [Fintype K] [DecidableEq K]
    (H : Finset K) (p g : K → ℝ) (f M D L : ℝ)
    (hf : 0 ≤ f) (hM : 0 ≤ M) (hD : 0 < D)
    (hp : ∀ k, p k ≤ f*g k)
    (hlow : (∑ k ∈ Finset.univ \ H, g k) ≤ 2*D⁻¹^2*M)
    (hcard : (H.card:ℝ) ≤ L) :
    (∑ k, p k) ≤ 2*D⁻¹^2*f*M + (∑ k, (g k)^2)/2 + L*f^2/2 := by
  classical
  have h1 : (∑ k ∈ Finset.univ \ H, p k) ≤ 2*D⁻¹^2*f*M := by
    calc
      _ ≤ ∑ k ∈ Finset.univ \ H, f*g k := Finset.sum_le_sum (fun k _ => hp k)
      _ = f*(∑ k ∈ Finset.univ \ H, g k) := by rw [Finset.mul_sum]
      _ ≤ f*(2*D⁻¹^2*M) := mul_le_mul_of_nonneg_left hlow hf
      _ = _ := by ring
  have h2 : (∑ k ∈ H, p k) ≤ (∑ k ∈ H, (g k)^2)/2 + (H.card:ℝ)*f^2/2 := by
    calc
      _ ≤ ∑ k ∈ H, ((g k)^2/2+f^2/2) := by
        apply Finset.sum_le_sum
        intro k _
        nlinarith [hp k, sq_nonneg (g k-f)]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_div] <;> ring
  have h3 : (∑ k ∈ H, (g k)^2) ≤ ∑ k, (g k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) (fun k _ _ => sq_nonneg (g k))
  have h4 := mul_le_mul_of_nonneg_right hcard (sq_nonneg f)
  have he : (∑ k ∈ Finset.univ \ H, p k) + (∑ k ∈ H, p k) = ∑ k, p k :=
    Finset.sum_sdiff (Finset.subset_univ H)
  linarith

/-- Uses Young's inequality f M ≤ f²+M²/4 and the L² maximal
estimate, so the final coefficient is exactly 8 D^-2 + L. -/
theorem integrated_representative_energy {Ω K : Type*} [MeasurableSpace Ω]
    [Fintype K] [DecidableEq K] (μ : Measure Ω)
    (f M : Ω → ℝ) (g p : K → Ω → ℝ) (H : Ω → Finset K) (D L : ℝ)
    (hD : 0 < D) (hf : ∀ x, 0 ≤ f x) (hM : ∀ x, 0 ≤ M x)
    (hp : ∀ x k, p k x ≤ f x*g k x)
    (hlow : ∀ x, (∑ k ∈ Finset.univ \ H x, g k x) ≤ 2*D⁻¹^2*M x)
    (hcard : ∀ x, ((H x).card:ℝ) ≤ L)
    (hfi : Integrable (fun x => (f x)^2) μ)
    (hMi : Integrable (fun x => (M x)^2) μ)
    (hgi : ∀ k, Integrable (fun x => (g k x)^2) μ)
    (hpi : ∀ k, Integrable (p k) μ)
    (hmoment : ∀ k, (∫ x, p k x ∂μ) = ∫ x, (g k x)^2 ∂μ)
    (hmax : (∫ x, (M x)^2 ∂μ) ≤ 4*(∫ x, (f x)^2 ∂μ)) :
    (∑ k, ∫ x, (g k x)^2 ∂μ) ≤ (8*D⁻¹^2+L)*(∫ x, (f x)^2 ∂μ) := by
  classical
  let S := ∑ k, ∫ x, (g k x)^2 ∂μ
  let F := ∫ x, (f x)^2 ∂μ
  let A := ∫ x, (M x)^2 ∂μ
  let c := 2*D⁻¹^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (x : Ω) : (∑ k, p k x) ≤
      c*(f x)^2+c/4*(M x)^2+(∑ k, (g k x)^2)/2+L/2*(f x)^2 := by
    have h := split_pointwise (H x) (fun k => p k x) (fun k => g k x)
      (f x) (M x) D L (hf x) (hM x) hD (hp x) (hlow x) (hcard x)
    have hy : f x*M x ≤ (f x)^2+(M x)^2/4 := by nlinarith [sq_nonneg (f x-M x/2)]
    have hy' := mul_le_mul_of_nonneg_left hy hc
    change (∑ k, p k x) ≤ c*f x*M x+(∑ k, (g k x)^2)/2+L*(f x)^2/2 at h
    linarith
  have hsumg : Integrable (fun x => ∑ k, (g k x)^2) μ := integrable_finsetSum _ (fun k _ => hgi k)
  have hsump : Integrable (fun x => ∑ k, p k x) μ := integrable_finsetSum _ (fun k _ => hpi k)
  have hir : Integrable (fun x => c*(f x)^2+c/4*(M x)^2+
      (∑ k, (g k x)^2)/2+L/2*(f x)^2) μ := by
    have h := (((hfi.const_mul c).add (hMi.const_mul (c/4))).add
      (hsumg.const_mul (1/2:ℝ))).add (hfi.const_mul (L/2))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hi := integral_mono hsump hir hpoint
  have hleft : (∫ x, ∑ k, p k x ∂μ) = S := by
    rw [integral_finsetSum _ (fun k _ => hpi k)]
    exact Finset.sum_congr rfl (fun k _ => hmoment k)
  have hright : (∫ x, c*(f x)^2+c/4*(M x)^2+
      (∑ k, (g k x)^2)/2+L/2*(f x)^2 ∂μ) = c*F+c/4*A+S/2+L/2*F := by
    have hd : Integrable (fun x => (∑ k, (g k x)^2)/2) μ := by
      convert hsumg.const_mul (1/2:ℝ) using 1 <;> ext x <;> ring
    have i1 : Integrable (fun x => c*(f x)^2) μ := hfi.const_mul c
    have i2 : Integrable (fun x => c/4*(M x)^2) μ := hMi.const_mul (c/4)
    have i3 : Integrable (fun x => L/2*(f x)^2) μ := hfi.const_mul (L/2)
    have i12 : Integrable (fun x => c*(f x)^2+c/4*(M x)^2) μ := i1.add i2
    have i123 : Integrable (fun x => c*(f x)^2+c/4*(M x)^2+(∑ k, (g k x)^2)/2) μ :=
      i12.add hd
    rw [integral_add i123 i3, integral_add i12 hd, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_div, integral_finsetSum _ (fun k _ => hgi k)] <;> rfl
  rw [hleft, hright] at hi
  have hh : A ≤ 4*F := hmax
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ c/4 by positivity)
  change S ≤ (8*D⁻¹^2+L)*F
  dsimp [c] at hi hm
  nlinarith

end TrilinearHilbert

/-!
# Stopping energy

Quantitative path estimates in Lemma 3.4, p.10–11. The list is the
sequence of positive stopping averages along a fixed path, read
from deepest to shallowest.

## Main declarations

* Definitions: `lowSum`, `highCount`.
* Results: `low_all`, `stopping_energy_high_none`, `low_sum_bound`, `high_power`, `high_log_bound`, `stopping_energy_path_split`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- The square sum of a descending doubling chain is at most 4/3 times
its largest square. This is the pointwise stopping-average bound. -/
theorem doubling_square_sum (l : List ℝ) (h : CompressionEnergySplitDoubling l) :
    (l.map (fun a => a^2)).sum ≤ (4/3 : ℝ)*(l.headD 0)^2 := by
  induction h with
  | nil => simp
  | single a ha => simp <;> nlinarith [sq_nonneg a]
  | cons a b l hb hab h ih =>
    simp only [List.map_cons, List.sum_cons, List.headD_cons] at ih ⊢
    have ha : 0 ≤ a := by linarith
    have hab2 : 4*b^2 ≤ a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+2*b by linarith)]
    linarith

/-- Every member of a descending doubling chain is bounded by its head. -/
theorem doubling_member_le (l : List ℝ) (h : CompressionEnergySplitDoubling l) :
    ∀ a ∈ l, a ≤ l.headD 0 := by
  induction h with
  | nil => simp
  | single a ha => simp
  | cons a b l hb hab h ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (ih x (List.mem_cons.mpr hx)).trans (by simp only [List.headD_cons]; linarith)

/-- Sum only the entries strictly below a threshold. -/
noncomputable def lowSum (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => (if a < t then a else 0) + lowSum t l

/-- Count entries at or above a threshold. -/
noncomputable def highCount (t : ℝ) : List ℝ → ℕ
  | [] => 0
  | a::l => (if t ≤ a then 1 else 0) + highCount t l

theorem low_all (t : ℝ) (l : List ℝ) (h : ∀ x ∈ l, x < t) :
    lowSum t l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lowSum, if_pos (h a (by simp)), List.sum_cons,
      ih (fun x hx => h x (by simp [hx]))]

theorem stopping_energy_high_none (t : ℝ) (l : List ℝ) (h : ∀ x ∈ l, x < t) :
    highCount t l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [highCount, if_neg (not_le.mpr (h a (by simp))),
      ih (fun x hx => h x (by simp [hx])), Nat.zero_add]

/-- Low stopping roots have total average at most twice the threshold,
regardless of the number of roots above or below it. -/
theorem low_sum_bound (l : List ℝ) (h : CompressionEnergySplitDoubling l)
    (t : ℝ) (ht : 0 ≤ t) : lowSum t l ≤ 2*t := by
  induction h with
  | nil => simp [lowSum, ht]
  | single a ha =>
    simp only [lowSum, add_zero]
    split_ifs <;> linarith
  | cons a b l hb hab h ih =>
    by_cases ha : a < t
    · have hall : ∀ x ∈ a::b::l, x < t := by
        intro x hx
        exact lt_of_le_of_lt (doubling_member_le _ (.cons a b l hb hab h) x hx) ha
      rw [low_all t _ hall]
      have hs := doubling_sum _ (.cons a b l hb hab h)
      simp only [List.headD_cons] at hs
      linarith
    · simpa only [lowSum, if_neg ha, zero_add] using ih

/-- A nonempty high part of length n has a largest member at least
2^(n-1)t. No logarithm or integer rounding is assumed. -/
theorem high_power (l : List ℝ) (h : CompressionEnergySplitDoubling l) (t : ℝ) (ht : 0 < t) :
    highCount t l = 0 ∨
      2^(highCount t l-1)*t ≤ l.headD 0 := by
  induction h with
  | nil => exact Or.inl rfl
  | single a ha =>
    by_cases hh : t ≤ a
    · right; simpa [highCount, hh] using hh
    · left; simp [highCount, hh]
  | cons a b l hb hab h ih =>
    by_cases ha : t ≤ a
    · right
      change (2:ℝ)^(highCount t (a::b::l)-1)*t ≤ a
      rw [highCount, if_pos ha]
      rcases ih with hz | hp
      · rw [hz]; simpa using ha
      · by_cases hn : highCount t (b::l) = 0
        · rw [hn]; simpa using ha
        · have he : 1 + highCount t (b::l) - 1 =
              (highCount t (b::l)-1)+1 := by omega
          rw [he, pow_succ]
          simp only [List.headD_cons] at hp
          linarith
    · left
      apply stopping_energy_high_none
      intro x hx
      exact lt_of_le_of_lt (doubling_member_le _ (.cons a b l hb hab h) x hx)
        (lt_of_not_ge ha)

/-- Explicit logarithmic bound for the number of high roots, even when
there are arbitrarily many small stopping averages. -/
theorem high_log_bound (l : List ℝ) (h : CompressionEnergySplitDoubling l)
    (t M : ℝ) (ht : 0 < t) (hM : t ≤ M) (hhead : l.headD 0 ≤ M) :
    (highCount t l : ℝ) ≤ 1 + Real.log (M/t)/Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 1 ≤ M/t := (le_div_iff₀ ht).2 (by simpa using hM)
  have hlog : 0 ≤ Real.log (M/t) := Real.log_nonneg hratio
  rcases high_power l h t ht with hz | hp
  · rw [hz, Nat.cast_zero]
    linarith [div_nonneg hlog hlog2.le]
  · by_cases hn : highCount t l = 0
    · rw [hn, Nat.cast_zero]
      linarith [div_nonneg hlog hlog2.le]
    · have hpow : (2:ℝ)^(highCount t l-1) ≤ M/t :=
        (le_div_iff₀ ht).2 (hp.trans hhead)
      have hlogp := Real.log_le_log (show 0 < (2:ℝ)^(highCount t l-1) by positivity) hpow
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ highCount t l), Nat.cast_one] at hlogp
      have hh := (le_div_iff₀ hlog2).2 hlogp
      linarith

/-- At the paper's threshold M/(G D²), the two estimates have precisely
its low-average and logarithmic high-multiplicity dependence. -/
theorem stopping_energy_path_split (l : List ℝ) (h : CompressionEnergySplitDoubling l)
    (M D G : ℝ) (hM : 0 < M) (hD : 2 ≤ D) (hG : G = 4*D^5)
    (hhead : l.headD 0 ≤ M) :
    G*lowSum (M/(G*D^2)) l ≤ 2*M/D^2 ∧
    (highCount (M/(G*D^2)) l : ℝ) ≤ 3+7*Real.log D/Real.log 2 := by
  have hDp : 0 < D := by linarith
  have hGp : 0 < G := by rw [hG]; positivity
  have hden : 0 < G*D^2 := by positivity
  have hden1 : 1 ≤ G*D^2 := by
    have hd1 : 1 ≤ D := by linarith
    have hd5 : 1 ≤ D^5 := one_le_pow₀ hd1
    have hd2 : 1 ≤ D^2 := one_le_pow₀ hd1
    rw [hG]
    nlinarith [mul_le_mul hd5 hd2 (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ D^5)]
  let t := M/(G*D^2)
  have ht : 0 < t := div_pos hM hden
  have htM : t ≤ M := (div_le_iff₀ hden).2 (by
    simpa using mul_le_mul_of_nonneg_left hden1 hM.le)
  constructor
  · have hh := mul_le_mul_of_nonneg_left (low_sum_bound l h t ht.le) hGp.le
    calc
      _ ≤ G*(2*t) := hh
      _ = 2*M/D^2 := by dsimp [t]; field_simp [hGp.ne', hDp.ne'] <;> ring
  · have hh := high_log_bound l h t M ht htM hhead
    have he : M/t = G*D^2 := by dsimp [t]; field_simp [hM.ne', hGp.ne', hDp.ne']
    rw [he, hG, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero _ hDp.ne'),
      Real.log_pow, Real.log_pow] at hh
    have h4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h4] at hh
    change (highCount t l : ℝ) ≤ _
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    convert hh using 1 <;> field_simp [hl] <;> ring

end TrilinearHilbert

/-!
# Stopping partition

Lemma 3.4: first-stop construction on a finite refining family. The depth is part of the cut label. No measure
or doubling assumption is
needed for the partition construction itself.

## Main declarations

* Definitions: `stopEligible`, `firstStop`, `cutLabel`.
* Results: `first_stop_le`, `first_stop_horizon`, `no_earlier_stop`, `first_stop_constant_on_cut`, `cut_fiber_eq_cell`, `refit_preserves_moment`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

variable {Ω C : Type*}

def stopEligible (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) (n : ℕ) : Prop :=
  (n ≤ T ∧ stop n (cell n x)) ∨ n = T

noncomputable def firstStop (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) : ℕ := by
  classical
  exact Nat.find (show ∃ n, stopEligible cell stop T x n from ⟨T, Or.inr rfl⟩)

theorem first_stop_eligible (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) : stopEligible cell stop T x (firstStop cell stop T x) := by
  classical
  unfold firstStop
  exact Nat.find_spec _

theorem first_stop_le (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) (n : ℕ) (h : stopEligible cell stop T x n) :
    firstStop cell stop T x ≤ n := by
  classical
  unfold firstStop
  exact Nat.find_min' _ h

theorem first_stop_horizon (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) : firstStop cell stop T x ≤ T :=
  first_stop_le cell stop T x T (Or.inr rfl)

theorem no_earlier_stop (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) (n : ℕ) (hn : n < firstStop cell stop T x) :
    ¬ stop n (cell n x) := by
  intro hs
  have hT := first_stop_horizon cell stop T x
  have h := first_stop_le cell stop T x n (Or.inl ⟨by omega, hs⟩)
  omega

/-- A whole cell at the first cut depth has the same stopping depth. Refinement is expressed by equality of finer
labels implying equality of
all coarser labels. Thus this applies to dyadic partitions too. -/
theorem first_stop_constant_on_cut
    (cell : ℕ → Ω → C) (stop : ℕ → C → Prop) (T : ℕ)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (x y : Ω) (he : cell (firstStop cell stop T x) x =
      cell (firstStop cell stop T x) y) :
    firstStop cell stop T y = firstStop cell stop T x := by
  let n := firstStop cell stop T x
  let m := firstStop cell stop T y
  have hn : stopEligible cell stop T y n := by
    rcases first_stop_eligible cell stop T x with h | h
    · exact Or.inl ⟨h.1, by rw [← he]; exact h.2⟩
    · exact Or.inr h
  have hmn : m ≤ n := first_stop_le cell stop T y n hn
  have hm : stopEligible cell stop T x m := by
    rcases first_stop_eligible cell stop T y with h | h
    · exact Or.inl ⟨h.1, by rw [href m n hmn x y he]; exact h.2⟩
    · exact Or.inr h
  exact le_antisymm hmn (first_stop_le cell stop T x m hm)

noncomputable def cutLabel (cell : ℕ → Ω → C) (stop : ℕ → C → Prop)
    (T : ℕ) (x : Ω) : ℕ × C :=
  (firstStop cell stop T x, cell (firstStop cell stop T x) x)

/-- The fibers of the cut label are exactly entire cells at their cut depth. -/
theorem cut_fiber_eq_cell (cell : ℕ → Ω → C) (stop : ℕ → C → Prop) (T : ℕ)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (x y : Ω) : cutLabel cell stop T y = cutLabel cell stop T x ↔
      cell (firstStop cell stop T x) y = cell (firstStop cell stop T x) x := by
  constructor
  · intro h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    change firstStop cell stop T y = firstStop cell stop T x at hfst
    change cell (firstStop cell stop T y) y = cell (firstStop cell stop T x) x at hsnd
    rwa [hfst] at hsnd
  · intro h
    have hn := first_stop_constant_on_cut cell stop T href x y h.symm
    simp [cutLabel, hn, h]

/-- Orthogonal refitting preserves every moment against a vector in the
projection range. This is the local identity to be summed over cut cells. -/
theorem refit_preserves_moment {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (P : X →+ X)
    (hs : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (z φ : X) (hφ : P φ = φ) : inner ℝ (P z) φ = inner ℝ z φ := by
  rw [hs, hφ]

end TrilinearHilbert

/-!
# Section 3.1 (pp. 6-7): spatial packing, and the remark after Lemma 3.1

Lemma 3.1 itself is `lemma_3_1` in `Section03/Lemma3_1_and_3_3.lean`.  This part has the statements around it.

* `spatial_packing`: if `∑_{I ∋ y} a_I ≤ A` for almost every `y ∈ J`, and all `I ⊆ J`, then `∑_I |I| a_I ≤ A |J|`.
* `packing_of_attempts`, `packing_contributions`: Lemma 3.1 for an abstract recursion `children`, generation by generation.
* `union_fraction`: several stopping requirements with fractions `ρ_a` together have the fraction `∑_a ρ_a`.
-/

namespace TrilinearHilbert.Manuscript.Packing

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

/-- **The spatial packing principle.** -/
theorem spatial_packing {ι : Type*} (J : Set ℝ) (I : Finset ι) (S : ι → Set ℝ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hSJ : ∀ i ∈ I, S i ⊆ J) (a : ι → ℝ≥0∞) (A : ℝ≥0∞)
    (h : ∀ᵐ y ∂(volume.restrict J), ∑ i ∈ I, (S i).indicator (fun _ => a i) y ≤ A) :
    ∑ i ∈ I, volume (S i) * a i ≤ A * volume J := by
  have e1 : ∀ i ∈ I, volume (S i) * a i =
      ∫⁻ y, (S i).indicator (fun _ => a i) y ∂(volume.restrict J) := by
    intro i hi
    rw [lintegral_indicator_const (hS i hi), Measure.restrict_apply (hS i hi),
      Set.inter_eq_left.mpr (hSJ i hi), mul_comm]
  rw [sum_congr rfl e1, ← lintegral_finsetSum (f := fun i y => (S i).indicator (fun _ => a i) y) I
    fun i hi => measurable_const.indicator (hS i hi)]
  calc ∫⁻ y, ∑ i ∈ I, (S i).indicator (fun _ => a i) y ∂(volume.restrict J)
      ≤ ∫⁻ _y, A ∂(volume.restrict J) := lintegral_mono_ae h
    _ = A * volume J := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- A sum over a union of finsets is at most the sum of the sums, for nonnegative terms. -/
theorem sum_biUnion_le_nn {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

section Attempts

variable {α : Type*} [DecidableEq α] (children : α → Finset α) (J : α)

/-- The roots of generation `n`. -/
def gen : ℕ → Finset α
  | 0 => {J}
  | n + 1 => (gen n).biUnion children

variable {children J} {len : α → ℝ} (hlen : ∀ R, 0 ≤ len R) {ρ : ℝ}
  (hch : ∀ R, ∑ R' ∈ children R, len R' ≤ ρ * len R)

include hlen hch in
theorem gen_sum (hρ0 : 0 ≤ ρ) (n : ℕ) : ∑ R ∈ gen children J n, len R ≤ ρ ^ n * len J := by
  induction n with
  | zero =>
    show ∑ R ∈ ({J} : Finset α), len R ≤ ρ ^ 0 * len J
    rw [sum_singleton, pow_zero, one_mul]
  | succ n ih =>
    show ∑ R ∈ (gen children J n).biUnion children, len R ≤ ρ ^ (n + 1) * len J
    calc ∑ R ∈ (gen children J n).biUnion children, len R
        ≤ ∑ R ∈ gen children J n, ∑ R' ∈ children R, len R' :=
          sum_biUnion_le_nn _ _ _ hlen
      _ ≤ ∑ R ∈ gen children J n, ρ * len R := sum_le_sum fun R _ => hch R
      _ = ρ * ∑ R ∈ gen children J n, len R := (mul_sum _ _ _).symm
      _ ≤ ρ * (ρ ^ n * len J) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * len J := by ring

theorem geom_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ n ∈ range N, ρ ^ n ≤ 1 / (1 - ρ) := by
  have hg : (∑ n ∈ range N, ρ ^ n) * (1 - ρ) = 1 - ρ ^ N := by
    linear_combination -(geom_sum_mul ρ N)
  rw [le_div_iff₀ (sub_pos.mpr hρ1)]
  have := pow_nonneg hρ0 N
  linarith

include hlen hch in
/-- **Lemma 3.1 (packing of attempts).** -/
theorem packing_of_attempts (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ n ∈ range N, ∑ R ∈ gen children J n, len R ≤ len J / (1 - ρ) := by
  calc ∑ n ∈ range N, ∑ R ∈ gen children J n, len R
      ≤ ∑ n ∈ range N, ρ ^ n * len J := sum_le_sum fun n _ => gen_sum hlen hch hρ0 n
    _ = (∑ n ∈ range N, ρ ^ n) * len J := (sum_mul _ _ _).symm
    _ ≤ 1 / (1 - ρ) * len J := mul_le_mul_of_nonneg_right (geom_le hρ0 hρ1 N) (hlen J)
    _ = len J / (1 - ρ) := by ring

include hlen hch in
/-- **Lemma 3.1, contributions.** -/
theorem packing_contributions (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {A : ℝ} (hA : 0 ≤ A)
    (contrib : α → ℝ) (hc : ∀ R, contrib R ≤ A * len R) (N : ℕ) :
    ∑ n ∈ range N, ∑ R ∈ gen children J n, contrib R ≤ A * (len J / (1 - ρ)) := by
  calc ∑ n ∈ range N, ∑ R ∈ gen children J n, contrib R
      ≤ ∑ n ∈ range N, ∑ R ∈ gen children J n, A * len R :=
        sum_le_sum fun n _ => sum_le_sum fun R _ => hc R
    _ = A * ∑ n ∈ range N, ∑ R ∈ gen children J n, len R := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
    _ ≤ A * (len J / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (packing_of_attempts hlen hch hρ0 hρ1 N) hA

end Attempts

/-- **Several stopping requirements.**  If the new roots are the union of families with
fractions `ρ_a`, the union has fraction `Σ_a ρ_a`. -/
theorem union_fraction {α : Type*} [DecidableEq α] {s : ℕ} (fam : Fin s → α → Finset α)
    {len : α → ℝ} (hlen : ∀ R, 0 ≤ len R) (ρa : Fin s → ℝ)
    (h : ∀ a R, ∑ R' ∈ fam a R, len R' ≤ ρa a * len R) (R : α) :
    ∑ R' ∈ univ.biUnion (fun a => fam a R), len R' ≤ (∑ a, ρa a) * len R := by
  calc ∑ R' ∈ univ.biUnion (fun a => fam a R), len R'
      ≤ ∑ a, ∑ R' ∈ fam a R, len R' := sum_biUnion_le_nn _ _ _ hlen
    _ ≤ ∑ a, ρa a * len R := sum_le_sum fun a _ => h a R
    _ = (∑ a, ρa a) * len R := (sum_mul _ _ _).symm

end

end TrilinearHilbert.Manuscript.Packing
