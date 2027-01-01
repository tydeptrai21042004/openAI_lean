/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section04.Lemma4_2
import TrilinearHilbert.Section04.Tools

/-!
# Lemmas 8.2, 8.4, 8.5, 8.6 and 8.10

## Contents

1. Lemma 3.5 (2): the dependence on the dimension
2. Lemma 8.2 of the manuscript (pp. 67-68)
3. Lemmas 8.5 and 8.6 of the manuscript, exactly as printed (pp. 69-70)
4. Lemmas 8.4 and 8.10 of the manuscript (pp. 67-75)
5. Height separated chain
-/

/-!
# Lemma 3.5 (2): the dependence on the dimension

An example shows that the factor in the dimension cannot be omitted.

## Main declarations

* Definitions: `logWindow`.
* Results: `two_scale_windows`, `no_dimension_free_width`, `real_interval_integer_count`, `corrected_packet_count`.
-/

namespace TrilinearHilbert
open scoped BigOperators

def logWindow (v n L : ℤ) : Prop := 0 ≤ v - n ∧ v - n ≤ L

/-- Two values of logarithmic magnitudes 0 and 3L give disjoint scale
windows, each containing L+1 integers. They correspond to the rational
coordinate evaluations of (1, 2^(3L)) at height 2. -/
theorem two_scale_windows (L : ℕ) (hL : 0 < L) :
    ∃ S : Finset ℤ, S.card = 2 * (L+1) ∧
      ∀ n ∈ S, logWindow 0 n L ∨ logWindow (3*(L:ℤ)) n L := by
  let A := Finset.Icc (-(L:ℤ)) 0
  let B := Finset.Icc (2*(L:ℤ)) (3*(L:ℤ))
  have hA : A.card = L+1 := by
    dsimp [A]
    rw [Int.card_Icc]
    omega
  have hB : B.card = L+1 := by
    dsimp [B]
    rw [Int.card_Icc]
    omega
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  refine ⟨A ∪ B, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hA, hB]; omega
  · intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · left
      have h := Finset.mem_Icc.mp hn
      unfold logWindow
      omega
    · right
      have h := Finset.mem_Icc.mp hn
      unfold logWindow
      omega

/-- No fixed additive constant can give a hypothetical coefficient one in
front of the logarithmic annulus width, even for d=B=2. -/
theorem no_dimension_free_width (K : ℕ) :
    ∃ L : ℕ, ∃ S : Finset ℤ,
      K+L+1 < S.card ∧
      ∀ n ∈ S, logWindow 0 n L ∨ logWindow (3*(L:ℤ)) n L := by
  obtain ⟨S, hS, hs⟩ := two_scale_windows (K+1) (by omega)
  exact ⟨K+1, S, by omega, hs⟩

/-- The integer points of a real interval have cardinal at most width+1. Using rounded endpoints rather than a
bounded search range is essential. -/
theorem real_interval_integer_count (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc (Int.ceil a) (Int.floor b)).card : ℝ) ≤ b-a+1 := by
  rw [Int.card_Icc]
  have heq : Int.floor b - Int.ceil a + 1 = Int.floor b + 1 - Int.ceil a := by omega
  try simp only [heq]
  have hlo : a ≤ (Int.ceil a : ℝ) := Int.le_ceil a
  have hhi : (Int.floor b : ℝ) ≤ b := Int.floor_le b
  by_cases h : 0 ≤ Int.floor b + 1 - Int.ceil a
  · have hz : (((Int.floor b + 1 - Int.ceil a).toNat : ℕ) : ℤ) =
        Int.floor b + 1 - Int.ceil a := Int.toNat_of_nonneg h
    have hzR : (((Int.floor b + 1 - Int.ceil a).toNat : ℕ) : ℝ) =
        (Int.floor b : ℝ) + 1 - (Int.ceil a : ℝ) := by exact_mod_cast hz
    rw [hzR]
    linarith
  · have hz : (Int.floor b + 1 - Int.ceil a).toNat = 0 := by omega
    rw [hz, Nat.cast_zero]
    linarith

/-- Corrected integer-scale estimate, with the width paid once per packet. This applies to every finite subset of
scales, hence to the entire set by
the finite cover. The input intervals are in log-base-two coordinates. -/
theorem corrected_packet_count {I : Type*} (P : Finset I)
    (a b : I → ℝ) (W U : ℝ) (S : Finset ℤ)
    (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hab : ∀ i ∈ P, a i ≤ b i)
    (hw : ∀ i ∈ P, b i-a i ≤ W+U)
    (hcover : ∀ n ∈ S, ∃ i ∈ P, a i ≤ (n:ℝ) ∧ (n:ℝ) ≤ b i) :
    (S.card : ℝ) ≤ (P.card : ℝ)*(W+U+1) := by
  classical
  let F (i : I) := Finset.Icc (Int.ceil (a i)) (Int.floor (b i))
  have hs : S ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨i, hi, ha, hb⟩ := hcover n hn
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Int.ceil_le.mpr ha
    · exact Int.le_floor.mpr hb
  have hc : (S.card : ℝ) ≤ ∑ i ∈ P, ((F i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (finite_biUnion_card_le_sum P F)
  calc
    _ ≤ ∑ i ∈ P, ((F i).card : ℝ) := hc
    _ ≤ ∑ _i ∈ P, (W+U+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := real_interval_integer_count (a i) (b i) (hab i hi)
      dsimp [F]
      linarith [hw i hi]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end TrilinearHilbert

/-!
# Lemma 8.2 of the manuscript (pp. 67-68)

* `exceptional_blocks`: a primary is exceptional in at most `4 d` blocks of a path,
  where `d` is the dimension of its parameter vector `Θ`.
* `tiny_of_mem`: at a nonexceptional block every vector of height at most `H` in the
  rational span of the tiny vectors is itself tiny.

The paper covers the logarithms of the evaluations by `d` packets (Lemma 3.5) and
counts block starts near each packet.  Here one block in four is considered: the
witnesses of two such blocks are separated by the factor that forces linear
independence (`separated_card`, the argument of Lemma 3.5), so there are at most `d`
of them in each residue class.  The hypothesis `(d C + 1) T² ≤ 2^K` is the condition
`K ≥ W + 2 log₂ T` of p. 67.
-/

namespace TrilinearHilbert.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I]

/-- The evaluation `a · Θ`. -/
def ev (Θ : I → ℝ) (a : I → ℚ) : ℝ := ∑ i, (a i : ℝ) * Θ i

theorem ev_comb {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (Θ : I → ℝ) {n : ℕ} (b : Fin n → ℚ) (w : Fin n → V) :
    ev Θ (φ (∑ j, b j • w j)) = ∑ j, (b j : ℝ) * ev Θ (φ (w j)) := by
  have h : ∀ i, φ (∑ j, b j • w j) i = ∑ j, b j * φ (w j) i := by
    intro i
    rw [map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrFun (map_smul φ (b j) (w j)) i
  unfold ev
  calc ∑ i, ((φ (∑ j, b j • w j) i : ℚ) : ℝ) * Θ i
      = ∑ i, ∑ j, (b j : ℝ) * ((φ (w j) i : ℝ) * Θ i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [h i]
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, (b j : ℝ) * ((φ (w j) i : ℝ) * Θ i) := sum_comm
    _ = ∑ j, (b j : ℝ) * ∑ i, (φ (w j) i : ℝ) * Θ i :=
        sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- A combination with at most `d` coefficients of size at most `C`. -/
theorem comb_bound {n d : ℕ} (hn : n ≤ d) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (b : Fin n → ℚ) (x : Fin n → ℝ) (hb : ∀ j, |(b j : ℝ)| ≤ C) (hx : ∀ j, |x j| ≤ t) :
    |∑ j, (b j : ℝ) * x j| ≤ (d : ℝ) * C * t := by
  have hn' : (n : ℝ) ≤ d := by exact_mod_cast hn
  calc |∑ j, (b j : ℝ) * x j| ≤ ∑ j, |(b j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, C * t := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hb j) (hx j) (abs_nonneg _) hC
    _ = (n : ℝ) * (C * t) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (C * t) := mul_le_mul_of_nonneg_right hn' (mul_nonneg hC ht)
    _ = (d : ℝ) * C * t := by ring

/-- The separation factor that forces independence. -/
def sepC (I : Type*) [Fintype I] (H : ℕ) : ℝ :=
  (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) + 1

/-- **Separated evaluations are independent** (the core of Lemma 3.5): vectors of height
at most `H` whose nonzero evaluations increase by factors above `sepC` number at most
the dimension. -/
theorem separated_card {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (v : ℕ → I → ℚ) (s : Finset ℕ) :
    (∀ i ∈ s, VH H (v i)) → (∀ i ∈ s, 0 < |ev Θ (v i)|) →
    (∀ i ∈ s, ∀ j ∈ s, i < j → sepC I H * |ev Θ (v i)| < |ev Θ (v j)|) →
    s.card ≤ Fintype.card I := by
  intro h1 h2 h3
  have key : s.card ≤ Module.finrank ℚ (Submodule.span ℚ (v '' (s : Set ℕ))) := by
    revert h1 h2 h3
    induction s using Finset.induction_on_max with
    | empty =>
      intro _ _ _
      rw [card_empty]
      exact Nat.zero_le _
    | insert a s hmax ih =>
      intro h1 h2 h3
      have ha : a ∉ s := fun h => lt_irrefl _ (hmax a h)
      have ih' := ih (fun i hi => h1 i (mem_insert_of_mem hi))
        (fun i hi => h2 i (mem_insert_of_mem hi))
        (fun i hi j hj => h3 i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      have hnot : v a ∉ Submodule.span ℚ (v '' (s : Set ℕ)) := by
        intro hmem
        obtain ⟨n, w, b, q, c, hn, hw, hsum, _, _, _, hb⟩ :=
          bounded_combination (LinearMap.id : (I → ℚ) →ₗ[ℚ] (I → ℚ)) (fun _ _ h => h) hH
            (v '' (s : Set ℕ)) (by
              rintro _ ⟨i, hi, rfl⟩
              exact h1 i (mem_insert_of_mem (mem_coe.mp hi)))
            (h1 a (mem_insert_self _ _)) hmem
        have hX := h2 a (mem_insert_self _ _)
        have hC0 : (0 : ℝ) ≤ (cst (Fintype.card I) H : ℝ) := Nat.cast_nonneg _
        have hM : 0 < sepC I H := by
          have : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hC0
          unfold sepC
          linarith
        -- every earlier evaluation is below `X / sepC`
        have hsmall : ∀ j, |ev Θ (w j)| ≤ |ev Θ (v a)| / sepC I H := by
          intro j
          obtain ⟨i, hi, hiw⟩ := hw j
          have hi' := mem_coe.mp hi
          have h := h3 i (mem_insert_of_mem hi') a (mem_insert_self _ _) (hmax i hi')
          rw [← hiw, le_div_iff₀ hM, mul_comm]
          exact h.le
        have hb' : ∀ j, |(b j : ℝ)| ≤ (cst (Fintype.card I) H : ℝ) := by
          intro j
          exact_mod_cast hb j
        have e : ev Θ (v a) = ∑ j, (b j : ℝ) * ev Θ (w j) := by
          have h := ev_comb (LinearMap.id : (I → ℚ) →ₗ[ℚ] (I → ℚ)) Θ b w
          rw [hsum] at h
          exact h
        have hle : |∑ j, (b j : ℝ) * ev Θ (w j)| ≤ (Fintype.card I : ℝ) *
            (cst (Fintype.card I) H : ℝ) * (|ev Θ (v a)| / sepC I H) :=
          comb_bound hn hC0 (div_nonneg hX.le hM.le) b (fun j => ev Θ (w j)) hb' hsmall
        rw [← e] at hle
        -- `sepC * X ≤ (sepC - 1) * X`
        have hmul := mul_le_mul_of_nonneg_left hle hM.le
        have e2 : sepC I H * ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) *
            (|ev Θ (v a)| / sepC I H)) =
            (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)| := by
          have e0 : sepC I H * ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) *
              (|ev Θ (v a)| / sepC I H)) = (sepC I H * (sepC I H)⁻¹) *
              ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)|) := by
            rw [div_eq_mul_inv]
            ring
          rw [e0, mul_inv_cancel₀ hM.ne', one_mul]
        rw [e2] at hmul
        have e3 : sepC I H * |ev Θ (v a)| =
            (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)| +
              |ev Θ (v a)| := by
          unfold sepC
          ring
        linarith
      have hsub : v '' (s : Set ℕ) ⊆ v '' ((insert a s : Finset ℕ) : Set ℕ) :=
        Set.image_mono fun i hi => mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hi))
      have hlt : Submodule.span ℚ (v '' (s : Set ℕ)) <
          Submodule.span ℚ (v '' ((insert a s : Finset ℕ) : Set ℕ)) := by
        refine lt_of_le_of_ne (Submodule.span_mono hsub) fun he => hnot ?_
        rw [he]
        exact Submodule.subset_span ⟨a, mem_coe.mpr (mem_insert_self _ _), rfl⟩
      have hrank := Submodule.finrank_lt_finrank_of_lt hlt
      rw [card_insert_of_notMem ha]
      omega
  refine key.trans ((Submodule.finrank_le _).trans ?_)
  rw [Module.finrank_fintype_fun_eq_card]

/-! ### The gap and the tiny space -/

/-- The nonexceptional alternative (23). -/
def Gap (H : ℕ) (T rv rt : ℝ) (Θ : I → ℝ) : Prop :=
  ∀ a : I → ℚ, VH H a → |ev Θ a| ≤ T⁻¹ / rv ∨ T / rt ≤ |ev Θ a|

/-- `K_rat`: the rational span of the tiny vectors of height at most `H`. -/
def tinySpan {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (H : ℕ) (T rv : ℝ) (Θ : I → ℝ) : Submodule ℚ V :=
  Submodule.span ℚ {a | VH H (φ a) ∧ |ev Θ (φ a)| ≤ T⁻¹ / rv}

theorem mem_tinySpan {V : Type*} [AddCommGroup V] [Module ℚ V] {φ : V →ₗ[ℚ] (I → ℚ)}
    {H : ℕ} {T rv : ℝ} {Θ : I → ℝ} {a : V} (h1 : VH H (φ a))
    (h2 : |ev Θ (φ a)| ≤ T⁻¹ / rv) : a ∈ tinySpan φ H T rv Θ := by
  unfold tinySpan
  exact Submodule.subset_span ⟨h1, h2⟩

/-- **Lemma 8.2, second assertion.** -/
theorem tiny_of_mem {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H) {T rv rt : ℝ} {Θ : I → ℝ}
    (hrt : 0 < rt) (hrv : rt ≤ rv) (hT : sepC I H ≤ T) (hgap : Gap H T rv rt Θ) {a : V}
    (ha : VH H (φ a)) (hmem : a ∈ tinySpan φ H T rv Θ) : |ev Θ (φ a)| ≤ T⁻¹ / rv := by
  have hC0 : (0 : ℝ) ≤ (cst (Fintype.card I) H : ℝ) := Nat.cast_nonneg _
  have hdC : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) hC0
  have hT' : (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) + 1 ≤ T := hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hrv0 : 0 < rv := hrt.trans_le hrv
  have ht0 : 0 < T⁻¹ / rv := div_pos (inv_pos.mpr hT0) hrv0
  obtain ⟨n, w, b, q, c, hn, hw, hsum, _, _, _, hb⟩ :=
    bounded_combination φ hφ hH {v | VH H (φ v) ∧ |ev Θ (φ v)| ≤ T⁻¹ / rv}
      (fun v hv => hv.1) ha hmem
  have hb' : ∀ j, |(b j : ℝ)| ≤ (cst (Fintype.card I) H : ℝ) := by
    intro j
    exact_mod_cast hb j
  have hle : |∑ j, (b j : ℝ) * ev Θ (φ (w j))| ≤ (Fintype.card I : ℝ) *
      (cst (Fintype.card I) H : ℝ) * (T⁻¹ / rv) :=
    comb_bound hn hC0 ht0.le b (fun j => ev Θ (φ (w j))) hb' fun j => (hw j).2
  rw [← ev_comb φ Θ b w, hsum] at hle
  rcases hgap (φ a) ha with h | h
  · exact h
  · exfalso
    have h1 : (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * (T⁻¹ / rv) <
        T * (T⁻¹ / rv) := mul_lt_mul_of_pos_right (by linarith) ht0
    have h2 : T * (T⁻¹ / rv) = rv⁻¹ := by
      rw [← mul_div_assoc, mul_inv_cancel₀ hT0.ne', one_div]
    have h3 : rv⁻¹ ≤ rt⁻¹ := inv_anti₀ hrt hrv
    have h4 : rt⁻¹ ≤ T / rt := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hrt.le) hT1
    linarith

/-! ### The number of exceptional blocks -/

/-- The length of an interval at depth `s`. -/
def scale (r0 : ℝ) (s : ℤ) : ℝ := r0 * (2 : ℝ) ^ (-s)

theorem scale_pos {r0 : ℝ} (h : 0 < r0) (s : ℤ) : 0 < scale r0 s :=
  mul_pos h (zpow_pos two_pos _)

/-- Moving at least `K` depths down divides the length by at least `2^K`. -/
theorem scale_ratio {r0 : ℝ} (h : 0 < r0) (K : ℕ) {s t : ℤ} (hst : s + K ≤ t) :
    (2 : ℝ) ^ K * scale r0 t ≤ scale r0 s := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have e : (2 : ℝ) ^ K * scale r0 t = r0 * (2 : ℝ) ^ ((K : ℤ) + -t) := by
    unfold scale
    rw [zpow_add₀ h2, zpow_natCast]
    ring
  rw [e]
  unfold scale
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ one_le_two (by omega)) h.le

/-- **Lemma 8.2, first assertion.**  The blocks start at `b₀ + i K`; block `i` uses the
depths `v = b - 2K` and `t = b + K`. -/
theorem exceptional_blocks {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {r0 T : ℝ} (hr0 : 0 < r0)
    (hT : 0 < T) (b0 : ℤ) (K : ℕ) (hK : sepC I H * T ^ 2 ≤ 2 ^ K) (m : ℕ) :
    ((range m).filter fun i : ℕ => ¬ Gap H T (scale r0 (b0 + i * K - 2 * K))
      (scale r0 (b0 + i * K + K)) Θ).card ≤ 4 * Fintype.card I := by
  set X := (range m).filter fun i : ℕ => ¬ Gap H T (scale r0 (b0 + i * K - 2 * K))
      (scale r0 (b0 + i * K + K)) Θ with hX
  -- a witness for every exceptional block
  have hwit : ∀ i : ℕ, ∃ a : I → ℚ, i ∈ X → VH H a ∧
      T⁻¹ / scale r0 (b0 + i * K - 2 * K) < |ev Θ a| ∧
        |ev Θ a| < T / scale r0 (b0 + i * K + K) := by
    intro i
    by_cases hi : i ∈ X
    · have h := (mem_filter.mp hi).2
      unfold Gap at h
      push_neg at h
      obtain ⟨a, h1, h2, h3⟩ := h
      exact ⟨a, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose a ha using hwit
  -- one residue class
  have hclass : ∀ ρ ∈ range 4, (X.filter fun i => i % 4 = ρ).card ≤ Fintype.card I := by
    intro ρ _
    refine separated_card hH Θ a _ ?_ ?_ ?_
    · intro i hi
      exact (ha i (mem_filter.mp hi).1).1
    · intro i hi
      refine lt_trans ?_ (ha i (mem_filter.mp hi).1).2.1
      exact div_pos (inv_pos.mpr hT) (scale_pos hr0 _)
    · intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      have h4 : i + 4 ≤ j := by omega
      have h4' : (i : ℤ) + 4 ≤ (j : ℤ) := by exact_mod_cast h4
      have hKz : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg _
      have hprod : ((i : ℤ) + 4) * K ≤ (j : ℤ) * K := mul_le_mul_of_nonneg_right h4' hKz
      have hst : (b0 + i * K + K) + K ≤ b0 + (j : ℤ) * K - 2 * K := by linarith
      have hratio := scale_ratio hr0 K hst
      have hvi := (ha i hi1).2.2
      have hvj := (ha j hj1).2.1
      set ri := scale r0 (b0 + i * K + K)
      set rj := scale r0 (b0 + (j : ℤ) * K - 2 * K)
      have hri : 0 < ri := scale_pos hr0 _
      have hrj : 0 < rj := scale_pos hr0 _
      have hM : 0 < sepC I H := by
        have h : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        unfold sepC
        linarith
      have h5 : sepC I H * T ^ 2 * rj ≤ ri :=
        (mul_le_mul_of_nonneg_right hK hrj.le).trans hratio
      have h6 : sepC I H * (T / ri) ≤ T⁻¹ / rj := by
        rw [← mul_div_assoc, div_le_div_iff₀ hri hrj]
        have h7 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hT.le)
        have h8 : T⁻¹ * (sepC I H * T ^ 2 * rj) = sepC I H * T * rj := by
          have e0 : T⁻¹ * (sepC I H * T ^ 2 * rj) = (T⁻¹ * T) * (sepC I H * T * rj) := by ring
          rw [e0, inv_mul_cancel₀ hT.ne', one_mul]
        rw [h8] at h7
        exact h7
      exact ((mul_lt_mul_of_pos_left hvi hM).trans_le h6).trans hvj
  have hmaps : (X : Set ℕ).MapsTo (fun i => i % 4) ((range 4 : Finset ℕ) : Set ℕ) := by
    intro i _
    exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [card_eq_sum_card_fiberwise hmaps]
  have h := sum_le_card_nsmul (range 4) (fun ρ => (X.filter fun i => i % 4 = ρ).card)
    (Fintype.card I) hclass
  rw [card_range, smul_eq_mul] at h
  exact h

end

end TrilinearHilbert.Manuscript.Tiny

/-!
# Lemmas 8.5 and 8.6 of the manuscript, exactly as printed (pp. 69-70)

This part depends on Mathlib only.

* `entry_rank_summation` is Lemma 8.5 (first inequality), with a real cap `M`.
* `harmonic_le_one_add_log` is Lemma 8.5 (second inequality).
* `bad_density_chains` is Lemma 8.6 *as printed*.  The manuscript assumes
  `P i h ⊆ C i h ⊆ P (i+1) h` only for `i < N`; nothing relates `P N h` and
  `C N h` at the last position.  Its proof sums `c_{i,h} - p_{i,h}` over all `i`,
  including the last one, which needs `P N h ⊆ C N h`.  That inclusion is not
  needed for the conclusion: the last position is charged the trivial bound one
  per height, and this unit is recovered because the integer part of the base-1.1
  logarithm of a cardinality skips the values `1, ..., 6`.

Positions are indexed `0, ..., N-1` instead of `1, ..., N`.
-/

namespace TrilinearHilbert.Manuscript

open Finset

/-- `H_n = ∑_{r=1}^n 1/r`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ r ∈ range n, 1 / ((r : ℝ) + 1)

theorem harm_nonneg (n : ℕ) : 0 ≤ harm n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_mono {a b : ℕ} (h : a ≤ b) : harm a ≤ harm b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [harm_succ]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The block `a+1, ..., b` contributes at least `(b-a)/b` to `H_b`. -/
theorem harm_block {a b : ℕ} (hab : a ≤ b) :
    ((b : ℝ) - a) * (1 / (b : ℝ)) ≤ harm b - harm a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [harm_succ]
    push_cast
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have han : (a : ℝ) ≤ n := by exact_mod_cast hn
    have key : ((n : ℝ) - a) * (1 / ((n : ℝ) + 1)) ≤ ((n : ℝ) - a) * (1 / (n : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have : a = 0 := by omega
        subst this
        simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact one_div_le_one_div_of_le hn0 (by linarith)
    have : ((n : ℝ) + 1 - a) * (1 / ((n : ℝ) + 1)) =
        ((n : ℝ) - a) * (1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by ring
    rw [this]
    linarith

/-- Second assertion of Lemma 8.5, for a natural cap. -/
theorem harm_le_log (n : ℕ) (hn : 1 ≤ n) : harm n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harm]
  | succ n hn ih =>
    rw [harm_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
    rw [Real.log_div hn0.ne' hn1.ne'] at h
    have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [he] at h
    push_cast
    linarith

/-- Second assertion of Lemma 8.5 with a real cap `M ≥ 1`. -/
theorem harmonic_le_one_add_log (M : ℝ) (hM : 1 ≤ M) :
    harm ⌊M⌋₊ ≤ 1 + Real.log M := by
  have h1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
  have h0 : (0 : ℝ) < (⌊M⌋₊ : ℝ) := by exact_mod_cast h1
  have hle : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
  have := harm_le_log _ h1
  have := Real.log_le_log h0 hle
  linarith

section EntryRank

variable {α : Type*} [DecidableEq α]

/-- First-entry weights: a label that enters an increasing chain at time `t`
receives weight `1/|S t|`; the total weight is at most a harmonic number. -/
theorem entry_weight (S : ℕ → Finset α) (n : ℕ)
    (hm : ∀ t < n, S t ⊆ S (t + 1)) (hne : ∀ t ≤ n, (S t).Nonempty) :
    ∃ w : α → ℝ, (∀ a, 0 ≤ w a) ∧
      (∀ t ≤ n, ∀ a ∈ S t, 1 / ((S t).card : ℝ) ≤ w a) ∧
      ∑ a ∈ S n, w a ≤ harm (S n).card := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1 / ((S 0).card : ℝ), fun _ => by positivity, ?_, ?_⟩
    · intro t ht a _
      have : t = 0 := by omega
      subst this
      exact le_rfl
    · have h := harm_block (Nat.zero_le (S 0).card)
      have h0 : harm 0 = 0 := by simp [harm]
      show ∑ _a ∈ S 0, 1 / ((S 0).card : ℝ) ≤ harm (S 0).card
      rw [sum_const, nsmul_eq_mul]
      rw [h0, Nat.cast_zero, sub_zero, sub_zero] at h
      exact h
  | succ n ih =>
    obtain ⟨w, hw0, hw1, hw2⟩ := ih (fun t ht => hm t (by omega)) (fun t ht => hne t (by omega))
    have hsub := hm n (by omega)
    have hcard : (S n).card ≤ (S (n + 1)).card := card_le_card hsub
    have hpos : (0 : ℝ) < (S n).card := by exact_mod_cast card_pos.mpr (hne n (by omega))
    refine ⟨fun a => if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ), ?_, ?_, ?_⟩
    · intro a
      dsimp only
      split_ifs
      · exact hw0 a
      · positivity
    · intro t ht a ha
      dsimp only
      rcases Nat.lt_or_ge n t with h | h
      · have : t = n + 1 := by omega
        subst this
        split_ifs with hh
        · refine le_trans ?_ (hw1 n le_rfl a hh)
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast hcard)
        · exact le_rfl
      · have hmono : ∀ k, t ≤ k → k ≤ n → S t ⊆ S k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => intro _; exact Subset.rfl
          | succ k _ ihk => intro hkn; exact (ihk (by omega)).trans (hm k (by omega))
        rw [if_pos (hmono n h le_rfl ha)]
        exact hw1 t h a ha
    · show ∑ a ∈ S (n + 1), (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) ≤
        harm (S (n + 1)).card
      have hsplit : ∑ a ∈ S (n + 1) \ S n,
            (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) +
          ∑ a ∈ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) =
          ∑ a ∈ S (n + 1), (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) :=
        sum_sdiff hsub
      rw [← hsplit]
      have h1 : ∑ a ∈ S (n + 1) \ S n, (if a ∈ S n then w a else
          1 / ((S (n + 1)).card : ℝ)) =
          (((S (n + 1)).card : ℝ) - (S n).card) * (1 / ((S (n + 1)).card : ℝ)) := by
        calc ∑ a ∈ S (n + 1) \ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ))
            = ∑ _a ∈ S (n + 1) \ S n, 1 / ((S (n + 1)).card : ℝ) :=
              sum_congr rfl fun a ha => if_neg (mem_sdiff.mp ha).2
          _ = _ := by
              rw [sum_const, card_sdiff_of_subset hsub, nsmul_eq_mul, Nat.cast_sub hcard]
      have h2 : ∑ a ∈ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) =
          ∑ a ∈ S n, w a := sum_congr rfl fun a ha => if_pos ha
      rw [h1, h2]
      have := harm_block hcard
      linarith

/-- **Lemma 8.5** (entry-rank summation), first assertion.  `T` nonempty sets,
increasing in time, of cardinality at most the real number `M`; `X t ⊆ S t`, and
every label belongs to at most `A` of the sets `X t`. -/
theorem entry_rank_summation (S X : ℕ → Finset α) (T : ℕ) (M A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ t, t + 1 < T → S t ⊆ S (t + 1)) (hne : ∀ t < T, (S t).Nonempty)
    (hc : ∀ t < T, ((S t).card : ℝ) ≤ M) (hX : ∀ t < T, X t ⊆ S t)
    (hinc : ∀ a, (((range T).filter fun t => a ∈ X t).card : ℝ) ≤ A) :
    ∑ t ∈ range T, ((X t).card : ℝ) / (S t).card ≤ A * harm ⌊M⌋₊ := by
  rcases T with _ | n
  · simpa using mul_nonneg hA (harm_nonneg _)
  obtain ⟨w, hw0, hw1, hw2⟩ := entry_weight S n (fun t ht => hm t (by omega))
    (fun t ht => hne t (by omega))
  have hmono : ∀ t ≤ n, S t ⊆ S n := by
    intro t ht
    have : ∀ k, t ≤ k → k ≤ n → S t ⊆ S k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact Subset.rfl
      | succ k _ ihk => intro hkn; exact (ihk (by omega)).trans (hm k (by omega))
    exact this n ht le_rfl
  have h1 : ∀ t ∈ range (n + 1), ((X t).card : ℝ) / (S t).card ≤
      ∑ a ∈ S n, if a ∈ X t then w a else 0 := by
    intro t ht
    have ht' : t < n + 1 := mem_range.mp ht
    have hsub : X t ⊆ S n := (hX t ht').trans (hmono t (by omega))
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    calc ((X t).card : ℝ) / (S t).card = ∑ _a ∈ X t, 1 / ((S t).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ X t, w a := sum_le_sum fun a ha => hw1 t (by omega) a (hX t ht' ha)
  calc ∑ t ∈ range (n + 1), ((X t).card : ℝ) / (S t).card
      ≤ ∑ t ∈ range (n + 1), ∑ a ∈ S n, (if a ∈ X t then w a else 0) := sum_le_sum h1
    _ = ∑ a ∈ S n, (((range (n + 1)).filter fun t => a ∈ X t).card : ℝ) * w a := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S n, A * w a :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hinc a) (hw0 a)
    _ = A * ∑ a ∈ S n, w a := by rw [mul_sum]
    _ ≤ A * harm ⌊M⌋₊ := by
        refine mul_le_mul_of_nonneg_left (hw2.trans (harm_mono ?_)) hA
        exact Nat.le_floor (hc n (by omega))

end EntryRank

/-! ### The floor logarithm -/

/-- `⌊log_{1.1} n⌋`. -/
noncomputable def flog (n : ℕ) : ℤ := ⌊Real.logb (11 / 10) (n : ℝ)⌋

theorem flog_one : flog 1 = 0 := by simp [flog]

theorem flog_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : flog a ≤ flog b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact Int.floor_mono
    (Real.logb_le_logb_of_le (by norm_num) ha' (by exact_mod_cast hab))

/-- The first value after zero is far larger than one; two suffices here. -/
theorem two_le_flog {a : ℕ} (ha : 2 ≤ a) : 2 ≤ flog a := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  refine Int.le_floor.mpr ?_
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  have : ((11 : ℝ) / 10) ^ (((2 : ℤ) : ℝ)) = 121 / 100 := by
    rw [Real.rpow_intCast]
    norm_num
  rw [this]
  linarith

theorem flog_le_cap {a : ℕ} {M : ℝ} (ha : 1 ≤ a) (hM : (a : ℝ) ≤ M) :
    flog a ≤ ⌊Real.logb (11 / 10) M⌋ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) ha' hM)

/-- The compressed rank, which removes the unused value one. -/
noncomputable def rk (n : ℕ) : ℝ := ((max (flog n - 1) 0 : ℤ) : ℝ)

theorem rk_nonneg (n : ℕ) : 0 ≤ rk n := by
  have h : (0 : ℤ) ≤ max (flog n - 1) 0 := le_max_right _ _
  unfold rk
  exact_mod_cast h

theorem rk_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : rk a ≤ rk b := by
  have h0 := flog_mono ha hab
  have h : max (flog a - 1) 0 ≤ max (flog b - 1) 0 := max_le_max (by omega) le_rfl
  unfold rk
  exact_mod_cast h

theorem rk_gap {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hne : flog a ≠ flog b) :
    rk a + 1 ≤ rk b := by
  have hmono := flog_mono ha hab
  have hlt : flog a < flog b := lt_of_le_of_ne hmono hne
  have hb : 2 ≤ b := by
    by_contra h
    have h1 : a = b := by omega
    exact hne (by rw [h1])
  have hb2 := two_le_flog hb
  have h3 : max (flog a - 1) 0 + 1 ≤ max (flog b - 1) 0 := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have h1 : a = 1 := by omega
      subst h1
      rw [flog_one]
      omega
    · have := two_le_flog h
      omega
  unfold rk
  exact_mod_cast h3

theorem rk_le_cap {a : ℕ} {M : ℝ} (ha : 1 ≤ a) (haM : (a : ℝ) ≤ M) (hM : 2 ≤ M) :
    rk a ≤ (⌊Real.logb (11 / 10) M⌋ : ℝ) - 1 := by
  have h1 := flog_le_cap ha haM
  have h2 : (2 : ℤ) ≤ ⌊Real.logb (11 / 10) M⌋ :=
    (two_le_flog le_rfl).trans (flog_le_cap (a := 2) (by norm_num) (by simpa using hM))
  have h3 : max (flog a - 1) 0 ≤ ⌊Real.logb (11 / 10) M⌋ - 1 := by omega
  unfold rk
  exact_mod_cast h3

/-! ### Two telescoping bounds -/

theorem lag_telescope (p : ℕ → ℝ) (D H : ℕ) (K : ℝ)
    (h0 : ∀ h < D, 0 ≤ p h) (h1 : ∀ h < D, p (H + h) ≤ K) :
    ∑ h ∈ range H, (p (h + D) - p h) ≤ D * K := by
  have e1 := sum_range_add p H D
  have e2 := sum_range_add p D H
  rw [Nat.add_comm D H] at e2
  have e3 : ∑ h ∈ range H, p (h + D) = ∑ h ∈ range H, p (D + h) :=
    sum_congr rfl fun h _ => by rw [Nat.add_comm]
  have b0 : 0 ≤ ∑ h ∈ range D, p h := sum_nonneg fun h hh => h0 h (mem_range.mp hh)
  have b1 : ∑ h ∈ range D, p (H + h) ≤ D * K := by
    have := sum_le_card_nsmul (range D) (fun h => p (H + h)) K
      (fun h hh => h1 h (mem_range.mp hh))
    simpa using this
  rw [sum_sub_distrib, e3]
  linarith

theorem position_telescope (p c : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (h0 : 0 ≤ p 0) (hK : p n ≤ K) (hcp : ∀ i < n, c i ≤ p (i + 1)) :
    ∑ i ∈ range n, (c i - p i) ≤ K := by
  have h : ∑ i ∈ range n, (c i - p i) ≤ ∑ i ∈ range n, (p (i + 1) - p i) :=
    sum_le_sum fun i hi => by linarith [hcp i (mem_range.mp hi)]
  rw [sum_range_sub] at h
  linarith

/-! ### Lemma 8.6 -/

section BadDensity

variable {α : Type*} [DecidableEq α]

/-- The badness predicate of Lemma 8.6 at position `i` and height `h`. -/
def BadHeight (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α) (D : ℕ) (β : ℝ)
    (i h : ℕ) : Prop :=
  h < D ∨ flog (P i (h - D)).card ≠ flog (C i h).card ∨
    β < (((X i ∪ Y i h) ∩ C i h).card : ℝ) / (C i h).card

/-- Pointwise control of one bad incidence by the two budgets. -/
theorem bad_pointwise {Po Pn C X Y : Finset α} {β : ℝ} (hβ : 0 < β)
    (hne : Po.Nonempty) (h1 : Po ⊆ Pn) (h2 : Pn ⊆ C)
    (hbad : flog Po.card ≠ flog C.card ∨ β < (((X ∪ Y) ∩ C).card : ℝ) / C.card) :
    1 ≤ (rk Pn.card - rk Po.card) + β⁻¹ * ((((Y \ X) ∩ C).card : ℝ) / C.card) +
      ((rk C.card - rk Pn.card) + β⁻¹ * (((X ∩ C).card : ℝ) / C.card)) := by
  have hpo : 1 ≤ Po.card := card_pos.mpr hne
  have hon := card_le_card h1
  have hnc := card_le_card h2
  have m1 := rk_mono hpo hon
  have m2 := rk_mono (hpo.trans hon) hnc
  have hy : 0 ≤ β⁻¹ * ((((Y \ X) ∩ C).card : ℝ) / C.card) := by positivity
  have hx : 0 ≤ β⁻¹ * (((X ∩ C).card : ℝ) / C.card) := by positivity
  rcases hbad with h | h
  · have := rk_gap hpo (hon.trans hnc) h
    linarith
  · have hu : (((X ∪ Y) ∩ C).card : ℝ) ≤ ((X ∩ C).card : ℝ) + (((Y \ X) ∩ C).card : ℝ) := by
      have hs : (X ∪ Y) ∩ C ⊆ (X ∩ C) ∪ ((Y \ X) ∩ C) := by
        intro a ha
        simp only [mem_inter, mem_union, mem_sdiff] at ha ⊢
        tauto
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    have hd := div_le_div_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) C.card)
    rw [add_div] at hd
    have h3 : β⁻¹ * β ≤ β⁻¹ * (((X ∩ C).card : ℝ) / C.card +
        (((Y \ X) ∩ C).card : ℝ) / C.card) :=
      mul_le_mul_of_nonneg_left (h.le.trans hd) (inv_nonneg.mpr hβ.le)
    rw [inv_mul_cancel₀ hβ.ne', mul_add] at h3
    linarith

/-- **Lemma 8.6** (bad-density chains), exactly as printed in the manuscript. -/
theorem bad_density_chains (N J D : ℕ) (M δ β A B : ℝ)
    (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α)
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hD : 1 ≤ D) (hDJ : D ≤ J) (hM : 1 ≤ M) (hA : 0 ≤ A)
    -- nonempty sets of cardinality at most `M`
    (hPne : ∀ i < N, ∀ h ≤ J, (P i h).Nonempty) (hCne : ∀ i < N, ∀ h ≤ J, (C i h).Nonempty)
    (hPM : ∀ i < N, ∀ h ≤ J, ((P i h).card : ℝ) ≤ M)
    (hCM : ∀ i < N, ∀ h ≤ J, ((C i h).card : ℝ) ≤ M)
    -- each increasing in `h`
    (hPh : ∀ i < N, ∀ h k, h ≤ k → k ≤ J → P i h ⊆ P i k)
    (hCh : ∀ i < N, ∀ h k, h ≤ k → k ≤ J → C i h ⊆ C i k)
    -- `P i h ⊆ C i h ⊆ P (i+1) h`, *not* required at the last position
    (hPC : ∀ i, i + 1 < N → ∀ h ≤ J, P i h ⊆ C i h)
    (hCP : ∀ i, i + 1 < N → ∀ h ≤ J, C i h ⊆ P (i + 1) h)
    -- each primary is exceptional at at most `B` positions
    (hX : ∀ a, (((range N).filter fun i => a ∈ X i).card : ℝ) ≤ B)
    -- a nonexceptional primary is height-bad at at most `A` heights
    (hY : ∀ i < N, ∀ a, a ∉ X i →
      (((range (J + 1)).filter fun h => a ∈ Y i h).card : ℝ) ≤ A)
    -- each position has more than `δ (J+1)` bad heights
    (hbad : ∀ i < N, δ * ((J : ℝ) + 1) <
      ({h ∈ Set.Iic J | BadHeight P C Y X D β i h}.ncard : ℝ))
    (hJ : 2 * ((D : ℝ) * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + 1) + β⁻¹ * A * harm ⌊M⌋₊) / δ
      ≤ (J : ℝ) + 1) :
    (N : ℝ) < 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + β⁻¹ * B * harm ⌊M⌋₊) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨H, hH⟩ : ∃ H, J + 1 = H + D := ⟨J + 1 - D, by omega⟩
  have hHJ : ((H : ℝ) + D) = (J : ℝ) + 1 := by exact_mod_cast hH.symm
  set L : ℝ := (⌊Real.logb (11 / 10) M⌋ : ℝ) with hL
  set HM : ℝ := harm ⌊M⌋₊ with hHM
  have hHM0 : 0 ≤ HM := harm_nonneg _
  have hJ' : 2 * ((D : ℝ) * (L + 1) + β⁻¹ * A * HM) ≤ δ * ((J : ℝ) + 1) := by
    have := (div_le_iff₀ hδ).mp hJ
    linarith
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hβi : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1.le
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact_mod_cast Int.floor_nonneg.mpr (Real.logb_nonneg (by norm_num) hM)
  -- the number of bad heights as a finite filter
  have hcount : ∀ i, ({h ∈ Set.Iic J | BadHeight P C Y X D β i h}.ncard : ℝ) =
      (((range (J + 1)).filter fun h => BadHeight P C Y X D β i h).card : ℝ) := by
    intro i
    rw [← Set.ncard_coe_finset]
    congr 2
    ext h
    simp [Nat.lt_succ_iff]
  -- separate the first `D` heights
  let bd : ℕ → ℕ → ℝ := fun i h => if BadHeight P C Y X D β i (h + D) then 1 else 0
  have hsplit : ∀ i, (((range (J + 1)).filter fun h => BadHeight P C Y X D β i h).card : ℝ) ≤
      D + ∑ h ∈ range H, bd i h := by
    intro i
    rw [card_filter]
    push_cast
    rw [hH, Nat.add_comm H D, sum_range_add]
    have := sum_le_card_nsmul (range D)
      (fun h => if BadHeight P C Y X D β i h then (1 : ℝ) else 0) 1
      (fun h _ => by split_ifs <;> norm_num)
    refine add_le_add ?_ (le_of_eq (sum_congr rfl fun h _ => ?_))
    · simpa using this
    · show (if BadHeight P C Y X D β i (D + h) then (1 : ℝ) else 0) =
        if BadHeight P C Y X D β i (h + D) then (1 : ℝ) else 0
      rw [Nat.add_comm D h]
  have hlow : ∀ i < n + 1, δ * ((J : ℝ) + 1) < D + ∑ h ∈ range H, bd i h := fun i hi =>
    ((hbad i hi).trans_eq (hcount i)).trans_le (hsplit i)
  rcases lt_or_ge M 2 with hM2 | hM2
  · ---------------- all sets are singletons ----------------
    have hfl : ⌊M⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor <;> norm_num <;> linarith
    have hHM1 : HM = 1 := by simp [hHM, hfl, harm]
    have hone : ∀ S : Finset α, S.Nonempty → (S.card : ℝ) ≤ M → S.card = 1 := by
      intro S hS hSM
      have h1 : 1 ≤ S.card := card_pos.mpr hS
      have h2 : (S.card : ℝ) < 2 := hSM.trans_lt hM2
      have h3 : S.card < 2 := by exact_mod_cast h2
      omega
    -- one label for each position
    have hlab : ∀ i < n + 1, ∃ a, a ∈ X i ∧ ∀ h ≤ J, C i h = {a} := by
      intro i hi
      obtain ⟨a, ha⟩ := card_eq_one.mp (hone _ (hCne i hi J le_rfl) (hCM i hi J le_rfl))
      have hall : ∀ h ≤ J, C i h = {a} := by
        intro h hh
        have hs := hCh i hi h J hh le_rfl
        rw [ha] at hs
        exact (subset_singleton_iff.mp hs).resolve_left (hCne i hi h hh).ne_empty
      refine ⟨a, ?_, hall⟩
      by_contra haX
      have hle : ∑ h ∈ range H, bd i h ≤ A := by
        have h1 : ∑ h ∈ range H, bd i h ≤ ∑ h ∈ range H, if a ∈ Y i (D + h) then (1 : ℝ) else 0 := by
          refine sum_le_sum fun h hh => ?_
          have hh' : h < H := mem_range.mp hh
          dsimp only [bd]
          by_cases hb : BadHeight P C Y X D β i (h + D)
          · rw [if_pos hb]
            have hc := hall (h + D) (by omega)
            rcases hb with hb | hb | hb
            · omega
            · exfalso
              apply hb
              rw [hone _ (hPne i hi (h + D - D) (by omega)) (hPM i hi (h + D - D) (by omega)), hc,
                card_singleton]
            · rw [hc] at hb
              have : a ∈ Y i (h + D) := by
                by_contra hay
                have he : (X i ∪ Y i (h + D)) ∩ {a} = ∅ := by
                  rw [inter_singleton_of_notMem]
                  simp [haX, hay]
                rw [he] at hb
                simp at hb
                linarith
              rw [Nat.add_comm D h, if_pos this]
          · rw [if_neg hb]
            split_ifs <;> norm_num
        have h2 := hY i hi a haX
        rw [card_filter] at h2
        push_cast at h2
        rw [hH, Nat.add_comm H D, sum_range_add] at h2
        have h3 : 0 ≤ ∑ h ∈ range D, if a ∈ Y i h then (1 : ℝ) else 0 :=
          sum_nonneg fun h _ => by split_ifs <;> norm_num
        linarith
      have h4 := hlow i hi
      rw [hHM1] at hJ'
      have h5 : A ≤ β⁻¹ * A := le_mul_of_one_le_left hA hβi
      have h6 : (0 : ℝ) ≤ D * L := by positivity
      nlinarith
    haveI : Nonempty α := ⟨(hPne 0 (by omega) 0 (by omega)).choose⟩
    choose! lab hlabX hlabC using hlab
    have hstep : ∀ i < n, lab i = lab 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have h1 := (hCP i (by omega) 0 (by omega)).trans (hPC (i + 1) (by omega) 0 (by omega))
        rw [hlabC i (by omega) 0 (by omega), hlabC (i + 1) (by omega) 0 (by omega)] at h1
        have h2 : lab i = lab (i + 1) := by simpa using h1
        rw [← h2, ih (by omega)]
    have hB1 : 1 ≤ B := by
      refine le_trans ?_ (hX (lab 0))
      have : 0 < ((range (n + 1)).filter fun i => lab 0 ∈ X i).card :=
        card_pos.mpr ⟨0, by simp [hlabX 0 (by omega)]⟩
      exact_mod_cast this
    have hBn : (n : ℝ) ≤ B := by
      refine le_trans ?_ (hX (lab 0))
      have : range n ⊆ (range (n + 1)).filter fun i => lab 0 ∈ X i := by
        intro i hi
        have hi' := mem_range.mp hi
        rw [mem_filter, mem_range]
        exact ⟨by omega, by rw [← hstep i hi']; exact hlabX i (by omega)⟩
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    rw [hHM1]
    push_cast
    have hδi : 1 < δ⁻¹ := (one_lt_inv₀ hδ).mpr hδ1
    have e : 2 / δ * (L + β⁻¹ * B * 1) = 2 * (δ⁻¹ * L) + 2 * (δ⁻¹ * (β⁻¹ * B)) := by
      rw [div_eq_mul_inv]; ring
    rw [e]
    have k1 : B ≤ β⁻¹ * B := le_mul_of_one_le_left (by linarith) hβi
    have k2 : β⁻¹ * B < δ⁻¹ * (β⁻¹ * B) := lt_mul_of_one_lt_left (by linarith) hδi
    have k3 : 0 ≤ δ⁻¹ * L := mul_nonneg (by positivity) hL0
    linarith
  · ---------------- the general case ----------------
    let p : ℕ → ℕ → ℝ := fun i h => rk (P i h).card
    let c : ℕ → ℕ → ℝ := fun i h => rk (C i h).card
    let y : ℕ → ℕ → ℝ := fun i h => (((Y i h \ X i) ∩ C i h).card : ℝ) / (C i h).card
    let x : ℕ → ℕ → ℝ := fun i h => ((X i ∩ C i h).card : ℝ) / (C i h).card
    have hPcap : ∀ i < n + 1, ∀ h ≤ J, p i h ≤ L - 1 := fun i hi h hh =>
      rk_le_cap (card_pos.mpr (hPne i hi h hh)) (hPM i hi h hh) hM2
    -- pointwise bound away from the last position
    have hpt : ∀ i < n, ∀ h < H, bd i h ≤
        ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
        ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) := by
      intro i hi h hh
      have hPP := hPh i (by omega) h (h + D) (by omega) (by omega)
      have hPC' := hPC i (by omega) (h + D) (by omega)
      have hne := hPne i (by omega) h (by omega)
      dsimp only [bd, p, c, x, y]
      by_cases hb : BadHeight P C Y X D β i (h + D)
      · rw [if_pos hb]
        rcases hb with hb | hb
        · omega
        · rw [Nat.add_sub_cancel] at hb
          exact bad_pointwise hβ hne hPP hPC' hb
      · rw [if_neg hb]
        have m1 := rk_mono (card_pos.mpr hne) (card_le_card hPP)
        have m2 := rk_mono (card_pos.mpr (hne.mono hPP)) (card_le_card hPC')
        have hy : 0 ≤ β⁻¹ * ((((Y i (h + D) \ X i) ∩ C i (h + D)).card : ℝ) /
          (C i (h + D)).card) := by positivity
        have hx : 0 ≤ β⁻¹ * (((X i ∩ C i (h + D)).card : ℝ) / (C i (h + D)).card) := by
          positivity
        linarith
    -- the budget of one position
    have hrow : ∀ i < n, ∑ h ∈ range H, ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) ≤
        D * (L - 1) + β⁻¹ * (A * HM) := by
      intro i hi
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · exact lag_telescope (p i) D H (L - 1) (fun h _ => rk_nonneg _)
          (fun h hh => hPcap i (by omega) (H + h) (by omega))
      · refine entry_rank_summation (fun h => C i (h + D))
          (fun h => (Y i (h + D) \ X i) ∩ C i (h + D)) H M A hA ?_ ?_ ?_ ?_ ?_
        · intro t ht
          exact hCh i (by omega) (t + D) (t + 1 + D) (by omega) (by omega)
        · intro t ht
          exact hCne i (by omega) (t + D) (by omega)
        · intro t ht
          exact hCM i (by omega) (t + D) (by omega)
        · intro t _
          exact inter_subset_right
        · intro a
          show (((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)).card : ℝ) ≤ A
          by_cases ha : a ∈ X i
          · have : ((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)) = ∅ := by
              apply filter_false_of_mem
              intro h _ hmem
              exact (mem_sdiff.mp (mem_inter.mp hmem).1).2 ha
            rw [this]
            simpa using hA
          · refine le_trans ?_ (hY i (by omega) a ha)
            have : ((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)).card ≤
                ((range (J + 1)).filter fun h => a ∈ Y i h).card := by
              refine card_le_card_of_injOn (fun h => h + D) ?_ ?_
              · intro h hh
                simp only [coe_filter, mem_range, mem_inter, mem_sdiff, Set.mem_setOf_eq] at hh ⊢
                have hh1 := hh.1
                exact ⟨by omega, hh.2.1.1⟩
              · intro u _ v _ huv
                simpa using huv
            exact_mod_cast this
    -- the budget of one height, over all positions but the last
    have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hX (hPne 0 (by omega) 0 (by omega)).choose)
    have hcol : ∀ h < H, ∑ i ∈ range n, ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) ≤
        (L - 1) + β⁻¹ * (B * HM) := by
      intro h hh
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · refine position_telescope (fun i => p i (h + D)) (fun i => c i (h + D)) n (L - 1)
          (rk_nonneg _) (hPcap n (by omega) (h + D) (by omega)) ?_
        intro i hi
        exact rk_mono (card_pos.mpr (hCne i (by omega) (h + D) (by omega)))
          (card_le_card (hCP i (by omega) (h + D) (by omega)))
      · refine entry_rank_summation (fun i => C i (h + D))
          (fun i => X i ∩ C i (h + D)) n M B hB0 ?_ ?_ ?_ ?_ ?_
        · intro t ht
          exact (hCP t (by omega) (h + D) (by omega)).trans
            (hPC (t + 1) (by omega) (h + D) (by omega))
        · intro t ht
          exact hCne t (by omega) (h + D) (by omega)
        · intro t ht
          exact hCM t (by omega) (h + D) (by omega)
        · intro t _
          exact inter_subset_right
        · intro a
          show (((range n).filter fun i => a ∈ X i ∩ C i (h + D)).card : ℝ) ≤ B
          refine le_trans ?_ (hX a)
          have : ((range n).filter fun i => a ∈ X i ∩ C i (h + D)) ⊆
              (range (n + 1)).filter fun i => a ∈ X i := by
            intro i hi
            rw [mem_filter, mem_range] at hi ⊢
            have hi1 := hi.1
            exact ⟨by omega, (mem_inter.mp hi.2).1⟩
          exact_mod_cast card_le_card this
    -- total count over all positions but the last
    have htotal : ∑ i ∈ range n, ∑ h ∈ range H, bd i h ≤
        n * (D * (L - 1) + β⁻¹ * (A * HM)) + H * ((L - 1) + β⁻¹ * (B * HM)) := by
      calc ∑ i ∈ range n, ∑ h ∈ range H, bd i h
          ≤ ∑ i ∈ range n, ∑ h ∈ range H, (((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
              ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D))) :=
            sum_le_sum fun i hi => sum_le_sum fun h hh =>
              hpt i (mem_range.mp hi) h (mem_range.mp hh)
        _ = ∑ i ∈ range n, ∑ h ∈ range H, ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
            ∑ h ∈ range H, ∑ i ∈ range n,
              ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) := by
            rw [sum_comm (s := range H), ← sum_add_distrib]
            exact sum_congr rfl fun i _ => sum_add_distrib
        _ ≤ _ := by
            refine add_le_add ?_ ?_
            · have := sum_le_card_nsmul (range n) _ _ (fun i hi => hrow i (mem_range.mp hi))
              simpa only [card_range, nsmul_eq_mul] using this
            · have := sum_le_card_nsmul (range H) _ _ (fun h hh => hcol h (mem_range.mp hh))
              simpa only [card_range, nsmul_eq_mul] using this
    -- the last position is charged one per height
    have hlast : ∑ h ∈ range H, bd n h ≤ H := by
      have := sum_le_card_nsmul (range H) (bd n) 1
        (fun h _ => by dsimp only [bd]; split_ifs <;> norm_num)
      simpa using this
    -- lower bound for the first `n` positions
    have hlowsum : (n : ℝ) * (δ * ((J : ℝ) + 1)) ≤ ∑ i ∈ range n, ((D : ℝ) + ∑ h ∈ range H, bd i h) := by
      have := card_nsmul_le_sum (range n) (fun i => (D : ℝ) + ∑ h ∈ range H, bd i h)
        (δ * ((J : ℝ) + 1)) (fun i hi => (hlow i (by have := mem_range.mp hi; omega)).le)
      simpa using this
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hlowsum
    have hlown := hlow n (by omega)
    set Q : ℝ := (D : ℝ) * (L + 1) + β⁻¹ * A * HM with hQ
    set R : ℝ := L + β⁻¹ * B * HM with hR
    have hR1 : 0 ≤ (L - 1) + β⁻¹ * (B * HM) := by
      have h1 := (rk_nonneg _).trans (hPcap 0 (by omega) 0 (by omega))
      have h2 : 0 ≤ β⁻¹ * (B * HM) := by positivity
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hDn : (0 : ℝ) ≤ n * D := by positivity
    have hHle : (H : ℝ) ≤ (J : ℝ) + 1 := by linarith
    have hup1 : (n : ℝ) * D + (n * (D * (L - 1) + β⁻¹ * (A * HM))) ≤ n * Q := by
      have : (n : ℝ) * Q - (n * D + (n * (D * (L - 1) + β⁻¹ * (A * HM)))) = n * D := by
        rw [hQ]; ring
      linarith
    have hup2 : (H : ℝ) * ((L - 1) + β⁻¹ * (B * HM)) ≤
        ((J : ℝ) + 1) * ((L - 1) + β⁻¹ * (B * HM)) := mul_le_mul_of_nonneg_right hHle hR1
    have hup3 : ((J : ℝ) + 1) * ((L - 1) + β⁻¹ * (B * HM)) + ((J : ℝ) + 1) =
        ((J : ℝ) + 1) * R := by rw [hR]; ring
    have hQ2 : (n : ℝ) * (2 * Q) ≤ n * (δ * ((J : ℝ) + 1)) := mul_le_mul_of_nonneg_left hJ' hn0
    have hfinal : ((n : ℝ) + 1) * (δ * ((J : ℝ) + 1)) < 2 * (((J : ℝ) + 1) * R) := by
      have hpos : 0 < δ * ((J : ℝ) + 1) := by positivity
      linarith
    have hfinal' : ((J : ℝ) + 1) * (((n : ℝ) + 1) * δ) < ((J : ℝ) + 1) * (2 * R) := by
      linarith
    have hcancel := lt_of_mul_lt_mul_left hfinal' hJpos.le
    push_cast
    rw [div_mul_eq_mul_div, lt_div_iff₀ hδ]
    exact hcancel

end BadDensity

end TrilinearHilbert.Manuscript

/-!
# Lemmas 8.4 and 8.10 of the manuscript (pp. 67-75)

* `System` records the PRE and CURRENT graphs along one path, with exactly the
  monotonicity used in Section 8.4.  `FreqData.toSystem` constructs it from the
  actual definition (22), so these monotonicity properties are proved, not assumed.
* `HeightGood` is the property asserted by Lemma 8.3 for all but few heights; here
  it is only a definition ("height-good for the primary").
* `coherence`, `core_const`, `core_coherence`, `core_upper_density` are the four
  assertions of Lemma 8.4.
* `rep_hereditary`, `rep_mem`, `rep_nonadjacent`, `rep_separated` are the assertions
  of Lemma 8.10, the last one being (25).
-/

namespace TrilinearHilbert.Manuscript.Components

open Finset
open scoped Classical

noncomputable section

/-! ### Components of finite graphs -/

section Graph

variable {V : Type*}

/-- Connection by edges of `A` between members of the finite list `M`. -/
def Conn (M : Finset V) (A : V → V → Prop) : V → V → Prop :=
  Relation.EqvGen fun a b => a ∈ M ∧ b ∈ M ∧ A a b

/-- The component of `m`. -/
def comp (M : Finset V) (A : V → V → Prop) (m : V) : Finset V :=
  M.filter fun x => Conn M A m x

theorem Conn.refl (M : Finset V) (A : V → V → Prop) (a : V) : Conn M A a a :=
  Relation.EqvGen.refl a

theorem Conn.symm {M : Finset V} {A : V → V → Prop} {a b : V} (h : Conn M A a b) :
    Conn M A b a := Relation.EqvGen.symm _ _ h

theorem Conn.trans {M : Finset V} {A : V → V → Prop} {a b c : V} (h : Conn M A a b)
    (h' : Conn M A b c) : Conn M A a c := Relation.EqvGen.trans _ _ _ h h'

theorem Conn.edge {M : Finset V} {A : V → V → Prop} {a b : V} (ha : a ∈ M) (hb : b ∈ M)
    (h : A a b) : Conn M A a b := Relation.EqvGen.rel _ _ ⟨ha, hb, h⟩

theorem Conn.mono {M M' : Finset V} {A A' : V → V → Prop} (hM : M ⊆ M')
    (hA : ∀ a b, A a b → A' a b) {a b : V} (h : Conn M A a b) : Conn M' A' a b := by
  unfold Conn at h ⊢
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ ⟨hM h.1, hM h.2.1, hA _ _ h.2.2⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem mem_comp {M : Finset V} {A : V → V → Prop} {m x : V} :
    x ∈ comp M A m ↔ x ∈ M ∧ Conn M A m x := by
  unfold comp
  exact mem_filter

theorem self_mem_comp {M : Finset V} (A : V → V → Prop) {m : V} (hm : m ∈ M) :
    m ∈ comp M A m := mem_comp.mpr ⟨hm, Conn.refl _ _ _⟩

theorem comp_eq {M : Finset V} {A : V → V → Prop} {a b : V} (h : Conn M A a b) :
    comp M A a = comp M A b := by
  ext x
  rw [mem_comp, mem_comp]
  exact ⟨fun hx => ⟨hx.1, h.symm.trans hx.2⟩, fun hx => ⟨hx.1, h.trans hx.2⟩⟩

theorem comp_mono {M M' : Finset V} {A A' : V → V → Prop} (hM : M ⊆ M')
    (hA : ∀ a b, A a b → A' a b) (m : V) : comp M A m ⊆ comp M' A' m := by
  intro x hx
  rw [mem_comp] at hx ⊢
  exact ⟨hM hx.1, hx.2.mono hM hA⟩

end Graph

/-! ### Two counting facts -/

/-- Equal floor logarithms to base `1.1` mean a ratio smaller than `1.1`. -/
theorem flog_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : flog a = flog b) :
    10 * b < 11 * a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((flog a : ℤ) : ℝ) ≤ Real.logb (11 / 10) a := Int.floor_le _
  have h2 : Real.logb (11 / 10) b < ((flog b : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at h1
  have h3 : Real.logb (11 / 10) ((a : ℝ) * (11 / 10)) = Real.logb (11 / 10) a + 1 := by
    rw [Real.logb_mul ha'.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have h4 : Real.logb (11 / 10) (b : ℝ) < Real.logb (11 / 10) ((a : ℝ) * (11 / 10)) := by
    rw [h3]
    linarith
  have h5 : (b : ℝ) < (a : ℝ) * (11 / 10) :=
    (Real.logb_lt_logb_iff (by norm_num) hb' (by positivity)).mp h4
  have h6 : (10 : ℝ) * b < 11 * a := by linarith
  exact_mod_cast h6

theorem inter_three {α : Type*} {F A B G : Finset α} (hA : A ⊆ F) (hB : B ⊆ F)
    (hG : G ⊆ F) : A.card + B.card + G.card ≤ 2 * F.card + ((A ∩ B) ∩ G).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∩ B) G
  have h3 := card_le_card (union_subset hA hB)
  have h4 := card_le_card (union_subset (inter_subset_left.trans hA : A ∩ B ⊆ F) hG)
  omega

/-! ### PRE and CURRENT graphs along a path -/

/-- The two frequency graphs on the retained mode lists at each block and height. -/
structure System (Mode Prim : Type*) where
  /-- the primary to which a mode belongs -/
  prim : Mode → Prim
  /-- the list frozen for block `i` -/
  list : ℕ → Finset Mode
  /-- adjacency in PRE and CURRENT at block `i` and height `h` -/
  pre : ℕ → ℕ → Mode → Mode → Prop
  cur : ℕ → ℕ → Mode → Mode → Prop
  /-- exceptional primaries of a block -/
  exc : ℕ → Prim → Prop
  /-- the height lag `Δ` -/
  lag : ℕ
  list_mono : ∀ i j, i ≤ j → list i ⊆ list j
  pre_cur : ∀ i h a b, pre i h a b → cur i h a b
  pre_height : ∀ i h k a b, h ≤ k → pre i h a b → pre i k a b
  cur_height : ∀ i h k a b, h ≤ k → cur i h a b → cur i k a b
  pre_block : ∀ i j h a b, i ≤ j → pre i h a b → pre j h a b
  cur_block : ∀ i j h a b, i ≤ j → cur i h a b → cur j h a b

namespace System

variable {Mode Prim : Type*} (S : System Mode Prim)

/-- PRE component `E_h(m)` at block `i`. -/
def E (i h : ℕ) (m : Mode) : Finset Mode := comp (S.list i) (S.pre i h) m

/-- CURRENT component `F_h(m)` at block `i`. -/
def F (i h : ℕ) (m : Mode) : Finset Mode := comp (S.list i) (S.cur i h) m

/-- The primary labels occurring in a set of modes. -/
def prims (Q : Finset Mode) : Finset Prim := Q.image S.prim

/-- `h` is height-good for the primary `q` (the conclusion of Lemma 8.3): two of its
modes in one CURRENT component at `h` are directly adjacent in PRE at `h - Δ`. -/
def HeightGood (i h : ℕ) (q : Prim) : Prop :=
  ∀ a ∈ S.list i, ∀ b ∈ S.list i, S.prim a = q → S.prim b = q →
    Conn (S.list i) (S.cur i h) a b → a = b ∨ S.pre i (h - S.lag) a b

/-- Nonexceptional height-good primaries of the CURRENT component of `m`. -/
def goodPrims (i h : ℕ) (m : Mode) : Finset Prim :=
  (S.prims (S.F i h m)).filter fun q => ¬ S.exc i q ∧ S.HeightGood i h q

/-- A mode is good at height `h ≥ Δ`. -/
def Good (i h : ℕ) (m : Mode) : Prop :=
  S.lag ≤ h ∧ flog (S.prims (S.E i (h - S.lag) m)).card = flog (S.prims (S.F i h m)).card ∧
    9 * (S.prims (S.F i h m)).card ≤ 10 * (S.goodPrims i h m).card

/-- A core mode: at most `δ (J+1)` of its heights `0, ..., J` are bad. -/
def Core (J : ℕ) (δ : ℝ) (i : ℕ) (m : Mode) : Prop :=
  (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) ≤ δ * ((J : ℝ) + 1)

variable {S}

theorem conn_pre_cur {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.pre i k) a b) : Conn (S.list j) (S.cur j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.cur_block i j h x y hij (S.pre_cur i h x y (S.pre_height i k h x y hkh hxy))

theorem conn_cur_cur {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.cur i k) a b) : Conn (S.list j) (S.cur j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.cur_block i j h x y hij (S.cur_height i k h x y hkh hxy)

theorem conn_pre_pre {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.pre i k) a b) : Conn (S.list j) (S.pre j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.pre_block i j h x y hij (S.pre_height i k h x y hkh hxy)

/-- The common step of Lemmas 8.4 and 8.10.  An earlier predecessor and a later good
predecessor inside one later CURRENT component, whose primary counts are comparable,
share a nonexceptional height-good primary and are therefore joined in the later PRE
graph at height `h - Δ`. -/
theorem join {i j h : ℕ} (hij : i ≤ j) {m m' : Mode} (hm : m ∈ S.list i)
    (hm' : m' ∈ S.list j) (hg : S.Good j h m')
    (hconn : Conn (S.list j) (S.cur j h) m m')
    (hcard : 10 * (S.prims (S.E j (h - S.lag) m')).card <
      11 * (S.prims (S.E i (h - S.lag) m)).card) :
    Conn (S.list j) (S.pre j (h - S.lag)) m m' := by
  obtain ⟨hlag, hflog, hdens⟩ := hg
  have hle : h - S.lag ≤ h := Nat.sub_le _ _
  -- both predecessors lie in the later CURRENT component
  have hA : S.prims (S.E i (h - S.lag) m) ⊆ S.prims (S.F j h m') := by
    refine image_subset_image fun x hx => ?_
    have hx' := mem_comp.mp hx
    exact mem_comp.mpr ⟨S.list_mono i j hij hx'.1,
      hconn.symm.trans (conn_pre_cur hij hle hx'.2)⟩
  have hB : S.prims (S.E j (h - S.lag) m') ⊆ S.prims (S.F j h m') := by
    refine image_subset_image fun x hx => ?_
    have hx' := mem_comp.mp hx
    exact mem_comp.mpr ⟨hx'.1, conn_pre_cur le_rfl hle hx'.2⟩
  have hG : S.goodPrims j h m' ⊆ S.prims (S.F j h m') := filter_subset _ _
  have hB1 : 1 ≤ (S.prims (S.E j (h - S.lag) m')).card :=
    card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩
  have hF1 : 1 ≤ (S.prims (S.F j h m')).card :=
    card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩
  have hBF := flog_ratio hB1 hF1 hflog
  have h3 := inter_three hA hB hG
  have hpos : 0 < ((S.prims (S.E i (h - S.lag) m) ∩ S.prims (S.E j (h - S.lag) m')) ∩
      S.goodPrims j h m').card := by omega
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  obtain ⟨hq1, hqG⟩ := mem_inter.mp hq
  obtain ⟨hqA, hqB⟩ := mem_inter.mp hq1
  obtain ⟨a, haE, haq⟩ := mem_image.mp hqA
  obtain ⟨b, hbE, hbq⟩ := mem_image.mp hqB
  have hgood := (mem_filter.mp hqG).2.2
  have ha := mem_comp.mp haE
  have hb := mem_comp.mp hbE
  have haj : a ∈ S.list j := S.list_mono i j hij ha.1
  have hab : Conn (S.list j) (S.cur j h) a b :=
    ((conn_pre_cur hij hle ha.2).symm.trans hconn).trans (conn_pre_cur le_rfl hle hb.2)
  have hjoin : Conn (S.list j) (S.pre j (h - S.lag)) a b := by
    rcases hgood a haj b hb.1 haq hbq hab with e | e
    · rw [e]
      exact Conn.refl _ _ _
    · exact Conn.edge haj hb.1 e
  exact ((conn_pre_pre hij le_rfl ha.2).trans hjoin).trans hb.2.symm

/-! ### Lemma 8.4 -/

/-- **Lemma 8.4, first assertion.**  Good modes in one CURRENT component at height `h`
have the same PRE component at height `h - Δ`. -/
theorem coherence {i h : ℕ} {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list i)
    (hg : S.Good i h m) (hg' : S.Good i h m')
    (hconn : Conn (S.list i) (S.cur i h) m m') :
    S.E i (h - S.lag) m = S.E i (h - S.lag) m' := by
  refine comp_eq (join le_rfl hm hm' hg' hconn ?_)
  -- both predecessors have the floor logarithm of the common CURRENT component
  have hF : S.F i h m = S.F i h m' := comp_eq hconn
  have h1 : flog (S.prims (S.E i (h - S.lag) m)).card =
      flog (S.prims (S.E i (h - S.lag) m')).card := by
    rw [hg.2.1, hF, hg'.2.1]
  exact flog_ratio (card_pos.mpr ⟨S.prim m, mem_image_of_mem _ (self_mem_comp _ hm)⟩)
    (card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩) h1

/-- All data entering the good predicate agree on a common pair of components. -/
theorem good_congr {i h : ℕ} {m m' : Mode} (hE : S.E i (h - S.lag) m = S.E i (h - S.lag) m')
    (hF : S.F i h m = S.F i h m') : S.Good i h m ↔ S.Good i h m' := by
  unfold Good goodPrims
  rw [hE, hF]

/-- On a minimal PRE component all good predicates agree. -/
theorem good_const {i : ℕ} {m m' : Mode} (hconn : Conn (S.list i) (S.pre i 0) m m')
    (h : ℕ) : S.Good i h m ↔ S.Good i h m' :=
  good_congr (comp_eq (conn_pre_pre le_rfl (Nat.zero_le _) hconn))
    (comp_eq (conn_pre_cur le_rfl (Nat.zero_le _) hconn))

/-- **Lemma 8.4, second assertion.**  The core/side decision is constant on each
minimal PRE component. -/
theorem core_const {J : ℕ} {δ : ℝ} {i : ℕ} {m m' : Mode}
    (hconn : Conn (S.list i) (S.pre i 0) m m') : S.Core J δ i m ↔ S.Core J δ i m' := by
  have h : ((range (J + 1)).filter fun h => ¬ S.Good i h m) =
      (range (J + 1)).filter fun h => ¬ S.Good i h m' :=
    filter_congr fun h _ => not_congr (good_const hconn h)
  unfold Core
  rw [h]

/-- Two core modes have a common good height below `⌈4 δ J⌉`. -/
theorem exists_common_good {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m m' : Mode} (hc : S.Core J δ i m) (hc' : S.Core J δ i m') :
    ∃ h0 < ⌈4 * δ * J⌉₊, S.Good i h0 m ∧ S.Good i h0 m' := by
  by_contra hcon
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hK : ⌈4 * δ * J⌉₊ ≤ J := by
    have h := mul_le_mul_of_nonneg_right hδ' (by linarith : (0 : ℝ) ≤ J)
    refine Nat.ceil_le.mpr ?_
    linarith
  have hsub : range ⌈4 * δ * J⌉₊ ⊆ ((range (J + 1)).filter fun h => ¬ S.Good i h m) ∪
      (range (J + 1)).filter fun h => ¬ S.Good i h m' := by
    intro h hh
    have hh' := mem_range.mp hh
    have hr : h ∈ range (J + 1) := mem_range.mpr (by omega)
    by_cases hg : S.Good i h m
    · refine mem_union_right _ (mem_filter.mpr ⟨hr, fun hg' => hcon ⟨h, hh', hg, hg'⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, hg⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h1
  have h2 : ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) ≤
      (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) +
        (((range (J + 1)).filter fun h => ¬ S.Good i h m').card : ℝ) := by exact_mod_cast h1
  have h3 : 4 * δ * (J : ℝ) ≤ ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h4 := mul_le_mul_of_nonneg_left hJ' hδ.le
  unfold Core at hc hc'
  linarith

/-- **Lemma 8.4, third assertion.**  Core modes in one minimal CURRENT component have
the same PRE components at `h - Δ`, and the same good predicate, at every upper height
`h ≥ ⌈4 δ J⌉`. -/
theorem core_coherence {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list i)
    (hc : S.Core J δ i m) (hc' : S.Core J δ i m')
    (hconn : Conn (S.list i) (S.cur i 0) m m') {h : ℕ} (hh : ⌈4 * δ * J⌉₊ ≤ h) :
    S.E i (h - S.lag) m = S.E i (h - S.lag) m' ∧ (S.Good i h m ↔ S.Good i h m') := by
  obtain ⟨h0, hh0, hg, hg'⟩ := exists_common_good hδ hδ' hJ hc hc'
  have e0 := coherence hm hm' hg hg' (conn_cur_cur le_rfl (Nat.zero_le _) hconn)
  have k0 : Conn (S.list i) (S.pre i (h0 - S.lag)) m m' := by
    have hmem : m' ∈ S.E i (h0 - S.lag) m := by
      rw [e0]
      exact self_mem_comp _ hm'
    exact (mem_comp.mp hmem).2
  have k1 : Conn (S.list i) (S.pre i (h - S.lag)) m m' :=
    conn_pre_pre le_rfl (by omega) k0
  have hE : S.E i (h - S.lag) m = S.E i (h - S.lag) m' := comp_eq k1
  exact ⟨hE, good_congr hE (comp_eq (conn_cur_cur le_rfl (Nat.zero_le _) hconn))⟩

/-- **Lemma 8.4, last assertion.**  A core mode has bad proportion at most `2 δ` in the
upper range `⌈4 δ J⌉ ≤ h ≤ J`. -/
theorem core_upper_density {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m : Mode} (hc : S.Core J δ i m) :
    (((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m).card : ℝ) ≤
      2 * δ * ((Icc ⌈4 * δ * J⌉₊ J).card : ℝ) := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hK : ⌈4 * δ * J⌉₊ ≤ J := by
    have h := mul_le_mul_of_nonneg_right hδ' (by linarith : (0 : ℝ) ≤ J)
    refine Nat.ceil_le.mpr ?_
    linarith
  have hK' : ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) < 4 * δ * J + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsub : ((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m) ⊆
      (range (J + 1)).filter fun h => ¬ S.Good i h m := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.mp hh
    have h3 := (mem_Icc.mp h1).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩
  have h1 : (((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m).card : ℝ) ≤
      (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h2 : ((Icc ⌈4 * δ * J⌉₊ J).card : ℝ) = (J : ℝ) + 1 - ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) := by
    have hK1 : ⌈4 * δ * J⌉₊ ≤ J + 1 := by omega
    rw [Nat.card_Icc, Nat.cast_sub hK1]
    push_cast
    ring
  rw [h2]
  have h3 : δ * (J : ℝ) ≤ 1 / 16 * J := mul_le_mul_of_nonneg_right hδ' (by linarith)
  have h4 : (J : ℝ) + 1 ≤ 2 * ((J : ℝ) + 1 - ((⌈4 * δ * J⌉₊ : ℕ) : ℝ)) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hδ.le
  unfold Core at hc
  linarith

/-! ### Lemma 8.10 -/

section Representatives

variable (S)

/-- The type of a good predecessor: floor logarithms of its numbers of primaries
and of modes. -/
def typ (h i : ℕ) (m : Mode) : ℤ × ℤ :=
  (flog (S.prims (S.E i (h - S.lag) m)).card, flog (S.E i (h - S.lag) m).card)

/-- Good predecessors at block `i` of a given height, type and additional selection
rule `K` (in the application: `m` is a core mode). -/
def Pred (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (i : ℕ) (Q : Finset Mode) : Prop :=
  ∃ m ∈ S.list i, S.Good i h m ∧ K i m ∧ S.typ h i m = t ∧ Q = S.E i (h - S.lag) m

/-- The first block containing a predecessor of this type inside `Q`. -/
def firstBlock (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : ℕ :=
  sInf {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q}

/-- The earliest predecessor of this type inside `Q`. -/
def root (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : Finset Mode :=
  if H : ∃ Q', S.Pred K h t (S.firstBlock K h t Q) Q' ∧ Q' ⊆ Q then H.choose else Q

/-- A fixed selection of a mode from every nonempty set of modes. -/
def pick [Nonempty Mode] (Q : Finset Mode) : Mode :=
  if H : Q.Nonempty then H.choose else Classical.arbitrary Mode

/-- The hereditary representative of a predecessor `Q`.  It depends only on data at
blocks no later than that of `Q`, so it is consistent on branching paths. -/
def rep [Nonempty Mode] (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : Mode :=
  pick (S.root K h t Q)

variable {S} {K : ℕ → Mode → Prop} {h : ℕ} {t : ℤ × ℤ}

theorem Pred.nonempty {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) : Q.Nonempty := by
  obtain ⟨m, hm, _, _, _, rfl⟩ := hQ
  exact ⟨m, self_mem_comp _ hm⟩

/-- The linking principle in the proof of Lemma 8.10. -/
theorem link {i j : ℕ} (hij : i ≤ j) {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list j)
    (hg' : S.Good j h m') (ht : S.typ h i m = S.typ h j m')
    (hlink : ∃ x ∈ S.F i h m, ∃ y ∈ S.F j h m', x = y ∨ S.cur j h x y) :
    S.E i (h - S.lag) m ⊆ S.E j (h - S.lag) m' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hlink
  have hx' := mem_comp.mp hx
  have hy' := mem_comp.mp hy
  have hxj : x ∈ S.list j := S.list_mono i j hij hx'.1
  have k : Conn (S.list j) (S.cur j h) x y := by
    rcases hxy with e | e
    · rw [e]
      exact Conn.refl _ _ _
    · exact Conn.edge hxj hy'.1 e
  have hconn : Conn (S.list j) (S.cur j h) m m' :=
    ((conn_cur_cur hij le_rfl hx'.2).trans k).trans hy'.2.symm
  have hfst : flog (S.prims (S.E i (h - S.lag) m)).card =
      flog (S.prims (S.E j (h - S.lag) m')).card := congrArg Prod.fst ht
  have hj := join hij hm hm' hg' hconn
    (flog_ratio (card_pos.mpr ⟨S.prim m, mem_image_of_mem _ (self_mem_comp _ hm)⟩)
      (card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩) hfst)
  intro z hz
  have hz' := mem_comp.mp hz
  exact mem_comp.mpr ⟨S.list_mono i j hij hz'.1,
    hj.symm.trans (conn_pre_pre hij le_rfl hz'.2)⟩

/-- Two predecessors of one type inside a third one of that type intersect: each
contains more than half of its modes. -/
theorem majority {i j k : ℕ} {Q₁ Q₂ Q : Finset Mode} (h1 : S.Pred K h t i Q₁)
    (h2 : S.Pred K h t j Q₂) (hQ : S.Pred K h t k Q) (s1 : Q₁ ⊆ Q) (s2 : Q₂ ⊆ Q) :
    ∃ x, x ∈ Q₁ ∧ x ∈ Q₂ := by
  have c1 : 1 ≤ Q₁.card := card_pos.mpr h1.nonempty
  have c2 : 1 ≤ Q₂.card := card_pos.mpr h2.nonempty
  have c : 1 ≤ Q.card := card_pos.mpr hQ.nonempty
  have hf : ∀ {i : ℕ} {Q : Finset Mode}, S.Pred K h t i Q → flog Q.card = t.2 := by
    rintro i Q ⟨m, _, _, _, ht, rfl⟩
    rw [← ht]
    rfl
  have r1 := flog_ratio c1 c ((hf h1).trans (hf hQ).symm)
  have r2 := flog_ratio c2 c ((hf h2).trans (hf hQ).symm)
  by_contra hno
  have hdis : Disjoint Q₁ Q₂ := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact hno ⟨x, hx1, hx2⟩
  have h3 := card_le_card (union_subset s1 s2)
  rw [card_union_of_disjoint hdis] at h3
  omega

/-- Intersecting predecessors are nested in block order. -/
theorem nested {i j : ℕ} (hij : i ≤ j) {Q₁ Q₂ : Finset Mode} (h1 : S.Pred K h t i Q₁)
    (h2 : S.Pred K h t j Q₂) (hx : ∃ x, x ∈ Q₁ ∧ x ∈ Q₂) : Q₁ ⊆ Q₂ := by
  obtain ⟨m, hm, _, _, ht, rfl⟩ := h1
  obtain ⟨m', hm', hg', _, ht', rfl⟩ := h2
  obtain ⟨x, hx1, hx2⟩ := hx
  have e1 := mem_comp.mp hx1
  have e2 := mem_comp.mp hx2
  refine link hij hm hm' hg' (ht.trans ht'.symm) ⟨x, ?_, x, ?_, Or.inl rfl⟩
  · exact mem_comp.mpr ⟨e1.1, conn_pre_cur le_rfl (Nat.sub_le _ _) e1.2⟩
  · exact mem_comp.mpr ⟨e2.1, conn_pre_cur le_rfl (Nat.sub_le _ _) e2.2⟩

theorem firstBlock_le {i : ℕ} {Q' Q : Finset Mode} (hQ : S.Pred K h t i Q') (hs : Q' ⊆ Q) :
    S.firstBlock K h t Q ≤ i := by
  have hmem : i ∈ {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q} := by
    show ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q
    exact ⟨Q', hQ, hs⟩
  unfold firstBlock
  exact Nat.sInf_le hmem

/-- The first block is at most the own block, and it is attained. -/
theorem root_spec {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) :
    S.firstBlock K h t Q ≤ i ∧ S.Pred K h t (S.firstBlock K h t Q) (S.root K h t Q) ∧
      S.root K h t Q ⊆ Q := by
  have hmem : i ∈ {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q} := by
    show ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q
    exact ⟨Q, hQ, Subset.rfl⟩
  have H : ∃ Q', S.Pred K h t (S.firstBlock K h t Q) Q' ∧ Q' ⊆ Q := by
    unfold firstBlock
    exact Nat.sInf_mem ⟨i, hmem⟩
  have e : S.root K h t Q = H.choose := by
    unfold root
    exact dif_pos H
  rw [e]
  exact ⟨firstBlock_le hQ Subset.rfl, H.choose_spec.1, H.choose_spec.2⟩

/-- **Lemma 8.10, representatives lie in their predecessor.** -/
theorem rep_mem [Nonempty Mode] {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) :
    S.rep K h t Q ∈ Q := by
  obtain ⟨_, h2, h3⟩ := root_spec hQ
  have hne := h2.nonempty
  have e : S.rep K h t Q = hne.choose := by
    unfold rep pick
    exact dif_pos hne
  rw [e]
  exact h3 hne.choose_spec

/-- **Lemma 8.10, heredity.**  Whenever an earlier successful predecessor of the same
type on the path is contained in the current one, its representative is inherited. -/
theorem rep_hereditary [Nonempty Mode] {i j : ℕ} (hij : i ≤ j) {Q₁ Q₂ : Finset Mode}
    (h1 : S.Pred K h t i Q₁) (h2 : S.Pred K h t j Q₂) (hsub : Q₁ ⊆ Q₂) :
    S.rep K h t Q₁ = S.rep K h t Q₂ := by
  obtain ⟨a1, a2, a3⟩ := root_spec h1
  obtain ⟨_, b2, b3⟩ := root_spec h2
  -- the first block for `Q₂` is no later than `i`
  have c1 : S.firstBlock K h t Q₂ ≤ i := firstBlock_le h1 hsub
  -- the root of `Q₂` meets `Q₁`, hence is contained in it
  have c2 : S.root K h t Q₂ ⊆ Q₁ :=
    nested c1 b2 h1 (majority b2 h1 h2 b3 hsub)
  -- so the two first blocks coincide
  have c3 : S.firstBlock K h t Q₁ ≤ S.firstBlock K h t Q₂ := firstBlock_le b2 c2
  have c4 : S.firstBlock K h t Q₂ ≤ S.firstBlock K h t Q₁ :=
    firstBlock_le a2 (a3.trans hsub)
  -- and the roots, which intersect inside `Q₁`, coincide as well
  have hx := majority a2 b2 h1 a3 c2
  have d1 := nested c3 a2 b2 hx
  have d2 := nested c4 b2 a2 (by
    obtain ⟨x, hx1, hx2⟩ := hx
    exact ⟨x, hx2, hx1⟩)
  unfold rep
  rw [Subset.antisymm d1 d2]

/-- **Lemma 8.10, nonadjacency.**  If two successful components of one type at blocks
`i ≤ j` have distinct representatives, no mode of the first equals or is
CURRENT-adjacent, in the later graph, to a mode of the second. -/
theorem rep_nonadjacent [Nonempty Mode] {i j : ℕ} (hij : i ≤ j) {m m' : Mode}
    (hm : m ∈ S.list i) (hm' : m' ∈ S.list j) (hg : S.Good i h m) (hg' : S.Good j h m')
    (hK : K i m) (hK' : K j m') (ht : S.typ h i m = t) (ht' : S.typ h j m' = t)
    (hne : S.rep K h t (S.E i (h - S.lag) m) ≠ S.rep K h t (S.E j (h - S.lag) m')) :
    ∀ x ∈ S.F i h m, ∀ y ∈ S.F j h m', x ≠ y ∧ ¬ S.cur j h x y := by
  intro x hx y hy
  have key : ¬ (x = y ∨ S.cur j h x y) := by
    intro hxy
    apply hne
    exact rep_hereditary hij ⟨m, hm, hg, hK, ht, rfl⟩ ⟨m', hm', hg', hK', ht', rfl⟩
      (link hij hm hm' hg' (ht.trans ht'.symm) ⟨x, hx, y, hy, hxy⟩)
  exact ⟨fun e => key (Or.inl e), fun e => key (Or.inr e)⟩

end Representatives

end System

/-! ### The frequency graphs (22) -/

/-- The data entering (22): affine instantaneous frequencies `ω_m(x) = a_m x + c_m`,
the horizontal vector `ϑ`, the pre-cells `J_i`, and the two thresholds
`Ξ / r_{v_b} ≤ Ξ / r_{t_b}`. -/
structure FreqData (Mode Prim : Type*) where
  prim : Mode → Prim
  list : ℕ → Finset Mode
  list_mono : ∀ i j, i ≤ j → list i ⊆ list j
  slope : Mode → ℝ
  offset : Mode → ℝ
  dim : ℕ
  theta : Fin dim → ℝ
  /-- the base `A₀ ≥ 6` of the shift bounds `E_h = A₀^(h+1)` -/
  A0 : ℕ
  A0_ge : 6 ≤ A0
  cell : ℕ → Set ℝ
  cell_anti : ∀ i j, i ≤ j → cell j ⊆ cell i
  preThr : ℕ → ℝ
  curThr : ℕ → ℝ
  thr_le : ∀ i, preThr i ≤ curThr i
  preThr_mono : ∀ i j, i ≤ j → preThr i ≤ preThr j
  curThr_mono : ∀ i j, i ≤ j → curThr i ≤ curThr j
  exc : ℕ → Prim → Prop
  lag : ℕ

namespace FreqData

variable {Mode Prim : Type*} (Φ : FreqData Mode Prim)

/-- `ω_m(x) = 2 λ_m x + γ_m`. -/
def omega (m : Mode) (x : ℝ) : ℝ := Φ.slope m * x + Φ.offset m

/-- `n · ϑ / L_h` with `L_h = 6^h`. -/
def shift (h : ℕ) (n : Fin Φ.dim → ℤ) : ℝ := (∑ k, (n k : ℝ) * Φ.theta k) / 6 ^ h

/-- Adjacency (22) with a given threshold: the supremum over the cell is at most `θ`. -/
def Adj (i h : ℕ) (θ : ℝ) (m m' : Mode) : Prop :=
  ∃ n : Fin Φ.dim → ℤ, (∀ k, |n k| ≤ (Φ.A0 : ℤ) ^ (h + 1)) ∧
    ∀ x ∈ Φ.cell i, |Φ.omega m x - Φ.omega m' x + Φ.shift h n| ≤ θ

variable {Φ}

theorem Adj.weaken {i j h : ℕ} {θ θ' : ℝ} (hij : i ≤ j) (hθ : θ ≤ θ') {m m' : Mode}
    (H : Φ.Adj i h θ m m') : Φ.Adj j h θ' m m' := by
  obtain ⟨n, hn, hx⟩ := H
  exact ⟨n, hn, fun x hxj => (hx x (Φ.cell_anti i j hij hxj)).trans hθ⟩

/-- An old witness `n` is replaced by `6 n`. -/
theorem Adj.succ {i h : ℕ} {θ : ℝ} {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i (h + 1) θ m m' := by
  obtain ⟨n, hn, hx⟩ := H
  refine ⟨fun k => 6 * n k, ?_, ?_⟩
  · intro k
    have hA : (6 : ℤ) ≤ (Φ.A0 : ℤ) := by exact_mod_cast Φ.A0_ge
    have hP : (0 : ℤ) ≤ (Φ.A0 : ℤ) ^ (h + 1) := by positivity
    have h1 : |6 * n k| = 6 * |n k| := by
      rw [abs_mul]
      norm_num
    calc |6 * n k| = 6 * |n k| := h1
      _ ≤ 6 * (Φ.A0 : ℤ) ^ (h + 1) := by linarith [hn k]
      _ ≤ (Φ.A0 : ℤ) * (Φ.A0 : ℤ) ^ (h + 1) := mul_le_mul_of_nonneg_right hA hP
      _ = (Φ.A0 : ℤ) ^ (h + 1 + 1) := by ring
  · have e : Φ.shift (h + 1) (fun k => 6 * n k) = Φ.shift h n := by
      unfold shift
      have h6 : (6 : ℝ) ^ h ≠ 0 := by positivity
      have h6' : (6 : ℝ) ^ (h + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h6' h6, sum_mul, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    intro x hxi
    rw [e]
    exact hx x hxi

theorem Adj.height {i h k : ℕ} {θ : ℝ} (hhk : h ≤ k) {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i k θ m m' := by
  induction k, hhk using Nat.le_induction with
  | base => exact H
  | succ k _ ih => exact ih.succ

variable (Φ)

/-- The PRE and CURRENT graphs of (22) satisfy all structural hypotheses. -/
def toSystem : System Mode Prim where
  prim := Φ.prim
  list := Φ.list
  pre := fun i h => Φ.Adj i h (Φ.preThr i)
  cur := fun i h => Φ.Adj i h (Φ.curThr i)
  exc := Φ.exc
  lag := Φ.lag
  list_mono := Φ.list_mono
  pre_cur := fun i _ _ _ H => H.weaken le_rfl (Φ.thr_le i)
  pre_height := fun _ _ _ _ _ hk H => H.height hk
  cur_height := fun _ _ _ _ _ hk H => H.height hk
  pre_block := fun i j _ _ _ hij H => H.weaken hij (Φ.preThr_mono i j hij)
  cur_block := fun i j _ _ _ hij H => H.weaken hij (Φ.curThr_mono i j hij)

variable {Φ}

/-- **Equation (25).**  Let `a, a'` be nonadjacent in the later CURRENT graph, whose
threshold is `Ξ / r`, and let the slope difference vary by at most `Ξ / (2 r)` on the
later pre-cell.  At a common point `x` of actual cells of lengths at least `r`, all
admissible shifts are separated by `(Ξ/2) max(|I|⁻¹, |I'|⁻¹)`. -/
theorem rep_separated {j h : ℕ} {a a' : Mode} {Xi r lenI lenI' : ℝ} (hXi : 0 ≤ Xi)
    (hr : 0 < r) (hthr : Φ.curThr j = Xi / r) (hI : r ≤ lenI) (hI' : r ≤ lenI')
    (hna : ¬ Φ.toSystem.cur j h a a') {x : ℝ}
    (hosc : ∀ y ∈ Φ.cell j,
      |(Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x)| ≤ Xi / r / 2)
    (n : Fin Φ.dim → ℤ) (hn : ∀ k, |n k| ≤ (Φ.A0 : ℤ) ^ (h + 1)) :
    Xi / 2 * max lenI⁻¹ lenI'⁻¹ < |Φ.omega a x - Φ.omega a' x + Φ.shift h n| := by
  -- nonadjacency gives a point where the shifted difference exceeds the threshold
  have h1 : ∃ y ∈ Φ.cell j, Xi / r < |Φ.omega a y - Φ.omega a' y + Φ.shift h n| := by
    by_contra hcon
    apply hna
    show Φ.Adj j h (Φ.curThr j) a a'
    refine ⟨n, hn, fun y hy => ?_⟩
    rw [hthr]
    by_contra hlt
    exact hcon ⟨y, hy, not_le.mp hlt⟩
  obtain ⟨y, hy, hy'⟩ := h1
  have h2 := hosc y hy
  have h3 : |Φ.omega a y - Φ.omega a' y + Φ.shift h n| ≤
      |(Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x)| +
        |Φ.omega a x - Φ.omega a' x + Φ.shift h n| := by
    have habs := abs_add_le ((Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x))
      (Φ.omega a x - Φ.omega a' x + Φ.shift h n)
    have e : (Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x) +
        (Φ.omega a x - Φ.omega a' x + Φ.shift h n) =
        Φ.omega a y - Φ.omega a' y + Φ.shift h n := by ring
    rwa [e] at habs
  have h4 : max lenI⁻¹ lenI'⁻¹ ≤ r⁻¹ :=
    max_le (inv_anti₀ hr hI) (inv_anti₀ hr hI')
  have h5 : Xi / 2 * max lenI⁻¹ lenI'⁻¹ ≤ Xi / 2 * r⁻¹ :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : Xi / 2 * r⁻¹ = Xi / r / 2 := by
    rw [div_eq_mul_inv Xi r]
    ring
  linarith

end FreqData

end

end TrilinearHilbert.Manuscript.Components

/-!
# Height separated chain

Bounded rational dependence applied to real evaluations. Integer
vectors v represent the cleared rational columns q_i a_i. This connects
integer-box dependence to the obstruction for d+1 separated magnitudes.

## Main declarations

* Results: `no_long_cleared_chain`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- A chain of d+1 evaluations cannot grow by the stated factor once the
rational columns have been cleared with bounded positive denominators. -/
theorem no_long_cleared_chain (d M Q : ℕ)
    (v : Fin (d+1) → Fin d → ℤ) (q : Fin (d+1) → ℤ)
    (ξ : Fin d → ℝ) (u : Fin (d+1) → ℝ)
    (hv : ∀ i j, |v i j| ≤ (M:ℤ))
    (hq : ∀ i, 0 < q i ∧ q i ≤ (Q:ℤ))
    (hu : ∀ i, (q i:ℝ)*u i = ∑ j, (v i j:ℝ)*ξ j)
    (hpos : ∀ i, 0 < |u i|)
    (hgap : ∀ i j : Fin (d+1), i < j →
      (d:ℝ)*(((2*(d+1)*M+1)^d:ℕ):ℝ)*(Q:ℝ)*|u i| < |u j|) : False := by
  classical
  let K : ℕ := (2*(d+1)*M+1)^d
  obtain ⟨c, hc, hcB, hrel⟩ := integer_box_dependence d M v hv
  let s : Finset (Fin (d+1)) := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simp [s, hi]⟩
  let j := s.max' hs
  have hj : j ∈ s := Finset.max'_mem s hs
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  let a : Fin (d+1) → ℤ := fun i => c i*q i
  have haj : a j ≠ 0 := mul_ne_zero hcj (ne_of_gt (hq j).1)
  have hcoeff : ∀ i ∈ s, |(a i:ℝ)| ≤ (K:ℝ)*(Q:ℝ) := by
    intro i hi
    have hc' : |(c i:ℝ)| ≤ (K:ℝ) := by exact_mod_cast hcB i
    have hq' : (q i:ℝ) ≤ (Q:ℝ) := by exact_mod_cast (hq i).2
    have hq0 : (0:ℝ) ≤ (q i:ℝ) := by exact_mod_cast (hq i).1.le
    dsimp [a]
    rw [Int.cast_mul, abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul hc' hq' hq0 (by positivity)
  have hz : (∑ i : Fin (d+1), (a i:ℝ)*u i) = 0 := by
    calc
      _ = ∑ i : Fin (d+1), ∑ k : Fin d, (c i:ℝ)*((v i k:ℝ)*ξ k) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [a]
        rw [Int.cast_mul, mul_assoc, hu, Finset.mul_sum]
      _ = ∑ k : Fin d, (∑ i : Fin (d+1), (c i:ℝ)*(v i k:ℝ))*ξ k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have h : (∑ i : Fin (d+1), (c i:ℝ)*(v i k:ℝ)) = 0 := by exact_mod_cast hrel k
        rw [h, zero_mul]
  have hzs : (∑ i ∈ s, (a i:ℝ)*u i) = 0 := by
    rw [show (∑ i ∈ s, (a i:ℝ)*u i) = ∑ i : Fin (d+1), (a i:ℝ)*u i by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i hi hni
      have hci : c i = 0 := by simpa [s] using hni
      simp [a, hci]]
    exact hz
  -- A dependence supported only at j already contradicts positivity.
  by_cases he : (s.erase j).Nonempty
  · -- Pick the largest magnitude among the remaining terms.
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (s.erase j) (fun i => |u i|) he
    have hkj : k < j := lt_of_le_of_ne
      (Finset.le_max' s k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
    have hcard : (s.erase j).card ≤ d := by
      have hsub := Finset.card_le_card (Finset.subset_univ s)
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      have h := Finset.card_erase_of_mem hj
      omega
    have hcardR : ((s.erase j).card:ℝ) ≤ (d:ℝ) := by exact_mod_cast hcard
    have hgap' : ((s.erase j).card:ℝ)*((K:ℝ)*(Q:ℝ))*|u k| < |u j| := by
      calc
        _ ≤ (d:ℝ)*((K:ℝ)*(Q:ℝ))*|u k| := by gcongr
        _ = (d:ℝ)*(K:ℝ)*(Q:ℝ)*|u k| := by ring
        _ < _ := by simpa [K] using hgap k j hkj
    exact (dominant_integer_relation s j hj a u ((K:ℝ)*(Q:ℝ)) |u k|
      (by positivity) (abs_nonneg _) haj
      (fun i hi => ⟨hcoeff i (Finset.mem_of_mem_erase hi), hkmax i hi⟩) hgap') hzs
  · have hgap' : ((s.erase j).card:ℝ)*((K:ℝ)*(Q:ℝ))*0 < |u j| := by simpa using hpos j
    exact (dominant_integer_relation s j hj a u ((K:ℝ)*(Q:ℝ)) 0
      (by positivity) (by norm_num) haj
      (fun i hi => (he ⟨i, hi⟩).elim) hgap') hzs

end TrilinearHilbert
