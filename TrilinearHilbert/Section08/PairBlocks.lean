/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Proposition7_5
import TrilinearHilbert.Section07.Uses
import TrilinearHilbert.Section08.ModeOutputs
import TrilinearHilbert.Section08.Sides

/-!
# Section 8: terms with two sides, the blocks

## Contents

1. The variation of the complements inside the blocks
2. The complementary band stacks
3. The blocks of the near-band terms
4. The near-band terms of one transfer step and one offset satisfy `NDat.Ok`
5. The two complements of a transfer step
6. The masks of the cleared slots of a leaf
7. The terms with exactly two sides: from one use to the whole leaf
-/

/-!
# The variation of the complements inside the blocks

"Their differences from their values at `b` have squared budgets `P^C |R|`, by Lemma 7.3, paying the polynomial number of band indices and the
`O(K)` overlap. … The positive outer-ball terms have joint group budgets, and the identity or cumulative histories have shared budgets."

* `cu_all`, `cu_cells` — the energies of the cells of one depth;
* `VS E b K Z C` — the sum over the groups, the blocks and the depths of a block of `‖1_E (Z_{G,s} - Z_{G,b})‖²` is at most `C`;
* `VE E b K Z C` — **the shared budget**: on every cell the energies of the differences have a common bound for all groups, and these bounds have the
  total `C`; `ve_of` — a joint budget is a shared one; `ve_zero`, `ve_sub`, `ve_le`;
* `ov_blk` — the intervals `[b, s]` inside disjoint blocks have multiplicity `K`;
* `pos_act` — a word whose letters have names is a word of positions;
* **`ve_ball`** — a coupled average of shared words under a ball projection of the group: Lemma 7.3;
* **`ve_shared`** — a coupled average of shared words: "this argument does not count the same shared history once for every group".
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act act_true act_false)
open Side (Sepd Zg Zs pf Tw Tw_apply vwD Cu uS uS_meas Ov Cu_le lemma_7_3 lemma_7_3_shared)
open Sec7 (uu uu_length at1)
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ} {l w : ℝ} {𝒢 ℬ : Type*} [Fintype 𝒢] [Fintype ℬ]

/-- The energies of the cells of one depth, for any finite set of cells. -/
theorem cu_all (s : ℕ) (T : Finset ℤ) (F : LV d l w) : ∑ c ∈ T, ‖Cu d l w s {c} F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  have h1 := Side.cov_rows (A := fun c : {c // c ∈ T} => uS l w s {(c : ℤ)}) (fun c => uS_meas l w s _) (M := 1) (fun x _ s' h => by
    refine card_le_one.2 fun a ha b hb => Subtype.ext ?_
    have h1 : gi l w s x = (a : ℤ) := h a ha
    have h2 : gi l w s x = (b : ℤ) := h b hb
    exact h1.symm.trans h2) F
  rw [Nat.cast_one, one_mul] at h1
  refine le_trans (le_of_eq ?_) h1
  exact (sum_coe_sort T fun c => ‖Cu d l w s {c} F‖ ^ 2).symm

/-- The energies of the cells which belong to a set of cells. -/
theorem cu_cells (s : ℕ) (E : Set ℤ) (T : Finset ℤ) (F : LV d l w) :
    ∑ c ∈ T, (if c ∈ E then ‖Cu d l w s {c} F‖ ^ 2 else 0) ≤ ‖Cu d l w s E F‖ ^ 2 := by
  refine le_trans (sum_le_sum fun c _ => ?_) (cu_all s T (Cu d l w s E F))
  by_cases h : c ∈ E
  · rw [if_pos h]
    have h1 : Cu d l w s {c} (Cu d l w s E F) = Cu d l w s {c} F :=
      Side.RR_inner (uS_meas l w s {c}) (uS_meas l w s E) (fun x _ hx => by
        have h2 : gi l w s x = c := hx
        show gi l w s x ∈ E
        rw [h2]
        exact h) F
    rw [h1]
  · rw [if_neg h]
    exact sq_nonneg _

/-- **The variation inside the blocks** `[b β, b β + K)`, on the cells `E G β s`, summed over the groups. -/
def VS (E : 𝒢 → ℬ → ℕ → Set ℤ) (b : ℬ → ℕ) (K : ℕ) (Z : 𝒢 → ℕ → LV d l w) (C : ℝ) : Prop :=
  ∑ G, ∑ β, ∑ j ∈ range K, ‖Cu d l w (b β + j) (E G β (b β + j)) (Z G (b β + j) - Z G (b β))‖ ^ 2 ≤ C

/-- **The shared variation inside the blocks**: on the cells `E G β s` the energies of the differences have a common bound `x` for all groups, and the sum
of `x` over the blocks, the depths and the cells is at most `C`.  A history which does not depend on the group is counted once. -/
def VE (E : 𝒢 → ℬ → ℕ → Set ℤ) (b : ℬ → ℕ) (K : ℕ) (Z : 𝒢 → ℕ → LV d l w) (C : ℝ) : Prop :=
  ∃ x : ℬ → ℕ → ℤ → ℝ, (∀ β j c, 0 ≤ x β j c) ∧
    (∀ G β, ∀ j < K, ∀ c ∈ E G β (b β + j), ‖Cu d l w (b β + j) {c} (Z G (b β + j) - Z G (b β))‖ ^ 2 ≤ x β j c) ∧
      ∀ T : ℬ → Finset ℤ, ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, x β j c ≤ C

variable {E : 𝒢 → ℬ → ℕ → Set ℤ} {b : ℬ → ℕ} {K : ℕ}

/-- **A variation summed over the groups is a shared variation.** -/
theorem ve_of {Z : 𝒢 → ℕ → LV d l w} {C : ℝ} (h : VS E b K Z C) : VE E b K Z C := by
  obtain ⟨f, hf⟩ : ∃ f : 𝒢 → ℬ → ℕ → ℤ → ℝ, f = fun G β j c =>
    if c ∈ E G β (b β + j) then ‖Cu d l w (b β + j) {c} (Z G (b β + j) - Z G (b β))‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hf0 : ∀ G β j c, 0 ≤ f G β j c := by
    intro G β j c
    rw [hf]
    show 0 ≤ if c ∈ E G β (b β + j) then ‖Cu d l w (b β + j) {c} (Z G (b β + j) - Z G (b β))‖ ^ 2 else 0
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  refine ⟨fun β j c => ∑ G, f G β j c, fun β j c => sum_nonneg fun G _ => hf0 G β j c, fun G β j _ c hc => ?_, fun T => ?_⟩
  · have h1 : f G β j c = ‖Cu d l w (b β + j) {c} (Z G (b β + j) - Z G (b β))‖ ^ 2 := by
      rw [hf]
      exact if_pos hc
    exact (le_of_eq h1.symm).trans (single_le_sum (f := fun G => f G β j c) (fun G _ => hf0 G β j c) (mem_univ G))
  · have e : ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, ∑ G, f G β j c = ∑ G, ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, f G β j c := by
      calc ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, ∑ G, f G β j c = ∑ β, ∑ j ∈ range K, ∑ G, ∑ c ∈ T β, f G β j c :=
            sum_congr rfl fun β _ => sum_congr rfl fun j _ => sum_comm
        _ = ∑ β, ∑ G, ∑ j ∈ range K, ∑ c ∈ T β, f G β j c := sum_congr rfl fun β _ => sum_comm
        _ = ∑ G, ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, f G β j c := sum_comm
    refine (le_of_eq e).trans (le_trans (sum_le_sum fun G _ => sum_le_sum fun β _ => sum_le_sum fun j _ => ?_) h)
    rw [hf]
    exact cu_cells (b β + j) (E G β (b β + j)) (T β) (Z G (b β + j) - Z G (b β))

theorem ve_le {Z : 𝒢 → ℕ → LV d l w} {C C' : ℝ} (h : VE E b K Z C) (hC : C ≤ C') : VE E b K Z C' := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨x, h0, h1, fun T => (h2 T).trans hC⟩

theorem ve_nonneg {Z : 𝒢 → ℕ → LV d l w} {C : ℝ} (h : VE E b K Z C) : 0 ≤ C := by
  obtain ⟨x, h0, _, h2⟩ := h
  exact (sum_nonneg fun β _ => sum_nonneg fun j _ => sum_nonneg fun c _ => h0 β j c).trans (h2 fun _ => ∅)

theorem ve_zero : VE E b K (fun (_ : 𝒢) (_ : ℕ) => (0 : LV d l w)) 0 := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, fun G β j _ c _ => le_of_eq ?_, fun T => le_of_eq ?_⟩
  · rw [sub_self, map_zero, norm_zero, zero_pow two_ne_zero]
  · exact sum_eq_zero fun β _ => sum_eq_zero fun j _ => sum_eq_zero fun c _ => rfl

theorem sub_sq_le {V : Type*} [NormedAddCommGroup V] (x y : V) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Differences.** -/
theorem ve_sub {Z Z' : 𝒢 → ℕ → LV d l w} {C C' : ℝ} (h : VE E b K Z C) (h' : VE E b K Z' C') :
    VE E b K (fun G s => Z G s - Z' G s) (2 * C + 2 * C') := by
  obtain ⟨x, h0, h1, h2⟩ := h
  obtain ⟨x', h0', h1', h2'⟩ := h'
  refine ⟨fun β j c => 2 * x β j c + 2 * x' β j c, fun β j c => add_nonneg (mul_nonneg zero_le_two (h0 β j c)) (mul_nonneg zero_le_two (h0' β j c)),
    fun G β j hj c hc => ?_, fun T => ?_⟩
  · have e : (Z G (b β + j) - Z' G (b β + j)) - (Z G (b β) - Z' G (b β)) =
        (Z G (b β + j) - Z G (b β)) - (Z' G (b β + j) - Z' G (b β)) := by abel
    show ‖Cu d l w (b β + j) {c} ((Z G (b β + j) - Z' G (b β + j)) - (Z G (b β) - Z' G (b β)))‖ ^ 2 ≤ 2 * x β j c + 2 * x' β j c
    rw [e, map_sub]
    exact (sub_sq_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (h1 G β j hj c hc) zero_le_two)
      (mul_le_mul_of_nonneg_left (h1' G β j hj c hc) zero_le_two))
  · have e2 : ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, (2 * x β j c + 2 * x' β j c) =
        2 * ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, x β j c + 2 * ∑ β, ∑ j ∈ range K, ∑ c ∈ T β, x' β j c := by
      simp only [sum_add_distrib, mul_sum]
    exact (le_of_eq e2).trans (add_le_add (mul_le_mul_of_nonneg_left (h2 T) zero_le_two) (mul_le_mul_of_nonneg_left (h2' T) zero_le_two))

/-- **The intervals inside disjoint blocks** have multiplicity at most `K`. -/
theorem ov_blk (hb : ∀ β β' n, b β ≤ n → n < b β + K → b β' ≤ n → n < b β' + K → β = β') :
    Ov (fun p : ℬ × Fin K => b p.1) (fun p : ℬ × Fin K => b p.1 + (p.2 : ℕ)) K := by
  intro n
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin K))) (fun p : ℬ × Fin K => p.2) (fun p _ => mem_coe.2 (mem_univ _)) ?_).trans
    (le_of_eq (by rw [card_univ, Fintype.card_fin]))
  rintro ⟨β, j⟩ hp ⟨β', j'⟩ hp' h
  obtain ⟨_, h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
  obtain ⟨_, h3, h4⟩ := mem_filter.1 (mem_coe.1 hp')
  have h1' : b β ≤ n := h1
  have h2' : n < b β + (j : ℕ) := h2
  have h3' : b β' ≤ n := h3
  have h4' : n < b β' + (j' : ℕ) := h4
  have k1 := j.isLt
  have k2 := j'.isLt
  have e : β = β' := hb β β' n h1' (by omega) h3' (by omega)
  have e' : j = j' := h
  rw [e, e']

/-- The sum over the blocks and their depths. -/
theorem blk_sum (f : ℬ → ℕ → ℝ) : ∑ p : ℬ × Fin K, f p.1 (p.2 : ℕ) = ∑ β, ∑ j ∈ range K, f β j := by
  refine (Fintype.sum_prod_type fun p : ℬ × Fin K => f p.1 (p.2 : ℕ)).trans (sum_congr rfl fun β _ => ?_)
  exact (sum_range fun j => f β j).symm

/-! ### Words of positions -/

section Words

variable {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {𝓕 : Type*}

omit [Fintype 𝒢] [Fintype ℬ] in
/-- **A word whose letters have names is a word of positions.** -/
theorem pos_act (M : 𝓕 → ℕ → ℤ → Finset (Fin d)) (t₀ : 𝓕) (n : ℕ) (F : LV d l w) : ∀ (v : List (𝓕 × Bool)) (k : ℕ) (mk : ℕ → ℕ → ℤ → Finset (Fin d)),
    (∀ j < v.length, mk (k + j) = M (at1 t₀ v j)) → act (pf hΦ mk n) (uu k v) F = act (pf hΦ M n) v F
  | [], _, _, _ => rfl
  | (f, o) :: v, k, mk₀, h => by
      have h0 : mk₀ k = M f := h 0 (Nat.succ_pos _)
      have ih := pos_act M t₀ n F v (k + 1) mk₀ fun j hj => by
        have h1 := h (j + 1) (Nat.succ_lt_succ hj)
        have e : k + 1 + j = k + (j + 1) := by omega
        rw [e]
        exact h1
      have e1 : pf hΦ mk₀ n k = pf hΦ M n f := by
        show PP hΦ (mk₀ k) n = PP hΦ (M f) n
        rw [h0]
      cases o with
      | true =>
        show pf hΦ mk₀ n k (act (pf hΦ mk₀ n) (uu (k + 1) v) F) = pf hΦ M n f (act (pf hΦ M n) v F)
        rw [ih, e1]
      | false =>
        show act (pf hΦ mk₀ n) (uu (k + 1) v) F - pf hΦ mk₀ n k (act (pf hΦ mk₀ n) (uu (k + 1) v) F) =
          act (pf hΦ M n) v F - pf hΦ M n f (act (pf hΦ M n) v F)
        rw [ih, e1]

/-- The masks of the positions of a word. -/
def psM (M : 𝓕 → ℕ → ℤ → Finset (Fin d)) (t₀ : 𝓕) (v : List (𝓕 × Bool)) (j : ℕ) : ℕ → ℤ → Finset (Fin d) := M (at1 t₀ v j)

omit [Fintype 𝒢] [Fintype ℬ] in
theorem ps_act (M : 𝓕 → ℕ → ℤ → Finset (Fin d)) (t₀ : 𝓕) (n : ℕ) (F : LV d l w) (v : List (𝓕 × Bool)) :
    act (pf hΦ (psM M t₀ v) n) (uu 0 v) F = act (pf hΦ M n) v F :=
  pos_act hΦ M t₀ n F v 0 (psM M t₀ v) fun j _ => by rw [Nat.zero_add]; rfl

variable {D : ℝ} {𝒜 : Type*} [Fintype 𝒜]

/-- **Lemma 7.3 inside the blocks**, for coupled averages of shared words under a ball projection of the group. -/
theorem ve_ball (hw : 0 < w) (hD : 2 ≤ D) {M : 𝓕 → ℕ → ℤ → Finset (Fin d)} (t₀ : 𝓕) (hF : ∀ f, Fam l w D (M f) birth φ α)
    {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)} {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ}
    (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm) (θ : 𝒜 → ℂ) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) (v : 𝒜 → List (𝓕 × Bool)) {m : ℕ}
    (hv : ∀ a, (v a).length ≤ m) (F : LV d l w) (hK : 1 ≤ K)
    (hb : ∀ β β' n, b β ≤ n → n < b β + K → b β' ≤ n → n < b β' + K → β = β') (hE : ∀ G β s, ∀ i ∈ E G β s, Use G s i) :
    VE E b K (fun G s => ∑ a, θ a • PP hΦ (bm a G) s (act (pf hΦ M s) (v a) F)) (Θ ^ 2 * (2 * K * (vwD D (m + 1) * ‖F‖) ^ 2)) := by
  have h1 := lemma_7_3 (κ := ℬ × Fin K) (r := fun p => b p.1) (t := fun p => b p.1 + (p.2 : ℕ)) (M := K) hw hD hΦ θ
    (mk := fun a => psM M t₀ (v a)) (fun a j => hF _) hS (u := fun a => uu 0 (v a)) (m := m)
    (fun a => by rw [uu_length]; exact hv a) hK (fun p => Nat.le_add_right _ _) (ov_blk hb)
    (E := fun G p => E G p.1 (b p.1 + (p.2 : ℕ))) (fun G p i hi => hE G p.1 _ i hi) F
  have e : ∀ G s, ∑ a, θ a • Zg hΦ (bm a) (psM M t₀ (v a)) (uu 0 (v a)) F G s = ∑ a, θ a • PP hΦ (bm a G) s (act (pf hΦ M s) (v a) F) := by
    intro G s
    refine sum_congr rfl fun a _ => congrArg (fun y => θ a • y) ?_
    show PP hΦ (bm a G) s (act (pf hΦ (psM M t₀ (v a)) s) (uu 0 (v a)) F) = _
    rw [ps_act hΦ M t₀ s F (v a)]
  have h0 : 0 ≤ ∑ a, ‖θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ 2 * (K : ℝ) * (vwD D (m + 1) * ‖F‖) ^ 2 := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg K)) (sq_nonneg _)
  refine ve_of ?_
  unfold VS
  refine le_trans (le_of_eq (sum_congr rfl fun G _ => ?_)) (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) h2))
  rw [← blk_sum fun β j => ‖Cu d l w (b β + j) (E G β (b β + j)) (∑ a, θ a • PP hΦ (bm a G) (b β + j) (act (pf hΦ M (b β + j)) (v a) F) -
    ∑ a, θ a • PP hΦ (bm a G) (b β) (act (pf hΦ M (b β)) (v a) F))‖ ^ 2]
  refine sum_congr rfl fun p _ => ?_
  rw [← e, ← e]

omit [Fintype 𝒢] in
/-- The restriction to all cells. -/
theorem cu_univ (n : ℕ) (F : LV d l w) : Cu d l w n Set.univ F = F := by
  refine Lp.ext ?_
  filter_upwards [RR_ae (uS_meas l w n Set.univ) F] with x hx
  have hx' : Cu d l w n Set.univ F x = (uS l w n Set.univ).indicator (fun x => F x) x := hx
  rw [hx']
  exact Set.indicator_of_mem (show x ∈ uS l w n Set.univ from Set.mem_univ _) _

/-- **A shared history inside the blocks**, counted once for all groups. -/
theorem ve_shared (hw : 0 < w) (hD : 2 ≤ D) {M : 𝓕 → ℕ → ℤ → Finset (Fin d)} (t₀ : 𝓕) (hF : ∀ f, Fam l w D (M f) birth φ α)
    (θ : 𝒜 → ℂ) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) (v : 𝒜 → List (𝓕 × Bool)) {m : ℕ} (hv : ∀ a, (v a).length ≤ m) (F : LV d l w) (hK : 1 ≤ K)
    (hb : ∀ β β' n, b β ≤ n → n < b β + K → b β' ≤ n → n < b β' + K → β = β') :
    VE E b K (fun _ s => ∑ a, θ a • act (pf hΦ M s) (v a) F) (Θ ^ 2 * (K * (vwD D (m + 1) * ‖F‖) ^ 2)) := by
  have h1 := lemma_7_3_shared (κ := ℬ × Fin K) (r := fun p => b p.1) (t := fun p => b p.1 + (p.2 : ℕ)) (M := K) hw hD hΦ θ
    (mk := fun a => psM M t₀ (v a)) (fun a j => hF _) (Act := fun _ => Set.univ) (fun _ _ _ => Set.mem_univ _) (u := fun a => uu 0 (v a)) (m := m)
    (fun a => by rw [uu_length]; exact hv a) hK (fun p => Nat.le_add_right _ _) (ov_blk hb) (fun _ => Set.univ) F
  have e : ∀ s, ∑ a, θ a • Zs hΦ (fun _ => Set.univ) (psM M t₀ (v a)) (uu 0 (v a)) F s = ∑ a, θ a • act (pf hΦ M s) (v a) F := by
    intro s
    refine sum_congr rfl fun a _ => congrArg (fun y => θ a • y) ?_
    show Cu d l w s Set.univ (act (pf hΦ (psM M t₀ (v a)) s) (uu 0 (v a)) F) = _
    rw [cu_univ, ps_act hΦ M t₀ s F (v a)]
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → LV d l w, Y = fun (s : ℕ) => ∑ a, θ a • act (pf hΦ M s) (v a) F := ⟨_, rfl⟩
  have h2 : ∑ β, ∑ j ∈ range K, ‖Y (b β + j) - Y (b β)‖ ^ 2 ≤ Θ ^ 2 * (K * (vwD D (m + 1) * ‖F‖) ^ 2) := by
    have h0 : 0 ≤ ∑ a, ‖θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
    have h3 : 0 ≤ (K : ℝ) * (vwD D (m + 1) * ‖F‖) ^ 2 := mul_nonneg (Nat.cast_nonneg K) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) h3))
    rw [← blk_sum fun β j => ‖Y (b β + j) - Y (b β)‖ ^ 2]
    refine sum_congr rfl fun p _ => ?_
    rw [cu_univ, e, e, hY]
  have hYs : ∀ s, Y s = ∑ a, θ a • act (pf hΦ M s) (v a) F := fun s => congrFun hY s
  refine ⟨fun β j c => ‖Cu d l w (b β + j) {c} (Y (b β + j) - Y (b β))‖ ^ 2, fun β j c => sq_nonneg _, fun G β j _ c _ => ?_, fun T => ?_⟩
  · exact le_of_eq (congrArg₂ (fun x y : LV d l w => ‖Cu d l w (b β + j) {c} (x - y)‖ ^ 2) (hYs (b β + j)).symm (hYs (b β)).symm)
  · exact (sum_le_sum fun β _ => sum_le_sum fun j _ => cu_all (b β + j) (T β) (Y (b β + j) - Y (b β))).trans h2

end Words

end

end TrilinearHilbert.Manuscript.Core

/-!
# The complementary band stacks

For a transfer step the outgoing filter gives the band stack `(C^q_{G,s})_q` and the other cleared slot gives `D_{G,s}`.

* `structure Flt` — the individual projections of the outgoing filter at the depth `s`: orthogonal projections which increase with the pad and
  commute with the restrictions to unions of cells of depth `s`;
* **`loc_band`** — the local energy of the stack, shifted by the offset, is at most that of the vector;
* **`ve_band`** — the variation of every band inside the blocks;
* `tw_loc`, `tw_cu` — a coupled average of words is local;
* **`flt_ball`**, **`flt_word`** — the ball filter of the group, and a cumulative filter;
* **`cpl_ball`**, **`cpl_word`**, `cpl_none`, `cpl_out` — the variation budgets of the stacks and of the other input, with one constant `cpC`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act act_true act_false act_append Nest band cut cut_succ cut_top)
open Side (Sepd pf pf_nest pf_loc Tw Tw_apply Tw_le words_lt vwD vwD_mono vwD_nonneg Cu Cu_le)
open Sec7 (shb shb_map shb_energy band_energy band_comm pad_nest)
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ} {l w : ℝ} {𝒢 ℬ : Type*} [Fintype 𝒢] [Fintype ℬ]

/-! ### The outgoing filter -/

/-- **The individual projections of the outgoing filter** `Q G s p`, for the group `G`, the depth `s` and the pad `p < P`. -/
structure Flt (P : ℕ) (Q : 𝒢 → ℕ → ℕ → LV d l w →L[ℂ] LV d l w) : Prop where
  sym : ∀ G s p u v, inner ℂ (Q G s p u) v = inner ℂ u (Q G s p v)
  idem : ∀ G s p x, Q G s p (Q G s p x) = Q G s p x
  pad : ∀ G s a b, a ≤ b → b < P → ∀ x, Q G s a (Q G s b x) = Q G s a x
  cu : ∀ G s p (E : Set ℤ) x, Q G s p (Cu d l w s E x) = Cu d l w s E (Q G s p x)

variable {P : ℕ} {Q : 𝒢 → ℕ → ℕ → LV d l w →L[ℂ] LV d l w}

omit [Fintype 𝒢] in
/-- **The local energy of the band stack.** -/
theorem loc_band (hQ : Flt P Q) (hP : 0 < P) (o : ℕ) (G : 𝒢) (s : ℕ) (E : Set ℤ) (x : LV d l w) :
    ∑ i : Fin (P + 1), ‖Cu d l w s E (shb o P (fun j => band (Q G s) P j x) i)‖ ^ 2 ≤ ‖Cu d l w s E x‖ ^ 2 := by
  have h1 : ∀ i : ℕ, Cu d l w s E (shb o P (fun j => band (Q G s) P j x) i) = shb o P (fun j => band (Q G s) P j (Cu d l w s E x)) i := by
    intro i
    refine (shb_map ((Cu d l w s E : LV d l w →L[ℂ] LV d l w) : LV d l w →ₗ[ℂ] LV d l w) o P (fun j => band (Q G s) P j x) i).trans ?_
    exact congrArg (fun F => shb o P F i) (funext fun j => (band_comm (R := Cu d l w s E) (fun p x => hQ.cu G s p E x) j x).symm)
  refine (le_of_eq (sum_congr rfl fun (i : Fin (P + 1)) _ => congrArg (fun y : LV d l w => ‖y‖ ^ 2) (h1 (i : ℕ)))).trans ?_
  refine (shb_energy o fun j => band (Q G s) P j (Cu d l w s E x)).trans (le_of_eq ?_)
  exact band_energy hP (hQ.sym G s) (hQ.idem G s) (hQ.pad G s) (Cu d l w s E x)

variable {E : 𝒢 → ℬ → ℕ → Set ℤ} {b : ℬ → ℕ} {K : ℕ}

/-- **The variation of every band.** -/
theorem ve_band {Z : 𝒢 → ℕ → LV d l w} {C : ℝ} (h0 : VE E b K Z C) (h1 : ∀ p < P, VE E b K (fun G s => Q G s p (Z G s)) C) (o i : ℕ) :
    VE E b K (fun G s => shb o P (fun j => band (Q G s) P j (Z G s)) i) (4 * C) := by
  have hC := ve_nonneg h0
  have hcut : ∀ k, VE E b K (fun G s => cut (Q G s) P k (Z G s)) C := by
    intro k
    by_cases hk : k = 0
    · have e : (fun (G : 𝒢) (s : ℕ) => cut (Q G s) P k (Z G s)) = fun _ _ => 0 := funext fun G => funext fun s => if_pos hk
      rw [e]
      exact ve_le ve_zero hC
    · by_cases hkP : k ≤ P
      · have e : (fun (G : 𝒢) (s : ℕ) => cut (Q G s) P k (Z G s)) = fun G s => Q G s (k - 1) (Z G s) := by
          funext G s
          unfold cut
          rw [if_neg hk, if_pos hkP]
        rw [e]
        exact h1 (k - 1) (by omega)
      · have e : (fun (G : 𝒢) (s : ℕ) => cut (Q G s) P k (Z G s)) = Z := by
          funext G s
          unfold cut
          rw [if_neg hk, if_neg hkP]
        rw [e]
        exact h0
  by_cases h : 2 ≤ i + o ∧ i + o ≤ P + 2
  · have e : (fun (G : 𝒢) (s : ℕ) => shb o P (fun j => band (Q G s) P j (Z G s)) i) =
        fun G s => cut (Q G s) P (i + o - 2 + 1) (Z G s) - cut (Q G s) P (i + o - 2) (Z G s) := funext fun G => funext fun s => if_pos h
    rw [e]
    exact ve_le (ve_sub (hcut _) (hcut _)) (le_of_eq (by ring))
  · have e : (fun (G : 𝒢) (s : ℕ) => shb o P (fun j => band (Q G s) P j (Z G s)) i) = fun _ _ => 0 := funext fun G => funext fun s => if_neg h
    rw [e]
    exact ve_le ve_zero (mul_nonneg (by norm_num) hC)

/-! ### Histories -/

section Hist

variable {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {𝓕 : Type*} {M : 𝓕 → ℕ → ℤ → Finset (Fin d)}
  {𝒜 : Type*} [Fintype 𝒜] {θ : 𝒜 → ℂ} {Θ : ℝ} {v : 𝒜 → List (𝓕 × Bool)}

omit [Fintype 𝒢] [Fintype ℬ] in
/-- A coupled average of words commutes with the restrictions to cells of its depth. -/
theorem tw_cu (hw : 0 < w) (n : ℕ) (E : Set ℤ) (F : LV d l w) : Tw θ v (pf hΦ M) n (Cu d l w n E F) = Cu d l w n E (Tw θ v (pf hΦ M) n F) := by
  rw [Tw_apply, Tw_apply, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, Side.word_comm (Q := pf hΦ M n) (R := Cu d l w n E) (fun f x => pf_loc hw hΦ M n n le_rfl f E x) F (v a)]

omit [Fintype 𝒢] [Fintype ℬ] in
/-- **The local size of a coupled average of words.** -/
theorem tw_loc (hw : 0 < w) (hin : ∀ f h m, M f h (m / 2) ⊆ M f (h + 1) m) (hθ : ∑ a, ‖θ a‖ ≤ Θ) (n : ℕ) (E : Set ℤ) (F : LV d l w) :
    ‖Cu d l w n E (Tw θ v (pf hΦ M) n F)‖ ≤ Θ * ‖Cu d l w n E F‖ := by
  rw [← tw_cu hΦ hw]
  exact Tw_le (pf_nest hΦ hw hin) θ v hθ n _

omit [Fintype 𝒢] in
/-- **The ball filter of the group.** -/
theorem flt_ball (hw : 0 < w) {bl : ℕ → 𝒢 → ℕ → ℤ → Finset (Fin d)} (hmo : ∀ a c, a ≤ c → c < P → ∀ G h m, bl a G h m ⊆ bl c G h m) :
    Flt P fun G s p => PP hΦ (bl p G) s where
  sym := fun G s p u v => PP_symm hΦ (bl p G) s u v
  idem := fun G s p x => PP_self hΦ (bl p G) (PP_mem hΦ (bl p G) s x)
  pad := fun G s a c hac hc x => pad_nest hΦ (hmo a c hac hc G) s x
  cu := fun G s p E x => Side.PP_Cu hΦ (bl p G) hw le_rfl E x

omit [Fintype 𝒢] in
/-- **A shared filter**: the letters `ql p` are its individual projections. -/
theorem flt_word (hw : 0 < w) {ql : ℕ → 𝓕} (hmo : ∀ a c, a ≤ c → c < P → ∀ h m, M (ql a) h m ⊆ M (ql c) h m) :
    Flt P fun (_ : 𝒢) s p => PP hΦ (M (ql p)) s where
  sym := fun _ s p u v => PP_symm hΦ (M (ql p)) s u v
  idem := fun _ s p x => PP_self hΦ (M (ql p)) (PP_mem hΦ (M (ql p)) s x)
  pad := fun _ s a c hac hc x => pad_nest hΦ (hmo a c hac hc) s x
  cu := fun _ s p E x => Side.PP_Cu hΦ (M (ql p)) hw le_rfl E x

/-- **The constant of the variation budgets.** -/
def cpC (D : ℝ) (m K : ℕ) (Θ F2 : ℝ) : ℝ := 2 * (Θ ^ 2 * (K * (vwD D (m + 2) ^ 2 * F2)))

variable {D : ℝ} {m : ℕ}

omit [Fintype 𝒢] [Fintype ℬ] in
theorem cpC_ball (hD : 2 ≤ D) (Θ : ℝ) (F : LV d l w) : Θ ^ 2 * (2 * K * (vwD D (m + 1) * ‖F‖) ^ 2) ≤ cpC D m K Θ (‖F‖ ^ 2) := by
  have h1 : vwD D (m + 1) ^ 2 ≤ vwD D (m + 2) ^ 2 := pow_le_pow_left₀ (vwD_nonneg hD _) (vwD_mono hD (Nat.le_succ _)) 2
  have h2 : (0 : ℝ) ≤ Θ ^ 2 * (K * (vwD D (m + 2) ^ 2 * ‖F‖ ^ 2)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg K) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h3 : Θ ^ 2 * (2 * K * (vwD D (m + 1) * ‖F‖) ^ 2) = 2 * (Θ ^ 2 * (K * (vwD D (m + 1) ^ 2 * ‖F‖ ^ 2))) := by ring
  have h4 : Θ ^ 2 * (K * (vwD D (m + 1) ^ 2 * ‖F‖ ^ 2)) ≤ Θ ^ 2 * (K * (vwD D (m + 2) ^ 2 * ‖F‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (Nat.cast_nonneg K)) (sq_nonneg _)
  unfold cpC
  rw [h3]
  exact mul_le_mul_of_nonneg_left h4 zero_le_two

omit [Fintype 𝒢] [Fintype ℬ] in
theorem cpC_word (hD : 2 ≤ D) (Θ : ℝ) (F : LV d l w) {m' : ℕ} (hm : m' ≤ m + 2) :
    Θ ^ 2 * (K * (vwD D m' * ‖F‖) ^ 2) ≤ cpC D m K Θ (‖F‖ ^ 2) := by
  have h1 : vwD D m' ^ 2 ≤ vwD D (m + 2) ^ 2 := pow_le_pow_left₀ (vwD_nonneg hD _) (vwD_mono hD hm) 2
  have h2 : (0 : ℝ) ≤ Θ ^ 2 * (K * (vwD D (m + 2) ^ 2 * ‖F‖ ^ 2)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg K) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h3 : Θ ^ 2 * (K * (vwD D m' * ‖F‖) ^ 2) = Θ ^ 2 * (K * (vwD D m' ^ 2 * ‖F‖ ^ 2)) := by ring
  have h4 : Θ ^ 2 * (K * (vwD D m' ^ 2 * ‖F‖ ^ 2)) ≤ Θ ^ 2 * (K * (vwD D (m + 2) ^ 2 * ‖F‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (Nat.cast_nonneg K)) (sq_nonneg _)
  unfold cpC
  rw [h3]
  linarith

section Bounds

variable (hw : 0 < w) (hD : 2 ≤ D) (t₀ : 𝓕) (hF : ∀ f, Fam l w D (M f) birth φ α) (hθ : ∑ a, ‖θ a‖ ≤ Θ) (hv : ∀ a, (v a).length ≤ m)
  (F : LV d l w) (hK : 1 ≤ K) (hb : ∀ β β' n, b β ≤ n → n < b β + K → b β' ≤ n → n < b β' + K → β = β')

include hw hD t₀ hF hθ hv hK hb

/-- The history itself, as a shared input. -/
theorem cpl_none : VE E b K (fun _ s => Tw θ v (pf hΦ M) s F) (cpC D m K Θ (‖F‖ ^ 2)) := by
  have h1 := ve_shared (E := E) hΦ hw hD t₀ hF θ hθ v hv F hK hb
  have e : (fun (_ : 𝒢) (s : ℕ) => Tw θ v (pf hΦ M) s F) = fun _ s => ∑ a, θ a • act (pf hΦ M s) (v a) F :=
    funext fun _ => funext fun s => Tw_apply θ v (pf hΦ M) s F
  rw [e]
  exact ve_le h1 (cpC_word hD Θ F (Nat.le_succ _))

/-- **The band stack of a shared filter.** -/
theorem cpl_word (ql : ℕ → 𝓕) (o i : ℕ) :
    VE E b K (fun _ s => shb o P (fun j => band (fun p => PP hΦ (M (ql p)) s) P j (Tw θ v (pf hΦ M) s F)) i) (4 * cpC D m K Θ (‖F‖ ^ 2)) := by
  refine ve_band (Q := fun (_ : 𝒢) s p => PP hΦ (M (ql p)) s) (cpl_none (E := E) hΦ hw hD t₀ hF hθ hv F hK hb) (fun p _ => ?_) o i
  have h1 := ve_shared (E := E) hΦ hw hD t₀ hF θ hθ (fun a => (ql p, true) :: v a) (m := m + 1)
    (fun a => by rw [List.length_cons]; exact Nat.succ_le_succ (hv a)) F hK hb
  have e : (fun (_ : 𝒢) (s : ℕ) => PP hΦ (M (ql p)) s (Tw θ v (pf hΦ M) s F)) =
      fun _ s => ∑ a, θ a • act (pf hΦ M s) ((ql p, true) :: v a) F := by
    funext _ s
    rw [Tw_apply, map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  show VE E b K (fun (_ : 𝒢) (s : ℕ) => PP hΦ (M (ql p)) s (Tw θ v (pf hΦ M) s F)) _
  rw [e]
  exact ve_le h1 (cpC_word hD Θ F le_rfl)

/-- **The band stack of the ball filter of the group.** -/
theorem cpl_ball {bl : ℕ → 𝒢 → ℕ → ℤ → Finset (Fin d)} {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ}
    (hS : ∀ p < P, Sepd l w birth φ α (bl p) Use Sep B W τ Dm) (hE : ∀ G β s, ∀ i ∈ E G β s, Use G s i) (o i : ℕ) :
    VE E b K (fun G s => shb o P (fun j => band (fun p => PP hΦ (bl p G) s) P j (Tw θ v (pf hΦ M) s F)) i) (4 * cpC D m K Θ (‖F‖ ^ 2)) := by
  refine ve_band (Q := fun G s p => PP hΦ (bl p G) s) (cpl_none (E := E) hΦ hw hD t₀ hF hθ hv F hK hb) (fun p hp => ?_) o i
  have h1 := ve_ball (E := E) hΦ hw hD t₀ hF (bm := fun _ : 𝒜 => bl p) (fun _ => hS p hp) θ hθ v hv F hK hb hE
  have e : (fun (G : 𝒢) (s : ℕ) => PP hΦ (bl p G) s (Tw θ v (pf hΦ M) s F)) =
      fun G s => ∑ a, θ a • PP hΦ (bl p G) s (act (pf hΦ M s) (v a) F) := by
    funext G s
    rw [Tw_apply, map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  show VE E b K (fun (G : 𝒢) (s : ℕ) => PP hΦ (bl p G) s (Tw θ v (pf hΦ M) s F)) _
  rw [e]
  exact ve_le h1 (cpC_ball hD Θ F)

/-- **The other input with a ball filter in front**, for a choice of its pads. -/
theorem cpl_out {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)} {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ}
    (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm) (hE : ∀ G β s, ∀ i ∈ E G β s, Use G s i) :
    VE E b K (fun G s => ∑ a, θ a • PP hΦ (bm a G) s (act (pf hΦ M s) (v a) F)) (cpC D m K Θ (‖F‖ ^ 2)) :=
  ve_le (ve_ball (E := E) hΦ hw hD t₀ hF hS θ hθ v hv F hK hb hE) (cpC_ball hD Θ F)

end Bounds

end Hist

end

end TrilinearHilbert.Manuscript.Core

/-!
# The blocks of the near-band terms

The index of the near-band terms is a group `g` with one of its blocks `i`.

* `bU` — the uses of the group in the block; `bE`, `bN` — the certified cells: the uses and their ancestors in the block;
* `bN_up`, `bN_dep`, `bN_mem` — they are closed under ancestors in the block; `bE_use`, **`bE_card`** — a certified cell has a certificate, and every
  point lies in the certified cells of at most `NG` groups;
* `s1_cu`, `sS_cu` — normalized sizes and local energies;
* **`blk_ok`** — the hypotheses `Blk` of Section 7.4 for complements which are given at every depth by vector functions on the root;
* `dl_cell`, **`blk_bd`** — the shared budget of the freeze differences is the sum of the shared variation budgets `VE`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Side (Cu)
open Native (cell_disjoint)
open Near (Ok2 ok2_sub s1 s1_eq s1_sub sS sS_eq cel cel_iff dpt dpt_cel cell_bud dl Blk ph ph_ok)
open scoped Classical ENNReal

noncomputable section

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-! ### The certified cells of a block -/

variable (L Rt S Ac K) in
/-- **The uses of a group in a block.** -/
def bU (p : 𝒢 × Fin nB) : Finset GridCell := (useC L Rt S Ac p.1).filter fun I => stdB K (dpt Rt I) = p.2

variable (L Rt S Ac K) in
/-- **The certified cells** of depth `s` in a block. -/
def bE (g : 𝒢) (i : Fin nB) (s : ℕ) : Set ℤ :=
  {c | ∃ I ∈ bU L Rt S Ac K (g, i), bSt K i ≤ s ∧ s ≤ dpt Rt I ∧ gi (cellLeft L Rt) (L.scale Rt.1) s (cellLeft L I) = c}

variable (L Rt S Ac K) in
/-- The certified cells as lattice cells. -/
def bN (p : 𝒢 × Fin nB) : Finset GridCell := (bU L Rt S Ac K p).biUnion fun I =>
  ((range (dpt Rt I + 1)).filter fun s => bSt K p.2 ≤ s).image fun s => cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s (cellLeft L I))

/-- The left endpoint of a cell lies in the cell. -/
theorem left_mem (L : GridLattice) (I : GridCell) : cellLeft L I ∈ cellInterval L I := ⟨le_rfl, lt_add_of_pos_right _ (L.scale_pos I.1)⟩

theorem mem_bU {p : 𝒢 × Fin nB} {I : GridCell} : I ∈ bU L Rt S Ac K p ↔
    ∃ s ∈ S, ∃ c, Ac p.1 s c ∧ I = cel L Rt s c ∧ c ∈ Finset.Ico (0 : ℤ) (2 ^ s) ∧ stdB K s = p.2 := by
  unfold bU
  rw [mem_filter, mem_useC]
  constructor
  · rintro ⟨⟨s, hs, c, h1, h2, rfl⟩, h3⟩
    rw [dpt_cel] at h3
    exact ⟨s, hs, c, h2, rfl, h1, h3⟩
  · rintro ⟨s, hs, c, h1, rfl, h2, h3⟩
    exact ⟨⟨s, hs, c, h2, h1, rfl⟩, by rw [dpt_cel]; exact h3⟩

/-- A use lies in its block. -/
theorem bU_dep (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {p : 𝒢 × Fin nB} {I : GridCell} (hI : I ∈ bU L Rt S Ac K p) :
    bSt K p.2 ≤ dpt Rt I ∧ dpt Rt I < bSt K p.2 + K ∧ I = cel L Rt (dpt Rt I) (gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)) := by
  obtain ⟨s, hs, c, _, rfl, _, hb⟩ := mem_bU.1 hI
  obtain ⟨h1, h2⟩ := in_blk hK (S1 s hs) hb
  rw [dpt_cel]
  refine ⟨h1, h2, ?_⟩
  rw [(cel_iff L Rt s c _).1 (left_mem L _)]

theorem mem_bN {p : 𝒢 × Fin nB} {J : GridCell} : J ∈ bN L Rt S Ac K p ↔ ∃ I ∈ bU L Rt S Ac K p, ∃ s, bSt K p.2 ≤ s ∧ s ≤ dpt Rt I ∧
    J = cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s (cellLeft L I)) := by
  unfold bN
  rw [mem_biUnion]
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨s, hs, h1⟩ := mem_image.1 h
    obtain ⟨h2, h3⟩ := mem_filter.1 hs
    exact ⟨I, hI, s, h3, Nat.lt_succ_iff.1 (mem_range.1 h2), h1.symm⟩
  · rintro ⟨I, hI, s, h1, h2, h3⟩
    exact ⟨I, hI, mem_image.2 ⟨s, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le h2), h1⟩, h3.symm⟩⟩

theorem bN_mem (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {p : 𝒢 × Fin nB} : ∀ J ∈ bN L Rt S Ac K p,
    ∃ s m, bSt K p.2 ≤ s ∧ s < bSt K p.2 + K ∧ m ∈ bE L Rt S Ac K p.1 p.2 s ∧ J = cel L Rt s m := by
  intro J hJ
  obtain ⟨I, hI, s, h1, h2, h3⟩ := mem_bN.1 hJ
  exact ⟨s, _, h1, lt_of_le_of_lt h2 (bU_dep hK S1 hI).2.1, ⟨I, hI, h1, h2, rfl⟩, h3⟩

/-- **A cell of the lattice is determined by its scale and one point.** -/
theorem cel_of (J : GridCell) (hJ : Rt.1 ≤ J.1) {y : ℝ} (hy : y ∈ cellInterval L J) :
    J = cel L Rt (dpt Rt J) (gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt J) y) := by
  by_contra hne
  have h1 : y ∈ cellInterval L (cel L Rt (dpt Rt J) (gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt J) y)) := (cel_iff L Rt _ _ y).2 rfl
  have h2 : J.1 = (cel L Rt (dpt Rt J) (gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt J) y)).1 := by
    show J.1 = Rt.1 + (((J.1 - Rt.1).toNat : ℕ) : ℤ)
    omega
  exact Set.disjoint_left.1 (cell_disjoint L J _ h2 hne) hy h1

/-- A larger cell has a smaller index of the scale. -/
theorem idx_le {I J : GridCell} (h : cellInterval L I ⊆ cellInterval L J) : J.1 ≤ I.1 := by
  by_contra hlt
  have h1 := Near.scale_lt L (not_le.1 hlt)
  have h2 := (Set.Ico_subset_Ico_iff (lt_add_of_pos_right (cellLeft L I) (L.scale_pos I.1))).1 h
  linarith [h2.1, h2.2]

/-- **The certified cells are closed under ancestors in the block.** -/
theorem bN_up {p : 𝒢 × Fin nB} : ∀ I ∈ bN L Rt S Ac K p, ∀ J : GridCell, cellInterval L I ⊆ cellInterval L J → Rt.1 + (bSt K p.2 : ℕ) ≤ J.1 →
    J ∈ bN L Rt S Ac K p := by
  intro I hI J hIJ hJ
  obtain ⟨I₀, hI₀, s, h1, h2, h3⟩ := mem_bN.1 hI
  have h4 : cellLeft L I₀ ∈ cellInterval L I := by
    rw [h3]
    exact (cel_iff L Rt s _ _).2 rfl
  have h5 := idx_le hIJ
  have h6 : I.1 = Rt.1 + (s : ℤ) := by
    rw [h3]
    rfl
  have h7 : dpt Rt J ≤ s := by
    show (J.1 - Rt.1).toNat ≤ s
    omega
  have h8 : bSt K p.2 ≤ dpt Rt J := by
    show bSt K p.2 ≤ (J.1 - Rt.1).toNat
    omega
  exact mem_bN.2 ⟨I₀, hI₀, dpt Rt J, h8, h7.trans h2, cel_of J (by omega) (hIJ h4)⟩

theorem bU_sub (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) (p : 𝒢 × Fin nB) : bU L Rt S Ac K p ⊆ bN L Rt S Ac K p := by
  intro I hI
  obtain ⟨h1, _, h3⟩ := bU_dep hK S1 hI
  exact mem_bN.2 ⟨I, hI, dpt Rt I, h1, le_rfl, h3⟩

/-- **A certified cell has a certificate.** -/
theorem bE_use {Use : 𝒢 → ℕ → ℤ → Prop} (hU : ∀ g s c, Ac g s c → Use g s c)
    (hcert : ∀ g r t, r ≤ t → ∀ x, Use g t (gi (cellLeft L Rt) (L.scale Rt.1) t x) → Use g r (gi (cellLeft L Rt) (L.scale Rt.1) r x))
    (g : 𝒢) (i : Fin nB) (s : ℕ) : ∀ c ∈ bE L Rt S Ac K g i s, Use g s c := by
  rintro c ⟨I, hI, _, h2, rfl⟩
  obtain ⟨t, _, c', hA, rfl, _, _⟩ := mem_bU.1 hI
  rw [dpt_cel] at h2
  refine hcert g s t h2 _ ?_
  rw [(cel_iff L Rt t c' _).1 (left_mem L _)]
  exact hU g t c' hA

/-- **Every point lies in the certified cells of at most `NG` groups.** -/
theorem bE_card [Fintype 𝒢] {NG : ℕ} {i : Fin nB} (s : ℕ) (x : ℝ)
    (hNG : (univ.filter fun g => ∃ t ∈ S, stdB K t = i ∧ ∃ y, gi (cellLeft L Rt) (L.scale Rt.1) (bSt K i) y =
      gi (cellLeft L Rt) (L.scale Rt.1) (bSt K i) x ∧ Ac g t (gi (cellLeft L Rt) (L.scale Rt.1) t y)).card ≤ NG) :
    (univ.filter fun g => gi (cellLeft L Rt) (L.scale Rt.1) s x ∈ bE L Rt S Ac K g i s).card ≤ NG := by
  refine le_trans (card_le_card fun g hg => ?_) hNG
  obtain ⟨I, hI, h1, _, h3⟩ := (mem_filter.1 hg).2
  obtain ⟨t, ht, c', hA, rfl, _, hb⟩ := mem_bU.1 hI
  refine mem_filter.2 ⟨mem_univ g, t, ht, hb, cellLeft L (cel L Rt t c'), Modes.gi_coarse (L.scale_pos Rt.1) h1 h3, ?_⟩
  rw [(cel_iff L Rt t c' _).1 (left_mem L _)]
  exact hA

/-! ### Sizes on a cell -/

variable {d : ℕ}

/-- The mass of a cell is at most the local energy. -/
theorem s1_en (F : LV d (cellLeft L Rt) (L.scale Rt.1)) (s : ℕ) (c : ℤ) :
    ENNReal.ofReal (L.scale (cel L Rt s c).1) * s1 L (ph F) (cel L Rt s c) ≤ ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} F‖ ^ 2) := by
  have h1 := cell_bud s {c} {cel L Rt s c} (fun I hI => ⟨c, rfl, mem_singleton.1 hI⟩) F
  rwa [sum_singleton] at h1

theorem of_mass {a : ℝ≥0∞} {A r : ℝ} (hr : 0 < r) (h : ENNReal.ofReal r * a ≤ ENNReal.ofReal (A * r)) : a ≤ ENNReal.ofReal A := by
  have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [ENNReal.ofReal_mul' hr.le, mul_comm (ENNReal.ofReal A)] at h
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 h

/-- The normalized size of a physical coordinate. -/
theorem s1_cu {F : LV d (cellLeft L Rt) (L.scale Rt.1)} {s : ℕ} {c : ℤ} {A : ℝ}
    (h : ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} F‖ ^ 2 ≤ A * gs (L.scale Rt.1) s) : s1 L (ph F) (cel L Rt s c) ≤ ENNReal.ofReal A := by
  have h1 := (s1_en F s c).trans (ENNReal.ofReal_le_ofReal h)
  rw [cel_scale] at h1
  exact of_mass (gs_pos (L.scale_pos Rt.1) s) h1

/-- The normalized size of a stack. -/
theorem sS_cu {κ : Type} [Fintype κ] {F : κ → LV d (cellLeft L Rt) (L.scale Rt.1)} {s : ℕ} {c : ℤ} {A : ℝ}
    (h : ∑ q, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (F q)‖ ^ 2 ≤ A * gs (L.scale Rt.1) s) :
    sS L (fun q => ph (F q)) (cel L Rt s c) ≤ ENNReal.ofReal A := by
  have h1 : ENNReal.ofReal (L.scale (cel L Rt s c).1) * sS L (fun q => ph (F q)) (cel L Rt s c) ≤ ENNReal.ofReal (A * gs (L.scale Rt.1) s) := by
    rw [sS_eq L (fun q => (ph_ok (F q)).1), mul_sum]
    refine (sum_le_sum fun q _ => s1_en (F q) s c).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal h
  rw [cel_scale] at h1
  exact of_mass (gs_pos (L.scale_pos Rt.1) s) h1

/-! ### The structure of the blocks -/

section Blocks

variable {κ : Type} [Fintype κ] {Cc : 𝒢 → κ → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {Dd : 𝒢 → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)}

/-- The complements at the scale `z`. -/
def bxc (Rt : GridCell) (Cc : 𝒢 → κ → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (p : 𝒢 × Fin nB) (z : ℤ) (q : κ) : ℝ → ℂ :=
  ph (Cc p.1 q (z - Rt.1).toNat)

def bxd (Rt : GridCell) (Dd : 𝒢 → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (p : 𝒢 × Fin nB) (z : ℤ) : ℝ → ℂ := ph (Dd p.1 (z - Rt.1).toNat)

/-- The complements frozen at the block. -/
def bfc (K : ℕ) (Cc : 𝒢 → κ → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (p : 𝒢 × Fin nB) (q : κ) : ℝ → ℂ := ph (Cc p.1 q (bSt K p.2))

def bfd (K : ℕ) (Dd : 𝒢 → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (p : 𝒢 × Fin nB) : ℝ → ℂ := ph (Dd p.1 (bSt K p.2))

/-- **The hypotheses `Blk` of Section 7.4.**  `hc` and `hd` are the local bounds of the current complements on the certified cells. -/
theorem blk_ok (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {A : ℝ} (hA : 1 ≤ A)
    (hc : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt S Ac K g i s, ∑ q, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (Cc g q s)‖ ^ 2 ≤ A * gs (L.scale Rt.1) s)
    (hd : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt S Ac K g i s, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (Dd g s)‖ ^ 2 ≤ A * gs (L.scale Rt.1) s) :
    Blk L (bU (nB := nB) L Rt S Ac K) (bN L Rt S Ac K) (fun p => Rt.1 + (bSt K p.2 : ℕ)) K (bxc Rt Cc) (bxd Rt Dd) (bfc K Cc) (bfd K Dd)
      (ENNReal.ofReal A) where
  cer := bU_sub hK S1
  up := fun p => bN_up
  dep := fun p I hI => by
    obtain ⟨s, m, h1, h2, _, h4⟩ := bN_mem hK S1 I hI
    have h5 : I.1 = Rt.1 + (s : ℤ) := by
      rw [h4]
      rfl
    show Rt.1 + ((bSt K p.2 : ℕ) : ℤ) ≤ I.1 ∧ I.1 < Rt.1 + ((bSt K p.2 : ℕ) : ℤ) + (K : ℤ)
    constructor <;> omega
  okc := fun p s q => ph_ok _
  okd := fun p s => ph_ok _
  okfc := fun p q => ph_ok _
  okfd := fun p => ph_ok _
  curc := fun p J hJ => by
    obtain ⟨s, m, _, _, h3, h4⟩ := bN_mem hK S1 J hJ
    have h5 : (J.1 - Rt.1).toNat = s := by
      have h6 := dpt_cel L Rt s m
      rw [← h4] at h6
      exact h6
    have e : bxc Rt Cc p J.1 = fun q => ph (Cc p.1 q s) := by
      funext q
      show ph (Cc p.1 q (J.1 - Rt.1).toNat) = _
      rw [h5]
    rw [e, h4]
    exact sS_cu (hc p.1 p.2 s m h3)
  curd := fun p J hJ => by
    obtain ⟨s, m, _, _, h3, h4⟩ := bN_mem hK S1 J hJ
    have h5 : (J.1 - Rt.1).toNat = s := by
      have h6 := dpt_cel L Rt s m
      rw [← h4] at h6
      exact h6
    have e : bxd Rt Dd p J.1 = ph (Dd p.1 s) := by
      show ph (Dd p.1 (J.1 - Rt.1).toNat) = _
      rw [h5]
    rw [e, h4]
    exact s1_cu (hd p.1 p.2 s m h3)
  one := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hA

variable [Fintype 𝒢]

omit [Fintype 𝒢] in
/-- The freeze differences on one certified cell. -/
theorem dl_cell {p : 𝒢 × Fin nB} {J : GridCell} {s : ℕ} {m : ℤ} (hJ : J = cel L Rt s m) :
    ENNReal.ofReal (L.scale J.1) * dl L (bxc Rt Cc) (bxd Rt Dd) (bfc K Cc) (bfd K Dd) p J ≤
      ENNReal.ofReal (∑ q, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {m} (Cc p.1 q s - Cc p.1 q (bSt K p.2))‖ ^ 2 +
        ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {m} (Dd p.1 s - Dd p.1 (bSt K p.2))‖ ^ 2) := by
  subst hJ
  have h5 : ((cel L Rt s m).1 - Rt.1).toNat = s := dpt_cel L Rt s m
  have e1 : (fun (q : κ) (y : ℝ) => bxc Rt Cc p (cel L Rt s m).1 q y - bfc K Cc p q y) =
      fun q y => ph (Cc p.1 q s) y - ph (Cc p.1 q (bSt K p.2)) y := by
    funext q y
    show ph (Cc p.1 q ((cel L Rt s m).1 - Rt.1).toNat) y - ph (Cc p.1 q (bSt K p.2)) y = ph (Cc p.1 q s) y - ph (Cc p.1 q (bSt K p.2)) y
    rw [h5]
  have e2 : (fun y : ℝ => bxd Rt Dd p (cel L Rt s m).1 y - bfd K Dd p y) = fun y => ph (Dd p.1 s) y - ph (Dd p.1 (bSt K p.2)) y := by
    funext y
    show ph (Dd p.1 ((cel L Rt s m).1 - Rt.1).toNat) y - ph (Dd p.1 (bSt K p.2)) y = ph (Dd p.1 s) y - ph (Dd p.1 (bSt K p.2)) y
    rw [h5]
  have key : ∀ F G : LV d (cellLeft L Rt) (L.scale Rt.1), ENNReal.ofReal (L.scale (cel L Rt s m).1) * s1 L (fun y => ph F y - ph G y) (cel L Rt s m) ≤
      ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {m} (F - G)‖ ^ 2) := by
    intro F G
    rw [s1_sub]
    exact s1_en (F - G) s m
  unfold dl
  rw [e1, e2, mul_add, sS_eq L (fun q => (ok2_sub (ph_ok (Cc p.1 q s)) (ph_ok (Cc p.1 q (bSt K p.2)))).1), mul_sum,
    ENNReal.ofReal_add (sum_nonneg fun q _ => sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun q _ => sq_nonneg _]
  exact add_le_add (sum_le_sum fun q _ => key _ _) (key _ _)

/-- **The shared budget of the freeze differences.** -/
theorem blk_bd (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {C C' : ℝ}
    (hc : ∀ q, VE (bE L Rt S Ac K) (bSt (nB := nB) K) K (fun g s => Cc g q s) C) (hd : VE (bE L Rt S Ac K) (bSt (nB := nB) K) K Dd C') :
    ∃ d' : GridCell → ℝ≥0∞, (∀ p, ∀ J ∈ bN (nB := nB) L Rt S Ac K p, dl L (bxc Rt Cc) (bxd Rt Dd) (bfc K Cc) (bfd K Dd) p J ≤ d' J) ∧
      ∑ J ∈ univ.biUnion (bN (nB := nB) L Rt S Ac K), ENNReal.ofReal (L.scale J.1) * d' J ≤ ENNReal.ofReal (Fintype.card κ * C + C') := by
  choose x x0 x1 x2 using hc
  obtain ⟨y, y0, y1, y2⟩ := hd
  obtain ⟨g, hg⟩ : ∃ g : Fin nB → ℕ → ℤ → ℝ, g = fun i j c => ∑ q, x q i j c + y i j c := ⟨_, rfl⟩
  have g0 : ∀ i j c, 0 ≤ g i j c := fun i j c => by
    rw [hg]
    exact add_nonneg (sum_nonneg fun q _ => x0 q i j c) (y0 i j c)
  obtain ⟨ix, hix⟩ : ∃ ix : GridCell → ℤ, ix = fun J => gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt J) (cellLeft L J) := ⟨_, rfl⟩
  have ix_cel : ∀ s m, ix (cel L Rt s m) = m := fun s m => by
    rw [hix]
    show gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt (cel L Rt s m)) (cellLeft L (cel L Rt s m)) = m
    rw [dpt_cel]
    exact (cel_iff L Rt s m _).1 (left_mem L _)
  obtain ⟨D, hD⟩ : ∃ D : GridCell → ℝ, D = fun J => ∑ i : Fin nB,
    if bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K then g i (dpt Rt J - bSt K i) (ix J) else 0 := ⟨_, rfl⟩
  have t0 : ∀ J (i : Fin nB), 0 ≤ if bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K then g i (dpt Rt J - bSt K i) (ix J) else 0 := by
    intro J i
    split_ifs
    · exact g0 _ _ _
    · exact le_rfl
  have D0 : ∀ J, 0 ≤ D J := fun J => by
    rw [hD]
    exact sum_nonneg fun i _ => t0 J i
  have r0 : ∀ J : GridCell, ENNReal.ofReal (L.scale J.1) ≠ 0 := fun J => (ENNReal.ofReal_pos.2 (L.scale_pos J.1)).ne'
  refine ⟨fun J => ENNReal.ofReal (D J) / ENNReal.ofReal (L.scale J.1), fun p J hJ => ?_, ?_⟩
  · -- the pointwise bound
    refine (ENNReal.le_div_iff_mul_le (Or.inl (r0 J)) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rw [mul_comm]
    obtain ⟨s, m, h1, h2, h3, h4⟩ := bN_mem hK S1 J hJ
    refine (dl_cell h4).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hj : j < K := by omega
    have k1 : ∀ q, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (bSt K p.2 + j) {m} (Cc p.1 q (bSt K p.2 + j) - Cc p.1 q (bSt K p.2))‖ ^ 2 ≤ x q p.2 j m :=
      fun q => x1 q p.1 p.2 j hj m h3
    have k2 : ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (bSt K p.2 + j) {m} (Dd p.1 (bSt K p.2 + j) - Dd p.1 (bSt K p.2))‖ ^ 2 ≤ y p.2 j m :=
      y1 p.1 p.2 j hj m h3
    have k3 : g p.2 j m ≤ D J := by
      have e1 : dpt Rt J = bSt K p.2 + j := by rw [h4, dpt_cel]
      have e2 : ix J = m := by rw [h4, ix_cel]
      have k4 := single_le_sum (f := fun i : Fin nB => if bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K then g i (dpt Rt J - bSt K i) (ix J) else 0)
        (fun i _ => t0 J i) (mem_univ p.2)
      have k5 : (if bSt K p.2 ≤ dpt Rt J ∧ dpt Rt J < bSt K p.2 + K then g p.2 (dpt Rt J - bSt K p.2) (ix J) else 0) = g p.2 j m := by
        rw [e1, e2, if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
      rw [hD]
      exact (le_of_eq k5.symm).trans k4
    refine le_trans ?_ k3
    rw [hg]
    exact add_le_add (sum_le_sum fun q _ => k1 q) k2
  · -- the budget
    obtain ⟨Nn, hNn⟩ : ∃ Nn : Finset GridCell, Nn = univ.biUnion (bN (nB := nB) L Rt S Ac K) := ⟨_, rfl⟩
    have hcel : ∀ J ∈ Nn, J = cel L Rt (dpt Rt J) (ix J) := by
      intro J hJ
      rw [hNn] at hJ
      obtain ⟨p, _, h⟩ := mem_biUnion.1 hJ
      obtain ⟨s, m, _, _, _, h4⟩ := bN_mem hK S1 J h
      rw [h4, dpt_cel, ix_cel]
    rw [← hNn]
    have e1 : ∑ J ∈ Nn, ENNReal.ofReal (L.scale J.1) * (ENNReal.ofReal (D J) / ENNReal.ofReal (L.scale J.1)) = ENNReal.ofReal (∑ J ∈ Nn, D J) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun J _ => D0 J]
      exact sum_congr rfl fun J _ => ENNReal.mul_div_cancel (r0 J) ENNReal.ofReal_ne_top
    refine (le_of_eq e1).trans (ENNReal.ofReal_le_ofReal ?_)
    -- one block
    have h1 : ∀ i : Fin nB, ∑ J ∈ Nn, (if bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K then g i (dpt Rt J - bSt K i) (ix J) else 0) ≤
        ∑ j ∈ range K, ∑ c ∈ Nn.image ix, g i j c := by
      intro i
      rw [← sum_filter]
      have hinj : ∀ J ∈ Nn.filter (fun J => bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K), ∀ J' ∈ Nn.filter (fun J => bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K),
          (dpt Rt J - bSt K i, ix J) = (dpt Rt J' - bSt K i, ix J') → J = J' := by
        intro J hJ J' hJ' h
        obtain ⟨a1, a2, _⟩ := mem_filter.1 hJ
        obtain ⟨b1, b2, _⟩ := mem_filter.1 hJ'
        have c1 : dpt Rt J - bSt K i = dpt Rt J' - bSt K i := congrArg Prod.fst h
        have c2 : ix J = ix J' := congrArg Prod.snd h
        have c3 : dpt Rt J = dpt Rt J' := by omega
        rw [hcel J a1, hcel J' b1, c2, c3]
      have e2 : ∑ J ∈ Nn.filter (fun J => bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K), g i (dpt Rt J - bSt K i) (ix J) =
          ∑ z ∈ (Nn.filter fun J => bSt K i ≤ dpt Rt J ∧ dpt Rt J < bSt K i + K).image (fun J => (dpt Rt J - bSt K i, ix J)), g i z.1 z.2 :=
        by rw [sum_image hinj]
      have e3 : ∑ j ∈ range K, ∑ c ∈ Nn.image ix, g i j c = ∑ z ∈ range K ×ˢ Nn.image ix, g i z.1 z.2 :=
        (sum_product (range K) (Nn.image ix) fun z : ℕ × ℤ => g i z.1 z.2).symm
      rw [e2, e3]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => g0 i z.1 z.2
      intro z hz
      obtain ⟨J, hJ, rfl⟩ := mem_image.1 hz
      obtain ⟨a1, a2, a3⟩ := mem_filter.1 hJ
      refine mem_product.2 ⟨mem_range.2 ?_, mem_image_of_mem ix a1⟩
      show dpt Rt J - bSt K i < K
      omega
    -- all blocks
    have h2 : ∑ J ∈ Nn, D J ≤ ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, g i j c := by
      rw [hD]
      refine (le_of_eq sum_comm).trans (sum_le_sum fun i _ => h1 i)
    have e4 : ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, g i j c =
        ∑ q, ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, x q i j c + ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, y i j c := by
      have k1 : ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, ∑ q, x q i j c =
          ∑ q, ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, x q i j c := by
        calc ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, ∑ q, x q i j c = ∑ i : Fin nB, ∑ j ∈ range K, ∑ q, ∑ c ∈ Nn.image ix, x q i j c :=
              sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
          _ = ∑ i : Fin nB, ∑ q, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, x q i j c := sum_congr rfl fun i _ => sum_comm
          _ = ∑ q, ∑ i : Fin nB, ∑ j ∈ range K, ∑ c ∈ Nn.image ix, x q i j c := sum_comm
      rw [← k1, ← sum_add_distrib, hg]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      exact sum_add_distrib
    refine h2.trans ((le_of_eq e4).trans (add_le_add ((sum_le_sum fun q _ => x2 q fun _ => Nn.image ix).trans (le_of_eq ?_)) (y2 fun _ => Nn.image ix)))
    rw [sum_const, card_univ, nsmul_eq_mul]

end Blocks

end

end TrilinearHilbert.Manuscript.Core

/-!
# The near-band terms of one transfer step and one offset satisfy `NDat.Ok`

* `UEn` — the square budget of a side at its uses; `uen_bud` — the same for normalized sizes;
* `nX` — the data `NDat` of a transfer step: the banded side and the untouched side of Lemma 7.4 and the two complements of `Section08/PairBlocks.lean`;
* `nEa` — the energy of the banded side in Lemma 7.4;
* **`ndat_ok`** — Lemmas 7.3 and 7.4 give the hypotheses `NDat.Ok` of Proposition 7.5;
* `nX_nb` — the near-band term of the data is the coupled band sum of `Section07/Uses.lean`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (Nest band)
open Side (Cu Cu_le Tw Tw_le Stacks SideC Blocks lemma_7_4 nst jw words_lt)
open Near (Ok2 s1 sS sS_eq cel cel_iff dpt dpt_cel cell_bud ph ph_ok NDat nbf fm Rp stacks_rp)
open scoped Classical ENNReal NNReal

noncomputable section

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ} {d dm : ℕ}

/-! ### The budget of a side at its uses -/

variable (Rt S Ac K) in
/-- **The square budget of a side at its uses**, for the vector functions `F g i s`. -/
def UEn (F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (B : ℝ) : Prop :=
  ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
    {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) ≤ ENNReal.ofReal (B * L.scale Rt.1)

/-- The normalized sizes of a stack whose local energy is bounded by that of the side. -/
theorem uen_bud {κ : Type} [Fintype κ] (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)}
    {B Θ : ℝ} (h : UEn Rt S Ac K F B) (hB : 0 ≤ B) {G : 𝒢 → Fin nB → ℕ → κ → LV d (cellLeft L Rt) (L.scale Rt.1)}
    (hG : ∀ g i s c, ∑ q, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (G g i s q)‖ ^ 2 ≤ Θ ^ 2 * ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (F g i s)‖ ^ 2) :
    Near.Bud L Rt (bU (nB := nB) L Rt S Ac K) (fun p I => sS L (fun q => ph (G p.1 p.2 (dpt Rt I) q)) I) (ENNReal.ofReal (Θ ^ 2 * B)) := by
  unfold Near.Bud
  have h1 : ∀ p : 𝒢 × Fin nB, ∀ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (L.scale I.1) * sS L (fun q => ph (G p.1 p.2 (dpt Rt I) q)) I ≤
      ENNReal.ofReal (Θ ^ 2) * ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
        {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) := by
    intro p I hI
    obtain ⟨_, _, h3⟩ := bU_dep hK S1 hI
    obtain ⟨s, hs⟩ : ∃ s, s = dpt Rt I := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = gi (cellLeft L Rt) (L.scale Rt.1) s (cellLeft L I) := ⟨_, rfl⟩
    rw [← hs] at h3 ⊢
    rw [← hc] at h3 ⊢
    rw [h3, sS_eq L (fun q => (ph_ok _).1), mul_sum, ← ENNReal.ofReal_mul (sq_nonneg Θ)]
    refine (sum_le_sum fun q _ => s1_en (G p.1 p.2 s q) s c).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (hG p.1 p.2 s c)
  refine (sum_le_sum fun p _ => sum_le_sum fun I hI => h1 p I hI).trans ?_
  have e : ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (Θ ^ 2) * ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) =
        ENNReal.ofReal (Θ ^ 2) * ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
          {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
  rw [e]
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg Θ), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg Θ) hB)]
  congr 1
  ring

/-! ### The data of one step -/

section Step

variable {𝓕 𝒜 : Type*} [Fintype 𝒜] {R : ℕ}

/-- **The data of a transfer step.**  `Pa n f` are the helper projections, `θ`, `v g` the averages already transferred, `ql g` the letters of the
filter which is transferred, `Sa`, `Sb` the two sides, `Cc`, `Dd` the complements. -/
def nX (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (Pa : ℕ → 𝓕 → LV d (cellLeft L Rt) (L.scale Rt.1) →L[ℂ] LV d (cellLeft L Rt) (L.scale Rt.1))
    (θ : 𝒜 → ℂ) (v : 𝒢 → 𝒜 → List (𝓕 × Bool)) (ql : 𝒢 → ℕ → 𝓕) (Sa Sb : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1))
    (Cc : 𝒢 → Fin (R + 1) → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)) (Dd : 𝒢 → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)) (e : Equiv.Perm (Fin 4))
    {𝒞 𝒞' : Type} (fa : 𝒢 × Fin nB → 𝒞 → Fin K → Fin (R + 1) → ℝ → ℂ) (fb : 𝒢 × Fin nB → 𝒞' → Fin K → Fin 1 → ℝ → ℂ)
    (pa : 𝒢 × Fin nB → 𝒞 → GridCell → Fin K) (pb : 𝒢 × Fin nB → 𝒞' → GridCell → Fin K) (ea : 𝒢 × Fin nB → 𝒞 → GridCell → ℂ)
    (eb : 𝒢 × Fin nB → 𝒞' → GridCell → ℂ) : NDat (𝒢 × Fin nB) 𝒞 𝒞' (Fin K) (Fin K) (Fin (R + 1)) where
  Nc := bN L Rt S Ac K
  d₀ := fun p => Rt.1 + (bSt K p.2 : ℕ)
  xc := bxc Rt Cc
  xd := bxd Rt Dd
  fc := bfc K Cc
  fd := bfd K Dd
  xa := fun p I i => ph (band (fun q => Pa (dpt Rt I) (ql p.1 q)) R i (Tw θ (v p.1) Pa (dpt Rt I) (Sa p.1 p.2 (dpt Rt I))))
  xb := fun p I _ => ph (Sb p.1 p.2 (dpt Rt I))
  fa := fa
  fb := fb
  pa := pa
  pb := pb
  ea := ea
  eb := eb
  e := e

/-- The energy of the banded side in Lemma 7.4. -/
def nEa (R K m : ℕ) (Θ E₀ : ℝ) : ℝ := ((R : ℝ) + 1) * (((2 * Θ) ^ 2 + (2 * Θ * jw K (m + 1)) ^ 2) * E₀)

/-- **Lemmas 7.3 and 7.4 give the hypotheses of Proposition 7.5** for one transfer step and one offset.  `nc` is the number of configurations. -/
theorem ndat_ok (hK : 1 ≤ K) (S1 : ∀ s ∈ S, 4 * K ≤ s) {Use : 𝒢 → ℕ → ℤ → Prop} (hact : ∀ g s c, Ac g s c → Use g s c)
    (hcert : ∀ g r t, r ≤ t → ∀ x, Use g t (gi (cellLeft L Rt) (L.scale Rt.1) t x) → Use g r (gi (cellLeft L Rt) (L.scale Rt.1) r x))
    -- the helper projections
    {Pa : ℕ → 𝓕 → LV d (cellLeft L Rt) (L.scale Rt.1) →L[ℂ] LV d (cellLeft L Rt) (L.scale Rt.1)} (hP : Nest Pa)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : 𝓕) (E : Set ℤ) (x : LV d (cellLeft L Rt) (L.scale Rt.1)),
      Pa n f (Cu d (cellLeft L Rt) (L.scale Rt.1) n' E x) = Cu d (cellLeft L Rt) (L.scale Rt.1) n' E (Pa n f x))
    (θ : 𝒜 → ℂ) (v : 𝒢 → 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) {m : ℕ} (hv : ∀ g a, (v g a).length ≤ m)
    (ql : 𝒢 → ℕ → 𝓕) (hR : 0 < R) (hQ : Flt R fun g s q => Pa s (ql g q))
    -- the sides
    {Sa Sb : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {Ea Eb : ℝ} (hEa0 : 0 ≤ Ea) (hEb0 : 0 ≤ Eb)
    (hSa : SideC (fun g s => {c | Ac g s c}) Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K 5 Ea Sa)
    (hSb : SideC (fun g s => {c | Ac g s c}) Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K 5 Eb Sb)
    {Ba Bb : ℝ} (hBa0 : 0 ≤ Ba) (hBb0 : 0 ≤ Bb) (hBa : UEn Rt S Ac K Sa Ba) (hBb : UEn Rt S Ac K Sb Bb)
    -- the complements
    {Cc : 𝒢 → Fin (R + 1) → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)} {Dd : 𝒢 → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)} {A : ℝ} (hA : 1 ≤ A)
    (hc : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt S Ac K g i s, ∑ q, ‖Cu dm (cellLeft L Rt) (L.scale Rt.1) s {c} (Cc g q s)‖ ^ 2 ≤ A * gs (L.scale Rt.1) s)
    (hd : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt S Ac K g i s, ‖Cu dm (cellLeft L Rt) (L.scale Rt.1) s {c} (Dd g s)‖ ^ 2 ≤ A * gs (L.scale Rt.1) s)
    {C C' : ℝ} (hvc : ∀ q, VE (bE L Rt S Ac K) (bSt (nB := nB) K) K (fun g s => Cc g q s) C)
    (hvd : VE (bE L Rt S Ac K) (bSt (nB := nB) K) K Dd C') (e : Equiv.Perm (Fin 4))
    -- the constants
    {nc : ℕ} (hnc : nst (Nat.clog 2 K) (Nat.clog 2 (5 * K)) ≤ nc) {P E M : ℝ≥0}
    (kA : nc * (nc * nEa R K m Θ Ea) ≤ P * E * L.scale Rt.1) (kB : nc * (nc * Eb) ≤ E * L.scale Rt.1) {Vm : ℝ}
    (hVm : ∑ p : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt S Ac K p, cellInterval L I) ≤ ENNReal.ofReal (Vm * L.scale Rt.1)) (hV0 : 0 ≤ Vm)
    (kM : nc * (nc * Vm) ≤ M) {Bd : ℝ} (hBd0 : 0 ≤ Bd) (kD : ((R : ℝ) + 1) * C + C' ≤ Bd * L.scale Rt.1) :
    ∃ (𝒞 𝒞' : Type) (_ : Fintype 𝒞) (_ : Fintype 𝒞') (fa : 𝒢 × Fin nB → 𝒞 → Fin K → Fin (R + 1) → ℝ → ℂ)
      (fb : 𝒢 × Fin nB → 𝒞' → Fin K → Fin 1 → ℝ → ℂ) (pa : 𝒢 × Fin nB → 𝒞 → GridCell → Fin K) (pb : 𝒢 × Fin nB → 𝒞' → GridCell → Fin K)
      (ea : 𝒢 × Fin nB → 𝒞 → GridCell → ℂ) (eb : 𝒢 × Fin nB → 𝒞' → GridCell → ℂ),
        (nX K S Ac Pa θ v ql Sa Sb Cc Dd e fa fb pa pb ea eb).Ok L Rt (bU (nB := nB) L Rt S Ac K) K (ENNReal.ofReal A) (ENNReal.ofReal (Θ ^ 2 * Ba))
          (ENNReal.ofReal Bb) (ENNReal.ofReal Bd) P E M := by
  have hw := L.scale_pos Rt.1
  have hBlk := std_blocks (nB := nB) (l := cellLeft L Rt) (w := L.scale Rt.1) hK hact hcert
  obtain ⟨h1, h2⟩ := lemma_7_4 hBlk hP hloc θ v hθ hv ql R hSa hSb
  have hΘ0 : 0 ≤ Θ := (sum_nonneg fun _ _ => norm_nonneg _).trans hθ
  have hEn : 0 ≤ nEa R K m Θ Ea :=
    mul_nonneg (by positivity) (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hEa0)
  have hV : ∀ p : 𝒢 × Fin nB, ∀ I ∈ bU L Rt S Ac K p, ∃ s c, bSt K p.2 ≤ s ∧ s < bSt K p.2 + K ∧ c ∈ ({c | Ac p.1 s c} : Set ℤ) ∧ I = cel L Rt s c := by
    intro p I hI
    obtain ⟨s, hs, c, h3, h4, _, h5⟩ := mem_bU.1 hI
    obtain ⟨h6, h7⟩ := in_blk hK (S1 s hs) h5
    exact ⟨s, c, h6, h7, h3, h4⟩
  obtain ⟨𝒞, i𝒞, fa, pa, ea, a1, a2, a3⟩ := stacks_rp h1 hEn (by omega) hV
  obtain ⟨𝒞', i𝒞', fb, pb, eb, b1, b2, b3⟩ := stacks_rp h2 hEb0 (by omega) hV
  refine ⟨𝒞, 𝒞', i𝒞, i𝒞', fa, fb, pa, pb, ea, eb, ?_⟩
  have n1 : ((Fintype.card 𝒞 : ℕ) : ℝ) ≤ nc := Nat.cast_le.2 (a1.trans hnc)
  have n2 : ((Fintype.card 𝒞' : ℕ) : ℝ) ≤ nc := Nat.cast_le.2 (b1.trans hnc)
  have n3 : ((nst (Nat.clog 2 K) (Nat.clog 2 (5 * K)) : ℕ) : ℝ) ≤ nc := Nat.cast_le.2 hnc
  have hnc0 : (0 : ℝ) ≤ nc := Nat.cast_nonneg nc
  -- products of the number of the configurations and an energy
  have key : ∀ (k : ℕ) (x : ℝ≥0∞) (y z : ℝ), (k : ℝ) ≤ nc → 0 ≤ y → x ≤ ENNReal.ofReal y → nc * y ≤ z → (k : ℝ≥0∞) * x ≤ ENNReal.ofReal z := by
    intro k x y z hk hy hx hz
    refine (mul_le_mul' (le_refl (k : ℝ≥0∞)) hx).trans ?_
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hk hy).trans hz)
  have hcoe : ∀ (x : ℝ≥0) (y : ℝ), ENNReal.ofReal ((x : ℝ) * y) = (x : ℝ≥0∞) * ENNReal.ofReal y := by
    intro x y
    rw [ENNReal.ofReal_mul x.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact
    { blk := blk_ok hK S1 hA hc hd
      ra := a2
      rb := b2
      ena := by
        rw [← hcoe]
        refine key _ _ _ _ n2 (mul_nonneg (Nat.cast_nonneg _) hEn) a3 ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n3 hEn) hnc0).trans (kA.trans (le_of_eq ?_))
        rw [NNReal.coe_mul]
      enb := by
        rw [← hcoe]
        refine key _ _ _ _ n1 (mul_nonneg (Nat.cast_nonneg _) hEb0) b3 ?_
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n3 hEb0) hnc0).trans kB
      sup := by
        rw [← hcoe]
        have h0 : 0 ≤ Vm * L.scale Rt.1 := mul_nonneg hV0 hw.le
        refine key _ _ (nc * (Vm * L.scale Rt.1)) _ n1 (mul_nonneg hnc0 h0) (key _ _ _ _ n2 h0 hVm le_rfl) ?_
        calc (nc : ℝ) * (nc * (Vm * L.scale Rt.1)) = nc * (nc * Vm) * L.scale Rt.1 := by ring
          _ ≤ M * L.scale Rt.1 := mul_le_mul_of_nonneg_right kM hw.le
      ba := uen_bud (κ := Fin (R + 1)) hK S1 hBa hBa0 (G := fun g i s q => band (fun q => Pa s (ql g q)) R q (Tw θ (v g) Pa s (Sa g i s))) fun g i s c => by
        have k1 := loc_band hQ hR 2 g s {c} (Tw θ (v g) Pa s (Sa g i s))
        have k2 : ∀ q : Fin (R + 1), Sec7.shb 2 R (fun j => band (fun q => Pa s (ql g q)) R j (Tw θ (v g) Pa s (Sa g i s))) (q : ℕ) =
            band (fun q => Pa s (ql g q)) R q (Tw θ (v g) Pa s (Sa g i s)) := by
          intro q
          have h3 := q.isLt
          have h4 : 2 ≤ (q : ℕ) + 2 ∧ (q : ℕ) + 2 ≤ R + 2 := ⟨by omega, by omega⟩
          exact if_pos h4
        rw [sum_congr rfl fun q _ => congrArg (fun y => ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} y‖ ^ 2) (k2 q)] at k1
        refine k1.trans ?_
        have k3 := words_lt hP hloc θ (v g) hθ (hv g) 0
        rw [← k3.loc s s le_rfl {c} (Sa g i s), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (k3.le s _) 2
      bb := by
        have k := uen_bud (κ := Fin 1) (Θ := 1) hK S1 hBb hBb0 (G := fun g i s _ => Sb g i s) fun g i s c => by
          rw [Fin.sum_univ_one, one_pow, one_mul]
        rw [one_pow, one_mul] at k
        have e1 : (fun (p : 𝒢 × Fin nB) I => sS L (fun _ : Fin 1 => ph (Sb p.1 p.2 (dpt Rt I))) I) =
            fun p I => s1 L (ph (Sb p.1 p.2 (dpt Rt I))) I := by
          funext p I
          rw [sS_eq L (fun _ => (ph_ok _).1), Fin.sum_univ_one]
        rw [e1] at k
        exact k
      bd := by
        obtain ⟨d', e1, e2⟩ := blk_bd hK S1 hvc hvd
        refine ⟨d', e1, e2.trans ?_⟩
        rw [← ENNReal.ofReal_mul hBd0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        exact kD }

/-- **The near-band term of the data** at a use of depth `s`. -/
theorem nX_nb {Pa : ℕ → 𝓕 → LV d (cellLeft L Rt) (L.scale Rt.1) →L[ℂ] LV d (cellLeft L Rt) (L.scale Rt.1)} {θ : 𝒜 → ℂ}
    {v : 𝒢 → 𝒜 → List (𝓕 × Bool)} {ql : 𝒢 → ℕ → 𝓕} {Sa Sb : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)}
    {Cc : 𝒢 → Fin (R + 1) → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)} {Dd : 𝒢 → ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)} {e : Equiv.Perm (Fin 4)}
    {𝒞 𝒞' : Type} {fa : 𝒢 × Fin nB → 𝒞 → Fin K → Fin (R + 1) → ℝ → ℂ} {fb : 𝒢 × Fin nB → 𝒞' → Fin K → Fin 1 → ℝ → ℂ}
    {pa : 𝒢 × Fin nB → 𝒞 → GridCell → Fin K} {pb : 𝒢 × Fin nB → 𝒞' → GridCell → Fin K} {ea : 𝒢 × Fin nB → 𝒞 → GridCell → ℂ}
    {eb : 𝒢 × Fin nB → 𝒞' → GridCell → ℂ} (wt : GridCell → ℝ → ℝ → ℂ) (p : 𝒢 × Fin nB) (s : ℕ) (c : ℤ) :
    (nX K S Ac Pa θ v ql Sa Sb Cc Dd e fa fb pa pb ea eb).nb L wt p (cel L Rt s c) =
      ∑ i : Fin (R + 1), fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) e
        (ph (band (fun q => Pa s (ql p.1 q)) R i (Tw θ (v p.1) Pa s (Sa p.1 p.2 s)))) (ph (Sb p.1 p.2 s)) (ph (Cc p.1 i s)) (ph (Dd p.1 s)) := by
  have e1 : dpt Rt (cel L Rt s c) = s := dpt_cel L Rt s c
  have e2 : ((cel L Rt s c).1 - Rt.1).toNat = s := e1
  show (∑ i : Fin (R + 1), fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) e
    (ph (band (fun q => Pa (dpt Rt (cel L Rt s c)) (ql p.1 q)) R i (Tw θ (v p.1) Pa (dpt Rt (cel L Rt s c)) (Sa p.1 p.2 (dpt Rt (cel L Rt s c))))))
      (ph (Sb p.1 p.2 (dpt Rt (cel L Rt s c)))) (ph (Cc p.1 i ((cel L Rt s c).1 - Rt.1).toNat)) (ph (Dd p.1 ((cel L Rt s c).1 - Rt.1).toNat))) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  show fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) e
    (ph (band (fun q => Pa (dpt Rt (cel L Rt s c)) (ql p.1 q)) R i (Tw θ (v p.1) Pa (dpt Rt (cel L Rt s c)) (Sa p.1 p.2 (dpt Rt (cel L Rt s c))))))
      (ph (Sb p.1 p.2 (dpt Rt (cel L Rt s c)))) (ph (Cc p.1 i ((cel L Rt s c).1 - Rt.1).toNat)) (ph (Dd p.1 ((cel L Rt s c).1 - Rt.1).toNat)) = _
  rw [e2, e1]

end Step

end

end TrilinearHilbert.Manuscript.Core

/-!
# The two complements of a transfer step

A cleared slot has the word of one ball filter of the current group and of cumulative filters, which are shared by all groups, and its basic argument is
the difference of two shared root projections of one function `F`.  Here the band stack and the other input of a transfer step are written in
the form of `Section08/PairBlocks.lean`.

* `hsT_eq`, `hsT_cons`, `lt_congr` — a history as a smeared word; its first letter; equal letters;
* `structure Slot` — the masks of a cleared slot: the shared cumulative masks, the ball masks of the groups, and the two root projections;
* `xsF` — the basic argument at the depth `s`; `xsF_loc`; `Slot.mx` — all shared masks; **`hs_shared`** — a history of cumulative filters is a coupled
  average of shared words applied to `F`;
* `stC`, `stD` — the band stack, shifted by the offset, and the other input;
* **`stC_loc`**, `stD_loc` — their local sizes; **`stC_ve`**, **`stD_ve`** — their variation budgets inside the blocks.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act act_true act_append Nest band avg smr smr_apply smw smw_cons Trf Tg ltr_true)
open Side (Sepd pf pf_nest pf_loc Tw Tw_apply Cu Cu_le vwD)
open Sec7 (shb hsT hsT_le hsT_cu PA pθ pks pads_eq pθ_sum zw zw_length lt_length sbt sg sg_norm)
open scoped Classical ENNReal

noncomputable section

/-! ### Histories as smeared words -/

section Hist

variable {d : ℕ} {l w : ℝ} {𝒢₀ : Type*} {R : ℕ}

theorem hsT_eq (Pr : ℕ → Tg 𝒢₀ × ℕ → LV d l w →L[ℂ] LV d l w) (u : List (Tg 𝒢₀)) (n : ℕ) (x : LV d l w) :
    hsT R Pr u n x = smw (Pr n) R (Trf.lt u) x := by
  unfold hsT
  rw [Tw_apply, pads_eq R (Pr n) (Trf.lt u) x]

/-- The outermost average of a history. -/
theorem hsT_cons (Pr : ℕ → Tg 𝒢₀ × ℕ → LV d l w →L[ℂ] LV d l w) (t : Tg 𝒢₀) (u : List (Tg 𝒢₀)) (n : ℕ) (x : LV d l w) :
    hsT R Pr (t :: u) n x = ∑ p : Fin R, (R : ℂ)⁻¹ • Pr n (t, (p : ℕ)) (hsT R Pr u n x) := by
  rw [hsT_eq, hsT_eq]
  show smr (Pr n) R (fun p => (t, p)) true (smw (Pr n) R (Trf.lt u) x) = _
  rw [smr_apply]
  unfold avg
  rw [sum_range fun p => Catalog.ltr (Pr n) (t, p) true (smw (Pr n) R (Trf.lt u) x), smul_sum]
  exact sum_congr rfl fun p _ => congrArg (fun y => (R : ℂ)⁻¹ • y) (ltr_true (Pr n) (t, (p : ℕ)) _)

/-- **Words with equal letters.** -/
theorem lt_congr {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓛 𝓛' : Type*} {g : 𝓛' → 𝓛} {P : 𝓛 × ℕ → X →L[ℂ] X} {P' : 𝓛' × ℕ → X →L[ℂ] X}
    (x : X) : ∀ u : List 𝓛', (∀ t ∈ u, ∀ p, P (g t, p) = P' (t, p)) → smw P R (Trf.lt (u.map g)) x = smw P' R (Trf.lt u) x
  | [], _ => rfl
  | t :: u, h => by
      have ih := lt_congr x u fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
      show smr P R (fun p => (g t, p)) true (smw P R (Trf.lt (u.map g)) x) = smr P' R (fun p => (t, p)) true (smw P' R (Trf.lt u) x)
      rw [ih, smr_apply, smr_apply]
      refine congrArg (avg R) (funext fun p => ?_)
      rw [ltr_true, ltr_true, h t List.mem_cons_self p]

end Hist

/-! ### The masks of a cleared slot -/

variable {d : ℕ} {l w : ℝ} {𝒢 𝒢₀ : Type*} [Fintype 𝒢] {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}

/-- **The masks of a cleared slot.**  `MG g` are the masks of the group `g`, whose current group is `g0 g`; `Mc k p` the shared masks of the cumulative
filters, `bl j p g` the ball masks, `m0` the masks of the two root projections of the basic argument; `P` is the number of the pads. -/
structure Slot (l w D : ℝ) (birth : Fin d → Set ℝ) (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (P : ℕ) (g0 : 𝒢 → 𝒢₀)
    (MG : 𝒢 → Tg 𝒢₀ × ℕ → ℕ → ℤ → Finset (Fin d)) (Mc : ℕ → ℕ → ℕ → ℤ → Finset (Fin d)) (bl : ℕ → ℕ → 𝒢 → ℕ → ℤ → Finset (Fin d))
    (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (Use : 𝒢 → ℕ → ℤ → Prop) : Prop where
  cum : ∀ g k p, MG g (.cum k, p) = Mc k p
  ball : ∀ g j p, MG g (.ball (g0 g) j, p) = bl j p g
  fc : ∀ k p, Fam l w D (Mc k p) birth φ α
  f0 : ∀ o, Fam l w D (m0 o) birth φ α
  inh : ∀ g f h m, MG g f h (m / 2) ⊆ MG g f (h + 1) m
  /-- the masks increase with the pad -/
  pc : ∀ k a c, a ≤ c → c < P → ∀ h m, Mc k a h m ⊆ Mc k c h m
  pb : ∀ j a c, a ≤ c → c < P → ∀ g h m, bl j a g h m ⊆ bl j c g h m
  sep : ∀ j, j < 4 → ∃ (Sep : ℕ → Fin d → Fin d → Prop) (B W τ Dm : ℝ), ∀ p < P, Sepd l w birth φ α (bl j p) Use Sep B W τ Dm

/-- The symbol of a cumulative filter. -/
def IsC : Tg Unit → Prop
  | .cum _ => True
  | .ball _ _ => False

/-- The words of a cleared slot: a possible ball filter in front of cumulative filters. -/
def SlW (u : List (Tg Unit)) : Prop := (∀ t ∈ u, IsC t) ∨ ∃ j < 4, ∃ v, u = .ball () j :: v ∧ ∀ t ∈ v, IsC t

variable (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {D : ℝ} {P : ℕ} {g0 : 𝒢 → 𝒢₀}
  {MG : 𝒢 → Tg 𝒢₀ × ℕ → ℕ → ℤ → Finset (Fin d)} {Mc : ℕ → ℕ → ℕ → ℤ → Finset (Fin d)} {bl : ℕ → ℕ → 𝒢 → ℕ → ℤ → Finset (Fin d)}
  {m0 : Bool → ℕ → ℤ → Finset (Fin d)} {Use : 𝒢 → ℕ → ℤ → Prop}

/-- **The basic argument at the depth `s`**: the difference of two root projections of `F`. -/
def xsF (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (F : LV d l w) (s : ℕ) : LV d l w := PP hΦ (m0 false) s F - PP hΦ (m0 true) s F

theorem xsF_loc (hw : 0 < w) (F : LV d l w) (s : ℕ) (E : Set ℤ) : ‖Cu d l w s E (xsF hΦ m0 F s)‖ ≤ 2 * ‖Cu d l w s E F‖ := by
  have h1 : ∀ o, ‖Cu d l w s E (PP hΦ (m0 o) s F)‖ ≤ ‖Cu d l w s E F‖ := by
    intro o
    rw [← Side.PP_Cu hΦ (m0 o) hw le_rfl E F]
    exact Submodule.norm_starProjection_apply_le (Wc hΦ (m0 o) s) _
  unfold xsF
  rw [map_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith [h1 false, h1 true]

/-- All shared masks: the cumulative filters and the two root projections. -/
def mxF (Mc : ℕ → ℕ → ℕ → ℤ → Finset (Fin d)) (m0 : Bool → ℕ → ℤ → Finset (Fin d)) : (Tg Unit × ℕ) ⊕ Bool → ℕ → ℤ → Finset (Fin d)
  | .inl (.cum k, p) => Mc k p
  | .inl (.ball _ _, p) => Mc 0 p
  | .inr o => m0 o

theorem mxF_fam (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) : ∀ f, Fam l w D (mxF Mc m0 f) birth φ α
  | .inl (.cum k, p) => H.fc k p
  | .inl (.ball _ _, p) => H.fc 0 p
  | .inr o => H.f0 o

/-- The weights and the words of a history of cumulative filters on `F`. -/
def shθ (P : ℕ) (u : List (Tg Unit)) (q : PA P (Trf.lt u).length × Bool) : ℂ := sg q.2 * pθ P (Trf.lt u).length q.1

def shv (P : ℕ) (u : List (Tg Unit)) (q : PA P (Trf.lt u).length × Bool) : List (((Tg Unit × ℕ) ⊕ Bool) × Bool) :=
  (zw (Trf.lt u) (pks P (Trf.lt u).length q.1)).map (fun y => (.inl y.1, y.2)) ++ [(.inr q.2, true)]

theorem shθ_sum (P : ℕ) (u : List (Tg Unit)) : ∑ q, ‖shθ P u q‖ ≤ 2 := by
  have e : ∑ q, ‖shθ P u q‖ = ∑ a : PA P (Trf.lt u).length, (‖pθ P (Trf.lt u).length a‖ + ‖pθ P (Trf.lt u).length a‖) := by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun a _ => ?_)
    rw [Fintype.sum_bool]
    show ‖sg true * pθ P (Trf.lt u).length a‖ + ‖sg false * pθ P (Trf.lt u).length a‖ = _
    rw [norm_mul, norm_mul, sg_norm, sg_norm, one_mul]
  rw [e, sum_add_distrib]
  linarith [pθ_sum P (Trf.lt u).length]

theorem shv_len (P : ℕ) (u : List (Tg Unit)) (q : PA P (Trf.lt u).length × Bool) : (shv P u q).length ≤ u.length + 1 := by
  unfold shv
  have h := lt_length u
  rw [List.length_append, List.length_map, zw_length]
  show (Trf.lt u).length + 1 ≤ u.length + 1
  omega

/-- **A history of cumulative filters is a coupled average of shared words.** -/
theorem hs_shared (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) (g : 𝒢) {u : List (Tg Unit)} (hu : ∀ t ∈ u, IsC t) (s : ℕ) (F : LV d l w) :
    hsT P (pf hΦ (MG g)) (u.map (sbt (g0 g))) s (xsF hΦ m0 F s) = Tw (shθ P u) (shv P u) (pf hΦ (mxF Mc m0)) s F := by
  have h1 : hsT P (pf hΦ (MG g)) (u.map (sbt (g0 g))) s (xsF hΦ m0 F s) =
      smw (fun f : Tg Unit × ℕ => pf hΦ (mxF Mc m0) s (.inl f)) P (Trf.lt u) (xsF hΦ m0 F s) := by
    rw [hsT_eq]
    refine lt_congr (xsF hΦ m0 F s) u fun t ht p => ?_
    cases t with
    | cum k =>
      show PP hΦ (MG g (.cum k, p)) s = PP hΦ (Mc k p) s
      rw [H.cum]
    | ball _ j => exact absurd (hu _ ht) (fun h => h)
  rw [h1, pads_eq P (fun f : Tg Unit × ℕ => pf hΦ (mxF Mc m0) s (.inl f)) (Trf.lt u), Tw_apply]
  refine Eq.trans (sum_congr rfl fun a _ => ?_) (Fintype.sum_prod_type _).symm
  -- one choice of the pads
  obtain ⟨v, hv⟩ : ∃ v, v = zw (Trf.lt u) (pks P (Trf.lt u).length a) := ⟨_, rfl⟩
  have h2 : ∀ o, act (pf hΦ (mxF Mc m0) s) (shv P u (a, o)) F =
      act (fun f : Tg Unit × ℕ => pf hΦ (mxF Mc m0) s (.inl f)) v (PP hΦ (m0 o) s F) := by
    intro o
    have e1 : shv P u (a, o) = v.map (fun y => ((.inl y.1 : (Tg Unit × ℕ) ⊕ Bool), y.2)) ++ [(.inr o, true)] := by
      rw [hv]
      rfl
    rw [e1, act_append]
    exact (Catalog.act_comp (pf hΦ (mxF Mc m0) s) (fun f : Tg Unit × ℕ => (.inl f : (Tg Unit × ℕ) ⊕ Bool)) (PP hΦ (m0 o) s F) v).symm
  rw [Fintype.sum_bool, h2, h2, ← hv]
  unfold xsF
  rw [Catalog.act_sub, smul_sub]
  show _ = ((-1 : ℂ) * pθ P (Trf.lt u).length a) • _ + ((1 : ℂ) * pθ P (Trf.lt u).length a) • _
  rw [neg_one_mul, one_mul, neg_smul, sub_eq_add_neg, add_comm]

/-! ### The stack and the other input -/

/-- **The complementary band stack** of the step with the filter `t` and the remaining word `u`, at the offset `o`. -/
def stC (P : ℕ) (MG : 𝒢 → Tg 𝒢₀ × ℕ → ℕ → ℤ → Finset (Fin d)) (g0 : 𝒢 → 𝒢₀) (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (F : LV d l w) (t : Tg Unit)
    (u : List (Tg Unit)) (o : ℕ) (g : 𝒢) (i : Fin (P + 1)) (s : ℕ) : LV d l w :=
  shb o P (fun j => band (fun p => pf hΦ (MG g) s (sbt (g0 g) t, p)) P j (hsT P (pf hΦ (MG g)) (u.map (sbt (g0 g))) s (xsF hΦ m0 F s))) i

/-- **The other input** of a step. -/
def stD (P : ℕ) (MG : 𝒢 → Tg 𝒢₀ × ℕ → ℕ → ℤ → Finset (Fin d)) (g0 : 𝒢 → 𝒢₀) (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (F : LV d l w)
    (u : List (Tg Unit)) (g : 𝒢) (s : ℕ) : LV d l w := hsT P (pf hΦ (MG g)) (u.map (sbt (g0 g))) s (xsF hΦ m0 F s)

/-- The filters of a slot. -/
theorem slot_flt (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) (hw : 0 < w) (t : Tg Unit) :
    Flt P fun g s p => pf hΦ (MG g) s (sbt (g0 g) t, p) where
  sym := fun g s p u v => PP_symm hΦ (MG g (sbt (g0 g) t, p)) s u v
  idem := fun g s p x => PP_self hΦ (MG g (sbt (g0 g) t, p)) (PP_mem hΦ (MG g (sbt (g0 g) t, p)) s x)
  pad := fun g s a c hac hc x => by
    refine Sec7.pad_nest hΦ (fun h m => ?_) s x
    cases t with
    | cum k =>
      show MG g (.cum k, a) h m ⊆ MG g (.cum k, c) h m
      rw [H.cum, H.cum]
      exact H.pc k a c hac hc h m
    | ball _ j =>
      show MG g (.ball (g0 g) j, a) h m ⊆ MG g (.ball (g0 g) j, c) h m
      rw [H.ball, H.ball]
      exact H.pb j a c hac hc g h m
  cu := fun g s p E x => Side.PP_Cu hΦ (MG g (sbt (g0 g) t, p)) hw le_rfl E x

theorem stD_loc (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) (hw : 0 < w) (F : LV d l w) (u : List (Tg Unit)) (g : 𝒢) (s : ℕ) (E : Set ℤ) :
    ‖Cu d l w s E (stD hΦ P MG g0 m0 F u g s)‖ ^ 2 ≤ 4 * ‖Cu d l w s E F‖ ^ 2 := by
  have hn := pf_nest hΦ hw (H.inh g)
  have h1 : ‖Cu d l w s E (stD hΦ P MG g0 m0 F u g s)‖ ≤ 2 * ‖Cu d l w s E F‖ := by
    unfold stD
    rw [← hsT_cu P hn (pf_loc hw hΦ (MG g)) (u.map (sbt (g0 g))) le_rfl E]
    exact (hsT_le P hn _ s _).trans (xsF_loc hΦ hw F s E)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  ring

/-- **The local size of the stack.** -/
theorem stC_loc (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) (hw : 0 < w) (hP : 0 < P) (F : LV d l w) (t : Tg Unit) (u : List (Tg Unit)) (o : ℕ)
    (g : 𝒢) (s : ℕ) (E : Set ℤ) : ∑ i, ‖Cu d l w s E (stC hΦ P MG g0 m0 F t u o g i s)‖ ^ 2 ≤ 4 * ‖Cu d l w s E F‖ ^ 2 :=
  (loc_band (slot_flt hΦ H hw t) hP o g s E (stD hΦ P MG g0 m0 F u g s)).trans (stD_loc hΦ H hw F u g s E)

section Budgets

variable {ℬ : Type*} [Fintype ℬ] {E : 𝒢 → ℬ → ℕ → Set ℤ} {b : ℬ → ℕ} {K m : ℕ} (H : Slot l w D birth φ α P g0 MG Mc bl m0 Use) (hw : 0 < w) (hD : 2 ≤ D)
  (F : LV d l w) (hK : 1 ≤ K) (hb : ∀ β β' n, b β ≤ n → n < b β + K → b β' ≤ n → n < b β' + K → β = β') (hE : ∀ g β s, ∀ i ∈ E g β s, Use g s i)

include H hw hD hK hb hE

/-- **The variation of the stack**, when the remaining word has cumulative filters only. -/
theorem stC_ve {t : Tg Unit} (ht : IsC t ∨ ∃ j < 4, t = .ball () j) {u : List (Tg Unit)} (hu : ∀ t ∈ u, IsC t) (hm : u.length + 1 ≤ m) (o : ℕ)
    (i : Fin (P + 1)) : VE E b K (fun g s => stC hΦ P MG g0 m0 F t u o g i s) (4 * cpC D m K 2 (‖F‖ ^ 2)) := by
  have hv : ∀ q, (shv P u q).length ≤ m := fun q => (shv_len P u q).trans hm
  have hF := mxF_fam (g0 := g0) H
  rcases ht with ht | ⟨j, hj, rfl⟩
  · -- a cumulative filter
    cases t with
    | ball _ j => exact absurd ht (fun h => h)
    | cum k =>
      have h1 := cpl_word (P := P) (E := E) hΦ hw hD (.inr true) hF (shθ_sum P u) hv F hK hb (fun p => .inl (.cum k, p)) o i
      have e : (fun g s => stC hΦ P MG g0 m0 F (.cum k) u o g i s) = fun (_ : 𝒢) s => shb o P (fun j => band (fun p =>
          PP hΦ (mxF Mc m0 (.inl (.cum k, p))) s) P j (Tw (shθ P u) (shv P u) (pf hΦ (mxF Mc m0)) s F)) i := by
        funext g s
        have e1 : (fun p => pf hΦ (MG g) s (sbt (g0 g) (.cum k), p)) = fun p => PP hΦ (mxF Mc m0 (.inl (.cum k, p))) s := by
          funext p
          show PP hΦ (MG g (.cum k, p)) s = PP hΦ (Mc k p) s
          rw [H.cum]
        unfold stC
        rw [hs_shared hΦ H g hu s F, e1]
      rw [e]
      exact h1
  · -- the ball filter
    obtain ⟨Sep, B, W, τ, Dm, hS⟩ := H.sep j hj
    have h1 := cpl_ball (P := P) (E := E) hΦ hw hD (.inr true) hF (shθ_sum P u) hv F hK hb (bl := bl j) hS hE o i
    have e : (fun g s => stC hΦ P MG g0 m0 F (.ball () j) u o g i s) = fun g s => shb o P (fun j' => band (fun p => PP hΦ (bl j p g) s) P j'
        (Tw (shθ P u) (shv P u) (pf hΦ (mxF Mc m0)) s F)) i := by
      funext g s
      have e1 : (fun p => pf hΦ (MG g) s (sbt (g0 g) (.ball () j), p)) = fun p => PP hΦ (bl j p g) s := by
        funext p
        show PP hΦ (MG g (.ball (g0 g) j, p)) s = PP hΦ (bl j p g) s
        rw [H.ball]
      unfold stC
      rw [hs_shared hΦ H g hu s F, e1]
    rw [e]
    exact h1

/-- **The variation of the other input.** -/
theorem stD_ve {u : List (Tg Unit)} (hu : SlW u) (hm : u.length + 1 ≤ m) :
    VE E b K (fun g s => stD hΦ P MG g0 m0 F u g s) (cpC D m K 2 (‖F‖ ^ 2)) := by
  have hF := mxF_fam (g0 := g0) H
  rcases hu with hu | ⟨j, hj, v, rfl, hv⟩
  · have h1 := cpl_none (E := E) hΦ hw hD (.inr true) hF (shθ_sum P u) (fun q => (shv_len P u q).trans hm) F hK hb
    have e : (fun g s => stD hΦ P MG g0 m0 F u g s) = fun (_ : 𝒢) s => Tw (shθ P u) (shv P u) (pf hΦ (mxF Mc m0)) s F :=
      funext fun g => funext fun s => hs_shared hΦ H g hu s F
    rw [e]
    exact h1
  · obtain ⟨Sep, B, W, τ, Dm, hS⟩ := H.sep j hj
    rw [List.length_cons] at hm
    have hθ : ∑ a : Fin P × (PA P (Trf.lt v).length × Bool), ‖(P : ℂ)⁻¹ * shθ P v a.2‖ ≤ 2 := by
      have e1 : ∑ a : Fin P × (PA P (Trf.lt v).length × Bool), ‖(P : ℂ)⁻¹ * shθ P v a.2‖ = ∑ _p : Fin P, (P : ℝ)⁻¹ * ∑ q, ‖shθ P v q‖ := by
        refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun p _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [norm_mul, norm_inv, Complex.norm_natCast]
      rw [e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rcases Nat.eq_zero_or_pos P with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
        exact zero_le_two
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0.ne'), one_mul]
        exact shθ_sum P v
    have h1 := cpl_out (E := E) hΦ hw hD (.inr true) hF hθ (v := fun a => shv P v a.2) (fun a => (shv_len P v a.2).trans (by omega)) F hK hb
      (bm := fun a => bl j (a.1 : ℕ)) (fun a => hS (a.1 : ℕ) a.1.isLt) hE (m := m)
    have e : (fun g s => stD hΦ P MG g0 m0 F (.ball () j :: v) g s) = fun g s => ∑ a : Fin P × (PA P (Trf.lt v).length × Bool),
        ((P : ℂ)⁻¹ * shθ P v a.2) • PP hΦ (bl j (a.1 : ℕ) g) s (act (pf hΦ (mxF Mc m0) s) (shv P v a.2) F) := by
      funext g s
      show hsT P (pf hΦ (MG g)) (sbt (g0 g) (.ball () j) :: v.map (sbt (g0 g))) s (xsF hΦ m0 F s) = _
      rw [hsT_cons, hs_shared hΦ H g hv s F]
      refine Eq.trans (sum_congr rfl fun p _ => ?_) (Fintype.sum_prod_type _).symm
      have e2 : pf hΦ (MG g) s (sbt (g0 g) (.ball () j), (p : ℕ)) = PP hΦ (bl j (p : ℕ) g) s := by
        show PP hΦ (MG g (.ball (g0 g) j, (p : ℕ))) s = _
        rw [H.ball]
      rw [e2, Tw_apply, map_sum, smul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_smul]
    rw [e]
    exact h1

end Budgets

end

end TrilinearHilbert.Manuscript.Core

/-!
# The masks of the cleared slots of a leaf

* `bm_rad`, `fil_pad`, `msk_pad` — the masks increase with the pad;
* `mgZ` — the masks of a refined group in a slot: the cumulative ones, and the ball masks restricted to the cells at which the primary centre is present;
* **`gz_slot`** — they satisfy the conditions `Slot` of `Section08/PairBlocks.lean`;
* **`mgZ_atC`** — at the cells of the group they give the individual projections of the slot;
* `acz_uniq` — at most one refined group over a current group is active at a cell; `acz_crt`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro gi gi_half gs gs_pos PP wd wd_length Fam)
open Mask (GroupData)
open Modes (lpt)
open Catalog (Vec Dat Lab Fil Leaf Tg jj)
open TagGraph (TagT)
open Side (Sepd pf)
open Sec6 (sfx BCol Ky Vy Vx TreeP kd tg0)
open scoped Classical

noncomputable section

section Pads

variable {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}

/-- **The balls increase with the radius.** -/
theorem bm_rad (w : List Bool) (G : ℕ × GroupData) {h h' : ℝ} (hh : h ≤ h') : T.Bm x y w G h ⊆ T.Bm x y w G h' := by
  rintro q ⟨q1, q2, s0, hs, v0, hc, k1, k2, k3⟩
  refine ⟨q1, q2, s0, hs, v0, hc, by linarith, by linarith, k3.trans ?_⟩
  refine mul_le_mul_of_nonneg_left hh ?_
  unfold Mask.PathData.R Mask.PathData.b2
  positivity

variable {g H : ℕ} {Z : ℝ} {B : BCol g H Z} {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky g H Z ⊕ ℕ)}
  {Act : Set (List Bool)} {P : ℕ} {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- **The individual masks increase with the pad.** -/
theorem fil_pad (u : List Bool) (i : Fin 4) {p p' : ℕ} (hp : p ≤ p') : ∀ t : Tg (ℕ × GroupData),
    ((B.dat T x y a r W z Act P).fil u i t p).mask ⊆ ((B.dat T x y a r W z Act P).fil u i t p').mask
  | .cum m => by
    have h1 : (p : ℝ) ≤ p' := Nat.cast_le.2 hp
    rintro v ⟨hv, v', hv', h2, h3⟩
    exact ⟨hv, v', hv', h2, by linarith⟩
  | .ball Γ j => by
    have h1 : (p : ℝ) ≤ p' := Nat.cast_le.2 hp
    intro v hv
    exact bm_rad u Γ (by linarith) hv

/-- The global masks increase with the pad. -/
theorem msk_pad (N : ℕ) (i : Fin 4) (t : Tg (ℕ × GroupData)) {p p' : ℕ} (hp : p ≤ p') (h : ℕ) (m : ℤ) :
    msk (B.dat T x y a r W z Act P) cat N i t p h m ⊆ msk (B.dat T x y a r W z Act P) cat N i t p' h m := by
  intro k hk
  obtain ⟨_, h3, h4⟩ := mem_filter.1 hk
  refine mem_filter.2 ⟨mem_univ k, h3, ?_⟩
  have e1 : ((B.dat T x y a r W z Act P).fil (sfx (wd h m) N) i t p).slot = ((B.dat T x y a r W z Act P).fil (sfx (wd h m) N) i t p').slot := by
    cases t with
    | cum m => rfl
    | ball Γ j => rfl
  have e2 : ((B.dat T x y a r W z Act P).fil (sfx (wd h m) N) i t p).rank = ((B.dat T x y a r W z Act P).fil (sfx (wd h m) N) i t p').rank := by
    cases t with
    | cum m => rfl
    | ball Γ j => rfl
  have e3 := fil_pad (B := B) (T := T) (x := x) (y := y) (a := a) (r := r) (W := W) (z := z) (Act := Act) (P := P) (sfx (wd h m) N) i hp t
  rcases hg : gn (B.dat T x y a r W z Act P) cat N k with k' | q
  · rw [hg] at h4
    obtain ⟨a1, a2⟩ := h4
    exact ⟨a1.trans e1, e3 a2⟩
  · rw [hg] at h4
    obtain ⟨a1, a2, a3⟩ := h4
    exact ⟨a1.trans e1, a2.trans (le_of_eq e2), e3 a3⟩

end Pads

section Slots

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

variable (B x y a r W z Act P cat) in
/-- **The masks of the refined group `G`** in the slot `i`. -/
def mgZ (N b' c : ℕ) (i : Fin 4) (G : Gz T H N b' c) : Tg (ℕ × GroupData) × ℕ → ℕ → ℤ →
    Finset (Fin (gd (BCol.dat B T x y a r W z Act P) cat N))
  | (.cum k, p) => msk (BCol.dat B T x y a r W z Act P) cat N i (.cum k) p
  | (.ball Γ j, p) => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ j) p)

/-- **The conditions `Slot`** for a slot of a leaf. -/
theorem gz_slot (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' c Q Nc : ℕ} {D : ℝ} (hQ : ∀ i u, (B.ls i u).length ≤ Q)
    (hN : ∀ u, (cat u).length ≤ Nc) (h1 : cB 5 H + 1 ≤ D) (h2 : ((4 * Q + Nc : ℕ) : ℝ) ≤ D) (h3 : max Z 1 ≤ D) (i : Fin 4)
    (hsep : ∃ (Sep : ℕ → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' c) a r (bG (BCol.dat B T x y a r W z Act P) cat N)
        (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N)
        (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀) :
    Core.Slot a r D (bG (BCol.dat B T x y a r W z Act P) cat N) (fG (BCol.dat B T x y a r W z Act P) cat N)
      (wG (BCol.dat B T x y a r W z Act P) cat N) P (fun G : Gz T H N b' c => G.1.1) (mgZ B x y a r W z Act P cat N b' c i)
      (fun k p => msk (BCol.dat B T x y a r W z Act P) cat N i (.cum k) p)
      (fun j p G => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 j) p)) (m0B B x y a r W z Act P cat N i)
      (fun G => CrtZ (BCol.dat B T x y a r W z Act P) G) where
  cum := fun _ _ _ => rfl
  ball := fun _ _ _ => rfl
  fc := fun k p => dat_fam Gr hQ hN h1 h2 h3 N i (.cum k) p
  f0 := fun o => dat_famb Gr hQ hN h1 h2 h3 N (Abs i (cond o True False))
  inh := fun G f h m => by
    obtain ⟨t, p⟩ := f
    cases t with
    | cum k => exact msk_inh Gr N i (.cum k) p h m
    | ball Γ j => exact gat_inh (cz_step _ _) N (fun h m => msk_inh Gr N i (.ball Γ j) p h m) h m
  pc := fun k p p' hp _ h m => msk_pad N i (.cum k) hp h m
  pb := fun j p p' hp _ G h m => by
    intro k hk
    obtain ⟨k1, k2⟩ := mem_gat.1 hk
    exact mem_gat.2 ⟨k1, msk_pad N i (.ball G.1.1 j) hp h m k2⟩
  sep := fun j hj => by
    obtain ⟨Sep, BΦ, W', τ, M₀, hS⟩ := hsep
    exact ⟨Sep, BΦ, W', τ, M₀, fun p hp => gz_sepd Gr.hr (hS (Nat.lt_succ_iff.1 hj) hp)⟩

/-- **At a cell of the group** the masks give the individual projections of the slot. -/
theorem mgZ_atC (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' c h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h))
    (i : Fin 4) {G : Gz T H N b' c} (hG : Czg G (wd h m)) :
    AtC (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m i (pf (Sec7.hG Gr N) (mgZ B x y a r W z Act P cat N b' c i G)) := by
  rintro ⟨t, p⟩ X
  cases t with
  | cum k => exact UG_PP Gr hN hm i (.cum k, p) X
  | ball Γ j => exact (ug_gat Gr hN hm hG i (.ball Γ j) p X).trans (UG_PP Gr hN hm i (.ball Γ j, p) X)

/-- **At most one refined group over a current group** is active at a cell. -/
theorem acz_uniq {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {N b' c : ℕ} (G G' : Gz T H N b' c) (h : ℕ) (m : ℤ) (h1 : AcZ S G h m) (h2 : AcZ S G' h m)
    (e : G.1.1 = G'.1.1) : G = G' := by
  have p1 : Cz T G.1.1.2.z G.2.1.1 (wd h m) := h1.2.2.2
  have p2 : Cz T G'.1.1.2.z G'.2.1.1 (wd h m) := h2.2.2.2
  rw [← e] at p2
  exact Prod.ext (Subtype.ext e) (Subtype.ext (Subtype.ext (cz_uniq p1 p2)))

/-- An active cell is a certificate. -/
theorem acz_crt {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {N b' c : ℕ} {G : Gz T H N b' c} {h : ℕ} {m : ℤ} (h1 : AcZ S G h m) : CrtZ S G h m :=
  ⟨wd h m, h1.2.1, le_of_eq (wd_length h m).symm, Sec6.sfx_self _ (le_of_eq (wd_length h m)), h1.2.2.1, h1.2.2.2⟩

end Slots

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The terms with exactly two sides: from one use to the whole leaf

* `gsm_blk`, `use_blk` — a sum over the groups is a sum over the groups with their blocks, since every use lies in one block;
* `duo_smul`, `tri_smul` — unimodular factors;
* **`pair_spl`** — Proposition 7.5 for the expansion of Lemma 6.9.  At every use the form of two sides and two whole outputs is a sum of near-band terms
  with their coefficients, of main terms with unimodular factors, and of a numerical error with the two side sizes.  The main terms are split by
  `Near.main_term`; the outcome is the hypothesis `hpair` of `leaf_bound` for one pair of sides.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Near (Ok2 s1 cel dpt dpt_cel Tri Duo gsm gsm_congr gsm_add gsm_sum gsm_mul NDat fm Spl prop_7_5 main_term L72 nb19 cost3 union_len spl_congr)
open scoped Classical ENNReal NNReal

noncomputable section

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-! ### Groups and blocks -/

/-- **A sum over the groups is a sum over the groups with their blocks.** -/
theorem gsm_blk (hlt : ∀ s ∈ S, stdB K s < nB) (z : 𝒢 → GridCell → ℂ) (I : GridCell) :
    gsm (bU (nB := nB) L Rt S Ac K) (fun p I => z p.1 I) I = gsm (useC L Rt S Ac) z I := by
  unfold gsm
  refine (Fintype.sum_prod_type fun p : 𝒢 × Fin nB => if I ∈ bU L Rt S Ac K p then z p.1 I else 0).trans (sum_congr rfl fun g _ => ?_)
  by_cases h : I ∈ useC L Rt S Ac g
  · obtain ⟨s, hs, c, _, _, e⟩ := mem_useC.1 h
    have h1 : stdB K (dpt Rt I) < nB := by
      rw [← e, dpt_cel]
      exact hlt s hs
    rw [if_pos h, sum_eq_single (⟨stdB K (dpt Rt I), h1⟩ : Fin nB)]
    · exact if_pos (show I ∈ bU L Rt S Ac K (g, ⟨stdB K (dpt Rt I), h1⟩) from mem_filter.2 ⟨h, rfl⟩)
    · intro i _ hi
      refine if_neg fun h2 => hi ?_
      have h3 : stdB K (dpt Rt I) = i := (mem_filter.1 h2).2
      exact (Fin.ext h3).symm
    · exact fun h2 => absurd (mem_univ _) h2
  · rw [if_neg h]
    exact sum_eq_zero fun i _ => if_neg fun h2 => h (mem_filter.1 h2).1

/-- The uses of all groups and blocks are the uses of all groups. -/
theorem use_blk (hlt : ∀ s ∈ S, stdB K s < nB) : univ.biUnion (bU (nB := nB) L Rt S Ac K) = univ.biUnion (useC L Rt S Ac) := by
  ext I
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := mem_biUnion.1 h
    exact mem_biUnion.2 ⟨p.1, mem_univ _, (mem_filter.1 hp).1⟩
  · intro h
    obtain ⟨g, _, hg⟩ := mem_biUnion.1 h
    obtain ⟨s, hs, c, _, _, e⟩ := mem_useC.1 hg
    have h1 : stdB K (dpt Rt I) < nB := by
      rw [← e, dpt_cel]
      exact hlt s hs
    exact mem_biUnion.2 ⟨(g, ⟨stdB K (dpt Rt I), h1⟩), mem_univ _, mem_filter.2 ⟨hg, rfl⟩⟩

/-! ### Factors -/

section Factors

variable {𝒱 : Type*} [Fintype 𝒱] {U : 𝒱 → Finset GridCell} {z : 𝒱 → GridCell → ℂ} {D A B C : ℝ≥0∞}

theorem duo_smul (h : Duo L Rt U z D A B) {κ : ℂ} (hκ : ‖κ‖ ≤ 1) : Duo L Rt U (fun g I => κ * z g I) D A B := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨a, b, fun g I hI => ?_, h2, h3⟩
  rw [enorm_mul]
  refine (mul_le_mul' (Detect.enorm_le_one hκ) (h1 g I hI)).trans (le_of_eq (one_mul _))

theorem tri_smul (h : Tri L Rt U z D A B C) {κ : ℂ} (hκ : ‖κ‖ ≤ 1) : Tri L Rt U (fun g I => κ * z g I) D A B C := by
  obtain ⟨a, b, c, h1, h2⟩ := h
  refine ⟨a, b, c, fun g I hI => ?_, h2⟩
  rw [enorm_mul]
  refine (mul_le_mul' (Detect.enorm_le_one hκ) (h1 g I hI)).trans (le_of_eq (one_mul _))

theorem tri_le (h : Tri L Rt U z D A B C) {D' : ℝ≥0∞} (hD : D ≤ D') : Tri L Rt U z D' A B C := by
  obtain ⟨a, b, c, h1, h2⟩ := h
  exact ⟨a, b, c, fun g I hI => (h1 g I hI).trans (mul_le_mul_left hD _), h2⟩

end Factors

/-! ### The estimate of one pair of sides -/

/-- **Proposition 7.5 for one pair of sides of a leaf.**  `z g I` is the form of the two sides and of the two whole outputs at the use `I`.  The hypothesis
`hz` is the expansion of Lemma 6.9 at the use; `ma t` are the banded sides of the main terms, `sb` the untouched side, `Bc`, `Bd` the whole basic inputs. -/
theorem pair_spl {pe q c0 C0 : ℝ} {Cq : ℝ≥0∞} (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ pe) (hq1 : pe ≤ 1)
    (hlt : ∀ s ∈ S, stdB K s < nB) {N : ℕ} (hN : ∀ p, CellDepthRange (bU (nB := nB) L Rt S Ac K p) N) {wt : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) (hRt : ∀ g, ∀ I ∈ useC L Rt S Ac g, cellInterval L I ⊆ cellInterval L Rt)
    -- the near-band terms
    {P E M t : ℝ≥0} (hP : 2 ≤ P) (hE : E ≠ 0) (hM : 1 ≤ M) (ht : 1 ≤ t) {𝒥 𝒯 : Type*} [Fintype 𝒥] [Fintype 𝒯] {𝒞₁ 𝒞₂ : 𝒥 → Type*}
    [∀ j, Fintype (𝒞₁ j)] [∀ j, Fintype (𝒞₂ j)] {ι₁ ι₂ κ₁ : 𝒥 → Type} [∀ j, Fintype (ι₁ j)] [∀ j, Fintype (ι₂ j)] [∀ j, Fintype (κ₁ j)]
    {X : ∀ j, NDat (𝒢 × Fin nB) (𝒞₁ j) (𝒞₂ j) (ι₁ j) (ι₂ j) (κ₁ j)} {c₀ Ba Bb Bd : ℝ≥0∞}
    (hX : ∀ j, (X j).Ok L Rt (bU L Rt S Ac K) K c₀ Ba Bb Bd P E M) (hct : c₀ ≠ ⊤) (hBa : Ba ≠ 0 ∧ Ba ≠ ⊤) (hBb : Bb ≠ 0 ∧ Bb ≠ ⊤)
    (hBd : Bd ≠ 0 ∧ Bd ≠ ⊤) {κj : 𝒥 → ℂ} (hκ : ∀ j, ‖κj j‖ₑ ≤ 2 / (P : ℝ≥0∞))
    -- the main terms
    {σt : 𝒯 → ℂ} (hσ : ∀ a, ‖σt a‖ ≤ 1) (e : Equiv.Perm (Fin 4)) {ma : 𝒯 → 𝒢 × Fin nB → GridCell → ℝ → ℂ}
    {sb Bc Bd' Yc Yd Uc Ud : 𝒢 × Fin nB → GridCell → ℝ → ℂ} (hma : ∀ a p I, Ok2 (ma a p I)) (hsb : ∀ p I, Ok2 (sb p I)) (hYc : ∀ p I, Ok2 (Yc p I))
    (hYd : ∀ p I, Ok2 (Yd p I)) (hUc : ∀ p I, Ok2 (Uc p I)) (hUd : ∀ p I, Ok2 (Ud p I)) (eBc : ∀ p I y, Bc p I y = Yc p I y - Uc p I y)
    (eBd : ∀ p I y, Bd' p I y = Yd p I y - Ud p I y) {η m Am Bm Cm : ℝ≥0∞}
    (hpair : ∀ p, ∀ I ∈ bU L Rt S Ac K p, ∀ f h : ℝ → ℂ, Ok2 f → Ok2 h →
      ‖fm (L.scale I.1) (wt I) e f h (Yc p I) (Yd p I)‖ₑ ≤ η * (s1 L f I ^ (1 / 2 : ℝ) * s1 L h I ^ (1 / 2 : ℝ)))
    (mBc : ∀ p, ∀ I ∈ bU L Rt S Ac K p, s1 L (Bc p I) I ≤ m) (mYd : ∀ p, ∀ I ∈ bU L Rt S Ac K p, s1 L (Yd p I) I ≤ m)
    (ha : ∀ a, Near.Bud L Rt (bU L Rt S Ac K) (fun p I => s1 L (ma a p I) I) Am) (hb : Near.Bud L Rt (bU L Rt S Ac K) (fun p I => s1 L (sb p I) I) Bm)
    (hc : Near.Bus L Rt (bU L Rt S Ac K) (fun p I => s1 L (Uc p I) I) Cm) (hd : Near.Bus L Rt (bU L Rt S Ac K) (fun p I => s1 L (Ud p I) I) Cm)
    (hAm : Am ≠ 0 ∧ Am ≠ ⊤) (hBm : Bm ≠ 0 ∧ Bm ≠ ⊤) (hCm : Cm ≠ 0 ∧ Cm ≠ ⊤)
    -- the numerical error
    {er : 𝒢 × Fin nB → GridCell → ℂ} {ε : ℝ≥0∞} (her : Duo L Rt (bU L Rt S Ac K) er ε Am Bm)
    -- the expansion
    {z : 𝒢 → GridCell → ℂ} (hz : ∀ p, ∀ I ∈ bU L Rt S Ac K p, z p.1 I = ∑ j, κj j * (X j).nb L wt p I +
      ∑ a, σt a * fm (L.scale I.1) (wt I) e (ma a p I) (sb p I) (Bc p I) (Bd' p I) + er p I) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, cellInterval L D ⊆ cellInterval L Rt) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ (7 * Fintype.card 𝒥 + 3 * (Fintype.card 𝒯 * 2)) * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion (useC L Rt S Ac)) pe (gsm (useC L Rt S Ac) z)
        ((Fintype.card 𝒥 * nb19 q c0 C0 K N Cq c₀ P E M t + (ε + Fintype.card 𝒯 * η) * (Am * Bm) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (L.scale Rt.1))
        ((Fintype.card 𝒥 * cost3 pe t (ENNReal.ofReal (kernelBound C0) * (4 * c₀)) Ba Bb ((c₀ + K) * Bd) +
          (Fintype.card 𝒯 * 2) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) Am Bm Cm) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hsub : ∀ p : 𝒢 × Fin nB, ∀ I ∈ bU L Rt S Ac K p, I ∈ useC L Rt S Ac p.1 := fun p I hI => (mem_filter.1 hI).1
  have hw' : ∀ p : 𝒢 × Fin nB, ∀ I ∈ bU L Rt S Ac K p, AdmissibleKernel L I c0 C0 (wt I) := fun p I hI => hw p.1 I (hsub p I hI)
  have hR' : ∀ p : 𝒢 × Fin nB, ∀ I ∈ bU L Rt S Ac K p, cellInterval L I ⊆ cellInterval L Rt := fun p I hI => hRt p.1 I (hsub p I hI)
  choose z₀ z₁ z₂ m1 m2 m3 m4 using fun a => main_term hc0 hC0 hw' e (hma a) hsb hYc hYd hUc hUd eBc eBd hpair mBc mYd (ha a) hb hc hd
  -- the terms with three sides
  obtain ⟨z3, hz3⟩ : ∃ z3 : 𝒯 × Bool → 𝒢 × Fin nB → GridCell → ℂ, z3 = fun x p I => σt x.1 * cond x.2 (z₁ x.1 p I) (z₂ x.1 p I) := ⟨_, rfl⟩
  have h3 : ∀ x, Tri L Rt (bU L Rt S Ac K) (z3 x) (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) Am Bm Cm := by
    rintro ⟨a, o⟩
    rw [hz3]
    cases o with
    | true => exact tri_smul (m3 a) (hσ a)
    | false => exact tri_smul (m4 a) (hσ a)
  -- the terms with a small factor
  obtain ⟨z2, hz2⟩ : ∃ z2 : Option 𝒯 → 𝒢 × Fin nB → GridCell → ℂ, z2 = fun x p I => x.elim (er p I) fun a => σt a * z₀ a p I := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η' : Option 𝒯 → ℝ≥0∞, η' = fun x => x.elim ε fun _ => η := ⟨_, rfl⟩
  have h2 : ∀ x, Duo L Rt (bU L Rt S Ac K) (z2 x) (η' x) Am Bm := by
    intro x
    rw [hz2, hη']
    cases x with
    | none => exact her
    | some a => exact duo_smul (m2 a) (hσ a)
  obtain ⟨𝒟, d1, d2, d3⟩ := prop_7_5 h72 hc0 hC0 hq hq1 hN hw' hR' hP hE hM ht hX hct hBa hBb hBd hκ h3 hAm hBm hCm h2
  refine ⟨𝒟, d1, ?_, ?_⟩
  · refine d2.trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  · -- the identity of the sums
    rw [use_blk hlt] at d3
    have hid : ∀ I, gsm (useC L Rt S Ac) z I = ∑ j, κj j * gsm (bU L Rt S Ac K) ((X j).nb L wt) I + ∑ x, gsm (bU L Rt S Ac K) (z3 x) I +
        ∑ x, gsm (bU L Rt S Ac K) (z2 x) I := by
      intro I
      rw [← gsm_blk (K := K) hlt z I]
      have k1 : ∀ p, ∀ I ∈ bU L Rt S Ac K p, z p.1 I = (∑ j, κj j * (X j).nb L wt p I + ∑ x, z3 x p I) + ∑ x, z2 x p I := by
        intro p I h
        have k2 : ∑ x, z3 x p I = ∑ a, (σt a * z₁ a p I + σt a * z₂ a p I) := by
          rw [hz3]
          refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun a _ => ?_)
          exact Fintype.sum_bool _
        have k3 : ∑ x, z2 x p I = er p I + ∑ a, σt a * z₀ a p I := by
          rw [hz2]
          exact Fintype.sum_option _
        have k4 : ∑ a, σt a * fm (L.scale I.1) (wt I) e (ma a p I) (sb p I) (Bc p I) (Bd' p I) =
            ∑ a, (σt a * z₁ a p I + σt a * z₂ a p I) + ∑ a, σt a * z₀ a p I := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [m1 a p I h]
          ring
        rw [hz p I h, k2, k3, k4]
        ring
      refine (gsm_congr k1 I).trans ?_
      refine (gsm_add (fun p I => ∑ j, κj j * (X j).nb L wt p I + ∑ x, z3 x p I) (fun p I => ∑ x, z2 x p I) I).trans ?_
      refine congrArg₂ (fun a b : ℂ => a + b) ?_ (gsm_sum univ z2 I)
      refine (gsm_add (fun p I => ∑ j, κj j * (X j).nb L wt p I) (fun p I => ∑ x, z3 x p I) I).trans ?_
      refine congrArg₂ (fun a b : ℂ => a + b) ?_ (gsm_sum univ z3 I)
      exact (gsm_sum univ (fun j p I => κj j * (X j).nb L wt p I) I).trans (sum_congr rfl fun j _ => gsm_mul (κj j) ((X j).nb L wt) I)
    have hη : ∑ x, η' x * (Am * Bm) ^ (1 / 2 : ℝ) = (ε + Fintype.card 𝒯 * η) * (Am * Bm) ^ (1 / 2 : ℝ) := by
      rw [← sum_mul, hη', Fintype.sum_option]
      congr 2
      show ∑ _a : 𝒯, η = _
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [hη, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at d3
    exact spl_congr (fun I _ => hid I) d3

end

end TrilinearHilbert.Manuscript.Core
