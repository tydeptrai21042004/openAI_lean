/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Charts
import TrilinearHilbert.Section04.Lemma4_5
import TrilinearHilbert.Section04.Theorem4_7

/-!
# Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16)

## Contents

1. Lemma 4.3: the geometry of numbers (pp. 17–18)
2. Lemma 4.3: from the return bound to the splitting (2) (pp. 17–18)
3. Lemma 4.3 (scale-wise Weyl alternative), pp. 16–18
4. Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16)
-/

/-!
# Lemma 4.3: the geometry of numbers (pp. 17–18)

The paper takes the successive minima of the body `K = P⁻¹V[-1,1]^k + [-1,1]^d` and of its polar
body, and uses Minkowski's second theorem for the transference bound `λ_j μ_{d+1-j} ≤ (d!)²`,
together with a choice of a scale without successive minima.

Here the same conclusion is proved by an elementary reduction, which needs neither Minkowski's
second theorem nor a scale selection.  For a lattice `L` in a Euclidean space, project along a
shortest vector and repeat.  This gives a `ℤ`-basis `c` of `L` with dual vectors `q` such that, at
a given scale `t`, every index has either `‖c_i‖ ≤ (n+1) t` or `‖q_i‖ ≤ dC n / t`:

* `Red` — a basis of `L` with its dual family;
* `step` — one projection step;
* `dual_bound` — if every nonzero vector of `L` has length at least `t`, all duals are short;
* `short_or_dual` — the dichotomy, with constants depending only on the dimension;
* **`return_lattice`** — the form used in Lemma 4.3 for `ℤ^d` and a linear map `W`.
-/

namespace TrilinearHilbert.Manuscript.Reduction

open Finset

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every ball contains finitely many points of `L`. -/
def FB (L : AddSubgroup E) : Prop := ∀ ρ : ℝ, {x : E | x ∈ L ∧ ‖x‖ ≤ ρ}.Finite

/-- `c` generates `L`, and `q` is a dual family inside the real span of `L`. -/
structure Red (L : AddSubgroup E) {m : ℕ} (c q : Fin m → E) : Prop where
  mem : ∀ i, c i ∈ L
  gen : ∀ x ∈ L, ∃ z : Fin m → ℤ, x = ∑ i, z i • c i
  dual : ∀ i j, inner ℝ (q i) (c j) = if i = j then (1 : ℝ) else 0
  span : ∀ i, q i ∈ Submodule.span ℝ (L : Set E)

/-- The component orthogonal to `v`. -/
def pr (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (inner ℝ v x / ‖v‖ ^ 2) • v
  map_add' x y := by
    rw [inner_add_right, add_div, add_smul]
    abel
  map_smul' s x := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

theorem pr_apply (v x : E) : pr v x = x - (inner ℝ v x / ‖v‖ ^ 2) • v := rfl

theorem inner_pr {v : E} (hv : v ≠ 0) (x : E) : inner ℝ v (pr v x) = 0 := by
  have h : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [pr_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ h,
    sub_self]

theorem pr_self {v : E} (hv : v ≠ 0) : pr v v = 0 := by
  have h : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [pr_apply, real_inner_self_eq_norm_sq, div_self h, one_smul, sub_self]

/-- `v` is a shortest nonzero vector of `L`. -/
structure Shortest (L : AddSubgroup E) (v : E) : Prop where
  mem : v ∈ L
  ne : v ≠ 0
  min : ∀ x ∈ L, x ≠ 0 → ‖v‖ ≤ ‖x‖

theorem exists_shortest {L : AddSubgroup E} (hL : FB L) (h : ∃ x ∈ L, x ≠ 0) :
    ∃ v, Shortest L v := by
  obtain ⟨x, hx, hx0⟩ := h
  have hfin : {y : E | (y ∈ L ∧ ‖y‖ ≤ ‖x‖) ∧ y ≠ 0}.Finite :=
    (hL ‖x‖).subset fun y hy => hy.1
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image _ (fun y : E => ‖y‖) hfin
    ⟨x, ⟨⟨hx, le_rfl⟩, hx0⟩⟩
  refine ⟨v, hv.1.1, hv.2, fun y hy hy0 => ?_⟩
  by_cases hyx : ‖y‖ ≤ ‖x‖
  · exact hmin y ⟨⟨hy, hyx⟩, hy0⟩
  · exact hv.1.2.trans (not_le.1 hyx).le

/-- Lattice points on the line of a shortest vector are its integer multiples. -/
theorem Shortest.line {L : AddSubgroup E} {v : E} (hv : Shortest L v) {s : ℝ} (hs : s • v ∈ L) :
    s = (round s : ℝ) := by
  have h1 : (s - round s) • v ∈ L := by
    rw [sub_smul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hs (L.zsmul_mem hv.mem _)
  by_contra hne
  have hne' : s - round s ≠ 0 := sub_ne_zero.2 hne
  have h2 := hv.min _ h1 (smul_ne_zero hne' hv.ne)
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h3 := abs_sub_round s
  have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv.ne
  nlinarith

/-- A lift of a projected lattice point with component along `v` at most one half. -/
theorem Shortest.lift {L : AddSubgroup E} {v : E} (hv : Shortest L v) {x' : E}
    (hx' : x' ∈ L.map (pr v).toAddMonoidHom) :
    ∃ y ∈ L, ∃ s : ℝ, |s| ≤ 1 / 2 ∧ y = x' + s • v ∧ pr v y = x' := by
  obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hx'
  set s : ℝ := inner ℝ v x / ‖v‖ ^ 2 with hs
  refine ⟨x - round s • v, L.sub_mem hx (L.zsmul_mem hv.mem _), s - round s, abs_sub_round s,
    ?_, ?_⟩
  · show x - round s • v = (x - s • v) + (s - round s) • v
    rw [sub_smul, Int.cast_smul_eq_zsmul]
    abel
  · show pr v (x - round s • v) = pr v x
    rw [map_sub, map_zsmul, pr_self hv.ne, smul_zero, sub_zero]

theorem Shortest.proj_norm {L : AddSubgroup E} {v : E} (hv : Shortest L v) {x' : E}
    (hx' : x' ∈ L.map (pr v).toAddMonoidHom) (h0 : x' ≠ 0) : ‖v‖ / 2 ≤ ‖x'‖ := by
  obtain ⟨y, hy, s, hs, he, hp⟩ := hv.lift hx'
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact h0 hp.symm
  have h1 := hv.min y hy hy0
  have h2 : ‖y‖ ≤ ‖x'‖ + |s| * ‖v‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h3 := norm_nonneg v
  nlinarith

theorem Shortest.proj_FB {L : AddSubgroup E} (hL : FB L) {v : E} (hv : Shortest L v) :
    FB (L.map (pr v).toAddMonoidHom) := by
  intro ρ
  refine ((hL (ρ + ‖v‖ / 2)).image (pr v)).subset ?_
  rintro x' ⟨hx', hn⟩
  obtain ⟨y, hy, s, hs, he, hp⟩ := hv.lift hx'
  refine ⟨y, ⟨hy, ?_⟩, hp⟩
  have h2 : ‖y‖ ≤ ‖x'‖ + |s| * ‖v‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h3 := norm_nonneg v
  nlinarith

/-- The real span of the projected lattice consists of vectors orthogonal to `v`. -/
theorem span_proj_orth (L : AddSubgroup E) {v : E} (hv : v ≠ 0) {x : E}
    (hx : x ∈ Submodule.span ℝ ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E)) :
    inner ℝ v x = 0 := by
  have h : Submodule.span ℝ ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E) ≤
      LinearMap.ker (innerₛₗ ℝ v) := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨z, _, rfl⟩
    exact LinearMap.mem_ker.2 (inner_pr hv z)
  exact LinearMap.mem_ker.1 (h hx)

theorem span_proj_le (L : AddSubgroup E) {v : E} (hv : v ∈ L) :
    Submodule.span ℝ ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E) ≤
      Submodule.span ℝ (L : Set E) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨z, hz, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hz)
    (Submodule.smul_mem _ _ (Submodule.subset_span hv))

theorem finrank_proj [FiniteDimensional ℝ E] (L : AddSubgroup E) {v : E} (hv : Shortest L v)
    {n : ℕ} (hn : Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ n + 1) :
    Module.finrank ℝ (Submodule.span ℝ
      ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E)) ≤ n := by
  have hlt : Submodule.span ℝ ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E) <
      Submodule.span ℝ (L : Set E) := by
    refine lt_of_le_of_ne (span_proj_le L hv.mem) fun he => ?_
    have h1 : v ∈ Submodule.span ℝ ((L.map (pr v).toAddMonoidHom : AddSubgroup E) : Set E) := by
      rw [he]
      exact Submodule.subset_span hv.mem
    have h2 := span_proj_orth L hv.ne h1
    rw [real_inner_self_eq_norm_sq] at h2
    exact hv.ne (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- **One reduction step.** -/
theorem step {L : AddSubgroup E} {v : E} (hv : Shortest L v) {m : ℕ} {c' q' : Fin m → E}
    (h : Red (L.map (pr v).toAddMonoidHom) c' q') :
    ∃ c q : Fin (m + 1) → E, Red L c q ∧ c 0 = v ∧ (∀ i : Fin m, q i.succ = q' i) ∧
      (∀ i : Fin m, ‖c i.succ‖ ≤ ‖c' i‖ + ‖v‖ / 2) ∧
        ‖q 0‖ ≤ 1 / ‖v‖ + 1 / 2 * ∑ i, ‖q' i‖ := by
  have hv0 := hv.ne
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hvs : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hvn.ne'
  choose y hyL s hs hy hpy using fun i => hv.lift (h.mem i)
  have horth : ∀ i, inner ℝ v (q' i) = 0 := fun i => span_proj_orth L hv0 (h.span i)
  have horth' : ∀ i, inner ℝ (q' i) v = 0 := fun i => by rw [real_inner_comm]; exact horth i
  have horthc : ∀ i, inner ℝ v (c' i) = 0 := fun i =>
    span_proj_orth L hv0 (Submodule.subset_span (h.mem i))
  have hqy : ∀ i j, inner ℝ (q' i) (y j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hy j, inner_add_right, inner_smul_right, horth', mul_zero, add_zero]
    exact h.dual i j
  set w : E := (1 / ‖v‖ ^ 2) • v - ∑ i, s i • q' i with hw
  have hwv : inner ℝ w v = (1 : ℝ) := by
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
    have h0 : ∑ i, inner ℝ (s i • q' i) v = (0 : ℝ) := sum_eq_zero fun i _ => by
      rw [real_inner_smul_left, horth', mul_zero]
    rw [h0, sub_zero, one_div, inv_mul_cancel₀ hvs]
  have hwy : ∀ j, inner ℝ w (y j) = (0 : ℝ) := by
    intro j
    rw [hw, inner_sub_left, real_inner_smul_left, sum_inner]
    have h1 : inner ℝ v (y j) = s j * ‖v‖ ^ 2 := by
      rw [hy j, inner_add_right, horthc, inner_smul_right, real_inner_self_eq_norm_sq, zero_add]
    have h2 : ∑ i, inner ℝ (s i • q' i) (y j) = s j := by
      have h3 : ∀ i, inner ℝ (s i • q' i) (y j) = if i = j then s i else 0 := by
        intro i
        rw [real_inner_smul_left, hqy]
        split_ifs <;> ring
      rw [sum_congr rfl fun i _ => h3 i, sum_ite_eq' univ j, if_pos (mem_univ j)]
    have h4 : 1 / ‖v‖ ^ 2 * (s j * ‖v‖ ^ 2) = s j := by
      rw [one_div, mul_comm (s j), ← mul_assoc, inv_mul_cancel₀ hvs, one_mul]
    rw [h1, h2, h4, sub_self]
  refine ⟨Fin.cons v y, Fin.cons w q', ⟨?_, ?_, ?_, ?_⟩, Fin.cons_zero _ _,
    fun i => Fin.cons_succ _ _ i, fun i => ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact hv.mem
    · rw [Fin.cons_succ]
      exact hyL j
  · intro x hx
    obtain ⟨z, hz⟩ := h.gen (pr v x) (AddSubgroup.mem_map.2 ⟨x, hx, rfl⟩)
    set r : E := x - ∑ i, z i • y i with hr
    have hrL : r ∈ L := L.sub_mem hx (L.sum_mem fun i _ => L.zsmul_mem (hyL i) _)
    have hpr : pr v r = 0 := by
      rw [hr, map_sub, map_sum, hz]
      have : ∀ i, pr v (z i • y i) = z i • c' i := fun i => by rw [map_zsmul, hpy]
      rw [sum_congr rfl fun i _ => this i, sub_self]
    have hrv : r = (inner ℝ v r / ‖v‖ ^ 2) • v := sub_eq_zero.1 hpr
    have hint := hv.line (s := inner ℝ v r / ‖v‖ ^ 2) (by rw [← hrv]; exact hrL)
    refine ⟨Fin.cons (round (inner ℝ v r / ‖v‖ ^ 2)) z, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
    have h5 : ∑ i : Fin m, (Fin.cons (round (inner ℝ v r / ‖v‖ ^ 2)) z : Fin (m + 1) → ℤ) i.succ •
        (Fin.cons v y : Fin (m + 1) → E) i.succ = ∑ i, z i • y i :=
      sum_congr rfl fun i _ => by rw [Fin.cons_succ, Fin.cons_succ]
    rw [h5, ← Int.cast_smul_eq_zsmul ℝ, ← hint, ← hrv, hr, sub_add_cancel]
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.cons_zero, Fin.cons_zero, if_pos rfl]
      exact hwv
    · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j').symm]
      exact hwy j'
    · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i')]
      exact horth' i'
    · rw [Fin.cons_succ, Fin.cons_succ, hqy]
      by_cases hij : i' = j'
      · rw [if_pos hij, if_pos (congrArg Fin.succ hij)]
      · rw [if_neg hij, if_neg fun hc => hij (Fin.succ_injective _ hc)]
  · have hq' : ∀ i, q' i ∈ Submodule.span ℝ (L : Set E) := fun i =>
      span_proj_le L hv.mem (h.span i)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, hw]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hv.mem))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq' i))
    · rw [Fin.cons_succ]
      exact hq' j
  · rw [Fin.cons_succ, hy i]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right (hs i) hvn.le
    linarith
  · rw [Fin.cons_zero, hw]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_two, one_div, one_div, mul_inv,
        mul_assoc, inv_mul_cancel₀ hvn.ne', mul_one]
    · rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _)

/-- The trivial lattice. -/
theorem red_trivial {L : AddSubgroup E} (h : ∀ x ∈ L, x = 0) :
    Red L (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → E) :=
  ⟨fun i => i.elim0, fun x hx => ⟨Fin.elim0, by rw [h x hx, univ_eq_empty, sum_empty]⟩,
    fun i => i.elim0, fun i => i.elim0⟩

theorem trivial_of_finrank [FiniteDimensional ℝ E] {L : AddSubgroup E}
    (hn : Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ 0) : ∀ x ∈ L, x = 0 := by
  intro x hx
  have h1 : Submodule.span ℝ (L : Set E) = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hn)
  have h2 : x ∈ Submodule.span ℝ (L : Set E) := Submodule.subset_span hx
  rw [h1] at h2
  exact (Submodule.mem_bot ℝ).1 h2

/-- The dual constant: `dC (n+1) = 1 + (n+2) dC n`; at most `(n+2)^(n+1)`. -/
def dC : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (n + 2) * dC n

theorem one_le_dC : ∀ n, 1 ≤ dC n
  | 0 => le_rfl
  | n + 1 => Nat.le_add_right 1 _

theorem dC_mono (n : ℕ) : dC n ≤ dC (n + 1) := by
  show dC n ≤ 1 + (n + 2) * dC n
  nlinarith [Nat.zero_le (dC n), Nat.zero_le (n * dC n)]

theorem dC_mono' {m n : ℕ} (h : m ≤ n) : dC m ≤ dC n := monotone_nat_of_le_succ dC_mono h

theorem dC_le (n : ℕ) : dC n ≤ (n + 2) ^ (n + 1) := by
  induction n with
  | zero => norm_num [dC]
  | succ n ih =>
    have h1 : 1 ≤ (n + 2) ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    calc dC (n + 1) = 1 + (n + 2) * dC n := rfl
      _ ≤ (n + 2) ^ (n + 1) + (n + 2) * (n + 2) ^ (n + 1) :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ ih)
      _ = (n + 3) * (n + 2) ^ (n + 1) := by ring
      _ ≤ (n + 3) * (n + 3) ^ (n + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 1 + 2) ^ (n + 1 + 1) := by ring

variable [FiniteDimensional ℝ E]

/-- **If all nonzero lattice vectors have length at least `t`, there is a basis whose duals have
length at most `dC n / t`.** -/
theorem dual_bound : ∀ (n : ℕ) (L : AddSubgroup E), FB L →
    Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ n → ∀ t : ℝ, 0 < t →
      (∀ x ∈ L, x ≠ 0 → t ≤ ‖x‖) →
        ∃ (m : ℕ) (c q : Fin m → E), m ≤ n ∧ Red L c q ∧ ∀ i, ‖q i‖ ≤ dC n / t := by
  intro n
  induction n with
  | zero =>
    intro L _ hn t _ _
    exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, red_trivial (trivial_of_finrank hn), fun i => i.elim0⟩
  | succ n ih =>
    intro L hL hn t ht hmin
    by_cases h0 : ∃ x ∈ L, x ≠ 0
    · obtain ⟨v, hv⟩ := exists_shortest hL h0
      have hvt : t ≤ ‖v‖ := hmin v hv.mem hv.ne
      obtain ⟨m, c', q', hm, hred, hq'⟩ := ih (L.map (pr v).toAddMonoidHom) (hv.proj_FB hL)
        (finrank_proj L hv hn) (t / 2) (by linarith) fun x hx hx0 => by
          have := hv.proj_norm hx hx0
          linarith
      obtain ⟨c, q, hr, _, hqs, _, hq0⟩ := step hv hred
      refine ⟨m + 1, c, q, by omega, hr, ?_⟩
      have hd1 : (1 : ℝ) ≤ dC n := by exact_mod_cast one_le_dC n
      have hq2 : ∀ i, ‖q' i‖ ≤ 2 * dC n / t := fun i => by
        refine (hq' i).trans (le_of_eq ?_)
        rw [div_div_eq_mul_div, mul_comm]
      have hcast : ((dC (n + 1) : ℕ) : ℝ) = 1 + ((n : ℝ) + 2) * dC n := by
        show ((1 + (n + 2) * dC n : ℕ) : ℝ) = _
        push_cast
        ring
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h1 : ∑ i, ‖q' i‖ ≤ n * (2 * dC n / t) := by
          calc ∑ i, ‖q' i‖ ≤ ∑ _i : Fin m, 2 * (dC n : ℝ) / t := sum_le_sum fun i _ => hq2 i
            _ = m * (2 * dC n / t) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ n * (2 * dC n / t) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
        have h2 : 1 / ‖v‖ ≤ 1 / t := one_div_le_one_div_of_le ht hvt
        have h3 : 1 / t + 1 / 2 * (n * (2 * dC n / t)) = (1 + n * dC n) / t := by
          ring
        have h4 : ((1 : ℝ) + n * dC n) / t ≤ dC (n + 1) / t := by
          refine div_le_div_of_nonneg_right ?_ ht.le
          rw [hcast]
          linarith
        linarith
      · rw [hqs]
        refine (hq2 j).trans (div_le_div_of_nonneg_right ?_ ht.le)
        rw [hcast]
        have : 0 ≤ (n : ℝ) * dC n := by positivity
        linarith
    · have h0' : ∀ x ∈ L, x = 0 := fun x hx => by
        by_contra hne
        exact h0 ⟨x, hx, hne⟩
      exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, red_trivial h0', fun i => i.elim0⟩

/-- **The dichotomy**: a basis of `L` in which every member is short, or has a short dual. -/
theorem short_or_dual : ∀ (n : ℕ) (L : AddSubgroup E), FB L →
    Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ n → ∀ t : ℝ, 0 < t →
      ∃ (m : ℕ) (c q : Fin m → E), m ≤ n ∧ Red L c q ∧
        ∀ i, ‖c i‖ ≤ (n + 1) * t ∨ ‖q i‖ ≤ dC n / t := by
  intro n
  induction n with
  | zero =>
    intro L _ hn t _
    exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, red_trivial (trivial_of_finrank hn), fun i => i.elim0⟩
  | succ n ih =>
    intro L hL hn t ht
    by_cases h0 : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ < t
    · obtain ⟨x, hx, hx0, hxt⟩ := h0
      obtain ⟨v, hv⟩ := exists_shortest hL ⟨x, hx, hx0⟩
      have hvt : ‖v‖ < t := (hv.min x hx hx0).trans_lt hxt
      obtain ⟨m, c', q', hm, hred, hcq⟩ := ih (L.map (pr v).toAddMonoidHom) (hv.proj_FB hL)
        (finrank_proj L hv hn) t ht
      obtain ⟨c, q, hr, hc0, hqs, hcs, _⟩ := step hv hred
      refine ⟨m + 1, c, q, by omega, hr, fun i => ?_⟩
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      refine Fin.cases ?_ (fun j => ?_) i
      · left
        rw [hc0]
        have := mul_nonneg hn0 ht.le
        nlinarith
      · rcases hcq j with h | h
        · left
          have := hcs j
          nlinarith
        · right
          rw [hqs]
          refine h.trans (div_le_div_of_nonneg_right ?_ ht.le)
          exact_mod_cast dC_mono n
    · obtain ⟨m, c, q, hm, hr, hq⟩ := dual_bound (n + 1) L hL hn t ht fun x hx hx0 => by
        by_contra hlt
        exact h0 ⟨x, hx, hx0, not_le.1 hlt⟩
      exact ⟨m, c, q, hm, hr, fun i => Or.inr (hq i)⟩

end Abstract

/-! ### The lattice `ℤ^d` with the quotient norm of `(h, w) ↦ W h + w` -/

section Returns

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {ι : Type*} [Fintype ι]

/-- Integer vectors as real ones. -/
def zv (n : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (n i : ℝ)

theorem zv_apply (n : ι → ℤ) (i : ι) : zv n i = (n i : ℝ) := rfl

theorem zv_add (n m : ι → ℤ) : zv (n + m) = zv n + zv m := by
  ext i
  show ((n i + m i : ℤ) : ℝ) = (n i : ℝ) + (m i : ℝ)
  push_cast
  rfl

theorem zv_neg (n : ι → ℤ) : zv (-n) = -zv n := by
  ext i
  show ((-n i : ℤ) : ℝ) = -(n i : ℝ)
  push_cast
  rfl

theorem zv_inj {n m : ι → ℤ} (h : zv n = zv m) : n = m := by
  funext i
  have h1 : zv n i = zv m i := by rw [h]
  rw [zv_apply, zv_apply] at h1
  exact_mod_cast h1

theorem coord_le (y : EuclideanSpace ℝ ι) (i : ι) : |y i| ≤ ‖y‖ := by
  have h := PiLp.norm_apply_le y i
  rwa [Real.norm_eq_abs] at h

theorem inner_sum_coord (x y : EuclideanSpace ℝ ι) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial]
  ring

variable (W : X →ₗ[ℝ] EuclideanSpace ℝ ι)

/-- The kernel of `(h, w) ↦ W h + w`. -/
def kerW : Submodule ℝ (WithLp 2 (X × EuclideanSpace ℝ ι)) where
  carrier := {p | W p.fst + p.snd = 0}
  add_mem' {p q} hp hq := by
    show W (p + q).fst + (p + q).snd = 0
    have hp' : W p.fst + p.snd = 0 := hp
    have hq' : W q.fst + q.snd = 0 := hq
    rw [WithLp.add_fst, WithLp.add_snd, map_add,
      show W p.fst + W q.fst + (p.snd + q.snd) = (W p.fst + p.snd) + (W q.fst + q.snd) by abel,
      hp', hq', add_zero]
  zero_mem' := by
    show W (0 : WithLp 2 (X × EuclideanSpace ℝ ι)).fst +
      (0 : WithLp 2 (X × EuclideanSpace ℝ ι)).snd = 0
    rw [WithLp.zero_fst, WithLp.zero_snd, map_zero, add_zero]
  smul_mem' s p hp := by
    show W (s • p).fst + (s • p).snd = 0
    have hp' : W p.fst + p.snd = 0 := hp
    rw [WithLp.smul_fst, WithLp.smul_snd, map_smul, ← smul_add, hp', smul_zero]

/-- The pair `(h, w)`. -/
def mk2 (h : X) (w : EuclideanSpace ℝ ι) : WithLp 2 (X × EuclideanSpace ℝ ι) := WithLp.toLp 2 (h, w)

theorem mk2_add (h h' : X) (w w' : EuclideanSpace ℝ ι) :
    mk2 (h + h') (w + w') = mk2 h w + mk2 h' w' := rfl

theorem mk2_neg (h : X) (w : EuclideanSpace ℝ ι) : mk2 (-h) (-w) = -mk2 h w := rfl

theorem mk2_norm_le (h : X) (w : EuclideanSpace ℝ ι) : ‖mk2 h w‖ ≤ ‖h‖ + ‖w‖ := by
  have h1 : ‖mk2 h w‖ ^ 2 = ‖h‖ ^ 2 + ‖w‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (mk2 h w)
  have h2 := norm_nonneg h
  have h3 := norm_nonneg w
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  nlinarith

theorem fst_le (p : WithLp 2 (X × EuclideanSpace ℝ ι)) : ‖p.fst‖ ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2
  nlinarith [sq_nonneg ‖p.snd‖]

theorem snd_le (p : WithLp 2 (X × EuclideanSpace ℝ ι)) : ‖p.snd‖ ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2
  nlinarith [sq_nonneg ‖p.fst‖]

/-- The shortest lift of an integer vector. -/
def lft (n : ι → ℤ) : WithLp 2 (X × EuclideanSpace ℝ ι) := (kerW W)ᗮ.starProjection (mk2 0 (zv n))

theorem lft_mem (n : ι → ℤ) : lft W n ∈ (kerW W)ᗮ := Submodule.starProjection_apply_mem _ _

/-- Two points with the same image have the same projection. -/
theorem proj_eq {p : WithLp 2 (X × EuclideanSpace ℝ ι)} {n : ι → ℤ}
    (h : W p.fst + p.snd = zv n) : (kerW W)ᗮ.starProjection p = lft W n := by
  have h1 : p - mk2 0 (zv n) ∈ kerW W := by
    show W (p - mk2 0 (zv n)).fst + (p - mk2 0 (zv n)).snd = 0
    rw [WithLp.sub_fst, WithLp.sub_snd]
    show W (p.fst - 0) + (p.snd - zv n) = 0
    rw [sub_zero, ← add_sub_assoc, h, sub_self]
  have h2 : (kerW W)ᗮ.starProjection (p - mk2 0 (zv n)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2

theorem lft_image (n : ι → ℤ) : W (lft W n).fst + (lft W n).snd = zv n := by
  have h1 : mk2 0 (zv n) - lft W n ∈ (kerW W)ᗮᗮ := Submodule.sub_starProjection_mem_orthogonal _
  rw [Submodule.orthogonal_orthogonal] at h1
  have h2 : W (mk2 0 (zv n) - lft W n).fst + (mk2 0 (zv n) - lft W n).snd = 0 := h1
  rw [WithLp.sub_fst, WithLp.sub_snd] at h2
  have h3 : W (0 - (lft W n).fst) + (zv n - (lft W n).snd) = 0 := h2
  rw [zero_sub, map_neg] at h3
  have h4 : zv n - (W (lft W n).fst + (lft W n).snd) = 0 := by
    rw [← h3]
    abel
  exact (sub_eq_zero.1 h4).symm

theorem lft_add (n m : ι → ℤ) : lft W (n + m) = lft W n + lft W m := by
  unfold lft
  rw [← map_add, ← mk2_add, add_zero, zv_add]

theorem lft_neg (n : ι → ℤ) : lft W (-n) = -lft W n := by
  unfold lft
  rw [← map_neg, ← mk2_neg, neg_zero, zv_neg]

/-- The lattice of shortest lifts. -/
def LW : AddSubgroup (WithLp 2 (X × EuclideanSpace ℝ ι)) where
  carrier := Set.range (lft W)
  add_mem' := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, lft_add W n m⟩
  zero_mem' := ⟨0, by
    have h := lft_add W 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h⟩
  neg_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, lft_neg W n⟩

theorem LW_orth {p : WithLp 2 (X × EuclideanSpace ℝ ι)}
    (hp : p ∈ Submodule.span ℝ (LW W : Set (WithLp 2 (X × EuclideanSpace ℝ ι)))) :
    p ∈ (kerW W)ᗮ := by
  refine (Submodule.span_le.2 ?_ : Submodule.span ℝ _ ≤ (kerW W)ᗮ) hp
  rintro _ ⟨n, rfl⟩
  exact lft_mem W n

theorem LW_FB : FB (LW W) := by
  classical
  intro ρ
  -- the integer vectors involved lie in a box
  set M : ℝ := ‖LinearMap.toContinuousLinearMap W‖ * |ρ| + |ρ| with hM
  refine ((Fintype.piFinset fun _ : ι => Finset.Icc (-⌈M⌉) ⌈M⌉).finite_toSet.image
    (lft W)).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_), rfl⟩
  have h1 : ‖zv n‖ ≤ M := by
    rw [← lft_image W n]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((snd_le _).trans (hn.trans (le_abs_self ρ))))
    refine ((LinearMap.toContinuousLinearMap W).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_left ((fst_le _).trans (hn.trans (le_abs_self ρ))) (norm_nonneg _)
  have h2 : |(n i : ℝ)| ≤ M := (coord_le (zv n) i).trans h1
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
  refine Finset.mem_Icc.2 ⟨?_, ?_⟩
  · have : ((-⌈M⌉ : ℤ) : ℝ) ≤ (n i : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · have : (n i : ℝ) ≤ ((⌈M⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

theorem LW_finrank : Module.finrank ℝ (Submodule.span ℝ
    (LW W : Set (WithLp 2 (X × EuclideanSpace ℝ ι)))) ≤ Fintype.card ι := by
  classical
  set T : EuclideanSpace ℝ ι →ₗ[ℝ] WithLp 2 (X × EuclideanSpace ℝ ι) :=
    ((kerW W)ᗮ.starProjection).toLinearMap ∘ₗ
      { toFun := fun w => mk2 0 w
        map_add' := fun w w' => by rw [← mk2_add, add_zero]
        map_smul' := fun s w => by
          show mk2 0 (s • w) = s • mk2 (0 : X) w
          have : s • mk2 (0 : X) w = mk2 (s • (0 : X)) (s • w) := rfl
          rw [this, smul_zero] } with hT
  have h : Submodule.span ℝ (LW W : Set (WithLp 2 (X × EuclideanSpace ℝ ι))) ≤
      LinearMap.range T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨zv n, rfl⟩
  refine (Submodule.finrank_mono h).trans ((LinearMap.finrank_range_le T).trans ?_)
  rw [finrank_euclideanSpace]

/-- **The geometry of numbers of Lemma 4.3.**  For a linear map `W : X → ℝ^d` and a scale `t`,
there is a `ℤ`-basis `n_i` of `ℤ^d` with integral dual vectors `y_i` such that each index is of one
of two kinds:

* short: `n_i = W h + w` with `‖h‖, ‖w‖ ≤ (d+1) t`;
* slow: `‖y_i‖ ≤ dC d / t` and `|y_i · W h| ≤ (dC d / t) ‖h‖` for every `h`. -/
theorem return_lattice {t : ℝ} (ht : 0 < t) :
    ∃ (m : ℕ) (n y : Fin m → ι → ℤ), m ≤ Fintype.card ι ∧
      (∀ x : ι → ℤ, ∃ z : Fin m → ℤ, x = ∑ i, z i • n i) ∧
      (∀ i j, ∑ a, y i a * n j a = if i = j then 1 else 0) ∧
      ∀ i, (∃ (h : X) (w : EuclideanSpace ℝ ι), zv (n i) = W h + w ∧
          ‖h‖ ≤ (Fintype.card ι + 1) * t ∧ ‖w‖ ≤ (Fintype.card ι + 1) * t) ∨
        ((∀ a, |(y i a : ℝ)| ≤ dC (Fintype.card ι) / t) ∧
          ∀ h : X, |∑ a, (y i a : ℝ) * W h a| ≤ dC (Fintype.card ι) / t * ‖h‖) := by
  classical
  obtain ⟨m, c, q, hm, hr, hcq⟩ := short_or_dual (Fintype.card ι) (LW W) (LW_FB W) (LW_finrank W) t ht
  have hmem : ∀ i, ∃ n, lft W n = c i := hr.mem
  choose n hn using hmem
  -- the second component of a dual vector pairs with lifts as with the integer vector
  have hpair : ∀ i (x : ι → ℤ), inner ℝ (q i) (lft W x) = ∑ a, (q i).snd a * (x a : ℝ) := by
    intro i x
    have hq := LW_orth W (hr.span i)
    have h1 : inner ℝ (q i) (mk2 0 (zv x) - lft W x) = (0 : ℝ) := by
      have h2 : mk2 0 (zv x) - lft W x ∈ (kerW W)ᗮᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      exact Submodule.inner_right_of_mem_orthogonal hq h2
    rw [inner_sub_right, sub_eq_zero] at h1
    rw [← h1, WithLp.prod_inner_apply]
    show inner ℝ (q i).fst (0 : X) + inner ℝ (q i).snd (zv x) = _
    rw [inner_zero_right, zero_add, inner_sum_coord]
    rfl
  -- hence that component is integral
  have hint : ∀ i a, ∃ z : ℤ, (q i).snd a = (z : ℝ) := by
    intro i a
    obtain ⟨z, hz⟩ := hr.gen (lft W (Pi.single a 1)) ⟨_, rfl⟩
    refine ⟨z i, ?_⟩
    have h1 := hpair i (Pi.single a 1)
    have h2 : ∑ b, (q i).snd b * (((Pi.single a 1 : ι → ℤ) b : ℤ) : ℝ) = (q i).snd a := by
      rw [sum_eq_single a]
      · rw [Pi.single_eq_same, Int.cast_one, mul_one]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, Int.cast_zero, mul_zero]
      · intro h
        exact absurd (mem_univ a) h
    rw [h2, hz, inner_sum] at h1
    rw [← h1, sum_eq_single i]
    · rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hr.dual, if_pos rfl, mul_one]
    · intro j _ hj
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hr.dual, if_neg (Ne.symm hj), mul_zero]
    · intro h
      exact absurd (mem_univ i) h
  choose y hy using hint
  have hzv : ∀ x : ι → ℤ, W (lft W x).fst + (lft W x).snd = zv x := lft_image W
  refine ⟨m, n, y, hm, fun x => ?_, fun i j => ?_, fun i => ?_⟩
  · obtain ⟨z, hz⟩ := hr.gen (lft W x) ⟨x, rfl⟩
    refine ⟨z, ?_⟩
    -- the map `lft` is an injective homomorphism
    set F : (ι → ℤ) →+ WithLp 2 (X × EuclideanSpace ℝ ι) := AddMonoidHom.mk' (lft W) (lft_add W)
      with hF
    have h1 : F x = F (∑ i, z i • n i) := by
      rw [map_sum]
      show lft W x = _
      rw [hz]
      refine sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      show z i • c i = z i • lft W (n i)
      rw [hn i]
    have h2 : lft W x = lft W (∑ i, z i • n i) := h1
    refine zv_inj ?_
    rw [← hzv x, ← hzv (∑ i, z i • n i), h2]
  · have h1 := hpair i (n j)
    rw [hn j, hr.dual] at h1
    have h2 : ((∑ a, y i a * n j a : ℤ) : ℝ) = if i = j then (1 : ℝ) else 0 := by
      rw [h1]
      push_cast
      exact sum_congr rfl fun a _ => by rw [hy]
    by_cases hij : i = j
    · rw [if_pos hij] at h2 ⊢
      exact_mod_cast h2
    · rw [if_neg hij] at h2 ⊢
      exact_mod_cast h2
  · rcases hcq i with h | h
    · left
      refine ⟨(c i).fst, (c i).snd, ?_, (fst_le _).trans h, (snd_le _).trans h⟩
      rw [← hn i]
      exact (hzv (n i)).symm
    · right
      refine ⟨fun a => ?_, fun x => ?_⟩
      · rw [← hy]
        exact ((coord_le _ a).trans (snd_le _)).trans h
      · -- pair with `(x, -W x)`, which lies in the kernel
        have hk : mk2 x (-W x) ∈ kerW W := by
          show W x + -W x = 0
          exact add_neg_cancel _
        have h1 : inner ℝ (mk2 x (-W x)) (q i) = (0 : ℝ) :=
          (LW_orth W (hr.span i)) _ hk
        rw [WithLp.prod_inner_apply] at h1
        have h2 : inner ℝ x (q i).fst + inner ℝ (-W x) (q i).snd = (0 : ℝ) := h1
        have h3 : ∑ a, (y i a : ℝ) * W x a = inner ℝ (W x) (q i).snd := by
          rw [inner_sum_coord]
          exact sum_congr rfl fun a _ => by rw [hy, mul_comm]
        rw [inner_neg_left] at h2
        have h4 : ∑ a, (y i a : ℝ) * W x a = inner ℝ x (q i).fst := by
          rw [h3]
          linarith
        rw [h4]
        calc |inner ℝ x (q i).fst| ≤ ‖x‖ * ‖(q i).fst‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (dC (Fintype.card ι) / t) :=
              mul_le_mul_of_nonneg_left ((fst_le _).trans h) (norm_nonneg _)
          _ = _ := mul_comm _ _

end Returns

end

end TrilinearHilbert.Manuscript.Reduction

/-!
# Lemma 4.3: from the return bound to the splitting (2) (pp. 17–18)

The first half of the proof of Lemma 4.3 shows that every short return
`V h = P n + d`, `‖h‖, ‖d‖ ≤ a`, has a bounded frequency increment.  This part carries out the rest:
from that statement (`ReturnBound`) it produces the rational projection and the bounds (2).

* `fast_isotropic` — the pairing of two short returns is an integer smaller than one, hence zero;
* `mem_fast` — a vector killed by the slow functionals lies in the span of the short returns;
* **`weyl_split`** — the orthogonal projection `Q = P_s` with bounded height, `A` vanishing on the
  complement, `‖V_s‖` bounded, and the effective quadratic form `Λ*` bounded.

`X = ℝ^k` is an arbitrary finite-dimensional Euclidean space, `V : X → ℝ^d` is the horizontal map,
and `B` is the symmetric form of the ordinary quadratic part.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open Finset Matrix TagPath Cramer Identities Reduction
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Integer vectors in `ℝ^ι`. -/
def rl (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)

/-! ### Linearity of the two forms -/

theorem bf_smul_left (C : Matrix ι ι ℚ) (s : ℝ) (x y : ι → ℝ) : bf C (s • x) y = s * bf C x y := by
  rw [bf_eq_sum, bf_eq_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  show s * x a * _ = _
  ring

theorem bf_smul_right (C : Matrix ι ι ℚ) (s : ℝ) (x y : ι → ℝ) : bf C x (s • y) = s * bf C x y := by
  rw [bf_eq_sum, bf_eq_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  show x a * ((C a b : ℝ) * (s * y b)) = _
  ring

theorem sk_smul_left (C : Matrix ι ι ℚ) (s : ℝ) (x y : ι → ℝ) : sk C (s • x) y = s * sk C x y := by
  unfold sk
  rw [bf_smul_left, bf_smul_right]
  ring

theorem sk_smul_right (C : Matrix ι ι ℚ) (s : ℝ) (x y : ι → ℝ) :
    sk C x (s • y) = s * sk C x y := by
  unfold sk
  rw [bf_smul_left, bf_smul_right]
  ring

theorem sk_add_left (C : Matrix ι ι ℚ) (x y z : ι → ℝ) : sk C (x + y) z = sk C x z + sk C y z := by
  unfold sk
  rw [bf_add_left', bf_add_right']
  ring

theorem sk_add_right (C : Matrix ι ι ℚ) (x y z : ι → ℝ) : sk C x (y + z) = sk C x y + sk C x z := by
  unfold sk
  rw [bf_add_left', bf_add_right']
  ring

theorem sk_sub_right (C : Matrix ι ι ℚ) (x y z : ι → ℝ) : sk C x (y - z) = sk C x y - sk C x z := by
  unfold sk
  rw [bf_sub_left, bf_sub_right]
  ring

/-- The skew form as a bilinear map. -/
def skL (C : Matrix ι ι ℚ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (sk C) (sk_add_left C) (sk_smul_left C) (sk_add_right C)
    (fun s x y => sk_smul_right C s x y)

/-! ### Returns -/

/-- The linear increment `z · Ω(h, m)` of the phase along a return. -/
def ret (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (z h : X) (m : ι → ℝ) :
    ℝ :=
  2 * B z h + bf C (V z) (V h) - sk C (V z) m

/-- **The conclusion of the first half of the proof**: short returns have bounded increments. -/
def ReturnBound (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (P : ℕ) (a : ℝ) :
    Prop :=
  ∀ (h : X) (n : ι → ℤ) (d : ι → ℝ), V h = (P : ℝ) • rl n + d → ‖h‖ ≤ a → (∀ i, |d i| ≤ a) →
    ∀ z : X, |ret B C V z h ((P : ℝ) • rl n)| ≤ ‖z‖

/-- The skew pairing of two vectors of `P ℤ^d` is an integer when `P C` is integral. -/
theorem sk_integral {C : Matrix ι ι ℚ} {P : ℕ} (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z)
    (n m : ι → ℤ) : ∃ z : ℤ, sk C ((P : ℝ) • rl n) ((P : ℝ) • rl m) = z := by
  choose Z hZ using hC
  have hZr : ∀ i j, ((Z i j : ℤ) : ℝ) = (P : ℝ) * (C i j : ℝ) := by
    intro i j
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hZ i j)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h.symm
  have hb : ∀ n m : ι → ℤ, bf C ((P : ℝ) • rl n) ((P : ℝ) • rl m) =
      (((P : ℤ) * ∑ i, ∑ j, n i * (Z i j * m j) : ℤ) : ℝ) := by
    intro n m
    rw [bf_smul_left, bf_eq_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hZr]
    show (n i : ℝ) * ((C i j : ℝ) * ((P : ℝ) * (m j : ℝ))) = _
    ring
  refine ⟨(P : ℤ) * ∑ i, ∑ j, n i * (Z i j * m j) - (P : ℤ) * ∑ i, ∑ j, m i * (Z i j * n j), ?_⟩
  unfold sk
  rw [hb, hb, Int.cast_sub]

/-- **Two short returns are orthogonal for the skew form.** -/
theorem fast_isotropic {B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x) {C : Matrix ι ι ℚ}
    {H P : ℕ} (hH : ∀ i j, BH H (C i j)) (hP : 0 < P)
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) {V : X →ₗ[ℝ] (ι → ℝ)} {a : ℝ} (ha : 0 ≤ a)
    (hsmall : 2 * a + 2 * ((Fintype.card ι : ℝ) ^ 2 * (a * (H * a))) < 1)
    (hret : ReturnBound B C V P a) {h h' : X} {n n' : ι → ℤ} {d d' : ι → ℝ}
    (e : V h = (P : ℝ) • rl n + d) (e' : V h' = (P : ℝ) • rl n' + d') (hh : ‖h‖ ≤ a)
    (hh' : ‖h'‖ ≤ a) (hd : ∀ i, |d i| ≤ a) (hd' : ∀ i, |d' i| ≤ a) :
    sk C (rl n') (rl n) = 0 := by
  set m := (P : ℝ) • rl n with hm
  set m' := (P : ℝ) • rl n' with hm'
  have h1 := hret h n d e hh hd h'
  have h2 := hret h' n' d' e' hh' hd' h
  have h3 := return_antisymmetry C (2 * B h' h) m d m' d'
  have h4 : ret B C V h' h m - ret B C V h h' m' = sk C d' d - sk C m' m := by
    unfold ret
    rw [e, e', hB h h']
    exact h3
  have h5 := sk_bound C (Nat.cast_nonneg H) ha ha (fun i j => BH_abs (hH i j)) hd' hd
  obtain ⟨z, hz⟩ := sk_integral hC n' n
  have h6 : |(z : ℝ)| < 1 := by
    rw [← hz]
    have e1 : sk C m' m = sk C d' d - ret B C V h' h m + ret B C V h h' m' := by linarith
    rw [e1]
    have b1 := abs_le.1 (h1.trans hh')
    have b2 := abs_le.1 (h2.trans hh)
    have b3 := abs_le.1 h5
    exact abs_lt.2 ⟨by linarith [b1.2, b2.1, b3.1], by linarith [b1.1, b2.2, b3.2]⟩
  have h7 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 this
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [h7, Int.cast_zero, sk_smul_left, sk_smul_right] at hz
  rcases mul_eq_zero.1 hz with h8 | h8
  · exact absurd h8 hPr
  · rcases mul_eq_zero.1 h8 with h9 | h9
    · exact absurd h9 hPr
    · exact h9

/-! ### Expansion in the reduced basis -/

/-- Expansion of a real vector in a `ℤ`-basis of `ℤ^d` with dual vectors `y`. -/
theorem expand {m : ℕ} {n y : Fin m → ι → ℤ}
    (hgen : ∀ x : ι → ℤ, ∃ z : Fin m → ℤ, x = ∑ i, z i • n i)
    (hdual : ∀ i j, ∑ a, y i a * n j a = if i = j then 1 else 0) (x : ι → ℝ) :
    x = ∑ i, (∑ a, (y i a : ℝ) * x a) • rl (n i) := by
  -- coordinates of the standard basis vectors
  have hstd : ∀ a b, (∑ i, y i a * n i b : ℤ) = if a = b then 1 else 0 := by
    intro a b
    obtain ⟨z, hz⟩ := hgen (Pi.single a 1)
    have hzy : ∀ i, z i = y i a := by
      intro i
      have h1 : ∑ c, y i c * (Pi.single a 1 : ι → ℤ) c = y i a := by
        rw [sum_eq_single a]
        · rw [Pi.single_eq_same, mul_one]
        · intro c _ hc
          rw [Pi.single_eq_of_ne hc, mul_zero]
        · intro h
          exact absurd (mem_univ a) h
      have h2 : ∑ c, y i c * (∑ j, z j • n j) c = z i := by
        have h3 : ∀ c, y i c * (∑ j, z j • n j) c = ∑ j, z j * (y i c * n j c) := by
          intro c
          rw [Finset.sum_apply, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          show y i c * (z j * n j c) = _
          ring
        rw [sum_congr rfl fun c _ => h3 c, sum_comm]
        have h4 : ∀ j, ∑ c, z j * (y i c * n j c) = if i = j then z j else 0 := by
          intro j
          rw [← mul_sum, hdual]
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]
        rw [sum_congr rfl fun j _ => h4 j, sum_ite_eq univ i, if_pos (mem_univ i)]
      rw [← hz, h1] at h2
      exact h2.symm
    have h5 := congrFun hz b
    rw [Finset.sum_apply] at h5
    have h6 : ∑ i, y i a * n i b = ∑ i, (z i • n i) b := sum_congr rfl fun i _ => by
      rw [← hzy i]
      rfl
    rw [h6, ← h5]
    by_cases hab : a = b
    · subst hab
      rw [Pi.single_eq_same, if_pos rfl]
    · rw [Pi.single_eq_of_ne (Ne.symm hab), if_neg hab]
  funext b
  rw [Finset.sum_apply]
  have h1 : ∀ i, ((∑ a, (y i a : ℝ) * x a) • rl (n i)) b = ∑ a, x a * ((y i a : ℝ) * (n i b : ℝ)) := by
    intro i
    show (∑ a, (y i a : ℝ) * x a) * (n i b : ℝ) = _
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  have h2 : ∀ a, ∑ i, x a * ((y i a : ℝ) * (n i b : ℝ)) = if a = b then x a else 0 := by
    intro a
    have h3 : ((∑ i, y i a * n i b : ℤ) : ℝ) = if a = b then (1 : ℝ) else 0 := by
      rw [hstd]
      split_ifs
      · exact Int.cast_one
      · exact Int.cast_zero
    push_cast at h3
    rw [← mul_sum, h3]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  rw [sum_congr rfl fun a _ => h2 a, sum_ite_eq' univ b, if_pos (mem_univ b)]

/-! ### The effective quadratic form -/

/-- The slow component. -/
def slo (Q : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (z : X) : ι → ℝ := rm Q *ᵥ V z

/-- The fast component. -/
def fas (Q : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (z : X) : ι → ℝ := V z - slo Q V z

/-- The bilinear form of `Λ* = Λ + ½ VᵀC_sy V + sym(V_fᵀ C_sk V_s)`; `Q` is the slow projection. -/
def effB (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (Q : Matrix ι ι ℚ)
    (z e : X) : ℝ :=
  B z e + 1 / 2 * (1 / 2 * (bf C (V z) (V e) + bf C (V e) (V z))) +
    1 / 2 * (1 / 2 * sk C (fas Q V z) (slo Q V e) + 1 / 2 * sk C (fas Q V e) (slo Q V z))

theorem slo_smul (Q : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (s : ℝ) (z : X) :
    slo Q V (s • z) = s • slo Q V z := by
  unfold slo
  rw [map_smul, mulVec_smul]

theorem fas_smul (Q : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (s : ℝ) (z : X) :
    fas Q V (s • z) = s • fas Q V z := by
  unfold fas
  rw [slo_smul, map_smul, smul_sub]

theorem effB_smul (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ))
    (Q : Matrix ι ι ℚ) (s : ℝ) (z e : X) : effB B C V Q z (s • e) = s * effB B C V Q z e := by
  unfold effB
  rw [map_smul, map_smul, slo_smul, fas_smul, bf_smul_left, bf_smul_right, sk_smul_left,
    sk_smul_right, smul_eq_mul]
  ring

/-- **The return increment and the effective form** (p. 18). -/
theorem ret_eff (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ))
    (Q : Matrix ι ι ℚ) (z h : X) (m : ι → ℝ) (h1 : sk C (fas Q V z) (fas Q V h) = 0)
    (h2 : sk C (fas Q V z) (m - fas Q V h) = 0) :
    2 * effB B C V Q z h = ret B C V z h m + sk C (slo Q V z) (m - fas Q V h) -
      1 / 2 * sk C (slo Q V z) (slo Q V h) := by
  have h3 := effective_identity C (B z h) (V z) (V h) (fas Q V z) (fas Q V h) h1
  have e1 : ∀ w, V w - fas Q V w = slo Q V w := fun w => by
    unfold fas
    abel
  rw [e1, e1] at h3
  have h4 : sk C (V z) (m - fas Q V h) = sk C (slo Q V z) (m - fas Q V h) := by
    have e2 : V z = fas Q V z + slo Q V z := by
      unfold fas
      abel
    conv_lhs => rw [e2, sk_add_left, h2, zero_add]
  rw [sk_sub_right] at h4
  unfold effB ret
  linarith

/-! ### The splitting -/

/-- The bound for the slow functionals. -/
def slowR (d P : ℕ) (a : ℝ) : ℝ := dC d * (P * (d + 1)) / a

/-- The height of the projection. -/
def slowK (d P : ℕ) (a : ℝ) : ℕ := projK d ⌈slowR d P a⌉₊

/-- The bound for `V_s`. -/
def slowS (d P : ℕ) (a : ℝ) : ℝ := slowK d P a * (P * slowR d P a)

/-- The return scale used for the effective form. -/
def retb (d P : ℕ) (a : ℝ) : ℝ := 1 / (2 * (slowR d P a * (d + 1)))

/-- The bound for `Λ*`. -/
def effK (d H P : ℕ) (a : ℝ) : ℝ :=
  (4 / retb d P a + 2) ^ d / retb d P a *
    (1 + 2 * ((d : ℝ) ^ 2 * (slowS d P a * (H * (1 + d * slowK d P a)))) +
      (d : ℝ) ^ 2 * (slowS d P a * (H * slowS d P a)))

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.3, second half.**  If every return of size at most `a` has a bounded increment, there
is a rational orthogonal projection `Q = P_s`, of height at most `slowK`, such that the skew form
vanishes on the range of `1 - Q`, `‖V_s z‖_∞ ≤ slowS ‖z‖`, and the form `Λ*` is at most `effK`. -/
theorem weyl_split {B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x) {C : Matrix ι ι ℚ}
    {H P : ℕ} (hH : ∀ i j, BH H (C i j)) (hP : 0 < P)
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) {V : X →ₗ[ℝ] (ι → ℝ)} {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hsmall : 2 * a + 2 * ((Fintype.card ι : ℝ) ^ 2 * (a * (H * a))) < 1)
    (hret : ReturnBound B C V P a) :
    ∃ Q : Matrix ι ι ℚ, Qᵀ = Q ∧ Q * Q = Q ∧
      (∀ i j, BH (slowK (Fintype.card ι) P a) (Q i j)) ∧
      (∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0) ∧
      (∀ z i, |slo Q V z i| ≤ slowS (Fintype.card ι) P a * ‖z‖) ∧
      ∀ z e, |effB B C V Q z e| ≤ effK (Fintype.card ι) H P a * ‖z‖ * ‖e‖ := by
  set D := Fintype.card ι with hD
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPr0 : (0 : ℝ) < P := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hdC : (1 : ℝ) ≤ dC D := by exact_mod_cast one_le_dC D
  set R := slowR D P a with hR
  have hRge : (P : ℝ) / a ≤ R := by
    rw [hR]
    unfold slowR
    refine div_le_div_of_nonneg_right ?_ ha.le
    have h1 : (P : ℝ) ≤ P * (D + 1) := le_mul_of_one_le_right hPr0.le (by linarith)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hdC)
  have hR1 : 1 ≤ R := le_trans ((one_le_div ha).2 (ha1.trans hPr)) hRge
  have hR0 : 0 < R := by linarith
  -- the lattice, with `W = P⁻¹ V`, at the scale `t₀ = a / (P (d+1))`
  set W : X →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ ((P : ℝ)⁻¹ • V) with hW
  have hWa : ∀ x i, W x i = (P : ℝ)⁻¹ * V x i := fun x i => rfl
  have hVW : ∀ x i, V x i = P * W x i := fun x i => by
    rw [hWa, ← mul_assoc, mul_inv_cancel₀ hPr0.ne', one_mul]
  set t₀ : ℝ := a / (P * (D + 1)) with ht₀
  have hPD : (0 : ℝ) < P * (D + 1) := by positivity
  have ht₀pos : 0 < t₀ := div_pos ha hPD
  have hRt : (dC D : ℝ) / t₀ = R := by
    rw [ht₀, hR, div_div_eq_mul_div]
    rfl
  have hshort : P * ((D + 1) * t₀) = a := by
    rw [ht₀, ← mul_assoc, mul_div_cancel₀ a hPD.ne']
  obtain ⟨m, n, y, _, hgen, hdual, hkind⟩ := return_lattice W ht₀pos
  rw [← hD, hRt] at hkind
  -- slow indices
  let slow : Fin m → Prop := fun i => (∀ b, |(y i b : ℝ)| ≤ R) ∧
    ∀ h : X, |∑ b, (y i b : ℝ) * W h b| ≤ R * ‖h‖
  have hfast : ∀ i, ¬ slow i → ∃ (h : X) (d : ι → ℝ), V h = (P : ℝ) • rl (n i) + d ∧ ‖h‖ ≤ a ∧
      ∀ b, |d b| ≤ a := by
    intro i hi
    rcases hkind i with ⟨h, w, e, hh, hw⟩ | h
    · refine ⟨h, fun b => -((P : ℝ) * w b), ?_, ?_, fun b => ?_⟩
      · funext b
        have e1 : (n i b : ℝ) = W h b + w b := by
          have e2 : zv (n i) b = (W h + w) b := by rw [e]
          exact e2
        show V h b = (P : ℝ) * (n i b : ℝ) + -((P : ℝ) * w b)
        rw [e1, hVW]
        ring
      · refine hh.trans ?_
        rw [← hshort]
        exact le_mul_of_one_le_left (by positivity) hPr
      · rw [abs_neg, abs_mul, abs_of_pos hPr0]
        calc (P : ℝ) * |w b| ≤ P * ((D + 1) * t₀) :=
              mul_le_mul_of_nonneg_left ((coord_le w b).trans hw) hPr0.le
          _ = a := hshort
    · exact absurd h hi
  -- the rational projection onto the slow directions
  set S : Matrix {i // slow i} ι ℚ := fun i b => ((y i.1 b : ℤ) : ℚ) with hS
  set H₁ : ℕ := ⌈R⌉₊ with hH₁
  have hH₁1 : 1 ≤ H₁ := Nat.one_le_ceil_iff.2 hR0
  have hSH : ∀ i b, BH H₁ (S i b) := by
    intro i b
    refine ⟨y i.1 b, 1, one_pos, hH₁1, ?_, by rw [Nat.cast_one, div_one]⟩
    have h1 : |(y i.1 b : ℝ)| ≤ (H₁ : ℝ) := (i.2.1 b).trans (Nat.le_ceil R)
    exact_mod_cast h1
  obtain ⟨Q, M, hQt, hQQ, hSQ, hQM, hQH, hQV⟩ := span_projection S hH₁1 hSH
  rw [← hD] at hQH hQV
  have hKdef : projK D H₁ = slowK D P a := rfl
  rw [hKdef] at hQH hQV
  -- vectors killed by all slow functionals
  have hker : ∀ x : ι → ℝ, (∀ i, slow i → ∑ b, (y i b : ℝ) * x b = 0) → rm Q *ᵥ x = 0 := by
    intro x hx
    funext b
    have h1 := hQV x 0 le_rfl (fun i => by
      have h2 : ∑ c, ((S i c : ℚ) : ℝ) * x c = 0 := by
        rw [← hx i.1 i.2]
        exact sum_congr rfl fun c _ => by
          show (((y i.1 c : ℤ) : ℚ) : ℝ) * x c = _
          rw [Rat.cast_intCast]
      rw [h2, abs_zero]) b
    rw [mul_zero] at h1
    exact abs_nonpos_iff.1 h1
  have hcomp : ∀ x : ι → ℝ, ∀ i, slow i → ∑ b, (y i b : ℝ) * (x - rm Q *ᵥ x) b = 0 := by
    intro x i hi
    have h1 : rm S *ᵥ (rm Q *ᵥ x) = rm S *ᵥ x := by
      rw [mulVec_mulVec, ← rm_mul, hSQ]
    have h2 : rm S *ᵥ (x - rm Q *ᵥ x) = 0 := by rw [mulVec_sub, h1, sub_self]
    have h3 := congrFun h2 ⟨i, hi⟩
    refine Eq.trans ?_ h3
    show _ = ∑ b, ((S ⟨i, hi⟩ b : ℚ) : ℝ) * (x - rm Q *ᵥ x) b
    exact sum_congr rfl fun b _ => by
      show _ = (((y i b : ℤ) : ℚ) : ℝ) * _
      rw [Rat.cast_intCast]
  -- the skew form vanishes on them
  have hiso : ∀ x x' : ι → ℝ, (∀ i, slow i → ∑ b, (y i b : ℝ) * x b = 0) →
      (∀ i, slow i → ∑ b, (y i b : ℝ) * x' b = 0) → sk C x x' = 0 := by
    intro x x' hx hx'
    set G : Set (ι → ℝ) := {u | ∃ i, ¬ slow i ∧ u = rl (n i)} with hG
    have hmem : ∀ x : ι → ℝ, (∀ i, slow i → ∑ b, (y i b : ℝ) * x b = 0) →
        x ∈ Submodule.span ℝ G := by
      intro x hx
      rw [expand hgen hdual x]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : slow i
      · rw [hx i hi, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    refine isotropic_span (skL C) G ?_ x (hmem x hx) x' (hmem x' hx')
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨h, d, e, hh, hd⟩ := hfast i hi
    obtain ⟨h', d', e', hh', hd'⟩ := hfast j hj
    exact fast_isotropic hB hH hP hC ha.le hsmall hret e' e hh' hh hd' hd
  have hslow : ∀ z i, |slo Q V z i| ≤ slowS D P a * ‖z‖ := by
    intro z i
    have h1 := hQV (V z) (P * R * ‖z‖) (by positivity) (fun j => by
      have h2 : ∑ c, ((S j c : ℚ) : ℝ) * V z c = P * ∑ c, (y j.1 c : ℝ) * W z c := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        show (((y j.1 c : ℤ) : ℚ) : ℝ) * V z c = _
        rw [Rat.cast_intCast, hVW]
        ring
      rw [h2, abs_mul, abs_of_pos hPr0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (j.2.2 z) hPr0.le) i
    refine h1.trans (le_of_eq ?_)
    unfold slowS
    rw [← hR]
    ring
  refine ⟨Q, hQt, hQQ, hQH, fun x x' => hiso _ _ (hcomp x) (hcomp x'), hslow, ?_⟩
  -- the effective form: first for unit vectors
  set σ := slowS D P a with hσ
  set K := slowK D P a with hK
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    unfold slowS
    rw [← hR]
    positivity
  set b := retb D P a with hb
  have hbdef : b = 1 / (2 * (R * (D + 1))) := rfl
  have hRD : 1 ≤ R * (D + 1) := by nlinarith
  have hb0 : 0 < b := by
    rw [hbdef]
    positivity
  have hbR : R * (D + 1) * b = 1 / 2 := by
    have hA : R * (D + 1) ≠ 0 := by linarith
    rw [hbdef]
    generalize R * ((D : ℝ) + 1) = A at hA ⊢
    field_simp
  have hPb : P * b ≤ a := by
    have h1 : (P : ℝ) ≤ a * R := by
      rw [div_le_iff₀ ha] at hRge
      linarith
    have h2 : R * b ≤ 1 / 2 := by
      have : 0 ≤ R * D * b := by positivity
      nlinarith
    calc (P : ℝ) * b ≤ a * R * b := mul_le_mul_of_nonneg_right h1 hb0.le
      _ = a * (R * b) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = a := mul_one a
  have hba : b ≤ a := le_trans (le_mul_of_one_le_left hb0.le hPr) hPb
  have hunit : ∀ z e : X, ‖e‖ ≤ 1 → |effB B C V Q z e| ≤ effK D H P a * ‖z‖ := by
    intro z e he
    -- a short return along `e`
    set ε := Fintype.equivFin ι with hε
    obtain ⟨q, N, hN, hq, hqb, t, n₀, w₀, htl, hth, hnw, hw⟩ :=
      minkowski_coordinate_return (fun j => V e (ε.symm j)) P hP b hb0
    set k : ι → ℤ := fun i => n₀ (ε i) with hk
    set w : ι → ℝ := fun i => w₀ (ε i) with hwdef
    have hN0 : (0 : ℝ) < N := by
      rw [hN]
      exact_mod_cast Nat.pow_pos hq
    have ht0 : 0 < t := (div_pos hb0 hN0).trans_le htl
    have hkw : ∀ i, (k i : ℝ) = t * V e i / P + w i := by
      intro i
      have h1 := hnw (ε i)
      simp only [Equiv.symm_apply_apply] at h1
      exact h1
    have hwb : ∀ i, |w i| ≤ b / 4 := fun i => hw (ε i)
    set h := t • e with hh
    set d : ι → ℝ := fun i => -((P : ℝ) * w i) with hd
    have hVh : V h = (P : ℝ) • rl k + d := by
      funext i
      rw [hh, map_smul]
      show t * V e i = (P : ℝ) * (k i : ℝ) + -((P : ℝ) * w i)
      have h1 : (P : ℝ) * (t * V e i / P) = t * V e i := mul_div_cancel₀ _ hPr0.ne'
      rw [hkw, mul_add, h1]
      ring
    have hhb : ‖h‖ ≤ b := by
      rw [hh, norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖e‖ ≤ b * 1 := mul_le_mul hth he (norm_nonneg _) hb0.le
        _ = b := mul_one b
    have hda : ∀ i, |d i| ≤ a := by
      intro i
      show |-((P : ℝ) * w i)| ≤ a
      rw [abs_neg, abs_mul, abs_of_pos hPr0]
      calc (P : ℝ) * |w i| ≤ P * b :=
            mul_le_mul_of_nonneg_left ((hwb i).trans (by linarith)) hPr0.le
        _ ≤ a := hPb
    have hpair := hret h k d hVh (hhb.trans hba) hda z
    -- its lattice vector is orthogonal to the slow functionals
    have hkslow : ∀ i, slow i → ∑ c, (y i c : ℝ) * (k c : ℝ) = 0 := by
      intro i hi
      have e1 : ∀ c, (k c : ℝ) = W h c + w c := by
        intro c
        rw [hkw, hWa, hh, map_smul]
        show _ = (P : ℝ)⁻¹ * (t * V e c) + w c
        rw [div_eq_inv_mul]
      have e2 : ∑ c, (y i c : ℝ) * (k c : ℝ) =
          ∑ c, (y i c : ℝ) * W h c + ∑ c, (y i c : ℝ) * w c := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ => by rw [e1, mul_add]
      have b1 : |∑ c, (y i c : ℝ) * W h c| ≤ R * b :=
        (hi.2 h).trans (mul_le_mul_of_nonneg_left hhb hR0.le)
      have b2 : |∑ c, (y i c : ℝ) * w c| ≤ D * (R * (b / 4)) := by
        calc |∑ c, (y i c : ℝ) * w c| ≤ ∑ c, |(y i c : ℝ) * w c| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : ι, R * (b / 4) := sum_le_sum fun c _ => by
              rw [abs_mul]
              exact mul_le_mul (hi.1 c) (hwb c) (abs_nonneg _) hR0.le
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
      have b3 : |((∑ c, y i c * k c : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [e2]
        refine (abs_add_le _ _).trans_lt ?_
        have : 0 ≤ (D : ℝ) * (R * b) := by positivity
        nlinarith
      have b4 : (∑ c, y i c * k c : ℤ) = 0 := by
        have : |(∑ c, y i c * k c : ℤ)| < 1 := by exact_mod_cast b3
        exact Int.abs_lt_one_iff.1 this
      have b5 := congrArg (fun s : ℤ => (s : ℝ)) b4
      push_cast at b5
      exact b5
    set mm : ι → ℝ := (P : ℝ) • rl k with hmm
    have hmmslow : ∀ i, slow i → ∑ c, (y i c : ℝ) * mm c = 0 := by
      intro i hi
      have e1 : ∑ c, (y i c : ℝ) * mm c = P * ∑ c, (y i c : ℝ) * (k c : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        show (y i c : ℝ) * ((P : ℝ) * (k c : ℝ)) = _
        ring
      rw [e1, hkslow i hi, mul_zero]
    have hQmm := hker mm hmmslow
    -- the fast residual
    have hres : mm - fas Q V h = -(d - rm Q *ᵥ d) := by
      unfold fas slo
      rw [hVh, mulVec_add, hQmm, zero_add]
      abel
    have hresb : ∀ i, |(mm - fas Q V h) i| ≤ 1 + D * K := by
      intro i
      rw [hres]
      show |-(d i - (rm Q *ᵥ d) i)| ≤ _
      rw [abs_neg]
      have b1 := mulVec_bound Q (Nat.cast_nonneg K) (fun i j => BH_abs (hQH i j)) hda i
      rw [← hD] at b1
      have b2 := abs_sub (d i) ((rm Q *ᵥ d) i)
      have b3 := hda i
      have b4 : (D : ℝ) * (K * a) ≤ D * K := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) ha1
      linarith
    have hiso1 : sk C (fas Q V z) (fas Q V h) = 0 := hiso _ _ (hcomp (V z)) (hcomp (V h))
    have hiso2 : sk C (fas Q V z) (mm - fas Q V h) = 0 := by
      rw [sk_sub_right, hiso1, sub_zero]
      exact hiso _ _ (hcomp (V z)) hmmslow
    have hid := ret_eff B C V Q z h mm hiso1 hiso2
    have hz0 := norm_nonneg z
    have hCb : ∀ i j, |(C i j : ℝ)| ≤ (H : ℝ) := fun i j => BH_abs (hH i j)
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have c1 := sk_bound C hH0 (mul_nonneg hσ0 hz0) (by positivity : (0 : ℝ) ≤ 1 + D * K) hCb
      (hslow z) hresb
    have hsh : ∀ i, |slo Q V h i| ≤ σ := fun i => by
      refine (hslow h i).trans ?_
      exact mul_le_of_le_one_right hσ0 (hhb.trans (hba.trans ha1))
    have c2 := sk_bound C hH0 (mul_nonneg hσ0 hz0) hσ0 hCb (hslow z) hsh
    rw [← hD] at c1 c2
    set T : ℝ := 1 + 2 * ((D : ℝ) ^ 2 * (σ * (H * (1 + D * K)))) +
      (D : ℝ) ^ 2 * (σ * (H * σ)) with hT
    have hT0 : 0 ≤ T := by positivity
    have c3 : |effB B C V Q z h| ≤ T * ‖z‖ := by
      have d1 := abs_le.1 hpair
      have d2 := abs_le.1 c1
      have d3 := abs_le.1 c2
      have e1 : 2 * ((D : ℝ) ^ 2 * (σ * ‖z‖ * (H * (1 + D * K)))) =
          2 * ((D : ℝ) ^ 2 * (σ * (H * (1 + D * K)))) * ‖z‖ := by ring
      have e2 : 2 * ((D : ℝ) ^ 2 * (σ * ‖z‖ * (H * σ))) =
          2 * ((D : ℝ) ^ 2 * (σ * (H * σ)) * ‖z‖) := by ring
      rw [e1] at d2
      rw [e2] at d3
      have e3 : T * ‖z‖ = ‖z‖ + 2 * ((D : ℝ) ^ 2 * (σ * (H * (1 + D * K)))) * ‖z‖ +
          (D : ℝ) ^ 2 * (σ * (H * σ)) * ‖z‖ := by
        rw [hT]
        ring
      have p1 : 0 ≤ 2 * ((D : ℝ) ^ 2 * (σ * (H * (1 + D * K)))) * ‖z‖ := by positivity
      have p2 : 0 ≤ (D : ℝ) ^ 2 * (σ * (H * σ)) * ‖z‖ := by positivity
      rw [e3]
      exact abs_le.2 ⟨by linarith [d1.1, d2.1, d3.2], by linarith [d1.2, d2.2, d3.1]⟩
    -- divide by `t`
    rw [hh, effB_smul, abs_mul, abs_of_pos ht0] at c3
    have hNb : (N : ℝ) ≤ (4 / b + 2) ^ D := by
      rw [hN, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hqb D
    have c4 : b / N * |effB B C V Q z e| ≤ T * ‖z‖ :=
      (mul_le_mul_of_nonneg_right htl (abs_nonneg _)).trans c3
    have c5 : |effB B C V Q z e| ≤ N / b * (T * ‖z‖) := by
      have e1 : N / b * (b / N * |effB B C V Q z e|) = |effB B C V Q z e| := by
        have g1 := hN0.ne'
        have g2 := hb0.ne'
        rw [← mul_assoc, div_mul_div_comm, mul_comm (N : ℝ) b, div_self (mul_ne_zero g2 g1),
          one_mul]
      rw [← e1]
      exact mul_le_mul_of_nonneg_left c4 (by positivity)
    refine c5.trans ?_
    have e2 : effK D H P a = (4 / b + 2) ^ D / b * T := rfl
    rw [e2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNb hb0.le) (by positivity)
  intro z e
  by_cases he : e = 0
  · have h1 := effB_smul B C V Q 0 z e
    rw [zero_smul, zero_mul] at h1
    rw [he, h1, abs_zero, norm_zero, mul_zero]
  · have hn : 0 < ‖e‖ := norm_pos_iff.2 he
    have h1 : ‖(‖e‖⁻¹ : ℝ) • e‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 := hunit z _ h1
    have hi : |(‖e‖⁻¹ : ℝ)| = (‖e‖⁻¹ : ℝ) := abs_of_nonneg (inv_nonneg.2 (norm_nonneg e))
    rw [effB_smul B C V Q (‖e‖⁻¹) z e, abs_mul, hi] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hn.le
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h3
    exact h3.trans_eq (mul_comm _ _)

end

end TrilinearHilbert.Manuscript.Weyl

/-!
# Lemma 4.3 (scale-wise Weyl alternative), pp. 16–18

The first half of the proof, and the final statement.

* `ft` — the Fourier transform `F̂(ξ) = ∫ F(z) e(-ξ·z) dz`; `plancherel` for continuous functions of
  compact support, from Mathlib's `L²` theorem;
* `freq_bound` — if `F(z+h)` is within `η` of `u e(ω·z) F(z)`, and `F̂` is large somewhere, then
  `‖ω‖ < 1` (disjoint Fourier balls);
* `chart_continuous` — the lattice series of a chart is continuous;
* `chart_translation` — the translation estimate for `F = ϑ Q`, with no unbounded coefficient;
* `return_bound` — every short return has a bounded increment, with an explicit threshold;
* **`lemma_4_3`** — the statement of the paper, with `H'` quasipolynomial in `H` and `1/δ`.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open MeasureTheory Finset Matrix TagPath Cramer Chart
open scoped Classical FourierTransform Real

noncomputable section

section Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-! ### The Fourier transform -/

/-- `F̂(ξ) = ∫ F(z) e(-z·ξ) dz`. -/
def ft (F : X → ℂ) (ξ : X) : ℂ := ∫ z, ep (-inner ℝ z ξ) * F z

theorem ft_eq (F : X → ℂ) : ft F = 𝓕 F := by
  funext ξ
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ep (-inner ℝ z ξ) * F z = Complex.exp (((-2 * π * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) • F z
  have e : (-2 * π * inner ℝ z ξ : ℝ) = 2 * π * -inner ℝ z ξ := by ring
  rw [e]
  rfl

theorem ep_continuous : Continuous ep := (ep_contDiff 0).continuous

/-- `|e(s) - e(t)| ≤ 2π |s - t|`. -/
theorem ep_lipschitz (s t : ℝ) : ‖ep s - ep t‖ ≤ 2 * π * |s - t| := by
  have h1 : ep s - ep t = ep t * (ep (s - t) - 1) := by
    rw [mul_sub, ← ep_add, mul_one]
    congr 2
    ring
  have h2 : ep (s - t) = Complex.exp (Complex.I * ((2 * π * (s - t) : ℝ) : ℂ)) := by
    unfold ep
    rw [mul_comm]
  rw [h1, norm_mul, ep_norm, one_mul, h2]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- The squared norm in `L²` as an integral. -/
theorem L2_sq (F : Lp ℂ 2 (volume : Measure X)) : ‖F‖ ^ 2 = ∫ x, ‖(F : X → ℂ) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)

/-- **Plancherel** for `L¹ ∩ L²`. -/
theorem plancherel {f : X → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ, ‖ft f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set f2 : Lp ℂ 2 (volume : Measure X) := h2.toLp f with hf2
  set g : Lp ℂ 2 (volume : Measure X) := 𝓕 f2 with hg
  have hfe : (f2 : X → ℂ) =ᵐ[volume] f := MemLp.coeFn_toLp h2
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  -- the `L²` transform is the integral
  have hae : (g : X → ℂ) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable one_le_two)
      hcont.locallyIntegrable fun φ hφ hφs => ?_
    have hφs' : HasCompactSupport fun x => ((φ x : ℝ) : ℂ) :=
      hφs.comp_left (g := fun s : ℝ => (s : ℂ)) Complex.ofReal_zero
    set Φ : SchwartzMap X ℂ := hφs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ) with hΦ
    have hΦa : ∀ x, Φ x = ((φ x : ℝ) : ℂ) := fun x => rfl
    have t1 := congrArg (fun T : TemperedDistribution X ℂ => T Φ)
      (Lp.fourier_toTemperedDistribution_eq f2)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at t1
    have t2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure X))
      (ν := (volume : Measure X)) (L := innerₗ X) (f := (Φ : X → ℂ)) (g := f)
      Real.continuous_fourierChar continuous_inner Φ.integrable h1
    rw [flip_innerₗ] at t2
    have t3 : ∫ x, (𝓕 Φ) x • (f2 : X → ℂ) x =
        ∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ X) (Φ : X → ℂ) ξ • f ξ := by
      refine integral_congr_ae (hfe.mono fun x hx => ?_)
      show (𝓕 Φ) x • (f2 : X → ℂ) x = _
      rw [hx]
      rfl
    have t4 : ∫ x, φ x • (g : X → ℂ) x = ∫ x, Φ x • (g : X → ℂ) x :=
      integral_congr_ae (ae_of_all _ fun x => by
        show φ x • (g : X → ℂ) x = Φ x • (g : X → ℂ) x
        rw [hΦa, Complex.real_smul, smul_eq_mul])
    have t5 : ∫ x, φ x • 𝓕 f x = ∫ x, Φ x • 𝓕 f x :=
      integral_congr_ae (ae_of_all _ fun x => by
        show φ x • 𝓕 f x = Φ x • 𝓕 f x
        rw [hΦa, Complex.real_smul, smul_eq_mul])
    rw [t4, t5, ← t1, t3, t2]
    rfl
  have e1 : ∫ ξ, ‖ft f ξ‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [L2_sq, ft_eq]
    exact integral_congr_ae (hae.mono fun x hx => by
      show ‖𝓕 f x‖ ^ 2 = ‖(g : X → ℂ) x‖ ^ 2
      rw [hx])
  have e2 : ∫ x, ‖f x‖ ^ 2 = ‖f2‖ ^ 2 := by
    rw [L2_sq]
    exact integral_congr_ae (hfe.mono fun x hx => by
      show ‖f x‖ ^ 2 = ‖(f2 : X → ℂ) x‖ ^ 2
      rw [hx])
  rw [e1, e2, hg, Lp.norm_fourier_eq]

/-! ### Functions supported in a ball -/

/-- Volume of the closed ball of radius `r`. -/
def vb (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [FiniteDimensional ℝ X] [BorelSpace X] (r : ℝ) : ℝ :=
  (volume (Metric.closedBall (0 : X) r)).toReal

theorem vb_nonneg (r : ℝ) : 0 ≤ vb X r := ENNReal.toReal_nonneg

theorem ball_compact {F : X → ℂ} {r : ℝ} (h0 : ∀ z, r < ‖z‖ → F z = 0) : HasCompactSupport F :=
  HasCompactSupport.intro (isCompact_closedBall (0 : X) r) fun z hz => h0 z (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hz)

/-- The integral of a bounded function supported in a ball. -/
theorem int_le {G : X → ℝ} {r η : ℝ} (h0 : ∀ z, r < ‖z‖ → G z = 0) (hη : ∀ z, |G z| ≤ η) :
    ∫ z, G z ≤ η * vb X r := by
  have h1 : ∫ z in Metric.closedBall (0 : X) r, G z = ∫ z, G z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hz)
  rw [← h1]
  refine (le_abs_self _).trans ?_
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure X)) (f := G)
    (s := Metric.closedBall (0 : X) r) (C := η) (isCompact_closedBall _ _).measure_lt_top
    fun z _ => by
      rw [Real.norm_eq_abs]
      exact hη z
  rw [Real.norm_eq_abs] at h2
  exact h2

variable {F : X → ℂ} (cF : Continuous F) {r S : ℝ} (h0 : ∀ z, r < ‖z‖ → F z = 0)
  (hS : ∀ z, ‖F z‖ ≤ S)

include cF h0 in
theorem ball_integrable : Integrable F := cF.integrable_of_hasCompactSupport (ball_compact h0)

include cF h0 in
theorem ft_integrable (ξ : X) : Integrable fun z => ep (-inner ℝ z ξ) * F z := by
  have hc : Continuous fun z => ep (-inner ℝ z ξ) * F z :=
    (ep_continuous.comp (by fun_prop : Continuous fun z : X => -inner ℝ z ξ)).mul cF
  exact ball_integrable hc fun z hz => by rw [h0 z hz, mul_zero]

include cF h0 hS in
theorem energy_le : ∫ ξ, ‖ft F ξ‖ ^ 2 ≤ S ^ 2 * vb X r := by
  rw [plancherel (ball_integrable cF h0) (cF.memLp_of_hasCompactSupport (ball_compact h0))]
  refine int_le (fun z hz => by rw [h0 z hz, norm_zero, zero_pow two_ne_zero]) fun z => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hS z) 2

include cF h0 hS in
theorem ft_lipschitz (hr : 0 ≤ r) (ξ ξ' : X) :
    ‖ft F ξ - ft F ξ'‖ ≤ 2 * π * r * S * vb X r * dist ξ ξ' := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  unfold ft
  rw [← integral_sub (ft_integrable cF h0 ξ) (ft_integrable cF h0 ξ')]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (int_le (r := r) (η := 2 * π * r * S * dist ξ ξ') (fun z hz => by
    rw [h0 z hz, mul_zero, mul_zero, sub_zero, norm_zero]) fun z => ?_).trans (le_of_eq (by ring))
  rw [abs_of_nonneg (norm_nonneg _), ← sub_mul, norm_mul]
  by_cases hz : r < ‖z‖
  · rw [h0 z hz, norm_zero, mul_zero]
    positivity
  · have h1 := ep_lipschitz (-inner ℝ z ξ) (-inner ℝ z ξ')
    have h2 : |-inner ℝ z ξ - -inner ℝ z ξ'| ≤ r * dist ξ ξ' := by
      have e : -inner ℝ z ξ - -inner ℝ z ξ' = -(inner ℝ z (ξ - ξ')) := by
        rw [inner_sub_right]
        ring
      rw [e, abs_neg, dist_eq_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (not_lt.1 hz) (norm_nonneg _))
    calc _ ≤ 2 * π * (r * dist ξ ξ') * S :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (hS z)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Translation in space multiplies the transform by a character. -/
theorem ft_translate (F : X → ℂ) (h ξ : X) :
    ft (fun z => F (z + h)) ξ = ep (inner ℝ h ξ) * ft F ξ := by
  unfold ft
  rw [← integral_const_mul,
    ← integral_add_right_eq_self (fun z => ep (inner ℝ h ξ) * (ep (-inner ℝ z ξ) * F z)) h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ep (-inner ℝ z ξ) * F (z + h) = ep (inner ℝ h ξ) * (ep (-inner ℝ (z + h) ξ) * F (z + h))
  rw [← mul_assoc, ← ep_add, inner_add_left]
  congr 2
  ring

/-- Modulation shifts the frequency. -/
theorem ft_modulate (F : X → ℂ) (u : ℂ) (ω ξ : X) :
    ft (fun z => u * ep (inner ℝ ω z) * F z) ξ = u * ft F (ξ - ω) := by
  unfold ft
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ep (-inner ℝ z ξ) * (u * ep (inner ℝ ω z) * F z) = u * (ep (-inner ℝ z (ξ - ω)) * F z)
  have e : ep (-inner ℝ z (ξ - ω)) = ep (-inner ℝ z ξ) * ep (inner ℝ ω z) := by
    rw [← ep_add, inner_sub_right, real_inner_comm ω z]
    congr 1
    ring
  rw [e]
  ring

/-- The Lipschitz constant used below. -/
def lipL (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [FiniteDimensional ℝ X] [BorelSpace X] (r S : ℝ) : ℝ := 2 * π * r * S * vb X r + 1

/-- The volume of a Fourier ball. -/
def fvol (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [FiniteDimensional ℝ X] [BorelSpace X] (r S δ : ℝ) : ℝ :=
  (δ / (100 * lipL X r S)) ^ Module.finrank ℝ X * (volume (Metric.ball (0 : X) 1)).toReal

include cF h0 hS in
/-- **The packing argument** (p. 17). -/
theorem freq_bound (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ξ₀ : X}
    (hbig : 3 * δ / 4 ≤ ‖ft F ξ₀‖) {ω h : X} (hh : ‖h‖ ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) {η : ℝ}
    (hη : 0 ≤ η) (herr : ∀ z, ‖F (z + h) - u * ep (inner ℝ ω z) * F z‖ ≤ η) {M : ℕ}
    (hM : S ^ 2 * vb X r < M * ((δ / 3) ^ 2 * fvol X r S δ))
    (hbud : M * (η * vb X (r + 1)) ≤ δ / 4) : ‖ω‖ < 1 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hvb := vb_nonneg (X := X) r
  have hL : 1 ≤ lipL X r S := by
    unfold lipL
    have : 0 ≤ 2 * π * r * S * vb X r := by positivity
    linarith
  have hρ := radius_bounds δ (lipL X r S) hδ hδ1 hL
  dsimp only at hρ
  obtain ⟨hρ0, hρ1, hρ2⟩ := hρ
  -- one step of the recurrence
  have hstep : ∀ ξ : X, ∃ b : ℂ, ‖b‖ = 1 ∧ ‖ft F (ξ - ω) - b * ft F ξ‖ ≤ η * vb X (r + 1) := by
    intro ξ
    have hu0 : u ≠ 0 := by
      intro h1
      rw [h1, norm_zero] at hu
      exact zero_ne_one hu
    have c1 : Continuous fun z => F (z + h) := cF.comp (continuous_id.add continuous_const)
    have c2 : Continuous fun z => u * ep (inner ℝ ω z) * F z :=
      (continuous_const.mul (ep_continuous.comp
        (by fun_prop : Continuous fun z : X => inner ℝ ω z))).mul cF
    have z1 : ∀ z, r + 1 < ‖z‖ → F (z + h) = 0 := fun z hz => h0 _ (by
      have := norm_sub_le (z + h) h
      rw [add_sub_cancel_right] at this
      linarith)
    have z2 : ∀ z, r + 1 < ‖z‖ → u * ep (inner ℝ ω z) * F z = 0 := fun z hz => by
      rw [h0 z (by linarith), mul_zero]
    have hdiff : ‖ft (fun z => F (z + h)) ξ - ft (fun z => u * ep (inner ℝ ω z) * F z) ξ‖ ≤
        η * vb X (r + 1) := by
      unfold ft
      rw [← integral_sub (ft_integrable c1 z1 ξ) (ft_integrable c2 z2 ξ)]
      refine (norm_integral_le_integral_norm _).trans (int_le (fun z hz => ?_) fun z => ?_)
      · rw [z1 z hz, z2 z hz, mul_zero, sub_zero, norm_zero]
      · rw [abs_of_nonneg (norm_nonneg _), ← mul_sub, norm_mul, ep_norm, one_mul]
        exact herr z
    rw [ft_translate, ft_modulate] at hdiff
    refine ⟨u⁻¹ * ep (inner ℝ h ξ), by rw [norm_mul, norm_inv, hu, ep_norm, inv_one, mul_one], ?_⟩
    have e : ep (inner ℝ h ξ) * ft F ξ - u * ft F (ξ - ω) =
        -(u * (ft F (ξ - ω) - u⁻¹ * ep (inner ℝ h ξ) * ft F ξ)) := by
      rw [mul_sub, ← mul_assoc u (u⁻¹ * _), ← mul_assoc u u⁻¹, mul_inv_cancel₀ hu0, one_mul]
      ring
    rw [e, norm_neg, norm_mul, hu, one_mul] at hdiff
    exact hdiff
  have hvol : ∀ y : X, fvol X r S δ =
      (volume (Metric.closedBall y (δ / (100 * lipL X r S)))).toReal := by
    intro y
    rw [Measure.addHaar_closedBall volume y hρ0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  refine return_bound_from_iterated_samples volume (ft F) ξ₀ ω M (lipL X r S) δ
    (δ / (100 * lipL X r S)) (fvol X r S δ) (S ^ 2 * vb X r) (η * vb X (r + 1)) hδ (by linarith)
    (mul_nonneg hη (vb_nonneg _)) hρ1 hρ2 (fun ξ ξ' => ?_) hbig (fun j _ => ?_) hbud
    (fun j _ => (hvol _).le) (fun j _ => ?_) ?_ (energy_le cF h0 hS) hM
  · refine (ft_lipschitz cF h0 hS hr ξ ξ').trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    unfold lipL
    linarith
  · have hshift : ξ₀ - ((j + 1 : ℕ) : ℝ) • ω = (ξ₀ - (j : ℝ) • ω) - ω := by
      rw [Nat.cast_succ, add_smul, one_smul]
      abel
    rw [hshift]
    exact hstep _
  · exact (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  · -- `F̂` is square integrable
    have hI := ball_integrable cF h0
    have h2 := cF.memLp_of_hasCompactSupport (p := 2) (μ := volume) (ball_compact h0)
    by_contra hni
    have h3 := plancherel hI h2
    rw [integral_undef hni] at h3
    -- then `F = 0`, so its transform vanishes
    have h4 : ∀ z, F z = 0 := by
      have h5 : (fun z => ‖F z‖ ^ 2) =ᵐ[volume] 0 := by
        refine (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) ?_).1 h3.symm
        have hc : Continuous fun z => ‖F z‖ ^ 2 := cF.norm.pow 2
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
          (isCompact_closedBall (0 : X) r) fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
            rw [h0 z hz, norm_zero, zero_pow two_ne_zero])
      have h6 := (Continuous.ae_eq_iff_eq volume (cF.norm.pow 2) continuous_const).1 h5
      intro z
      have h7 : ‖F z‖ ^ 2 = 0 := congrFun h6 z
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)
    apply hni
    have h8 : ft F = fun _ => 0 := by
      funext ξ
      unfold ft
      have : ∀ z, ep (-inner ℝ z ξ) * F z = 0 := fun z => by rw [h4, mul_zero]
      simp only [this, integral_zero]
    rw [h8]
    have : (fun _ : X => ‖(0 : ℂ)‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext z
      rw [norm_zero, zero_pow two_ne_zero]
    rw [this]
    exact integrable_zero _ _ _

end Analysis

/-! ### The chart -/

section ChartPart

variable {ι : Type*} [Fintype ι]

theorem qf_eq_bf (C : Matrix ι ι ℚ) (x y : ι → ℝ) : qf C x y = bf C x y := (bf_eq_sum C x y).symm

theorem qf_continuous (C : Matrix ι ι ℚ) {T : Type*} [TopologicalSpace T] {f g : T → ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => qf C (f t) (g t) := by
  unfold qf
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).comp hf).mul (continuous_const.mul ((continuous_apply j).comp hg))

theorem box_mono {u u₀ : ι → ℝ} {R : ℝ} (h : ∀ i, |u i - u₀ i| ≤ 1) :
    Chart.box u R ⊆ Chart.box u₀ (R + 1) := by
  intro n hn
  have h1 := Fintype.mem_piFinset.1 hn
  refine Fintype.mem_piFinset.2 fun i => ?_
  obtain ⟨h2, h3⟩ := mem_Icc.1 (h1 i)
  have h4 : u i - R ≤ n i := Int.ceil_le.1 h2
  have h5 : (n i : ℝ) ≤ u i + R := Int.le_floor.1 h3
  obtain ⟨h6, h7⟩ := abs_le.1 (h i)
  exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

/-- **The lattice series of a chart is continuous in the horizontal position.** -/
theorem chart_continuous {χ : (ι → ℝ) → ℂ} (hχ : Continuous χ) {R : ℝ} (hs : Supp χ R)
    (C : Matrix ι ι ℚ) : Continuous fun u => ∑' n, termU χ C u n := by
  refine continuous_iff_continuousAt.2 fun u₀ => ?_
  have hloc : (fun u => ∑' n, termU χ C u n) =ᶠ[nhds u₀]
      fun u => ∑ n ∈ Chart.box u₀ (R + 1), termU χ C u n := by
    filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
    refine tsum_eq_sum fun n hn => term_support hs C u n fun hmem => hn (box_mono (fun i => ?_) hmem)
    have h1 : ‖(u - u₀) i‖ ≤ ‖u - u₀‖ := norm_le_pi_norm (u - u₀) i
    have h2 : ‖u - u₀‖ < 1 := by
      rw [← dist_eq_norm]
      exact hu
    exact (lt_of_le_of_lt h1 h2).le
  refine ContinuousAt.congr ?_ hloc.symm
  refine Continuous.continuousAt (continuous_finsetSum _ fun n _ => ?_)
  have hc : Continuous fun u : ι → ℝ => u - lat n := continuous_id.sub continuous_const
  exact (hχ.comp hc).mul (ep_continuous.comp (qf_continuous C continuous_id hc))

/-- **A chart atom is continuous.** -/
theorem eval_continuous (a : Atom ι) (hχ : Continuous a.χ) {R : ℝ} (hs : Supp a.χ R) :
    Continuous a.eval := by
  have h1 : Continuous fun y : ℝ => a.lam * y ^ 2 + a.β * y := by fun_prop
  have h2 : Continuous fun y : ℝ => a.hv y :=
    continuous_pi fun i => continuous_const.mul continuous_id
  exact (continuous_const.mul (ep_continuous.comp h1)).mul ((chart_continuous hχ hs a.C).comp h2)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The multivariable chart `Q(z) = e(B(z,z) + b(z)) ∑ χ(Vz - n) e((Vz)ᵀC(Vz - n))` of p. 16. -/
def mchart (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ)) (C : Matrix ι ι ℚ)
    (χ : (ι → ℝ) → ℂ) (z : X) : ℂ :=
  ep (B z z + b z) * ∑' n, termU χ C (V z) n

/-- The bilinear form pairs `P ℤ^d` with `ℤ^d` integrally. -/
theorem bf_int {C : Matrix ι ι ℚ} {P : ℕ} (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z)
    (k n : ι → ℤ) : ∃ j : ℤ, bf C ((P : ℝ) • rl k) (lat n) = j := by
  choose Z hZ using hC
  have hZr : ∀ i j, ((Z i j : ℤ) : ℝ) = (P : ℝ) * (C i j : ℝ) := by
    intro i j
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hZ i j)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h.symm
  refine ⟨∑ i, ∑ j, k i * (Z i j * n j), ?_⟩
  rw [bf_eq_sum]
  push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hZr]
  show (P : ℝ) * (k i : ℝ) * ((C i j : ℝ) * (n j : ℝ)) = _
  ring

/-- **The phase increment of a lattice term along a return** (p. 17). -/
theorem phase_increment (C : Matrix ι ι ℚ) (u m d : ι → ℝ) (n : ι → ℤ) :
    bf C (u + m + d) (u - lat n + d) =
      bf C u (u - lat n) + (bf C u (m + d) - sk C u m) + (bf C m d + bf C d d) +
        bf C d (u - lat n) - bf C m (lat n) := by
  unfold sk
  simp only [Identities.bf_add_left', Identities.bf_add_right', bf_sub_right]
  ring

/-- The error constant for a return. -/
def errC (D H : ℕ) (T A : ℝ) : ℝ :=
  (2 * (H : ℝ) + 3) ^ D * (T * A * (2 + 7 * ((D : ℝ) ^ 2 * (H * (H + 1)))))

/-- **Translation along a return** (p. 17): the error involves only the sizes of `h` and `d`. -/
theorem chart_translation {B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x) (b : X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] (ι → ℝ)) {C : Matrix ι ι ℚ} {H P : ℕ} (hH : ∀ i j, BH H (C i j))
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) {χ : (ι → ℝ) → ℂ} (hs : Supp χ H) {A : ℝ}
    (hA : ∀ w, ‖χ w‖ ≤ A) (hAL : ∀ w w', ‖χ w - χ w'‖ ≤ A * ‖w - w'‖) {ϑ : X → ℂ} {T : ℝ}
    (hT : ∀ z, ‖ϑ z‖ ≤ T) (hTL : ∀ z z', ‖ϑ z - ϑ z'‖ ≤ T * ‖z - z'‖) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) {h : X} {k : ι → ℤ} {d : ι → ℝ} (hV : V h = (P : ℝ) • rl k + d) (hh : ‖h‖ ≤ a)
    (hd : ∀ i, |d i| ≤ a) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z, ‖ϑ (z + h) * mchart B b V C χ (z + h) -
      κ * ep (ret B C V z h ((P : ℝ) • rl k)) * (ϑ z * mchart B b V C χ z)‖ ≤
        errC (Fintype.card ι) H T A * a := by
  set m := (P : ℝ) • rl k with hm
  set D := Fintype.card ι with hD
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨ep (B h h + b h + (bf C m d + bf C d d)), ep_norm _, fun z => ?_⟩
  set u := V z with hu
  -- both lattice sums live on the same box
  set Bx := Chart.box u ((H : ℝ) + 1) with hBx
  have hVz : V (z + h) = u + m + d := by rw [map_add, hV, add_assoc]
  set kP : ι → ℤ := fun i => (P : ℤ) * k i with hkP
  have hmlat : m = lat kP := by
    funext i
    show (P : ℝ) * (k i : ℝ) = (((P : ℤ) * k i : ℤ) : ℝ)
    push_cast
    rfl
  have hshift : ∀ n : ι → ℤ, u + m + d - lat (n + kP) = u - lat n + d := by
    intro n
    rw [lat_add, ← hmlat]
    abel
  have hsupp1 : ∀ n, n ∉ Bx → termU χ C u n = 0 := by
    intro n hn
    refine term_support hs C u n fun hmem => hn ?_
    exact box_mono (fun i => by rw [sub_self, abs_zero]; exact zero_le_one) hmem
  have hsupp2 : ∀ n, n ∉ Bx → termU χ C (u + m + d) (n + kP) = 0 := by
    intro n hn
    by_contra hne
    have h1 : χ (u - lat n + d) ≠ 0 := by
      have h2 : χ (u + m + d - lat (n + kP)) ≠ 0 := left_ne_zero_of_mul hne
      rwa [hshift] at h2
    apply hn
    refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_
    have h2 : |u i - (n i : ℝ) + d i| ≤ H := hs _ h1 i
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    obtain ⟨h5, h6⟩ := abs_le.1 (hd i)
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have s1 : ∑' n, termU χ C (V z) n = ∑ n ∈ Bx, termU χ C u n := tsum_eq_sum hsupp1
  have s2 : ∑' n, termU χ C (V (z + h)) n = ∑ n ∈ Bx, termU χ C (u + m + d) (n + kP) := by
    rw [hVz, ← Equiv.tsum_eq (Equiv.addRight kP) (termU χ C (u + m + d))]
    exact tsum_eq_sum hsupp2
  -- the phase of one shifted term
  have hterm : ∀ n, termU χ C (u + m + d) (n + kP) =
      χ (u - lat n + d) * (ep (bf C u (u - lat n)) * ep (bf C u (m + d) - sk C u m) *
        ep (bf C m d + bf C d d) * ep (bf C d (u - lat n))) := by
    intro n
    unfold termU
    obtain ⟨j, hj⟩ : ∃ j : ℤ, bf C m (lat n) = j := bf_int hC k n
    rw [hshift, qf_eq_bf, phase_increment, hj, ep_sub_int, ep_add
      (bf C u (u - lat n) + (bf C u (m + d) - sk C u m) + (bf C m d + bf C d d)),
      ep_add (bf C u (u - lat n) + (bf C u (m + d) - sk C u m)), ep_add (bf C u (u - lat n))]
  set p := ep (B z z + b z) with hp
  set κ := ep (B h h + b h + (bf C m d + bf C d d)) with hκ
  set ρ := ep (ret B C V z h m) with hρ
  have hquad : ep (B (z + h) (z + h) + b (z + h)) * ep (bf C u (m + d) - sk C u m) *
      ep (bf C m d + bf C d d) = p * κ * ρ := by
    rw [hp, hκ, hρ, ← ep_add, ← ep_add, ← ep_add, ← ep_add]
    congr 1
    unfold ret
    rw [hV, map_add B, map_add b]
    simp only [LinearMap.add_apply, map_add]
    rw [hB h z, hu]
    ring
  have hfact : ϑ (z + h) * mchart B b V C χ (z + h) - κ * ρ * (ϑ z * mchart B b V C χ z) =
      p * κ * ρ * ∑ n ∈ Bx, ep (bf C u (u - lat n)) *
        (ϑ (z + h) * χ (u - lat n + d) * ep (bf C d (u - lat n)) - ϑ z * χ (u - lat n)) := by
    unfold mchart
    rw [s1, s2]
    simp only [mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [hterm]
    have h1 : termU χ C u n = χ (u - lat n) * ep (bf C u (u - lat n)) := by
      unfold termU
      rw [qf_eq_bf]
    rw [h1, ← hp]
    linear_combination (ϑ (z + h) * χ (u - lat n + d) * ep (bf C u (u - lat n)) *
      ep (bf C d (u - lat n))) * hquad
  -- the bound for one term
  set ε : ℝ := T * a * A + T * (A * a) + T * A * (7 * ((D : ℝ) ^ 2 * (a * (H * (H + 1))))) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hone : ∀ n, ‖ϑ (z + h) * χ (u - lat n + d) * ep (bf C d (u - lat n)) -
      ϑ z * χ (u - lat n)‖ ≤ ε := by
    intro n
    set w := u - lat n with hw
    by_cases hz : χ w = 0 ∧ χ (w + d) = 0
    · rw [hz.1, hz.2, mul_zero, zero_mul, mul_zero, sub_zero, norm_zero]
      exact hε0
    · have hwb : ∀ i, |w i| ≤ (H : ℝ) + 1 := by
        intro i
        by_cases h1 : χ w = 0
        · have h2 : χ (w + d) ≠ 0 := fun h3 => hz ⟨h1, h3⟩
          have h3 : |w i + d i| ≤ H := hs _ h2 i
          obtain ⟨h4, h5⟩ := abs_le.1 h3
          obtain ⟨h6, h7⟩ := abs_le.1 (hd i)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · exact (hs _ h1 i).trans (by linarith)
      have hdn : ‖d‖ ≤ a := (pi_norm_le_iff_of_nonneg ha).2 hd
      have e1 : ‖ϑ (z + h) - ϑ z‖ ≤ T * a := by
        refine (hTL _ _).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hh hT0
      have e2 : ‖χ (w + d) - χ w‖ ≤ A * a := by
        refine (hAL _ _).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hdn hA0
      have e3 : ‖ep (bf C d w) - 1‖ ≤ 7 * ((D : ℝ) ^ 2 * (a * (H * (H + 1)))) := by
        have h1 := ep_lipschitz (bf C d w) 0
        rw [ep_zero, sub_zero] at h1
        have h2 := bf_bound C hH0 ha (fun i j => TagPath.BH_abs (hH i j)) hd hwb
        have h3 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
        exact h1.trans (mul_le_mul h3 h2 (abs_nonneg _) (by norm_num))
      exact cutoff_product_error (ϑ z) (χ w) (ϑ (z + h)) (χ (w + d)) (ep (bf C d w)) T A
        (T * a) (A * a) _ (hT z) (hA _) (hA _) (ep_norm _) e1 e2 e3
  have np : ‖p‖ = 1 := ep_norm _
  have nκ : ‖κ‖ = 1 := ep_norm _
  have nρ : ‖ρ‖ = 1 := ep_norm _
  rw [hfact, norm_mul, norm_mul, norm_mul, np, nκ, nρ, one_mul, one_mul, one_mul]
  have hcard : (Bx.card : ℝ) ≤ (2 * (H : ℝ) + 3) ^ D := by
    have h1 := box_card u (H + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    have h2 : (Bx.card : ℝ) ≤ (((2 * (H + 1) + 1) ^ D : ℕ) : ℝ) := Nat.cast_le.mpr h1
    refine h2.trans (le_of_eq ?_)
    push_cast
    congr 1
    ring
  calc ‖∑ n ∈ Bx, ep (bf C u (u - lat n)) *
        (ϑ (z + h) * χ (u - lat n + d) * ep (bf C d (u - lat n)) - ϑ z * χ (u - lat n))‖
      ≤ ∑ n ∈ Bx, ε := (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
          rw [norm_mul, ep_norm, one_mul]
          exact hone n)
    _ = Bx.card * ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (H : ℝ) + 3) ^ D * ε := mul_le_mul_of_nonneg_right hcard hε0
    _ = _ := by
        rw [hε]
        unfold errC
        ring

end ChartPart

/-! ### The return bound with an explicit threshold -/

section Threshold

variable {ι : Type*} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The increment as a linear functional of `z`. -/
def retL (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (h : X) (m : ι → ℝ) :
    X →ₗ[ℝ] ℝ where
  toFun z := ret B C V z h m
  map_add' z z' := by
    unfold ret
    rw [map_add B, LinearMap.add_apply, map_add V, Identities.bf_add_left', sk_add_left]
    ring
  map_smul' s z := by
    unfold ret
    rw [map_smul B, LinearMap.smul_apply, map_smul V, bf_smul_left, sk_smul_left, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- The supremum of the localized chart. -/
def supS (D H : ℕ) (T A : ℝ) : ℝ := T * ((2 * (H : ℝ) + 1) ^ D * A)

/-- The number of Fourier samples. -/
def smp (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [FiniteDimensional ℝ X] [BorelSpace X] (r S δ : ℝ) : ℕ :=
  ⌊S ^ 2 * vb X r / ((δ / 3) ^ 2 * fvol X r S δ)⌋₊ + 1

/-- The inverse of the return threshold. -/
def ainv (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [FiniteDimensional ℝ X] [BorelSpace X] (D H : ℕ) (r T A δ : ℝ) : ℝ :=
  4 * (1 + (D : ℝ) ^ 2 * H) +
    4 * (smp X r (supS D H T A) δ * (errC D H T A * (vb X (r + 1) + 1))) * (1 / δ)

/-- **The first half of Lemma 4.3**: all returns of size at most `1/ainv` have bounded increment. -/
theorem return_bound {B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x) (b : X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] (ι → ℝ)) {C : Matrix ι ι ℚ} {H P : ℕ} (hH : ∀ i j, BH H (C i j))
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) {χ : (ι → ℝ) → ℂ} (hχ : Continuous χ)
    (hs : Supp χ H) {A : ℝ} (hA : ∀ w, ‖χ w‖ ≤ A) (hAL : ∀ w w', ‖χ w - χ w'‖ ≤ A * ‖w - w'‖)
    {ϑ : X → ℂ} (cϑ : Continuous ϑ) {T : ℝ} (hT : ∀ z, ‖ϑ z‖ ≤ T)
    (hTL : ∀ z z', ‖ϑ z - ϑ z'‖ ≤ T * ‖z - z'‖) {r : ℝ} (hr : 0 ≤ r)
    (hϑ : ∀ z, r < ‖z‖ → ϑ z = 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ξ₀ : X}
    (hbig : 3 * δ / 4 ≤ ‖ft (fun z => ϑ z * mchart B b V C χ z) ξ₀‖) :
    ReturnBound B C V P (1 / ainv X (Fintype.card ι) H r T A δ) := by
  set D := Fintype.card ι with hD
  set S := supS D H T A with hS
  set M := smp X r S δ with hM
  set E := errC D H T A with hE
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hS0 : 0 ≤ S := by
    rw [hS]
    unfold supS
    positivity
  have hE0 : 0 ≤ E := by
    rw [hE]
    unfold errC
    positivity
  have hvb := vb_nonneg (X := X) (r + 1)
  have hvb' := vb_nonneg (X := X) r
  set N := ainv X D H r T A δ with hN
  have hNdef : N = 4 * (1 + (D : ℝ) ^ 2 * H) + 4 * (M * (E * (vb X (r + 1) + 1))) * (1 / δ) := rfl
  have hN4 : 4 ≤ N := by
    have h1 : 0 ≤ (D : ℝ) ^ 2 * H := by positivity
    have h2 : 0 ≤ 4 * (M * (E * (vb X (r + 1) + 1))) * (1 / δ) := by positivity
    rw [hNdef]
    linarith
  have hN0 : 0 < N := by linarith
  have ha0 : 0 ≤ 1 / N := by positivity
  have ha1 : 1 / N ≤ 1 := by
    rw [div_le_one hN0]
    linarith
  -- the localized chart
  set F : X → ℂ := fun z => ϑ z * mchart B b V C χ z with hF
  have cV : Continuous V := V.continuous_of_finiteDimensional
  have cB : Continuous fun z => B z z := by
    have h1 : Continuous fun z : X => (LinearMap.toContinuousLinearMap (B z)) :=
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).continuous_of_finiteDimensional
    exact h1.clm_apply continuous_id
  have cb : Continuous b := b.continuous_of_finiteDimensional
  have cF : Continuous F :=
    cϑ.mul ((ep_continuous.comp (cB.add cb)).mul ((chart_continuous hχ hs C).comp cV))
  have h0 : ∀ z, r < ‖z‖ → F z = 0 := fun z hz => by
    show ϑ z * _ = 0
    rw [hϑ z hz, zero_mul]
  have hFS : ∀ z, ‖F z‖ ≤ S := by
    intro z
    show ‖ϑ z * (ep (B z z + b z) * ∑' n, termU χ C (V z) n)‖ ≤ T * ((2 * (H : ℝ) + 1) ^ D * A)
    rw [norm_mul, norm_mul, ep_norm, one_mul, tsum_term hs]
    refine mul_le_mul (hT z) ?_ (norm_nonneg _) hT0
    calc ‖∑ n ∈ Chart.box (V z) H, termU χ C (V z) n‖
        ≤ ∑ n ∈ Chart.box (V z) H, A := (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
            rw [term_norm]
            exact hA _)
      _ = ((Chart.box (V z) H).card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast box_card (V z) H) hA0
  have hfv : 0 < fvol X r S δ := by
    unfold fvol lipL
    have h1 : 0 < 100 * (2 * π * r * S * vb X r + 1) := by positivity
    have h2 : 0 < (volume (Metric.ball (0 : X) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        measure_ball_lt_top.ne
    positivity
  have hMb : S ^ 2 * vb X r < M * ((δ / 3) ^ 2 * fvol X r S δ) := by
    have h1 : 0 < (δ / 3) ^ 2 * fvol X r S δ := by positivity
    rw [← div_lt_iff₀ h1, hM]
    unfold smp
    push_cast
    exact Nat.lt_floor_add_one _
  intro h k d hV hh hd z
  obtain ⟨κ, hκ, herr⟩ := chart_translation hB b V hH hC hs hA hAL hT hTL ha0 ha1 hV hh hd
  rw [← hD, ← hE] at herr
  -- represent the increment by a vector
  set ℓ := LinearMap.toContinuousLinearMap (retL B C V h ((P : ℝ) • rl k)) with hℓ
  set ω : X := (InnerProductSpace.toDual ℝ X).symm ℓ with hω
  have hωa : ∀ z, inner ℝ ω z = ret B C V z h ((P : ℝ) • rl k) := fun z =>
    InnerProductSpace.toDual_symm_apply
  have hbud : M * (E * (1 / N) * vb X (r + 1)) ≤ δ / 4 := by
    have h1 : 4 * (M * (E * vb X (r + 1))) * (1 / δ) ≤ N := by
      have h2 : 4 * (M * (E * vb X (r + 1))) * (1 / δ) ≤
          4 * (M * (E * (vb X (r + 1) + 1))) * (1 / δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) hE0
      have h3 : 0 ≤ 4 * (1 + (D : ℝ) ^ 2 * H) := by positivity
      rw [hNdef]
      linarith
    have h4 : 4 * (M * (E * vb X (r + 1))) ≤ N * δ := by
      rw [mul_one_div, div_le_iff₀ hδ] at h1
      exact h1
    have h5 : M * (E * (1 / N) * vb X (r + 1)) = M * (E * vb X (r + 1)) / N := by ring
    rw [h5, div_le_iff₀ hN0]
    linarith
  have hω1 : ‖ω‖ < 1 := freq_bound cF h0 hFS hr hδ hδ1 hbig (hh.trans ha1) hκ
    (mul_nonneg hE0 ha0) (fun z => by
      rw [hωa]
      exact herr z) hMb hbud
  rw [← hωa]
  calc |inner ℝ ω z| ≤ ‖ω‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hω1.le (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- The threshold satisfies the smallness condition of `weyl_split`. -/
theorem threshold_small (D H : ℕ) {r T A δ : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hδ : 0 < δ) :
    4 * (1 + (D : ℝ) ^ 2 * H) ≤ ainv X D H r T A δ := by
  have hvb := vb_nonneg (X := X) (r + 1)
  unfold ainv
  have h1 : 0 ≤ errC D H T A := by
    unfold errC
    positivity
  have h2 : 0 ≤ 4 * (smp X r (supS D H T A) δ * (errC D H T A * (vb X (r + 1) + 1))) * (1 / δ) := by
    positivity
  linarith

end Threshold

end

end TrilinearHilbert.Manuscript.Weyl

/-!
# Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16)

The two halves (`return_bound`, `weyl_split`) are combined, and every constant is shown to be
quasipolynomial in `H` and `1/δ`.  The bookkeeping is done with a small calculus:

* `Par` — the parameters `d, H, P, δ`, with `d ≤ log H` and `P ≤ H^(d²)`;
* `IsQ f` — `0 ≤ f ≤ exp(C(1+x)^C)` with `x = log H + log(1/δ)`; closed under sums, products and
  powers with exponent `O(1+x)`;
* **`lemma_4_3`**.

The norm of `ℝ^d` is the maximum norm; the constant depends on the space `ℝ^k`, on the radius of
the fixed box containing the support of `ϑ`, and on the Gevrey order.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open MeasureTheory Finset Matrix TagPath Cramer Chart Quasi Reduction
open scoped Classical Real

noncomputable section

/-! ### Lipschitz bound for a Gevrey amplitude -/

theorem gev_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℕ} {A : ℝ}
    {f : E → ℂ} (hf : Gev g A f) (x y : E) : ‖f x - f y‖ ≤ (A * 2) ^ (g * 2) * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (fun z _ => ?_)
    (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · exact ((hf.1 1).differentiable (by norm_num)).differentiableAt
  · rw [← norm_iteratedFDeriv_one]
    refine (hf.2 1 z).trans (le_of_eq ?_)
    rw [Nat.cast_one]
    norm_num

/-! ### The calculus of quasipolynomial functions of the parameters -/

/-- The parameters of Lemma 4.3. -/
structure Par where
  D : ℕ
  H : ℕ
  P : ℕ
  δ : ℝ
  hH : 2 ≤ H
  hD : (D : ℝ) ≤ Real.log H
  hP : P ≤ H ^ (D * D)
  hδ : 0 < δ
  hδ1 : δ ≤ 1

/-- `x = log H + log(1/δ)`. -/
def Par.x (p : Par) : ℝ := Real.log p.H + Real.log (1 / p.δ)

theorem Par.logδ (p : Par) : 0 ≤ Real.log (1 / p.δ) :=
  Real.log_nonneg ((one_le_div p.hδ).2 p.hδ1)

theorem Par.logH (p : Par) : 0 ≤ Real.log p.H := (Nat.cast_nonneg _).trans p.hD

theorem Par.x_nonneg (p : Par) : 0 ≤ p.x := add_nonneg p.logH p.logδ

/-- A nonnegative quasipolynomial function of the parameters. -/
structure IsQ (f : Par → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ f p
  bd : ∃ C : ℕ, ∀ p, f p ≤ qp C p.x

/-- An exponent of size `O(1+x)`. -/
def Lin (n : Par → ℕ) : Prop := ∃ m : ℕ, ∀ p, (n p : ℝ) ≤ m * (1 + p.x)

theorem IsQ.mul {f h : Par → ℝ} (hf : IsQ f) (hh : IsQ h) : IsQ fun p => f p * h p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun p => mul_nonneg (hf.nonneg p) (hh.nonneg p),
    C + C', fun p => mul_le_qp p.x_nonneg (hC p) (hh.nonneg p) (hC' p)⟩

theorem IsQ.add {f h : Par → ℝ} (hf : IsQ f) (hh : IsQ h) : IsQ fun p => f p + h p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hh.bd
  exact ⟨fun p => add_nonneg (hf.nonneg p) (hh.nonneg p),
    2 + C + C', fun p => add_le_qp p.x_nonneg (hC p) (hC' p)⟩

theorem IsQ.pow {f : Par → ℝ} (hf : IsQ f) {n : Par → ℕ} (hn : Lin n) : IsQ fun p => f p ^ n p := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨m, hm⟩ := hn
  exact ⟨fun p => pow_nonneg (hf.nonneg p) _,
    m * C + C + 1, fun p => pow_le_qp p.x_nonneg (hf.nonneg p) (hC p) (hm p)⟩

theorem IsQ.of_le {f h : Par → ℝ} (h0 : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ h p) (hh : IsQ h) :
    IsQ f := by
  obtain ⟨C, hC⟩ := hh.bd
  exact ⟨h0, C, fun p => (hle p).trans (hC p)⟩

theorem isQ_const {c : ℝ} (hc : 0 ≤ c) : IsQ fun _ => c := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  exact ⟨fun _ => hc, n, fun p => hn.trans (nat_le_qp n p.x_nonneg)⟩

theorem isQ_H : IsQ fun p => (p.H : ℝ) := by
  refine ⟨fun p => Nat.cast_nonneg _, 1, fun p => ?_⟩
  refine (le_qp_log (by have := p.hH; omega)).trans (Real.exp_le_exp.2 ?_)
  have h1 := p.logδ
  have h2 : p.x = Real.log p.H + Real.log (1 / p.δ) := rfl
  rw [Nat.cast_one, one_mul, one_mul, pow_one, pow_one]
  linarith

theorem Par.D_le (p : Par) : (p.D : ℝ) ≤ p.x := by
  have h1 := p.logδ
  have h2 := p.hD
  have h3 : p.x = Real.log p.H + Real.log (1 / p.δ) := rfl
  linarith

theorem isQ_D : IsQ fun p => (p.D : ℝ) :=
  ⟨fun _ => Nat.cast_nonneg _, 1, fun p => p.D_le.trans self_le_qp⟩

theorem isQ_δ : IsQ fun p => 1 / p.δ := by
  refine ⟨fun p => (one_div_pos.2 p.hδ).le, 1, fun p => ?_⟩
  have h0 : 0 < 1 / p.δ := one_div_pos.2 p.hδ
  have h1 := p.logH
  have h2 : p.x = Real.log p.H + Real.log (1 / p.δ) := rfl
  calc 1 / p.δ = Real.exp (Real.log (1 / p.δ)) := (Real.exp_log h0).symm
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      rw [Nat.cast_one, one_mul, pow_one]
      linarith

theorem lin_D : Lin fun p => p.D := ⟨1, fun p => by
  have := p.D_le
  rw [Nat.cast_one, one_mul]
  linarith⟩

theorem lin_const (n : ℕ) : Lin fun _ => n := ⟨n, fun p => by
  have h1 := p.x_nonneg
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith)⟩

theorem lin_D1 : Lin fun p => p.D + 1 := ⟨2, fun p => by
  have h1 := p.D_le
  have h2 := p.x_nonneg
  push_cast
  linarith⟩

theorem isQ_P : IsQ fun p => (p.P : ℝ) := by
  refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) ((isQ_H.pow lin_D).pow lin_D)
  have h : (p.P : ℝ) ≤ ((p.H ^ (p.D * p.D) : ℕ) : ℝ) := by exact_mod_cast p.hP
  refine h.trans (le_of_eq ?_)
  rw [Nat.cast_pow, pow_mul]

/-! ### The constants -/

section Constants

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The amplitude bound `A = (2H)^(2g)`. -/
def pA (g : ℕ) (p : Par) : ℝ := ((p.H : ℝ) * 2) ^ (g * 2)

theorem isQ_pA (g : ℕ) : IsQ (pA g) := (isQ_H.mul (isQ_const zero_le_two)).pow (lin_const _)

/-- `errC` at the parameters. -/
def pE (g : ℕ) (p : Par) : ℝ := errC p.D p.H p.H (pA g p)

theorem isQ_pE (g : ℕ) : IsQ (pE g) := by
  have h1 : IsQ fun p => (2 * (p.H : ℝ) + 3) ^ p.D :=
    (((isQ_const zero_le_two).mul isQ_H).add (isQ_const (by norm_num : (0 : ℝ) ≤ 3))).pow lin_D
  have h2 : IsQ fun p => 2 + 7 * ((p.D : ℝ) ^ 2 * ((p.H : ℝ) * ((p.H : ℝ) + 1))) :=
    (isQ_const zero_le_two).add ((isQ_const (by norm_num : (0 : ℝ) ≤ 7)).mul
      ((isQ_D.pow (lin_const 2)).mul (isQ_H.mul (isQ_H.add (isQ_const zero_le_one)))))
  exact h1.mul ((isQ_H.mul (isQ_pA g)).mul h2)

/-- `supS` at the parameters. -/
def pS (g : ℕ) (p : Par) : ℝ := supS p.D p.H p.H (pA g p)

theorem isQ_pS (g : ℕ) : IsQ (pS g) :=
  isQ_H.mul (((((isQ_const zero_le_two).mul isQ_H).add (isQ_const zero_le_one)).pow lin_D).mul
    (isQ_pA g))

theorem isQ_smp (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ fun p => (smp X r (pS g p) p.δ : ℝ) := by
  have hv := vb_nonneg (X := X) r
  have hS := isQ_pS g
  set c₀ := (volume (Metric.ball (0 : X) 1)).toReal with hc₀
  have hc : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hL : IsQ fun p => lipL X r (pS g p) :=
    (((isQ_const (by positivity : (0 : ℝ) ≤ 2 * π * r)).mul hS).mul (isQ_const hv)).add
      (isQ_const zero_le_one)
  have hU : IsQ fun p => pS g p ^ 2 * vb X r * ((3 * (1 / p.δ)) ^ 2 *
      ((100 * lipL X r (pS g p) * (1 / p.δ)) ^ Module.finrank ℝ X * c₀⁻¹)) + 1 :=
    (((hS.pow (lin_const 2)).mul (isQ_const hv)).mul
      ((((isQ_const (by norm_num : (0 : ℝ) ≤ 3)).mul isQ_δ).pow (lin_const 2)).mul
        (((((isQ_const (by norm_num : (0 : ℝ) ≤ 100)).mul hL).mul isQ_δ).pow
          (lin_const _)).mul (isQ_const (inv_nonneg.2 hc))))).add (isQ_const zero_le_one)
  refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) hU
  unfold smp
  rw [Nat.cast_add, Nat.cast_one]
  have e : pS g p ^ 2 * vb X r / ((p.δ / 3) ^ 2 * fvol X r (pS g p) p.δ) =
      pS g p ^ 2 * vb X r * ((3 * (1 / p.δ)) ^ 2 *
        ((100 * lipL X r (pS g p) * (1 / p.δ)) ^ Module.finrank ℝ X * c₀⁻¹)) := by
    unfold fvol
    rw [← hc₀, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div,
      mul_one_div, mul_one_div]
  rw [e]
  have hnn : 0 ≤ pS g p ^ 2 * vb X r * ((3 * (1 / p.δ)) ^ 2 *
      ((100 * lipL X r (pS g p) * (1 / p.δ)) ^ Module.finrank ℝ X * c₀⁻¹)) := by
    have h1 := hL.nonneg p
    have h2 := p.hδ
    positivity
  have := Nat.floor_le hnn
  linarith

/-- `ainv` at the parameters. -/
def pN (g : ℕ) (r : ℝ) (p : Par) : ℝ := ainv X p.D p.H r p.H (pA g p) p.δ

theorem isQ_pN (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ (pN X g r) := by
  have hv := vb_nonneg (X := X) (r + 1)
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  exact ((isQ_const h4).mul ((isQ_const zero_le_one).add
      ((isQ_D.pow (lin_const 2)).mul isQ_H))).add
    (((isQ_const h4).mul ((isQ_smp X g hr).mul ((isQ_pE g).mul
      (isQ_const (by linarith : 0 ≤ vb X (r + 1) + 1))))).mul isQ_δ)

/-- `slowR` at the parameters. -/
def pR (g : ℕ) (r : ℝ) (p : Par) : ℝ := slowR p.D p.P (1 / pN X g r p)

theorem isQ_pR (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ (pR X g r) := by
  have hd : IsQ fun p => (dC p.D : ℝ) := by
    refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_)
      ((isQ_D.add (isQ_const zero_le_two)).pow lin_D1)
    have h : (dC p.D : ℝ) ≤ (((p.D + 2) ^ (p.D + 1) : ℕ) : ℝ) := by exact_mod_cast dC_le p.D
    refine h.trans (le_of_eq ?_)
    push_cast
    rfl
  have h := (hd.mul (isQ_P.mul (isQ_D.add (isQ_const zero_le_one)))).mul (isQ_pN X g hr)
  have e : (fun p => (dC p.D : ℝ) * ((p.P : ℝ) * ((p.D : ℝ) + 1)) * pN X g r p) = pR X g r := by
    funext p
    unfold pR slowR
    rw [div_div_eq_mul_div, div_one]
  rwa [e] at h

/-- `slowK` at the parameters. -/
def pK (g : ℕ) (r : ℝ) (p : Par) : ℕ := slowK p.D p.P (1 / pN X g r p)

theorem isQ_pK (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ fun p => (pK X g r p : ℝ) := by
  have hR := isQ_pR X g hr
  have hc : IsQ fun p => ((⌈pR X g r p⌉₊ : ℕ) : ℝ) :=
    IsQ.of_le (fun p => Nat.cast_nonneg _)
      (fun p => (Nat.ceil_lt_add_one (hR.nonneg p)).le) (hR.add (isQ_const zero_le_one))
  have hf : IsQ fun p => ((p.D.factorial : ℕ) : ℝ) := by
    refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) (isQ_D.pow lin_D)
    have h : (p.D.factorial : ℝ) ≤ ((p.D ^ p.D : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow p.D
    rwa [Nat.cast_pow] at h
  have hD1 := isQ_D.add (isQ_const zero_le_one)
  have hcp := hc.pow lin_D
  have h := (hD1.mul (hf.mul ((hD1.mul (hcp.mul hcp)).pow lin_D))).mul hcp
  have e : (fun p : Par => ((p.D : ℝ) + 1) * (((p.D.factorial : ℕ) : ℝ) *
      (((p.D : ℝ) + 1) * (((⌈pR X g r p⌉₊ : ℕ) : ℝ) ^ p.D * ((⌈pR X g r p⌉₊ : ℕ) : ℝ) ^ p.D)) ^
        p.D) * ((⌈pR X g r p⌉₊ : ℕ) : ℝ) ^ p.D) = fun p => (pK X g r p : ℝ) := by
    funext p
    show _ = ((projK p.D ⌈pR X g r p⌉₊ : ℕ) : ℝ)
    unfold projK
    push_cast
    rfl
  rwa [e] at h

/-- `slowS` at the parameters. -/
def pσ (g : ℕ) (r : ℝ) (p : Par) : ℝ := slowS p.D p.P (1 / pN X g r p)

theorem isQ_pσ (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ (pσ X g r) :=
  (isQ_pK X g hr).mul (isQ_P.mul (isQ_pR X g hr))

/-- `effK` at the parameters. -/
def pT (g : ℕ) (r : ℝ) (p : Par) : ℝ := effK p.D p.H p.P (1 / pN X g r p)

theorem isQ_pT (g : ℕ) {r : ℝ} (hr : 0 ≤ r) : IsQ (pT X g r) := by
  have hR := isQ_pR X g hr
  have hσ := isQ_pσ X g hr
  have hK := isQ_pK X g hr
  have h2 := isQ_const (zero_le_two : (0 : ℝ) ≤ 2)
  have h1 := isQ_const (zero_le_one : (0 : ℝ) ≤ 1)
  have hD1 := isQ_D.add h1
  have hy : IsQ fun p => 2 * (pR X g r p * ((p.D : ℝ) + 1)) := h2.mul (hR.mul hD1)
  have hD2 : IsQ fun p => (p.D : ℝ) ^ 2 := isQ_D.pow (lin_const 2)
  have hfirst := (((isQ_const (by norm_num : (0 : ℝ) ≤ 4)).mul hy).add h2).pow lin_D
  have hsecond := (h1.add (h2.mul (hD2.mul (hσ.mul (isQ_H.mul (h1.add (isQ_D.mul hK))))))).add
    (hD2.mul (hσ.mul (isQ_H.mul hσ)))
  have h := (hfirst.mul hy).mul hsecond
  have e : (fun p : Par => (4 * (2 * (pR X g r p * ((p.D : ℝ) + 1))) + 2) ^ p.D *
      (2 * (pR X g r p * ((p.D : ℝ) + 1))) *
        (1 + 2 * ((p.D : ℝ) ^ 2 * (pσ X g r p * ((p.H : ℝ) * (1 + (p.D : ℝ) * (pK X g r p : ℝ))))) +
          (p.D : ℝ) ^ 2 * (pσ X g r p * ((p.H : ℝ) * pσ X g r p)))) = pT X g r := by
    funext p
    have e1 : retb p.D p.P (1 / pN X g r p) = 1 / (2 * (pR X g r p * ((p.D : ℝ) + 1))) := rfl
    unfold pT effK
    rw [e1, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
    rfl
  rwa [e] at h

end Constants

/-! ### The lemma -/

/-- **Lemma 4.3 (Scale-wise Weyl alternative).**  Fix the space `X = ℝ^k`, a radius `r` and a
Gevrey order `g`.  There is a constant `K₀` such that the following holds.  Let
`Q(z) = e(B(z,z) + b(z)) ∑ χ(Vz - n) e((Vz)ᵀC(Vz - n))` have complexity at most `H`, let `ϑ` be
supported in the ball of radius `r`, with supremum and Lipschitz norm at most `H`, and suppose that
the Fourier transform of `ϑ Q` has absolute value at least `3δ/4` somewhere.  (This is implied by
`sup ≥ δ`.)  Then, with `H' = qp K₀ (log H + log(1/δ))`, there is a rational orthogonal projection
`Ps`, of height at most `H'`, such that

* the skew form of `C` vanishes on the range of `Pf = 1 - Ps`;
* `|(Ps V z)_i| ≤ H' ‖z‖`;
* the form of `Λ* = Λ + ½ VᵀC_sy V + sym(V_fᵀ C_sk V_s)` is at most `H'` in norm. -/
theorem lemma_4_3 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (g : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K₀ : ℕ, ∀ {ι : Type} [Fintype ι] {H : ℕ} {B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {b : X →ₗ[ℝ] ℝ}
      {V : X →ₗ[ℝ] (ι → ℝ)} {C : Matrix ι ι ℚ} {χ : (ι → ℝ) → ℂ} {ϑ : X → ℂ} {δ : ℝ},
      2 ≤ H → (Fintype.card ι : ℝ) ≤ Real.log H → (∀ i j, BH H (C i j)) → Supp χ H → Gev g H χ →
      (∀ x y, B x y = B y x) → Continuous ϑ → (∀ z, ‖ϑ z‖ ≤ H) →
      (∀ z z', ‖ϑ z - ϑ z'‖ ≤ H * ‖z - z'‖) → (∀ z, r < ‖z‖ → ϑ z = 0) → 0 < δ → δ ≤ 1 →
      (∃ ξ₀, 3 * δ / 4 ≤ ‖ft (fun z => ϑ z * mchart B b V C χ z) ξ₀‖) →
      ∃ (Ps : Matrix ι ι ℚ) (H' : ℕ),
        (H' : ℝ) ≤ qp K₀ (Real.log H + Real.log (1 / δ)) ∧ Psᵀ = Ps ∧ Ps * Ps = Ps ∧
        (∀ i j, BH H' (Ps i j)) ∧
        (∀ x x' : ι → ℝ, sk C (x - rm Ps *ᵥ x) (x' - rm Ps *ᵥ x') = 0) ∧
        (∀ z i, |slo Ps V z i| ≤ qp K₀ (Real.log H + Real.log (1 / δ)) * ‖z‖) ∧
        ∀ z e, |effB B C V Ps z e| ≤ qp K₀ (Real.log H + Real.log (1 / δ)) * ‖z‖ * ‖e‖ := by
  obtain ⟨C₁, h₁⟩ := (isQ_pK X g hr).bd
  obtain ⟨C₂, h₂⟩ := (isQ_pσ X g hr).bd
  obtain ⟨C₃, h₃⟩ := (isQ_pT X g hr).bd
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  intro ι _ H B b V C χ ϑ δ hH hD hC hs hχ hB cϑ hT hTL hϑ hδ hδ1 ⟨ξ₀, hbig⟩
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period hC
  rw [Fintype.card_prod] at hPH
  set p : Par := ⟨Fintype.card ι, H, P, δ, hH, hD, hPH, hδ, hδ1⟩ with hp
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hA0 : 0 ≤ pA g p := (isQ_pA g).nonneg p
  -- the amplitude is bounded and Lipschitz with constant `A`
  have hA : ∀ w, ‖χ w‖ ≤ pA g p := by
    intro w
    refine (hχ.bound w).trans ?_
    show (H : ℝ) ^ g ≤ ((H : ℝ) * 2) ^ (g * 2)
    calc (H : ℝ) ^ g ≤ ((H : ℝ) * 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hAL : ∀ w w', ‖χ w - χ w'‖ ≤ pA g p * ‖w - w'‖ := gev_lipschitz hχ
  have hret := return_bound hB b V hC hPC (hχ.1 0).continuous hs hA hAL cϑ hT hTL hr hϑ hδ hδ1
    hbig
  -- the threshold
  set N := ainv X (Fintype.card ι) H r (H : ℝ) (pA g p) δ with hN
  have hNp : N = pN X g r p := rfl
  have hNs : 4 * (1 + (Fintype.card ι : ℝ) ^ 2 * H) ≤ N :=
    threshold_small (X := X) (r := r) (Fintype.card ι) H (Nat.cast_nonneg H) hA0 hδ
  set t : ℝ := (Fintype.card ι : ℝ) ^ 2 * H with ht
  have ht0 : 0 ≤ t := by positivity
  have hN0 : 0 < N := by linarith
  have ha0 : 0 < 1 / N := by positivity
  have hat : 1 / N * (1 + t) ≤ 1 / 4 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hN0]
    linarith
  have ha4 : 1 / N ≤ 1 / 4 := by
    have : 0 ≤ 1 / N * t := mul_nonneg ha0.le ht0
    linarith
  have hsmall : 2 * (1 / N) + 2 * ((Fintype.card ι : ℝ) ^ 2 * (1 / N * (H * (1 / N)))) < 1 := by
    have e : (Fintype.card ι : ℝ) ^ 2 * (1 / N * (H * (1 / N))) = 1 / N * (1 / N * t) := by
      rw [ht]
      ring
    rw [e]
    have h1 : 0 ≤ 1 / N * t := mul_nonneg ha0.le ht0
    have h2 : 1 / N * (1 / N * t) ≤ 1 / 4 * (1 / N * t) := mul_le_mul_of_nonneg_right ha4 h1
    linarith
  obtain ⟨Ps, q1, q2, q3, q4, q5, q6⟩ :=
    weyl_split hB hC hP hPC ha0 (by linarith) hsmall hret
  have hx0 : 0 ≤ p.x := p.x_nonneg
  have m1 : qp C₁ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  have m2 : qp C₂ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  have m3 : qp C₃ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  refine ⟨Ps, pK X g r p, (h₁ p).trans m1, q1, q2, q3, q4, fun z i => ?_, fun z e => ?_⟩
  · exact (q5 z i).trans (mul_le_mul_of_nonneg_right ((h₂ p).trans m2) (norm_nonneg _))
  · exact (q6 z e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((h₃ p).trans m3) (norm_nonneg _)) (norm_nonneg _))

end

end TrilinearHilbert.Manuscript.Weyl
