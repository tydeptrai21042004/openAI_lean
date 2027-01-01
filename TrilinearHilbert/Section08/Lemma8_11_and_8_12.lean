/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.Lemma8_1
import TrilinearHilbert.Section08.Proposition8_9

/-!
# Lemma 8.11 and Proposition 8.12

## Contents

1. Lemma 8.11 (pp. 75-76): component-size comparison
2. Proposition 8.12 (pp. 76-77): first tops
3. Proposition 8.12 (pp. 76-77): the top count
-/

/-!
# Lemma 8.11 (pp. 75-76): component-size comparison

On an actual cell `I` of the block `i`, a cell of depth `s` with `v_i ≤ s ≤ t_i`:

* `pair_cur` — label sets without edges in the CURRENT graph satisfy the cross-pair hypothesis on `I`;
* `fam_low`, `fam_up` — the two-sided almost orthogonality of the subtotals of a family of separated label sets;
* `cmps` — the components of a set of modes; `cmps_sep` — different components are disjoint and nonadjacent;
* `sigF` — the size `σ_F²` of equation (26);
* **`lemma_8_11`** — `σ_F² ≲ ‖P_{F,I} Z̃‖² + ‖V_F‖² + small` and `∑_F ‖V_F‖² ≤ 2 ‖V‖²`, equation (27).
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero Side
open Components
open scoped Classical

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝔐 : MData Sc d' Prim l w} {birth : Fin d' → Set ℝ}
  {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {nB N : ℕ} {W Dc δc : ℝ}

/-! ### Cross pairs on an actual cell -/

/-- **CURRENT-nonadjacent label sets** satisfy the cross-pair hypothesis on an actual cell. -/
theorem pair_cur (H : MAna 𝔐 birth φ α nB N W Dc δc) {i s : ℕ} (hi : i < nB) (hvs : Sc.vb i ≤ s) (hst : s ≤ Sc.tb i)
    {x : ℝ} (hx : x ∈ Ro l w) {h : ℕ} {M M' : Finset (Fin d')} (hM : M ⊆ 𝔐.lst i (gi l w (Sc.ub i) x))
    (hM' : M' ⊆ 𝔐.lst i (gi l w (Sc.ub i) x)) (hsep : ∀ m ∈ M, ∀ m' ∈ M', ¬ (𝔐.sy x).cur i h m m') :
    Pair l w φ (2 * Dc / 𝔐.Xi + δc) s (gi l w s x) M s (gi l w s x) M' := by
  have hw := 𝔐.wpos
  obtain ⟨ζ, χ, Bc, hcut, hBc, hat⟩ := H.atoms
  refine cross_cells hw fun x₀ _ h1 _ m hm m' hm' u hu => ?_
  rw [max_self] at hu ⊢
  rw [h1] at hu
  obtain ⟨g, hg⟩ : ∃ g, g = gs w s := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ gv, gv = gs w (Sc.vb i) := ⟨_, rfl⟩
  obtain ⟨gt, hgt⟩ : ∃ gt, gt = gs w (Sc.tb i) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact gs_pos hw _
  have hgt0 : 0 < gt := by
    rw [hgt]
    exact gs_pos hw _
  have hgtg : gt ≤ g := by
    rw [hgt, hg]
    exact gs_anti hw hst
  have hggv : g ≤ gv := by
    rw [hgv, hg]
    exact gs_anti hw hvs
  have hgv0 : 0 < gv := hg0.trans_le hggv
  have hml := hM hm
  have hml' := hM' hm'
  have hcell : (𝔐.fd x).cell i = Set.Ico (l + gi l w (Sc.vb i) x * gv) (l + gi l w (Sc.vb i) x * gv + gv) := by
    rw [hgv]
    exact cell_eq hw _ _
  have hsub : Set.Ico u (u + g) ⊆ (𝔐.fd x).cell i := by
    rw [hg, hu]
    exact cell_inter hw hvs rfl rfl
  have e1 : ∫ y in Set.Ico u (u + g), (starRingEnd ℂ) (φ y m) * φ y m' = ∫ y in Set.Ico u (u + g),
      (starRingEnd ℂ) (atom ζ χ (𝔐.slope m) (𝔐.offset m) y) * atom ζ χ (𝔐.slope m') (𝔐.offset m') y :=
    integral_congr_ae (ae_of_all _ fun y => by beta_reduce; rw [hat x hx i hi m hml y, hat x hx i hi m' hml' y])
  have hna : ¬ (𝔐.fd x).Adj i h (𝔐.Xi / gt) m' m := fun h3 =>
    hsep m hm m' hm' (by
      have h4 := adj_symm h3
      rw [hgt] at h4
      exact h4)
  have hs : |𝔐.slope m' - 𝔐.slope m| * gv ≤ 𝔐.Xi / gt / 2 := by
    have h5 := H.slow x hx i hi m hml
    have h6 := H.slow x hx i hi m' hml'
    rw [← hgv] at h5 h6
    have h7 : |𝔐.slope m' - 𝔐.slope m| ≤ |𝔐.slope m'| + |𝔐.slope m| := by
      have h := abs_add_le (𝔐.slope m') (-𝔐.slope m)
      rw [abs_neg, ← sub_eq_add_neg] at h
      exact h
    have h8 : |𝔐.slope m' - 𝔐.slope m| * gv ^ 2 ≤ 𝔐.Xi / 2 := by
      have h9 := mul_le_mul_of_nonneg_right h7 (sq_nonneg gv)
      rw [add_mul] at h9
      linarith
    have h10 : |𝔐.slope m' - 𝔐.slope m| * gv ≤ 𝔐.Xi / 2 / gv := by
      rw [le_div_iff₀ hgv0]
      calc |𝔐.slope m' - 𝔐.slope m| * gv * gv = |𝔐.slope m' - 𝔐.slope m| * gv ^ 2 := by ring
        _ ≤ 𝔐.Xi / 2 := h8
    rw [div_right_comm]
    exact h10.trans (div_le_div_of_nonneg_left (div_nonneg 𝔐.Xi_pos.le zero_le_two) hgt0 (hgtg.trans hggv))
  have h11 := cross_nonadj (Φ := 𝔐.fd x) (i := i) (h := h) (θ := 𝔐.Xi / gt) (R := gv) (Xi := 𝔐.Xi) (χ := χ) hcut hBc hna
    (fun y hy z hz => by
      rw [hcell] at hy hz
      rw [abs_le]
      exact ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩) hs (u := u) (v := u + g) (by linarith)
    (by linarith) hsub 𝔐.Xi_pos (by
      rw [add_sub_cancel_left, div_mul_eq_mul_div, le_div_iff₀ hgt0]
      exact mul_le_mul_of_nonneg_left hgtg 𝔐.Xi_pos.le) H.Dc0
  rw [add_sub_cancel_left] at h11
  rw [← hg, e1]
  exact h11

/-! ### Two-sided almost orthogonality on one cell -/

section Family

variable {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}
  {J : Type*} {t : Finset J} {M : J → Finset (Fin d')} {s : ℕ} {c : ℤ} {κ : ℝ} {β : Fin d' → ℂ}

/-- The subtotal of a disjoint union. -/
theorem cu_union (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j')) :
    cu hΨ s c (t.biUnion M) β = ∑ j ∈ t, cu hΨ s c (M j) β :=
  sum_biUnion fun j hj j' hj' hne => hd j (mem_coe.1 hj) j' (mem_coe.1 hj') hne

theorem ell_union (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j')) :
    ∑ m ∈ t.biUnion M, ‖β m‖ = ∑ j ∈ t, ∑ m ∈ M j, ‖β m‖ :=
  sum_biUnion fun j hj j' hj' hne => hd j (mem_coe.1 hj) j' (mem_coe.1 hj') hne

/-- One pair of subtotals. -/
theorem fam_pair (hb : ∀ j ∈ t, Born l w birth s c (M j)) (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j'))
    (hcr : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Pair l w φ κ s c (M j) s c (M j')) {j j' : J} (hj : j ∈ t) (hj' : j' ∈ t)
    (hne : j ≠ j') : ‖(inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ)‖ ≤
      κ * (mur l w).real (cS l w s c) * ((∑ m ∈ M j, ‖β m‖) * ∑ m ∈ M j', ‖β m‖) := by
  have h := cu_inner (hΦ := hΨ) (hb j hj) (hb j' hj') (fun _ => hd j hj j' hj' hne) (hcr j hj j' hj' hne) β β
  rwa [Set.inter_self] at h

/-- **The lower bound**: `∑_j ‖f_j‖² ≤ 2 ‖∑_j f_j‖²`. -/
theorem fam_low (hb : ∀ j ∈ t, Born l w birth s c (M j)) (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j'))
    (hcr : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Pair l w φ κ s c (M j) s c (M j')) (hκ : 0 ≤ κ) (hW : 0 ≤ W)
    (hα : ∀ m, 1 ≤ W * α m ^ 2) (hcard : (t.biUnion M).card ≤ N) (hsm : κ * (N * W) ≤ 1) :
    ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 ≤ 2 * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = (mur l w).real (cS l w s c) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact measureReal_nonneg
  obtain ⟨A, hA⟩ : ∃ A : J → ℝ, ∀ j, A j = ∑ m ∈ M j, ‖β m‖ := ⟨_, fun _ => rfl⟩
  have hA0 : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 =
      ∑ j ∈ t, ∑ j' ∈ t, RCLike.re (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ) := by
    rw [cu_union (hΨ := hΨ) hd, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum, map_sum]
  have h2 : ∀ j ∈ t, ∀ j' ∈ t, (if j = j' then ‖cu hΨ s c (M j) β‖ ^ 2 else 0) ≤
      RCLike.re (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ) + κ * q * (A j * A j') := by
    intro j hj j' hj'
    have h3 : 0 ≤ κ * q * (A j * A j') := mul_nonneg (mul_nonneg hκ hq0) (mul_nonneg (hA0 j) (hA0 j'))
    by_cases h : j = j'
    · rw [if_pos h, ← h, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [← h] at h3
      linarith
    · rw [if_neg h]
      have h4 := fam_pair (hΨ := hΨ) (β := β) hb hd hcr hj hj' h
      rw [← hq, ← hA, ← hA] at h4
      have h5 := (abs_le.1 (RCLike.abs_re_le_norm (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ))).1
      linarith
  have h6 : ∑ j ∈ t, ∑ j' ∈ t, κ * q * (A j * A j') = κ * (q * (∑ m ∈ t.biUnion M, ‖β m‖) ^ 2) := by
    rw [ell_union (β := β) hd, sum_congr rfl fun j _ => (hA j).symm, sq, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j' _ => by ring
  have hbU : Born l w birth s c (t.biUnion M) := by
    intro m hm
    obtain ⟨j, hj, hmj⟩ := mem_biUnion.1 hm
    exact hb j hj m hmj
  have h7 := cu_low (hΦ := hΨ) hbU hW (fun m _ => hα m) β
  rw [← hq] at h7
  have hT : 0 ≤ ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := sq_nonneg _
  have h8 : κ * (q * (∑ m ∈ t.biUnion M, ‖β m‖) ^ 2) ≤ ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := by
    have hc : ((t.biUnion M).card : ℝ) ≤ N := by exact_mod_cast hcard
    calc κ * (q * (∑ m ∈ t.biUnion M, ‖β m‖) ^ 2)
        ≤ κ * ((t.biUnion M).card * W * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2) := mul_le_mul_of_nonneg_left h7 hκ
      _ ≤ κ * (N * W * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hW) hT) hκ
      _ = κ * (N * W) * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := by ring
      _ ≤ 1 * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := mul_le_mul_of_nonneg_right hsm hT
      _ = _ := one_mul _
  calc ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2
      = ∑ j ∈ t, ∑ j' ∈ t, (if j = j' then ‖cu hΨ s c (M j) β‖ ^ 2 else 0) := by
        refine sum_congr rfl fun j hj => ?_
        rw [sum_ite_eq t j fun _ => ‖cu hΨ s c (M j) β‖ ^ 2, if_pos hj]
    _ ≤ ∑ j ∈ t, ∑ j' ∈ t, (RCLike.re (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ) +
          κ * q * (A j * A j')) := sum_le_sum fun j hj => sum_le_sum fun j' hj' => h2 j hj j' hj'
    _ = ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 + κ * (q * (∑ m ∈ t.biUnion M, ‖β m‖) ^ 2) := by
        rw [h1, ← h6, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => sum_add_distrib
    _ ≤ 2 * ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 := by linarith

/-- **The upper bound**: `‖∑_j f_j‖² ≤ 2 ∑_j ‖f_j‖²`. -/
theorem fam_up (hb : ∀ j ∈ t, Born l w birth s c (M j)) (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j'))
    (hcr : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Pair l w φ κ s c (M j) s c (M j')) (hκ : 0 ≤ κ) (hW : 0 ≤ W)
    (hα : ∀ m, 1 ≤ W * α m ^ 2) (hN : ∀ j ∈ t, (M j).card ≤ N) (ht : t.card ≤ N) (hsm : κ * (N * (N * W)) ≤ 1) :
    ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 ≤ 2 * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = (mur l w).real (cS l w s c) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact measureReal_nonneg
  obtain ⟨A, hA⟩ : ∃ A : J → ℝ, ∀ j, A j = ∑ m ∈ M j, ‖β m‖ := ⟨_, fun _ => rfl⟩
  have hA0 : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖cu hΨ s c (t.biUnion M) β‖ ^ 2 =
      ∑ j ∈ t, ∑ j' ∈ t, RCLike.re (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ) := by
    rw [cu_union (hΨ := hΨ) hd, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum, map_sum]
  have h2 : ∀ j ∈ t, ∀ j' ∈ t, RCLike.re (inner ℂ (cu hΨ s c (M j) β) (cu hΨ s c (M j') β) : ℂ) ≤
      (if j = j' then ‖cu hΨ s c (M j) β‖ ^ 2 else 0) + κ * q * (A j * A j') := by
    intro j hj j' hj'
    have h3 : 0 ≤ κ * q * (A j * A j') := mul_nonneg (mul_nonneg hκ hq0) (mul_nonneg (hA0 j) (hA0 j'))
    by_cases h : j = j'
    · rw [if_pos h, ← h, inner_self_eq_norm_sq (𝕜 := ℂ)]
      rw [← h] at h3
      linarith
    · rw [if_neg h, zero_add]
      have h4 := fam_pair (hΨ := hΨ) (β := β) hb hd hcr hj hj' h
      rw [← hq, ← hA, ← hA] at h4
      exact (RCLike.re_le_norm _).trans h4
  have h6 : ∑ j ∈ t, ∑ j' ∈ t, κ * q * (A j * A j') = κ * (q * (∑ j ∈ t, A j) ^ 2) := by
    rw [sq, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j' _ => by ring
  have h7 : ∀ j ∈ t, q * A j ^ 2 ≤ N * W * ‖cu hΨ s c (M j) β‖ ^ 2 := by
    intro j hj
    have h8 := cu_low (hΦ := hΨ) (hb j hj) hW (fun m _ => hα m) β
    rw [← hq, ← hA] at h8
    have hc : ((M j).card : ℝ) ≤ N := by exact_mod_cast hN j hj
    exact h8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hW) (sq_nonneg _))
  have hS : 0 ≤ ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have htN : (t.card : ℝ) ≤ N := by exact_mod_cast ht
  have h9 : κ * (q * (∑ j ∈ t, A j) ^ 2) ≤ ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := by
    have h10 : q * (∑ j ∈ t, A j) ^ 2 ≤ N * ∑ j ∈ t, q * A j ^ 2 := by
      calc q * (∑ j ∈ t, A j) ^ 2 ≤ q * (t.card * ∑ j ∈ t, A j ^ 2) :=
            mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hq0
        _ = t.card * ∑ j ∈ t, q * A j ^ 2 := by
            rw [← mul_sum]
            ring
        _ ≤ N * ∑ j ∈ t, q * A j ^ 2 :=
            mul_le_mul_of_nonneg_right htN (sum_nonneg fun j _ => mul_nonneg hq0 (sq_nonneg _))
    have h11 : ∑ j ∈ t, q * A j ^ 2 ≤ N * W * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum h7
    calc κ * (q * (∑ j ∈ t, A j) ^ 2) ≤ κ * (N * (N * W * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg N))) hκ
      _ = κ * (N * (N * W)) * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := by ring
      _ ≤ 1 * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := mul_le_mul_of_nonneg_right hsm hS
      _ = _ := one_mul _
  calc ‖cu hΨ s c (t.biUnion M) β‖ ^ 2
      ≤ ∑ j ∈ t, ∑ j' ∈ t, ((if j = j' then ‖cu hΨ s c (M j) β‖ ^ 2 else 0) + κ * q * (A j * A j')) := by
        rw [h1]
        exact sum_le_sum fun j hj => sum_le_sum fun j' hj' => h2 j hj j' hj'
    _ = ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 + κ * (q * (∑ j ∈ t, A j) ^ 2) := by
        rw [← h6, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_add_distrib, sum_ite_eq t j fun _ => ‖cu hΨ s c (M j) β‖ ^ 2, if_pos hj]
    _ ≤ 2 * ∑ j ∈ t, ‖cu hΨ s c (M j) β‖ ^ 2 := by linarith

end Family

/-! ### Components -/

section Cmps

variable {V : Type*} {L : Finset V} {A : V → V → Prop}

/-- The components, in the graph on `L`, of the members of `Q`. -/
def cmps (L : Finset V) (A : V → V → Prop) (Q : Finset V) : Finset (Finset V) := Q.image fun m => comp L A m

theorem mem_cmps {Q D : Finset V} : D ∈ cmps L A Q ↔ ∃ a ∈ Q, comp L A a = D := by
  unfold cmps
  exact mem_image
/-- **Different components are disjoint and have no edges between them.** -/
theorem cmps_sep {Q : Finset V} {D D' : Finset V} (hD : D ∈ cmps L A Q) (hD' : D' ∈ cmps L A Q) (hne : D ≠ D')
    {m m' : V} (hm : m ∈ D) (hm' : m' ∈ D') : m ≠ m' ∧ ¬ A m m' := by
  obtain ⟨a, _, rfl⟩ := mem_image.1 hD
  obtain ⟨a', _, rfl⟩ := mem_image.1 hD'
  have h1 := mem_comp.1 hm
  have h2 := mem_comp.1 hm'
  have key : ¬ Conn L A m m' := fun h3 => hne (comp_eq ((h1.2.trans h3).trans h2.2.symm))
  exact ⟨fun h3 => key (by rw [h3]; exact Conn.refl _ _ _), fun h3 => key (Conn.edge h1.1 h2.1 h3)⟩

theorem cmps_sub {Q D : Finset V} (hD : D ∈ cmps L A Q) : D ⊆ L := by
  obtain ⟨a, _, rfl⟩ := mem_image.1 hD
  exact fun x hx => (mem_comp.1 hx).1

/-- A set of modes closed under the graph is the union of its components. -/
theorem cmps_union [DecidableEq V] {Q : Finset V} (hQ : Q ⊆ L) (hcl : ∀ m ∈ Q, comp L A m ⊆ Q) : (cmps L A Q).biUnion id = Q := by
  ext m
  rw [mem_biUnion]
  constructor
  · rintro ⟨D, hD, hm⟩
    obtain ⟨a, ha, rfl⟩ := mem_cmps.1 hD
    exact hcl a ha hm
  · intro hm
    exact ⟨comp L A m, mem_cmps.2 ⟨m, hm, rfl⟩, self_mem_comp _ (hQ hm)⟩

end Cmps

/-! ### The lemma -/

variable {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

section Size

variable (𝔐) (hΨ) (Jm : ℕ) (δ : ℝ)

/-- The core modes of a set, at the block `i` along the path of `x`. -/
def coreM (i : ℕ) (x : ℝ) (Q : Finset (Fin d')) : Finset (Fin d') := Q.filter fun m => (𝔐.sy x).Core Jm δ i m

/-- The side modes of a set. -/
def sdM (i : ℕ) (x : ℝ) (Q : Finset (Fin d')) : Finset (Fin d') := Q.filter fun m => ¬ (𝔐.sy x).Core Jm δ i m

/-- **The size `σ_F²` of equation (26)**: the sum over the minimal CURRENT components `D ⊆ F` of the normalized squared norm
of the full core subtotal and of a small multiple `e₀` of the squared coefficient sum. -/
def sigF (e₀ : ℝ) (i s : ℕ) (x : ℝ) (β : Fin d' → ℂ) (F : Finset (Fin d')) : ℝ :=
  ∑ D ∈ cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) F,
    (‖cu hΨ s (gi l w s x) (coreM 𝔐 Jm δ i x D) β‖ ^ 2 / gs w s + e₀ * (∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2)

end Size

variable {Jm : ℕ} {δ : ℝ}

/-- **Lemma 8.11, the second estimate of (27)**: the side subtotals of the CURRENT components at a fixed height. -/
theorem side_comps (H : MAna 𝔐 birth φ α nB N W Dc δc) (hsm : (2 * Dc / 𝔐.Xi + δc) * (N * W) ≤ 1) {i s : ℕ}
    (hi : i < nB) (hvs : Sc.vb i ≤ s) (hst : s ≤ Sc.tb i) {x : ℝ} (hx : x ∈ Ro l w) (h : ℕ) (β : Fin d' → ℂ) :
    ∑ F ∈ cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i h) ((𝔐.sy x).list i),
      ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x F) β‖ ^ 2 ≤
        2 * ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x ((𝔐.sy x).list i)) β‖ ^ 2 := by
  have hw := 𝔐.wpos
  obtain ⟨t, ht⟩ : ∃ t, t = cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i h) ((𝔐.sy x).list i) := ⟨_, rfl⟩
  have hsub : ∀ F ∈ t, sdM 𝔐 Jm δ i x F ⊆ (𝔐.sy x).list i := fun F hF => by
    rw [ht] at hF
    exact (filter_subset _ _).trans (cmps_sub hF)
  have hb : ∀ F ∈ t, Born l w birth s (gi l w s x) (sdM 𝔐 Jm δ i x F) := by
    intro F hF m hm y hy h1
    have h2 : gi l w (Sc.ub i) y = gi l w (Sc.ub i) x := gi_coarse hw ((Sc.ubvb i).trans hvs) h1
    refine H.born y hy i hi m ?_
    rw [h2]
    exact hsub F hF hm
  have hd : ∀ F ∈ t, ∀ F' ∈ t, F ≠ F' → Disjoint (sdM 𝔐 Jm δ i x F) (sdM 𝔐 Jm δ i x F') := by
    intro F hF F' hF' hne
    rw [ht] at hF hF'
    rw [disjoint_left]
    intro m hm hm'
    exact (cmps_sep hF hF' hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).1 rfl
  have hcr : ∀ F ∈ t, ∀ F' ∈ t, F ≠ F' → Pair l w φ (2 * Dc / 𝔐.Xi + δc) s (gi l w s x) (sdM 𝔐 Jm δ i x F) s
      (gi l w s x) (sdM 𝔐 Jm δ i x F') := by
    intro F hF F' hF' hne
    refine pair_cur H hi hvs hst hx (h := h) (hsub F hF) (hsub F' hF') fun m hm m' hm' => ?_
    rw [ht] at hF hF'
    exact (cmps_sep hF hF' hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).2
  have hU : t.biUnion (fun F => sdM 𝔐 Jm δ i x F) = sdM 𝔐 Jm δ i x ((𝔐.sy x).list i) := by
    have h1 : t.biUnion id = (𝔐.sy x).list i := by
      rw [ht]
      exact cmps_union (Subset.refl _) fun m _ y hy => (mem_comp.1 hy).1
    ext m
    rw [mem_biUnion]
    constructor
    · rintro ⟨F, hF, hm⟩
      exact mem_filter.2 ⟨hsub F hF hm, (mem_filter.1 hm).2⟩
    · intro hm
      have h2 := mem_filter.1 hm
      have h3 := h2.1
      rw [← h1] at h3
      obtain ⟨F, hF, hmF⟩ := mem_biUnion.1 h3
      exact ⟨F, hF, mem_filter.2 ⟨hmF, h2.2⟩⟩
  have h4 := fam_low (hΨ := hΨ) (β := β) (N := N) hb hd hcr H.κ0 H.W0 H.low (by
    rw [hU]
    exact (card_le_card (filter_subset _ _)).trans (H.card x hx i hi)) hsm
  rw [hU] at h4
  rw [← ht]
  exact h4

/-- **Lemma 8.11 (component-size comparison), the first estimate of (27).**  `F` is a CURRENT component at height `h` and `Z`
the lifted frozen output, a mode sum with coefficients `β` on the actual cell. -/
theorem lemma_8_11 (H : MAna 𝔐 birth φ α nB N W Dc δc) (hsm : (2 * Dc / 𝔐.Xi + δc) * (N * W) ≤ 1) {i s : ℕ}
    (hi : i < nB) (hvs : Sc.vb i ≤ s) (hst : s ≤ Sc.tb i) {x : ℝ} (hx : x ∈ Ro l w) (h : ℕ) {β : Fin d' → ℂ} {Bβ : ℝ}
    (hβ : ∑ m ∈ (𝔐.sy x).list i, ‖β m‖ ≤ Bβ) {Z : LV d' l w}
    (hZ : RR (cS_meas l w s (gi l w s x)) Z = cu hΨ s (gi l w s x) ((𝔐.sy x).list i) β) {m₀ : Fin d'} {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    sigF 𝔐 hΨ Jm δ e₀ i s x β ((𝔐.sy x).F i h m₀) ≤
      8 * (‖rP hΨ s (gi l w s x) ((𝔐.sy x).F i h m₀) Z‖ ^ 2 / gs w s) +
        4 * (‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x ((𝔐.sy x).F i h m₀)) β‖ ^ 2 / gs w s) +
          (8 * ((2 * Dc / 𝔐.Xi + δc) ^ 2 * (N * W)) + e₀) * Bβ ^ 2 := by
  have hw := 𝔐.wpos
  have hg := gs_pos hw s
  obtain ⟨F, hF⟩ : ∃ F, F = (𝔐.sy x).F i h m₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = gi l w s x := ⟨_, rfl⟩
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = 2 * Dc / 𝔐.Xi + δc := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by
    rw [hκe]
    exact H.κ0
  have hBβ : 0 ≤ Bβ := (sum_nonneg fun _ _ => norm_nonneg _).trans hβ
  have hFL : F ⊆ (𝔐.sy x).list i := by
    rw [hF]
    exact F_sub _ _ _
  have hbL : ∀ Q : Finset (Fin d'), Q ⊆ (𝔐.sy x).list i → Born l w birth s c Q := by
    intro Q hQ m hm y hy h1
    rw [hc] at h1
    have h2 : gi l w (Sc.ub i) y = gi l w (Sc.ub i) x := gi_coarse hw ((Sc.ubvb i).trans hvs) h1
    refine H.born y hy i hi m ?_
    rw [h2]
    exact hQ hm
  have hcard : ∀ Q : Finset (Fin d'), Q ⊆ (𝔐.sy x).list i → Q.card ≤ N := fun Q hQ =>
    (card_le_card hQ).trans (H.card x hx i hi)
  -- the minimal components inside `F`
  obtain ⟨t, ht⟩ : ∃ t, t = cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) F := ⟨_, rfl⟩
  have htL : ∀ D ∈ t, D ⊆ (𝔐.sy x).list i := fun D hD => by
    rw [ht] at hD
    exact cmps_sub hD
  have hcl : ∀ m ∈ F, comp ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) m ⊆ F := by
    intro m hm y hy
    rw [hF] at hm ⊢
    have h1 := mem_comp.1 hm
    have h2 := mem_comp.1 hy
    exact mem_comp.2 ⟨h2.1, h1.2.trans (System.conn_cur_cur le_rfl (Nat.zero_le h) h2.2)⟩
  have hcoL : ∀ D ∈ t, coreM 𝔐 Jm δ i x D ⊆ (𝔐.sy x).list i := fun D hD => (filter_subset _ _).trans (htL D hD)
  have hdt : ∀ D ∈ t, ∀ D' ∈ t, D ≠ D' → Disjoint (coreM 𝔐 Jm δ i x D) (coreM 𝔐 Jm δ i x D') := by
    intro D hD D' hD' hne
    rw [ht] at hD hD'
    rw [disjoint_left]
    intro m hm hm'
    exact (cmps_sep hD hD' hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).1 rfl
  have hcrt : ∀ D ∈ t, ∀ D' ∈ t, D ≠ D' → Pair l w φ κ s c (coreM 𝔐 Jm δ i x D) s c (coreM 𝔐 Jm δ i x D') := by
    intro D hD D' hD' hne
    rw [hκe, hc]
    refine pair_cur H hi hvs hst hx (h := 0) (hcoL D hD) (hcoL D' hD') fun m hm m' hm' => ?_
    rw [ht] at hD hD'
    exact (cmps_sep hD hD' hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).2
  have hU : t.biUnion (fun D => coreM 𝔐 Jm δ i x D) = coreM 𝔐 Jm δ i x F := by
    have h1 : t.biUnion id = F := by
      rw [ht]
      exact cmps_union hFL hcl
    ext m
    rw [mem_biUnion]
    constructor
    · rintro ⟨D, hD, hm⟩
      have h2 := mem_filter.1 hm
      refine mem_filter.2 ⟨?_, h2.2⟩
      rw [← h1]
      exact mem_biUnion.2 ⟨D, hD, h2.1⟩
    · intro hm
      have h2 := mem_filter.1 hm
      have h3 := h2.1
      rw [← h1] at h3
      obtain ⟨D, hD, hmD⟩ := mem_biUnion.1 h3
      exact ⟨D, hD, mem_filter.2 ⟨hmD, h2.2⟩⟩
  have hcoF : coreM 𝔐 Jm δ i x F ⊆ (𝔐.sy x).list i := (filter_subset _ _).trans hFL
  -- the core subtotals of the minimal components
  have h1 : ∑ D ∈ t, ‖cu hΨ s c (coreM 𝔐 Jm δ i x D) β‖ ^ 2 ≤ 2 * ‖cu hΨ s c (coreM 𝔐 Jm δ i x F) β‖ ^ 2 := by
    have h2 := fam_low (hΨ := hΨ) (β := β) (N := N) (fun D hD => hbL _ (hcoL D hD)) hdt hcrt hκ H.W0 H.low (by
      rw [hU]
      exact hcard _ hcoF) (by
      rw [hκe]
      exact hsm)
    rwa [hU] at h2
  -- the full subtotal, its core and side parts, and the projection
  obtain ⟨TF, hTF⟩ : ∃ TF, TF = cu hΨ s c F β := ⟨_, rfl⟩
  obtain ⟨AF, hAF⟩ : ∃ AF, AF = cu hΨ s c (coreM 𝔐 Jm δ i x F) β := ⟨_, rfl⟩
  obtain ⟨VF, hVF⟩ : ∃ VF, VF = cu hΨ s c (sdM 𝔐 Jm δ i x F) β := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = rP hΨ s c F Z := ⟨_, rfl⟩
  have h3 : TF = AF + VF := by
    rw [hTF, hAF, hVF]
    exact (sum_filter_add_sum_filter_not F (fun m => (𝔐.sy x).Core Jm δ i m) _).symm
  have hZ' : RR (cS_meas l w s c) Z = cu hΨ s c ((𝔐.sy x).list i) β := by
    rw [hc]
    exact hZ
  have h4 : P - TF = rP hΨ s c F (cu hΨ s c ((𝔐.sy x).list i \ F) β) := by
    rw [hP, hTF, ← proj_subtotal (hΦ := hΨ) (h := s) (c := c) hFL β, ← hZ',
      rP_cut (cS_meas l w s c) fun _ _ h => h]
  have h5 : ‖P - TF‖ ^ 2 ≤ κ ^ 2 * (N * W) * Bβ ^ 2 * gs w s := by
    have hpair : Pair l w φ κ s c F s c ((𝔐.sy x).list i \ F) := by
      rw [hκe, hc]
      refine pair_cur H hi hvs hst hx (h := h) hFL Finset.sdiff_subset fun m hm m' hm' h6 => ?_
      have h7 := mem_sdiff.1 hm'
      refine h7.2 ?_
      rw [hF] at hm ⊢
      have h8 := mem_comp.1 hm
      exact mem_comp.2 ⟨h7.1, h8.2.trans (Conn.edge h8.1 h7.1 h6)⟩
    have h6 := proj_err (hΦ := hΨ) (hbL F hFL) (hbL _ Finset.sdiff_subset) Finset.disjoint_sdiff hκ H.W0
      (fun m _ => H.low m) hpair (β := β) (B := Bβ)
      ((sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => norm_nonneg _).trans hβ)
    rw [h4]
    refine h6.trans ?_
    have h7 : (F.card : ℝ) ≤ N := by exact_mod_cast hcard F hFL
    have h8 : (mur l w).real (cS l w s c) ≤ gs w s := by
      show ((mur l w) (cS l w s c)).toReal ≤ gs w s
      rw [Measure.restrict_apply (cS_meas l w s c), cell_eq hw s c]
      refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_left).trans (le_of_eq Real.volume_Ico))) ?_
      rw [add_sub_cancel_left, ENNReal.toReal_ofReal hg.le]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h7 H.W0) (sq_nonneg _)) (sq_nonneg _)) h8 measureReal_nonneg ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) H.W0)) (sq_nonneg _)
  have h9 : ‖AF‖ ^ 2 ≤ 4 * ‖P‖ ^ 2 + 4 * ‖P - TF‖ ^ 2 + 2 * ‖VF‖ ^ 2 := by
    have e1 : AF = (P - (P - TF)) - VF := by
      rw [h3]
      abel
    have h10 : ‖AF‖ ≤ ‖P‖ + ‖P - TF‖ + ‖VF‖ := by
      calc ‖AF‖ = ‖(P - (P - TF)) - VF‖ := congrArg norm e1
        _ ≤ ‖P - (P - TF)‖ + ‖VF‖ := norm_sub_le _ _
        _ ≤ ‖P‖ + ‖P - TF‖ + ‖VF‖ := add_le_add (norm_sub_le _ _) le_rfl
    have h11 := pow_le_pow_left₀ (norm_nonneg _) h10 2
    nlinarith [sq_nonneg (‖P‖ - ‖P - TF‖), sq_nonneg (‖P‖ + ‖P - TF‖ - ‖VF‖)]
  -- the coefficient floors
  have h12 : ∑ D ∈ t, e₀ * (∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2 ≤ e₀ * Bβ ^ 2 := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ he₀
    have h13 : ∑ D ∈ t, (∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2 ≤ (∑ D ∈ t, ∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg fun D _ => sum_nonneg fun _ _ => norm_nonneg _
    refine h13.trans ?_
    rw [← ell_union (β := β) hdt, hU]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
      ((sum_le_sum_of_subset_of_nonneg hcoF fun _ _ _ => norm_nonneg _).trans hβ) 2
  have h14 : sigF 𝔐 hΨ Jm δ e₀ i s x β F = (∑ D ∈ t, ‖cu hΨ s c (coreM 𝔐 Jm δ i x D) β‖ ^ 2) / gs w s +
      ∑ D ∈ t, e₀ * (∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2 := by
    unfold sigF
    rw [← ht, ← hc, sum_add_distrib, sum_div]
  rw [← hF, ← hc, ← hκe, ← hVF, ← hP, h14]
  rw [← hAF] at h1
  have h15 : (∑ D ∈ t, ‖cu hΨ s c (coreM 𝔐 Jm δ i x D) β‖ ^ 2) / gs w s ≤
      8 * (‖P‖ ^ 2 / gs w s) + 4 * (‖VF‖ ^ 2 / gs w s) + 8 * (κ ^ 2 * (N * W)) * Bβ ^ 2 := by
    rw [div_le_iff₀ hg]
    have e2 : (8 * (‖P‖ ^ 2 / gs w s) + 4 * (‖VF‖ ^ 2 / gs w s) + 8 * (κ ^ 2 * (N * W)) * Bβ ^ 2) * gs w s =
        8 * ‖P‖ ^ 2 + 4 * ‖VF‖ ^ 2 + 8 * (κ ^ 2 * (N * W) * Bβ ^ 2 * gs w s) := by
      have e3 : ∀ a : ℝ, a / gs w s * gs w s = a := fun a => div_mul_cancel₀ a hg.ne'
      calc (8 * (‖P‖ ^ 2 / gs w s) + 4 * (‖VF‖ ^ 2 / gs w s) + 8 * (κ ^ 2 * (N * W)) * Bβ ^ 2) * gs w s
          = 8 * (‖P‖ ^ 2 / gs w s * gs w s) + 4 * (‖VF‖ ^ 2 / gs w s * gs w s) +
              8 * (κ ^ 2 * (N * W) * Bβ ^ 2 * gs w s) := by ring
        _ = _ := by rw [e3, e3]
    rw [e2]
    linarith
  have h16 : (8 * (κ ^ 2 * (N * W)) + e₀) * Bβ ^ 2 = 8 * (κ ^ 2 * (N * W)) * Bβ ^ 2 + e₀ * Bβ ^ 2 := add_mul _ _ _
  rw [h16]
  linarith

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Proposition 8.12 (pp. 76-77): first tops

* `structure Uses` — the actual uses at one height, type and amplitude threshold: group, block, cell, a mode of the successful
  CURRENT component and its hereditary representative; uses with different representatives are separated (Lemma 8.10);
* `top` — the first uses of a representative on each branch; `top_sep`, `first_top` — first tops are separated, and every use
  lies below one;
* `rep_count` — the number of representatives used at a point is at most the number of tops there;
* `pair_top`, `rows_top`, **`tops_bessel`** — the rows `P_{F,I}` at the tops of one group, from Lemma 8.7;
* **`tops_rows`** — all groups together, from Lemma 8.8.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero Side
open Components
open scoped Classical

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]

/-- **The actual uses** at one height `h`, type and amplitude threshold. -/
structure Uses (𝔐g : 𝒢 → MData Sc d' Prim l w) (nB h : ℕ) (𝒰 : Type*) where
  grp : 𝒰 → 𝒢
  blk : 𝒰 → ℕ
  dp : 𝒰 → ℕ
  cl : 𝒰 → ℕ
  /-- a mode of the successful component -/
  rt : 𝒰 → Fin d'
  /-- its representative -/
  rep : 𝒰 → Fin d'
  blk_lt : ∀ u, blk u < nB
  lo : ∀ u, Sc.vb (blk u) ≤ dp u
  hi : ∀ u, dp u ≤ Sc.tb (blk u)
  cl_lt : ∀ u, cl u < 2 ^ dp u
  mono : ∀ u u', dp u ≤ dp u' → blk u ≤ blk u'
  mem : ∀ u, rt u ∈ ((𝔐g (grp u)).sy (lpt l w (dp u) (cl u : ℤ))).list (blk u)
  /-- at one cell a representative determines the use -/
  uniq : ∀ u u', grp u = grp u' → rep u = rep u' → dp u = dp u' → cl u = cl u' → u = u'
  /-- Lemma 8.10, `System.rep_nonadjacent` -/
  sep : ∀ u u', grp u = grp u' → blk u ≤ blk u' → rep u ≠ rep u' → ∀ x ∈ Ro l w, gi l w (dp u) x = cl u →
    gi l w (dp u') x = cl u' → ∀ m ∈ ((𝔐g (grp u)).sy x).F (blk u) h (rt u),
      ∀ m' ∈ ((𝔐g (grp u)).sy x).F (blk u') h (rt u'), m ≠ m' ∧ ¬ ((𝔐g (grp u)).sy x).cur (blk u') h m m'

variable {𝔐g : 𝒢 → MData Sc d' Prim l w} {nB h : ℕ} {𝒰 : Type*} (𝔘 : Uses 𝔐g nB h 𝒰)

/-- The base point of the cell of a use. -/
def Uses.pt (u : 𝒰) : ℝ := lpt l w (𝔘.dp u) (𝔘.cl u : ℤ)

/-- The CURRENT component of a use. -/
def Uses.cmp (u : 𝒰) : Finset (Fin d') := ((𝔐g (𝔘.grp u)).sy (𝔘.pt u)).F (𝔘.blk u) h (𝔘.rt u)

/-- **First tops**: no earlier use of the same group and representative on an ancestor cell. -/
def Uses.top (u : 𝒰) : Prop := ¬ ∃ u', 𝔘.grp u' = 𝔘.grp u ∧ 𝔘.rep u' = 𝔘.rep u ∧ 𝔘.dp u' < 𝔘.dp u ∧
  gi l w (𝔘.dp u') (𝔘.pt u) = 𝔘.cl u'

theorem Uses.pt_cl (hw : 0 < w) (u : 𝒰) : gi l w (𝔘.dp u) (𝔘.pt u) = 𝔘.cl u := gi_lpt hw _ _

theorem Uses.pt_root (hw : 0 < w) (u : 𝒰) : 𝔘.pt u ∈ Ro l w := lpt_root hw (𝔘.cl_lt u)

theorem Uses.same_v (hw : 0 < w) (u : 𝒰) {x : ℝ} (hx : gi l w (𝔘.dp u) x = 𝔘.cl u) :
    gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u) = gi l w (Sc.vb (𝔘.blk u)) x :=
  gi_coarse hw (𝔘.lo u) ((𝔘.pt_cl hw u).trans hx.symm)

/-- The component read at any point of the cell. -/
theorem Uses.cmp_at (hw : 0 < w) (u : 𝒰) {x : ℝ} (hx : gi l w (𝔘.dp u) x = 𝔘.cl u) :
    𝔘.cmp u = ((𝔐g (𝔘.grp u)).sy x).F (𝔘.blk u) h (𝔘.rt u) := loc_F (𝔘.same_v hw u hx) h (𝔘.rt u)

theorem Uses.cmp_sub (hw : 0 < w) (u : 𝒰) {x : ℝ} (hx : gi l w (𝔘.dp u) x = 𝔘.cl u) :
    𝔘.cmp u ⊆ (𝔐g (𝔘.grp u)).lst (𝔘.blk u) (gi l w (Sc.ub (𝔘.blk u)) x) := by
  rw [𝔘.cmp_at hw u hx]
  exact F_sub _ _ _

theorem Uses.cmp_ne (u : 𝒰) : (𝔘.cmp u).Nonempty := ⟨𝔘.rt u, self_mem_comp _ (𝔘.mem u)⟩

variable {𝔘}

/-- **First tops of one group are separated.** -/
theorem top_sep (hw : 0 < w) {u u' : 𝒰} (hu : 𝔘.top u) (hu' : 𝔘.top u') (hne : u ≠ u') (hG : 𝔘.grp u = 𝔘.grp u')
    (hb : 𝔘.blk u ≤ 𝔘.blk u') {x : ℝ} (hx : x ∈ Ro l w) (h1 : gi l w (𝔘.dp u) x = 𝔘.cl u)
    (h2 : gi l w (𝔘.dp u') x = 𝔘.cl u') :
    ∀ m ∈ 𝔘.cmp u, ∀ m' ∈ 𝔘.cmp u', m ≠ m' ∧ ¬ ((𝔐g (𝔘.grp u)).sy x).cur (𝔘.blk u') h m m' := by
  have hrep : 𝔘.rep u ≠ 𝔘.rep u' := by
    intro hr
    rcases lt_trichotomy (𝔘.dp u) (𝔘.dp u') with h3 | h3 | h3
    · refine hu' ⟨u, hG, hr, h3, ?_⟩
      rw [← h1]
      exact gi_coarse hw h3.le ((𝔘.pt_cl hw u').trans h2.symm)
    · refine hne (𝔘.uniq u u' hG hr h3 ?_)
      have h4 : ((𝔘.cl u : ℕ) : ℤ) = 𝔘.cl u' := by rw [← h1, ← h2, h3]
      exact_mod_cast h4
    · refine hu ⟨u', hG.symm, hr.symm, h3, ?_⟩
      rw [← h2]
      exact gi_coarse hw h3.le ((𝔘.pt_cl hw u).trans h1.symm)
  have h5 := 𝔘.sep u u' hG hb hrep x hx h1 h2
  rw [𝔘.cmp_at hw u h1, 𝔘.cmp_at hw u' h2, ← hG]
  exact h5

/-- **Every use lies below a first top** of its representative. -/
theorem first_top (hw : 0 < w) {x : ℝ} : ∀ (n : ℕ) (u : 𝒰), 𝔘.dp u = n → gi l w (𝔘.dp u) x = 𝔘.cl u →
    ∃ u₀, 𝔘.top u₀ ∧ 𝔘.grp u₀ = 𝔘.grp u ∧ 𝔘.rep u₀ = 𝔘.rep u ∧ gi l w (𝔘.dp u₀) x = 𝔘.cl u₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hx
    by_cases ht : 𝔘.top u
    · exact ⟨u, ht, rfl, rfl, hx⟩
    · obtain ⟨u', h1, h2, h3, h4⟩ := not_not.1 ht
      have h5 : gi l w (𝔘.dp u') x = 𝔘.cl u' := by
        rw [← h4]
        exact gi_coarse hw h3.le (hx.trans (𝔘.pt_cl hw u).symm)
      obtain ⟨u₀, k1, k2, k3, k4⟩ := ih (𝔘.dp u') (by omega) u' rfl h5
      exact ⟨u₀, k1, k2.trans h1, k3.trans h2, k4⟩

/-- **The number of representatives used at a point** is at most the number of first tops containing the point. -/
theorem rep_count [Fintype 𝒰] (hw : 0 < w) (x : ℝ) :
    ((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u)).card ≤
      (univ.filter fun u => 𝔘.top u ∧ gi l w (𝔘.dp u) x = 𝔘.cl u).card := by
  refine le_trans (card_le_card fun p hp => ?_) (card_image_le (f := fun u => (𝔘.grp u, 𝔘.rep u)))
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
  obtain ⟨u₀, h1, h2, h3, h4⟩ := first_top (𝔘 := 𝔘) hw (𝔘.dp u) u rfl (mem_filter.1 hu).2
  exact mem_image.2 ⟨u₀, mem_filter.2 ⟨mem_univ _, h1, h4⟩, by rw [h2, h3]⟩

/-! ### The rows of one group -/

variable {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {N : ℕ} {W Dc δc : ℝ}

/-- **Cross pairs of tops** of blocks `i ≤ j`: the intersection of the two cells is an actual cell of depth at most
`t_j`, contained in the later pre-cell. -/
theorem pair_top {𝔐 : MData Sc d' Prim l w} (H : MAna 𝔐 birth φ α nB N W Dc δc) {i j s s' : ℕ} (hij : i ≤ j) (hj : j < nB)
    (hs : s ≤ Sc.tb i) (hs'v : Sc.vb j ≤ s') (hs't : s' ≤ Sc.tb j) {c c' : ℤ} {M M' : Finset (Fin d')}
    (hM : ∀ x ∈ Ro l w, gi l w s x = c → M ⊆ 𝔐.lst i (gi l w (Sc.ub i) x))
    (hM' : ∀ x ∈ Ro l w, gi l w s' x = c' → M' ⊆ 𝔐.lst j (gi l w (Sc.ub j) x))
    (hsep : ∀ x ∈ Ro l w, gi l w s x = c → gi l w s' x = c' → ∀ m ∈ M, ∀ m' ∈ M', ¬ (𝔐.sy x).cur j h m m') :
    Pair l w φ (2 * Dc / 𝔐.Xi + δc) s c M s' c' M' := by
  have hw := 𝔐.wpos
  refine cross_cells hw fun x₀ hx h1 h2 m hm m' hm' u hu => ?_
  -- the smaller cell is an actual cell of the later block
  have hmv : Sc.vb j ≤ max s s' := hs'v.trans (le_max_right _ _)
  have hmt : max s s' ≤ Sc.tb j := max_le (hs.trans (Sc.tb_mono i j hij)) hs't
  have h3 := pair_cur H hj hmv hmt hx (h := h) (M := {m}) (M' := {m'})
    (fun a ha => by
      rw [mem_singleton.1 ha]
      exact 𝔐.lst_mono x₀ i j hij (hM x₀ hx h1 hm))
    (fun a ha => by
      rw [mem_singleton.1 ha]
      exact hM' x₀ hx h2 hm')
    (fun a ha b hb => by
      rw [mem_singleton.1 ha, mem_singleton.1 hb]
      exact hsep x₀ hx h1 h2 m hm m' hm') m (mem_singleton_self m) m' (mem_singleton_self m')
  -- both sides on the whole smaller cell
  have h4 : cS l w (max s s') (gi l w (max s s') x₀) ⊆ Ro l w := cell_root hw hx rfl
  rw [Set.inter_self] at h3
  have h5 : (mur l w).restrict (cS l w (max s s') (gi l w (max s s') x₀)) =
      (volume : Measure ℝ).restrict (cS l w (max s s') (gi l w (max s s') x₀)) := by
    rw [Measure.restrict_restrict (cS_meas l w _ _), Set.inter_eq_left.2 h4]
  have h6 : (mur l w).real (cS l w (max s s') (gi l w (max s s') x₀)) = gs w (max s s') := by
    show ((mur l w) (cS l w (max s s') (gi l w (max s s') x₀))).toReal = _
    rw [Measure.restrict_apply (cS_meas l w _ _), Set.inter_eq_left.2 h4, cell_eq hw, Real.volume_Ico,
      add_sub_cancel_left, ENNReal.toReal_ofReal (gs_pos hw _).le]
  rw [h5, h6, ← hu] at h3
  exact h3

/-- **The tops of one group satisfy the hypotheses of Lemma 8.7.** -/
theorem rows_top [Fintype 𝒰] (hw : 0 < w) (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) (G : 𝒢) :
    SepRows l w birth φ α (Ev := {u // 𝔘.top u ∧ 𝔘.grp u = G}) (fun u => 𝔘.dp u.1) (fun u => (𝔘.cl u.1 : ℤ))
      (fun u => 𝔘.cmp u.1) N (2 * Dc / (𝔐g G).Xi + δc) W := by
  have H := HA G
  have hsub : ∀ u : {u // 𝔘.top u ∧ 𝔘.grp u = G}, ∀ x, gi l w (𝔘.dp u.1) x = 𝔘.cl u.1 →
      𝔘.cmp u.1 ⊆ (𝔐g G).lst (𝔘.blk u.1) (gi l w (Sc.ub (𝔘.blk u.1)) x) := by
    rintro ⟨u, hu, rfl⟩ x hx
    exact 𝔘.cmp_sub hw u hx
  have hsep : ∀ u u' : {u // 𝔘.top u ∧ 𝔘.grp u = G}, u ≠ u' → 𝔘.blk u.1 ≤ 𝔘.blk u'.1 → ∀ x ∈ Ro l w,
      gi l w (𝔘.dp u.1) x = 𝔘.cl u.1 → gi l w (𝔘.dp u'.1) x = 𝔘.cl u'.1 → ∀ m ∈ 𝔘.cmp u.1, ∀ m' ∈ 𝔘.cmp u'.1,
        m ≠ m' ∧ ¬ ((𝔐g G).sy x).cur (𝔘.blk u'.1) h m m' := by
    rintro ⟨u, hu, rfl⟩ ⟨u', hu', hG'⟩ hne hb x hx h1 h2
    exact top_sep hw hu hu' (fun e => hne (Subtype.ext e)) hG'.symm hb hx h1 h2
  have hdis : ∀ u u' : {u // 𝔘.top u ∧ 𝔘.grp u = G}, u ≠ u' → ∀ x ∈ Ro l w,
      gi l w (𝔘.dp u.1) x = 𝔘.cl u.1 → gi l w (𝔘.dp u'.1) x = 𝔘.cl u'.1 → Disjoint (𝔘.cmp u.1) (𝔘.cmp u'.1) := by
    intro u u' hne x hx h1 h2
    rw [disjoint_left]
    intro m hm hm'
    rcases le_total (𝔘.blk u.1) (𝔘.blk u'.1) with hb | hb
    · exact (hsep u u' hne hb x hx h1 h2 m hm m hm').1 rfl
    · exact (hsep u' u (Ne.symm hne) hb x hx h2 h1 m hm' m hm).1 rfl
  refine ⟨fun u m hm x hx h1 => ?_, fun u => 𝔘.cmp_ne u.1, fun u u' hne hmeet => ?_, fun x hx => ?_,
    fun u m _ => H.low m, H.W0, H.κ0, fun u u' hne => ?_, H.small⟩
  · exact H.born x hx (𝔘.blk u.1) (𝔘.blk_lt u.1) m (hsub u x h1 hm)
  · obtain ⟨x, hx, h1, h2⟩ := hmeet
    exact hdis u u' hne x hx h1 h2
  · -- the number of labels on a path
    obtain ⟨t, ht⟩ : ∃ t, t = (univ : Finset {u // 𝔘.top u ∧ 𝔘.grp u = G}).filter
        (fun u => gi l w (𝔘.dp u.1) x = 𝔘.cl u.1) := ⟨_, rfl⟩
    show ∑ u ∈ (univ : Finset {u // 𝔘.top u ∧ 𝔘.grp u = G}).filter (fun u => gi l w (𝔘.dp u.1) x = 𝔘.cl u.1),
      (𝔘.cmp u.1).card ≤ N
    rw [← ht]
    have hmem : ∀ u ∈ t, gi l w (𝔘.dp u.1) x = 𝔘.cl u.1 := fun u hu => by
      rw [ht] at hu
      exact (mem_filter.1 hu).2
    rcases t.eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
    · rw [h0, sum_empty]
      exact Nat.zero_le N
    · have hnB : 0 < nB := lt_of_le_of_lt (Nat.zero_le _) (𝔘.blk_lt u₀.1)
      have h5 : (t.biUnion fun u => 𝔘.cmp u.1).card = ∑ u ∈ t, (𝔘.cmp u.1).card :=
        card_biUnion fun u hu u' hu' hne => hdis u u' hne x hx (hmem u (mem_coe.1 hu)) (hmem u' (mem_coe.1 hu'))
      rw [← h5]
      refine le_trans (card_le_card fun m hm => ?_) (H.card x hx (nB - 1) (by omega))
      obtain ⟨u, hu, hmu⟩ := mem_biUnion.1 hm
      have h6 := 𝔘.blk_lt u.1
      exact (𝔐g G).lst_mono x (𝔘.blk u.1) (nB - 1) (by omega) (hsub u x (hmem u hu) hmu)
  · -- the cross pairs
    rcases le_total (𝔘.blk u.1) (𝔘.blk u'.1) with hb | hb
    · exact pair_top H hb (𝔘.blk_lt u'.1) (𝔘.hi u.1) (𝔘.lo u'.1) (𝔘.hi u'.1) (fun x _ h1 => hsub u x h1)
        (fun x _ h1 => hsub u' x h1) fun x hx h1 h2 m hm m' hm' => (hsep u u' hne hb x hx h1 h2 m hm m' hm').2
    · exact pair_symm (pair_top H hb (𝔘.blk_lt u.1) (𝔘.hi u'.1) (𝔘.lo u.1) (𝔘.hi u.1) (fun x _ h1 => hsub u' x h1)
        (fun x _ h1 => hsub u x h1) fun x hx h1 h2 m hm m' hm' =>
          (hsep u' u (Ne.symm hne) hb x hx h1 h2 m hm m' hm').2)

variable {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

/-- **The Bessel bound of the rows `P_{F,I}` at the tops of one group.** -/
theorem tops_bessel [Fintype 𝒰] (hw : 0 < w) (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) (G : 𝒢) (F : LV d' l w) :
    ∑ k ∈ (univ : Finset {u // 𝔘.top u}).filter (fun k => 𝔘.grp k.1 = G),
      ‖rP hΨ (𝔘.dp k.1) (𝔘.cl k.1 : ℤ) (𝔘.cmp k.1) F‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
  have h1 := lemma_8_7 (hΦ := hΨ) (rows_top (𝔘 := 𝔘) hw HA G) F
  refine le_trans (le_of_eq ?_) h1
  have e1 : ∑ k ∈ (univ : Finset {u // 𝔘.top u}).filter (fun k => 𝔘.grp k.1 = G),
      ‖rP hΨ (𝔘.dp k.1) (𝔘.cl k.1 : ℤ) (𝔘.cmp k.1) F‖ ^ 2 =
        ∑ u ∈ (univ : Finset 𝒰).filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G),
          ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) F‖ ^ 2 := by
    refine sum_nbij (fun k => k.1) (fun k hk => ?_) (fun k _ k' _ e => Subtype.ext e) (fun u hu => ?_) fun k _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, k.2, (mem_filter.1 hk).2⟩
    · have h2 := mem_filter.1 (mem_coe.1 hu)
      exact ⟨⟨u, h2.2.1⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2.2.2⟩), rfl⟩
  rw [e1]
  exact sum_subtype _ (fun u => by
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ u, h⟩⟩) fun u => ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) F‖ ^ 2

/-! ### All groups -/

variable {d : ℕ} {birthΦ : Fin d → Set ℝ} {φΦ : ℝ → Fin d → ℂ} {αΦ : Fin d → ℝ} {D : ℝ} {Use : 𝒢 → ℕ → ℤ → Prop}
  {Sep : ℕ → Fin d → Fin d → Prop} {BΦ WΦ τ Dm : ℝ} {𝒜 : Type*} [Fintype 𝒜]

/-- The squared constant of the rows at the tops. -/
def cTo (ρ D : ℝ) (m : ℕ) : ℝ := 2 * (2 * ρ ^ 2 * cwD D 1 ^ 2) * vwD D (m + 1) ^ 2

/-- **All tops of all groups**: `∑_tops ‖P_{F,I} Z̃_{G,b}‖² ≤ G₀ ‖F‖²`. -/
theorem tops_rows [Fintype 𝒰] (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (θ : 𝒜 → ℂ)
    {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ a G, Fam l w D (bm a G) birthΦ φΦ αΦ)
    (hS : ∀ a, Sepd l w birthΦ φΦ αΦ (bm a) Use Sep BΦ WΦ τ Dm) {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ a j, Fam l w D (mk a j) birthΦ φΦ αΦ) {u : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hu : ∀ a, (u a).length ≤ m)
    (F : LV d l w) {R : 𝒢 → (LV d l w →L[ℂ] LV d' l w)} {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ G g, ‖R G g‖ ≤ ρ * ‖g‖)
    (hRc : ∀ G {E : Set ℝ} (hE : MeasurableSet E) g, R G (RR hE g) = RR hE (R G g))
    -- the top itself is a downstream actual-use certificate
    (hcert : ∀ k : 𝒰, Use (𝔘.grp k) (Sc.ub (𝔘.blk k)) (gi l w (Sc.ub (𝔘.blk k)) (𝔘.pt k)))
    (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) :
    ∑ k : {u // 𝔘.top u}, ‖rP hΨ (𝔘.dp k.1) (𝔘.cl k.1 : ℤ) (𝔘.cmp k.1)
      (R (𝔘.grp k.1) (Zfr hΦ θ bm mk u F (𝔘.grp k.1) (Sc.ub (𝔘.blk k.1))))‖ ^ 2 ≤
        (∑ a, ‖θ a‖) ^ 2 * (cTo ρ D m * ‖F‖ ^ 2) := by
  have hdec := decRows_modes (l := l) (w := w) (Use := Use) (hΨ := hΨ) (grp := fun k : {u // 𝔘.top u} => 𝔘.grp k.1)
    (dep := fun k => Sc.ub (𝔘.blk k.1)) (c := fun k => gi l w (Sc.ub (𝔘.blk k.1)) (𝔘.pt k.1)) hρ hR hRc
    (dv := fun k => 𝔘.dp k.1) (cv := fun k => (𝔘.cl k.1 : ℤ)) (M := fun k => 𝔘.cmp k.1) (fun k => hcert k.1)
    (fun k x _ hx => gi_coarse hw ((Sc.ubvb _).trans (𝔘.lo k.1)) (hx.trans (𝔘.pt_cl hw k.1).symm)) zero_lt_two
    (fun G F' => tops_bessel hw HA G F')
  have h1 := lemma_8_8 hw hD hdec hΦ θ hG hS hF hu F
  refine h1.trans (le_of_eq ?_)
  unfold cTo
  ring

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Proposition 8.12 (pp. 76-77): the top count

* `rr_cu_small`, `vs_cell` — the side subtotal `V_{G,b}` restricted to an actual cell is the side subtotal there;
* `tops_side` — the side contributions of (27), summed over all tops: at most `K` depths in a block;
* **`tops_measure`** — `σ² ∑_tops |I| ≤ C ((1 + K) G₀ |R| + …)`;
* `top_markov` — Markov's inequality for the number of tops at a point;
* **`prop_8_12`** — outside a set of small measure, for every height, type and threshold of a finite list, the number of
  representatives used at a point is at most a constant times `σ⁻²`; `rep_labels` is the bound by the label budget and
  `top_count_min` is equation (28);
* `amp_bound` — the amplitude bound at the end of the proof.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero Side
open Components
open scoped Classical

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔐g : 𝒢 → MData Sc d' Prim l w}
  {nB h : ℕ} {𝒰 : Type*} [Fintype 𝒰] {𝔘 : Uses 𝔐g nB h 𝒰} {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ}
  {α : Fin d' → ℝ} {N : ℕ} {W Dc δc : ℝ}
  {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))} {Rg : 𝒢 → ℕ → ℤ → Prop}
  {Jm : ℕ} {δ : ℝ}

/-! ### Restriction to an actual cell -/

/-- A combination on the cell `m` of depth `n` restricted to a smaller cell. -/
theorem rr_cu_small {n s : ℕ} {c₀ c : ℤ} (hsub : ∀ x ∈ Ro l w, gi l w s x = c → gi l w n x = c₀) (m : ℤ)
    (M : Finset (Fin d')) (β : Fin d' → ℂ) :
    RR (cS_meas l w s c) (cu hΨ n m M β) = if m = c₀ then cu hΨ s c M β else 0 := by
  unfold cu
  rw [map_sum]
  by_cases hm : m = c₀
  · rw [if_pos hm]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, rr_gen_small hsub m i, if_pos hm]
  · rw [if_neg hm]
    refine sum_eq_zero fun i _ => ?_
    rw [map_smul, rr_gen_small hsub m i, if_neg hm, smul_zero]

/-- **The side subtotal on an actual cell** inside a retained `v_b`-cell. -/
theorem vs_cell {𝔐 : MData Sc d' Prim l w} {Ret : ℕ → ℤ → Prop} {b s : ℕ} {c₀ c : ℤ}
    (hsub : ∀ x ∈ Ro l w, gi l w s x = c → gi l w (Sc.vb b) x = c₀)
    (hc₀ : c₀ ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb b)) (hR : Ret b c₀) (β : ℕ → ℤ → Fin d' → ℂ) :
    RR (cS_meas l w s c) (Vs 𝔐 Ret Jm δ hΨ β b) = cu hΨ s c (sideM 𝔐 Jm δ b c₀) (β b c₀) := by
  unfold Vs
  rw [map_sum, sum_eq_single c₀]
  · rw [rr_cu_small hsub, if_pos rfl]
  · intro m _ hm
    rw [rr_cu_small hsub, if_neg hm]
  · exact fun h0 => absurd (mem_filter.2 ⟨hc₀, hR⟩) h0

/-! ### The side contributions -/

/-- The coefficients at a use: those of the retained `v_b`-cell. -/
def Uses.bt (𝔘 : Uses 𝔐g nB h 𝒰) (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) (u : 𝒰) : Fin d' → ℂ :=
  β (𝔘.grp u) (𝔘.blk u) (gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u))

/-- The side subtotal of the component of a use. -/
def Uses.sv (𝔘 : Uses 𝔐g nB h 𝒰)
    (hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (Jm : ℕ) (δ : ℝ)
    (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) (u : 𝒰) : LV d' l w :=
  cu hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (sdM (𝔐g (𝔘.grp u)) Jm δ (𝔘.blk u) (𝔘.pt u) (𝔘.cmp u)) (𝔘.bt β u)

/-- **The tops at one cell**: their components are distinct, so (27) applies. -/
theorem tops_at_cell (hw : 0 < w) (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc)
    (hsm : ∀ G, (2 * Dc / (𝔐g G).Xi + δc) * (N * W) ≤ 1)
    -- the `v_b`-cell of a use is retained
    (hret : ∀ u, Rg (𝔘.grp u) (𝔘.blk u) (gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u))) (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) (G : 𝒢)
    (i s : ℕ) (c : ℤ) :
    ∑ u ∈ univ.filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i ∧ 𝔘.dp u = s ∧ (𝔘.cl u : ℤ) = c),
      ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 ≤ 2 * ‖RR (cS_meas l w s c) (Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) i)‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = univ.filter
      (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i ∧ 𝔘.dp u = s ∧ (𝔘.cl u : ℤ) = c) := ⟨_, rfl⟩
  rw [← ht]
  rcases t.eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · rw [h0, sum_empty]
    exact mul_nonneg zero_le_two (sq_nonneg _)
  · have hmem : ∀ u ∈ t, 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i ∧ 𝔘.dp u = s ∧ (𝔘.cl u : ℤ) = c := fun u hu => by
      rw [ht] at hu
      exact (mem_filter.1 hu).2
    obtain ⟨x, hx⟩ : ∃ x, x = 𝔘.pt u₀ := ⟨_, rfl⟩
    have hxR : x ∈ Ro l w := by
      rw [hx]
      exact 𝔘.pt_root hw u₀
    -- all these uses have the same base point
    have hpt : ∀ u ∈ t, 𝔘.pt u = x := by
      intro u hu
      obtain ⟨_, _, _, a4, a5⟩ := hmem u hu
      obtain ⟨_, _, _, b4, b5⟩ := hmem u₀ hu₀
      rw [hx]
      show lpt l w (𝔘.dp u) (𝔘.cl u : ℤ) = lpt l w (𝔘.dp u₀) (𝔘.cl u₀ : ℤ)
      rw [a4, a5, b4, b5]
    obtain ⟨g1, g2, g3, g4, g5⟩ := hmem u₀ hu₀
    have hcx : gi l w s x = c := by
      rw [hx, ← g4, 𝔘.pt_cl hw u₀, g5]
    have hi : i < nB := by
      rw [← g3]
      exact 𝔘.blk_lt u₀
    have hvs : Sc.vb i ≤ s := by
      rw [← g3, ← g4]
      exact 𝔘.lo u₀
    have hst : s ≤ Sc.tb i := by
      rw [← g3, ← g4]
      exact 𝔘.hi u₀
    obtain ⟨b, hb⟩ : ∃ b, b = β G i (gi l w (Sc.vb i) x) := ⟨_, rfl⟩
    -- the components
    have hcmp : ∀ u ∈ t, 𝔘.cmp u ∈ cmps (((𝔐g G).sy x).list i) (((𝔐g G).sy x).cur i h) (((𝔐g G).sy x).list i) := by
      intro u hu
      obtain ⟨_, a2, a3, _, _⟩ := hmem u hu
      have h1 := 𝔘.mem u
      have e1 : lpt l w (𝔘.dp u) (𝔘.cl u : ℤ) = x := hpt u hu
      rw [e1, a2, a3] at h1
      refine mem_cmps.2 ⟨𝔘.rt u, h1, ?_⟩
      show ((𝔐g G).sy x).F i h (𝔘.rt u) = ((𝔐g (𝔘.grp u)).sy (𝔘.pt u)).F (𝔘.blk u) h (𝔘.rt u)
      rw [hpt u hu, a2, a3]
    have hinj : ∀ u ∈ t, ∀ u' ∈ t, 𝔘.cmp u = 𝔘.cmp u' → u = u' := by
      intro u hu u' hu' e
      by_contra hne
      obtain ⟨a1, a2, a3, a4, a5⟩ := hmem u hu
      obtain ⟨b1, b2, b3, b4, b5⟩ := hmem u' hu'
      have h1 := top_sep (𝔘 := 𝔘) hw a1 b1 hne (a2.trans b2.symm) (a3.trans b3.symm).le hxR
        (by rw [a4, a5]; exact hcx) (by rw [b4, b5]; exact hcx)
      obtain ⟨m, hm⟩ := 𝔘.cmp_ne u
      exact (h1 m hm m (by rw [← e]; exact hm)).1 rfl
    have h2 : ∀ u ∈ t, ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 = ‖cu hΨ s (gi l w s x) (sdM (𝔐g G) Jm δ i x (𝔘.cmp u)) b‖ ^ 2 := by
      intro u hu
      obtain ⟨_, a2, a3, a4, a5⟩ := hmem u hu
      unfold Uses.sv Uses.bt
      rw [hpt u hu, a2, a3, a4, a5, hcx, hb]
    rw [sum_congr rfl h2]
    have h3 : ∑ u ∈ t, ‖cu hΨ s (gi l w s x) (sdM (𝔐g G) Jm δ i x (𝔘.cmp u)) b‖ ^ 2 =
        ∑ F ∈ t.image 𝔘.cmp, ‖cu hΨ s (gi l w s x) (sdM (𝔐g G) Jm δ i x F) b‖ ^ 2 :=
      by rw [sum_image fun u hu u' hu' e => hinj u hu u' hu' e]
    rw [h3]
    have h4 : t.image 𝔘.cmp ⊆ cmps (((𝔐g G).sy x).list i) (((𝔐g G).sy x).cur i h) (((𝔐g G).sy x).list i) := by
      intro F hF
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hF
      exact hcmp u hu
    refine (sum_le_sum_of_subset_of_nonneg h4 fun _ _ _ => sq_nonneg _).trans ?_
    refine (side_comps (hΨ := hΨ) (HA G) (hsm G) hi hvs hst hxR h b).trans (le_of_eq ?_)
    -- the side subtotal on the cell
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = gi l w (Sc.vb i) x := ⟨_, rfl⟩
    have hvx : gi l w (Sc.vb i) x = gi l w (Sc.vb i) (lpt l w (Sc.vb i) c₀) := by rw [gi_lpt hw, hc₀]
    have hcI : c₀ ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb i) := by
      by_contra hno
      -- a point of the root has its index in the range
      have hx1 := hxR.1
      have hx2 := hxR.2
      have h7 := (gi_iff hw (Sc.vb i) x c₀).1 hc₀.symm
      have h8 := gs_pos hw (Sc.vb i)
      have h9 : (2 : ℝ) ^ Sc.vb i * gs w (Sc.vb i) = w := by
        unfold gs
        exact mul_div_cancel₀ w (by positivity)
      refine hno (Finset.mem_Ico.2 ⟨?_, ?_⟩)
      · by_contra hneg
        have h10 : c₀ + 1 ≤ 0 := by omega
        have h11 : (c₀ : ℝ) + 1 ≤ 0 := by exact_mod_cast h10
        have h12 : ((c₀ : ℝ) + 1) * gs w (Sc.vb i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h11 h8.le
        nlinarith [h7.2]
      · by_contra hbig
        have h10 : (2 : ℤ) ^ Sc.vb i ≤ c₀ := not_lt.1 hbig
        have h11 : (2 : ℝ) ^ Sc.vb i ≤ c₀ := by exact_mod_cast h10
        have h12 : (2 : ℝ) ^ Sc.vb i * gs w (Sc.vb i) ≤ (c₀ : ℝ) * gs w (Sc.vb i) :=
          mul_le_mul_of_nonneg_right h11 h8.le
        have h13 : x < l + w := hx2
        linarith [h7.1]
    have hret' : Rg G i c₀ := by
      have h6 := hret u₀
      rw [g2, g3, ← hx, ← hc₀] at h6
      exact h6
    have h5 := vs_cell (𝔐 := 𝔐g G) (Ret := Rg G) (Jm := Jm) (δ := δ) (hΨ := hΨ) (s := s) (c := c)
      (fun y _ hy => (gi_coarse hw hvs (hy.trans hcx.symm)).trans hc₀.symm) hcI hret' (β G)
    rw [h5, hcx, hb, ← hc₀]
    have h6 : sdM (𝔐g G) Jm δ i x (((𝔐g G).sy x).list i) = sideM (𝔐g G) Jm δ i c₀ := by
      have e1 : ((𝔐g G).sy x).list i = avl (𝔐g G) i c₀ := loc_list hvx
      unfold sdM sideM
      rw [e1]
      exact filter_congr fun m _ => not_congr (loc_core hvx Jm δ m)
    rw [h6]

/-- **The side contributions of all tops**: at most `Kd` depths are used in a block. -/
theorem tops_side (hw : 0 < w) (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc)
    (hsm : ∀ G, (2 * Dc / (𝔐g G).Xi + δc) * (N * W) ≤ 1)
    (hret : ∀ u, Rg (𝔘.grp u) (𝔘.blk u) (gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u))) (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) {Kd : ℕ}
    (hKd : ∀ i < nB, Sc.tb i + 1 ≤ Sc.vb i + Kd) :
    ∑ u ∈ univ.filter 𝔘.top, ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 ≤
      2 * Kd * ∑ G, ∑ i ∈ range nB, ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) i‖ ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : 𝒰 → ℝ, ∀ u, f u = ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 := ⟨_, fun _ => rfl⟩
  -- one group and one block
  have h1 : ∀ G, ∀ i ∈ range nB, ∑ u ∈ univ.filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i), f u ≤
      2 * Kd * ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) i‖ ^ 2 := by
    intro G i hi
    obtain ⟨y, hy⟩ : ∃ y, y = Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) i := ⟨_, rfl⟩
    rw [← hy]
    -- the depths
    have h2 : ∀ u ∈ univ.filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i), 𝔘.dp u ∈ Finset.Icc (Sc.vb i) (Sc.tb i) := by
      intro u hu
      have h3 := (mem_filter.1 hu).2
      have h4 := 𝔘.lo u
      have h5 := 𝔘.hi u
      rw [h3.2.2] at h4 h5
      exact Finset.mem_Icc.2 ⟨h4, h5⟩
    rw [← sum_fiberwise_of_maps_to h2]
    have h6 : ∀ s ∈ Finset.Icc (Sc.vb i) (Sc.tb i),
        ∑ u ∈ (univ.filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i)).filter (fun u => 𝔘.dp u = s), f u ≤
          2 * ‖y‖ ^ 2 := by
      intro s _
      have h7 : ∀ u ∈ (univ.filter (fun u => 𝔘.top u ∧ 𝔘.grp u = G ∧ 𝔘.blk u = i)).filter (fun u => 𝔘.dp u = s),
          (𝔘.cl u : ℤ) ∈ Finset.Ico (0 : ℤ) (2 ^ s) := by
        intro u hu
        have h8 := (mem_filter.1 hu).2
        have h9 := 𝔘.cl_lt u
        rw [h8] at h9
        exact Finset.mem_Ico.2 ⟨Int.natCast_nonneg _, by exact_mod_cast h9⟩
      rw [← sum_fiberwise_of_maps_to h7, ← Side.cell_energy hw s y, mul_sum]
      refine sum_le_sum fun c _ => ?_
      have h8 := tops_at_cell (𝔘 := 𝔘) (hΨ := hΨ) (Rg := Rg) (Jm := Jm) (δ := δ) hw HA hsm hret β G i s c
      rw [← hy] at h8
      refine le_trans (le_of_eq ?_) h8
      refine sum_congr ?_ fun u _ => hf u
      ext u
      rw [mem_filter, mem_filter, mem_filter, mem_filter]
      exact ⟨fun k => ⟨mem_univ u, k.1.1.2.1, k.1.1.2.2.1, k.1.1.2.2.2, k.1.2, k.2⟩,
        fun k => ⟨⟨⟨mem_univ u, k.2.1, k.2.2.1, k.2.2.2.1⟩, k.2.2.2.2.1⟩, k.2.2.2.2.2⟩⟩
    refine (sum_le_sum h6).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    have h7 : ((Sc.tb i + 1 - Sc.vb i : ℕ) : ℝ) ≤ Kd := by
      have h8 := hKd i (mem_range.1 hi)
      exact_mod_cast (by omega : Sc.tb i + 1 - Sc.vb i ≤ Kd)
    calc ((Sc.tb i + 1 - Sc.vb i : ℕ) : ℝ) * (2 * ‖y‖ ^ 2) ≤ Kd * (2 * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h7 (mul_nonneg zero_le_two (sq_nonneg _))
      _ = 2 * Kd * ‖y‖ ^ 2 := by ring
  -- all groups and blocks
  rw [sum_congr rfl fun u _ => (hf u).symm,
    ← sum_fiberwise_of_maps_to (t := univ) (g := 𝔘.grp) (fun u _ => mem_univ _), mul_sum]
  refine sum_le_sum fun G _ => ?_
  have h2 : ∀ u ∈ (univ.filter 𝔘.top).filter (fun u => 𝔘.grp u = G), 𝔘.blk u ∈ range nB := fun u _ =>
    mem_range.2 (𝔘.blk_lt u)
  rw [← sum_fiberwise_of_maps_to h2, mul_sum]
  refine sum_le_sum fun i hi => le_trans (le_of_eq ?_) (h1 G i hi)
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  rw [mem_filter, mem_filter, mem_filter, mem_filter]
  exact ⟨fun k => ⟨mem_univ u, k.1.1.2, k.1.2, k.2⟩, fun k => ⟨⟨⟨mem_univ u, k.2.1⟩, k.2.2.1⟩, k.2.2.2⟩⟩

/-! ### The total length of the tops -/

/-- **The total length of the first tops.**  `S₁` bounds the projection rows (`tops_rows`), `S₂` the side subtotals
(Proposition 8.9); every top has `σ_F² ≥ σ²`, and the additive error of Lemma 8.11 is at most `σ²/2`. -/
theorem tops_measure (hw : 0 < w) (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc)
    (hsm : ∀ G, (2 * Dc / (𝔐g G).Xi + δc) * (N * W) ≤ 1)
    (hret : ∀ u, Rg (𝔘.grp u) (𝔘.blk u) (gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u))) {β : 𝒢 → ℕ → ℤ → Fin d' → ℂ} {Bβ : ℝ}
    (hβ : ∀ G i c, i < nB → Rg G i c → ∑ j ∈ avl (𝔐g G) i c, ‖β G i c j‖ ≤ Bβ) {Zl : 𝒢 → ℕ → LV d' l w}
    (hZ : ∀ G i c, i < nB → Rg G i c → RR (cS_meas l w (Sc.vb i) c) (Zl G i) =
      cu hΨ (Sc.vb i) c (avl (𝔐g G) i c) (β G i c)) {Kd : ℕ} (hKd : ∀ i < nB, Sc.tb i + 1 ≤ Sc.vb i + Kd)
    {e₀ σ2 κ S₁ S₂ : ℝ} (he₀ : 0 ≤ e₀) (hκ : ∀ G, 2 * Dc / (𝔐g G).Xi + δc ≤ κ) (hW : 0 ≤ W)
    (hσ : ∀ u, σ2 ≤ sigF (𝔐g (𝔘.grp u)) hΨ Jm δ e₀ (𝔘.blk u) (𝔘.dp u) (𝔘.pt u) (𝔘.bt β u) (𝔘.cmp u))
    (herr : (8 * (κ ^ 2 * (N * W)) + e₀) * Bβ ^ 2 ≤ σ2 / 2)
    (h₁ : ∑ k : {u // 𝔘.top u}, ‖rP hΨ (𝔘.dp k.1) (𝔘.cl k.1 : ℤ) (𝔘.cmp k.1) (Zl (𝔘.grp k.1) (𝔘.blk k.1))‖ ^ 2 ≤ S₁)
    (h₂ : ∑ G, ∑ i ∈ range nB, ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) i‖ ^ 2 ≤ S₂) :
    σ2 * ∑ u ∈ univ.filter 𝔘.top, gs w (𝔘.dp u) ≤ 16 * S₁ + 16 * Kd * S₂ := by
  -- one top
  have h1 : ∀ u, σ2 / 2 * gs w (𝔘.dp u) ≤ 8 * ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) (Zl (𝔘.grp u) (𝔘.blk u))‖ ^ 2 +
      4 * ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 := by
    intro u
    have hg := gs_pos hw (𝔘.dp u)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u) := ⟨_, rfl⟩
    have hR : Rg (𝔘.grp u) (𝔘.blk u) c₀ := by
      rw [hc₀]
      exact hret u
    -- the list and the mode sum on the actual cell
    have hvx : gi l w (Sc.vb (𝔘.blk u)) (lpt l w (Sc.vb (𝔘.blk u)) c₀) = gi l w (Sc.vb (𝔘.blk u)) (𝔘.pt u) := by
      rw [gi_lpt hw, hc₀]
    have hL : avl (𝔐g (𝔘.grp u)) (𝔘.blk u) c₀ = ((𝔐g (𝔘.grp u)).sy (𝔘.pt u)).list (𝔘.blk u) := loc_list hvx
    have hsub : ∀ x ∈ Ro l w, gi l w (𝔘.dp u) x = 𝔘.cl u → gi l w (Sc.vb (𝔘.blk u)) x = c₀ := fun x _ hx => by
      rw [hc₀]
      exact (𝔘.same_v hw u hx).symm
    have hZ' : RR (cS_meas l w (𝔘.dp u) (gi l w (𝔘.dp u) (𝔘.pt u))) (Zl (𝔘.grp u) (𝔘.blk u)) =
        cu hΨ (𝔘.dp u) (gi l w (𝔘.dp u) (𝔘.pt u)) (((𝔐g (𝔘.grp u)).sy (𝔘.pt u)).list (𝔘.blk u)) (𝔘.bt β u) := by
      have h3 := hZ (𝔘.grp u) (𝔘.blk u) c₀ (𝔘.blk_lt u) hR
      have h4 : RR (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ)) (RR (cS_meas l w (Sc.vb (𝔘.blk u)) c₀) (Zl (𝔘.grp u) (𝔘.blk u))) =
          RR (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ)) (Zl (𝔘.grp u) (𝔘.blk u)) := by
        rw [RR_comm]
        exact RR_sub (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ)) (cS_meas l w (Sc.vb (𝔘.blk u)) c₀) hsub _
      rw [𝔘.pt_cl hw u, ← h4, h3, rr_cu_small hsub, if_pos rfl, hL, hc₀]
      rfl
    have hβ' : ∑ j ∈ ((𝔐g (𝔘.grp u)).sy (𝔘.pt u)).list (𝔘.blk u), ‖𝔘.bt β u j‖ ≤ Bβ := by
      have h3 := hβ (𝔘.grp u) (𝔘.blk u) c₀ (𝔘.blk_lt u) hR
      rw [hL, hc₀] at h3
      exact h3
    have h5 := lemma_8_11 (hΨ := hΨ) (Jm := Jm) (δ := δ) (HA (𝔘.grp u)) (hsm (𝔘.grp u)) (𝔘.blk_lt u) (𝔘.lo u) (𝔘.hi u)
      (𝔘.pt_root hw u) h hβ' hZ' (m₀ := 𝔘.rt u) he₀
    have h6 := (hσ u).trans h5
    rw [𝔘.pt_cl hw u] at h6
    -- the additive error
    have h7 : (8 * ((2 * Dc / (𝔐g (𝔘.grp u)).Xi + δc) ^ 2 * (N * W)) + e₀) * Bβ ^ 2 ≤ σ2 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (HA (𝔘.grp u)).κ0 (hκ (𝔘.grp u)) 2) (mul_nonneg (Nat.cast_nonneg _) hW)) (by norm_num))
          le_rfl) (sq_nonneg _)) herr
    obtain ⟨p, hp⟩ : ∃ p, p = ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) (Zl (𝔘.grp u) (𝔘.blk u))‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = ‖𝔘.sv hΨ Jm δ β u‖ ^ 2 := ⟨_, rfl⟩
    have h8 : σ2 ≤ 8 * (p / gs w (𝔘.dp u)) + 4 * (v / gs w (𝔘.dp u)) +
        (8 * ((2 * Dc / (𝔐g (𝔘.grp u)).Xi + δc) ^ 2 * (N * W)) + e₀) * Bβ ^ 2 := by
      rw [hp, hv]
      exact h6
    rw [← hp, ← hv]
    have h9 : σ2 / 2 ≤ (8 * p + 4 * v) / gs w (𝔘.dp u) := by
      have e1 : (8 * p + 4 * v) / gs w (𝔘.dp u) = 8 * (p / gs w (𝔘.dp u)) + 4 * (v / gs w (𝔘.dp u)) := by ring
      rw [e1]
      linarith
    exact (le_div_iff₀ hg).1 h9
  -- the sum over the tops
  have h3 : ∑ u ∈ univ.filter 𝔘.top, ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) (Zl (𝔘.grp u) (𝔘.blk u))‖ ^ 2 ≤ S₁ := by
    refine le_trans (le_of_eq ?_) h₁
    exact sum_subtype _ (fun u => by
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ u, h⟩⟩)
      fun u => ‖rP hΨ (𝔘.dp u) (𝔘.cl u : ℤ) (𝔘.cmp u) (Zl (𝔘.grp u) (𝔘.blk u))‖ ^ 2
  have h4 := (tops_side (𝔘 := 𝔘) (hΨ := hΨ) (Rg := Rg) (Jm := Jm) (δ := δ) hw HA hsm hret β hKd).trans
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg zero_le_two (Nat.cast_nonneg Kd)))
  have h5 : σ2 / 2 * ∑ u ∈ univ.filter 𝔘.top, gs w (𝔘.dp u) ≤ 8 * S₁ + 4 * (2 * Kd * S₂) := by
    rw [mul_sum]
    refine (sum_le_sum fun u _ => h1 u).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) (mul_le_mul_of_nonneg_left h4 (by norm_num))
  linarith

/-! ### Markov's inequality and the pathwise bound -/

/-- The cell of a use lies in the root and has length `gs`. -/
theorem use_measure (hw : 0 < w) (u : 𝒰) : (mur l w) (cS l w (𝔘.dp u) (𝔘.cl u : ℤ)) = ENNReal.ofReal (gs w (𝔘.dp u)) := by
  have h4 : cS l w (𝔘.dp u) (𝔘.cl u : ℤ) ⊆ Ro l w := cell_root hw (𝔘.pt_root hw u) (𝔘.pt_cl hw u)
  rw [Measure.restrict_apply (cS_meas l w _ _), Set.inter_eq_left.2 h4, cell_eq hw, Real.volume_Ico, add_sub_cancel_left]

/-- The number of first tops containing a point. -/
def Uses.cnt (𝔘 : Uses 𝔐g nB h 𝒰) (x : ℝ) : ℕ := (univ.filter fun u => 𝔘.top u ∧ gi l w (𝔘.dp u) x = 𝔘.cl u).card

/-- **Markov's inequality** for the number of tops. -/
theorem top_markov (hw : 0 < w) {σ2 S Λ : ℝ} (hσ : 0 < σ2) (hΛ : 0 < Λ)
    (hS : σ2 * ∑ u ∈ univ.filter 𝔘.top, gs w (𝔘.dp u) ≤ S) :
    (mur l w) {x | Λ / σ2 ≤ 𝔘.cnt x} ≤ ENNReal.ofReal (S / Λ) := by
  -- the count as a sum of indicators
  have h1 : ∀ x, ∑ u ∈ univ.filter 𝔘.top, (cS l w (𝔘.dp u) (𝔘.cl u : ℤ)).indicator (1 : ℝ → ENNReal) x = 𝔘.cnt x := by
    intro x
    have e : (univ.filter fun u => 𝔘.top u ∧ gi l w (𝔘.dp u) x = 𝔘.cl u) =
        (univ.filter 𝔘.top).filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u := (filter_filter _ _ _).symm
    unfold Uses.cnt
    rw [e, card_eq_sum_ones, Nat.cast_sum, sum_filter (fun u => gi l w (𝔘.dp u) x = 𝔘.cl u)]
    refine sum_congr rfl fun u _ => ?_
    by_cases hx : gi l w (𝔘.dp u) x = 𝔘.cl u
    · have hx' : x ∈ cS l w (𝔘.dp u) (𝔘.cl u : ℤ) := hx
      rw [if_pos hx, Set.indicator_of_mem hx', Nat.cast_one, Pi.one_apply]
    · have hx' : x ∉ cS l w (𝔘.dp u) (𝔘.cl u : ℤ) := hx
      rw [if_neg hx, Set.indicator_of_notMem hx']
  have h2 : ∫⁻ x, (𝔘.cnt x : ENNReal) ∂(mur l w) ≤ ENNReal.ofReal (S / σ2) := by
    have e1 : ∫⁻ x, (𝔘.cnt x : ENNReal) ∂(mur l w) =
        ∑ u ∈ univ.filter 𝔘.top, ENNReal.ofReal (gs w (𝔘.dp u)) := by
      rw [lintegral_congr fun x => (h1 x).symm,
        lintegral_finsetSum _ fun u _ => measurable_one.indicator (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ))]
      exact sum_congr rfl fun u _ => by
        rw [lintegral_indicator_one (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ)), use_measure hw u]
    rw [e1, ← ENNReal.ofReal_sum_of_nonneg (f := fun u => gs w (𝔘.dp u)) fun u _ => (gs_pos hw _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hσ, mul_comm]
    exact hS
  have hm : AEMeasurable (fun x => (𝔘.cnt x : ENNReal)) (mur l w) := by
    have e2 : (fun x => (𝔘.cnt x : ENNReal)) = fun x =>
        ∑ u ∈ univ.filter 𝔘.top, (cS l w (𝔘.dp u) (𝔘.cl u : ℤ)).indicator (1 : ℝ → ENNReal) x :=
      funext fun x => (h1 x).symm
    rw [e2]
    exact (Finset.measurable_fun_sum _ fun u _ =>
      measurable_one.indicator (cS_meas l w (𝔘.dp u) (𝔘.cl u : ℤ))).aemeasurable
  have hq : 0 < Λ / σ2 := div_pos hΛ hσ
  have h3 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Λ / σ2))
  have e3 : {x | ENNReal.ofReal (Λ / σ2) ≤ (𝔘.cnt x : ENNReal)} = {x | Λ / σ2 ≤ 𝔘.cnt x} := by
    ext x
    show ENNReal.ofReal (Λ / σ2) ≤ (𝔘.cnt x : ENNReal) ↔ Λ / σ2 ≤ 𝔘.cnt x
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
  rw [e3] at h3
  have hq0 : ENNReal.ofReal (Λ / σ2) ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have h4 : (mur l w) {x | Λ / σ2 ≤ 𝔘.cnt x} ≤ ENNReal.ofReal (S / σ2) / ENNReal.ofReal (Λ / σ2) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3.trans h2
  refine h4.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hq]
  congr 1
  rw [div_div_div_cancel_right₀ hσ.ne']

/-- **Proposition 8.12 (top count).**  `ϑ` runs through the finitely many choices of height, type and amplitude threshold.
Outside a set of relative measure `ε` — in the application, the union of the first stopping cells where a partial count
exceeds its threshold — for every choice the number of pairs (group, representative) used at the point is at most
`C σ_ϑ⁻²`, with `C = #Θ S/(ε |R|)`; here `S` is the bound `16 S₁ + 16 K S₂` of `tops_measure`. -/
theorem prop_8_12 (hw : 0 < w) {Θ : Type*} [Fintype Θ] {ht : Θ → ℕ} {𝒰s : Θ → Type*} [∀ ϑ, Fintype (𝒰s ϑ)]
    (𝔘s : ∀ ϑ, Uses 𝔐g nB (ht ϑ) (𝒰s ϑ)) {σ2 : Θ → ℝ} (hσ : ∀ ϑ, 0 < σ2 ϑ) {S ε : ℝ} (hS0 : 0 < S) (hε : 0 < ε)
    (hΘ : 0 < Fintype.card Θ)
    (hS : ∀ ϑ, σ2 ϑ * ∑ u ∈ univ.filter (𝔘s ϑ).top, gs w ((𝔘s ϑ).dp u) ≤ S) :
    ∃ E : Set ℝ, (mur l w) E ≤ ENNReal.ofReal (ε * w) ∧ ∀ x ∉ E, ∀ ϑ,
      (((univ.filter fun u => gi l w ((𝔘s ϑ).dp u) x = (𝔘s ϑ).cl u).image
        fun u => ((𝔘s ϑ).grp u, (𝔘s ϑ).rep u)).card : ℝ) ≤ Fintype.card Θ * S / (ε * w) / σ2 ϑ := by
  have hcΘ : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hΘ
  have hεw : 0 < ε * w := mul_pos hε hw
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Fintype.card Θ * S / (ε * w) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by
    rw [hΛ]
    exact div_pos (mul_pos hcΘ hS0) hεw
  refine ⟨⋃ ϑ, {x | Λ / σ2 ϑ ≤ (𝔘s ϑ).cnt x}, ?_, fun x hx ϑ => ?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (sum_le_sum fun ϑ _ => top_markov (𝔘 := 𝔘s ϑ) hw (hσ ϑ) hΛ0 (hS ϑ)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine congrArg ENNReal.ofReal ?_
    rw [hΛ, div_div_eq_mul_div, ← mul_div_assoc, div_eq_iff (mul_pos hcΘ hS0).ne']
    ring
  · have h1 : ¬ Λ / σ2 ϑ ≤ (𝔘s ϑ).cnt x := fun h => hx (Set.mem_iUnion.2 ⟨ϑ, h⟩)
    have h2 := rep_count (𝔘 := 𝔘s ϑ) hw x
    have h3 : (((univ.filter fun u => gi l w ((𝔘s ϑ).dp u) x = (𝔘s ϑ).cl u).image
        fun u => ((𝔘s ϑ).grp u, (𝔘s ϑ).rep u)).card : ℝ) ≤ (𝔘s ϑ).cnt x := by exact_mod_cast h2
    rw [← hΛ]
    exact h3.trans (not_le.1 h1).le

/-- **The bound by the label budget** `D_*`: the representatives are modes available on the path. -/
theorem rep_labels {x : ℝ} {NT : ℕ} {A : Finset (𝒢 × Fin d')} (hA : A.card ≤ NT)
    (hrep : ∀ u, gi l w (𝔘.dp u) x = 𝔘.cl u → (𝔘.grp u, 𝔘.rep u) ∈ A) :
    ((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u)).card ≤ NT := by
  refine le_trans (card_le_card fun p hp => ?_) hA
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
  exact hrep u (mem_filter.1 hu).2

/-- **Equation (28)**: the two bounds together, at a point outside the exceptional set. -/
theorem top_count_min {x : ℝ} {NT : ℕ} {A : Finset (𝒢 × Fin d')} (hA : A.card ≤ NT)
    (hrep : ∀ u, gi l w (𝔘.dp u) x = 𝔘.cl u → (𝔘.grp u, 𝔘.rep u) ∈ A) {C σ2 : ℝ}
    (hC : (((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u)).card : ℝ) ≤ C / σ2) :
    (((univ.filter fun u => gi l w (𝔘.dp u) x = 𝔘.cl u).image fun u => (𝔘.grp u, 𝔘.rep u)).card : ℝ) ≤
      min (NT : ℝ) (C / σ2) :=
  le_min (by exact_mod_cast rep_labels (𝔘 := 𝔘) hA hrep) hC

/-- **The amplitude bound**: if the frozen lift and the side subtotal have mean square at most `A` and `A'` on the actual
cell, then every component size there is at most `8 (A + A')` plus the error of Lemma 8.11. -/
theorem amp_bound {𝔐 : MData Sc d' Prim l w} (H : MAna 𝔐 birth φ α nB N W Dc δc)
    (hsm : (2 * Dc / 𝔐.Xi + δc) * (N * W) ≤ 1) {i s : ℕ} (hi : i < nB) (hvs : Sc.vb i ≤ s) (hst : s ≤ Sc.tb i) {x : ℝ}
    (hx : x ∈ Ro l w) (h : ℕ) {β : Fin d' → ℂ} {Bβ : ℝ} (hβ : ∑ m ∈ (𝔐.sy x).list i, ‖β m‖ ≤ Bβ) {Z : LV d' l w}
    (hZ : RR (cS_meas l w s (gi l w s x)) Z = cu hΨ s (gi l w s x) ((𝔐.sy x).list i) β) {m₀ : Fin d'}
    (hm₀ : m₀ ∈ (𝔐.sy x).list i) {e₀ A A' : ℝ} (he₀ : 0 ≤ e₀)
    (hA : ‖RR (cS_meas l w s (gi l w s x)) Z‖ ^ 2 ≤ A * gs w s)
    (hA' : ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x ((𝔐.sy x).list i)) β‖ ^ 2 ≤ A' * gs w s) :
    sigF 𝔐 hΨ Jm δ e₀ i s x β ((𝔐.sy x).F i h m₀) ≤
      8 * (A + A') + (8 * ((2 * Dc / 𝔐.Xi + δc) ^ 2 * (N * W)) + e₀) * Bβ ^ 2 := by
  have hg := gs_pos 𝔐.wpos s
  have h1 := lemma_8_11 (hΨ := hΨ) (Jm := Jm) (δ := δ) H hsm hi hvs hst hx h hβ hZ (m₀ := m₀) he₀
  -- the projection only sees the restriction to the cell
  have h2 : ‖rP hΨ s (gi l w s x) ((𝔐.sy x).F i h m₀) Z‖ ^ 2 / gs w s ≤ A := by
    rw [div_le_iff₀ hg]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hA
    rw [← rP_cut (cS_meas l w s (gi l w s x)) (fun _ _ hy => hy) ((𝔐.sy x).F i h m₀) Z]
    exact rP_le _ _ _ _
  -- one component of the side subtotal
  have h3 : ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x ((𝔐.sy x).F i h m₀)) β‖ ^ 2 / gs w s ≤ 2 * A' := by
    rw [div_le_iff₀ hg]
    have h4 := side_comps (hΨ := hΨ) (Jm := Jm) (δ := δ) H hsm hi hvs hst hx h β
    have h5 : (𝔐.sy x).F i h m₀ ∈ cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i h) ((𝔐.sy x).list i) :=
      mem_cmps.2 ⟨m₀, hm₀, rfl⟩
    have h6 := single_le_sum (f := fun F => ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x F) β‖ ^ 2) (fun _ _ => sq_nonneg _) h5
    have h7 : ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x ((𝔐.sy x).F i h m₀)) β‖ ^ 2 ≤
        ∑ F ∈ cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i h) ((𝔐.sy x).list i),
          ‖cu hΨ s (gi l w s x) (sdM 𝔐 Jm δ i x F) β‖ ^ 2 := h6
    linarith
  linarith

end

end TrilinearHilbert.Manuscript.Modes
