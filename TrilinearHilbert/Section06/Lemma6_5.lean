/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Proposition5_8
import TrilinearHilbert.Section06.Lemma6_2_and_6_4

/-!
# The tag graph and Lemma 6.5

## Contents

1. The ambient tag graph of Section 6.1 (pp. 39-40)
2. Lemma 6.5 (p. 45): Bessel separation of usable endpoint spaces
-/

/-!
# The ambient tag graph of Section 6.1 (pp. 39-40)

This part connects Lemma 6.2 (`TagPath.path_endpoints`) with the distance `PathData.d` used in
Lemmas 6.3 and 6.4.

* `split_scale`: shrinking the interval (`|c| ≤ 1`) keeps the splitting (2), since `V` scales
  by `c` and `Λ` by `c²`.  Hence **edges persist** and the distance is nonincreasing in depth.
* `split_reindex`, `close_symm`: the splitting (2) is symmetric in the two tags.
* `Walk`, `gd`: walks and the graph distance truncated at `K` (the value `K + 1` stands for
  "far"; every use only compares it with `1` or with path lengths `≤ K`).
* `gd_nonneg`, `gd_self`, `gd_symm`, `gd_tri`, `gd_anti`: exactly the fields `d_nonneg`,
  `d_self`, `d_symm`, `d_tri`, `d_anti` required by `Mask.PathData`.
* `endpoints_of_gd`: tags at distance `≤ L` satisfy (2) at height `pathH L ((L+2)·dmax) H`
  (Lemma 6.2 in the form used later).
-/

namespace TrilinearHilbert.Manuscript.TagGraph

open Finset Matrix TagPath Cramer
open scoped Classical

noncomputable section

/-! ### Scaling and symmetry of the splitting -/

section Split

variable {α β : Type*} [Fintype α] [Fintype β]

theorem bf_smul_left (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    bf C (c • x) y = c * bf C x y := by
  unfold bf
  rw [smul_dotProduct, smul_eq_mul]

theorem bf_smul_right (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    bf C x (c • y) = c * bf C x y := by
  unfold bf
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem sk_smul (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    sk C (c • x) (c • y) = c ^ 2 * sk C x y := by
  unfold sk
  rw [bf_smul_left, bf_smul_right, bf_smul_left, bf_smul_right]
  ring

theorem eff_smul (L : ℝ) (C : Matrix α α ℚ) (c : ℝ) (V f : α → ℝ) :
    eff (c ^ 2 * L) C (c • V) (c • f) = c ^ 2 * eff L C V f := by
  unfold eff
  rw [← smul_sub, sk_smul, bf_smul_left, bf_smul_right]
  ring

/-- **Edges persist**: a shorter interval keeps the splitting with the same projection. -/
theorem split_scale {C : Matrix α α ℚ} {V : α → ℝ} {L : ℝ} {H : ℕ} (h : Split C V L H)
    {c : ℝ} (hc : |c| ≤ 1) : Split C (c • V) (c ^ 2 * L) H := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hP : rm P *ᵥ (c • V) = c • (rm P *ᵥ V) := mulVec_smul _ _ _
  have hc2 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  refine ⟨P, h1, h2, h3, h4, h5, fun i => ?_, ?_⟩
  · rw [hP, ← smul_sub]
    show |c * (V - rm P *ᵥ V) i| ≤ _
    rw [abs_mul]
    calc |c| * |(V - rm P *ᵥ V) i| ≤ 1 * (H : ℝ) :=
          mul_le_mul hc (h6 i) (abs_nonneg _) zero_le_one
      _ = (H : ℝ) := one_mul _
  · rw [hP, eff_smul, abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |eff L C V (rm P *ᵥ V)| ≤ 1 * (H : ℝ) :=
          mul_le_mul hc2 h7 (abs_nonneg _) zero_le_one
      _ = (H : ℝ) := one_mul _

theorem rm_submatrix {m n : Type*} (P : Matrix m m ℚ) (σ : n ≃ m) :
    rm (P.submatrix σ σ) = (rm P).submatrix σ σ := by
  ext i j
  rfl

theorem bf_reindex_neg (C : Matrix α α ℚ) (σ : β ≃ α) (x y : α → ℝ) :
    bf (-(C.submatrix σ σ)) (x ∘ σ) (y ∘ σ) = -bf C x y := by
  rw [bf_eq_sum, bf_eq_sum]
  have e : ∀ a b : β, (x ∘ σ) a * (((-(C.submatrix σ σ)) a b : ℚ) * (y ∘ σ) b) =
      -(x (σ a) * ((C (σ a) (σ b) : ℝ) * y (σ b))) := by
    intro a b
    have e1 : (-(C.submatrix σ σ)) a b = -(C (σ a) (σ b)) := rfl
    show x (σ a) * ((((-(C.submatrix σ σ)) a b : ℚ) : ℝ) * y (σ b)) = _
    rw [e1, Rat.cast_neg]
    ring
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b]
  rw [← sum_neg_distrib]
  have e2 : ∀ a : β, ∑ b : β, -(x (σ a) * ((C (σ a) (σ b) : ℝ) * y (σ b))) =
      -∑ b : α, x (σ a) * ((C (σ a) b : ℝ) * y b) := by
    intro a
    rw [sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp σ fun b => x (σ a) * ((C (σ a) b : ℝ) * y b)
  rw [sum_congr rfl fun a _ => e2 a]
  have e3 := Equiv.sum_comp σ fun a => -∑ b : α, x a * ((C a b : ℝ) * y b)
  rw [e3]

theorem sk_reindex_neg (C : Matrix α α ℚ) (σ : β ≃ α) (x y : α → ℝ) :
    sk (-(C.submatrix σ σ)) (x ∘ σ) (y ∘ σ) = -sk C x y := by
  unfold sk
  rw [bf_reindex_neg, bf_reindex_neg]
  ring

/-- Reindexing and negating the curvature keeps the splitting, with `Λ ↦ -Λ`. -/
theorem split_reindex {C : Matrix α α ℚ} {V : α → ℝ} {L : ℝ} {H : ℕ} (h : Split C V L H)
    (σ : β ≃ α) : Split (-(C.submatrix σ σ)) (V ∘ σ) (-L) H := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmv : rm (P.submatrix σ σ) *ᵥ (V ∘ σ) = (rm P *ᵥ V) ∘ σ := by
    rw [rm_submatrix, submatrix_mulVec_equiv]
    have e : (V ∘ σ) ∘ σ.symm = V := by
      funext x
      simp
    rw [e]
  refine ⟨P.submatrix σ σ, ?_, ?_, ?_, fun i j => h4 (σ i) (σ j), fun i j => ?_, fun i => ?_, ?_⟩
  · rw [transpose_submatrix, h1]
  · rw [submatrix_mul_equiv, h2]
  · have e : -(C.submatrix σ σ) - (-(C.submatrix σ σ))ᵀ = -((C - Cᵀ).submatrix σ σ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, submatrix_apply]
      ring
    rw [e, Matrix.mul_neg, Matrix.neg_mul, submatrix_mul_equiv, submatrix_mul_equiv, h3]
    ext i j
    simp
  · have e : (1 - P.submatrix σ σ) i j = (1 - P) (σ i) (σ j) := by
      simp [Matrix.sub_apply, Matrix.one_apply, σ.injective.eq_iff]
    rw [e]
    exact h5 (σ i) (σ j)
  · rw [hmv]
    exact h6 (σ i)
  · rw [hmv]
    have e : V ∘ σ - (rm P *ᵥ V) ∘ σ = (V - rm P *ᵥ V) ∘ σ := rfl
    unfold eff
    rw [e, bf_reindex_neg, sk_reindex_neg]
    have e2 : -L + 1 / 2 * -bf C V V + 1 / 2 * -sk C (rm P *ᵥ V) (V - rm P *ᵥ V) =
        -eff L C V (rm P *ᵥ V) := by
      unfold eff
      ring
    rw [e2, abs_neg]
    exact h7

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- **The splitting (2) is symmetric in the two tags.** -/
theorem close_symm {r : ℝ} {v : Tag κ} {w : Tag κ'} {H : ℕ} (h : Close r v w H) :
    Close r w v H := by
  have h1 := split_reindex h (Equiv.sumComm κ' κ)
  have eC : Matrix.fromBlocks w.C 0 0 (-v.C) =
      -((Matrix.fromBlocks v.C 0 0 (-w.C)).submatrix (Equiv.sumComm κ' κ) (Equiv.sumComm κ' κ)) := by
    ext (a | a) (b | b)
    · show w.C a b = -(-(w.C a b))
      rw [neg_neg]
    · show (0 : ℚ) = -0
      rw [neg_zero]
    · show (0 : ℚ) = -0
      rw [neg_zero]
    · rfl
  have eV : Sum.elim (r • w.θ) (r • v.θ) = Sum.elim (r • v.θ) (r • w.θ) ∘ Equiv.sumComm κ' κ := by
    funext x
    rcases x with a | a <;> rfl
  have eL : r ^ 2 * (w.lam - v.lam) = -(r ^ 2 * (v.lam - w.lam)) := by ring
  unfold Close
  rw [eC, eV, eL]
  exact h1

/-- **Edges persist** under shrinking of the interval. -/
theorem close_scale {r : ℝ} {v : Tag κ} {w : Tag κ'} {H : ℕ} (h : Close r v w H) {c : ℝ}
    (hc : |c| ≤ 1) : Close (c * r) v w H := by
  have h1 := split_scale h hc
  have eV : Sum.elim ((c * r) • v.θ) ((c * r) • w.θ) = c • Sum.elim (r • v.θ) (r • w.θ) := by
    funext x
    rcases x with a | a
    · show (c * r) * v.θ a = c * (r * v.θ a)
      ring
    · show (c * r) * w.θ a = c * (r * w.θ a)
      ring
  have eL : (c * r) ^ 2 * (v.lam - w.lam) = c ^ 2 * (r ^ 2 * (v.lam - w.lam)) := by ring
  unfold Close
  rw [eV, eL]
  exact h1

end Split

/-! ### Walks and the truncated graph distance -/

section Walks

variable {τ : Type*}

/-- Walks of exact length `n`. -/
inductive Walk (R : τ → τ → Prop) : ℕ → τ → τ → Prop
  | nil (a : τ) : Walk R 0 a a
  | cons {n : ℕ} {a b c : τ} : R a b → Walk R n b c → Walk R (n + 1) a c

variable {R R' : τ → τ → Prop}

theorem Walk.append {n m : ℕ} {a b c : τ} (h : Walk R n a b) (h' : Walk R m b c) :
    Walk R (n + m) a c := by
  induction h with
  | nil a => rwa [Nat.zero_add]
  | @cons n a b' c' hab _ ih =>
    have h2 := Walk.cons hab (ih h')
    rwa [Nat.add_right_comm] at h2

theorem Walk.reverse (hR : ∀ a b, R a b → R b a) {n : ℕ} {a b : τ} (h : Walk R n a b) :
    Walk R n b a := by
  induction h with
  | nil a => exact Walk.nil a
  | @cons n a b' c' hab _ ih =>
    exact ih.append (Walk.cons (hR _ _ hab) (Walk.nil a))

theorem Walk.mono (hR : ∀ a b, R a b → R' a b) {n : ℕ} {a b : τ} (h : Walk R n a b) :
    Walk R' n a b := by
  induction h with
  | nil a => exact Walk.nil a
  | cons hab _ ih => exact Walk.cons (hR _ _ hab) ih

/-- A walk as a sequence of vertices. -/
theorem Walk.seq {n : ℕ} {a b : τ} (h : Walk R n a b) :
    ∃ T : ℕ → τ, T 0 = a ∧ T n = b ∧ ∀ e < n, R (T e) (T (e + 1)) := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun e he => absurd he (Nat.not_lt_zero e)⟩
  | @cons n a b' c' hab _ ih =>
    obtain ⟨T, h0, hn, hT⟩ := ih
    refine ⟨fun i => if i = 0 then a else T (i - 1), if_pos rfl, ?_, fun e he => ?_⟩
    · show (if n + 1 = 0 then a else T (n + 1 - 1)) = c'
      rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      exact hn
    · rcases e with _ | e
      · show R (if 0 = 0 then a else T (0 - 1)) (if 0 + 1 = 0 then a else T (0 + 1 - 1))
        rw [if_pos rfl, if_neg (Nat.succ_ne_zero 0), Nat.add_sub_cancel, h0]
        exact hab
      · show R (if e + 1 = 0 then a else T (e + 1 - 1))
          (if e + 1 + 1 = 0 then a else T (e + 1 + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero e), if_neg (Nat.succ_ne_zero (e + 1)), Nat.add_sub_cancel,
          Nat.add_sub_cancel]
        exact hT e (by omega)

/-- The graph distance, truncated: `K + 1` means "farther than `K`". -/
def gd (R : τ → τ → Prop) (K : ℕ) (a b : τ) : ℝ :=
  if h : ∃ n, n ≤ K ∧ Walk R n a b then (Nat.find h : ℝ) else ((K + 1 : ℕ) : ℝ)

variable (K : ℕ)

theorem gd_nonneg (a b : τ) : 0 ≤ gd R K a b := by
  unfold gd
  split_ifs <;> exact Nat.cast_nonneg _

theorem gd_le_top (a b : τ) : gd R K a b ≤ ((K + 1 : ℕ) : ℝ) := by
  unfold gd
  split_ifs with h
  · have h1 := (Nat.find_spec h).1
    exact_mod_cast (h1.trans (Nat.le_succ K))
  · exact le_rfl

theorem gd_le_of_walk {n : ℕ} {a b : τ} (hn : n ≤ K) (h : Walk R n a b) : gd R K a b ≤ n := by
  have hex : ∃ n, n ≤ K ∧ Walk R n a b := ⟨n, hn, h⟩
  unfold gd
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hn, h⟩

/-- A distance at most `K` comes from a walk of that length. -/
theorem walk_of_gd_le {a b : τ} {L : ℕ} (hL : L ≤ K) (h : gd R K a b ≤ L) :
    ∃ n, n ≤ L ∧ Walk R n a b := by
  unfold gd at h
  split_ifs at h with hex
  · refine ⟨Nat.find hex, by exact_mod_cast h, (Nat.find_spec hex).2⟩
  · have h1 : (K + 1 : ℕ) ≤ L := by exact_mod_cast h
    omega

theorem gd_self (a : τ) : gd R K a a = 0 :=
  le_antisymm (by
    have h := gd_le_of_walk K (Nat.zero_le K) (Walk.nil (R := R) a)
    rwa [Nat.cast_zero] at h) (gd_nonneg K a a)

theorem gd_symm (hR : ∀ a b, R a b → R b a) (a b : τ) : gd R K a b = gd R K b a := by
  have key : ∀ a b : τ, gd R K a b ≤ gd R K b a := by
    intro a b
    by_cases hex : ∃ n, n ≤ K ∧ Walk R n b a
    · have h1 := gd_le_of_walk K (Nat.find_spec hex).1 ((Nat.find_spec hex).2.reverse hR)
      have h2 : gd R K b a = (Nat.find hex : ℝ) := by
        unfold gd
        rw [dif_pos hex]
      rw [h2]
      exact h1
    · have h2 : gd R K b a = ((K + 1 : ℕ) : ℝ) := by
        unfold gd
        rw [dif_neg hex]
      rw [h2]
      exact gd_le_top K a b
  exact le_antisymm (key a b) (key b a)

theorem gd_tri (a b c : τ) : gd R K a c ≤ gd R K a b + gd R K b c := by
  have hnn1 := gd_nonneg (R := R) K a b
  have hnn2 := gd_nonneg (R := R) K b c
  have htop := gd_le_top (R := R) K a c
  by_cases h1 : ∃ n, n ≤ K ∧ Walk R n a b
  · by_cases h2 : ∃ n, n ≤ K ∧ Walk R n b c
    · have e1 : gd R K a b = (Nat.find h1 : ℝ) := by unfold gd; rw [dif_pos h1]
      have e2 : gd R K b c = (Nat.find h2 : ℝ) := by unfold gd; rw [dif_pos h2]
      rw [e1, e2]
      by_cases h3 : Nat.find h1 + Nat.find h2 ≤ K
      · have h4 := gd_le_of_walk K h3 ((Nat.find_spec h1).2.append (Nat.find_spec h2).2)
        rw [Nat.cast_add] at h4
        exact h4
      · have h5 : ((K + 1 : ℕ) : ℝ) ≤ (Nat.find h1 : ℝ) + (Nat.find h2 : ℝ) := by
          have h6 : K + 1 ≤ Nat.find h1 + Nat.find h2 := by omega
          exact_mod_cast h6
        linarith
    · have e2 : gd R K b c = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg h2]
      rw [e2]
      linarith
  · have e1 : gd R K a b = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg h1]
    rw [e1]
    linarith

/-- More edges, smaller distances. -/
theorem gd_anti (hR : ∀ a b, R a b → R' a b) (a b : τ) : gd R' K a b ≤ gd R K a b := by
  by_cases hex : ∃ n, n ≤ K ∧ Walk R n a b
  · have e : gd R K a b = (Nat.find hex : ℝ) := by unfold gd; rw [dif_pos hex]
    rw [e]
    exact gd_le_of_walk K (Nat.find_spec hex).1 ((Nat.find_spec hex).2.mono hR)
  · have e : gd R K a b = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg hex]
    rw [e]
    exact gd_le_top K a b

end Walks

/-! ### The ambient graph of curvature tags -/

/-- Ambient tags of all dimensions. -/
abbrev TagT := Σ m : ℕ, Tag (Fin m)

/-- The fixed basic bounds: dimension at most `dmax`, curvature entries at most `H`. -/
def Basic (dmax H : ℕ) (a : TagT) : Prop := a.1 ≤ dmax ∧ ∀ i j, |((a.2.C i j : ℚ) : ℝ)| ≤ H

/-- An edge at interval length `r`: both tags basic, difference data satisfying (2) at `H`. -/
def Edge (r : ℝ) (dmax H : ℕ) (a b : TagT) : Prop :=
  Basic dmax H a ∧ Basic dmax H b ∧ Close r a.2 b.2 H

theorem edge_symm {r : ℝ} {dmax H : ℕ} (a b : TagT) (h : Edge r dmax H a b) :
    Edge r dmax H b a :=
  ⟨h.2.1, h.1, close_symm h.2.2⟩

theorem edge_scale {r c : ℝ} (hc : |c| ≤ 1) {dmax H : ℕ} (a b : TagT) (h : Edge r dmax H a b) :
    Edge (c * r) dmax H a b :=
  ⟨h.1, h.2.1, close_scale h.2.2 hc⟩

/-- The distance `d_s` at absolute depth `s`, interval length `len s`, truncated at `K`. -/
def dist (len : ℤ → ℝ) (dmax H K : ℕ) (s : ℤ) (a b : TagT) : ℝ :=
  gd (Edge (len s) dmax H) K a b

/-- **The distance satisfies every axiom used by Lemmas 6.3 and 6.4.**  The interval lengths
shrink with depth (`len t = c · len s` with `|c| ≤ 1` for `s ≤ t`). -/
theorem dist_axioms (len : ℤ → ℝ) (hlen : ∀ s t, s ≤ t → ∃ c : ℝ, |c| ≤ 1 ∧ len t = c * len s)
    (dmax H K : ℕ) :
    (∀ s a b, 0 ≤ dist len dmax H K s a b) ∧ (∀ s a, dist len dmax H K s a a = 0) ∧
      (∀ s a b, dist len dmax H K s a b = dist len dmax H K s b a) ∧
      (∀ s a b c, dist len dmax H K s a c ≤ dist len dmax H K s a b + dist len dmax H K s b c) ∧
      (∀ s t a b, s ≤ t → dist len dmax H K t a b ≤ dist len dmax H K s a b) := by
  refine ⟨fun s a b => gd_nonneg K a b, fun s a => gd_self K a,
    fun s a b => gd_symm K edge_symm a b, fun s a b c => gd_tri K a b c, fun s t a b hst => ?_⟩
  obtain ⟨c, hc, he⟩ := hlen s t hst
  unfold dist
  rw [he]
  exact gd_anti K (edge_scale hc) a b

/-- `pathH` is monotone in the length. -/
theorem pathH_mono {L L' : ℕ} (h : L ≤ L') (N H : ℕ) : pathH L N H ≤ pathH L' N H := by
  show L * _ + _ + _ + _ ≤ L' * _ + _ + _ + _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ h) _) _) _

/-- **Lemma 6.2, in the form used in Section 6.**  Two basic tags at distance at most
`L ≤ K` at depth `s` satisfy (2), in their own endpoint coordinates, at height
`pathH L ((L + 2) dmax) H`.  Its logarithm is polynomial by `TagPath.log_pathH`. -/
theorem endpoints_of_dist (len : ℤ → ℝ) {dmax H K L : ℕ} (hH : 1 ≤ H) (hL : L ≤ K) (s : ℤ)
    {a b : TagT} (ha : Basic dmax H a)
    (h : dist len dmax H K s a b ≤ L) :
    Close (len s) a.2 b.2 (pathH L ((L + 2) * dmax) H) := by
  obtain ⟨n, hnL, hw⟩ := walk_of_gd_le K hL h
  obtain ⟨T, h0, hn, hT⟩ := hw.seq
  -- every tag on the walk is basic
  have hbasic : ∀ i ≤ n, Basic dmax H (T i) := by
    intro i hi
    rcases i with _ | i
    · rw [h0]
      exact ha
    · exact (hT i (by omega)).2.1
  have hN : Fintype.card (J (fun i => Fin (T i).1) n) ≤ (L + 2) * dmax := by
    rw [Fintype.card_sigma]
    calc ∑ i : Fin (n + 1), Fintype.card (Fin (T i).1)
        ≤ ∑ _i : Fin (n + 1), dmax := sum_le_sum fun i _ => by
          rw [Fintype.card_fin]
          exact (hbasic i (Nat.lt_succ_iff.mp i.isLt)).1
      _ = (n + 1) * dmax := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (L + 2) * dmax := Nat.mul_le_mul_right _ (by omega)
  have hN' : Fintype.card (Fin (T 0).1 ⊕ Fin (T n).1) ≤ (L + 2) * dmax := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 := (hbasic 0 (Nat.zero_le n)).1
    have h2 := (hbasic n le_rfl).1
    calc (T 0).1 + (T n).1 ≤ 2 * dmax := by omega
      _ ≤ (L + 2) * dmax := Nat.mul_le_mul_right _ (by omega)
  have hc := path_endpoints (κ := fun i => Fin (T i).1) (fun i => (T i).2) (len s) n
    ((L + 2) * dmax) H hH hN hN' (fun i hi => (hbasic i hi).2) (fun e he => (hT e he).2.2)
  have hc' : Close (len s) (T 0).2 (T n).2 (pathH L ((L + 2) * dmax) H) := by
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := hc
    have hmono := pathH_mono hnL ((L + 2) * dmax) H
    refine ⟨P, h1, h2, h3, fun i j => (h4 i j).mono hmono, fun i j => (h5 i j).mono hmono,
      fun i => (h6 i).trans ?_, h7.trans ?_⟩ <;> exact_mod_cast hmono
  rw [← h0, ← hn]
  exact hc'

end

end TrilinearHilbert.Manuscript.TagGraph

/-!
# Lemma 6.5 (p. 45): Bessel separation of usable endpoint spaces

`Z_G` is a finite sum of pure columns with constant coefficients on whole endpoint cells.  Different terms may use
arbitrary endpoint times, and a label may be used repeatedly.  The statement is for the vector functions with
physical coordinate `∑_v a_{v,G} φ_v` and private coordinates `√ε_v a_{v,G}`.

* `BM` — bounded measurable functions;
* `avf` — the scalar coefficient function `a_{v,G} = ∑_I a_{v,G,I} 1_I` of a label;
* `cell_const` — "the whole product is measurable on the grid at depth `s*`";
* `root_cells` — an integral over the root as a sum over the cells of one depth;
* `cross` — the cross term of two labels in distinct groups;
* **`lemma_6_5`** — `‖∑_G Z_G‖² ≤ 2 ∑_G ‖Z_G‖²`.

The separation of tags enters through `Sep s v w` ("`d_s(v, w) > 1`").  Its hypotheses are: it is an initial
condition in the depth; equal labels are never separated; the conclusion of Lemma 6.1 on every cell of a
separating depth; and the conclusion of Lemma 6.4 (3) for overlapping endpoint cells.  The constant does not
depend on the number of endpoint times.
-/

namespace TrilinearHilbert.Manuscript.Endpoint

open MeasureTheory
open LocalFit (CC ca cr cr_pos cc_disj ColB)
open MeanZero (cc_suffix Ro exists_desc)
open scoped ComplexConjugate Classical

noncomputable section

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BM {E : Type*} [Norm E] [MeasurableSpace E] (f : ℝ → E) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C

theorem BM.mul {f g : ℝ → ℂ} (hf : BM f) (hg : BM g) : BM fun y => f y * g y := by
  obtain ⟨mf, C, hC⟩ := hf
  obtain ⟨mg, C', hC'⟩ := hg
  refine ⟨mf.mul mg, C * C', fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC y) (hC' y) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

theorem BM.conj {f : ℝ → ℂ} (hf : BM f) : BM fun y => conj (f y) := by
  obtain ⟨mf, C, hC⟩ := hf
  refine ⟨Complex.continuous_conj.measurable.comp mf, C, fun y => ?_⟩
  rw [RCLike.norm_conj]
  exact hC y

theorem BM.csum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i, BM (f i)) : BM fun y => ∑ i ∈ s, f i y := by
  choose C hC using fun i => (hf i).2
  exact ⟨Finset.measurable_fun_sum s fun i _ => (hf i).1, ∑ i ∈ s, C i, fun y =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i y)⟩

theorem BM.rsum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, BM (f i)) : BM fun y => ∑ i ∈ s, f i y := by
  choose C hC using fun i => (hf i).2
  exact ⟨Finset.measurable_fun_sum s fun i _ => (hf i).1, ∑ i ∈ s, C i, fun y =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i y)⟩

theorem BM.norm {f : ℝ → ℂ} (hf : BM f) : BM fun y => ‖f y‖ := by
  obtain ⟨mf, C, hC⟩ := hf
  exact ⟨mf.norm, C, fun y => by rw [norm_norm]; exact hC y⟩

theorem BM.rmul {f g : ℝ → ℝ} (hf : BM f) (hg : BM g) : BM fun y => f y * g y := by
  obtain ⟨mf, C, hC⟩ := hf
  obtain ⟨mg, C', hC'⟩ := hg
  refine ⟨mf.mul mg, C * C', fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC y) (hC' y) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

theorem BM.nsq {f : ℝ → ℂ} (hf : BM f) : BM fun y => ‖f y‖ ^ 2 := by
  have e : (fun y => ‖f y‖ ^ 2) = fun y => ‖f y‖ * ‖f y‖ := funext fun y => sq _
  rw [e]
  exact hf.norm.rmul hf.norm

theorem BM.cst (c : ℝ) : BM fun _ : ℝ => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem bm_col {φ : ℝ → ℂ} {B : ℝ} (h : φ ∈ ColB B) : BM φ := ⟨h.1, B, h.2⟩

section Int

variable {a r : ℝ}

theorem BM.cint {f : ℝ → ℂ} (hf : BM f) : IntegrableOn f (Ro a r) volume := by
  obtain ⟨mf, C, hC⟩ := hf
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ro a r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  exact memLp_one_iff_integrable.1 (MemLp.of_bound mf.aestronglyMeasurable C (ae_of_all _ hC))

theorem BM.rint {f : ℝ → ℝ} (hf : BM f) : IntegrableOn f (Ro a r) volume := by
  obtain ⟨mf, C, hC⟩ := hf
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ro a r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  exact memLp_one_iff_integrable.1 (MemLp.of_bound mf.aestronglyMeasurable C (ae_of_all _ hC))

end Int

/-! ### Coefficient functions -/

/-- The coefficient function `∑_I α_I 1_I` of one label. -/
def avf (a r : ℝ) (E : Finset (List Bool)) (α : List Bool → ℂ) (y : ℝ) : ℂ :=
  ∑ I ∈ E, if y ∈ CC a r I then α I else 0

section Coef

variable {a r : ℝ} {E : Finset (List Bool)} {α β : List Bool → ℂ}

theorem avf_bm : BM (avf a r E α) := by
  refine BM.csum E (f := fun I y => if y ∈ CC a r I then α I else 0) fun I => ⟨?_, ‖α I‖, fun y => ?_⟩
  · have h : MeasurableSet (CC a r I) := measurableSet_Ico
    exact Measurable.ite h measurable_const measurable_const
  · show ‖if y ∈ CC a r I then α I else 0‖ ≤ ‖α I‖
    by_cases h : y ∈ CC a r I
    · rw [if_pos h]
    · rw [if_neg h, norm_zero]
      exact norm_nonneg _

theorem avf_prod (y : ℝ) : avf a r E α y * conj (avf a r E β y) =
    ∑ I ∈ E, ∑ J ∈ E, (if y ∈ CC a r I then α I else 0) * conj (if y ∈ CC a r J then β J else 0) := by
  unfold avf
  rw [map_sum, Finset.sum_mul_sum]

/-- Two cells with a common point are comparable. -/
theorem comparable (hr : 0 < r) {I J : List Bool} {y : ℝ} (hI : y ∈ CC a r I) (hJ : y ∈ CC a r J) :
    I <:+ J ∨ J <:+ I := by
  rcases le_total I.length J.length with h | h
  · exact Or.inl (Bands.suffix_of_mem hr hI hJ h)
  · exact Or.inr (Bands.suffix_of_mem hr hJ hI h)

/-- **On a cell of depth `s` the product is constant**, if overlapping terms have depth at most `s`. -/
theorem cell_const (hr : 0 < r) {s : ℕ}
    (hs : ∀ I ∈ E, ∀ J ∈ E, α I ≠ 0 → β J ≠ 0 → (I <:+ J ∨ J <:+ I) → max I.length J.length ≤ s)
    {u : List Bool} (hu : u.length = s) {y : ℝ} (hy : y ∈ CC a r u) :
    avf a r E α y * conj (avf a r E β y) =
      (∑ I ∈ E, if I <:+ u then α I else 0) * conj (∑ J ∈ E, if J <:+ u then β J else 0) := by
  rw [avf_prod, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => ?_
  by_cases hα : α I = 0
  · rw [hα, ite_self, ite_self, zero_mul, zero_mul]
  by_cases hβ : β J = 0
  · rw [hβ, ite_self, ite_self, map_zero, mul_zero, mul_zero]
  by_cases h1 : y ∈ CC a r I
  · by_cases h2 : y ∈ CC a r J
    · have h3 := hs I hI J hJ hα hβ (comparable hr h1 h2)
      have h4 : I <:+ u := Bands.suffix_of_mem hr h1 hy (by rw [hu]; exact (le_max_left _ _).trans h3)
      have h5 : J <:+ u := Bands.suffix_of_mem hr h2 hy (by rw [hu]; exact (le_max_right _ _).trans h3)
      rw [if_pos h1, if_pos h2, if_pos h4, if_pos h5]
    · have h5 : ¬ J <:+ u := fun h => h2 (cc_suffix hr h hy)
      rw [if_neg h2, if_neg h5, map_zero, mul_zero, mul_zero]
  · have h4 : ¬ I <:+ u := fun h => h1 (cc_suffix hr h hy)
    rw [if_neg h1, if_neg h4, zero_mul, zero_mul]

/-- Without overlapping terms the product vanishes. -/
theorem prod_zero (hr : 0 < r) (h : ∀ I ∈ E, ∀ J ∈ E, α I ≠ 0 → β J ≠ 0 → ¬ (I <:+ J ∨ J <:+ I)) (y : ℝ) :
    avf a r E α y * conj (avf a r E β y) = 0 := by
  rw [avf_prod]
  refine Finset.sum_eq_zero fun I hI => Finset.sum_eq_zero fun J hJ => ?_
  by_cases hα : α I = 0
  · rw [hα, ite_self, zero_mul]
  by_cases hβ : β J = 0
  · rw [hβ, ite_self, map_zero, mul_zero]
  by_cases h1 : y ∈ CC a r I
  · by_cases h2 : y ∈ CC a r J
    · exact absurd (comparable hr h1 h2) (h I hI J hJ hα hβ)
    · rw [if_neg h2, map_zero, mul_zero]
  · rw [if_neg h1, zero_mul]

end Coef

/-! ### Cells of one depth -/

section Cells

variable {a r : ℝ}

theorem root_union (hr : 0 < r) (s : ℕ) : Ro a r = ⋃ u ∈ TreeFit.lev s, CC a r u := by
  have h0 : CC a r [] = Ro a r := MeanZero.cc_root a r
  ext y
  constructor
  · intro hy
    rw [← h0] at hy
    obtain ⟨u, hu, h⟩ := exists_desc hr hy s
    rw [List.append_nil] at h
    exact Set.mem_iUnion₂.2 ⟨u, hu, h⟩
  · intro hy
    obtain ⟨u, _, h⟩ := Set.mem_iUnion₂.1 hy
    exact MeanZero.cc_sub_root hr u h

/-- **An integral over the root by cells.** -/
theorem root_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hr : 0 < r) (s : ℕ) {f : ℝ → F}
    (hf : IntegrableOn f (Ro a r) volume) :
    ∫ y in Ro a r, f y = ∑ u ∈ TreeFit.lev s, ∫ y in CC a r u, f y := by
  have h : ∫ y in ⋃ u ∈ TreeFit.lev s, CC a r u, f y = ∑ u ∈ TreeFit.lev s, ∫ y in CC a r u, f y :=
    integral_biUnion_finset (μ := (volume : Measure ℝ)) (f := f) (TreeFit.lev s) (s := fun u => CC a r u)
    (fun _ _ => measurableSet_Ico) (fun u hu v hv huv => by
      refine Set.disjoint_left.2 fun y h1 h2 => huv ?_
      refine cc_disj (a := a) hr [] ((TreeFit.mem_lev.1 hu).trans (TreeFit.mem_lev.1 hv).symm) (x := y) ?_ ?_
      · rw [List.append_nil]
        exact h1
      · rw [List.append_nil]
        exact h2) fun u _ => hf.mono_set (MeanZero.cc_sub_root hr u)
  rw [← h, ← root_union hr s]

end Cells

/-! ### The cross term of two labels -/

/-- **The cross term.** -/
theorem cross {a r : ℝ} (hr : 0 < r) {E : Finset (List Bool)} {α β : List Bool → ℂ} {φ ψ : ℝ → ℂ} {B τ : ℝ}
    (hφ : φ ∈ ColB B) (hψ : ψ ∈ ColB B) (hτ : 0 ≤ τ) {S : ℕ → Prop}
    (hin : ∀ u : List Bool, S u.length → ‖∫ y in CC a r u, φ y * conj (ψ y)‖ ≤ τ * cr r u)
    (hsep : ∀ I ∈ E, ∀ J ∈ E, α I ≠ 0 → β J ≠ 0 → (I <:+ J ∨ J <:+ I) → S (max I.length J.length)) :
    ‖∫ y in Ro a r, (avf a r E α y * φ y) * conj (avf a r E β y * ψ y)‖ ≤
      τ * ∫ y in Ro a r, ‖avf a r E α y‖ * ‖avf a r E β y‖ := by
  have bα : BM (avf a r E α) := avf_bm
  have bβ : BM (avf a r E β) := avf_bm
  have hnn : 0 ≤ ∫ y in Ro a r, ‖avf a r E α y‖ * ‖avf a r E β y‖ :=
    integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hre : ∀ y, (avf a r E α y * φ y) * conj (avf a r E β y * ψ y) =
      (avf a r E α y * conj (avf a r E β y)) * (φ y * conj (ψ y)) := by
    intro y
    rw [map_mul]
    ring
  obtain ⟨m, hm⟩ : ∃ m, m = E.sup List.length := ⟨_, rfl⟩
  have hmax : ∀ I ∈ E, ∀ J ∈ E, max I.length J.length ≤ m := by
    intro I hI J hJ
    rw [hm]
    exact max_le (Finset.le_sup (f := List.length) hI) (Finset.le_sup (f := List.length) hJ)
  by_cases hex : ∃ s, s ≤ m ∧ S s
  swap
  · -- no overlaps
    have h0 : ∀ y, avf a r E α y * conj (avf a r E β y) = 0 := prod_zero hr fun I hI J hJ h1 h2 h3 =>
      hex ⟨_, hmax I hI J hJ, hsep I hI J hJ h1 h2 h3⟩
    have e : (fun y => (avf a r E α y * φ y) * conj (avf a r E β y * ψ y)) = fun _ => 0 := by
      funext y
      rw [hre, h0, zero_mul]
    rw [e, integral_zero, norm_zero]
    exact mul_nonneg hτ hnn
  -- the last separating depth
  obtain ⟨s₁, hs₁, hS₁⟩ := hex
  obtain ⟨s, hsd⟩ : ∃ s, s = Nat.findGreatest S m := ⟨_, rfl⟩
  have hSs : S s := by
    rw [hsd]
    exact Nat.findGreatest_spec hs₁ hS₁
  have hle : ∀ I ∈ E, ∀ J ∈ E, α I ≠ 0 → β J ≠ 0 → (I <:+ J ∨ J <:+ I) → max I.length J.length ≤ s := by
    intro I hI J hJ h1 h2 h3
    rw [hsd]
    exact Nat.le_findGreatest (hmax I hI J hJ) (hsep I hI J hJ h1 h2 h3)
  have i1 : IntegrableOn (fun y => (avf a r E α y * φ y) * conj (avf a r E β y * ψ y)) (Ro a r) volume :=
    ((bα.mul (bm_col hφ)).mul (bβ.mul (bm_col hψ)).conj).cint
  have i2 : IntegrableOn (fun y => ‖avf a r E α y‖ * ‖avf a r E β y‖) (Ro a r) volume :=
    (bα.norm.rmul bβ.norm).rint
  rw [root_cells hr s i1, root_cells hr s i2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  have hul := TreeFit.mem_lev.1 hu
  obtain ⟨z, hz⟩ : ∃ z, z = (∑ I ∈ E, if I <:+ u then α I else 0) * conj (∑ J ∈ E, if J <:+ u then β J else 0) :=
    ⟨_, rfl⟩
  have hc : ∀ y ∈ CC a r u, avf a r E α y * conj (avf a r E β y) = z := fun y hy => by
    rw [hz]
    exact cell_const hr hle hul hy
  have e1 : ∫ y in CC a r u, (avf a r E α y * φ y) * conj (avf a r E β y * ψ y) =
      z * ∫ y in CC a r u, φ y * conj (ψ y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
    show (avf a r E α y * φ y) * conj (avf a r E β y * ψ y) = z * (φ y * conj (ψ y))
    rw [hre, hc y hy]
  have e2 : ∫ y in CC a r u, ‖avf a r E α y‖ * ‖avf a r E β y‖ = ‖z‖ * cr r u := by
    have h1 : ∫ y in CC a r u, ‖avf a r E α y‖ * ‖avf a r E β y‖ = ∫ _y in CC a r u, ‖z‖ := by
      refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      show ‖avf a r E α y‖ * ‖avf a r E β y‖ = ‖z‖
      rw [← hc y hy, norm_mul, RCLike.norm_conj]
    rw [h1, setIntegral_const, smul_eq_mul]
    show volume.real (Set.Ico (ca a r u) (ca a r u + cr r u)) * ‖z‖ = _
    rw [Real.volume_real_Ico_of_le (by linarith [cr_pos hr u]), add_sub_cancel_left, mul_comm]
  rw [e1, e2, norm_mul]
  calc ‖z‖ * ‖∫ y in CC a r u, φ y * conj (ψ y)‖ ≤ ‖z‖ * (τ * cr r u) :=
        mul_le_mul_of_nonneg_left (hin u (by rw [hul]; exact hSs)) (norm_nonneg _)
    _ = τ * (‖z‖ * cr r u) := by ring

/-! ### The square of a sum -/

theorem sq_expand {𝒢 : Type*} [Fintype 𝒢] (x : 𝒢 → ℂ) : ‖∑ G, x G‖ ^ 2 =
    ∑ G, ‖x G‖ ^ 2 + (∑ G, ∑ G', if G = G' then 0 else x G * conj (x G')).re := by
  have h1 : ((‖∑ G, x G‖ ^ 2 : ℝ) : ℂ) = ∑ G, ∑ G', x G * conj (x G') := by
    rw [← Finset.sum_mul_sum, ← map_sum (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ∀ G, ∑ G', x G * conj (x G') = ((‖x G‖ ^ 2 : ℝ) : ℂ) +
      ∑ G', if G = G' then 0 else x G * conj (x G') := by
    intro G
    have h3 : ((‖x G‖ ^ 2 : ℝ) : ℂ) = ∑ G', if G = G' then x G * conj (x G') else 0 := by
      rw [Finset.sum_ite_eq Finset.univ G fun G' => x G * conj (x G'), if_pos (Finset.mem_univ G),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G' _ => ?_
    by_cases h : G = G'
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  rw [Finset.sum_congr rfl fun G _ => h2 G, Finset.sum_add_distrib, ← Complex.ofReal_sum] at h1
  have h4 := congrArg Complex.re h1
  rwa [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at h4

/-! ### The lemma -/

section Main

variable {𝒢 𝒱 : Type*} [Fintype 𝒢] [Fintype 𝒱] {a r : ℝ}

/-- The physical coordinate of `Z_G`. -/
def zph (a r : ℝ) (E : Finset (List Bool)) (φ : 𝒱 → ℝ → ℂ) (α : 𝒢 → 𝒱 → List Bool → ℂ) (G : 𝒢) (y : ℝ) : ℂ :=
  ∑ v, avf a r E (α G v) y * φ v y

/-- **Lemma 6.5 (Bessel separation of usable endpoint spaces).**  `ε v` are the private weights and `1/W` a lower
bound for them; at most `D` pairs (group, label) are used at a point; `τ` is the mismatch accuracy. -/
theorem lemma_6_5 (hr : 0 < r) (E : Finset (List Bool)) {φ : 𝒱 → ℝ → ℂ} {B : ℝ} (hφ : ∀ v, φ v ∈ ColB B)
    {ε : 𝒱 → ℝ} {W τ D : ℝ} (hW : 0 ≤ W) (hε : ∀ v, 1 ≤ W * ε v) (hτ : 0 ≤ τ) (hsmall : τ * D * W ≤ 1)
    {Sep : ℕ → 𝒱 → 𝒱 → Prop} (irr : ∀ s v, ¬ Sep s v v)
    (hin : ∀ v w (u : List Bool), Sep u.length v w → ‖∫ y in CC a r u, φ v y * conj (φ w y)‖ ≤ τ * cr r u)
    (α : 𝒢 → 𝒱 → List Bool → ℂ)
    (hsep : ∀ G G', G ≠ G' → ∀ v w, ∀ I ∈ E, ∀ J ∈ E, α G v I ≠ 0 → α G' w J ≠ 0 → (I <:+ J ∨ J <:+ I) →
      Sep (max I.length J.length) v w)
    (hD : ∀ y ∈ Ro a r, ((Finset.univ.filter fun p : 𝒢 × 𝒱 => avf a r E (α p.1 p.2) y ≠ 0).card : ℝ) ≤ D) :
    ∫ y in Ro a r, (‖∑ G, zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖∑ G, avf a r E (α G v) y‖ ^ 2) ≤
      2 * ∑ G, ∫ y in Ro a r, (‖zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2) := by
  have hε0 : ∀ v, 0 ≤ ε v := by
    intro v
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hW (not_le.1 h).le
    linarith [hε v]
  have bA : ∀ G v, BM (avf a r E (α G v)) := fun G v => avf_bm
  have bz : ∀ G, BM (zph a r E φ α G) := fun G =>
    BM.csum Finset.univ (f := fun v y => avf a r E (α G v) y * φ v y) fun v => (bA G v).mul (bm_col (hφ v))
  -- the density of one group
  obtain ⟨n, hn⟩ : ∃ n : 𝒢 → ℝ → ℝ, n = fun G y => ‖zph a r E φ α G y‖ ^ 2 +
      ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2 := ⟨_, rfl⟩
  have bp : ∀ G, BM fun y => ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2 := fun G =>
    BM.rsum Finset.univ (f := fun v y => ε v * ‖avf a r E (α G v) y‖ ^ 2) fun v =>
      (BM.cst (ε v)).rmul (bA G v).nsq
  have hin1 : ∀ G, IntegrableOn (n G) (Ro a r) volume := fun G => by
    rw [hn]
    exact (bz G).nsq.rint.add (bp G).rint
  have hn0 : ∀ G y, ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2 ≤ n G y := fun G y => by
    rw [hn]
    exact le_add_of_nonneg_left (sq_nonneg _)
  -- the private coordinates are orthogonal
  have hpriv : ∀ y v, ‖∑ G, avf a r E (α G v) y‖ ^ 2 = ∑ G, ‖avf a r E (α G v) y‖ ^ 2 := by
    intro y v
    rw [sq_expand]
    have h0 : ∑ G, ∑ G', (if G = G' then 0 else avf a r E (α G v) y * conj (avf a r E (α G' v) y)) = 0 := by
      refine Finset.sum_eq_zero fun G _ => Finset.sum_eq_zero fun G' _ => ?_
      by_cases h : G = G'
      · exact if_pos h
      · rw [if_neg h]
        exact prod_zero hr (fun I hI J hJ h1 h2 h3 => irr _ v (hsep G G' h v v I hI J hJ h1 h2 h3)) y
    rw [h0, Complex.zero_re, add_zero]
  -- the cross terms
  obtain ⟨X, hX⟩ : ∃ X : 𝒢 → 𝒢 → ℝ → ℂ, X = fun G G' y =>
      if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y) := ⟨_, rfl⟩
  have bX : ∀ G G', BM (X G G') := by
    intro G G'
    rw [hX]
    by_cases h : G = G'
    · have e : (fun y => if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)) = fun _ => 0 :=
        funext fun y => if_pos h
      show BM fun y => if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)
      rw [e]
      exact ⟨measurable_const, 0, fun _ => by rw [norm_zero]⟩
    · have e : (fun y => if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)) =
          fun y => zph a r E φ α G y * conj (zph a r E φ α G' y) := funext fun y => if_neg h
      show BM fun y => if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)
      rw [e]
      exact (bz G).mul (bz G').conj
  have bXX : BM fun y => ∑ G, ∑ G', X G G' y :=
    BM.csum Finset.univ (f := fun G y => ∑ G', X G G' y) fun G => BM.csum Finset.univ fun G' => bX G G'
  have hpt : ∀ y, ‖∑ G, zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖∑ G, avf a r E (α G v) y‖ ^ 2 =
      ∑ G, n G y + (∑ G, ∑ G', X G G' y).re := by
    intro y
    have h1 : ∑ v, ε v * ‖∑ G, avf a r E (α G v) y‖ ^ 2 = ∑ G, ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hpriv y v, Finset.mul_sum]
    rw [h1, sq_expand, hn, hX]
    show _ = ∑ G, (‖zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2) +
      (∑ G, ∑ G', if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)).re
    rw [Finset.sum_add_distrib]
    ring
  -- the bound of one pair of groups
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun y => ∑ p : 𝒢 × 𝒱, ‖avf a r E (α p.1 p.2) y‖ := ⟨_, rfl⟩
  have hpairs : ∀ G G', ‖∫ y in Ro a r, X G G' y‖ ≤
      ∑ v, ∑ w, τ * ∫ y in Ro a r, ‖avf a r E (α G v) y‖ * ‖avf a r E (α G' w) y‖ := by
    intro G G'
    have hnn : 0 ≤ ∑ v, ∑ w, τ * ∫ y in Ro a r, ‖avf a r E (α G v) y‖ * ‖avf a r E (α G' w) y‖ :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg hτ (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    by_cases h : G = G'
    · have e : X G G' = fun _ => 0 := by
        rw [hX]
        exact funext fun y => if_pos h
      rw [e, integral_zero, norm_zero]
      exact hnn
    · have e : X G G' = fun y => ∑ v, ∑ w, (avf a r E (α G v) y * φ v y) * conj (avf a r E (α G' w) y * φ w y) := by
        rw [hX]
        funext y
        show (if G = G' then 0 else zph a r E φ α G y * conj (zph a r E φ α G' y)) = _
        rw [if_neg h]
        unfold zph
        rw [map_sum, Finset.sum_mul_sum]
      have b1 : ∀ v w, BM fun y => (avf a r E (α G v) y * φ v y) * conj (avf a r E (α G' w) y * φ w y) :=
        fun v w => ((bA G v).mul (bm_col (hφ v))).mul ((bA G' w).mul (bm_col (hφ w))).conj
      rw [e, integral_finsetSum _ fun v _ => (BM.csum Finset.univ fun w => b1 v w).cint]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [integral_finsetSum _ fun w _ => (b1 v w).cint]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      exact cross hr (hφ v) (hφ w) hτ (S := fun s => Sep s v w) (fun u hu => hin v w u hu)
        fun I hI J hJ h1 h2 h3 => hsep G G' h v w I hI J hJ h1 h2 h3
  have bNN : ∀ p p' : 𝒢 × 𝒱, BM fun y => ‖avf a r E (α p.1 p.2) y‖ * ‖avf a r E (α p'.1 p'.2) y‖ := fun p p' =>
    (bA p.1 p.2).norm.rmul (bA p'.1 p'.2).norm
  have bT : BM T := by
    rw [hT]
    exact BM.rsum Finset.univ (f := fun (p : 𝒢 × 𝒱) y => ‖avf a r E (α p.1 p.2) y‖) fun p => (bA p.1 p.2).norm
  have hcross : ‖∫ y in Ro a r, ∑ G, ∑ G', X G G' y‖ ≤ τ * ∫ y in Ro a r, T y * T y := by
    rw [integral_finsetSum _ fun G _ => (BM.csum Finset.univ fun G' => bX G G').cint]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ G, ‖∫ y in Ro a r, ∑ G', X G G' y‖ ≤
        ∑ G', ∑ v, ∑ w, τ * ∫ y in Ro a r, ‖avf a r E (α G v) y‖ * ‖avf a r E (α G' w) y‖ := by
      intro G
      rw [integral_finsetSum _ fun G' _ => (bX G G').cint]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun G' _ => hpairs G G')
    refine (Finset.sum_le_sum fun G _ => h1 G).trans (le_of_eq ?_)
    have h2 : ∫ y in Ro a r, T y * T y = ∑ p : 𝒢 × 𝒱, ∑ p' : 𝒢 × 𝒱,
        ∫ y in Ro a r, ‖avf a r E (α p.1 p.2) y‖ * ‖avf a r E (α p'.1 p'.2) y‖ := by
      have e : (fun y => T y * T y) = fun y => ∑ p : 𝒢 × 𝒱, ∑ p' : 𝒢 × 𝒱,
          ‖avf a r E (α p.1 p.2) y‖ * ‖avf a r E (α p'.1 p'.2) y‖ := by
        rw [hT]
        funext y
        exact Finset.sum_mul_sum _ _ _ _
      rw [e, integral_finsetSum _ fun p _ => (BM.rsum Finset.univ fun p' => bNN p p').rint]
      exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun p' _ => (bNN p p').rint
    rw [h2, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    first
      | done
      | rfl
  -- Cauchy–Schwarz at a point
  have hCS : ∀ y ∈ Ro a r, T y * T y ≤ D * W * ∑ G, n G y := by
    intro y hy
    obtain ⟨P, hP⟩ : ∃ P, P = Finset.univ.filter fun p : 𝒢 × 𝒱 => avf a r E (α p.1 p.2) y ≠ 0 := ⟨_, rfl⟩
    have e1 : T y = ∑ p ∈ P, ‖avf a r E (α p.1 p.2) y‖ := by
      rw [hT, hP]
      refine (Finset.sum_filter_of_ne fun p _ h => ?_).symm
      exact fun h0 => h (by rw [h0, norm_zero])
    have h1 : (∑ p ∈ P, ‖avf a r E (α p.1 p.2) y‖) ^ 2 ≤ P.card * ∑ p ∈ P, ‖avf a r E (α p.1 p.2) y‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : ∑ p ∈ P, ‖avf a r E (α p.1 p.2) y‖ ^ 2 ≤ ∑ p : 𝒢 × 𝒱, ‖avf a r E (α p.1 p.2) y‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun p _ _ => sq_nonneg _
    have h3 : ∑ p : 𝒢 × 𝒱, ‖avf a r E (α p.1 p.2) y‖ ^ 2 ≤ W * ∑ G, n G y := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun G _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn0 G y) hW)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      calc ‖avf a r E (α G v) y‖ ^ 2 = 1 * ‖avf a r E (α G v) y‖ ^ 2 := (one_mul _).symm
        _ ≤ W * ε v * ‖avf a r E (α G v) y‖ ^ 2 := mul_le_mul_of_nonneg_right (hε v) (sq_nonneg _)
        _ = W * (ε v * ‖avf a r E (α G v) y‖ ^ 2) := mul_assoc _ _ _
    have h4 : (P.card : ℝ) ≤ D := by
      rw [hP]
      exact hD y hy
    have h5 : 0 ≤ W * ∑ G, n G y := (Finset.sum_nonneg fun p _ => sq_nonneg _).trans h3
    rw [← sq, e1]
    calc _ ≤ (P.card : ℝ) * ∑ p ∈ P, ‖avf a r E (α p.1 p.2) y‖ ^ 2 := h1
      _ ≤ P.card * (W * ∑ G, n G y) := mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _)
      _ ≤ D * (W * ∑ G, n G y) := mul_le_mul_of_nonneg_right h4 h5
      _ = D * W * ∑ G, n G y := (mul_assoc _ _ _).symm
  have iN : IntegrableOn (fun y => ∑ G, n G y) (Ro a r) volume := integrable_finsetSum _ fun G _ => hin1 G
  have hTT : τ * ∫ y in Ro a r, T y * T y ≤ ∑ G, ∫ y in Ro a r, n G y := by
    have h1 : ∫ y in Ro a r, T y * T y ≤ ∫ y in Ro a r, D * W * ∑ G, n G y :=
      setIntegral_mono_on (bT.rmul bT).rint (iN.const_mul _) measurableSet_Ico hCS
    rw [integral_const_mul, integral_finsetSum _ fun G _ => hin1 G] at h1
    have h2 : 0 ≤ ∑ G, ∫ y in Ro a r, n G y := Finset.sum_nonneg fun G _ => integral_nonneg fun y =>
      (Finset.sum_nonneg fun v _ => mul_nonneg (hε0 v) (sq_nonneg _)).trans (hn0 G y)
    calc τ * ∫ y in Ro a r, T y * T y ≤ τ * (D * W * ∑ G, ∫ y in Ro a r, n G y) :=
          mul_le_mul_of_nonneg_left h1 hτ
      _ = τ * D * W * ∑ G, ∫ y in Ro a r, n G y := by ring
      _ ≤ 1 * ∑ G, ∫ y in Ro a r, n G y := mul_le_mul_of_nonneg_right hsmall h2
      _ = _ := one_mul _
  -- the conclusion
  have hL : ∫ y in Ro a r, (‖∑ G, zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖∑ G, avf a r E (α G v) y‖ ^ 2) =
      (∑ G, ∫ y in Ro a r, n G y) + (∫ y in Ro a r, ∑ G, ∑ G', X G G' y).re := by
    have h1 : ∫ y in Ro a r, (∑ G, ∑ G', X G G' y).re = (∫ y in Ro a r, ∑ G, ∑ G', X G G' y).re :=
      Complex.reCLM.integral_comp_comm bXX.cint
    have iR : IntegrableOn (fun y => (∑ G, ∑ G', X G G' y).re) (Ro a r) volume :=
      Complex.reCLM.integrable_comp bXX.cint
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add iN iR, h1,
      integral_finsetSum _ fun G _ => hin1 G]
  have hR : ∑ G, ∫ y in Ro a r, (‖zph a r E φ α G y‖ ^ 2 + ∑ v, ε v * ‖avf a r E (α G v) y‖ ^ 2) =
      ∑ G, ∫ y in Ro a r, n G y := by rw [hn]
  rw [hL, hR]
  have h1 := Complex.re_le_norm (∫ y in Ro a r, ∑ G, ∑ G', X G G' y)
  linarith

end Main

end

end TrilinearHilbert.Manuscript.Endpoint
