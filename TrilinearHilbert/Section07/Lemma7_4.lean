/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section06.Lemma6_9
import TrilinearHilbert.Section07.Lemma7_3

/-!
# Lemma 7.4 (pp. 60–61): side stacks

## Contents

1. Lemma 7.4 (pp. 60–61): binary prefixes and overlaps of windows
2. Lemma 7.4 (pp. 60–61): the averaged products of the transfer
3. Lemma 7.4 (pp. 60–61): fixed vector stacks
4. Lemma 7.4 (pp. 60–61): the rolling input
5. Lemma 7.4 (pp. 60–61): side stacks
-/

/-!
# Lemma 7.4 (pp. 60–61): binary prefixes and overlaps of windows

"For a sequence `W_s`, `b ≤ s < b + K`, write `W_s = W_b + ∑ (W_t - W_r)`, where the sum is over the usual disjoint binary
decomposition of the prefix.  There is at most one interval of each length.  For a fixed length, its intervals are disjoint,
and the selected endpoint is at most `s`."

* `lo ℓ q`, `hi ℓ q` — the endpoints of the interval of length `2^ℓ` with position `q`;
* `qs ℓ n`, `be ℓ n` — the position selected by the offset `n` at the length `2^ℓ`, and the coefficient (`0` if no interval
  of this length is used);
* **`prefix_sum`** — the decomposition;
* `pl N ℓ q`, `pr N ℓ q` — the same intervals, replaced by `[0, 0]` if they leave the window `[0, N]`;
* **`ov_win`** — intervals in windows of bounded overlap, disjoint in every window, have bounded overlap.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset

noncomputable section

/-! ### Binary intervals -/

/-- The left endpoint. -/
def lo (ℓ q : ℕ) : ℕ := 2 * q * 2 ^ ℓ

/-- The right endpoint. -/
def hi (ℓ q : ℕ) : ℕ := (2 * q + 1) * 2 ^ ℓ

/-- The selected position. -/
def qs (ℓ n : ℕ) : ℕ := n / 2 ^ (ℓ + 1)

/-- The coefficient: the binary digit. -/
def be (ℓ n : ℕ) : ℂ := if n / 2 ^ ℓ % 2 = 1 then 1 else 0

theorem be_cases (ℓ n : ℕ) : be ℓ n = 0 ∨ be ℓ n = 1 := by
  unfold be
  by_cases h : n / 2 ^ ℓ % 2 = 1
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

theorem lo_le_hi (ℓ q : ℕ) : lo ℓ q ≤ hi ℓ q := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem lo_lt_hi (ℓ q : ℕ) : lo ℓ q < hi ℓ q :=
  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (by norm_num) ℓ)

theorem hi_le_lo (ℓ : ℕ) {q q' : ℕ} (h : q < q') : hi ℓ q ≤ lo ℓ q' := Nat.mul_le_mul_right _ (by omega)

theorem half_eq (ℓ n : ℕ) : n / 2 ^ (ℓ + 1) = n / 2 ^ ℓ / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- If the digit is one, the selected interval ends at the truncation of `n` to the length `2^ℓ`. -/
theorem hi_qs {ℓ n : ℕ} (h : n / 2 ^ ℓ % 2 = 1) : hi ℓ (qs ℓ n) = n / 2 ^ ℓ * 2 ^ ℓ := by
  unfold hi qs
  rw [half_eq]
  obtain ⟨a, ha⟩ : ∃ a, a = n / 2 ^ ℓ := ⟨_, rfl⟩
  rw [← ha] at h ⊢
  have h1 : 2 * (a / 2) + 1 = a := by omega
  rw [h1]

theorem lo_qs (ℓ n : ℕ) : lo ℓ (qs ℓ n) = n / 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := by
  unfold lo qs
  rw [pow_succ]
  ring

/-- **The selected endpoint is at most `n`.** -/
theorem hi_le {ℓ n : ℕ} (h : be ℓ n ≠ 0) : hi ℓ (qs ℓ n) ≤ n := by
  have h1 : n / 2 ^ ℓ % 2 = 1 := by
    by_contra h2
    exact h (if_neg h2)
  rw [hi_qs h1]
  exact Nat.div_mul_le_self _ _

theorem qs_le (ℓ n : ℕ) : qs ℓ n ≤ n := Nat.div_le_self _ _

/-- **The binary decomposition of a prefix.** -/
theorem prefix_sum {X : Type*} [AddCommGroup X] [Module ℂ X] (W : ℕ → X) {L n : ℕ} (hn : n < 2 ^ L) :
    W n = W 0 + ∑ ℓ ∈ range L, be ℓ n • (W (hi ℓ (qs ℓ n)) - W (lo ℓ (qs ℓ n))) := by
  have h1 : ∀ ℓ, be ℓ n • (W (hi ℓ (qs ℓ n)) - W (lo ℓ (qs ℓ n))) =
      W (n / 2 ^ ℓ * 2 ^ ℓ) - W (n / 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1)) := by
    intro ℓ
    rw [lo_qs]
    by_cases h : n / 2 ^ ℓ % 2 = 1
    · have e : be ℓ n = 1 := if_pos h
      rw [e, one_smul, hi_qs h]
    · have e : be ℓ n = 0 := if_neg h
      have e2 : n / 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) = n / 2 ^ ℓ * 2 ^ ℓ := by
        rw [half_eq, pow_succ]
        obtain ⟨a, ha⟩ : ∃ a, a = n / 2 ^ ℓ := ⟨_, rfl⟩
        rw [← ha] at h ⊢
        have h2 : a / 2 * 2 = a := by omega
        calc a / 2 * (2 ^ ℓ * 2) = a / 2 * 2 * 2 ^ ℓ := by ring
          _ = a * 2 ^ ℓ := by rw [h2]
      rw [e, zero_smul, e2, sub_self]
  have h3 : ∑ ℓ ∈ range L, (W (n / 2 ^ ℓ * 2 ^ ℓ) - W (n / 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1))) =
      W (n / 2 ^ 0 * 2 ^ 0) - W (n / 2 ^ L * 2 ^ L) := sum_range_sub' (fun ℓ => W (n / 2 ^ ℓ * 2 ^ ℓ)) L
  rw [sum_congr rfl fun ℓ _ => h1 ℓ, h3, pow_zero, Nat.div_one, mul_one, Nat.div_eq_of_lt hn, zero_mul, add_sub_cancel]

/-! ### Intervals in a window -/

/-- The left endpoint of an interval in the window `[0, N]`. -/
def pl (N ℓ q : ℕ) : ℕ := if hi ℓ q ≤ N then lo ℓ q else 0

/-- The right endpoint of an interval in the window `[0, N]`. -/
def pr (N ℓ q : ℕ) : ℕ := if hi ℓ q ≤ N then hi ℓ q else 0

variable {N ℓ q : ℕ}

theorem pr_in (h : hi ℓ q ≤ N) : pr N ℓ q = hi ℓ q := if_pos h

theorem pl_in (h : hi ℓ q ≤ N) : pl N ℓ q = lo ℓ q := if_pos h

theorem pl_le_pr (N ℓ q : ℕ) : pl N ℓ q ≤ pr N ℓ q := by
  by_cases h : hi ℓ q ≤ N
  · rw [pl_in h, pr_in h]
    exact lo_le_hi ℓ q
  · have e1 : pl N ℓ q = 0 := if_neg h
    rw [e1]
    exact Nat.zero_le _

theorem pr_le (N ℓ q : ℕ) : pr N ℓ q ≤ N := by
  by_cases h : hi ℓ q ≤ N
  · rw [pr_in h]
    exact h
  · have e1 : pr N ℓ q = 0 := if_neg h
    rw [e1]
    exact Nat.zero_le _

theorem pl_lt (hN : 0 < N) (ℓ q : ℕ) : pl N ℓ q < N := by
  by_cases h : hi ℓ q ≤ N
  · rw [pl_in h]
    exact (lo_lt_hi ℓ q).trans_le h
  · have e1 : pl N ℓ q = 0 := if_neg h
    rw [e1]
    exact hN

/-- **Intervals of one length are disjoint.** -/
theorem p_disj (N ℓ : ℕ) {q q' : ℕ} (h : q ≠ q') : pr N ℓ q ≤ pl N ℓ q' ∨ pr N ℓ q' ≤ pl N ℓ q := by
  by_cases h1 : hi ℓ q ≤ N
  · by_cases h2 : hi ℓ q' ≤ N
    · rw [pr_in h1, pr_in h2, pl_in h1, pl_in h2]
      rcases lt_or_gt_of_ne h with h3 | h3
      · exact Or.inl (hi_le_lo ℓ h3)
      · exact Or.inr (hi_le_lo ℓ h3)
    · have e1 : pr N ℓ q' = 0 := if_neg h2
      rw [e1]
      exact Or.inr (Nat.zero_le _)
  · have e1 : pr N ℓ q = 0 := if_neg h1
    rw [e1]
    exact Or.inl (Nat.zero_le _)

/-- The intervals of one length have multiplicity one. -/
theorem p_ov (N ℓ J : ℕ) : Ov (fun q : Fin J => pl N ℓ q) (fun q : Fin J => pr N ℓ q) 1 :=
  ov_disj fun q q' hne => p_disj N ℓ fun e => hne (Fin.ext e)

/-! ### Windows -/

/-- **Intervals in windows of bounded overlap.** -/
theorem ov_win {ℬ κ : Type*} [Fintype ℬ] [Fintype κ] {a e : ℬ → ℕ} {M : ℕ} (hw : Ov a e M) {r t : ℬ × κ → ℕ}
    (hin : ∀ β q, r (β, q) < t (β, q) → a β ≤ r (β, q) ∧ t (β, q) ≤ e β)
    (hdis : ∀ β q q', q ≠ q' → t (β, q) ≤ r (β, q') ∨ t (β, q') ≤ r (β, q)) : Ov r t M := by
  classical
  intro n
  refine le_trans (card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_) (hw n)
  · obtain ⟨β, q⟩ := p
    have h := (mem_filter.1 (mem_coe.1 hp)).2
    have h1 : r (β, q) ≤ n ∧ n < t (β, q) := h
    have h2 := hin β q (h1.1.trans_lt h1.2)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2.1.trans h1.1, h1.2.trans_le h2.2⟩)
  · rintro ⟨β, q⟩ hp ⟨β', q'⟩ hp' h
    have h1 : r (β, q) ≤ n ∧ n < t (β, q) := (mem_filter.1 (mem_coe.1 hp)).2
    have h2 : r (β', q') ≤ n ∧ n < t (β', q') := (mem_filter.1 (mem_coe.1 hp')).2
    have h3 : β = β' := h
    subst h3
    by_contra hne
    have h4 : q ≠ q' := fun e => hne (by rw [e])
    rcases hdis β q q' h4 with h5 | h5 <;> omega

/-- Subintervals of windows, one for each window. -/
theorem ov_one {ℬ : Type*} [Fintype ℬ] {a e r t : ℬ → ℕ} {M : ℕ} (hw : Ov a e M)
    (hin : ∀ β, a β ≤ r β ∧ t β ≤ e β) : Ov r t M := by
  intro n
  refine le_trans (card_le_card fun β hβ => ?_) (hw n)
  have h := (mem_filter.1 hβ).2
  exact mem_filter.2 ⟨mem_univ β, (hin β).1.trans h.1, h.2.trans_le (hin β).2⟩

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.4 (pp. 60–61): the averaged products of the transfer

`T_s` is the product of the averaged projections applied to a side input at depth `s`: a coupled average, over the choices
of the pads, of words in individual projections, each nested in the depth.

* `actC`, `Tw` — a word as a bounded operator, and a coupled average of words;
* `structure Lt T Θ J N` — the three properties used: `T_n` commutes with restrictions to unions of cells of depth at most
  `n`; `‖T_n x‖ ≤ Θ ‖x‖`; and the product-jump estimate
  `∑_k ‖(T_{b+t k} - T_{b+r k}) x‖² ≤ (J ‖x‖)²` for disjoint intervals in a window of length `N`;
* `jw N m` — the constant `∑_{j<m} (1 + L_N)^j`, `L_N = ⌈log₂(N+1)⌉ + 1`: it has the form `(C log(K+2))^{O(m)}`; `jw_le`;
* `jump_word` — the binary-prefix product estimate in the proof of Lemma 3.4 on a sequence of at most `N + 1` times;
* **`words_lt`** — coupled averages of words have the three properties;
* `bθ`, `bw`, **`band_words`** — the outer band difference `Q_{i+1} - Q_i`, including the terminal bands, is a difference of
  two such products;
* **`band_lt`** — at every fixed band index the banded products have the three properties.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero
open Catalog (Nest act act_nil act_true act_false band cut)

noncomputable section

section Words

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 𝒜 : Type*} [Fintype 𝒜]

/-- A word as a bounded operator. -/
def actC (P : 𝓕 → X →L[ℂ] X) : List (𝓕 × Bool) → X →L[ℂ] X
  | [] => ContinuousLinearMap.id ℂ X
  | (f, true) :: w => (P f).comp (actC P w)
  | (f, false) :: w => actC P w - (P f).comp (actC P w)

theorem actC_apply (P : 𝓕 → X →L[ℂ] X) (x : X) : ∀ w : List (𝓕 × Bool), actC P w x = act P w x
  | [] => rfl
  | (f, true) :: w => by
    show P f (actC P w x) = P f (act P w x)
    rw [actC_apply P x w]
  | (f, false) :: w => by
    show actC P w x - P f (actC P w x) = act P w x - P f (act P w x)
    rw [actC_apply P x w]

/-- **A coupled average of words**: the choices and the weights are the same at all depths. -/
def Tw (θ : 𝒜 → ℂ) (w : 𝒜 → List (𝓕 × Bool)) (P : ℕ → 𝓕 → X →L[ℂ] X) (n : ℕ) : X →L[ℂ] X :=
  ∑ a, θ a • actC (P n) (w a)

theorem Tw_apply (θ : 𝒜 → ℂ) (w : 𝒜 → List (𝓕 × Bool)) (P : ℕ → 𝓕 → X →L[ℂ] X) (n : ℕ) (x : X) :
    Tw θ w P n x = ∑ a, θ a • act (P n) (w a) x := by
  have h1 : Tw θ w P n x = ∑ a, (θ a • actC (P n) (w a)) x :=
    _root_.sum_apply (univ : Finset 𝒜) (fun a => θ a • actC (P n) (w a)) x
  rw [h1]
  refine sum_congr rfl fun a _ => ?_
  show θ a • actC (P n) (w a) x = θ a • act (P n) (w a) x
  rw [actC_apply]

/-- The constant of the product-jump estimate. -/
def jw (N m : ℕ) : ℝ := ∑ j ∈ range m, (1 + dyadicLength N) ^ j

theorem jw_nonneg (N m : ℕ) : 0 ≤ jw N m :=
  sum_nonneg fun j _ => pow_nonneg (by linarith [paper_L_nonneg N]) j

theorem jw_mono (N : ℕ) {m m' : ℕ} (h : m ≤ m') : jw N m ≤ jw N m' :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => pow_nonneg (by linarith [paper_L_nonneg N]) j

/-- The constant is at most `m (1 + L_N)^m`. -/
theorem jw_le (N m : ℕ) : jw N m ≤ m * (1 + dyadicLength N) ^ m := by
  have h1 : (1 : ℝ) ≤ 1 + dyadicLength N := by linarith [paper_L_nonneg N]
  have h2 : jw N m ≤ ∑ _j ∈ range m, (1 + dyadicLength N) ^ m :=
    sum_le_sum fun j hj => pow_le_pow_right₀ h1 (mem_range.1 hj).le
  rwa [sum_const, card_range, nsmul_eq_mul] at h2

variable {P : ℕ → 𝓕 → X →L[ℂ] X}

/-- **The product-jump estimate** on a window of times. -/
theorem jump_word (hP : Nest P) {κ : Type*} [Fintype κ] {r t : κ → ℕ} {N : ℕ} (hrt : ∀ k, r k ≤ t k)
    (ht : ∀ k, t k ≤ N) (hov : Ov r t 1) (b : ℕ) (w : List (𝓕 × Bool)) (x : X) :
    ∑ k, ‖act (P (b + t k)) w x - act (P (b + r k)) w x‖ ^ 2 ≤ (jw N w.length * ‖x‖) ^ 2 := by
  obtain ⟨P', hP'd⟩ : ∃ P' : ℕ → 𝓕 → X →L[ℂ] X, P' = fun (n : ℕ) => P (b + n) := ⟨_, rfl⟩
  have hP' : Nest P' := by
    rw [hP'd]
    exact ⟨fun n f u v => hP.sym (b + n) f u v, fun n f x => hP.idem (b + n) f x,
      fun f a c hac x => hP.nest f (b + a) (b + c) (Nat.add_le_add_left hac b) x⟩
  have hL := paper_L_nonneg N
  have h1 : ∀ (f : 𝓕) (u : List (𝓕 × Bool)),
      ∑ k, ‖P' (t k) f (act (P' (r k)) u x) - P' (r k) f (act (P' (r k)) u x)‖ ^ 2 ≤
        ((1 + dyadicLength N) ^ u.length * ‖x‖) ^ 2 := by
    intro f u
    have hrow : ∀ y : X, ∑ k, ‖(P' (t k) f - P' (r k) f).toLinearMap.toAddMonoidHom y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      intro y
      have h2 := inc_rows hP' f hrt hov y
      rw [Nat.cast_one, one_mul] at h2
      exact h2
    have h3 := Catalog.hist_rows (T := N) (N := r)
      (B := fun k => (P' (t k) f - P' (r k) f).toLinearMap.toAddMonoidHom) hP' (fun k => (hrt k).trans (ht k)) hrow x u
    exact (Real.sqrt_le_left (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg x))).1 h3
  have h4 := act_var hP' x (r := r) (t := t) (c := fun n => (1 + dyadicLength N) ^ n * ‖x‖)
    (fun n => mul_nonneg (pow_nonneg (by linarith) n) (norm_nonneg x)) h1 w
  have h5 : ∑ j ∈ range w.length, (1 + dyadicLength N) ^ j * ‖x‖ = jw N w.length * ‖x‖ := (sum_mul _ _ _).symm
  have h6 : ∑ k, ‖act (P' (t k)) w x - act (P' (r k)) w x‖ ^ 2 ≤ (jw N w.length * ‖x‖) ^ 2 := by
    rw [← h5]
    exact h4
  rw [hP'd] at h6
  exact h6

/-- The average is bounded. -/
theorem Tw_le (hP : Nest P) (θ : 𝒜 → ℂ) (w : 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) (n : ℕ) (x : X) :
    ‖Tw θ w P n x‖ ≤ Θ * ‖x‖ := by
  rw [Tw_apply]
  calc ‖∑ a, θ a • act (P n) (w a) x‖ ≤ ∑ a, ‖θ a • act (P n) (w a) x‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖θ a‖ * ‖x‖ := sum_le_sum fun a _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (act_le hP n x (w a)) (norm_nonneg _)
    _ = (∑ a, ‖θ a‖) * ‖x‖ := (sum_mul _ _ _).symm
    _ ≤ Θ * ‖x‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg x)

/-- The product-jump estimate for averages. -/
theorem Tw_jump (hP : Nest P) (θ : 𝒜 → ℂ) (w : 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) {m : ℕ}
    (hw : ∀ a, (w a).length ≤ m) {κ : Type*} [Fintype κ] {r t : κ → ℕ} {N : ℕ} (hrt : ∀ k, r k ≤ t k)
    (ht : ∀ k, t k ≤ N) (hov : Ov r t 1) (b : ℕ) (x : X) :
    ∑ k, ‖Tw θ w P (b + t k) x - Tw θ w P (b + r k) x‖ ^ 2 ≤ (Θ * jw N m * ‖x‖) ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ a, ∑ k, ‖act (P (b + t k)) (w a) x - act (P (b + r k)) (w a) x‖ ^ 2 ≤ (jw N m * ‖x‖) ^ 2 := fun a =>
    (jump_word hP hrt ht hov b (w a) x).trans (pow_le_pow_left₀ (mul_nonneg (jw_nonneg N _) (norm_nonneg x))
      (mul_le_mul_of_nonneg_right (jw_mono N (hw a)) (norm_nonneg x)) 2)
  have h2 := avg_rows θ h1
  have e : ∀ k, Tw θ w P (b + t k) x - Tw θ w P (b + r k) x =
      ∑ a, θ a • (act (P (b + t k)) (w a) x - act (P (b + r k)) (w a) x) := by
    intro k
    rw [Tw_apply, Tw_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => (smul_sub _ _ _).symm
  have e' : ∀ k, ‖Tw θ w P (b + t k) x - Tw θ w P (b + r k) x‖ ^ 2 =
      ‖∑ a, θ a • (act (P (b + t k)) (w a) x - act (P (b + r k)) (w a) x)‖ ^ 2 := fun k => by rw [e k]
  rw [sum_congr rfl fun k _ => e' k]
  refine h2.trans ?_
  rw [← mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (mul_nonneg h0 (mul_nonneg (jw_nonneg N m) (norm_nonneg x))) ?_ 2
  exact mul_le_mul_of_nonneg_right hθ (mul_nonneg (jw_nonneg N m) (norm_nonneg x))

end Words

/-! ### The properties used -/

variable {d : ℕ} {l w : ℝ}

/-- **The properties of the averaged products** `T_n`. -/
structure Lt (T : ℕ → LV d l w →L[ℂ] LV d l w) (Θ J : ℝ) (N : ℕ) : Prop where
  loc : ∀ n n', n' ≤ n → ∀ (S : Set ℤ) (x : LV d l w), T n (Cu d l w n' S x) = Cu d l w n' S (T n x)
  le : ∀ n x, ‖T n x‖ ≤ Θ * ‖x‖
  jump : ∀ {κ : Type} [Fintype κ] {r t : κ → ℕ}, (∀ k, r k ≤ t k) → (∀ k, t k ≤ N) → Ov r t 1 →
    ∀ (b : ℕ) (x : LV d l w), ∑ k, ‖T (b + t k) x - T (b + r k) x‖ ^ 2 ≤ (J * ‖x‖) ^ 2

variable {𝓕 𝒜 : Type*} [Fintype 𝒜] {P : ℕ → 𝓕 → LV d l w →L[ℂ] LV d l w}

/-- **Coupled averages of words in nested local projections.** -/
theorem words_lt (hP : Nest P)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : 𝓕) (S : Set ℤ) (x : LV d l w), P n f (Cu d l w n' S x) = Cu d l w n' S (P n f x))
    (θ : 𝒜 → ℂ) (u : 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) {m : ℕ} (hu : ∀ a, (u a).length ≤ m)
    (N : ℕ) : Lt (Tw θ u P) Θ (Θ * jw N m) N where
  loc := fun n n' hn S x => by
    rw [Tw_apply, Tw_apply, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, word_comm (Q := P n) (R := Cu d l w n' S) (fun f x => hloc n n' hn f S x) x (u a)]
  le := fun n x => Tw_le hP θ u hθ n x
  jump := fun hrt ht hov b x => Tw_jump hP θ u hθ hu hrt ht hov b x

/-- **Families of column projections are local**: this is the hypothesis `hloc` for the helper projections. -/
theorem pf_loc {𝓖 : Type*} {Φ : Fin d → ℝ → ColumnValue d} (hw : 0 < w)
    (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (mk : 𝓖 → ℕ → ℤ → Finset (Fin d)) :
    ∀ n n', n' ≤ n → ∀ (f : 𝓖) (S : Set ℤ) (x : LV d l w),
      pf hΦ mk n f (Cu d l w n' S x) = Cu d l w n' S (pf hΦ mk n f x) :=
  fun _ _ hn f S x => PP_Cu hΦ (mk f) hw hn S x

/-- The identity, for a slot without transferred filters. -/
theorem one_lt (N : ℕ) : Lt (fun _ => ContinuousLinearMap.id ℂ (LV d l w)) 1 0 N where
  loc := fun _ _ _ _ _ => rfl
  le := fun _ x => le_of_eq (one_mul ‖x‖).symm
  jump := by
    intro κ _ r t _ _ _ b x
    refine le_trans (le_of_eq (sum_eq_zero fun k _ => ?_)) (sq_nonneg _)
    show ‖x - x‖ ^ 2 = 0
    rw [sub_self, norm_zero, zero_pow two_ne_zero]

/-! ### Bands -/

section Bands

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {P : ℕ → 𝓕 → X →L[ℂ] X}

/-- The weights of the band `i`: the upper projection with sign `+`, the lower one with sign `-`; `Q_0 = 0`. -/
def bθ (θ : 𝒜 → ℂ) (i : ℕ) : 𝒜 × Bool → ℂ
  | (a, true) => θ a
  | (a, false) => if i = 0 then 0 else -θ a

/-- The words of the band `i`: the letters `ql 0, …, ql (R - 1)` are `Q_1, …, Q_R`, and `Q_{R+1} = 1`. -/
def bw (ql : ℕ → 𝓕) (R : ℕ) (u : 𝒜 → List (𝓕 × Bool)) (i : ℕ) : 𝒜 × Bool → List (𝓕 × Bool)
  | (a, true) => if i < R then (ql i, true) :: u a else u a
  | (a, false) => (ql (i - 1), true) :: u a

theorem bw_length (ql : ℕ → 𝓕) (R : ℕ) (u : 𝒜 → List (𝓕 × Bool)) {m : ℕ} (hu : ∀ a, (u a).length ≤ m) (i : ℕ) :
    ∀ q : 𝒜 × Bool, (bw ql R u i q).length ≤ m + 1
  | (a, true) => by
    show (if i < R then (ql i, true) :: u a else u a).length ≤ m + 1
    by_cases h : i < R
    · rw [if_pos h, List.length_cons]
      exact Nat.succ_le_succ (hu a)
    · rw [if_neg h]
      exact (hu a).trans (Nat.le_succ m)
  | (a, false) => by
    show ((ql (i - 1), true) :: u a).length ≤ m + 1
    rw [List.length_cons]
    exact Nat.succ_le_succ (hu a)

theorem bθ_false (θ : 𝒜 → ℂ) (i : ℕ) (a : 𝒜) : bθ θ i (a, false) = if i = 0 then 0 else -θ a := rfl

theorem bθ_sum (θ : 𝒜 → ℂ) (i : ℕ) : ∑ q, ‖bθ θ i q‖ ≤ 2 * ∑ a, ‖θ a‖ := by
  have h1 : ∑ q, ‖bθ θ i q‖ = ∑ a, ∑ b, ‖bθ θ i (a, b)‖ := Fintype.sum_prod_type fun q => ‖bθ θ i q‖
  rw [h1, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h2 : ‖bθ θ i (a, true)‖ = ‖θ a‖ := rfl
  have h3 : ‖bθ θ i (a, false)‖ ≤ ‖θ a‖ := by
    rw [bθ_false]
    by_cases h : i = 0
    · rw [if_pos h, norm_zero]
      exact norm_nonneg _
    · rw [if_neg h, norm_neg]
  rw [Fintype.sum_bool, h2, two_mul]
  exact add_le_add_right h3 _

/-- **The outer band difference is a coupled average of words.** -/
theorem band_words (θ : 𝒜 → ℂ) (u : 𝒜 → List (𝓕 × Bool)) (ql : ℕ → 𝓕) (R : ℕ) {i : ℕ} (hi : i ≤ R) (n : ℕ) (x : X) :
    Tw (bθ θ i) (bw ql R u i) P n x = band (fun p => P n (ql p)) R i (Tw θ u P n x) := by
  have h1 : Tw (bθ θ i) (bw ql R u i) P n x =
      ∑ a, ∑ b, bθ θ i (a, b) • act (P n) (bw ql R u i (a, b)) x := by
    rw [Tw_apply]
    exact Fintype.sum_prod_type fun q => bθ θ i q • act (P n) (bw ql R u i q) x
  have h2 : ∀ a, ∑ b, bθ θ i (a, b) • act (P n) (bw ql R u i (a, b)) x =
      θ a • act (P n) (bw ql R u i (a, true)) x + bθ θ i (a, false) • P n (ql (i - 1)) (act (P n) (u a) x) := by
    intro a
    have e1 : bθ θ i (a, true) = θ a := rfl
    have e2 : bw ql R u i (a, false) = (ql (i - 1), true) :: u a := rfl
    rw [Fintype.sum_bool, e1, e2, act_true]
  -- the upper projection
  have h3 : ∑ a, θ a • act (P n) (bw ql R u i (a, true)) x = cut (fun p => P n (ql p)) R (i + 1) (Tw θ u P n x) := by
    by_cases h : i < R
    · have e1 : ∀ a, bw ql R u i (a, true) = (ql i, true) :: u a := fun a => if_pos h
      have e2 : cut (fun p => P n (ql p)) R (i + 1) (Tw θ u P n x) = P n (ql i) (Tw θ u P n x) := Catalog.cut_succ h
      rw [e2, Tw_apply, map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [e1 a, act_true, map_smul]
    · have e1 : ∀ a, bw ql R u i (a, true) = u a := fun a => if_neg h
      have hiR : i = R := le_antisymm hi (not_lt.1 h)
      have e2 : cut (fun p => P n (ql p)) R (i + 1) (Tw θ u P n x) = Tw θ u P n x := by
        rw [hiR]
        exact Catalog.cut_top
      rw [e2, Tw_apply]
      exact sum_congr rfl fun a _ => by rw [e1 a]
  -- the lower projection
  have h4 : ∑ a, bθ θ i (a, false) • P n (ql (i - 1)) (act (P n) (u a) x) =
      -cut (fun p => P n (ql p)) R i (Tw θ u P n x) := by
    by_cases h : i = 0
    · have e1 : ∀ a, bθ θ i (a, false) = 0 := fun a => (bθ_false θ i a).trans (if_pos h)
      have e2 : cut (fun p => P n (ql p)) R i (Tw θ u P n x) = 0 := if_pos h
      rw [e2, neg_zero]
      exact sum_eq_zero fun a _ => by rw [e1 a, zero_smul]
    · have e1 : ∀ a, bθ θ i (a, false) = -θ a := fun a => (bθ_false θ i a).trans (if_neg h)
      have e2 : cut (fun p => P n (ql p)) R i (Tw θ u P n x) = P n (ql (i - 1)) (Tw θ u P n x) := by
        show (if i = 0 then (0 : X) else if i ≤ R then P n (ql (i - 1)) (Tw θ u P n x) else Tw θ u P n x) = _
        rw [if_neg h, if_pos hi]
      rw [e2, Tw_apply, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [e1 a, neg_smul, map_smul]
  rw [h1, sum_congr rfl fun a _ => h2 a, sum_add_distrib, h3, h4]
  show _ = cut (fun p => P n (ql p)) R (i + 1) (Tw θ u P n x) - cut (fun p => P n (ql p)) R i (Tw θ u P n x)
  rw [sub_eq_add_neg]

end Bands

/-- **At a fixed band index the banded products have the three properties**, with constants independent of the index. -/
theorem band_lt (hP : Nest P)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : 𝓕) (S : Set ℤ) (x : LV d l w), P n f (Cu d l w n' S x) = Cu d l w n' S (P n f x))
    (θ : 𝒜 → ℂ) (u : 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) {m : ℕ} (hu : ∀ a, (u a).length ≤ m)
    (ql : ℕ → 𝓕) (R N i : ℕ) :
    Lt (Tw (bθ θ i) (bw ql R u i) P) (2 * Θ) (2 * Θ * jw N (m + 1)) N :=
  words_lt hP hloc (bθ θ i) (bw ql R u i)
    ((bθ_sum θ i).trans (mul_le_mul_of_nonneg_left hθ zero_le_two)) (fun q => bw_length ql R u hu i q) N

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.4 (pp. 60–61): fixed vector stacks

* **`Stacks U b K W nc En`** — the conclusion of Lemma 7.4 for the time-dependent inputs `W i G β s`, where `i` is the band
  index, `G` the group, `β` a block with first depth `b β`, and `s` a depth with `b β ≤ s < b β + K`: there are at most
  `nc` configurations; for every configuration the position selected at a use depends only on `s - b β`; on every actual
  use cell the input is the sum over the configurations of the selected fixed functions; and the energy of the fixed
  stacks, summed over the bands, the groups, the blocks and the positions, is at most `En`;
* `stacks_add` — the sum of two inputs;
* **`stacks_current`** — a basic-`U` input: "use each depth directly as a position";
* **`stacks_fixed`** — a fixed linear side `V_{G,b}`: the binary prefix decomposition of the product `T_s`.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero

noncomputable section

variable {d : ℕ} {l w : ℝ}

/-! ### Restrictions to a smaller cell -/

/-- A restriction to a set containing `A` may be inserted under the restriction to `A`. -/
theorem RR_inner {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ x ∈ Ro l w, x ∈ A → x ∈ B)
    (F : LV d l w) : RR hA (RR hB F) = RR hA F := by
  rw [RR_comm hA hB F]
  exact RR_sub hA hB h F

/-- On a cell `m` of depth `s`, the restriction to a union of cells of depth `n ≤ s` which contains it is invisible. -/
theorem cell_inner {s n : ℕ} {m : ℤ} {S : Set ℤ} (h : ∀ x, gi l w s x = m → gi l w n x ∈ S) (F : LV d l w) :
    Cu d l w s {m} (Cu d l w n S F) = Cu d l w s {m} F :=
  RR_inner (uS_meas l w s {m}) (uS_meas l w n S) (fun x _ hx => h x hx) F

/-! ### The conclusion of the lemma -/

/-- **Fixed stacks** for time-dependent inputs. -/
def Stacks {ι 𝒢 ℬ : Type*} [Fintype ι] [Fintype 𝒢] [Fintype ℬ] (U : 𝒢 → ℕ → Set ℤ) (b : ℬ → ℕ) (K : ℕ)
    (W : ι → 𝒢 → ℬ → ℕ → LV d l w) (nc : ℕ) (En : ℝ) : Prop :=
  ∃ (𝒞 : Type) (_ : Fintype 𝒞) (pos : 𝒞 → ℕ → ℕ) (e : 𝒞 → ℕ → ℂ) (f : ι → 𝒢 → ℬ → 𝒞 → ℕ → LV d l w),
    Fintype.card 𝒞 ≤ nc ∧ (∀ c n, n < K → pos c n < K) ∧ (∀ c n, e c n = 0 ∨ e c n = 1) ∧
    (∀ i G β s m, b β ≤ s → s < b β + K → m ∈ U G s →
      Cu d l w s {m} (W i G β s) = Cu d l w s {m} (∑ c, e c (s - b β) • f i G β c (pos c (s - b β)))) ∧
    ∀ c, ∑ i, ∑ G, ∑ β, ∑ j ∈ range K, ‖f i G β c j‖ ^ 2 ≤ En

variable {ι 𝒢 ℬ : Type*} [Fintype ι] [Fintype 𝒢] [Fintype ℬ] {U : 𝒢 → ℕ → Set ℤ} {b : ℬ → ℕ} {K : ℕ}

theorem stacks_le {W : ι → 𝒢 → ℬ → ℕ → LV d l w} {nc nc' : ℕ} {En En' : ℝ} (h : Stacks U b K W nc En)
    (hn : nc ≤ nc') (hE : En ≤ En') : Stacks U b K W nc' En' := by
  obtain ⟨𝒞, _, pos, e, f, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝒞, inferInstance, pos, e, f, h1.trans hn, h2, h3, h4, fun c => (h5 c).trans hE⟩

/-- Equal inputs have the same stacks. -/
theorem stacks_congr {W W' : ι → 𝒢 → ℬ → ℕ → LV d l w} {nc : ℕ} {En : ℝ} (e : ∀ i G β s, W i G β s = W' i G β s)
    (h : Stacks U b K W nc En) : Stacks U b K W' nc En := by
  have e' : W = W' := funext fun i => funext fun G => funext fun β => funext fun s => e i G β s
  rw [← e']
  exact h

/-- **Sums of inputs**: the configurations are put together. -/
theorem stacks_add {W W' : ι → 𝒢 → ℬ → ℕ → LV d l w} {nc nc' : ℕ} {En : ℝ} (h : Stacks U b K W nc En)
    (h' : Stacks U b K W' nc' En) : Stacks U b K (fun i G β s => W i G β s + W' i G β s) (nc + nc') En := by
  obtain ⟨𝒞, _, pos, e, f, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨𝒞', _, pos', e', f', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨𝒞 ⊕ 𝒞', inferInstance, Sum.elim pos pos', Sum.elim e e', fun i G β => Sum.elim (f i G β) (f' i G β),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add h1 h1'
  · rintro (c | c) n hn
    · exact h2 c n hn
    · exact h2' c n hn
  · rintro (c | c) n
    · exact h3 c n
    · exact h3' c n
  · intro i G β s m hs hs' hm
    show Cu d l w s {m} (W i G β s + W' i G β s) = _
    rw [map_add, h4 i G β s m hs hs' hm, h4' i G β s m hs hs' hm, ← map_add]
    refine congrArg _ ?_
    exact (Fintype.sum_sum_type fun c : 𝒞 ⊕ 𝒞' => Sum.elim e e' c (s - b β) •
      Sum.elim (f i G β) (f' i G β) c (Sum.elim pos pos' c (s - b β))).symm
  · rintro (c | c)
    · exact h5 c
    · exact h5' c

/-! ### A sum over the bands -/

/-- A bound for every band gives the sum over the bands, paying the number of bands. -/
theorem band_pay {x : ι → ℝ} {E : ℝ} (h : ∀ i, x i ≤ E) : ∑ i, x i ≤ Fintype.card ι * E := by
  have h1 : ∑ i, x i ≤ ∑ _i : ι, E := sum_le_sum fun i _ => h i
  rwa [sum_const, card_univ, nsmul_eq_mul] at h1

/-! ### Basic-`U` inputs -/

/-- **A basic-`U` input**: each depth is a position, and the function is the input restricted to the use cells. -/
theorem stacks_current {T : ι → 𝒢 → ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} (hT : ∀ i G, Lt (T i G) Θ J K) (Z : 𝒢 → ℕ → LV d l w)
    {E : ℝ} (hE : ∑ G, ∑ β, ∑ j ∈ range K, ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖ ^ 2 ≤ E) :
    Stacks U b K (fun i G _ s => T i G s (Z G s)) 1 (Fintype.card ι * (Θ ^ 2 * E)) := by
  refine ⟨Fin 1, inferInstance, fun _ n => n, fun _ _ => 1,
    fun i G β _ j => T i G (b β + j) (Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))), ?_, fun _ n hn => hn,
    fun _ _ => Or.inr rfl, ?_, ?_⟩
  · exact le_of_eq (Fintype.card_fin 1)
  · intro i G β s m hs _ hm
    have e1 : ∑ _c : Fin 1, (1 : ℂ) • T i G (b β + (s - b β)) (Cu d l w (b β + (s - b β)) (U G (b β + (s - b β)))
        (Z G (b β + (s - b β)))) = T i G s (Cu d l w s (U G s) (Z G s)) := by
      rw [Nat.add_sub_cancel' hs, Fin.sum_univ_one, one_smul]
    refine Eq.trans ?_ (congrArg (Cu d l w s {m}) e1).symm
    rw [(hT i G).loc s s le_rfl (U G s) (Z G s)]
    refine (cell_inner (fun x hx => ?_) (T i G s (Z G s))).symm
    rw [hx]
    exact hm
  · intro _
    refine band_pay fun i => ?_
    have h1 : ∀ G β, ∑ j ∈ range K, ‖T i G (b β + j) (Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j)))‖ ^ 2 ≤
        Θ ^ 2 * ∑ j ∈ range K, ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖ ^ 2 := by
      intro G β
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hT i G).le _ _) 2
    calc ∑ G, ∑ β, ∑ j ∈ range K, ‖T i G (b β + j) (Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j)))‖ ^ 2
        ≤ ∑ G, ∑ β, Θ ^ 2 * ∑ j ∈ range K, ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖ ^ 2 :=
          sum_le_sum fun G _ => sum_le_sum fun β _ => h1 G β
      _ = Θ ^ 2 * ∑ G, ∑ β, ∑ j ∈ range K, ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun G _ => (mul_sum _ _ _).symm
      _ ≤ Θ ^ 2 * E := mul_le_mul_of_nonneg_left hE (sq_nonneg _)

/-! ### Fixed linear sides -/

/-- A function which lives on the position `0`. -/
theorem sum_zero_pos (K : ℕ) (y : LV d l w) : ∑ j ∈ range K, ‖if j = 0 then y else 0‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 : ∀ j, ‖if j = 0 then y else 0‖ ^ 2 = if j = 0 then ‖y‖ ^ 2 else 0 := by
    intro j
    by_cases h : j = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, norm_zero, zero_pow two_ne_zero]
  rw [sum_congr rfl fun j _ => h1 j, sum_ite_eq']
  by_cases h : 0 ∈ range K
  · exact le_of_eq (if_pos h)
  · rw [if_neg h]
    exact sq_nonneg _

/-- The jumps of the product over the intervals of one length, applied to a fixed function. -/
theorem level_jump {T : ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} (hT : Lt T Θ J K) (b₀ ℓ : ℕ) (y : LV d l w) :
    ∑ q ∈ range K, ‖T (b₀ + pr K ℓ q) y - T (b₀ + pl K ℓ q) y‖ ^ 2 ≤ (J * ‖y‖) ^ 2 := by
  rw [sum_range fun q => ‖T (b₀ + pr K ℓ q) y - T (b₀ + pl K ℓ q) y‖ ^ 2]
  exact hT.jump (κ := Fin K) (r := fun q => pl K ℓ q) (t := fun q => pr K ℓ q) (fun q => pl_le_pr K ℓ q)
    (fun q => pr_le K ℓ q) (p_ov K ℓ K) b₀ y

/-- **A fixed linear side** `V_{G,β}`: the base position and the binary prefix levels of the product. -/
theorem stacks_fixed {T : ι → 𝒢 → ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} (hT : ∀ i G, Lt (T i G) Θ J K) {L : ℕ}
    (hL : K ≤ 2 ^ L) (V : 𝒢 → ℬ → LV d l w) {E : ℝ} (hE : ∑ G, ∑ β, ‖V G β‖ ^ 2 ≤ E) :
    Stacks U b K (fun i G β s => T i G s (V G β)) (L + 1) (Fintype.card ι * ((Θ ^ 2 + J ^ 2) * E)) := by
  have hE0 : 0 ≤ E := (sum_nonneg fun G _ => sum_nonneg fun β _ => sq_nonneg ‖V G β‖).trans hE
  refine ⟨Option (Fin L), inferInstance, fun c n => c.elim 0 fun ℓ => qs ℓ n, fun c n => c.elim 1 fun ℓ => be ℓ n,
    fun i G β c j => c.elim (if j = 0 then T i G (b β) (V G β) else 0) fun ℓ =>
      T i G (b β + pr K ℓ j) (V G β) - T i G (b β + pl K ℓ j) (V G β), ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (by rw [Fintype.card_option, Fintype.card_fin])
  · rintro (_ | ℓ) n hn
    · exact (Nat.zero_le n).trans_lt hn
    · exact (qs_le ℓ n).trans_lt hn
  · rintro (_ | ℓ) n
    · exact Or.inr rfl
    · exact be_cases ℓ n
  · intro i G β s m hs hs' _
    obtain ⟨n, hn⟩ : ∃ n, n = s - b β := ⟨_, rfl⟩
    have hsn : s = b β + n := by omega
    have hnK : n < K := by omega
    refine congrArg _ ?_
    refine Eq.trans ?_ (Fintype.sum_option _).symm
    show T i G s (V G β) = (1 : ℂ) • (if (0 : ℕ) = 0 then T i G (b β) (V G β) else 0) + ∑ ℓ : Fin L, be ℓ (s - b β) •
      (T i G (b β + pr K ℓ (qs ℓ (s - b β))) (V G β) - T i G (b β + pl K ℓ (qs ℓ (s - b β))) (V G β))
    rw [← hn]
    have h1 := prefix_sum (fun n => T i G (b β + n) (V G β)) (hnK.trans_le hL)
    have h2 : T i G (b β + n) (V G β) = T i G (b β) (V G β) + ∑ ℓ ∈ range L, be ℓ n •
        (T i G (b β + hi ℓ (qs ℓ n)) (V G β) - T i G (b β + lo ℓ (qs ℓ n)) (V G β)) := h1
    rw [if_pos rfl, one_smul, hsn, h2, sum_range fun ℓ => be ℓ n •
      (T i G (b β + hi ℓ (qs ℓ n)) (V G β) - T i G (b β + lo ℓ (qs ℓ n)) (V G β))]
    refine congrArg _ (sum_congr rfl fun ℓ _ => ?_)
    by_cases h : be ℓ n = 0
    · rw [h, zero_smul, zero_smul]
    · have h3 : hi ℓ (qs ℓ n) ≤ K := (hi_le h).trans hnK.le
      rw [pr_in h3, pl_in h3]
  · have hG : ∀ A : ℝ, ∑ G, ∑ β, A ^ 2 * ‖V G β‖ ^ 2 ≤ A ^ 2 * E := by
      intro A
      have e : ∑ G, ∑ β, A ^ 2 * ‖V G β‖ ^ 2 = A ^ 2 * ∑ G, ∑ β, ‖V G β‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun G _ => (mul_sum _ _ _).symm
      rw [e]
      exact mul_le_mul_of_nonneg_left hE (sq_nonneg A)
    rintro (_ | ℓ)
    · refine band_pay fun i => ?_
      show ∑ G, ∑ β, ∑ j ∈ range K, ‖if j = 0 then T i G (b β) (V G β) else 0‖ ^ 2 ≤ (Θ ^ 2 + J ^ 2) * E
      refine le_trans (sum_le_sum fun G _ => sum_le_sum fun β _ => ?_)
        ((hG Θ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg J)) hE0))
      refine (sum_zero_pos K (T i G (b β) (V G β))).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hT i G).le _ _) 2
    · refine band_pay fun i => ?_
      show ∑ G, ∑ β, ∑ j ∈ range K, ‖T i G (b β + pr K ℓ j) (V G β) - T i G (b β + pl K ℓ j) (V G β)‖ ^ 2 ≤
        (Θ ^ 2 + J ^ 2) * E
      refine le_trans (sum_le_sum fun G _ => sum_le_sum fun β _ => ?_)
        ((hG J).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg Θ)) hE0))
      rw [← mul_pow]
      exact level_jump (hT i G) (b β) ℓ (V G β)

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.4 (pp. 60–61): the rolling input

"For a rolling input write `W_s = T_s (Z_{G,s} - Z_{G,u_b})`.  Its increments split exactly as
`W_t - W_r = T_t (Z_{G,t} - Z_{G,r}) + (T_t - T_r)(Z_{G,r} - Z_{G,u_b})`.  The first term is bounded directly by Lemma 7.3.  For
the second term, also expand `[u_b, r]` by binary prefix intervals in a common window of `O(K)` depths."

* `VarB Use Z C` — the conclusion of Lemma 7.3 for the outputs `Z`; `varB_73`, `varB_shared` — it holds for coarse outputs;
* `Cg Use G n` — the restriction to the certified cells of depth `n`;
* `ro0`, `ro1`, `roX`, `ro2` — the fixed functions: the base position, the first term, the inner increments restricted to
  whole certified cells, and the second term;
* `win_energy` — the increments of one length, over all blocks, in windows of bounded overlap;
* `ro2_energy` — the product-jump estimate for the fixed inputs `X`, summed over the outer positions;
* `ro_split` — on an actual use cell the increment is the sum of the fixed functions;
* **`stacks_rolling`** — the fixed stacks of a rolling input.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero

noncomputable section

variable {d : ℕ} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]

/-! ### The conclusion of Lemma 7.3 -/

/-- **The conclusion of Lemma 7.3** for the outputs `Z G n`, at the unions of all certified cells. -/
def VarB (Use : 𝒢 → ℕ → ℤ → Prop) (Z : 𝒢 → ℕ → LV d l w) (C : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r t : κ → ℕ) (M : ℕ), 1 ≤ M → (∀ k, r k ≤ t k) → Ov r t M →
    ∑ G, ∑ k, ‖Cu d l w (t k) {m | Use G (t k) m} (Z G (t k) - Z G (r k))‖ ^ 2 ≤ M * C

/-- **Coarse outputs of (14)**: Lemma 7.3. -/
theorem varB_73 {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {Use : 𝒢 → ℕ → ℤ → Prop}
    {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm D : ℝ} (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)}
    {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} (hF : ∀ a j, Fam l w D (mk a j) birth φ α)
    (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm) {v : 𝒜 → List (ℕ × Bool)} {m : ℕ}
    (hv : ∀ a, (v a).length ≤ m) (F : LV d l w) :
    VarB Use (fun G n => ∑ a, θ a • Zg hΦ (bm a) (mk a) (v a) F G n)
      ((∑ a, ‖θ a‖) ^ 2 * (2 * (vwD D (m + 1) * ‖F‖) ^ 2)) := by
  intro κ _ r t M hM hrt hov
  refine le_trans (lemma_7_3 hw hD hΦ θ hF hS hv hM hrt hov (E := fun G k => {i | Use G (t k) i})
    (fun G k i hi => hi) F) (le_of_eq ?_)
  ring

/-- **Shared histories**, with a single group: Lemma 7.3 without the group sum. -/
theorem varB_shared {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {Use : Fin 1 → ℕ → ℤ → Prop} {D : ℝ}
    (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ a j, Fam l w D (mk a j) birth φ α) {Act : ℕ → Set ℤ} (hA : ∀ n m, m / 2 ∈ Act n → m ∈ Act (n + 1))
    {v : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hv : ∀ a, (v a).length ≤ m) (F : LV d l w) :
    VarB Use (fun _ n => ∑ a, θ a • Zs hΦ Act (mk a) (v a) F n)
      ((∑ a, ‖θ a‖) ^ 2 * (vwD D (m + 1) * ‖F‖) ^ 2) := by
  intro κ _ r t M hM hrt hov
  rw [Fin.sum_univ_one]
  refine le_trans (lemma_7_3_shared hw hD hΦ θ hF hA hv hM hrt hov (fun k => {i | Use 0 (t k) i}) F) (le_of_eq ?_)
  ring

/-! ### The fixed functions -/

section Fixed

variable (Use : 𝒢 → ℕ → ℤ → Prop) (Z : 𝒢 → ℕ → LV d l w) (T : ℕ → LV d l w →L[ℂ] LV d l w)

/-- Restriction to the certified cells of depth `n`. -/
def Cg (G : 𝒢) (n : ℕ) : LV d l w →L[ℂ] LV d l w := Cu d l w n {m | Use G n m}

/-- The base position. -/
def ro0 (G : 𝒢) (b₀ u₀ : ℕ) : LV d l w := Cg Use G b₀ (T b₀ (Z G b₀ - Z G u₀))

/-- The first term `T_t (Z_t - Z_r)`. -/
def ro1 (G : 𝒢) (b₀ K ℓ q : ℕ) : LV d l w :=
  Cg Use G (b₀ + pr K ℓ q) (T (b₀ + pr K ℓ q) (Z G (b₀ + pr K ℓ q) - Z G (b₀ + pl K ℓ q)))

/-- The inner fixed input `X = 1_Ω (Z_v - Z_a)`. -/
def roX (G : 𝒢) (u₀ N ℓ q : ℕ) : LV d l w :=
  Cg Use G (u₀ + pr N ℓ q) (Z G (u₀ + pr N ℓ q) - Z G (u₀ + pl N ℓ q))

/-- The second term `(T_t - T_r) X`, for the inner interval selected by `r`. -/
def ro2 (G : 𝒢) (b₀ u₀ K N ℓ ℓ' q : ℕ) : LV d l w :=
  be ℓ' (b₀ + pl K ℓ q - u₀) •
    (T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' (qs ℓ' (b₀ + pl K ℓ q - u₀))) -
      T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' (qs ℓ' (b₀ + pl K ℓ q - u₀))))

end Fixed

variable {Use : 𝒢 → ℕ → ℤ → Prop} {Z : 𝒢 → ℕ → LV d l w}

/-! ### Energies -/

section Energy

variable {ℬ : Type} [Fintype ℬ] {u : ℬ → ℕ} {N Mw : ℕ} {C : ℝ}

/-- **The increments of one length over all blocks**, in windows of overlap `Mw`. -/
theorem win_energy (hZ : VarB Use Z C) (hMw : 1 ≤ Mw) (hwin : Ov u (fun β => u β + N) Mw) {b' : ℬ → ℕ} {N' : ℕ}
    (h1 : ∀ β, u β ≤ b' β) (h2 : ∀ β, b' β + N' ≤ u β + N) (ℓ : ℕ) :
    ∑ G, ∑ β, ∑ q ∈ range N', ‖roX Use Z G (b' β) N' ℓ q‖ ^ 2 ≤ Mw * C := by
  have hov : Ov (fun p : ℬ × Fin N' => b' p.1 + pl N' ℓ p.2) (fun p : ℬ × Fin N' => b' p.1 + pr N' ℓ p.2) Mw := by
    refine ov_win hwin (fun β q _ => ⟨?_, ?_⟩) fun β q q' hne => ?_
    · show u β ≤ b' β + pl N' ℓ q
      exact (h1 β).trans (Nat.le_add_right _ _)
    · show b' β + pr N' ℓ q ≤ u β + N
      exact (Nat.add_le_add_left (pr_le N' ℓ q) _).trans (h2 β)
    · show b' β + pr N' ℓ q ≤ b' β + pl N' ℓ q' ∨ b' β + pr N' ℓ q' ≤ b' β + pl N' ℓ q
      rcases p_disj N' ℓ (fun e => hne (Fin.ext e) : (q : ℕ) ≠ q') with h | h
      · exact Or.inl (Nat.add_le_add_left h _)
      · exact Or.inr (Nat.add_le_add_left h _)
  have h3 := hZ (ℬ × Fin N') (fun p => b' p.1 + pl N' ℓ p.2) (fun p => b' p.1 + pr N' ℓ p.2) Mw hMw
    (fun p => Nat.add_le_add_left (pl_le_pr N' ℓ p.2) _) hov
  refine le_trans (le_of_eq (sum_congr rfl fun G _ => ?_)) h3
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  exact sum_congr rfl fun β _ => sum_range fun q => ‖roX Use Z G (b' β) N' ℓ q‖ ^ 2

variable {T : ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} {K : ℕ}

theorem cg_T (hT : Lt T Θ J K) (G : 𝒢) (n : ℕ) (y : LV d l w) : ‖Cg Use G n (T n y)‖ ^ 2 ≤ Θ ^ 2 * ‖Cg Use G n y‖ ^ 2 := by
  have e : Cg Use G n (T n y) = T n (Cg Use G n y) := (hT.loc n n le_rfl {m | Use G n m} y).symm
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT.le n _) 2

theorem ro1_le (hT : Lt T Θ J K) (G : 𝒢) (b₀ ℓ q : ℕ) :
    ‖ro1 Use Z T G b₀ K ℓ q‖ ^ 2 ≤ Θ ^ 2 * ‖roX Use Z G b₀ K ℓ q‖ ^ 2 := cg_T hT G _ _

/-- **The second term**: for a fixed inner input the product-jump estimate bounds the sum over the outer positions. -/
theorem ro2_energy (hT : Lt T Θ J K) (G : 𝒢) {b₀ u₀ : ℕ} (hub : u₀ ≤ b₀) (h : b₀ + K ≤ u₀ + N)
    (ℓ ℓ' : ℕ) :
    ∑ q ∈ range K, ‖ro2 Use Z T G b₀ u₀ K N ℓ ℓ' q‖ ^ 2 ≤ J ^ 2 * ∑ q' ∈ range N, ‖roX Use Z G u₀ N ℓ' q'‖ ^ 2 := by
  have h1 : ∀ q ∈ range K, ‖ro2 Use Z T G b₀ u₀ K N ℓ ℓ' q‖ ^ 2 ≤ ∑ q' ∈ range N,
      ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' q') - T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' q')‖ ^ 2 := by
    intro q hq
    have hK : 0 < K := (Nat.zero_le q).trans_lt (mem_range.1 hq)
    have h2 := pl_lt hK ℓ q
    have h3 := qs_le ℓ' (b₀ + pl K ℓ q - u₀)
    have h4 : qs ℓ' (b₀ + pl K ℓ q - u₀) ∈ range N := mem_range.2 (by omega)
    have h5 : ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' (qs ℓ' (b₀ + pl K ℓ q - u₀))) -
        T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' (qs ℓ' (b₀ + pl K ℓ q - u₀)))‖ ^ 2 ≤ ∑ q' ∈ range N,
          ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' q') - T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' q')‖ ^ 2 :=
      single_le_sum (f := fun q' => ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' q') -
        T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' q')‖ ^ 2) (fun _ _ => sq_nonneg _) h4
    refine le_trans ?_ h5
    unfold ro2
    rcases be_cases ℓ' (b₀ + pl K ℓ q - u₀) with h6 | h6
    · rw [h6, zero_smul, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · exact le_of_eq (by rw [h6, one_smul])
  calc ∑ q ∈ range K, ‖ro2 Use Z T G b₀ u₀ K N ℓ ℓ' q‖ ^ 2
      ≤ ∑ q ∈ range K, ∑ q' ∈ range N, ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' q') -
          T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' q')‖ ^ 2 := sum_le_sum h1
    _ = ∑ q' ∈ range N, ∑ q ∈ range K, ‖T (b₀ + pr K ℓ q) (roX Use Z G u₀ N ℓ' q') -
          T (b₀ + pl K ℓ q) (roX Use Z G u₀ N ℓ' q')‖ ^ 2 := sum_comm
    _ ≤ ∑ q' ∈ range N, (J * ‖roX Use Z G u₀ N ℓ' q'‖) ^ 2 :=
        sum_le_sum fun q' _ => level_jump hT b₀ ℓ (roX Use Z G u₀ N ℓ' q')
    _ = J ^ 2 * ∑ q' ∈ range N, ‖roX Use Z G u₀ N ℓ' q'‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun q' _ => mul_pow _ _ _

end Energy

/-! ### The splitting on an actual use cell -/

section Split

variable {T : ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} {K N L L' : ℕ} {G : 𝒢} {s : ℕ} {m : ℤ}

/-- **The increments of a rolling input on a use cell** `m` of depth `s`.  `hin` says that the restrictions to certified
cells of depth at most `s` are invisible on this cell. -/
theorem ro_split (hT : Lt T Θ J K)
    (hin : ∀ n, n ≤ s → ∀ F : LV d l w, Cu d l w s {m} (Cg Use G n F) = Cu d l w s {m} F) {b₀ u₀ : ℕ} (hub : u₀ ≤ b₀)
    (hN : b₀ + K ≤ u₀ + N) (hL' : N ≤ 2 ^ L') {ℓ q : ℕ} (hq : hi ℓ q < K) (hqs : b₀ + hi ℓ q ≤ s) :
    Cu d l w s {m} (T (b₀ + hi ℓ q) (Z G (b₀ + hi ℓ q) - Z G u₀) - T (b₀ + lo ℓ q) (Z G (b₀ + lo ℓ q) - Z G u₀)) =
      Cu d l w s {m} (ro1 Use Z T G b₀ K ℓ q + ∑ ℓ' : Fin L', ro2 Use Z T G b₀ u₀ K N ℓ ℓ' q) := by
  have hlh := lo_lt_hi ℓ q
  have e1 : pr K ℓ q = hi ℓ q := pr_in hq.le
  have e2 : pl K ℓ q = lo ℓ q := pl_in hq.le
  obtain ⟨t, ht⟩ : ∃ t, t = b₀ + hi ℓ q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = b₀ + lo ℓ q := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = r - u₀ := ⟨_, rfl⟩
  have hrt : r ≤ t := by omega
  have hts : t ≤ s := by omega
  have hrn : u₀ + n = r := by omega
  have hnN : n < N := by omega
  -- the first term
  have h1 : Cu d l w s {m} (ro1 Use Z T G b₀ K ℓ q) = Cu d l w s {m} (T t (Z G t - Z G r)) := by
    unfold ro1
    rw [e1, e2, ← ht, ← hr]
    exact hin t hts _
  -- the inner prefix decomposition
  have h2 : Z G r - Z G u₀ = ∑ ℓ' ∈ range L', be ℓ' n • (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))) := by
    have h3 := prefix_sum (fun n => Z G (u₀ + n)) (hnN.trans_le hL')
    have h4 : Z G (u₀ + n) = Z G (u₀) + ∑ ℓ' ∈ range L', be ℓ' n •
        (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))) := h3
    rw [hrn] at h4
    rw [h4, add_sub_cancel_left]
  -- the second term
  have h5 : ∀ ℓ', Cu d l w s {m} (ro2 Use Z T G b₀ u₀ K N ℓ ℓ' q) = Cu d l w s {m} (be ℓ' n •
      (T t (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))) -
        T r (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))))) := by
    intro ℓ'
    unfold ro2
    rw [e1, e2, ← ht, ← hr, ← hn]
    by_cases h : be ℓ' n = 0
    · rw [h, zero_smul, zero_smul]
    · have h6 := hi_le h
      have h7 : hi ℓ' (qs ℓ' n) ≤ N := h6.trans hnN.le
      unfold roX
      rw [pr_in h7, pl_in h7]
      obtain ⟨v, hv⟩ : ∃ v, v = u₀ + hi ℓ' (qs ℓ' n) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n)) := ⟨_, rfl⟩
      have hvr : v ≤ r := by omega
      rw [← hy, ← hv]
      have e3 : T t (Cg Use G v y) - T r (Cg Use G v y) = Cg Use G v (T t y - T r y) := by
        have e4 : T t (Cg Use G v y) = Cg Use G v (T t y) := hT.loc t v (hvr.trans hrt) {m | Use G v m} y
        have e5 : T r (Cg Use G v y) = Cg Use G v (T r y) := hT.loc r v hvr {m | Use G v m} y
        rw [e4, e5, ← map_sub]
      rw [e3, map_smul, map_smul, hin v (hvr.trans (hrt.trans hts))]
  rw [← ht, ← hr]
  have h8 : T t (Z G t - Z G u₀) - T r (Z G r - Z G u₀) =
      T t (Z G t - Z G r) + (T t (Z G r - Z G u₀) - T r (Z G r - Z G u₀)) := by
    have e6 : Z G t - Z G u₀ = (Z G t - Z G r) + (Z G r - Z G u₀) := by abel
    rw [e6, map_add]
    abel
  have h9 : T t (Z G r - Z G u₀) - T r (Z G r - Z G u₀) = ∑ ℓ' ∈ range L', be ℓ' n •
      (T t (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))) -
        T r (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n)))) := by
    rw [h2, map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ' _ => ?_
    rw [map_smul, map_smul, smul_sub]
  rw [h8, h9, map_add, map_add, h1, map_sum, map_sum]
  refine congrArg _ ?_
  rw [sum_range fun ℓ' => Cu d l w s {m} (be ℓ' n •
    (T t (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n))) -
      T r (Z G (u₀ + hi ℓ' (qs ℓ' n)) - Z G (u₀ + lo ℓ' (qs ℓ' n)))))]
  exact sum_congr rfl fun ℓ' _ => (h5 ℓ').symm

end Split

/-! ### The stacks of a rolling input -/

section Main

variable {ι : Type*} [Fintype ι] {ℬ : Type} [Fintype ℬ] {U : 𝒢 → ℕ → Set ℤ} {b u : ℬ → ℕ} {K N L L' Mw : ℕ}
  {T : ι → 𝒢 → ℕ → LV d l w →L[ℂ] LV d l w} {Θ J C : ℝ}

/-- **A rolling input** `T_s (Z_{G,s} - Z_{G,u_β})`.  The blocks are `[b β, b β + K)`, the pre-depths `u β`, and the windows
`[u β, u β + N]` have overlap at most `Mw`. -/
theorem stacks_rolling (hT : ∀ i G, Lt (T i G) Θ J K) (hZ : VarB Use Z C) (hMw : 1 ≤ Mw) (hub : ∀ β, u β ≤ b β)
    (hN : ∀ β, b β + K ≤ u β + N) (hwin : Ov u (fun β => u β + N) Mw) (hL : K ≤ 2 ^ L) (hL' : N ≤ 2 ^ L')
    (hU : ∀ G s m, m ∈ U G s → Use G s m)
    (hcert : ∀ G r t, r ≤ t → ∀ x, Use G t (gi l w t x) → Use G r (gi l w r x)) :
    Stacks U b K (fun i G β s => T i G s (Z G s - Z G (u β))) (L * (L' + 1) + 1)
      (Fintype.card ι * ((Θ ^ 2 + J ^ 2) * (Mw * C))) := by
  -- the energies
  have hbase : ∑ G, ∑ β, ‖Cg Use G (b β) (Z G (b β) - Z G (u β))‖ ^ 2 ≤ Mw * C :=
    hZ ℬ u b Mw hMw hub (ov_one hwin fun β => ⟨le_rfl, (Nat.le_add_right _ K).trans (hN β)⟩)
  have hE0 : 0 ≤ Mw * C := (sum_nonneg fun G _ => sum_nonneg fun β _ =>
    sq_nonneg ‖Cg Use G (b β) (Z G (b β) - Z G (u β))‖).trans hbase
  have hΘ : Θ ^ 2 * (Mw * C) ≤ (Θ ^ 2 + J ^ 2) * (Mw * C) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg J)) hE0
  have hJ : J ^ 2 * (Mw * C) ≤ (Θ ^ 2 + J ^ 2) * (Mw * C) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg Θ)) hE0
  have pull : ∀ (A : ℝ) (x : 𝒢 → ℬ → ℝ), ∑ G, ∑ β, A * x G β = A * ∑ G, ∑ β, x G β := by
    intro A x
    rw [mul_sum]
    exact sum_congr rfl fun G _ => (mul_sum _ _ _).symm
  refine ⟨Option (Fin L × Option (Fin L')), inferInstance, fun c n => c.elim 0 fun p => qs p.1 n,
    fun c n => c.elim 1 fun p => be p.1 n,
    fun i G β c j => c.elim (if j = 0 then ro0 Use Z (T i G) G (b β) (u β) else 0) fun p =>
      p.2.elim (ro1 Use Z (T i G) G (b β) K p.1 j) fun ℓ' => ro2 Use Z (T i G) G (b β) (u β) K N p.1 ℓ' j,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin])
  · rintro (_ | p) n hn
    · exact (Nat.zero_le n).trans_lt hn
    · exact (qs_le p.1 n).trans_lt hn
  · rintro (_ | p) n
    · exact Or.inr rfl
    · exact be_cases p.1 n
  · -- the representation on a use cell
    intro i G β s m hs hs' hm
    have hin : ∀ n, n ≤ s → ∀ F : LV d l w, Cu d l w s {m} (Cg Use G n F) = Cu d l w s {m} F := by
      intro n hn F
      refine cell_inner (fun x hx => ?_) F
      refine hcert G n s hn x ?_
      rw [hx]
      exact hU G s m hm
    obtain ⟨n, hn⟩ : ∃ n, n = s - b β := ⟨_, rfl⟩
    have hsn : b β + n = s := by omega
    have hnK : n < K := by omega
    -- the sum over the configurations
    have hc : ∑ c : Option (Fin L × Option (Fin L')), (c.elim 1 fun p => be p.1 (s - b β) : ℂ) •
        (c.elim (if (c.elim 0 fun p => qs p.1 (s - b β) : ℕ) = 0 then ro0 Use Z (T i G) G (b β) (u β) else 0) fun p =>
          p.2.elim (ro1 Use Z (T i G) G (b β) K p.1 (c.elim 0 fun p => qs p.1 (s - b β))) fun ℓ' =>
            ro2 Use Z (T i G) G (b β) (u β) K N p.1 ℓ' (c.elim 0 fun p => qs p.1 (s - b β)) : LV d l w) =
        ro0 Use Z (T i G) G (b β) (u β) + ∑ ℓ : Fin L, be ℓ n • (ro1 Use Z (T i G) G (b β) K ℓ (qs ℓ n) +
          ∑ ℓ' : Fin L', ro2 Use Z (T i G) G (b β) (u β) K N ℓ ℓ' (qs ℓ n)) := by
      rw [Fintype.sum_option, ← hn]
      refine congrArg₂ (· + ·) ?_ ?_
      · show (1 : ℂ) • (if (0 : ℕ) = 0 then ro0 Use Z (T i G) G (b β) (u β) else 0) = ro0 Use Z (T i G) G (b β) (u β)
        rw [if_pos rfl, one_smul]
      · refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun ℓ _ => ?_)
        rw [Fintype.sum_option, smul_add, smul_sum]
        first
          | done
          | rfl
    have hW : Cu d l w s {m} (T i G s (Z G s - Z G (u β))) = Cu d l w s {m} (ro0 Use Z (T i G) G (b β) (u β) +
        ∑ ℓ : Fin L, be ℓ n • (ro1 Use Z (T i G) G (b β) K ℓ (qs ℓ n) +
          ∑ ℓ' : Fin L', ro2 Use Z (T i G) G (b β) (u β) K N ℓ ℓ' (qs ℓ n))) := by
      have h1 := prefix_sum (fun n => T i G (b β + n) (Z G (b β + n) - Z G (u β))) (hnK.trans_le hL)
      have h2 : T i G (b β + n) (Z G (b β + n) - Z G (u β)) = T i G (b β) (Z G (b β) - Z G (u β)) +
          ∑ ℓ ∈ range L, be ℓ n • (T i G (b β + hi ℓ (qs ℓ n)) (Z G (b β + hi ℓ (qs ℓ n)) - Z G (u β)) -
            T i G (b β + lo ℓ (qs ℓ n)) (Z G (b β + lo ℓ (qs ℓ n)) - Z G (u β))) := h1
      have h3 : Cu d l w s {m} (ro0 Use Z (T i G) G (b β) (u β)) =
          Cu d l w s {m} (T i G (b β) (Z G (b β) - Z G (u β))) := hin (b β) hs _
      rw [hsn] at h2
      rw [h2, map_add, map_add, h3, map_sum, map_sum]
      refine congrArg _ ?_
      rw [sum_range fun ℓ => Cu d l w s {m} (be ℓ n • (T i G (b β + hi ℓ (qs ℓ n)) (Z G (b β + hi ℓ (qs ℓ n)) -
        Z G (u β)) - T i G (b β + lo ℓ (qs ℓ n)) (Z G (b β + lo ℓ (qs ℓ n)) - Z G (u β))))]
      refine sum_congr rfl fun ℓ _ => ?_
      by_cases h : be ℓ n = 0
      · rw [h, zero_smul, zero_smul]
      · have h4 := hi_le h
        rw [map_smul, map_smul, ro_split (hT i G) hin (hub β) (hN β) hL' (h4.trans_lt hnK)
          (by omega : b β + hi ℓ (qs ℓ n) ≤ s)]
    exact hW.trans (congrArg _ hc.symm)
  · -- the energies of the configurations
    rintro (_ | ⟨ℓ, _ | ℓ'⟩)
    · refine band_pay fun i => ?_
      show ∑ G, ∑ β, ∑ j ∈ range K, ‖if j = 0 then ro0 Use Z (T i G) G (b β) (u β) else 0‖ ^ 2 ≤
        (Θ ^ 2 + J ^ 2) * (Mw * C)
      refine le_trans ?_ hΘ
      calc ∑ G, ∑ β, ∑ j ∈ range K, ‖if j = 0 then ro0 Use Z (T i G) G (b β) (u β) else 0‖ ^ 2
          ≤ ∑ G, ∑ β, Θ ^ 2 * ‖Cg Use G (b β) (Z G (b β) - Z G (u β))‖ ^ 2 :=
            sum_le_sum fun G _ => sum_le_sum fun β _ =>
              (sum_zero_pos K (ro0 Use Z (T i G) G (b β) (u β))).trans (cg_T (hT i G) G (b β) _)
        _ = Θ ^ 2 * ∑ G, ∑ β, ‖Cg Use G (b β) (Z G (b β) - Z G (u β))‖ ^ 2 := pull _ _
        _ ≤ Θ ^ 2 * (Mw * C) := mul_le_mul_of_nonneg_left hbase (sq_nonneg Θ)
    · refine band_pay fun i => ?_
      show ∑ G, ∑ β, ∑ j ∈ range K, ‖ro1 Use Z (T i G) G (b β) K ℓ j‖ ^ 2 ≤ (Θ ^ 2 + J ^ 2) * (Mw * C)
      refine le_trans ?_ hΘ
      calc ∑ G, ∑ β, ∑ j ∈ range K, ‖ro1 Use Z (T i G) G (b β) K ℓ j‖ ^ 2
          ≤ ∑ G, ∑ β, Θ ^ 2 * ∑ j ∈ range K, ‖roX Use Z G (b β) K ℓ j‖ ^ 2 :=
            sum_le_sum fun G _ => sum_le_sum fun β _ => by
              rw [mul_sum]
              exact sum_le_sum fun j _ => ro1_le (hT i G) G (b β) ℓ j
        _ = Θ ^ 2 * ∑ G, ∑ β, ∑ j ∈ range K, ‖roX Use Z G (b β) K ℓ j‖ ^ 2 := pull _ _
        _ ≤ Θ ^ 2 * (Mw * C) := mul_le_mul_of_nonneg_left (win_energy hZ hMw hwin hub hN ℓ) (sq_nonneg Θ)
    · refine band_pay fun i => ?_
      show ∑ G, ∑ β, ∑ j ∈ range K, ‖ro2 Use Z (T i G) G (b β) (u β) K N ℓ ℓ' j‖ ^ 2 ≤ (Θ ^ 2 + J ^ 2) * (Mw * C)
      refine le_trans ?_ hJ
      calc ∑ G, ∑ β, ∑ j ∈ range K, ‖ro2 Use Z (T i G) G (b β) (u β) K N ℓ ℓ' j‖ ^ 2
          ≤ ∑ G, ∑ β, J ^ 2 * ∑ q' ∈ range N, ‖roX Use Z G (u β) N ℓ' q'‖ ^ 2 :=
            sum_le_sum fun G _ => sum_le_sum fun β _ => ro2_energy (hT i G) G (hub β) (hN β) ℓ ℓ'
        _ = J ^ 2 * ∑ G, ∑ β, ∑ q' ∈ range N, ‖roX Use Z G (u β) N ℓ' q'‖ ^ 2 := pull _ _
        _ ≤ J ^ 2 * (Mw * C) := mul_le_mul_of_nonneg_left
            (win_energy hZ hMw hwin (b' := u) (N' := N) (fun _ => le_rfl) (fun _ => le_rfl) ℓ') (sq_nonneg J)

end Main

end

end TrilinearHilbert.Manuscript.Side

/-!
# Lemma 7.4 (pp. 60–61): side stacks

Fix a transfer step.  The two time-dependent side inputs of the near-band terms (15) are, at a use of depth `s` in the block
`[b, b + K)`,

* the banded input `A^p_a D_{a,s} S_{a,G,s}`: a band of the helper projections applied to a product of helper averages and
  to the whole side state;
* the untouched input `S_{b,G,s}`.

* `SideC` — the side components of Section 7.3: a basic-`U` slot, where the whole current output is a side, with the current
  square bound; and a basic-`B` slot, where the side is the rolling side `Z_{G,s} - Z_{G,u_b}` plus the blockwise constant
  linear side `V_{G,b}` with the square bound (17); the outputs `Z` satisfy the conclusion of Lemma 7.3;
* `nst L L'` — the number of configurations; it depends only on the numbers of binary lengths;
* `side_stacks` — fixed stacks for `T_s S_{G,b,s}`, `T_s` a coupled average of products;
* **`lemma_7_4`** — both inputs at once: the energies (18), with the factor `P + 1` for the banded side only;
* `stacks_cut` — subsequent cuts of the summation set change neither the functions nor the bounds;
* **`jw_small`** — the loss of the product-jump estimate is a small overhead.
-/

namespace TrilinearHilbert.Manuscript.Side

open Finset MeasureTheory
open MeanZero
open Catalog (Nest band)

noncomputable section

variable {d : ℕ} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {ℬ : Type} [Fintype ℬ]

/-- **Cuts of the summation set**: the same fixed functions represent the inputs at the remaining uses. -/
theorem stacks_cut {ι : Type*} [Fintype ι] {U U' : 𝒢 → ℕ → Set ℤ} {b : ℬ → ℕ} {K : ℕ}
    {W : ι → 𝒢 → ℬ → ℕ → LV d l w} {nc : ℕ} {En : ℝ} (hU : ∀ G s, U' G s ⊆ U G s) (h : Stacks U b K W nc En) :
    Stacks U' b K W nc En := by
  obtain ⟨𝒞, _, pos, e, f, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝒞, inferInstance, pos, e, f, h1, h2, h3, fun i G β s m hs hs' hm => h4 i G β s m hs hs' (hU G s hm), h5⟩

/-- **The side components**, with energies at most `E₀`.  `U` are the actual use cells, `Use` the certificates. -/
inductive SideC (U : 𝒢 → ℕ → Set ℤ) (Use : 𝒢 → ℕ → ℤ → Prop) (b u : ℬ → ℕ) (K Mw : ℕ) (E₀ : ℝ) :
    (𝒢 → ℬ → ℕ → LV d l w) → Prop
  /-- a basic-`U` slot: the current outputs, with the current group square bound -/
  | basicU (Z : 𝒢 → ℕ → LV d l w)
      (hE : ∑ G, ∑ β, ∑ j ∈ range K, ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖ ^ 2 ≤ E₀) :
      SideC U Use b u K Mw E₀ fun G _ s => Z G s
  /-- a basic-`B` slot: the rolling side and the blockwise constant linear side -/
  | basicB (Z : 𝒢 → ℕ → LV d l w) (V : 𝒢 → ℬ → LV d l w) (C : ℝ) (hZ : VarB Use Z C) (hC : Mw * C ≤ E₀)
      (hV : ∑ G, ∑ β, ‖V G β‖ ^ 2 ≤ E₀) :
      SideC U Use b u K Mw E₀ fun G β s => (Z G s - Z G (u β)) + V G β

/-- The number of configurations. -/
def nst (L L' : ℕ) : ℕ := (L * (L' + 1) + 1) + (L + 1)

/-- The geometry of the blocks: blocks `[b β, b β + K)`, pre-depths `u β ≤ b β`, windows `[u β, u β + N]` of overlap at most
`Mw`, and the certificates. -/
structure Blocks (l w : ℝ) (U : 𝒢 → ℕ → Set ℤ) (Use : 𝒢 → ℕ → ℤ → Prop) (b u : ℬ → ℕ) (K N Mw L L' : ℕ) : Prop where
  one : 1 ≤ Mw
  pre : ∀ β, u β ≤ b β
  fit : ∀ β, b β + K ≤ u β + N
  win : Ov u (fun β => u β + N) Mw
  lenK : K ≤ 2 ^ L
  lenN : N ≤ 2 ^ L'
  /-- an actual use certifies its cell -/
  act : ∀ G s m, m ∈ U G s → Use G s m
  /-- certificates pass to the ancestors -/
  cert : ∀ G r t, r ≤ t → ∀ x, Use G t (gi l w t x) → Use G r (gi l w r x)

variable {U : 𝒢 → ℕ → Set ℤ} {Use : 𝒢 → ℕ → ℤ → Prop} {b u : ℬ → ℕ} {K N Mw L L' : ℕ}

/-- **Fixed stacks for one side component** under coupled averages of products.  The products may depend on the group. -/
theorem side_stacks {ι : Type*} [Fintype ι] (hB : Blocks l w U Use b u K N Mw L L') {S : 𝒢 → ℬ → ℕ → LV d l w} {E₀ : ℝ}
    (hS : SideC U Use b u K Mw E₀ S) {T : ι → 𝒢 → ℕ → LV d l w →L[ℂ] LV d l w} {Θ J : ℝ} (hT : ∀ i G, Lt (T i G) Θ J K) :
    Stacks U b K (fun i G β s => T i G s (S G β s)) (nst L L') (Fintype.card ι * ((Θ ^ 2 + J ^ 2) * E₀)) := by
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hΘJ : 0 ≤ Θ ^ 2 + J ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  cases hS with
  | basicU Z hE =>
    have hE0 : 0 ≤ E₀ := (sum_nonneg fun G _ => sum_nonneg fun β _ => sum_nonneg fun j _ =>
      sq_nonneg ‖Cu d l w (b β + j) (U G (b β + j)) (Z G (b β + j))‖).trans hE
    refine stacks_le (stacks_current hT Z hE) ?_ (mul_le_mul_of_nonneg_left ?_ hc)
    · unfold nst
      omega
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg J)) hE0
  | basicB Z V C hZ hC hV =>
    have h1 := stacks_le (stacks_rolling hT hZ hB.one hB.pre hB.fit hB.win hB.lenK hB.lenN hB.act hB.cert) le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hΘJ) hc)
    have h2 : Stacks U b K (fun i G β s => T i G s (V G β)) (L + 1) (Fintype.card ι * ((Θ ^ 2 + J ^ 2) * E₀)) :=
      stacks_fixed hT hB.lenK V hV
    exact stacks_congr (fun i G β s => (map_add (T i G s) (Z G s - Z G (u β)) (V G β)).symm) (stacks_add h1 h2)

/-- **Lemma 7.4 (Side stacks).**  `P n f` are the individual helper projections, nested in the depth `n` and local.  The
product `D_{a,s}` is the coupled average with weights `θ` of words of length at most `m`; the letters `ql 0, …, ql (R - 1)`
are the individual projections `Q_{a,1}, …, Q_{a,R}` of the filter being transferred (`R` is the number of pads, `P` in the
paper), and `band … R i` is their band number `i + 1`, including the terminal bands.  The energies are (18).

The filters of a leaf contain the ball filters of the current group; therefore the words `v G` and the letters `ql G` depend on the
group `G`.  The weights and the lengths do not. -/
theorem lemma_7_4 {𝓕 𝒜 : Type*} [Fintype 𝒜] (hB : Blocks l w U Use b u K N Mw L L')
    {P : ℕ → 𝓕 → LV d l w →L[ℂ] LV d l w} (hP : Nest P)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : 𝓕) (S : Set ℤ) (x : LV d l w), P n f (Cu d l w n' S x) = Cu d l w n' S (P n f x))
    (θ : 𝒜 → ℂ) (v : 𝒢 → 𝒜 → List (𝓕 × Bool)) {Θ : ℝ} (hθ : ∑ a, ‖θ a‖ ≤ Θ) {m : ℕ} (hv : ∀ G a, (v G a).length ≤ m)
    (ql : 𝒢 → ℕ → 𝓕) (R : ℕ) {Sa Sb : 𝒢 → ℬ → ℕ → LV d l w} {Ea Eb : ℝ} (hSa : SideC U Use b u K Mw Ea Sa)
    (hSb : SideC U Use b u K Mw Eb Sb) :
    Stacks U b K (fun (i : Fin (R + 1)) G β s => band (fun p => P s (ql G p)) R i (Tw θ (v G) P s (Sa G β s))) (nst L L')
        (((R : ℝ) + 1) * (((2 * Θ) ^ 2 + (2 * Θ * jw K (m + 1)) ^ 2) * Ea)) ∧
      Stacks U b K (fun (_ : Fin 1) G β s => Sb G β s) (nst L L') Eb := by
  constructor
  · have h1 := side_stacks (ι := Fin (R + 1)) hB hSa (T := fun i G => Tw (bθ θ i) (bw (ql G) R (v G) i) P)
      (fun i G => band_lt hP hloc θ (v G) hθ (hv G) (ql G) R K i)
    have hc : ((Fintype.card (Fin (R + 1)) : ℕ) : ℝ) = (R : ℝ) + 1 := by
      rw [Fintype.card_fin]
      exact Nat.cast_succ R
    rw [hc] at h1
    exact stacks_congr (fun i G β s => band_words θ (v G) (ql G) R (Nat.lt_succ_iff.1 i.isLt) s (Sa G β s)) h1
  · have h1 := side_stacks (ι := Fin 1) hB hSb (T := fun _ _ _ => ContinuousLinearMap.id ℂ (LV d l w))
      (fun _ _ => one_lt K)
    refine stacks_le h1 le_rfl (le_of_eq ?_)
    rw [Fintype.card_fin]
    norm_num

/-! ### The size of the loss -/

/-- **The product-jump loss is a small overhead**: with `y = A log(2k)`, if `m ≤ y` and `1 + L_K ≤ e^y`, then the constant
is at most `exp(2 y²)`. -/
theorem jw_small {K m : ℕ} {y : ℝ} (hy : 1 ≤ y) (hm : (m : ℝ) ≤ y) (hK : 1 + dyadicLength K ≤ Real.exp y) :
    jw K m ≤ Real.exp (2 * y ^ 2) := by
  have h0 : (0 : ℝ) ≤ 1 + dyadicLength K := by linarith [paper_L_nonneg K]
  have h1 : (1 + dyadicLength K) ^ m ≤ Real.exp (y ^ 2) := by
    calc (1 + dyadicLength K) ^ m ≤ Real.exp y ^ m := pow_le_pow_left₀ h0 hK m
      _ = Real.exp ((m : ℝ) * y) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (y ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right hm (by linarith)
  have h2 : (m : ℝ) ≤ Real.exp (y ^ 2) := by
    have h3 : y ≤ y ^ 2 := by nlinarith
    linarith [Real.add_one_le_exp (y ^ 2)]
  calc jw K m ≤ m * (1 + dyadicLength K) ^ m := jw_le K m
    _ ≤ Real.exp (y ^ 2) * Real.exp (y ^ 2) :=
        mul_le_mul h2 h1 (pow_nonneg h0 m) (Real.exp_pos _).le
    _ = Real.exp (2 * y ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

end

end TrilinearHilbert.Manuscript.Side
