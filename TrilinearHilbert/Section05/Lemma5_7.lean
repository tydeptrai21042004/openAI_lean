/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_1
import TrilinearHilbert.Section05.Lemma5_7_Scales
import TrilinearHilbert.Section05.Proposition5_6

/-!
# Lemma 5.7: few active scales; paths for Proposition 5.8

## Contents

1. Section 5.5 (p. 37): the rolling square estimate
2. Lemma 5.7, last assertion, and Proposition 5.8 (p. 38): from the path count to the active collection
3. Lemma 5.7 (pp. 37–38): few active scales for a fixed triple
4. Lemma 5.7 (p. 37): the transposed norm bounds the form
-/

/-!
# Section 5.5 (p. 37): the rolling square estimate

"Rolling orthogonal projection differences give `∑ |I| ‖U_{e,I}‖² ≤ C (1 + K₀)² |R|`."

Here `U` is the difference of the delayed and the current fit on a cell.  The estimate is proved from the
squared distances `dfc`: when a cell is refined and columns are added, the mean distance falls by at least the
mean square of the change of the fit, and the distances telescope over the depths.  This gives the factor
`K₀` in place of `(1 + K₀)²`.

* `refine_pyth` — Pythagoras for a longer list of columns;
* **`cell_energy`** — the change on one cell;
* `lev_mean`, `tele_le` — the sums over the levels;
* **`rolling_cells`** — the sum over any finite set of cells;
* **`rolling_use`** — the sum over the use intervals.
-/

namespace TrilinearHilbert.Manuscript.Ridge

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **More columns**: the distance falls by at least the square of the change of the fit. -/
theorem refine_pyth (x : E) {l₁ l₂ : List E} (h : List.Sublist l₁ l₂) (c : ℕ → ℂ) :
    defect x l₂ + ‖syn l₂ (fit x l₂) - syn l₁ c‖ ^ 2 ≤ cost x l₁ c := by
  obtain ⟨c', h1, h2⟩ := sub_lift h c
  have h3 := cost_split (fit_isFit x l₂) c'
  have h4 : cost x l₂ c' = cost x l₁ c := by
    unfold cost
    rw [h1, h2]
  rw [h4, syn_sub l₂ c' (fit x l₂), h1] at h3
  have h5 := coef_nonneg l₂ fun v => c' v - fit x l₂ v
  rw [norm_sub_rev]
  unfold defect
  linarith

end

end TrilinearHilbert.Manuscript.Ridge

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction LocalFit Ridge
open Decomposition (ν0)
open VonNeumann (nrm)

noncomputable section

/-! ### Means -/

theorem av_const (K : ℕ) (w : List Bool) (S : ℝ) : av K w (fun _ => S) = S := by
  refine av_fix (F := fun _ => S) (fun v => ?_) K
  rw [smul_eq_mul]
  ring

theorem av_add (K : ℕ) (w : List Bool) (F G : List Bool → ℝ) :
    av K w (fun u => F u + G u) = av K w F + av K w G := by
  unfold av
  rw [Finset.sum_add_distrib, smul_add]

variable {a r : ℝ} {f : ℝ → ℂ} {L : Bool → List Bool → List (ℝ → ℂ)} {B : ℝ} {Q K : ℕ}

/-! ### Lists -/

theorem Lists.app (hL : Lists L B Q) (t : Bool) (w : List Bool) : ∀ v : List Bool, L t w <+: L t (v ++ w)
  | [] => List.prefix_rfl
  | b :: v => (hL.app t w v).trans (hL.inh t b (v ++ w))

theorem Lists.desc (hL : Lists L B Q) (v w : List Bool) : List.Sublist (lst L w) (lst L (v ++ w)) :=
  (hL.app true w v).sublist.append (hL.app false w v).sublist

theorem Lists.col (hL : Lists L B Q) (hB : 1 ≤ B) (u : List Bool) : ∀ φ ∈ lst L u, φ ∈ ColB B := by
  intro φ hφ
  rcases List.mem_append.1 hφ with h | h
  · exact hL.pre u φ h
  · exact colB_mono hB (hL.ext u φ h)

theorem dlL_bound (hL : Lists L B Q) (hB : 1 ≤ B) (K : ℕ) (w : List Bool) :
    ∃ M : ℝ, ∀ y, ‖dlL a r f L K w y‖ ≤ M := by
  refine ⟨∑ v ∈ TreeFit.lev K, (lst L (v ++ w)).length *
    ((∑ j ∈ Finset.range (lst L (v ++ w)).length, ‖cf a r f (v ++ w) (lst L (v ++ w)) j‖) * B), fun y => ?_⟩
  unfold dlL
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (norm_indicator_le_norm_self _ _).trans ?_
  exact phys_sup (hL.col hB (v ++ w)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun j hj => Finset.single_le_sum (f := fun j => ‖cf a r f (v ++ w) (lst L (v ++ w)) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hj)) _

/-- The difference of the delayed and the current fit. -/
def rol (a r : ℝ) (f : ℝ → ℂ) (L : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (w : List Bool) : ℝ → ℂ :=
  fun y => dlL a r f L K w y - dlL a r f L 0 w y

theorem rol_meas (hL : Lists L B Q) (w : List Bool) : Measurable (rol a r f L K w) :=
  (dlL_meas hL.meas w).sub (dlL_meas hL.meas w)

theorem rol_mem (hL : Lists L B Q) (hB : 1 ≤ B) (w u : List Bool) :
    MemLp (nw a r u (rol a r f L K w)) 2 ν0 := by
  obtain ⟨M, hM⟩ := dlL_bound (a := a) (r := r) (f := f) hL hB K w
  obtain ⟨M', hM'⟩ := dlL_bound (a := a) (r := r) (f := f) hL hB 0 w
  refine MemLp.of_bound (nrm_meas (rol_meas hL w) _ _).aestronglyMeasurable (M + M') (ae_of_all _ fun y => ?_)
  exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM' _))

/-! ### One cell -/

/-- **The change of the fit on one cell** is controlled by the fall of the mean distance. -/
theorem cell_energy (hr : 0 < r) (mf : Measurable f) (hB : 1 ≤ B) (hL : Lists L B Q) {w : List Bool}
    (h0 : MemLp (nw a r w f) 2 ν0) (K : ℕ) :
    ∫ y, ‖nw a r w (rol a r f L K w) y‖ ^ 2 ∂ν0 ≤
      dfc a r f w (lst L w) - av K w fun u => dfc a r f u (lst L u) := by
  have hc := fun u => hL.col hB u
  obtain ⟨c, hcd⟩ : ∃ c, c = cf a r f w (lst L w) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ v ∈ Finset.range (lst L w).length, ‖c v‖ ^ 2 := ⟨_, rfl⟩
  -- the distance on the coarse cell
  have h1 : dfc a r f w (lst L w) = (∫ y, ‖nw a r w (resid f (lst L w) c) y‖ ^ 2 ∂ν0) + S := by
    rw [hS, ← cost_vec h0 (hc w) c, hcd]
    rfl
  have h2 := sq_av (resid_meas mf (hc w) c) (resid_mem h0 (hc w) c) K
  have h3 := sq_av (rol_meas (a := a) (r := r) (f := f) (K := K) hL w) (rol_mem hL hB w w) K
  -- the descendants
  have h4 : ∀ v ∈ TreeFit.lev K, dfc a r f (v ++ w) (lst L (v ++ w)) +
      ∫ y, ‖nw a r (v ++ w) (rol a r f L K w) y‖ ^ 2 ∂ν0 ≤
        (∫ y, ‖nw a r (v ++ w) (resid f (lst L w) c) y‖ ^ 2 ∂ν0) + S := by
    intro v hv
    have hm := mem_desc mf h0 v
    have h5 := refine_pyth (cls (nw a r (v ++ w) f)) ((hL.desc v w).map fun φ => cls (nw a r (v ++ w) φ)) c
    have h6 : cost (cls (nw a r (v ++ w) f)) (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L w)) c =
        (∫ y, ‖nw a r (v ++ w) (resid f (lst L w) c) y‖ ^ 2 ∂ν0) + S := by
      rw [hS]
      exact cost_vec hm (hc w) c
    have hp1 := phys_mem (hc w) c (ca a r (v ++ w)) (cr r (v ++ w))
    have hp2 := phys_mem (hc (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w))) (ca a r (v ++ w)) (cr r (v ++ w))
    have h7 : ‖syn (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L (v ++ w)))
        (cf a r f (v ++ w) (lst L (v ++ w))) -
          syn (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L w)) c‖ ^ 2 =
        ∫ y, ‖nw a r (v ++ w) (rol a r f L K w) y‖ ^ 2 ∂ν0 := by
      rw [syn_vec (hc (v ++ w)), syn_vec (hc w), cls_sub hp2 hp1, show (fun y => nrm (ca a r (v ++ w)) (cr r (v ++ w)) (phys (lst L (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w)))) y -
            nrm (ca a r (v ++ w)) (cr r (v ++ w)) (phys (lst L w) c) y) =
          nrm (ca a r (v ++ w)) (cr r (v ++ w)) (phys (lst L (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w)))) -
            nrm (ca a r (v ++ w)) (cr r (v ++ w)) (phys (lst L w) c) from rfl, cls_norm_sq (hp2.sub hp1)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))] with y hy
      have hp := cr_pos hr (v ++ w)
      obtain ⟨x, hx⟩ : ∃ x, x = ca a r (v ++ w) + cr r (v ++ w) * y := ⟨_, rfl⟩
      have hxv : x ∈ CC a r (v ++ w) := by
        rw [hx]
        constructor
        · have := mul_nonneg hp.le hy.1
          linarith
        · have := mul_lt_mul_of_pos_left hy.2 hp
          linarith
      have hxw : x ∈ CC a r ([] ++ w) := cc_suffix hr (List.suffix_append v w) hxv
      have k1 := dlL_on (f := f) (L := L) (K := K) hr hv hxv
      have k2 := dlL_on (f := f) (L := L) (K := 0) (v := []) hr (TreeFit.mem_lev.2 rfl) hxw
      have k3 : rol a r f L K w x = LocalFit.phys (lst L (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w))) x -
          LocalFit.phys (lst L w) c x := by
        show dlL a r f L K w x - dlL a r f L 0 w x = _
        rw [k1, k2, hcd]
        rfl
      show ‖LocalFit.phys (lst L (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w)))
          (ca a r (v ++ w) + cr r (v ++ w) * y) -
        LocalFit.phys (lst L w) c (ca a r (v ++ w) + cr r (v ++ w) * y)‖ ^ 2 =
          ‖rol a r f L K w (ca a r (v ++ w) + cr r (v ++ w) * y)‖ ^ 2
      rw [← hx, k3]
    have h8 : dfc a r f (v ++ w) (lst L (v ++ w)) +
        ‖syn (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L (v ++ w)))
          (cf a r f (v ++ w) (lst L (v ++ w))) -
            syn (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L w)) c‖ ^ 2 ≤
        cost (cls (nw a r (v ++ w) f)) (vec (ca a r (v ++ w)) (cr r (v ++ w)) (lst L w)) c := h5
    rw [h7, h6] at h8
    exact h8
  have h9 := av_mono (F := fun u => dfc a r f u (lst L u) + ∫ y, ‖nw a r u (rol a r f L K w) y‖ ^ 2 ∂ν0)
    (G := fun u => (∫ y, ‖nw a r u (resid f (lst L w) c) y‖ ^ 2 ∂ν0) + S) h4
  rw [av_add, av_add, av_const, h2, h3] at h9
  rw [h1]
  linarith

/-! ### The levels -/

/-- **The mean over descendants, summed over a level.** -/
theorem lev_mean (r : ℝ) (s : ℕ) : ∀ (K : ℕ) (F : List Bool → ℝ),
    ∑ w ∈ TreeFit.lev s, cr r w * av K w F = ∑ u ∈ TreeFit.lev (s + K), cr r u * F u
  | 0, F => Finset.sum_congr rfl fun w _ => by rw [av_zero]
  | K + 1, F => by
    have h1 : ∀ w ∈ TreeFit.lev s, cr r w * av (K + 1) w F =
        cr r w * av K w fun u => (1 / 2 : ℝ) • (F (false :: u) + F (true :: u)) := fun w _ => by
      rw [av_succ]
    rw [Finset.sum_congr rfl h1, lev_mean r s K]
    show _ = ∑ u ∈ TreeFit.lev (s + K + 1), cr r u * F u
    rw [TreeFit.lev_cons (s + K) fun u => cr r u * F u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cr_cons, cr_cons, smul_eq_mul]
    ring

/-- Telescoping with a shift. -/
theorem tele_le {Φ : ℕ → ℝ} (h0 : ∀ s, 0 ≤ Φ s) (M : ℕ) : ∀ K : ℕ,
    ∑ s ∈ Finset.range M, (Φ s - Φ (s + K)) ≤ ∑ s ∈ Finset.range K, Φ s
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty]
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    rw [Nat.add_zero, sub_self]
  | K + 1 => by
    have h1 := tele_le h0 M K
    have h2 : ∑ s ∈ Finset.range M, (Φ (s + K) - Φ (s + 1 + K)) = Φ (0 + K) - Φ (M + K) :=
      Finset.sum_range_sub' (fun s => Φ (s + K)) M
    have h3 : ∑ s ∈ Finset.range M, (Φ s - Φ (s + (K + 1))) =
        ∑ s ∈ Finset.range M, (Φ s - Φ (s + K)) + ∑ s ∈ Finset.range M, (Φ (s + K) - Φ (s + 1 + K)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e : s + (K + 1) = s + 1 + K := by omega
      rw [e]
      ring
    rw [h3, h2, Finset.sum_range_succ, Nat.zero_add]
    linarith [h0 (M + K)]

/-- The distance is at most the mass. -/
theorem dfc_le (u : List Bool) (l : List (ℝ → ℂ)) (h : MemLp (nw a r u f) 2 ν0) :
    dfc a r f u l ≤ ∫ y, ‖nw a r u f y‖ ^ 2 ∂ν0 := by
  refine (dfc_sub a r f u (List.nil_sublist l)).trans (le_of_eq ?_)
  rw [← cls_norm_sq h]
  exact defect_nil _

theorem nil_app_mem (mf : Measurable f) (h0 : MemLp (nw a r [] f) 2 ν0) (u : List Bool) :
    MemLp (nw a r u f) 2 ν0 := by
  have h := mem_desc mf h0 u
  rwa [List.append_nil] at h

/-- **The rolling square estimate**, over a finite set of cells. -/
theorem rolling_cells (hr : 0 < r) (mf : Measurable f) (hB : 1 ≤ B) (hL : Lists L B Q)
    (h0 : MemLp (nw a r [] f) 2 ν0) (K : ℕ) (W : Finset (List Bool)) :
    ∑ w ∈ W, cr r w * ∫ y, ‖nw a r w (rol a r f L K w) y‖ ^ 2 ∂ν0 ≤
      K * (r * ∫ y, ‖nw a r [] f y‖ ^ 2 ∂ν0) := by
  have hm := fun u => nil_app_mem mf h0 u
  obtain ⟨e, he⟩ : ∃ e : List Bool → ℝ, e = fun w =>
      cr r w * (dfc a r f w (lst L w) - av K w fun u => dfc a r f u (lst L u)) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, Φ = fun (s : ℕ) => ∑ w ∈ TreeFit.lev s, cr r w * dfc a r f w (lst L w) :=
    ⟨_, rfl⟩
  have h1 : ∀ w, cr r w * ∫ y, ‖nw a r w (rol a r f L K w) y‖ ^ 2 ∂ν0 ≤ e w := by
    intro w
    rw [he]
    exact mul_le_mul_of_nonneg_left (cell_energy hr mf hB hL (hm w) K) (cr_pos hr w).le
  have he0 : ∀ w, 0 ≤ e w := fun w => le_trans
    (mul_nonneg (cr_pos hr w).le (integral_nonneg fun _ => sq_nonneg _)) (h1 w)
  -- all cells of depth less than `M`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ w ∈ W, w.length < M := by
    refine ⟨W.sup List.length + 1, fun w hw => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := List.length) hw
  have h2 : ∑ w ∈ W, e w ≤ ∑ s ∈ Finset.range M, ∑ w ∈ TreeFit.lev s, e w := by
    have h3 : W ⊆ (Finset.range M).biUnion TreeFit.lev := fun w hw =>
      Finset.mem_biUnion.2 ⟨w.length, Finset.mem_range.2 (hM w hw), TreeFit.mem_lev.2 rfl⟩
    have h4 : ∑ w ∈ (Finset.range M).biUnion TreeFit.lev, e w =
        ∑ s ∈ Finset.range M, ∑ w ∈ TreeFit.lev s, e w := by
      refine Finset.sum_biUnion fun s _ s' _ hne => ?_
      refine Finset.disjoint_left.2 fun w hw hw' => hne ?_
      rw [← TreeFit.mem_lev.1 hw, ← TreeFit.mem_lev.1 hw']
    rw [← h4]
    exact Finset.sum_le_sum_of_subset_of_nonneg h3 fun w _ _ => he0 w
  have h5 : ∀ s, ∑ w ∈ TreeFit.lev s, e w = Φ s - Φ (s + K) := by
    intro s
    rw [hΦ]
    show _ = ∑ w ∈ TreeFit.lev s, cr r w * dfc a r f w (lst L w) -
      ∑ w ∈ TreeFit.lev (s + K), cr r w * dfc a r f w (lst L w)
    rw [← lev_mean r s K fun u => dfc a r f u (lst L u), ← Finset.sum_sub_distrib, he]
    exact Finset.sum_congr rfl fun w _ => mul_sub _ _ _
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => by
    rw [hΦ]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (cr_pos hr w).le (defect_nonneg _ _)
  have hr0 : cr r [] = r := by
    unfold cr
    rw [List.length_nil, pow_zero, mul_one]
  have hΦ1 : ∀ s, Φ s ≤ r * ∫ y, ‖nw a r [] f y‖ ^ 2 ∂ν0 := by
    intro s
    have h6 := lev_mean r 0 s fun u => ∫ y, ‖nw a r u f y‖ ^ 2 ∂ν0
    have h7 : TreeFit.lev 0 = {[]} := rfl
    rw [h7, Finset.sum_singleton, sq_av mf h0 s, hr0, Nat.zero_add] at h6
    rw [hΦ, h6]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (dfc_le w _ (hm w)) (cr_pos hr w).le
  calc ∑ w ∈ W, cr r w * ∫ y, ‖nw a r w (rol a r f L K w) y‖ ^ 2 ∂ν0 ≤ ∑ w ∈ W, e w :=
        Finset.sum_le_sum fun w _ => h1 w
    _ ≤ ∑ s ∈ Finset.range M, (Φ s - Φ (s + K)) := h2.trans (le_of_eq (Finset.sum_congr rfl fun s _ => h5 s))
    _ ≤ ∑ s ∈ Finset.range K, Φ s := tele_le hΦ0 M K
    _ ≤ ∑ _s ∈ Finset.range K, r * ∫ y, ‖nw a r [] f y‖ ^ 2 ∂ν0 := Finset.sum_le_sum fun s _ => hΦ1 s
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Use intervals -/

variable {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ}

/-- Different use intervals have different words. -/
theorem wd_inj (hr : 0 < r) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) {n n' : ℤ} (hn : n ∈ N)
    (hn' : n' ∈ N) {k k' : κ} (hk : k ∈ J n) (hk' : k' ∈ J n')
    (h : wd (dp n) (m n k) = wd (dp n') (m n' k')) : n = n' ∧ k = k' := by
  have h1 := congrArg List.length h
  rw [wd_length, wd_length] at h1
  have h2 := hC.inj n hn n' hn' h1
  subst h2
  refine ⟨rfl, ?_⟩
  have h3 := congrArg lIdx h
  rw [lIdx_wd _ (hR n hn k hk).1 (hR n hn k hk).2, lIdx_wd _ (hR n hn k' hk').1 (hR n hn k' hk').2] at h3
  by_contra hne
  have h4 := hC.disj n k k' hne
  have hq : 0 < q n := by
    rw [hC.size n hn]
    exact gs_pos hr _
  have h5 : A n k = A n k' := by rw [hC.pos n hn k hk, hC.pos n hn k' hk', h3]
  have h6 : A n k + q n / 2 ∈ Cl (A n k) (q n) := ⟨by linarith, by linarith⟩
  have h7 : A n k + q n / 2 ∈ Cl (A n k') (q n) := by
    rw [← h5]
    exact h6
  exact Set.disjoint_left.1 h4 h6 h7

/-- A sum over the use intervals as a sum over cells. -/
theorem sum_use (hr : 0 < r) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) (F : List Bool → ℝ) :
    ∃ W : Finset (List Bool), ∑ n ∈ N, ∑ k ∈ J n, q n * F (wd (dp n) (m n k)) = ∑ w ∈ W, cr r w * F w := by
  classical
  refine ⟨(N.sigma J).image fun p => wd (dp p.1) (m p.1 p.2), ?_⟩
  rw [Finset.sum_image, Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k _ => ?_
    show _ = cr r (wd (dp n) (m n k)) * F (wd (dp n) (m n k))
    rw [cr_gs, wd_length, hC.size n hn]
  · rintro ⟨n, k⟩ h1 ⟨n', k'⟩ h2 h
    obtain ⟨a1, a2⟩ := Finset.mem_sigma.1 h1
    obtain ⟨b1, b2⟩ := Finset.mem_sigma.1 h2
    obtain ⟨e1, e2⟩ := wd_inj hr hC hR a1 b1 a2 b2 h
    have e1' : n = n' := e1
    have e2' : k = k' := e2
    rw [e1', e2']

/-- **The rolling square estimate over the use intervals.** -/
theorem rolling_use (hr : 0 < r) (mf : Measurable f) (hB : 1 ≤ B) (hL : Lists L B Q)
    (h1 : eLpNorm (nw a r [] f) 2 ν0 ≤ 1) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) (K : ℕ) :
    ∑ n ∈ N, ∑ k ∈ J n, q n * ∫ y, ‖nw a r (wd (dp n) (m n k)) (rol a r f L K (wd (dp n) (m n k))) y‖ ^ 2 ∂ν0 ≤
      K * r := by
  obtain ⟨W, hW⟩ := sum_use hr hC hR fun w => ∫ y, ‖nw a r w (rol a r f L K w) y‖ ^ 2 ∂ν0
  rw [hW]
  refine (rolling_cells hr mf hB hL (mem_of_two h1) K W).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
  calc r * ∫ y, ‖nw a r [] f y‖ ^ 2 ∂ν0 ≤ r * 1 := mul_le_mul_of_nonneg_left (sq_of_two h1) hr.le
    _ = r := mul_one r

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.7, last assertion, and Proposition 5.8 (p. 38): from the path count to the active collection

The input is the first assertion of Lemma 5.7: along each path, and for each fixed triple of scalar columns,
at most `C (1 + L + log(1/y))^m` scales have norm above `y`; here `L` stands for `log D_base`.

* **`small_sum`** — the small-norm sum of Lemma 5.7;
* `path_integral` — "integrate over path points";
* **`active_mult`** — the path multiplicity (10) of the active collection;
* **`inactive_sum`** — the absolute error from all inactive intervals.

The count itself is not proved here.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open scoped Classical ENNReal

noncomputable section

/-! ### The small-norm sum -/

/-- The constant of `small_sum`. -/
def bandC (m : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ m * (1 / 2) ^ n

theorem band_summable (m : ℕ) : Summable fun n : ℕ => ((n : ℝ) + 2) ^ m * (1 / 2 : ℝ) ^ n := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rw [Real.norm_eq_abs]; norm_num [abs_of_pos])
  have h2 := ((summable_nat_add_iff 2).2 h1).mul_left 4
  refine h2.congr fun n => ?_
  show 4 * (((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + 2)) = ((n : ℝ) + 2) ^ m * (1 / 2 : ℝ) ^ n
  rw [pow_add]
  push_cast
  ring

theorem bandC_nonneg (m : ℕ) : 0 ≤ bandC m := tsum_nonneg fun n => by positivity

/-- **Lemma 5.7, the small-norm sum**, from the count. -/
theorem small_sum {ι : Type*} (s : Finset ι) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) {C L : ℝ} (hC : 0 ≤ C)
    (hL : 0 ≤ L) (m : ℕ) (hcount : ∀ y : ℝ, 0 < y → y ≤ 1 →
      ((s.filter fun i => y < A i).card : ℝ) ≤ C * (1 + L + Real.log (1 / y)) ^ m)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ i ∈ s.filter (fun i => A i ≤ δ), A i ≤ bandC m * C * (δ * (1 + L + Real.log (1 / δ)) ^ m) := by
  set Y := 1 + L + Real.log (1 / δ) with hY
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hY1 : 1 ≤ Y := by linarith
  have hp : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ (n + 1) := fun n => one_le_pow₀ (by norm_num)
  have hy0 : ∀ n : ℕ, 0 < δ / 2 ^ (n + 1) := fun n => by positivity
  have hy1 : ∀ n : ℕ, δ / 2 ^ (n + 1) ≤ 1 := fun n =>
    (div_le_self hδ.le (hp n)).trans hδ1
  have h1 := band_sum s A hA (fun y => C * (1 + L + Real.log (1 / y)) ^ m) hδ fun n =>
    hcount _ (hy0 n) (hy1 n)
  have hterm : ∀ n : ℕ, δ / 2 ^ n * (C * (1 + L + Real.log (1 / (δ / 2 ^ (n + 1)))) ^ m) ≤
      C * (δ * Y ^ m) * (((n : ℝ) + 2) ^ m * (1 / 2) ^ n) := by
    intro n
    have e1 : Real.log (1 / (δ / 2 ^ (n + 1))) = Real.log (1 / δ) + ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
      have e2 : 1 / (δ / 2 ^ (n + 1)) = 1 / δ * 2 ^ (n + 1) := by
        rw [one_div_div]
        ring
      rw [e2, Real.log_mul (one_div_pos.2 hδ).ne' (pow_ne_zero _ two_ne_zero), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : 1 + L + Real.log (1 / (δ / 2 ^ (n + 1))) ≤ Y * ((n : ℝ) + 2) := by
      rw [e1]
      have h4 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hn
      have h5 : ((n + 1 : ℕ) : ℝ) * 1 ≤ Y * ((n : ℝ) + 1) := by
        have e4 : ((n + 1 : ℕ) : ℝ) * 1 = (n : ℝ) + 1 := by
          rw [mul_one]
          exact Nat.cast_succ n
        rw [e4]
        exact le_mul_of_one_le_left (by positivity) hY1
      have e3 : Y * ((n : ℝ) + 2) = Y + Y * ((n : ℝ) + 1) := by ring
      rw [e3]
      linarith
    have h6 : 0 ≤ 1 + L + Real.log (1 / (δ / 2 ^ (n + 1))) := by
      rw [e1]
      have := mul_nonneg hn h20
      linarith
    have h7 := pow_le_pow_left₀ h6 h3 m
    have hd : 0 ≤ δ / 2 ^ n := by positivity
    calc _ ≤ δ / 2 ^ n * (C * (Y * ((n : ℝ) + 2)) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hC) hd
      _ = _ := by
          rw [mul_pow, one_div, inv_pow, div_eq_mul_inv]
          ring
  have hY0 : 0 ≤ C * (δ * Y ^ m) := mul_nonneg hC (mul_nonneg hδ.le (pow_nonneg (by linarith) m))
  have hs : Summable fun n : ℕ => C * (δ * Y ^ m) * (((n : ℝ) + 2) ^ m * (1 / 2 : ℝ) ^ n) :=
    (band_summable m).mul_left _
  have h8 : ENNReal.ofReal (∑ i ∈ s.filter (fun i => A i ≤ δ), A i) ≤
      ENNReal.ofReal (∑' n : ℕ, C * (δ * Y ^ m) * (((n : ℝ) + 2) ^ m * (1 / 2 : ℝ) ^ n)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hY0 (by positivity)) hs]
    exact h1.trans (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n))
  have h9 : 0 ≤ ∑' n : ℕ, C * (δ * Y ^ m) * (((n : ℝ) + 2) ^ m * (1 / 2 : ℝ) ^ n) :=
    tsum_nonneg fun n => mul_nonneg hY0 (by positivity)
  refine ((ENNReal.ofReal_le_ofReal_iff h9).1 h8).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  show C * (δ * Y ^ m) * bandC m = _
  ring

/-! ### Integration over the path points -/

variable {κ : Type*} {S : Finset κ} {a r : κ → ℝ} {a₀ r₀ : ℝ}

/-- **A path bound gives a length-weighted bound.** -/
theorem path_integral (hr : ∀ k ∈ S, 0 ≤ r k) (hr₀ : 0 ≤ r₀)
    (hsub : ∀ k ∈ S, Set.Ico (a k) (a k + r k) ⊆ Set.Ico a₀ (a₀ + r₀)) {b : κ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Ico a₀ (a₀ + r₀), ∑ k ∈ S.filter (fun k => x ∈ Set.Ico (a k) (a k + r k)), b k ≤ M) :
    ∑ k ∈ S, r k * b k ≤ M * r₀ := by
  have hfin : volume (Set.Ico a₀ (a₀ + r₀)) ≠ ⊤ := measure_Ico_lt_top.ne
  have hone : ∀ k ∈ S, ∫ x in Set.Ico a₀ (a₀ + r₀),
      (Set.Ico (a k) (a k + r k)).indicator (fun _ => b k) x = r k * b k := by
    intro k hk
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right (hsub k hk),
      setIntegral_const, Real.volume_real_Ico_of_le (by linarith [hr k hk]), smul_eq_mul, add_sub_cancel_left]
  have hint : ∀ k ∈ S, IntegrableOn ((Set.Ico (a k) (a k + r k)).indicator fun _ => b k)
      (Set.Ico a₀ (a₀ + r₀)) := fun k _ =>
    (integrableOn_const hfin).indicator measurableSet_Ico
  rw [← Finset.sum_congr rfl hone, ← integral_finsetSum S hint]
  have hc : ∫ _x in Set.Ico a₀ (a₀ + r₀), M = M * r₀ := by
    rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, add_sub_cancel_left, mul_comm]
  rw [← hc]
  refine setIntegral_mono_on (integrable_finsetSum S hint) (integrableOn_const hfin) measurableSet_Ico
    fun x hx => le_trans (le_of_eq ?_) (hM x hx)
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => Set.indicator_apply _ _ _

/-! ### The active collection -/

/-- An interval is active if an available triple has norm above the threshold. -/
def Active {τ : Type*} (av : κ → Finset τ) (A : τ → κ → ℝ) (δ : ℝ) (k : κ) : Prop := ∃ p ∈ av k, δ < A p k

section Active

variable {τ : Type*} {av : κ → Finset τ} {A : τ → κ → ℝ} {δ C L Tp : ℝ} {m : ℕ}

/-- **(10): the path multiplicity of the active collection.** -/
theorem active_mult (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hpath : ∀ x ∈ Set.Ico a₀ (a₀ + r₀), ∃ Q : Finset τ, (Q.card : ℝ) ≤ Tp ∧
      ∀ k ∈ S, x ∈ Set.Ico (a k) (a k + r k) → av k ⊆ Q)
    (hcount : ∀ x ∈ Set.Ico a₀ (a₀ + r₀), ∀ p, ∀ y : ℝ, 0 < y → y ≤ 1 →
      ((S.filter fun k => (x ∈ Set.Ico (a k) (a k + r k) ∧ p ∈ av k) ∧ y < A p k).card : ℝ) ≤
        C * (1 + L + Real.log (1 / y)) ^ m) {x : ℝ} (hx : x ∈ Set.Ico a₀ (a₀ + r₀)) :
    ((S.filter fun k => x ∈ Set.Ico (a k) (a k + r k) ∧ Active av A δ k).card : ℝ) ≤
      Tp * (C * (1 + L + Real.log (1 / δ)) ^ m) := by
  obtain ⟨Q, hQ, hQa⟩ := hpath x hx
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hB : 0 ≤ C * (1 + L + Real.log (1 / δ)) ^ m := mul_nonneg hC (pow_nonneg (by linarith) m)
  have hsub : (S.filter fun k => x ∈ Set.Ico (a k) (a k + r k) ∧ Active av A δ k) ⊆
      Q.biUnion fun p => S.filter fun k => (x ∈ Set.Ico (a k) (a k + r k) ∧ p ∈ av k) ∧ δ < A p k := by
    intro k hk
    obtain ⟨h1, h2, p, hp, h3⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_biUnion.2 ⟨p, hQa k h1 h2 hp, Finset.mem_filter.2 ⟨h1, ⟨h2, hp⟩, h3⟩⟩
  have h1 : ((S.filter fun k => x ∈ Set.Ico (a k) (a k + r k) ∧ Active av A δ k).card : ℝ) ≤
      ∑ p ∈ Q, ((S.filter fun k => (x ∈ Set.Ico (a k) (a k + r k) ∧ p ∈ av k) ∧ δ < A p k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ((Finset.sum_le_sum fun p _ => hcount x hx p δ hδ hδ1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hQ hB

/-- **The inactive intervals**: if the form on each interval is at most `W` times the sum of the norms of its
available triples, the inactive intervals contribute at most
`W T_p c_m C δ (1 + L + log(1/δ))^m` times the length of the root. -/
theorem inactive_sum (hr : ∀ k ∈ S, 0 ≤ r k) (hr₀ : 0 ≤ r₀)
    (hsub : ∀ k ∈ S, Set.Ico (a k) (a k + r k) ⊆ Set.Ico a₀ (a₀ + r₀)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : ∀ p k, 0 ≤ A p k)
    (hpath : ∀ x ∈ Set.Ico a₀ (a₀ + r₀), ∃ Q : Finset τ, (Q.card : ℝ) ≤ Tp ∧
      ∀ k ∈ S, x ∈ Set.Ico (a k) (a k + r k) → av k ⊆ Q)
    (hcount : ∀ x ∈ Set.Ico a₀ (a₀ + r₀), ∀ p, ∀ y : ℝ, 0 < y → y ≤ 1 →
      ((S.filter fun k => (x ∈ Set.Ico (a k) (a k + r k) ∧ p ∈ av k) ∧ y < A p k).card : ℝ) ≤
        C * (1 + L + Real.log (1 / y)) ^ m) {W : ℝ} (hW : 0 ≤ W) {f : κ → ℝ}
    (hf : ∀ k ∈ S, f k ≤ W * ∑ p ∈ av k, A p k) :
    ∑ k ∈ S.filter (fun k => ¬ Active av A δ k), r k * f k ≤
      W * (Tp * (bandC m * C * (δ * (1 + L + Real.log (1 / δ)) ^ m))) * r₀ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hB : 0 ≤ bandC m * C * (δ * (1 + L + Real.log (1 / δ)) ^ m) :=
    mul_nonneg (mul_nonneg (bandC_nonneg m) hC) (mul_nonneg hδ.le (pow_nonneg (by linarith) m))
  refine path_integral (fun k hk => hr k (Finset.mem_filter.1 hk).1) hr₀
    (fun k hk => hsub k (Finset.mem_filter.1 hk).1) fun x hx => ?_
  obtain ⟨Q, hQ, hQa⟩ := hpath x hx
  -- the intervals of the path
  set P := (S.filter fun k => ¬ Active av A δ k).filter fun k => x ∈ Set.Ico (a k) (a k + r k) with hP
  have hPS : ∀ k ∈ P, k ∈ S ∧ ¬ Active av A δ k ∧ x ∈ Set.Ico (a k) (a k + r k) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    exact ⟨h3, h4, h2⟩
  have hone : ∀ k ∈ P, f k ≤ W * ∑ p ∈ Q, if p ∈ av k then A p k else 0 := by
    intro k hk
    obtain ⟨h1, _, h3⟩ := hPS k hk
    refine (hf k h1).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hW)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hQa k h1 h3 h, h⟩, fun h => h.2⟩
  have htri : ∀ p ∈ Q, (∑ k ∈ P, if p ∈ av k then A p k else 0) ≤
      bandC m * C * (δ * (1 + L + Real.log (1 / δ)) ^ m) := by
    intro p _
    set s := S.filter fun k => x ∈ Set.Ico (a k) (a k + r k) ∧ p ∈ av k with hs
    have h1 := small_sum s (A p) (fun k _ => hA p k) hC hL m (fun y hy hy1 => by
      rw [hs, Finset.filter_filter]
      exact hcount x hx p y hy hy1) hδ hδ1
    refine le_trans ?_ h1
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hA p k
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hk
    obtain ⟨h4, h5, h6⟩ := hPS k h2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h4, h6, h3⟩, not_lt.1 fun h7 => h5 ⟨p, h3, h7⟩⟩
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum htri).trans ?_) hW
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hQ hB

end Active

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (pp. 37–38): few active scales for a fixed triple

Fix three scalar columns in three distinct positions, the free position `l = σ 0`, and a path point `y`.  On
an interval of length `r` containing `y` put `y_l = y + r h`, `t = r s`.

* `Wn`, `Ph`, `Tn` — the kernel, the product of the three columns, and the transposed form as a function of
  `h`; `trn` — its `L²` norm, the `A_I` of the paper;
* `Wn_supp`, `Wn_bd`, `Wn_lip`, `Wn_marg` — the normalized kernel has uniform bounds and the exact marginal;
* `th` — the kernel `W(h,s) conj W(h,s')` in the three variables;
* `tt_star` — `trn² = ∫ th · P(h,s) conj P(h,s')`;
* **`lemma_5_7_count`** — the number of scales with `A_I > δ` is at most `K (1 + log H + log(1/δ))^K`;
* **`lemma_5_7_sum`** — the small-norm sum;

That `trn` bounds the form against a normalized input is `form_le_trn` in `Section05/Lemma5_7.lean`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset Weyl Quasi
open Chart (Atom Cx translate_exists eval_conj transH)
open MeanZero (SK Sm Basic dirs affL dirs_comp dirs_vec dir_vec LowCol trH trH_log gap gap_abs)
open VonNeumann (dir nrm deriv_t)
open Detect (Zs Zs_apply)
open LocalFit (FF FF_prod)
open scoped Classical Real ComplexConjugate ENNReal

noncomputable section

/-! ### The normalized kernel -/

/-- The kernel at `y_l = y + r h`, `t = r s`; the point is `(h, s)`. -/
def Wn (r y : ℝ) (l : Fin 4) (w : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  w (y + r * p.1 - ((l : ℕ) : ℝ) * (r * p.2)) (r * p.2)

/-- The linear part of the change of variables. -/
def wL (r : ℝ) (l : Fin 4) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ - (((l : ℕ) : ℝ) * r) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

section Kernel

variable {a r c D y : ℝ} {w : ℝ → ℝ → ℂ} {l : Fin 4}

theorem Wn_eq : Wn r y l w = fun p => (fun q : ℝ × ℝ => w q.1 q.2) (affL (y, 0) (wL r l) p) := by
  funext p
  show w (y + r * p.1 - ((l : ℕ) : ℝ) * (r * p.2)) (r * p.2) =
    w (y + (r * p.1 - ((l : ℕ) : ℝ) * r * p.2)) (0 + r * p.2)
  congr 1
  · ring
  · ring

theorem Wn_sm (hw : SK a r c D w) : Sm (Wn r y l w) := by
  rw [Wn_eq]
  exact hw.smooth.comp_aff (y, 0) (wL r l)

theorem slot_le (l : Fin 4) : ((l : ℕ) : ℝ) ≤ 3 := by
  have h : (l : ℕ) ≤ 3 := Nat.lt_succ_iff.1 l.isLt
  exact_mod_cast h

/-- The derivatives of the normalized kernel. -/
theorem Wn_bd (hr : 0 < r) (hw : SK a r c D w) {m : List (ℝ × ℝ)} (hm : Basic m) (hl : m.length ≤ 8)
    (p : ℝ × ℝ) : ‖dirs m (Wn r y l w) p‖ ≤ D * 8 ^ m.length := by
  have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl3 := slot_le l
  rw [Wn_eq, dirs_comp hw.smooth (y, 0) (wL r l) m]
  have hen : ∀ v ∈ m.map (wL r l), |v.1| ≤ 4 * r ∧ |v.2| ≤ 4 * r := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have e1 : (wL r l u).1 = r * u.1 - ((l : ℕ) : ℝ) * r * u.2 := rfl
    have e2 : (wL r l u).2 = r * u.2 := rfl
    rw [e1, e2]
    have h3 : 0 ≤ ((l : ℕ) : ℝ) * r := mul_nonneg hl0 hr.le
    have h4 : ((l : ℕ) : ℝ) * r ≤ 3 * r := mul_le_mul_of_nonneg_right hl3 hr.le
    rcases hm u hu with h | h
    · rw [h]
      show |r * 1 - ((l : ℕ) : ℝ) * r * 0| ≤ 4 * r ∧ |r * 0| ≤ 4 * r
      rw [mul_zero, mul_zero, mul_one, sub_zero, abs_of_pos hr, abs_zero]
      constructor <;> linarith
    · rw [h]
      show |r * 0 - ((l : ℕ) : ℝ) * r * 1| ≤ 4 * r ∧ |r * 1| ≤ 4 * r
      rw [mul_zero, mul_one, mul_one, zero_sub, abs_neg, abs_of_nonneg h3, abs_of_pos hr]
      constructor <;> linarith
  have h := dirs_vec (H := fun q : ℝ × ℝ => w q.1 q.2) hw.smooth hr hw.D_nonneg hw.bd (m.map (wL r l)) hen []
    (fun _ h => absurd h List.not_mem_nil) (by rw [List.length_nil, List.length_map, zero_add]; exact hl)
    (affL (y, 0) (wL r l) p)
  rw [List.length_nil, List.length_map, pow_zero, mul_one] at h
  exact h

theorem Wn_le (hr : 0 < r) (hw : SK a r c D w) (p : ℝ × ℝ) : ‖Wn r y l w p‖ ≤ D := by
  have h := Wn_bd (y := y) (l := l) hr hw (m := []) (fun _ h => absurd h List.not_mem_nil)
    (Nat.zero_le _) p
  rw [List.length_nil, pow_zero, mul_one] at h
  exact h

theorem Wn_dir (hr : 0 < r) (hw : SK a r c D w) {v : ℝ × ℝ} (hv : v = (1, 0) ∨ v = (0, 1)) (p : ℝ × ℝ) :
    ‖dir v (Wn r y l w) p‖ ≤ 8 * D := by
  have h := Wn_bd (y := y) (l := l) hr hw (m := [v]) (fun u hu => by
    rw [List.mem_singleton.1 hu]
    exact hv) (by rw [List.length_singleton]; norm_num) p
  rw [List.length_singleton, pow_one, mul_comm] at h
  exact h

theorem Wn_lip (hr : 0 < r) (hw : SK a r c D w) (p p' : ℝ × ℝ) :
    ‖Wn r y l w p - Wn r y l w p'‖ ≤ 16 * D * ‖p - p'‖ := by
  have hD := hw.D_nonneg
  have hS := Wn_sm (y := y) (l := l) hw
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ => (hS.diff z)) (fun z _ => ?_) convex_univ (Set.mem_univ p') (Set.mem_univ p)
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => ?_
  have e : fderiv ℝ (Wn r y l w) z u =
      (u.1 : ℂ) * dir (1, 0) (Wn r y l w) z + (u.2 : ℂ) * dir (0, 1) (Wn r y l w) z :=
    congrFun (dir_vec (F := Wn r y l w) u) z
  rw [e]
  have h1 := Wn_dir (y := y) (l := l) hr hw (Or.inl rfl) z
  have h2 := Wn_dir (y := y) (l := l) hr hw (Or.inr rfl) z
  have u1 : |u.1| ≤ ‖u‖ := norm_fst_le u
  have u2 : |u.2| ≤ ‖u‖ := norm_snd_le u
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 := mul_le_mul u1 h1 (norm_nonneg _) (norm_nonneg u)
  have t2 := mul_le_mul u2 h2 (norm_nonneg _) (norm_nonneg u)
  linarith

/-- The support, for a path point `y` in the interval. -/
theorem Wn_supp (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (hy : y ∈ Set.Ico a (a + r)) {h s : ℝ}
    (h0 : Wn r y l w (h, s) ≠ 0) : |h| ≤ 1 ∧ |s| ≤ 1 := by
  have h1 := hw.supp _ _ h0 l
  have e : y + r * h - ((l : ℕ) : ℝ) * (r * s) + ((l : ℕ) : ℝ) * (r * s) = y + r * h := by ring
  have h1' : a + c * r ≤ y + r * h ∧ y + r * h ≤ a + r - c * r := by
    rw [← e]
    exact h1
  have hcr := mul_pos hc hr
  constructor
  · have h2 : |r * h| ≤ r * 1 := by
      rw [mul_one, abs_le]
      constructor <;> linarith [h1'.1, h1'.2, hy.1, hy.2]
    rw [abs_mul, abs_of_pos hr] at h2
    exact le_of_mul_le_mul_left h2 hr
  · have h2 : |r * s| ≤ r := hw.time hr hc h0
    rw [abs_mul, abs_of_pos hr] at h2
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact h2) hr

/-- The exact marginal. -/
theorem Wn_marg (hw : SK a r c D w) (h : ℝ) : ∫ s, Wn r y l w (h, s) = 0 := by
  have h1 := hw.marg (y + r * h) l
  have h2 := Measure.integral_comp_mul_left (fun t => w (y + r * h - ((l : ℕ) : ℝ) * t) t) r
  rw [h1, smul_zero] at h2
  exact h2

end Kernel

/-! ### The transposed form -/

/-- The product of the three columns. -/
def Ph (r y : ℝ) (σ : Equiv.Perm (Fin 4)) (φ : Fin 3 → ℝ → ℂ) (h s : ℝ) : ℂ :=
  φ 0 (y + r * (h + gap (σ 0) (σ 1) * s)) * φ 1 (y + r * (h + gap (σ 0) (σ 2) * s)) *
    φ 2 (y + r * (h + gap (σ 0) (σ 3) * s))

/-- The transposed form. -/
def Tn (r y : ℝ) (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ) (φ : Fin 3 → ℝ → ℂ) (h : ℝ) : ℂ :=
  ∫ s, Wn r y (σ 0) w (h, s) * Ph r y σ φ h s

/-- `A_I`: the norm of the form against a normalized `L²` input in the free position. -/
def trn (r y : ℝ) (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ) (φ : Fin 3 → ℝ → ℂ) : ℝ :=
  √(∫ h, ‖Tn r y σ w φ h‖ ^ 2)

/-- The three variables `(s, (s', h))`. -/
abbrev Z3 : Type := Sp (Sp ℝ)

/-- The kernel in the three variables. -/
def th (r y : ℝ) (l : Fin 4) (w : ℝ → ℝ → ℂ) (v : Z3) : ℂ :=
  Wn r y l w (v.snd.snd, v.fst) * conj (Wn r y l w (v.snd.snd, v.snd.fst))

/-- The linear functionals `h + g s` and `h + g s'`. -/
def lnA (g : ℝ) : Z3 →ₗ[ℝ] ℝ where
  toFun v := v.snd.snd + g * v.fst
  map_add' u v := by
    show u.snd.snd + v.snd.snd + g * (u.fst + v.fst) = u.snd.snd + g * u.fst + (v.snd.snd + g * v.fst)
    ring
  map_smul' s v := by
    show s * v.snd.snd + g * (s * v.fst) = s * (v.snd.snd + g * v.fst)
    ring

def lnB (g : ℝ) : Z3 →ₗ[ℝ] ℝ where
  toFun v := v.snd.snd + g * v.snd.fst
  map_add' u v := by
    show u.snd.snd + v.snd.snd + g * (u.snd.fst + v.snd.fst) =
      u.snd.snd + g * u.snd.fst + (v.snd.snd + g * v.snd.fst)
    ring
  map_smul' s v := by
    show s * v.snd.snd + g * (s * v.snd.fst) = s * (v.snd.snd + g * v.snd.fst)
    ring

theorem z3_norm (v : Z3) : ‖v‖ ^ 2 = v.fst ^ 2 + (v.snd.fst ^ 2 + v.snd.snd ^ 2) := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 v
  have h2 := WithLp.prod_norm_sq_eq_of_L2 v.snd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h2
  rw [h1, h2, Real.norm_eq_abs, sq_abs]

section Theta

variable {a r c D y : ℝ} {w : ℝ → ℝ → ℂ} {l : Fin 4}

theorem th_cont (hw : SK a r c D w) : Continuous (th r y l w) := by
  have h0 : Continuous (Wn r y l w) := (Wn_sm hw 0).continuous
  have c1 : Continuous fun v : Z3 => v.fst := WithLp.continuous_fst ..
  have c2 : Continuous fun v : Z3 => v.snd := WithLp.continuous_snd ..
  have c3 : Continuous fun v : Z3 => v.snd.fst := (WithLp.continuous_fst 2 ℝ ℝ).comp c2
  have c4 : Continuous fun v : Z3 => v.snd.snd := (WithLp.continuous_snd 2 ℝ ℝ).comp c2
  exact (h0.comp (c4.prodMk c1)).mul (Complex.continuous_conj.comp (h0.comp (c4.prodMk c3)))

theorem th_le (hr : 0 < r) (hw : SK a r c D w) (v : Z3) : ‖th r y l w v‖ ≤ D * D := by
  unfold th
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (Wn_le hr hw _) (Wn_le hr hw _) (norm_nonneg _) hw.D_nonneg

theorem th_supp (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (hy : y ∈ Set.Ico a (a + r)) (v : Z3)
    (hv : 2 < ‖v‖) : th r y l w v = 0 := by
  by_contra h
  unfold th at h
  have h1 := Wn_supp hr hc hw hy (left_ne_zero_of_mul h)
  have h2 := Wn_supp hr hc hw hy (l := l) (h := v.snd.snd) (s := v.snd.fst) fun h3 =>
    right_ne_zero_of_mul h (by rw [h3, map_zero])
  have a1 := (sq_le_one_iff_abs_le_one _).2 h1.1
  have a2 := (sq_le_one_iff_abs_le_one _).2 h1.2
  have a3 := (sq_le_one_iff_abs_le_one _).2 h2.2
  have h4 := z3_norm v
  nlinarith

theorem th_lip (hr : 0 < r) (hw : SK a r c D w) (v v' : Z3) :
    ‖th r y l w v - th r y l w v'‖ ≤ 32 * D * D * ‖v - v'‖ := by
  have hD := hw.D_nonneg
  have hn := z3_norm (v - v')
  have hn0 := norm_nonneg (v - v')
  have k1 : |(v - v').fst| ≤ ‖v - v'‖ := abs_le_of_sq_le_sq (by
    rw [hn]
    linarith [sq_nonneg (v - v').fst, sq_nonneg (v - v').snd.fst, sq_nonneg (v - v').snd.snd]) hn0
  have k2 : |(v - v').snd.fst| ≤ ‖v - v'‖ := abs_le_of_sq_le_sq (by
    rw [hn]
    linarith [sq_nonneg (v - v').fst, sq_nonneg (v - v').snd.fst, sq_nonneg (v - v').snd.snd]) hn0
  have k3 : |(v - v').snd.snd| ≤ ‖v - v'‖ := abs_le_of_sq_le_sq (by
    rw [hn]
    linarith [sq_nonneg (v - v').fst, sq_nonneg (v - v').snd.fst, sq_nonneg (v - v').snd.snd]) hn0
  have p1 : ‖((v.snd.snd, v.fst) : ℝ × ℝ) - (v'.snd.snd, v'.fst)‖ ≤ ‖v - v'‖ := max_le k3 k1
  have p2 : ‖((v.snd.snd, v.snd.fst) : ℝ × ℝ) - (v'.snd.snd, v'.snd.fst)‖ ≤ ‖v - v'‖ := max_le k3 k2
  have h16 : 0 ≤ 16 * D := by linarith
  have l1 := (Wn_lip (y := y) (l := l) hr hw (v.snd.snd, v.fst) (v'.snd.snd, v'.fst)).trans
    (mul_le_mul_of_nonneg_left p1 h16)
  have l2 := (Wn_lip (y := y) (l := l) hr hw (v.snd.snd, v.snd.fst) (v'.snd.snd, v'.snd.fst)).trans
    (mul_le_mul_of_nonneg_left p2 h16)
  obtain ⟨A, hA⟩ : ∃ A, A = Wn r y l w (v.snd.snd, v.fst) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A, A = Wn r y l w (v'.snd.snd, v'.fst) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ A, A = Wn r y l w (v.snd.snd, v.snd.fst) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ A, A = Wn r y l w (v'.snd.snd, v'.snd.fst) := ⟨_, rfl⟩
  have n1 : ‖E‖ ≤ D := by rw [hE]; exact Wn_le hr hw _
  have n2 : ‖A'‖ ≤ D := by rw [hA']; exact Wn_le hr hw _
  rw [← hA, ← hA'] at l1
  rw [← hE, ← hE'] at l2
  have e : th r y l w v - th r y l w v' = (A - A') * conj E + A' * conj (E - E') := by
    unfold th
    rw [← hA, ← hA', ← hE, ← hE', map_sub]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have hX : 0 ≤ 16 * D * ‖v - v'‖ := mul_nonneg h16 hn0
  have t1 := mul_le_mul l1 n1 (norm_nonneg _) hX
  have t2 := mul_le_mul n2 l2 (norm_nonneg _) hD
  linarith

theorem th_mean (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (hy : y ∈ Set.Ico a (a + r)) {M : ℝ}
    (hM : 8 * D * D ≤ M) (u : Sp ℝ) : ∃ k', Mean0 2 M (fun t => th r y l w (pt t u)) k' := by
  have hD := hw.D_nonneg
  have hS := Wn_sm (y := y) (l := l) hw
  have hDD : 0 ≤ D * D := mul_nonneg hD hD
  obtain ⟨z, hz⟩ : ∃ z, z = conj (Wn r y l w (u.snd, u.fst)) := ⟨_, rfl⟩
  have hzD : ‖z‖ ≤ D := by
    rw [hz, RCLike.norm_conj]
    exact Wn_le hr hw _
  have e : (fun t => th r y l w (pt t u)) = fun t => Wn r y l w (u.snd, t) * z := by
    rw [hz]
    rfl
  have h0 : ∀ t, 1 < |t| → Wn r y l w (u.snd, t) = 0 := fun t ht => by
    by_contra h
    exact absurd (Wn_supp hr hc hw hy h).2 (not_le.2 ht)
  have hder : ∀ t, HasDerivAt (fun t => Wn r y l w (u.snd, t)) (dir (0, 1) (Wn r y l w) (u.snd, t)) t :=
    fun t => deriv_t hS.diff u.snd t
  refine ⟨fun t => dir (0, 1) (Wn r y l w) (u.snd, t) * z, ?_⟩
  rw [e]
  exact
    { hR := zero_le_two
      hM := by linarith
      der := fun t => (hder t).mul_const z
      cont := (((hS.dir (0, 1)) 0).continuous.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const
      supp := fun t ht => by rw [h0 t (by linarith), zero_mul]
      supp' := fun t ht => by
        have h1 : (fun t => Wn r y l w (u.snd, t)) =ᶠ[nhds t] fun _ => 0 := by
          have hop : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hop.mem_nhds (show 1 < |t| by linarith)] with x hx
          exact h0 x hx
        have h2 : dir (0, 1) (Wn r y l w) (u.snd, t) = 0 :=
          (hder t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h1)
        rw [h2, zero_mul]
      bd := fun t => by
        rw [norm_mul]
        have := mul_le_mul (Wn_le (y := y) (l := l) hr hw (u.snd, t)) hzD (norm_nonneg _) hD
        linarith
      bd' := fun t => by
        rw [norm_mul]
        exact (mul_le_mul (Wn_dir (y := y) (l := l) hr hw (Or.inr rfl) (u.snd, t)) hzD (norm_nonneg _)
          (by linarith)).trans hM
      mean := by rw [integral_mul_const, Wn_marg hw, zero_mul] }

end Theta

/-! ### The identity -/

/-- **`T T*`**: the square of the transposed norm as an integral in the three variables. -/
theorem tt_star {a r c D y : ℝ} {w : ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {φ : Fin 3 → ℝ → ℂ} (hr : 0 < r)
    (hc : 0 < c) (hw : SK a r c D w) (hy : y ∈ Set.Ico a (a + r)) (cφ : ∀ k, Continuous (φ k)) :
    ∫ v : Z3, th r y (σ 0) w v * (Ph r y σ φ v.snd.snd v.fst * conj (Ph r y σ φ v.snd.snd v.snd.fst)) =
      ((∫ h, ‖Tn r y σ w φ h‖ ^ 2 : ℝ) : ℂ) := by
  have c1 : Continuous fun v : Z3 => v.fst := WithLp.continuous_fst ..
  have c2 : Continuous fun v : Z3 => v.snd := WithLp.continuous_snd ..
  have c3 : Continuous fun v : Z3 => v.snd.fst := (WithLp.continuous_fst 2 ℝ ℝ).comp c2
  have c4 : Continuous fun v : Z3 => v.snd.snd := (WithLp.continuous_snd 2 ℝ ℝ).comp c2
  have cP : Continuous fun p : ℝ × ℝ => Ph r y σ φ p.1 p.2 := by
    have hl : ∀ g : ℝ, Continuous fun p : ℝ × ℝ => y + r * (p.1 + g * p.2) := fun g =>
      continuous_const.add (continuous_const.mul (continuous_fst.add (continuous_const.mul continuous_snd)))
    exact (((cφ 0).comp (hl _)).mul ((cφ 1).comp (hl _))).mul ((cφ 2).comp (hl _))
  obtain ⟨G, hG⟩ : ∃ G : Z3 → ℂ, G = fun v => th r y (σ 0) w v *
    (Ph r y σ φ v.snd.snd v.fst * conj (Ph r y σ φ v.snd.snd v.snd.fst)) := ⟨_, rfl⟩
  have cG : Continuous G := by
    rw [hG]
    exact (th_cont hw).mul ((cP.comp (c4.prodMk c1)).mul
      (Complex.continuous_conj.comp (cP.comp (c4.prodMk c3))))
  have iG : Integrable G := cG.integrable_of_hasCompactSupport (ball_compact (r := 2) fun v hv => by
    rw [hG]
    show th r y (σ 0) w v * _ = 0
    rw [th_supp hr hc hw hy v hv, zero_mul])
  -- the inner integral
  obtain ⟨U, hU⟩ : ∃ U : Sp ℝ → ℂ, U = fun u => Tn r y σ w φ u.snd *
    conj (Wn r y (σ 0) w (u.snd, u.fst) * Ph r y σ φ u.snd u.fst) := ⟨_, rfl⟩
  have e1 : ∀ u : Sp ℝ, ∫ t, G (pt t u) = U u := by
    intro u
    rw [hU]
    unfold Tn
    show _ = (∫ s, Wn r y (σ 0) w (u.snd, s) * Ph r y σ φ u.snd s) *
      conj (Wn r y (σ 0) w (u.snd, u.fst) * Ph r y σ φ u.snd u.fst)
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    rw [hG]
    show Wn r y (σ 0) w (u.snd, t) * conj (Wn r y (σ 0) w (u.snd, u.fst)) *
      (Ph r y σ φ u.snd t * conj (Ph r y σ φ u.snd u.fst)) = Wn r y (σ 0) w (u.snd, t) *
        Ph r y σ φ u.snd t * conj (Wn r y (σ 0) w (u.snd, u.fst) * Ph r y σ φ u.snd u.fst)
    rw [map_mul]
    ring
  have iU : Integrable U := by
    have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × Sp ℝ → Z3) := WithLp.volume_preserving_toLp ℝ (Sp ℝ)
    have hem : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Sp ℝ → Z3) :=
      (MeasurableEquiv.toLp 2 (ℝ × Sp ℝ)).measurableEmbedding
    have h2 : Integrable (fun p : ℝ × Sp ℝ => G (WithLp.toLp 2 p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb hem).2 iG
    exact h2.integral_prod_right.congr (ae_of_all _ e1)
  have e2 : ∀ h : ℝ, ∫ t, U (pt t h) = ((‖Tn r y σ w φ h‖ ^ 2 : ℝ) : ℂ) := by
    intro h
    have h1 : ∫ t, U (pt t h) = Tn r y σ w φ h * ∫ t, conj (Wn r y (σ 0) w (h, t) * Ph r y σ φ h t) := by
      rw [← integral_const_mul, hU]
      rfl
    rw [h1, integral_conj]
    show Tn r y σ w φ h * conj (Tn r y σ w φ h) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ∫ v, G v = ∫ u, ∫ t, G (pt t u) := int_slice iG
  have h4 : ∫ u, U u = ∫ h : ℝ, ∫ t, U (pt t h) := int_slice iU
  have h5 : ∫ v, G v = ((∫ h, ‖Tn r y σ w φ h‖ ^ 2 : ℝ) : ℂ) := by
    rw [h3, integral_congr_ae (ae_of_all _ e1), h4, integral_congr_ae (ae_of_all _ e2)]
    first
      | exact integral_ofReal
      | exact_mod_cast integral_ofReal
  rw [hG] at h5
  exact h5

/-! ### The count -/

/-- Polynomial bounds compose. -/
theorem pb_comp (K K₁ : ℕ) : ∃ K' : ℕ, ∀ {u y : ℝ}, 0 ≤ y → 0 ≤ u → u ≤ pb K₁ y → pb K u ≤ pb K' y := by
  refine ⟨K * (1 + K₁) ^ K + K₁ * K, fun {u y} hy hu h => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + y) ^ K₁ := one_le_pow₀ (by linarith)
  have h2 : 1 + u ≤ (1 + (K₁ : ℝ)) * (1 + y) ^ K₁ := by
    unfold pb at h
    have e : (1 + (K₁ : ℝ)) * (1 + y) ^ K₁ = (1 + y) ^ K₁ + K₁ * (1 + y) ^ K₁ := by ring
    rw [e]
    linarith
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + u) h2 K
  have h4 : pb K u ≤ ((K * (1 + K₁) ^ K : ℕ) : ℝ) * (1 + y) ^ (K₁ * K) := by
    unfold pb
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg K)).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
    push_cast
    ring
  exact h4.trans (exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hy)

theorem acol_of_low {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ LowCol g H) : φ ∈ ACol g H := by
  obtain ⟨n, b, _, hb, he⟩ := h
  exact ⟨Fin n, inferInstance, b, hb, he⟩

/-- A scalar column, moved to the path point, is an atom of quasi-polynomial complexity. -/
theorem col_translate {g H : ℕ} (hg : 1 ≤ g) {φ : ℝ → ℂ} (h : φ ∈ ACol g H) (y : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Atom ι), Cx g (trH H) b ∧ ∀ x, φ (y + x) = b.eval x := by
  obtain ⟨ι, hι, a, ha, rfl⟩ := h
  obtain ⟨b, _, _, _, hb, hbx⟩ := translate_exists hg ha y
  refine ⟨ι, hι, b, hbx.mono ?_, fun x => by rw [add_comm]; exact hb x⟩
  have e : Fintype.card (ι × ι) =
      Fintype.card (Fin (Fintype.card ι) × Fin (Fintype.card ι)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  exact Finset.le_sup (f := fun n => transH n (H ^ Fintype.card (Fin n × Fin n)) H)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ha.dim)))

theorem acol_cont {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ ACol g H) : Continuous φ := by
  obtain ⟨ι, hι, a, ha, rfl⟩ := h
  exact eval_continuous a (ha.gev.1 0).continuous ha.supp

/-- **Lemma 5.7 (Few active scales for a fixed triple), the count.**  The bound depends only on the class of the
kernels, on `log H` and on `log(1/δ)`: not on the path, and not on the oscillation parameters. -/
theorem lemma_5_7_count {g : ℕ} (hg : 5 ≤ g) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : ∃ K : ℕ,
    ∀ {H : ℕ}, 2 ≤ H → ∀ (σ : Equiv.Perm (Fin 4)) {φ : Fin 3 → ℝ → ℂ}, (∀ k, φ k ∈ ACol g H) →
      ∀ (y : ℝ) {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ (N : Finset ℤ) {a : ℤ → ℝ}
        {w : ℤ → ℝ → ℝ → ℂ}, (∀ n ∈ N, y ∈ Set.Ico (a n) (a n + q n)) →
        (∀ n ∈ N, SK (a n) (q n) c D (w n)) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ((N.filter fun n => δ < trn (q n) y σ (w n) φ).card : ℝ) ≤
          pb K (Real.log H + Real.log (1 / δ)) := by
  have hg1 : 1 ≤ g := by omega
  obtain ⟨K₀, hcore⟩ := path_core (Sp ℝ) hg (zero_le_two : (0 : ℝ) ≤ 2)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 32 * D * D + 1 ≤ M := ⟨_, Nat.le_ceil _⟩
  have hDD : 0 ≤ D * D := mul_nonneg hD hD
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  -- the logarithm of the final complexity
  have pU : IsP fun u => Real.log (1024 * M) + 6 * (5 + u * (4 + u * u)) + 2 * u :=
    (((isP_const (Real.log_nonneg (by linarith))).add ((isP_const (by norm_num : (0 : ℝ) ≤ 6)).mul
      ((isP_const (by norm_num : (0 : ℝ) ≤ 5)).add (isP_id.mul ((isP_const (by norm_num : (0 : ℝ) ≤ 4)).add
        (isP_id.mul isP_id)))))).add ((isP_const zero_le_two).mul isP_id))
  obtain ⟨K₁, hK₁⟩ := pU.bd
  obtain ⟨K, hK⟩ := pb_comp K₀ K₁
  refine ⟨K, ?_⟩
  intro H hH σ φ hφ y q hq0 hq N a w hyN hwN δ hδ hδ1
  -- the six atoms
  choose ιι hιι b hb hbe using fun k => col_translate hg1 (hφ k) y
  obtain ⟨T, hT⟩ : ∃ T, T = trH H := ⟨_, rfl⟩
  rw [← hT] at hb
  have hT2 : 2 ≤ T := (hb 0).base
  obtain ⟨F, hF⟩ : ∃ F : Z3 → ℂ, F = fun v =>
      ((b 0).eval (lnA (gap (σ 0) (σ 1)) v) * (b 1).eval (lnA (gap (σ 0) (σ 2)) v) *
        (b 2).eval (lnA (gap (σ 0) (σ 3)) v)) *
      ((b 0).conj.eval (lnB (gap (σ 0) (σ 1)) v) * (b 1).conj.eval (lnB (gap (σ 0) (σ 2)) v) *
        (b 2).conj.eval (lnB (gap (σ 0) (σ 3)) v)) := ⟨_, rfl⟩
  obtain ⟨Hf, hHf⟩ : ∃ Hf, Hf = 4 * (4 * (4 * T * T) * T) * (4 * (4 * T * T) * T) * M := ⟨_, rfl⟩
  have hch : IsCh g Hf F := by
    rw [hF, hHf]
    refine IsCh.mono (Nat.le_mul_of_pos_right _ hM1) ?_
    exact (((IsCh.atom (hb 0) _).mul hg1 (IsCh.atom (hb 1) _)).mul hg1 (IsCh.atom (hb 2) _)).mul hg1
      (((IsCh.atom (hb 0).conj _).mul hg1 (IsCh.atom (hb 1).conj _)).mul hg1 (IsCh.atom (hb 2).conj _))
  obtain ⟨ι, hι, B, bb, V, a₀, hat, hB, hFe⟩ := hch
  have hMHf : M ≤ Hf := by
    rw [hHf]
    refine Nat.le_mul_of_pos_left _ ?_
    positivity
  have hMHfr : (M : ℝ) ≤ Hf := by exact_mod_cast hMHf
  -- the values of the product along the scales
  have hval : ∀ n v, Ph (q n) y σ φ v.snd.snd v.fst * conj (Ph (q n) y σ φ v.snd.snd v.snd.fst) =
      F (q n • v) := by
    intro n v
    have k1 : ∀ (k : Fin 3) (γ : ℝ), φ k (y + q n * (v.snd.snd + γ * v.fst)) =
        (b k).eval (lnA γ (q n • v)) := by
      intro k γ
      rw [hbe k, map_smul]
      rfl
    have k2 : ∀ (k : Fin 3) (γ : ℝ), conj (φ k (y + q n * (v.snd.snd + γ * v.snd.fst))) =
        (b k).conj.eval (lnB γ (q n • v)) := by
      intro k γ
      rw [hbe k, eval_conj, map_smul]
      rfl
    unfold Ph
    rw [map_mul, map_mul, k1, k1, k1, k2, k2, k2, hF]
    first
      | done
      | rfl
  -- the count for `δ²`
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hδ21 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hmem : ∀ n ∈ N.filter (fun n => δ < trn (q n) y σ (w n) φ), n ∈ N ∧ δ < trn (q n) y σ (w n) φ :=
    fun n hn => Finset.mem_filter.1 hn
  have hcnt := hcore hat.base hat.dim hat.height hat.supp hat.gev hB hq0 hq
    (N.filter fun n => δ < trn (q n) y σ (w n) φ) hδ2 hδ21 (ϑ := fun n => th (q n) y (σ 0) (w n))
    (fun n hn => th_cont (hwN n (hmem n hn).1))
    (fun n hn v => (th_le (hq0 n) (hwN n (hmem n hn).1) v).trans (by linarith))
    (fun n hn v v' => (th_lip (hq0 n) (hwN n (hmem n hn).1) v v').trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun n hn v hv => th_supp (hq0 n) hc (hwN n (hmem n hn).1) (hyN n (hmem n hn).1) v hv)
    (fun n hn u => th_mean (hq0 n) hc (hwN n (hmem n hn).1) (hyN n (hmem n hn).1) (by linarith) u)
    (fun n hn => by
      obtain ⟨hnN, hgt⟩ := hmem n hn
      have h1 := tt_star (σ := σ) (hq0 n) hc (hwN n hnN) (hyN n hnN) fun k => acol_cont (hφ k)
      have h2 : ∫ v : Z3, th (q n) y (σ 0) (w n) v *
          (Ph (q n) y σ φ v.snd.snd v.fst * conj (Ph (q n) y σ φ v.snd.snd v.snd.fst)) =
          a₀.c * ∫ v, th (q n) y (σ 0) (w n) v * mchart B bb V a₀.C a₀.χ (q n • v) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        show th (q n) y (σ 0) (w n) v * (Ph (q n) y σ φ v.snd.snd v.fst *
          conj (Ph (q n) y σ φ v.snd.snd v.snd.fst)) = _
        rw [hval, hFe]
        ring
      have h3 : 0 ≤ ∫ h, ‖Tn (q n) y σ (w n) φ h‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h4 : ‖∫ v, th (q n) y (σ 0) (w n) v * mchart B bb V a₀.C a₀.χ (q n • v)‖ =
          ∫ h, ‖Tn (q n) y σ (w n) φ h‖ ^ 2 := by
        have h5 := congrArg norm (h2.symm.trans h1)
        rwa [norm_mul, hat.unit, one_mul, Complex.norm_real, Real.norm_of_nonneg h3] at h5
      rw [h4]
      exact ((Real.lt_sqrt hδ.le).1 hgt).le)
  -- the budget
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hM0 : (0 : ℝ) < M := by linarith
  have eH : (Hf : ℝ) = 1024 * M * (T : ℝ) ^ 6 := by
    rw [hHf]
    push_cast
    ring
  have eL : Real.log Hf = Real.log (1024 * M) + 6 * Real.log T := by
    rw [eH, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlT : Real.log T ≤ 5 + Real.log H * (4 + Real.log H ^ 2) := by
    rw [hT]
    exact trH_log H
  have e2 : Real.log (1 / δ ^ 2) = 2 * Real.log (1 / δ) := by
    rw [← one_div_pow, Real.log_pow]
    norm_num
  have hy0 : 0 ≤ Real.log H + Real.log (1 / δ) := add_nonneg hlogH hlogδ
  refine hcnt.trans (hK hy0 (add_nonneg (Real.log_natCast_nonneg _)
    (Real.log_nonneg ((one_le_div hδ2).2 hδ21))) (le_trans ?_ (hK₁ _ hy0)))
  beta_reduce
  rw [eL, e2]
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log H + Real.log (1 / δ) := ⟨_, rfl⟩
  have hHu : Real.log H ≤ u := by linarith
  have hδu : Real.log (1 / δ) ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  rw [← hu]
  have h1 : Real.log H * (4 + Real.log H ^ 2) ≤ u * (4 + u * u) := by
    have h2 : Real.log H ^ 2 ≤ u * u := by
      rw [sq]
      exact mul_le_mul hHu hHu hlogH hu0
    exact mul_le_mul hHu (by linarith) (by positivity) hu0
  linarith

/-- **Lemma 5.7, the small-norm sum.** -/
theorem lemma_5_7_sum {g : ℕ} (hg : 5 ≤ g) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : ∃ (K : ℕ) (Cs : ℝ),
    ∀ {H : ℕ}, 2 ≤ H → ∀ (σ : Equiv.Perm (Fin 4)) {φ : Fin 3 → ℝ → ℂ}, (∀ k, φ k ∈ ACol g H) →
      ∀ (y : ℝ) {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ (N : Finset ℤ) {a : ℤ → ℝ}
        {w : ℤ → ℝ → ℝ → ℂ}, (∀ n ∈ N, y ∈ Set.Ico (a n) (a n + q n)) →
        (∀ n ∈ N, SK (a n) (q n) c D (w n)) → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∑ n ∈ N.filter (fun n => trn (q n) y σ (w n) φ ≤ δ), trn (q n) y σ (w n) φ ≤
          Cs * (δ * (1 + Real.log H + Real.log (1 / δ)) ^ K) := by
  obtain ⟨K, hK⟩ := lemma_5_7_count hg hc hD
  refine ⟨K, bandC K * K, ?_⟩
  intro H hH σ φ hφ y q hq0 hq N a w hyN hwN δ hδ hδ1
  refine small_sum N (fun n => trn (q n) y σ (w n) φ) (fun n _ => Real.sqrt_nonneg _) (Nat.cast_nonneg K)
    (Real.log_natCast_nonneg H) K (fun x hx hx1 => ?_) hδ hδ1
  refine (hK hH σ hφ y hq0 hq N hyN hwN hx hx1).trans (le_of_eq ?_)
  unfold pb
  rw [add_assoc]

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (p. 37): the transposed norm bounds the form

`form_le_trn` — the form of an `L²` input `G` in the free position with the three columns is at most
`trn` times the normalized `L²` norm of `G`.  So `trn` is an upper bound for the `A_I` of the paper, and the
count and the small-norm sum of `Section05/Lemma5_7.lean` apply to `A_I`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Weyl
open MeanZero (SK Sm gap)
open VonNeumann (nrm HI_scale)
open Detect (Zs Zs_apply)
open Decomposition (ν0)
open LocalFit (FF FF_prod form_eq_FF cls_norm_sq cls_norm_le)
open scoped Classical Real ComplexConjugate ENNReal

noncomputable section

/-- Cauchy–Schwarz on the line. -/
theorem cs_line {f g : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    ‖∫ x, f x * g x‖ ≤ √(∫ x, ‖f x‖ ^ 2) * √(∫ x, ‖g x‖ ^ 2) := by
  have e2 : ENNReal.ofReal (2 : ℝ) = 2 := by
    rw [ENNReal.ofReal_ofNat]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_norm_le_Lp_mul_Lq hpq (f := f) (g := g) (μ := (volume : Measure ℝ))
    (by rw [e2]; exact hf) (by rw [e2]; exact hg)
  have hs : ∀ F : ℝ → ℂ, (∫ x, ‖F x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∫ x, ‖F x‖ ^ 2) := by
    intro F
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => Real.rpow_two _)
  rw [hs, hs] at h
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) h)
  exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)

variable {a r c D y : ℝ} {w : ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {φ : Fin 3 → ℝ → ℂ}

/-- The normalized input, moved to the path point; zero outside the interval. -/
def gsh (a r y : ℝ) (G : ℝ → ℂ) (h : ℝ) : ℂ := (Set.Ico (0 : ℝ) 1).indicator (nrm a r G) (h + (y - a) / r)

theorem gsh_mem {G : ℝ → ℂ} (hG : MemLp (nrm a r G) 2 ν0) : MemLp (gsh a r y G) 2 (volume : Measure ℝ) := by
  have h1 : MemLp ((Set.Ico (0 : ℝ) 1).indicator (nrm a r G)) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).2 hG
  exact h1.comp_measurePreserving (measurePreserving_add_right volume ((y - a) / r))

theorem gsh_sq (G : ℝ → ℂ) : ∫ h, ‖gsh a r y G h‖ ^ 2 = ∫ u, ‖nrm a r G u‖ ^ 2 ∂ν0 := by
  have h1 : ∫ h, ‖gsh a r y G h‖ ^ 2 = ∫ u, ‖(Set.Ico (0 : ℝ) 1).indicator (nrm a r G) u‖ ^ 2 :=
    integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u => ‖(Set.Ico (0 : ℝ) 1).indicator (nrm a r G) u‖ ^ 2) ((y - a) / r)
  have h2 : (fun u => ‖(Set.Ico (0 : ℝ) 1).indicator (nrm a r G) u‖ ^ 2) =
      (Set.Ico (0 : ℝ) 1).indicator fun u => ‖nrm a r G u‖ ^ 2 := by
    funext u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, norm_zero, zero_pow two_ne_zero]
  rw [h1, h2]
  exact integral_indicator measurableSet_Ico

/-- On the support of the kernel the moved input is the input. -/
theorem gsh_eq (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) {l : Fin 4} (G : ℝ → ℂ) (h t : ℝ) :
    Wn r y l w (h, t) * G (y + r * h) = Wn r y l w (h, t) * gsh a r y G h := by
  by_cases h0 : Wn r y l w (h, t) = 0
  · rw [h0, zero_mul, zero_mul]
  · have h1 := hw.supp _ _ h0 l
    have e : y + r * h - ((l : ℕ) : ℝ) * (r * t) + ((l : ℕ) : ℝ) * (r * t) = y + r * h := by ring
    have h1' : a + c * r ≤ y + r * h ∧ y + r * h ≤ a + r - c * r := by
      rw [← e]
      exact h1
    have hcr := mul_pos hc hr
    have e2 : r * (h + (y - a) / r) = y + r * h - a := by
      rw [mul_add, mul_div_cancel₀ _ hr.ne']
      ring
    have hmem : h + (y - a) / r ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · refine le_of_mul_le_mul_left ?_ hr
        rw [e2, mul_zero]
        linarith [h1'.1]
      · refine lt_of_mul_lt_mul_left ?_ hr.le
        rw [e2, mul_one]
        linarith [h1'.2]
    unfold gsh
    rw [Set.indicator_of_mem hmem]
    show _ = _ * G (a + r * (h + (y - a) / r))
    rw [e2]
    congr 2
    ring

/-- **The form is at most the transposed norm times the norm of the free input.** -/
theorem form_le_trn (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (hy : y ∈ Set.Ico a (a + r))
    (cφ : ∀ k, Continuous (φ k)) {G : ℝ → ℂ} (mG : Measurable G) (hG : eLpNorm (nrm a r G) 2 ν0 ≤ 1) :
    ‖FF r w σ G (φ 0) (φ 1) (φ 2)‖ ≤ trn r y σ w φ := by
  have hGm : MemLp (nrm a r G) 2 ν0 :=
    hG.trans_lt ENNReal.one_lt_top
  have hgs := gsh_mem (y := y) hGm
  have hD := hw.D_nonneg
  -- the kernel times the columns
  obtain ⟨Kp, hKp⟩ : ∃ Kp : ℝ × ℝ → ℂ, Kp = fun p => Wn r y (σ 0) w p * Ph r y σ φ p.1 p.2 := ⟨_, rfl⟩
  have cP : Continuous fun p : ℝ × ℝ => Ph r y σ φ p.1 p.2 := by
    have hl : ∀ g : ℝ, Continuous fun p : ℝ × ℝ => y + r * (p.1 + g * p.2) := fun g =>
      continuous_const.add (continuous_const.mul (continuous_fst.add (continuous_const.mul continuous_snd)))
    exact (((cφ 0).comp (hl _)).mul ((cφ 1).comp (hl _))).mul ((cφ 2).comp (hl _))
  have cK : Continuous Kp := by
    rw [hKp]
    exact (Wn_sm hw 0).continuous.mul cP
  have sK : ∀ h t, Kp (h, t) ≠ 0 → h ∈ Set.Icc (-1 : ℝ) 1 ∧ t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro h t h0
    rw [hKp] at h0
    have h1 := Wn_supp hr hc hw hy (left_ne_zero_of_mul h0)
    exact ⟨abs_le.1 h1.1, abs_le.1 h1.2⟩
  obtain ⟨E, hE⟩ : ∃ E, ∀ p, ‖Kp p‖ ≤ E := by
    have hcs : HasCompactSupport Kp :=
      HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp => by
          by_contra h0
          exact hp (sK p.1 p.2 h0)
    exact cK.bounded_above_of_compact_support hcs
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hT : ∀ h, Tn r y σ w φ h = ∫ t, Kp (h, t) := fun h => by
    rw [hKp]
    rfl
  -- the transposed form is in `L²`
  have hTs : ∀ h, h ∉ Set.Icc (-1 : ℝ) 1 → Tn r y σ w φ h = 0 := by
    intro h hh
    rw [hT]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    by_contra h0
    exact hh (sK h t h0).1
  have hTb : ∀ h, ‖Tn r y σ w φ h‖ ≤ 2 * 1 * E := by
    intro h
    rw [hT]
    refine int_ball zero_le_one (fun t ht => ?_) fun t => hE _
    by_contra h0
    exact absurd (abs_le.2 (sK h t h0).2) (not_le.2 ht)
  have mT : StronglyMeasurable (Tn r y σ w φ) := by
    have h1 : StronglyMeasurable fun h => ∫ t, Kp (h, t) :=
      cK.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    have h2 : Tn r y σ w φ = fun h => ∫ t, Kp (h, t) := funext hT
    rw [h2]
    exact h1
  have lT : MemLp (Tn r y σ w φ) 2 (volume : Measure ℝ) := by
    have h1 : (Set.Icc (-1 : ℝ) 1).indicator (Tn r y σ w φ) = Tn r y σ w φ := by
      funext h
      by_cases hh : h ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hh]
      · rw [Set.indicator_of_notMem hh, hTs h hh]
    rw [← h1]
    refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 ?_
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact MemLp.of_bound mT.aestronglyMeasurable (2 * 1 * E) (ae_of_all _ hTb)
  -- the integrand on the plane
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ × ℝ → ℂ, Q = fun p => gsh a r y G p.1 * Kp p := ⟨_, rfl⟩
  have iQ : Integrable Q ((volume : Measure ℝ).prod volume) := by
    have i1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (gsh a r y G)) (volume : Measure ℝ) := by
      refine (integrable_indicator_iff measurableSet_Icc).2 ?_
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      exact (hgs.mono_measure Measure.restrict_le_self).integrable one_le_two
    have i2 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ => (E : ℝ)) (volume : Measure ℝ) :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    have hm : AEStronglyMeasurable Q ((volume : Measure ℝ).prod volume) := by
      rw [hQ]
      exact (hgs.aestronglyMeasurable.comp_fst (ν := (volume : Measure ℝ))).mul cK.aestronglyMeasurable
    refine (i1.norm.mul_prod i2).mono' hm (ae_of_all _ fun p => ?_)
    obtain ⟨h, t⟩ := p
    rw [hQ]
    show ‖gsh a r y G h * Kp (h, t)‖ ≤ ‖(Set.Icc (-1 : ℝ) 1).indicator (gsh a r y G) h‖ *
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ => E) t
    by_cases h0 : Kp (h, t) = 0
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => hE0) _)
    · obtain ⟨h1, h2⟩ := sK h t h0
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, norm_mul]
      exact mul_le_mul_of_nonneg_left (hE _) (norm_nonneg _)
  -- the form in the coordinates `(h, t)`
  have hform : FF r w σ G (φ 0) (φ 1) (φ 2) = ∫ h, gsh a r y G h * Tn r y σ w φ h := by
    have s1 : FF r w σ G (φ 0) (φ 1) (φ 2) = ∫ x, ∫ t, Q (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t, t) := by
      have s2 : FF r w σ G (φ 0) (φ 1) (φ 2) = LocalForm.HI 1 (fun x t => w (y + r * x) (r * t))
          (fun j u => Zs σ G (φ 0) (φ 1) (φ 2) j (y + r * u)) := HI_scale hr y w _
      have z0 : (fun u => Zs σ G (φ 0) (φ 1) (φ 2) (σ 0) (y + r * u)) = fun u => G (y + r * u) := by
        rw [Zs_apply]
        first
          | done
          | rfl
      have z1 : (fun u => Zs σ G (φ 0) (φ 1) (φ 2) (σ 1) (y + r * u)) = fun u => φ 0 (y + r * u) := by
        rw [Zs_apply]
        first
          | done
          | rfl
      have z2 : (fun u => Zs σ G (φ 0) (φ 1) (φ 2) (σ 2) (y + r * u)) = fun u => φ 1 (y + r * u) := by
        rw [Zs_apply]
        first
          | done
          | rfl
      have z3 : (fun u => Zs σ G (φ 0) (φ 1) (φ 2) (σ 3) (y + r * u)) = fun u => φ 2 (y + r * u) := by
        rw [Zs_apply]
        first
          | done
          | rfl
      rw [s2, form_eq_FF 1 (fun x t => w (y + r * x) (r * t)) σ, z0, z1, z2, z3, FF_prod, one_pow, inv_one,
        Complex.ofReal_one, one_mul]
      refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
      obtain ⟨h, hh⟩ : ∃ h, h = x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t := ⟨_, rfl⟩
      have e0 : w (y + r * x) (r * t) = Wn r y (σ 0) w (h, t) := by
        show _ = w (y + r * h - (((σ 0 : Fin 4) : ℕ) : ℝ) * (r * t)) (r * t)
        congr 1
        rw [hh]
        ring
      have eg : ∀ k : Fin 4, x + (((σ k : Fin 4) : ℕ) : ℝ) * t = h + gap (σ 0) (σ k) * t := by
        intro k
        rw [hh]
        unfold gap
        ring
      show w (y + r * x) (r * t) * (G (y + r * (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t)) *
        φ 0 (y + r * (x + (((σ 1 : Fin 4) : ℕ) : ℝ) * t)) * φ 1 (y + r * (x + (((σ 2 : Fin 4) : ℕ) : ℝ) * t)) *
          φ 2 (y + r * (x + (((σ 3 : Fin 4) : ℕ) : ℝ) * t))) = Q (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t, t)
      rw [e0, eg 1, eg 2, eg 3, ← hh, hQ, hKp]
      show Wn r y (σ 0) w (h, t) * (G (y + r * h) * φ 0 (y + r * (h + gap (σ 0) (σ 1) * t)) *
        φ 1 (y + r * (h + gap (σ 0) (σ 2) * t)) * φ 2 (y + r * (h + gap (σ 0) (σ 3) * t))) =
          gsh a r y G h * (Wn r y (σ 0) w (h, t) * Ph r y σ φ h t)
      have h1 := gsh_eq (y := y) hr hc hw (l := σ 0) G h t
      unfold Ph
      calc _ = Wn r y (σ 0) w (h, t) * G (y + r * h) * (φ 0 (y + r * (h + gap (σ 0) (σ 1) * t)) *
            φ 1 (y + r * (h + gap (σ 0) (σ 2) * t)) * φ 2 (y + r * (h + gap (σ 0) (σ 3) * t))) := by ring
        _ = _ := by
            rw [h1]
            ring
    -- the shear
    have mQ' : AEStronglyMeasurable (fun p : ℝ × ℝ => Q (p.1 + (((σ 0 : Fin 4) : ℕ) : ℝ) * p.2, p.2))
        ((volume : Measure ℝ).prod volume) := by
      have hms : Measurable (gsh a r y G) := by
        have h1 : Measurable (nrm a r G) :=
          mG.comp (measurable_const.add (measurable_const.mul measurable_id))
        exact (h1.indicator measurableSet_Ico).comp (measurable_id.add measurable_const)
      have h2 : Measurable Q := by
        rw [hQ]
        exact (hms.comp measurable_fst).mul cK.measurable
      exact (h2.comp ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk
        measurable_snd)).aestronglyMeasurable
    have iQs := (integrable_prod_iff' iQ.1).1 iQ
    have iQ' : Integrable (fun p : ℝ × ℝ => Q (p.1 + (((σ 0 : Fin 4) : ℕ) : ℝ) * p.2, p.2))
        ((volume : Measure ℝ).prod volume) := by
      refine (integrable_prod_iff' mQ').2 ⟨?_, ?_⟩
      · filter_upwards [iQs.1] with t ht
        exact ht.comp_add_right ((((σ 0 : Fin 4) : ℕ) : ℝ) * t)
      · refine iQs.2.congr (ae_of_all _ fun t => ?_)
        exact (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u => ‖Q (u, t)‖)
          ((((σ 0 : Fin 4) : ℕ) : ℝ) * t)).symm
    calc FF r w σ G (φ 0) (φ 1) (φ 2) = ∫ x, ∫ t, Q (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t, t) := s1
      _ = ∫ t, ∫ x, Q (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t, t) :=
          integral_integral_swap (f := fun x t => Q (x + (((σ 0 : Fin 4) : ℕ) : ℝ) * t, t)) iQ'
      _ = ∫ t, ∫ h, Q (h, t) := integral_congr_ae (ae_of_all _ fun t =>
          integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun h => Q (h, t))
            ((((σ 0 : Fin 4) : ℕ) : ℝ) * t))
      _ = ∫ h, ∫ t, Q (h, t) := (integral_integral_swap (f := fun h t => Q (h, t)) iQ).symm
      _ = ∫ h, gsh a r y G h * Tn r y σ w φ h := integral_congr_ae (ae_of_all _ fun h => by
          show ∫ t, Q (h, t) = _
          beta_reduce
          rw [hT, ← integral_const_mul, hQ]
          first
            | done
            | rfl)
  -- Cauchy–Schwarz
  have hg1 : √(∫ h, ‖gsh a r y G h‖ ^ 2) ≤ 1 := by
    rw [gsh_sq, ← cls_norm_sq hGm, Real.sqrt_sq (norm_nonneg _)]
    exact cls_norm_le hGm hG
  rw [hform]
  refine (cs_line hgs lT).trans ?_
  calc √(∫ h, ‖gsh a r y G h‖ ^ 2) * √(∫ h, ‖Tn r y σ w φ h‖ ^ 2) ≤ 1 * √(∫ h, ‖Tn r y σ w φ h‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hg1 (Real.sqrt_nonneg _)
    _ = trn r y σ w φ := one_mul _

end

end TrilinearHilbert.Manuscript.Bands
