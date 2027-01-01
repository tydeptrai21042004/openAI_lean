/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.Lemma8_11_and_8_12
import TrilinearHilbert.Section09.Equation29
import TrilinearHilbert.Section09.Proposition9_2
import TrilinearHilbert.Section09.Proposition9_3

/-!
# Equation (33)

## Contents

1. The amplitudes `a'_j` in (33) (pp. 79, 81)
2. Equation (33) (pp. 78-81): from the local form to the tested component tuples
3. Equation (33) in dyadic bins, and the tested label tuples (pp. 81, 87)
4. The average over the fresh offset, three core roles (pp. 78, 80-81)
5. Equation (33) with three core roles (pp. 78-81)
6. Equation (33) in dyadic bins, three core roles (pp. 79-81, 87)
-/

/-!
# The amplitudes `a'_j` in (33) (pp. 79, 81)

* `mk01`, `mk_congr` — a mask takes the values zero and one, and depends only on the good heights in the sampling range;
* `core_agree` — the core modes of one minimal CURRENT component have the same good heights in the upper range;
* `szD`, `selD`, `selM`, **`sel_union`** — the selected modes of a component are a union of full core subtotals of (26);
* `aS` — the amplitude bound of (30); **`aS_le`**, **`aS_sq`** — the bounds `a'_j ≤ C σ_F` and `E (a'_j)² ≤ C (2δ_*)^{n_j} σ_F²`;
* **`amp_sel`** — equation (30) for the polynomials of (29).
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Side Components Freq
open scoped Classical

noncomputable section

/-! ### Masks -/

section Mk

variable {m : ℕ} {Hh : Type*} {Hs : Finset Hh}

theorem ind01 (p : Prop) : ind p = 0 ∨ ind p = 1 := by
  by_cases h : p
  · exact Or.inr (ind_true h)
  · exact Or.inl (ind_false h)

theorem cnd01 (good : Hh → Prop) (i j : Fin m) (h : Hh) : cnd good i j h = 0 ∨ cnd good i j h = 1 := by
  unfold cnd
  split_ifs
  · exact ind01 _
  · exact ind01 _
  · exact Or.inr rfl

theorem prod01 {I : Type*} (s : Finset I) (f : I → ℝ) (h : ∀ i ∈ s, f i = 0 ∨ f i = 1) : ∏ i ∈ s, f i = 0 ∨ ∏ i ∈ s, f i = 1 := by
  by_cases h0 : ∃ i ∈ s, f i = 0
  · obtain ⟨i, hi, h1⟩ := h0
    exact Or.inl (prod_eq_zero hi h1)
  · exact Or.inr (prod_eq_one fun i hi => (h i hi).resolve_left fun h1 => h0 ⟨i, hi, h1⟩)

private theorem cmps_card_le {V : Type*} {L : Finset V} {A : V → V → Prop} {Q : Finset V} : (cmps L A Q).card ≤ Q.card := by
  unfold cmps
  exact card_image_le

private theorem mem_filter_dec' {α : Type*} {s : Finset α} {p : α → Prop} {dp : DecidablePred p} {a : α}
    (h : a ∈ @Finset.filter α p dp s) : a ∈ s ∧ p a := Finset.mem_filter.1 h

/-- **A mask is an indicator.** -/
theorem mk01 {n : ℕ} (good : Hh → Prop) (φ : Fin n → Fin m) (η : Fin n → Hh) (h : Hh) (j : Fin m) :
    mk good φ η h j = 0 ∨ mk good φ η h j = 1 := by
  unfold Mask1.mk
  rcases prod01 univ (fun i => cnd good (φ i) j (η i)) fun i _ => cnd01 _ _ _ _ with h1 | h1
  · left
    rw [h1, zero_mul]
  · rw [h1, one_mul]
    exact ind01 _

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

/-- A mask depends only on the good heights in the sampling range. -/
theorem mk_congr {n : ℕ} {good good' : Hh → Prop} (hg : ∀ h ∈ Hs, (good h ↔ good' h)) (φ : Fin n → Fin m)
    {η : Fin n → Hh} (hη : η ∈ hist Hs n) {h : Hh} (hh : h ∈ Hs) (j : Fin m) : mk good φ η h j = mk good' φ η h j := by
  have h1 : ∀ i, η i ∈ Hs := Fintype.mem_piFinset.1 hη
  unfold Mask1.mk
  rw [ind_congr (hg h hh)]
  refine congrArg (fun y => y * ind (good' h)) (prod_congr rfl fun i _ => ?_)
  unfold cnd
  rw [ind_congr (hg _ (h1 i)), ind_congr (not_congr (hg _ (h1 i)))]

/-- A mode with a nonzero mask is good at the final height and bad at the trials assigned to its role. -/
theorem mk_ne {n : ℕ} {good : Hh → Prop} {φ : Fin n → Fin m} {η : Fin n → Hh} {h : Hh} {j : Fin m}
    (hk : mk good φ η h j ≠ 0) : good h ∧ ∀ i, φ i = j → ¬ good (η i) := by
  unfold Mask1.mk at hk
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hk
  refine ⟨by_contra fun h3 => h2 (ind_false h3), fun i hi => ?_⟩
  have h3 := prod_ne_zero_iff.1 h1 i (mem_univ i)
  unfold cnd at h3
  rw [if_pos hi.symm] at h3
  exact by_contra fun h4 => h3 (ind_false h4)

theorem frac_mono {p q : Hh → Prop} (h : ∀ x ∈ Hs, p x → q x) : frac Hs p ≤ frac Hs q := by
  unfold frac
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
  by_cases hp : p x
  · rw [ind_true hp, ind_true (h x hx hp)]
  · rw [ind_false hp]
    exact ind_nonneg _

/-- The fraction of the heights at which one of several conditions fails. -/
theorem frac_union (good : Fin m → Hh → Prop) : frac Hs (fun h => ¬ ∀ j, good j h) ≤ ∑ j, frac Hs fun h => ¬ good j h := by
  unfold frac
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
  by_cases hp : ∀ j, good j x
  · rw [ind_false (not_not.2 hp)]
    exact sum_nonneg fun j _ => ind_nonneg _
  · rw [ind_true hp]
    obtain ⟨j, hj⟩ := not_forall.1 hp
    have h1 := single_le_sum (f := fun j => ind (¬ good j x)) (fun j _ => ind_nonneg _) (mem_univ j)
    have h2 : ind (¬ good j x) = 1 := ind_true hj
    exact h2.symm.le.trans h1

end Mk

/-! ### The selected modes -/

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝔐 : MData Sc d' Prim l w} {birth : Fin d' → Set ℝ}
  {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {nB N : ℕ} {W Dc δc : ℝ}
  {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))} {Jm : ℕ} {δ : ℝ}

/-- The sampling range of the heights. -/
def hup (δ : ℝ) (Jm : ℕ) : Finset ℕ := Icc ⌈4 * δ * Jm⌉₊ Jm

/-- The good heights of a mode. -/
def gd (𝔐 : MData Sc d' Prim l w) (i : ℕ) (x : ℝ) (m : Fin d') (h : ℕ) : Prop := (𝔐.sy x).Good i h m

/-- **The core modes of a minimal CURRENT component have the same good heights.** -/
theorem core_agree (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ Jm) {i : ℕ} {x : ℝ} {Q D : Finset (Fin d')}
    (hD : D ∈ cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) Q) {m m' : Fin d'} (hm : m ∈ coreM 𝔐 Jm δ i x D)
    (hm' : m' ∈ coreM 𝔐 Jm δ i x D) : ∀ h ∈ hup δ Jm, (gd 𝔐 i x m h ↔ gd 𝔐 i x m' h) := by
  intro h hh
  obtain ⟨a, _, rfl⟩ := mem_cmps.1 hD
  obtain ⟨h1, h2⟩ := mem_filter.1 hm
  obtain ⟨h3, h4⟩ := mem_filter.1 hm'
  have c1 := mem_comp.1 h1
  have c2 := mem_comp.1 h3
  exact (System.core_coherence hδ hδ' hJ c1.1 c2.1 h2 h4 (c1.2.symm.trans c2.2) (mem_Icc.1 hh).1).2

variable (𝔐 hΨ Jm δ)

/-- The term of a minimal component in (26). -/
def szD (e₀ : ℝ) (i s : ℕ) (x : ℝ) (β : Fin d' → ℂ) (D : Finset (Fin d')) : ℝ :=
  ‖cu hΨ s (gi l w s x) (coreM 𝔐 Jm δ i x D) β‖ ^ 2 / gs w s + e₀ * (∑ m ∈ coreM 𝔐 Jm δ i x D, ‖β m‖) ^ 2

/-- The selected minimal components inside `F`, for the assignment `ψ`, the history `η` and the final height `h`. -/
def selD {mr n : ℕ} (i : ℕ) (x : ℝ) (F : Finset (Fin d')) (ψ : Fin n → Fin mr) (η : Fin n → ℕ) (h : ℕ) (j : Fin mr) :
    Finset (Finset (Fin d')) :=
  (cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) F).filter fun D => ∃ m ∈ coreM 𝔐 Jm δ i x D, mk (gd 𝔐 i x m) ψ η h j ≠ 0

/-- The selected modes inside `F`. -/
def selM {mr n : ℕ} (i : ℕ) (x : ℝ) (F : Finset (Fin d')) (ψ : Fin n → Fin mr) (η : Fin n → ℕ) (h : ℕ) (j : Fin mr) :
    Finset (Fin d') := (coreM 𝔐 Jm δ i x F).filter fun m => mk (gd 𝔐 i x m) ψ η h j ≠ 0

/-- **The amplitude bound of (30).** -/
def aS {mr n : ℕ} (e₀ : ℝ) (i s : ℕ) (x : ℝ) (β : Fin d' → ℂ) (F : Finset (Fin d')) (ψ : Fin n → Fin mr) (η : Fin n → ℕ)
    (h : ℕ) (j : Fin mr) : ℝ := Real.sqrt (4 * ∑ D ∈ selD 𝔐 Jm δ i x F ψ η h j, szD 𝔐 hΨ Jm δ e₀ i s x β D)

variable {𝔐 hΨ Jm δ}

theorem szD_nonneg {e₀ : ℝ} (he : 0 ≤ e₀) (i s : ℕ) (x : ℝ) (β : Fin d' → ℂ) (D : Finset (Fin d')) :
    0 ≤ szD 𝔐 hΨ Jm δ e₀ i s x β D :=
  add_nonneg (div_nonneg (sq_nonneg _) (gs_pos 𝔐.wpos s).le) (mul_nonneg he (sq_nonneg _))

/-- **The selected modes are a union of full core subtotals.** -/
theorem sel_union (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ Jm) {mr n i : ℕ} {x : ℝ} {F : Finset (Fin d')}
    (hF : F ⊆ (𝔐.sy x).list i) (hcl : ∀ m ∈ F, comp ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) m ⊆ F) (ψ : Fin n → Fin mr)
    {η : Fin n → ℕ} (hη : η ∈ hist (hup δ Jm) n) {h : ℕ} (hh : h ∈ hup δ Jm) (j : Fin mr) :
    selM 𝔐 Jm δ i x F ψ η h j = (selD 𝔐 Jm δ i x F ψ η h j).biUnion fun D => coreM 𝔐 Jm δ i x D := by
  have h1 := cmps_union (A := (𝔐.sy x).cur i 0) hF hcl
  ext m
  rw [mem_biUnion]
  constructor
  · intro hm
    obtain ⟨g1, g2⟩ := mem_filter.1 hm
    obtain ⟨g3, g4⟩ := mem_filter.1 g1
    rw [← h1] at g3
    obtain ⟨D, hD, hmD⟩ := mem_biUnion.1 g3
    have hmc : m ∈ coreM 𝔐 Jm δ i x D := mem_filter.2 ⟨hmD, g4⟩
    exact ⟨D, mem_filter.2 ⟨hD, m, hmc, g2⟩, hmc⟩
  · rintro ⟨D, hD, hm⟩
    obtain ⟨g1, m', hm', g2⟩ := mem_filter.1 hD
    obtain ⟨g3, g4⟩ := mem_filter.1 hm
    have g5 : m ∈ F := by
      rw [← h1]
      exact mem_biUnion.2 ⟨D, g1, g3⟩
    refine mem_filter.2 ⟨mem_filter.2 ⟨g5, g4⟩, ?_⟩
    rw [mk_congr (core_agree hδ hδ' hJ g1 hm hm') ψ hη hh j]
    exact g2

theorem aS_nonneg {mr n : ℕ} {e₀ : ℝ} {i s : ℕ} {x : ℝ} {β : Fin d' → ℂ} {F : Finset (Fin d')} {ψ : Fin n → Fin mr}
    {η : Fin n → ℕ} {h : ℕ} {j : Fin mr} : 0 ≤ aS 𝔐 hΨ Jm δ e₀ i s x β F ψ η h j := Real.sqrt_nonneg _

theorem sigF_nonneg {e₀ : ℝ} (he : 0 ≤ e₀) (i s : ℕ) (x : ℝ) (β : Fin d' → ℂ) (F : Finset (Fin d')) :
    0 ≤ sigF 𝔐 hΨ Jm δ e₀ i s x β F := sum_nonneg fun D _ => szD_nonneg (hΨ := hΨ) (Jm := Jm) (δ := δ) he i s x β D

/-- **The deterministic bound** `a'_j ≤ 2 σ_F`. -/
theorem aS_le {mr n : ℕ} {e₀ : ℝ} (he : 0 ≤ e₀) {i s : ℕ} {x : ℝ} {β : Fin d' → ℂ} {F : Finset (Fin d')}
    {ψ : Fin n → Fin mr} {η : Fin n → ℕ} {h : ℕ} {j : Fin mr} :
    aS 𝔐 hΨ Jm δ e₀ i s x β F ψ η h j ≤ Real.sqrt (4 * sigF 𝔐 hΨ Jm δ e₀ i s x β F) := by
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => szD_nonneg he i s x β D

/-- **The second moment over the histories** `E (a'_j)² ≤ (2δ_*)^{n_j} (2σ_F)²`. -/
theorem aS_sq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ Jm) {mr n : ℕ} {e₀ : ℝ} (he : 0 ≤ e₀) {i s : ℕ} {x : ℝ}
    {β : Fin d' → ℂ} {F : Finset (Fin d')} (ψ : Fin n → Fin mr) {h : ℕ} (j : Fin mr) :
    (((hup δ Jm).card : ℝ)⁻¹) ^ n * ∑ η ∈ hist (hup δ Jm) n, aS 𝔐 hΨ Jm δ e₀ i s x β F ψ η h j ^ 2 ≤
      (2 * δ) ^ nj ψ j * Real.sqrt (4 * sigF 𝔐 hΨ Jm δ e₀ i s x β F) ^ 2 := by
  have hne : (hup δ Jm).Nonempty := by
    refine nonempty_Icc.2 (Nat.ceil_le.2 ?_)
    have h1 : 4 * δ * (Jm : ℝ) ≤ 1 * Jm := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hc : (0 : ℝ) < (hup δ Jm).card := Nat.cast_pos.2 (card_pos.2 hne)
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (sigF_nonneg he i s x β F))]
  -- the bad heights of a minimal component
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset (Fin d') → ℕ → Prop, ∀ D h, bad D h = ∃ m ∈ coreM 𝔐 Jm δ i x D, ¬ gd 𝔐 i x m h :=
    ⟨_, fun _ _ => rfl⟩
  refine second_moment hne ψ j (cmps ((𝔐.sy x).list i) ((𝔐.sy x).cur i 0) F) (fun D => 4 * szD 𝔐 hΨ Jm δ e₀ i s x β D)
    (fun D _ => mul_nonneg (by norm_num) (szD_nonneg he i s x β D)) bad (fun D hD => ?_) (le_of_eq ?_) _
    (fun η hη => ?_) (by linarith)
  · -- the density of the bad heights
    by_cases hD0 : ∃ m, m ∈ coreM 𝔐 Jm δ i x D
    · obtain ⟨m, hm⟩ := hD0
      have h1 : frac (hup δ Jm) (bad D) ≤ frac (hup δ Jm) fun h => ¬ gd 𝔐 i x m h := by
        refine frac_mono fun h hh hb => ?_
        rw [hbad] at hb
        obtain ⟨m', hm', h2⟩ := hb
        exact fun h3 => h2 ((core_agree hδ hδ' hJ hD hm hm' h hh).1 h3)
      refine h1.trans ?_
      have h2 := System.core_upper_density hδ hδ' hJ (mem_filter.1 hm).2
      have h3 : ∑ h ∈ hup δ Jm, ind (¬ gd 𝔐 i x m h) = (((hup δ Jm).filter fun h => ¬ (𝔐.sy x).Good i h m).card : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun h _ => ?_
        by_cases h4 : (𝔐.sy x).Good i h m
        · have h5 : ¬ ¬ (𝔐.sy x).Good i h m := not_not.2 h4
          rw [if_neg h5]
          exact ind_false h5
        · rw [if_pos h4, Nat.cast_one]
          exact ind_true h4
      unfold frac
      rw [h3, inv_mul_le_iff₀ hc, mul_comm]
      exact h2
    · have h1 : frac (hup δ Jm) (bad D) = 0 := by
        unfold frac
        rw [sum_eq_zero, mul_zero]
        intro h _
        refine ind_false fun hb => ?_
        rw [hbad] at hb
        obtain ⟨m, hm, _⟩ := hb
        exact hD0 ⟨m, hm⟩
      rw [h1]
      linarith
  · rw [← mul_sum]
    rfl
  · -- the selected components
    unfold aS
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (sum_nonneg fun D _ => szD_nonneg he i s x β D)), mul_sum]
    unfold selD
    rw [sum_filter]
    refine sum_le_sum fun D hD => ?_
    have hpos : 0 ≤ 4 * szD 𝔐 hΨ Jm δ e₀ i s x β D := mul_nonneg (by norm_num) (szD_nonneg he i s x β D)
    by_cases hs : ∃ m ∈ coreM 𝔐 Jm δ i x D, mk (gd 𝔐 i x m) ψ η h j ≠ 0
    · rw [if_pos hs]
      obtain ⟨m, hm, hk⟩ := hs
      have h1 : ∏ k, (if ψ k = j then ind (bad D (η k)) else 1) = 1 := by
        refine prod_eq_one fun k _ => ?_
        by_cases hk' : ψ k = j
        · rw [if_pos hk']
          refine ind_true ?_
          rw [hbad]
          exact ⟨m, hm, (mk_ne hk).2 k hk'⟩
        · rw [if_neg hk']
      rw [h1, mul_one]
    · rw [if_neg hs]
      refine mul_nonneg hpos (prod_nonneg fun k _ => ?_)
      split_ifs
      · exact ind_nonneg _
      · exact zero_le_one

/-! ### Equation (30) -/

variable {d : ℕ} {𝒮 : Sel d d'} {𝒢 : Gau d} {𝒻 : Fou d}

/-- **Equation (30)** for the polynomials of (29): the torus amplitude of a core role is at most the amplitude bound of its
selected minimal components. -/
theorem amp_sel (H : MAna 𝔐 birth φ α nB N W Dc δc) (hsm : (2 * Dc / 𝔐.Xi + δc) * (N * (N * W)) ≤ 1) {i s : ℕ}
    (hi : i < nB) (hvs : Sc.vb i ≤ s) (hst : s ≤ Sc.tb i) (hx : 𝒮.x ∈ Ro l w) (hφ : ∀ m, Measurable fun y => φ y m)
    {F : Finset (Fin d')} {t : Finset (Finset (Fin d'))}
    (ht : t ⊆ cmps ((𝔐.sy 𝒮.x).list i) ((𝔐.sy 𝒮.x).cur i 0) F) (htN : t.card ≤ N)
    -- the selected modes of the role `j`
    {j : Fin 4} (hj : j ∈ 𝒮.co) (hM : 𝒮.M j = t.biUnion fun D => coreM 𝔐 Jm δ i 𝒮.x D)
    (hat : ∀ m ∈ 𝒮.M j, ∀ y, φ y m = atom (𝒢.ζ j) (𝒢.χ j) (𝒮.slope j m) (𝒮.offset j m) y)
    -- the polynomials
    {X e e' N₀ Cf E₀ B ε U ε' e₀ : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 (gs w s) e' E₀) (hCf : 1 ≤ Cf)
    {l' : Fin 4} {k : ℕ} {pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)} (hG : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) (gs w s) (B + B) ε (2 * U))
    (hU : 0 < U) (hN₀ : 0 ≤ N₀) (hE₀ : 0 ≤ E₀) (hB : 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀ ≤ B)
    -- the precision
    (h₁ : 2 * Real.pi * ε ≤ ε') (h₂ : 1 / (2 * U) ≤ ε') (hee : e + e' ≤ ε')
    (he : (2 * ε' ^ 2 + ε') * (Cf ^ 2 * N) ≤ 4 * e₀) :
    (𝒮.pol 𝒢 𝒻 l').amp pr j ≤ Real.sqrt (4 * ∑ D ∈ t, szD 𝔐 hΨ Jm δ e₀ i s 𝒮.x (𝒮.β j) D) := by
  have hw := 𝔐.wpos
  have hg := gs_pos hw s
  have hsub : ∀ D ∈ t, coreM 𝔐 Jm δ i 𝒮.x D ⊆ (𝔐.sy 𝒮.x).list i := fun D hD => (filter_subset _ _).trans (cmps_sub (ht hD))
  have hb : ∀ D ∈ t, Born l w birth s (gi l w s 𝒮.x) (coreM 𝔐 Jm δ i 𝒮.x D) := by
    intro D hD m hm y hy h1
    have h2 : gi l w (Sc.ub i) y = gi l w (Sc.ub i) 𝒮.x := gi_coarse hw ((Sc.ubvb i).trans hvs) h1
    refine H.born y hy i hi m ?_
    rw [h2]
    exact hsub D hD hm
  have hd : ∀ D ∈ t, ∀ D' ∈ t, D ≠ D' → Disjoint (coreM 𝔐 Jm δ i 𝒮.x D) (coreM 𝔐 Jm δ i 𝒮.x D') := by
    intro D hD D' hD' hne
    rw [disjoint_left]
    intro m hm hm'
    exact (cmps_sep (ht hD) (ht hD') hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).1 rfl
  have hcr : ∀ D ∈ t, ∀ D' ∈ t, D ≠ D' → Pair l w φ (2 * Dc / 𝔐.Xi + δc) s (gi l w s 𝒮.x) (coreM 𝔐 Jm δ i 𝒮.x D) s
      (gi l w s 𝒮.x) (coreM 𝔐 Jm δ i 𝒮.x D') := by
    intro D hD D' hD' hne
    refine pair_cur H hi hvs hst hx (h := 0) (hsub D hD) (hsub D' hD') fun m hm m' hm' => ?_
    exact (cmps_sep (ht hD) (ht hD') hne (mem_filter.1 hm).1 (mem_filter.1 hm').1).2
  have hroot : cS l w s (gi l w s 𝒮.x) ⊆ Ro l w := Modes.cell_root hw hx rfl
  have hA : 𝒮.A j = ∑ m ∈ t.biUnion (fun D => coreM 𝔐 Jm δ i 𝒮.x D), ‖𝒮.β j m‖ := by
    rw [← hM]
    exact if_pos hj
  have hA0 : 0 ≤ 𝒮.A j := 𝒮.A_nonneg j
  have hε' : 0 ≤ ε' := le_trans (by positivity) h₂
  -- the alternative (23) for the frequencies of the role
  have hgap : ∀ o ∈ (𝒮.pol 𝒢 𝒻 l').S j, ∀ o' ∈ (𝒮.pol 𝒢 𝒻 l').S j,
      (pr ((𝒮.pol 𝒢 𝒻 l').n j o') = pr ((𝒮.pol 𝒢 𝒻 l').n j o) ∧
        |progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o) (xiv 𝒢.ϑ 𝒮.hh) - progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o') (xiv 𝒢.ϑ 𝒮.hh)| * gs w s ≤ ε) ∨
      (pr ((𝒮.pol 𝒢 𝒻 l').n j o') ≠ pr ((𝒮.pol 𝒢 𝒻 l').n j o) ∧
        2 * U ≤ |progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o) (xiv 𝒢.ϑ 𝒮.hh) - progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o') (xiv 𝒢.ϑ 𝒮.hh)| *
          gs w s) := by
    intro o ho o' ho'
    have b1 : progressionShiftBound ((𝒮.pol 𝒢 𝒻 l').n j o) B := fun q => (nf_bd HF HS hN₀ hE₀ ho q).trans hB
    have b2 : progressionShiftBound ((𝒮.pol 𝒢 𝒻 l').n j o') B := fun q => (nf_bd HF HS hN₀ hE₀ ho' q).trans hB
    have b3 := bd_sub b1 b2
    rw [← sh_sub, mul_comm]
    by_cases hp : pr ((𝒮.pol 𝒢 𝒻 l').n j o') = pr ((𝒮.pol 𝒢 𝒻 l').n j o)
    · left
      exact ⟨hp, hG.tiny _ b3 (by rw [map_sub, hp, sub_self])⟩
    · right
      refine ⟨hp, (hG.huge _ b3 fun h0 => hp ?_).le⟩
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
  -- the approximation of the physical argument
  have hP : ∀ y ∈ cS l w s (gi l w s 𝒮.x), ‖ln ((𝒮.pol 𝒢 𝒻 l').S j) ((𝒮.pol 𝒢 𝒻 l').c j)
      (fun o => progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o) (xiv 𝒢.ϑ 𝒮.hh)) 𝒮.x y‖ ≤
        ‖phy φ (t.biUnion fun D => coreM 𝔐 Jm δ i 𝒮.x D) (𝒮.β j) y‖ +
          ε' * (Cf * ∑ m ∈ t.biUnion (fun D => coreM 𝔐 Jm δ i 𝒮.x D), ‖𝒮.β j m‖) := by
    intro y hy
    have hxc : 𝒮.x ∈ cS l w s (gi l w s 𝒮.x) := rfl
    rw [Modes.cell_eq hw] at hy hxc
    have hY : |y - 𝒮.x| ≤ gs w s := abs_le.2 ⟨by linarith [hy.1, hxc.2], by linarith [hy.2, hxc.1]⟩
    have h3 := role_approx (l := l') HG HF HS hY fun h0 => absurd hj h0
    rw [add_sub_cancel] at h3
    have h4 : ln ((𝒮.pol 𝒢 𝒻 l').S j) ((𝒮.pol 𝒢 𝒻 l').c j)
        (fun o => progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o) (xiv 𝒢.ϑ 𝒮.hh)) 𝒮.x y =
        (𝒮.pol 𝒢 𝒻 l').gl (xiv 𝒢.ϑ 𝒮.hh) j (y - 𝒮.x) := rfl
    have h5 : ‖𝒮.u 𝒢 j y‖ = ‖phy φ (t.biUnion fun D => coreM 𝔐 Jm δ i 𝒮.x D) (𝒮.β j) y‖ := by
      have h6 : phy φ (t.biUnion fun D => coreM 𝔐 Jm δ i 𝒮.x D) (𝒮.β j) y = 𝒮.arg 𝒢 j y := by
        rw [← hM]
        unfold phy Sel.arg
        exact sum_congr rfl fun m hm => by rw [hat m hm y]
      have h7 : 𝒮.u 𝒢 j y = ((𝒢.ζ j y : ℝ) : ℂ) * 𝒮.q j y := if_pos hj
      rw [h6, h7, arg_eq, norm_mul, norm_mul, norm_mul, Chart.ep_norm, mul_one]
    rw [h4, ← h5, ← hA]
    obtain ⟨g, hg'⟩ : ∃ g, g = (𝒮.pol 𝒢 𝒻 l').gl (xiv 𝒢.ϑ 𝒮.hh) j (y - 𝒮.x) := ⟨_, rfl⟩
    rw [← hg'] at h3 ⊢
    have h8 : ‖g‖ = ‖Chart.ep (𝒮.γ j * (y - 𝒮.x)) * g‖ := by rw [norm_mul, Chart.ep_norm, one_mul]
    rw [h8]
    have h9 : Chart.ep (𝒮.γ j * (y - 𝒮.x)) * g = 𝒮.u 𝒢 j y - (𝒮.u 𝒢 j y - Chart.ep (𝒮.γ j * (y - 𝒮.x)) * g) :=
      (sub_sub_cancel _ _).symm
    rw [h9]
    refine (norm_sub_le _ _).trans (add_le_add (le_refl _) (h3.trans ?_))
    refine mul_le_mul hee ?_ hA0 hε'
    exact le_mul_of_one_le_left hA0 hCf
  have hc : ∑ o ∈ (𝒮.pol 𝒢 𝒻 l').S j, ‖(𝒮.pol 𝒢 𝒻 l').c j o‖ ≤
      Cf * ∑ m ∈ t.biUnion (fun D => coreM 𝔐 Jm δ i 𝒮.x D), ‖𝒮.β j m‖ := by
    rw [← hA]
    exact role_mass HF hCf j
  have h30 := amp_30 (hΨ := hΨ) hw hb hd hcr H.κ0 H.W0 H.low
    (fun D hD => (card_le_card (hsub D hD)).trans (H.card 𝒮.x hx i hi)) htN hsm hroot hφ (𝒮.β j)
    (s := (𝒮.pol 𝒢 𝒻 l').S j) (c := (𝒮.pol 𝒢 𝒻 l').c j) (lam := fun o => pr ((𝒮.pol 𝒢 𝒻 l').n j o))
    (ν := fun o => progressionShift ((𝒮.pol 𝒢 𝒻 l').n j o) (xiv 𝒢.ϑ 𝒮.hh)) (x := 𝒮.x) rfl (mul_pos two_pos hU) hgap h₁ h₂
    (by linarith : (0 : ℝ) ≤ Cf) hc hP he
  refine Real.le_sqrt_of_sq_le ?_
  exact h30

end

end TrilinearHilbert.Manuscript.Core

/-!
# Equation (33) (pp. 78-81): from the local form to the tested component tuples

* `atom_int`, **`form_multi`** — absolute convergence, and the expansion of the local form in pure tuples of modes;
* `kap4`, **`sel_test4`** — the frequency test for the selected arguments of four core roles: the factor `C μ ν^{-L}` of the
  reference pair, which depends only on the reference frequencies, times the torus amplitudes;
* `kap3`, **`sel_test3`** — the same with a side role: the factor contains the shells `b_Λ` of (32) for the fixed offset;
* `rF`, `rF_eq`, `ref_wit` — the representative of a CURRENT component and the shift vectors of its good core modes;
* **`core33`** — the common-height expansion with four core roles: the absolute bound by component tuples.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Chart (ep ep_norm)
open scoped Classical

noncomputable section

/-! ### Multilinearity -/

/-- **Absolute convergence of the local form** for bounded measurable arguments. -/
theorem atom_int {w : ℝ → ℝ → ℂ} (hw : Continuous fun p : ℝ × ℝ => w p.1 p.2) {R : ℝ}
    (hs : ∀ x t, w x t ≠ 0 → |x| ≤ R ∧ |t| ≤ R) {z : Fin 4 → ℝ → ℂ} (hm : ∀ j, Measurable (z j)) {A : Fin 4 → ℝ}
    (hb : ∀ j y, ‖z j y‖ ≤ A j) :
    Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, z j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume) := by
  have hc : Integrable (fun p : ℝ × ℝ => w p.1 p.2) ((volume : Measure ℝ).prod volume) := by
    refine hw.integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun p hp => ?_)
    by_contra h0
    obtain ⟨h1, h2⟩ := hs _ _ h0
    exact hp (Set.mk_mem_prod (abs_le.1 h1) (abs_le.1 h2))
  have hmz : Measurable fun p : ℝ × ℝ => ∏ j, z j (progressionCoordinate p.1 p.2 j) :=
    Finset.measurable_fun_prod _ fun j _ => (hm j).comp (measurable_fst.add (measurable_const.mul measurable_snd))
  have h1 := hc.bdd_mul (c := ∏ j, A j) hmz.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [norm_prod]
    exact prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hb j _)
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  exact mul_comm _ _

/-- **The expansion of the local form in pure tuples.** -/
theorem form_multi {r : ℝ} {w : ℝ → ℝ → ℂ} {M : Type*} (Q : Fin 4 → Finset M) (f : Fin 4 → M → ℝ → ℂ)
    (hint : ∀ τ ∈ Fintype.piFinset Q, Integrable (fun p : ℝ × ℝ => w p.1 p.2 *
      ∏ j, f j (τ j) (progressionCoordinate p.1 p.2 j)) ((volume : Measure ℝ).prod volume)) :
    fourLinearLocalForm r w (fun j y => ∑ m ∈ Q j, f j m y) =
      ∑ τ ∈ Fintype.piFinset Q, fourLinearLocalForm r w fun j => f j (τ j) := by
  have h1 : ∀ p : ℝ × ℝ, w p.1 p.2 * ∏ j, ∑ m ∈ Q j, f j m (progressionCoordinate p.1 p.2 j) =
      ∑ τ ∈ Fintype.piFinset Q, w p.1 p.2 * ∏ j, f j (τ j) (progressionCoordinate p.1 p.2 j) := by
    intro p
    rw [prod_univ_sum, mul_sum]
  have h2 : Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, ∑ m ∈ Q j, f j m (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_finsetSum _ hint).congr (Filter.Eventually.of_forall fun p => (h1 p).symm)
  have h3 : fourLinearLocalForm r w (fun j y => ∑ m ∈ Q j, f j m y) = (r : ℂ)⁻¹ ^ 2 *
      ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, ∑ m ∈ Q j, f j m (progressionCoordinate p.1 p.2 j)
        ∂((volume : Measure ℝ).prod volume) := by
    unfold fourLinearLocalForm
    rw [integral_prod _ h2]
  have h4 : ∀ τ ∈ Fintype.piFinset Q, fourLinearLocalForm r w (fun j => f j (τ j)) = (r : ℂ)⁻¹ ^ 2 *
      ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, f j (τ j) (progressionCoordinate p.1 p.2 j)
        ∂((volume : Measure ℝ).prod volume) := by
    intro τ hτ
    unfold fourLinearLocalForm
    rw [integral_prod _ (hint τ hτ)]
  rw [h3, sum_congr rfl h4, ← mul_sum, integral_congr_ae (Filter.Eventually.of_forall h1), integral_finsetSum _ hint]

/-- A constant factor in every argument. -/
theorem form_const {r : ℝ} {w : ℝ → ℝ → ℂ} (c : Fin 4 → ℂ) (z : Fin 4 → ℝ → ℂ) :
    fourLinearLocalForm r w (fun j y => c j * z j y) = (∏ j, c j) * fourLinearLocalForm r w z := by
  unfold fourLinearLocalForm
  have h1 : ∀ x t, w x t * ∏ j, c j * z j (progressionCoordinate x t j) =
      (∏ j, c j) * (w x t * ∏ j, z j (progressionCoordinate x t j)) := fun x t => by
    rw [prod_mul_distrib]
    ring
  have h2 : ∀ x, ∫ t, w x t * ∏ j, c j * z j (progressionCoordinate x t j) =
      (∏ j, c j) * ∫ t, w x t * ∏ j, z j (progressionCoordinate x t j) := fun x => by
    rw [integral_congr_ae (Filter.Eventually.of_forall (h1 x)), integral_const_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_const_mul]
  ring

/-! ### The tests for the selected arguments -/

section Tests

variable {d d' : ℕ} {𝒮 : Sel d d'} {𝒢 : Gau d} {𝒻 : Fou d}

/-- **The factor of the reference pair**, four core roles: zero when there is no moderate pair. -/
def kap4 (L : ℕ) (D : ℝ) (ξ : Fin d → ℝ) (r Q T B U : ℝ) : ℝ :=
  if H : ∃ n₀ m₀, Ref4 ξ r Q T B U n₀ m₀ then
    cK L D * min 1 (dl4 (r * (Q + progressionShift H.choose ξ)) (r * (T + progressionShift H.choose_spec.choose ξ))) /
      nu (r * (Q + progressionShift H.choose ξ)) (r * (T + progressionShift H.choose_spec.choose ξ)) ^ L
  else 0

theorem kap4_nonneg {L : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : Fin d → ℝ) (r Q T B U : ℝ) : 0 ≤ kap4 L D ξ r Q T B U := by
  unfold kap4
  split_ifs with H
  · exact div_nonneg (mul_nonneg (cK_nonneg hD) (le_min zero_le_one (dl4_nonneg _ _)))
      (pow_nonneg (zero_le_one.trans (one_le_nu _ _)) L)
  · exact le_refl 0

/-- **The frequency test for the selected arguments of four core roles.** -/
theorem sel_test4 {X e e' N₀ Cf E₀ B ε U D r : ℝ} {L : ℕ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀)
    (hee : e + e' ≤ 1) (hco : 𝒮.co = univ) (hCf : 1 ≤ Cf) (hN₀ : 0 ≤ N₀) (hE₀ : 0 ≤ E₀)
    (hB : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀) ≤ B) {w : ℝ → ℝ → ℂ} (H : Freq.Ker L D (nW 𝒮.x r w)) (hS : Supp4 (nW 𝒮.x r w))
    (hε : 0 ≤ ε) (hU : 1 ≤ U) {k : ℕ} {pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)}
    (hG : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) r (B + B) ε (2 * U)) :
    ‖fourLinearLocalForm r w (𝒮.arg 𝒢)‖ ≤
      2 * kap4 L D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0) B U * ∏ j, (𝒮.pol 𝒢 𝒻 0).amp pr j +
        (124 * D * (e + e') + errF L D ε U * Cf ^ 5) * ∏ j, 𝒮.A j := by
  have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca 0 0)
  have he' := HS.e0
  have h1 := form_core HG HF HS hee hco H.weak hS
  have hD := H.weak.D0
  have herr : 0 ≤ errF L D ε U := by
    unfold errF
    have h2 : (0 : ℝ) ≤ U ^ L := pow_nonneg (by linarith) L
    have h3 : 0 ≤ 4 * D / U ^ L := div_nonneg (by linarith) h2
    have h4 : 0 ≤ 16 * Real.pi * D * ε := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε
    linarith
  have hs : sl4 0 = s0 := funext fun j => by
    unfold sl4 s0
    show (j.val : ℤ) - ((0 : ℕ) : ℤ) = _
    rw [Nat.cast_zero, sub_zero]
  have hbox : (𝒮.pol 𝒢 𝒻 0).Box s0 B := by
    rw [← hs]
    exact pol_box HG HF HS hN₀ hE₀ hB
  have hmass : errF L D ε U * (𝒮.pol 𝒢 𝒻 0).mass ≤ errF L D ε U * (Cf ^ 5 * ∏ j, 𝒮.A j) :=
    mul_le_mul_of_nonneg_left (pol_mass HF hCf) herr
  have hamp : 0 ≤ ∏ j, (𝒮.pol 𝒢 𝒻 0).amp pr j := prod_nonneg fun j _ => l2c_nonneg
  -- the form of the polynomials
  have h5 : ‖frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0)‖ ≤
      2 * kap4 L D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0) B U * ∏ j, (𝒮.pol 𝒢 𝒻 0).amp pr j +
        errF L D ε U * (𝒮.pol 𝒢 𝒻 0).mass := by
    by_cases hr : ∃ n₀ m₀, Ref4 (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0) B U n₀ m₀
    · have h6 := test_four H HS.r0 hε hU hG hbox zero_le_two
        (fun p => (pol_rh HF pr p).trans (by linarith)) hr.choose_spec.choose_spec
      have h7 : kap4 L D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0) B U =
          cK L D * min 1 (dl4 (r * (𝒮.Q + progressionShift hr.choose (xiv 𝒢.ϑ 𝒮.hh)))
            (r * (𝒮.T 0 + progressionShift hr.choose_spec.choose (xiv 𝒢.ϑ 𝒮.hh)))) /
            nu (r * (𝒮.Q + progressionShift hr.choose (xiv 𝒢.ϑ 𝒮.hh)))
              (r * (𝒮.T 0 + progressionShift hr.choose_spec.choose (xiv 𝒢.ϑ 𝒮.hh))) ^ L := dif_pos hr
      rw [h7]
      refine h6.trans (le_of_eq ?_)
      ring
    · have h6 := test_none (Q := 𝒮.Q) (T := 𝒮.T 0) H hε hU hbox fun n₀ m₀ h => hr ⟨n₀, m₀, h⟩
      exact h6.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two (kap4_nonneg hD _ _ _ _ _ _)) hamp))
  have h8 : ‖fourLinearLocalForm r w (𝒮.arg 𝒢)‖ ≤ ‖fourLinearLocalForm r w (𝒮.arg 𝒢) -
      frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0)‖ +
        ‖frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0)‖ := by
    have e1 := norm_add_le (fourLinearLocalForm r w (𝒮.arg 𝒢) -
      frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0))
      (frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0))
    rwa [sub_add_cancel] at e1
  have h9 : (124 * D * (e + e') + errF L D ε U * Cf ^ 5) * ∏ j, 𝒮.A j =
      124 * D * (e + e') * ∏ j, 𝒮.A j + errF L D ε U * (Cf ^ 5 * ∏ j, 𝒮.A j) := by ring
  rw [h9]
  linarith

/-- **The factor of the reference frequency**, three core roles and a fixed offset of the side role: the shells of (32). -/
def kap3 (L₁ A I : ℕ) (D : ℝ) (ξ : Fin d → ℝ) (r Q T B U : ℝ) (σ : ℝ → ℂ) : ℝ :=
  if H : ∃ m₀, Ref3 ξ r T B U m₀ then
    10 * 2 ^ (A + 2) * X3 L₁ A D (r * (T + progressionShift H.choose ξ)) * shS ξ r Q B A I σ
  else 0

theorem kap3_nonneg {L₁ A I : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : Fin d → ℝ) (r Q T B U : ℝ) (σ : ℝ → ℂ) :
    0 ≤ kap3 L₁ A I D ξ r Q T B U σ := by
  unfold kap3
  split_ifs with H
  · exact mul_nonneg (mul_nonneg (by positivity) (X3_nonneg hD _)) shS_nonneg
  · exact le_refl 0

/-- **The frequency test for the selected arguments of three core roles**, with the fresh cutoff in the side role. -/
theorem sel_test3 {X e e' N₀ Cf E₀ B ε U D r θ : ℝ} {L₁ A : ℕ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf)
    (HS : 𝒮.Ok 𝒢 r e' E₀) (hee : e + e' ≤ 1) {l : Fin 4} (hco : 𝒮.co = univ.erase l) (hγ : 𝒮.γ l = 0) (hCf : 1 ≤ Cf)
    (hN₀ : 0 ≤ N₀) (hE₀ : 0 ≤ E₀) (hB : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀) ≤ B) {w : ℝ → ℝ → ℂ}
    (H : Freq.Ker (L₁ + (A + 2)) D (nW 𝒮.x r w)) (hS : Supp4 (nW 𝒮.x r w)) (hε : 0 ≤ ε) (hU : 1 ≤ U) {k : ℕ}
    {pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)} (hG : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) r (B + B) ε (2 * U)) {z : Fin 4 → ℝ → ℂ}
    {Sd : ℝ → ℂ} (hz : ∀ j, j ≠ l → ∀ y, z j y = 𝒮.arg 𝒢 j y) (hzl : ∀ y, z l y = ((𝒢.ζ l y : ℝ) : ℂ) * Sd y)
    (hσ : SideF (𝒮.sd 𝒢 r l Sd) θ) (I : ℕ) :
    ‖fourLinearLocalForm r w z‖ ≤
      2 * kap3 L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U (𝒮.sd 𝒢 r l Sd) * ∏ j ∈ univ.erase l, (𝒮.pol 𝒢 𝒻 l).amp pr j +
        (62 * D * (e + e') * (∫ u in Set.Icc (-1 : ℝ) 1, ‖𝒮.sd 𝒢 r l Sd u‖) +
          errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * Cf ^ 5) * ∏ j, 𝒮.A j := by
  have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca 0 0)
  have he' := HS.e0
  have hl : l ∉ 𝒮.co := by
    rw [hco]
    exact notMem_erase l univ
  have h1 := form_side HG HF HS hee hco hγ H.weak hS hz hzl hσ.int
  have hD := H.weak.D0
  have hint : 0 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖𝒮.sd 𝒢 r l Sd u‖ := integral_nonneg fun u => norm_nonneg _
  have herr : 0 ≤ errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) := by
    unfold errS
    have h2 : (0 : ℝ) ≤ U ^ L₁ := pow_nonneg (by linarith) L₁
    have h3 : 0 ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ := div_nonneg (mul_nonneg (cK_nonneg hD) (by positivity)) h2
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε) hint)
      (mul_nonneg (mul_nonneg (by positivity) h3) sT_nonneg)
  have hbox := pol_box (l := l) HG HF HS hN₀ hE₀ hB
  have hmass : errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * (𝒮.pol 𝒢 𝒻 l).mass ≤
      errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * (Cf ^ 5 * ∏ j, 𝒮.A j) := mul_le_mul_of_nonneg_left (pol_mass HF hCf) herr
  have hamp : 0 ≤ ∏ j ∈ univ.erase l, (𝒮.pol 𝒢 𝒻 l).amp pr j := prod_nonneg fun j _ => l2c_nonneg
  obtain ⟨ff, hff⟩ : ∃ ff, ff = frmS (𝒮.pol 𝒢 𝒻 l) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) l (𝒮.sd 𝒢 r l Sd) := ⟨_, rfl⟩
  have h5 : ‖ff‖ ≤ 2 * kap3 L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U (𝒮.sd 𝒢 r l Sd) *
      ∏ j ∈ univ.erase l, (𝒮.pol 𝒢 𝒻 l).amp pr j + errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * (𝒮.pol 𝒢 𝒻 l).mass := by
    rw [hff]
    by_cases hr : ∃ m₀, Ref3 (xiv 𝒢.ϑ 𝒮.hh) r (𝒮.T l) B U m₀
    · have h6 := test_three H hS hσ HS.r0 hε hU hG hbox (fun u => pol_side hl pr u) zero_le_two
        (fun p => (pol_rh HF pr p).trans (by linarith)) hr.choose_spec I (Q := 𝒮.Q)
      have h7 : kap3 L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U (𝒮.sd 𝒢 r l Sd) =
          10 * 2 ^ (A + 2) * X3 L₁ A D (r * (𝒮.T l + progressionShift hr.choose (xiv 𝒢.ϑ 𝒮.hh))) *
            shS (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q B A I (𝒮.sd 𝒢 r l Sd) := dif_pos hr
      rw [h7]
      refine h6.trans (le_of_eq ?_)
      ring
    · have h6 := test_none3 (Q := 𝒮.Q) (T := 𝒮.T l) H hS hσ hε hU hbox fun m₀ h => hr ⟨m₀, h⟩
      exact h6.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two (kap3_nonneg hD _ _ _ _ _ _ _)) hamp))
  rw [← hff] at h1
  have h8 : ‖fourLinearLocalForm r w z‖ ≤ ‖fourLinearLocalForm r w z - ff‖ + ‖ff‖ := by
    have e1 := norm_add_le (fourLinearLocalForm r w z - ff) ff
    rwa [sub_add_cancel] at e1
  have h9 : (62 * D * (e + e') * (∫ u in Set.Icc (-1 : ℝ) 1, ‖𝒮.sd 𝒢 r l Sd u‖) +
      errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * Cf ^ 5) * ∏ j, 𝒮.A j =
      62 * D * (e + e') * (∏ j, 𝒮.A j) * (∫ u in Set.Icc (-1 : ℝ) 1, ‖𝒮.sd 𝒢 r l Sd u‖) +
        errS L₁ A D ε U (𝒮.sd 𝒢 r l Sd) * (Cf ^ 5 * ∏ j, 𝒮.A j) := by ring
  rw [h9]
  linarith

end Tests

/-! ### References of the components -/

section Ref

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝔐 : MData Sc d' Prim l w}

/-- The rule of the selection: core modes. -/
def Kc (𝔐 : MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (x : ℝ) (i : ℕ) (m : Fin d') : Prop := (𝔐.sy x).Core Jm δ i m

/-- **The representative of a CURRENT component**: the hereditary representative of the predecessor of its good core modes. -/
def rF [Nonempty (Fin d')] (𝔐 : MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i h : ℕ) (x : ℝ) (F : Finset (Fin d')) : Fin d' :=
  if H : ∃ m ∈ F, (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m then
    (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i H.choose) ((𝔐.sy x).E i (h - 𝔐.lag) H.choose)
  else Classical.arbitrary (Fin d')

/-- Every good core mode of the component gives the same representative. -/
theorem rF_eq [Nonempty (Fin d')] {Jm : ℕ} {δ : ℝ} {i h : ℕ} {x : ℝ} {m₀ m : Fin d'} (hm : m ∈ (𝔐.sy x).F i h m₀)
    (hg : (𝔐.sy x).Good i h m) (hc : (𝔐.sy x).Core Jm δ i m) :
    rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀) =
      (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i m) ((𝔐.sy x).E i (h - 𝔐.lag) m) := by
  have H : ∃ m ∈ (𝔐.sy x).F i h m₀, (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m := ⟨m, hm, hg, hc⟩
  have h1 : rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀) =
      (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i H.choose) ((𝔐.sy x).E i (h - 𝔐.lag) H.choose) := dif_pos H
  obtain ⟨g1, g2, _⟩ := H.choose_spec
  obtain ⟨l1, c1⟩ := mem_comp.1 g1
  obtain ⟨l2, c2⟩ := mem_comp.1 hm
  have hE : (𝔐.sy x).E i (h - 𝔐.lag) H.choose = (𝔐.sy x).E i (h - 𝔐.lag) m :=
    System.coherence l1 l2 g2 hg (c1.symm.trans c2)
  have ht : (𝔐.sy x).typ h i H.choose = (𝔐.sy x).typ h i m := by
    show (flog ((𝔐.sy x).prims ((𝔐.sy x).E i (h - 𝔐.lag) H.choose)).card, flog ((𝔐.sy x).E i (h - 𝔐.lag) H.choose).card) =
      (flog ((𝔐.sy x).prims ((𝔐.sy x).E i (h - 𝔐.lag) m)).card, flog ((𝔐.sy x).E i (h - 𝔐.lag) m).card)
    rw [hE]
  rw [h1, hE, ht]

/-- **The shift vectors of the good core modes of a component** against its representative. -/
theorem ref_wit [Nonempty (Fin d')] {Jm : ℕ} {δ : ℝ} {i h : ℕ} {x : ℝ} {d : ℕ} {ϑ : Fin d → ℝ} (hd : 𝔐.dim = d)
    (hϑ : ∀ k, ϑ (Fin.cast hd k) = 𝔐.theta k) {N : ℕ} (hcard : ((𝔐.sy x).list i).card ≤ N) (m₀ : Fin d') :
    ∃ n : Fin d' → Fin d → ℤ, ∀ m ∈ (𝔐.sy x).F i h m₀, (𝔐.sy x).Good i h m → (𝔐.sy x).Core Jm δ i m →
      progressionShiftBound (n m) (N * (𝔐.A0 : ℝ) ^ (h - 𝔐.lag + 1)) ∧
        |𝔐.slope m * x + 𝔐.offset m - (𝔐.slope (rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀)) * x +
          𝔐.offset (rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀))) + progressionShift (n m) (xiv ϑ (h - 𝔐.lag))| ≤
            N * (𝔐.Xi / gs w (Sc.vb i)) := by
  subst hd
  have e : ϑ = 𝔐.theta := funext fun k => hϑ k
  rw [e]
  have hth : 0 ≤ 𝔐.Xi / gs w (Sc.vb i) := div_nonneg 𝔐.Xi_pos.le (gs_pos 𝔐.wpos _).le
  have hw : ∀ m : Fin d', ∃ n : Fin 𝔐.dim → ℤ, m ∈ (𝔐.sy x).F i h m₀ → (𝔐.sy x).Good i h m → (𝔐.sy x).Core Jm δ i m →
      progressionShiftBound n (N * (𝔐.A0 : ℝ) ^ (h - 𝔐.lag + 1)) ∧
        |𝔐.slope m * x + 𝔐.offset m - (𝔐.slope (rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀)) * x +
          𝔐.offset (rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀))) + progressionShift n (xiv 𝔐.theta (h - 𝔐.lag))| ≤
            N * (𝔐.Xi / gs w (Sc.vb i)) := by
    intro m
    by_cases hc : m ∈ (𝔐.sy x).F i h m₀ ∧ (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m
    · obtain ⟨hm, hg, hco⟩ := hc
      have hl := (mem_comp.1 hm).1
      have h1 := rF_eq hm hg hco
      -- the representative lies in the predecessor of `m`
      have hP : (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i m) i ((𝔐.sy x).E i (h - 𝔐.lag) m) :=
        ⟨m, hl, hg, hco, rfl, rfl⟩
      have h2 := System.rep_mem hP
      rw [← h1] at h2
      obtain ⟨l2, c2⟩ := mem_comp.1 h2
      have h3 : Conn ((𝔐.fd x).list i) ((𝔐.fd x).Adj i (h - 𝔐.lag) (𝔐.Xi / gs w (Sc.vb i)))
          (rF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀)) m := c2.symm
      have hxc : x ∈ (𝔐.fd x).cell i := by
        show x ∈ cS l w (Sc.vb i) (gi l w (Sc.vb i) x)
        exact rfl
      obtain ⟨n, n1, n2⟩ := comp_wit (𝔐.fd x) hth l2 h3 hxc
      have hNc : ((((𝔐.fd x).list i).card : ℕ) : ℝ) ≤ N := by exact_mod_cast hcard
      refine ⟨n, fun _ _ _ => ⟨fun k => (n1 k).trans ?_, n2.trans ?_⟩⟩
      · exact mul_le_mul_of_nonneg_right hNc (pow_nonneg (Nat.cast_nonneg _) _)
      · exact mul_le_mul_of_nonneg_right hNc hth
    · exact ⟨0, fun hm hg hco => absurd ⟨hm, hg, hco⟩ hc⟩
  choose n hn using hw
  exact ⟨n, hn⟩

end Ref

/-! ### Four core roles -/

section Four

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {d : ℕ}

/-- **The mode data of four core roles** of one group at a point `x`, with the common gauge and one precision budget. -/
structure Core4 [Nonempty (Fin d')] (𝔐 : Fin 4 → MData Sc d' Prim l w) (birth : Fin 4 → Fin d' → Set ℝ)
    (φ : Fin 4 → ℝ → Fin d' → ℂ) (α : Fin 4 → Fin d' → ℝ) (𝒢 : Gau d) (nB N lag A₀ : ℕ) (W Dc δc Ξ : ℝ) (Jm : ℕ) (δ : ℝ)
    (i s : ℕ) (x : ℝ) : Prop where
  ana : ∀ j, MAna (𝔐 j) (birth j) (φ j) (α j) nB N W Dc δc
  sm : ∀ j, (2 * Dc / (𝔐 j).Xi + δc) * (N * (N * W)) ≤ 1
  dim : ∀ j, ∃ hd : (𝔐 j).dim = d, ∀ k, 𝒢.ϑ (Fin.cast hd k) = (𝔐 j).theta k
  lagE : ∀ j, (𝔐 j).lag = lag
  A0E : ∀ j, (𝔐 j).A0 = A₀
  XiE : ∀ j, (𝔐 j).Xi = Ξ
  iB : i < nB
  vs : Sc.vb i ≤ s
  st : s ≤ Sc.tb i
  xR : x ∈ Ro l w
  mφ : ∀ j m, Measurable fun y => φ j y m
  /-- the modes are the atoms of the common gauge -/
  at4 : ∀ j, ∀ m ∈ ((𝔐 j).sy x).list i, ∀ y, φ j y m = atom (𝒢.ζ j) (𝒢.χ j) ((𝔐 j).slope m) ((𝔐 j).offset m) y
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 16
  J2 : 2 ≤ Jm

variable [Nonempty (Fin d')] {𝔐 : Fin 4 → MData Sc d' Prim l w} {birth : Fin 4 → Fin d' → Set ℝ}
  {φ : Fin 4 → ℝ → Fin d' → ℂ} {α : Fin 4 → Fin d' → ℝ} {𝒢 : Gau d} {nB N lag A₀ : ℕ} {W Dc δc Ξ : ℝ} {Jm : ℕ} {δ : ℝ}
  {i s : ℕ} {x : ℝ}

/-- The core modes of a role on the list of the block. -/
def cL {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (j : Fin k) : Finset (Fin d') :=
  coreM (𝔐 j) Jm δ i x (((𝔐 j).sy x).list i)

/-- The component tuple of a mode tuple at the height `h`. -/
def cT {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (i : ℕ) (x : ℝ) (h : ℕ) (τ : Fin k → Fin d') (j : Fin k) : Finset (Fin d') :=
  ((𝔐 j).sy x).F i h (τ j)

/-- The component tuples of the core modes. -/
def fT {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (h : ℕ) :
    Finset (Fin k → Finset (Fin d')) :=
  (Fintype.piFinset (cL 𝔐 Jm δ i x)).image (cT 𝔐 i x h)

/-- The reference frequency of a component. -/
def gT {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (h : ℕ) (F : Fin k → Finset (Fin d'))
    (j : Fin k) : ℝ :=
  (𝔐 j).slope (rF (𝔐 j) Jm δ i h x (F j)) * x + (𝔐 j).offset (rF (𝔐 j) Jm δ i h x (F j))

/-- **Success at the height `h`**: every component of the tuple contains a good core mode. -/
def suc {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (h : ℕ) (F : Fin k → Finset (Fin d')) :
    Prop :=
  ∀ j, ∃ m ∈ F j, ((𝔐 j).sy x).Good i h m ∧ ((𝔐 j).sy x).Core Jm δ i m

/-- The factor of a component tuple: that of its reference pair when the tuple is successful, and zero otherwise. -/
def kS (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (L : ℕ) (D : ℝ) (ξ : Fin d → ℝ) (r B U : ℝ)
    (h : ℕ) (F : Fin 4 → Finset (Fin d')) : ℝ :=
  if suc 𝔐 Jm δ i x h F then
    kap4 L D ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
      (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U
  else 0

theorem kS_nonneg {L : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ) (F : Fin 4 → Finset (Fin d')) :
    0 ≤ kS 𝔐 Jm δ i x L D ξ r B U h F := by
  unfold kS
  split_ifs
  · exact kap4_nonneg hD _ _ _ _ _ _
  · exact le_refl 0

/-- The mode tuples of one component tuple. -/
theorem fib_eq {k : ℕ} {𝔐 : Fin k → MData Sc d' Prim l w} {h : ℕ} {F : Fin k → Finset (Fin d')} (inst : DecidablePred fun τ => cT 𝔐 i x h τ = F)
    (hF : F ∈ fT 𝔐 Jm δ i x h) :
    @Finset.filter _ (fun τ => cT 𝔐 i x h τ = F) inst (Fintype.piFinset (cL 𝔐 Jm δ i x)) =
      Fintype.piFinset fun j => coreM (𝔐 j) Jm δ i x (F j) := by
  obtain ⟨τ₀, hτ₀, rfl⟩ := mem_image.1 hF
  have h0 := Fintype.mem_piFinset.1 hτ₀
  ext τ
  rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ j
    obtain ⟨g1, g2⟩ := mem_filter.1 (h1 j)
    refine mem_filter.2 ⟨?_, g2⟩
    have h3 : ((𝔐 j).sy x).F i h (τ j) = ((𝔐 j).sy x).F i h (τ₀ j) := congrFun h2 j
    show τ j ∈ ((𝔐 j).sy x).F i h (τ₀ j)
    rw [← h3]
    exact self_mem_comp _ g1
  · intro h1
    refine ⟨fun j => ?_, funext fun j => ?_⟩
    · obtain ⟨g1, g2⟩ := mem_filter.1 (h1 j)
      exact mem_filter.2 ⟨(mem_comp.1 g1).1, g2⟩
    · obtain ⟨g1, _⟩ := mem_filter.1 (h1 j)
      exact (comp_eq (mem_comp.1 g1).2).symm

/-- A minimal component inside a CURRENT component. -/
theorem F_closed (𝔐₀ : MData Sc d' Prim l w) {h : ℕ} (m₀ : Fin d') : ∀ m ∈ (𝔐₀.sy x).F i h m₀,
    comp ((𝔐₀.sy x).list i) ((𝔐₀.sy x).cur i 0) m ⊆ (𝔐₀.sy x).F i h m₀ := by
  intro m hm y hy
  have h1 := mem_comp.1 hm
  have h2 := mem_comp.1 hy
  exact mem_comp.2 ⟨h2.1, h1.2.trans (System.conn_cur_cur le_rfl (Nat.zero_le h) h2.2)⟩

variable {hΨ : ∀ j m, MemLp (birthColumn (birth j) (φ j) (α j) m) 2 ((volume : Measure ℝ).restrict (Ro l w))}

/-- **The common-height expansion with four core roles**: the absolute bound of the local form of the core modes by the
component tuples, each with the factor of its reference pair and the product of the amplitudes `2 σ_F` of (26), and an error
which is a small multiple of the product of the absolute coefficient sums. -/
theorem core33 (HC : Core4 𝔐 birth φ α 𝒢 nB N lag A₀ W Dc δc Ξ Jm δ i s x) {β : Fin 4 → Fin d' → ℂ} {X e e' N₀ Cf : ℝ}
    {𝒻 : Fou d} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (hCf : 1 ≤ Cf) (hN₀ : 0 ≤ N₀) (hee : e + e' ≤ 1)
    -- the kernel
    {ker : ℝ → ℝ → ℂ} {L : ℕ} {D R : ℝ} (H : Freq.Ker L D (nW x (gs w s) ker)) (hS : Supp4 (nW x (gs w s) ker))
    (hkc : Continuous fun p : ℝ × ℝ => ker p.1 p.2) (hkR : ∀ y t, ker y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R)
    -- the pre-lag
    (hlag : 2 * Real.pi * (N * (Ξ / gs w (Sc.vb i)) * gs w s + Ξ / 8 * (gs w s / gs w (Sc.vb i)) ^ 2) ≤ e')
    -- the boxes and the gap of a nonexceptional primary
    {Bh : ℕ → ℝ} (hB : ∀ h ∈ hup δ Jm, 16 * (𝒢.Q0 * 6 ^ (h - lag) * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1)) ≤ Bh h) {ε U : ℝ}
    (hε : 0 ≤ ε) (hU : 1 ≤ U)
    (hG : ∀ h ∈ hup δ Jm, ∀ j, ∀ m ∈ ((𝔐 j).sy x).list i, ((𝔐 j).sy x).Good i h m →
      ∃ (k : ℕ) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)), Freq.Gap pr (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h + Bh h) ε (2 * U))
    -- the precision
    {ε' e₀ : ℝ} (h₁ : 2 * Real.pi * ε ≤ ε') (h₂ : 1 / (2 * U) ≤ ε') (h₃ : e + e' ≤ ε')
    (h₄ : (2 * ε' ^ 2 + ε') * (Cf ^ 2 * N) ≤ 4 * e₀) (he₀ : 0 ≤ e₀)
    -- the density
    (hδs : 8 * δ < 1) (hsm : (4 : ℝ) * (2 * δ) ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    ‖fourLinearLocalForm (gs w s) ker fun j y => ∑ m ∈ cL 𝔐 Jm δ i x j, β j m * φ j y m‖ ≤
      4 * (((hup δ Jm).card : ℝ)⁻¹ * ∑ h ∈ hup δ Jm, ∑ F ∈ fT 𝔐 Jm δ i x h,
        kS 𝔐 Jm δ i x L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F *
          ∏ j, Real.sqrt (4 * sigF (𝔐 j) (hΨ j) Jm δ e₀ i s x (β j) (F j))) +
        (124 * D * (e + e') + errF L D ε U * Cf ^ 5) * ∏ j, ∑ m ∈ cL 𝔐 Jm δ i x j, ‖β j m‖ := by
  have hD := H.weak.D0
  have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca 0 0)
  have hg := gs_pos (𝔐 0).wpos s
  have hgv := gs_pos (𝔐 0).wpos (Sc.vb i)
  have hΞ : 0 < Ξ := by
    rw [← HC.XiE 0]
    exact (𝔐 0).Xi_pos
  have he' : 0 ≤ e' := by
    refine le_trans (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (add_nonneg ?_ ?_)) hlag
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hΞ.le hgv.le)) hg.le
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have herr : 0 ≤ errF L D ε U := by
    unfold errF
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε)
      (div_nonneg (by linarith) (pow_nonneg (by linarith) L))
  have hEr : 0 ≤ 124 * D * (e + e') + errF L D ε U * Cf ^ 5 :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg herr (pow_nonneg (by linarith) 5))
  have hne : (hup δ Jm).Nonempty := by
    refine nonempty_Icc.2 (Nat.ceil_le.2 ?_)
    have h1 : 4 * δ * (Jm : ℝ) ≤ 1 * Jm := mul_le_mul_of_nonneg_right (by linarith [HC.δ1]) (Nat.cast_nonneg _)
    linarith
  have hcard : ∀ j, (((𝔐 j).sy x).list i).card ≤ N := fun j => (HC.ana j).card x HC.xR i HC.iB
  have hcLs : ∀ j, cL 𝔐 Jm δ i x j ⊆ ((𝔐 j).sy x).list i := fun j => filter_subset _ _
  -- the atoms
  have hb1 : ∀ j, ∀ m ∈ ((𝔐 j).sy x).list i, ∀ y, ‖φ j y m‖ ≤ 1 := by
    intro j m hm y
    rw [HC.at4 j m hm y]
    exact atom_norm (fun y => zt_abs _ _) _ _ _
  obtain ⟨S, hSd⟩ : ∃ S, S = Fintype.piFinset (cL 𝔐 Jm δ i x) := ⟨_, rfl⟩
  have hSm : ∀ τ ∈ S, ∀ j, τ j ∈ ((𝔐 j).sy x).list i ∧ ((𝔐 j).sy x).Core Jm δ i (τ j) := by
    intro τ hτ j
    rw [hSd] at hτ
    exact mem_filter.1 (Fintype.mem_piFinset.1 hτ j)
  obtain ⟨Gv, hGv⟩ : ∃ Gv : (Fin 4 → Fin d') → ℂ, ∀ τ, Gv τ =
      fourLinearLocalForm (gs w s) ker fun j y => β j (τ j) * φ j y (τ j) := ⟨_, fun _ => rfl⟩
  have hint : ∀ c : Fin 4 → Fin d' → ℂ, ∀ τ ∈ S, Integrable (fun p : ℝ × ℝ => ker p.1 p.2 *
      ∏ j, c j (τ j) * (β j (τ j) * φ j (progressionCoordinate p.1 p.2 j) (τ j))) ((volume : Measure ℝ).prod volume) := by
    intro c τ hτ
    refine atom_int hkc hkR (z := fun j y => c j (τ j) * (β j (τ j) * φ j y (τ j)))
      (fun j => ((HC.mφ j (τ j)).const_mul _).const_mul _) (A := fun j => ‖c j (τ j)‖ * ‖β j (τ j)‖) fun j y => ?_
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right (norm_nonneg _) (hb1 j _ (hSm τ hτ j).1 y)
  -- the whole form
  have hwhole : fourLinearLocalForm (gs w s) ker (fun j y => ∑ m ∈ cL 𝔐 Jm δ i x j, β j m * φ j y m) = ∑ τ ∈ S, Gv τ := by
    rw [hSd]
    have h1 := form_multi (r := gs w s) (w := ker) (cL 𝔐 Jm δ i x) (fun j m y => β j m * φ j y m) fun τ hτ => by
      rw [← hSd] at hτ
      refine (hint (fun _ _ => 1) τ hτ).congr (Filter.Eventually.of_forall fun p => ?_)
      show ker p.1 p.2 * ∏ j, (1 : ℂ) * (β j (τ j) * φ j (progressionCoordinate p.1 p.2 j) (τ j)) =
        ker p.1 p.2 * ∏ j, β j (τ j) * φ j (progressionCoordinate p.1 p.2 j) (τ j)
      refine congrArg (fun y => ker p.1 p.2 * y) (prod_congr rfl fun j _ => one_mul _)
    rw [h1]
    exact sum_congr rfl fun τ _ => (hGv τ).symm
  rw [hwhole]
  -- the references
  have hrw : ∀ j h m₀, ∃ n : Fin d' → Fin d → ℤ, ∀ m ∈ ((𝔐 j).sy x).F i h m₀, ((𝔐 j).sy x).Good i h m →
      ((𝔐 j).sy x).Core Jm δ i m → progressionShiftBound (n m) (N * (A₀ : ℝ) ^ (h - lag + 1)) ∧
        |(𝔐 j).slope m * x + (𝔐 j).offset m - ((𝔐 j).slope (rF (𝔐 j) Jm δ i h x (((𝔐 j).sy x).F i h m₀)) * x +
          (𝔐 j).offset (rF (𝔐 j) Jm δ i h x (((𝔐 j).sy x).F i h m₀))) + progressionShift (n m) (xiv 𝒢.ϑ (h - lag))| ≤
            N * (Ξ / gs w (Sc.vb i)) := by
    intro j h m₀
    obtain ⟨hd, hϑ⟩ := HC.dim j
    have h1 := ref_wit (Jm := Jm) (δ := δ) (h := h) hd hϑ (hcard j) m₀
    rw [HC.lagE j, HC.A0E j, HC.XiE j] at h1
    exact h1
  -- Equation (33)
  refine le_trans (eq_33 (m := 4) hne (by norm_num) S (fun τ j h => gd (𝔐 j) i x (τ j) h) Gv (fun τ => ∏ j, ‖β j (τ j)‖)
    (fun τ _ => prod_nonneg fun j _ => norm_nonneg _) ?_ (fT 𝔐 Jm δ i x) (cT 𝔐 i x) (fun h _ τ hτ => ?_) (Ct := 2)
    (ε := 124 * D * (e + e') + errF L D ε U * Cf ^ 5) (δ := 2 * δ) zero_le_two hEr (by linarith [HC.δ0]) ?_
    (fun h F => kS 𝔐 Jm δ i x L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F) (fun h F => kS_nonneg hD _ _ _ _ _ _)
    (fun _ F j => Real.sqrt (4 * sigF (𝔐 j) (hΨ j) Jm δ e₀ i s x (β j) (F j))) (fun _ _ _ => Real.sqrt_nonneg _)
    (fun n ψ h F j η => aS (𝔐 j) (hΨ j) Jm δ e₀ i s x (β j) (F j) ψ η h j) (fun _ _ _ _ _ _ _ => Real.sqrt_nonneg _)
    (fun n ψ h _ F _ j η _ => aS_le he₀) (fun n ψ h _ F _ j => aS_sq HC.δ0 HC.δ1 HC.J2 he₀ ψ j) ?_) ?_
  · -- the density of the tuples with a bad role
    intro τ hτ
    refine lt_of_le_of_lt (frac_union fun j h => gd (𝔐 j) i x (τ j) h) ?_
    have h1 : ∀ j ∈ (univ : Finset (Fin 4)), frac (hup δ Jm) (fun h => ¬ gd (𝔐 j) i x (τ j) h) ≤ 2 * δ := by
      intro j _
      have hc : (0 : ℝ) < (hup δ Jm).card := Nat.cast_pos.2 (card_pos.2 hne)
      have h2 := System.core_upper_density HC.δ0 HC.δ1 HC.J2 (hSm τ hτ j).2
      have h3 : ∑ h ∈ hup δ Jm, ind (¬ gd (𝔐 j) i x (τ j) h) =
          (((hup δ Jm).filter fun h => ¬ ((𝔐 j).sy x).Good i h (τ j)).card : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun h _ => ?_
        by_cases h4 : ((𝔐 j).sy x).Good i h (τ j)
        · have h5 : ¬ ¬ ((𝔐 j).sy x).Good i h (τ j) := not_not.2 h4
          rw [if_neg h5]
          exact ind_false h5
        · rw [if_pos h4, Nat.cast_one]
          exact ind_true h4
      unfold frac
      rw [h3, inv_mul_le_iff₀ hc, mul_comm]
      exact h2
    refine lt_of_le_of_lt (sum_le_sum h1) ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [hSd] at hτ
    exact mem_image_of_mem _ hτ
  · have h1 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h1]
    exact hsm
  · -- the frequency test of one component tuple with a fixed mask
    intro n ψ h hh F hF η hη
    have hfib : ∀ inst : DecidablePred fun τ => cT 𝔐 i x h τ = F, @Finset.filter _ (fun τ => cT 𝔐 i x h τ = F) inst S =
        Fintype.piFinset fun j => coreM (𝔐 j) Jm δ i x (F j) := fun inst => by
      rw [hSd]
      exact fib_eq inst hF
    have hfS : ∀ τ ∈ Fintype.piFinset (fun j => coreM (𝔐 j) Jm δ i x (F j)), τ ∈ S := by
      intro τ hτ
      rw [← hfib fun _ => Classical.propDecidable _] at hτ
      exact (mem_filter_dec' hτ).1
    rw [hfib]
    obtain ⟨τ₀, hτ₀, hFe⟩ := mem_image.1 hF
    have hFj : ∀ j, F j = ((𝔐 j).sy x).F i h (τ₀ j) := fun j => (congrFun hFe j).symm
    have hFl : ∀ j, F j ⊆ ((𝔐 j).sy x).list i := fun j => by
      rw [hFj]
      exact fun y hy => (mem_comp.1 hy).1
    have hFc : ∀ j, ∀ m ∈ F j, comp (((𝔐 j).sy x).list i) (((𝔐 j).sy x).cur i 0) m ⊆ F j := fun j => by
      rw [hFj]
      exact F_closed (𝔐 j) (τ₀ j)
    choose nv hnv using fun j => hrw j h (τ₀ j)
    -- the selection
    obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Sel d d', 𝒮 = 
        {
          co := (univ)
          M := (fun j => selM (𝔐 j) Jm δ i x (F j) ψ η h j)
          β := (β)
          slope := (fun j => (𝔐 j).slope)
          offset := (fun j => (𝔐 j).offset)
          x := (x)
          hh := (h - lag)
          γ := (fun j => gT 𝔐 Jm δ i x h F j)
          n := (nv) } := ⟨_, rfl⟩
    have s1 : 𝒮.co = univ := by rw [h𝒮]
    have s2 : ∀ j, 𝒮.M j = selM (𝔐 j) Jm δ i x (F j) ψ η h j := fun j => by rw [h𝒮]
    have s3 : 𝒮.β = β := by rw [h𝒮]
    have s4 : 𝒮.slope = fun j => (𝔐 j).slope := by rw [h𝒮]
    have s5 : 𝒮.offset = fun j => (𝔐 j).offset := by rw [h𝒮]
    have s6 : 𝒮.x = x := by rw [h𝒮]
    have s7 : 𝒮.hh = h - lag := by rw [h𝒮]
    have s8 : 𝒮.γ = fun j => gT 𝔐 Jm δ i x h F j := by rw [h𝒮]
    have s9 : 𝒮.n = nv := by rw [h𝒮]
    -- the selected modes are good core modes of the component
    have hsel : ∀ j, ∀ m ∈ 𝒮.M j, m ∈ F j ∧ ((𝔐 j).sy x).Core Jm δ i m ∧ ((𝔐 j).sy x).Good i h m := by
      intro j m hm
      rw [s2] at hm
      obtain ⟨g1, g2⟩ := mem_filter.1 hm
      obtain ⟨g3, g4⟩ := mem_filter.1 g1
      exact ⟨g3, g4, (mk_ne g2).1⟩
    -- the masked sum is the form of the selected arguments
    have hform : ∑ τ ∈ Fintype.piFinset (fun j => coreM (𝔐 j) Jm δ i x (F j)),
        ((∏ j, mk (fun h => gd (𝔐 j) i x (τ j) h) ψ η h j : ℝ) : ℂ) * Gv τ =
        fourLinearLocalForm (gs w s) ker (𝒮.arg 𝒢) := by
      have g1 : ∀ τ ∈ Fintype.piFinset (fun j => coreM (𝔐 j) Jm δ i x (F j)),
          ((∏ j, mk (fun h => gd (𝔐 j) i x (τ j) h) ψ η h j : ℝ) : ℂ) * Gv τ =
          fourLinearLocalForm (gs w s) ker fun j y =>
            ((mk (gd (𝔐 j) i x (τ j)) ψ η h j : ℝ) : ℂ) * (β j (τ j) * φ j y (τ j)) := by
        intro τ _
        rw [form_const (fun j => ((mk (gd (𝔐 j) i x (τ j)) ψ η h j : ℝ) : ℂ)) fun j y => β j (τ j) * φ j y (τ j), hGv,
          Complex.ofReal_prod]
      rw [sum_congr rfl g1]
      have g2 := form_multi (r := gs w s) (w := ker) (fun j => coreM (𝔐 j) Jm δ i x (F j))
        (fun j m y => ((mk (gd (𝔐 j) i x m) ψ η h j : ℝ) : ℂ) * (β j m * φ j y m)) fun τ hτ => by
          exact hint (fun j m => ((mk (gd (𝔐 j) i x m) ψ η h j : ℝ) : ℂ)) τ (hfS τ hτ)
      rw [← g2]
      refine congrArg (fourLinearLocalForm (gs w s) ker) (funext fun j => funext fun y => ?_)
      unfold Sel.arg
      rw [s2, s3, s4, s5]
      unfold selM
      rw [sum_filter]
      refine sum_congr rfl fun m hm => ?_
      have g3 : m ∈ ((𝔐 j).sy x).list i := hFl j (mem_filter.1 hm).1
      by_cases hk : mk (gd (𝔐 j) i x m) ψ η h j = 0
      · rw [if_neg (not_not.2 hk), hk, Complex.ofReal_zero, zero_mul]
      · rw [if_pos hk, (mk01 _ ψ η h j).resolve_left hk, Complex.ofReal_one, one_mul, HC.at4 j m g3 y]
    -- the masked coefficient sums
    have hmassE : ∑ τ ∈ Fintype.piFinset (fun j => coreM (𝔐 j) Jm δ i x (F j)),
        (∏ j, mk (fun h => gd (𝔐 j) i x (τ j) h) ψ η h j) * ∏ j, ‖β j (τ j)‖ = ∏ j, 𝒮.A j := by
      have g1 : ∀ j, 𝒮.A j = ∑ m ∈ coreM (𝔐 j) Jm δ i x (F j), mk (gd (𝔐 j) i x m) ψ η h j * ‖β j m‖ := by
        intro j
        have g2 : 𝒮.A j = ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := if_pos (by rw [s1]; exact mem_univ j)
        rw [g2, s2, s3]
        unfold selM
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases hk : mk (gd (𝔐 j) i x m) ψ η h j = 0
        · rw [if_neg (not_not.2 hk), hk, zero_mul]
        · rw [if_pos hk, (mk01 _ ψ η h j).resolve_left hk, one_mul]
      rw [prod_congr rfl fun j _ => g1 j, prod_univ_sum]
      exact sum_congr rfl fun τ _ => prod_mul_distrib.symm
    have hAn : 0 ≤ ∏ j, 𝒮.A j := prod_nonneg fun j _ => 𝒮.A_nonneg j
    have hκ : 0 ≤ kS 𝔐 Jm δ i x L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F := kS_nonneg hD _ _ _ _ _ _
    suffices hgoal : ‖fourLinearLocalForm (gs w s) ker (𝒮.arg 𝒢)‖ ≤
        2 * kS 𝔐 Jm δ i x L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F *
          ∏ j, aS (𝔐 j) (hΨ j) Jm δ e₀ i s x (β j) (F j) ψ η h j +
            (124 * D * (e + e') + errF L D ε U * Cf ^ 5) * ∏ j, 𝒮.A j by
      rw [← hform, ← hmassE] at hgoal
      exact hgoal
    -- the conditions on the selection
    have hE₀ : 0 ≤ (N : ℝ) * (A₀ : ℝ) ^ (h - lag + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have HS : 𝒮.Ok 𝒢 (gs w s) e' (N * (A₀ : ℝ) ^ (h - lag + 1)) := by
      refine ⟨hg, he', fun j _ m hm => ?_, fun j _ m hm => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hsel j m hm
        have g4 := (hnv j m (by rw [← hFj]; exact g1) g3 g2).2
        rw [← hFj] at g4
        rw [s4, s5, s6, s7, s8, s9]
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right g4 hg.le) ?_)
          (mul_nonneg zero_le_two Real.pi_pos.le)) hlag
        have g5 := (HC.ana j).slow x HC.xR i HC.iB m (hFl j g1)
        rw [HC.XiE j] at g5
        have g6 : |(𝔐 j).slope m| ≤ Ξ / 4 / gs w (Sc.vb i) ^ 2 := (le_div_iff₀ (pow_pos hgv 2)).2 g5
        calc |(𝔐 j).slope m| / 2 * gs w s ^ 2 ≤ Ξ / 4 / gs w (Sc.vb i) ^ 2 / 2 * gs w s ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g6 zero_le_two) (sq_nonneg _)
          _ = Ξ / 8 * (gs w s / gs w (Sc.vb i)) ^ 2 := by
              rw [div_pow]
              ring
      · obtain ⟨g1, g2, g3⟩ := hsel j m hm
        rw [s9]
        exact (hnv j m (by rw [← hFj]; exact g1) g3 g2).1
    by_cases hall : ∀ j, (𝒮.M j).Nonempty
    · -- a selected mode supplies the gap
      obtain ⟨m, hm⟩ := hall 0
      obtain ⟨g1, g2, g3⟩ := hsel 0 m hm
      obtain ⟨k, pr, hgap⟩ := hG h hh 0 m (hFl 0 g1) g3
      have hHx : Freq.Ker L D (nW 𝒮.x (gs w s) ker) := by
        rw [s6]
        exact H
      have hSx : Supp4 (nW 𝒮.x (gs w s) ker) := by
        rw [s6]
        exact hS
      have hgap' : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) (gs w s) (Bh h + Bh h) ε (2 * U) := by
        rw [s7]
        exact hgap
      have hBx : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1)) ≤ Bh h := by
        rw [s7]
        exact hB h hh
      have ht := sel_test4 HG HF HS hee s1 hCf hN₀ hE₀ hBx hHx hSx hε hU hgap'
      have hQ : 𝒮.Q = ∑ j, gT 𝔐 Jm δ i x h F j := by
        unfold Sel.Q
        rw [s8]
      have hT : 𝒮.T 0 = ∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j := by
        unfold Sel.T
        rw [s8]
      have hsuc : suc 𝔐 Jm δ i x h F := fun j => by
        obtain ⟨m', hm'⟩ := hall j
        obtain ⟨q1, q2, q3⟩ := hsel j m' hm'
        exact ⟨m', q1, q3, q2⟩
      have hkS : kS 𝔐 Jm δ i x L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F =
          kap4 L D (xiv 𝒢.ϑ (h - lag)) (gs w s) (∑ j, gT 𝔐 Jm δ i x h F j)
            (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) (Bh h) U := if_pos hsuc
      rw [hQ, hT, s7, ← hkS] at ht
      -- the amplitudes
      have hamp : ∀ j, (𝒮.pol 𝒢 𝒻 0).amp pr j ≤ aS (𝔐 j) (hΨ j) Jm δ e₀ i s x (β j) (F j) ψ η h j := by
        intro j
        have hsub : selD (𝔐 j) Jm δ i x (F j) ψ η h j ⊆ cmps (((𝔐 j).sy x).list i) (((𝔐 j).sy x).cur i 0) (F j) :=
          filter_subset _ _
        have hcN : (selD (𝔐 j) Jm δ i x (F j) ψ η h j).card ≤ N :=
          ((card_le_card hsub).trans cmps_card_le).trans ((card_le_card (hFl j)).trans (hcard j))
        have hBj : (0 : ℝ) ≤ 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1) :=
          add_nonneg (mul_nonneg (by positivity) hN₀) hE₀
        have ha := amp_sel (hΨ := hΨ j) (Jm := Jm) (δ := δ) (𝒮 := 𝒮) (𝒢 := 𝒢) (𝒻 := 𝒻) (F := F j)
          (t := selD (𝔐 j) Jm δ i x (F j) ψ η h j) (s := s) (HC.ana j) (HC.sm j) HC.iB HC.vs HC.st (by rw [s6]; exact HC.xR)
          (HC.mφ j) (by rw [s6]; exact hsub) hcN (j := j) (by rw [s1]; exact mem_univ j)
          (by rw [s2, s6]; exact sel_union HC.δ0 HC.δ1 HC.J2 (hFl j) (hFc j) ψ hη hh j)
          (fun m hm y => by
            rw [s4, s5]
            exact HC.at4 j m (hFl j (hsel j m hm).1) y)
          HG HF HS hCf (l' := 0) hgap' (by linarith) hN₀ hE₀ (by linarith) h₁ h₂ h₃ h₄
        rw [s3, s6] at ha
        exact ha
      refine ht.trans (add_le_add (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => l2c_nonneg) fun j _ => hamp j)
        (mul_nonneg zero_le_two hκ)) (le_refl _))
    · -- an empty selection
      obtain ⟨j, hj⟩ := not_forall.1 hall
      have hj0 : 𝒮.M j = ∅ := not_nonempty_iff_eq_empty.1 hj
      have hz : fourLinearLocalForm (gs w s) ker (𝒮.arg 𝒢) = 0 := by
        have g1 : ∀ X t, ker X t * ∏ q, 𝒮.arg 𝒢 q (progressionCoordinate X t q) = 0 := by
          intro X t
          have g2 : 𝒮.arg 𝒢 j (progressionCoordinate X t j) = 0 := by
            unfold Sel.arg
            rw [hj0, sum_empty]
          rw [prod_eq_zero (mem_univ j) g2, mul_zero]
        have g3 : ∀ X, ∫ t, ker X t * ∏ q, 𝒮.arg 𝒢 q (progressionCoordinate X t q) = 0 := fun X => by
          rw [integral_congr_ae (Filter.Eventually.of_forall (g1 X)), integral_zero]
        unfold fourLinearLocalForm
        rw [integral_congr_ae (Filter.Eventually.of_forall g3), integral_zero, mul_zero]
      rw [hz, norm_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ) (prod_nonneg fun j _ => Real.sqrt_nonneg _))
        (mul_nonneg hEr hAn)
  · -- the final form
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · have h1 : ∀ y : ℝ, 2 * 2 * y = 4 * y := fun y => by ring
      exact h1 _
    · rw [prod_univ_sum, ← hSd]

end Four

end

end TrilinearHilbert.Manuscript.Core

/-!
# Equation (33) in dyadic bins, and the tested label tuples (pp. 81, 87)

* `tyF`, **`rep_inj`** — a successful component is determined by its representative;
* `tst`, `fG` — the tuples passing the nonnegligible tests; `eB`, `bB` — the amplitude bin and the frequency band of a tuple;
* **`kS_bins`** — the main term of `core33` is at most a sum of the terms `C 2^{-…} 2^{e_0+…+e_3} N` of Proposition 9.3, up to
  the discarded tuples, which carry the factor `1/U`;
* `lblT`, **`lblT_card`**, **`lblT_four`** — the label tuples of one type, bin and band: their number is the count `N` and
  they satisfy the tests (31) required in `Lbl.Ok`;
* **`lblT_sep`** — and the separation (25), across the scales of a path;
* `lblP`, **`lblP_ok`** — all scales of a path together satisfy `Lbl.Ok`, hence `Cfg.Ok`, for four core roles.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero Components Freq
open scoped Classical

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {d : ℕ} [Nonempty (Fin d')] {𝔐 : Fin 4 → MData Sc d' Prim l w}
  {Jm : ℕ} {δ : ℝ} {i s : ℕ} {x : ℝ}

/-! ### Representatives determine the components -/

/-- The type of a successful component. -/
def tyF (𝔐₀ : MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i h : ℕ) (x : ℝ) (F : Finset (Fin d')) : ℤ × ℤ :=
  if H : ∃ m ∈ F, (𝔐₀.sy x).Good i h m ∧ (𝔐₀.sy x).Core Jm δ i m then (𝔐₀.sy x).typ h i H.choose else (0, 0)

/-- The data of a successful component: a good core mode with the type and the representative of the component. -/
theorem suc_data (𝔐₀ : MData Sc d' Prim l w) {h : ℕ} {m₀ : Fin d'}
    (H : ∃ m ∈ (𝔐₀.sy x).F i h m₀, (𝔐₀.sy x).Good i h m ∧ (𝔐₀.sy x).Core Jm δ i m) :
    ∃ m, m ∈ (𝔐₀.sy x).F i h m₀ ∧ m ∈ (𝔐₀.sy x).list i ∧ (𝔐₀.sy x).Good i h m ∧ (𝔐₀.sy x).Core Jm δ i m ∧
      (𝔐₀.sy x).typ h i m = tyF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀) ∧
        rF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀) =
          (𝔐₀.sy x).rep (Kc 𝔐₀ Jm δ x) h (tyF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀)) ((𝔐₀.sy x).E i (h - 𝔐₀.lag) m) := by
  have h1 : tyF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀) = (𝔐₀.sy x).typ h i H.choose := dif_pos H
  obtain ⟨g1, g2, g3⟩ := H.choose_spec
  refine ⟨H.choose, g1, (mem_comp.1 g1).1, g2, g3, h1.symm, ?_⟩
  rw [h1]
  exact rF_eq g1 g2 g3

/-- **A successful component is the component of its representative.** -/
theorem rep_comp (𝔐₀ : MData Sc d' Prim l w) {h : ℕ} {m₀ : Fin d'}
    (H : ∃ m ∈ (𝔐₀.sy x).F i h m₀, (𝔐₀.sy x).Good i h m ∧ (𝔐₀.sy x).Core Jm δ i m) :
    (𝔐₀.sy x).F i h (rF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀)) = (𝔐₀.sy x).F i h m₀ := by
  obtain ⟨m, g1, g2, g3, g4, g5, g6⟩ := suc_data 𝔐₀ H
  have hP : (𝔐₀.sy x).Pred (Kc 𝔐₀ Jm δ x) h (tyF 𝔐₀ Jm δ i h x ((𝔐₀.sy x).F i h m₀)) i ((𝔐₀.sy x).E i (h - 𝔐₀.lag) m) :=
    ⟨m, g2, g3, g4, g5, rfl⟩
  have h2 := System.rep_mem hP
  rw [← g6] at h2
  obtain ⟨_, c2⟩ := mem_comp.1 h2
  have c1 := (mem_comp.1 g1).2
  have c3 := System.conn_pre_cur (le_refl i) (Nat.sub_le h 𝔐₀.lag) c2
  exact (comp_eq (c1.trans c3)).symm

/-- **The representative tuple determines the component tuple.** -/
theorem rep_inj {k : ℕ} {𝔐 : Fin k → MData Sc d' Prim l w} {h : ℕ} {F F' : Fin k → Finset (Fin d')} (hF : F ∈ fT 𝔐 Jm δ i x h) (hF' : F' ∈ fT 𝔐 Jm δ i x h)
    (hs : suc 𝔐 Jm δ i x h F) (hs' : suc 𝔐 Jm δ i x h F')
    (e : (fun j => rF (𝔐 j) Jm δ i h x (F j)) = fun j => rF (𝔐 j) Jm δ i h x (F' j)) : F = F' := by
  obtain ⟨τ, _, rfl⟩ := mem_image.1 hF
  obtain ⟨τ', _, rfl⟩ := mem_image.1 hF'
  funext j
  have h1 := rep_comp (𝔐 j) (hs j)
  have h2 := rep_comp (𝔐 j) (hs' j)
  have h3 : rF (𝔐 j) Jm δ i h x (((𝔐 j).sy x).F i h (τ j)) = rF (𝔐 j) Jm δ i h x (((𝔐 j).sy x).F i h (τ' j)) := congrFun e j
  show ((𝔐 j).sy x).F i h (τ j) = ((𝔐 j).sy x).F i h (τ' j)
  rw [← h1, ← h2, h3]

/-! ### The tests and the bins -/

/-- The first frequency of the reference pair of a component tuple, normalized. -/
def qT (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r : ℝ) (h : ℕ)
    (F : Fin 4 → Finset (Fin d')) (n : Fin d → ℤ) : ℝ := r * (∑ j, gT 𝔐 Jm δ i x h F j + progressionShift n ξ)

/-- The second frequency of the reference pair. -/
def tT (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r : ℝ) (h : ℕ)
    (F : Fin 4 → Finset (Fin d')) (m : Fin d → ℤ) : ℝ :=
  r * (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j + progressionShift m ξ)

/-- **The parameters `(μ, ν)` of (31)**: a component tuple with a moderate reference pair has parameters `μ = min(1, …)` and
`ν = max(1, …)`; otherwise they are `(0, 1)`. -/
def mnT (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ)
    (F : Fin 4 → Finset (Fin d')) : ℝ × ℝ :=
  if H : ∃ n₀ m₀, Ref4 ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
      (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U n₀ m₀ then
    (min 1 (dl4 (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)),
      nu (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose))
  else (0, 1)

variable {ξ : Fin d → ℝ} {r B U τ : ℝ} {h : ℕ}

theorem mnT_bd (F : Fin 4 → Finset (Fin d')) : 0 ≤ (mnT 𝔐 Jm δ i x ξ r B U h F).1 ∧ (mnT 𝔐 Jm δ i x ξ r B U h F).1 ≤ 1 ∧
    1 ≤ (mnT 𝔐 Jm δ i x ξ r B U h F).2 := by
  unfold mnT
  split_ifs with H
  · exact ⟨le_min zero_le_one (dl4_nonneg _ _), min_le_left _ _, one_le_nu _ _⟩
  · exact ⟨le_refl 0, zero_le_one, le_refl 1⟩

/-- The factor of a component tuple in terms of its parameters. -/
theorem kS_eq {L : ℕ} {D : ℝ} (hD : 0 ≤ D) (F : Fin 4 → Finset (Fin d')) : kS 𝔐 Jm δ i x L D ξ r B U h F ≤
    cK L D * (mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ := by
  have h0 := mnT_bd (𝔐 := 𝔐) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U) (h := h) F
  have hp : 0 ≤ cK L D * (mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ :=
    mul_nonneg (mul_nonneg (cK_nonneg hD) h0.1) (inv_nonneg.2 (pow_nonneg (zero_le_one.trans h0.2.2) L))
  unfold kS
  split_ifs with hs
  swap
  · exact hp
  by_cases H : ∃ n₀ m₀, Ref4 ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
      (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U n₀ m₀
  · have h1 : kap4 L D ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
        (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U =
        cK L D * min 1 (dl4 (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)) /
          nu (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose) ^ L := dif_pos H
    have h2 : mnT 𝔐 Jm δ i x ξ r B U h F =
        (min 1 (dl4 (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)),
          nu (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)) := dif_pos H
    rw [h1, h2]
    exact le_of_eq (div_eq_mul_inv _ _)
  · have h1 : kap4 L D ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
        (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U = 0 := dif_neg H
    rw [h1]
    exact hp

/-- **The tuples passing the nonnegligible tests**: successful, with amplitudes `σ ≥ τ` and with `μ ≥ 1/U`. -/
def fG (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U τ : ℝ)
    (σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ) (h : ℕ) : Finset (Fin 4 → Finset (Fin d')) :=
  (fT 𝔐 Jm δ i x h).filter fun F => suc 𝔐 Jm δ i x h F ∧ (∀ j, τ ≤ σ F j) ∧ 1 / U ≤ (mnT 𝔐 Jm δ i x ξ r B U h F).1

/-- The type tuple of a component tuple. -/
def tyT {k : ℕ} (𝔐 : Fin k → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (h : ℕ) (F : Fin k → Finset (Fin d'))
    (j : Fin k) : ℤ × ℤ := tyF (𝔐 j) Jm δ i h x (F j)

/-- The amplitude bins. -/
def eB (σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ) (F : Fin 4 → Finset (Fin d')) (j : Fin 4) : ℤ := bx (σ F j)

/-- The frequency band; with four core roles the shell parameter `Λ` is one. -/
def bB (mn : ℝ × ℝ) : Band := ((-bx mn.1).toNat, (bx mn.2).toNat, (bx 1).toNat)

/-- The tuples of one type, bin and band. -/
def fB (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U τ : ℝ)
    (σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ) (h : ℕ) (ty : Fin 4 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) :
    Finset (Fin 4 → Finset (Fin d')) :=
  ((fG 𝔐 Jm δ i x ξ r B U τ σ h).filter fun F => tyT 𝔐 Jm δ i x h F = ty).filter fun F =>
    eB σ F = e ∧ bB (mnT 𝔐 Jm δ i x ξ r B U h F) = b

/-- A product with one small factor. -/
theorem prod_small {k : ℕ} {σ : Fin (k + 1) → ℝ} {τ Am : ℝ} (h0 : ∀ j, 0 ≤ σ j) (hA : ∀ j, σ j ≤ Am) {j : Fin (k + 1)}
    (hj : σ j ≤ τ) : ∏ q, σ q ≤ τ * Am ^ k := by
  rw [Fin.prod_univ_succAbove σ j]
  have h1 : ∏ q, σ (j.succAbove q) ≤ Am ^ k := by
    refine (prod_le_prod₀ (fun q _ => h0 _) fun q _ => hA _).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul hj h1 (prod_nonneg fun q _ => h0 _) ((h0 j).trans hj)

/-- **The main term of (33) in dyadic bins**, with the counts of the tested tuples; the tuples failing the tests carry the
factor `1/U` or the factor `τ`. -/
theorem kS_bins {L : ℕ} {D Am : ℝ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hτ : 0 < τ) (σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ)
    (hσ : ∀ F j, 0 ≤ σ F j) (hA0 : 0 ≤ Am) (hA : ∀ F ∈ fT 𝔐 Jm δ i x h, ∀ j, σ F j ≤ Am)
    (tys : Finset (Fin 4 → ℤ × ℤ)) (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band)
    (ht : ∀ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, tyT 𝔐 Jm δ i x h F ∈ tys)
    (hE : ∀ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, eB σ F ∈ 𝓔)
    (hB : ∀ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, bB (mnT 𝔐 Jm δ i x ξ r B U h F) ∈ 𝓑) :
    ∑ F ∈ fT 𝔐 Jm δ i x h, kS 𝔐 Jm δ i x L D ξ r B U h F * ∏ j, σ F j ≤
      cK L D * ∑ ty ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
        prin 32 L (fun e b _ => ((fB 𝔐 Jm δ i x ξ r B U τ σ h ty e b).card : ℝ)) e b 0 +
          (cK L D / U * ∑ F ∈ fT 𝔐 Jm δ i x h, ∏ j, σ F j +
            cK L D * (τ * Am ^ 3) * ((fT 𝔐 Jm δ i x h).card : ℝ)) := by
  have hK := cK_nonneg (L := L) hD
  have hU0 : 0 < U := by linarith
  have hP : ∀ F, 0 ≤ ∏ j, σ F j := fun F => prod_nonneg fun j _ => hσ F j
  -- one tuple
  have h1 : ∀ F ∈ fT 𝔐 Jm δ i x h, kS 𝔐 Jm δ i x L D ξ r B U h F * ∏ j, σ F j ≤
      (if F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h then cK L D * ((mnT 𝔐 Jm δ i x ξ r B U h F).1 *
        ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ * ((1 : ℝ) ^ L)⁻¹ * ∏ j, σ F j) else 0) +
          (cK L D / U * ∏ j, σ F j + cK L D * (τ * Am ^ 3)) := by
    intro F hF
    have h0 := mnT_bd (𝔐 := 𝔐) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U) (h := h) F
    have hk := kS_eq (𝔐 := 𝔐) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U) (h := h) (L := L) hD F
    have hq1 : 0 ≤ cK L D / U * ∏ j, σ F j := mul_nonneg (div_nonneg hK hU0.le) (hP F)
    have hq2 : 0 ≤ cK L D * (τ * Am ^ 3) := mul_nonneg hK (mul_nonneg hτ.le (pow_nonneg hA0 3))
    have hq : 0 ≤ cK L D / U * ∏ j, σ F j + cK L D * (τ * Am ^ 3) := add_nonneg hq1 hq2
    have h3 : ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h0.2.2)
    have h4 : 0 ≤ ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_le_one.trans h0.2.2) L)
    by_cases hG : F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h
    · rw [if_pos hG, one_pow, inv_one, mul_one]
      refine le_trans (mul_le_mul_of_nonneg_right hk (hP F)) (le_trans (le_of_eq ?_) (le_add_of_nonneg_right hq))
      ring
    · rw [if_neg hG, zero_add]
      by_cases hs : suc 𝔐 Jm δ i x h F
      · by_cases hp : ∀ j, τ ≤ σ F j
        · -- the minimum is small
          have h2 : (mnT 𝔐 Jm δ i x ξ r B U h F).1 < 1 / U := by
            by_contra h3
            exact hG (mem_filter.2 ⟨hF, hs, hp, not_lt.1 h3⟩)
          refine le_trans (mul_le_mul_of_nonneg_right (hk.trans ?_) (hP F)) (le_add_of_nonneg_right hq2)
          calc cK L D * (mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ ≤ cK L D * (1 / U) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2.le hK) h3 h4 (mul_nonneg hK (one_div_nonneg.2 hU0.le))
            _ = cK L D / U := by rw [mul_one, mul_one_div]
        · obtain ⟨j, hj⟩ := not_forall.1 hp
          have h2 : ∏ j, σ F j ≤ τ * Am ^ 3 := prod_small (hσ F) (hA F hF) (not_le.1 hj).le
          have h5 : kS 𝔐 Jm δ i x L D ξ r B U h F ≤ cK L D := by
            refine hk.trans ?_
            calc cK L D * (mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ ≤ cK L D * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h0.2.1 hK) h3 h4 (mul_nonneg hK zero_le_one)
              _ = cK L D := by rw [mul_one, mul_one]
          exact (mul_le_mul h5 h2 (hP F) hK).trans (le_add_of_nonneg_left hq1)
      · have h2 : kS 𝔐 Jm δ i x L D ξ r B U h F = 0 := if_neg hs
        rw [h2, zero_mul]
        exact hq
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ (add_le_add (le_refl _) (le_of_eq (mul_comm _ _)))
  -- the tested tuples
  have hsub : fG 𝔐 Jm δ i x ξ r B U τ σ h ⊆ fT 𝔐 Jm δ i x h := filter_subset _ _
  have h5 : ∑ F ∈ fT 𝔐 Jm δ i x h, (if F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h then cK L D * ((mnT 𝔐 Jm δ i x ξ r B U h F).1 *
      ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ * ((1 : ℝ) ^ L)⁻¹ * ∏ j, σ F j) else 0) =
      cK L D * ∑ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, (mnT 𝔐 Jm δ i x ξ r B U h F).1 *
        ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ * ((1 : ℝ) ^ L)⁻¹ * ∏ j, σ F j := by
    rw [mul_sum]
    have h6 : ∑ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, (if F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h then
        cK L D * ((mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ * ((1 : ℝ) ^ L)⁻¹ * ∏ j, σ F j) else 0) =
        ∑ F ∈ fT 𝔐 Jm δ i x h, (if F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h then
          cK L D * ((mnT 𝔐 Jm δ i x ξ r B U h F).1 * ((mnT 𝔐 Jm δ i x ξ r B U h F).2 ^ L)⁻¹ * ((1 : ℝ) ^ L)⁻¹ *
            ∏ j, σ F j) else 0) := sum_subset hsub fun F _ hF => if_neg hF
    refine h6.symm.trans ?_
    exact sum_congr rfl fun F hF => if_pos hF
  rw [h5]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_le_sum fun ty _ => ?_
  have hmem : ∀ F ∈ (fG 𝔐 Jm δ i x ξ r B U τ σ h).filter fun F => tyT 𝔐 Jm δ i x h F = ty,
      F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h := fun F hF => (mem_filter.1 hF).1
  have hpos : ∀ F ∈ fG 𝔐 Jm δ i x ξ r B U τ σ h, (∀ j, 0 < σ F j) ∧ 0 < (mnT 𝔐 Jm δ i x ξ r B U h F).1 := fun F hF => by
    obtain ⟨_, _, h6, h7⟩ := mem_filter.1 hF
    exact ⟨fun j => lt_of_lt_of_le hτ (h6 j), lt_of_lt_of_le (one_div_pos.2 hU0) h7⟩
  exact bin_sum ((fG 𝔐 Jm δ i x ξ r B U τ σ h).filter fun F => tyT 𝔐 Jm δ i x h F = ty) σ
    (fun F => (mnT 𝔐 Jm δ i x ξ r B U h F).1) (fun F => (mnT 𝔐 Jm δ i x ξ r B U h F).2) (fun _ => 1)
    (fun F hF => (hpos F (hmem F hF)).1) (fun F hF => ⟨(hpos F (hmem F hF)).2, (mnT_bd F).2.1⟩) (fun F _ => (mnT_bd F).2.2)
    (fun _ _ => le_refl 1) L 𝓔 𝓑 (fun F hF => hE F (hmem F hF)) fun F hF => hB F (hmem F hF)

/-! ### The label tuples -/

/-- The representative tuples of one type, bin and band. -/
def lblT (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U τ : ℝ)
    (σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ) (h : ℕ) (ty : Fin 4 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) :
    Finset (Fin 4 → Fin d') :=
  (fB 𝔐 Jm δ i x ξ r B U τ σ h ty e b).image fun F j => rF (𝔐 j) Jm δ i h x (F j)

/-- **The number of label tuples is the count in (33).** -/
theorem lblT_card {σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ} {ty : Fin 4 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} :
    (lblT 𝔐 Jm δ i x ξ r B U τ σ h ty e b).card = (fB 𝔐 Jm δ i x ξ r B U τ σ h ty e b).card := by
  have h1 : ∀ F ∈ fB 𝔐 Jm δ i x ξ r B U τ σ h ty e b, F ∈ fT 𝔐 Jm δ i x h ∧ suc 𝔐 Jm δ i x h F := fun F hF => by
    have h2 := mem_filter.1 (mem_filter.1 (mem_filter.1 hF).1).1
    exact ⟨h2.1, h2.2.1⟩
  have hi : Set.InjOn (fun (F : Fin 4 → Finset (Fin d')) (j : Fin 4) => rF (𝔐 j) Jm δ i h x (F j))
      (fB 𝔐 Jm δ i x ξ r B U τ σ h ty e b : Set (Fin 4 → Finset (Fin d'))) := fun F hF F' hF' heq =>
    rep_inj (h1 F (mem_coe.1 hF)).1 (h1 F' (mem_coe.1 hF')).1 (h1 F (mem_coe.1 hF)).2 (h1 F' (mem_coe.1 hF')).2 heq
  exact card_image_of_injOn hi

/-- **The label tuples pass the tests (31)** with the parameters of their band. -/
theorem lblT_four {σ : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ} {ty : Fin 4 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} (hU : 1 ≤ U)
    {a : Fin 4 → Fin d'} (ha : a ∈ lblT 𝔐 Jm δ i x ξ r B U τ σ h ty e b) {v : Fin 4 → ℝ}
    (hv : ∀ j, v j = (𝔐 j).slope (a j) * x + (𝔐 j).offset (a j)) :
    ∃ n m : Fin d → ℤ, progressionShiftBound n B ∧ progressionShiftBound m B ∧
      muB b ≤ dl4 (r * (∑ j, v j + progressionShift n ξ)) (r * (∑ j : Fin 4, (j.val : ℝ) * v j + progressionShift m ξ)) ∧
        nu (r * (∑ j, v j + progressionShift n ξ)) (r * (∑ j : Fin 4, (j.val : ℝ) * v j + progressionShift m ξ)) ≤ nuB b := by
  obtain ⟨F, hF, rfl⟩ := mem_image.1 ha
  obtain ⟨hF1, _, hb⟩ := mem_filter.1 hF
  obtain ⟨_, _, _, hmu⟩ := mem_filter.1 (mem_filter.1 hF1).1
  have hvg : ∀ j, v j = gT 𝔐 Jm δ i x h F j := fun j => hv j
  have hU0 : 0 < 1 / U := one_div_pos.2 (by linarith)
  have hmu0 := lt_of_lt_of_le hU0 hmu
  by_cases H : ∃ n₀ m₀, Ref4 ξ r (∑ j, gT 𝔐 Jm δ i x h F j)
      (∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j) B U n₀ m₀
  swap
  · have h1 : mnT 𝔐 Jm δ i x ξ r B U h F = (0, 1) := dif_neg H
    rw [h1] at hmu0
    exact absurd hmu0 (lt_irrefl _)
  have h2 : mnT 𝔐 Jm δ i x ξ r B U h F =
      (min 1 (dl4 (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)),
        nu (qT 𝔐 Jm δ i x ξ r h F H.choose) (tT 𝔐 Jm δ i x ξ r h F H.choose_spec.choose)) := dif_pos H
  have hR := H.choose_spec.choose_spec
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = H.choose := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = H.choose_spec.choose := ⟨_, rfl⟩
  rw [← hm₀, ← hn₀] at h2 hR
  have eq : r * (∑ j, v j + progressionShift n₀ ξ) = qT 𝔐 Jm δ i x ξ r h F n₀ := by
    unfold qT
    rw [sum_congr rfl fun j _ => hvg j]
  have et : r * (∑ j : Fin 4, (j.val : ℝ) * v j + progressionShift m₀ ξ) = tT 𝔐 Jm δ i x ξ r h F m₀ := by
    unfold tT
    have h3 : ∑ j : Fin 4, (j.val : ℝ) * v j =
        ∑ j : Fin 4, ((j.val : ℝ) - (((0 : Fin 4).val : ℕ) : ℝ)) * gT 𝔐 Jm δ i x h F j := by
      refine sum_congr rfl fun j _ => ?_
      have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
      rw [hvg j, e0, sub_zero]
    rw [h3]
  refine ⟨n₀, m₀, hR.bn, hR.bm, ?_, ?_⟩
  · rw [eq, et]
    -- `2^{-b.1} ≤ μ`
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (mnT 𝔐 Jm δ i x ξ r B U h F).1 := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by
      rw [hμ]
      exact hmu0
    have hμ1 : μ ≤ 1 := by
      rw [hμ]
      exact (mnT_bd F).2.1
    have h4 : bx μ ≤ 0 := by
      have h5 := (bin_exp hμ0).1.trans hμ1
      have h6 : tw (bx μ : ℝ) ≤ tw 0 := by rwa [tw_zero]
      have h7 : (bx μ : ℝ) ≤ 0 := (Real.rpow_le_rpow_left_iff one_lt_two).1 h6
      exact_mod_cast h7
    have h5 : muB b = tw (bx μ : ℝ) := by
      rw [← hb]
      unfold muB
      show tw (-(((-bx (mnT 𝔐 Jm δ i x ξ r B U h F).1).toNat : ℕ) : ℝ)) = _
      rw [← hμ]
      have h6 : (((-bx μ).toNat : ℕ) : ℤ) = -bx μ := Int.toNat_of_nonneg (by omega)
      have h7 : (((-bx μ).toNat : ℕ) : ℝ) = -(bx μ : ℝ) := by exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h6
      rw [h7, neg_neg]
    rw [h5]
    refine (bin_exp hμ0).1.trans ?_
    rw [hμ, h2]
    exact min_le_right _ _
  · rw [eq, et]
    obtain ⟨ν, hν⟩ : ∃ ν, ν = (mnT 𝔐 Jm δ i x ξ r B U h F).2 := ⟨_, rfl⟩
    have hν1 : 1 ≤ ν := by
      rw [hν]
      exact (mnT_bd F).2.2
    have h3 : nu (qT 𝔐 Jm δ i x ξ r h F n₀) (tT 𝔐 Jm δ i x ξ r h F m₀) = ν := by rw [hν, h2]
    rw [h3]
    have h4 : (bx ν : ℝ) ≤ (((bx ν).toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat (bx ν)
    have h5 : nuB b = 2 * tw (((bx ν).toNat : ℕ) : ℝ) := by
      rw [← hb]
      unfold nuB
      show tw ((((bx (mnT 𝔐 Jm δ i x ξ r B U h F).2).toNat : ℕ) : ℝ) + 1) = _
      rw [← hν, tw_add, mul_comm]
      have h6 : tw 1 = 2 := Real.rpow_one 2
      rw [h6]
    rw [h5]
    exact (bin_exp (by linarith)).2.trans (mul_le_mul_of_nonneg_left (tw_mono h4) zero_le_two)

/-- **Equation (25) for the label tuples** at two cells of one path: representatives of one role and one type which differ are
separated at the resolution of the shorter cell. -/
theorem lblT_sep {ϑ : Fin d → ℝ} {ξ' : Fin d → ℝ} {r' B' : ℝ} {i' s s' : ℕ} (hs : s ≤ Sc.tb i) (hs' : s' ≤ Sc.tb i')
    {σ σ' : (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ} {ty : Fin 4 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} {a a' : Fin 4 → Fin d'}
    (ha : a ∈ lblT 𝔐 Jm δ i x ξ r B U τ σ h ty e b) (ha' : a' ∈ lblT 𝔐 Jm δ i' x ξ' r' B' U τ σ' h ty e b) (j : Fin 4)
    (hd : (𝔐 j).dim = d) (hϑ : ∀ k, ϑ (Fin.cast hd k) = (𝔐 j).theta k)
    (hslow : ∀ k, (k = i ∨ k = i') → ∀ m ∈ ((𝔐 j).sy x).list k, |(𝔐 j).slope m| * gs w (Sc.vb k) ^ 2 ≤ (𝔐 j).Xi / 4)
    (hne : a j ≠ a' j) (n : Fin d → ℤ) (hn : progressionShiftBound n (((𝔐 j).A0 : ℝ) ^ (h + 1))) :
    (𝔐 j).Xi / 2 * max (1 / gs w s) (1 / gs w s') <
      |(𝔐 j).slope (a j) * x + (𝔐 j).offset (a j) - ((𝔐 j).slope (a' j) * x + (𝔐 j).offset (a' j)) +
        progressionShift n (xiv ϑ h)| := by
  obtain ⟨F, hF, rfl⟩ := mem_image.1 ha
  obtain ⟨F', hF', rfl⟩ := mem_image.1 ha'
  obtain ⟨g1, g2⟩ := mem_filter.1 (mem_filter.1 hF).1
  obtain ⟨g1', g2'⟩ := mem_filter.1 (mem_filter.1 hF').1
  obtain ⟨g3, g4, _⟩ := mem_filter.1 g1
  obtain ⟨g3', g4', _⟩ := mem_filter.1 g1'
  obtain ⟨τ, _, rfl⟩ := mem_image.1 g3
  obtain ⟨τ', _, rfl⟩ := mem_image.1 g3'
  obtain ⟨m, _, m2, m3, m4, m5, m6⟩ := suc_data (𝔐 j) (g4 j)
  obtain ⟨m', _, m2', m3', m4', m5', m6'⟩ := suc_data (𝔐 j) (g4' j)
  have t1 : tyF (𝔐 j) Jm δ i h x (((𝔐 j).sy x).F i h (τ j)) = ty j := congrFun g2 j
  have t2 : tyF (𝔐 j) Jm δ i' h x (((𝔐 j).sy x).F i' h (τ' j)) = ty j := congrFun g2' j
  rw [t1] at m5 m6
  rw [t2] at m5' m6'
  exact sep_path' (K := Kc (𝔐 j) Jm δ x) hd hϑ hs hs' m2 m2' m3 m3' m4 m4' m5 m5' hslow m6 m6' hne n hn

/-! ### All scales of a path -/

/-- **The label tuples along the path of `x`**, four core roles: `blk s` is the block of the actual cell of depth `s`, and only
the depths with `ac s`, those of the retained cells of the group, carry label tuples. -/
def lblP (𝔐 : Fin 4 → MData Sc d' Prim l w) (Jm : ℕ) (δ : ℝ) (blk : ℕ → ℕ) (ac : ℕ → Prop) (S : Finset ℕ) (x : ℝ) (ξ : Fin d → ℝ) (B U τ : ℝ)
    (σ : ℕ → (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ) (h : ℕ) (ty : Fin 4 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) : Lbl d' where
  core := univ
  f := fun j a => (𝔐 j).slope a * x + (𝔐 j).offset a
  scl := S
  Tp := fun s => (lblT 𝔐 Jm δ (blk s) x ξ (gs w s) B U τ (σ s) h ty e b).filter fun _ => ac s
  bS := fun _ => 0

/-- **The label tuples of (33) satisfy the hypotheses of Proposition 9.2**, four core roles.  The nonexceptional alternative (23)
is used in the form of the definition of `exc`; the other conditions are the choices of parameters of Section 8.3. -/
theorem lblP_ok {blk : ℕ → ℕ} {ac : ℕ → Prop} {S : Finset ℕ} {ϑ : Fin d → ℝ} {σ : ℕ → (Fin 4 → Finset (Fin d')) → Fin 4 → ℝ} {h' A₀ Hh : ℕ}
    {ty : Fin 4 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} {Ξ T Qb : ℝ} (hw : 0 < w) (hU : 1 ≤ U) (hB1 : 1 ≤ B) (hQb : 0 ≤ Qb)
    -- the common data of the four roles
    (hΞ : ∀ j, (𝔐 j).Xi = Ξ) (hA : ∀ j, (𝔐 j).A0 = A₀) (hd : ∀ j, ∃ hd : (𝔐 j).dim = d, ∀ k, ϑ (Fin.cast hd k) = (𝔐 j).theta k)
    (hlow : ∀ s ∈ S, ac s → Sc.vb (blk s) ≤ s) (hhi : ∀ s ∈ S, ac s → s ≤ Sc.tb (blk s))
    (hslow : ∀ j, ∀ s ∈ S, ac s → ∀ m ∈ ((𝔐 j).sy x).list (blk s), |(𝔐 j).slope m| * gs w (Sc.vb (blk s)) ^ 2 ≤ (𝔐 j).Xi / 4)
    -- nonexceptional primaries, equation (23)
    (hex : ∀ s ∈ S, ac s → ∀ q, ¬ (𝔐 0).exc (blk s) q → ∃ (κ : ℕ) (θv : Fin κ → ℝ), Tiny.sepC (Fin κ ⊕ Fin d) Hh ≤ T ∧
      Tiny.Gap Hh T (gs w (Sc.vb (blk s))) (gs w (Sc.tb (blk s))) (Sum.elim θv ϑ))
    -- the parameters
    (hT : 0 < T) (hH : 6 ^ h' * 36 ≤ Hh) (hBH : B ≤ Hh) (hQH : Qb ≤ Hh) (hμT : 1000 < muB b * T)
    (hνT : 1000 * (4 * nuB b) < T) (hlag : h' + 2 ≤ h) (hQE : 6 ^ (h - (h' + 2)) * Qb ≤ (A₀ : ℝ) ^ (h + 1)) :
    (lblP 𝔐 Jm δ blk ac S x (xiv ϑ h') B U τ σ h ty e b).Ok w ϑ h h' Ξ ((A₀ : ℝ) ^ (h + 1)) (muB b) (nuB b) B Qb := by
  have hval : ∀ (a : Fin 4 → Fin d') (j : Fin 4), (lblP 𝔐 Jm δ blk ac S x (xiv ϑ h') B U τ σ h ty e b).val a j =
      (𝔐 j).slope (a j) * x + (𝔐 j).offset (a j) := fun a j =>
    val_core (𝓛 := lblP 𝔐 Jm δ blk ac S x (xiv ϑ h') B U τ σ h ty e b) (mem_univ j) a
  have hno : ∀ q : Fin 4, (lblP 𝔐 Jm δ blk ac S x (xiv ϑ h') B U τ σ h ty e b).core ≠ univ.erase q := by
    intro q h1
    have h2 : q ∈ (univ : Finset (Fin 4)).erase q := by
      rw [← h1]
      exact mem_univ q
    exact notMem_erase q univ h2
  refine
    { cores := Or.inl rfl
      w0 := hw
      Ξ0 := by
        rw [← hΞ 0]
        exact (𝔐 0).Xi_pos
      E0 := pow_nonneg (Nat.cast_nonneg _) _
      μ0 := muB_pos b
      μ1 := muB_le b
      ν1 := one_le_nuB b
      B1 := hB1
      lag := hlag
      QE := hQE
      side := fun q hq => absurd (mem_univ q) hq
      h25 := ?_
      four := ?_
      three := fun q hq => absurd hq (hno q)
      gap := ?_
      b0 := fun _ _ => le_refl 0
      inc := fun q hq => absurd hq (hno q) }
  · intro j _ s hs t ht a ha a' ha' hne n hn
    obtain ⟨hdj, hϑj⟩ := hd j
    obtain ⟨ha, hcs⟩ := mem_filter.1 ha
    obtain ⟨ha', hct⟩ := mem_filter.1 ha'
    have h1 := lblT_sep (hhi s hs hcs) (hhi t ht hct) ha ha' j hdj hϑj (fun k hk m hm => by
      rcases hk with h2 | h2
      · rw [h2] at hm ⊢
        exact hslow j s hs hcs m hm
      · rw [h2] at hm ⊢
        exact hslow j t ht hct m hm) hne n (by
      rw [hA j]
      exact hn)
    rw [hΞ j] at h1
    exact h1
  · intro _ s _ a ha
    exact lblT_four hU (mem_filter.1 ha).1 (hval a)
  · -- a tested tuple supplies a nonexceptional primary
    intro s hs hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨ha, hcs⟩ := mem_filter.1 ha
    obtain ⟨F, hF, _⟩ := mem_image.1 ha
    obtain ⟨g3, g4, _⟩ := mem_filter.1 (mem_filter.1 (mem_filter.1 hF).1).1
    obtain ⟨τ, _, rfl⟩ := mem_image.1 g3
    obtain ⟨m, _, m2, m3, _⟩ := suc_data (𝔐 0) (g4 0)
    obtain ⟨q, hq⟩ := good_prim m2 m3
    obtain ⟨κ, θv, hTs, hgap⟩ := hex s hs hcs q hq
    have h1 := (gap_prim (gs_pos hw _) (gs_anti hw (Sc.vbtb (blk s))) hTs hT hgap hH hBH hQH).2 (gs w s) (muB b) (4 * nuB b)
      (gs_anti hw (hhi s hs hcs)) (gs_anti hw (hlow s hs hcs)) hμT hνT
    exact h1

end

end TrilinearHilbert.Manuscript.Core

/-!
# The average over the fresh offset, three core roles (pp. 78, 80-81)

* `Gau.fr` — the gauge with the offset of the role `l` replaced by the fresh offset; `at_ok`, `at_arg`: the core roles do not
  change;
* `sdA` — the side argument `S' = ζ^ρ e(-c p_ρ) S` on the normalized cell as a function of the offset, with joint
  measurability; `sdA_sideF`, `sdA_le`;
* `bL` — the shell sizes `b_Λ` of (32), `b_Λ² = E_ρ ∑_{window} |Ŝ'(k')|²`; `shE` — their sum with the weights `Λ^{-A-1}`;
* **`shS_avg`** — the average of the shells for a fixed offset (Cauchy-Schwarz);
* **`avg_test3`** — equation (32): the frequency test of the selected arguments of three core roles with the physical side
  argument.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Chart (ep ep_norm qf)
open scoped Classical

noncomputable section

variable {d d' : ℕ}

/-! ### The fresh offset -/

/-- The gauge with a new offset in the role `l`. -/
def Gau.fr (𝒢 : Gau d) (l : Fin 4) (ρ : Fin d → ℝ) : Gau d where
  z := 𝒢.z
  ϑ := 𝒢.ϑ
  Q0 := 𝒢.Q0
  δ := 𝒢.δ
  c := 𝒢.c
  ρ := Function.update 𝒢.ρ l ρ

variable {𝒢 : Gau d} {l : Fin 4} {ρ : Fin d → ℝ}

theorem at_ok {X : ℝ} (HG : 𝒢.Ok X) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) : (Gau.fr 𝒢 l ρ).Ok X where
  mom := HG.mom
  δ0 := HG.δ0
  δ1 := HG.δ1
  ρ01 := by
    intro j i
    show 0 ≤ Function.update 𝒢.ρ l ρ j i ∧ Function.update 𝒢.ρ l ρ j i ≤ 1
    by_cases h : j = l
    · rw [h, Function.update_self]
      exact hρ i
    · rw [Function.update_of_ne h]
      exact HG.ρ01 j i
  hϑ := HG.hϑ
  Q1 := HG.Q1
  X0 := HG.X0
  C1 := HG.C1
  C2 := HG.C2

theorem at_ζ {j : Fin 4} (h : j ≠ l) : (Gau.fr 𝒢 l ρ).ζ j = 𝒢.ζ j := by
  funext y
  show zt 𝒢.δ (Function.update 𝒢.ρ l ρ j) (fun i => 𝒢.z.θ i * y) = zt 𝒢.δ (𝒢.ρ j) fun i => 𝒢.z.θ i * y
  rw [Function.update_of_ne h]

theorem at_χ {j : Fin 4} (h : j ≠ l) : (Gau.fr 𝒢 l ρ).χ j = 𝒢.χ j := by
  funext y
  show (𝒢.c j : ℝ) * gaugeP 𝒢.z (Function.update 𝒢.ρ l ρ j) y = (𝒢.c j : ℝ) * gaugeP 𝒢.z (𝒢.ρ j) y
  rw [Function.update_of_ne h]

theorem at_ζl (y : ℝ) : (Gau.fr 𝒢 l ρ).ζ l y = zt 𝒢.δ ρ fun i => 𝒢.z.θ i * y := by
  show zt 𝒢.δ (Function.update 𝒢.ρ l ρ l) (fun i => 𝒢.z.θ i * y) = zt 𝒢.δ ρ fun i => 𝒢.z.θ i * y
  rw [Function.update_self]

/-- **The core arguments do not depend on the fresh offset.** -/
theorem at_arg {𝒮 : Sel d d'} {j : Fin 4} (h : j ≠ l) (y : ℝ) : 𝒮.arg (Gau.fr 𝒢 l ρ) j y = 𝒮.arg 𝒢 j y := by
  unfold Sel.arg
  rw [at_ζ h, at_χ h]

/-- The conditions on a selection do not involve the offsets. -/
theorem at_sel {𝒮 : Sel d d'} {r e' E₀ : ℝ} (HS : 𝒮.Ok 𝒢 r e' E₀) : 𝒮.Ok (Gau.fr 𝒢 l ρ) r e' E₀ :=
  ⟨HS.r0, HS.e0, HS.wit, HS.bd⟩

/-- Almost every offset lies in the unit cube. -/
theorem ofs_cube (d : ℕ) : ∀ᵐ ρ ∂(ofs d), ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ s ∧ s ≤ 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have h2 : Filter.Tendsto (Function.eval i) (ae (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)))
      (ae ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) :=
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
  exact h2.eventually h1

/-! ### The side argument -/

/-- **The normalized side argument for the offset `ρ`.** -/
def sdA (𝒢 : Gau d) (l : Fin 4) (x r : ℝ) (Sd : ℝ → ℂ) (ρ : Fin d → ℝ) (u : ℝ) : ℂ := (Gau.fr 𝒢 l ρ).S' l Sd (x + r * u)

theorem sdA_eq (x r : ℝ) (Sd : ℝ → ℂ) (u : ℝ) : sdA 𝒢 l x r Sd ρ u =
    ((zt 𝒢.δ ρ (fun i => 𝒢.z.θ i * (x + r * u)) : ℝ) : ℂ) * ep (-((𝒢.c l : ℝ) * gaugeP 𝒢.z ρ (x + r * u))) *
      Sd (x + r * u) := by
  have h1 : (Gau.fr 𝒢 l ρ).χ l (x + r * u) = (𝒢.c l : ℝ) * gaugeP 𝒢.z ρ (x + r * u) := by
    show (𝒢.c l : ℝ) * gaugeP 𝒢.z (Function.update 𝒢.ρ l ρ l) (x + r * u) = _
    rw [Function.update_self]
  unfold sdA Gau.S'
  rw [at_ζl, h1]

theorem sdA_le (x r : ℝ) (Sd : ℝ → ℂ) (u : ℝ) : ‖sdA 𝒢 l x r Sd ρ u‖ ≤ ‖Sd (x + r * u)‖ := by
  rw [sdA_eq, norm_mul, norm_mul, ep_norm, mul_one, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (zt_abs _ _)

/-- Joint measurability in the offset and the position. -/
theorem sdA_meas (x r : ℝ) {Sd : ℝ → ℂ} (hSd : Measurable Sd) :
    Measurable fun q : (Fin d → ℝ) × ℝ => sdA 𝒢 l x r Sd q.1 q.2 := by
  have hy : Measurable fun q : (Fin d → ℝ) × ℝ => x + r * q.2 := measurable_const.add (measurable_const.mul measurable_snd)
  have hζ : Measurable fun q : (Fin d → ℝ) × ℝ => ((zt 𝒢.δ q.1 (fun i => 𝒢.z.θ i * (x + r * q.2)) : ℝ) : ℂ) :=
    zt_meas (δ := 𝒢.δ) (Y := fun u : ℝ => fun i => 𝒢.z.θ i * (x + r * u)) fun i =>
      measurable_const.mul (measurable_const.add (measurable_const.mul measurable_id))
  have hd : ∀ i, Measurable fun q : (Fin d → ℝ) × ℝ => gaugeD 𝒢.z q.1 (x + r * q.2) i := by
    intro i
    have h1 : Measurable fun q : (Fin d → ℝ) × ℝ => q.1 i := (measurable_pi_apply i).comp measurable_fst
    exact h1.add (measurable_fract.comp ((measurable_const.mul hy).sub h1))
  have hp : Measurable fun q : (Fin d → ℝ) × ℝ => gaugeP 𝒢.z q.1 (x + r * q.2) := by
    unfold gaugeP qf
    refine (measurable_const.mul (hy.pow_const 2)).add ?_
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.mul hy).mul (measurable_const.mul (hd j))
  have h2 : Measurable fun q : (Fin d → ℝ) × ℝ => ep (-((𝒢.c l : ℝ) * gaugeP 𝒢.z q.1 (x + r * q.2))) :=
    Weyl.ep_continuous.measurable.comp (measurable_const.mul hp).neg
  have h3 := (hζ.mul h2).mul (hSd.comp hy)
  rw [show (fun q : (Fin d → ℝ) × ℝ => sdA 𝒢 l x r Sd q.1 q.2) = _ from funext fun q => sdA_eq x r Sd q.2]
  exact h3

theorem sdA_sideF {x r θ : ℝ} {Sd : ℝ → ℂ} (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) (ρ : Fin d → ℝ) :
    SideF (sdA 𝒢 l x r Sd ρ) θ where
  lo := hσ.lo
  hi := hσ.hi
  van := by
    intro y hy
    have h1 : Sd (x + r * y) = 0 := hσ.van y hy
    rw [sdA_eq, h1, mul_zero]
  mem := by
    have hm : Measurable fun u => sdA 𝒢 l x r Sd ρ u := by
      have b := (sdA_meas (𝒢 := 𝒢) (l := l) x r hSd).comp (measurable_const.prodMk measurable_id : Measurable fun u : ℝ => (ρ, u))
      exact b
    exact hσ.mem.of_le hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => sdA_le x r Sd u)

/-! ### The shells -/

/-- Measurability of a series of functions. -/
theorem tsum_meas {Ω : Type*} [MeasurableSpace Ω] {f : ℤ → Ω → ℝ} (hf : ∀ m, Measurable (f m))
    (hs : ∀ ω, Summable fun m => f m ω) : Measurable fun ω => ∑' m, f m ω := by
  refine measurable_of_tendsto_metrizable' (f := fun (s : Finset ℤ) ω => ∑ m ∈ s, f m ω) Filter.atTop
    (fun s => Finset.measurable_fun_sum s fun m _ => hf m) (tendsto_pi_nhds.2 fun ω => ?_)
  exact (hs ω).hasSum

/-- The normalized `L²` size of the side argument, `4 ‖S‖_{2,I}`. -/
def sT0 (x r : ℝ) (Sd : ℝ → ℂ) : ℝ := 4 * Real.sqrt (∫ u, ‖Sd (x + r * u)‖ ^ 2)

theorem sT0_nonneg (x r : ℝ) (Sd : ℝ → ℂ) : 0 ≤ sT0 x r Sd := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- **The shell size `b_Λ`** of (32). -/
def bL (𝒢 : Gau d) (l : Fin 4) (x r : ℝ) (Sd : ℝ → ℂ) (ξ : Fin d → ℝ) (Q B Λ : ℝ) : ℝ :=
  Real.sqrt (∫ ρ, wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ)) ∂(ofs d))

/-- The sum over the shells after averaging. -/
def shE (𝒢 : Gau d) (l : Fin 4) (x r : ℝ) (Sd : ℝ → ℂ) (ξ : Fin d → ℝ) (Q B : ℝ) (A I : ℕ) : ℝ :=
  ∑ i ∈ range I, ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * bL 𝒢 l x r Sd ξ Q B (2 ^ i) + 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd

theorem bL_nonneg {x r : ℝ} {Sd : ℝ → ℂ} {ξ : Fin d → ℝ} {Q B Λ : ℝ} : 0 ≤ bL 𝒢 l x r Sd ξ Q B Λ := Real.sqrt_nonneg _

theorem shE_nonneg {x r : ℝ} {Sd : ℝ → ℂ} {ξ : Fin d → ℝ} {Q B : ℝ} {A I : ℕ} : 0 ≤ shE 𝒢 l x r Sd ξ Q B A I :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity) bL_nonneg) (mul_nonneg (by positivity) (sT0_nonneg _ _ _))

section Shells

variable {x r θ : ℝ} {Sd : ℝ → ℂ}

/-- The coefficients are measurable in the offset. -/
theorem cS16_meas (hSd : Measurable Sd) (m : ℤ) : Measurable fun ρ : Fin d → ℝ => cS16 (sdA 𝒢 l x r Sd ρ) m := by
  have h1 : Measurable fun q : (Fin d → ℝ) × ℝ => sdA 𝒢 l x r Sd q.1 q.2 * ep (-((m : ℝ) / 16) * q.2) :=
    (sdA_meas x r hSd).mul (Weyl.ep_continuous.measurable.comp (measurable_const.mul measurable_snd))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-- The square mass for a fixed offset. -/
theorem mass_le (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) (ρ : Fin d → ℝ) :
    ∑' m, ‖cS16 (sdA 𝒢 l x r Sd ρ) m‖ ^ 2 ≤ 16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2 := by
  have h1 := sdA_sideF (𝒢 := 𝒢) (l := l) hSd hσ ρ
  rw [(side_parseval h1).tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine integral_mono (h1.mem.integrable_norm_pow two_ne_zero) (hσ.mem.integrable_norm_pow two_ne_zero) fun u => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (sdA_le x r Sd u) 2

theorem sT_le (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) (ρ : Fin d → ℝ) :
    sT (sdA 𝒢 l x r Sd ρ) ≤ sT0 x r Sd := by
  unfold sT sT0
  refine (Real.sqrt_le_sqrt (mass_le hSd hσ ρ)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
  congr 1
  have h1 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h1]
  exact Real.sqrt_sq (by norm_num)

variable {ξ : Fin d → ℝ} {Q B Λ : ℝ}

theorem wm_meas (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    Measurable fun ρ => wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ)) := by
  unfold wmass
  refine tsum_meas (fun m => ?_) fun ρ => wmass_sum (side_parseval (sdA_sideF (𝒢 := 𝒢) (l := l) hSd hσ ρ)).summable
  by_cases h : win ξ r Q B Λ m
  · have e : (fun ρ : Fin d → ℝ => if win ξ r Q B Λ m then ‖cS16 (sdA 𝒢 l x r Sd ρ) m‖ ^ 2 else 0) =
        fun ρ => ‖cS16 (sdA 𝒢 l x r Sd ρ) m‖ ^ 2 := funext fun ρ => if_pos h
    rw [e]
    exact (cS16_meas hSd m).norm.pow_const 2
  · have e : (fun ρ : Fin d → ℝ => if win ξ r Q B Λ m then ‖cS16 (sdA 𝒢 l x r Sd ρ) m‖ ^ 2 else 0) = fun _ => 0 :=
      funext fun ρ => if_neg h
    rw [e]
    exact measurable_const

theorem wm_nonneg (c : ℤ → ℂ) : 0 ≤ wmass ξ r Q B Λ c := tsum_nonneg fun m => by
  split_ifs
  · exact sq_nonneg _
  · exact le_refl _

theorem wm_bd (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) (ρ : Fin d → ℝ) :
    wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ)) ≤ 16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2 :=
  (wmass_le (side_parseval (sdA_sideF (𝒢 := 𝒢) (l := l) hSd hσ ρ)).summable).trans (mass_le hSd hσ ρ)

theorem wm_int (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    Integrable (fun ρ => wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ))) (ofs d) := by
  refine Integrable.of_bound (wm_meas hSd hσ).aestronglyMeasurable (16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2)
    (Filter.Eventually.of_forall fun ρ => ?_)
  rw [Real.norm_of_nonneg (wm_nonneg _)]
  exact wm_bd hSd hσ ρ

/-- One shell: Cauchy-Schwarz in the offset. -/
theorem shell_avg (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    Integrable (fun ρ => Real.sqrt (wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ)))) (ofs d) ∧
      ∫ ρ, Real.sqrt (wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ))) ∂(ofs d) ≤ bL 𝒢 l x r Sd ξ Q B Λ := by
  have hm : Measurable fun ρ => Real.sqrt (wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ))) := (wm_meas hSd hσ).sqrt
  have h1 : MemLp (fun ρ => Real.sqrt (wmass ξ r Q B Λ (cS16 (sdA 𝒢 l x r Sd ρ)))) 2 (ofs d) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt (16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2))
      (Filter.Eventually.of_forall fun ρ => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (wm_bd hSd hσ ρ)
  refine ⟨h1.integrable one_le_two, (avg_shell (ofs d) (fun _ => Real.sqrt_nonneg _) h1).trans (le_of_eq ?_)⟩
  unfold bL
  refine congrArg Real.sqrt (integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_))
  exact Real.sq_sqrt (wm_nonneg _)

theorem sT_meas (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    Measurable fun ρ => sT (sdA 𝒢 l x r Sd ρ) := by
  unfold sT
  exact (tsum_meas (fun m => (cS16_meas hSd m).norm.pow_const 2) fun ρ =>
    (side_parseval (sdA_sideF (𝒢 := 𝒢) (l := l) hSd hσ ρ)).summable).sqrt

/-- **The average of the shells.** -/
theorem shS_avg (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) (A I : ℕ) :
    Integrable (fun ρ => shS ξ r Q B A I (sdA 𝒢 l x r Sd ρ)) (ofs d) ∧
      ∫ ρ, shS ξ r Q B A I (sdA 𝒢 l x r Sd ρ) ∂(ofs d) ≤ shE 𝒢 l x r Sd ξ Q B A I := by
  have h1 := fun i : ℕ => shell_avg (𝒢 := 𝒢) (l := l) (ξ := ξ) (Q := Q) (B := B) (Λ := 2 ^ i) hSd hσ
  have h2 : Integrable (fun ρ => sT (sdA 𝒢 l x r Sd ρ)) (ofs d) := by
    refine Integrable.of_bound (sT_meas hSd hσ).aestronglyMeasurable (sT0 x r Sd) (Filter.Eventually.of_forall fun ρ => ?_)
    rw [Real.norm_of_nonneg sT_nonneg]
    exact sT_le hSd hσ ρ
  have h3 : ∫ ρ, sT (sdA 𝒢 l x r Sd ρ) ∂(ofs d) ≤ sT0 x r Sd := by
    refine (integral_mono h2 (integrable_const (sT0 x r Sd)) fun ρ => sT_le hSd hσ ρ).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  have h4 : ∀ i ∈ range I, Integrable (fun ρ => ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) *
      Real.sqrt (wmass ξ r Q B (2 ^ i) (cS16 (sdA 𝒢 l x r Sd ρ)))) (ofs d) := fun i _ => (h1 i).1.const_mul _
  have h5 : Integrable (fun ρ => ∑ i ∈ range I, ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) *
      Real.sqrt (wmass ξ r Q B (2 ^ i) (cS16 (sdA 𝒢 l x r Sd ρ)))) (ofs d) := integrable_finsetSum _ h4
  have h6 : Integrable (fun ρ => 2 * ((2 : ℝ) ^ I)⁻¹ * sT (sdA 𝒢 l x r Sd ρ)) (ofs d) := h2.const_mul _
  unfold shS shE
  refine ⟨h5.add h6, ?_⟩
  rw [integral_add h5 h6, integral_finsetSum _ h4, integral_const_mul]
  refine add_le_add (sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h1 i).2 (by positivity)

end Shells

/-! ### Equation (32) -/

/-- **The factor of the reference frequency** after averaging, three core roles. -/
def kapE (𝒢 : Gau d) (l : Fin 4) (x : ℝ) (Sd : ℝ → ℂ) (L₁ A I : ℕ) (D : ℝ) (ξ : Fin d → ℝ) (r Q T B U : ℝ) : ℝ :=
  if H : ∃ m₀, Ref3 ξ r T B U m₀ then
    10 * 2 ^ (A + 2) * X3 L₁ A D (r * (T + progressionShift H.choose ξ)) * shE 𝒢 l x r Sd ξ Q B A I
  else 0

theorem kapE_nonneg {x : ℝ} {Sd : ℝ → ℂ} {L₁ A I : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : Fin d → ℝ) (r Q T B U : ℝ) :
    0 ≤ kapE 𝒢 l x Sd L₁ A I D ξ r Q T B U := by
  unfold kapE
  split_ifs with H
  · exact mul_nonneg (mul_nonneg (by positivity) (X3_nonneg hD _)) shE_nonneg
  · exact le_refl 0

/-- The scalar errors of one test with a side role, relative to the absolute coefficient sums. -/
def erE (L₁ A : ℕ) (D ε U e Cf x r : ℝ) (Sd : ℝ → ℂ) : ℝ :=
  62 * D * e * (∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖) +
    (8 * Real.pi * D * ε * (∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖) +
      20 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁) * sT0 x r Sd) * Cf ^ 5

theorem erE_nonneg {L₁ A : ℕ} {D ε U e Cf x r : ℝ} {Sd : ℝ → ℂ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hU : 1 ≤ U) (he : 0 ≤ e)
    (hCf : 1 ≤ Cf) : 0 ≤ erE L₁ A D ε U e Cf x r Sd := by
  have hI : 0 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : (0 : ℝ) ≤ U ^ L₁ := pow_nonneg (by linarith) L₁
  have h3 : 0 ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ := div_nonneg (mul_nonneg (cK_nonneg hD) (by positivity)) h2
  unfold erE
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) he) hI)
    (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε) hI)
      (mul_nonneg (mul_nonneg (by positivity) h3) (sT0_nonneg _ _ _))) (pow_nonneg (by linarith) 5))

/-- **Equation (32)**: the frequency test of the selected arguments of three core roles with the physical side argument `Sd`.
The fresh cutoff is inserted and divided by its mean, which is at least one half.  The amplitude bounds `a` of the core roles
do not depend on the offset. -/
theorem avg_test3 {𝒮 : Sel d d'} {X e e' N₀ Cf E₀ B ε U D θ r : ℝ} {L₁ A : ℕ} (HG : 𝒢.Ok X)
    (hδd : 8 * 𝒢.δ * d ≤ 1) (hδ4 : 𝒢.δ ≤ 1 / 4) {𝒻 : (Fin d → ℝ) → Fou d}
    (HF : ∀ ρ, (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → (𝒻 ρ).Ok (Gau.fr 𝒢 l ρ) e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (he : 0 ≤ e)
    (hee : e + e' ≤ 1) (hco : 𝒮.co = univ.erase l) (hγ : 𝒮.γ l = 0) (hCf : 1 ≤ Cf) (hN₀ : 0 ≤ N₀) (hE₀ : 0 ≤ E₀)
    (hB : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀) ≤ B) {w : ℝ → ℝ → ℂ} (H : Freq.Ker (L₁ + (A + 2)) D (nW 𝒮.x r w))
    (hS : Supp4 (nW 𝒮.x r w)) (hε : 0 ≤ ε) (hU : 1 ≤ U) {k : ℕ} {pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)}
    (hG : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) r (B + B) ε (2 * U)) {z : Fin 4 → ℝ → ℂ} {Sd : ℝ → ℂ}
    (hz : ∀ j, j ≠ l → ∀ y, z j y = 𝒮.arg 𝒢 j y) (hzl : ∀ y, z l y = Sd y) (hSd : Measurable Sd)
    (hσ : SideF (fun u => Sd (𝒮.x + r * u)) θ)
    (hint : Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, z j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume)) {a : Fin 4 → ℝ}
    (ha : ∀ ρ, (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → ∀ j, j ≠ l → (𝒮.pol (Gau.fr 𝒢 l ρ) (𝒻 ρ) l).amp pr j ≤ a j) (I : ℕ) :
    ‖fourLinearLocalForm r w z‖ ≤
      4 * kapE 𝒢 l 𝒮.x Sd L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U * ∏ j ∈ univ.erase l, a j +
        2 * erE L₁ A D ε U (e + e') Cf 𝒮.x r Sd * ∏ j, 𝒮.A j := by
  have hD := H.weak.D0
  have he' := HS.e0
  have hAn : 0 ≤ ∏ j, 𝒮.A j := prod_nonneg fun j _ => 𝒮.A_nonneg j
  -- the factor in front of the shells
  obtain ⟨c0, hc0, hc0E, hc03⟩ : ∃ c0 : ℝ, 0 ≤ c0 ∧
      kapE 𝒢 l 𝒮.x Sd L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U = c0 * shE 𝒢 l 𝒮.x r Sd (xiv 𝒢.ϑ 𝒮.hh) 𝒮.Q B A I ∧
        ∀ σ : ℝ → ℂ, kap3 L₁ A I D (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) B U σ = c0 * shS (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q B A I σ := by
    by_cases Hr : ∃ m₀, Ref3 (xiv 𝒢.ϑ 𝒮.hh) r (𝒮.T l) B U m₀
    · exact ⟨10 * 2 ^ (A + 2) * X3 L₁ A D (r * (𝒮.T l + progressionShift Hr.choose (xiv 𝒢.ϑ 𝒮.hh))),
        mul_nonneg (by positivity) (X3_nonneg hD _), dif_pos Hr, fun σ => dif_pos Hr⟩
    · refine ⟨0, le_refl 0, ?_, fun σ => ?_⟩
      · rw [zero_mul]
        exact dif_neg Hr
      · rw [zero_mul]
        exact dif_neg Hr
  obtain ⟨Pa, hPa⟩ : ∃ Pa, Pa = ∏ j ∈ univ.erase l, a j := ⟨_, rfl⟩
  -- the forms with the fresh cutoff
  obtain ⟨f, hf⟩ : ∃ f : (Fin d → ℝ) → ℂ, ∀ ρ, f ρ = fourLinearLocalForm r w (Function.update z l fun y =>
      ((zt 𝒢.δ ρ (fun i => 𝒢.z.θ i * y) : ℝ) : ℂ) * z l y) := ⟨_, fun _ => rfl⟩
  have hmean : ∫ ρ, f ρ ∂(ofs d) = ((ctM 𝒢.δ ^ d : ℝ) : ℂ) * fourLinearLocalForm r w z := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hf)]
    exact fresh_form HG.δ0 HG.δ1 𝒢.z.θ l hint
  -- the bound for one offset
  obtain ⟨g, hgd⟩ : ∃ g : (Fin d → ℝ) → ℝ, ∀ ρ, g ρ = 2 * c0 * Pa * shS (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q B A I (sdA 𝒢 l 𝒮.x r Sd ρ) +
      erE L₁ A D ε U (e + e') Cf 𝒮.x r Sd * ∏ j, 𝒮.A j := ⟨_, fun _ => rfl⟩
  have hfg : ∀ᵐ ρ ∂(ofs d), ‖f ρ‖ ≤ g ρ := by
    filter_upwards [ofs_cube d] with ρ hρ
    have h1 := sel_test3 (l := l) (at_ok HG hρ) (HF ρ hρ) (at_sel HS) hee hco hγ hCf hN₀ hE₀ hB H hS hε hU hG
      (z := Function.update z l fun y => ((zt 𝒢.δ ρ (fun i => 𝒢.z.θ i * y) : ℝ) : ℂ) * z l y) (Sd := Sd) (fun j hj y => by
        rw [Function.update_of_ne hj, hz j hj, at_arg hj]) (fun y => by
        have q : Function.update z l (fun y => ((zt 𝒢.δ ρ (fun i => 𝒢.z.θ i * y) : ℝ) : ℂ) * z l y) l y =
            ((zt 𝒢.δ ρ (fun i => 𝒢.z.θ i * y) : ℝ) : ℂ) * z l y := congrFun (Function.update_self l _ z) y
        rw [q, at_ζl, hzl]) (sdA_sideF hSd hσ ρ) I
    have e1 : 𝒮.sd (Gau.fr 𝒢 l ρ) r l Sd = sdA 𝒢 l 𝒮.x r Sd ρ := rfl
    have e2 : (Gau.fr 𝒢 l ρ).ϑ = 𝒢.ϑ := rfl
    rw [e1, e2, hc03] at h1
    rw [hf, hgd]
    refine h1.trans (add_le_add ?_ ?_)
    · -- the main part
      have h2 : ∏ j ∈ univ.erase l, (𝒮.pol (Gau.fr 𝒢 l ρ) (𝒻 ρ) l).amp pr j ≤ Pa := by
        rw [hPa]
        exact prod_le_prod₀ (fun j _ => l2c_nonneg) fun j hj => ha ρ hρ j (ne_of_mem_erase hj)
      have h3 : 0 ≤ c0 * shS (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q B A I (sdA 𝒢 l 𝒮.x r Sd ρ) := mul_nonneg hc0 shS_nonneg
      calc _ ≤ 2 * (c0 * shS (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q B A I (sdA 𝒢 l 𝒮.x r Sd ρ)) * Pa :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two h3)
        _ = _ := by ring
    · -- the errors
      refine mul_le_mul_of_nonneg_right ?_ hAn
      have h4 : ∫ u in Set.Icc (-1 : ℝ) 1, ‖sdA 𝒢 l 𝒮.x r Sd ρ u‖ ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (𝒮.x + r * u)‖ :=
        integral_mono (sdA_sideF hSd hσ ρ).int.norm.integrableOn hσ.int.norm.integrableOn fun u => sdA_le _ _ _ _
      have h5 := sT_le (𝒢 := 𝒢) (l := l) hSd hσ ρ
      have h6 : 0 ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ :=
        div_nonneg (mul_nonneg (cK_nonneg hD) (by positivity)) (pow_nonneg (by linarith) L₁)
      unfold errS erE
      refine add_le_add (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (by norm_num) hD) (by linarith)))
        (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h4 ?_)
          (mul_le_mul_of_nonneg_left h5 (mul_nonneg (by positivity) h6))) (pow_nonneg (by linarith) 5))
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε
  -- the average
  obtain ⟨hsi, hsa⟩ := shS_avg (𝒢 := 𝒢) (l := l) (ξ := xiv 𝒢.ϑ 𝒮.hh) (Q := 𝒮.Q) (B := B) hSd hσ A I
  have hgi : Integrable g (ofs d) := by
    rw [funext hgd]
    exact (hsi.const_mul _).add (integrable_const _)
  have hP0 : 0 ≤ Pa := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin d → ℝ, ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1 := ⟨fun _ => 0, fun _ => ⟨le_refl 0, zero_le_one⟩⟩
    rw [hPa]
    exact prod_nonneg fun j hj => l2c_nonneg.trans (ha ρ hρ j (ne_of_mem_erase hj))
  have hgb : ∫ ρ, g ρ ∂(ofs d) ≤ 2 * c0 * Pa * shE 𝒢 l 𝒮.x r Sd (xiv 𝒢.ϑ 𝒮.hh) 𝒮.Q B A I +
      erE L₁ A D ε U (e + e') Cf 𝒮.x r Sd * ∏ j, 𝒮.A j := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hgd), integral_add (hsi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hsa (mul_nonneg (mul_nonneg zero_le_two hc0) hP0)) (le_refl _)
  have h7 := norm_integral_le_of_norm_le hgi hfg
  rw [hmean, norm_mul, Complex.norm_real] at h7
  have h8 := ctM_half HG.δ0 hδd hδ4
  have h9 : ‖ctM 𝒢.δ ^ d‖ = ctM 𝒢.δ ^ d := Real.norm_of_nonneg (by linarith)
  rw [h9] at h7
  have h10 : 1 / 2 * ‖fourLinearLocalForm r w z‖ ≤ ctM 𝒢.δ ^ d * ‖fourLinearLocalForm r w z‖ :=
    mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
  have h11 := h10.trans (h7.trans hgb)
  rw [hc0E, ← hPa]
  linarith

end

end TrilinearHilbert.Manuscript.Core

/-!
# Equation (33) with three core roles (pp. 78-81)

The omitted role is `o`; the core roles are `o.succAbove k`, `k : Fin 3`.

* `ins` — a family over four roles from the value at `o` and a family over three roles; `prod_ins`, `prod_erase3`;
* `atom_int3` — absolute convergence with a side argument in `L²`; `form_multi3`, `form_const3` — multilinearity;
* `Core3` — the mode data of the three core roles;
* `kE` — the factor of a component triple: that of its reference frequency, with the averaged shells `b_Λ`;
* **`core33_three`** — the common-height expansion with three core roles and the physical side argument.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Chart (ep ep_norm)
open scoped Classical

noncomputable section

/-! ### Families over four roles -/

/-- The family with the value `z` in the role `o` and the values `f` in the other roles. -/
def ins {T : Type*} (o : Fin 4) (z : T) (f : Fin 3 → T) : Fin 4 → T := Fin.insertNth (α := fun _ => T) o z f

theorem ins_o {T : Type*} (o : Fin 4) (z : T) (f : Fin 3 → T) : ins o z f o = z :=
  Fin.insertNth_apply_same (α := fun _ => T) o z f

theorem ins_s {T : Type*} (o : Fin 4) (z : T) (f : Fin 3 → T) (k : Fin 3) : ins o z f (o.succAbove k) = f k :=
  Fin.insertNth_apply_succAbove (α := fun _ => T) o z f k

theorem role_cases (o j : Fin 4) : j = o ∨ ∃ k : Fin 3, j = o.succAbove k := by
  by_cases h : j = o
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨k, hk.symm⟩

theorem role_ne {o j : Fin 4} (h : j ≠ o) : ∃ k : Fin 3, j = o.succAbove k := (role_cases o j).resolve_left h

theorem prod_ins {T : Type*} (o : Fin 4) (S : T → ℂ) (z : Fin 3 → T → ℂ) (c : Fin 4 → T) :
    ∏ j, ins o S z j (c j) = S (c o) * ∏ k : Fin 3, z k (c (o.succAbove k)) := by
  refine (Fin.prod_univ_succAbove (fun j => ins o S z j (c j)) o).trans ?_
  show ins o S z o (c o) * ∏ k : Fin 3, ins o S z (o.succAbove k) (c (o.succAbove k)) = _
  rw [ins_o]
  refine congrArg (fun y => S (c o) * y) (prod_congr rfl fun k _ => ?_)
  rw [ins_s]

/-- The product over the roles different from `o`. -/
theorem prod_erase3 (o : Fin 4) (a : Fin 4 → ℝ) : ∏ j ∈ univ.erase o, a j = ∏ k : Fin 3, a (o.succAbove k) := by
  have h : univ.erase o = univ.image o.succAbove := by
    ext j
    rw [mem_erase, mem_image]
    constructor
    · rintro ⟨h1, _⟩
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h1
      exact ⟨k, mem_univ k, hk⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨Fin.succAbove_ne o k, mem_univ _⟩
  rw [h, prod_image fun a _ b _ e => Fin.succAbove_right_injective e]

/-! ### Absolute convergence and multilinearity -/

/-- A side argument is integrable on the line. -/
theorem side_int {x r θ : ℝ} (hr : r ≠ 0) {Sd : ℝ → ℂ} (hσ : SideF (fun u => Sd (x + r * u)) θ) : Integrable Sd := by
  have h1 : Integrable fun y => Sd (x + y) := (integrable_comp_mul_left_iff (fun y => Sd (x + y)) hr).1 hσ.int
  refine (h1.comp_add_left (-x)).congr (Filter.Eventually.of_forall fun y => ?_)
  show Sd (x + (-x + y)) = Sd y
  rw [add_neg_cancel_left]

/-- **Absolute convergence of the local form** with an integrable side argument and bounded core arguments. -/
theorem atom_int3 {w : ℝ → ℝ → ℂ} (hw : Continuous fun p : ℝ × ℝ => w p.1 p.2) {R : ℝ}
    (hs : ∀ x t, w x t ≠ 0 → |x| ≤ R ∧ |t| ≤ R) (o : Fin 4) {Sd : ℝ → ℂ} (hSi : Integrable Sd) {g : Fin 3 → ℝ → ℂ}
    (hm : ∀ k, Measurable (g k)) {A : Fin 3 → ℝ} (hb : ∀ k y, ‖g k y‖ ≤ A k) :
    Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, ins o Sd g j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume) := by
  -- the kernel is bounded
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    hw.continuousOn
  have hwb : ∀ p : ℝ × ℝ, ‖w p.1 p.2‖ ≤ max C 0 := by
    intro p
    by_cases h0 : w p.1 p.2 = 0
    · rw [h0, norm_zero]
      exact le_max_right _ _
    · obtain ⟨h1, h2⟩ := hs _ _ h0
      exact (hC p (Set.mk_mem_prod (abs_le.1 h1) (abs_le.1 h2))).trans (le_max_left _ _)
  -- the side argument on a strip
  have hI : Integrable ((Set.Icc (-R) R).indicator fun _ => (1 : ℂ)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have h1 : Integrable (fun p : ℝ × ℝ => (Set.Icc (-R) R).indicator (fun _ => (1 : ℂ)) p.1 * Sd p.2)
      ((volume : Measure ℝ).prod volume) := hI.mul_prod hSi
  have h2 : Integrable (fun p : ℝ × ℝ => (Set.Icc (-R) R).indicator (fun _ => (1 : ℂ)) p.1 * Sd (p.2 + (o.val : ℝ) * p.1))
      ((volume : Measure ℝ).prod volume) := (shear_pres (o.val : ℝ)).integrable_comp_of_integrable h1
  have h3 : Integrable (fun p : ℝ × ℝ => (Set.Icc (-R) R).indicator (fun _ => (1 : ℂ)) p.2 * Sd (p.1 + (o.val : ℝ) * p.2))
      ((volume : Measure ℝ).prod volume) := h2.swap
  -- the bounded factors
  have hmz : Measurable fun p : ℝ × ℝ => ∏ k : Fin 3, g k (progressionCoordinate p.1 p.2 (o.succAbove k)) :=
    Finset.measurable_fun_prod _ fun k _ => (hm k).comp (measurable_fst.add (measurable_const.mul measurable_snd))
  have hA : ∀ k, 0 ≤ A k := fun k => (norm_nonneg _).trans (hb k 0)
  have h4 := h3.bdd_mul (c := max C 0 * ∏ k, A k) (hw.measurable.mul hmz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      show ‖w p.1 p.2 * ∏ k : Fin 3, g k (progressionCoordinate p.1 p.2 (o.succAbove k))‖ ≤ max C 0 * ∏ k, A k
      rw [norm_mul, norm_prod]
      exact mul_le_mul (hwb p) (prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => hb k _)
        (prod_nonneg fun k _ => norm_nonneg _) (le_max_right _ _))
  refine h4.congr (Filter.Eventually.of_forall fun p => ?_)
  show w p.1 p.2 * (∏ k : Fin 3, g k (progressionCoordinate p.1 p.2 (o.succAbove k))) *
    ((Set.Icc (-R) R).indicator (fun _ => (1 : ℂ)) p.2 * Sd (p.1 + (o.val : ℝ) * p.2)) =
      w p.1 p.2 * ∏ j, ins o Sd g j (progressionCoordinate p.1 p.2 j)
  have h5 : ∏ j, ins o Sd g j (progressionCoordinate p.1 p.2 j) = Sd (p.1 + (o.val : ℝ) * p.2) *
      ∏ k : Fin 3, g k (progressionCoordinate p.1 p.2 (o.succAbove k)) :=
    prod_ins o Sd g fun j => progressionCoordinate p.1 p.2 j
  rw [h5]
  by_cases h0 : w p.1 p.2 = 0
  · rw [h0, zero_mul, zero_mul, zero_mul]
  · have h6 : p.2 ∈ Set.Icc (-R) R := abs_le.1 (hs _ _ h0).2
    rw [Set.indicator_of_mem h6]
    ring

/-- **The expansion of the local form in triples of modes**, with a fixed side argument. -/
theorem form_multi3 {r : ℝ} {w : ℝ → ℝ → ℂ} {M : Type*} (o : Fin 4) (Sd : ℝ → ℂ) (Q : Fin 3 → Finset M)
    (f : Fin 3 → M → ℝ → ℂ) (hint : ∀ τ ∈ Fintype.piFinset Q, Integrable (fun p : ℝ × ℝ => w p.1 p.2 *
      ∏ j, ins o Sd (fun k => f k (τ k)) j (progressionCoordinate p.1 p.2 j)) ((volume : Measure ℝ).prod volume)) :
    fourLinearLocalForm r w (ins o Sd fun k y => ∑ m ∈ Q k, f k m y) =
      ∑ τ ∈ Fintype.piFinset Q, fourLinearLocalForm r w (ins o Sd fun k => f k (τ k)) := by
  have h1 : ∀ p : ℝ × ℝ, w p.1 p.2 * ∏ j, ins o Sd (fun k y => ∑ m ∈ Q k, f k m y) j (progressionCoordinate p.1 p.2 j) =
      ∑ τ ∈ Fintype.piFinset Q, w p.1 p.2 * ∏ j, ins o Sd (fun k => f k (τ k)) j (progressionCoordinate p.1 p.2 j) := by
    intro p
    have g1 : ∏ j, ins o Sd (fun k y => ∑ m ∈ Q k, f k m y) j (progressionCoordinate p.1 p.2 j) =
        Sd (progressionCoordinate p.1 p.2 o) *
          ∏ k : Fin 3, ∑ m ∈ Q k, f k m (progressionCoordinate p.1 p.2 (o.succAbove k)) :=
      prod_ins o Sd (fun k y => ∑ m ∈ Q k, f k m y) fun j => progressionCoordinate p.1 p.2 j
    rw [g1, prod_univ_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    have g2 : ∏ j, ins o Sd (fun k => f k (τ k)) j (progressionCoordinate p.1 p.2 j) =
        Sd (progressionCoordinate p.1 p.2 o) * ∏ k : Fin 3, f k (τ k) (progressionCoordinate p.1 p.2 (o.succAbove k)) :=
      prod_ins o Sd (fun k => f k (τ k)) fun j => progressionCoordinate p.1 p.2 j
    rw [g2]
  have h2 : Integrable (fun p : ℝ × ℝ => w p.1 p.2 *
      ∏ j, ins o Sd (fun k y => ∑ m ∈ Q k, f k m y) j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_finsetSum _ hint).congr (Filter.Eventually.of_forall fun p => (h1 p).symm)
  have h3 : fourLinearLocalForm r w (ins o Sd fun k y => ∑ m ∈ Q k, f k m y) = (r : ℂ)⁻¹ ^ 2 *
      ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, ins o Sd (fun k y => ∑ m ∈ Q k, f k m y) j (progressionCoordinate p.1 p.2 j)
        ∂((volume : Measure ℝ).prod volume) := by
    unfold fourLinearLocalForm
    rw [integral_prod _ h2]
  have h4 : ∀ τ ∈ Fintype.piFinset Q, fourLinearLocalForm r w (ins o Sd fun k => f k (τ k)) = (r : ℂ)⁻¹ ^ 2 *
      ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, ins o Sd (fun k => f k (τ k)) j (progressionCoordinate p.1 p.2 j)
        ∂((volume : Measure ℝ).prod volume) := by
    intro τ hτ
    unfold fourLinearLocalForm
    rw [integral_prod _ (hint τ hτ)]
  rw [h3, sum_congr rfl h4, ← mul_sum, integral_congr_ae (Filter.Eventually.of_forall h1), integral_finsetSum _ hint]

/-- A constant factor in every core argument. -/
theorem form_const3 {r : ℝ} {w : ℝ → ℝ → ℂ} (o : Fin 4) (Sd : ℝ → ℂ) (c : Fin 3 → ℂ) (z : Fin 3 → ℝ → ℂ) :
    fourLinearLocalForm r w (ins o Sd fun k y => c k * z k y) = (∏ k, c k) * fourLinearLocalForm r w (ins o Sd z) := by
  have h1 : (ins o Sd fun k y => c k * z k y) = fun j y => ins o 1 c j * ins o Sd z j y := by
    funext j y
    rcases role_cases o j with rfl | ⟨k, rfl⟩
    · rw [ins_o, ins_o, ins_o, one_mul]
    · rw [ins_s, ins_s, ins_s]
  have h2 : ∏ j, ins o 1 c j = ∏ k, c k := by
    refine (Fin.prod_univ_succAbove (ins o 1 c) o).trans ?_
    rw [ins_o, one_mul]
    exact prod_congr rfl fun k _ => ins_s o 1 c k
  rw [h1, form_const (ins o 1 c) (ins o Sd z), h2]

/-! ### Three core roles -/

section Three

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {d : ℕ}

/-- **The mode data of three core roles** of one group at a point `x`; the role `k` is the role `o.succAbove k` of the form. -/
structure Core3 [Nonempty (Fin d')] (𝔐 : Fin 3 → MData Sc d' Prim l w) (birth : Fin 3 → Fin d' → Set ℝ)
    (φ : Fin 3 → ℝ → Fin d' → ℂ) (α : Fin 3 → Fin d' → ℝ) (𝒢 : Gau d) (o : Fin 4) (nB N lag A₀ : ℕ) (W Dc δc Ξ : ℝ) (Jm : ℕ)
    (δ : ℝ) (i s : ℕ) (x : ℝ) : Prop where
  ana : ∀ k, MAna (𝔐 k) (birth k) (φ k) (α k) nB N W Dc δc
  sm : ∀ k, (2 * Dc / (𝔐 k).Xi + δc) * (N * (N * W)) ≤ 1
  dim : ∀ k, ∃ hd : (𝔐 k).dim = d, ∀ q, 𝒢.ϑ (Fin.cast hd q) = (𝔐 k).theta q
  lagE : ∀ k, (𝔐 k).lag = lag
  A0E : ∀ k, (𝔐 k).A0 = A₀
  XiE : ∀ k, (𝔐 k).Xi = Ξ
  iB : i < nB
  vs : Sc.vb i ≤ s
  st : s ≤ Sc.tb i
  xR : x ∈ Ro l w
  mφ : ∀ k m, Measurable fun y => φ k y m
  /-- the modes are the atoms of the common gauge -/
  at4 : ∀ k, ∀ m ∈ ((𝔐 k).sy x).list i, ∀ y,
    φ k y m = atom (𝒢.ζ (o.succAbove k)) (𝒢.χ (o.succAbove k)) ((𝔐 k).slope m) ((𝔐 k).offset m) y
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 16
  J2 : 2 ≤ Jm

/-- The second frequency of a triple of references, anchored at the omitted role. -/
def tS (o : Fin 4) (g : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, (((o.succAbove k).val : ℝ) - (o.val : ℝ)) * g k

variable [Nonempty (Fin d')] {𝔐 : Fin 3 → MData Sc d' Prim l w} {birth : Fin 3 → Fin d' → Set ℝ}
  {φ : Fin 3 → ℝ → Fin d' → ℂ} {α : Fin 3 → Fin d' → ℝ} {𝒢 : Gau d} {o : Fin 4} {nB N lag A₀ : ℕ} {W Dc δc Ξ : ℝ} {Jm : ℕ}
  {δ : ℝ} {i s : ℕ} {x : ℝ}

/-- The factor of a component triple: that of its reference frequency when the triple is successful, and zero otherwise. -/
def kE (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (L₁ A I : ℕ) (D : ℝ) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ) (F : Fin 3 → Finset (Fin d')) : ℝ :=
  if suc 𝔐 Jm δ i x h F then
    kapE 𝒢 o x Sd L₁ A I D ξ r (∑ k, gT 𝔐 Jm δ i x h F k) (tS o (gT 𝔐 Jm δ i x h F)) B U
  else 0

theorem kE_nonneg {Sd : ℝ → ℂ} {L₁ A I : ℕ} {D : ℝ} (hD : 0 ≤ D) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ)
    (F : Fin 3 → Finset (Fin d')) : 0 ≤ kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D ξ r B U h F := by
  unfold kE
  split_ifs
  · exact kapE_nonneg hD _ _ _ _ _ _
  · exact le_refl 0

variable {hΨ : ∀ k m, MemLp (birthColumn (birth k) (φ k) (α k) m) 2 ((volume : Measure ℝ).restrict (Ro l w))}

/-- **The common-height expansion with three core roles** and the physical side argument `Sd` in the role `o`. -/
theorem core33_three (HC : Core3 𝔐 birth φ α 𝒢 o nB N lag A₀ W Dc δc Ξ Jm δ i s x) {β : Fin 3 → Fin d' → ℂ}
    {X e e' N₀ Cf : ℝ} {𝒻 : (Fin d → ℝ) → Fou d} (HG : 𝒢.Ok X) (hδd : 8 * 𝒢.δ * d ≤ 1) (hδ4 : 𝒢.δ ≤ 1 / 4)
    (HF : ∀ ρ, (∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) → (𝒻 ρ).Ok (Gau.fr 𝒢 o ρ) e N₀ Cf) (hCf : 1 ≤ Cf) (hN₀ : 0 ≤ N₀) (he : 0 ≤ e)
    (hee : e + e' ≤ 1)
    -- the kernel
    {ker : ℝ → ℝ → ℂ} {L₁ A : ℕ} {D R : ℝ} (H : Freq.Ker (L₁ + (A + 2)) D (nW x (gs w s) ker))
    (hS : Supp4 (nW x (gs w s) ker)) (hkc : Continuous fun p : ℝ × ℝ => ker p.1 p.2)
    (hkR : ∀ y t, ker y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R)
    -- the side argument
    {Sd : ℝ → ℂ} {θ : ℝ} (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + gs w s * u)) θ) (I : ℕ)
    -- the pre-lag
    (hlag : 2 * Real.pi * (N * (Ξ / gs w (Sc.vb i)) * gs w s + Ξ / 8 * (gs w s / gs w (Sc.vb i)) ^ 2) ≤ e')
    -- the boxes and the gap of a nonexceptional primary
    {Bh : ℕ → ℝ} (hB : ∀ h ∈ hup δ Jm, 16 * (𝒢.Q0 * 6 ^ (h - lag) * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1)) ≤ Bh h) {ε U : ℝ}
    (hε : 0 ≤ ε) (hU : 1 ≤ U)
    (hG : ∀ h ∈ hup δ Jm, ∀ k, ∀ m ∈ ((𝔐 k).sy x).list i, ((𝔐 k).sy x).Good i h m →
      ∃ (κ : ℕ) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin κ → ℤ)), Freq.Gap pr (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h + Bh h) ε (2 * U))
    -- the precision
    {ε' e₀ : ℝ} (h₁ : 2 * Real.pi * ε ≤ ε') (h₂ : 1 / (2 * U) ≤ ε') (h₃ : e + e' ≤ ε')
    (h₄ : (2 * ε' ^ 2 + ε') * (Cf ^ 2 * N) ≤ 4 * e₀) (he₀ : 0 ≤ e₀)
    -- the density
    (hδs : 6 * δ < 1) (hsm : (3 : ℝ) * (2 * δ) ^ ((1 : ℝ) / 3) ≤ 1 / 2) :
    ‖fourLinearLocalForm (gs w s) ker (ins o Sd fun k y => ∑ m ∈ cL 𝔐 Jm δ i x k, β k m * φ k y m)‖ ≤
      8 * (((hup δ Jm).card : ℝ)⁻¹ * ∑ h ∈ hup δ Jm, ∑ F ∈ fT 𝔐 Jm δ i x h,
        kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F *
          ∏ k, Real.sqrt (4 * sigF (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k))) +
        2 * erE L₁ A D ε U (e + e') Cf x (gs w s) Sd * ∏ k, ∑ m ∈ cL 𝔐 Jm δ i x k, ‖β k m‖ := by
  have hD := H.weak.D0
  have hg := gs_pos (𝔐 0).wpos s
  have hgv := gs_pos (𝔐 0).wpos (Sc.vb i)
  have hΞ : 0 < Ξ := by
    rw [← HC.XiE 0]
    exact (𝔐 0).Xi_pos
  have he' : 0 ≤ e' := by
    refine le_trans (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (add_nonneg ?_ ?_)) hlag
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hΞ.le hgv.le)) hg.le
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have hEr : 0 ≤ 2 * erE L₁ A D ε U (e + e') Cf x (gs w s) Sd :=
    mul_nonneg zero_le_two (erE_nonneg hD hε hU (by linarith) hCf)
  have hSi := side_int hg.ne' hσ
  have hne : (hup δ Jm).Nonempty := by
    refine nonempty_Icc.2 (Nat.ceil_le.2 ?_)
    have h1 : 4 * δ * (Jm : ℝ) ≤ 1 * Jm := mul_le_mul_of_nonneg_right (by linarith [HC.δ1]) (Nat.cast_nonneg _)
    linarith
  have hcard : ∀ k, (((𝔐 k).sy x).list i).card ≤ N := fun k => (HC.ana k).card x HC.xR i HC.iB
  -- the atoms
  have hb1 : ∀ k, ∀ m ∈ ((𝔐 k).sy x).list i, ∀ y, ‖φ k y m‖ ≤ 1 := by
    intro k m hm y
    rw [HC.at4 k m hm y]
    exact atom_norm (fun y => zt_abs _ _) _ _ _
  obtain ⟨S, hSS⟩ : ∃ S, S = Fintype.piFinset (cL 𝔐 Jm δ i x) := ⟨_, rfl⟩
  have hSm : ∀ τ ∈ S, ∀ k, τ k ∈ ((𝔐 k).sy x).list i ∧ ((𝔐 k).sy x).Core Jm δ i (τ k) := by
    intro τ hτ k
    rw [hSS] at hτ
    exact mem_filter.1 (Fintype.mem_piFinset.1 hτ k)
  obtain ⟨Gv, hGv⟩ : ∃ Gv : (Fin 3 → Fin d') → ℂ, ∀ τ, Gv τ =
      fourLinearLocalForm (gs w s) ker (ins o Sd fun k y => β k (τ k) * φ k y (τ k)) := ⟨_, fun _ => rfl⟩
  have hint : ∀ c : Fin 3 → Fin d' → ℂ, ∀ τ ∈ S, Integrable (fun p : ℝ × ℝ => ker p.1 p.2 *
      ∏ j, ins o Sd (fun k y => c k (τ k) * (β k (τ k) * φ k y (τ k))) j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume) := by
    intro c τ hτ
    refine atom_int3 hkc hkR o hSi (g := fun k y => c k (τ k) * (β k (τ k) * φ k y (τ k)))
      (fun k => ((HC.mφ k (τ k)).const_mul _).const_mul _) (A := fun k => ‖c k (τ k)‖ * ‖β k (τ k)‖) fun k y => ?_
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right (norm_nonneg _) (hb1 k _ (hSm τ hτ k).1 y)
  -- the whole form
  have hwhole : fourLinearLocalForm (gs w s) ker (ins o Sd fun k y => ∑ m ∈ cL 𝔐 Jm δ i x k, β k m * φ k y m) =
      ∑ τ ∈ S, Gv τ := by
    rw [hSS]
    have h0 : ∀ τ : Fin 3 → Fin d', (fun (k : Fin 3) (y : ℝ) => (1 : ℂ) * (β k (τ k) * φ k y (τ k))) =
        fun k y => β k (τ k) * φ k y (τ k) := fun τ => funext fun k => funext fun y => one_mul _
    have h1 := form_multi3 (r := gs w s) (w := ker) o Sd (cL 𝔐 Jm δ i x) (fun k m y => β k m * φ k y m) fun τ hτ => by
      rw [← hSS] at hτ
      have h2 := hint (fun _ _ => 1) τ hτ
      rw [h0 τ] at h2
      exact h2
    rw [h1]
    exact sum_congr rfl fun τ _ => (hGv τ).symm
  rw [hwhole]
  -- the references
  have hrw : ∀ k h m₀, ∃ n : Fin d' → Fin d → ℤ, ∀ m ∈ ((𝔐 k).sy x).F i h m₀, ((𝔐 k).sy x).Good i h m →
      ((𝔐 k).sy x).Core Jm δ i m → progressionShiftBound (n m) (N * (A₀ : ℝ) ^ (h - lag + 1)) ∧
        |(𝔐 k).slope m * x + (𝔐 k).offset m - ((𝔐 k).slope (rF (𝔐 k) Jm δ i h x (((𝔐 k).sy x).F i h m₀)) * x +
          (𝔐 k).offset (rF (𝔐 k) Jm δ i h x (((𝔐 k).sy x).F i h m₀))) + progressionShift (n m) (xiv 𝒢.ϑ (h - lag))| ≤
            N * (Ξ / gs w (Sc.vb i)) := by
    intro k h m₀
    obtain ⟨hd, hϑ⟩ := HC.dim k
    have h1 := ref_wit (Jm := Jm) (δ := δ) (h := h) hd hϑ (hcard k) m₀
    rw [HC.lagE k, HC.A0E k, HC.XiE k] at h1
    exact h1
  -- Equation (33)
  refine le_trans (eq_33 (m := 3) hne (by norm_num) S (fun τ k h => gd (𝔐 k) i x (τ k) h) Gv (fun τ => ∏ k, ‖β k (τ k)‖)
    (fun τ _ => prod_nonneg fun k _ => norm_nonneg _) ?_ (fT 𝔐 Jm δ i x) (cT 𝔐 i x) (fun h _ τ hτ => ?_) (Ct := 4)
    (ε := 2 * erE L₁ A D ε U (e + e') Cf x (gs w s) Sd) (δ := 2 * δ) (by norm_num) hEr (by linarith [HC.δ0]) ?_
    (fun h F => kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F)
    (fun h F => kE_nonneg hD _ _ _ _ _ _)
    (fun _ F k => Real.sqrt (4 * sigF (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k))) (fun _ _ _ => Real.sqrt_nonneg _)
    (fun n ψ h F k η => aS (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k) ψ η h k) (fun _ _ _ _ _ _ _ => Real.sqrt_nonneg _)
    (fun n ψ h _ F _ k η _ => aS_le he₀) (fun n ψ h _ F _ k => aS_sq HC.δ0 HC.δ1 HC.J2 he₀ ψ k) ?_) ?_
  · -- the density of the triples with a bad role
    intro τ hτ
    refine lt_of_le_of_lt (frac_union fun k h => gd (𝔐 k) i x (τ k) h) ?_
    have h1 : ∀ k ∈ (univ : Finset (Fin 3)), frac (hup δ Jm) (fun h => ¬ gd (𝔐 k) i x (τ k) h) ≤ 2 * δ := by
      intro k _
      have hc : (0 : ℝ) < (hup δ Jm).card := Nat.cast_pos.2 (card_pos.2 hne)
      have h2 := System.core_upper_density HC.δ0 HC.δ1 HC.J2 (hSm τ hτ k).2
      have h3 : ∑ h ∈ hup δ Jm, ind (¬ gd (𝔐 k) i x (τ k) h) =
          (((hup δ Jm).filter fun h => ¬ ((𝔐 k).sy x).Good i h (τ k)).card : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun h _ => ?_
        by_cases h4 : ((𝔐 k).sy x).Good i h (τ k)
        · have h5 : ¬ ¬ ((𝔐 k).sy x).Good i h (τ k) := not_not.2 h4
          rw [if_neg h5]
          exact ind_false h5
        · rw [if_pos h4, Nat.cast_one]
          exact ind_true h4
      unfold frac
      rw [h3, inv_mul_le_iff₀ hc, mul_comm]
      exact h2
    refine lt_of_le_of_lt (sum_le_sum h1) ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [hSS] at hτ
    exact mem_image_of_mem _ hτ
  · have h1 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h1]
    exact hsm
  · -- the frequency test of one component triple with a fixed mask
    intro n ψ h hh F hF η hη
    have hfib : ∀ inst : DecidablePred fun τ => cT 𝔐 i x h τ = F, @Finset.filter _ (fun τ => cT 𝔐 i x h τ = F) inst S =
        Fintype.piFinset fun k => coreM (𝔐 k) Jm δ i x (F k) := fun inst => by
      rw [hSS]
      exact fib_eq inst hF
    have hfS : ∀ τ ∈ Fintype.piFinset (fun k => coreM (𝔐 k) Jm δ i x (F k)), τ ∈ S := by
      intro τ hτ
      rw [← hfib fun _ => Classical.propDecidable _] at hτ
      exact (mem_filter_dec' hτ).1
    rw [hfib]
    obtain ⟨τ₀, hτ₀, hFe⟩ := mem_image.1 hF
    have hFj : ∀ k, F k = ((𝔐 k).sy x).F i h (τ₀ k) := fun k => (congrFun hFe k).symm
    have hFl : ∀ k, F k ⊆ ((𝔐 k).sy x).list i := fun k => by
      rw [hFj]
      exact fun y hy => (mem_comp.1 hy).1
    have hFc : ∀ k, ∀ m ∈ F k, comp (((𝔐 k).sy x).list i) (((𝔐 k).sy x).cur i 0) m ⊆ F k := fun k => by
      rw [hFj]
      exact F_closed (𝔐 k) (τ₀ k)
    choose nv hnv using fun k => hrw k h (τ₀ k)
    -- the selection
    obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Sel d d', 𝒮 = 
        {
          co := (univ.erase o)
          M := (ins o ∅ fun k => selM (𝔐 k) Jm δ i x (F k) ψ η h k)
          β := (ins o (fun _ => 0) β)
          slope := (ins o (fun _ => 0) fun k => (𝔐 k).slope)
          offset := (ins o (fun _ => 0) fun k => (𝔐 k).offset)
          x := (x)
          hh := (h - lag)
          γ := (ins o 0 fun k => gT 𝔐 Jm δ i x h F k)
          n := (ins o (fun _ => 0) nv) } := ⟨_, rfl⟩
    have s1 : 𝒮.co = univ.erase o := by rw [h𝒮]
    have s2 : ∀ k, 𝒮.M (o.succAbove k) = selM (𝔐 k) Jm δ i x (F k) ψ η h k := fun k => by
      rw [h𝒮]
      dsimp only
      exact ins_s o _ _ k
    have s3 : ∀ k, 𝒮.β (o.succAbove k) = β k := fun k => by
      rw [h𝒮]
      dsimp only
      exact ins_s o _ _ k
    have s4 : ∀ k, 𝒮.slope (o.succAbove k) = (𝔐 k).slope := fun k => by
      rw [h𝒮]
      dsimp only
      exact ins_s o _ _ k
    have s5 : ∀ k, 𝒮.offset (o.succAbove k) = (𝔐 k).offset := fun k => by
      rw [h𝒮]
      dsimp only
      exact ins_s o _ _ k
    have s6 : 𝒮.x = x := by rw [h𝒮]
    have s7 : 𝒮.hh = h - lag := by rw [h𝒮]
    have s8 : ∀ k, 𝒮.γ (o.succAbove k) = gT 𝔐 Jm δ i x h F k := fun k => by
      rw [h𝒮]
      exact ins_s o _ _ k
    have s80 : 𝒮.γ o = 0 := by
      rw [h𝒮]
      exact ins_o o _ _
    have s9 : ∀ k, 𝒮.n (o.succAbove k) = nv k := fun k => by
      rw [h𝒮]
      exact ins_s o _ _ k
    have hco : ∀ k, o.succAbove k ∈ 𝒮.co := fun k => by
      rw [s1]
      exact mem_erase.2 ⟨Fin.succAbove_ne o k, mem_univ _⟩
    have hrole : ∀ j ∈ 𝒮.co, ∃ k, j = o.succAbove k := fun j hj => by
      rw [s1] at hj
      exact role_ne (ne_of_mem_erase hj)
    -- the selected modes are good core modes of the component
    have hsel : ∀ k, ∀ m ∈ 𝒮.M (o.succAbove k), m ∈ F k ∧ ((𝔐 k).sy x).Core Jm δ i m ∧ ((𝔐 k).sy x).Good i h m := by
      intro k m hm
      rw [s2] at hm
      obtain ⟨g1, g2⟩ := mem_filter.1 hm
      obtain ⟨g3, g4⟩ := mem_filter.1 g1
      exact ⟨g3, g4, (mk_ne g2).1⟩
    -- the selected arguments
    have harg : ∀ k, 𝒮.arg 𝒢 (o.succAbove k) = fun y => ∑ m ∈ 𝒮.M (o.succAbove k), β k m * φ k y m := by
      intro k
      funext y
      unfold Sel.arg
      rw [s3, s4, s5]
      refine sum_congr rfl fun m hm => ?_
      rw [HC.at4 k m (hFl k (hsel k m hm).1) y]
    obtain ⟨z, hzd⟩ : ∃ z : Fin 4 → ℝ → ℂ, z = ins o Sd fun k => 𝒮.arg 𝒢 (o.succAbove k) := ⟨_, rfl⟩
    -- the masked sum is the form of the selected arguments
    have hform : ∑ τ ∈ Fintype.piFinset (fun k => coreM (𝔐 k) Jm δ i x (F k)),
        ((∏ k, mk (fun h => gd (𝔐 k) i x (τ k) h) ψ η h k : ℝ) : ℂ) * Gv τ = fourLinearLocalForm (gs w s) ker z := by
      have g1 : ∀ τ ∈ Fintype.piFinset (fun k => coreM (𝔐 k) Jm δ i x (F k)),
          ((∏ k, mk (fun h => gd (𝔐 k) i x (τ k) h) ψ η h k : ℝ) : ℂ) * Gv τ =
          fourLinearLocalForm (gs w s) ker (ins o Sd fun k y =>
            ((mk (gd (𝔐 k) i x (τ k)) ψ η h k : ℝ) : ℂ) * (β k (τ k) * φ k y (τ k))) := by
        intro τ _
        rw [form_const3 o Sd (fun k => ((mk (gd (𝔐 k) i x (τ k)) ψ η h k : ℝ) : ℂ)) fun k y => β k (τ k) * φ k y (τ k), hGv,
          Complex.ofReal_prod]
      rw [sum_congr rfl g1]
      have g2 := form_multi3 (r := gs w s) (w := ker) o Sd (fun k => coreM (𝔐 k) Jm δ i x (F k))
        (fun k m y => ((mk (gd (𝔐 k) i x m) ψ η h k : ℝ) : ℂ) * (β k m * φ k y m)) fun τ hτ =>
          hint (fun k m => ((mk (gd (𝔐 k) i x m) ψ η h k : ℝ) : ℂ)) τ (hfS τ hτ)
      rw [← g2, hzd]
      refine congrArg (fun f => fourLinearLocalForm (gs w s) ker (ins o Sd f)) (funext fun k => ?_)
      rw [harg k]
      funext y
      rw [s2]
      unfold selM
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hk : mk (gd (𝔐 k) i x m) ψ η h k = 0
      · rw [if_neg (not_not.2 hk), hk, Complex.ofReal_zero, zero_mul]
      · rw [if_pos hk, (mk01 _ ψ η h k).resolve_left hk, Complex.ofReal_one, one_mul]
    -- the masked coefficient sums
    have hAo : 𝒮.A o = 1 := by
      have g1 : o ∉ 𝒮.co := by
        rw [s1]
        exact notMem_erase o univ
      exact if_neg g1
    have hAk : ∀ k, 𝒮.A (o.succAbove k) = ∑ m ∈ 𝒮.M (o.succAbove k), ‖β k m‖ := by
      intro k
      have g2 : 𝒮.A (o.succAbove k) = ∑ m ∈ 𝒮.M (o.succAbove k), ‖𝒮.β (o.succAbove k) m‖ := if_pos (hco k)
      rw [g2, s3]
    have hAp : ∏ j, 𝒮.A j = ∏ k : Fin 3, 𝒮.A (o.succAbove k) := by
      refine (Fin.prod_univ_succAbove 𝒮.A o).trans ?_
      rw [hAo, one_mul]
    have hmassE : ∑ τ ∈ Fintype.piFinset (fun k => coreM (𝔐 k) Jm δ i x (F k)),
        (∏ k, mk (fun h => gd (𝔐 k) i x (τ k) h) ψ η h k) * ∏ k, ‖β k (τ k)‖ = ∏ j, 𝒮.A j := by
      have g1 : ∀ k, 𝒮.A (o.succAbove k) = ∑ m ∈ coreM (𝔐 k) Jm δ i x (F k), mk (gd (𝔐 k) i x m) ψ η h k * ‖β k m‖ := by
        intro k
        rw [hAk, s2]
        unfold selM
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases hk : mk (gd (𝔐 k) i x m) ψ η h k = 0
        · rw [if_neg (not_not.2 hk), hk, zero_mul]
        · rw [if_pos hk, (mk01 _ ψ η h k).resolve_left hk, one_mul]
      rw [hAp, prod_congr rfl fun k _ => g1 k, prod_univ_sum]
      exact sum_congr rfl fun τ _ => prod_mul_distrib.symm
    have hAn : 0 ≤ ∏ j, 𝒮.A j := prod_nonneg fun j _ => 𝒮.A_nonneg j
    have hκ : 0 ≤ kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F := kE_nonneg hD _ _ _ _ _ _
    suffices hgoal : ‖fourLinearLocalForm (gs w s) ker z‖ ≤
        4 * kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F *
          ∏ k, aS (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k) ψ η h k +
            2 * erE L₁ A D ε U (e + e') Cf x (gs w s) Sd * ∏ j, 𝒮.A j by
      rw [← hform, ← hmassE] at hgoal
      exact hgoal
    -- the conditions on the selection
    have hE₀ : 0 ≤ (N : ℝ) * (A₀ : ℝ) ^ (h - lag + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have HS : 𝒮.Ok 𝒢 (gs w s) e' (N * (A₀ : ℝ) ^ (h - lag + 1)) := by
      refine ⟨hg, he', fun j hj m hm => ?_, fun j hj m hm => ?_⟩
      · obtain ⟨k, rfl⟩ := hrole j hj
        obtain ⟨g1, g2, g3⟩ := hsel k m hm
        have g4 := (hnv k m (by rw [← hFj]; exact g1) g3 g2).2
        rw [← hFj] at g4
        rw [s4, s5, s6, s7, s8, s9]
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right g4 hg.le) ?_)
          (mul_nonneg zero_le_two Real.pi_pos.le)) hlag
        have g5 := (HC.ana k).slow x HC.xR i HC.iB m (hFl k g1)
        rw [HC.XiE k] at g5
        have g6 : |(𝔐 k).slope m| ≤ Ξ / 4 / gs w (Sc.vb i) ^ 2 := (le_div_iff₀ (pow_pos hgv 2)).2 g5
        calc |(𝔐 k).slope m| / 2 * gs w s ^ 2 ≤ Ξ / 4 / gs w (Sc.vb i) ^ 2 / 2 * gs w s ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g6 zero_le_two) (sq_nonneg _)
          _ = Ξ / 8 * (gs w s / gs w (Sc.vb i)) ^ 2 := by
              rw [div_pow]
              ring
      · obtain ⟨k, rfl⟩ := hrole j hj
        obtain ⟨g1, g2, g3⟩ := hsel k m hm
        rw [s9]
        exact (hnv k m (by rw [← hFj]; exact g1) g3 g2).1
    by_cases hall : ∀ k, (𝒮.M (o.succAbove k)).Nonempty
    · -- a selected mode supplies the gap
      obtain ⟨m, hm⟩ := hall 0
      obtain ⟨g1, g2, g3⟩ := hsel 0 m hm
      obtain ⟨κ, pr, hgap⟩ := hG h hh 0 m (hFl 0 g1) g3
      have hHx : Freq.Ker (L₁ + (A + 2)) D (nW 𝒮.x (gs w s) ker) := by
        rw [s6]
        exact H
      have hSx : Supp4 (nW 𝒮.x (gs w s) ker) := by
        rw [s6]
        exact hS
      have hσx : SideF (fun u => Sd (𝒮.x + gs w s * u)) θ := by
        rw [s6]
        exact hσ
      have hgap' : Freq.Gap pr (xiv 𝒢.ϑ 𝒮.hh) (gs w s) (Bh h + Bh h) ε (2 * U) := by
        rw [s7]
        exact hgap
      have hBx : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1)) ≤ Bh h := by
        rw [s7]
        exact hB h hh
      have hBj : (0 : ℝ) ≤ 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1) :=
        add_nonneg (mul_nonneg (by positivity) hN₀) hE₀
      have hBy : 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + N * (A₀ : ℝ) ^ (h - lag + 1) ≤ Bh h := by linarith
      -- absolute convergence
      have hzi : Integrable (fun p : ℝ × ℝ => ker p.1 p.2 * ∏ j, z j (progressionCoordinate p.1 p.2 j))
          ((volume : Measure ℝ).prod volume) := by
        rw [hzd]
        refine atom_int3 hkc hkR o hSi (g := fun k => 𝒮.arg 𝒢 (o.succAbove k)) (fun k => ?_)
          (A := fun k => ∑ m ∈ 𝒮.M (o.succAbove k), ‖β k m‖) fun k y => ?_
        · show Measurable (𝒮.arg 𝒢 (o.succAbove k))
          rw [harg k]
          exact Finset.measurable_fun_sum _ fun m _ => (HC.mφ k m).const_mul _
        · show ‖𝒮.arg 𝒢 (o.succAbove k) y‖ ≤ ∑ m ∈ 𝒮.M (o.succAbove k), ‖β k m‖
          rw [harg k]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hb1 k m (hFl k (hsel k m hm).1) y)
      -- the amplitudes, uniformly in the fresh offset
      obtain ⟨a, had⟩ : ∃ a : Fin 4 → ℝ, a = ins o 1 fun k => aS (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k) ψ η h k := ⟨_, rfl⟩
      have hamp : ∀ ρ, (∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) → ∀ j, j ≠ o → (𝒮.pol (Gau.fr 𝒢 o ρ) (𝒻 ρ) o).amp pr j ≤ a j := by
        intro ρ hρ j hj
        obtain ⟨k, rfl⟩ := role_ne hj
        rw [had, ins_s]
        have hsub : selD (𝔐 k) Jm δ i x (F k) ψ η h k ⊆ cmps (((𝔐 k).sy x).list i) (((𝔐 k).sy x).cur i 0) (F k) :=
          filter_subset _ _
        have hcN : (selD (𝔐 k) Jm δ i x (F k) ψ η h k).card ≤ N :=
          ((card_le_card hsub).trans cmps_card_le).trans ((card_le_card (hFl k)).trans (hcard k))
        have ha := amp_sel (hΨ := hΨ k) (Jm := Jm) (δ := δ) (𝒮 := 𝒮) (𝒢 := Gau.fr 𝒢 o ρ) (𝒻 := 𝒻 ρ) (F := F k)
          (t := selD (𝔐 k) Jm δ i x (F k) ψ η h k) (s := s) (HC.ana k) (HC.sm k) HC.iB HC.vs HC.st (by rw [s6]; exact HC.xR)
          (HC.mφ k) (by rw [s6]; exact hsub) hcN (j := o.succAbove k) (hco k)
          (by rw [s2, s6]; exact sel_union HC.δ0 HC.δ1 HC.J2 (hFl k) (hFc k) ψ hη hh k)
          (fun m hm y => by
            rw [s4, s5, at_ζ hj, at_χ hj]
            exact HC.at4 k m (hFl k (hsel k m hm).1) y)
          (at_ok HG hρ) (HF ρ hρ) (at_sel HS) hCf (l' := o) (B := Bh h) (ε := ε) (U := U) hgap' (by linarith) hN₀ hE₀ hBy
          h₁ h₂ h₃ h₄
        rw [s3, s6] at ha
        exact ha
      have ht := avg_test3 HG hδd hδ4 HF HS he hee s1 s80 hCf hN₀ hE₀ hBx hHx hSx hε hU hgap' (z := z) (Sd := Sd)
        (fun j hj y => by
          obtain ⟨k, rfl⟩ := role_ne hj
          rw [hzd, ins_s]) (fun y => by rw [hzd, ins_o]) hSd hσx hzi hamp I
      have hQ : 𝒮.Q = ∑ k, gT 𝔐 Jm δ i x h F k := by
        unfold Sel.Q
        refine (Fin.sum_univ_succAbove 𝒮.γ o).trans ?_
        rw [s80, zero_add]
        exact sum_congr rfl fun k _ => s8 k
      have hT : 𝒮.T o = tS o (gT 𝔐 Jm δ i x h F) := by
        unfold Sel.T tS
        refine (Fin.sum_univ_succAbove (fun j : Fin 4 => ((j.val : ℝ) - (o.val : ℝ)) * 𝒮.γ j) o).trans ?_
        show ((o.val : ℝ) - (o.val : ℝ)) * 𝒮.γ o +
          ∑ k : Fin 3, (((o.succAbove k).val : ℝ) - (o.val : ℝ)) * 𝒮.γ (o.succAbove k) = _
        rw [s80, mul_zero, zero_add]
        exact sum_congr rfl fun k _ => by rw [s8]
      have hsuc : suc 𝔐 Jm δ i x h F := fun k => by
        obtain ⟨m', hm'⟩ := hall k
        obtain ⟨q1, q2, q3⟩ := hsel k m' hm'
        exact ⟨m', q1, q3, q2⟩
      have hkE : kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (Bh h) U h F =
          kapE 𝒢 o x Sd L₁ A I D (xiv 𝒢.ϑ (h - lag)) (gs w s) (∑ k, gT 𝔐 Jm δ i x h F k) (tS o (gT 𝔐 Jm δ i x h F)) (Bh h) U :=
        if_pos hsuc
      have hap : ∏ j ∈ univ.erase o, a j = ∏ k, aS (𝔐 k) (hΨ k) Jm δ e₀ i s x (β k) (F k) ψ η h k := by
        rw [prod_erase3, had]
        exact prod_congr rfl fun k _ => ins_s o _ _ k
      rw [hQ, hT, s6, s7, ← hkE, hap] at ht
      exact ht
    · -- an empty selection
      obtain ⟨k, hk⟩ := not_forall.1 hall
      have hk0 : 𝒮.M (o.succAbove k) = ∅ := not_nonempty_iff_eq_empty.1 hk
      have hz0 : fourLinearLocalForm (gs w s) ker z = 0 := by
        have g1 : ∀ X t, ker X t * ∏ q, z q (progressionCoordinate X t q) = 0 := by
          intro X t
          have g2 : z (o.succAbove k) (progressionCoordinate X t (o.succAbove k)) = 0 := by
            rw [hzd, ins_s, harg k]
            show ∑ m ∈ 𝒮.M (o.succAbove k), β k m * φ k (progressionCoordinate X t (o.succAbove k)) m = 0
            rw [hk0, sum_empty]
          rw [prod_eq_zero (mem_univ (o.succAbove k)) g2, mul_zero]
        have g3 : ∀ X, ∫ t, ker X t * ∏ q, z q (progressionCoordinate X t q) = 0 := fun X => by
          rw [integral_congr_ae (Filter.Eventually.of_forall (g1 X)), integral_zero]
        unfold fourLinearLocalForm
        rw [integral_congr_ae (Filter.Eventually.of_forall g3), integral_zero, mul_zero]
      rw [hz0, norm_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) (prod_nonneg fun k _ => Real.sqrt_nonneg _))
        (mul_nonneg hEr hAn)
  · -- the final form
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · have h1 : ∀ y : ℝ, 2 * 4 * y = 8 * y := fun y => by ring
      exact h1 _
    · rw [prod_univ_sum, ← hSS]

end Three

end

end TrilinearHilbert.Manuscript.Core

/-!
# Equation (33) in dyadic bins, three core roles (pp. 79-81, 87)

The shells `b_Λ`, `Λ = 2^i`, of (32) become the amplitude of the side role: a pair of a component triple and a shell has four
positive sizes and three band parameters `(μ, ν, Λ)`.

* `bL_le` — a shell is at most the `L²` size of the side argument; `band_lo`, `band_hi` — the band parameters;
* `mn3` — the parameters `(μ, ν)` of the reference frequency; `bT` — the shell sizes of a triple; `kE_le`;
* `fG3`, `fB3`, **`kE_bins`** — the main term of `core33_three` in the bins of Proposition 9.3;
* `lblT3`, `lblT3_card`, `lblT3_three`, `lblT3_sep`, `lblT3_shell` — the label tuples, with a dummy label in the side role;
* `lblP3`, **`lblP3_ok`** — all scales of a path satisfy `Lbl.Ok`; the incidence budget of the side role is `side_inc`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-! ### Preparations -/

/-- The product over four roles of a family of numbers. -/
theorem prod_insR (o : Fin 4) (a : ℝ) (f : Fin 3 → ℝ) : ∏ j, ins o a f j = a * ∏ k, f k := by
  refine (Fin.prod_univ_succAbove (ins o a f) o).trans ?_
  rw [ins_o]
  exact congrArg (fun y => a * y) (prod_congr rfl fun k _ => ins_s o a f k)

theorem bx_pow (i : ℕ) : bx ((2 : ℝ) ^ i) = i := by
  have h1 : Int.log 2 (((2 : ℕ) : ℝ) ^ ((i : ℕ) : ℤ)) = i := Int.log_zpow one_lt_two (i : ℤ)
  have h2 : ((2 : ℕ) : ℝ) ^ ((i : ℕ) : ℤ) = (2 : ℝ) ^ i := by rw [zpow_natCast, Nat.cast_ofNat]
  rw [h2] at h1
  exact h1

/-- The lower end of a band. -/
theorem band_lo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) : tw (-(((-bx μ).toNat : ℕ) : ℝ)) ≤ μ := by
  have h4 : bx μ ≤ 0 := by
    have h5 := (bin_exp hμ0).1.trans hμ1
    have h6 : tw (bx μ : ℝ) ≤ tw 0 := by rwa [tw_zero]
    have h7 : (bx μ : ℝ) ≤ 0 := (Real.rpow_le_rpow_left_iff one_lt_two).1 h6
    exact_mod_cast h7
  have h6 : (((-bx μ).toNat : ℕ) : ℤ) = -bx μ := Int.toNat_of_nonneg (by omega)
  have h7 : (((-bx μ).toNat : ℕ) : ℝ) = -(bx μ : ℝ) := by exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h6
  rw [h7, neg_neg]
  exact (bin_exp hμ0).1

/-- The upper end of a band. -/
theorem band_hi {ν : ℝ} (hν : 1 ≤ ν) : ν ≤ tw ((((bx ν).toNat : ℕ) : ℝ) + 1) := by
  have h4 : (bx ν : ℝ) ≤ (((bx ν).toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat (bx ν)
  have h6 : tw 1 = 2 := Real.rpow_one 2
  rw [tw_add, mul_comm, h6]
  exact (bin_exp (by linarith)).2.trans (mul_le_mul_of_nonneg_left (tw_mono h4) zero_le_two)

section Shell

variable {d : ℕ} {𝒢 : Gau d} {o : Fin 4} {x r θ : ℝ} {Sd : ℝ → ℂ} {ξ : Fin d → ℝ} {Q B Λ : ℝ}

/-- A shell is at most the size of the side argument. -/
theorem bL_le (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) : bL 𝒢 o x r Sd ξ Q B Λ ≤ sT0 x r Sd := by
  have h1 : ∫ ρ, wmass ξ r Q B Λ (cS16 (sdA 𝒢 o x r Sd ρ)) ∂(ofs d) ≤ 16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2 := by
    refine (integral_mono (wm_int hSd hσ) (integrable_const (16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2)) fun ρ =>
      wm_bd hSd hσ ρ).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  unfold bL sT0
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
  congr 1
  have h2 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h2]
  exact Real.sqrt_sq (by norm_num)

theorem bL_sq (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    bL 𝒢 o x r Sd ξ Q B Λ ^ 2 = ∫ ρ, wmass ξ r Q B Λ (cS16 (sdA 𝒢 o x r Sd ρ)) ∂(ofs d) :=
  Real.sq_sqrt (integral_nonneg fun _ => wm_nonneg _)

/-- The total mass is integrable in the offset, with the bound `16 ‖S‖²`. -/
theorem mass_int (hSd : Measurable Sd) (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    Integrable (fun ρ => ∑' m, ‖cS16 (sdA 𝒢 o x r Sd ρ) m‖ ^ 2) (ofs d) ∧
      ∫ ρ, ∑' m, ‖cS16 (sdA 𝒢 o x r Sd ρ) m‖ ^ 2 ∂(ofs d) ≤ 16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2 := by
  have hm : Measurable fun ρ => ∑' m, ‖cS16 (sdA 𝒢 o x r Sd ρ) m‖ ^ 2 :=
    tsum_meas (fun m => (cS16_meas hSd m).norm.pow_const 2) fun ρ =>
      (side_parseval (sdA_sideF (𝒢 := 𝒢) (l := o) hSd hσ ρ)).summable
  have hi : Integrable (fun ρ => ∑' m, ‖cS16 (sdA 𝒢 o x r Sd ρ) m‖ ^ 2) (ofs d) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2)
      (Filter.Eventually.of_forall fun ρ => ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
    exact mass_le hSd hσ ρ
  refine ⟨hi, (integral_mono hi (integrable_const (16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2)) fun ρ => mass_le hSd hσ ρ).trans
    (le_of_eq ?_)⟩
  rw [integral_const, probReal_univ, one_smul]

end Shell

/-! ### The tests and the bins -/

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {d : ℕ} [Nonempty (Fin d')] {𝔐 : Fin 3 → MData Sc d' Prim l w}
  {𝒢 : Gau d} {o : Fin 4} {Jm : ℕ} {δ : ℝ} {i s : ℕ} {x : ℝ}

/-- The second frequency of the reference, normalized. -/
def tT3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r : ℝ) (h : ℕ)
    (F : Fin 3 → Finset (Fin d')) (m : Fin d → ℤ) : ℝ := r * (tS o (gT 𝔐 Jm δ i x h F) + progressionShift m ξ)

/-- **The parameters `(μ, ν)`** of the reference frequency of a component triple; `(0, 1)` without a moderate reference. -/
def mn3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ)
    (F : Fin 3 → Finset (Fin d')) : ℝ × ℝ :=
  if H : ∃ m₀, Ref3 ξ r (tS o (gT 𝔐 Jm δ i x h F)) B U m₀ then
    (min 1 |tT3 𝔐 o Jm δ i x ξ r h F H.choose|, nu1 (tT3 𝔐 o Jm δ i x ξ r h F H.choose))
  else (0, 1)

/-- The size of the shell `Λ = 2^q` of a component triple. -/
def bT (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B : ℝ) (h : ℕ) (F : Fin 3 → Finset (Fin d')) (q : ℕ) : ℝ :=
  bL 𝒢 o x r Sd ξ (∑ k, gT 𝔐 Jm δ i x h F k) B (2 ^ q)

variable {ξ : Fin d → ℝ} {r B U : ℝ} {h : ℕ} {Sd : ℝ → ℂ}

theorem mn3_bd (F : Fin 3 → Finset (Fin d')) : 0 ≤ (mn3 𝔐 o Jm δ i x ξ r B U h F).1 ∧
    (mn3 𝔐 o Jm δ i x ξ r B U h F).1 ≤ 1 ∧ 1 ≤ (mn3 𝔐 o Jm δ i x ξ r B U h F).2 := by
  unfold mn3
  split_ifs with H
  · exact ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _, one_le_nu1 _⟩
  · exact ⟨le_refl 0, zero_le_one, le_refl 1⟩

/-- The constant of (32). -/
def cE3 (L₁ A : ℕ) (D : ℝ) : ℝ := 10 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁)

theorem cE3_nonneg {L₁ A : ℕ} {D : ℝ} (hD : 0 ≤ D) : 0 ≤ cE3 L₁ A D :=
  mul_nonneg (by positivity) (mul_nonneg (cK_nonneg hD) (by positivity))

/-- The factor of a component triple in terms of its parameters and its shells. -/
theorem kE_le {L₁ A I : ℕ} {D : ℝ} (hD : 0 ≤ D) (F : Fin 3 → Finset (Fin d')) :
    kE 𝔐 𝒢 o Jm δ i x Sd L₁ A I D ξ r B U h F ≤
      cE3 L₁ A D * ((mn3 𝔐 o Jm δ i x ξ r B U h F).1 * ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ L₁)⁻¹) *
        (∑ q ∈ range I, ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q + 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd) := by
  have h0 := mn3_bd (𝔐 := 𝔐) (o := o) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U) (h := h) F
  have hsh : 0 ≤ ∑ q ∈ range I, ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q +
      2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd := shE_nonneg (𝒢 := 𝒢) (l := o)
  have hp : 0 ≤ cE3 L₁ A D * ((mn3 𝔐 o Jm δ i x ξ r B U h F).1 * ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ L₁)⁻¹) *
      (∑ q ∈ range I, ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q + 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd) :=
    mul_nonneg (mul_nonneg (cE3_nonneg hD) (mul_nonneg h0.1 (inv_nonneg.2 (pow_nonneg (zero_le_one.trans h0.2.2) L₁)))) hsh
  unfold kE
  split_ifs with hs
  swap
  · exact hp
  by_cases H : ∃ m₀, Ref3 ξ r (tS o (gT 𝔐 Jm δ i x h F)) B U m₀
  · have h1 : kapE 𝒢 o x Sd L₁ A I D ξ r (∑ k, gT 𝔐 Jm δ i x h F k) (tS o (gT 𝔐 Jm δ i x h F)) B U =
        10 * 2 ^ (A + 2) * X3 L₁ A D (tT3 𝔐 o Jm δ i x ξ r h F H.choose) *
          shE 𝒢 o x r Sd ξ (∑ k, gT 𝔐 Jm δ i x h F k) B A I := dif_pos H
    have h2 : mn3 𝔐 o Jm δ i x ξ r B U h F =
        (min 1 |tT3 𝔐 o Jm δ i x ξ r h F H.choose|, nu1 (tT3 𝔐 o Jm δ i x ξ r h F H.choose)) := dif_pos H
    rw [h1, h2]
    refine le_of_eq ?_
    show 10 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ * (min 1 |tT3 𝔐 o Jm δ i x ξ r h F H.choose| /
      nu1 (tT3 𝔐 o Jm δ i x ξ r h F H.choose) ^ L₁)) * shE 𝒢 o x r Sd ξ (∑ k, gT 𝔐 Jm δ i x h F k) B A I =
        10 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁) * (min 1 |tT3 𝔐 o Jm δ i x ξ r h F H.choose| *
          (nu1 (tT3 𝔐 o Jm δ i x ξ r h F H.choose) ^ L₁)⁻¹) * shE 𝒢 o x r Sd ξ (∑ k, gT 𝔐 Jm δ i x h F k) B A I
    rw [div_eq_mul_inv]
    ring
  · have h1 : kapE 𝒢 o x Sd L₁ A I D ξ r (∑ k, gT 𝔐 Jm δ i x h F k) (tS o (gT 𝔐 Jm δ i x h F)) B U = 0 := dif_neg H
    rw [h1]
    exact hp

/-- **The pairs of a triple and a shell passing the nonnegligible tests**: the triple is successful, its amplitudes and
the shell are at least `τ`, and `μ ≥ 1/U`. -/
def fG3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B U τ : ℝ) (I : ℕ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) :
    Finset ((Fin 3 → Finset (Fin d')) × ℕ) :=
  (fT 𝔐 Jm δ i x h ×ˢ range I).filter fun p => suc 𝔐 Jm δ i x h p.1 ∧ (∀ k, τ ≤ σ p.1 k) ∧
    τ ≤ bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h p.1 p.2 ∧ 1 / U ≤ (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1

/-- The four sizes of a pair. -/
def sg3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B : ℝ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) (p : (Fin 3 → Finset (Fin d')) × ℕ) :
    Fin 4 → ℝ := ins o (bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h p.1 p.2) (σ p.1)

/-- The amplitude bins of a pair. -/
def eB3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B : ℝ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) (p : (Fin 3 → Finset (Fin d')) × ℕ)
    (j : Fin 4) : ℤ := bx (sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p j)

/-- The frequency band of a pair. -/
def bB3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (ξ : Fin d → ℝ) (r B U : ℝ) (h : ℕ)
    (p : (Fin 3 → Finset (Fin d')) × ℕ) : Band :=
  ((-bx (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1).toNat, (bx (mn3 𝔐 o Jm δ i x ξ r B U h p.1).2).toNat,
    (bx ((2 : ℝ) ^ p.2)).toNat)

/-- The pairs of one type, bin and band. -/
def fB3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B U τ : ℝ) (I : ℕ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) (ty : Fin 3 → ℤ × ℤ)
    (e : Fin 4 → ℤ) (b : Band) : Finset ((Fin 3 → Finset (Fin d')) × ℕ) :=
  ((fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h).filter fun p => tyT 𝔐 Jm δ i x h p.1 = ty).filter fun p =>
    eB3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p = e ∧ bB3 𝔐 o Jm δ i x ξ r B U h p = b

/-- **The main term of (33) with three core roles in dyadic bins.**  The exponent of `ν` and of `Λ` is `A + 1`; the discarded
pairs and the tail of the shells carry the small factors `τ`, `1/U` and `2^{-I}`. -/
theorem kE_bins {A I : ℕ} {D τ θ Am : ℝ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hτ : 0 < τ) (hSd : Measurable Sd)
    (hσs : SideF (fun u => Sd (x + r * u)) θ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (hσ : ∀ F k, 0 ≤ σ F k)
    (hA0 : 0 ≤ Am) (hA : ∀ F ∈ fT 𝔐 Jm δ i x h, ∀ k, σ F k ≤ Am)
    (tys : Finset (Fin 3 → ℤ × ℤ)) (𝓔 : Finset (Fin 4 → ℤ)) (𝓑 : Finset Band)
    (ht : ∀ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h, tyT 𝔐 Jm δ i x h p.1 ∈ tys)
    (hE : ∀ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h, eB3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p ∈ 𝓔)
    (hB : ∀ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h, bB3 𝔐 o Jm δ i x ξ r B U h p ∈ 𝓑) :
    ∑ F ∈ fT 𝔐 Jm δ i x h, kE 𝔐 𝒢 o Jm δ i x Sd (A + 1) A I D ξ r B U h F * ∏ k, σ F k ≤
      cE3 (A + 1) A D * ∑ ty ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
        prin 32 (A + 1) (fun e b _ => ((fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b).card : ℝ)) e b 0 +
          (cE3 (A + 1) A D * (I * (τ + sT0 x r Sd / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd) *
            ∑ F ∈ fT 𝔐 Jm δ i x h, ∏ k, σ F k +
              cE3 (A + 1) A D * (I * (sT0 x r Sd * (τ * Am ^ 2))) * ((fT 𝔐 Jm δ i x h).card : ℝ)) := by
  have hK := cE3_nonneg (L₁ := A + 1) (A := A) hD
  have hU0 : 0 < U := by linarith
  have hT0 := sT0_nonneg x r Sd
  have hP : ∀ F, 0 ≤ ∏ k, σ F k := fun F => prod_nonneg fun k _ => hσ F k
  have hbd := fun F => mn3_bd (𝔐 := 𝔐) (o := o) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U)
    (h := h) F
  -- the term of a pair
  obtain ⟨tm, htm⟩ : ∃ tm : (Fin 3 → Finset (Fin d')) × ℕ → ℝ, ∀ p, tm p = (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1 *
      ((mn3 𝔐 o Jm δ i x ξ r B U h p.1).2 ^ (A + 1))⁻¹ * (((2 : ℝ) ^ p.2) ^ (A + 1))⁻¹ *
        ∏ j, sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p j := ⟨_, fun _ => rfl⟩
  have hb0 : ∀ F q, 0 ≤ bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q := fun F q => bL_nonneg
  have hbT : ∀ F q, bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q ≤ sT0 x r Sd := fun F q => bL_le hSd hσs
  -- one pair
  have h1 : ∀ F ∈ fT 𝔐 Jm δ i x h, suc 𝔐 Jm δ i x h F → ∀ q ∈ range I,
      (mn3 𝔐 o Jm δ i x ξ r B U h F).1 * ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ *
        (((2 : ℝ) ^ q)⁻¹ ^ (A + 1) * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q) * ∏ k, σ F k ≤
      (if (F, q) ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm (F, q) else 0) +
        ((τ + sT0 x r Sd / U) * ∏ k, σ F k + sT0 x r Sd * (τ * Am ^ 2)) := by
    intro F hF hs q hq
    obtain ⟨g1, g2, g3⟩ := hbd F
    have g4 : 0 ≤ ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ :=
      inv_nonneg.2 (pow_nonneg (zero_le_one.trans g3) (A + 1))
    have g5 : ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ g3)
    have g6 : (0 : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) := by positivity
    have g7 : ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    have g8a : 0 ≤ (τ + sT0 x r Sd / U) * ∏ k, σ F k :=
      mul_nonneg (add_nonneg hτ.le (div_nonneg hT0 hU0.le)) (hP F)
    have g8b : 0 ≤ sT0 x r Sd * (τ * Am ^ 2) := mul_nonneg hT0 (mul_nonneg hτ.le (pow_nonneg hA0 2))
    have g8 := add_nonneg g8a g8b
    by_cases hG : (F, q) ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h
    · rw [if_pos hG, htm]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right g8)
      have g9 : ∏ j, sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h (F, q) j = bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q * ∏ k, σ F k :=
        prod_insR o _ _
      rw [g9, inv_pow]
      ring
    · rw [if_neg hG, zero_add]
      have g10 : (mn3 𝔐 o Jm δ i x ξ r B U h F).1 * ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ ≤
          (mn3 𝔐 o Jm δ i x ξ r B U h F).1 := mul_le_of_le_one_right g1 g5
      have g11 : ((2 : ℝ) ^ q)⁻¹ ^ (A + 1) * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q ≤ bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q :=
        mul_le_of_le_one_left (hb0 F q) g7
      have g12 := mul_le_mul g10 g11 (mul_nonneg g6 (hb0 F q)) g1
      by_cases hp : ∀ k, τ ≤ σ F k
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ (hP F)) (le_add_of_nonneg_right g8b)
        have hd0 : 0 ≤ sT0 x r Sd / U := div_nonneg hT0 hU0.le
        refine g12.trans ?_
        by_cases hb : τ ≤ bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q
        · -- the minimum is small
          have g13 : (mn3 𝔐 o Jm δ i x ξ r B U h F).1 < 1 / U := by
            by_contra g14
            exact hG (mem_filter.2 ⟨mem_product.2 ⟨hF, hq⟩, hs, hp, hb, not_lt.1 g14⟩)
          have g15 := mul_le_mul g13.le (hbT F q) (hb0 F q) (one_div_nonneg.2 hU0.le)
          have g16 : 1 / U * sT0 x r Sd = sT0 x r Sd / U := by rw [one_div, inv_mul_eq_div]
          rw [g16] at g15
          linarith
        · have g13 : (mn3 𝔐 o Jm δ i x ξ r B U h F).1 * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q ≤
              bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q := mul_le_of_le_one_left (hb0 F q) g2
          linarith [(not_le.1 hb).le]
      · obtain ⟨k, hk⟩ := not_forall.1 hp
        have g9 : ∏ k, σ F k ≤ τ * Am ^ 2 := prod_small (hσ F) (hA F hF) (not_le.1 hk).le
        have g13 : (mn3 𝔐 o Jm δ i x ξ r B U h F).1 * bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h F q ≤ sT0 x r Sd :=
          (mul_le_of_le_one_left (hb0 F q) g2).trans (hbT F q)
        exact (mul_le_mul (g12.trans g13) g9 (hP F) hT0).trans (le_add_of_nonneg_left g8a)
  -- the terms of the tested pairs are nonnegative
  have htm0 : ∀ p, 0 ≤ tm p := by
    intro p
    have g1 := hbd p.1
    have g9 : ∏ j, sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p j = bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h p.1 p.2 * ∏ k, σ p.1 k :=
      prod_insR o _ _
    rw [htm, g9]
    exact mul_nonneg (mul_nonneg (mul_nonneg g1.1 (inv_nonneg.2 (pow_nonneg (zero_le_one.trans g1.2.2) _))) (by positivity))
      (mul_nonneg (hb0 _ _) (hP _))
  have hif : ∀ p : (Fin 3 → Finset (Fin d')) × ℕ,
      0 ≤ if p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm p else 0 := fun p => by
    split_ifs
    · exact htm0 p
    · exact le_refl 0
  -- one triple
  obtain ⟨Er, hEr⟩ : ∃ Er, Er = I * (τ + sT0 x r Sd / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd := ⟨_, rfl⟩
  have hEr0 : 0 ≤ Er := by
    rw [hEr]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hτ.le (div_nonneg hT0 hU0.le)))
      (mul_nonneg (by positivity) hT0)
  have h2 : ∀ F ∈ fT 𝔐 Jm δ i x h, kE 𝔐 𝒢 o Jm δ i x Sd (A + 1) A I D ξ r B U h F * ∏ k, σ F k ≤
      cE3 (A + 1) A D * ∑ q ∈ range I, (if (F, q) ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm (F, q) else 0) +
        (cE3 (A + 1) A D * Er * ∏ k, σ F k + cE3 (A + 1) A D * (I * (sT0 x r Sd * (τ * Am ^ 2)))) := by
    intro F hF
    by_cases hs : suc 𝔐 Jm δ i x h F
    · obtain ⟨g1, g2, g3⟩ := hbd F
      have g4 : 0 ≤ ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ :=
        inv_nonneg.2 (pow_nonneg (zero_le_one.trans g3) (A + 1))
      have g5 : ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ g3)
      obtain ⟨M, hM⟩ : ∃ M, M = (mn3 𝔐 o Jm δ i x ξ r B U h F).1 * ((mn3 𝔐 o Jm δ i x ξ r B U h F).2 ^ (A + 1))⁻¹ :=
        ⟨_, rfl⟩
      have hM1 : M ≤ 1 := by
        rw [hM]
        exact mul_le_one₀ g2 g4 g5
      have g6 := kE_le (𝔐 := 𝔐) (𝒢 := 𝒢) (o := o) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U)
        (h := h) (Sd := Sd) (L₁ := A + 1) (A := A) (I := I) hD F
      rw [← hM] at g6
      have g7 := sum_le_sum (h1 F hF hs)
      rw [← hM, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add] at g7
      have g8 : M * (2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd) * ∏ k, σ F k ≤ 2 * ((2 : ℝ) ^ I)⁻¹ * sT0 x r Sd * ∏ k, σ F k :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (mul_nonneg (by positivity) hT0) hM1) (hP F)
      have g9 := mul_le_mul_of_nonneg_right g6 (hP F)
      have g10 := mul_le_mul_of_nonneg_left (add_le_add g7 g8) hK
      refine g9.trans (le_trans (le_of_eq ?_) (g10.trans (le_of_eq ?_)))
      · ring
      · rw [hEr]
        ring
    · have g1 : kE 𝔐 𝒢 o Jm δ i x Sd (A + 1) A I D ξ r B U h F = 0 := if_neg hs
      rw [g1, zero_mul]
      exact add_nonneg (mul_nonneg hK (sum_nonneg fun q _ => hif (F, q))) (add_nonneg (mul_nonneg (mul_nonneg hK hEr0) (hP F))
        (mul_nonneg hK (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT0 (mul_nonneg hτ.le (pow_nonneg hA0 2))))))
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, ← hEr]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) (add_le_add (le_refl _) (le_of_eq (mul_comm _ _)))
  -- the tested pairs
  have hsub : fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ⊆ fT 𝔐 Jm δ i x h ×ˢ range I := filter_subset _ _
  have h5 : ∑ F ∈ fT 𝔐 Jm δ i x h, ∑ q ∈ range I,
      (if (F, q) ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm (F, q) else 0) =
      ∑ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h, tm p := by
    rw [← sum_product' (fT 𝔐 Jm δ i x h) (range I)
      fun F q => if (F, q) ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm (F, q) else 0]
    have h6 : ∑ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h,
        (if p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm p else 0) =
        ∑ p ∈ fT 𝔐 Jm δ i x h ×ˢ range I, (if p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h then tm p else 0) :=
      sum_subset hsub fun p _ hp => if_neg hp
    refine h6.symm.trans ?_
    exact sum_congr rfl fun p hp => if_pos hp
  rw [h5, ← sum_fiberwise_of_maps_to ht]
  refine sum_le_sum fun ty _ => ?_
  have hmem : ∀ p ∈ (fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h).filter fun p => tyT 𝔐 Jm δ i x h p.1 = ty,
      p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h := fun p hp => (mem_filter.1 hp).1
  have hpos : ∀ p ∈ fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h, (∀ j, 0 < sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h p j) ∧
      0 < (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1 := fun p hp => by
    obtain ⟨_, _, h6, h7, h8⟩ := mem_filter.1 hp
    refine ⟨fun j => ?_, lt_of_lt_of_le (one_div_pos.2 hU0) h8⟩
    unfold sg3
    rcases role_cases o j with rfl | ⟨k, rfl⟩
    · rw [ins_o]
      exact lt_of_lt_of_le hτ h7
    · rw [ins_s]
      exact lt_of_lt_of_le hτ (h6 k)
  rw [sum_congr rfl fun p _ => htm p]
  exact bin_sum ((fG3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h).filter fun p => tyT 𝔐 Jm δ i x h p.1 = ty)
    (sg3 𝔐 𝒢 o Jm δ i x Sd ξ r B σ h) (fun p => (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1)
    (fun p => (mn3 𝔐 o Jm δ i x ξ r B U h p.1).2) (fun p => (2 : ℝ) ^ p.2) (fun p hp => (hpos p (hmem p hp)).1)
    (fun p hp => ⟨(hpos p (hmem p hp)).2, (hbd p.1).2.1⟩) (fun p _ => (hbd p.1).2.2) (fun p _ => one_le_pow₀ one_le_two)
    (A + 1) 𝓔 𝓑 (fun p hp => hE p (hmem p hp)) fun p hp => hB p (hmem p hp)

/-! ### The label tuples -/

/-- The label tuple of a component triple: the representatives in the core roles and a dummy label in the side role. -/
def lb3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (h : ℕ)
    (F : Fin 3 → Finset (Fin d')) : Fin 4 → Fin d' :=
  ins o (Classical.arbitrary (Fin d')) fun k => rF (𝔐 k) Jm δ i h x (F k)

/-- The label tuples of one type, bin and band. -/
def lblT3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (i : ℕ) (x : ℝ) (Sd : ℝ → ℂ)
    (ξ : Fin d → ℝ) (r B U τ : ℝ) (I : ℕ) (σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) (ty : Fin 3 → ℤ × ℤ)
    (e : Fin 4 → ℤ) (b : Band) : Finset (Fin 4 → Fin d') :=
  (fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b).image fun p => lb3 𝔐 o Jm δ i x h p.1

section Labels

variable {τ : ℝ} {I : ℕ} {σ : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ} {ty : Fin 3 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band}

/-- The shell of a pair is determined by its band. -/
theorem fB3_shell {p : (Fin 3 → Finset (Fin d')) × ℕ} (hp : p ∈ fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b) :
    p.2 = b.2.2 := by
  obtain ⟨_, _, h1⟩ := mem_filter.1 hp
  have h2 : (bx ((2 : ℝ) ^ p.2)).toNat = b.2.2 := congrArg (fun b : Band => b.2.2) h1
  rw [bx_pow, Int.toNat_natCast] at h2
  exact h2

/-- **The number of label tuples is the count in (33).** -/
theorem lblT3_card : (lblT3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b).card =
    (fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b).card := by
  have h1 : ∀ p ∈ fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b, p.1 ∈ fT 𝔐 Jm δ i x h ∧ suc 𝔐 Jm δ i x h p.1 :=
    fun p hp => by
      have h2 := mem_filter.1 (mem_filter.1 (mem_filter.1 hp).1).1
      exact ⟨(mem_product.1 h2.1).1, h2.2.1⟩
  have hi : Set.InjOn (fun p : (Fin 3 → Finset (Fin d')) × ℕ => lb3 𝔐 o Jm δ i x h p.1)
      (fB3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b : Set ((Fin 3 → Finset (Fin d')) × ℕ)) := by
    intro p hp p' hp' heq
    have g1 := h1 p (mem_coe.1 hp)
    have g2 := h1 p' (mem_coe.1 hp')
    have g3 : p.1 = p'.1 := rep_inj g1.1 g2.1 g1.2 g2.2 (funext fun k => by
      have g4 : lb3 𝔐 o Jm δ i x h p.1 (o.succAbove k) = lb3 𝔐 o Jm δ i x h p'.1 (o.succAbove k) :=
        congrFun heq (o.succAbove k)
      unfold lb3 at g4
      rw [ins_s, ins_s] at g4
      exact g4)
    have g5 : p.2 = p'.2 := (fB3_shell (mem_coe.1 hp)).trans (fB3_shell (mem_coe.1 hp')).symm
    exact Prod.ext g3 g5
  exact card_image_of_injOn hi

/-- The frequencies of the label tuples. -/
def fr3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (o : Fin 4) (x : ℝ) : Fin 4 → Fin d' → ℝ :=
  ins o (fun _ => 0) fun k a => (𝔐 k).slope a * x + (𝔐 k).offset a

theorem fr3_s (k : Fin 3) (a : Fin d') : fr3 𝔐 o x (o.succAbove k) a = (𝔐 k).slope a * x + (𝔐 k).offset a := by
  unfold fr3
  rw [ins_s]

/-- **The label tuples pass the test of the second frequency** with the parameters of their band. -/
theorem lblT3_three (hU : 1 ≤ U) {a : Fin 4 → Fin d'} (ha : a ∈ lblT3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b)
    {v : Fin 4 → ℝ} (hv : ∀ k, v (o.succAbove k) = fr3 𝔐 o x (o.succAbove k) (a (o.succAbove k))) :
    ∃ m : Fin d → ℤ, progressionShiftBound m B ∧
      muB b ≤ |r * (∑ j : Fin 4, ((j.val : ℝ) - (o.val : ℝ)) * v j + progressionShift m ξ)| ∧
        |r * (∑ j : Fin 4, ((j.val : ℝ) - (o.val : ℝ)) * v j + progressionShift m ξ)| ≤ nuB b := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
  obtain ⟨hp1, _, hb⟩ := mem_filter.1 hp
  obtain ⟨_, _, _, _, hmu⟩ := mem_filter.1 (mem_filter.1 hp1).1
  have hvg : ∀ k, v (o.succAbove k) = gT 𝔐 Jm δ i x h p.1 k := fun k => by
    rw [hv k, fr3_s]
    unfold lb3
    rw [ins_s]
    rfl
  have hU0 : 0 < 1 / U := one_div_pos.2 (by linarith)
  have hmu0 := lt_of_lt_of_le hU0 hmu
  have hbd := mn3_bd (𝔐 := 𝔐) (o := o) (Jm := Jm) (δ := δ) (i := i) (x := x) (ξ := ξ) (r := r) (B := B) (U := U) (h := h) p.1
  by_cases H : ∃ m₀, Ref3 ξ r (tS o (gT 𝔐 Jm δ i x h p.1)) B U m₀
  swap
  · have h1 : mn3 𝔐 o Jm δ i x ξ r B U h p.1 = (0, 1) := dif_neg H
    rw [h1] at hmu0
    exact absurd hmu0 (lt_irrefl _)
  have h2 : mn3 𝔐 o Jm δ i x ξ r B U h p.1 =
      (min 1 |tT3 𝔐 o Jm δ i x ξ r h p.1 H.choose|, nu1 (tT3 𝔐 o Jm δ i x ξ r h p.1 H.choose)) := dif_pos H
  have hT : ∑ j : Fin 4, ((j.val : ℝ) - (o.val : ℝ)) * v j = tS o (gT 𝔐 Jm δ i x h p.1) := by
    unfold tS
    refine (Fin.sum_univ_succAbove (fun j : Fin 4 => ((j.val : ℝ) - (o.val : ℝ)) * v j) o).trans ?_
    show ((o.val : ℝ) - (o.val : ℝ)) * v o + ∑ k : Fin 3, (((o.succAbove k).val : ℝ) - (o.val : ℝ)) * v (o.succAbove k) = _
    rw [sub_self, zero_mul, zero_add]
    exact sum_congr rfl fun k _ => by rw [hvg]
  refine ⟨H.choose, H.choose_spec.bm, ?_, ?_⟩
  · rw [hT]
    have h3 := band_lo hmu0 hbd.2.1
    have h4 : muB b = tw (-(((-bx (mn3 𝔐 o Jm δ i x ξ r B U h p.1).1).toNat : ℕ) : ℝ)) := by
      rw [← hb]
      rfl
    rw [← h4, h2] at h3
    exact h3.trans (min_le_right _ _)
  · rw [hT]
    have h3 := band_hi hbd.2.2
    have h4 : nuB b = tw ((((bx (mn3 𝔐 o Jm δ i x ξ r B U h p.1).2).toNat : ℕ) : ℝ) + 1) := by
      rw [← hb]
      rfl
    rw [← h4, h2] at h3
    exact (le_max_right _ _).trans h3

/-- **The shell of a label tuple** carries at least the square of the lower end of its amplitude bin. -/
theorem lblT3_shell (hτ : 0 < τ) {θ : ℝ} (hSd : Measurable Sd) (hσs : SideF (fun u => Sd (x + r * u)) θ) {a : Fin 4 → Fin d'}
    (ha : a ∈ lblT3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b) {Q : ℝ}
    (hQ : Q = ∑ k, fr3 𝔐 o x (o.succAbove k) (a (o.succAbove k))) :
    tw (e o : ℝ) ^ 2 ≤ ∫ ρ, wmass ξ r Q B (2 ^ b.2.2) (cS16 (sdA 𝒢 o x r Sd ρ)) ∂(ofs d) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
  have hsh := fB3_shell hp
  obtain ⟨hp1, he, _⟩ := mem_filter.1 hp
  obtain ⟨_, _, _, h7, _⟩ := mem_filter.1 (mem_filter.1 hp1).1
  have hQg : Q = ∑ k, gT 𝔐 Jm δ i x h p.1 k := by
    rw [hQ]
    refine sum_congr rfl fun k _ => ?_
    rw [fr3_s]
    unfold lb3
    rw [ins_s]
    rfl
  have h1 : e o = bx (bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h p.1 p.2) := by
    rw [← he]
    show bx (ins o (bT 𝔐 𝒢 o Jm δ i x Sd ξ r B h p.1 p.2) (σ p.1) o) = _
    rw [ins_o]
  have h2 := (bin_exp (lt_of_lt_of_le hτ h7)).1
  rw [← h1] at h2
  have h3 := pow_le_pow_left₀ (tw_pos _).le h2 2
  unfold bT at h3
  rw [bL_sq hSd hσs, hsh, ← hQg] at h3
  exact h3

/-- **Equation (25) for the label tuples** at two cells of one path, in a core role. -/
theorem lblT3_sep {ϑ : Fin d → ℝ} {ξ' : Fin d → ℝ} {r' B' : ℝ} {i' s s' : ℕ} (hs : s ≤ Sc.tb i) (hs' : s' ≤ Sc.tb i')
    {Sd' : ℝ → ℂ} {σ' : (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ} {a a' : Fin 4 → Fin d'}
    (ha : a ∈ lblT3 𝔐 𝒢 o Jm δ i x Sd ξ r B U τ I σ h ty e b)
    (ha' : a' ∈ lblT3 𝔐 𝒢 o Jm δ i' x Sd' ξ' r' B' U τ I σ' h ty e b) (k : Fin 3) (hd : (𝔐 k).dim = d)
    (hϑ : ∀ q, ϑ (Fin.cast hd q) = (𝔐 k).theta q)
    (hslow : ∀ q, (q = i ∨ q = i') → ∀ m ∈ ((𝔐 k).sy x).list q, |(𝔐 k).slope m| * gs w (Sc.vb q) ^ 2 ≤ (𝔐 k).Xi / 4)
    (hne : a (o.succAbove k) ≠ a' (o.succAbove k)) (n : Fin d → ℤ) (hn : progressionShiftBound n (((𝔐 k).A0 : ℝ) ^ (h + 1))) :
    (𝔐 k).Xi / 2 * max (1 / gs w s) (1 / gs w s') <
      |fr3 𝔐 o x (o.succAbove k) (a (o.succAbove k)) - fr3 𝔐 o x (o.succAbove k) (a' (o.succAbove k)) +
        progressionShift n (xiv ϑ h)| := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
  obtain ⟨p', hp', rfl⟩ := mem_image.1 ha'
  obtain ⟨g1, g2⟩ := mem_filter.1 (mem_filter.1 hp).1
  obtain ⟨g1', g2'⟩ := mem_filter.1 (mem_filter.1 hp').1
  obtain ⟨g3, g4, _⟩ := mem_filter.1 g1
  obtain ⟨g3', g4', _⟩ := mem_filter.1 g1'
  obtain ⟨F, q⟩ := p
  obtain ⟨F', q'⟩ := p'
  obtain ⟨t, _, rfl⟩ := mem_image.1 (mem_product.1 g3).1
  obtain ⟨t', _, rfl⟩ := mem_image.1 (mem_product.1 g3').1
  obtain ⟨m, _, m2, m3, m4, m5, m6⟩ := suc_data (𝔐 k) (g4 k)
  obtain ⟨m', _, m2', m3', m4', m5', m6'⟩ := suc_data (𝔐 k) (g4' k)
  have t1 : tyF (𝔐 k) Jm δ i h x (((𝔐 k).sy x).F i h (t k)) = ty k := congrFun g2 k
  have t2 : tyF (𝔐 k) Jm δ i' h x (((𝔐 k).sy x).F i' h (t' k)) = ty k := congrFun g2' k
  rw [t1] at m5 m6
  rw [t2] at m5' m6'
  have e1 : lb3 𝔐 o Jm δ i x h (cT 𝔐 i x h t) (o.succAbove k) = rF (𝔐 k) Jm δ i h x (((𝔐 k).sy x).F i h (t k)) :=
    ins_s o _ _ k
  have e2 : lb3 𝔐 o Jm δ i' x h (cT 𝔐 i' x h t') (o.succAbove k) = rF (𝔐 k) Jm δ i' h x (((𝔐 k).sy x).F i' h (t' k)) :=
    ins_s o _ _ k
  have hne' : rF (𝔐 k) Jm δ i h x (((𝔐 k).sy x).F i h (t k)) ≠ rF (𝔐 k) Jm δ i' h x (((𝔐 k).sy x).F i' h (t' k)) := by
    intro e3
    exact hne (e1.trans (e3.trans e2.symm))
  show (𝔐 k).Xi / 2 * max (1 / gs w s) (1 / gs w s') <
    |fr3 𝔐 o x (o.succAbove k) (lb3 𝔐 o Jm δ i x h (cT 𝔐 i x h t) (o.succAbove k)) -
      fr3 𝔐 o x (o.succAbove k) (lb3 𝔐 o Jm δ i' x h (cT 𝔐 i' x h t') (o.succAbove k)) + progressionShift n (xiv ϑ h)|
  rw [e1, e2, fr3_s, fr3_s]
  exact sep_path' (K := Kc (𝔐 k) Jm δ x) hd hϑ hs hs' m2 m2' m3 m3' m4 m4' m5 m5' hslow m6 m6' hne' n hn

end Labels

/-! ### All scales of a path -/

/-- The square integral of a side argument on its normalized cell, with the constant of Parseval. -/
def sz3 (x r : ℝ) (Sd : ℝ → ℂ) : ℝ := 16 * ∫ u, ‖Sd (x + r * u)‖ ^ 2

theorem sz3_nonneg (x r : ℝ) (Sd : ℝ → ℂ) : 0 ≤ sz3 x r Sd :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

/-- **The label tuples along the path of `x`**, three core roles; `Sd s` is the side argument of the actual cell of depth `s`. -/
def lblP3 (𝔐 : Fin 3 → MData Sc d' Prim l w) (𝒢 : Gau d) (o : Fin 4) (Jm : ℕ) (δ : ℝ) (blk : ℕ → ℕ) (ac : ℕ → Prop)
    (S : Finset ℕ) (x : ℝ) (Sd : ℕ → ℝ → ℂ) (ξ : Fin d → ℝ) (B U τ : ℝ) (I : ℕ)
    (σ : ℕ → (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ) (h : ℕ) (ty : Fin 3 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) : Lbl d' where
  core := univ.erase o
  f := fr3 𝔐 o x
  scl := S
  Tp := fun s => (lblT3 𝔐 𝒢 o Jm δ (blk s) x (Sd s) ξ (gs w s) B U τ I (σ s) h ty e b).filter fun _ => ac s
  bS := fun s => if ac s then sz3 x (gs w s) (Sd s) / tw (e o : ℝ) ^ 2 else 0

/-- **The label tuples of (33) satisfy the hypotheses of Proposition 9.2**, three core roles. -/
theorem lblP3_ok {blk : ℕ → ℕ} {ac : ℕ → Prop} {S : Finset ℕ} {ϑ : Fin d → ℝ} {Sd : ℕ → ℝ → ℂ} {θ : ℕ → ℝ} {τ : ℝ} {I : ℕ}
    {σ : ℕ → (Fin 3 → Finset (Fin d')) → Fin 3 → ℝ} {h' A₀ Hh : ℕ} {ty : Fin 3 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band}
    {Ξ T Qb : ℝ} (hw : 0 < w) (hU : 1 ≤ U) (hB1 : 1 ≤ B) (hQb : 288 * B ≤ Qb) (hτ : 0 < τ)
    -- the common data of the three core roles
    (hΞ : ∀ k, (𝔐 k).Xi = Ξ) (hA : ∀ k, (𝔐 k).A0 = A₀) (hd : ∀ k, ∃ hd : (𝔐 k).dim = d, ∀ q, ϑ (Fin.cast hd q) = (𝔐 k).theta q)
    (hlow : ∀ s ∈ S, ac s → Sc.vb (blk s) ≤ s) (hhi : ∀ s ∈ S, ac s → s ≤ Sc.tb (blk s))
    (hslow : ∀ k, ∀ s ∈ S, ac s → ∀ m ∈ ((𝔐 k).sy x).list (blk s), |(𝔐 k).slope m| * gs w (Sc.vb (blk s)) ^ 2 ≤ (𝔐 k).Xi / 4)
    -- the side arguments
    (hSd : ∀ s ∈ S, ac s → Measurable (Sd s)) (hσs : ∀ s ∈ S, ac s → SideF (fun u => Sd s (x + gs w s * u)) (θ s))
    -- nonexceptional primaries, equation (23)
    (hex : ∀ s ∈ S, ac s → ∀ q, ¬ (𝔐 0).exc (blk s) q → ∃ (κ : ℕ) (θv : Fin κ → ℝ), Tiny.sepC (Fin κ ⊕ Fin d) Hh ≤ T ∧
      Tiny.Gap Hh T (gs w (Sc.vb (blk s))) (gs w (Sc.tb (blk s))) (Sum.elim θv ϑ))
    -- the parameters
    (hT : 0 < T) (hH : 6 ^ h' * 36 ≤ Hh) (hBH : B ≤ Hh) (hQH : Qb ≤ Hh) (hμT : 1000 < muB b * T)
    (hνT : 1000 * (4 * nuB b) < T) (hΛ : 6 * (2 : ℝ) ^ b.2.2 + 2 * nuB b ≤ Ξ / 2) (hlag : h' + 2 ≤ h)
    (hQE : 6 ^ (h - (h' + 2)) * Qb ≤ (A₀ : ℝ) ^ (h + 1)) :
    (lblP3 𝔐 𝒢 o Jm δ blk ac S x Sd (xiv ϑ h') B U τ I σ h ty e b).Ok w ϑ h h' Ξ ((A₀ : ℝ) ^ (h + 1)) (muB b) (nuB b) B Qb := by
  obtain ⟨𝓛, h𝓛⟩ : ∃ 𝓛, 𝓛 = lblP3 𝔐 𝒢 o Jm δ blk ac S x Sd (xiv ϑ h') B U τ I σ h ty e b := ⟨_, rfl⟩
  have hcore : 𝓛.core = univ.erase o := by rw [h𝓛]; rfl
  have hf : 𝓛.f = fr3 𝔐 o x := by rw [h𝓛]; rfl
  have hscl : 𝓛.scl = S := by rw [h𝓛]; rfl
  have hTp : ∀ s, 𝓛.Tp s =
      (lblT3 𝔐 𝒢 o Jm δ (blk s) x (Sd s) (xiv ϑ h') (gs w s) B U τ I (σ s) h ty e b).filter fun _ => ac s := fun s => by
    rw [h𝓛]
    rfl
  have hbS : ∀ s, 𝓛.bS s = if ac s then sz3 x (gs w s) (Sd s) / tw (e o : ℝ) ^ 2 else 0 := fun s => by
    rw [h𝓛]
    rfl
  rw [← h𝓛]
  have hco : ∀ k, o.succAbove k ∈ 𝓛.core := fun k => by
    rw [hcore]
    exact mem_erase.2 ⟨Fin.succAbove_ne o k, mem_univ _⟩
  have hoc : o ∉ 𝓛.core := by
    rw [hcore]
    exact notMem_erase o univ
  have hrole : ∀ j ∈ 𝓛.core, ∃ k, j = o.succAbove k := fun j hj => by
    rw [hcore] at hj
    exact role_ne (ne_of_mem_erase hj)
  have hval : ∀ (a : Fin 4 → Fin d') (k : Fin 3),
      𝓛.val a (o.succAbove k) = fr3 𝔐 o x (o.succAbove k) (a (o.succAbove k)) := fun a k => by
    rw [val_core (hco k), hf]
  have hlo : ∀ q : Fin 4, 𝓛.core = univ.erase q → q = o := by
    intro q h1
    by_contra h2
    have h3 : q ∈ 𝓛.core := by
      rw [hcore]
      exact mem_erase.2 ⟨h2, mem_univ q⟩
    rw [h1] at h3
    exact notMem_erase q univ h3
  have hΞ0 : 0 < Ξ := by
    rw [← hΞ 0]
    exact (𝔐 0).Xi_pos
  have hE0 : (0 : ℝ) ≤ (A₀ : ℝ) ^ (h + 1) := pow_nonneg (Nat.cast_nonneg _) _
  -- the dummy label
  have hdum : ∀ s, ∀ a ∈ 𝓛.Tp s, a o = Classical.arbitrary (Fin d') := by
    intro s a ha
    rw [hTp] at ha
    obtain ⟨p, _, rfl⟩ := mem_image.1 (mem_filter.1 ha).1
    exact ins_o o _ _
  -- equation (25)
  have h25 : ∀ j ∈ 𝓛.core, ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ 𝓛.Tp s, ∀ a' ∈ 𝓛.Tp t, a j ≠ a' j →
      ∀ n : Fin d → ℤ, progressionShiftBound n ((A₀ : ℝ) ^ (h + 1)) →
        Ξ / 2 * max (1 / gs w s) (1 / gs w t) < |𝓛.f j (a j) - 𝓛.f j (a' j) + progressionShift n (xiv ϑ h)| := by
    intro j hj s hs t ht a ha a' ha' hne n hn
    obtain ⟨k, rfl⟩ := hrole j hj
    obtain ⟨hdj, hϑj⟩ := hd k
    rw [hTp] at ha ha'
    obtain ⟨ha, hcs⟩ := mem_filter.1 ha
    obtain ⟨ha', hct⟩ := mem_filter.1 ha'
    have h1 := lblT3_sep (hhi s hs hcs) (hhi t ht hct) ha ha' k hdj hϑj (fun q hq m hm => by
      rcases hq with h2 | h2
      · rw [h2] at hm ⊢
        exact hslow k s hs hcs m hm
      · rw [h2] at hm ⊢
        exact hslow k t ht hct m hm) hne n (by
      rw [hA k]
      exact hn)
    rw [hΞ k] at h1
    rw [hf]
    exact h1
  -- the test of the second frequency
  have h3 : ∀ s, ∀ a ∈ 𝓛.Tp s, ∃ m : Fin d → ℤ, progressionShiftBound m B ∧
      muB b ≤ |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (o.val : ℝ)) * 𝓛.val a j + progressionShift m (xiv ϑ h'))| ∧
        |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (o.val : ℝ)) * 𝓛.val a j + progressionShift m (xiv ϑ h'))| ≤ nuB b := by
    intro s a ha
    rw [hTp] at ha
    exact lblT3_three hU (mem_filter.1 ha).1 (hval a)
  refine
    { cores := Or.inr ⟨o, hcore⟩
      w0 := hw
      Ξ0 := hΞ0
      E0 := hE0
      μ0 := muB_pos b
      μ1 := muB_le b
      ν1 := one_le_nuB b
      B1 := hB1
      lag := hlag
      QE := hQE
      side := ?_
      h25 := ?_
      four := ?_
      three := ?_
      gap := ?_
      b0 := ?_
      inc := ?_ }
  · intro j hj s _ t _ a ha a' ha'
    have h1 : j = o := by
      by_contra h2
      refine hj ?_
      rw [hcore]
      exact mem_erase.2 ⟨h2, mem_univ j⟩
    rw [h1, hdum s a ha, hdum t a' ha']
  · intro j hj s hs t ht
    rw [hscl] at hs ht
    exact h25 j hj s hs t ht
  · intro h1
    refine absurd ?_ hoc
    rw [h1]
    exact mem_univ o
  · intro q hq s _ a ha
    rw [hlo q hq]
    exact h3 s a ha
  · -- a tested tuple supplies a nonexceptional primary
    intro s hs hne
    rw [hscl] at hs
    obtain ⟨a, ha⟩ := hne
    rw [hTp] at ha
    obtain ⟨ha, hcs⟩ := mem_filter.1 ha
    obtain ⟨p, hp, _⟩ := mem_image.1 ha
    obtain ⟨g3, g4, _⟩ := mem_filter.1 (mem_filter.1 (mem_filter.1 hp).1).1
    obtain ⟨F, q'⟩ := p
    obtain ⟨t, _, rfl⟩ := mem_image.1 (mem_product.1 g3).1
    obtain ⟨m, _, m2, m3, _⟩ := suc_data (𝔐 0) (g4 0)
    obtain ⟨q, hq⟩ := good_prim m2 m3
    obtain ⟨κ, θv, hTs, hgap⟩ := hex s hs hcs q hq
    have h1 := (gap_prim (gs_pos hw _) (gs_anti hw (Sc.vbtb (blk s))) hTs hT hgap hH hBH hQH).2 (gs w s) (muB b) (4 * nuB b)
      (gs_anti hw (hhi s hs hcs)) (gs_anti hw (hlow s hs hcs)) hμT hνT
    exact h1
  · intro s _
    rw [hbS]
    split_ifs
    · exact div_nonneg (sz3_nonneg _ _ _) (sq_nonneg _)
    · exact le_refl 0
  · -- the incidence budget
    intro q hq s hs j hj a₀
    rw [hscl] at hs
    by_cases hcs : ac s
    swap
    · have h1 : (𝓛.Tp s).filter (fun t => t j = a₀) = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => ?_
        have h2 := (mem_filter.1 ht).1
        rw [hTp] at h2
        exact hcs (mem_filter.1 h2).2
      rw [h1, card_empty, Nat.cast_zero, hbS, if_neg hcs]
    rw [hbS, if_pos hcs]
    have hm := mass_int (𝒢 := 𝒢) (o := o) (hSd s hs hcs) (hσs s hs hcs)
    have hsum : ∀ a : Fin 4 → Fin d', ∑ j, 𝓛.val a j = ∑ k, fr3 𝔐 o x (o.succAbove k) (a (o.succAbove k)) := by
      intro a
      refine (Fin.sum_univ_succAbove (𝓛.val a) o).trans ?_
      rw [val_side hoc, zero_add]
      exact sum_congr rfl fun k _ => hval a k
    refine side_inc (𝓛 := 𝓛) (ofs d) hcore hw hΞ0.le (by linarith) hQb hlag hQE hΛ (fun a ha a' ha' => by
        rw [hdum s a ha, hdum s a' ha'])
      (fun j hj a ha a' ha' => h25 j hj s hs s hs a ha a' ha') (fun j hj a ha a' ha' heq => ?_) (fun a ha => by
        obtain ⟨m, g1, _, g2⟩ := h3 s a ha
        exact ⟨m, g1, g2⟩) (c := fun ρ => cS16 (sdA 𝒢 o x (gs w s) (Sd s) ρ))
      (fun ρ => (side_parseval (sdA_sideF (𝒢 := 𝒢) (l := o) (hSd s hs hcs) (hσs s hs hcs) ρ)).summable)
      (pow_pos (tw_pos (e o : ℝ)) 2) (fun a _ => wm_int (hSd s hs hcs) (hσs s hs hcs)) hm.1 (fun a ha => ?_) hm.2 hj a₀
    · -- different labels have different frequencies
      by_contra hne
      have h1 := h25 j hj s hs s hs a ha a' ha' hne 0 fun k => by
        rw [Pi.zero_apply, Int.cast_zero, abs_zero]
        exact hE0
      have h2 : progressionShift (0 : Fin d → ℤ) (xiv ϑ h) = 0 := by
        unfold progressionShift
        exact sum_eq_zero fun k _ => by rw [Pi.zero_apply, Int.cast_zero, zero_mul]
      rw [heq, h2, sub_self, zero_add, abs_zero] at h1
      have h4 : 0 < max (1 / gs w s) (1 / gs w s) := lt_max_of_lt_left (one_div_pos.2 (gs_pos hw s))
      exact absurd h1 (not_lt.2 (mul_nonneg (half_pos hΞ0).le h4.le))
    · -- the shells
      rw [hTp] at ha
      exact lblT3_shell hτ (hSd s hs hcs) (hσs s hs hcs) (mem_filter.1 ha).1 (hsum a)

end

end TrilinearHilbert.Manuscript.Core
