/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Lemma7_1
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6
import TrilinearHilbert.Section08.Lemma8_7_and_8_8

/-!
# Proposition 8.9 (pp. 72-73): square energy of the linear side

## Contents

1. Proposition 8.9 (pp. 72-73): chains of side components
2. Proposition 8.9 (pp. 72-73): the events of one group and their levels
3. Proposition 8.9 (pp. 72-73): Lemma 8.7 for the events of one group
4. Proposition 8.9 (pp. 72-73): square energy of the linear side
-/

/-!
# Proposition 8.9 (pp. 72-73): chains of side components

`chain_bound` applies Lemma 8.6 to a chain of side modes `m 0, m 1, …` at increasing blocks `i 0 < i 1 < …` along one
path, where consecutive modes are connected in the later minimal PRE graph.  The primary sets of the PRE and CURRENT
components satisfy the inclusions of Lemma 8.6, since every earlier CURRENT edge persists in the later PRE graph.  The
bad heights of a side mode are the bad heights of Lemma 8.6 with `β = 1/10`.
-/

namespace TrilinearHilbert.Manuscript.Components

open Finset
open scoped Classical

noncomputable section

variable {Mode Prim : Type*} {S : System Mode Prim}

theorem prims_sub {Q : Finset Mode} {i : ℕ} (hQ : Q ⊆ S.list i) : S.prims Q ⊆ S.prims (S.list i) :=
  image_subset_image hQ

theorem E_sub (i h : ℕ) (m : Mode) : S.E i h m ⊆ S.list i := filter_subset _ _

theorem F_sub (i h : ℕ) (m : Mode) : S.F i h m ⊆ S.list i := filter_subset _ _

/-- **A height which is not good is bad in the sense of Lemma 8.6.** -/
theorem bad_of_not_good {i h : ℕ} {m : Mode} (hm : m ∈ S.list i) (hbad : ¬ S.Good i h m) :
    h < S.lag ∨ flog (S.prims (S.E i (h - S.lag) m)).card ≠ flog (S.prims (S.F i h m)).card ∨
      (1 / 10 : ℝ) < ((((S.prims (S.list i)).filter (S.exc i) ∪
        (S.prims (S.list i)).filter fun q => ¬ S.HeightGood i h q) ∩ S.prims (S.F i h m)).card : ℝ) /
          (S.prims (S.F i h m)).card := by
  by_cases h1 : h < S.lag
  · exact Or.inl h1
  refine Or.inr ?_
  by_cases h2 : flog (S.prims (S.E i (h - S.lag) m)).card = flog (S.prims (S.F i h m)).card
  swap
  · exact Or.inl h2
  refine Or.inr ?_
  have h3 : ¬ 9 * (S.prims (S.F i h m)).card ≤ 10 * (S.goodPrims i h m).card := fun h4 =>
    hbad ⟨not_lt.1 h1, h2, h4⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((S.prims (S.list i)).filter (S.exc i) ∪
      (S.prims (S.list i)).filter fun q => ¬ S.HeightGood i h q) ∩ S.prims (S.F i h m) := ⟨_, rfl⟩
  have h5 : S.prims (S.F i h m) ⊆ S.goodPrims i h m ∪ Z := by
    intro q hq
    have hq' : q ∈ S.prims (S.list i) := prims_sub (F_sub i h m) hq
    by_cases h6 : S.exc i q
    · refine mem_union_right _ ?_
      rw [hZ]
      exact mem_inter.2 ⟨mem_union_left _ (mem_filter.2 ⟨hq', h6⟩), hq⟩
    · by_cases h7 : S.HeightGood i h q
      · exact mem_union_left _ (mem_filter.2 ⟨hq, h6, h7⟩)
      · refine mem_union_right _ ?_
        rw [hZ]
        exact mem_inter.2 ⟨mem_union_right _ (mem_filter.2 ⟨hq', h7⟩), hq⟩
  have h8 : (S.prims (S.F i h m)).card ≤ (S.goodPrims i h m).card + Z.card :=
    (card_le_card h5).trans (card_union_le _ _)
  have h9 : 0 < (S.prims (S.F i h m)).card :=
    card_pos.2 ⟨S.prim m, mem_image_of_mem _ (self_mem_comp _ hm)⟩
  rw [← hZ, lt_div_iff₀ (by exact_mod_cast h9)]
  have h10 : (S.prims (S.F i h m)).card < 10 * Z.card := by omega
  have h11 : ((S.prims (S.F i h m)).card : ℝ) < 10 * (Z.card : ℝ) := by exact_mod_cast h10
  linarith

/-- **The length of a chain of side modes.** -/
theorem chain_bound {J N : ℕ} {δ M A B : ℝ} (i : ℕ → ℕ) (m : ℕ → Mode) (hN : 1 ≤ N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hlag : 1 ≤ S.lag) (hlagJ : S.lag ≤ J) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hinc : ∀ k, k + 1 < N → i k < i (k + 1)) (hmem : ∀ k < N, m k ∈ S.list (i k))
    (hside : ∀ k < N, ¬ S.Core J δ (i k) (m k))
    -- consecutive modes are connected in the later minimal PRE graph
    (hlink : ∀ k, k + 1 < N → Conn (S.list (i (k + 1))) (S.pre (i (k + 1)) 0) (m k) (m (k + 1)))
    -- every earlier CURRENT edge persists in the later PRE graph
    (hcp : ∀ k, k + 1 < N → ∀ h a b, S.cur (i k) h a b → S.pre (i (k + 1)) h a b)
    (hcard : ∀ k < N, ((S.prims (S.list (i k))).card : ℝ) ≤ M)
    -- Lemma 8.2: every primary is exceptional at most `B` times
    (hexc : ∀ (q : Prim) (T : Finset ℕ), T ⊆ (range N).image i → (∀ j ∈ T, S.exc j q) → (T.card : ℝ) ≤ B)
    -- Lemma 8.3: a nonexceptional primary is height-bad at most `A` times
    (hhg : ∀ k < N, ∀ q, ¬ S.exc (i k) q →
      (((range (J + 1)).filter fun h => ¬ S.HeightGood (i k) h q).card : ℝ) ≤ A)
    (hJ : 2 * ((S.lag : ℝ) * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * A * harm ⌊M⌋₊) / δ ≤
      (J : ℝ) + 1) :
    (N : ℝ) < 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) := by
  -- the blocks are strictly increasing
  have hlt : ∀ n k, k + (n + 1) < N → i k < i (k + (n + 1)) := by
    intro n
    induction n with
    | zero => exact fun k hk => hinc k hk
    | succ n ih =>
      intro k hk
      exact (ih k (by omega)).trans (hinc (k + (n + 1)) hk)
  have hinj : ∀ k < N, ∀ k' < N, i k = i k' → k = k' := by
    intro k hk k' hk' e
    rcases lt_trichotomy k k' with h | h | h
    · obtain ⟨n, rfl⟩ : ∃ n, k' = k + (n + 1) := ⟨k' - k - 1, by omega⟩
      exact absurd e (hlt n k hk').ne
    · exact h
    · obtain ⟨n, rfl⟩ : ∃ n, k = k' + (n + 1) := ⟨k - k' - 1, by omega⟩
      exact absurd e.symm (hlt n k' hk).ne
  have hEM : ∀ k < N, ∀ Q : Finset Mode, Q ⊆ S.list (i k) → ((S.prims Q).card : ℝ) ≤ M := fun k hk Q hQ =>
    le_trans (Nat.cast_le.2 (card_le_card (prims_sub hQ))) (hcard k hk)
  refine bad_density_chains N J S.lag M δ (1 / 10) A B (fun k h => S.prims (S.E (i k) h (m k)))
    (fun k h => S.prims (S.F (i k) h (m k)))
    (fun k h => (S.prims (S.list (i k))).filter fun q => ¬ S.HeightGood (i k) h q)
    (fun k => (S.prims (S.list (i k))).filter (S.exc (i k))) hN hδ hδ1 (by norm_num) (by norm_num) hlag hlagJ hM hA
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hJ
  · exact fun k hk h _ => ⟨S.prim (m k), mem_image_of_mem _ (self_mem_comp _ (hmem k hk))⟩
  · exact fun k hk h _ => ⟨S.prim (m k), mem_image_of_mem _ (self_mem_comp _ (hmem k hk))⟩
  · exact fun k hk h _ => hEM k hk _ (E_sub _ _ _)
  · exact fun k hk h _ => hEM k hk _ (F_sub _ _ _)
  · exact fun k _ h h' hh _ => image_subset_image
      (comp_mono (Subset.refl _) (fun a b => S.pre_height (i k) h h' a b hh) (m k))
  · exact fun k _ h h' hh _ => image_subset_image
      (comp_mono (Subset.refl _) (fun a b => S.cur_height (i k) h h' a b hh) (m k))
  · exact fun k _ h _ => image_subset_image
      (comp_mono (Subset.refl _) (fun a b => S.pre_cur (i k) h a b) (m k))
  · -- the CURRENT component is contained in the next PRE component
    intro k hk h _
    refine image_subset_image fun x hx => ?_
    have hle : i k ≤ i (k + 1) := (hinc k hk).le
    have h1 := mem_comp.1 hx
    have h2 : Conn (S.list (i (k + 1))) (S.pre (i (k + 1)) h) (m k) x :=
      h1.2.mono (S.list_mono _ _ hle) fun a b hab => hcp k hk h a b hab
    exact mem_comp.2 ⟨S.list_mono _ _ hle h1.1, (System.conn_pre_pre le_rfl (Nat.zero_le h) (hlink k hk)).symm.trans h2⟩
  · -- exceptional positions
    intro q
    show (((range N).filter fun k => q ∈ (S.prims (S.list (i k))).filter (S.exc (i k))).card : ℝ) ≤ B
    have h1 : (((range N).filter fun k => q ∈ (S.prims (S.list (i k))).filter (S.exc (i k))).image i).card =
        ((range N).filter fun k => q ∈ (S.prims (S.list (i k))).filter (S.exc (i k))).card := by
      refine card_image_of_injOn fun k hk k' hk' e => ?_
      exact hinj k (mem_range.1 (mem_filter.1 (mem_coe.1 hk)).1) k'
        (mem_range.1 (mem_filter.1 (mem_coe.1 hk')).1) e
    rw [← h1]
    refine hexc q _ (image_subset_image (filter_subset _ _)) fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    exact (mem_filter.1 (mem_filter.1 hk).2).2
  · -- height-bad primaries
    intro k hk q hq
    show (((range (J + 1)).filter fun h =>
      q ∈ (S.prims (S.list (i k))).filter fun q => ¬ S.HeightGood (i k) h q).card : ℝ) ≤ A
    by_cases h1 : q ∈ S.prims (S.list (i k))
    · have h2 : ¬ S.exc (i k) q := fun h3 => hq (mem_filter.2 ⟨h1, h3⟩)
      refine le_trans (Nat.cast_le.2 (card_le_card fun h hh => ?_)) (hhg k hk q h2)
      have h3 := mem_filter.1 hh
      exact mem_filter.2 ⟨h3.1, (mem_filter.1 h3.2).2⟩
    · have h2 : ((range (J + 1)).filter fun h =>
          q ∈ (S.prims (S.list (i k))).filter fun q => ¬ S.HeightGood (i k) h q) = ∅ :=
        filter_eq_empty_iff.2 fun h _ h3 => h1 (mem_filter.1 h3).1
      rw [h2, card_empty, Nat.cast_zero]
      exact hA
  · -- the bad heights of a side mode
    intro k hk
    have h1 : δ * ((J : ℝ) + 1) < (((range (J + 1)).filter fun h => ¬ S.Good (i k) h (m k)).card : ℝ) :=
      not_le.1 (hside k hk)
    refine lt_of_lt_of_le h1 (Nat.cast_le.2 ?_)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun h hh => ?_) ((Set.finite_Iic J).subset fun h hh => hh.1)
    have h2 := mem_filter.1 (mem_coe.1 hh)
    exact ⟨Nat.lt_succ_iff.1 (mem_range.1 h2.1), bad_of_not_good (hmem k hk) h2.2⟩

end

end TrilinearHilbert.Manuscript.Components

/-!
# Proposition 8.9 (pp. 72-73): the events of one group and their levels

* `Sched` — the depths `u_i ≤ v_i ≤ t_i` of the blocks; blocks of one residue class are separated, `t_i ≤ v_j`;
* `MData` — the mode data of one role and group on the tree: slopes, offsets, common gauge, and the list available at
  every `u_i`-cell, which is inherited;
* `MData.fd x` — the frequency data (22) along the path of the point `x`;
* `loc_E`, `loc_core` — at block `i` the PRE components and the core decision depend only on the `v_i`-cell;
* `Evt` — the events `(i, J, E)`: `J` a retained `v_i`-cell, `E` a minimal PRE component of side modes on it;
* `Lnk` — linked events of one residue class; `chain_seq`, **`no_long_chain`** — the length of chains, from Lemma 8.6;
* `lev`, `lev_lt` — the longest-chain level: linked events have different levels;
* `sep_same`, `sep_link` — distinct overlapping events of one level and class have no shared or adjacent modes in the
  later minimal PRE graph.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero
open Components
open scoped Classical

noncomputable section

/-! ### The grid -/

theorem gi_coarse {l w : ℝ} (hw : 0 < w) {h h' : ℕ} (hh : h ≤ h') {x y : ℝ} (e : gi l w h' x = gi l w h' y) :
    gi l w h x = gi l w h y := by
  obtain ⟨ρ, hρ⟩ := gi_dep (l := l) hw hh
  rw [hρ x, hρ y, e]

theorem gs_anti {w : ℝ} (hw : 0 < w) {h h' : ℕ} (hh : h ≤ h') : gs w h' ≤ gs w h :=
  div_le_div_of_nonneg_left hw.le (by positivity) (pow_le_pow_right₀ one_le_two hh)

/-- The left endpoint of a cell. -/
def lpt (l w : ℝ) (h : ℕ) (c : ℤ) : ℝ := l + c * gs w h

theorem gi_lpt {l w : ℝ} (hw : 0 < w) (h : ℕ) (c : ℤ) : gi l w h (lpt l w h c) = c := by
  rw [gi_iff hw]
  have h0 := gs_pos hw h
  exact ⟨le_rfl, by
    unfold lpt
    linarith⟩

theorem lpt_root {l w : ℝ} (hw : 0 < w) {h : ℕ} {c : ℕ} (hc : c < 2 ^ h) : lpt l w h (c : ℤ) ∈ Ro l w := by
  have h0 := gs_pos hw h
  have h1 : (2 : ℝ) ^ h * gs w h = w := by
    unfold gs
    exact mul_div_cancel₀ w (by positivity)
  have h2 : (c : ℝ) < 2 ^ h := by exact_mod_cast hc
  have h3 : (c : ℝ) * gs w h < w := by
    calc (c : ℝ) * gs w h < 2 ^ h * gs w h := mul_lt_mul_of_pos_right h2 h0
      _ = w := h1
  have h4 : (0 : ℝ) ≤ (c : ℝ) * gs w h := mul_nonneg (Nat.cast_nonneg c) h0.le
  unfold lpt
  rw [Int.cast_natCast]
  exact ⟨by linarith, by linarith⟩

/-! ### The mode data -/

/-- **The depths of the blocks**: `u_i = b_i - 4K`, `v_i = b_i - 2K`, `t_i = b_i + K`. -/
structure Sched where
  ub : ℕ → ℕ
  vb : ℕ → ℕ
  tb : ℕ → ℕ
  ubvb : ∀ i, ub i ≤ vb i
  vbtb : ∀ i, vb i ≤ tb i
  ub_mono : ∀ i j, i ≤ j → ub i ≤ ub j
  vb_mono : ∀ i j, i ≤ j → vb i ≤ vb j
  tb_mono : ∀ i j, i ≤ j → tb i ≤ tb j
  /-- distinct blocks of one residue class are separated -/
  class_sep : ∀ i j, i < j → i % 10 = j % 10 → tb i ≤ vb j

/-- **The mode data of one basic-B role and one group.** -/
structure MData (Sc : Sched) (d' : ℕ) (Prim : Type*) (l w : ℝ) where
  prim : Fin d' → Prim
  slope : Fin d' → ℝ
  offset : Fin d' → ℝ
  dim : ℕ
  theta : Fin dim → ℝ
  A0 : ℕ
  A0_ge : 6 ≤ A0
  lag : ℕ
  Xi : ℝ
  Xi_pos : 0 < Xi
  /-- the modes available at a `u_i`-cell -/
  lst : ℕ → ℤ → Finset (Fin d')
  lst_mono : ∀ x i j, i ≤ j → lst i (gi l w (Sc.ub i) x) ⊆ lst j (gi l w (Sc.ub j) x)
  exc : ℕ → Prim → Prop
  wpos : 0 < w

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} (𝔐 : MData Sc d' Prim l w)

/-- **The frequency data (22) along the path of `x`**, with thresholds `Ξ/r_{v_i}` and `Ξ/r_{t_i}` on the `v_i`-cell. -/
def MData.fd (x : ℝ) : FreqData (Fin d') Prim where
  prim := 𝔐.prim
  list := fun i => 𝔐.lst i (gi l w (Sc.ub i) x)
  list_mono := 𝔐.lst_mono x
  slope := 𝔐.slope
  offset := 𝔐.offset
  dim := 𝔐.dim
  theta := 𝔐.theta
  A0 := 𝔐.A0
  A0_ge := 𝔐.A0_ge
  cell := fun i => cS l w (Sc.vb i) (gi l w (Sc.vb i) x)
  cell_anti := fun i j hij => cell_inter 𝔐.wpos (Sc.vb_mono i j hij) rfl rfl
  preThr := fun i => 𝔐.Xi / gs w (Sc.vb i)
  curThr := fun i => 𝔐.Xi / gs w (Sc.tb i)
  thr_le := fun i => div_le_div_of_nonneg_left 𝔐.Xi_pos.le (gs_pos 𝔐.wpos _) (gs_anti 𝔐.wpos (Sc.vbtb i))
  preThr_mono := fun i j hij =>
    div_le_div_of_nonneg_left 𝔐.Xi_pos.le (gs_pos 𝔐.wpos _) (gs_anti 𝔐.wpos (Sc.vb_mono i j hij))
  curThr_mono := fun i j hij =>
    div_le_div_of_nonneg_left 𝔐.Xi_pos.le (gs_pos 𝔐.wpos _) (gs_anti 𝔐.wpos (Sc.tb_mono i j hij))
  exc := 𝔐.exc
  lag := 𝔐.lag

/-- The graphs along the path of `x`. -/
def MData.sy (x : ℝ) : System (Fin d') Prim := (𝔐.fd x).toSystem

variable {𝔐}

/-! ### Dependence on the cell only -/

section Local

variable {i : ℕ} {x y : ℝ}

theorem loc_list (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) : (𝔐.sy x).list i = (𝔐.sy y).list i := by
  show 𝔐.lst i (gi l w (Sc.ub i) x) = 𝔐.lst i (gi l w (Sc.ub i) y)
  rw [gi_coarse 𝔐.wpos (Sc.ubvb i) e]

theorem loc_adj (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (θ : ℝ) :
    (𝔐.fd x).Adj i h θ = (𝔐.fd y).Adj i h θ := by
  have hc : (𝔐.fd x).cell i = (𝔐.fd y).cell i := by
    show cS l w (Sc.vb i) (gi l w (Sc.vb i) x) = cS l w (Sc.vb i) (gi l w (Sc.vb i) y)
    rw [e]
  funext a b
  refine propext ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨n, h1, h2⟩ := H
    exact ⟨n, h1, fun z hz => h2 z (by rw [hc]; exact hz)⟩
  · obtain ⟨n, h1, h2⟩ := H
    exact ⟨n, h1, fun z hz => h2 z (by rw [← hc]; exact hz)⟩

theorem loc_pre (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) : (𝔐.sy x).pre i h = (𝔐.sy y).pre i h :=
  loc_adj e h _

theorem loc_cur (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) : (𝔐.sy x).cur i h = (𝔐.sy y).cur i h :=
  loc_adj e h _

theorem loc_E (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (m : Fin d') :
    (𝔐.sy x).E i h m = (𝔐.sy y).E i h m := by
  unfold System.E
  rw [loc_list e, loc_pre e h]

theorem loc_F (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (m : Fin d') :
    (𝔐.sy x).F i h m = (𝔐.sy y).F i h m := by
  unfold System.F
  rw [loc_list e, loc_cur e h]

theorem loc_height (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (q : Prim) :
    (𝔐.sy x).HeightGood i h q ↔ (𝔐.sy y).HeightGood i h q := by
  unfold System.HeightGood
  rw [loc_list e, loc_cur e h]
  have h1 : (𝔐.sy x).pre i (h - (𝔐.sy x).lag) = (𝔐.sy y).pre i (h - (𝔐.sy y).lag) := loc_pre e (h - 𝔐.lag)
  rw [h1]
  exact Iff.rfl

theorem loc_good (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (m : Fin d') :
    (𝔐.sy x).Good i h m ↔ (𝔐.sy y).Good i h m := by
  have hE : (𝔐.sy x).E i (h - (𝔐.sy x).lag) m = (𝔐.sy y).E i (h - (𝔐.sy y).lag) m := loc_E e (h - 𝔐.lag) m
  have hG : (𝔐.sy x).goodPrims i h m = (𝔐.sy y).goodPrims i h m := by
    ext q
    unfold System.goodPrims
    rw [mem_filter, mem_filter, loc_F e h m, loc_height e h q]
    exact Iff.rfl
  unfold System.Good
  rw [hE, loc_F e h m, hG]
  exact Iff.rfl

theorem loc_core (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (J : ℕ) (δ : ℝ) (m : Fin d') :
    (𝔐.sy x).Core J δ i m ↔ (𝔐.sy y).Core J δ i m := by
  have h1 : ((range (J + 1)).filter fun h => ¬ (𝔐.sy x).Good i h m) =
      (range (J + 1)).filter fun h => ¬ (𝔐.sy y).Good i h m :=
    filter_congr fun h _ => not_congr (loc_good e h m)
  unfold System.Core
  rw [h1]

end Local

/-! ### Symmetry of adjacency -/

theorem adj_symm {Mode P : Type*} {Φ : FreqData Mode P} {i h : ℕ} {θ : ℝ} {a b : Mode} (H : Φ.Adj i h θ a b) :
    Φ.Adj i h θ b a := by
  obtain ⟨n, h1, h2⟩ := H
  refine ⟨fun k => -n k, fun k => by rw [abs_neg]; exact h1 k, fun x hx => ?_⟩
  have e : Φ.shift h (fun k => -n k) = -Φ.shift h n := by
    unfold FreqData.shift
    rw [← neg_div, ← sum_neg_distrib]
    refine congrArg (fun y : ℝ => y / (6 : ℝ) ^ h) (sum_congr rfl fun k _ => ?_)
    show ((-n k : ℤ) : ℝ) * Φ.theta k = -((n k : ℝ) * Φ.theta k)
    rw [Int.cast_neg, neg_mul]
  have e2 : Φ.omega b x - Φ.omega a x + Φ.shift h (fun k => -n k) =
      -(Φ.omega a x - Φ.omega b x + Φ.shift h n) := by
    rw [e]
    ring
  rw [e2, abs_neg]
  exact h2 x hx

/-- Every earlier CURRENT edge persists in the PRE graph of a later block of the class. -/
theorem cur_to_pre {x : ℝ} {i j : ℕ} (hij : i < j) (hc : i % 10 = j % 10) (h : ℕ) (a b : Fin d')
    (H : (𝔐.sy x).cur i h a b) : (𝔐.sy x).pre j h a b :=
  FreqData.Adj.weaken (Φ := 𝔐.fd x) hij.le
    (div_le_div_of_nonneg_left 𝔐.Xi_pos.le (gs_pos 𝔐.wpos _) (gs_anti 𝔐.wpos (Sc.class_sep i j hij hc))) H

/-! ### Events -/

variable (𝔐)

/-- **The events** of the first `nB` blocks: `Ret i J` says that the `v_i`-cell `J` is retained. -/
def Evt (Ret : ℕ → ℤ → Prop) (Jm : ℕ) (δ : ℝ) (nB : ℕ) : Type :=
  {p : (Σ i : Fin nB, Fin (2 ^ Sc.vb i)) × Finset (Fin d') // Ret p.1.1 ((p.1.2 : ℕ) : ℤ) ∧
    ∃ m ∈ (𝔐.sy (lpt l w (Sc.vb p.1.1) ((p.1.2 : ℕ) : ℤ))).list p.1.1,
      ¬ (𝔐.sy (lpt l w (Sc.vb p.1.1) ((p.1.2 : ℕ) : ℤ))).Core Jm δ p.1.1 m ∧
        p.2 = (𝔐.sy (lpt l w (Sc.vb p.1.1) ((p.1.2 : ℕ) : ℤ))).E p.1.1 0 m}

variable {𝔐} {Ret : ℕ → ℤ → Prop} {Jm : ℕ} {δ : ℝ} {nB : ℕ}

instance : Fintype (Evt 𝔐 Ret Jm δ nB) := by
  unfold Evt
  exact Fintype.ofFinite _

/-- The block of an event. -/
def Evt.blk (e : Evt 𝔐 Ret Jm δ nB) : ℕ := e.1.1.1

/-- The cell of an event, at depth `v_i`. -/
def Evt.cel (e : Evt 𝔐 Ret Jm δ nB) : ℤ := ((e.1.1.2 : ℕ) : ℤ)

/-- The component of an event. -/
def Evt.com (e : Evt 𝔐 Ret Jm δ nB) : Finset (Fin d') := e.1.2

theorem Evt.blk_lt (e : Evt 𝔐 Ret Jm δ nB) : e.blk < nB := e.1.1.1.2

theorem Evt.ret (e : Evt 𝔐 Ret Jm δ nB) : Ret e.blk e.cel := e.2.1

theorem Evt.pt_root (e : Evt 𝔐 Ret Jm δ nB) : lpt l w (Sc.vb e.blk) e.cel ∈ Ro l w :=
  lpt_root 𝔐.wpos e.1.1.2.2

theorem Evt.pt_cel (e : Evt 𝔐 Ret Jm δ nB) : gi l w (Sc.vb e.blk) (lpt l w (Sc.vb e.blk) e.cel) = e.cel :=
  gi_lpt 𝔐.wpos _ _

/-- An event read at any point of its cell. -/
theorem Evt.rd (e : Evt 𝔐 Ret Jm δ nB) {x : ℝ} (hx : gi l w (Sc.vb e.blk) x = e.cel) :
    ∃ m ∈ (𝔐.sy x).list e.blk, ¬ (𝔐.sy x).Core Jm δ e.blk m ∧ e.com = (𝔐.sy x).E e.blk 0 m := by
  have h1 : gi l w (Sc.vb e.blk) (lpt l w (Sc.vb e.blk) e.cel) = gi l w (Sc.vb e.blk) x := by rw [e.pt_cel, hx]
  obtain ⟨m, hm, hc, hE⟩ := e.2.2
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [← loc_list h1]
    exact hm
  · rw [← loc_core h1]
    exact hc
  · rw [← loc_E h1]
    exact hE

theorem Evt.sub (e : Evt 𝔐 Ret Jm δ nB) {x : ℝ} (hx : gi l w (Sc.vb e.blk) x = e.cel) :
    e.com ⊆ (𝔐.sy x).list e.blk := by
  obtain ⟨m, _, _, hE⟩ := e.rd hx
  rw [hE]
  exact E_sub _ _ _

theorem Evt.ne (e : Evt 𝔐 Ret Jm δ nB) : e.com.Nonempty := by
  obtain ⟨m, hm, _, hE⟩ := e.rd e.pt_cel
  rw [hE]
  exact ⟨m, self_mem_comp _ hm⟩

/-- Events are determined by block, cell and component. -/
theorem Evt.ext' {e e' : Evt 𝔐 Ret Jm δ nB} (h1 : e.blk = e'.blk) (h2 : e.cel = e'.cel) (h3 : e.com = e'.com) :
    e = e' := by
  obtain ⟨⟨⟨i, c⟩, E⟩, hp⟩ := e
  obtain ⟨⟨⟨i', c'⟩, E'⟩, hp'⟩ := e'
  have h1' : i = i' := Fin.ext h1
  subst h1'
  have h2' : c = c' := by
    have h4 : ((c : ℕ) : ℤ) = ((c' : ℕ) : ℤ) := h2
    exact Fin.ext (Int.ofNat_inj.1 h4)
  subst h2'
  have h3' : E = E' := h3
  subst h3'
  rfl

/-- **Linked events**: of one class, the later on a descendant path, with equal or adjacent modes in the later minimal PRE
graph. -/
def Lnk (e e' : Evt 𝔐 Ret Jm δ nB) : Prop :=
  e.blk < e'.blk ∧ e.blk % 10 = e'.blk % 10 ∧
    ∃ x ∈ Ro l w, gi l w (Sc.vb e.blk) x = e.cel ∧ gi l w (Sc.vb e'.blk) x = e'.cel ∧
      ∃ m ∈ e.com, ∃ m' ∈ e'.com, m = m' ∨ (𝔐.sy x).pre e'.blk 0 m m'

/-- A chain as a sequence. -/
theorem chain_seq {E : Type*} {edge : E → E → Prop} : ∀ (n : ℕ) (v : E), chainColoringChain edge n v →
    ∃ s : ℕ → E, s n = v ∧ ∀ k < n, edge (s k) (s (k + 1))
  | 0, v, _ => ⟨fun _ => v, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, v, h => by
    obtain ⟨u, huv, hu⟩ := h
    obtain ⟨s, h1, h2⟩ := chain_seq n u hu
    refine ⟨fun k => if k ≤ n then s k else v, if_neg (by omega), fun k hk => ?_⟩
    by_cases h3 : k + 1 ≤ n
    · have h4 : k ≤ n := by omega
      show edge (if k ≤ n then s k else v) (if k + 1 ≤ n then s (k + 1) else v)
      rw [if_pos h4, if_pos h3]
      exact h2 k (by omega)
    · have h4 : k = n := by omega
      show edge (if k ≤ n then s k else v) (if k + 1 ≤ n then s (k + 1) else v)
      rw [if_pos (by omega : k ≤ n), if_neg h3, h4, h1]
      exact huv

/-- The parameters of the chain bound. -/
structure ChainPar (𝔐 : MData Sc d' Prim l w) (nB Jm : ℕ) (δ M A B : ℝ) : Prop where
  δ0 : 0 < δ
  δ1 : δ < 1
  lag1 : 1 ≤ 𝔐.lag
  lagJ : 𝔐.lag ≤ Jm
  M1 : 1 ≤ M
  A0 : 0 ≤ A
  /-- at most `M` primaries are available at one cell -/
  card : ∀ x ∈ Ro l w, ∀ i < nB, (((𝔐.sy x).prims ((𝔐.sy x).list i)).card : ℝ) ≤ M
  /-- Lemma 8.2 -/
  exc : ∀ (q : Prim) (T : Finset ℕ), T ⊆ range nB → (∀ j ∈ T, 𝔐.exc j q) → (T.card : ℝ) ≤ B
  /-- Lemma 8.3 -/
  height : ∀ x ∈ Ro l w, ∀ i < nB, ∀ q, ¬ 𝔐.exc i q →
    (((range (Jm + 1)).filter fun h => ¬ (𝔐.sy x).HeightGood i h q).card : ℝ) ≤ A
  /-- the choice of `J_*` -/
  Jbig : 2 * ((𝔐.lag : ℝ) * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * A * harm ⌊M⌋₊) / δ ≤ (Jm : ℝ) + 1

/-- **Chains of linked events are short**: this is Lemma 8.6. -/
theorem no_long_chain {M A B : ℝ} (H : ChainPar 𝔐 nB Jm δ M A B) {C : ℕ}
    (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)
    (v : Evt 𝔐 Ret Jm δ nB) : ¬ chainColoringChain (Lnk (𝔐 := 𝔐)) C v := by
  intro hch
  obtain ⟨s, _, hs⟩ := chain_seq C v hch
  obtain ⟨x, hx⟩ : ∃ x, x = lpt l w (Sc.vb (s C).blk) (s C).cel := ⟨_, rfl⟩
  have hxR : x ∈ Ro l w := by
    rw [hx]
    exact (s C).pt_root
  -- all cells of the chain contain the point `x`
  have hcell : ∀ n k, k + n = C → gi l w (Sc.vb (s k).blk) x = (s k).cel := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have h1 : k = C := hk
      rw [h1, hx]
      exact (s C).pt_cel
    | succ n ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      obtain ⟨h2, _, z, _, hz1, hz2, _⟩ := hs k (by omega)
      rw [← hz1]
      exact gi_coarse 𝔐.wpos (Sc.vb_mono _ _ h2.le) (h1.trans hz2.symm)
  have hcell' : ∀ k ≤ C, gi l w (Sc.vb (s k).blk) x = (s k).cel := fun k hk => hcell (C - k) k (by omega)
  -- one side mode of every event
  have hmode : ∀ k, ∃ m, k ≤ C → m ∈ (𝔐.sy x).list (s k).blk ∧ ¬ (𝔐.sy x).Core Jm δ (s k).blk m ∧
      (s k).com = (𝔐.sy x).E (s k).blk 0 m := by
    intro k
    by_cases hk : k ≤ C
    · obtain ⟨m, h1, h2, h3⟩ := (s k).rd (hcell' k hk)
      exact ⟨m, fun _ => ⟨h1, h2, h3⟩⟩
    · obtain ⟨m, _⟩ := (s k).ne
      exact ⟨m, fun h => absurd h hk⟩
  choose m hm using hmode
  have h1 := chain_bound (S := 𝔐.sy x) (J := Jm) (N := C + 1) (δ := δ) (M := M) (A := A) (B := B)
    (fun k => (s k).blk) m (by omega) H.δ0 H.δ1 H.lag1 H.lagJ H.M1 H.A0
    (fun k hk => (hs k (by omega)).1) (fun k hk => (hm k (by omega)).1) (fun k hk => (hm k (by omega)).2.1)
    (fun k hk => by
      show Conn ((𝔐.sy x).list (s (k + 1)).blk) ((𝔐.sy x).pre (s (k + 1)).blk 0) (m k) (m (k + 1))
      obtain ⟨h2, _, z, _, hz1, hz2, a, ha, b, hb, hab⟩ := hs k (by omega)
      have hk1 := hm k (by omega)
      have hk2 := hm (k + 1) (by omega)
      rw [hk1.2.2] at ha
      rw [hk2.2.2] at hb
      have h3 := mem_comp.1 ha
      have h4 := mem_comp.1 hb
      have h5 : Conn ((𝔐.sy x).list (s (k + 1)).blk) ((𝔐.sy x).pre (s (k + 1)).blk 0) (m k) a :=
        System.conn_pre_pre h2.le le_rfl h3.2
      have h6 : Conn ((𝔐.sy x).list (s (k + 1)).blk) ((𝔐.sy x).pre (s (k + 1)).blk 0) a b := by
        rcases hab with hab | hab
        · rw [hab]
          exact Conn.refl _ _ _
        · refine Conn.edge ((𝔐.sy x).list_mono _ _ h2.le h3.1) h4.1 ?_
          have h7 : gi l w (Sc.vb (s (k + 1)).blk) z = gi l w (Sc.vb (s (k + 1)).blk) x := by
            rw [hz2, hcell' (k + 1) (by omega)]
          rw [← loc_pre h7 0]
          exact hab
      exact (h5.trans h6).trans h4.2.symm)
    (fun k hk h a b hab => cur_to_pre (hs k (by omega)).1 (hs k (by omega)).2.1 h a b hab)
    (fun k hk => H.card x hxR _ (s k).blk_lt)
    (fun q T hT hq => H.exc q T (fun j hj => by
      obtain ⟨k, _, rfl⟩ := mem_image.1 (hT hj)
      exact mem_range.2 (s k).blk_lt) hq)
    (fun k hk q hq => H.height x hxR _ (s k).blk_lt q hq) H.Jbig
  have h2 : (((C + 1 : ℕ) : ℝ)) = (C : ℝ) + 1 := by push_cast; ring
  rw [h2] at h1
  linarith

/-! ### Levels -/

section Level

variable {M A B : ℝ} (H : ChainPar 𝔐 nB Jm δ M A B) {C : ℕ}
  (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)

/-- **The color of an event**: its residue class and its longest-chain level. -/
def col (e : Evt 𝔐 Ret Jm δ nB) : Fin 10 × Fin (C + 1) :=
  (⟨e.blk % 10, Nat.mod_lt _ (by norm_num)⟩, ⟨eventRank Lnk C (no_long_chain H hC) e,
    Nat.lt_succ_of_le (event_rank_bounds Lnk C (no_long_chain H hC) e).2⟩)

/-- Linked events have different colors. -/
theorem col_link {e e' : Evt 𝔐 Ret Jm δ nB} (h : col H hC e = col H hC e') : ¬ Lnk e e' := by
  intro hl
  have h1 := event_rank_strict Lnk C (no_long_chain H hC) e e' hl
  have h2 : eventRank Lnk C (no_long_chain H hC) e = eventRank Lnk C (no_long_chain H hC) e' :=
    congrArg (fun p : Fin 10 × Fin (C + 1) => (p.2 : ℕ)) h
  omega

theorem col_class {e e' : Evt 𝔐 Ret Jm δ nB} (h : col H hC e = col H hC e') : e.blk % 10 = e'.blk % 10 :=
  congrArg (fun p : Fin 10 × Fin (C + 1) => (p.1 : ℕ)) h

end Level

/-! ### Separation of overlapping events -/

/-- **Two components of one cell** have no shared or adjacent modes. -/
theorem sep_same {e e' : Evt 𝔐 Ret Jm δ nB} (hne : e ≠ e') (hb : e.blk = e'.blk) {x : ℝ}
    (hx : gi l w (Sc.vb e.blk) x = e.cel) (hx' : gi l w (Sc.vb e'.blk) x = e'.cel) {m m' : Fin d'}
    (hm : m ∈ e.com) (hm' : m' ∈ e'.com) : m ≠ m' ∧ ¬ (𝔐.sy x).pre e'.blk 0 m m' := by
  have hc : e.cel = e'.cel := by rw [← hx, ← hx', hb]
  obtain ⟨a, ha, _, hE⟩ := e.rd hx
  obtain ⟨a', ha', _, hE'⟩ := e'.rd hx'
  rw [hE, hb] at hm
  rw [hE'] at hm'
  have h1 := mem_comp.1 hm
  have h2 := mem_comp.1 hm'
  -- a connection would make the components equal
  have key : ¬ Conn ((𝔐.sy x).list e'.blk) ((𝔐.sy x).pre e'.blk 0) m m' := by
    intro h3
    refine hne (Evt.ext' hb hc ?_)
    rw [hE, hE', hb]
    exact comp_eq ((h1.2.trans h3).trans h2.2.symm)
  exact ⟨fun h3 => key (by rw [h3]; exact Conn.refl _ _ _), fun h3 => key (Conn.edge h1.1 h2.1 h3)⟩

/-- **Events which are not linked** have no shared or adjacent modes in the later minimal PRE graph. -/
theorem sep_link {e e' : Evt 𝔐 Ret Jm δ nB} (hl : ¬ Lnk e e') (hb : e.blk < e'.blk) (hc : e.blk % 10 = e'.blk % 10)
    {x : ℝ} (hxR : x ∈ Ro l w) (hx : gi l w (Sc.vb e.blk) x = e.cel) (hx' : gi l w (Sc.vb e'.blk) x = e'.cel)
    {m m' : Fin d'} (hm : m ∈ e.com) (hm' : m' ∈ e'.com) : m ≠ m' ∧ ¬ (𝔐.sy x).pre e'.blk 0 m m' :=
  ⟨fun h => hl ⟨hb, hc, x, hxR, hx, hx', m, hm, m', hm', Or.inl h⟩,
    fun h => hl ⟨hb, hc, x, hxR, hx, hx', m, hm, m', hm', Or.inr h⟩⟩

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Proposition 8.9 (pp. 72-73): Lemma 8.7 for the events of one group

* `structure MAna` — the analytic data: the modes are the atoms of the common gauge, the slopes are small on the
  pre-cells, the modes are born on their cells, at most `N` modes are available on a path, the inverse private weights are
  at most `W`, and the oscillatory bound is small against these budgets;
* `pair_sep` — label sets without adjacent modes in the later minimal PRE graph satisfy the cross-pair hypothesis;
* `rows_of` — a family of events with pairwise separated labels satisfies the hypotheses of Lemma 8.7;
* `evt_count` — the number of events at a point;
* **`one_group`** — the Bessel bound of all event rows of one group.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero
open Components
open scoped Classical ComplexConjugate

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ}

/-- **The analytic data of the modes of one group.** -/
structure MAna (𝔐 : MData Sc d' Prim l w) (birth : Fin d' → Set ℝ) (φ : ℝ → Fin d' → ℂ) (α : Fin d' → ℝ) (nB N : ℕ)
    (W Dc δc : ℝ) : Prop where
  /-- the modes are atoms with the common cutoff and gauge -/
  atoms : ∃ (ζ χ : ℝ → ℝ) (Bc : ℕ), CutExp 𝔐.theta ζ Bc Dc δc ∧ Bc ≤ 𝔐.A0 ∧ ∀ x ∈ Ro l w, ∀ i < nB,
    ∀ m ∈ 𝔐.lst i (gi l w (Sc.ub i) x), ∀ y, φ y m = atom ζ χ (𝔐.slope m) (𝔐.offset m) y
  Dc0 : 0 ≤ Dc
  δc0 : 0 ≤ δc
  /-- the slopes vary little on the pre-cells -/
  slow : ∀ x ∈ Ro l w, ∀ i < nB, ∀ m ∈ 𝔐.lst i (gi l w (Sc.ub i) x), |𝔐.slope m| * gs w (Sc.vb i) ^ 2 ≤ 𝔐.Xi / 4
  born : ∀ x ∈ Ro l w, ∀ i < nB, ∀ m ∈ 𝔐.lst i (gi l w (Sc.ub i) x), x ∈ birth m
  low : ∀ m, 1 ≤ W * α m ^ 2
  W0 : 0 ≤ W
  card : ∀ x ∈ Ro l w, ∀ i < nB, (𝔐.lst i (gi l w (Sc.ub i) x)).card ≤ N
  /-- the oscillatory bound against the budgets -/
  small : (2 * Dc / 𝔐.Xi + δc) * (N * (N * W)) ≤ 1

variable {𝔐 : MData Sc d' Prim l w} {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {nB N : ℕ}
  {W Dc δc : ℝ}

theorem MAna.κ0 (H : MAna 𝔐 birth φ α nB N W Dc δc) : 0 ≤ 2 * Dc / 𝔐.Xi + δc :=
  add_nonneg (div_nonneg (mul_nonneg zero_le_two H.Dc0) 𝔐.Xi_pos.le) H.δc0

/-! ### The cross-pair hypothesis -/

theorem pair_symm {κ : ℝ} {h h' : ℕ} {c c' : ℤ} {M M' : Finset (Fin d')} (H : Pair l w φ κ h c M h' c' M') :
    Pair l w φ κ h' c' M' h c M := by
  intro m' hm' m hm
  have h1 := H m hm m' hm'
  rw [Set.inter_comm (cS l w h' c') (cS l w h c)]
  have e : ∀ x, conj (φ x m') * φ x m = conj (conj (φ x m) * φ x m') := fun x => by
    rw [map_mul, Complex.conj_conj, mul_comm]
  have h2 : ∫ x in cS l w h c ∩ cS l w h' c', conj (φ x m') * φ x m ∂(mur l w) =
      conj (∫ x in cS l w h c ∩ cS l w h' c', conj (φ x m) * φ x m' ∂(mur l w)) := by
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ e)
  rw [h2, RCLike.norm_conj]
  exact h1

/-- **Nonadjacent label sets satisfy the cross-pair hypothesis.** -/
theorem pair_sep (H : MAna 𝔐 birth φ α nB N W Dc δc) {i j : ℕ} (hij : i ≤ j) (hj : j < nB) {c c' : ℤ}
    {M M' : Finset (Fin d')}
    (hM : ∀ x ∈ Ro l w, gi l w (Sc.vb i) x = c → M ⊆ 𝔐.lst i (gi l w (Sc.ub i) x))
    (hM' : ∀ x ∈ Ro l w, gi l w (Sc.vb j) x = c' → M' ⊆ 𝔐.lst j (gi l w (Sc.ub j) x))
    (hsep : ∀ x ∈ Ro l w, gi l w (Sc.vb i) x = c → gi l w (Sc.vb j) x = c' → ∀ m ∈ M, ∀ m' ∈ M',
      ¬ (𝔐.sy x).pre j 0 m m') :
    Pair l w φ (2 * Dc / 𝔐.Xi + δc) (Sc.vb i) c M (Sc.vb j) c' M' := by
  have hw := 𝔐.wpos
  obtain ⟨ζ, χ, Bc, hcut, hBc, hat⟩ := H.atoms
  refine cross_cells hw fun x₀ hx h1 h2 m hm m' hm' u hu => ?_
  have hmax : max (Sc.vb i) (Sc.vb j) = Sc.vb j := max_eq_right (Sc.vb_mono i j hij)
  rw [hmax] at hu ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = gs w (Sc.vb j) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact gs_pos hw _
  have hmj : m ∈ 𝔐.lst j (gi l w (Sc.ub j) x₀) := 𝔐.lst_mono x₀ i j hij (hM x₀ hx h1 hm)
  have hmj' : m' ∈ 𝔐.lst j (gi l w (Sc.ub j) x₀) := hM' x₀ hx h2 hm'
  have hcell : (𝔐.fd x₀).cell j = Set.Ico u (u + g) := by
    rw [hg]
    exact hu.symm
  -- the two atoms
  have e1 : ∫ x in Set.Ico u (u + g), conj (φ x m) * φ x m' = ∫ x in Set.Ico u (u + g),
      conj (atom ζ χ (𝔐.slope m) (𝔐.offset m) x) * atom ζ χ (𝔐.slope m') (𝔐.offset m') x :=
    integral_congr_ae (ae_of_all _ fun y => by beta_reduce; rw [hat x₀ hx j hj m hmj y, hat x₀ hx j hj m' hmj' y])
  have hna : ¬ (𝔐.fd x₀).Adj j 0 (𝔐.Xi / g) m' m := fun h3 =>
    hsep x₀ hx h1 h2 m hm m' hm' (by
      have h4 := adj_symm h3
      rw [hg] at h4
      exact h4)
  have hs : |𝔐.slope m' - 𝔐.slope m| * g ≤ 𝔐.Xi / g / 2 := by
    have h5 := H.slow x₀ hx j hj m hmj
    have h6 := H.slow x₀ hx j hj m' hmj'
    rw [← hg] at h5 h6
    have h7 : |𝔐.slope m' - 𝔐.slope m| ≤ |𝔐.slope m'| + |𝔐.slope m| := by
      have h := abs_add_le (𝔐.slope m') (-𝔐.slope m)
      rw [abs_neg, ← sub_eq_add_neg] at h
      exact h
    have h8 : |𝔐.slope m' - 𝔐.slope m| * g ^ 2 ≤ 𝔐.Xi / 2 := by
      have h9 := mul_le_mul_of_nonneg_right h7 (sq_nonneg g)
      rw [add_mul] at h9
      linarith
    rw [div_right_comm, le_div_iff₀ hg0]
    calc |𝔐.slope m' - 𝔐.slope m| * g * g = |𝔐.slope m' - 𝔐.slope m| * g ^ 2 := by ring
      _ ≤ 𝔐.Xi / 2 := h8
  have h10 := cross_nonadj (Φ := 𝔐.fd x₀) (i := j) (h := 0) (θ := 𝔐.Xi / g) (R := g) (Xi := 𝔐.Xi) (χ := χ) hcut hBc hna
    (fun x hx' y hy' => by
      rw [hcell] at hx' hy'
      rw [abs_le]
      exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩) hs (u := u) (v := u + g) (by linarith)
    (by linarith) hcell.symm.subset 𝔐.Xi_pos (by
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hg0.ne']) H.Dc0
  rw [add_sub_cancel_left] at h10
  rw [← hg, e1]
  exact h10

/-! ### Families of events -/

variable {Ret : ℕ → ℤ → Prop} {Jm : ℕ} {δ : ℝ}

theorem Evt.lsub (e : Evt 𝔐 Ret Jm δ nB) (x : ℝ) (hx : gi l w (Sc.vb e.blk) x = e.cel) :
    e.com ⊆ 𝔐.lst e.blk (gi l w (Sc.ub e.blk) x) := e.sub hx

/-- **The total number of labels** of events with pairwise disjoint label sets at a point. -/
theorem evt_card (H : MAna 𝔐 birth φ α nB N W Dc δc) {x : ℝ} (hx : x ∈ Ro l w) (s : Finset (Evt 𝔐 Ret Jm δ nB))
    (hs : ∀ e ∈ s, gi l w (Sc.vb e.blk) x = e.cel) (hd : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → Disjoint e.com e'.com) :
    ∑ e ∈ s, e.com.card ≤ N := by
  rcases s.eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · rw [h, sum_empty]
    exact Nat.zero_le N
  · have hnB : 0 < nB := lt_of_le_of_lt (Nat.zero_le _) e₀.blk_lt
    have h5 : (s.biUnion fun e => e.com).card = ∑ e ∈ s, e.com.card :=
      card_biUnion fun e he e' he' hne => hd e (mem_coe.1 he) e' (mem_coe.1 he') hne
    rw [← h5]
    refine le_trans (card_le_card fun m hm => ?_) (H.card x hx (nB - 1) (by omega))
    obtain ⟨e, he, hme⟩ := mem_biUnion.1 hm
    have h1 := e.blk_lt
    exact 𝔐.lst_mono x e.blk (nB - 1) (by omega) (e.lsub x (hs e he) hme)

/-- **A family of events with separated labels satisfies the hypotheses of Lemma 8.7.** -/
theorem rows_of (H : MAna 𝔐 birth φ α nB N W Dc δc) (p : Evt 𝔐 Ret Jm δ nB → Prop)
    (hsep : ∀ e e', p e → p e' → e ≠ e' → e.blk ≤ e'.blk → ∀ x ∈ Ro l w, gi l w (Sc.vb e.blk) x = e.cel →
      gi l w (Sc.vb e'.blk) x = e'.cel → ∀ m ∈ e.com, ∀ m' ∈ e'.com, m ≠ m' ∧ ¬ (𝔐.sy x).pre e'.blk 0 m m') :
    SepRows l w birth φ α (Ev := {e // p e}) (fun e => Sc.vb e.1.blk) (fun e => e.1.cel) (fun e => e.1.com) N
      (2 * Dc / 𝔐.Xi + δc) W := by
  -- disjoint labels of overlapping events
  have hdis : ∀ e e', p e → p e' → e ≠ e' → ∀ x ∈ Ro l w, gi l w (Sc.vb e.blk) x = e.cel →
      gi l w (Sc.vb e'.blk) x = e'.cel → Disjoint e.com e'.com := by
    intro e e' he he' hne x hx h1 h2
    rw [disjoint_left]
    intro m hm hm'
    rcases le_total e.blk e'.blk with hb | hb
    · exact (hsep e e' he he' hne hb x hx h1 h2 m hm m hm').1 rfl
    · exact (hsep e' e he' he (Ne.symm hne) hb x hx h2 h1 m hm' m hm).1 rfl
  refine ⟨fun e m hm x hx h1 => ?_, fun e => e.1.ne, fun e e' hne hmeet => ?_, fun x hx => ?_, fun e m _ => H.low m,
    H.W0, H.κ0, fun e e' hne => ?_, H.small⟩
  · exact H.born x hx e.1.blk e.1.blk_lt m (e.1.lsub x h1 hm)
  · obtain ⟨x, hx, h1, h2⟩ := hmeet
    exact hdis e.1 e'.1 e.2 e'.2 (fun h => hne (Subtype.ext h)) x hx h1 h2
  · -- the total number of labels
    have h1 : ∑ e ∈ (univ : Finset {e // p e}).filter (fun e => gi l w (Sc.vb e.1.blk) x = e.1.cel), e.1.com.card =
        ∑ e ∈ ((univ : Finset {e // p e}).filter (fun e => gi l w (Sc.vb e.1.blk) x = e.1.cel)).image Subtype.val,
          e.com.card :=
      by rw [sum_image fun e _ e' _ h => Subtype.ext h]
    show ∑ e ∈ (univ : Finset {e // p e}).filter (fun e => gi l w (Sc.vb e.1.blk) x = e.1.cel), e.1.com.card ≤ N
    rw [h1]
    refine evt_card H hx _ (fun e he => ?_) fun e he e' he' hne => ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 ha).2
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      obtain ⟨a', ha', rfl⟩ := mem_image.1 he'
      exact hdis a.1 a'.1 a.2 a'.2 hne x hx (mem_filter.1 ha).2 (mem_filter.1 ha').2
  · -- the cross pairs
    have hne' : e.1 ≠ e'.1 := fun h => hne (Subtype.ext h)
    rcases le_total e.1.blk e'.1.blk with hb | hb
    · exact pair_sep H hb e'.1.blk_lt (fun x _ h1 => e.1.lsub x h1) (fun x _ h1 => e'.1.lsub x h1)
        fun x hx h1 h2 m hm m' hm' => (hsep e.1 e'.1 e.2 e'.2 hne' hb x hx h1 h2 m hm m' hm').2
    · exact pair_symm (pair_sep H hb e.1.blk_lt (fun x _ h1 => e'.1.lsub x h1) (fun x _ h1 => e.1.lsub x h1)
        fun x hx h1 h2 m hm m' hm' => (hsep e'.1 e.1 e'.2 e.2 (Ne.symm hne') hb x hx h1 h2 m hm m' hm').2)

/-! ### One color -/

section Color

variable {M A B : ℝ} (H : ChainPar 𝔐 nB Jm δ M A B) {C : ℕ}
  (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)

/-- Overlapping events of one color are separated. -/
theorem col_sep (g : Fin 10 × Fin (C + 1)) (e e' : Evt 𝔐 Ret Jm δ nB) (he : col H hC e = g) (he' : col H hC e' = g)
    (hne : e ≠ e') (hb : e.blk ≤ e'.blk) (x : ℝ) (hx : x ∈ Ro l w) (h1 : gi l w (Sc.vb e.blk) x = e.cel)
    (h2 : gi l w (Sc.vb e'.blk) x = e'.cel) (m : Fin d') (hm : m ∈ e.com) (m' : Fin d') (hm' : m' ∈ e'.com) :
    m ≠ m' ∧ ¬ (𝔐.sy x).pre e'.blk 0 m m' := by
  have hcol : col H hC e = col H hC e' := he.trans he'.symm
  rcases hb.lt_or_eq with hb | hb
  · exact sep_link (col_link H hC hcol) hb (col_class H hC hcol) hx h1 h2 hm hm'
  · exact sep_same hne hb h1 h2 hm hm'

theorem color_card : Fintype.card (Fin 10 × Fin (C + 1)) = 10 * (C + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

include H hC in
/-- **The number of events at a point.** -/
theorem evt_count (HA : MAna 𝔐 birth φ α nB N W Dc δc) {x : ℝ} (hx : x ∈ Ro l w) :
    ((univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter fun e => gi l w (Sc.vb e.blk) x = e.cel).card ≤
      10 * (C + 1) * N := by
  obtain ⟨s, hs⟩ : ∃ s, s = (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter fun e => gi l w (Sc.vb e.blk) x = e.cel :=
    ⟨_, rfl⟩
  have h1 : ∀ g : Fin 10 × Fin (C + 1), (s.filter fun e => col H hC e = g).card ≤ N := by
    intro g
    have h2 : ∀ e ∈ s.filter fun e => col H hC e = g, gi l w (Sc.vb e.blk) x = e.cel := fun e he => by
      have h3 := (mem_filter.1 he).1
      rw [hs] at h3
      exact (mem_filter.1 h3).2
    have h4 := evt_card HA hx (s.filter fun e => col H hC e = g) h2 fun e he e' he' hne => by
      rw [disjoint_left]
      intro m hm hm'
      have g1 := (mem_filter.1 he).2
      have g2 := (mem_filter.1 he').2
      rcases le_total e.blk e'.blk with hb | hb
      · exact (col_sep H hC g e e' g1 g2 hne hb x hx (h2 e he) (h2 e' he') m hm m hm').1 rfl
      · exact (col_sep H hC g e' e g2 g1 (Ne.symm hne) hb x hx (h2 e' he') (h2 e he) m hm' m hm).1 rfl
    refine le_trans ?_ h4
    rw [card_eq_sum_ones]
    exact sum_le_sum fun e _ => e.ne.card_pos
  rw [← hs, card_eq_sum_card_fiberwise (f := col H hC) (t := univ) (fun e _ => mem_coe.2 (mem_univ _))]
  refine (sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
  rw [sum_const, card_univ, color_card, smul_eq_mul]

variable {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

private theorem filter_congr_dec {α : Type*} {s : Finset α} {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ x ∈ s, p x ↔ q x) : @Finset.filter α p dp s = @Finset.filter α q dq s := Finset.filter_congr h

set_option maxHeartbeats 2000000 in
include H hC in
/-- **The Bessel bound of all event rows of one group.** -/
theorem one_group (HA : MAna 𝔐 birth φ α nB N W Dc δc) (F : LV d' l w) :
    ∑ e : Evt 𝔐 Ret Jm δ nB, ‖rP hΨ (Sc.vb e.blk) e.cel e.com F‖ ^ 2 ≤ 2 * (10 * ((C : ℝ) + 1)) * ‖F‖ ^ 2 := by
  have h1 : ∀ g : Fin 10 × Fin (C + 1), ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => col H hC e = g),
      ‖rP hΨ (Sc.vb e.blk) e.cel e.com F‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
    intro g
    have h2 := fun (p : Evt 𝔐 Ret Jm δ nB → Prop) hp => lemma_8_7 (hΦ := hΨ) (rows_of HA p hp) F
    have h3 := h2 (fun e : Evt 𝔐 Ret Jm δ nB => col H hC e = g)
      fun e e' he he' hne hb x hx h3 h4 m hm m' hm' => col_sep H hC g e e' he he' hne hb x hx h3 h4 m hm m' hm'
    have gs : ∀ (f : Evt 𝔐 Ret Jm δ nB → ℝ) (p : Evt 𝔐 Ret Jm δ nB → Prop),
        ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter p, f e = ∑ e : {e // p e}, f e.1 := fun f p =>
      sum_subtype _ (fun e => by
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ e, h⟩⟩) f
    refine le_trans (le_of_eq ?_) h3
    refine Eq.trans ?_ (gs (fun e => ‖rP hΨ (Sc.vb e.blk) e.cel e.com F‖ ^ 2) (fun e => col H hC e = g))
    exact Finset.sum_congr (filter_congr_dec fun _ _ => Iff.rfl) fun _ _ => rfl
  have h5 : ∑ g : Fin 10 × Fin (C + 1), ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => col H hC e = g),
      ‖rP hΨ (Sc.vb e.blk) e.cel e.com F‖ ^ 2 = ∑ e : Evt 𝔐 Ret Jm δ nB, ‖rP hΨ (Sc.vb e.blk) e.cel e.com F‖ ^ 2 :=
    sum_fiberwise_of_maps_to (fun e _ => mem_univ (col H hC e)) _
  rw [← h5]
  refine (sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
  rw [sum_const, card_univ, color_card, nsmul_eq_mul]
  push_cast
  ring

end Color

end

end TrilinearHilbert.Manuscript.Modes

/-!
# Proposition 8.9 (pp. 72-73): square energy of the linear side

For a fixed basic-B role, `Z_{G,n} = ∑ₐ θₐ L^a_{G,n} B^a_n F` is the coarse output and `Z̃_{G,b} = R_G Z_{G,u_b}` the lifted
frozen output.  On a retained `v_b`-cell `J` it is the mode sum `∑ₘ βₘ ψₘ` over the list available at the `u_b`-cell
(Lemma 8.1).  `V_{G,b}` is the exact subtotal of the side modes.

* `sideM`, `Vs` — the side modes on a cell and their subtotal `V_{G,b}`;
* `vs_events` — `V_{G,b}` is the sum of the subtotals of the events of the block;
* `vs_orth` — the subtotals of the different minimal PRE components are almost orthogonal;
* `side_rows` — equation (24): the projections of all events of all groups, from Lemma 8.7 and Lemma 8.8;
* `event_err` — the exact subtotal of an event differs little from the projection;
* **`prop_8_9`** — `∑_{G,b} ‖V_{G,b}‖² ≤ G₀ ‖F‖² +` a negligible multiple of `|R|`.
-/

namespace TrilinearHilbert.Manuscript.Modes

open Finset MeasureTheory
open MeanZero Side
open Components
open scoped Classical

noncomputable section

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ}

/-! ### The side modes and their subtotal -/

section Side

variable (𝔐 : MData Sc d' Prim l w) (Ret : ℕ → ℤ → Prop) (Jm : ℕ) (δ : ℝ)

/-- The list available at the `u_b`-cell which contains the `v_b`-cell `c`. -/
def avl (b : ℕ) (c : ℤ) : Finset (Fin d') := 𝔐.lst b (gi l w (Sc.ub b) (lpt l w (Sc.vb b) c))

/-- **The linear-side modes** on the `v_b`-cell `c`. -/
def sideM (b : ℕ) (c : ℤ) : Finset (Fin d') :=
  (avl 𝔐 b c).filter fun m => ¬ (𝔐.sy (lpt l w (Sc.vb b) c)).Core Jm δ b m

variable {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ}
  (hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- **The exact subtotal `V_{G,b}` of the side modes**, on the retained `v_b`-cells. -/
def Vs (β : ℕ → ℤ → Fin d' → ℂ) (b : ℕ) : LV d' l w :=
  ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ Sc.vb b)).filter (Ret b), cu hΨ (Sc.vb b) c (sideM 𝔐 Jm δ b c) (β b c)

end Side

variable {𝔐 : MData Sc d' Prim l w} {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {nB N : ℕ}
  {W Dc δc : ℝ} {Ret : ℕ → ℤ → Prop} {Jm : ℕ} {δ : ℝ}
  {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

theorem Evt.cel_mem (e : Evt 𝔐 Ret Jm δ nB) : e.cel ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb e.blk) := by
  have h1 : (e.1.1.2 : ℕ) < 2 ^ Sc.vb e.blk := e.1.1.2.2
  refine Finset.mem_Ico.2 ⟨Int.natCast_nonneg _, ?_⟩
  show ((e.1.1.2 : ℕ) : ℤ) < 2 ^ Sc.vb e.blk
  exact_mod_cast h1

/-- The event of a side mode on a retained cell. -/
def Evt.mk' {b : ℕ} (hb : b < nB) {n : ℕ} (hn : n < 2 ^ Sc.vb b) (hR : Ret b (n : ℤ)) (m : Fin d')
    (hm : m ∈ (𝔐.sy (lpt l w (Sc.vb b) (n : ℤ))).list b)
    (hc : ¬ (𝔐.sy (lpt l w (Sc.vb b) (n : ℤ))).Core Jm δ b m) : Evt 𝔐 Ret Jm δ nB :=
  Subtype.mk ((⟨⟨b, hb⟩, ⟨n, hn⟩⟩ : Σ i : Fin nB, Fin (2 ^ Sc.vb i)),
    (𝔐.sy (lpt l w (Sc.vb b) (n : ℤ))).E b 0 m) ⟨hR, m, hm, hc, rfl⟩

/-- **The side modes on a cell are the disjoint union of the components of its events.** -/
theorem side_union {b : ℕ} (hb : b < nB) {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb b)) (hR : Ret b c) :
    sideM 𝔐 Jm δ b c = ((univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter fun e => e.blk = b ∧ e.cel = c).biUnion
      fun e => e.com := by
  ext m
  rw [mem_biUnion]
  constructor
  · intro hm
    have h1 := mem_filter.1 hm
    have h2 := Finset.mem_Ico.1 hc
    obtain ⟨n, hn⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, (Int.toNat_of_nonneg h2.1).symm⟩
    have h3 : n < 2 ^ Sc.vb b := by
      have h4 := h2.2
      rw [hn] at h4
      exact_mod_cast h4
    subst hn
    refine ⟨Evt.mk' hb h3 hR m h1.1 h1.2, ?_, ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, rfl, rfl⟩
    · exact self_mem_comp _ h1.1
  · rintro ⟨e, he, hm⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 he
    have h3 : gi l w (Sc.vb e.blk) (lpt l w (Sc.vb b) c) = e.cel := by
      rw [h1, h2]
      exact gi_lpt 𝔐.wpos _ _
    obtain ⟨m₀, _, h5, h6⟩ := e.rd h3
    rw [h6, h1] at hm
    rw [h1] at h5
    have h7 := mem_comp.1 hm
    exact mem_filter.2 ⟨h7.1, fun h8 => h5 ((System.core_const h7.2).2 h8)⟩

/-- **`V_{G,b}` as a sum over the events of the block.** -/
theorem vs_events {b : ℕ} (hb : b < nB) (β : ℕ → ℤ → Fin d' → ℂ) :
    Vs 𝔐 Ret Jm δ hΨ β b = ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b),
      cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel) := by
  have h1 : ∀ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b),
      e.cel ∈ (Finset.Ico (0 : ℤ) (2 ^ Sc.vb b)).filter (Ret b) := by
    intro e he
    have h2 : e.blk = b := (mem_filter.1 he).2
    have h3 := e.cel_mem
    have h4 := e.ret
    rw [h2] at h3 h4
    exact mem_filter.2 ⟨h3, h4⟩
  rw [← sum_fiberwise_of_maps_to h1]
  unfold Vs
  refine sum_congr rfl fun c hc => ?_
  have h5 := mem_filter.1 hc
  rw [filter_filter]
  have h6 : cu hΨ (Sc.vb b) c (sideM 𝔐 Jm δ b c) (β b c) =
      ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b ∧ e.cel = c),
        ∑ m ∈ e.com, β b c m • gen hΨ (Sc.vb b) c m := by
    unfold cu
    rw [side_union (nB := nB) hb h5.1 h5.2]
    refine sum_biUnion fun e he e' he' hne => ?_
    obtain ⟨-, g1, g2⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨-, g1', g2'⟩ := mem_filter.1 (mem_coe.1 he')
    have g3 : gi l w (Sc.vb e.blk) (lpt l w (Sc.vb b) c) = e.cel := by
      rw [g1, g2]
      exact gi_lpt 𝔐.wpos _ _
    have g4 : gi l w (Sc.vb e'.blk) (lpt l w (Sc.vb b) c) = e'.cel := by
      rw [g1', g2']
      exact gi_lpt 𝔐.wpos _ _
    show Disjoint e.com e'.com
    rw [disjoint_left]
    intro m hm hm'
    exact (sep_same hne (g1.trans g1'.symm) g3 g4 hm hm').1 rfl
  rw [h6]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨-, g1, g2⟩ := mem_filter.1 he
  rw [g1, g2]
  rfl

/-- **The subtotals of the different components are almost orthogonal.** -/
theorem vs_orth (H : MAna 𝔐 birth φ α nB N W Dc δc) {b : ℕ} (hb : b < nB) (β : ℕ → ℤ → Fin d' → ℂ) :
    ‖Vs 𝔐 Ret Jm δ hΨ β b‖ ^ 2 ≤ 2 * ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b),
      ‖cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel)‖ ^ 2 := by
  have h1 := fun (p : Evt 𝔐 Ret Jm δ nB → Prop) hp => rows_syn (hΦ := hΨ) (rows_of H p hp)
    fun e => β e.1.blk e.1.cel
  have h1 := h1 (fun e : Evt 𝔐 Ret Jm δ nB => e.blk = b)
    fun e e' he he' hne _ x _ h3 h4 m hm m' hm' => sep_same hne (he.trans he'.symm) h3 h4 hm hm'
  have hmem : ∀ e : Evt 𝔐 Ret Jm δ nB,
      e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b) ↔ e.blk = b := fun e => by
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ e, h⟩⟩
  have e1 : ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b),
      cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel) = ∑ e : {e : Evt 𝔐 Ret Jm δ nB // e.blk = b},
        cu hΨ (Sc.vb e.1.blk) e.1.cel e.1.com (β e.1.blk e.1.cel) :=
    sum_subtype _ hmem fun e => cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel)
  have e2 : ∑ e ∈ (univ : Finset (Evt 𝔐 Ret Jm δ nB)).filter (fun e => e.blk = b),
      ‖cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel)‖ ^ 2 = ∑ e : {e : Evt 𝔐 Ret Jm δ nB // e.blk = b},
        ‖cu hΨ (Sc.vb e.1.blk) e.1.cel e.1.com (β e.1.blk e.1.cel)‖ ^ 2 :=
    sum_subtype _ hmem fun e => ‖cu hΨ (Sc.vb e.blk) e.cel e.com (β e.blk e.cel)‖ ^ 2
  rw [vs_events hb β, e1, e2]
  convert h1

/-- **The exact subtotal of an event and its projection.** -/
theorem event_err (H : MAna 𝔐 birth φ α nB N W Dc δc) (e : Evt 𝔐 Ret Jm δ nB) {β : Fin d' → ℂ} {Bβ : ℝ}
    (hβ : ∑ m ∈ avl 𝔐 e.blk e.cel, ‖β m‖ ≤ Bβ) {Z : LV d' l w}
    (hZ : RR (cS_meas l w (Sc.vb e.blk) e.cel) Z = cu hΨ (Sc.vb e.blk) e.cel (avl 𝔐 e.blk e.cel) β) :
    ‖cu hΨ (Sc.vb e.blk) e.cel e.com β‖ ^ 2 ≤ 2 * ‖rP hΨ (Sc.vb e.blk) e.cel e.com Z‖ ^ 2 +
      2 * ((2 * Dc / 𝔐.Xi + δc) ^ 2 * (N * W) * Bβ ^ 2 * (mur l w).real (cS l w (Sc.vb e.blk) e.cel)) := by
  have hBβ : 0 ≤ Bβ := (sum_nonneg fun _ _ => norm_nonneg _).trans hβ
  -- the list at any point of the cell
  have havl : ∀ x, gi l w (Sc.vb e.blk) x = e.cel → avl 𝔐 e.blk e.cel = 𝔐.lst e.blk (gi l w (Sc.ub e.blk) x) := by
    intro x hx
    show 𝔐.lst e.blk (gi l w (Sc.ub e.blk) (lpt l w (Sc.vb e.blk) e.cel)) = _
    rw [gi_coarse 𝔐.wpos (Sc.ubvb e.blk) (e.pt_cel.trans hx.symm)]
  have hsub : e.com ⊆ avl 𝔐 e.blk e.cel := e.lsub _ e.pt_cel
  have hb : Born l w birth (Sc.vb e.blk) e.cel e.com := fun m hm x hx h1 =>
    H.born x hx e.blk e.blk_lt m (e.lsub x h1 hm)
  have hb' : Born l w birth (Sc.vb e.blk) e.cel (avl 𝔐 e.blk e.cel \ e.com) := fun m hm x hx h1 =>
    H.born x hx e.blk e.blk_lt m (by
      rw [← havl x h1]
      exact (mem_sdiff.1 hm).1)
  -- a mode outside the component is not adjacent to a mode inside
  have hpair : Pair l w φ (2 * Dc / 𝔐.Xi + δc) (Sc.vb e.blk) e.cel e.com (Sc.vb e.blk) e.cel
      (avl 𝔐 e.blk e.cel \ e.com) := by
    refine pair_sep H le_rfl e.blk_lt (fun x _ h1 => e.lsub x h1) (fun x _ h1 => ?_) fun x _ h1 _ m hm m' hm' h2 => ?_
    · rw [← havl x h1]
      exact Finset.sdiff_subset
    · obtain ⟨m₀, _, _, h5⟩ := e.rd h1
      have h6 := mem_sdiff.1 hm'
      refine h6.2 ?_
      rw [h5] at hm ⊢
      have h7 := mem_comp.1 hm
      have h8 : m' ∈ (𝔐.sy x).list e.blk := by
        have h9 := h6.1
        rw [havl x h1] at h9
        exact h9
      exact mem_comp.2 ⟨h8, h7.2.trans (Conn.edge h7.1 h8 h2)⟩
  have hκ := H.κ0
  have h1 := proj_err (hΦ := hΨ) hb hb' Finset.disjoint_sdiff hκ H.W0 (fun m _ => H.low m) hpair (β := β) (B := Bβ)
    ((sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => norm_nonneg _).trans hβ)
  have h2 := proj_subtotal (hΦ := hΨ) (h := Sc.vb e.blk) (c := e.cel) hsub β
  have h3 : rP hΨ (Sc.vb e.blk) e.cel e.com (cu hΨ (Sc.vb e.blk) e.cel (avl 𝔐 e.blk e.cel) β) =
      rP hΨ (Sc.vb e.blk) e.cel e.com Z := by
    rw [← hZ, rP_cut (cS_meas l w (Sc.vb e.blk) e.cel) fun _ _ h => h]
  rw [h3] at h2
  obtain ⟨T, hT⟩ : ∃ T, T = cu hΨ (Sc.vb e.blk) e.cel e.com β := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = rP hΨ (Sc.vb e.blk) e.cel e.com Z := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rP hΨ (Sc.vb e.blk) e.cel e.com
    (cu hΨ (Sc.vb e.blk) e.cel (avl 𝔐 e.blk e.cel \ e.com) β) := ⟨_, rfl⟩
  rw [← hT, ← hP, ← hQ] at h2
  rw [← hQ] at h1
  rw [← hT, ← hP]
  have h4 : ‖T‖ ≤ ‖P‖ + ‖Q‖ := by
    have e1 : T = P - Q := by
      rw [← h2]
      abel
    rw [e1]
    exact norm_sub_le _ _
  have h5 : ‖T‖ ^ 2 ≤ 2 * ‖P‖ ^ 2 + 2 * ‖Q‖ ^ 2 := by
    have h6 := pow_le_pow_left₀ (norm_nonneg T) h4 2
    nlinarith [sq_nonneg (‖P‖ - ‖Q‖)]
  refine h5.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_two))
  have h7 : (e.com.card : ℝ) ≤ N := by
    have h8 := (card_le_card (e.lsub _ e.pt_cel)).trans (H.card _ e.pt_root e.blk e.blk_lt)
    exact_mod_cast h8
  have h9 : (0 : ℝ) ≤ (mur l w).real (cS l w (Sc.vb e.blk) e.cel) := measureReal_nonneg
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h7 H.W0) (sq_nonneg _)) (sq_nonneg _)) h9

/-! ### All groups -/

section Groups

variable {𝒢 : Type*} [Fintype 𝒢] {𝔐g : 𝒢 → MData Sc d' Prim l w} {Rg : 𝒢 → ℕ → ℤ → Prop}

/-- The sum over the events of one group. -/
theorem sigma_group (f : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) → ℝ) (G : 𝒢) :
    ∑ k ∈ (univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter (fun k => k.1 = G), f k = ∑ e, f ⟨G, e⟩ := by
  rw [sum_filter, Fintype.sum_sigma, sum_eq_single G]
  · exact sum_congr rfl fun e _ => if_pos rfl
  · exact fun G' _ hG' => sum_eq_zero fun e _ => if_neg hG'
  · exact fun h => absurd (mem_univ G) h

/-- **The number of events of all groups at a point**, when at most `NG` groups are retained there. -/
theorem all_count {M A B : ℝ} (H : ∀ G, ChainPar (𝔐g G) nB Jm δ M A B) {C : ℕ}
    (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)
    (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) {NG : ℕ} {x : ℝ} (hx : x ∈ Ro l w)
    (hNG : (univ.filter fun G => ∃ i < nB, Rg G i (gi l w (Sc.vb i) x)).card ≤ NG) :
    ((univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter
      fun k => gi l w (Sc.vb k.2.blk) x = k.2.cel).card ≤ NG * (10 * (C + 1) * N) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset 𝒢, S = univ.filter fun G => ∃ i < nB, Rg G i (gi l w (Sc.vb i) x) := ⟨_, rfl⟩
  have hmaps : ∀ k ∈ (univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter
      (fun k => gi l w (Sc.vb k.2.blk) x = k.2.cel), k.1 ∈ S := by
    intro k hk
    have h1 := (mem_filter.1 hk).2
    rw [hS]
    refine mem_filter.2 ⟨mem_univ _, k.2.blk, k.2.blk_lt, ?_⟩
    rw [h1]
    exact k.2.ret
  rw [card_eq_sum_card_fiberwise (f := fun k : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) => k.1) (t := S)
    (fun k hk => mem_coe.2 (hmaps k (mem_coe.1 hk)))]
  have h2 : ∀ G ∈ S, (((univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter
      (fun k => gi l w (Sc.vb k.2.blk) x = k.2.cel)).filter fun k => k.1 = G).card ≤ 10 * (C + 1) * N := by
    intro G _
    refine le_trans ?_ (evt_count (H G) hC (HA G) (Ret := Rg G) hx)
    have h3 : ((univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter
        (fun k => gi l w (Sc.vb k.2.blk) x = k.2.cel)).filter (fun k => k.1 = G) ⊆
          ((univ : Finset (Evt (𝔐g G) (Rg G) Jm δ nB)).filter fun e => gi l w (Sc.vb e.blk) x = e.cel).image
            fun e => (⟨G, e⟩ : Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) := by
      rintro ⟨G', e⟩ hk
      obtain ⟨h4, h5⟩ := mem_filter.1 hk
      have h5' : G' = G := h5
      subst h5'
      exact mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ e, (mem_filter.1 h4).2⟩, rfl⟩
    exact (card_le_card h3).trans card_image_le
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [hS]
  exact hNG

end Groups

/-! ### The proposition -/

section Final

variable {d : ℕ} {birthΦ : Fin d → Set ℝ} {φΦ : ℝ → Fin d → ℂ} {αΦ : Fin d → ℝ} {D : ℝ} {𝒢 : Type*} [Fintype 𝒢]
  {Use : 𝒢 → ℕ → ℤ → Prop} {Sep : ℕ → Fin d → Fin d → Prop} {BΦ WΦ τ Dm : ℝ} {𝔐g : 𝒢 → MData Sc d' Prim l w}
  {Rg : 𝒢 → ℕ → ℤ → Prop} {𝒜 : Type*} [Fintype 𝒜]

omit [Fintype 𝒢] in
/-- **The frozen output** of the group `G` at depth `n`: a coupled average of `L^a_{G,n} B^a_n F`. -/
def Zfr (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d))
    (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) (n : ℕ) : LV d l w :=
  ∑ a, θ a • Zg hΦ (bm a) (mk a) (u a) F G n

/-- The squared constant of the composed rows. -/
def cGo (C : ℕ) (ρ D : ℝ) (m : ℕ) : ℝ :=
  2 * (2 * (10 * ((C : ℝ) + 1)) * ρ ^ 2 * cwD D 1 ^ 2) * vwD D (m + 1) ^ 2

/-- **Equation (24)**: the projections of the lifted frozen outputs to all events of all groups. -/
theorem side_rows (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (θ : 𝒜 → ℂ)
    {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ a G, Fam l w D (bm a G) birthΦ φΦ αΦ)
    (hS : ∀ a, Sepd l w birthΦ φΦ αΦ (bm a) Use Sep BΦ WΦ τ Dm) {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ a j, Fam l w D (mk a j) birthΦ φΦ αΦ) {u : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hu : ∀ a, (u a).length ≤ m)
    (F : LV d l w)
    -- the lift of Lemma 8.1
    {R : 𝒢 → (LV d l w →L[ℂ] LV d' l w)} {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ G g, ‖R G g‖ ≤ ρ * ‖g‖)
    (hRc : ∀ G {E : Set ℝ} (hE : MeasurableSet E) g, R G (RR hE g) = RR hE (R G g))
    -- the retained cells have certified decision cells
    (hcert : ∀ G i c, i < nB → c ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb i) → Rg G i c →
      Use G (Sc.ub i) (gi l w (Sc.ub i) (lpt l w (Sc.vb i) c)))
    {M A B : ℝ} (H : ∀ G, ChainPar (𝔐g G) nB Jm δ M A B) {C : ℕ}
    (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)
    (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) :
    ∑ k : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB), ‖rP hΨ (Sc.vb k.2.blk) k.2.cel k.2.com
      (R k.1 (Zfr hΦ θ bm mk u F k.1 (Sc.ub k.2.blk)))‖ ^ 2 ≤ (∑ a, ‖θ a‖) ^ 2 * (cGo C ρ D m * ‖F‖ ^ 2) := by
  have hC0 : (0 : ℝ) < 2 * (10 * ((C : ℝ) + 1)) := by positivity
  have hdec := decRows_modes (l := l) (w := w) (Use := Use) (hΨ := hΨ)
    (grp := fun k : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) => k.1) (dep := fun k => Sc.ub k.2.blk)
    (c := fun k => gi l w (Sc.ub k.2.blk) (lpt l w (Sc.vb k.2.blk) k.2.cel)) hρ hR hRc
    (dv := fun k => Sc.vb k.2.blk) (cv := fun k => k.2.cel) (M := fun k => k.2.com)
    (fun k => hcert k.1 k.2.blk k.2.cel k.2.blk_lt k.2.cel_mem k.2.ret)
    (fun k x _ hx => gi_coarse hw (Sc.ubvb k.2.blk) (hx.trans k.2.pt_cel.symm)) hC0
    (fun G F' => by
      show ∑ k ∈ (univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter (fun k => k.1 = G),
        ‖rP hΨ (Sc.vb k.2.blk) k.2.cel k.2.com F'‖ ^ 2 ≤ 2 * (10 * ((C : ℝ) + 1)) * ‖F'‖ ^ 2
      rw [sigma_group (fun k => ‖rP hΨ (Sc.vb k.2.blk) k.2.cel k.2.com F'‖ ^ 2) G]
      exact one_group (H G) hC (HA G) F')
  have h1 := lemma_8_8 hw hD hdec hΦ θ hG hS hF hu F
  refine h1.trans (le_of_eq ?_)
  unfold cGo
  ring

/-- **Proposition 8.9 (square energy of the linear side).**  `β G b c` are the coefficients of the mode sum of the lifted
frozen output on the retained `v_b`-cell `c`, with `ℓ¹` norm at most `Bβ`.  The first term is `G₀ ‖F‖²`; the second is the
total of the additive errors, which is negligible since `(2 D_c/Ξ + δ_c)²` is a large negative power of the budget. -/
theorem prop_8_9 (hw : 0 < w) (hD : 2 ≤ D)
    (hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (θ : 𝒜 → ℂ)
    {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)} (hG : ∀ a G, Fam l w D (bm a G) birthΦ φΦ αΦ)
    (hS : ∀ a, Sepd l w birthΦ φΦ αΦ (bm a) Use Sep BΦ WΦ τ Dm) {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)}
    (hF : ∀ a j, Fam l w D (mk a j) birthΦ φΦ αΦ) {u : 𝒜 → List (ℕ × Bool)} {m : ℕ} (hu : ∀ a, (u a).length ≤ m)
    (F : LV d l w) {R : 𝒢 → (LV d l w →L[ℂ] LV d' l w)} {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ G g, ‖R G g‖ ≤ ρ * ‖g‖)
    (hRc : ∀ G {E : Set ℝ} (hE : MeasurableSet E) g, R G (RR hE g) = RR hE (R G g))
    (hcert : ∀ G i c, i < nB → c ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb i) → Rg G i c →
      Use G (Sc.ub i) (gi l w (Sc.ub i) (lpt l w (Sc.vb i) c)))
    {M A B : ℝ} (H : ∀ G, ChainPar (𝔐g G) nB Jm δ M A B) {C : ℕ}
    (hC : 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + (1 / 10 : ℝ)⁻¹ * B * harm ⌊M⌋₊) ≤ (C : ℝ) + 1)
    (HA : ∀ G, MAna (𝔐g G) birth φ α nB N W Dc δc) (hW : 0 ≤ W) {κ : ℝ}
    (hκ : ∀ G, 2 * Dc / (𝔐g G).Xi + δc ≤ κ)
    -- the mode sums of Lemma 8.1
    {β : 𝒢 → ℕ → ℤ → Fin d' → ℂ} {Bβ : ℝ}
    (hβ : ∀ G i c, i < nB → Rg G i c → ∑ j ∈ avl (𝔐g G) i c, ‖β G i c j‖ ≤ Bβ)
    (hZ : ∀ G i c, i < nB → c ∈ Finset.Ico (0 : ℤ) (2 ^ Sc.vb i) → Rg G i c →
      RR (cS_meas l w (Sc.vb i) c) (R G (Zfr hΦ θ bm mk u F G (Sc.ub i))) =
        cu hΨ (Sc.vb i) c (avl (𝔐g G) i c) (β G i c))
    -- the number of retained groups at a point
    {NG : ℕ} (hNG : ∀ x ∈ Ro l w, (univ.filter fun G => ∃ i < nB, Rg G i (gi l w (Sc.vb i) x)).card ≤ NG) :
    ∑ G, ∑ b ∈ range nB, ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) b‖ ^ 2 ≤
      4 * ((∑ a, ‖θ a‖) ^ 2 * (cGo C ρ D m * ‖F‖ ^ 2)) +
        4 * (κ ^ 2 * (N * W) * Bβ ^ 2 * (((NG * (10 * (C + 1) * N) : ℕ) : ℝ) * w)) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  obtain ⟨K, hK⟩ : ∃ K, K = κ ^ 2 * (N * W) * Bβ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hW)) (sq_nonneg _)
  -- the squared subtotals, projections and measures of all events
  obtain ⟨f, hf⟩ : ∃ f : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) → ℝ, ∀ k, f k =
      ‖cu hΨ (Sc.vb k.2.blk) k.2.cel k.2.com (β k.1 k.2.blk k.2.cel)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) → ℝ, ∀ k, P k = ‖rP hΨ (Sc.vb k.2.blk) k.2.cel k.2.com
      (R k.1 (Zfr hΦ θ bm mk u F k.1 (Sc.ub k.2.blk)))‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) → ℝ, ∀ k, ν k =
      (mur l w).real (cS l w (Sc.vb k.2.blk) k.2.cel) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ k, f k ≤ 2 * P k + 2 * (K * ν k) := by
    intro k
    rw [hf, hP, hν, hK]
    refine (event_err (hΨ := hΨ) (HA k.1) k.2 (hβ k.1 _ _ k.2.blk_lt k.2.ret)
      (hZ k.1 _ _ k.2.blk_lt k.2.cel_mem k.2.ret)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hW)) (sq_nonneg _)) measureReal_nonneg) zero_le_two)
    exact pow_le_pow_left₀ (HA k.1).κ0 (hκ k.1) 2
  -- the blocks of one group
  have h2 : ∀ G, ∑ b ∈ range nB, ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) b‖ ^ 2 ≤ 2 * ∑ e, f ⟨G, e⟩ := by
    intro G
    have h3 : ∑ b ∈ range nB, ∑ e ∈ (univ : Finset (Evt (𝔐g G) (Rg G) Jm δ nB)).filter (fun e => e.blk = b), f ⟨G, e⟩ =
        ∑ e, f ⟨G, e⟩ :=
      sum_fiberwise_of_maps_to (fun e _ => mem_range.2 (Evt.blk_lt e)) _
    rw [← h3, mul_sum]
    refine sum_le_sum fun b hb => ?_
    refine (vs_orth (hΨ := hΨ) (HA G) (mem_range.1 hb) (β G)).trans (le_of_eq ?_)
    exact congrArg (fun y : ℝ => 2 * y) (sum_congr rfl fun e _ => (hf ⟨G, e⟩).symm)
  -- equation (24)
  have h4 : ∑ k, P k ≤ (∑ a, ‖θ a‖) ^ 2 * (cGo C ρ D m * ‖F‖ ^ 2) := by
    rw [sum_congr rfl fun k _ => hP k]
    exact side_rows hw hD hΦ θ hG hS hF hu F hρ hR hRc hcert H hC HA
  -- the total measure of the cells
  have h5 : ∑ k, ν k ≤ ((NG * (10 * (C + 1) * N) : ℕ) : ℝ) * w := by
    have h6 : ∀ᵐ x ∂(mur l w), ((univ : Finset (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB)).filter
        fun k => x ∈ cS l w (Sc.vb k.2.blk) k.2.cel).card ≤ NG * (10 * (C + 1) * N) := by
      filter_upwards [ae_restrict_mem hI] with x hx
      refine le_trans (le_of_eq (congrArg card ?_)) (all_count H hC HA hx (hNG x hx))
      ext k
      rw [mem_filter, mem_filter]
      exact Iff.rfl
    have h7 := meas_sum (μ := mur l w)
      (J := fun k : (Σ G, Evt (𝔐g G) (Rg G) Jm δ nB) => cS l w (Sc.vb k.2.blk) k.2.cel)
      (fun k => cS_meas l w _ _) h6
    have h8 : (mur l w).real Set.univ = w := by
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left]
    rw [h8] at h7
    rw [sum_congr rfl fun k _ => hν k]
    exact h7
  have h9 : ∑ G, ∑ e, f ⟨G, e⟩ = ∑ k, f k := (Fintype.sum_sigma f).symm
  calc ∑ G, ∑ b ∈ range nB, ‖Vs (𝔐g G) (Rg G) Jm δ hΨ (β G) b‖ ^ 2
      ≤ ∑ G, 2 * ∑ e, f ⟨G, e⟩ := sum_le_sum fun G _ => h2 G
    _ = 2 * ∑ k, f k := by rw [← mul_sum, h9]
    _ ≤ 2 * ∑ k, (2 * P k + 2 * (K * ν k)) := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h1 k) zero_le_two
    _ = 4 * ∑ k, P k + 4 * (K * ∑ k, ν k) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
        ring
    _ ≤ 4 * ((∑ a, ‖θ a‖) ^ 2 * (cGo C ρ D m * ‖F‖ ^ 2)) + 4 * (K * (((NG * (10 * (C + 1) * N) : ℕ) : ℝ) * w)) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hK0) (by norm_num))
    _ = 4 * ((∑ a, ‖θ a‖) ^ 2 * (cGo C ρ D m * ‖F‖ ^ 2)) +
          4 * (κ ^ 2 * (N * W) * Bβ ^ 2 * (((NG * (10 * (C + 1) * N) : ℕ) : ℝ) * w)) := by rw [hK]

end Final

end

end TrilinearHilbert.Manuscript.Modes
