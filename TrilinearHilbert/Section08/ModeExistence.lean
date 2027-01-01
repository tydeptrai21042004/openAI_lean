/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Uses
import TrilinearHilbert.Section08.ModeCounting

/-!
# Section 8: existence of the modes

## Contents

1. Section 8.1-8.2: the permanent labels of the modes
2. Section 8.1-8.2: the mode construction satisfies `ModeIn.Ok` and `LiftIn.Ok`
3. Lemma 8.1 for all columns of all groups, with the parameters of Section 8.3
4. The input of the mode construction for one attempt
-/

/-!
# Section 8.1-8.2: the permanent labels of the modes

* `lift_cell_sub`, `frozen_lift_sub` — the synthesis identity of Lemma 8.1 when modes of **later** first matches may be active inside the cell;
* `LocIn` — the localized outputs of one role (without a lift);
* `MSrc` — the input of the mode construction: the localized outputs, the gauges, the matched masks of the maximal pads, and the
  expansions of Lemma 8.1 at the first matches;
* `MSrc.Lab`, `MSrc.dd` — a mode is a first match (column of a role, group, cell) with an index of its expansion; the labels are permanent;
* `MSrc.Ok` — the properties; `fst_unique` — the first match on a path is unique;
* `MSrc.cat`, **`MSrc.cat_ok`** — the catalogue `Cat` of a role and a group satisfies all conditions `Cat.Ok`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

private theorem mem_im {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β d f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

private theorem mem_un {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @Union.union _ (@Finset.instUnion α d) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

private theorem mem_bi {α β : Type*} {d : DecidableEq β} {f : α → Finset β} {s : Finset α} {b : β} :
    b ∈ @Finset.biUnion α β d s f ↔ ∃ a ∈ s, b ∈ f a := Finset.mem_biUnion


noncomputable section

/-! ### The synthesis identity with later first matches -/

section LiftSub

variable {d d' : ℕ} {l w : ℝ} {birthΦ : Fin d → Set ℝ} {φΦ : ℝ → Fin d → ℂ} {αΦ : Fin d → ℝ} {birth' : Fin d' → Set ℝ}
  {φ' : ℝ → Fin d' → ℂ} {α' : Fin d' → ℝ} {𝔏 : LData d d' φΦ φ' αΦ α'}

/-- **The synthesis identity on a cell.**  The modes of `L` are active on the whole cell; every other mode of a column in `M` is inactive. -/
theorem lift_cell_sub {hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))}
    {hΨ : ∀ i, MemLp (birthColumn birth' φ' α' i) 2 ((volume : Measure ℝ).restrict (Ro l w))} {δc Dm W : ℝ}
    (H : LBound 𝔏 δc Dm W) {h : ℕ} {c : ℤ} {M : Finset (Fin d)} {L : Finset (Fin d')}
    (hbΦ : Born l w birthΦ h c M) (hbΨ : Born l w birth' h c L)
    (hM : ∀ i ∈ M, ∀ x ∈ Ro l w, gi l w h x = c → x ∈ 𝔏.Mt i)
    (hL1 : ∀ m ∈ L, ∀ x ∈ Ro l w, gi l w h x = c → x ∈ 𝔏.E m)
    (hL2 : ∀ m, 𝔏.own m ∈ M → ∀ x ∈ Ro l w, gi l w h x = c → x ∈ 𝔏.E m → m ∈ L) {β : Fin d → ℂ} {F : LV d l w}
    (hF : RR (cS_meas l w h c) F = cu hΦ h c M β) (hβ : ∀ i, i ∉ M → β i = 0) :
    RR (cS_meas l w h c) (RG l w H F) = cu hΨ h c L fun m => β (𝔏.own m) * 𝔏.am m := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have e1 : RR (cS_meas l w h c) (RG l w H F) = RG l w H (cu hΦ h c M β) := by
    rw [← hF]
    exact (ptL_comm (lf_op H) (cS_meas l w h c) F).symm
  rw [e1]
  refine Lp.ext ?_
  filter_upwards [ptL_ae (lf_op H) (cu hΦ h c M β), cu_ae (hΦ := hΦ) hbΦ β,
    cu_ae (hΦ := hΨ) hbΨ fun m => β (𝔏.own m) * 𝔏.am m, ae_restrict_mem hI] with x a1 a2 a3 a4
  have a1' : RG l w H (cu hΦ h c M β) x = 𝔏.lf x (cu hΦ h c M β x) := a1
  rw [a1', a2, a3]
  by_cases hx : x ∈ cS l w h c
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have h1 : ∑ i, (if i ∈ M then β i else 0) • privateColumn φΦ αΦ i x =
        ∑ i, β i • privateColumn φΦ αΦ i x := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ M
      · rw [if_pos hi]
      · rw [if_neg hi, hβ i hi]
    rw [h1, lf_syn x fun i hi => hM i (by_contra fun h2 => hi (hβ i h2)) x a4 hx]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ L
    · rw [if_pos hm, if_pos (hL1 m hm x a4 hx)]
    · rw [if_neg hm]
      by_cases hE : x ∈ 𝔏.E m
      · have h2 : β (𝔏.own m) = 0 := hβ _ fun h3 => hm (hL2 m h3 x a4 hx hE)
        rw [if_pos hE, h2, zero_mul]
      · rw [if_neg hE]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, (lf_op H).zero]

end LiftSub

/-! ### The input of the mode construction -/

/-- **The localized outputs of one role**, as in `LiftIn`, without the lifts. -/
structure LocIn (l w : ℝ) (𝒢 : Type*) where
  d : ℕ
  birthΦ : Fin d → Set ℝ
  φΦ : ℝ → Fin d → ℂ
  αΦ : Fin d → ℝ
  hΦ : ∀ i, MemLp (birthColumn birthΦ φΦ αΦ i) 2 ((volume : Measure ℝ).restrict (Ro l w))
  nA : ℕ
  θ : Fin nA → ℂ
  bm : Fin nA → 𝒢 → ℕ → ℤ → Finset (Fin d)
  mkf : Fin nA → ℕ → ℕ → ℤ → Finset (Fin d)
  u : Fin nA → List (ℕ × Bool)
  F : LV d l w
  Use : 𝒢 → ℕ → ℤ → Prop

/-- **The addresses of the possible first matches**: a main column of a role, a group, a depth and a cell. -/
abbrev Adr (d : Fin 4 → ℕ) (𝒢 : Type*) (N : ℕ) := (Σ j : Fin 4, Fin (d j)) × 𝒢 × Fin (N + 1) × Fin (2 ^ N)

/-- **The input of the mode construction.**  `mt j g n c` are the main columns of the role `j` matched by the maximal pad of the group `g` on the
cell `(n, c)`; `ex` are the expansions of Lemma 8.1; `pd, pv` the horizontal vectors of the columns; `i₀` is any column of the role. -/
structure MSrc (l w : ℝ) (𝒢 : Type*) where
  loc : Fin 4 → LocIn l w 𝒢
  i₀ : ∀ j, Fin (loc j).d
  dg : 𝒢 → ℕ
  gau : ∀ g, Gau (dg g)
  pd : (Σ j : Fin 4, Fin (loc j).d) → ℕ
  pv : ∀ q, Fin (pd q) → ℝ
  mt : ∀ j : Fin 4, 𝒢 → ℕ → ℤ → Finset (Fin (loc j).d)
  N : ℕ
  ex : Adr (fun j => (loc j).d) 𝒢 N → FExp
  α₀ : ℝ

variable {l w : ℝ} {𝒢 : Type*}

namespace MSrc

section Labels

variable (𝔪 : MSrc l w 𝒢)

/-- The addresses of `𝔪`. -/
abbrev Ad := Adr (fun j => (𝔪.loc j).d) 𝒢 𝔪.N

/-- **The mode labels.** -/
abbrev Lab := Σ a : 𝔪.Ad, Fin (𝔪.ex a).n

/-- **The first match** at an address. -/
def Fst (a : 𝔪.Ad) : Prop :=
  a.1.2 ∈ 𝔪.mt a.1.1 a.2.1 a.2.2.1.val (a.2.2.2.val : ℤ) ∧
    ∀ n < a.2.2.1.val, a.1.2 ∉ 𝔪.mt a.1.1 a.2.1 n (gi l w n (lpt l w a.2.2.1.val (a.2.2.2.val : ℤ)))

/-- The column of an address, for the role `j`. -/
def own (j : Fin 4) (q : Σ j : Fin 4, Fin (𝔪.loc j).d) : Fin (𝔪.loc j).d :=
  if h : q.1 = j then cast (congrArg (fun k : Fin 4 => Fin (𝔪.loc k).d) h) q.2 else 𝔪.i₀ j

end Labels

/-- **The properties of the input.**  `Df` bounds the expansions, `Dm` the number of the matched columns at a point, `δc` the error of the
expansions and `WΦ` the inverse private weights of the main columns. -/
structure Ok (𝔪 : MSrc l w 𝒢) (p : Inp) (X : ℝ) (Df Dm : ℕ) (δc WΦ : ℝ) : Prop where
  w0 : 0 < w
  O : p.Ok
  -- the gauges
  gO : ∀ g, (𝔪.gau g).Ok X
  gδ : ∀ g, 8 * (𝔪.gau g).δ * 𝔪.dg g ≤ 1
  gδ4 : ∀ g, (𝔪.gau g).δ ≤ 1 / 4
  Q0 : ∀ g, (𝔪.gau g).Q0 ≤ p.D
  fC : ∀ g, fouK 5 (𝔪.gau g).δ X (𝔪.dg g) (𝔪.gau g).Q0 ≤ p.Cf
  cC : ∀ g, 2 * cutK 5 (𝔪.gau g).δ (𝔪.dg g) ≤ p.Cf
  -- the matched masks
  mon : ∀ j g x s t, s ≤ t → 𝔪.mt j g s (gi l w s x) ⊆ 𝔪.mt j g t (gi l w t x)
  crd : ∀ j g, ∀ x ∈ Ro l w, ∀ s, (𝔪.mt j g s (gi l w s x)).card ≤ Dm
  -- the expansions
  nil : ∀ a, ¬ 𝔪.Fst a → (𝔪.ex a).n = 0
  exO : ∀ a : 𝔪.Ad, 𝔪.Fst a → (𝔪.ex a).Ok (fun y => (𝔪.loc a.1.1).φΦ y a.1.2) ((𝔪.gau a.2.1).ζ a.1.1) ((𝔪.gau a.2.1).χ a.1.1)
    (𝔪.pv a.1) (𝔪.gau a.2.1).ϑ (lpt l w a.2.2.1.val (a.2.2.2.val : ℤ)) (gs w a.2.2.1.val) Df δc
  -- the main columns
  φm : ∀ j i, Measurable fun y => (𝔪.loc j).φΦ y i
  αp : ∀ j i, 0 < (𝔪.loc j).αΦ i
  αW : ∀ j i, 1 ≤ WΦ * (𝔪.loc j).αΦ i ^ 2
  δ0 : 0 ≤ δc
  sml : δc ^ 2 * WΦ * Dm ≤ 1
  -- the private weights of the modes
  α0 : 0 < 𝔪.α₀
  αs : ∀ j i, 𝔪.α₀ * Df ≤ (𝔪.loc j).αΦ i
  αw : 1 ≤ p.W * 𝔪.α₀ ^ 2
  -- the budgets
  dim : ∀ q g, 𝔪.pd q + 𝔪.dg g ≤ p.dm
  dgm : ∀ g, 𝔪.dg g ≤ p.dm
  Λd : (Df : ℝ) ≤ p.Λ
  VD : Df ≤ p.D
  cD : Dm * Df ≤ p.D
  cM : (Dm : ℝ) ≤ p.M

section Numbers

variable [Fintype 𝒢] (𝔪 : MSrc l w 𝒢)

/-- The number of the modes. -/
def dd : ℕ := Fintype.card 𝔪.Lab

/-- The label of a number. -/
def lab (m : Fin 𝔪.dd) : 𝔪.Lab := (Fintype.equivFin 𝔪.Lab).symm m

/-- The address of a mode. -/
def adr (m : Fin 𝔪.dd) : 𝔪.Ad := (𝔪.lab m).1

/-- The role of a mode. -/
def rol (m : Fin 𝔪.dd) : Fin 4 := (𝔪.adr m).1.1

/-- The group of a mode. -/
def grp (m : Fin 𝔪.dd) : 𝒢 := (𝔪.adr m).2.1

/-- The depth of the first match of a mode. -/
def dep (m : Fin 𝔪.dd) : ℕ := (𝔪.adr m).2.2.1.val

/-- The cell of the first match of a mode. -/
def cel (m : Fin 𝔪.dd) : ℕ := (𝔪.adr m).2.2.2.val

/-- The coefficient of a mode. -/
def am (m : Fin 𝔪.dd) : ℂ := (𝔪.ex (𝔪.lab m).1).am (𝔪.lab m).2

/-- The slope of a mode. -/
def slp (m : Fin 𝔪.dd) : ℝ := (𝔪.ex (𝔪.lab m).1).slope

/-- The offset of a mode. -/
def ofs (m : Fin 𝔪.dd) : ℝ := (𝔪.ex (𝔪.lab m).1).off (𝔪.lab m).2

/-- The augmented atom (20) of a mode. -/
def φM (y : ℝ) (m : Fin 𝔪.dd) : ℂ :=
  atom ((𝔪.gau (𝔪.grp m)).ζ (𝔪.rol m)) ((𝔪.gau (𝔪.grp m)).χ (𝔪.rol m)) (𝔪.slp m) (𝔪.ofs m) y

/-- The birth interval of a mode is the cell of its first match. -/
def bir (m : Fin 𝔪.dd) : Set ℝ := Ro l w ∩ cS l w (𝔪.dep m) (𝔪.cel m : ℤ)

/-- The modes of the role `j` and the group `g` whose first match is at the cell `(s, c)` or above it. -/
def Mem (j : Fin 4) (g : 𝒢) (s : ℕ) (c : ℤ) (m : Fin 𝔪.dd) : Prop :=
  𝔪.rol m = j ∧ 𝔪.grp m = g ∧ 𝔪.dep m ≤ s ∧ gi l w (𝔪.dep m) (lpt l w s c) = (𝔪.cel m : ℤ)

end Numbers

/-! ### First matches -/

/-- The cell of an ancestor. -/
theorem lpt_anc (hw : 0 < w) {n s : ℕ} (hn : n ≤ s) (x : ℝ) : gi l w n (lpt l w s (gi l w s x)) = gi l w n x :=
  gi_coarse hw hn (gi_lpt hw s _)

section Facts

variable {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ)

theorem own_mk {j : Fin 4} (i : Fin (𝔪.loc j).d) : 𝔪.own j ⟨j, i⟩ = i := by
  have h : (if h : j = j then cast (congrArg (fun k : Fin 4 => Fin (𝔪.loc k).d) h) i else 𝔪.i₀ j) =
      cast (congrArg (fun k : Fin 4 => Fin (𝔪.loc k).d) (rfl : j = j)) i := dif_pos rfl
  exact h

theorem own_eq {j : Fin 4} : ∀ {q : Σ j : Fin 4, Fin (𝔪.loc j).d}, q.1 = j → q = ⟨j, 𝔪.own j q⟩ := by
  rintro ⟨j', i⟩ h
  change j' = j at h
  subst h
  rw [own_mk]

include H in
/-- **The first match on a path is unique.** -/
theorem fst_unique {a b : 𝔪.Ad} (ha : 𝔪.Fst a) (hb : 𝔪.Fst b) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) {x : ℝ}
    (hxa : gi l w a.2.2.1.val x = (a.2.2.2.val : ℤ)) (hxb : gi l w b.2.2.1.val x = (b.2.2.2.val : ℤ)) : a = b := by
  obtain ⟨q, g, n, c⟩ := a
  obtain ⟨q', g', n', c'⟩ := b
  change q = q' at h1
  change g = g' at h2
  subst h1
  subst h2
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  change gi l w n.val x = (c.val : ℤ) at hxa
  change gi l w n'.val x = (c'.val : ℤ) at hxb
  change q.2 ∈ 𝔪.mt q.1 g n.val (c.val : ℤ) at a1
  change q.2 ∈ 𝔪.mt q.1 g n'.val (c'.val : ℤ) at b1
  change ∀ m < n.val, q.2 ∉ 𝔪.mt q.1 g m (gi l w m (lpt l w n.val (c.val : ℤ))) at a2
  change ∀ m < n'.val, q.2 ∉ 𝔪.mt q.1 g m (gi l w m (lpt l w n'.val (c'.val : ℤ))) at b2
  rcases lt_trichotomy n.val n'.val with h | h | h
  · refine absurd a1 ?_
    have h3 := b2 n.val h
    rw [← hxb, lpt_anc H.w0 h.le x, hxa] at h3
    exact h3
  · have h3 : n = n' := Fin.ext h
    subst h3
    have h4 : (c.val : ℤ) = (c'.val : ℤ) := hxa.symm.trans hxb
    have h5 : c = c' := Fin.ext (by omega)
    rw [h5]
  · refine absurd b1 ?_
    have h3 := a2 n'.val h
    rw [← hxa, lpt_anc H.w0 h.le x, hxb] at h3
    exact h3

/-- Labels with the same address and the same index are equal. -/
theorem lab_ext {u v : 𝔪.Lab} (h : u.1 = v.1) (h' : u.2.val = v.2.val) : u = v := by
  obtain ⟨a, k⟩ := u
  obtain ⟨b, k'⟩ := v
  change a = b at h
  subst h
  have h1 : k = k' := Fin.ext h'
  rw [h1]

include H in
/-- Equation (21) for two labels of one address. -/
theorem ofs_dif {u v : 𝔪.Lab} (hu : 𝔪.Fst u.1) (h : u.1 = v.1) :
    ∃ a : (Fin (𝔪.pd u.1.1) → ℚ) × (Fin (𝔪.dg u.1.2.1) → ℚ),
      Cramer.VH Df (Stab.joint (Fin (𝔪.pd u.1.1)) (Fin (𝔪.dg u.1.2.1)) a) ∧ (𝔪.ex u.1).off u.2 - (𝔪.ex v.1).off v.2 =
        Tiny.ev (Sum.elim (𝔪.pv u.1.1) (𝔪.gau u.1.2.1).ϑ) (Stab.joint (Fin (𝔪.pd u.1.1)) (Fin (𝔪.dg u.1.2.1)) a) := by
  obtain ⟨a, k⟩ := u
  obtain ⟨b, k'⟩ := v
  change a = b at h
  subst h
  exact (H.exO a hu).dif k k'

variable [Fintype 𝒢]

include H in
/-- The address of a mode is a first match. -/
theorem fst_lab (m : Fin 𝔪.dd) : 𝔪.Fst (𝔪.adr m) := by
  by_contra h
  have h0 : (𝔪.ex (𝔪.lab m).1).n = 0 := H.nil _ h
  have h1 := (𝔪.lab m).2.isLt
  exact Nat.not_lt_zero _ (lt_of_lt_of_eq h1 h0)

/-- Membership in the lists on the path of `x`. -/
theorem mem_iff (hw : 0 < w) {j : Fin 4} {g : 𝒢} {s : ℕ} {x : ℝ} {m : Fin 𝔪.dd} :
    𝔪.Mem j g s (gi l w s x) m ↔ 𝔪.rol m = j ∧ 𝔪.grp m = g ∧ 𝔪.dep m ≤ s ∧ gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ) := by
  unfold Mem
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← lpt_anc hw h3 x]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [lpt_anc hw h3 x]; exact h4⟩

include H in
/-- **Two modes of one column of one group on a path have the same address.** -/
theorem adr_eq {m m' : Fin 𝔪.dd} (h1 : (𝔪.adr m).1 = (𝔪.adr m').1) (h2 : 𝔪.grp m = 𝔪.grp m') {x : ℝ}
    (h3 : gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ)) (h4 : gi l w (𝔪.dep m') x = (𝔪.cel m' : ℤ)) : 𝔪.adr m = 𝔪.adr m' :=
  fst_unique H (fst_lab H m) (fst_lab H m') h1 h2 h3 h4

include H in
/-- The column of a mode is matched below its first match. -/
theorem own_mt {j : Fin 4} {g : 𝒢} {s : ℕ} {x : ℝ} {m : Fin 𝔪.dd} (h1 : 𝔪.rol m = j) (h2 : 𝔪.grp m = g) (h3 : 𝔪.dep m ≤ s)
    (h4 : gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ)) : 𝔪.own j (𝔪.adr m).1 ∈ 𝔪.mt j g s (gi l w s x) := by
  subst h1
  subst h2
  have h5 : (𝔪.adr m).1.2 ∈ 𝔪.mt (𝔪.rol m) (𝔪.grp m) (𝔪.dep m) (𝔪.cel m : ℤ) := (fst_lab H m).1
  have h6 : 𝔪.own (𝔪.rol m) (𝔪.adr m).1 = (𝔪.adr m).1.2 := own_mk (𝔪 := 𝔪) (j := (𝔪.adr m).1.1) (𝔪.adr m).1.2
  rw [h6]
  rw [← h4] at h5
  exact H.mon _ _ x _ _ h3 h5

theorem lab_inj : Function.Injective 𝔪.lab := (Fintype.equivFin 𝔪.Lab).symm.injective

/-! ### Sums over the modes of one address -/

/-- **The modes of one address** are the indices of its expansion. -/
theorem sum_adr {M : Type*} [AddCommMonoid M] (F : 𝔪.Lab → M) (a : 𝔪.Ad) :
    ∑ m ∈ univ.filter (fun m : Fin 𝔪.dd => 𝔪.adr m = a), F (𝔪.lab m) = ∑ k : Fin (𝔪.ex a).n, F ⟨a, k⟩ := by
  have h1 : ∑ m ∈ univ.filter (fun m : Fin 𝔪.dd => 𝔪.adr m = a), F (𝔪.lab m) =
      ∑ m : Fin 𝔪.dd, if (𝔪.lab m).1 = a then F (𝔪.lab m) else 0 := sum_filter _ _
  have h2 : ∑ m : Fin 𝔪.dd, (if (𝔪.lab m).1 = a then F (𝔪.lab m) else 0) = ∑ u : 𝔪.Lab, if u.1 = a then F u else 0 :=
    (Fintype.equivFin 𝔪.Lab).symm.sum_comp fun u : 𝔪.Lab => if u.1 = a then F u else 0
  have h3 : ∑ u : 𝔪.Lab, (if u.1 = a then F u else 0) = ∑ b : 𝔪.Ad, ∑ k : Fin (𝔪.ex b).n, if b = a then F ⟨b, k⟩ else 0 :=
    Fintype.sum_sigma _
  rw [h1, h2, h3, sum_eq_single a]
  · exact sum_congr rfl fun k _ => if_pos rfl
  · intro b _ hb
    exact sum_eq_zero fun k _ => if_neg hb
  · exact fun h => absurd (mem_univ a) h

/-! ### The catalogue -/

variable (𝔪) in
/-- **The catalogue of the modes** of one role and one group. -/
def cat (hw : 0 < w) (j : Fin 4) (g : 𝒢) : Cat 𝔪.dd (Σ j : Fin 4, Fin (𝔪.loc j).d) l w (𝔪.dg g) where
  prim := fun m => (𝔪.adr m).1
  slope := 𝔪.slp
  offset := 𝔪.ofs
  av := fun s c => univ.filter (𝔪.Mem j g s c)
  av_mono := by
    intro x s t hst m hm
    have h1 := (mem_iff hw).1 (mem_filter.1 hm).2
    exact mem_filter.2 ⟨mem_univ m, (mem_iff hw).2 ⟨h1.1, h1.2.1, h1.2.2.1.trans hst, h1.2.2.2⟩⟩
  pd := 𝔪.pd
  pv := 𝔪.pv

theorem mem_av (hw : 0 < w) {j : Fin 4} {g : 𝒢} {s : ℕ} {x : ℝ} {m : Fin 𝔪.dd} :
    m ∈ (𝔪.cat hw j g).av s (gi l w s x) ↔
      𝔪.rol m = j ∧ 𝔪.grp m = g ∧ 𝔪.dep m ≤ s ∧ gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ) :=
  ⟨fun h => (mem_iff hw).1 (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ m, (mem_iff hw).2 h⟩⟩

include H in
/-- The number of the modes on a path: the columns times the lengths of the expansions. -/
theorem av_card (j : Fin 4) (g : 𝒢) {x : ℝ} (hx : x ∈ Ro l w) (s : ℕ) :
    ((𝔪.cat H.w0 j g).av s (gi l w s x)).card ≤ Dm * Df := by
  have h1 : ((𝔪.cat H.w0 j g).av s (gi l w s x)).card ≤ (𝔪.mt j g s (gi l w s x) ×ˢ range Df).card := by
    refine card_le_card_of_injOn (fun m => (𝔪.own j (𝔪.adr m).1, (𝔪.lab m).2.val)) ?_ ?_
    · intro m hm
      obtain ⟨r1, r2, r3, r4⟩ := (mem_av H.w0).1 (mem_coe.1 hm)
      have h2 := own_mt H r1 r2 r3 r4
      have h3 : (𝔪.lab m).2.val < Df := lt_of_lt_of_le (𝔪.lab m).2.isLt (H.exO _ (fst_lab H m)).cnt
      exact mem_coe.2 (mem_product.2 ⟨h2, mem_range.2 h3⟩)
    · intro m hm m' hm' e
      obtain ⟨r1, r2, _, r4⟩ := (mem_av H.w0).1 (mem_coe.1 hm)
      obtain ⟨q1, q2, _, q4⟩ := (mem_av H.w0).1 (mem_coe.1 hm')
      have e1 : 𝔪.own j (𝔪.adr m).1 = 𝔪.own j (𝔪.adr m').1 := congrArg Prod.fst e
      have e2 : (𝔪.lab m).2.val = (𝔪.lab m').2.val := congrArg Prod.snd e
      have h2 : (𝔪.adr m).1 = (𝔪.adr m').1 := by
        rw [own_eq (𝔪 := 𝔪) (show (𝔪.adr m).1.1 = j from r1), own_eq (𝔪 := 𝔪) (show (𝔪.adr m').1.1 = j from q1), e1]
      have h3 : 𝔪.adr m = 𝔪.adr m' := adr_eq H h2 (r2.trans q2.symm) r4 q4
      exact lab_inj (lab_ext h3 e2)
  rw [card_product, card_range] at h1
  exact h1.trans (Nat.mul_le_mul_right Df (H.crd j g x hx s))

include H in

/-- **The catalogue satisfies all conditions `Cat.Ok`** (Lemma 8.1, equation (21)). -/
theorem cat_ok (j : Fin 4) (g : 𝒢) : (𝔪.cat H.w0 j g).Ok p (𝔪.gau g).ϑ where
  dim := fun q => H.dim q g
  slope_eq := by
    intro x _ s q m hm m' hm' e e'
    obtain ⟨r1, r2, _, r4⟩ := (mem_av H.w0).1 hm
    obtain ⟨q1, q2, _, q4⟩ := (mem_av H.w0).1 hm'
    have h2 : (𝔪.adr m).1 = (𝔪.adr m').1 := Eq.trans (show (𝔪.adr m).1 = q from e) (show (𝔪.adr m').1 = q from e').symm
    have h3 : (𝔪.lab m).1 = (𝔪.lab m').1 := adr_eq H h2 (r2.trans q2.symm) r4 q4
    show (𝔪.ex (𝔪.lab m).1).slope = (𝔪.ex (𝔪.lab m').1).slope
    rw [h3]
  offset_eq := by
    intro x _ s q m hm m' hm' e e'
    obtain ⟨r1, r2, _, r4⟩ := (mem_av H.w0).1 hm
    obtain ⟨q1, q2, _, q4⟩ := (mem_av H.w0).1 hm'
    have h2 : (𝔪.adr m).1 = (𝔪.adr m').1 := Eq.trans (show (𝔪.adr m).1 = q from e) (show (𝔪.adr m').1 = q from e').symm
    have h3 : (𝔪.lab m).1 = (𝔪.lab m').1 := adr_eq H h2 (r2.trans q2.symm) r4 q4
    have e1 : (𝔪.adr m).1 = q := e
    clear hm hm' e e'
    subst e1
    subst r2
    obtain ⟨a, c1, c2⟩ := ofs_dif H (u := 𝔪.lab m) (v := 𝔪.lab m') (fst_lab H m) h3
    exact ⟨a, fun i => (c1 i).mono H.VD, c2⟩
  first := by
    intro x _ s m hm
    obtain ⟨_, _, r3, _⟩ := (mem_av H.w0).1 hm
    have h1 : |𝔪.slp m| * gs w (𝔪.dep m) ^ 2 ≤ Df := (H.exO _ (fst_lab H m)).slo
    have h2 : gs w s ^ 2 ≤ gs w (𝔪.dep m) ^ 2 := pow_le_pow_left₀ (gs_pos H.w0 s).le (gs_anti H.w0 r3) 2
    exact ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1).trans H.Λd
  card := fun x hx s => (av_card H j g hx s).trans H.cD
  prims := by
    intro x hx s
    have key : ∀ A : Finset (Σ j : Fin 4, Fin (𝔪.loc j).d),
        A ⊆ ((𝔪.mt j g s (gi l w s x)).image fun i => (⟨j, i⟩ : Σ j : Fin 4, Fin (𝔪.loc j).d)) → (A.card : ℝ) ≤ p.M := by
      intro A hA
      have h2 : A.card ≤ Dm := (card_le_card hA).trans (card_image_le.trans (H.crd j g x hx s))
      have h3 : (A.card : ℝ) ≤ (Dm : ℝ) := Nat.cast_le.2 h2
      exact h3.trans H.cM
    refine key _ fun q hq => ?_
    obtain ⟨m, hm, e⟩ := mem_im.1 hq
    obtain ⟨r1, r2, r3, r4⟩ := (mem_av H.w0).1 hm
    refine mem_im.2 ⟨𝔪.own j (𝔪.adr m).1, own_mt H r1 r2 r3 r4, ?_⟩
    exact (own_eq (𝔪 := 𝔪) (show (𝔪.adr m).1.1 = j from r1)).symm.trans e

end Facts

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# Section 8.1-8.2: the mode construction satisfies `ModeIn.Ok` and `LiftIn.Ok`

* `MSrc.fst_ex` — every matched column has a first match on the path; `act_adr` — the active modes of a column at a point are the modes of the
  address of its first match;
* `MSrc.ld`, **`MSrc.lb`** — the data and the bounds of the lift of Lemma 8.1 for one role and one group;
* `MSrc.β₀`, `MSrc.mode`, **`MSrc.mode_ok`** — the mode construction with the frozen coefficients satisfies `ModeIn.Ok`;
* `MSrc.lift`, `MSrc.Loc`, **`MSrc.lift_ok`** — the lifted outputs satisfy `LiftIn.Ok`: the synthesis identity on the retained pre-cells, the
  bound of the coefficients, and the multiplicities.

So the two structures of Section 8 follow from the localized outputs of Section 6 and the expansions of Lemma 8.1.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd)
open scoped Classical

noncomputable section

namespace MSrc

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ}
  (H : 𝔪.Ok p X Df Dm δc WΦ)

/-! ### The birth intervals and the augmented atoms -/

variable (𝔪) in
theorem bir_meas (m : Fin 𝔪.dd) : MeasurableSet (𝔪.bir m) := by
  have h : MeasurableSet (Ro l w) := measurableSet_Ico
  exact h.inter (cS_meas l w _ _)

variable (𝔪) in
theorem φM_meas (m : Fin 𝔪.dd) : Measurable fun y => 𝔪.φM y m :=
  atom_meas (gau_ζ_meas (𝔪.gau (𝔪.grp m)) (𝔪.rol m)) (gau_χ_meas (𝔪.gau (𝔪.grp m)) (𝔪.rol m)) (𝔪.slp m) (𝔪.ofs m)

variable (𝔪) in
theorem φM_one (y : ℝ) (m : Fin 𝔪.dd) : ‖𝔪.φM y m‖ ≤ 1 :=
  atom_norm (gau_ζ_one (𝔪.gau (𝔪.grp m)) (𝔪.rol m)) (𝔪.slp m) (𝔪.ofs m) y

variable (𝔪) in
/-- The mode columns are square integrable. -/
theorem mode_mem (m : Fin 𝔪.dd) :
    MemLp (birthColumn 𝔪.bir 𝔪.φM (fun _ => 𝔪.α₀) m) 2 ((volume : Measure ℝ).restrict (Ro l w)) := by
  refine birth_column_memLp ((volume : Measure ℝ).restrict (Ro l w)) 𝔪.bir 𝔪.φM (fun _ => 𝔪.α₀) (1 + |𝔪.α₀|)
    (add_nonneg zero_le_one (abs_nonneg _)) (fun m => ?_) (fun m => ae_of_all _ fun x _ => ?_) m
  · have h1 : AEStronglyMeasurable (fun x => privateColumn 𝔪.φM (fun _ => 𝔪.α₀) m x)
        ((volume : Measure ℝ).restrict (Ro l w)) := by
      refine vec_meas fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · show AEMeasurable (fun x => 𝔪.φM x m) _
        exact (φM_meas 𝔪 m).aemeasurable
      · show AEMeasurable (fun _ : ℝ => if k = m then ((𝔪.α₀ : ℝ) : ℂ) else 0) _
        exact aemeasurable_const
    exact h1.indicator (bir_meas 𝔪 m)
  · have h1 := col_norm_sq 𝔪.φM (fun _ => 𝔪.α₀) m x
    have h2 : ‖𝔪.φM x m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (φM_one 𝔪 x m)
    refine le_of_sq_le_sq ?_ (add_nonneg zero_le_one (abs_nonneg _))
    rw [h1]
    have h3 : (1 + |𝔪.α₀|) ^ 2 = 1 + 2 * |𝔪.α₀| + 𝔪.α₀ ^ 2 := by
      rw [← sq_abs 𝔪.α₀]
      ring
    rw [h3]
    linarith [abs_nonneg 𝔪.α₀]

/-! ### The active modes of a column at a point -/

variable (𝔪) in
theorem dep_le (m : Fin 𝔪.dd) : 𝔪.dep m ≤ 𝔪.N := Nat.lt_succ_iff.1 (𝔪.adr m).2.2.1.isLt

variable (𝔪) in
/-- The interval on which a mode is used by the lift of the role `j` and the group `g`. -/
def reg (j : Fin 4) (g : 𝒢) (m : Fin 𝔪.dd) : Set ℝ := {x | (𝔪.rol m = j ∧ 𝔪.grp m = g) ∧ x ∈ 𝔪.bir m}

variable (𝔪) in
omit [Fintype 𝒢] in
/-- The set on which a column is matched. -/
def mat (j : Fin 4) (g : 𝒢) (i : Fin (𝔪.loc j).d) : Set ℝ := {x | x ∈ Ro l w ∧ i ∈ 𝔪.mt j g 𝔪.N (gi l w 𝔪.N x)}

variable (𝔪) in
theorem reg_meas (j : Fin 4) (g : 𝒢) (m : Fin 𝔪.dd) : MeasurableSet (𝔪.reg j g m) := by
  by_cases h : 𝔪.rol m = j ∧ 𝔪.grp m = g
  · have e : 𝔪.reg j g m = 𝔪.bir m := Set.ext fun x => ⟨fun h1 => h1.2, fun h1 => ⟨h, h1⟩⟩
    rw [e]
    exact bir_meas 𝔪 m
  · have e : 𝔪.reg j g m = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x h1 => h h1.1
    rw [e]
    exact MeasurableSet.empty

variable (𝔪) in
omit [Fintype 𝒢] in
theorem mat_meas (j : Fin 4) (g : 𝒢) (i : Fin (𝔪.loc j).d) : MeasurableSet (𝔪.mat j g i) := by
  have h1 : MeasurableSet (Ro l w) := measurableSet_Ico
  have h2 : MeasurableSet (gi l w 𝔪.N ⁻¹' {c : ℤ | i ∈ 𝔪.mt j g 𝔪.N c}) :=
    gi_measurable l w 𝔪.N (MeasurableSet.of_discrete (s := {c : ℤ | i ∈ 𝔪.mt j g 𝔪.N c}))
  exact h1.inter h2

include H in
/-- A used mode is a mode of a matched column. -/
theorem reg_sub (j : Fin 4) (g : 𝒢) (m : Fin 𝔪.dd) : 𝔪.reg j g m ⊆ 𝔪.mat j g (𝔪.own j (𝔪.adr m).1) := by
  intro x hx
  exact ⟨hx.2.1, own_mt H hx.1.1 hx.1.2 (dep_le 𝔪 m) hx.2.2⟩

omit [Fintype 𝒢] in
include H in
/-- **Every matched column has a first match on the path.** -/
theorem fst_ex {j : Fin 4} {g : 𝒢} {i : Fin (𝔪.loc j).d} {x : ℝ} (hx : x ∈ Ro l w) {s : ℕ} (hs : s ≤ 𝔪.N)
    (hi : i ∈ 𝔪.mt j g s (gi l w s x)) : ∃ (n : Fin (𝔪.N + 1)) (c : Fin (2 ^ 𝔪.N)),
      𝔪.Fst (⟨j, i⟩, g, n, c) ∧ gi l w n.val x = (c.val : ℤ) ∧ n.val ≤ s := by
  have hex : ∃ n, i ∈ 𝔪.mt j g n (gi l w n x) := ⟨s, hi⟩
  obtain ⟨n, hn, h1, h2⟩ : ∃ n ≤ s, i ∈ 𝔪.mt j g n (gi l w n x) ∧ ∀ m < n, i ∉ 𝔪.mt j g m (gi l w m x) :=
    ⟨Nat.find hex, Nat.find_min' hex hi, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 (root_index H.w0 n hx)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = gi l w n x := ⟨(gi l w n x).toNat, Int.toNat_of_nonneg h3⟩
  have h5 : c < 2 ^ 𝔪.N := by
    have h6 : c < 2 ^ n := by
      rw [← hc] at h4
      exact_mod_cast h4
    exact h6.trans_le (Nat.pow_le_pow_right two_pos (hn.trans hs))
  refine ⟨⟨n, Nat.lt_succ_iff.2 (hn.trans hs)⟩, ⟨c, h5⟩, ⟨?_, ?_⟩, hc.symm, hn⟩
  · show i ∈ 𝔪.mt j g n (c : ℤ)
    rw [hc]
    exact h1
  · intro m hm
    show i ∉ 𝔪.mt j g m (gi l w m (lpt l w n (c : ℤ)))
    have hm' : m < n := hm
    rw [hc, lpt_anc H.w0 hm'.le x]
    exact h2 m hm'

include H in
/-- **The active modes of a column at a point** are the modes of the address of its first match. -/
theorem act_adr {j : Fin 4} {g : 𝒢} {i : Fin (𝔪.loc j).d} {x : ℝ} (hx : x ∈ Ro l w) {n : Fin (𝔪.N + 1)} {c : Fin (2 ^ 𝔪.N)}
    (h1 : 𝔪.Fst (⟨j, i⟩, g, n, c)) (h2 : gi l w n.val x = (c.val : ℤ)) (m : Fin 𝔪.dd) :
    (𝔪.own j (𝔪.adr m).1 = i ∧ x ∈ 𝔪.reg j g m) ↔ 𝔪.adr m = (⟨j, i⟩, g, n, c) := by
  constructor
  · rintro ⟨h3, ⟨r1, r2⟩, h4⟩
    have h5 : (𝔪.adr m).1 = ⟨j, i⟩ := by
      rw [own_eq (𝔪 := 𝔪) (show (𝔪.adr m).1.1 = j from r1), h3]
    exact fst_unique H (fst_lab H m) h1 h5 r2 h4.2 h2
  · intro h
    have h4 : (𝔪.adr m).1 = ⟨j, i⟩ := congrArg (fun b : 𝔪.Ad => b.1) h
    have r1 : 𝔪.rol m = j := congrArg (fun q : Σ j : Fin 4, Fin (𝔪.loc j).d => q.1) h4
    have r2 : 𝔪.grp m = g := congrArg (fun b : 𝔪.Ad => b.2.1) h
    have r3 : 𝔪.dep m = n.val := congrArg (fun b : 𝔪.Ad => b.2.2.1.val) h
    have r4 : 𝔪.cel m = c.val := congrArg (fun b : 𝔪.Ad => b.2.2.2.val) h
    refine ⟨?_, ⟨r1, r2⟩, hx, ?_⟩
    · rw [h4]
      exact own_mk i
    · show gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ)
      rw [r3, r4]
      exact h2

/-! ### The lift of Lemma 8.1 -/

/-- **The data of the lift** of the role `j` and the group `g`. -/
def ld (j : Fin 4) (g : 𝒢) : LData (𝔪.loc j).d 𝔪.dd (𝔪.loc j).φΦ 𝔪.φM (𝔪.loc j).αΦ (fun _ => 𝔪.α₀) where
  ζ := (𝔪.gau g).ζ j
  own := fun m => 𝔪.own j (𝔪.adr m).1
  am := 𝔪.am
  E := 𝔪.reg j g
  Mt := 𝔪.mat j g
  ζm := gau_ζ_meas (𝔪.gau g) j
  ζ1 := gau_ζ_one (𝔪.gau g) j
  Em := reg_meas 𝔪 j g
  Mm := mat_meas 𝔪 j g
  φm := H.φm j
  φm' := φM_meas 𝔪
  sub := reg_sub H j g
  αpos := H.αp j

/-- The active modes, as a filter. -/
theorem act_filter {j : Fin 4} {g : 𝒢} {i : Fin (𝔪.loc j).d} {x : ℝ} (hx : x ∈ Ro l w) {n : Fin (𝔪.N + 1)} {c : Fin (2 ^ 𝔪.N)}
    (h1 : 𝔪.Fst (⟨j, i⟩, g, n, c)) (h2 : gi l w n.val x = (c.val : ℤ)) :
    (ld H j g).act x i = univ.filter fun m : Fin 𝔪.dd => 𝔪.adr m = (⟨j, i⟩, g, n, c) := by
  ext m
  constructor
  · intro hm
    exact mem_filter.2 ⟨mem_univ m, (act_adr H hx h1 h2 m).1 (mem_filter.1 hm).2⟩
  · intro hm
    exact mem_filter.2 ⟨mem_univ m, (act_adr H hx h1 h2 m).2 (mem_filter.1 hm).2⟩

/-- **The error of the expansion** on the matched set. -/
theorem ld_err (j : Fin 4) (g : 𝒢) {x : ℝ} {i : Fin (𝔪.loc j).d} (hx : x ∈ 𝔪.mat j g i) : ‖(ld H j g).qer x i‖ ≤ δc := by
  obtain ⟨n, c, h1, h2, _⟩ := fst_ex H hx.1 le_rfl hx.2
  have h3 := act_filter H hx.1 h1 h2
  -- the sum over the address
  have h4 := sum_adr (𝔪 := 𝔪) (fun u : 𝔪.Lab => (𝔪.ex u.1).am u.2 * atom ((𝔪.gau u.1.2.1).ζ u.1.1.1) ((𝔪.gau u.1.2.1).χ u.1.1.1)
    (𝔪.ex u.1).slope ((𝔪.ex u.1).off u.2) x) (⟨j, i⟩, g, n, c)
  have h5 : ∑ m ∈ (ld H j g).act x i, 𝔪.am m * 𝔪.φM x m = ∑ k : Fin (𝔪.ex (⟨j, i⟩, g, n, c)).n,
      (𝔪.ex (⟨j, i⟩, g, n, c)).am k * atom ((𝔪.gau g).ζ j) ((𝔪.gau g).χ j) (𝔪.ex (⟨j, i⟩, g, n, c)).slope
        ((𝔪.ex (⟨j, i⟩, g, n, c)).off k) x := by
    rw [h3]
    exact h4
  have h6 := (gi_iff H.w0 n.val x (c.val : ℤ)).1 h2
  have h7 := (H.exO (⟨j, i⟩, g, n, c) h1).err x h6.1 h6.2.le
  have h8 : (ld H j g).qer x i = ∑ m ∈ (ld H j g).act x i, 𝔪.am m * 𝔪.φM x m -
      (((𝔪.gau g).ζ j x ^ 2 : ℝ) : ℂ) * (𝔪.loc j).φΦ x i := rfl
  rw [h8, h5]
  exact h7

include H in
/-- The coefficients of the modes of one address. -/
theorem am_mass {a : 𝔪.Ad} (ha : 𝔪.Fst a) : ∑ m ∈ univ.filter (fun m : Fin 𝔪.dd => 𝔪.adr m = a), ‖𝔪.am m‖ ≤ Df :=
  (sum_adr (𝔪 := 𝔪) (fun u : 𝔪.Lab => ‖(𝔪.ex u.1).am u.2‖) a).le.trans (H.exO a ha).mass

/-- **The bounds of the lift.** -/
theorem lb (j : Fin 4) (g : 𝒢) : LBound (ld H j g) δc Dm WΦ where
  err := fun x i hx => ld_err H j g hx
  cnt := by
    intro x
    by_cases hx : x ∈ Ro l w
    · refine Nat.cast_le.2 ((card_le_card fun i hi => ?_).trans (H.crd j g x hx 𝔪.N))
      exact (mem_filter.1 hi).2.2
    · refine Nat.cast_le.2 (le_trans (le_of_eq ?_) (Nat.zero_le Dm))
      exact card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => hx hi.1)
  wt := H.αW j
  δ0 := H.δ0
  small := H.sml
  modes := by
    intro x i
    by_cases hx : x ∈ 𝔪.mat j g i
    · obtain ⟨n, c, h1, h2, _⟩ := fst_ex H hx.1 le_rfl hx.2
      have h3 := act_filter H hx.1 h1 h2
      have hα := H.αp j i
      have h4 : ∑ m ∈ (ld H j g).act x i, |𝔪.α₀| * ‖𝔪.am m‖ / (𝔪.loc j).αΦ i ≤ 1 := by
        rw [← sum_div, ← mul_sum, div_le_one hα, h3, abs_of_pos H.α0]
        exact (mul_le_mul_of_nonneg_left (am_mass H h1) H.α0.le).trans (H.αs j i)
      have h5 : ∀ m ∈ (ld H j g).act x i, 0 ≤ |𝔪.α₀| * ‖𝔪.am m‖ / (𝔪.loc j).αΦ i := fun m _ =>
        div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hα.le
      have h6 : ∑ m ∈ (ld H j g).act x i, (|𝔪.α₀| * ‖𝔪.am m‖ / (𝔪.loc j).αΦ i) ^ 2 ≤
          (∑ m ∈ (ld H j g).act x i, |𝔪.α₀| * ‖𝔪.am m‖ / (𝔪.loc j).αΦ i) ^ 2 := sum_sq_le_sq_sum_of_nonneg h5
      exact h6.trans (pow_le_one₀ (sum_nonneg h5) h4)
    · have h0 : (ld H j g).act x i = ∅ := by
        refine filter_eq_empty_iff.2 fun m _ hm => hx ?_
        have h1 := reg_sub H j g m hm.2
        have h2 : 𝔪.own j (𝔪.adr m).1 = i := hm.1
        rw [h2] at h1
        exact h1
      rw [h0, sum_empty]
      exact zero_le_one

/-! ### The mode construction -/

/-- The `u`-cell which contains the `v`-cell `c` of the block `i`. -/
def uc (l w : ℝ) (K i : ℕ) (c : ℤ) : ℤ := gi l w ((stdS K).ub i) (lpt l w ((stdS K).vb i) c)

theorem uc_eq (hw : 0 < w) {K i : ℕ} {c : ℤ} {x : ℝ} (hx : gi l w ((stdS K).vb i) x = c) :
    gi l w ((stdS K).ub i) x = uc l w K i c :=
  gi_coarse hw ((stdS K).ubvb i) (by rw [gi_lpt hw]; exact hx)

variable (𝔪) in
/-- The frozen output of the role `j` for the group `g` in the block `i`. -/
def out (K : ℕ) (j : Fin 4) (g : 𝒢) (i : ℕ) : LV (𝔪.loc j).d l w :=
  Zfr (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g ((stdS K).ub i)

variable (𝔪) in
theorem beta_ex (hw : 0 < w) (K : ℕ) (j : Fin 4) (g : 𝒢) (i : ℕ) (c : ℤ) : ∃ β : Fin (𝔪.loc j).d → ℂ,
    (∀ k, k ∉ pads (𝔪.loc j).bm g ((stdS K).ub i) (uc l w K i c) → β k = 0) ∧
      RR (cS_meas l w ((stdS K).vb i) c) (out 𝔪 K j g i) =
        cu (𝔪.loc j).hΦ ((stdS K).vb i) c (pads (𝔪.loc j).bm g ((stdS K).ub i) (uc l w K i c)) β :=
  zfr_cell hw (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g
    (n := (stdS K).ub i) (h := (stdS K).vb i) (c₀ := uc l w K i c) (c := c) fun _ _ hx => uc_eq hw hx

variable (𝔪) in
/-- The coefficients of the frozen output on a pre-cell. -/
def β₀ (hw : 0 < w) (K : ℕ) (j : Fin 4) (g : 𝒢) (i : ℕ) (c : ℤ) : Fin (𝔪.loc j).d → ℂ :=
  Classical.choose (beta_ex 𝔪 hw K j g i c)

variable (𝔪) in
theorem β₀_spec (hw : 0 < w) (K : ℕ) (j : Fin 4) (g : 𝒢) (i : ℕ) (c : ℤ) :
    (∀ k, k ∉ pads (𝔪.loc j).bm g ((stdS K).ub i) (uc l w K i c) → β₀ 𝔪 hw K j g i c k = 0) ∧
      RR (cS_meas l w ((stdS K).vb i) c) (out 𝔪 K j g i) =
        cu (𝔪.loc j).hΦ ((stdS K).vb i) c (pads (𝔪.loc j).bm g ((stdS K).ub i) (uc l w K i c)) (β₀ 𝔪 hw K j g i c) :=
  Classical.choose_spec (beta_ex 𝔪 hw K j g i c)

variable (𝔪) in
/-- **The mode construction** with the frozen coefficients; `Ac` are the actual uses. -/
def mode (hw : 0 < w) (K : ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) : ModeIn 𝔪.dd (Σ j : Fin 4, Fin (𝔪.loc j).d) l w 𝒢 where
  dg := 𝔪.dg
  gau := 𝔪.gau
  cat := 𝔪.cat hw
  birth := fun _ => 𝔪.bir
  φ := fun _ => 𝔪.φM
  α := fun _ _ => 𝔪.α₀
  β := fun j g i c m => β₀ 𝔪 hw K j g i c (𝔪.own j (𝔪.adr m).1) * 𝔪.am m
  Ac := Ac

/-- **The mode construction satisfies all conditions of Section 8.3.** -/
theorem mode_ok {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} (S1 : ∀ s ∈ S, 4 * p.K ≤ s) (S2 : ∀ s ∈ S, s < (nB + 4) * p.K)
    (rg : ∀ g s c, Ac g s c → s ∈ S ∧ ∃ c' : ℕ, c' < 2 ^ s ∧ c = c') : (𝔪.mode H.w0 p.K Ac).Ok p X nB S where
  w0 := H.w0
  O := H.O
  gO := H.gO
  gδ := H.gδ
  gδ4 := H.gδ4
  Q0 := H.Q0
  fC := H.fC
  cC := H.cC
  dgm := H.dgm
  cat := fun j g => cat_ok H j g
  atm := by
    intro j g x _ s m hm y
    obtain ⟨r1, r2, _, _⟩ := (mem_av H.w0).1 hm
    clear hm
    subst r1
    subst r2
    rfl
  brn := by
    intro j g x hx s m hm
    obtain ⟨_, _, _, r4⟩ := (mem_av H.w0).1 hm
    exact ⟨hx, r4⟩
  low := fun _ _ => H.αw
  mφ := fun _ m => φM_meas 𝔪 m
  mΨ := fun _ m => mode_mem 𝔪 m
  S1 := S1
  S2 := S2
  rg := rg

/-! ### The lifted outputs -/

/-- **The lifted localized outputs** of the role `j`. -/
def lift (j : Fin 4) : LiftIn 𝔪.dd l w 𝒢 where
  d := (𝔪.loc j).d
  birthΦ := (𝔪.loc j).birthΦ
  φΦ := (𝔪.loc j).φΦ
  αΦ := (𝔪.loc j).αΦ
  hΦ := (𝔪.loc j).hΦ
  nA := (𝔪.loc j).nA
  θ := (𝔪.loc j).θ
  bm := (𝔪.loc j).bm
  mkf := (𝔪.loc j).mkf
  u := (𝔪.loc j).u
  F := (𝔪.loc j).F
  Use := (𝔪.loc j).Use
  R := fun g => RG l w (lb H j g)

variable (𝔪) in
/-- **The properties of the localized outputs of the role `j`** (Proposition 6.8 and the pruning): `amp` is the bound of the frozen outputs on
the retained pre-cells, `pad` says that the maximal pads contain all the selected columns. -/
structure Loc (hw : 0 < w) (p : Inp) (nB : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (j : Fin 4) (b : LBud) (Az : ℝ) : Prop where
  D2 : 2 ≤ b.D
  fam : ∀ a G, Fam l w b.D ((𝔪.loc j).bm a G) (𝔪.loc j).birthΦ (𝔪.loc j).φΦ (𝔪.loc j).αΦ
  sepd : ∃ (Sep : ℕ → Fin (𝔪.loc j).d → Fin (𝔪.loc j).d → Prop) (BΦ W' τ Dm : ℝ), ∀ a,
    Sepd l w (𝔪.loc j).birthΦ (𝔪.loc j).φΦ (𝔪.loc j).αΦ ((𝔪.loc j).bm a) (𝔪.loc j).Use Sep BΦ W' τ Dm
  msk : ∀ a i, Fam l w b.D ((𝔪.loc j).mkf a i) (𝔪.loc j).birthΦ (𝔪.loc j).φΦ (𝔪.loc j).αΦ
  len : ∀ a, ((𝔪.loc j).u a).length ≤ b.m
  th : ∑ a, ‖(𝔪.loc j).θ a‖ ≤ b.Θ
  nF : ‖(𝔪.loc j).F‖ ^ 2 ≤ b.Φ * w
  Φ0 : 0 ≤ b.Φ
  use : ∀ g s (c : ℕ), Ac g s c → ∀ n ≤ s, (𝔪.loc j).Use g n (gi l w n (lpt l w s (c : ℤ)))
  pad : ∀ g n c, pads (𝔪.loc j).bm g n c ⊆ 𝔪.mt j g n c
  top : nB * p.K ≤ 𝔪.N
  ng : ∀ x ∈ Ro l w, (univ.filter fun g => ∃ i < nB, (𝔪.mode hw p.K Ac).ret p.K S g i (gi l w ((stdS p.K).vb i) x)).card ≤ b.NG
  Az0 : 0 ≤ Az
  amp : ∀ g i c, i < nB → (𝔪.mode hw p.K Ac).ret p.K S g i c →
    ‖RR (cS_meas l w ((stdS p.K).vb i) c) (𝔪.out p.K j g i)‖ ^ 2 ≤ Az * gs w ((stdS p.K).vb i)

/-- The list of the block `i` on the pre-cell `c`. -/
theorem mem_lst {j : Fin 4} {g : 𝒢} {i : ℕ} {c : ℤ} {x : ℝ} (hx : gi l w ((stdS p.K).vb i) x = c) (m : Fin 𝔪.dd) :
    m ∈ Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c ↔
      𝔪.rol m = j ∧ 𝔪.grp m = g ∧ 𝔪.dep m ≤ (stdS p.K).ub i ∧ gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ) := by
  have e : Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c =
      (𝔪.cat H.w0 j g).av ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) x) := by
    rw [uc_eq H.w0 hx]
    rfl
  rw [e]
  exact mem_av H.w0

/-- Every mode of a column selected at the block, active at a point of the cell, belongs to the list. -/
theorem lst_of_reg {j : Fin 4} {g : 𝒢} {i : ℕ} {c : ℤ} {x : ℝ} (hx : gi l w ((stdS p.K).vb i) x = c) {m : Fin 𝔪.dd}
    (h1 : 𝔪.own j (𝔪.adr m).1 ∈ 𝔪.mt j g ((stdS p.K).ub i) (uc l w p.K i c)) (h2 : x ∈ 𝔪.reg j g m) :
    m ∈ Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c := by
  obtain ⟨⟨r1, r2⟩, _, r4⟩ := h2
  refine (mem_lst H hx m).2 ⟨r1, r2, ?_, r4⟩
  by_contra h
  have h3 : (stdS p.K).ub i < 𝔪.dep m := not_le.1 h
  have r4' : gi l w (𝔪.dep m) x = (𝔪.cel m : ℤ) := r4
  subst r1
  subst r2
  have h4 : (𝔪.adr m).1.2 ∉ 𝔪.mt (𝔪.rol m) (𝔪.grp m) ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) (lpt l w (𝔪.dep m) (𝔪.cel m : ℤ))) :=
    (fst_lab H m).2 _ h3
  have h6 : 𝔪.own (𝔪.rol m) (𝔪.adr m).1 = (𝔪.adr m).1.2 := own_mk (𝔪 := 𝔪) (j := (𝔪.adr m).1.1) (𝔪.adr m).1.2
  rw [← r4', lpt_anc H.w0 h3.le x, uc_eq H.w0 hx] at h4
  rw [h6] at h1
  exact h4 h1

omit [Fintype 𝒢] in
include H in
theorem WΦ_nonneg : 0 ≤ WΦ := by
  by_contra h
  have h1 := H.αW 0 (𝔪.i₀ 0)
  have h2 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (sq_nonneg ((𝔪.loc 0).αΦ (𝔪.i₀ 0)))
  linarith

theorem cell_real (hw : 0 < w) {h : ℕ} {c : ℤ} {x : ℝ} (hx : x ∈ Ro l w) (hc : gi l w h x = c) :
    (mur l w).real (cS l w h c) = gs w h := by
  have h5 : cS l w h c ⊆ Ro l w := Modes.cell_root hw hx hc
  show ((mur l w) (cS l w h c)).toReal = _
  rw [Measure.restrict_apply (cS_meas l w h c), Set.inter_eq_left.2 h5, Modes.cell_eq hw, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.toReal_ofReal (gs_pos hw h).le]

section Final

variable {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The columns selected at the pre-cell are born on it. -/
theorem born_pad (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (g : 𝒢) (i : ℕ) (c : ℤ) :
    Born l w (𝔪.loc j).birthΦ ((stdS p.K).vb i) c (pads (𝔪.loc j).bm g ((stdS p.K).ub i) (uc l w p.K i c)) := by
  intro k hk x hx hc
  obtain ⟨a, _, ha⟩ := mem_biUnion.1 hk
  exact (L.fam a g).born _ _ k ha x hx (uc_eq H.w0 hc)

/-- The modes of the list are born on the pre-cell. -/
theorem born_lst (g : 𝒢) (i : ℕ) (c : ℤ) :
    Born l w 𝔪.bir ((stdS p.K).vb i) c (Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c) := by
  intro m hm x hx hc
  exact ⟨hx, ((mem_lst H hc m).1 hm).2.2.2⟩

/-- **The synthesis identity**: the lifted frozen output is the mode sum with the frozen coefficients. -/
theorem lift_syn (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (g : 𝒢) {i : ℕ} (hi : i < nB) (c : ℤ) :
    RR (cS_meas l w ((stdS p.K).vb i) c) (RG l w (lb H j g) (𝔪.out p.K j g i)) =
      cu (mode_mem 𝔪) ((stdS p.K).vb i) c (Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c)
        fun m => β₀ 𝔪 H.w0 p.K j g i c (𝔪.own j (𝔪.adr m).1) * 𝔪.am m := by
  obtain ⟨b1, b2⟩ := β₀_spec 𝔪 H.w0 p.K j g i c
  have hN : (stdS p.K).ub i ≤ 𝔪.N := (Nat.mul_le_mul_right p.K hi.le).trans L.top
  refine lift_cell_sub (lb H j g) (born_pad H L g i c) (born_lst H g i c) (fun k hk x hx hc => ?_) (fun m hm x hx hc => ?_)
    (fun m hm x _ hc hE => ?_) b2 b1
  · have h1 := L.pad g _ _ hk
    rw [← uc_eq H.w0 hc] at h1
    exact ⟨hx, H.mon j g x _ _ hN h1⟩
  · obtain ⟨r1, r2, _, r4⟩ := (mem_lst H hc m).1 hm
    exact ⟨⟨r1, r2⟩, hx, r4⟩
  · exact lst_of_reg H hc (L.pad g _ _ hm) hE

/-- The frozen coefficients of the columns on a retained pre-cell. -/
theorem beta_sum (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (g : 𝒢) {i : ℕ} (hi : i < nB) {c : ℤ}
    (hR : (𝔪.mode H.w0 p.K Ac).ret p.K S g i c) {x : ℝ} (hx : x ∈ Ro l w) (hc : gi l w ((stdS p.K).vb i) x = c) :
    ∑ k ∈ 𝔪.mt j g ((stdS p.K).ub i) (uc l w p.K i c), ‖β₀ 𝔪 H.w0 p.K j g i c k‖ ≤ Real.sqrt (Dm * WΦ * Az) := by
  obtain ⟨b1, b2⟩ := β₀_spec 𝔪 H.w0 p.K j g i c
  have hW := WΦ_nonneg H
  have hg := gs_pos H.w0 ((stdS p.K).vb i)
  have hsub := L.pad g ((stdS p.K).ub i) (uc l w p.K i c)
  have e1 : ∑ k ∈ pads (𝔪.loc j).bm g ((stdS p.K).ub i) (uc l w p.K i c), ‖β₀ 𝔪 H.w0 p.K j g i c k‖ =
      ∑ k ∈ 𝔪.mt j g ((stdS p.K).ub i) (uc l w p.K i c), ‖β₀ 𝔪 H.w0 p.K j g i c k‖ :=
    sum_subset hsub fun k _ hk => by rw [b1 k hk, norm_zero]
  have hcard : ((pads (𝔪.loc j).bm g ((stdS p.K).ub i) (uc l w p.K i c)).card : ℝ) ≤ Dm := by
    have h1 := H.crd j g x hx ((stdS p.K).ub i)
    rw [uc_eq H.w0 hc] at h1
    exact Nat.cast_le.2 ((card_le_card hsub).trans h1)
  have h1 := cu_low (hΦ := (𝔪.loc j).hΦ) (born_pad H L g i c) hW (fun k _ => H.αW j k) (β₀ 𝔪 H.w0 p.K j g i c)
  rw [cell_real H.w0 hx hc, ← b2] at h1
  have h2 := L.amp g i c hi hR
  have h3 : gs w ((stdS p.K).vb i) *
      (∑ k ∈ pads (𝔪.loc j).bm g ((stdS p.K).ub i) (uc l w p.K i c), ‖β₀ 𝔪 H.w0 p.K j g i c k‖) ^ 2 ≤
        gs w ((stdS p.K).vb i) * (Dm * WΦ * Az) := by
    refine h1.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hcard hW) h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hW)).trans
      (le_of_eq ?_)
    ring
  have h4 := le_of_mul_le_mul_left h3 hg
  rw [← e1]
  exact Real.le_sqrt_of_sq_le h4

/-- **The coefficient sum of the lifted output** on a retained pre-cell. -/
theorem lift_co (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (g : 𝒢) {i : ℕ} (hi : i < nB) {c : ℤ}
    (hR : (𝔪.mode H.w0 p.K Ac).ret p.K S g i c) {x : ℝ} (hx : x ∈ Ro l w) (hc : gi l w ((stdS p.K).vb i) x = c) :
    ∑ m ∈ Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c,
      ‖β₀ 𝔪 H.w0 p.K j g i c (𝔪.own j (𝔪.adr m).1) * 𝔪.am m‖ ≤ Real.sqrt (Dm * WΦ * Az) * Df := by
  have hN : (stdS p.K).ub i ≤ 𝔪.N := (Nat.mul_le_mul_right p.K hi.le).trans L.top
  refine frozen_coeff (𝔏 := ld H j g) (β := β₀ 𝔪 H.w0 p.K j g i c)
    (L := Modes.avl ((𝔪.cat H.w0 j g).md H.O H.w0 (𝔪.gau g).ϑ) i c) (M := 𝔪.mt j g ((stdS p.K).ub i) (uc l w p.K i c))
    (A := Real.sqrt (Dm * WΦ * Az)) (X := (Df : ℝ)) (fun m hm => ?_) (beta_sum H L g hi hR hx hc) (Nat.cast_nonneg _) fun k hk => ?_
  · obtain ⟨r1, r2, r3, r4⟩ := (mem_lst H hc m).1 hm
    have h1 := own_mt H r1 r2 r3 r4
    rw [uc_eq H.w0 hc] at h1
    exact h1
  · rw [← uc_eq H.w0 hc] at hk
    obtain ⟨n, c', h1, h2, _⟩ := fst_ex H hx hN hk
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => norm_nonneg _) (am_mass H h1)
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    obtain ⟨r1, r2, _, r4⟩ := (mem_lst H hc m).1 hm1
    exact mem_filter.2 ⟨mem_univ m, (act_adr H hx h1 h2 m).1 ⟨hm2, ⟨r1, r2⟩, hx, r4⟩⟩

/-- **The number of the pairs of a group and a mode** at the actual uses. -/
theorem lift_nt (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (y : ℝ) :
    (univ.filter fun q : 𝒢 × Fin 𝔪.dd => ∃ s ∈ S, Ac q.1 s (gi l w s y) ∧
      q.2 ∈ (((𝔪.cat H.w0 j q.1).md H.O H.w0 (𝔪.gau q.1).ϑ).sy y).list (stdB p.K s)).card ≤ b.NG * p.D := by
  by_cases hy : y ∈ Ro l w
  · obtain ⟨A, hA⟩ : ∃ A : Finset 𝒢, A = univ.filter fun g => ∃ i < nB, (𝔪.mode H.w0 p.K Ac).ret p.K S g i
      (gi l w ((stdS p.K).vb i) y) := ⟨_, rfl⟩
    have hAc : A.card ≤ b.NG := by
      rw [hA]
      exact L.ng y hy
    have hbk := stdB_ok (Inp.K_facts H.O).1 HM.S1 HM.S2
    have h1 : (univ.filter fun q : 𝒢 × Fin 𝔪.dd => ∃ s ∈ S, Ac q.1 s (gi l w s y) ∧
        q.2 ∈ (((𝔪.cat H.w0 j q.1).md H.O H.w0 (𝔪.gau q.1).ϑ).sy y).list (stdB p.K s)) ⊆
          A.biUnion fun g => ((𝔪.cat H.w0 j g).av (nB * p.K) (gi l w (nB * p.K) y)).image fun m => (g, m) := by
      rintro ⟨g, m⟩ hq
      obtain ⟨s, hs, h2, h3⟩ := (mem_filter.1 hq).2
      have h4 : g ∈ A := by
        rw [hA]
        exact mem_filter.2 ⟨mem_univ g, stdB p.K s, hbk.lt s hs, ret_of HM h2⟩
      have h5 : m ∈ (𝔪.cat H.w0 j g).av (stdB p.K s * p.K) (gi l w (stdB p.K s * p.K) y) := h3
      have h6 := (𝔪.cat H.w0 j g).av_mono y _ _ (Nat.mul_le_mul_right p.K (hbk.lt s hs).le) h5
      exact mem_biUnion.2 ⟨g, h4, mem_image.2 ⟨m, h6, rfl⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul A _ p.D fun g _ => ?_).trans (Nat.mul_le_mul_right p.D hAc))
    exact card_image_le.trans ((cat_ok H j g).card y hy _)
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ hq => ?_)
    obtain ⟨s, _, h2, _⟩ := hq
    exact hy (HM.xR (g := q.1) (s := s) h2)

/-- **The lifted outputs satisfy `LiftIn.Ok`.** -/
theorem lift_ok (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (hρ : b.ρ = 2)
    (hB : Real.sqrt (Dm * WΦ * Az) * Df ≤ b.Bβ) (hT : b.NG * p.D ≤ b.NT) : (lift H j).Ok HM j b where
  D2 := L.D2
  fam := L.fam
  sepd := L.sepd
  msk := L.msk
  len := L.len
  th := L.th
  nF := L.nF
  Φ0 := L.Φ0
  ρ0 := by
    rw [hρ]
    exact two_pos
  Rn := fun G g => by
    rw [hρ]
    exact ptL_norm (lf_op (lb H j G)) g
  Rc := by
    intro G E hE g
    exact ptL_comm (lf_op (lb H j G)) hE g
  use := L.use
  syn := fun g i c hi _ => lift_syn H L g hi c
  co := by
    intro g i c hi hR
    obtain ⟨s, _, _, c', hA, hc⟩ := id hR
    have hx : lpt l w s (c' : ℤ) ∈ Ro l w := HM.xR (g := g) (s := s) (by rw [gi_lpt H.w0]; exact hA)
    exact (lift_co H L g hi hR hx hc).trans hB
  ng := L.ng
  nt := fun y => (lift_nt H L HM y).trans hT

end Final

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# Lemma 8.1 for all columns of all groups, with the parameters of Section 8.3

* `Src` — the localized outputs with the tags and the atoms of the main columns, the primary centres of the groups with their branch offsets,
  and the matched masks of the maximal pads;
* `Src.Ok c y` — all the budgets of Section 6 are quasipolynomial in `y`, the dimensions are polynomial, and a matched column is close to the
  primary centre on the matched cell;
* `u_cta`, `u_trans`, `u_comp`, `u_fD`, `u_fou` — the uniform choices of the heights and of the constants;
* **`msrc_ex`** — there are gauges, expansions at all first matches, private weights and budgets `p` for the parameters of Section 8.3 with
  `MSrc.Ok`; the budgets are quasipolynomial in `y`, so that `K_size` bounds the block length by a power of `1 + y`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Chart (Atom Cx transH)
open TagPath (Close Tag)
open Cramer (BH VH)
open Separate (OfTag cq)
open Quasi (qp qp_pos one_le_qp qp_mono mul_le_qp add_le_qp nat_le_qp exponent_mono)
open scoped Classical

noncomputable section

/-! ### Uniform constants -/

/-- The polynomial `c(1+y)^c`. -/
def pol (c : ℕ) (y : ℝ) : ℝ := c * (1 + y) ^ c

theorem pol_nonneg (c : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ pol c y :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

theorem qp_pol (c : ℕ) (y : ℝ) : qp c y = Real.exp (pol c y) := rfl

/-- The powers of the constant of the cutoff. -/
theorem u_cta (c : ℕ) : ∃ C : ℕ, ∀ (y : ℝ) (d : ℕ) (κ : ℝ), 0 ≤ y → (d : ℝ) ≤ pol c y → 1 ≤ κ → κ ≤ qp c y →
    (4 * ctA (dlt κ d)) ^ d ≤ qp C y := by
  obtain ⟨x, hxe⟩ : ∃ x : {q : ℝ × ℕ × ℝ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ qp c q.1} → ℝ, x = fun i => i.1.1 :=
    ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxe]
    exact i.2.1
  have hd : PO x fun i => (i.1.2.1 : ℝ) := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2.1⟩
  have hκ : QP x fun i => i.1.2.2 := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2.2.2⟩
  have hκ1 : ∀ i : {q : ℝ × ℕ × ℝ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ qp c q.1}, 1 ≤ i.1.2.2 := fun i => i.2.2.2.1
  obtain ⟨C, hC⟩ := (cta_pow hx (d := fun i => i.1.2.1) hd (dlt_fam hx (d := fun i => i.1.2.1) hd hκ hκ1)
    (fun i => (dlt_ok (hκ1 i) i.1.2.1).1) fun i => (dlt_ok (hκ1 i) i.1.2.1).2.2.1).1
  refine ⟨C, fun y d κ hy h h1 h2 => ?_⟩
  have h5 := hC ⟨(y, d, κ), hy, h, h1, h2⟩
  rw [hxe] at h5
  exact h5

/-- The complexity after the translation to the first match. -/
theorem u_trans (c A : ℕ) : ∃ C : ℕ, ∀ (y : ℝ) (d : ℕ), 0 ≤ y → (d : ℝ) ≤ pol c y →
    ((transH d ((4 * ⌈qp A y⌉₊ * ⌈qp A y⌉₊) ^ (d * d)) (4 * ⌈qp A y⌉₊ * ⌈qp A y⌉₊) : ℕ) : ℝ) ≤ qp C y := by
  obtain ⟨x, hxe⟩ : ∃ x : {q : ℝ × ℕ // 0 ≤ q.1 ∧ (q.2 : ℝ) ≤ pol c q.1} → ℝ, x = fun i => i.1.1 := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxe]
    exact i.2.1
  have hd : PO x fun i => (i.1.2 : ℝ) := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2⟩
  have hA : QP x fun i => ((⌈qp A (x i)⌉₊ : ℕ) : ℝ) := QP.ceil hx (⟨A, fun i => le_rfl⟩ : QP x fun i => qp A (x i))
  have h1 : QP x fun i => ((4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊ : ℕ) : ℝ) := QP.nmul hx (QP.nmul hx (QP.nat hx 4) hA) hA
  have hdd : PO x fun i => ((i.1.2 * i.1.2 : ℕ) : ℝ) :=
    PO.mono (PO.mul hx hd hd fun _ => Nat.cast_nonneg _) fun i => (Nat.cast_mul i.1.2 i.1.2).le
  have h2 : QP x fun i => (((4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) ^ (i.1.2 * i.1.2) : ℕ) : ℝ) := QP.npow hx h1 hdd
  have h3 : QP x fun i => ((1 + i.1.2 ^ 2 * (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) ^ (i.1.2 * i.1.2) *
      (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) : ℕ) : ℝ) :=
    QP.nadd hx (QP.nat hx 1) (QP.nmul hx (QP.nmul hx (QP.npow hx hd.qp (PO.nat hx 2)) h2) h1)
  have h4 : QP x fun i => ((28 * (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) * (1 + i.1.2 ^ 2 * (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) ^ (i.1.2 * i.1.2) *
      (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊)) + (4 * ⌈qp A (x i)⌉₊ * ⌈qp A (x i)⌉₊) ^ (i.1.2 * i.1.2) : ℕ) : ℝ) :=
    QP.nadd hx (QP.nmul hx (QP.nmul hx (QP.nat hx 28) h1) h3) h2
  obtain ⟨C, hC⟩ := h4
  refine ⟨C, fun y d hy h => ?_⟩
  have h5 := hC ⟨(y, d), hy, h⟩
  rw [hxe] at h5
  exact h5

/-- **Composition**: a quasipolynomial bound in a polynomial of `y`. -/
theorem u_comp (K C : ℕ) : ∃ C' : ℕ, ∀ y : ℝ, 0 ≤ y → qp K (pol C y) ≤ qp C' y := by
  refine ⟨K * (C + 1) ^ K + C * K, fun y hy => ?_⟩
  refine Quasi.qp_comp K (C + 1) C hy (pol_nonneg C hy) ?_
  have h1 : (1 : ℝ) ≤ (1 + y) ^ C := one_le_pow₀ (by linarith)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  unfold pol
  linarith

/-- The budget of one expansion. -/
theorem u_fD (c B : ℕ) : ∃ C : ℕ, ∀ (y : ℝ) (n X T Q : ℕ), 0 ≤ y → (n : ℝ) ≤ pol c y → (X : ℝ) ≤ qp B y → (T : ℝ) ≤ qp B y →
    (Q : ℝ) ≤ qp B y → ((fD X T Q n : ℕ) : ℝ) ≤ qp C y := by
  obtain ⟨x, hxe⟩ : ∃ x : {q : ℝ × ℕ × ℕ × ℕ × ℕ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ (q.2.2.1 : ℝ) ≤ qp B q.1 ∧
      (q.2.2.2.1 : ℝ) ≤ qp B q.1 ∧ (q.2.2.2.2 : ℝ) ≤ qp B q.1} → ℝ, x = fun i => i.1.1 := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxe]
    exact i.2.1
  have hn : PO x fun i => (i.1.2.1 : ℝ) := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2.1⟩
  have hX : QP x fun i => (i.1.2.2.1 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.1⟩
  have hT : QP x fun i => (i.1.2.2.2.1 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.2.1⟩
  have hQ : QP x fun i => (i.1.2.2.2.2 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.2.2⟩
  have h1 : QP x fun i => (((2 * i.1.2.2.1 + 1) * i.1.2.2.1 : ℕ) : ℝ) :=
    QP.nmul hx (QP.nadd hx (QP.nmul hx (QP.nat hx 2) hX) (QP.nat hx 1)) hX
  have h2 : QP x fun i => ((((2 * i.1.2.2.1 + 1) * i.1.2.2.1) ^ i.1.2.1 + i.1.2.2.1 + 2 * i.1.2.2.2.1 +
      i.1.2.2.2.2 * (2 * i.1.2.2.1 ^ 2) : ℕ) : ℝ) :=
    QP.nadd hx (QP.nadd hx (QP.nadd hx (QP.npow hx h1 hn) hX) (QP.nmul hx (QP.nat hx 2) hT))
      (QP.nmul hx hQ (QP.nmul hx (QP.nat hx 2) (QP.npow hx hX (PO.nat hx 2))))
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun y n X T Q hy g1 g2 g3 g4 => ?_⟩
  have h5 := hC ⟨(y, n, X, T, Q), hy, g1, g2, g3, g4⟩
  rw [hxe] at h5
  exact h5

/-- The common denominators. -/
theorem u_pow (c B : ℕ) : ∃ C : ℕ, ∀ (y : ℝ) (d H : ℕ), 0 ≤ y → (d : ℝ) ≤ pol c y → (H : ℝ) ≤ qp B y →
    ((H ^ (d * d) : ℕ) : ℝ) ≤ qp C y := by
  obtain ⟨x, hxe⟩ : ∃ x : {q : ℝ × ℕ × ℕ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ (q.2.2 : ℝ) ≤ qp B q.1} → ℝ,
      x = fun i => i.1.1 := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxe]
    exact i.2.1
  have hd : PO x fun i => (i.1.2.1 : ℝ) := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2.1⟩
  have hH : QP x fun i => (i.1.2.2 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2⟩
  have hdd : PO x fun i => ((i.1.2.1 * i.1.2.1 : ℕ) : ℝ) :=
    PO.mono (PO.mul hx hd hd fun _ => Nat.cast_nonneg _) fun i => (Nat.cast_mul i.1.2.1 i.1.2.1).le
  obtain ⟨C, hC⟩ := QP.npow hx hH hdd
  refine ⟨C, fun y d H hy g1 g2 => ?_⟩
  have h5 := hC ⟨(y, d, H), hy, g1, g2⟩
  rw [hxe] at h5
  exact h5

/-- **The Fourier masses.** -/
theorem u_fou (c B : ℕ) : ∃ C : ℕ, ∀ (y : ℝ) (d H Q : ℕ) (κ : ℝ), 0 ≤ y → (d : ℝ) ≤ pol c y → (H : ℝ) ≤ qp B y → (Q : ℝ) ≤ qp B y →
    1 ≤ κ → κ ≤ qp B y → fouK 5 (dlt κ d) (3 * H) d Q ≤ qp C y ∧ 2 * cutK 5 (dlt κ d) d ≤ qp C y := by
  obtain ⟨x, hxe⟩ : ∃ x : {q : ℝ × ℕ × ℕ × ℕ × ℝ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ (q.2.2.1 : ℝ) ≤ qp B q.1 ∧
      (q.2.2.2.1 : ℝ) ≤ qp B q.1 ∧ 1 ≤ q.2.2.2.2 ∧ q.2.2.2.2 ≤ qp B q.1} → ℝ, x = fun i => i.1.1 := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by
    rw [hxe]
    exact i.2.1
  have hd : PO x fun i => (i.1.2.1 : ℝ) := ⟨c, fun i => by
    rw [hxe]
    exact i.2.2.1⟩
  have hH : QP x fun i => (i.1.2.2.1 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.1⟩
  have hQ : QP x fun i => (i.1.2.2.2.1 : ℝ) := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.2.1⟩
  have hκ1 : ∀ i : {q : ℝ × ℕ × ℕ × ℕ × ℝ // 0 ≤ q.1 ∧ (q.2.1 : ℝ) ≤ pol c q.1 ∧ (q.2.2.1 : ℝ) ≤ qp B q.1 ∧
      (q.2.2.2.1 : ℝ) ≤ qp B q.1 ∧ 1 ≤ q.2.2.2.2 ∧ q.2.2.2.2 ≤ qp B q.1}, 1 ≤ i.1.2.2.2.2 := fun i => i.2.2.2.2.2.1
  have hκ : QP x fun i => i.1.2.2.2.2 := ⟨B, fun i => by
    rw [hxe]
    exact i.2.2.2.2.2.2⟩
  obtain ⟨C, hC⟩ := fouK_size hx (d := fun i => i.1.2.1) hd hκ hκ1 5 (H := fun i => i.1.2.2.1) (Q := fun i => i.1.2.2.2.1) hH hQ
  obtain ⟨C', hC'⟩ := cutK_size hx (d := fun i => i.1.2.1) hd hκ hκ1 5
  refine ⟨C + C', fun y d H Q κ hy g1 g2 g3 g4 g5 => ?_⟩
  have h5 := hC ⟨(y, d, H, Q, κ), hy, g1, g2, g3, g4, g5⟩
  have h6 := hC' ⟨(y, d, H, Q, κ), hy, g1, g2, g3, g4, g5⟩
  rw [hxe] at h5 h6
  exact ⟨le_trans h5 (qp_mono (Nat.le_add_right _ _) hy), le_trans h6 (qp_mono (Nat.le_add_left _ _) hy)⟩

/-- Rounding up. -/
theorem ceil_qp (C : ℕ) {y : ℝ} (hy : 0 ≤ y) : ((⌈qp C y⌉₊ : ℕ) : ℝ) ≤ qp (C + 3) y := by
  have h1 := (Nat.ceil_lt_add_one (qp_pos C y).le).le
  have h2 : (1 : ℝ) ≤ qp 1 y := by exact_mod_cast nat_le_qp 1 hy
  exact h1.trans ((add_le_qp hy le_rfl h2).trans (qp_mono (by omega) hy))

/-! ### The input -/

/-- **The localized outputs with the tags of the columns and the centres of the groups.** -/
structure Src (l w : ℝ) (𝒢 : Type*) where
  loc : Fin 4 → LocIn l w 𝒢
  i₀ : ∀ j, Fin (loc j).d
  dg : 𝒢 → ℕ
  z : ∀ g, Tag (Fin (dg g))
  ρ : ∀ g, Fin 4 → Fin (dg g) → ℝ
  pd : (Σ j : Fin 4, Fin (loc j).d) → ℕ
  tv : ∀ q, Tag (Fin (pd q))
  ato : ∀ q, Atom (Fin (pd q))
  mt : ∀ j : Fin 4, 𝒢 → ℕ → ℤ → Finset (Fin (loc j).d)
  N : ℕ

variable {l w : ℝ} {𝒢 : Type*}

/-- **The budgets and the closeness** at the matched cells. -/
structure Src.Ok (𝔰 : Src l w 𝒢) (c : ℕ) (y : ℝ) (Ht Dm : ℕ) : Prop where
  w0 : 0 < w
  y0 : 0 ≤ y
  -- the columns
  atm : ∀ q : Σ j : Fin 4, Fin (𝔰.loc j).d, (fun x => (𝔰.loc q.1).φΦ x q.2) = (𝔰.ato q).eval
  cx : ∀ q, Cx 5 Ht (𝔰.ato q)
  tag : ∀ q, OfTag q.1 (𝔰.tv q) (𝔰.ato q)
  αp : ∀ j i, 0 < (𝔰.loc j).αΦ i
  αi : ∀ j i, 1 / (𝔰.loc j).αΦ i ≤ qp c y
  -- the centres of the groups
  zC : ∀ g i i', BH Ht ((𝔰.z g).C i i')
  ρ01 : ∀ g j i, 0 ≤ 𝔰.ρ g j i ∧ 𝔰.ρ g j i ≤ 1
  -- the matched masks
  mon : ∀ j g x s t, s ≤ t → 𝔰.mt j g s (gi l w s x) ⊆ 𝔰.mt j g t (gi l w t x)
  crd : ∀ j g, ∀ x ∈ Ro l w, ∀ s, (𝔰.mt j g s (gi l w s x)).card ≤ Dm
  clo : ∀ j g n m, ∀ i ∈ 𝔰.mt j g n m, Close (gs w n) (𝔰.tv ⟨j, i⟩) (𝔰.z g) Ht
  -- the budgets
  dim : ∀ q g, ((𝔰.pd q + 𝔰.dg g : ℕ) : ℝ) ≤ pol c y
  ht1 : 1 ≤ Ht
  ht : (Ht : ℝ) ≤ qp c y
  hDm : (Dm : ℝ) ≤ qp c y

/-- The input of the mode construction for given gauges, expansions and weights. -/
def Src.toM (𝔰 : Src l w 𝒢) (gau : ∀ g, Gau (𝔰.dg g)) (ex : Adr (fun j => (𝔰.loc j).d) 𝒢 𝔰.N → FExp) (α₀ : ℝ) : MSrc l w 𝒢 where
  loc := 𝔰.loc
  i₀ := 𝔰.i₀
  dg := 𝔰.dg
  gau := gau
  pd := 𝔰.pd
  pv := fun q => (𝔰.tv q).θ
  mt := 𝔰.mt
  N := 𝔰.N
  ex := ex
  α₀ := α₀

theorem fexp_mono {𝔢 : FExp} {m d : ℕ} {φ : ℝ → ℂ} {ζ χ : ℝ → ℝ} {θv : Fin m → ℝ} {ϑ : Fin d → ℝ} {y₀ r : ℝ} {D D' : ℕ} {ε : ℝ}
    (H : 𝔢.Ok φ ζ χ θv ϑ y₀ r D ε) (h : D ≤ D') : 𝔢.Ok φ ζ χ θv ϑ y₀ r D' ε where
  cnt := H.cnt.trans h
  mass := H.mass.trans (Nat.cast_le.2 h)
  slo := H.slo.trans (Nat.cast_le.2 h)
  dif := fun k k' => by
    obtain ⟨a, h1, h2⟩ := H.dif k k'
    exact ⟨a, fun i => (h1 i).mono h, h2⟩
  err := H.err

/-- **The budgets of Section 8.3** as functions of `y`.  The number `Mm` of the primaries at a cell and the dimension `dq` are separate: they are bounded in
terms of the accuracy of the attempt alone, without the number `P` of pads, and only they enter the length of the chains of linked events (Section 10.3). -/
def stdI (C : ℕ) (y Mm : ℝ) (dq I₀ : ℕ) (cr e₀ U₀ κ₀ : ℝ) : Inp where
  D := ⌈qp C y⌉₊
  dm := dq
  I₀ := I₀
  M := Mm
  W := qp C y
  Cf := qp C y
  Λ := qp C y
  cr := cr
  e₀ := e₀
  U₀ := U₀
  κ₀ := κ₀

/-- The remaining budgets: the number of shells, the resolution constant and the tolerances. -/
structure Rst (c : ℕ) (y Mm : ℝ) (dq I₀ : ℕ) (cr e₀ U₀ κ₀ : ℝ) : Prop where
  M1 : 1 ≤ Mm
  Mq : Mm ≤ qp c y
  dp : (dq : ℝ) ≤ pol c y
  I : (I₀ : ℝ) ≤ pol c y
  cr0 : 0 ≤ cr
  crq : cr ≤ qp c y
  e0 : 0 < e₀
  eq : 1 / e₀ ≤ qp c y
  Uq : U₀ ≤ qp c y
  κ0 : 0 < κ₀
  κq : 1 / κ₀ ≤ qp c y

theorem pol_mono {c C : ℕ} (h : c ≤ C) {y : ℝ} (hy : 0 ≤ y) : pol c y ≤ pol C y := exponent_mono h h hy

theorem stdI_ok {C : ℕ} {y Mm : ℝ} (hy : 0 ≤ y) (hM : 1 ≤ Mm) {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ} (r0 : 0 ≤ cr) (r1 : 0 < e₀) (r2 : 0 < κ₀) :
    (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).Ok where
  D1 := Nat.one_le_ceil_iff.2 (qp_pos C y)
  M1 := hM
  W0 := (qp_pos C y).le
  Cf1 := one_le_qp C hy
  Λ0 := (qp_pos C y).le
  cr0 := r0
  e0 := r1
  κ0 := r2

theorem stdI_bd {c C : ℕ} (hcC : c ≤ C) {y Mm : ℝ} (hy : 0 ≤ y) {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ} (hR : Rst c y Mm dq I₀ cr e₀ U₀ κ₀) :
    (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).Bd (C + 3) y where
  D := ceil_qp C hy
  dm := hR.dp.trans (pol_mono (by omega) hy)
  I₀ := hR.I.trans (pol_mono (by omega) hy)
  M := hR.Mq.trans (qp_mono (by omega) hy)
  W := qp_mono (Nat.le_add_right C 3) hy
  Cf := qp_mono (Nat.le_add_right C 3) hy
  Λ := qp_mono (Nat.le_add_right C 3) hy
  cr := hR.crq.trans (qp_mono (by omega) hy)
  e₀ := hR.eq.trans (qp_mono (by omega) hy)
  U₀ := hR.Uq.trans (qp_mono (by omega) hy)
  κ₀ := hR.κq.trans (qp_mono (by omega) hy)

/-- Larger budgets. -/
theorem Src.Ok.mono {l w : ℝ} {𝒢 : Type*} {𝔰 : Src l w 𝒢} {c₀ c : ℕ} {y : ℝ} {Ht Dm : ℕ} (h : 𝔰.Ok c₀ y Ht Dm) (hc : c₀ ≤ c) : 𝔰.Ok c y Ht Dm :=
  { h with
    αi := fun j i => (h.αi j i).trans (qp_mono hc h.y0)
    dim := fun q g => (h.dim q g).trans (pol_mono hc h.y0)
    ht := h.ht.trans (qp_mono hc h.y0)
    hDm := h.hDm.trans (qp_mono hc h.y0) }

/-- **Lemma 8.1 at all first matches, with the parameters of Section 8.3.**  The budget `c₀` of the source comes first; the accuracy `κ` of the gauges may
depend on it, and the bound of the inverse weights `WΦ` depends on `c₀` only.  The remaining budgets only have to be positive: they may be chosen after `C`. -/
theorem msrc_ex (c₀ c : ℕ) (hcc : c₀ ≤ c) : ∃ C : ℕ, c ≤ C ∧ ∀ {l w : ℝ} {𝒢 : Type*} (𝔰 : Src l w 𝒢) (y : ℝ) (Ht Dm : ℕ), 𝔰.Ok c₀ y Ht Dm →
    ∀ (Mm : ℝ) (dq : ℕ), 1 ≤ Mm → (Dm : ℝ) ≤ Mm → (∀ q g, 𝔰.pd q + 𝔰.dg g ≤ dq) →
    ∀ (I₀ : ℕ) (cr e₀ U₀ κ₀ : ℝ), 0 ≤ cr → 0 < e₀ → 0 < κ₀ → ∀ κ : ℝ, 1 ≤ κ → κ ≤ qp c y → ∃ (gau : ∀ g, Gau (𝔰.dg g))
      (ex : Adr (fun j => (𝔰.loc j).d) 𝒢 𝔰.N → FExp) (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ),
      (∀ g, (gau g).z = 𝔰.z g ∧ (gau g).ρ = 𝔰.ρ g ∧ (gau g).c = cq ∧ (gau g).δ = dlt κ (𝔰.dg g)) ∧ δc ≤ 1 / κ ∧ α₀ ≤ 1 ∧ (Df : ℝ) ≤ qp C y ∧ 0 ≤ WΦ ∧ WΦ ≤ qp (c₀ + c₀) y ∧
        (𝔰.toM gau ex α₀).Ok (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) (3 * Ht) Df Dm δc WΦ := by
  -- the constants
  obtain ⟨C₁, hC₁⟩ := u_cta c
  obtain ⟨A, hA⟩ : ∃ A, A = C₁ + c + 3 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ := u_trans c A
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 4 * c + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := fexp_ex (le_refl 5) c₁
  obtain ⟨E, hE⟩ : ∃ E, E = C₂ + 1 := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ := u_comp K E
  obtain ⟨C₄, hC₄⟩ := u_pow c c
  obtain ⟨B, hB⟩ : ∃ B, B = C₃ + 3 + C₄ + c + 3 := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ := u_fD c B
  obtain ⟨C₆, hC₆⟩ := u_fou c B
  obtain ⟨s, hs⟩ : ∃ s, s = c + (C₅ + 3) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = B + C₆ + 2 * s + 1 := ⟨_, rfl⟩
  refine ⟨C, by omega, ?_⟩
  intro l w 𝒢 𝔰 y Ht Dm hS₀ Mm dq hMm hDMm hdq I₀ cr e₀ U₀ κ₀ r0 r1 r2 κ hκ1 hκq
  have hS := hS₀.mono hcc
  have hκ0 : 0 < κ := by linarith
  have hy := hS.y0
  -- the dimensions
  have dims : ∀ g, ((𝔰.dg g : ℕ) : ℝ) ≤ pol c y := fun g =>
    (Nat.cast_le.2 (Nat.le_add_left _ _)).trans (hS.dim ⟨0, 𝔰.i₀ 0⟩ g)
  have hHt : (Ht : ℝ) ≤ qp c y := hS.ht
  -- the gauges
  have hgau : ∀ g, ∃ 𝒢' : Gau (𝔰.dg g), 𝒢'.z = 𝔰.z g ∧ 𝒢'.ρ = 𝔰.ρ g ∧ 𝒢'.c = cq ∧ 𝒢'.δ = dlt κ (𝔰.dg g) ∧
      𝒢'.Q0 ≤ Ht ^ (𝔰.dg g * 𝔰.dg g) ∧ 𝒢'.Ok (3 * Ht) := fun g => gau_ex hκ1 (𝔰.z g) (hS.zC g) (𝔰.ρ g) (hS.ρ01 g)
  choose gau g1 g2 g3 g4 g5 g6 using hgau
  have hQ0 : ∀ g, ((gau g).Q0 : ℝ) ≤ qp C₄ y := fun g =>
    (Nat.cast_le.2 (g5 g)).trans (hC₄ y (𝔰.dg g) Ht hy (dims g) hHt)
  -- the common height
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℕ, H₁ = ⌈qp A y⌉₊ := ⟨_, rfl⟩
  have hH₁q : qp A y ≤ H₁ := by
    rw [hH₁]
    exact Nat.le_ceil _
  have h3H : ((3 * Ht : ℕ) : ℝ) ≤ qp (3 + c) y := by
    rw [Nat.cast_mul]
    exact mul_le_qp hy (nat_le_qp 3 hy) (Nat.cast_nonneg _) hHt
  have hHt₁ : 3 * Ht ≤ H₁ := by
    have h1 : ((3 * Ht : ℕ) : ℝ) ≤ H₁ := h3H.trans ((qp_mono (by omega) hy).trans hH₁q)
    exact_mod_cast h1
  have hH₁0 : 0 < H₁ := by
    have := hS.ht1
    omega
  have hlogH : pol c y ≤ Real.log H₁ := by
    have h1 : Real.exp (pol c y) ≤ H₁ := by
      have h2 : qp c y ≤ H₁ := (qp_mono (by omega) hy).trans hH₁q
      exact h2
    exact (Real.le_log_iff_exp_le (Nat.cast_pos.2 hH₁0)).2 h1
  -- the accuracy
  obtain ⟨y', hy'⟩ : ∃ y' : ℝ, y' = pol E y := ⟨_, rfl⟩
  have hyy : y ≤ y' := by
    rw [hy']
    have h1 : (1 : ℝ) + y ≤ (1 + y) ^ E := le_self_pow₀ (by linarith) (by omega)
    have h2 : (1 : ℝ) ≤ E := by exact_mod_cast (by omega : 1 ≤ E)
    have h3 : (1 + y) ^ E ≤ E * (1 + y) ^ E := le_mul_of_one_le_left (pow_nonneg (by linarith) _) h2
    unfold pol
    linarith
  have hy'0 : 0 ≤ y' := hy.trans hyy
  have qyy : ∀ n : ℕ, qp n y ≤ qp n y' := fun n =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) (Nat.cast_nonneg _))
  obtain ⟨δc, hδc⟩ : ∃ δc : ℝ, δc = 1 / (qp (c + c + c) y * κ) := ⟨_, rfl⟩
  have hqκ : 0 < qp (c + c + c) y * κ := mul_pos (qp_pos _ _) hκ0
  have δ0 : 0 < δc := by
    rw [hδc]
    exact one_div_pos.2 hqκ
  have δκ : δc ≤ 1 / κ := by
    rw [hδc]
    exact one_div_le_one_div_of_le hκ0 (le_mul_of_one_le_left hκ0.le (one_le_qp _ hy))
  have δq : δc ≤ 1 / qp (c + c + c) y := by
    rw [hδc]
    exact one_div_le_one_div_of_le (qp_pos _ _) (le_mul_of_one_le_right (qp_pos _ _).le hκ1)
  have δ1 : δc ≤ 1 := δκ.trans ((div_le_one hκ0).2 hκ1)
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈qp K y'⌉₊ := ⟨_, rfl⟩
  have hXq : (X : ℝ) ≤ qp (C₃ + 3) y := by
    have h1 : qp K y' ≤ qp C₃ y := by
      rw [hy']
      exact hC₃ y hy
    rw [hX]
    exact (Nat.cast_le.2 (Nat.ceil_mono h1)).trans (ceil_qp C₃ hy)
  -- the budget of the expansions
  obtain ⟨Df, hDf⟩ : ∃ Df : ℕ, Df = ⌈qp C₅ y⌉₊ := ⟨_, rfl⟩
  have hDfq : (Df : ℝ) ≤ qp (C₅ + 3) y := by
    rw [hDf]
    exact ceil_qp C₅ hy
  have hfD : ∀ q g, fD X (3 * Ht) (gau g).Q0 (𝔰.pd q + 𝔰.dg g) ≤ Df := by
    intro q g
    have h1 := hC₅ y (𝔰.pd q + 𝔰.dg g) X (3 * Ht) (gau g).Q0 hy (hS.dim q g) (hXq.trans (qp_mono (by omega) hy))
      (h3H.trans (qp_mono (by omega) hy)) ((hQ0 g).trans (qp_mono (by omega) hy))
    have h2 : ((fD X (3 * Ht) (gau g).Q0 (𝔰.pd q + 𝔰.dg g) : ℕ) : ℝ) ≤ Df := by
      rw [hDf]
      exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  -- the private weights
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = 1 / qp s y := ⟨_, rfl⟩
  have α0 : 0 < α₀ := by
    rw [hα₀]
    exact one_div_pos.2 (qp_pos _ _)
  have αs : ∀ j i, α₀ * Df ≤ (𝔰.loc j).αΦ i := by
    intro j i
    have hp := hS.αp j i
    have h1 : 1 ≤ qp c y * (𝔰.loc j).αΦ i := (div_le_iff₀ hp).1 (hS.αi j i)
    have h2 : qp c y * qp (C₅ + 3) y ≤ qp s y := by
      rw [hs]
      exact Quasi.qp_mul c (C₅ + 3) hy
    rw [hα₀, one_div_mul_eq_div, div_le_iff₀ (qp_pos _ _)]
    have h3 : (Df : ℝ) * 1 ≤ qp (C₅ + 3) y * (qp c y * (𝔰.loc j).αΦ i) := mul_le_mul hDfq h1 zero_le_one (qp_pos _ _).le
    have h4 := mul_le_mul_of_nonneg_left h2 hp.le
    have e : qp (C₅ + 3) y * (qp c y * (𝔰.loc j).αΦ i) = (𝔰.loc j).αΦ i * (qp c y * qp (C₅ + 3) y) := by ring
    rw [e, mul_one] at h3
    exact h3.trans h4
  -- the expansions at the first matches
  have hex : ∀ a : Adr (fun j => (𝔰.loc j).d) 𝒢 𝔰.N, ∃ 𝔢 : FExp,
      (¬ (𝔰.toM gau (fun _ => ⟨0, fun _ => 0, 0, fun _ => 0⟩) α₀).Fst a → 𝔢.n = 0) ∧
      ((𝔰.toM gau (fun _ => ⟨0, fun _ => 0, 0, fun _ => 0⟩) α₀).Fst a →
        𝔢.Ok (fun x => (𝔰.loc a.1.1).φΦ x a.1.2) ((gau a.2.1).ζ a.1.1) ((gau a.2.1).χ a.1.1) (𝔰.tv a.1).θ (gau a.2.1).ϑ
          (lpt l w a.2.2.1.val (a.2.2.2.val : ℤ)) (gs w a.2.2.1.val) Df δc) := by
    intro a
    by_cases ha : (𝔰.toM gau (fun _ => ⟨0, fun _ => 0, 0, fun _ => 0⟩) α₀).Fst a
    · have hcl : Close (gs w a.2.2.1.val) (𝔰.tv a.1) (𝔰.z a.2.1) Ht := hS.clo a.1.1 a.2.1 _ _ a.1.2 ha.1
      have hG := g6 a.2.1
      have hdg : ((𝔰.dg a.2.1 : ℕ) : ℝ) ≤ pol c y := dims a.2.1
      have hdl := g4 a.2.1
      -- the heights of the centre
      have hBH : ∀ i i', BH H₁ ((gau a.2.1).c a.1.1 * (gau a.2.1).z.C i i') := by
        intro i i'
        rw [g3 a.2.1, g1 a.2.1]
        obtain ⟨k, hk1, hk2⟩ := cq_int a.1.1
        have hk3 : cq a.1.1 = (k : ℚ) := by
          have h1 : ((cq a.1.1 : ℚ) : ℝ) = (((k : ℤ) : ℚ) : ℝ) := by
            rw [hk1, Rat.cast_intCast]
          exact Rat.cast_injective h1
        have hk4 : |k| ≤ 3 := by
          rw [hk1] at hk2
          exact_mod_cast hk2
        have h3 : BH 3 (cq a.1.1) := by
          refine ⟨k, 1, one_pos, by norm_num, by exact_mod_cast hk4, ?_⟩
          rw [hk3, Nat.cast_one, div_one]
        exact (Chart.bh_mul h3 (hS.zC a.2.1 i i')).mono hHt₁
      have hcta : (4 * ctA (gau a.2.1).δ) ^ 𝔰.dg a.2.1 ≤ H₁ := by
        rw [hdl]
        exact (hC₁ y _ κ hy hdg hκ1 hκq).trans ((qp_mono (by omega) hy).trans hH₁q)
      have hc3 : |(((gau a.2.1).c a.1.1 : ℚ) : ℝ)| * Ht ≤ ((3 * Ht : ℕ) : ℝ) := by
        obtain ⟨_, _, hk⟩ := cq_int a.1.1
        rw [g3 a.2.1, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
      have htr : Real.log (transH (𝔰.pd a.1 + 𝔰.dg a.2.1) ((4 * H₁ * H₁) ^ ((𝔰.pd a.1 + 𝔰.dg a.2.1) * (𝔰.pd a.1 + 𝔰.dg a.2.1)))
          (4 * H₁ * H₁)) ≤ y' := by
        have h1 := hC₂ y (𝔰.pd a.1 + 𝔰.dg a.2.1) hy (hS.dim a.1 a.2.1)
        rw [← hH₁] at h1
        have h0 : 0 < transH (𝔰.pd a.1 + 𝔰.dg a.2.1) ((4 * H₁ * H₁) ^ ((𝔰.pd a.1 + 𝔰.dg a.2.1) * (𝔰.pd a.1 + 𝔰.dg a.2.1)))
            (4 * H₁ * H₁) := by
          unfold transH
          have h5 : 0 < (4 * H₁ * H₁) ^ ((𝔰.pd a.1 + 𝔰.dg a.2.1) * (𝔰.pd a.1 + 𝔰.dg a.2.1)) :=
            Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hH₁0) hH₁0)
          exact Nat.lt_of_lt_of_le h5 (Nat.le_add_left _ _)
        have h2 := Real.log_le_log (Nat.cast_pos.2 h0) h1
        rw [qp_pol, Real.log_exp] at h2
        rw [hy']
        exact h2.trans (pol_mono (by omega) hy)
      have hT1 : 1 ≤ 3 * Ht := by
        have := hS.ht1
        omega
      have hTq : ((3 * Ht : ℕ) : ℝ) ≤ qp c₁ y' := h3H.trans ((qp_mono (by omega) hy).trans (qyy c₁))
      have heq : 1 / δc ≤ qp c₁ y' := by
        rw [hδc, one_div_one_div]
        exact (mul_le_qp hy (le_refl (qp (c + c + c) y)) hκ0.le hκq).trans ((qp_mono (by omega) hy).trans (qyy c₁))
      have hXK : qp K y' ≤ (X : ℝ) := by
        rw [hX]
        exact Nat.le_ceil _
      have hct : Close (gs w a.2.2.1.val) (𝔰.tv a.1) (gau a.2.1).z Ht := by
        rw [g1 a.2.1]
        exact hcl
      obtain ⟨𝔢, h𝔢⟩ := hK (gau a.2.1) hG a.1.1 ((hS.cx a.1).mono (by omega : Ht ≤ H₁)) (hS.tag a.1) (by rw [g3 a.2.1])
        (hdg.trans hlogH) hBH hcta (gs_pos hS.w0 _) hct (by omega : Ht ≤ 3 * Ht) hc3 hT1 hTq δ0 hy'0 htr heq hXK
        (lpt l w a.2.2.1.val (a.2.2.2.val : ℤ))
      refine ⟨𝔢, fun h => absurd ha h, fun _ => ?_⟩
      exact (congrArg (fun φ : ℝ → ℂ => 𝔢.Ok φ ((gau a.2.1).ζ a.1.1) ((gau a.2.1).χ a.1.1) (𝔰.tv a.1).θ (gau a.2.1).ϑ
        (lpt l w a.2.2.1.val (a.2.2.2.val : ℤ)) (gs w a.2.2.1.val) Df δc) (hS.atm a.1)).mpr (fexp_mono h𝔢 (hfD a.1 a.2.1))
    · exact ⟨⟨0, fun _ => 0, 0, fun _ => 0⟩, fun _ => rfl, fun h => absurd h ha⟩
  choose ex hnil hexO using hex
  -- the inverse weights of the main columns
  have hW2 : ∀ j i, 1 ≤ qp (c₀ + c₀) y * (𝔰.loc j).αΦ i ^ 2 := by
    intro j i
    have hp := hS.αp j i
    have h1 : 1 ≤ qp c₀ y * (𝔰.loc j).αΦ i := (div_le_iff₀ hp).1 (hS₀.αi j i)
    have h2 : 1 ≤ (qp c₀ y * (𝔰.loc j).αΦ i) ^ 2 := one_le_pow₀ h1
    have h3 : (qp c₀ y * (𝔰.loc j).αΦ i) ^ 2 = qp c₀ y * qp c₀ y * (𝔰.loc j).αΦ i ^ 2 := by ring
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (Quasi.qp_mul c₀ c₀ hy) (sq_nonneg _))
  -- the sum over the matched columns
  have hsml : δc ^ 2 * qp (c₀ + c₀) y * Dm ≤ 1 := by
    have q0 := qp_pos (c + c + c) y
    have h1 : qp (c₀ + c₀) y * Dm ≤ qp (c + c + c) y :=
      (mul_le_qp hy le_rfl (Nat.cast_nonneg _) hS.hDm).trans (qp_mono (by omega) hy)
    have h2 : δc * qp (c + c + c) y ≤ 1 := (mul_le_mul_of_nonneg_right δq q0.le).trans (le_of_eq (one_div_mul_cancel q0.ne'))
    calc δc ^ 2 * qp (c₀ + c₀) y * Dm = δc ^ 2 * (qp (c₀ + c₀) y * Dm) := mul_assoc _ _ _
      _ ≤ δc ^ 2 * qp (c + c + c) y := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = δc * (δc * qp (c + c + c) y) := by ring
      _ ≤ δc := mul_le_of_le_one_right δ0.le h2
      _ ≤ 1 := δ1
  -- the weights of the modes
  have hαw : 1 ≤ qp C y * α₀ ^ 2 := by
    have q0 := qp_pos s y
    have h1 : qp s y * qp s y ≤ qp C y := (Quasi.qp_mul s s hy).trans (qp_mono (by omega) hy)
    have h2 : qp s y * α₀ = 1 := by
      rw [hα₀]
      exact mul_one_div_cancel q0.ne'
    calc (1 : ℝ) = (qp s y * α₀) * (qp s y * α₀) := by rw [h2, mul_one]
      _ = qp s y * qp s y * α₀ ^ 2 := by ring
      _ ≤ qp C y * α₀ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- the budgets
  have hcl : ∀ n : ℕ, (n : ℝ) ≤ qp C y → n ≤ ⌈qp C y⌉₊ := fun n hn => by
    have h1 : (n : ℝ) ≤ (⌈qp C y⌉₊ : ℝ) := hn.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hDC : (Df : ℝ) ≤ qp C y := hDfq.trans (qp_mono (by omega) hy)
  have hfou : ∀ g, fouK 5 (dlt κ (𝔰.dg g)) (3 * Ht) (𝔰.dg g) (gau g).Q0 ≤ qp C₆ y ∧ 2 * cutK 5 (dlt κ (𝔰.dg g)) (𝔰.dg g) ≤ qp C₆ y :=
    fun g => hC₆ y (𝔰.dg g) Ht (gau g).Q0 κ hy (dims g) (hHt.trans (qp_mono (by omega) hy)) ((hQ0 g).trans (qp_mono (by omega) hy)) hκ1
      (hκq.trans (qp_mono (by omega) hy))
  have α1 : α₀ ≤ 1 := by
    rw [hα₀]
    exact (div_le_one (qp_pos _ _)).2 (one_le_qp _ hy)
  have h6C : qp C₆ y ≤ qp C y := qp_mono (by omega) hy
  refine ⟨gau, ex, α₀, Df, δc, qp (c₀ + c₀) y, fun g => ⟨g1 g, g2 g, g3 g, g4 g⟩, δκ, α1, hDC, (qp_pos _ _).le, le_rfl, ?_⟩
  exact
    { w0 := hS.w0
      O := stdI_ok hy hMm r0 r1 r2
      gO := g6
      gδ := fun g => by
        show 8 * (gau g).δ * ((𝔰.dg g : ℕ) : ℝ) ≤ 1
        rw [g4 g]
        exact dlt_one hκ1 _
      gδ4 := fun g => by
        show (gau g).δ ≤ 1 / 4
        rw [g4 g]
        exact (dlt_ok hκ1 _).2.1
      Q0 := fun g => hcl _ ((hQ0 g).trans (qp_mono (by omega) hy))
      fC := fun g => by
        show fouK 5 (gau g).δ (3 * Ht) (𝔰.dg g) (gau g).Q0 ≤ qp C y
        rw [g4 g]
        exact (hfou g).1.trans h6C
      cC := fun g => by
        show 2 * cutK 5 (gau g).δ (𝔰.dg g) ≤ qp C y
        rw [g4 g]
        exact (hfou g).2.trans h6C
      mon := hS.mon
      crd := hS.crd
      nil := fun a h => hnil a h
      exO := fun a h => hexO a h
      φm := fun j i => by
        have h1 : Measurable (𝔰.ato ⟨j, i⟩).eval :=
          (Weyl.eval_continuous (𝔰.ato ⟨j, i⟩) ((hS.cx ⟨j, i⟩).gev.1 0).continuous (hS.cx ⟨j, i⟩).supp).measurable
        rw [← hS.atm ⟨j, i⟩] at h1
        exact h1
      αp := hS.αp
      αW := hW2
      δ0 := δ0.le
      sml := hsml
      α0 := α0
      αs := αs
      αw := hαw
      dim := fun q g => hdq q g
      dgm := fun g => (Nat.le_add_left _ _).trans (hdq ⟨0, 𝔰.i₀ 0⟩ g)
      Λd := hDC
      VD := hcl _ hDC
      cD := by
        refine hcl _ ?_
        rw [Nat.cast_mul]
        exact (mul_le_qp hy hS.hDm (Nat.cast_nonneg _) hDfq).trans (qp_mono (by omega) hy)
      cM := hDMm }

/-- **The block length for the budgets of Section 8.3** is at most a power of `1 + y`. -/
theorem stdI_K (c C : ℕ) (hcC : c ≤ C) : ∃ C' : ℕ, ∀ (y : ℝ), 0 ≤ y → ∀ (Mm : ℝ) (dq I₀ : ℕ) (cr e₀ U₀ κ₀ : ℝ), Rst c y Mm dq I₀ cr e₀ U₀ κ₀ →
    ((stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K : ℝ) ≤ C' * (1 + y) ^ C' := by
  obtain ⟨C', hC'⟩ := K_size (C + 3)
  exact ⟨C', fun y hy Mm dq I₀ cr e₀ U₀ κ₀ hR => hC' _ y (stdI_ok hy hR.M1 hR.cr0 hR.e0 hR.κ0) hy (stdI_bd hcC hy hR)⟩

end

end TrilinearHilbert.Manuscript.Core

/-!
# The input of the mode construction for one attempt

Section 8.1 works with groups which have a centre: the tag of the primary winner.  In the data of Section 6 the winner is an index in the list of
vertices of a path, so its tag depends on the branch.  Here a group is refined by the tag of its winner, and its masks are kept only on the
cells whose path shows this tag.

* `Atom.damp`, `damp_cx`, `damp_eval` — a factor of modulus at most one is absorbed into the amplitude of an atom;
* `Cz` — the winner index points at a given tag; `gat` — a mask restricted to the cells with an inherited property; `gat_fam`;
* **`bm_close`** — every vertex in the ball mask of a group is `Close` to the primary centre, at the height given by Lemma 6.2;
* `Gz` — the refined groups, a finite type; `CrtZ` — their certificates; **`gz_sepd`** — the hypotheses of Lemma 6.5 for them;
* `lab_atom` — the function of every permanent label is an atom of its tag;
* `mtG` — the matched masks (the largest pad); `srcG` — the input `Src`; **`srcG_ok`** — its conditions `Src.Ok`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS gi gi_half gs wd wd_length Fam)
open Mask (GroupData InMask g_nonneg)
open Catalog (Dat Lab Fil Tg)
open LocalFit (ColB ca cr cr_pos)
open TagGraph (TagT Basic dist_axioms endpoints_of_dist)
open TagPath (Tag Close pathH)
open Cramer (BH)
open Chart (Atom Cx Gev Supp termU facC)
open Separate (IsRes Src OfTag Btag ntag ntag_of)
open Side (Sepd)
open Sec6 (sfx sfx_len sfx_self sfx_suffix pw pw_len pw_sfx BCol Ky Vy Vx TreeP kd tg0)
open Quasi (qp)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Damped atoms -/

/-- The atom with the amplitude multiplied by `e`. -/
def damp {ι : Type*} [Fintype ι] (e : ℂ) (A : Atom ι) : Atom ι := { A with χ := fun x => e * A.χ x }

theorem damp_cx {ι : Type*} [Fintype ι] {g H : ℕ} {e : ℂ} (he : ‖e‖ ≤ 1) {A : Atom ι} (h : Cx g H A) : Cx g H (damp e A) where
  base := h.base
  dim := h.dim
  height := h.height
  supp := fun x hx => h.supp x fun h0 => hx (by
    show e * A.χ x = 0
    rw [h0, mul_zero])
  gev := by
    refine ⟨fun n => contDiff_const.mul (h.gev.1 n), fun k x => ?_⟩
    have h1 : iteratedFDeriv ℝ k (fun x => e • A.χ x) x = e • iteratedFDeriv ℝ k A.χ x :=
      iteratedFDeriv_const_smul_apply' (h.gev.1 k).contDiffAt
    have h2 : (damp e A).χ = fun x => e • A.χ x := rfl
    rw [h2, h1, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (h.gev.2 k x)
  unit := h.unit

theorem damp_eval {ι : Type*} [Fintype ι] (e : ℂ) (A : Atom ι) (y : ℝ) : (damp e A).eval y = e * A.eval y := by
  have h1 : ∀ n, termU (damp e A).χ A.C (A.hv y) n = e * termU A.χ A.C (A.hv y) n := fun n => mul_assoc _ _ _
  show A.c * Chart.ep (A.lam * y ^ 2 + A.β * y) * ∑' n, termU (damp e A).χ A.C (A.hv y) n =
    e * (A.c * Chart.ep (A.lam * y ^ 2 + A.β * y) * ∑' n, termU A.χ A.C (A.hv y) n)
  rw [tsum_congr h1, tsum_mul_left]
  ring

theorem damp_tag {ι : Type} [Fintype ι] {i : Fin 4} {v : Tag ι} (e : ℂ) {A : Atom ι} (h : OfTag i v A) : OfTag i v (damp e A) :=
  ⟨h.θ, h.C, h.lam⟩

/-! ### Inherited properties of words -/

section Inherit

variable {C : List Bool → Prop} (hC : ∀ b u, C u → C (b :: u))

include hC in
theorem along_suffix {t u : List Bool} (h : t <:+ u) (ht : C t) : C u := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact ht
  | cons b s ih => exact hC b _ ih

include hC in
theorem prop_sfx (N h : ℕ) (m : ℤ) (h1 : C (sfx (wd h (m / 2)) N)) : C (sfx (wd (h + 1) m) N) := by
  obtain ⟨b, hb⟩ : ∃ b, wd (h + 1) m = b :: wd h (m / 2) := ⟨_, rfl⟩
  have hl : (wd h (m / 2)).length = h := wd_length _ _
  rw [hb]
  by_cases hN : h + 1 ≤ N
  · have e1 : sfx (wd h (m / 2)) N = wd h (m / 2) := sfx_self _ (by rw [hl]; omega)
    have e2 : sfx (b :: wd h (m / 2)) N = b :: wd h (m / 2) := sfx_self _ (by rw [List.length_cons, hl]; exact hN)
    rw [e1] at h1
    rw [e2]
    exact hC b _ h1
  · have e1 : sfx (b :: wd h (m / 2)) N = sfx (wd h (m / 2)) N := by
      unfold sfx
      rw [List.length_cons, hl]
      have e2 : h + 1 - N = (h - N) + 1 := by omega
      rw [e2]
      rfl
    rw [e1]
    exact h1

include hC in
/-- An inherited property at a cell holds at the end of the paths through the cell. -/
theorem prop_end {a r : ℝ} (hr : 0 < r) (N h : ℕ) {x : ℝ} (hx : x ∈ Ro a r) (h1 : C (sfx (wd h (gi a r h x)) N)) : C (pw a r N x) := by
  have h1' : C (sfx (pw a r h x) N) := h1
  rcases le_total h N with hN | hN
  · have s1 : sfx (pw a r h x) N = pw a r h x := sfx_self _ ((pw_len a r h x).le.trans hN)
    rw [s1, ← pw_sfx hr hx hN] at h1'
    exact along_suffix hC (sfx_suffix _ _) h1'
  · rwa [pw_sfx hr hx hN] at h1'

/-- **A mask restricted to the cells with the property `C`.** -/
def gat {d : ℕ} (C : List Bool → Prop) (N : ℕ) (M : ℕ → ℤ → Finset (Fin d)) (h : ℕ) (m : ℤ) : Finset (Fin d) :=
  if C (sfx (wd h m) N) then M h m else ∅

theorem mem_gat {d : ℕ} {C : List Bool → Prop} {N : ℕ} {M : ℕ → ℤ → Finset (Fin d)} {h : ℕ} {m : ℤ} {i : Fin d} :
    i ∈ gat C N M h m ↔ C (sfx (wd h m) N) ∧ i ∈ M h m := by
  unfold gat
  by_cases h1 : C (sfx (wd h m) N)
  · rw [if_pos h1]
    exact ⟨fun h2 => ⟨h1, h2⟩, fun h2 => h2.2⟩
  · rw [if_neg h1]
    exact ⟨fun h2 => absurd h2 (notMem_empty i), fun h2 => absurd h2.1 h1⟩

include hC in
theorem gat_inh {d : ℕ} (N : ℕ) {M : ℕ → ℤ → Finset (Fin d)} (hM : ∀ h m, M h (m / 2) ⊆ M (h + 1) m) (h : ℕ) (m : ℤ) :
    gat C N M h (m / 2) ⊆ gat C N M (h + 1) m := fun _ hi =>
  mem_gat.2 ⟨prop_sfx hC N h m (mem_gat.1 hi).1, hM h m (mem_gat.1 hi).2⟩

include hC in
theorem gat_fam {d : ℕ} {l w D : ℝ} {M : ℕ → ℤ → Finset (Fin d)} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
    (F : Fam l w D M birth φ α) (N : ℕ) : Fam l w D (gat C N M) birth φ α where
  bm := F.bm
  sm := F.sm
  low := F.low
  born := fun h m i hi x hx hm => F.born h m i (mem_gat.1 hi).2 x hx hm
  inh := gat_inh hC N F.inh
  path := F.path
  col := F.col

end Inherit

/-! ### The primary centre -/

section Centre

variable {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}

/-- **The index `z` points at the vertex `v`** in the list of the word `u`. -/
def Cz (T : TreeP) (z : ℕ) (v : TagT) (u : List Bool) : Prop := 1 ≤ z ∧ z ≤ (T.vl u).length ∧ (T.vl u).getD (z - 1) tg0 = v

theorem cz_step (z : ℕ) (v : TagT) (c : Bool) (u : List Bool) (h : Cz T z v u) : Cz T z v (c :: u) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨t, ht⟩ := T.pre c u
  have h4 : z - 1 < (T.vl u).length := by omega
  refine ⟨h1, h2.trans (T.pre c u).length_le, ?_⟩
  rw [← ht, List.getD_append _ _ _ _ h4]
  exact h3

theorem cz_uniq {z : ℕ} {v v' : TagT} {u : List Bool} (h : Cz T z v u) (h' : Cz T z v' u) : v = v' := h.2.2.symm.trans h'.2.2

theorem cz_mem {z : ℕ} {v : TagT} {u : List Bool} (h : Cz T z v u) : v ∈ T.vl u := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : z - 1 < (T.vl u).length := by omega
  rw [← h3, List.getD_eq_getElem _ _ h4]
  exact List.getElem_mem h4

/-- The length of the paths from the vertices of a mask to its primary centre. -/
def Lw (d Hm : ℕ) : ℕ := (d + 1) * (d ^ 10 * (100 * (Hm + 1)) * (Hm + 1)) + Hm

/-- **The vertices of a ball mask are close to the primary centre** (Lemma 6.2), at the scale of the cell and at all smaller scales. -/
theorem bm_close {u : List Bool} {Γ : ℕ × GroupData} {R : ℝ} (hR : R ≤ T.Hm) {v q : TagT} (hq : q ∈ T.Bm x y u Γ R) (hv : Cz T Γ.2.z v u)
    (hbas : Basic T.dmax T.Hed q) (hH : 1 ≤ T.Hed) (hK : Lw T.d T.Hm ≤ T.Kd) {n : ℕ} (hn : u.length ≤ n) :
    Close (T.len (T.s₀ + n)) q.2 v.2 (pathH (Lw T.d T.Hm) ((Lw T.d T.Hm + 2) * T.dmax) T.Hed) := by
  obtain ⟨h1, _, s0, _, v0, hc, h2, _⟩ := hq
  have g0 : (0 : ℝ) ≤ Γ.2.col.g := by exact_mod_cast g_nonneg hc
  have hz : (T.Q x y u).tag Γ.2.z = v := hv.2.2
  rw [T.tag_idx (x := x) (y := y) h1, hz] at h2
  have hD : (((T.Q x y u).D Γ.2.col.round Γ.2.z : ℕ) : ℝ) ≤ T.d := Nat.cast_le.2 ((T.Q x y u).D_le _ _)
  obtain ⟨β, hβ⟩ : ∃ β, β = (T.Q x y u).b1 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact Mask.b1_pos.le
  have hβe : β = (T.d : ℝ) ^ 10 * (100 * ((T.Hm : ℝ) + 1)) * ((T.Hm : ℝ) + 1) := hβ
  rw [← hβ] at h2
  have m1 : 0 ≤ (Γ.2.col.g : ℝ) * β := mul_nonneg g0 hβ0
  have m2 : β * (((T.Q x y u).D Γ.2.col.round Γ.2.z : ℕ) : ℝ) ≤ β * T.d := mul_le_mul_of_nonneg_left hD hβ0
  have h3 : (T.Q x y u).d (T.s₀ + u.length) v q ≤ β * T.d + β + R := by
    have e : ((Γ.2.col.g : ℝ) - 1) * β = (Γ.2.col.g : ℝ) * β - β := by ring
    rw [e] at h2
    linarith
  have h4 : TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + u.length) v q ≤ β * T.d + β + R := h3
  have ax := dist_axioms T.len T.hlen T.dmax T.Hed T.Kd
  have hle : T.s₀ + (u.length : ℤ) ≤ T.s₀ + (n : ℤ) := by omega
  have h5 : TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + n) q v ≤ ((Lw T.d T.Hm : ℕ) : ℝ) := by
    rw [ax.2.2.1]
    refine ((ax.2.2.2.2 _ _ v q hle).trans h4).trans ?_
    have e : ((Lw T.d T.Hm : ℕ) : ℝ) = β * T.d + β + T.Hm := by
      rw [hβe]
      unfold Lw
      push_cast
      ring
    rw [e]
    linarith
  exact endpoints_of_dist T.len hH hK (T.s₀ + n) hbas h5

end Centre

/-! ### Refined groups -/

section Refined

variable {g H : ℕ} {Z : ℝ} {B : BCol g H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky g H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- The vertices which occur up to the depth `N`. -/
def vts (T : TreeP) (N : ℕ) : Finset TagT := (wrds N).biUnion fun u => (T.vl u).toFinset

/-- **The refined groups**: a group of the colour `c` and the tag of its primary centre. -/
abbrev Gz (T : TreeP) (H N b' c : ℕ) : Type := Gc b' c × {v : Vy (3 * H) // v.1 ∈ vts T N}

instance ctFin (T : TreeP) (H N : ℕ) : Fintype {v : Vy (3 * H) // v.1 ∈ vts T N} :=
  Fintype.ofInjective (fun v => (⟨v.1.1, v.2⟩ : {q // q ∈ vts T N})) fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun q : {q // q ∈ vts T N} => q.1) h))

/-- The property of the cells of a refined group. -/
abbrev Czg {T : TreeP} {H N b' c : ℕ} (G : Gz T H N b' c) : List Bool → Prop := Cz T G.1.1.2.z G.2.1.1

/-- **A certificate for a refined group**: an active cell below, at which the group is current and has the given centre. -/
def CrtZ {κ 𝒱 : Type*} (S : Dat κ 𝒱 (ℕ × GroupData)) {T : TreeP} {H N b' c : ℕ} (G : Gz T H N b' c) (h : ℕ) (m : ℤ) : Prop :=
  ∃ t ∈ S.Act, h ≤ t.length ∧ sfx t h = wd h m ∧ G.1.1 ∈ S.gr t ∧ Czg G t

theorem crtZ_crt {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ} {G : Gz T H N b' c} {h : ℕ} {m : ℤ}
    (hc : CrtZ S G h m) : Crt S G.1.1 h m := by
  obtain ⟨t, h1, h2, h3, h4, _⟩ := hc
  exact ⟨t, h1, h2, h3, h4⟩

theorem crtZ_up {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ} {G : Gz T H N b' c} {h : ℕ} {m : ℤ}
    (hc : CrtZ S G (h + 1) m) : CrtZ S G h (m / 2) := by
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := hc
  refine ⟨t, h1, (Nat.le_succ h).trans h2, ?_, h4, h5⟩
  obtain ⟨c', hb⟩ : ∃ c', wd (h + 1) m = c' :: wd h (m / 2) := ⟨_, rfl⟩
  have hl : (wd h (m / 2)).length = h := wd_length _ _
  have h6 := sfx_cons c' (wd h (m / 2))
  rw [hl, ← hb, ← h3, Sec6.sfx_sfx t (by omega : h ≤ h + 1)] at h6
  exact h6

/-- **The hypotheses of Lemma 6.5 pass from the groups to the refined groups.** -/
theorem gz_sepd {d N b' c : ℕ} (hr : 0 < r) {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} {bm : Gc b' c → ℕ → ℤ → Finset (Fin d)}
    {S : Dat (Ky g H Z) (Vy (3 * H)) (ℕ × GroupData)} {Sep : ℕ → Fin d → Fin d → Prop} {B₀ W₀ τ M₀ : ℝ}
    (h : Sepd a r birth φ α bm (fun Γ => Crt S Γ.1) Sep B₀ W₀ τ M₀) :
    Sepd (𝒢 := Gz T H N b' c) a r birth φ α (fun G => gat (Czg G) N (bm G.1)) (fun G => CrtZ S G) Sep B₀ W₀ τ M₀ where
  col := h.col
  inh := fun G => gat_inh (cz_step _ _) N (h.inh G.1)
  born := fun G k m i hi x' hx hm => h.born G.1 k m i (mem_gat.1 hi).2 x' hx hm
  cert := fun G k m => crtZ_up
  wpos := h.wpos
  wt := h.wt
  tpos := h.tpos
  small := h.small
  irr := h.irr
  mism := h.mism
  sep := by
    intro G G' hne i j k m k' m' u1 hi u2 hj hx
    obtain ⟨c1, hi⟩ := mem_gat.1 hi
    obtain ⟨c2, hj⟩ := mem_gat.1 hj
    by_cases e : G.1 = G'.1
    · -- the same group with two centres on one path
      exfalso
      obtain ⟨x', hx, rfl, rfl⟩ := hx
      have p1 : Cz T G.1.1.2.z G.2.1.1 (pw a r N x') := prop_end (cz_step _ _) hr N k hx c1
      have p2 : Cz T G'.1.1.2.z G'.2.1.1 (pw a r N x') := prop_end (cz_step _ _) hr N k' hx c2
      rw [← e] at p2
      exact hne (Prod.ext e (Subtype.ext (Subtype.ext (cz_uniq p1 p2))))
    · exact h.sep G.1 G'.1 e i j k m k' m' (crtZ_crt u1) hi (crtZ_crt u2) hj hx
  cnt := by
    intro y' hy
    refine le_trans (Nat.cast_le.2 ?_) (h.cnt y' hy)
    refine card_le_card_of_injOn (fun p => (p.1.1, p.2)) ?_ ?_
    · intro p hp
      obtain ⟨k, u1, hi⟩ := (mem_filter.1 (mem_coe.1 hp)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, k, crtZ_crt u1, (mem_gat.1 hi).2⟩)
    · intro p hp p' hp' e
      obtain ⟨k, _, hi⟩ := (mem_filter.1 (mem_coe.1 hp)).2
      obtain ⟨k', _, hi'⟩ := (mem_filter.1 (mem_coe.1 hp')).2
      have e1 : p.1.1 = p'.1.1 := (Prod.ext_iff.1 e).1
      have e2 : p.2 = p'.2 := (Prod.ext_iff.1 e).2
      have p1 : Cz T p.1.1.1.2.z p.1.2.1.1 (pw a r N y') := prop_end (cz_step _ _) hr N k hy (mem_gat.1 hi).1
      have p2 : Cz T p'.1.1.1.2.z p'.1.2.1.1 (pw a r N y') := prop_end (cz_step _ _) hr N k' hy (mem_gat.1 hi').1
      rw [← e1] at p2
      exact Prod.ext (Prod.ext e1 (Subtype.ext (Subtype.ext (cz_uniq p1 p2)))) e2

end Refined

/-! ### The labels as atoms -/

section Atoms

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- **Every permanent column is an atom of its tag.** -/
theorem lab_atom (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) {Ht : ℕ} (hF : ∀ v : Vy (3 * H), facC v.1.1 (3 * H) 2 ≤ Ht) (N : ℕ)
    (i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) : ∃ A : Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1), Cx 5 Ht A ∧
      OfTag (lsl (gn (BCol.dat B T x y a r W z Act P) cat N i)) (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.2 A ∧ (fun y' => fG (BCol.dat B T x y a r W z Act P) cat N y' i) = A.eval := by
  obtain ⟨e, F, k1, k2, k3⟩ := lab_src (x := x) (y := y) (a := a) (r := r) (W := W) (z := z) (Act := Act) (P := P) (T := T) (B := B) hR N i
  obtain ⟨e', A, q1, q2, q3, q4⟩ := Catalog.src_atom le_rfl (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).2 (hF _) k2
  have h1 : ‖e * e'‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ k1 (norm_nonneg _) q1
  refine ⟨damp (e * e') A, damp_cx h1 q2, damp_tag _ q3, funext fun y' => ?_⟩
  have q5 : F y' = e' * A.eval y' := congrFun q4 y'
  show fG (BCol.dat B T x y a r W z Act P) cat N y' i = (damp (e * e') A).eval y'
  rw [damp_eval, k3, q5, mul_assoc]

/-! ### The input `Src` -/

/-- **The localized outputs of one role** with the permanent columns; `ps` are the lists of pads, `jl` the split number of the ball mask, and
`mk`, `u`, `F` the masks, the word and the argument of the history. -/
def locG (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (N b' c : ℕ) (i : Fin 4) (jl : ℕ) {nA : ℕ} (θ : Fin nA → ℂ) (ps : Fin nA → List ℕ)
    (mk : Fin nA → ℕ → ℕ → ℤ → Finset (Fin (gd (BCol.dat B T x y a r W z Act P) cat N))) (u : Fin nA → List (ℕ × Bool)) (F : LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r) :
    Core.LocIn a r (Gz T H N b' c) where
  d := gd (BCol.dat B T x y a r W z Act P) cat N
  birthΦ := bG (BCol.dat B T x y a r W z Act P) cat N
  φΦ := fG (BCol.dat B T x y a r W z Act P) cat N
  αΦ := wG (BCol.dat B T x y a r W z Act P) cat N
  hΦ := hG Gr N
  nA := nA
  θ := θ
  bm := fun α G => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 jl) (pad (ps α) 0))
  mkf := mk
  u := u
  F := F
  Use := fun G => CrtZ (BCol.dat B T x y a r W z Act P) G

variable (B x y a r W z Act P cat) in
/-- **The matched masks**: the ball masks of the largest pad. -/
def mtG (N b' c : ℕ) (i : Fin 4) (jl : ℕ) (G : Gz T H N b' c) : ℕ → ℤ → Finset (Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) :=
  gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 jl) (P - 1))

theorem mtG_inh (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (N b' c : ℕ) (i : Fin 4) (jl : ℕ) (G : Gz T H N b' c) (h : ℕ) (m : ℤ) :
    mtG B x y a r W z Act P cat N b' c i jl G h (m / 2) ⊆ mtG B x y a r W z Act P cat N b' c i jl G (h + 1) m :=
  gat_inh (cz_step _ _) N (msk_inh Gr N i _ _) h m

/-- The matched masks contain the ball masks of all pads. -/
theorem pad_mtG (N b' c : ℕ) (i : Fin 4) (jl : ℕ) (G : Gz T H N b' c) {p : ℕ} (hp : p < P) (h : ℕ) (m : ℤ) :
    gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 jl) p) h m ⊆ mtG B x y a r W z Act P cat N b' c i jl G h m := by
  intro k hk
  obtain ⟨h1, h2⟩ := mem_gat.1 hk
  refine mem_gat.2 ⟨h1, ?_⟩
  obtain ⟨_, h3, h4⟩ := mem_filter.1 h2
  refine mem_filter.2 ⟨mem_univ k, h3, ?_⟩
  have hpP : (p : ℝ) ≤ ((P - 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
  -- a larger pad gives a larger ball
  have key : ∀ q : TagT, q ∈ T.Bm x y (sfx (wd h m) N) G.1.1 (20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * jl * P + p + 1) →
      q ∈ T.Bm x y (sfx (wd h m) N) G.1.1 (20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * jl * P + ((P - 1 : ℕ) : ℝ) + 1) := by
    rintro q ⟨q1, q2, s0, hs, v0, hc, k1, k2, k3⟩
    refine ⟨q1, q2, s0, hs, v0, hc, by linarith, by linarith, k3.trans ?_⟩
    refine mul_le_mul_of_nonneg_left (by linarith) ?_
    unfold Mask.PathData.R Mask.PathData.b2
    positivity
  rcases hg : gn (BCol.dat B T x y a r W z Act P) cat N k with k' | q
  · rw [hg] at h4
    exact ⟨h4.1, key (Sec6.kt k') h4.2⟩
  · rw [hg] at h4
    exact ⟨h4.1, h4.2.1, key q.2.vtx.1 h4.2.2⟩

/-- The tag of a column used in the role `j`: its own tag in its own slot. -/
def tvG (N : ℕ) (j : Fin 4) (i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) (A : Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1)) : Tag (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1) :=
  if lsl (gn (BCol.dat B T x y a r W z Act P) cat N i) = j then (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.2 else ntag j A

/-- **The input of the mode construction for one leaf of one attempt.**  `at₁` are the atoms of `lab_atom`, `ρ` the positions of the gauges. -/
def srcG {N b' c : ℕ} (lc : Fin 4 → Core.LocIn a r (Gz T H N b' c)) (hd : ∀ j, (lc j).d = gd (BCol.dat B T x y a r W z Act P) cat N) (i₀ : Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) (jl : Fin 4 → ℕ)
    (at₁ : ∀ i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N), Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1)) (ρ : ∀ G : Gz T H N b' c, Fin 4 → Fin G.2.1.1.1 → ℝ) :
    Core.Src a r (Gz T H N b' c) where
  loc := lc
  i₀ := fun j => Fin.cast (hd j).symm i₀
  dg := fun G => G.2.1.1.1
  z := fun G => G.2.1.1.2
  ρ := ρ
  pd := fun q => (lvx (gn (BCol.dat B T x y a r W z Act P) cat N (Fin.cast (hd q.1) q.2))).1.1
  tv := fun q => tvG N q.1 (Fin.cast (hd q.1) q.2) (at₁ (Fin.cast (hd q.1) q.2))
  ato := fun q => at₁ (Fin.cast (hd q.1) q.2)
  mt := fun j G h m => (mtG B x y a r W z Act P cat N b' c j (jl j) G h m).map (finCongr (hd j).symm).toEmbedding
  N := N

/-- **The conditions `Src.Ok`.**  The heights: `Ht` bounds the complexity of the columns, the height of Lemma 6.2 for the paths to the centres, and
the heights of the tags; the budgets are quasi-polynomial in `y₀`. -/
theorem srcG_ok (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' c : ℕ} {lc : Fin 4 → Core.LocIn a r (Gz T H N b' c)} {hd : ∀ j, (lc j).d = gd (BCol.dat B T x y a r W z Act P) cat N}
    (hφ : ∀ j i x', (lc j).φΦ x' i = fG (BCol.dat B T x y a r W z Act P) cat N x' (Fin.cast (hd j) i)) (hα : ∀ j i, (lc j).αΦ i = wG (BCol.dat B T x y a r W z Act P) cat N (Fin.cast (hd j) i))
    (i₀ : Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) {jl : Fin 4 → ℕ} (hjl : ∀ j, jl j ≤ 3) {at₁ : ∀ i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N), Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1)}
    {Ht : ℕ} (hat : ∀ i, Cx 5 Ht (at₁ i) ∧ OfTag (lsl (gn (BCol.dat B T x y a r W z Act P) cat N i)) (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.2 (at₁ i) ∧
      (fun y' => fG (BCol.dat B T x y a r W z Act P) cat N y' i) = (at₁ i).eval) {ρ : ∀ G : Gz T H N b' c, Fin 4 → Fin G.2.1.1.1 → ℝ}
    (hρ : ∀ G j i, 0 ≤ ρ G j i ∧ ρ G j i ≤ 1)
    -- the tree
    (hlen : ∀ n : ℕ, T.len (T.s₀ + n) = gs r n) (hP : 0 < P) (htop : 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 31 * P ≤ T.Hm)
    (hdm : ∀ v : Vy (3 * H), v.1.1 ≤ T.dmax) (hHed : 3 * H ≤ T.Hed) (hH : 1 ≤ T.Hed) (hK : Lw T.d T.Hm ≤ T.Kd)
    -- the heights
    (hH1 : pathH (Lw T.d T.Hm) ((Lw T.d T.Hm + 2) * T.dmax) T.Hed ≤ Ht) (hH2 : 3 * H ≤ Ht) (hH3 : 1 ≤ Ht)
    -- the budgets
    {Dp : ℕ} (hDp : ∀ u, ((BCol.dat B T x y a r W z Act P).I u).card + (cat u).length ≤ Dp) {c₀ : ℕ} {y₀ : ℝ} (hy : 0 ≤ y₀)
    (b1 : ((T.dmax + T.dmax : ℕ) : ℝ) ≤ Core.pol c₀ y₀) (b2 : (Ht : ℝ) ≤ qp c₀ y₀) (b3 : (Dp : ℝ) ≤ qp c₀ y₀) (b4 : max Z 1 ≤ qp c₀ y₀) :
    (srcG lc hd i₀ jl at₁ ρ).Ok c₀ y₀ Ht Dp where
  w0 := Gr.hr
  y0 := hy
  atm := fun q => (funext fun x' => hφ q.1 q.2 x').trans (hat _).2.2
  cx := fun q => (hat _).1
  tag := by
    rintro ⟨j, i⟩
    show OfTag j (tvG N j (Fin.cast (hd j) i) (at₁ (Fin.cast (hd j) i))) (at₁ (Fin.cast (hd j) i))
    unfold tvG
    by_cases h : lsl (gn (BCol.dat B T x y a r W z Act P) cat N (Fin.cast (hd j) i)) = j
    · rw [if_pos h]
      have h1 := (hat (Fin.cast (hd j) i)).2.1
      rwa [h] at h1
    · rw [if_neg h]
      exact ntag_of j _
  αp := by
    intro j i
    have h1 : (1 : ℝ) ≤ max Z 1 := le_max_right _ _
    have h0 : (0 : ℝ) < max Z 1 := lt_of_lt_of_le one_pos h1
    have h2 : 1 / max Z 1 ≤ wG (BCol.dat B T x y a r W z Act P) cat N (Fin.cast (hd j) i) := nw_ge Gr ((div_le_one h0).2 h1) (fun k => dat_eps le_rfl k) _
    show 0 < (lc j).αΦ i
    exact lt_of_lt_of_le (lt_of_lt_of_le (div_pos one_pos h0) h2) (le_of_eq (hα j i).symm)
  αi := by
    intro j i
    have h1 : (1 : ℝ) ≤ max Z 1 := le_max_right _ _
    have h0 : (0 : ℝ) < max Z 1 := lt_of_lt_of_le one_pos h1
    have h2 : 1 / max Z 1 ≤ wG (BCol.dat B T x y a r W z Act P) cat N (Fin.cast (hd j) i) := nw_ge Gr ((div_le_one h0).2 h1) (fun k => dat_eps le_rfl k) _
    show 1 / (lc j).αΦ i ≤ qp c₀ y₀
    refine le_trans (le_of_eq (congrArg (fun t => 1 / t) (hα j i))) ?_
    refine le_trans ?_ b4
    have h3 := one_div_le_one_div_of_le (div_pos one_pos h0) h2
    rwa [one_div_one_div] at h3
  zC := fun G i i' => (G.2.1.2.height i i').mono hH2
  ρ01 := hρ
  mon := by
    intro j G x' s t hst
    have hr : 0 < r := Gr.hr
    show (mtG B x y a r W z Act P cat N b' c j (jl j) G s (gi a r s x')).map (finCongr (hd j).symm).toEmbedding ⊆
      (mtG B x y a r W z Act P cat N b' c j (jl j) G t (gi a r t x')).map (finCongr (hd j).symm).toEmbedding
    refine map_subset_map.2 ?_
    induction t, hst using Nat.le_induction with
    | base => exact Subset.refl _
    | succ t _ ih =>
      have h1 := mtG_inh Gr N b' c j (jl j) G t (gi a r (t + 1) x')
      rw [← gi_half hr t x'] at h1
      exact ih.trans h1
  crd := by
    intro j G x' hx s
    show ((mtG B x y a r W z Act P cat N b' c j (jl j) G s (gi a r s x')).map _).card ≤ Dp
    refine le_trans (le_of_eq (card_map _)) (le_trans (card_le_card fun i hi => ?_) (born_card Gr N hDp (x := x')))
    exact mem_filter.2 ⟨mem_univ i, msk_born Gr N j _ _ s _ i (mem_gat.1 hi).2 x' hx rfl⟩
  clo := by
    intro j G n m k hk
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
    show Close (gs r n) (tvG N j (Fin.cast (hd j) (Fin.cast (hd j).symm i)) (at₁ (Fin.cast (hd j) (Fin.cast (hd j).symm i)))) G.2.1.1.2 Ht
    have e : Fin.cast (hd j) (Fin.cast (hd j).symm i) = i := rfl
    rw [e]
    obtain ⟨h1, h2⟩ := mem_gat.1 hi
    obtain ⟨_, _, h3⟩ := mem_filter.1 h2
    -- the slot and the ball
    have hlab : lsl (gn (BCol.dat B T x y a r W z Act P) cat N i) = j ∧ (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1 ∈ T.Bm x y (sfx (wd n m) N) G.1.1
        (20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * jl j * P + ((P - 1 : ℕ) : ℝ) + 1) := by
      rcases hg : gn (BCol.dat B T x y a r W z Act P) cat N i with k' | q
      · rw [hg] at h3
        exact ⟨h3.1, h3.2⟩
      · rw [hg] at h3
        exact ⟨h3.1, h3.2.2⟩
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have hpP : ((P - 1 : ℕ) : ℝ) + 1 = P := by
      rw [← Nat.cast_add_one]
      exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.sub_add_cancel hP)
    have hj3 : ((jl j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hjl j
    have m3 : 10 * ((jl j : ℕ) : ℝ) * P ≤ 30 * P := mul_le_mul_of_nonneg_right (by linarith) hP0
    have hRad : 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * jl j * P + ((P - 1 : ℕ) : ℝ) + 1 ≤ T.Hm := by linarith
    -- the vertex is basic
    have hbas : Basic T.dmax T.Hed (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1 := ⟨hdm _, fun i₁ i₂ =>
      (TagPath.BH_abs ((lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).2.height i₁ i₂)).trans (Nat.cast_le.2 hHed)⟩
    have hln : (sfx (wd n m) N).length ≤ n := by
      rw [sfx_len, wd_length]
      exact min_le_right _ _
    have h4 := bm_close (x := x) (y := y) hRad hlab.2 h1 hbas hH hK hln
    rw [hlen] at h4
    unfold tvG
    rw [if_pos hlab.1]
    exact Separate.split_mono hH1 h4
  dim := by
    intro q G
    refine le_trans (Nat.cast_le.2 (Nat.add_le_add ?_ ?_)) b1
    · exact hdm _
    · exact hdm _
  ht1 := hH3
  ht := b2
  hDm := b3

end Atoms

end

end TrilinearHilbert.Manuscript.Sec7
