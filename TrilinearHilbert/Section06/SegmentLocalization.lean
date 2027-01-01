/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section06.Lemma6_1
import TrilinearHilbert.Section06.Lemma6_3
import TrilinearHilbert.Section06.Lemma6_5
import TrilinearHilbert.Section06.Lemma6_6
import TrilinearHilbert.Section06.Proposition6_8

/-!
# Section 6 on one segment

## Contents

1. Base columns as vertices of the tag graph
2. Section 6.2 on a tree of cells: the geometry at every retained cell
3. Section 6 on one segment: the base columns as data of Proposition 6.8
4. Proposition 6.8 on one segment
-/

/-!
# Base columns as vertices of the tag graph

The base columns of Section 5 are atoms with an arbitrary finite index type.  Section 6 works with curvature tags on `Fin m`.

* `Atom.re`, `re_eval`, `Cx.re` — reindexing changes neither the function nor the complexity;
* `ntag`, `ntag_of`, `ntag_btag` — the normalized tag of an atom in a slot, and its height;
* **`nice_dec`** — a nonzero base column is a multiple of a pure column with a normalized tag of bounded height.
-/

namespace TrilinearHilbert.Manuscript.Separate

open Finset
open Chart
open TagPath (Tag)
open TagGraph (TagT)
open scoped Classical

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Reindexing** an atom. -/
def re (a : Atom ι) (e : κ ≃ ι) : Atom κ where
  lam := a.lam
  β := a.β
  θ i := a.θ (e i)
  C := fun i j => a.C (e i) (e j)
  χ x := a.χ fun i => x (e.symm i)
  c := a.c

theorem re_term (a : Atom ι) (e : κ ≃ ι) (y : ℝ) (n : κ → ℤ) :
    termU (re a e).χ (re a e).C ((re a e).hv y) n = termU a.χ a.C (a.hv y) fun i => n (e.symm i) := by
  have h1 : (fun i => ((re a e).hv y - lat n) (e.symm i)) = a.hv y - lat fun i => n (e.symm i) := by
    funext i
    show a.θ (e (e.symm i)) * y - (n (e.symm i) : ℝ) = a.θ i * y - (n (e.symm i) : ℝ)
    rw [e.apply_symm_apply]
  have h2 : qf (re a e).C ((re a e).hv y) ((re a e).hv y - lat n) = qf a.C (a.hv y) (a.hv y - lat fun i => n (e.symm i)) := by
    have k1 := e.sum_comp fun i => ∑ j, a.hv y i * ((a.C i j : ℝ) * (a.hv y - lat fun i => n (e.symm i)) j)
    unfold qf
    rw [← k1]
    refine sum_congr rfl fun i _ => ?_
    have k2 := e.sum_comp fun j => a.hv y (e i) * ((a.C (e i) j : ℝ) * (a.hv y - lat fun i => n (e.symm i)) j)
    rw [← k2]
    refine sum_congr rfl fun j _ => ?_
    show a.θ (e i) * y * ((a.C (e i) (e j) : ℝ) * (a.θ (e j) * y - (n j : ℝ))) =
      a.θ (e i) * y * ((a.C (e i) (e j) : ℝ) * (a.θ (e j) * y - (n (e.symm (e j)) : ℝ)))
    rw [e.symm_apply_apply]
  show a.χ (fun i => ((re a e).hv y - lat n) (e.symm i)) * ep (qf (re a e).C ((re a e).hv y) ((re a e).hv y - lat n)) =
    a.χ (a.hv y - lat fun i => n (e.symm i)) * ep (qf a.C (a.hv y) (a.hv y - lat fun i => n (e.symm i)))
  rw [h1, h2]

/-- The function is unchanged. -/
theorem re_eval (a : Atom ι) (e : κ ≃ ι) : (re a e).eval = a.eval := by
  funext y
  have h : ∑' n, termU (re a e).χ (re a e).C ((re a e).hv y) n = ∑' n, termU a.χ a.C (a.hv y) n := by
    rw [← (e.arrowCongr (Equiv.refl ℤ)).tsum_eq fun m => termU a.χ a.C (a.hv y) m]
    exact tsum_congr fun n => re_term a e y n
  show a.c * ep (a.lam * y ^ 2 + a.β * y) * ∑' n, termU (re a e).χ (re a e).C ((re a e).hv y) n =
    a.c * ep (a.lam * y ^ 2 + a.β * y) * ∑' n, termU a.χ a.C (a.hv y) n
  rw [h]

/-- The complexity is unchanged. -/
theorem re_cx {g H : ℕ} (hg : 1 ≤ g) {a : Atom ι} (h : Cx g H a) (e : κ ≃ ι) : Cx g H (re a e) where
  base := h.base
  dim := by
    rw [Fintype.card_congr e]
    exact h.dim
  height i j := h.height (e i) (e j)
  supp x hx k := by
    have h1 := h.supp (fun i => x (e.symm i)) hx (e k)
    have h2 : x (e.symm (e k)) = x k := by rw [e.symm_apply_apply]
    rwa [h2] at h1
  gev := pull_gev hg (Nat.cast_nonneg H) h.gev e.symm
  unit := h.unit

/-! ### The normalized tag -/

theorem cq_ne (i : Fin 4) : cq i ≠ 0 := by
  obtain ⟨k, _, hk⟩ := cq_inv i
  intro h
  rw [h, zero_mul] at hk
  norm_num at hk

/-- The normalized tag of a column in the slot `i`. -/
def ntag (i : Fin 4) (A : Atom ι) : Tag ι := ⟨A.θ, (cq i)⁻¹ • A.C, ((cq i : ℚ) : ℝ)⁻¹ * A.lam⟩

theorem ntag_of (i : Fin 4) (A : Atom ι) : OfTag i (ntag i A) A where
  θ := rfl
  C := by
    show A.C = cq i • ((cq i)⁻¹ • A.C)
    rw [smul_smul, mul_inv_cancel₀ (cq_ne i), one_smul]
  lam := by
    have h : ((cq i : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (cq_ne i)
    show A.lam = ((cq i : ℚ) : ℝ) * (((cq i : ℚ) : ℝ)⁻¹ * A.lam)
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The tag has height at most `3 H`. -/
theorem ntag_btag {ι : Type} [Fintype ι] (i : Fin 4) {A : Atom ι} {g H : ℕ} (h : Cx g H A) : Btag (3 * H) (ntag i A) where
  base := h.base.trans (by omega)
  dim := by
    have hb := h.base
    have h0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    refine h.dim.trans (Real.log_le_log h0 ?_)
    exact_mod_cast (by omega : H ≤ 3 * H)
  height x y := by
    have h1 : ∃ z : ℤ, (((A.C x y).den : ℕ) : ℚ) * A.C x y = z := ⟨(A.C x y).num, by
      have h2 : ((A.C x y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (A.C x y).den_ne_zero
      have h3 : A.C x y = ((A.C x y).num : ℚ) / ((A.C x y).den : ℚ) := (Rat.num_div_den (A.C x y)).symm
      have h4 := mul_div_cancel₀ ((A.C x y).num : ℚ) h2
      rwa [← h3] at h4⟩
    exact (tag_height (ntag_of i A) (h.height x y) h1).1

/-- **Base columns.**  A nonzero multiple of an atom, with a multiplier of size at most `Z`, in the slot `i`. -/
structure Dec (g H : ℕ) (Z : ℝ) (i : Fin 4) (ψ : ℝ → ℂ) where
  m : ℕ
  A : Atom (Fin m)
  s : ℂ
  s0 : s ≠ 0
  sZ : ‖s‖ ≤ Z
  cx : Cx g H A
  eq : ψ = fun y => s * A.eval y

/-- The vertex of a base column. -/
def Dec.tag {g H : ℕ} {Z : ℝ} {i : Fin 4} {ψ : ℝ → ℂ} (D : Dec g H Z i ψ) : TagT := ⟨D.m, ntag i D.A⟩

theorem Dec.btag {g H : ℕ} {Z : ℝ} {i : Fin 4} {ψ : ℝ → ℂ} (D : Dec g H Z i ψ) : Btag (3 * H) D.tag.2 := ntag_btag i D.cx

/-- A base column is an admissible source. -/
theorem Dec.src {g H : ℕ} {Z : ℝ} {i : Fin 4} {ψ : ℝ → ℂ} (D : Dec g H Z i ψ) : Src g (3 * H) D.tag.2 i D.A.eval :=
  Or.inl ⟨D.A, D.cx.mono (by omega), ntag_of i D.A, rfl⟩

/-- **Nonzero base columns have such a form.** -/
theorem nice_dec {g H : ℕ} (hg : 1 ≤ g) {Z : ℝ} {ψ : ℝ → ℂ} (h : Bands.Nice g H Z ψ) (h0 : ψ ≠ 0) (i : Fin 4) :
    Nonempty (Dec g H Z i ψ) := by
  obtain ⟨s, φ, h1, ⟨ι, hι, b, hb, rfl⟩, h3⟩ := h
  refine ⟨⟨Fintype.card ι, re b (Fintype.equivFin ι).symm, s, ?_, h1, re_cx hg hb _, ?_⟩⟩
  · rintro rfl
    refine h0 (h3.trans (funext fun y => ?_))
    show 0 * b.eval y = 0
    rw [zero_mul]
  · rw [h3, re_eval]

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Section 6.2 on a tree of cells: the geometry at every retained cell

The cells below a root `[a, a + r)` are words.  Every word `u` carries its list `vl u` of vertices (curvature tags), in the order of admission;
the lists are inherited.

* `sfx u n` — the ancestor of length `n`; `pw` — the word of a point;
* `structure TreeP`, `TreeP.base` — the path data of a word; `TreeP.io` — a vertex of the tree is a word together with an admission index;
* **`TreeP.agree`** — the path data of an ancestor are those of the word, down to the depth of the ancestor;
* `exceptional_unif` — Lemma 6.3 with a threshold for `d₀` which does not depend on the tree; **`TreeP.marking`** — one choice of the delays,
  for which all markings succeed outside cells of total length at most `ε r`;
* `TreeP.idx`, `TreeP.col`, `TreeP.gp`, `TreeP.Bm` — index, colour and group of a vertex at a cell, and the ball masks;
* **`TreeP.geo`** — the geometry `Geo` of Proposition 6.8 at every retained cell;
* **`TreeP.Bm_mono`**, **`TreeP.col_anti`** — along a path the masks increase and the colours decrease.
-/

namespace TrilinearHilbert.Manuscript.Sec6

open Finset MeasureTheory
open Mask TagGraph
open MeanZero (gi gi_measurable Ro wd wd_length lIdx lIdx_wd wd_lIdx cc_iff cc_suffix cc_sub_root root_index)
open LocalFit (ca cr cr_pos CC)
open Catalog (Geo geo_of_path)

/-- The measure on the root. -/
private noncomputable abbrev mur (l w : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ro l w)

open scoped Classical

noncomputable section

/-! ### Ancestors and points -/

/-- The ancestor of length `n` of the word `u`; the whole word if `n` is large. -/
def sfx (u : List Bool) (n : ℕ) : List Bool := u.drop (u.length - n)

theorem sfx_len (u : List Bool) (n : ℕ) : (sfx u n).length = min n u.length := by
  unfold sfx
  rw [List.length_drop]
  omega

theorem sfx_self (u : List Bool) {n : ℕ} (h : u.length ≤ n) : sfx u n = u := by
  unfold sfx
  rw [Nat.sub_eq_zero_of_le h, List.drop_zero]

theorem sfx_sfx (u : List Bool) {m n : ℕ} (h : m ≤ n) : sfx (sfx u n) m = sfx u m := by
  unfold sfx
  rw [List.length_drop, List.drop_drop]
  congr 1
  omega

theorem sfx_suffix (u : List Bool) (n : ℕ) : sfx u n <:+ u := List.drop_suffix _ _

theorem sfx_succ (u : List Bool) {m : ℕ} (h : m < u.length) : ∃ b, sfx u (m + 1) = b :: sfx u m := by
  have hk : u.length - (m + 1) < u.length := by omega
  have e : u.length - (m + 1) + 1 = u.length - m := by omega
  refine ⟨u[u.length - (m + 1)], ?_⟩
  unfold sfx
  rw [List.drop_eq_getElem_cons hk, e]

/-- The word of length `n` of the point `x`. -/
def pw (a r : ℝ) (n : ℕ) (x : ℝ) : List Bool := wd n (gi a r n x)

theorem pw_len (a r : ℝ) (n : ℕ) (x : ℝ) : (pw a r n x).length = n := wd_length _ _

section Points

variable {a r : ℝ} (hr : 0 < r)

include hr in
theorem pw_mem {x : ℝ} (hx : x ∈ Ro a r) (n : ℕ) : x ∈ CC a r (pw a r n x) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (root_index hr n hx)
  rw [cc_iff hr, pw_len]
  exact (lIdx_wd n h1 h2).symm

include hr in
theorem pw_of_mem {u : List Bool} {x : ℝ} (hx : x ∈ CC a r u) : pw a r u.length x = u := by
  unfold pw
  rw [(cc_iff hr u x).1 hx]
  exact wd_lIdx u

include hr in
theorem pw_sfx {x : ℝ} (hx : x ∈ Ro a r) {m n : ℕ} (h : m ≤ n) : sfx (pw a r n x) m = pw a r m x := by
  have h1 := pw_of_mem hr (cc_suffix hr (sfx_suffix _ m) (pw_mem hr hx n))
  rw [sfx_len, pw_len, min_eq_left h] at h1
  exact h1.symm

end Points

/-! ### Path data -/

/-- The tag without coordinates. -/
def tg0 : TagT := ⟨0, ⟨fun _ => 0, 0, 0⟩⟩

/-- **The vertices of a tree of cells**, with the parameters of the distance and of the colouring. -/
structure TreeP where
  vl : List Bool → List TagT
  pre : ∀ b u, vl u <+: vl (b :: u)
  len : ℤ → ℝ
  hlen : ∀ s t, s ≤ t → ∃ c : ℝ, |c| ≤ 1 ∧ len t = c * len s
  s₀ : ℤ
  dmax : ℕ
  Hed : ℕ
  Kd : ℕ
  Hm : ℕ
  d : ℕ
  hd : 10 ≤ d

variable (T : TreeP)

theorem TreeP.vl_step (u : List Bool) {m n : ℕ} (h : m ≤ n) : T.vl (sfx u m) <+: T.vl (sfx u n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    by_cases h1 : n < u.length
    · obtain ⟨b, hb⟩ := sfx_succ u h1
      rw [hb]
      exact ih.trans (T.pre b _)
    · have e : sfx u (n + 1) = sfx u n := by
        rw [sfx_self u (by omega : u.length ≤ n), sfx_self u (by omega : u.length ≤ n + 1)]
      rw [e]
      exact ih

theorem TreeP.vl_pre (u : List Bool) (n : ℕ) : T.vl (sfx u n) <+: T.vl u := by
  have h := T.vl_step u (le_max_left n u.length)
  rwa [sfx_self u (le_max_right n u.length)] at h

/-- **The path data of a word**, before the choice of the delays. -/
def TreeP.base (u : List Bool) : PathData TagT where
  tag i := (T.vl u).getD (i - 1) tg0
  d := TagGraph.dist T.len T.dmax T.Hed T.Kd
  d_nonneg := (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).1
  d_self := (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.1
  d_symm := (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.1
  d_tri := (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.2.1
  d_anti := (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.2.2
  size s := (T.vl (sfx u (s - T.s₀).toNat)).length
  size_mono := fun s t h => (T.vl_step u (Int.toNat_le_toNat (sub_le_sub_right h T.s₀))).length_le
  d0 := T.d
  d0_large := T.hd
  Hmax := T.Hm
  D _ _ := 0
  D_le _ _ := Nat.zero_le _
  E _ _ := 0
  E_le _ _ := Nat.zero_le _

/-- The admission depth of the vertex with index `i` on the path of `u`. -/
def TreeP.ad (u : List Bool) (i : ℕ) : ℕ :=
  if h : ∃ m, i ≤ (T.vl (sfx u m)).length then Nat.find h else u.length

theorem TreeP.ad_spec {u : List Bool} {i : ℕ} (hi : i ≤ (T.vl u).length) :
    i ≤ (T.vl (sfx u (T.ad u i))).length ∧ T.ad u i ≤ u.length ∧ ∀ m < T.ad u i, (T.vl (sfx u m)).length < i := by
  have h1 : i ≤ (T.vl (sfx u u.length)).length := by
    rw [sfx_self u le_rfl]
    exact hi
  have hex : ∃ m, i ≤ (T.vl (sfx u m)).length := ⟨u.length, h1⟩
  have e : T.ad u i = Nat.find hex := dif_pos hex
  rw [e]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex h1, fun m hm => not_le.1 (Nat.find_min hex hm)⟩

theorem TreeP.ad_sfx {u : List Bool} {n i : ℕ} (hn : n ≤ u.length) (hi : i ≤ (T.vl (sfx u n)).length) :
    T.ad (sfx u n) i = T.ad u i := by
  have hl : (sfx u n).length = n := by
    rw [sfx_len]
    omega
  obtain ⟨a1, a2, a3⟩ := T.ad_spec hi
  obtain ⟨b1, _, b3⟩ := T.ad_spec (hi.trans (T.vl_pre u n).length_le)
  rw [hl] at a2
  rw [sfx_sfx u a2] at a1
  have h1 : T.ad u i ≤ T.ad (sfx u n) i := by
    by_contra h
    exact absurd a1 (not_le.2 (b3 _ (not_le.1 h)))
  refine le_antisymm ?_ h1
  by_contra h
  have h2 := a3 _ (not_le.1 h)
  rw [sfx_sfx u (h1.trans a2)] at h2
  exact absurd b1 (not_le.2 h2)

/-- The vertices of the tree of depth `b`: a word and an index. -/
abbrev Vx (b Dm : ℕ) : Type := {l : List Bool // l.length ≤ b} × Fin (Dm + 1)

instance wFin (b : ℕ) : Fintype {l : List Bool // l.length ≤ b} := (List.finite_length_le Bool b).fintype

/-- **The vertex of the tree** with the admission index `i` on the path of `u`. -/
def TreeP.io (b Dm : ℕ) (u : List Bool) (i : ℕ) : Vx b Dm :=
  (⟨sfx u (min (T.ad u i) b), by
    rw [sfx_len]
    omega⟩, ⟨min i Dm, by omega⟩)

/-- The path data of a word, with the delays `x`, `y`. -/
def TreeP.Q {b Dm : ℕ} (x y : Fin T.d → Vx b Dm → ℕ) (u : List Bool) : PathData TagT :=
  withD (T.base u) (T.io b Dm u) x y

variable {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}

theorem TreeP.size_at (u : List Bool) (n : ℕ) : (T.Q x y u).size (T.s₀ + n) = (T.vl (sfx u n)).length := by
  have e : (T.s₀ + (n : ℤ) - T.s₀).toNat = n := by omega
  show (T.vl (sfx u (T.s₀ + (n : ℤ) - T.s₀).toNat)).length = _
  rw [e]

/-- **The path data of an ancestor** are those of the word, down to its depth. -/
theorem TreeP.agree {u : List Bool} {n : ℕ} (hn : n ≤ u.length) : Agree (T.Q x y u) (T.Q x y (sfx u n)) (T.s₀ + n) := by
  have hio : ∀ i ∈ Icc 1 ((T.Q x y u).size (T.s₀ + n)), T.io b Dm (sfx u n) i = T.io b Dm u i := by
    intro i hi
    rw [T.size_at] at hi
    have h1 := (mem_Icc.1 hi).2
    have hl : (sfx u n).length = n := by
      rw [sfx_len]
      omega
    have h2 := T.ad_sfx hn h1
    have h3 : T.ad u i ≤ n := by
      rw [← h2]
      exact ((T.ad_spec h1).2.1).trans hl.le
    unfold TreeP.io
    refine Prod.ext (Subtype.ext ?_) rfl
    show sfx (sfx u n) (min (T.ad (sfx u n) i) b) = sfx u (min (T.ad u i) b)
    rw [h2]
    exact sfx_sfx u ((min_le_left _ _).trans h3)
  refine ⟨rfl, rfl, rfl, fun s hs => ?_, fun i hi => ?_, fun ρ i hi => ?_, fun ρ i hi => ?_⟩
  · have h1 : (s - T.s₀).toNat ≤ n := by omega
    show (T.vl (sfx (sfx u n) (s - T.s₀).toNat)).length = (T.vl (sfx u (s - T.s₀).toNat)).length
    rw [sfx_sfx u h1]
  · rw [T.size_at] at hi
    have h1 := mem_Icc.1 hi
    have h2 : i - 1 < (T.vl (sfx u n)).length := by omega
    show (T.vl (sfx u n)).getD (i - 1) tg0 = (T.vl u).getD (i - 1) tg0
    obtain ⟨t, ht⟩ := T.vl_pre u n
    rw [← ht, List.getD_append _ _ _ _ h2]
  · show arr (T.io b Dm (sfx u n)) T.d x ρ i = arr (T.io b Dm u) T.d x ρ i
    unfold arr
    rw [hio i hi]
  · show arr (T.io b Dm (sfx u n)) T.d y ρ i = arr (T.io b Dm u) T.d y ρ i
    unfold arr
    rw [hio i hi]

/-! ### The markings -/

variable (x y) in
/-- Some marking fails at the cell `w`. -/
def TreeP.Bad (w : List Bool) : Prop := ∃ v ∈ pres (T.Q x y w) T.s₀ w.length,
  prim (T.Q x y w) v T.s₀ w.length = none ∨ high (T.Q x y w) v T.s₀ w.length = none

theorem TreeP.bad_fails {u : List Bool} {n B : ℕ} (hn : n ≤ u.length) (hB : n ≤ B) (h : T.Bad x y (sfx u n)) :
    PathFails (T.base u) (T.io b Dm u) T.s₀ B (x, y) := by
  obtain ⟨v, hv, h1⟩ := h
  have hl : (sfx u n).length = n := by
    rw [sfx_len]
    omega
  rw [hl] at hv h1
  have hA := T.agree (x := x) (y := y) hn
  rw [hA.pres_eq le_rfl] at hv
  have hv' : v ∈ Icc 1 ((T.Q x y u).size (T.s₀ + n)) := hv
  rw [hA.prim_eq hv' le_rfl, hA.high_eq hv' le_rfl] at h1
  exact ⟨n, hB, v, hv, h1⟩

/-- **Lemma 6.3, exceptional roots, with a uniform threshold**: the threshold for `d₀` depends only on `ε`, not on the space of the vertices. -/
theorem exceptional_unif {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ {X τ V : Type} [MeasurableSpace X] [Fintype V] (d Dm : ℕ), d1 ≤ d → 1 ≤ Dm →
    1000 * Real.log (2 * Dm) ≤ d → ∀ (nu : Measure X) [IsFiniteMeasure nu] (P : X → PathData τ) (hP : ∀ t, (P t).d0 = d)
      (io : X → ℕ → V) (s0 : ℤ) (b : ℕ), (∀ t, Set.InjOn (io t) ((Icc 1 Dm : Finset ℕ) : Set ℕ)) → (∀ t s, (P t).size s ≤ Dm) →
      (∀ x y : Fin d → V → ℕ, MeasurableSet {t | PathFails (P t) (io t) s0 b
        (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))}) →
      ∃ x y : Fin d → V → ℕ, nu.real {t | PathFails (P t) (io t) s0 b
        (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))} ≤ e * nu.real Set.univ := by
  obtain ⟨d1, hd1⟩ := epsD_small he
  refine ⟨max d1 36, ?_⟩
  intro X τ V _ _ d Dm hd hDm hlog nu _ P hP io s0 b hio hD hmeas
  obtain ⟨k1, k2, k3⟩ := size_hyp hDm hlog
  have hd36 : 36 ≤ d := (le_max_right _ _).trans hd
  have hsmall := hd1 d Dm ((le_max_left _ _).trans hd) k1
  have key : ∀ (q : PathData τ) (hq : q.d0 = d) (j : ℕ → V), Set.InjOn j ((Icc 1 Dm : Finset ℕ) : Set ℕ) →
      (∀ s, q.size s ≤ Dm) →
      pr (Omr V d d ×ˢ Omr V d d) (W2 d) (fun z => PathFails q j s0 b
        (fun ρ => z.1 (Fin.cast hq ρ), fun ρ => z.2 (Fin.cast hq ρ))) ≤ e := by
    intro q hq j hj hsz
    subst hq
    refine le_trans ?_ hsmall
    refine path_fail (p := q) (io := j) hj hsz hd36 (fun s => ?_) k3 s0 b
    refine lt_of_le_of_lt ?_ k2
    exact_mod_cast hsz s
  have hsum : ∑ z ∈ Omr V d d ×ˢ Omr V d d, W2 d z = 1 := by
    rw [sum_product]
    show ∑ x ∈ Omr V d d, ∑ y ∈ Omr V d d, Wr d x * Wr d y = 1
    rw [← sum_mul_sum, Wr_sum, one_mul]
  obtain ⟨z, _, hle⟩ := exists_good_arrays nu (Omr V d d ×ˢ Omr V d d) (W2 d)
    (fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)) hsum
    (fun z => {t | PathFails (P t) (io t) s0 b
      (fun ρ => z.1 (Fin.cast (hP t) ρ), fun ρ => z.2 (Fin.cast (hP t) ρ))})
    (fun z _ => hmeas z.1 z.2)
    (Filter.Eventually.of_forall fun t => key (P t) (hP t) (io t) (hio t) (hD t))
  exact ⟨z.1, z.2, hle⟩

/-- The length of a cell. -/
theorem cc_real {a r : ℝ} (hr : 0 < r) (u : List Bool) : (mur a r).real (CC a r u) = cr r u := by
  have h1 : CC a r u ∩ Ro a r = CC a r u := Set.inter_eq_left.2 (cc_sub_root hr u)
  have h2 : MeasurableSet (CC a r u) := measurableSet_Ico
  show ((volume : Measure ℝ).restrict (Ro a r) (CC a r u)).toReal = cr r u
  rw [Measure.restrict_apply h2, h1]
  show (volume (Set.Ico (ca a r u) (ca a r u + cr r u))).toReal = cr r u
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal (cr_pos hr u).le]

/-- **The markings succeed outside a small set of cells.**  The delays are chosen once for the whole tree; the first cells at which a marking
fails have total length at most `ε r`, uniformly in the depth `b` of the tree. -/
theorem TreeP.marking {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ (T : TreeP) (Dm b : ℕ) {a r : ℝ}, 0 < r → d1 ≤ T.d → 1 ≤ Dm →
    1000 * Real.log (2 * Dm) ≤ T.d → (∀ u, (T.vl u).length ≤ Dm) → ∃ (x y : Fin T.d → Vx b Dm → ℕ) (𝒟 : Finset (List Bool)),
      (∀ w ∈ 𝒟, w.length ≤ b) ∧ ∑ w ∈ 𝒟, cr r w ≤ e * r ∧
        ∀ w : List Bool, w.length ≤ b → (∀ v ∈ 𝒟, ¬ v <:+ w) → ∀ m ≤ w.length, ¬ T.Bad x y (sfx w m) := by
  obtain ⟨d1, H⟩ := exceptional_unif he
  refine ⟨d1, ?_⟩
  intro T Dm b a r hr hd hDm hlog hvl
  haveI hfin : IsFiniteMeasure (mur a r) := ⟨by
    rw [Measure.restrict_apply_univ]
    show volume (Set.Ico a (a + r)) < ⊤
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  have huniv : (mur a r).real Set.univ = r := by
    show ((volume : Measure ℝ).restrict (Ro a r) Set.univ).toReal = r
    rw [Measure.restrict_apply_univ]
    show (volume (Set.Ico a (a + r))).toReal = r
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hr.le]
  -- the identification is injective
  have hinj : ∀ t, Set.InjOn (T.io b Dm (pw a r b t)) ((Icc 1 Dm : Finset ℕ) : Set ℕ) := by
    intro t i hi j hj h
    have h1 : min i Dm = min j Dm := congrArg (fun z : Vx b Dm => (z.2 : ℕ)) h
    have h2 := mem_Icc.1 (mem_coe.1 hi)
    have h3 := mem_Icc.1 (mem_coe.1 hj)
    omega
  -- the failure set is a union of cells
  have hmeas : ∀ x y : Fin T.d → Vx b Dm → ℕ,
      MeasurableSet {t | PathFails (T.base (pw a r b t)) (T.io b Dm (pw a r b t)) T.s₀ b (x, y)} := fun x y =>
    gi_measurable a r b (MeasurableSet.of_discrete (s := {m : ℤ | PathFails (T.base (wd b m)) (T.io b Dm (wd b m)) T.s₀ b (x, y)}))
  obtain ⟨x, y, hF⟩ := H (X := ℝ) (τ := TagT) (V := Vx b Dm) T.d Dm hd hDm hlog (mur a r) (fun t => T.base (pw a r b t)) (fun _ => rfl)
    (fun t => T.io b Dm (pw a r b t)) T.s₀ b hinj (fun _ _ => hvl _) hmeas
  rw [huniv] at hF
  obtain ⟨F, hFe⟩ : ∃ F : Set ℝ, F = {t | PathFails (T.base (pw a r b t)) (T.io b Dm (pw a r b t)) T.s₀ b (x, y)} := ⟨_, rfl⟩
  have hF' : (mur a r).real F ≤ e * r := by
    rw [hFe]
    exact hF
  -- the first failing cells
  have hfn : {w : List Bool | w.length ≤ b ∧ T.Bad x y w ∧ ∀ m < w.length, ¬ T.Bad x y (sfx w m)}.Finite :=
    (List.finite_length_le Bool b).subset fun w hw => hw.1
  have hmem : ∀ w, w ∈ hfn.toFinset ↔ w.length ≤ b ∧ T.Bad x y w ∧ ∀ m < w.length, ¬ T.Bad x y (sfx w m) := fun w =>
    hfn.mem_toFinset
  refine ⟨x, y, hfn.toFinset, fun w hw => ((hmem w).1 hw).1, ?_, ?_⟩
  · -- the total length
    have hd1 : Set.PairwiseDisjoint (hfn.toFinset : Set (List Bool)) (CC a r) := by
      have key : ∀ {w w' : List Bool}, w ∈ hfn.toFinset → w' ∈ hfn.toFinset → w.length ≤ w'.length → ∀ t ∈ CC a r w, t ∈ CC a r w' →
          w = w' := by
        intro w w' hw hw' hl t ht ht'
        have hx := cc_sub_root hr w ht
        have e1 := pw_of_mem hr ht
        have e2 := pw_of_mem hr ht'
        have e3 : sfx w' w.length = w := by
          have h1 := pw_sfx hr hx hl
          rw [e1, e2] at h1
          exact h1
        rcases hl.lt_or_eq with h | h
        · exact absurd ((hmem w).1 hw).2.1 (by
            have h2 := ((hmem w').1 hw').2.2 _ h
            rwa [e3] at h2)
        · rw [← e3, sfx_self w' h.ge]
      intro w hw w' hw' hne
      show Disjoint (CC a r w) (CC a r w')
      refine Set.disjoint_left.2 fun t ht ht' => hne ?_
      rcases le_total w.length w'.length with h | h
      · exact key (mem_coe.1 hw) (mem_coe.1 hw') h t ht ht'
      · exact (key (mem_coe.1 hw') (mem_coe.1 hw) h t ht' ht).symm
    have hsub : ∀ w ∈ hfn.toFinset, CC a r w ⊆ F := by
      intro w hw t ht
      obtain ⟨h2, h3, _⟩ := (hmem w).1 hw
      have hx := cc_sub_root hr w ht
      have h4 : sfx (pw a r b t) w.length = w := by
        rw [pw_sfx hr hx h2]
        exact pw_of_mem hr ht
      rw [hFe]
      refine T.bad_fails (u := pw a r b t) (n := w.length) ?_ h2 ?_
      · rw [pw_len]
        exact h2
      · rw [h4]
        exact h3
    have h1 := first_failure_length (mur a r) hfn.toFinset (CC a r) F hd1 (fun w _ => measurableSet_Ico) hsub
    rw [sum_congr rfl fun w _ => cc_real (a := a) hr w] at h1
    exact h1.trans hF'
  · -- the other cells
    intro w hw hno m hm hbad
    have hex : ∃ k, T.Bad x y (sfx w k) := ⟨m, hbad⟩
    have h1 : Nat.find hex ≤ m := Nat.find_min' hex hbad
    have h2 : (sfx w (Nat.find hex)).length = Nat.find hex := by
      rw [sfx_len]
      omega
    refine hno (sfx w (Nat.find hex)) ((hmem _).2 ⟨?_, Nat.find_spec hex, fun k hk => ?_⟩) (sfx_suffix _ _)
    · rw [h2]
      omega
    · rw [h2] at hk
      rw [sfx_sfx w hk.le]
      exact Nat.find_min hex hk

/-! ### The geometry at a cell -/

/-- The admission index of a vertex at a cell. -/
def TreeP.idx (w : List Bool) (v : TagT) : ℕ := (T.vl w).idxOf v + 1

theorem TreeP.idx_mem {w : List Bool} {v : TagT} (hv : v ∈ T.vl w) : 1 ≤ T.idx w v ∧ T.idx w v ≤ (T.vl w).length :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), List.idxOf_lt_length_of_mem hv⟩

theorem TreeP.tag_idx {w : List Bool} {v : TagT} (hv : v ∈ T.vl w) : (T.Q x y w).tag (T.idx w v) = v := by
  have h1 : (T.vl w).idxOf v < (T.vl w).length := List.idxOf_lt_length_of_mem hv
  show (T.vl w).getD ((T.vl w).idxOf v + 1 - 1) tg0 = v
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ h1]
  exact List.getElem_idxOf h1

theorem TreeP.idx_sfx {u : List Bool} {n : ℕ} {v : TagT} (hv : v ∈ T.vl (sfx u n)) : T.idx (sfx u n) v = T.idx u v := by
  obtain ⟨t, ht⟩ := T.vl_pre u n
  unfold TreeP.idx
  rw [← ht, List.idxOf_append_of_mem hv]

/-- The admission depth of a vertex. -/
def TreeP.av (w : List Bool) (v : TagT) : ℕ := T.ad w (T.idx w v)

variable (x y) in
/-- **The colour** of the vertex `v` at the cell `w`. -/
def TreeP.col (w : List Bool) (v : TagT) : ℕ :=
  colour (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) (w.length - T.av w v) + 1

variable (x y) in
/-- **The group data** of the vertex `v` at the cell `w`. -/
def TreeP.gp (w : List Bool) (v : TagT) : GroupData := groupOf (T.Q x y w) (T.idx w v) T.s₀ w.length

variable (x y) in
/-- **The ball masks.** -/
def TreeP.Bm (w : List Bool) (G : ℕ × GroupData) (h : ℝ) : Set TagT :=
  {v | v ∈ T.vl w ∧ InMask (T.Q x y w) G.2 h (T.s₀ + w.length) (T.idx w v)}

/-- The geometry depends on the distance only on the present vertices. -/
theorem geo_dist {𝒱 𝒢 : Type*} {V : Set 𝒱} {col : 𝒱 → ℕ} {d d' : 𝒱 → 𝒱 → ℝ} {gr : Finset 𝒢} {gc : 𝒢 → ℕ} {cen : 𝒱 → 𝒢}
    {Bm : 𝒢 → ℝ → Set 𝒱} {L : ℕ} {Hm : ℝ} (h : Geo V col d gr gc cen Bm L Hm) (h0 : ∀ v, d' v v = 0)
    (hd : ∀ v ∈ V, ∀ w ∈ V, d' v w = d v w) (hB : ∀ G h, Bm G h ⊆ V) : Geo V col d' gr gc cen Bm L Hm where
  colr := h.colr
  dself := h0
  cenm := h.cenm
  cenc := h.cenc
  incl v hv w hw t h1 h2 h3 := h.incl v hv w hw t h1 h2 (by rwa [hd v hv w hw] at h3)
  bmono := h.bmono
  sepr G hG G' hG' hne hc t t' h1 h2 h1' h2' v hv v' hv' := by
    rw [hd v (hB G t hv) v' (hB G' t' hv')]
    exact h.sepr G hG G' hG' hne hc t t' h1 h2 h1' h2' v hv v' hv'

section AtCell

variable (hd : 36 ≤ T.d) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2))

theorem TreeP.av_spec {w : List Bool} {v : TagT} (hv : v ∈ T.vl w) :
    T.av w v ≤ w.length ∧ T.idx w v ∈ pres (T.Q x y w) (T.s₀ + T.av w v) 0 ∧ T.idx w v ∈ pres (T.Q x y w) T.s₀ w.length := by
  obtain ⟨h1, h2⟩ := T.idx_mem hv
  obtain ⟨a1, a2, _⟩ := T.ad_spec h2
  refine ⟨a2, ?_, ?_⟩
  · unfold pres
    rw [Nat.cast_zero, add_zero]
    show T.idx w v ∈ Icc 1 ((T.Q x y w).size (T.s₀ + (T.ad w (T.idx w v) : ℕ)))
    rw [T.size_at]
    exact mem_Icc.2 ⟨h1, a1⟩
  · unfold pres
    rw [T.size_at, sfx_self w le_rfl]
    exact mem_Icc.2 ⟨h1, h2⟩

/-- The two time origins. -/
theorem TreeP.time {w : List Bool} {v : TagT} (hv : v ∈ T.vl w) : T.av w v + (w.length - T.av w v) = w.length :=
  Nat.add_sub_cancel' (T.ad_spec (T.idx_mem hv).2).2.1

include hsize in
/-- **A vertex is central at a cell without failure.** -/
theorem TreeP.central {w : List Bool} (hw : ¬ T.Bad x y w) {v : TagT} (hv : v ∈ T.vl w) :
    Central (T.Q x y w) (T.gp x y w v) (T.s₀ + w.length) (T.idx w v) := by
  obtain ⟨h1, h2, h3⟩ := T.av_spec (x := x) (y := y) hv
  have ht := T.time hv
  have n1 : prim (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, h3, Or.inl h⟩
  have n2 : high (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, h3, Or.inr h⟩
  rw [← ht, prim_shift] at n1
  rw [← ht, high_shift] at n2
  have h4 := central_of_data h2 (fun s => hsize _) n1 n2
  have e : T.s₀ + (T.av w v : ℤ) + ((w.length - T.av w v : ℕ) : ℤ) = T.s₀ + w.length := by
    rw [← time_shift, ht]
  rw [e, ← groupOf_shift, ht] at h4
  exact h4

include hd hsize in
/-- **The geometry of Proposition 6.8 at a cell without failure.** -/
theorem TreeP.geo {w : List Bool} (hw : ¬ T.Bad x y w) :
    Geo {v | v ∈ T.vl w} (T.col x y w) (TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + w.length))
      ((T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v)) Prod.fst (fun v => (T.col x y w v, T.gp x y w v))
        (T.Bm x y w) (T.d ^ 30) T.Hm := by
  have h1 := geo_of_path (T.Q x y w) (T.s₀ + w.length) (V := {v | v ∈ T.vl w}) (T.idx w) (fun v hv => (T.av_spec (x := x) (y := y) hv).2.2)
    (T.gp x y w) (T.col x y w) (L := T.d ^ 30) (fun v _ => ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩)
    (fun v hv => T.central hsize hw hv) (fun v hv v' hv' h => ?_)
    ((T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v)) (fun G => ?_)
  · refine geo_dist h1 (fun v => (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.1 _ _) (fun v hv v' hv' => ?_) fun G h v hv => hv.1
    have e1 := T.tag_idx (x := x) (y := y) hv
    have e2 := T.tag_idx (x := x) (y := y) hv'
    show _ = (T.Q x y w).d (T.s₀ + w.length) ((T.Q x y w).tag (T.idx w v)) ((T.Q x y w).tag (T.idx w v'))
    rw [e1, e2]
    rfl
  · exact colour_lt (p := T.Q x y w) hd _
  · -- equal colours have equal group colours
    have h2 : colour (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) (w.length - T.av w v) =
        colour (T.Q x y w) (T.idx w v') (T.s₀ + T.av w v') (w.length - T.av w v') := Nat.succ_injective h
    obtain ⟨_, a2, a3⟩ := T.av_spec (x := x) (y := y) hv
    obtain ⟨_, b2, b3⟩ := T.av_spec (x := x) (y := y) hv'
    have ht := T.time hv
    have ht' := T.time hv'
    have n1 : prim (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, a3, Or.inl h⟩
    have n2 : high (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, a3, Or.inr h⟩
    have n1' : prim (T.Q x y w) (T.idx w v') T.s₀ w.length ≠ none := fun h => hw ⟨_, b3, Or.inl h⟩
    have n2' : high (T.Q x y w) (T.idx w v') T.s₀ w.length ≠ none := fun h => hw ⟨_, b3, Or.inr h⟩
    rw [← ht, prim_shift] at n1
    rw [← ht, high_shift] at n2
    rw [← ht', prim_shift] at n1'
    rw [← ht', high_shift] at n2'
    have h3 := groupOf_col (p := T.Q x y w) (fun s => hsize _) a2 b2 n1 n2 n1' n2' (colour_metadata h2)
    rw [← groupOf_shift, ← groupOf_shift, ht, ht'] at h3
    exact h3
  · rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, List.mem_toFinset.1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, List.mem_toFinset.2 hv, rfl⟩

/-- **Along a path the masks increase.** -/
theorem TreeP.Bm_mono {u : List Bool} {n : ℕ} (hn : n ≤ u.length) (G : ℕ × GroupData) (h : ℝ) :
    T.Bm x y (sfx u n) G h ⊆ T.Bm x y u G h := by
  rintro v ⟨hv, hm⟩
  have hl : (sfx u n).length = n := by
    rw [sfx_len]
    omega
  rw [T.idx_sfx hv, hl] at hm
  have hA := (T.agree (x := x) (y := y) hn).symm
  have h1 : (n : ℤ) ≤ u.length := by exact_mod_cast hn
  exact ⟨(T.vl_pre u n).subset hv, mask_mono (by linarith) (hA.inMask le_rfl hm)⟩

theorem TreeP.av_sfx {u : List Bool} {n : ℕ} (hn : n ≤ u.length) {v : TagT} (hv : v ∈ T.vl (sfx u n)) : T.av (sfx u n) v = T.av u v := by
  have h1 := (T.idx_mem hv).2
  unfold TreeP.av
  rw [T.ad_sfx hn h1, T.idx_sfx hv]

include hd hsize in
/-- **Along a path the colours decrease.** -/
theorem TreeP.col_anti {u : List Bool} {n : ℕ} (hn : n ≤ u.length) {v : TagT} (hv : v ∈ T.vl (sfx u n)) :
    T.col x y u v ≤ T.col x y (sfx u n) v := by
  have hl : (sfx u n).length = n := by
    rw [sfx_len]
    omega
  have hvu := (T.vl_pre u n).subset hv
  obtain ⟨a1, _, a3⟩ := T.av_spec (x := x) (y := y) hv
  obtain ⟨_, b2, _⟩ := T.av_spec (x := x) (y := y) hvu
  have hA := T.agree (x := x) (y := y) hn
  have hi : T.idx u v ∈ Icc 1 ((T.Q x y u).size (T.s₀ + n)) := by
    have h1 := T.idx_mem hv
    rw [T.idx_sfx hv] at h1
    rw [T.size_at]
    exact mem_Icc.2 h1
  rw [hl, T.av_sfx hn hv] at a1
  have e : T.s₀ + (T.av u v : ℤ) + ((n - T.av u v : ℕ) : ℤ) ≤ T.s₀ + n := le_of_eq (by
    rw [← time_shift, Nat.add_sub_cancel' a1])
  have h2 := hA.colour_eq hi e
  unfold TreeP.col
  rw [hl, T.av_sfx hn hv, T.idx_sfx hv, h2]
  exact Nat.succ_le_succ (colour_antitone b2 (fun s => hsize _) hd (Nat.sub_le_sub_right hn _))

end AtCell

end

end TrilinearHilbert.Manuscript.Sec6

/-!
# Section 6 on one segment: the base columns as data of Proposition 6.8

* `tgl` — a list of columns with the numbers of the places: equal functions at different places of a list are different columns;
* `structure BCol` — the inherited lists of numbered base columns in the four slots; `Ky` — the labels: a slot, a number and a function of the
  required form;
  `Vy` — the vertices: tags of bounded height;
* `BCol.I`, `BCol.tg`, `BCol.vl`, `mem_vl`, `vl_len` — the labels and the vertices at a cell, the latter as inherited lists;
  `BCol.tree` — the tree of Section 6.2;
* `cv`, `bv`, **`bv_phys`**, `bv_span`, `bv_norm` — a basic argument as a vector in the span of the columns;
* **`fl_cls`** — the form of classes is the form of the functions;
* **`BCol.dat`**, **`BCol.dat_ok`** — the data of Proposition 6.8 and their hypotheses.
-/

namespace TrilinearHilbert.Manuscript.Sec6

open Finset MeasureTheory
open TagGraph
open Mask (GroupData)
open MeanZero (gs)
open LocalFit (ca cr cr_pos CC cls cls_eq cls_norm nrm_meas vec vec_length vec_getD syn_vec phys ColB col_mem getD_mem FF L2 form_eq_FF)
open Ridge (syn)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open Catalog (Geo Dat Vec Fre colv colv_phys colv_ne colv_norm crd crd_add crd_smul crd_zero mem_fre oldOf fl lft lft_l2 cls_lft FF_class actc)
open Separate (Dec nice_dec Btag Src)
open scoped Classical

noncomputable section

/-! ### Labels and vertices -/

/-- **A list of columns with the numbers of the places**: the column at the place `j` gets the number `3 j + e`.  The private coordinate of a
column in the finite fits belongs to its place, so equal functions at different places stay different columns; the residue `e` keeps several
lists apart. -/
def tgl (e : ℕ) (l : List (ℝ → ℂ)) : List (ℕ × (ℝ → ℂ)) := (List.range l.length).map fun j => (3 * j + e, l.getD j 0)

theorem tgl_len (e : ℕ) (l : List (ℝ → ℂ)) : (tgl e l).length = l.length := by
  unfold tgl
  rw [List.length_map, List.length_range]

theorem tgl_mem {e : ℕ} {l : List (ℝ → ℂ)} {q : ℕ × (ℝ → ℂ)} : q ∈ tgl e l ↔ ∃ j < l.length, (3 * j + e, l.getD j 0) = q := by
  unfold tgl
  rw [List.mem_map]
  exact exists_congr fun j => and_congr_left fun _ => List.mem_range

theorem tgl_snd (e : ℕ) (l : List (ℝ → ℂ)) : (tgl e l).map Prod.snd = l := by
  unfold tgl
  rw [List.map_map]
  refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun j h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- The place of a column does not change when the list grows at the end. -/
theorem tgl_pre (e : ℕ) {l l' : List (ℝ → ℂ)} (h : l <+: l') : tgl e l ⊆ tgl e l' := by
  intro q hq
  obtain ⟨t, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := tgl_mem.1 hq
  refine tgl_mem.2 ⟨j, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.getD_append _ _ _ _ hj]

theorem tgl_res {e : ℕ} (he : e < 3) {l : List (ℝ → ℂ)} {q : ℕ × (ℝ → ℂ)} (hq : q ∈ tgl e l) : q.1 % 3 = e := by
  obtain ⟨j, _, rfl⟩ := tgl_mem.1 hq
  show (3 * j + e) % 3 = e
  omega

theorem tgl_nodup (e : ℕ) (l : List (ℝ → ℂ)) : (tgl e l).Nodup := by
  unfold tgl
  refine List.Nodup.map (fun i j h => ?_) List.nodup_range
  have h1 : 3 * i + e = 3 * j + e := congrArg Prod.fst h
  omega

/-- **The base columns** of one segment in the four slots, with numbers. -/
structure BCol (g H : ℕ) (Z : ℝ) where
  ls : Fin 4 → List Bool → List (ℕ × (ℝ → ℂ))
  sub : ∀ i b u, ls i u ⊆ ls i (b :: u)

/-- The labels: a slot, a number and a nonzero multiple of a pure column. -/
abbrev Ky (g H : ℕ) (Z : ℝ) : Type := {k : Fin 4 × ℕ × (ℝ → ℂ) // Nonempty (Dec g H Z k.1 k.2.2)}

/-- The vertices: normalized tags of bounded height. -/
abbrev Vy (H : ℕ) : Type := {v : TagT // Btag H v.2}

/-- The chosen form of a label. -/
def kd {g H : ℕ} {Z : ℝ} (k : Ky g H Z) : Dec g H Z k.1.1 k.1.2.2 := k.2.some

/-- The vertex of a label. -/
def kt {g H : ℕ} {Z : ℝ} (k : Ky g H Z) : TagT := (kd k).tag

variable {g H : ℕ} {Z : ℝ} (B : BCol g H Z)

/-- The labels at a cell. -/
def BCol.I (w : List Bool) : Finset (Ky g H Z) :=
  ((univ : Finset (Fin 4)).biUnion fun i => (B.ls i w).toFinset.image fun ψ => (i, ψ)).subtype fun k => Nonempty (Dec g H Z k.1 k.2.2)

theorem BCol.mem_I {w : List Bool} {k : Ky g H Z} : k ∈ B.I w ↔ k.1.2 ∈ B.ls k.1.1 w := by
  unfold BCol.I
  rw [mem_subtype, mem_biUnion]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨ψ, h1, h2⟩ := mem_image.1 h
    have e1 : i = k.1.1 := congrArg Prod.fst h2
    have e2 : ψ = k.1.2 := congrArg Prod.snd h2
    rw [← e1, ← e2]
    exact List.mem_toFinset.1 h1
  · intro h
    exact ⟨k.1.1, mem_univ _, mem_image.2 ⟨k.1.2, List.mem_toFinset.2 h, rfl⟩⟩

theorem BCol.card_I {w : List Bool} {Q : ℕ} (h : ∀ i, (B.ls i w).length ≤ Q) : (B.I w).card ≤ 4 * Q := by
  unfold BCol.I
  rw [card_subtype]
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul univ _ Q fun i _ => ?_).trans (le_of_eq ?_)
  · exact card_image_le.trans ((List.toFinset_card_le _).trans (h i))
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]

theorem BCol.I_mono (b : Bool) (u : List Bool) : B.I u ⊆ B.I (b :: u) := fun _ hk => (B.mem_I).2 (B.sub _ b u ((B.mem_I).1 hk))

/-- The vertices at a cell. -/
def BCol.tg (w : List Bool) : Finset TagT := (B.I w).image kt

theorem BCol.tg_mono (b : Bool) (u : List Bool) : B.tg u ⊆ B.tg (b :: u) := image_subset_image (B.I_mono b u)

/-- **The vertices at a cell in the order of admission.** -/
def BCol.vl : List Bool → List TagT
  | [] => (B.tg []).toList
  | b :: u => BCol.vl u ++ ((B.tg (b :: u)).filter fun v => v ∉ BCol.vl u).toList

theorem BCol.mem_vl {v : TagT} : ∀ u : List Bool, v ∈ B.vl u ↔ v ∈ B.tg u
  | [] => Finset.mem_toList
  | b :: u => by
    have ih := BCol.mem_vl (v := v) u
    show v ∈ B.vl u ++ ((B.tg (b :: u)).filter fun v => v ∉ B.vl u).toList ↔ v ∈ B.tg (b :: u)
    rw [List.mem_append, Finset.mem_toList, mem_filter]
    constructor
    · rintro (h | h)
      · exact B.tg_mono b u (ih.1 h)
      · exact h.1
    · intro h
      by_cases h1 : v ∈ B.vl u
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩

theorem BCol.vl_nodup : ∀ u : List Bool, (B.vl u).Nodup
  | [] => Finset.nodup_toList _
  | b :: u => by
    show (B.vl u ++ ((B.tg (b :: u)).filter fun v => v ∉ B.vl u).toList).Nodup
    refine List.Nodup.append (BCol.vl_nodup u) (Finset.nodup_toList _) ?_
    intro v h1 h2
    exact (mem_filter.1 (Finset.mem_toList.1 h2)).2 h1

theorem BCol.vl_len {w : List Bool} {Q : ℕ} (h : ∀ i, (B.ls i w).length ≤ Q) : (B.vl w).length ≤ 4 * Q := by
  have h1 : (B.vl w).toFinset = B.tg w := by
    ext v
    rw [List.mem_toFinset]
    exact B.mem_vl w
  rw [← List.toFinset_card_of_nodup (B.vl_nodup w), h1]
  exact card_image_le.trans (B.card_I h)

/-- **The tree of vertices** of the base columns. -/
def BCol.tree (r : ℝ) (dmax Hed Kd Hm d : ℕ) (hd : 10 ≤ d) : TreeP where
  vl := B.vl
  pre _ _ := List.prefix_append _ _
  len s := r * (2 : ℝ) ^ (-s)
  hlen := by
    intro s t h
    have h1 : (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (s - t) * (2 : ℝ) ^ (-s) := by
      rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    refine ⟨(2 : ℝ) ^ (s - t), ?_, ?_⟩
    · rw [abs_of_pos (zpow_pos two_pos _)]
      exact zpow_le_one_of_nonpos₀ one_le_two (by omega)
    · show r * (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (s - t) * (r * (2 : ℝ) ^ (-s))
      rw [h1]
      ring
  s₀ := 0
  dmax := dmax
  Hed := Hed
  Kd := Kd
  Hm := Hm
  d := d
  hd := hd

/-- The interval lengths of the tree. -/
theorem tree_len (r : ℝ) (w : List Bool) : r * (2 : ℝ) ^ (-((0 : ℤ) + (w.length : ℤ))) = cr r w := by
  unfold LocalFit.cr
  rw [zero_add, zpow_neg, zpow_natCast, one_div, inv_pow]

/-! ### Basic arguments as vectors -/

section Vectors

variable {a r : ℝ}

theorem cls_mul {f : ℝ → ℂ} (hf : MemLp f 2 ν0) (c : ℂ) : c • cls f = cls fun y => c * f y := by
  have h : MemLp (fun y => c * f y) 2 ν0 := hf.const_mul c
  rw [cls_eq hf, cls_eq h]
  exact (MemLp.toLp_const_smul c hf).symm

theorem cls_null : cls (fun _ : ℝ => (0 : ℂ)) = 0 := by
  have h : MemLp (fun _ : ℝ => (0 : ℂ)) 2 ν0 := MemLp.zero'
  have h1 := cls_mul h 0
  rw [zero_smul] at h1
  have e : (fun _ : ℝ => (0 : ℂ) * (0 : ℂ)) = fun _ => 0 := funext fun _ => zero_mul _
  rw [e] at h1
  exact h1.symm

/-- The class of a bounded column. -/
theorem cls_bdd {B₀ : ℝ} (hB : 0 ≤ B₀) {f : ℝ → ℂ} (hf : f ∈ ColB B₀) (a r : ℝ) : ‖cls (nrm a r f)‖ ≤ B₀ := by
  have hm := col_mem hf a r
  have h1 : eLpNorm (nrm a r f) 2 ν0 ≤ ν0 Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal B₀ :=
    eLpNorm_le_of_ae_bound hm.aestronglyMeasurable (ae_of_all _ fun y => hf.2 _)
  rw [measure_univ, ENNReal.one_rpow, one_mul, cls_norm hm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h1

/-- **The vector of a base column** at the cell `[a, a + r)`: the function itself with private weight one. -/
def cv (g H : ℕ) (Z a r : ℝ) (k : Fin 4 × ℕ × (ℝ → ℂ)) : Vec (Ky g H Z ⊕ ℕ) :=
  if h : Nonempty (Dec g H Z k.1 k.2.2) then
    (kd (⟨k, h⟩ : Ky g H Z)).s • colv (cls (nrm a r (kd (⟨k, h⟩ : Ky g H Z)).A.eval)) (kd (⟨k, h⟩ : Ky g H Z)).s⁻¹ (Sum.inl ⟨k, h⟩)
  else 0

/-- The pure column of a label. -/
theorem kd_col {B₀ : ℝ} (k : Ky g H Z) (h : k.1.2.2 ∈ ColB B₀) : (kd k).A.eval ∈ ColB (‖(kd k).s⁻¹‖ * B₀) := by
  have e : (kd k).A.eval = fun y => (kd k).s⁻¹ * k.1.2.2 y := by
    funext y
    have h1 := congrFun (kd k).eq y
    have h2 : k.1.2.2 y = (kd k).s * (kd k).A.eval y := h1
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (kd k).s0, one_mul]
  rw [e]
  refine ⟨measurable_const.mul h.1, fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.2 y) (norm_nonneg _)

theorem kd_cls {B₀ : ℝ} (k : Ky g H Z) (h : k.1.2.2 ∈ ColB B₀) (a r : ℝ) :
    (kd k).s • cls (nrm a r (kd k).A.eval) = cls (nrm a r k.1.2.2) := by
  rw [cls_mul (col_mem (kd_col k h) a r)]
  refine congrArg cls (funext fun y => ?_)
  exact (congrFun (kd k).eq (a + r * y)).symm

/-- The physical part. -/
theorem cv_phys (hg : 1 ≤ g) {B₀ : ℝ} {i : Fin 4} {ψ : ℕ × (ℝ → ℂ)} (h1 : Bands.Nice g H Z ψ.2) (h2 : ψ.2 ∈ ColB B₀) (a r : ℝ) :
    crd (cv g H Z a r (i, ψ)) none = cls (nrm a r ψ.2) := by
  unfold cv
  by_cases h : Nonempty (Dec g H Z (i, ψ).1 (i, ψ).2.2)
  · rw [dif_pos h, crd_smul, colv_phys]
    exact kd_cls (⟨(i, ψ), h⟩ : Ky g H Z) h2 a r
  · have h0 : ψ.2 = 0 := by
      by_contra hne
      exact h (nice_dec hg h1 hne i)
    rw [dif_neg h, crd_zero, h0]
    exact cls_null.symm

theorem cv_norm {B₀ : ℝ} (hB : 0 ≤ B₀) {i : Fin 4} {ψ : ℕ × (ℝ → ℂ)} (h2 : ψ.2 ∈ ColB B₀) (a r : ℝ) : ‖cv g H Z a r (i, ψ)‖ ≤ B₀ + 1 := by
  unfold cv
  by_cases h : Nonempty (Dec g H Z (i, ψ).1 (i, ψ).2.2)
  · obtain ⟨k, hk⟩ : ∃ k : Ky g H Z, k = ⟨(i, ψ), h⟩ := ⟨_, rfl⟩
    have h2' : k.1.2.2 ∈ ColB B₀ := by
      rw [hk]
      exact h2
    rw [dif_pos h, ← hk, norm_smul]
    refine (mul_le_mul_of_nonneg_left (colv_norm _ _ _) (norm_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← norm_smul, kd_cls k h2']
      exact cls_bdd hB h2' a r
    · rw [← norm_mul, mul_inv_cancel₀ (kd k).s0, norm_one]
  · rw [dif_neg h, norm_zero]
    linarith

theorem cv_fre (k : Fin 4 × ℕ × (ℝ → ℂ)) : cv g H Z a r k ∈ Fre (Ky g H Z) 0 := by
  unfold cv
  by_cases h : Nonempty (Dec g H Z k.1 k.2.2)
  · rw [dif_pos h]
    exact Submodule.smul_mem _ _ (mem_fre.2 fun m _ => colv_ne _ _ Sum.inr_ne_inl)
  · rw [dif_neg h]
    exact Submodule.zero_mem _

/-- **A basic argument as a vector**: the combination of the numbered columns of the list `l` with the coefficients `c`. -/
def bv (g H : ℕ) (Z a r : ℝ) (i : Fin 4) (l : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ) : Vec (Ky g H Z ⊕ ℕ) :=
  ∑ j ∈ range l.length, c j • cv g H Z a r (i, l.getD j (0, 0))

theorem getD_mem' {l : List (ℕ × (ℝ → ℂ))} {j : ℕ} (hj : j < l.length) : l.getD j (0, 0) ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem crd_sum {P τ : Type*} (S : Finset τ) (x : τ → Vec P) (o : Option P) : crd (∑ j ∈ S, x j) o = ∑ j ∈ S, crd (x j) o := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact crd_zero o
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, crd_add, ih]

/-- **The physical part of a basic argument** is the function. -/
theorem bv_phys (hg : 1 ≤ g) {B₀ : ℝ} {l : List (ℕ × (ℝ → ℂ))} (h1 : ∀ ψ ∈ l, Bands.Nice g H Z ψ.2) (h2 : ∀ ψ ∈ l, ψ.2 ∈ ColB B₀) (i : Fin 4)
    (c : ℕ → ℂ) (a r : ℝ) : crd (bv g H Z a r i l c) none = cls (nrm a r (phys (l.map Prod.snd) c)) := by
  have h2' : ∀ ψ ∈ l.map Prod.snd, ψ ∈ ColB B₀ := fun ψ hψ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hψ
    exact h2 q hq
  rw [← syn_vec h2' c a r]
  unfold bv Ridge.syn
  rw [crd_sum, vec_length, List.length_map]
  refine sum_congr rfl fun j hj => ?_
  have hj1 := mem_range.1 hj
  have hj2 : j < (l.map Prod.snd).length := by
    rw [List.length_map]
    exact hj1
  have e : (l.map Prod.snd).getD j 0 = (l.getD j (0, 0)).2 := by
    rw [List.getD_eq_getElem _ _ hj2, List.getD_eq_getElem _ _ hj1, List.getElem_map]
  rw [crd_smul, cv_phys hg (h1 _ (getD_mem' hj1)) (h2 _ (getD_mem' hj1)), vec_getD a r (l.map Prod.snd) hj2, e]

theorem bv_norm {B₀ : ℝ} (hB : 0 ≤ B₀) {l : List (ℕ × (ℝ → ℂ))} (h2 : ∀ ψ ∈ l, ψ.2 ∈ ColB B₀) (i : Fin 4) {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1)
    (a r : ℝ) : ‖bv g H Z a r i l c‖ ≤ l.length * (B₀ + 1) := by
  unfold bv
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B₀ + 1) fun j hj => ?_).trans (le_of_eq ?_))
  · rw [norm_smul]
    refine (mul_le_mul (hc j) (cv_norm hB (h2 _ (getD_mem' (mem_range.1 hj))) a r) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  · rw [card_range, nsmul_eq_mul]

theorem bv_fre (i : Fin 4) (l : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ) : bv g H Z a r i l c ∈ Fre (Ky g H Z) 0 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (cv_fre _)

/-- A vector with a physical part only. -/
def pv (g H : ℕ) (Z : ℝ) (φ : ↥(Lp ℂ 2 ν0)) : Vec (Ky g H Z ⊕ ℕ) := Catalog.sgl none φ

theorem pv_phys (φ : ↥(Lp ℂ 2 ν0)) : crd (pv g H Z φ) none = φ := Catalog.sgl_same _ _

theorem pv_norm (φ : ↥(Lp ℂ 2 ν0)) : ‖pv g H Z φ‖ = ‖φ‖ := Catalog.sgl_norm _ _

theorem pv_fre (φ : ↥(Lp ℂ 2 ν0)) : pv g H Z φ ∈ Fre (Ky g H Z) 0 :=
  mem_fre.2 fun _ _ => Catalog.sgl_ne (Option.some_ne_none _) _

end Vectors

/-! ### The form of classes -/

section Form

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- Changing one input within its class. -/
theorem HI_one (hr : 0 < r) (hw : Admissible a r D₀ W) {z z' : Fin 4 → ℝ → ℂ} (hz : ∀ k, L2 a r (z k)) (hz' : ∀ k, L2 a r (z' k))
    (l : Fin 4) (h1 : ∀ k, k ≠ l → z' k = z k) (h2 : cls (nrm a r (z l)) = cls (nrm a r (z' l))) :
    LocalForm.HI r W z = LocalForm.HI r W z' := by
  obtain ⟨σ, hσ⟩ := Catalog.slot_perm l
  have hne : ∀ j : Fin 4, j ≠ 0 → σ j ≠ l := by
    intro j hj h
    rw [← hσ] at h
    exact hj (σ.injective h)
  rw [form_eq_FF r W σ z, form_eq_FF r W σ z', h1 (σ 1) (hne 1 (by decide)), h1 (σ 2) (hne 2 (by decide)), h1 (σ 3) (hne 3 (by decide))]
  refine FF_class hr hw σ (hz _) (hz' _) (hz _) (hz _) (hz _) ?_
  rw [hσ]
  exact h2

/-- **The form of the classes is the form of the functions.** -/
theorem fl_cls (hr : 0 < r) (hw : Admissible a r D₀ W) {f : Fin 4 → ℝ → ℂ} (hf : ∀ k, L2 a r (f k)) :
    fl a r W (fun k => cls (nrm a r (f k))) = LocalForm.HI r W f := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ → ℂ, y = fun k => lft a r (cls (nrm a r (f k))) := ⟨_, rfl⟩
  have hy1 : ∀ k, y k = lft a r (cls (nrm a r (f k))) := fun k => by rw [hy]
  have hy2 : ∀ k, L2 a r (y k) := fun k => by
    rw [hy1]
    exact lft_l2 hr _
  have hy3 : ∀ k, cls (nrm a r (y k)) = cls (nrm a r (f k)) := fun k => by
    rw [hy1]
    exact cls_lft hr _
  have step : ∀ (l : Fin 4) (z : Fin 4 → ℝ → ℂ), (∀ k, L2 a r (z k)) → z l = y l →
      LocalForm.HI r W z = LocalForm.HI r W (Function.update z l (f l)) := by
    intro l z hz e
    refine HI_one hr hw hz (fun k => ?_) l (fun k hk => Function.update_of_ne hk _ _) ?_
    · by_cases hk : k = l
      · rw [hk, Function.update_self]
        exact hf l
      · rw [Function.update_of_ne hk]
        exact hz k
    · rw [Function.update_self, e]
      exact hy3 l
  have up : ∀ (z : Fin 4 → ℝ → ℂ) (l : Fin 4), (∀ k, L2 a r (z k)) → ∀ k, L2 a r (Function.update z l (f l) k) := by
    intro z l hz k
    by_cases hk : k = l
    · rw [hk, Function.update_self]
      exact hf l
    · rw [Function.update_of_ne hk]
      exact hz k
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n32 : (3 : Fin 4) ≠ 2 := by decide
  have s0 := step 0 y hy2 rfl
  have s1 := step 1 _ (up y 0 hy2) (Function.update_of_ne n10 _ _)
  have s2 := step 2 _ (up _ 1 (up y 0 hy2)) (by rw [Function.update_of_ne n21, Function.update_of_ne n20])
  have s3 := step 3 _ (up _ 2 (up _ 1 (up y 0 hy2)))
    (by rw [Function.update_of_ne n32, Function.update_of_ne n31, Function.update_of_ne n30])
  have e : Function.update (Function.update (Function.update (Function.update y 0 (f 0)) 1 (f 1)) 2 (f 2)) 3 (f 3) = f := by
    funext k
    match k with
    | 0 => rw [Function.update_of_ne n30.symm, Function.update_of_ne n20.symm, Function.update_of_ne n10.symm, Function.update_self]
    | 1 => rw [Function.update_of_ne n31.symm, Function.update_of_ne n21.symm, Function.update_self]
    | 2 => rw [Function.update_of_ne n32.symm, Function.update_self]
    | 3 => rw [Function.update_self]
  have h1 : fl a r W (fun k => cls (nrm a r (f k))) = LocalForm.HI r W y := by
    rw [hy]
    rfl
  rw [h1, s0, s1, s2, s3, e]

end Form

/-! ### The data of Proposition 6.8 -/

/-- The geometry pulled back along a map of the vertices. -/
theorem geo_comap {𝒱 𝒱' 𝒢 : Type*} (j : 𝒱' → 𝒱) {V : Set 𝒱} {col : 𝒱 → ℕ} {d : 𝒱 → 𝒱 → ℝ} {gr : Finset 𝒢} {gc : 𝒢 → ℕ} {cen : 𝒱 → 𝒢}
    {Bm : 𝒢 → ℝ → Set 𝒱} {L : ℕ} {Hm : ℝ} (h : Geo V col d gr gc cen Bm L Hm) :
    Geo {v | j v ∈ V} (fun v => col (j v)) (fun v v' => d (j v) (j v')) gr gc (fun v => cen (j v)) (fun G t => {v | j v ∈ Bm G t}) L Hm where
  colr v hv := h.colr (j v) hv
  dself v := h.dself (j v)
  cenm v hv := h.cenm (j v) hv
  cenc v hv := h.cenc (j v) hv
  incl v hv w hw t h1 h2 h3 := h.incl (j v) hv (j w) hw t h1 h2 h3
  bmono G t t' ht _ hv := h.bmono G t t' ht hv
  sepr G hG G' hG' hne hc t t' h1 h2 h1' h2' v hv v' hv' := h.sepr G hG G' hG' hne hc t t' h1 h2 h1' h2' (j v) hv (j v') hv'

variable (T : TreeP) {b Dm : ℕ} (x y : Fin T.d → Vx b Dm → ℕ)

/-- **The data of Proposition 6.8 on one segment.** -/
def BCol.dat (a r : ℝ) (W : List Bool → ℝ → ℝ → ℂ) (z : List Bool → Fin 4 → Vec (Ky g H Z ⊕ ℕ)) (Act : Set (List Bool)) (P : ℕ) :
    Dat (Ky g H Z) (Vy (3 * H)) (ℕ × GroupData) where
  a := a
  r := r
  W := W
  I := B.I
  sl k := k.1.1
  vx k := ⟨kt k, (kd k).btag⟩
  φ k := (kd k).A.eval
  ε k := (kd k).s⁻¹
  z := z
  Act := Act
  P := P
  L := T.d ^ 30
  V w := {v | v.1 ∈ T.vl w}
  col w v := T.col x y w v.1
  d w v v' := TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + w.length) v.1 v'.1
  gr w := (T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v)
  gc := Prod.fst
  cen w v := (T.col x y w v.1, T.gp x y w v.1)
  Bm w G t := {v | v.1 ∈ T.Bm x y w G t}

variable {T x y} {B}

/-- **The basic arguments lie in the span of the columns of their slot.** -/
theorem bv_span {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Vec (Ky g H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
    (hT : T.vl = B.vl) (w : List Bool) (i : Fin 4) {l : List (ℕ × (ℝ → ℂ))} (hl : l ⊆ B.ls i w) (c : ℕ → ℂ) :
    bv g H Z (ca a r w) (cr r w) i l c ∈ Submodule.span ℂ (oldOf (ca a r w) (cr r w) ((B.dat T x y a r W z Act P).I w)
      (B.dat T x y a r W z Act P).sl (B.dat T x y a r W z Act P).vx (B.dat T x y a r W z Act P).φ (B.dat T x y a r W z Act P).ε id
        ⟨i, 0, (B.dat T x y a r W z Act P).V w⟩) := by
  unfold bv
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hj1 := getD_mem' (mem_range.1 hj)
  unfold cv
  by_cases h : Nonempty (Dec g H Z (i, l.getD j (0, 0)).1 (i, l.getD j (0, 0)).2.2)
  · rw [dif_pos h]
    have hk : (⟨(i, l.getD j (0, 0)), h⟩ : Ky g H Z) ∈ B.I w := (B.mem_I).2 (hl hj1)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i, l.getD j (0, 0)), h⟩, hk, rfl, ?_, rfl⟩)
    show kt (⟨(i, l.getD j (0, 0)), h⟩ : Ky g H Z) ∈ T.vl w
    rw [hT]
    exact (B.mem_vl w).2 (mem_image_of_mem _ hk)
  · rw [dif_neg h]
    exact Submodule.zero_mem _

/-- **The hypotheses of Proposition 6.8 hold** on the active cells at which no marking has failed. -/
theorem BCol.dat_ok {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Vec (Ky g H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
    {u₀ : Fin 4} {M Nv : ℕ} {D₀ n₀ Z₀ Hm : ℝ} (hr : 0 < r) (hP : 0 < P) (hd : 36 ≤ T.d) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2))
    (hbad : ∀ w ∈ Act, ¬ T.Bad x y w) (hz : ∀ w l, z w l ∈ Fre (Ky g H Z) 0)
    (hgu : ∀ w ∈ Act, z w u₀ ∈ Submodule.span ℂ (oldOf (ca a r w) (cr r w) ((B.dat T x y a r W z Act P).I w)
      (B.dat T x y a r W z Act P).sl (B.dat T x y a r W z Act P).vx (B.dat T x y a r W z Act P).φ (B.dat T x y a r W z Act P).ε id
        ⟨u₀, 0, (B.dat T x y a r W z Act P).V w⟩))
    (hsz : ∀ w ∈ Act, ∏ l, ‖z w l‖ ≤ Z₀) (hker : ∀ w ∈ Act, Admissible (ca a r w) (cr r w) D₀ (W w))
    (hn₀ : ∀ w ∈ Act, ((B.I w).card : ℝ) ≤ n₀) (hact : ∀ w, actc Act w ≤ M) (hNv : ∀ w ∈ Act, (T.vl w).length ≤ Nv)
    (hHm : (T.Hm : ℝ) = Hm) (htop : 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 31 * P ≤ Hm) :
    (B.dat T x y a r W z Act P).Ok Subtype.val u₀ g (3 * H) M Nv D₀ (max Z 1 ^ 2) n₀ Z₀ Hm where
  hr := hr
  hP := hP
  hL := Nat.one_le_pow _ _ (by omega)
  tags v := v.2
  srcs k := (kd k).src
  priv := by
    have h1 : (0 : ℝ) < max Z 1 := lt_max_of_lt_right one_pos
    refine ⟨(max Z 1)⁻¹, inv_pos.2 h1, inv_le_one_of_one_le₀ (le_max_right _ _), le_of_eq (by rw [inv_inv]), fun k => ?_⟩
    · show (max Z 1)⁻¹ ≤ ‖(kd k).s⁻¹‖
      rw [norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (kd k).s0) ((kd k).sZ.trans (le_max_left _ _))
  base := hz
  guard := hgu
  size := hsz
  ker := hker
  cols := hn₀
  act := hact
  vmono b w v hv := (T.pre b w).subset hv
  bsub w G t v hv := hv.1
  grc w hw := by
    show ((T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v)).card ≤ Nv
    exact card_image_le.trans ((List.toFinset_card_le _).trans (hNv w hw))
  geo w hw := by
    have h1 := geo_comap (Subtype.val : Vy (3 * H) → TagT) (T.geo hd hsize (hbad w hw))
    rw [← hHm]
    exact h1
  top := htop

end

end TrilinearHilbert.Manuscript.Sec6

/-!
# Proposition 6.8 on one segment

* `d_bound`, `hm_bound`, `budget_of` — the sizes of the delays, of the pads and of the budgets;
* **`seg_loc`** — for the inherited base columns of one segment: one choice of the colours, groups and ball masks, first failing cells of
  total length at most `ε r`, and the localization (14) at all other active cells, with total error at most `e^{-X} r`.  No hypothesis on the
  geometry is left.
-/

namespace TrilinearHilbert.Manuscript.Sec6

open Finset MeasureTheory
open TagGraph
open Mask (GroupData)
open LocalFit (ca cr cr_pos CC phys ColB)
open VonNeumann (nrm Admissible)
open Quasi (qp qp_pos one_le_qp qp_mono mul_le_qp add_le_qp nat_le_qp exponent_mono)
open Catalog (Dat Vec Fre oldOf actc Budget proposition_6_8 Sslot cntle Lab)
open Separate (IsRes)
open Separate (Btag)
open scoped Classical

noncomputable section

/-- A polynomial is below the corresponding exponential. -/
theorem poly_qp (K : ℕ) (X : ℝ) : (K : ℝ) * (1 + X) ^ K ≤ qp K X := by
  unfold Quasi.qp
  linarith [Real.add_one_le_exp ((K : ℝ) * (1 + X) ^ K)]

/-- The number of vertices on a path. -/
def nV (Q : ℕ) : ℕ := 4 * Q + 1

/-- The length of the delays. -/
def dL (d1 Q : ℕ) : ℕ := max (max d1 36) ⌈1000 * Real.log (2 * (nV Q : ℝ))⌉₊

theorem dL_facts (d1 Q : ℕ) : d1 ≤ dL d1 Q ∧ 36 ≤ dL d1 Q ∧ 1000 * Real.log (2 * (nV Q : ℝ)) ≤ dL d1 Q := by
  refine ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), (Nat.le_ceil _).trans ?_⟩
  exact Nat.cast_le.mpr <| (le_max_right (max d1 36) ⌈1000 * Real.log (2 * (nV Q : ℝ))⌉₊)

/-- The constant of the number of colours. -/
def kL (d1 K₀ : ℕ) : ℕ := (d1 + 3037 + 1000 * K₀) ^ 30 + 30 * K₀

theorem nV_qp {K₀ Q : ℕ} {X : ℝ} (hX : 0 ≤ X) (hQ : (Q : ℝ) ≤ qp K₀ X) : (nV Q : ℝ) ≤ qp (K₀ + 7) X := by
  have h1 : (4 : ℝ) ≤ qp 4 X := by exact_mod_cast nat_le_qp 4 hX
  have h2 := mul_le_qp hX h1 (Nat.cast_nonneg Q) hQ
  have h3 := add_le_qp hX h2 (one_le_qp 1 hX)
  have e : ((nV Q : ℕ) : ℝ) = 4 * (Q : ℝ) + 1 := by
    unfold nV
    push_cast
    ring
  rw [e]
  exact h3.trans (qp_mono (by omega) hX)

/-- **The number of colours is polynomial.** -/
theorem d_bound (d1 : ℕ) {K₀ Q : ℕ} {X : ℝ} (hX : 0 ≤ X) (hQ : (Q : ℝ) ≤ qp K₀ X) :
    (((dL d1 Q) ^ 30 : ℕ) : ℝ) ≤ kL d1 K₀ * (1 + X) ^ kL d1 K₀ := by
  have hp1 : (1 : ℝ) ≤ (1 + X) ^ K₀ := one_le_pow₀ (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + X) ^ K₀ := ⟨_, rfl⟩
  rw [← hp] at hp1
  -- the logarithm
  have h1 : Real.log (2 * (nV Q : ℝ)) ≤ 3 + K₀ * p := by
    have hq1 := one_le_qp K₀ hX
    have h2 : 2 * (nV Q : ℝ) ≤ 10 * qp K₀ X := by
      have e : ((nV Q : ℕ) : ℝ) = 4 * (Q : ℝ) + 1 := by
        unfold nV
        push_cast
        ring
      rw [e]
      linarith
    have h0 : 0 < 2 * (nV Q : ℝ) := by
      have h3 : (0 : ℝ) < nV Q := by
        unfold nV
        exact_mod_cast Nat.succ_pos (4 * Q)
      linarith
    have h4 := Real.log_le_log h0 h2
    rw [Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) (qp_pos K₀ X).ne'] at h4
    have h5 : Real.log (qp K₀ X) = K₀ * p := by
      unfold Quasi.qp
      rw [Real.log_exp, hp]
    have h6 : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)]
      have h7 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h8 := Real.exp_one_gt_d9
      have h9 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [h7]
      refine le_trans ?_ h9
      norm_num
    rw [h5] at h4
    linarith
  -- the length of the delays
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = d1 + 3037 + 1000 * K₀ := ⟨_, rfl⟩
  have h2 : (dL d1 Q : ℝ) ≤ C * p := by
    have hKp : (0 : ℝ) ≤ (K₀ : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h3 : ((⌈1000 * Real.log (2 * (nV Q : ℝ))⌉₊ : ℕ) : ℝ) ≤ 3001 + 1000 * (K₀ * p) := by
      have hlog : 0 ≤ Real.log (2 * (nV Q : ℝ)) := by
        refine Real.log_nonneg ?_
        have h4 : (1 : ℝ) ≤ nV Q := by
          unfold nV
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le (4 * Q))
        linarith
      have h5 := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hlog)
      linarith
    have h4 : (dL d1 Q : ℝ) ≤ d1 + 36 + (⌈1000 * Real.log (2 * (nV Q : ℝ))⌉₊ : ℕ) := by
      have h5 : dL d1 Q ≤ d1 + 36 + ⌈1000 * Real.log (2 * (nV Q : ℝ))⌉₊ := by
        unfold dL
        omega
      exact_mod_cast h5
    have h6 : (d1 : ℝ) ≤ d1 * p := le_mul_of_one_le_right (Nat.cast_nonneg _) hp1
    have e : (C : ℝ) * p = d1 * p + 3037 * p + 1000 * (K₀ * p) := by
      rw [hC]
      push_cast
      ring
    rw [e]
    linarith
  -- the power
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg (dL d1 Q)) h2 30
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hx1 : (1 : ℝ) ≤ 1 + X := by linarith
  have h4 : ((C : ℝ) * p) ^ 30 = ((C ^ 30 : ℕ) : ℝ) * (1 + X) ^ (30 * K₀) := by
    rw [mul_pow, hp, ← pow_mul, Nat.cast_pow, Nat.mul_comm K₀ 30]
  rw [Nat.cast_pow]
  refine h3.trans (h4.le.trans ?_)
  have e : kL d1 K₀ = C ^ 30 + 30 * K₀ := by
    rw [hC]
    rfl
  rw [e]
  exact exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hX

/-- The largest pad. -/
def pM (P d : ℕ) : ℕ := 20 * P * (d ^ 30 + 1) + 31 * P

theorem hm_bound (d1 : ℕ) {K₀ Q P : ℕ} {X : ℝ} (hX : 0 ≤ X) (hQ : (Q : ℝ) ≤ qp K₀ X) (hP : (P : ℝ) ≤ qp K₀ X) :
    (pM P (dL d1 Q) : ℝ) ≤ qp (54 + K₀ + kL d1 K₀) X := by
  have h1 := (d_bound d1 hX hQ).trans (poly_qp (kL d1 K₀) X)
  have h2 := add_le_qp hX h1 (one_le_qp 0 hX)
  have h3 : (51 : ℝ) ≤ qp 51 X := by exact_mod_cast nat_le_qp 51 hX
  have h4 := mul_le_qp hX h3 (Nat.cast_nonneg P) hP
  have hL : (0 : ℝ) ≤ (((dL d1 Q) ^ 30 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 := mul_le_qp hX h4 (add_nonneg hL zero_le_one) h2
  have h6 : (pM P (dL d1 Q) : ℝ) ≤ 51 * (P : ℝ) * ((((dL d1 Q) ^ 30 : ℕ) : ℝ) + 1) := by
    have e : (pM P (dL d1 Q) : ℝ) = 20 * (P : ℝ) * ((((dL d1 Q) ^ 30 : ℕ) : ℝ) + 1) + 31 * P := by
      unfold pM
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]
    have h7 : (P : ℝ) ≤ P * ((((dL d1 Q) ^ 30 : ℕ) : ℝ) + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    rw [e]
    linarith
  exact h6.trans (h5.trans (qp_mono (by omega) hX))

/-- The constant of the budgets. -/
def kB (d1 K₀ : ℕ) : ℕ := kL d1 K₀ + 4 * K₀ + 10

/-- **The budgets of Proposition 6.8.** -/
theorem budget_of (d1 : ℕ) {K₀ H Q P M : ℕ} {X Z Y : ℝ} (hX : 0 ≤ X) (hM : 1 ≤ M) (hY : 1 ≤ Y) (bH : (H : ℝ) ≤ qp K₀ X)
    (bQ : (Q : ℝ) ≤ qp K₀ X) (bP : (P : ℝ) ≤ qp K₀ X) (bM : (M : ℝ) ≤ qp K₀ X) (bZ : Z ≤ qp K₀ X) (bY : Y ≤ qp K₀ X) :
    Budget (kB d1 K₀) X ((dL d1 Q) ^ 30) P (3 * H) M (nV Q) (max Z 1 ^ 2) (nV Q) (Y ^ 4) := by
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have k0 : K₀ ≤ kB d1 K₀ := by
    unfold kB
    omega
  have hV := (nV_qp hX bQ).trans (qp_mono (by
    unfold kB
    omega : K₀ + 7 ≤ kB d1 K₀) hX)
  refine ⟨hX, hM, ?_, one_le_pow₀ hY, ?_, bP.trans (qp_mono k0 hX), ?_, bM.trans (qp_mono k0 hX), hV, ?_, hV, ?_⟩
  · unfold nV
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (4 * Q))
  · refine (d_bound d1 hX bQ).trans (exponent_mono ?_ ?_ hX) <;> (unfold kB; omega)
  · have h1 : (3 : ℝ) ≤ qp 3 X := by exact_mod_cast nat_le_qp 3 hX
    have h2 := mul_le_qp hX h1 (Nat.cast_nonneg H) bH
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine h2.trans (qp_mono ?_ hX)
    unfold kB
    omega
  · have h1 : max Z 1 ≤ qp K₀ X := max_le bZ (one_le_qp K₀ hX)
    have h0 : (0 : ℝ) ≤ max Z 1 := zero_le_one.trans (le_max_right _ _)
    have h2 := mul_le_qp hX h1 h0 h1
    rw [sq]
    refine h2.trans (qp_mono ?_ hX)
    unfold kB
    omega
  · have h1 := mul_le_qp hX bY hY0 bY
    have h2 := mul_le_qp hX h1 (mul_nonneg hY0 hY0) h1
    have e : Y ^ 4 = Y * Y * (Y * Y) := by ring
    rw [e]
    refine h2.trans (qp_mono ?_ hX)
    unfold kB
    omega

/-- The largest dimension of a tag. -/
def dM (H : ℕ) : ℕ := ⌊Real.log ((3 * H : ℕ) : ℝ)⌋₊

/-- The active cells outside the cells of `𝒟`. -/
def ret (Act : Set (List Bool)) (𝒟 : Finset (List Bool)) : Set (List Bool) := {w | w ∈ Act ∧ ∀ v ∈ 𝒟, ¬ v <:+ w}

theorem actc_mono {A A' : Set (List Bool)} (h : A ⊆ A') : ∀ w, actc A w ≤ actc A' w
  | [] => by
    show (if ([] : List Bool) ∈ A then 1 else 0) ≤ if ([] : List Bool) ∈ A' then 1 else 0
    by_cases h1 : ([] : List Bool) ∈ A
    · rw [if_pos h1, if_pos (h h1)]
    · rw [if_neg h1]
      exact Nat.zero_le _
  | b :: w => by
    show (if b :: w ∈ A then 1 else 0) + actc A w ≤ (if b :: w ∈ A' then 1 else 0) + actc A' w
    refine Nat.add_le_add ?_ (actc_mono h w)
    by_cases h1 : b :: w ∈ A
    · rw [if_pos h1, if_pos (h h1)]
    · rw [if_neg h1]
      exact Nat.zero_le _

/-- **Proposition 6.8 on one segment.**  `K` depends only on the exponent `K₀` of the sizes `H, Q, P, M, Z, Y` and on the allowed relative length
`e` of the failing cells.  The delays `x, y` and the failing cells `𝒟` are chosen before the four arguments `z`; at every active cell
outside `𝒟` the hypotheses of the proposition hold, and the total error of the localization is at most `e^{-X} r`. -/
theorem seg_loc {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) (K₀ : ℕ) {e : ℝ} (he : 0 < e) : ∃ d1 Kn : ℕ, ∀ Kx : ℕ, ∃ K : ℕ, ∀ (X : ℝ) (H Q P M : ℕ) (Z Y : ℝ),
    0 ≤ X → 2 ≤ H → 0 < P → 1 ≤ M → 1 ≤ Y → (H : ℝ) ≤ qp K₀ X → (Q : ℝ) ≤ qp K₀ X → (P : ℝ) ≤ qp K₀ X → (M : ℝ) ≤ qp K₀ X →
    Z ≤ qp K₀ X → Y ≤ qp K₀ X → ∃ Hed : ℕ, 3 * H ≤ Hed ∧ (Hed : ℝ) ≤ qp K X ∧
      ∀ (hd : 10 ≤ dL d1 Q) (Kd : ℕ), 1 ≤ Kd → ∀ {a r : ℝ}, 0 < r → ∀ B : BCol g H Z, (∀ i w, (B.ls i w).length ≤ Q) →
        ∀ (b : ℕ) (Act : Set (List Bool)), (∀ w ∈ Act, w.length ≤ b) → (∀ w, actc Act w ≤ M) →
          ∀ W : List Bool → ℝ → ℝ → ℂ, (∀ w ∈ Act, Admissible (ca a r w) (cr r w) D₀ (W w)) →
            ∃ (x y : Fin (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd).d → Vx b (nV Q) → ℕ) (𝒟 : Finset (List Bool)),
              (∀ w ∈ 𝒟, w.length ≤ b) ∧ ∑ w ∈ 𝒟, cr r w ≤ e * r ∧
              (∀ w ∈ ret Act 𝒟, ∀ m ≤ w.length, ¬ (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd).Bad x y (sfx w m)) ∧
              ∀ (u₀ : Fin 4) (z : List Bool → Fin 4 → Vec (Ky g H Z ⊕ ℕ)), (∀ w l, z w l ∈ Fre (Ky g H Z) 0) → (∀ w l, ‖z w l‖ ≤ Y) →
                (∀ w ∈ Act, ∃ (l : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ), l ⊆ B.ls u₀ w ∧ z w u₀ = bv g H Z (ca a r w) (cr r w) u₀ l c) →
                (B.dat (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) x y a r W z (ret Act 𝒟) P).Ok Subtype.val u₀ g (3 * H) M (nV Q) D₀
                    (max Z 1 ^ 2) (nV Q) (Y ^ 4) (pM P (dL d1 Q)) ∧
                  ∃ (nn : ℕ → ℝ) (cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))), nn ((dL d1 Q) ^ 30 + 4) ≤ qp K X ∧
                    1 ≤ nn ((dL d1 Q) ^ 30 + 4) ∧
                    (∀ b w, cat w <+: cat (b :: w)) ∧ (∀ w R, (cntle Lab.rank R (cat w) : ℝ) ≤ nn R) ∧
                    (∀ w, ((cat w).length : ℝ) ≤ nn ((dL d1 Q) ^ 30 + 4)) ∧ (∀ w, ∀ c ∈ cat w, IsRes c.res ∧ c.vtx.1 ∈ B.vl w) ∧
                    (∃ τ₂ : ℝ, 0 ≤ τ₂ ∧ τ₂ * (qp Kx X * nn ((dL d1 Q) ^ 30 + 4)) ≤ 1 ∧
                      Sslot (Subtype.val : Vy (3 * H) → TagT) g (3 * H) (fun s => r * (2 : ℝ) ^ (-s)) (dM H) Hed Kd τ₂ ∧
                      (B.dat (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) x y a r W z (ret Act 𝒟) P).Mcl Subtype.val g (3 * H) (nV Q) D₀
                        (max Z 1 ^ 2) (nV Q) X Kn nn cat τ₂) ∧
                    ∀ E : Finset (List Bool), (∀ w ∈ E, w ∈ ret Act 𝒟) →
                      ∑ w ∈ E, cr r w * ‖((B.dat (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) x y a r W z (ret Act 𝒟) P).loc w
                          (cat w)).F (z w) - (B.dat (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) x y a r W z (ret Act 𝒟) P).total u₀
                            (Nat.clog 2 ((dL d1 Q) ^ 30)) w (cat w)‖ ≤ Real.exp (-X) * r := by
  obtain ⟨d1, hmark⟩ := TreeP.marking he
  obtain ⟨Kn, h68⟩ := proposition_6_8 hg D₀ (kB d1 K₀)
  refine ⟨d1, Kn, ?_⟩
  intro Kx
  obtain ⟨K₁, h68⟩ := h68 Kx
  refine ⟨K₁, ?_⟩
  intro X H Q P M Z Y hX hH hP hM hY bH bQ bP bM bZ bY
  have hB := budget_of d1 hX hM hY bH bQ bP bM bZ bY
  obtain ⟨Hed, e1, e2, h68⟩ := h68 X (3 * H) hX (by omega) hB.bH
  refine ⟨Hed, e1, e2, ?_⟩
  intro hd Kd hKd a r hr B hlen b Act hActb hact W hker
  obtain ⟨f1, f2, f3⟩ := dL_facts d1 Q
  have hvl : ∀ u, (B.vl u).length ≤ 4 * Q := fun u => B.vl_len fun i => hlen i u
  have hV1 : 1 ≤ nV Q := Nat.succ_le_succ (Nat.zero_le _)
  have hVQ : 4 * Q ≤ nV Q := Nat.le_succ _
  obtain ⟨T, hT⟩ : ∃ T, T = B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd := ⟨_, rfl⟩
  have tv : T.vl = B.vl := by rw [hT]; rfl
  have td : T.d = dL d1 Q := by rw [hT]; rfl
  have tm : T.Hm = pM P (dL d1 Q) := by rw [hT]; rfl
  have hvl' : ∀ u, (T.vl u).length ≤ nV Q := fun u => by
    rw [tv]
    exact (hvl u).trans hVQ
  obtain ⟨x, y, 𝒟, h1, h2, h3⟩ := hmark T (nV Q) b (a := a) hr (by rw [td]; exact f1) hV1 (by rw [td]; exact f3) hvl'
  have hbad : ∀ w ∈ ret Act 𝒟, ∀ m ≤ w.length, ¬ T.Bad x y (sfx w m) := fun w hw => h3 w (hActb w hw.1) hw.2
  have hbad' : ∀ w ∈ ret Act 𝒟, ¬ T.Bad x y w := fun w hw => by
    have h4 := hbad w hw w.length le_rfl
    rwa [sfx_self w le_rfl] at h4
  obtain ⟨k1, k2, _⟩ := Mask.size_hyp hV1 f3
  have hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2) := fun u => by
    rw [td]
    refine lt_of_le_of_lt ?_ k2
    exact_mod_cast hvl' u
  subst hT
  refine ⟨x, y, 𝒟, h1, h2, hbad, ?_⟩
  intro u₀ z hz hzY hgu
  have hprod : ∀ w, ∏ l, ‖z w l‖ ≤ Y ^ 4 := by
    intro w
    refine (Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => hzY w l).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  have hOk := BCol.dat_ok (B := B) (T := B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) (x := x) (y := y) (a := a) (r := r) (W := W)
    (z := z) (Act := ret Act 𝒟) (P := P) (u₀ := u₀) (M := M) (Nv := nV Q) (D₀ := D₀) (n₀ := nV Q) (Z₀ := Y ^ 4)
    (Hm := (pM P (dL d1 Q) : ℕ)) hr hP f2 hsize hbad' hz (fun w hw => by
      obtain ⟨l, c, hl, e3⟩ := hgu w hw.1
      rw [e3]
      exact bv_span tv w u₀ hl c) (fun w _ => hprod w) (fun w hw => hker w hw.1)
    (fun w _ => by
      have h4 := (B.card_I (w := w) fun i => hlen i w).trans hVQ
      exact_mod_cast h4)
    (fun w => (actc_mono (A := ret Act 𝒟) (A' := Act) (fun _ hw => hw.1) w).trans (hact w)) (fun w _ => hvl' w) rfl (le_of_eq (by
      show 20 * (P : ℝ) * ((((dL d1 Q) ^ 30 : ℕ) : ℝ) + 1) + 31 * P = ((pM P (dL d1 Q) : ℕ) : ℝ)
      unfold pM
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]))
  refine ⟨hOk, ?_⟩
  -- the instances
  haveI : Nonempty (Vy (3 * H)) := by
    refine ⟨⟨tg0, ⟨by omega, ?_, fun i _ => i.elim0⟩⟩⟩
    show ((Fintype.card (Fin 0) : ℕ) : ℝ) ≤ Real.log ((3 * H : ℕ) : ℝ)
    rw [Fintype.card_fin, Nat.cast_zero]
    exact Real.log_natCast_nonneg _
  haveI : Nonempty (ℕ × GroupData) := ⟨(0, ⟨⟨0, 0, none, 0, 0, 0, 0⟩, 0, 0, 0⟩)⟩
  exact h68 (B.dat (B.tree r (dM H) Hed Kd (pM P (dL d1 Q)) (dL d1 Q) hd) x y a r W z (ret Act 𝒟) P)
    (len := fun s => r * (2 : ℝ) ^ (-s)) (s₀ := 0) (dmax := dM H) (Kd := Kd) hOk hB hKd (fun w _ => tree_len r w)
    (fun v => by
      constructor
      · have h4 : ((Fintype.card (Fin v.1.1) : ℕ) : ℝ) ≤ Real.log ((3 * H : ℕ) : ℝ) := v.2.dim
        rw [Fintype.card_fin] at h4
        exact Nat.le_floor h4
      · intro i j
        refine (TagPath.BH_abs (v.2.height i j)).trans ?_
        exact_mod_cast e1)
    fun _ _ _ _ => rfl

end

end TrilinearHilbert.Manuscript.Sec6
