/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section09.Equation33

/-!
# Proposition 9.3: cells, ranges and parameters

## Contents

1. The label tuples as actual uses: (28) for the tuples of (33) (pp. 76-77, 87-88)
2. Proposition 9.3 on all retained cells: the data and the points (pp. 81, 87-90)
3. Proposition 9.3 on all retained cells (pp. 87-90)
4. Proposition 9.3: the finite ranges of the bins, and Proposition 8.12 for all choices (pp. 76-77, 87-90)
5. Proposition 9.3 with the finite ranges of the tests (pp. 88-90)
6. The parameters of Section 8.3 (pp. 66-67)
-/

/-!
# The label tuples as actual uses: (28) for the tuples of (33) (pp. 76-77, 87-88)

* `loc_rep`, `loc_rF`, `loc_tyF`, `loc_sigF` — the representative, the type and the size of a component depend on the cell only;
* `Uix`, **`mkU`** — the actual uses of one role at one height, type and amplitude threshold: a group, an active cell and a
  successful component of that type whose size is at least the threshold; Lemma 8.10 gives the separation `Uses.sep`;
* `use_of` — a component found at a point of an active cell is a use;
* **`reps_point`** — equation (28) at an arbitrary point `x`, for representatives read on cells which are not contained in the
  exceptional set of Proposition 8.12: the bound is transferred from a point of the shortest such cell.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-! ### Choices from equal predicates -/

theorem dch_congr {α γ : Type*} {P P' : α → Prop} (hP : P = P') {f f' : α → γ} (hf : ∀ a, P a → f a = f' a) (q : γ)
    {d₁ : Decidable (∃ a, P a)} {d₂ : Decidable (∃ a, P' a)} :
    (if H : ∃ a, P a then f H.choose else q) = if H : ∃ a, P' a then f' H.choose else q := by
  subst hP
  by_cases H : ∃ a, P a
  · rw [dif_pos H, dif_pos H]
    exact hf _ H.choose_spec
  · rw [dif_neg H, dif_neg H]

/-! ### Dependence on the cell only -/

section Local

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝔐 : MData Sc d' Prim l w} {Jm : ℕ} {δ : ℝ} {i : ℕ} {x y : ℝ}

theorem loc_typ (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (m : Fin d') :
    (𝔐.sy x).typ h i m = (𝔐.sy y).typ h i m := by
  have h1 : (𝔐.sy x).E i (h - 𝔐.lag) m = (𝔐.sy y).E i (h - 𝔐.lag) m := loc_E e (h - 𝔐.lag) m
  show (flog (((𝔐.sy x).E i (h - 𝔐.lag) m).image 𝔐.prim).card, flog ((𝔐.sy x).E i (h - 𝔐.lag) m).card) =
    (flog (((𝔐.sy y).E i (h - 𝔐.lag) m).image 𝔐.prim).card, flog ((𝔐.sy y).E i (h - 𝔐.lag) m).card)
  rw [h1]

theorem loc_pred (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (t : ℤ × ℤ) (Q : Finset (Fin d')) :
    (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h t i Q ↔ (𝔐.sy y).Pred (Kc 𝔐 Jm δ y) h t i Q := by
  have h1 : ∀ m, (𝔐.sy x).E i (h - (𝔐.sy x).lag) m = (𝔐.sy y).E i (h - (𝔐.sy y).lag) m := fun m => loc_E e (h - 𝔐.lag) m
  constructor
  · rintro ⟨m, g1, g2, g3, g4, g5⟩
    refine ⟨m, ?_, (loc_good e h m).1 g2, (loc_core e Jm δ m).1 g3, ?_, g5.trans (h1 m)⟩
    · rw [← loc_list e]
      exact g1
    · rw [← loc_typ e]
      exact g4
  · rintro ⟨m, g1, g2, g3, g4, g5⟩
    refine ⟨m, ?_, (loc_good e h m).2 g2, (loc_core e Jm δ m).2 g3, ?_, g5.trans (h1 m).symm⟩
    · rw [loc_list e]
      exact g1
    · rw [loc_typ e]
      exact g4

theorem loc_vb (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (hw : 0 < w) {j : ℕ} (hj : j ≤ i) :
    gi l w (Sc.vb j) x = gi l w (Sc.vb j) y := gi_coarse hw (Sc.vb_mono j i hj) e

theorem loc_first_le (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) {h : ℕ} {t : ℤ × ℤ} {Q : Finset (Fin d')}
    (hQ : (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h t i Q) :
    (𝔐.sy y).firstBlock (Kc 𝔐 Jm δ y) h t Q ≤ (𝔐.sy x).firstBlock (Kc 𝔐 Jm δ x) h t Q := by
  obtain ⟨h1, h2, h3⟩ := System.root_spec hQ
  exact System.firstBlock_le ((loc_pred (loc_vb e 𝔐.wpos h1) h t _).1 h2) h3

/-- **The hereditary representative depends on the cell only.** -/
theorem loc_rep [Nonempty (Fin d')] (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) {h : ℕ} {t : ℤ × ℤ} {Q : Finset (Fin d')}
    (hQ : (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h t i Q) :
    (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h t Q = (𝔐.sy y).rep (Kc 𝔐 Jm δ y) h t Q := by
  have hQ' := (loc_pred e h t Q).1 hQ
  have h1 : (𝔐.sy x).firstBlock (Kc 𝔐 Jm δ x) h t Q = (𝔐.sy y).firstBlock (Kc 𝔐 Jm δ y) h t Q :=
    le_antisymm (loc_first_le e.symm hQ') (loc_first_le e hQ)
  have h2 : (𝔐.sy y).firstBlock (Kc 𝔐 Jm δ y) h t Q ≤ i := (System.root_spec hQ').1
  have h3 : (𝔐.sy x).root (Kc 𝔐 Jm δ x) h t Q = (𝔐.sy y).root (Kc 𝔐 Jm δ y) h t Q := by
    unfold System.root
    refine dch_congr (P := fun Q' => (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h t ((𝔐.sy x).firstBlock (Kc 𝔐 Jm δ x) h t Q) Q' ∧ Q' ⊆ Q)
      (P' := fun Q' => (𝔐.sy y).Pred (Kc 𝔐 Jm δ y) h t ((𝔐.sy y).firstBlock (Kc 𝔐 Jm δ y) h t Q) Q' ∧ Q' ⊆ Q)
      (f := fun Q' => Q') (f' := fun Q' => Q') (funext fun Q' => propext ?_) (fun _ _ => rfl) Q
    rw [h1]
    exact and_congr (loc_pred (loc_vb e 𝔐.wpos h2) h t Q') Iff.rfl
  unfold System.rep
  rw [h3]

theorem loc_suc (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (F : Finset (Fin d')) :
    (fun m => m ∈ F ∧ (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m) =
      fun m => m ∈ F ∧ (𝔐.sy y).Good i h m ∧ (𝔐.sy y).Core Jm δ i m :=
  funext fun m => propext (and_congr Iff.rfl (and_congr (loc_good e h m) (loc_core e Jm δ m)))

/-- The type of a component depends on the cell only. -/
theorem loc_tyF (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) (F : Finset (Fin d')) :
    tyF 𝔐 Jm δ i h x F = tyF 𝔐 Jm δ i h y F := by
  unfold tyF
  exact dch_congr (P := fun m => m ∈ F ∧ (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m)
    (P' := fun m => m ∈ F ∧ (𝔐.sy y).Good i h m ∧ (𝔐.sy y).Core Jm δ i m) (f := fun m => (𝔐.sy x).typ h i m)
    (f' := fun m => (𝔐.sy y).typ h i m) (loc_suc e h F) (fun m _ => loc_typ e h m) (0, 0)

/-- The representative of a component depends on the cell only. -/
theorem loc_rF [Nonempty (Fin d')] (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (h : ℕ) {F : Finset (Fin d')}
    (hF : F ⊆ (𝔐.sy x).list i) : rF 𝔐 Jm δ i h x F = rF 𝔐 Jm δ i h y F := by
  unfold rF
  refine dch_congr (P := fun m => m ∈ F ∧ (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m)
    (P' := fun m => m ∈ F ∧ (𝔐.sy y).Good i h m ∧ (𝔐.sy y).Core Jm δ i m)
    (f := fun m => (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i m) ((𝔐.sy x).E i (h - 𝔐.lag) m))
    (f' := fun m => (𝔐.sy y).rep (Kc 𝔐 Jm δ y) h ((𝔐.sy y).typ h i m) ((𝔐.sy y).E i (h - 𝔐.lag) m))
    (loc_suc e h F) (fun m hm => ?_) (Classical.arbitrary (Fin d'))
  obtain ⟨g1, g2, g3⟩ := hm
  have hP : (𝔐.sy x).Pred (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i m) i ((𝔐.sy x).E i (h - 𝔐.lag) m) :=
    ⟨m, hF g1, g2, g3, rfl, rfl⟩
  show (𝔐.sy x).rep (Kc 𝔐 Jm δ x) h ((𝔐.sy x).typ h i m) ((𝔐.sy x).E i (h - 𝔐.lag) m) =
    (𝔐.sy y).rep (Kc 𝔐 Jm δ y) h ((𝔐.sy y).typ h i m) ((𝔐.sy y).E i (h - 𝔐.lag) m)
  rw [loc_rep e hP, loc_typ e h m, loc_E e (h - 𝔐.lag) m]

variable {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ}
  {hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w))}

theorem loc_coreM (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) (Q : Finset (Fin d')) :
    coreM 𝔐 Jm δ i x Q = coreM 𝔐 Jm δ i y Q := filter_congr fun m _ => loc_core e Jm δ m

/-- The size of a component depends on the cell only. -/
theorem loc_sigF (e : gi l w (Sc.vb i) x = gi l w (Sc.vb i) y) {s : ℕ} (es : gi l w s x = gi l w s y) (e₀ : ℝ)
    (β : Fin d' → ℂ) (F : Finset (Fin d')) : sigF 𝔐 hΨ Jm δ e₀ i s x β F = sigF 𝔐 hΨ Jm δ e₀ i s y β F := by
  unfold sigF
  rw [loc_list e, loc_cur e 0, es]
  exact sum_congr rfl fun D _ => by rw [loc_coreM e D]

end Local

/-! ### The uses of one role -/

section Role

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] [Nonempty (Fin d')]
  {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ}

/-- **A use**: the active cell `(s, c)` of the group `g` with the successful component `F` of type `t` and size `≥ σ2`. -/
def UseQ (𝔐g : 𝒢 → MData Sc d' Prim l w)
    (hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) (Jm : ℕ) (δ e₀ : ℝ) (bk : ℕ → ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (h : ℕ) (t : ℤ × ℤ)
    (σ2 : ℝ) (g : 𝒢) (s c : ℕ) (F : Finset (Fin d')) : Prop :=
  (s ∈ S ∧ c < 2 ^ s ∧ Ac g s c) ∧
    (∃ m₀ ∈ ((𝔐g g).sy (lpt l w s (c : ℤ))).list (bk s), F = ((𝔐g g).sy (lpt l w s (c : ℤ))).F (bk s) h m₀) ∧
      (∃ m ∈ F, ((𝔐g g).sy (lpt l w s (c : ℤ))).Good (bk s) h m ∧ ((𝔐g g).sy (lpt l w s (c : ℤ))).Core Jm δ (bk s) m) ∧
        tyF (𝔐g g) Jm δ (bk s) h (lpt l w s (c : ℤ)) F = t ∧
          σ2 ≤ sigF (𝔐g g) hΨ Jm δ e₀ (bk s) s (lpt l w s (c : ℤ))
            (β g (bk s) (gi l w (Sc.vb (bk s)) (lpt l w s (c : ℤ)))) F

/-- The index type of the uses; `Dm` bounds the depths. -/
def Uix (𝔐g : 𝒢 → MData Sc d' Prim l w)
    (hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (β : 𝒢 → ℕ → ℤ → Fin d' → ℂ) (Jm : ℕ) (δ e₀ : ℝ) (bk : ℕ → ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (Dm h : ℕ)
    (t : ℤ × ℤ) (σ2 : ℝ) : Type _ :=
  {p : 𝒢 × Fin Dm × Fin (2 ^ Dm) × Finset (Fin d') //
    UseQ 𝔐g hΨ β Jm δ e₀ bk S Ac h t σ2 p.1 p.2.1.val p.2.2.1.val p.2.2.2}

variable {𝔐g : 𝒢 → MData Sc d' Prim l w}
  {hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w))}
  {β : 𝒢 → ℕ → ℤ → Fin d' → ℂ} {Jm : ℕ} {δ e₀ : ℝ} {bk : ℕ → ℕ} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {Dm h : ℕ}
  {t : ℤ × ℤ} {σ2 : ℝ}

instance : Fintype (Uix 𝔐g hΨ β Jm δ e₀ bk S Ac Dm h t σ2) := by
  unfold Uix
  infer_instance

/-- The conditions on the blocks of the depths. -/
structure BkOk (Sc : Sched) (bk : ℕ → ℕ) (S : Finset ℕ) (nB : ℕ) : Prop where
  lt : ∀ s ∈ S, bk s < nB
  lo : ∀ s ∈ S, Sc.vb (bk s) ≤ s
  hi : ∀ s ∈ S, s ≤ Sc.tb (bk s)
  mono : ∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → bk s ≤ bk s'

/-- **The uses satisfy the conditions of Proposition 8.12**; the separation is Lemma 8.10. -/
def mkU {nB : ℕ} (hbk : BkOk Sc bk S nB) : Uses 𝔐g nB h (Uix 𝔐g hΨ β Jm δ e₀ bk S Ac Dm h t σ2) where
  grp := fun u => u.1.1
  blk := fun u => bk u.1.2.1.val
  dp := fun u => u.1.2.1.val
  cl := fun u => u.1.2.2.1.val
  rt := fun u => u.2.2.1.choose
  rep := fun u => rF (𝔐g u.1.1) Jm δ (bk u.1.2.1.val) h (lpt l w u.1.2.1.val (u.1.2.2.1.val : ℤ)) u.1.2.2.2
  blk_lt := fun u => hbk.lt _ u.2.1.1
  lo := fun u => hbk.lo _ u.2.1.1
  hi := fun u => hbk.hi _ u.2.1.1
  cl_lt := fun u => u.2.1.2.1
  mono := fun u u' hu => hbk.mono _ u.2.1.1 _ u'.2.1.1 hu
  mem := fun u => u.2.2.1.choose_spec.1
  uniq := by
    rintro ⟨⟨g, s, c, F⟩, hu⟩ ⟨⟨g', s', c', F'⟩, hu'⟩ e1 e2 e3 e4
    have e1' : g = g' := e1
    have e3' : s = s' := Fin.ext e3
    have e4' : c = c' := Fin.ext e4
    subst e1'
    subst e3'
    subst e4'
    obtain ⟨_, ⟨m₀, _, k1⟩, k2, _⟩ := hu
    obtain ⟨_, ⟨m₀', _, k1'⟩, k2', _⟩ := hu'
    have e2' : rF (𝔐g g) Jm δ (bk s.val) h (lpt l w s.val (c.val : ℤ)) F =
        rF (𝔐g g) Jm δ (bk s.val) h (lpt l w s.val (c.val : ℤ)) F' := e2
    have e5 : F = F' := by
      have g1 : F = ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).F (bk s.val) h m₀ := k1
      have g1' : F' = ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).F (bk s.val) h m₀' := k1'
      have g2 : ∃ m ∈ F, ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Good (bk s.val) h m ∧
          ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Core Jm δ (bk s.val) m := k2
      have g2' : ∃ m ∈ F', ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Good (bk s.val) h m ∧
          ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Core Jm δ (bk s.val) m := k2'
      rw [g1] at g2
      rw [g1'] at g2'
      have g3 := rep_comp (𝔐g g) g2
      have g3' := rep_comp (𝔐g g) g2'
      rw [← g1] at g3
      rw [← g1'] at g3'
      rw [← g3, ← g3', e2']
    subst e5
    rfl
  sep := by
    intro u u' hG hb hne x _ hx hx' m hm m' hm'
    obtain ⟨⟨g, s, c, F⟩, hu⟩ := u
    obtain ⟨⟨g', s', c', F'⟩, hu'⟩ := u'
    have hG' : g = g' := hG
    subst hG'
    have ex : gi l w s.val x = (c.val : ℤ) := hx
    have ex' : gi l w s'.val x = (c'.val : ℤ) := hx'
    have hw := (𝔐g g).wpos
    -- one use read at the point `x`
    have key : ∀ (s : Fin Dm) (c : Fin (2 ^ Dm)) (F : Finset (Fin d'))
        (hv : UseQ 𝔐g hΨ β Jm δ e₀ bk S Ac h t σ2 g s.val c.val F), gi l w s.val x = (c.val : ℤ) →
        ∃ a, a ∈ ((𝔐g g).sy x).list (bk s.val) ∧ ((𝔐g g).sy x).Good (bk s.val) h a ∧ Kc (𝔐g g) Jm δ x (bk s.val) a ∧
          ((𝔐g g).sy x).typ h (bk s.val) a = t ∧
          rF (𝔐g g) Jm δ (bk s.val) h (lpt l w s.val (c.val : ℤ)) F = ((𝔐g g).sy x).rep (Kc (𝔐g g) Jm δ x) h t
            (((𝔐g g).sy x).E (bk s.val) (h - (𝔐g g).lag) a) ∧
          ((𝔐g g).sy x).F (bk s.val) h hv.2.1.choose = ((𝔐g g).sy x).F (bk s.val) h a := by
      intro s c F hv hsx
      have hs : s.val ∈ S := hv.1.1
      have e0 : gi l w s.val (lpt l w s.val (c.val : ℤ)) = gi l w s.val x := by rw [gi_lpt hw, hsx]
      have e1 : gi l w (Sc.vb (bk s.val)) (lpt l w s.val (c.val : ℤ)) = gi l w (Sc.vb (bk s.val)) x :=
        gi_coarse hw (hbk.lo _ hs) e0
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = hv.2.1.choose := ⟨_, rfl⟩
      have k1 : m₀ ∈ ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).list (bk s.val) := by
        rw [hm₀]
        exact hv.2.1.choose_spec.1
      have k2 : F = ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).F (bk s.val) h m₀ := by
        rw [hm₀]
        exact hv.2.1.choose_spec.2
      have k3 := hv.2.2.1
      have k4 := hv.2.2.2.1
      have k5 : F ⊆ ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).list (bk s.val) := by
        rw [k2]
        exact fun y hy => (mem_comp.1 hy).1
      have k6 := loc_rF (Jm := Jm) (δ := δ) e1 h k5
      have k7 : F = ((𝔐g g).sy x).F (bk s.val) h m₀ := k2.trans (loc_F e1 h m₀)
      rw [loc_tyF e1] at k4
      have k8 : ∃ m ∈ ((𝔐g g).sy x).F (bk s.val) h m₀, ((𝔐g g).sy x).Good (bk s.val) h m ∧
          ((𝔐g g).sy x).Core Jm δ (bk s.val) m := by
        obtain ⟨m, q1, q2, q3⟩ := k3
        rw [k7] at q1
        exact ⟨m, q1, (loc_good e1 h m).1 q2, (loc_core e1 Jm δ m).1 q3⟩
      obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := suc_data (𝔐g g) k8
      rw [← k7, k4] at a5 a6
      refine ⟨a, a2, a3, a4, a5, k6.trans a6, ?_⟩
      rw [← hm₀]
      exact comp_eq (mem_comp.1 a1).2
    obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := key s c F hu ex
    obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := key s' c' F' hu' ex'
    have hm1 : m ∈ ((𝔐g g).sy x).F (bk s.val) h hu.2.1.choose := hm
    have hm1' : m' ∈ ((𝔐g g).sy x).F (bk s'.val) h hu'.2.1.choose := hm'
    rw [a6] at hm1
    rw [b6] at hm1'
    have hne' : rF (𝔐g g) Jm δ (bk s.val) h (lpt l w s.val (c.val : ℤ)) F ≠
        rF (𝔐g g) Jm δ (bk s'.val) h (lpt l w s'.val (c'.val : ℤ)) F' := hne
    rw [a5, b5] at hne'
    exact System.rep_nonadjacent (K := Kc (𝔐g g) Jm δ x) hb a1 b1 a2 b2 a3 b3 a4 b4 hne' m hm1 m' hm1'

/-- **A component found at a point of an active cell is a use.** -/
theorem use_of {nB : ℕ} (hw : 0 < w) (hbk : BkOk Sc bk S nB) (hDm : ∀ s ∈ S, s < Dm)
    (hAc : ∀ g s c, Ac g s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c') {g : 𝒢} {s : ℕ} (hs : s ∈ S) {x : ℝ}
    (hx : Ac g s (gi l w s x)) {m₀ : Fin d'} (hm₀ : m₀ ∈ ((𝔐g g).sy x).list (bk s)) {F : Finset (Fin d')}
    (hF : F = ((𝔐g g).sy x).F (bk s) h m₀)
    (hsuc : ∃ m ∈ F, ((𝔐g g).sy x).Good (bk s) h m ∧ ((𝔐g g).sy x).Core Jm δ (bk s) m)
    (hty : tyF (𝔐g g) Jm δ (bk s) h x F = t)
    (hσ : σ2 ≤ sigF (𝔐g g) hΨ Jm δ e₀ (bk s) s x (β g (bk s) (gi l w (Sc.vb (bk s)) x)) F) :
    ∃ u : Uix 𝔐g hΨ β Jm δ e₀ bk S Ac Dm h t σ2, (mkU (hΨ := hΨ) (β := β) (e₀ := e₀) (Ac := Ac) hbk).dp u = s ∧
      gi l w s x = (mkU (hΨ := hΨ) (β := β) (e₀ := e₀) (Ac := Ac) hbk).cl u ∧
        (mkU (hΨ := hΨ) (β := β) (e₀ := e₀) (Ac := Ac) hbk).grp u = g ∧
          (mkU (hΨ := hΨ) (β := β) (e₀ := e₀) (Ac := Ac) hbk).rep u = rF (𝔐g g) Jm δ (bk s) h x F := by
  obtain ⟨c, hc1, hc2⟩ := hAc g s _ hx
  have hsD := hDm s hs
  have hcD : c < 2 ^ Dm := hc1.trans_le (Nat.pow_le_pow_right two_pos hsD.le)
  have e0 : gi l w s x = gi l w s (lpt l w s (c : ℤ)) := by rw [gi_lpt hw, hc2]
  have e1 : gi l w (Sc.vb (bk s)) x = gi l w (Sc.vb (bk s)) (lpt l w s (c : ℤ)) := gi_coarse hw (hbk.lo _ hs) e0
  have hFl : F ⊆ ((𝔐g g).sy x).list (bk s) := by
    rw [hF]
    exact fun y hy => (mem_comp.1 hy).1
  have hQ : UseQ 𝔐g hΨ β Jm δ e₀ bk S Ac h t σ2 g s c F := by
    refine ⟨⟨hs, hc1, ?_⟩, ⟨m₀, ?_, hF.trans (loc_F e1 h m₀)⟩, ?_, ?_, ?_⟩
    · rw [← hc2]
      exact hx
    · rw [← loc_list e1]
      exact hm₀
    · obtain ⟨m, q1, q2, q3⟩ := hsuc
      exact ⟨m, q1, (loc_good e1 h m).1 q2, (loc_core e1 Jm δ m).1 q3⟩
    · rw [← loc_tyF e1]
      exact hty
    · rw [← loc_sigF e1 e0, ← e1]
      exact hσ
  exact ⟨⟨(g, ⟨s, hsD⟩, ⟨c, hcD⟩, F), hQ⟩, rfl, hc2, rfl, (loc_rF e1 h hFl).symm⟩

/-- **Equation (28) at a point `x`.**  `E` is the exceptional set of Proposition 8.12.  The representatives `R g` are read on
active cells through `x` not contained in `E`; the bound at a point of the shortest of these cells outside `E` applies. -/
theorem reps_point {nB : ℕ} (hw : 0 < w) (hbk : BkOk Sc bk S nB) (hDm : ∀ s ∈ S, s < Dm)
    (hAc : ∀ g s c, Ac g s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c') {E : Set ℝ} {e : ℤ} {C : ℝ} (hC : 0 ≤ C) {NT : ℕ}
    (hNT : ∀ y, (univ.filter fun p : 𝒢 × Fin d' => ∃ s ∈ S, Ac p.1 s (gi l w s y) ∧
      p.2 ∈ ((𝔐g p.1).sy y).list (bk s)).card ≤ NT)
    (hE : ∀ y ∉ E, (((univ.filter fun u => gi l w
        ((mkU (𝔐g := 𝔐g) (hΨ := hΨ) (β := β) (Jm := Jm) (δ := δ) (e₀ := e₀) (Ac := Ac) (Dm := Dm) (h := h) (t := t)
          (σ2 := σ2) hbk).dp u) y =
        (mkU (𝔐g := 𝔐g) (hΨ := hΨ) (β := β) (Jm := Jm) (δ := δ) (e₀ := e₀) (Ac := Ac) (Dm := Dm) (h := h) (t := t)
          (σ2 := σ2) hbk).cl u).image fun u =>
        ((mkU (𝔐g := 𝔐g) (hΨ := hΨ) (β := β) (Jm := Jm) (δ := δ) (e₀ := e₀) (Ac := Ac) (Dm := Dm) (h := h) (t := t)
          (σ2 := σ2) hbk).grp u,
        (mkU (𝔐g := 𝔐g) (hΨ := hΨ) (β := β) (Jm := Jm) (δ := δ) (e₀ := e₀) (Ac := Ac) (Dm := Dm) (h := h) (t := t)
          (σ2 := σ2) hbk).rep u)).card : ℝ) ≤ C / tw (e : ℝ) ^ 2)
    (x : ℝ) (R : 𝒢 → Finset (Fin d'))
    (hR : ∀ g, ∀ a ∈ R g, ∃ s ∈ S, Ac g s (gi l w s x) ∧ ¬ (cS l w s (gi l w s x) ⊆ E) ∧
      ∃ m₀ ∈ ((𝔐g g).sy x).list (bk s), ∃ F, F = ((𝔐g g).sy x).F (bk s) h m₀ ∧
        (∃ m ∈ F, ((𝔐g g).sy x).Good (bk s) h m ∧ ((𝔐g g).sy x).Core Jm δ (bk s) m) ∧
          tyF (𝔐g g) Jm δ (bk s) h x F = t ∧
            σ2 ≤ sigF (𝔐g g) hΨ Jm δ e₀ (bk s) s x (β g (bk s) (gi l w (Sc.vb (bk s)) x)) F ∧
              rF (𝔐g g) Jm δ (bk s) h x F = a) :
    ∑ g, ((R g).card : ℝ) ≤ min (NT : ℝ) (C * tw (-2 * (e : ℝ))) := by
  obtain ⟨𝔘, h𝔘⟩ : ∃ 𝔘, 𝔘 = mkU (𝔐g := 𝔐g) (hΨ := hΨ) (β := β) (Jm := Jm) (δ := δ) (e₀ := e₀) (Ac := Ac) (Dm := Dm) (h := h)
    (t := t) (σ2 := σ2) hbk := ⟨_, rfl⟩
  rw [← h𝔘] at hE
  -- the depths of the cells which are used
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.filter fun s => ¬ (cS l w s (gi l w s x) ⊆ E) := ⟨_, rfl⟩
  by_cases hne : S'.Nonempty
  swap
  · -- no cell
    have h1 : ∀ g, R g = ∅ := by
      intro g
      refine eq_empty_of_forall_notMem fun a ha => hne ?_
      obtain ⟨s, hs, _, h2, _⟩ := hR g a ha
      rw [hS']
      exact ⟨s, mem_filter.2 ⟨hs, h2⟩⟩
    have h2 : ∑ g, ((R g).card : ℝ) = 0 := sum_eq_zero fun g _ => by rw [h1 g, card_empty, Nat.cast_zero]
    rw [h2]
    exact le_min (Nat.cast_nonneg _) (mul_nonneg hC (tw_pos _).le)
  -- a point of the shortest cell
  obtain ⟨sm, hsm1, hsm2⟩ := S'.exists_max_image (fun s => s) hne
  rw [hS'] at hsm1
  obtain ⟨hsmS, hsmE⟩ := mem_filter.1 hsm1
  obtain ⟨y, hy1, hy2⟩ := Set.not_subset.1 hsmE
  have hy3 : gi l w sm y = gi l w sm x := hy1
  refine reps_28 (𝔘 := 𝔘) (x := y) (hNT y) (fun u hu => ?_) (hE y hy2) univ R fun g _ a ha => ?_
  · -- a representative is an available mode
    obtain ⟨⟨g, s, c, F⟩, hq⟩ := u
    rw [h𝔘] at hu ⊢
    have hu' : gi l w s.val y = (c.val : ℤ) := hu
    have e0 : gi l w s.val (lpt l w s.val (c.val : ℤ)) = gi l w s.val y := by rw [gi_lpt hw, hu']
    have e1 : gi l w (Sc.vb (bk s.val)) (lpt l w s.val (c.val : ℤ)) = gi l w (Sc.vb (bk s.val)) y :=
      gi_coarse hw (hbk.lo _ hq.1.1) e0
    refine mem_filter.2 ⟨mem_univ _, s.val, hq.1.1, ?_, ?_⟩
    · show Ac g s.val (gi l w s.val y)
      rw [hu']
      exact hq.1.2.2
    · show rF (𝔐g g) Jm δ (bk s.val) h (lpt l w s.val (c.val : ℤ)) F ∈ ((𝔐g g).sy y).list (bk s.val)
      obtain ⟨_, ⟨m₀, k1, k2⟩, k3, _⟩ := hq
      have k2' : F = ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).F (bk s.val) h m₀ := k2
      have k3' : ∃ m ∈ F, ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Good (bk s.val) h m ∧
          ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Core Jm δ (bk s.val) m := k3
      rw [← loc_list e1, k2']
      rw [k2'] at k3'
      obtain ⟨m, q1, q2, q3⟩ := k3'
      rw [rF_eq q1 q2 q3]
      have hP : ((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).Pred (Kc (𝔐g g) Jm δ (lpt l w s.val (c.val : ℤ))) h
          (((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).typ h (bk s.val) m) (bk s.val)
            (((𝔐g g).sy (lpt l w s.val (c.val : ℤ))).E (bk s.val) (h - (𝔐g g).lag) m) :=
        ⟨m, (mem_comp.1 q1).1, q2, q3, rfl, rfl⟩
      exact (mem_comp.1 (System.rep_mem hP)).1
  · obtain ⟨s, hs, h1, h2, m₀, h3, F, h4, h5, h6, h7, h8⟩ := hR g a ha
    have hss : s ≤ sm := hsm2 s (by rw [hS']; exact mem_filter.2 ⟨hs, h2⟩)
    have hsy : gi l w s y = gi l w s x := gi_coarse hw hss hy3
    obtain ⟨u, u1, u2, u3, u4⟩ := use_of (hΨ := hΨ) (β := β) (e₀ := e₀) (Dm := Dm) hw hbk hDm hAc hs h1 h3 h4 h5 h6 h7
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [h𝔘, u1, hsy]
      exact u2
    · rw [h𝔘]
      exact u3
    · rw [h𝔘, u4]
      exact h8

end Role

end

end TrilinearHilbert.Manuscript.Core

/-!
# Proposition 9.3 on all retained cells: the data and the points (pp. 81, 87-90)

* `RoleD`, `GData` — the mode data of the four roles for all groups, the gauges, the actual depths and the active cells;
* **`GData.Ok`** — the conditions on the data and the parameters, those of Section 8 and of the frequency tests;
* `GData.core4`, `GData.core3` — the hypotheses of `core33` and `core33_three` at a point of an active cell;
* `GData.am` — the amplitudes `2 σ_F`; `am_low` — the amplitude bin gives the threshold of a use;
* `Occ` — a representative which is read at a point; `occ4`, `occ3` — the label tuples consist of such representatives;
* `GData.Top` — the conclusion of Proposition 8.12 for all choices; **`occ_28`** — equation (28) for the label tuples.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-- **The mode data of one role** for all groups, with the frozen coefficients on the pre-cells. -/
structure RoleD (Sc : Sched) (d' : ℕ) (Prim : Type*) (l w : ℝ) (𝒢 : Type*) where
  𝔐 : 𝒢 → MData Sc d' Prim l w
  birth : Fin d' → Set ℝ
  φ : ℝ → Fin d' → ℂ
  α : Fin d' → ℝ
  hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w))
  β : 𝒢 → ℕ → ℤ → Fin d' → ℂ

/-- **The data of the four roles**: gauges, truncated Fourier series, actual depths `S` with their blocks `bk`, active cells. -/
structure GData (Sc : Sched) (d' : ℕ) (Prim : Type*) (l w : ℝ) (𝒢 : Type*) where
  rl : Fin 4 → RoleD Sc d' Prim l w 𝒢
  dg : 𝒢 → ℕ
  gau : ∀ g, Gau (dg g)
  fo : ∀ g, (Fin 4 → Fin (dg g) → ℝ) → Fou (dg g)
  bk : ℕ → ℕ
  S : Finset ℕ
  Ac : 𝒢 → ℕ → ℤ → Prop
  Jm : ℕ
  lag : ℕ
  A₀ : ℕ
  δ : ℝ
  e₀ : ℝ
  Ξ : ℝ
  /-- the box of the frequencies at each height -/
  B : ℕ → ℝ
  U : ℝ
  /-- the threshold of the amplitudes and of the shells -/
  τ : ℝ

/-- The numerical budgets. -/
structure Bud where
  nB : ℕ
  N : ℕ
  dm : ℕ
  Bn : ℕ
  Hh : ℕ
  W : ℝ
  Dc : ℝ
  δc : ℝ
  X : ℝ
  e : ℝ
  e' : ℝ
  N₀ : ℝ
  Cf : ℝ
  ε : ℝ
  ε' : ℝ
  T : ℝ
  /-- the resolution box at each height -/
  Qb : ℕ → ℝ

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*}

/-- The coefficients of a role on the pre-cell of `x`. -/
def GData.co (𝒟 : GData Sc d' Prim l w 𝒢) (g : 𝒢) (s : ℕ) (x : ℝ) (j : Fin 4) : Fin d' → ℂ :=
  (𝒟.rl j).β g (𝒟.bk s) (gi l w (Sc.vb (𝒟.bk s)) x)

/-- **The amplitude** `2 σ_F` of a component at the actual depth `s`. -/
def GData.am (𝒟 : GData Sc d' Prim l w 𝒢) (g : 𝒢) (s : ℕ) (x : ℝ) (j : Fin 4) (F : Finset (Fin d')) : ℝ :=
  Real.sqrt (4 * sigF ((𝒟.rl j).𝔐 g) (𝒟.rl j).hΨ 𝒟.Jm 𝒟.δ 𝒟.e₀ (𝒟.bk s) s x (𝒟.co g s x j) F)

/-- **The conditions on the data and the parameters.** -/
structure GData.Ok (𝒟 : GData Sc d' Prim l w 𝒢) (𝔅 : Bud) (𝓑 : Finset Band) : Prop where
  w0 : 0 < w
  bkO : BkOk Sc 𝒟.bk 𝒟.S 𝔅.nB
  rg : ∀ g s c, 𝒟.Ac g s c → s ∈ 𝒟.S ∧ ∃ c' : ℕ, c' < 2 ^ s ∧ c = c'
  -- the mode data
  ana : ∀ j g, MAna ((𝒟.rl j).𝔐 g) (𝒟.rl j).birth (𝒟.rl j).φ (𝒟.rl j).α 𝔅.nB 𝔅.N 𝔅.W 𝔅.Dc 𝔅.δc
  sm : ∀ j g, (2 * 𝔅.Dc / ((𝒟.rl j).𝔐 g).Xi + 𝔅.δc) * (𝔅.N * (𝔅.N * 𝔅.W)) ≤ 1
  dim : ∀ j g, ∃ hd : ((𝒟.rl j).𝔐 g).dim = 𝒟.dg g, ∀ q, (𝒟.gau g).ϑ (Fin.cast hd q) = ((𝒟.rl j).𝔐 g).theta q
  lagE : ∀ j g, ((𝒟.rl j).𝔐 g).lag = 𝒟.lag
  A0E : ∀ j g, ((𝒟.rl j).𝔐 g).A0 = 𝒟.A₀
  XiE : ∀ j g, ((𝒟.rl j).𝔐 g).Xi = 𝒟.Ξ
  mφ : ∀ j m, Measurable fun y => (𝒟.rl j).φ y m
  at4 : ∀ j g s x, 𝒟.Ac g s (gi l w s x) → ∀ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ∀ y, (𝒟.rl j).φ y m =
    atom ((𝒟.gau g).ζ j) ((𝒟.gau g).χ j) (((𝒟.rl j).𝔐 g).slope m) (((𝒟.rl j).𝔐 g).offset m) y
  -- the density of the bad heights
  δ0 : 0 < 𝒟.δ
  δ1 : 𝒟.δ ≤ 1 / 16
  J2 : 2 ≤ 𝒟.Jm
  δs : 8 * 𝒟.δ < 1
  sm4 : (4 : ℝ) * (2 * 𝒟.δ) ^ ((1 : ℝ) / 4) ≤ 1 / 2
  sm3 : (3 : ℝ) * (2 * 𝒟.δ) ^ ((1 : ℝ) / 3) ≤ 1 / 2
  -- the gauges and their Fourier series, uniformly in the offsets
  gO : ∀ g, (𝒟.gau g).Ok 𝔅.X
  gδ : ∀ g, 8 * (𝒟.gau g).δ * 𝒟.dg g ≤ 1
  gδ4 : ∀ g, (𝒟.gau g).δ ≤ 1 / 4
  fO : ∀ g, ∀ ρ : Fin 4 → Fin (𝒟.dg g) → ℝ, (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
    (𝒟.fo g ρ).Ok { 𝒟.gau g with ρ := ρ } 𝔅.e 𝔅.N₀ 𝔅.Cf
  Cf1 : 1 ≤ 𝔅.Cf
  N00 : 0 ≤ 𝔅.N₀
  ee0 : 0 ≤ 𝔅.e
  ep0 : 0 ≤ 𝔅.e'
  ee : 𝔅.e + 𝔅.e' ≤ 1
  -- the pre-lag and the boxes
  pre : ∀ s ∈ 𝒟.S, 2 * Real.pi * (𝔅.N * (𝒟.Ξ / gs w (Sc.vb (𝒟.bk s))) * gs w s +
    𝒟.Ξ / 8 * (gs w s / gs w (Sc.vb (𝒟.bk s))) ^ 2) ≤ 𝔅.e'
  box : ∀ g, ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 16 * ((𝒟.gau g).Q0 * 6 ^ (h - 𝒟.lag) * 𝔅.N₀ + 𝔅.N * (𝒟.A₀ : ℝ) ^ (h - 𝒟.lag + 1)) ≤ 𝒟.B h
  ε0 : 0 ≤ 𝔅.ε
  U1 : 1 ≤ 𝒟.U
  τ0 : 0 < 𝒟.τ
  gap : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ j g s x, 𝒟.Ac g s (gi l w s x) → ∀ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s),
    (((𝒟.rl j).𝔐 g).sy x).Good (𝒟.bk s) h m → ∃ (k : ℕ) (pr : (Fin (𝒟.dg g) → ℤ) →ₗ[ℤ] (Fin k → ℤ)),
      Freq.Gap pr (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h + 𝒟.B h) 𝔅.ε (2 * 𝒟.U)
  -- the precision
  h1 : 2 * Real.pi * 𝔅.ε ≤ 𝔅.ε'
  h2 : 1 / (2 * 𝒟.U) ≤ 𝔅.ε'
  h3 : 𝔅.e + 𝔅.e' ≤ 𝔅.ε'
  h4 : (2 * 𝔅.ε' ^ 2 + 𝔅.ε') * (𝔅.Cf ^ 2 * 𝔅.N) ≤ 4 * 𝒟.e₀
  e00 : 0 ≤ 𝒟.e₀
  -- the conditions of Proposition 9.2 on the label tuples
  exh : ∀ j g s x, 𝒟.Ac g s (gi l w s x) → ∀ q, ¬ ((𝒟.rl j).𝔐 g).exc (𝒟.bk s) q → ∃ (κ : ℕ) (θv : Fin κ → ℝ),
    Tiny.sepC (Fin κ ⊕ Fin (𝒟.dg g)) 𝔅.Hh ≤ 𝔅.T ∧ Tiny.Gap 𝔅.Hh 𝔅.T (gs w (Sc.vb (𝒟.bk s))) (gs w (Sc.tb (𝒟.bk s)))
      (Sum.elim θv (𝒟.gau g).ϑ)
  T0 : 0 < 𝔅.T
  hH : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 6 ^ (h - 𝒟.lag) * 36 ≤ 𝔅.Hh
  B1 : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 1 ≤ 𝒟.B h
  BH : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 𝒟.B h ≤ 𝔅.Hh
  QH : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 𝔅.Qb h ≤ 𝔅.Hh
  μT : ∀ b ∈ 𝓑, 1000 < muB b * 𝔅.T
  νT : ∀ b ∈ 𝓑, 1000 * (4 * nuB b) < 𝔅.T
  lg : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, h - 𝒟.lag + 2 ≤ h
  QE : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 6 ^ (h - (h - 𝒟.lag + 2)) * 𝔅.Qb h ≤ (𝒟.A₀ : ℝ) ^ (h + 1)
  dgm : ∀ g, 𝒟.dg g ≤ 𝔅.dm
  Bn1 : 1 ≤ 𝔅.Bn
  BB : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 4 * 𝒟.B h ≤ 𝔅.Bn
  BQ : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 288 * 𝒟.B h ≤ 𝔅.Qb h
  νΞ : ∀ b ∈ 𝓑, 8 * nuB b ≤ 𝒟.Ξ / 2
  ΛΞ : ∀ b ∈ 𝓑, 6 * (2 : ℝ) ^ b.2.2 + 2 * nuB b ≤ 𝒟.Ξ / 2

section Points

variable {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} {𝓑 : Finset Band}

/-- A cell of the root lies in the root. -/
theorem root_of (hw : 0 < w) {s c : ℕ} (hc : c < 2 ^ s) {x : ℝ} (hx : gi l w s x = (c : ℤ)) : x ∈ Ro l w :=
  Modes.cell_root hw (lpt_root hw hc) (gi_lpt hw s (c : ℤ)) hx

theorem GData.Ok.xR (H : 𝒟.Ok 𝔅 𝓑) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝒟.Ac g s (gi l w s x)) : x ∈ Ro l w := by
  obtain ⟨_, c, h1, h2⟩ := H.rg g s _ hx
  exact root_of H.w0 h1 h2

variable [Nonempty (Fin d')]

/-- **The hypotheses of `core33`** at a point of an active cell. -/
theorem GData.Ok.core4 (H : 𝒟.Ok 𝔅 𝓑) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝒟.Ac g s (gi l w s x)) :
    Core4 (fun j => (𝒟.rl j).𝔐 g) (fun j => (𝒟.rl j).birth) (fun j => (𝒟.rl j).φ) (fun j => (𝒟.rl j).α) (𝒟.gau g) 𝔅.nB 𝔅.N
      𝒟.lag 𝒟.A₀ 𝔅.W 𝔅.Dc 𝔅.δc 𝒟.Ξ 𝒟.Jm 𝒟.δ (𝒟.bk s) s x where
  ana := fun j => H.ana j g
  sm := fun j => H.sm j g
  dim := fun j => H.dim j g
  lagE := fun j => H.lagE j g
  A0E := fun j => H.A0E j g
  XiE := fun j => H.XiE j g
  iB := H.bkO.lt s (H.rg g s _ hx).1
  vs := H.bkO.lo s (H.rg g s _ hx).1
  st := H.bkO.hi s (H.rg g s _ hx).1
  xR := H.xR hx
  mφ := fun j => H.mφ j
  at4 := fun j => H.at4 j g s x hx
  δ0 := H.δ0
  δ1 := H.δ1
  J2 := H.J2

/-- **The hypotheses of `core33_three`** at a point of an active cell. -/
theorem GData.Ok.core3 (H : 𝒟.Ok 𝔅 𝓑) (o : Fin 4) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝒟.Ac g s (gi l w s x)) :
    Core3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (fun k => (𝒟.rl (o.succAbove k)).birth)
      (fun k => (𝒟.rl (o.succAbove k)).φ) (fun k => (𝒟.rl (o.succAbove k)).α) (𝒟.gau g) o 𝔅.nB 𝔅.N 𝒟.lag 𝒟.A₀ 𝔅.W 𝔅.Dc 𝔅.δc
      𝒟.Ξ 𝒟.Jm 𝒟.δ (𝒟.bk s) s x where
  ana := fun k => H.ana (o.succAbove k) g
  sm := fun k => H.sm (o.succAbove k) g
  dim := fun k => H.dim (o.succAbove k) g
  lagE := fun k => H.lagE (o.succAbove k) g
  A0E := fun k => H.A0E (o.succAbove k) g
  XiE := fun k => H.XiE (o.succAbove k) g
  iB := H.bkO.lt s (H.rg g s _ hx).1
  vs := H.bkO.lo s (H.rg g s _ hx).1
  st := H.bkO.hi s (H.rg g s _ hx).1
  xR := H.xR hx
  mφ := fun k => H.mφ (o.succAbove k)
  at4 := fun k => H.at4 (o.succAbove k) g s x hx
  δ0 := H.δ0
  δ1 := H.δ1
  J2 := H.J2

/-! ### The amplitude bins and the uses -/

theorem GData.am_nonneg (𝒟 : GData Sc d' Prim l w 𝒢) (g : 𝒢) (s : ℕ) (x : ℝ) (j : Fin 4) (F : Finset (Fin d')) :
    0 ≤ 𝒟.am g s x j F := Real.sqrt_nonneg _

/-- The amplitude bin `2^e` of a component gives `σ_F² ≥ 2^{2e}/4`. -/
theorem am_low (he₀ : 0 ≤ 𝒟.e₀) {g : 𝒢} {s : ℕ} {x : ℝ} {j : Fin 4} {F : Finset (Fin d')} {e : ℤ} (hp : 0 < 𝒟.am g s x j F)
    (he : bx (𝒟.am g s x j F) = e) : tw (e : ℝ) ^ 2 / 4 ≤
      sigF ((𝒟.rl j).𝔐 g) (𝒟.rl j).hΨ 𝒟.Jm 𝒟.δ 𝒟.e₀ (𝒟.bk s) s x (𝒟.co g s x j) F := by
  have h1 := (bin_exp hp).1
  rw [he] at h1
  have h2 := pow_le_pow_left₀ (tw_pos _).le h1 2
  have h3 : 𝒟.am g s x j F ^ 2 =
      4 * sigF ((𝒟.rl j).𝔐 g) (𝒟.rl j).hΨ 𝒟.Jm 𝒟.δ 𝒟.e₀ (𝒟.bk s) s x (𝒟.co g s x j) F :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (sigF_nonneg he₀ _ _ _ _ _))
  rw [h3] at h2
  linarith

/-- A cell which is active for the group and not contained in the exceptional set. -/
def GData.ret (𝒟 : GData Sc d' Prim l w 𝒢) (E : Set ℝ) (x : ℝ) (g : 𝒢) (s : ℕ) : Prop :=
  𝒟.Ac g s (gi l w s x) ∧ ¬ (cS l w s (gi l w s x) ⊆ E)

/-- **The mode `a` is the representative of a component read at `x`** in the role `j`, at the height `h`, of the type `t` and in
the amplitude bin `e`, on a retained cell. -/
def Occ (𝒟 : GData Sc d' Prim l w 𝒢) (E : Set ℝ) (x : ℝ) (j : Fin 4) (h : ℕ) (t : ℤ × ℤ) (e : ℤ) (g : 𝒢) (a : Fin d') : Prop :=
  ∃ s, 𝒟.ret E x g s ∧ ∃ m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ∃ F, F = (((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀ ∧
    (∃ m ∈ F, (((𝒟.rl j).𝔐 g).sy x).Good (𝒟.bk s) h m ∧ (((𝒟.rl j).𝔐 g).sy x).Core 𝒟.Jm 𝒟.δ (𝒟.bk s) m) ∧
      tyF ((𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) h x F = t ∧
        tw (e : ℝ) ^ 2 / 4 ≤ sigF ((𝒟.rl j).𝔐 g) (𝒟.rl j).hΨ 𝒟.Jm 𝒟.δ 𝒟.e₀ (𝒟.bk s) s x (𝒟.co g s x j) F ∧
          rF ((𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) h x F = a

/-- **The conclusion of Proposition 8.12** for one role, height, type and amplitude threshold: outside `E` the number of pairs of
a group and a representative is at most `Cp 2^{-2e}`; and at most `NT` modes are available on a path. -/
structure GData.Top [Fintype 𝒢] (𝒟 : GData Sc d' Prim l w 𝒢) (nB : ℕ) (hbk : BkOk Sc 𝒟.bk 𝒟.S nB) (Dm : ℕ) (E : Set ℝ)
    (Cp : ℝ) (NT : ℕ) (j : Fin 4) (h : ℕ) (t : ℤ × ℤ) (e : ℤ) : Prop where
  Dmb : ∀ s ∈ 𝒟.S, s < Dm
  C0 : 0 ≤ Cp
  nt : ∀ y, (univ.filter fun p : 𝒢 × Fin d' => ∃ s ∈ 𝒟.S, 𝒟.Ac p.1 s (gi l w s y) ∧
    p.2 ∈ (((𝒟.rl j).𝔐 p.1).sy y).list (𝒟.bk s)).card ≤ NT
  cnt : ∀ y ∉ E, (((univ.filter fun u => gi l w
      ((mkU (𝔐g := (𝒟.rl j).𝔐) (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac)
        (Dm := Dm) (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hbk).dp u) y =
      (mkU (𝔐g := (𝒟.rl j).𝔐) (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac)
        (Dm := Dm) (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hbk).cl u).image fun u =>
      ((mkU (𝔐g := (𝒟.rl j).𝔐) (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac)
        (Dm := Dm) (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hbk).grp u,
      (mkU (𝔐g := (𝒟.rl j).𝔐) (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac)
        (Dm := Dm) (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) hbk).rep u)).card : ℝ) ≤ Cp / tw (e : ℝ) ^ 2

/-- **Equation (28) for the representatives read at a point.** -/
theorem occ_28 [Fintype 𝒢] (H : 𝒟.Ok 𝔅 𝓑) {hbk : BkOk Sc 𝒟.bk 𝒟.S 𝔅.nB} {Dm : ℕ} {E : Set ℝ} {Cp : ℝ} {NT : ℕ} {j : Fin 4}
    {h : ℕ} {t : ℤ × ℤ} {e : ℤ} (HT : 𝒟.Top 𝔅.nB hbk Dm E Cp NT j h t e) (x : ℝ) (R : 𝒢 → Finset (Fin d'))
    (hR : ∀ g, ∀ a ∈ R g, Occ 𝒟 E x j h t e g a) :
    ∑ g, ((R g).card : ℝ) ≤ min (NT : ℝ) (Cp * tw (-2 * (e : ℝ))) := by
  refine reps_point (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac) (Dm := Dm)
    (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) H.w0 hbk HT.Dmb (fun g s c hc => (H.rg g s c hc).2) HT.C0 HT.nt HT.cnt x R
    fun g a ha => ?_
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hR g a ha
  exact ⟨s, (H.rg g s _ h1).1, h1, h2, h3⟩

/-! ### The label tuples at a point -/

/-- The label tuples of four core roles for one group at the point `x`. -/
def GData.L4 (𝒟 : GData Sc d' Prim l w 𝒢) (E : Set ℝ) (x : ℝ) (h : ℕ) (ty : Fin 4 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) (g : 𝒢) :
    Lbl d' :=
  lblP (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ 𝒟.bk (𝒟.ret E x g) 𝒟.S x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (𝒟.B h) 𝒟.U 𝒟.τ
    (fun s F j => 𝒟.am g s x j (F j)) h ty e b

/-- **The label tuples of four core roles consist of representatives read at `x`.** -/
theorem occ4 (H : 𝒟.Ok 𝔅 𝓑) {E : Set ℝ} {x : ℝ} {h : ℕ} {ty : Fin 4 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} {g : 𝒢} {j : Fin 4}
    {a : Fin d'} (ha : a ∈ (𝒟.L4 E x h ty e b g).reps j) : Occ 𝒟 E x j h (ty j) (e j) g a := by
  obtain ⟨s, _, ha⟩ := mem_biUnion.1 ha
  obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
  have ha'' : a' ∈ (lblT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ
      (fun F j => 𝒟.am g s x j (F j)) h ty e b).filter fun _ => 𝒟.ret E x g s := ha'
  obtain ⟨h1, h2⟩ := mem_filter.1 ha''
  obtain ⟨F, hF, rfl⟩ := mem_image.1 h1
  obtain ⟨g1, g2, _⟩ := mem_filter.1 hF
  obtain ⟨g3, g4⟩ := mem_filter.1 g1
  obtain ⟨g5, g6, g7, _⟩ := mem_filter.1 g3
  obtain ⟨τ, hτ, rfl⟩ := mem_image.1 g5
  have k1 : τ j ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) := (mem_filter.1 (Fintype.mem_piFinset.1 hτ j)).1
  exact ⟨s, h2, τ j, k1, _, rfl, g6 j, congrFun g4 j, am_low H.e00 (lt_of_lt_of_le H.τ0 (g7 j)) (congrFun g2 j), rfl⟩

/-- **The label tuples of four core roles satisfy `Lbl.Ok`.** -/
theorem GData.Ok.lbl4 (H : 𝒟.Ok 𝔅 𝓑) (E : Set ℝ) (x : ℝ) {h : ℕ} (hh : h ∈ hup 𝒟.δ 𝒟.Jm) (ty : Fin 4 → ℤ × ℤ) (e : Fin 4 → ℤ)
    {b : Band} (hb : b ∈ 𝓑) (g : 𝒢) : (𝒟.L4 E x h ty e b g).Ok w (𝒟.gau g).ϑ h (h - 𝒟.lag) 𝒟.Ξ ((𝒟.A₀ : ℝ) ^ (h + 1))
      (muB b) (nuB b) (𝒟.B h) (𝔅.Qb h) := by
  have hB0 : 0 ≤ 𝔅.Qb h := le_trans (by linarith [H.B1 h hh]) (H.BQ h hh)
  exact lblP_ok H.w0 H.U1 (H.B1 h hh) hB0 (fun j => H.XiE j g) (fun j => H.A0E j g) (fun j => H.dim j g)
    (fun s hs _ => H.bkO.lo s hs) (fun s hs _ => H.bkO.hi s hs)
    (fun j s hs hc m hm => (H.ana j g).slow x (H.xR hc.1) (𝒟.bk s) (H.bkO.lt s hs) m hm)
    (fun s _ hc q hq => H.exh 0 g s x hc.1 q hq) H.T0 (H.hH h hh) (H.BH h hh) (H.QH h hh) (H.μT b hb) (H.νT b hb) (H.lg h hh) (H.QE h hh)

/-- The label tuples of three core roles for one group at the point `x`; `sd g s c` is the side argument of the cell. -/
def GData.L3 (𝒟 : GData Sc d' Prim l w 𝒢) (o : Fin 4) (sd : 𝒢 → ℕ → ℤ → ℝ → ℂ) (I : ℕ) (E : Set ℝ) (x : ℝ) (h : ℕ)
    (ty : Fin 3 → ℤ × ℤ) (e : Fin 4 → ℤ) (b : Band) (g : 𝒢) : Lbl d' :=
  lblP3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ 𝒟.bk (𝒟.ret E x g) 𝒟.S x (fun s => sd g s (gi l w s x))
    (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (𝒟.B h) 𝒟.U 𝒟.τ I (fun s F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b

/-- **The label tuples of three core roles consist, in the core roles, of representatives read at `x`.** -/
theorem occ3 (H : 𝒟.Ok 𝔅 𝓑) {o : Fin 4} {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} {I : ℕ} {E : Set ℝ} {x : ℝ} {h : ℕ}
    {ty : Fin 3 → ℤ × ℤ} {e : Fin 4 → ℤ} {b : Band} {g : 𝒢} {k : Fin 3} {a : Fin d'}
    (ha : a ∈ (𝒟.L3 o sd I E x h ty e b g).reps (o.succAbove k)) :
    Occ 𝒟 E x (o.succAbove k) h (ty k) (e (o.succAbove k)) g a := by
  obtain ⟨s, _, ha⟩ := mem_biUnion.1 ha
  obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
  have ha'' : a' ∈ (lblT3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
      (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b).filter
        fun _ => 𝒟.ret E x g s := ha'
  obtain ⟨h1, h2⟩ := mem_filter.1 ha''
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
  obtain ⟨g1, g2, _⟩ := mem_filter.1 hp
  obtain ⟨g3, g4⟩ := mem_filter.1 g1
  obtain ⟨g5, g6, g7, _⟩ := mem_filter.1 g3
  obtain ⟨F, q⟩ := p
  obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_product.1 g5).1
  have k1 : t k ∈ (((𝒟.rl (o.succAbove k)).𝔐 g).sy x).list (𝒟.bk s) := (mem_filter.1 (Fintype.mem_piFinset.1 ht k)).1
  have k2 : bx (𝒟.am g s x (o.succAbove k) (cT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.bk s) x h t k)) = e (o.succAbove k) := by
    have k3 := congrFun g2 (o.succAbove k)
    unfold eB3 sg3 at k3
    rw [ins_s] at k3
    exact k3
  exact ⟨s, h2, t k, k1, _, rfl, g6 k, congrFun g4 k, am_low H.e00 (lt_of_lt_of_le H.τ0 (g7 k)) k2, (ins_s o (Classical.arbitrary (Fin d'))
    (fun k => rF ((𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) h x (cT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.bk s) x h t k)) k).symm⟩

/-- The conditions on the side arguments. -/
structure SideO (𝒟 : GData Sc d' Prim l w 𝒢) (sd : 𝒢 → ℕ → ℤ → ℝ → ℂ) : Prop where
  ms : ∀ g s c, 𝒟.Ac g s c → Measurable (sd g s c)
  van : ∀ g s c, 𝒟.Ac g s c → ∀ y, gi l w s y ≠ c → sd g s c y = 0
  l2 : ∀ g s c, 𝒟.Ac g s c → MemLp (sd g s c) 2 (volume : Measure ℝ)

/-- **A side argument supported on the cell of `x`** in normalized coordinates. -/
theorem SideO.side {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (HS : SideO 𝒟 sd) (hw : 0 < w) {g : 𝒢} {s : ℕ} {x : ℝ}
    (hx : 𝒟.Ac g s (gi l w s x)) : ∃ θ, SideF (fun u => sd g s (gi l w s x) (x + gs w s * u)) θ := by
  have hr := gs_pos hw s
  obtain ⟨c, hc⟩ : ∃ c, c = gi l w s x := ⟨_, rfl⟩
  have h1 : x ∈ Set.Ico (l + c * gs w s) (l + c * gs w s + gs w s) := (gi_iff hw s x c).1 hc.symm
  refine ⟨(l + c * gs w s - x) / gs w s, ?_, ?_, fun y hy => ?_, ?_⟩
  · rw [le_div_iff₀ hr]
    linarith [h1.2]
  · rw [div_le_iff₀ hr]
    linarith [h1.1]
  · refine HS.van g s _ hx _ fun h2 => hy ?_
    have h3 := (gi_iff hw s (x + gs w s * y) (gi l w s x)).1 h2
    rw [← hc] at h3
    have h4 : (l + c * gs w s - x) / gs w s + 1 = (l + c * gs w s + gs w s - x) / gs w s := by
      rw [div_add_one hr.ne']
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hr]
      linarith [h3.1, mul_comm y (gs w s)]
    · rw [h4, lt_div_iff₀ hr]
      linarith [h3.2, mul_comm y (gs w s)]
  · -- the affine change of variables
    have h5 : MemLp (fun y => sd g s (gi l w s x) (x + y)) 2 (volume : Measure ℝ) :=
      (HS.l2 g s _ hx).comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ) x)
    have h6 : Measurable fun u : ℝ => sd g s (gi l w s x) (x + gs w s * u) :=
      (HS.ms g s _ hx).comp (measurable_const.add (measurable_const.mul measurable_id))
    refine (memLp_two_iff_integrable_sq_norm h6.aestronglyMeasurable).2 ?_
    have h7 := (memLp_two_iff_integrable_sq_norm h5.aestronglyMeasurable).1 h5
    exact h7.comp_mul_left' hr.ne'

/-- **The label tuples of three core roles satisfy `Lbl.Ok`.** -/
theorem GData.Ok.lbl3 (H : 𝒟.Ok 𝔅 𝓑) (o : Fin 4) {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (HS : SideO 𝒟 sd) (I : ℕ)
    (E : Set ℝ) (x : ℝ) {h : ℕ} (hh : h ∈ hup 𝒟.δ 𝒟.Jm) (ty : Fin 3 → ℤ × ℤ) (e : Fin 4 → ℤ) {b : Band} (hb : b ∈ 𝓑) (g : 𝒢) :
    (𝒟.L3 o sd I E x h ty e b g).Ok w (𝒟.gau g).ϑ h (h - 𝒟.lag) 𝒟.Ξ ((𝒟.A₀ : ℝ) ^ (h + 1)) (muB b) (nuB b) (𝒟.B h) (𝔅.Qb h) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ s, 𝒟.ret E x g s → SideF (fun u => sd g s (gi l w s x) (x + gs w s * u)) (θ s) := by
    have h1 : ∀ s, ∃ θ, 𝒟.ret E x g s → SideF (fun u => sd g s (gi l w s x) (x + gs w s * u)) θ := by
      intro s
      by_cases hc : 𝒟.ret E x g s
      · obtain ⟨θ, h2⟩ := HS.side H.w0 hc.1
        exact ⟨θ, fun _ => h2⟩
      · exact ⟨0, fun h2 => absurd h2 hc⟩
    choose θ h2 using h1
    exact ⟨θ, h2⟩
  exact lblP3_ok (θ := θ) H.w0 H.U1 (H.B1 h hh) (H.BQ h hh) H.τ0 (fun k => H.XiE (o.succAbove k) g) (fun k => H.A0E (o.succAbove k) g)
    (fun k => H.dim (o.succAbove k) g) (fun s hs _ => H.bkO.lo s hs) (fun s hs _ => H.bkO.hi s hs)
    (fun k s hs hc m hm => (H.ana (o.succAbove k) g).slow x (H.xR hc.1) (𝒟.bk s) (H.bkO.lt s hs) m hm)
    (fun s _ hc => HS.ms g s _ hc.1) (fun s _ hc => hθ s hc) (fun s _ hc q hq => H.exh (o.succAbove 0) g s x hc.1 q hq) H.T0
    (H.hH h hh) (H.BH h hh) (H.QH h hh) (H.μT b hb) (H.νT b hb) (H.ΛΞ b hb) (H.lg h hh) (H.QE h hh)

end Points

end

end TrilinearHilbert.Manuscript.Core

/-!
# Proposition 9.3 on all retained cells (pp. 87-90)

* `fT_sum`, `agg` — the crude bound of the discarded tuples and the sum over the groups;
* **`cells_four`** — the total contribution of four core roles on all retained cells: at most `η^ε` times a constant which is
  polynomial in the budgets, plus errors which are not powered;
* `icc_le`, `erE_le` — the errors of a side argument through its `L²` size;
* **`cells_three`** — the same with three core roles and the physical side argument in the omitted role.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-! ### Sums -/

/-- The number of the component tuples. -/
theorem fT_card {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {k : ℕ} {𝔐 : Fin k → MData Sc d' Prim l w} {Jm : ℕ} {δ : ℝ}
    {i : ℕ} {x : ℝ} {h N : ℕ} (hc : ∀ j, (((𝔐 j).sy x).list i).card ≤ N) : (fT 𝔐 Jm δ i x h).card ≤ N ^ k := by
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod' fun j _ => (card_le_card (filter_subset _ _)).trans (hc j)).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

/-- The crude bound of the sum of the products of the amplitudes over all component tuples. -/
theorem fT_sum {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {k : ℕ} {𝔐 : Fin k → MData Sc d' Prim l w} {Jm : ℕ} {δ : ℝ}
    {i : ℕ} {x : ℝ} {h N : ℕ} {σ : (Fin k → Finset (Fin d')) → Fin k → ℝ} {Am : ℝ} (hA0 : 0 ≤ Am) (h0 : ∀ F j, 0 ≤ σ F j)
    (hσ : ∀ F ∈ fT 𝔐 Jm δ i x h, ∀ j, σ F j ≤ Am) (hc : ∀ j, (((𝔐 j).sy x).list i).card ≤ N) :
    ∑ F ∈ fT 𝔐 Jm δ i x h, ∏ j, σ F j ≤ (N : ℝ) ^ k * Am ^ k := by
  have h1 : ∀ F ∈ fT 𝔐 Jm δ i x h, ∏ j, σ F j ≤ Am ^ k := by
    intro F hF
    refine (prod_le_prod₀ (fun j _ => h0 F j) fun j _ => hσ F hF j).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  have h2 : (fT 𝔐 Jm δ i x h).card ≤ N ^ k := fT_card hc
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (pow_nonneg hA0 k)

/-- The sum over the active groups, with the sum over the groups moved inside. -/
theorem agg {𝒢 Ty Ev Bd : Type*} [Fintype 𝒢] (Ga : Finset 𝒢) (tys : Finset Ty) (𝓔 : Finset Ev) (𝓑 : Finset Bd)
    (f : 𝒢 → ℝ) (P : 𝒢 → Ty → Ev → Bd → ℝ) (hP : ∀ g t e b, 0 ≤ P g t e b) {Er : ℝ}
    (hf : ∀ g ∈ Ga, f g ≤ ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, P g t e b + Er) :
    ∑ g ∈ Ga, f g ≤ ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g, P g t e b + Ga.card * Er := by
  have h1 : ∑ g, ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, P g t e b = ∑ t ∈ tys, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑, ∑ g, P g t e b := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← h1]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ Ga) fun g _ _ => ?_) (le_refl _)
  exact sum_nonneg fun t _ => sum_nonneg fun e _ => sum_nonneg fun b _ => hP g t e b

/-- An average is at most the sum, for nonnegative terms. -/
theorem avg_le_sum {H : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ h ∈ H, 0 ≤ f h) : (H.card : ℝ)⁻¹ * ∑ h ∈ H, f h ≤ ∑ h ∈ H, f h := by
  rcases H.eq_empty_or_nonempty with h0 | h0
  · rw [h0, sum_empty, mul_zero]
  · have h1 : (1 : ℝ) ≤ H.card := by exact_mod_cast card_pos.2 h0
    exact mul_le_of_le_one_left (sum_nonneg hf) (inv_le_one_of_one_le₀ h1)

theorem p0_pos : 0 < p0 := by
  unfold p0
  norm_num

theorem p0_lt : p0 < 1 := by
  unfold p0
  norm_num

/-! ### Four core roles -/

/-- The error of one group with four core roles. -/
def Er4 (L : ℕ) (D U ε e Cf τ Am Bβ : ℝ) (Hn N : ℕ) : ℝ :=
  4 * (Hn * ((N : ℝ) ^ 4 * (cK L D / U * Am ^ 4 + cK L D * (τ * Am ^ 3)))) + (124 * D * e + errF L D ε U * Cf ^ 5) * Bβ ^ 4

theorem Er4_nonneg {L : ℕ} {D U ε e Cf τ Am Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hCf : 1 ≤ Cf) (hτ : 0 ≤ τ) (hA : 0 ≤ Am) (hβ : 0 ≤ Bβ) : 0 ≤ Er4 L D U ε e Cf τ Am Bβ Hn N := by
  have hU0 : 0 ≤ U := by linarith
  have h1 : 0 ≤ errF L D ε U := by
    unfold errF
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε)
      (div_nonneg (by linarith) (pow_nonneg hU0 L))
  unfold Er4
  exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)
      (add_nonneg (mul_nonneg (div_nonneg (cK_nonneg hD) hU0) (pow_nonneg hA 4))
        (mul_nonneg (cK_nonneg hD) (mul_nonneg hτ (pow_nonneg hA 3)))))))
    (mul_nonneg (add_nonneg (mul_nonneg (by linarith) he) (mul_nonneg h1 (pow_nonneg (by linarith) 5))) (pow_nonneg hβ 4))

/-- **Proposition 9.3 for four core roles on all retained cells.**

`HT` is the conclusion of Proposition 8.12 with the exceptional set `E`; the retained cells are active cells not contained in
`E`.  `hz` is the expansion of the local forms in the core arguments of the active groups.  The finite sets `tyS`, `𝓔`, `𝓑`
contain the types, the amplitude bins and the bands of the tested tuples. -/
theorem cells_four : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} {𝓑 : Finset Band} (H : 𝒟.Ok 𝔅 𝓑)
    (tyS : Finset (ℤ × ℤ)) (𝓔 : Finset (Fin 4 → ℤ)) {Dm NT E₀ Dd L : ℕ} {E : Set ℝ} {Cp θ η D R Am Bβ : ℝ},
    -- the resolution conditions of Proposition 9.2
    (∀ h ∈ hup 𝒟.δ 𝒟.Jm, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * 𝒟.B h) ≤ 𝔅.Qb h) →
    (∀ b ∈ 𝓑, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * nuB b) ≤ 𝒟.Ξ / 2) →
    -- Proposition 8.12
    (∀ j, ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ t ∈ tyS, ∀ e ∈ 𝓔, 𝒟.Top 𝔅.nB H.bkO Dm E Cp NT j h t (e j)) →
    1 ≤ Cp → (NT : ℝ) ≤ tw (2 * Dd) → (∀ e ∈ 𝓔, ∀ i, e i ≤ E₀) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D → 1 ≤ L →
    -- the cells and the kernels
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ) (z : ℕ × ℤ → ℂ) (err0 : ℕ × ℤ → ℝ), (∀ I ∈ cells, I.1 ∈ 𝒟.S) →
    (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) → (∀ I ∈ cells, 0 ≤ err0 I) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker L D (nW x (gs w I.1) (ker I)) ∧ Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun p : ℝ × ℝ => ker I p.1 p.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → ‖z I‖ ≤ ∑ g ∈ univ.filter (fun g => 𝒟.Ac g I.1 I.2),
      ‖fourLinearLocalForm (gs w I.1) (ker I) fun j y => ∑ m ∈ cL (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk I.1) x j,
        𝒟.co g I.1 x j m * (𝒟.rl j).φ y m‖ + err0 I) →
    -- the bins of the tested tuples
    (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ F ∈ fG (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
      (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h,
        (∀ j, tyT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h F j ∈ tyS) ∧ eB (fun F j => 𝒟.am g s x j (F j)) F ∈ 𝓔 ∧
          bB (mnT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F) ∈ 𝓑) →
    -- the budgets of the amplitudes and of the coefficients
    0 ≤ Am → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am) →
    0 ≤ Bβ → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j,
      ∑ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ‖𝒟.co g s x j m‖ ≤ Bβ) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖z I‖ ≤
      η ^ (θ * (1 - p0)) * ((hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 4 => tyS).card *
        cQ p0 θ (128 * cK L D) (cPl C 𝔅.dm 𝔅.Bn) Cp E₀ Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
        Er4 L D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) := by
  obtain ⟨C, Cres, hC, hres, HP⟩ := pt_labels
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro Sc d' Prim l w 𝒢 _ _ 𝒟 𝔅 𝓑 H tyS 𝓔 Dm NT E₀ Dd L E Cp θ η D R Am Bβ hr1 hr2 HT hCp hNT hE₀ hθ hθ1 hη hD hL cells ker z
    err0 hS hret herr0 hker hkc hkR hz hbin hAm0 hAm hβ0 hβ
  have hcK := cK_nonneg (L := L) hD
  have hU0 : 0 < 𝒟.U := lt_of_lt_of_le zero_lt_one H.U1
  have hErn : 0 ≤ Er4 L D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N :=
    Er4_nonneg hD H.U1 H.ε0 (add_nonneg H.ee0 H.ep0) H.Cf1 H.τ0.le hAm0 hβ0
  have hPl : 0 ≤ cPl C 𝔅.dm 𝔅.Bn := by
    unfold cPl
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) 30)
  -- the numbers of label tuples
  obtain ⟨Nu, hNu⟩ : ∃ Nu : ℕ × (Fin 4 → ℤ × ℤ) → ℝ → (Fin 4 → ℤ) → Band → 𝒢 → ℕ → ℝ, ∀ t x e b g s, Nu t x e b g s =
      (((𝒟.L4 E x t.1 t.2 e b g).Tp s).card : ℝ) := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have hNu0 : ∀ t x e b g s, 0 ≤ Nu t x e b g s := fun t x e b g s => by
    rw [hNu]
    exact Nat.cast_nonneg _
  have h128 : 0 ≤ 128 * cK L D := mul_nonneg (by norm_num) hcK
  refine prop_9_3 (mur l w) cells (fun I => cS l w I.1 I.2) (fun I => I.1) (hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 4 => tyS)
    univ 𝒟.S 𝓔 𝓑 Nu z (fun I => ((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
      Er4 L D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) (Lk := L) hη p0_pos p0_lt hθ (by linarith)
    h128 hCp (Nat.cast_nonneg NT) hPl hL hNT hE₀ (fun I _ => cS_meas l w I.1 I.2)
    (fun I hI => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hErn) (herr0 I hI)) hS (fun I _ I' _ x hx hx' hd => ?_)
    (fun t ht x => ?_) (fun I hI x hx => ?_)
  · -- cells of one depth
    have h1 : gi l w I.1 x = I.2 := hx
    have h2 : gi l w I'.1 x = I'.2 := hx'
    have h3 : I.1 = I'.1 := hd
    rw [← h3, h1] at h2
    exact Prod.ext h3 h2
  · -- the pointwise hypothesis, Proposition 9.2 and (28)
    obtain ⟨hth, htt⟩ := mem_product.1 ht
    have h1 := HP univ 𝒟.S 𝓔 𝓑 (fun e b g => 𝒟.L4 E x t.1 t.2 e b g) univ 𝒟.dg (fun g => (𝒟.gau g).ϑ) (w := w) (Ξ := 𝒟.Ξ)
      (E := (𝒟.A₀ : ℝ) ^ (t.1 + 1)) (B := 𝒟.B t.1) (Qb := 𝔅.Qb t.1) (θ := θ) (Cp := Cp) (Ds := (NT : ℝ)) (h := t.1) (h' := t.1 - 𝒟.lag)
      (dm := 𝔅.dm) (Bn := 𝔅.Bn) (E₀ := E₀) (Dd := Dd) (Or.inl rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun e _ b hb g _ => H.lbl4 E x hth t.2 e hb g) (fun g _ => H.dgm g) H.Bn1 (H.BB t.1 hth) (H.BQ t.1 hth) H.νΞ
      (hr1 t.1 hth) hr2 (by linarith [H.B1 t.1 hth])
      (fun e he b _ i _ => occ_28 H (HT i t.1 hth (t.2 i) (Fintype.mem_piFinset.1 htt i) e he) x
        (fun g => (𝒟.L4 E x t.1 t.2 e b g).reps i) fun g a ha => occ4 H ha)
      (fun e _ b _ i hi => absurd (mem_univ i) hi) hθ.le hθ1
    have h2 : (fun e b g s => (((𝒟.L4 E x t.1 t.2 e b g).Tp s).card : ℝ)) = Nu t x :=
      funext fun e => funext fun b => funext fun g => funext fun s => (hNu t x e b g s).symm
    rw [h2] at h1
    exact h1
  · -- the frequency tests and the binning on one cell
    obtain ⟨s, c⟩ := I
    have hxc : gi l w s x = c := hx
    have hsS : s ∈ 𝒟.S := hS _ hI
    have hrE : ¬ (cS l w s c ⊆ E) := hret _ hI
    obtain ⟨hK, hK4⟩ := hker _ hI x hxc
    have hz1 := hz _ hI x hxc
    -- one group
    have hone : ∀ g ∈ univ.filter (fun g => 𝒟.Ac g s c),
        ‖fourLinearLocalForm (gs w s) (ker (s, c)) fun j y => ∑ m ∈ cL (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x j,
          𝒟.co g s x j m * (𝒟.rl j).φ y m‖ ≤
        ∑ t ∈ hup 𝒟.δ 𝒟.Jm ×ˢ (Fintype.piFinset fun _ : Fin 4 => tyS), ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
          prin (128 * cK L D) L (fun e b s => Nu t x e b g s) e b s +
            Er4 L D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N := by
      intro g hg
      have hAc : 𝒟.Ac g s (gi l w s x) := by
        rw [hxc]
        exact (mem_filter.1 hg).2
      have hrt : 𝒟.ret E x g s := ⟨hAc, by rw [hxc]; exact hrE⟩
      have hF : (𝒟.fo g (𝒟.gau g).ρ).Ok (𝒟.gau g) 𝔅.e 𝔅.N₀ 𝔅.Cf := H.fO g (𝒟.gau g).ρ (H.gO g).ρ01
      have h1 := core33 (hΨ := fun j => (𝒟.rl j).hΨ) (H.core4 hAc) (β := 𝒟.co g s x) (H.gO g) hF H.Cf1 H.N00 H.ee hK hK4
        (hkc _ hI) (hkR _ hI) (H.pre s hsS) (Bh := 𝒟.B) (H.box g) H.ε0 H.U1
        (fun h hh j m hm hgd => H.gap h hh j g s x hAc m hm hgd) H.h1 H.h2 H.h3 H.h4 H.e00 H.δs H.sm4
      -- one height
      obtain ⟨Kh, hKh⟩ : ∃ Kh : ℕ → ℝ, ∀ h, Kh h = ∑ F ∈ fT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
          kS (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x L D (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F *
            ∏ j, 𝒟.am g s x j (F j) := ⟨_, fun _ => rfl⟩
      have hKh0 : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 0 ≤ Kh h := fun h _ => by
        rw [hKh]
        exact sum_nonneg fun F _ => mul_nonneg (kS_nonneg hD _ _ _ _ _ _) (prod_nonneg fun j _ => 𝒟.am_nonneg g s x j _)
      have h2 : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 4 * Kh h ≤ ∑ ty ∈ Fintype.piFinset fun _ : Fin 4 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
          prin (128 * cK L D) L (fun e b s => Nu (h, ty) x e b g s) e b s +
            4 * ((𝔅.N : ℝ) ^ 4 * (cK L D / 𝒟.U * Am ^ 4 + cK L D * (𝒟.τ * Am ^ 3))) := by
        intro h hh
        have g0 : ∀ F ∈ fT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h, ∀ j, 𝒟.am g s x j (F j) ≤ Am := by
          intro F hF j
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hF
          exact hAm g s x hAc j h (t j) (mem_filter.1 (Fintype.mem_piFinset.1 ht j)).1
        have gc : ∀ j : Fin 4, ((((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s)).card ≤ 𝔅.N := fun j =>
          (H.ana j g).card x (H.xR hAc) (𝒟.bk s) (H.bkO.lt s hsS)
        have g1 := kS_bins (𝔐 := fun j => (𝒟.rl j).𝔐 g) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (i := 𝒟.bk s) (x := x)
          (ξ := xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (r := gs w s) (B := 𝒟.B h) (U := 𝒟.U) (h := h) (L := L) hD H.U1 H.τ0
          (fun F j => 𝒟.am g s x j (F j)) (fun F j => 𝒟.am_nonneg g s x j (F j)) hAm0 g0 (Fintype.piFinset fun _ : Fin 4 => tyS) 𝓔 𝓑
          (fun F hF => Fintype.mem_piFinset.2 (hbin g s x hAc h hh F hF).1) (fun F hF => (hbin g s x hAc h hh F hF).2.1)
          (fun F hF => (hbin g s x hAc h hh F hF).2.2)
        have g2 : ∑ F ∈ fT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h, ∏ j, 𝒟.am g s x j (F j) ≤
            (𝔅.N : ℝ) ^ 4 * Am ^ 4 :=
          fT_sum (k := 4) (σ := fun F j => 𝒟.am g s x j (F j)) hAm0 (fun F j => 𝒟.am_nonneg g s x j (F j)) g0 gc
        have g2c : ((fT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h).card : ℝ) ≤ (𝔅.N : ℝ) ^ 4 := by
          exact_mod_cast fT_card (𝔐 := fun j => (𝒟.rl j).𝔐 g) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (h := h) gc
        -- the counts
        have g3 : ∀ ty e b, 4 * (cK L D * prin 32 L (fun e b _ => ((fB (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
            (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h ty e b).card : ℝ)) e b 0) =
            prin (128 * cK L D) L (fun e b s => Nu (h, ty) x e b g s) e b s := by
          intro ty e b
          have q1 : (𝒟.L4 E x h ty e b g).Tp s = lblT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h ty e b :=
            filter_true_of_mem fun _ _ => hrt
          have q2 : Nu (h, ty) x e b g s = ((fB (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h ty e b).card : ℝ) := by
            rw [hNu]
            show (((𝒟.L4 E x h ty e b g).Tp s).card : ℝ) = _
            rw [q1, lblT_card]
          unfold prin
          beta_reduce
          rw [← q2]
          ring
        have g4 : 4 * (cK L D * ∑ ty ∈ Fintype.piFinset fun _ : Fin 4 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
            prin 32 L (fun e b _ => ((fB (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h ty e b).card : ℝ)) e b 0) =
            ∑ ty ∈ Fintype.piFinset fun _ : Fin 4 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
              prin (128 * cK L D) L (fun e b s => Nu (h, ty) x e b g s) e b s := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun ty _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun b _ => g3 ty e b
        rw [← hKh h] at g1
        have g5 := mul_le_mul_of_nonneg_left g2 (div_nonneg hcK hU0.le)
        have g6 := mul_le_mul_of_nonneg_left g2c (mul_nonneg hcK (mul_nonneg H.τ0.le (pow_nonneg hAm0 3)))
        have g7 : 4 * ((𝔅.N : ℝ) ^ 4 * (cK L D / 𝒟.U * Am ^ 4 + cK L D * (𝒟.τ * Am ^ 3))) =
            4 * (cK L D / 𝒟.U * ((𝔅.N : ℝ) ^ 4 * Am ^ 4) + cK L D * (𝒟.τ * Am ^ 3) * (𝔅.N : ℝ) ^ 4) := by ring
        rw [← g4, g7]
        linarith
      -- all heights
      have h3 : 4 * (((hup 𝒟.δ 𝒟.Jm).card : ℝ)⁻¹ * ∑ h ∈ hup 𝒟.δ 𝒟.Jm, Kh h) ≤
          ∑ t ∈ hup 𝒟.δ 𝒟.Jm ×ˢ (Fintype.piFinset fun _ : Fin 4 => tyS), ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
            prin (128 * cK L D) L (fun e b s => Nu t x e b g s) e b s +
              4 * ((hup 𝒟.δ 𝒟.Jm).card * ((𝔅.N : ℝ) ^ 4 * (cK L D / 𝒟.U * Am ^ 4 + cK L D * (𝒟.τ * Am ^ 3)))) := by
        have q1 := mul_le_mul_of_nonneg_left (avg_le_sum hKh0) (by norm_num : (0 : ℝ) ≤ 4)
        have q2 := sum_le_sum h2
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at q2
        rw [sum_product]
        refine q1.trans (q2.trans (le_of_eq ?_))
        ring
      -- the coefficients
      have h4 : ∏ j, ∑ m ∈ cL (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x j, ‖𝒟.co g s x j m‖ ≤ Bβ ^ 4 := by
        have q1 : ∀ j ∈ (univ : Finset (Fin 4)),
            ∑ m ∈ cL (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x j, ‖𝒟.co g s x j m‖ ≤ Bβ := fun j _ =>
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans (hβ g s x hAc j)
        refine (prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => norm_nonneg _) q1).trans (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]
      have h5 : 0 ≤ 124 * D * (𝔅.e + 𝔅.e') + errF L D 𝔅.ε 𝒟.U * 𝔅.Cf ^ 5 := by
        have q1 : 0 ≤ errF L D 𝔅.ε 𝒟.U := by
          unfold errF
          exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) H.ε0)
            (div_nonneg (by linarith) (pow_nonneg hU0.le L))
        exact add_nonneg (mul_nonneg (by linarith) (add_nonneg H.ee0 H.ep0))
          (mul_nonneg q1 (pow_nonneg (by linarith [H.Cf1]) 5))
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have h7 : ∑ h ∈ hup 𝒟.δ 𝒟.Jm, Kh h = ∑ h ∈ hup 𝒟.δ 𝒟.Jm, ∑ F ∈ fT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
          kS (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x L D (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F *
            ∏ j, 𝒟.am g s x j (F j) := sum_congr rfl fun h _ => hKh h
      rw [h7] at h3
      refine h1.trans ((add_le_add h3 h6).trans (le_of_eq ?_))
      unfold Er4
      rw [add_assoc]
    -- all groups
    have hP0 : ∀ (g : 𝒢) (t : ℕ × (Fin 4 → ℤ × ℤ)) (e : Fin 4 → ℤ) (b : Band),
        0 ≤ prin (128 * cK L D) L (fun e b s => Nu t x e b g s) e b s := fun g t e b => prin_nonneg h128 (hNu0 t x e b g s)
    have hall := agg (univ.filter fun g => 𝒟.Ac g s c) (hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 4 => tyS) 𝓔 𝓑 _
      (fun g t e b => prin (128 * cK L D) L (fun e b s => Nu t x e b g s) e b s) hP0 hone
    refine hz1.trans ((add_le_add hall (le_refl (err0 (s, c)))).trans (le_of_eq ?_))
    exact add_assoc _ _ _

/-! ### The errors of a side argument -/

/-- The `L¹` size on the window is at most the normalized `L²` size. -/
theorem icc_le {x r θ : ℝ} {Sd : ℝ → ℂ} (hσ : SideF (fun u => Sd (x + r * u)) θ) :
    ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ ≤ sT0 x r Sd := by
  obtain ⟨M, hM⟩ : ∃ M, M = Real.sqrt (∫ u, ‖Sd (x + r * u)‖ ^ 2) := ⟨_, rfl⟩
  have hI0 : 0 ≤ ∫ u, ‖Sd (x + r * u)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Real.sqrt_nonneg _
  have hM2 : ∫ u, ‖Sd (x + r * u)‖ ^ 2 = M ^ 2 := by rw [hM, Real.sq_sqrt hI0]
  have hi2 : Integrable (fun u => ‖Sd (x + r * u)‖ ^ 2) := hσ.mem.integrable_norm_pow two_ne_zero
  have h1 : sT0 x r Sd = 4 * M := by
    unfold sT0
    rw [hM]
  rw [h1]
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = M + κ := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  -- the inequality of the means
  have h2 : ∀ u, ‖Sd (x + r * u)‖ ≤ a / 2 + (2 * a)⁻¹ * ‖Sd (x + r * u)‖ ^ 2 := by
    intro u
    obtain ⟨y, hy⟩ : ∃ y, y = ‖Sd (x + r * u)‖ := ⟨_, rfl⟩
    rw [← hy]
    have h2a : 0 < 2 * a := by linarith
    have h3 : (2 * a)⁻¹ * (a * a) = a / 2 := by rw [inv_mul_eq_div, mul_div_mul_right a 2 ha0.ne']
    have h4 : (2 * a)⁻¹ * (2 * a * y) = y := inv_mul_cancel_left₀ h2a.ne' y
    have h5 : 2 * a * y ≤ a * a + y ^ 2 := by nlinarith [sq_nonneg (a - y)]
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 h2a.le)
    rw [h4, mul_add, h3] at h6
    exact h6
  have hfin : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hc : IntegrableOn (fun _ : ℝ => a / 2) (Set.Icc (-1 : ℝ) 1) := integrableOn_const (hs := hfin)
  have h5 : ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ ≤
      ∫ u in Set.Icc (-1 : ℝ) 1, (a / 2 + (2 * a)⁻¹ * ‖Sd (x + r * u)‖ ^ 2) :=
    integral_mono hσ.int.norm.integrableOn (hc.add (hi2.integrableOn.const_mul _)) h2
  have h6 : ∫ u in Set.Icc (-1 : ℝ) 1, (a / 2 + (2 * a)⁻¹ * ‖Sd (x + r * u)‖ ^ 2) =
      a + (2 * a)⁻¹ * ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ ^ 2 := by
    rw [integral_add hc (hi2.integrableOn.const_mul _), integral_const_mul, setIntegral_const]
    have h7 : (volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [h7, smul_eq_mul]
    ring
  have h8 : ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ ^ 2 ≤ M ^ 2 := by
    rw [← hM2]
    exact setIntegral_le_integral hi2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have h9 : (2 * a)⁻¹ * ∫ u in Set.Icc (-1 : ℝ) 1, ‖Sd (x + r * u)‖ ^ 2 ≤ M := by
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans ?_
    have h10 : 0 < 2 * a := by linarith
    have h11 : 2 * a * M - M ^ 2 = M * M + 2 * (M * κ) := by
      rw [ha]
      ring
    rw [inv_mul_le_iff₀ h10]
    linarith [mul_nonneg hM0 hκ.le, mul_nonneg hM0 hM0]
  linarith

/-- The scalar error of a side role of `L²` size at most `Sb`. -/
def erB (L₁ A : ℕ) (D ε U e Cf Sb : ℝ) : ℝ :=
  (62 * D * e + (8 * Real.pi * D * ε + 20 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁)) * Cf ^ 5) * Sb

theorem erB_nonneg {L₁ A : ℕ} {D ε U e Cf Sb : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hU : 1 ≤ U) (he : 0 ≤ e) (hCf : 1 ≤ Cf)
    (hSb : 0 ≤ Sb) : 0 ≤ erB L₁ A D ε U e Cf Sb := by
  have h2 : (0 : ℝ) ≤ U ^ L₁ := pow_nonneg (by linarith) L₁
  have h3 : 0 ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ := div_nonneg (mul_nonneg (cK_nonneg hD) (by positivity)) h2
  unfold erB
  exact mul_nonneg (add_nonneg (mul_nonneg (by linarith) he) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε) (mul_nonneg (by positivity) h3)) (pow_nonneg (by linarith) 5))) hSb

theorem erE_le {L₁ A : ℕ} {D ε U e Cf Sb x r θ : ℝ} {Sd : ℝ → ℂ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hU : 1 ≤ U) (he : 0 ≤ e)
    (hCf : 1 ≤ Cf) (hσ : SideF (fun u => Sd (x + r * u)) θ) (hSb : sT0 x r Sd ≤ Sb) :
    erE L₁ A D ε U e Cf x r Sd ≤ erB L₁ A D ε U e Cf Sb := by
  have h1 := (icc_le hσ).trans hSb
  have h2 : (0 : ℝ) ≤ U ^ L₁ := pow_nonneg (by linarith) L₁
  have h3 : 0 ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ := div_nonneg (mul_nonneg (cK_nonneg hD) (by positivity)) h2
  have h4 : erB L₁ A D ε U e Cf Sb = 62 * D * e * Sb + (8 * Real.pi * D * ε * Sb +
      20 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁) * Sb) * Cf ^ 5 := by
    unfold erB
    ring
  rw [h4]
  unfold erE
  refine add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) he)) (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h1 ?_) (mul_le_mul_of_nonneg_left hSb (mul_nonneg (by positivity) h3)))
    (pow_nonneg (by linarith) 5))
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hD) hε

/-! ### Three core roles -/

/-- The error of one group with three core roles. -/
def Er3 (A I : ℕ) (D U ε e Cf τ Sb Am Bβ : ℝ) (Hn N : ℕ) : ℝ :=
  8 * (Hn * ((N : ℝ) ^ 3 * (cE3 (A + 1) A D * (I * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb) * Am ^ 3 +
    cE3 (A + 1) A D * (I * (Sb * (τ * Am ^ 2)))))) +
    2 * erB (A + 1) A D ε U e Cf Sb * Bβ ^ 3

theorem Er3_nonneg {A I : ℕ} {D U ε e Cf τ Sb Am Bβ : ℝ} {Hn N : ℕ} (hD : 0 ≤ D) (hU : 1 ≤ U) (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hCf : 1 ≤ Cf) (hτ : 0 ≤ τ) (hSb : 0 ≤ Sb) (hA : 0 ≤ Am) (hβ : 0 ≤ Bβ) : 0 ≤ Er3 A I D U ε e Cf τ Sb Am Bβ Hn N := by
  have hU0 : 0 ≤ U := by linarith
  have h1 := erB_nonneg (L₁ := A + 1) (A := A) hD hε hU he hCf hSb
  have h2 : 0 ≤ (I : ℝ) * (τ + Sb / U) + 2 * ((2 : ℝ) ^ I)⁻¹ * Sb :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hτ (div_nonneg hSb hU0))) (mul_nonneg (by positivity) hSb)
  unfold Er3
  exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
    (add_nonneg (mul_nonneg (mul_nonneg (cE3_nonneg hD) h2) (pow_nonneg hA 3)) (mul_nonneg (cE3_nonneg hD)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hSb (mul_nonneg hτ (pow_nonneg hA 2))))))))) (mul_nonneg
        (mul_nonneg zero_le_two h1) (pow_nonneg hβ 3))

/-- **Proposition 9.3 for three core roles on all retained cells**, with the side arguments `sd g s c` in the role `o`.  The
shells are cut at `2^I`, the threshold of the shells is `τ`; the budget of the squares of the side arguments along a path is
at most `Cp`. -/
theorem cells_three : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} {𝓑 : Finset Band} (H : 𝒟.Ok 𝔅 𝓑) (o : Fin 4)
    {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (_ : SideO 𝒟 sd)
    (tyS : Finset (ℤ × ℤ)) (𝓔 : Finset (Fin 4 → ℤ)) {Dm NT E₀ Dd A I₀ : ℕ} {E : Set ℝ} {Cp θ η D R Am Bβ Sb : ℝ},
    -- the resolution conditions of Proposition 9.2
    (∀ h ∈ hup 𝒟.δ 𝒟.Jm, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * 𝒟.B h) ≤ 𝔅.Qb h) →
    (∀ b ∈ 𝓑, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * nuB b) ≤ 𝒟.Ξ / 2) →
    -- Proposition 8.12 and the side budget
    (∀ j, ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ t ∈ tyS, ∀ e ∈ 𝓔, 𝒟.Top 𝔅.nB H.bkO Dm E Cp NT j h t (e j)) →
    (∀ x, ∑ g, ∑ s ∈ 𝒟.S, (if 𝒟.ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) else 0) ≤ Cp) →
    1 ≤ Cp → (NT : ℝ) ≤ tw (2 * Dd) → (∀ e ∈ 𝓔, ∀ i, e i ≤ E₀) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D →
    -- the cells and the kernels
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ) (z : ℕ × ℤ → ℂ) (err0 : ℕ × ℤ → ℝ), (∀ I ∈ cells, I.1 ∈ 𝒟.S) →
    (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) → (∀ I ∈ cells, 0 ≤ err0 I) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker (A + 1 + (A + 2)) D (nW x (gs w I.1) (ker I)) ∧
      Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun p : ℝ × ℝ => ker I p.1 p.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → ‖z I‖ ≤ ∑ g ∈ univ.filter (fun g => 𝒟.Ac g I.1 I.2),
      ‖fourLinearLocalForm (gs w I.1) (ker I) (ins o (sd g I.1 I.2) fun k y =>
        ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk I.1) x k,
          𝒟.co g I.1 x (o.succAbove k) m * (𝒟.rl (o.succAbove k)).φ y m)‖ + err0 I) →
    -- the bins of the tested tuples
    (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ p ∈ fG3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ
      (𝒟.bk s) x (sd g s (gi l w s x)) (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I₀
        (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h,
        (∀ k, tyT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h p.1 k ∈ tyS) ∧
          eB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
            (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h p ∈ 𝓔 ∧
          bB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h p
            ∈ 𝓑) →
    -- the budgets of the amplitudes, of the coefficients and of the side arguments
    0 ≤ Am → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am) →
    0 ≤ Bβ → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j,
      ∑ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ‖𝒟.co g s x j m‖ ≤ Bβ) →
    0 ≤ Sb → (∀ g s x, 𝒟.Ac g s (gi l w s x) → sT0 x (gs w s) (sd g s (gi l w s x)) ≤ Sb) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖z I‖ ≤
      η ^ (θ * (1 - p0)) * ((hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 3 => tyS).card *
        cQ p0 θ (256 * cE3 (A + 1) A D) (cPl C 𝔅.dm 𝔅.Bn) Cp E₀ Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
        Er3 A I₀ D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Sb Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) := by
  obtain ⟨C, Cres, hC, hres, HP⟩ := pt_labels
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro Sc d' Prim l w 𝒢 _ _ 𝒟 𝔅 𝓑 H o sd HS tyS 𝓔 Dm NT E₀ Dd A I₀ E Cp θ η D R Am Bβ Sb hr1 hr2 HT hside hCp hNT hE₀ hθ hθ1
    hη hD cells ker z err0 hS hret herr0 hker hkc hkR hz hbin hAm0 hAm hβ0 hβ hSb0 hSb
  have hcK := cE3_nonneg (L₁ := A + 1) (A := A) hD
  have hU0 : 0 < 𝒟.U := lt_of_lt_of_le zero_lt_one H.U1
  have hee0 := add_nonneg H.ee0 H.ep0
  have hErn : 0 ≤ Er3 A I₀ D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Sb Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N :=
    Er3_nonneg hD H.U1 H.ε0 hee0 H.Cf1 H.τ0.le hSb0 hAm0 hβ0
  have hPl : 0 ≤ cPl C 𝔅.dm 𝔅.Bn := by
    unfold cPl
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) 30)
  -- the numbers of label tuples
  obtain ⟨Nu, hNu⟩ : ∃ Nu : ℕ × (Fin 3 → ℤ × ℤ) → ℝ → (Fin 4 → ℤ) → Band → 𝒢 → ℕ → ℝ, ∀ t x e b g s, Nu t x e b g s =
      (((𝒟.L3 o sd I₀ E x t.1 t.2 e b g).Tp s).card : ℝ) := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have hNu0 : ∀ t x e b g s, 0 ≤ Nu t x e b g s := fun t x e b g s => by
    rw [hNu]
    exact Nat.cast_nonneg _
  have h256 : 0 ≤ 256 * cE3 (A + 1) A D := mul_nonneg (by norm_num) hcK
  refine prop_9_3 (mur l w) cells (fun I => cS l w I.1 I.2) (fun I => I.1) (hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 3 => tyS)
    univ 𝒟.S 𝓔 𝓑 Nu z (fun I => ((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
      Er3 A I₀ D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Sb Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) (Lk := A + 1) hη p0_pos p0_lt hθ
    (by linarith) h256 hCp (Nat.cast_nonneg NT) hPl (Nat.succ_le_succ (Nat.zero_le A)) hNT hE₀ (fun I _ => cS_meas l w I.1 I.2)
    (fun I hI => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hErn) (herr0 I hI)) hS (fun I _ I' _ x hx hx' hd => ?_)
    (fun t ht x => ?_) (fun I hI x hx => ?_)
  · -- cells of one depth
    have h1 : gi l w I.1 x = I.2 := hx
    have h2 : gi l w I'.1 x = I'.2 := hx'
    have h3 : I.1 = I'.1 := hd
    rw [← h3, h1] at h2
    exact Prod.ext h3 h2
  · -- the pointwise hypothesis, Proposition 9.2, (28) and the side budget
    obtain ⟨hth, htt⟩ := mem_product.1 ht
    have hsb : ∀ e ∈ 𝓔, ∀ b ∈ 𝓑, ∀ i ∉ univ.erase o, ∑ g ∈ (univ : Finset 𝒢), ∑ s ∈ 𝒟.S,
        (𝒟.L3 o sd I₀ E x t.1 t.2 e b g).bS s ≤ Cp * tw (-2 * (e i : ℝ)) := by
      intro e _ b _ i hi
      have hio : i = o := by
        by_contra h1
        exact hi (mem_erase.2 ⟨h1, mem_univ i⟩)
      rw [hio]
      have h1 := side_28 (univ : Finset 𝒢) 𝒟.S
        (fun g s => if 𝒟.ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) else 0) (e o) (hside x)
      refine le_trans (le_of_eq ?_) h1
      refine sum_congr rfl fun g _ => sum_congr rfl fun s _ => ?_
      show (if 𝒟.ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) / tw (e o : ℝ) ^ 2 else 0) =
        (if 𝒟.ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) else 0) / tw (e o : ℝ) ^ 2
      by_cases hc : 𝒟.ret E x g s
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, zero_div]
    have h1 := HP univ 𝒟.S 𝓔 𝓑 (fun e b g => 𝒟.L3 o sd I₀ E x t.1 t.2 e b g) (univ.erase o) 𝒟.dg (fun g => (𝒟.gau g).ϑ)
      (w := w) (Ξ := 𝒟.Ξ) (E := (𝒟.A₀ : ℝ) ^ (t.1 + 1)) (B := 𝒟.B t.1) (Qb := 𝔅.Qb t.1) (θ := θ) (Cp := Cp) (Ds := (NT : ℝ)) (h := t.1)
      (h' := t.1 - 𝒟.lag) (dm := 𝔅.dm) (Bn := 𝔅.Bn) (E₀ := E₀) (Dd := Dd) (Or.inr ⟨o, rfl⟩) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun e _ b hb g _ => H.lbl3 o HS I₀ E x hth t.2 e hb g) (fun g _ => H.dgm g) H.Bn1 (H.BB t.1 hth)
      (H.BQ t.1 hth) H.νΞ (hr1 t.1 hth) hr2 (by linarith [H.B1 t.1 hth]) (fun e he b _ i hi => by
        obtain ⟨k, rfl⟩ := role_ne (ne_of_mem_erase hi)
        exact occ_28 H (HT (o.succAbove k) t.1 hth (t.2 k) (Fintype.mem_piFinset.1 htt k) e he) x
          (fun g => (𝒟.L3 o sd I₀ E x t.1 t.2 e b g).reps (o.succAbove k)) fun g a ha => occ3 H ha) hsb hθ.le hθ1
    have h2 : (fun e b g s => (((𝒟.L3 o sd I₀ E x t.1 t.2 e b g).Tp s).card : ℝ)) = Nu t x :=
      funext fun e => funext fun b => funext fun g => funext fun s => (hNu t x e b g s).symm
    rw [h2] at h1
    exact h1
  · -- the frequency tests and the binning on one cell
    obtain ⟨s, c⟩ := I
    have hxc : gi l w s x = c := hx
    subst hxc
    have hsS : s ∈ 𝒟.S := hS _ hI
    have hrE : ¬ (cS l w s (gi l w s x) ⊆ E) := hret _ hI
    obtain ⟨hK, hK4⟩ := hker _ hI x rfl
    have hz1 := hz _ hI x rfl
    -- one group
    have hone : ∀ g ∈ univ.filter (fun g => 𝒟.Ac g s (gi l w s x)),
        ‖fourLinearLocalForm (gs w s) (ker (s, gi l w s x)) (ins o (sd g s (gi l w s x)) fun k y =>
          ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x k,
            𝒟.co g s x (o.succAbove k) m * (𝒟.rl (o.succAbove k)).φ y m)‖ ≤
        ∑ t ∈ hup 𝒟.δ 𝒟.Jm ×ˢ (Fintype.piFinset fun _ : Fin 3 => tyS), ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
          prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu t x e b g s) e b s +
            Er3 A I₀ D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Sb Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N := by
      intro g hg
      have hAc : 𝒟.Ac g s (gi l w s x) := (mem_filter.1 hg).2
      have hrt : 𝒟.ret E x g s := ⟨hAc, hrE⟩
      obtain ⟨θs, hσs⟩ := HS.side H.w0 hAc
      have hSm := HS.ms g s _ hAc
      have hF : ∀ ρ : Fin (𝒟.dg g) → ℝ, (∀ q, 0 ≤ ρ q ∧ ρ q ≤ 1) →
          (𝒟.fo g (Function.update (𝒟.gau g).ρ o ρ)).Ok (Gau.fr (𝒟.gau g) o ρ) 𝔅.e 𝔅.N₀ 𝔅.Cf := fun ρ hρ =>
        H.fO g (Function.update (𝒟.gau g).ρ o ρ) (at_ok (l := o) (H.gO g) hρ).ρ01
      have h1 := core33_three (hΨ := fun k => (𝒟.rl (o.succAbove k)).hΨ) (H.core3 o hAc)
        (β := fun k => 𝒟.co g s x (o.succAbove k)) (𝒻 := fun ρ => 𝒟.fo g (Function.update (𝒟.gau g).ρ o ρ)) (H.gO g) (H.gδ g)
        (H.gδ4 g) hF H.Cf1 H.N00 H.ee0 H.ee hK hK4 (hkc _ hI) (hkR _ hI) hSm hσs I₀ (H.pre s hsS) (Bh := 𝒟.B) (H.box g)
        H.ε0 H.U1 (fun h hh k m hm hgd => H.gap h hh (o.succAbove k) g s x hAc m hm hgd) H.h1 H.h2 H.h3 H.h4 H.e00
        (by linarith [H.δs, H.δ0]) H.sm3
      -- one height
      obtain ⟨Kh, hKh⟩ : ∃ Kh : ℕ → ℝ, ∀ h, Kh h =
          ∑ F ∈ fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
            kE (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x)) (A + 1) A I₀ D
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F * ∏ k, 𝒟.am g s x (o.succAbove k) (F k) := ⟨_, fun _ => rfl⟩
      have hKh0 : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 0 ≤ Kh h := fun h _ => by
        rw [hKh]
        exact sum_nonneg fun F _ => mul_nonneg (kE_nonneg hD _ _ _ _ _ _)
          (prod_nonneg fun k _ => 𝒟.am_nonneg g s x (o.succAbove k) _)
      obtain ⟨Et, hEt⟩ : ∃ Et, Et = cE3 (A + 1) A D * (I₀ * (𝒟.τ + Sb / 𝒟.U) + 2 * ((2 : ℝ) ^ I₀)⁻¹ * Sb) := ⟨_, rfl⟩
      have h2 : ∀ h ∈ hup 𝒟.δ 𝒟.Jm, 8 * Kh h ≤ ∑ ty ∈ Fintype.piFinset fun _ : Fin 3 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
          prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu (h, ty) x e b g s) e b s +
            8 * ((𝔅.N : ℝ) ^ 3 * (Et * Am ^ 3 + cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2))))) := by
        intro h hh
        have g0 : ∀ F ∈ fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h, ∀ k,
            𝒟.am g s x (o.succAbove k) (F k) ≤ Am := by
          intro F hF k
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hF
          exact hAm g s x hAc (o.succAbove k) h (t k) (mem_filter.1 (Fintype.mem_piFinset.1 ht k)).1
        have gc : ∀ k : Fin 3, ((((𝒟.rl (o.succAbove k)).𝔐 g).sy x).list (𝒟.bk s)).card ≤ 𝔅.N := fun k =>
          (H.ana (o.succAbove k) g).card x (H.xR hAc) (𝒟.bk s) (H.bkO.lt s hsS)
        have g1 := kE_bins (𝔐 := fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒢 := 𝒟.gau g) (o := o) (Jm := 𝒟.Jm) (δ := 𝒟.δ)
          (i := 𝒟.bk s) (x := x) (ξ := xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (r := gs w s) (B := 𝒟.B h) (U := 𝒟.U) (h := h)
          (Sd := sd g s (gi l w s x)) (A := A) (I := I₀) hD H.U1 H.τ0 hSm hσs (fun F k => 𝒟.am g s x (o.succAbove k) (F k))
          (fun F k => 𝒟.am_nonneg g s x (o.succAbove k) (F k)) hAm0 g0 (Fintype.piFinset fun _ : Fin 3 => tyS) 𝓔 𝓑
          (fun p hp => Fintype.mem_piFinset.2 (hbin g s x hAc h hh p hp).1) (fun p hp => (hbin g s x hAc h hh p hp).2.1)
          (fun p hp => (hbin g s x hAc h hh p hp).2.2)
        have g2 : ∑ F ∈ fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
            ∏ k, 𝒟.am g s x (o.succAbove k) (F k) ≤ (𝔅.N : ℝ) ^ 3 * Am ^ 3 :=
          fT_sum (k := 3) (σ := fun F k => 𝒟.am g s x (o.succAbove k) (F k)) hAm0
            (fun F k => 𝒟.am_nonneg g s x (o.succAbove k) (F k)) g0 gc
        have g2c : ((fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h).card : ℝ) ≤ (𝔅.N : ℝ) ^ 3 := by
          exact_mod_cast fT_card (𝔐 := fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (Jm := 𝒟.Jm) (δ := 𝒟.δ) (h := h) gc
        -- the counts
        have g3 : ∀ ty e b, 8 * (cE3 (A + 1) A D * prin 32 (A + 1) (fun e b _ =>
            ((fB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I₀ (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b).card
                : ℝ)) e b 0) =
            prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu (h, ty) x e b g s) e b s := by
          intro ty e b
          have q1 : (𝒟.L3 o sd I₀ E x h ty e b g).Tp s = lblT3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ
              (𝒟.bk s) x (sd g s (gi l w s x)) (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I₀
                (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b := filter_true_of_mem fun _ _ => hrt
          have q2 : Nu (h, ty) x e b g s = ((fB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x
              (sd g s (gi l w s x)) (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I₀
                (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b).card : ℝ) := by
            rw [hNu]
            show (((𝒟.L3 o sd I₀ E x h ty e b g).Tp s).card : ℝ) = _
            rw [q1, lblT3_card]
          unfold prin
          beta_reduce
          rw [← q2]
          ring
        have g4 : 8 * (cE3 (A + 1) A D * ∑ ty ∈ Fintype.piFinset fun _ : Fin 3 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
            prin 32 (A + 1) (fun e b _ => ((fB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x
              (sd g s (gi l w s x)) (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I₀
                (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h ty e b).card : ℝ)) e b 0) =
            ∑ ty ∈ Fintype.piFinset fun _ : Fin 3 => tyS, ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
              prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu (h, ty) x e b g s) e b s := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun ty _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun b _ => g3 ty e b
        rw [← hKh h] at g1
        -- the error of the discarded pairs
        have g6 : 0 ≤ ∑ F ∈ fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
            ∏ k, 𝒟.am g s x (o.succAbove k) (F k) :=
          sum_nonneg fun F _ => prod_nonneg fun k _ => 𝒟.am_nonneg g s x (o.succAbove k) _
        have g7 : cE3 (A + 1) A D * (I₀ * (𝒟.τ + sT0 x (gs w s) (sd g s (gi l w s x)) / 𝒟.U) +
            2 * ((2 : ℝ) ^ I₀)⁻¹ * sT0 x (gs w s) (sd g s (gi l w s x))) ≤ Et := by
          rw [hEt]
          have q1 := hSb g s x hAc
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl 𝒟.τ)
            (div_le_div_of_nonneg_right q1 hU0.le)) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left q1 (by positivity))) hcK
        have g8 : 0 ≤ Et := by
          rw [hEt]
          exact mul_nonneg hcK (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg H.τ0.le (div_nonneg hSb0 hU0.le)))
            (mul_nonneg (by positivity) hSb0))
        have g9 := (mul_le_mul_of_nonneg_right g7 g6).trans (mul_le_mul_of_nonneg_left g2 g8)
        have g10 : cE3 (A + 1) A D * (I₀ * (sT0 x (gs w s) (sd g s (gi l w s x)) * (𝒟.τ * Am ^ 2))) ≤
            cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hSb g s x hAc)
            (mul_nonneg H.τ0.le (pow_nonneg hAm0 2))) (Nat.cast_nonneg _)) hcK
        have g11 : 0 ≤ cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2))) :=
          mul_nonneg hcK (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hSb0 (mul_nonneg H.τ0.le (pow_nonneg hAm0 2))))
        have g12 := mul_le_mul g10 g2c (Nat.cast_nonneg _) g11
        have g13 : 8 * ((𝔅.N : ℝ) ^ 3 * (Et * Am ^ 3 + cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2))))) =
            8 * (Et * ((𝔅.N : ℝ) ^ 3 * Am ^ 3) + cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2))) * (𝔅.N : ℝ) ^ 3) := by ring
        rw [← g4, g13]
        linarith
      -- all heights
      have h3 : 8 * (((hup 𝒟.δ 𝒟.Jm).card : ℝ)⁻¹ * ∑ h ∈ hup 𝒟.δ 𝒟.Jm, Kh h) ≤
          ∑ t ∈ hup 𝒟.δ 𝒟.Jm ×ˢ (Fintype.piFinset fun _ : Fin 3 => tyS), ∑ e ∈ 𝓔, ∑ b ∈ 𝓑,
            prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu t x e b g s) e b s +
              8 * ((hup 𝒟.δ 𝒟.Jm).card * ((𝔅.N : ℝ) ^ 3 * (Et * Am ^ 3 +
                cE3 (A + 1) A D * (I₀ * (Sb * (𝒟.τ * Am ^ 2)))))) := by
        have q1 := mul_le_mul_of_nonneg_left (avg_le_sum hKh0) (by norm_num : (0 : ℝ) ≤ 8)
        have q2 := sum_le_sum h2
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at q2
        rw [sum_product]
        refine q1.trans (q2.trans (le_of_eq ?_))
        ring
      -- the coefficients
      have h4 : ∏ k, ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x k,
          ‖𝒟.co g s x (o.succAbove k) m‖ ≤ Bβ ^ 3 := by
        have q1 : ∀ k ∈ (univ : Finset (Fin 3)), ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x k,
            ‖𝒟.co g s x (o.succAbove k) m‖ ≤ Bβ := fun k _ =>
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans (hβ g s x hAc (o.succAbove k))
        refine (prod_le_prod₀ (fun k _ => sum_nonneg fun _ _ => norm_nonneg _) q1).trans (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]
      have h5 := erB_nonneg (L₁ := A + 1) (A := A) hD H.ε0 H.U1 hee0 H.Cf1 hSb0
      have h6 : 2 * erE (A + 1) A D 𝔅.ε 𝒟.U (𝔅.e + 𝔅.e') 𝔅.Cf x (gs w s) (sd g s (gi l w s x)) *
          ∏ k, ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x k, ‖𝒟.co g s x (o.succAbove k) m‖ ≤
            2 * erB (A + 1) A D 𝔅.ε 𝒟.U (𝔅.e + 𝔅.e') 𝔅.Cf Sb * Bβ ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (erE_le hD H.ε0 H.U1 hee0 H.Cf1 hσs (hSb g s x hAc)) zero_le_two) h4
          (prod_nonneg fun k _ => sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg zero_le_two h5)
      have h7 : ∑ h ∈ hup 𝒟.δ 𝒟.Jm, Kh h = ∑ h ∈ hup 𝒟.δ 𝒟.Jm,
          ∑ F ∈ fT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h,
            kE (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x)) (A + 1) A I₀ D
              (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F * ∏ k, 𝒟.am g s x (o.succAbove k) (F k) :=
        sum_congr rfl fun h _ => hKh h
      rw [h7] at h3
      refine h1.trans ((add_le_add h3 h6).trans (le_of_eq ?_))
      unfold Er3
      rw [hEt, add_assoc]
    -- all groups
    have hP0 : ∀ (g : 𝒢) (t : ℕ × (Fin 3 → ℤ × ℤ)) (e : Fin 4 → ℤ) (b : Band),
        0 ≤ prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu t x e b g s) e b s := fun g t e b =>
      prin_nonneg h256 (hNu0 t x e b g s)
    have hall := agg (univ.filter fun g => 𝒟.Ac g s (gi l w s x)) (hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 3 => tyS) 𝓔 𝓑 _
      (fun g t e b => prin (256 * cE3 (A + 1) A D) (A + 1) (fun e b s => Nu t x e b g s) e b s) hP0 hone
    refine hz1.trans ((add_le_add hall (le_refl (err0 (s, gi l w s x)))).trans (le_of_eq ?_))
    exact add_assoc _ _ _

end

end TrilinearHilbert.Manuscript.Core

/-!
# Proposition 9.3: the finite ranges of the bins, and Proposition 8.12 for all choices (pp. 76-77, 87-90)

* `tySet`, `eSet`, `bandSet` — the finite sets of types, amplitude bins and bands; `tyF_mem`, `band_bd`;
* **`bins4`**, **`bins3`** — the tested tuples lie in them;
* `mkU_sz` — the size of a use is at least its threshold;
* **`top_role`** — Proposition 8.12 for one role and all heights, types and amplitude thresholds, from the total lengths of
  the first tops (`tops_measure`);
* **`top_all`** — one exceptional set for the four roles.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-! ### The finite ranges -/

/-- The types of components with at most `N` modes. -/
def tySet (N : ℕ) : Finset (ℤ × ℤ) := Icc 0 (flog N) ×ˢ Icc 0 (flog N)

/-- The amplitude bins between the threshold `τ` and the bound `A`. -/
def eSet (τ A : ℝ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Icc (bx τ) (bx A)

/-- The bands of the tests with cutoff `U` and at most `I` shells. -/
def bandSet (U : ℝ) (I : ℕ) : Finset Band :=
  range ((-bx (1 / U)).toNat + 1) ×ˢ (range ((bx U).toNat + 1) ×ˢ range (I + 1))

theorem flog_nonneg {n : ℕ} (h : 1 ≤ n) : 0 ≤ flog n := by
  rw [← flog_one]
  exact flog_mono (le_refl 1) h

theorem bx_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : bx x ≤ bx y := Int.log_mono_right hx h

theorem bx_one : bx 1 = 0 := by
  have h1 := bx_pow 0
  rw [pow_zero, Nat.cast_zero] at h1
  exact h1

/-- **The parameters of a band of the tests.** -/
theorem band_bd {U : ℝ} (hU : 1 ≤ U) {I : ℕ} {b : Band} (hb : b ∈ bandSet U I) :
    1 / (2 * U) ≤ muB b ∧ nuB b ≤ 2 * U ∧ (2 : ℝ) ^ b.2.2 ≤ 2 ^ I := by
  have hU0 : 0 < U := by linarith
  obtain ⟨h1, h2⟩ := mem_product.1 hb
  obtain ⟨h2, h3⟩ := mem_product.1 h2
  have h1' := Nat.lt_succ_iff.1 (mem_range.1 h1)
  have h2' := Nat.lt_succ_iff.1 (mem_range.1 h2)
  have h3' := Nat.lt_succ_iff.1 (mem_range.1 h3)
  have hd0 : 0 < 1 / U := one_div_pos.2 hU0
  refine ⟨?_, ?_, pow_le_pow_right₀ one_le_two h3'⟩
  · have g1 : bx (1 / U) ≤ 0 := by
      rw [← bx_one]
      refine bx_mono hd0 ?_
      rw [div_le_one hU0]
      exact hU
    have g2 : (((-bx (1 / U)).toNat : ℕ) : ℤ) = -bx (1 / U) := Int.toNat_of_nonneg (by omega)
    have g3 : (((-bx (1 / U)).toNat : ℕ) : ℝ) = -(bx (1 / U) : ℝ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) g2
    have g4 : (b.1 : ℝ) ≤ -(bx (1 / U) : ℝ) := by
      rw [← g3]
      exact_mod_cast h1'
    have g5 : tw (bx (1 / U) : ℝ) ≤ muB b := tw_mono (by linarith)
    have g6 := (bin_exp hd0).2
    have g7 : 1 / (2 * U) = 1 / U / 2 := by rw [div_div, mul_comm]
    rw [g7]
    linarith
  · have g1 : 0 ≤ bx U := by
      rw [← bx_one]
      exact bx_mono one_pos hU
    have g2 : (((bx U).toNat : ℕ) : ℤ) = bx U := Int.toNat_of_nonneg g1
    have g3 : (((bx U).toNat : ℕ) : ℝ) = (bx U : ℝ) := by exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) g2
    have g4 : (b.2.1 : ℝ) ≤ (bx U : ℝ) := by
      rw [← g3]
      exact_mod_cast h2'
    have g5 : nuB b ≤ tw ((bx U : ℝ) + 1) := tw_mono (by linarith)
    have g6 : tw 1 = 2 := Real.rpow_one 2
    rw [tw_add, g6] at g5
    linarith [(bin_exp hU0).1]

theorem band_lo_mem {U μ : ℝ} (hU : 1 ≤ U) (h : 1 / U ≤ μ) : (-bx μ).toNat ∈ range ((-bx (1 / U)).toNat + 1) := by
  have h1 := bx_mono (one_div_pos.2 (by linarith)) h
  refine mem_range.2 (Nat.lt_succ_iff.2 (Int.toNat_le_toNat ?_))
  omega

theorem band_hi_mem {U ν : ℝ} (h1 : 1 ≤ ν) (h : ν ≤ U) : (bx ν).toNat ∈ range ((bx U).toNat + 1) :=
  mem_range.2 (Nat.lt_succ_iff.2 (Int.toNat_le_toNat (bx_mono (by linarith) h)))

section Types

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ}

/-- The type of a successful component lies in the finite set. -/
theorem tyF_mem [Nonempty (Fin d')] (𝔐 : MData Sc d' Prim l w) {Jm : ℕ} {δ : ℝ} {i h N : ℕ} {x : ℝ} {m₀ : Fin d'}
    (hN : ((𝔐.sy x).list i).card ≤ N)
    (H : ∃ m ∈ (𝔐.sy x).F i h m₀, (𝔐.sy x).Good i h m ∧ (𝔐.sy x).Core Jm δ i m) :
    tyF 𝔐 Jm δ i h x ((𝔐.sy x).F i h m₀) ∈ tySet N := by
  obtain ⟨m, _, h2, _, _, h5, _⟩ := suc_data 𝔐 H
  rw [← h5]
  have g1 : m ∈ (𝔐.sy x).E i (h - 𝔐.lag) m := self_mem_comp _ h2
  have g2 : ((𝔐.sy x).E i (h - 𝔐.lag) m).card ≤ N := (card_le_card (filter_subset _ _)).trans hN
  have g3 : 1 ≤ ((𝔐.sy x).E i (h - 𝔐.lag) m).card := card_pos.2 ⟨m, g1⟩
  have g4 : 1 ≤ (((𝔐.sy x).E i (h - 𝔐.lag) m).image 𝔐.prim).card := card_pos.2 ⟨_, mem_image_of_mem _ g1⟩
  have g5 : (((𝔐.sy x).E i (h - 𝔐.lag) m).image 𝔐.prim).card ≤ N := card_image_le.trans g2
  show (flog (((𝔐.sy x).E i (h - 𝔐.lag) m).image 𝔐.prim).card, flog ((𝔐.sy x).E i (h - 𝔐.lag) m).card) ∈ tySet N
  exact mem_product.2 ⟨mem_Icc.2 ⟨flog_nonneg g4, flog_mono g4 g5⟩, mem_Icc.2 ⟨flog_nonneg g3, flog_mono g3 g2⟩⟩

end Types

section Bins

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Nonempty (Fin d')] {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud}
  {𝓑 : Finset Band}

/-- **The bins of the tested tuples**, four core roles. -/
theorem bins4 (H : 𝒟.Ok 𝔅 𝓑) (I : ℕ) {Am A : ℝ} (hAA : Am ≤ A)
    (hAm : ∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am) (g : 𝒢) (s : ℕ) (x : ℝ) (hAc : 𝒟.Ac g s (gi l w s x))
    (h : ℕ) (F : Fin 4 → Finset (Fin d')) (hF : F ∈ fG (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x
      (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ (fun F j => 𝒟.am g s x j (F j)) h) :
    (∀ j, tyT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h F j ∈ tySet 𝔅.N) ∧
      eB (fun F j => 𝒟.am g s x j (F j)) F ∈ eSet 𝒟.τ A ∧
        bB (mnT (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h F) ∈
          bandSet 𝒟.U I := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hF
  obtain ⟨t, ht, rfl⟩ := mem_image.1 h1
  have hl : ∀ j, t j ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 ht j)).1
  have hsS := (H.rg g s _ hAc).1
  refine ⟨fun j => tyF_mem ((𝒟.rl j).𝔐 g) ((H.ana j g).card x (H.xR hAc) (𝒟.bk s) (H.bkO.lt s hsS)) (h2 j), ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun j => mem_Icc.2 ⟨bx_mono H.τ0 (h3 j), ?_⟩
    exact bx_mono (lt_of_lt_of_le H.τ0 (h3 j)) ((hAm g s x hAc j h (t j) (hl j)).trans hAA)
  · obtain ⟨F, hFd⟩ : ∃ F, F = cT (fun j => (𝒟.rl j).𝔐 g) (𝒟.bk s) x h t := ⟨_, rfl⟩
    rw [← hFd] at h4 ⊢
    refine mem_product.2 ⟨band_lo_mem H.U1 h4, mem_product.2 ⟨band_hi_mem (mnT_bd F).2.2 ?_, ?_⟩⟩
    · unfold mnT
      split_ifs with HR
      · have hR := HR.choose_spec.choose_spec
        exact max_le H.U1 (max_le hR.mq hR.mt)
      · exact H.U1
    · show (bx 1).toNat ∈ range (I + 1)
      rw [bx_one]
      exact mem_range.2 (Nat.succ_pos I)

/-- **The bins of the tested pairs**, three core roles. -/
theorem bins3 (H : 𝒟.Ok 𝔅 𝓑) (o : Fin 4) {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (HS : SideO 𝒟 sd) (I : ℕ) {Am Sb A : ℝ} (hAA : Am ≤ A)
    (hSA : Sb ≤ A) (hAm : ∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am)
    (hSb : ∀ g s x, 𝒟.Ac g s (gi l w s x) → sT0 x (gs w s) (sd g s (gi l w s x)) ≤ Sb) (g : 𝒢) (s : ℕ) (x : ℝ)
    (hAc : 𝒟.Ac g s (gi l w s x)) (h : ℕ) (p : (Fin 3 → Finset (Fin d')) × ℕ)
    (hp : p ∈ fG3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
      (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U 𝒟.τ I (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h) :
    (∀ k, tyT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) x h p.1 k ∈ tySet 𝔅.N) ∧
      eB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
        (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) (fun F k => 𝒟.am g s x (o.succAbove k) (F k)) h p ∈ eSet 𝒟.τ A ∧
        bB3 (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) 𝒟.U h p ∈
          bandSet 𝒟.U I := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.1 hp
  obtain ⟨F, q⟩ := p
  obtain ⟨h1a, h1b⟩ := mem_product.1 h1
  obtain ⟨t, ht, hFt⟩ := mem_image.1 h1a
  have hl : ∀ k, t k ∈ (((𝒟.rl (o.succAbove k)).𝔐 g).sy x).list (𝒟.bk s) := fun k =>
    (mem_filter.1 (Fintype.mem_piFinset.1 ht k)).1
  have hsS := (H.rg g s _ hAc).1
  obtain ⟨θ, hθ⟩ := HS.side H.w0 hAc
  have hFk : ∀ k, F k = (((𝒟.rl (o.succAbove k)).𝔐 g).sy x).F (𝒟.bk s) h (t k) := fun k => (congrFun hFt k).symm
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have g1 : ∃ m ∈ F k, (((𝒟.rl (o.succAbove k)).𝔐 g).sy x).Good (𝒟.bk s) h m ∧
        (((𝒟.rl (o.succAbove k)).𝔐 g).sy x).Core 𝒟.Jm 𝒟.δ (𝒟.bk s) m := h2 k
    show tyF ((𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk s) h x (F k) ∈ tySet 𝔅.N
    rw [hFk k] at g1 ⊢
    exact tyF_mem _ ((H.ana (o.succAbove k) g).card x (H.xR hAc) (𝒟.bk s) (H.bkO.lt s hsS)) g1
  · refine Fintype.mem_piFinset.2 fun j => ?_
    show bx (ins o (bT (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) (𝒟.gau g) o 𝒟.Jm 𝒟.δ (𝒟.bk s) x (sd g s (gi l w s x))
      (xiv (𝒟.gau g).ϑ (h - 𝒟.lag)) (gs w s) (𝒟.B h) h F q) (fun k => 𝒟.am g s x (o.succAbove k) (F k)) j) ∈ Icc (bx 𝒟.τ) (bx A)
    rcases role_cases o j with rfl | ⟨k, rfl⟩
    · rw [ins_o]
      refine mem_Icc.2 ⟨bx_mono H.τ0 h4, bx_mono (lt_of_lt_of_le H.τ0 h4) ?_⟩
      exact ((bL_le (HS.ms g s _ hAc) hθ).trans (hSb g s x hAc)).trans hSA
    · rw [ins_s]
      refine mem_Icc.2 ⟨bx_mono H.τ0 (h3 k), bx_mono (lt_of_lt_of_le H.τ0 (h3 k)) ?_⟩
      show 𝒟.am g s x (o.succAbove k) (F k) ≤ A
      rw [hFk k]
      exact (hAm g s x hAc (o.succAbove k) h (t k) (hl k)).trans hAA
  · refine mem_product.2 ⟨band_lo_mem H.U1 h5, mem_product.2 ⟨band_hi_mem (mn3_bd F).2.2 ?_, ?_⟩⟩
    · unfold mn3
      split_ifs with HR
      · exact max_le H.U1 HR.choose_spec.mt
      · exact H.U1
    · show (bx ((2 : ℝ) ^ q)).toNat ∈ range (I + 1)
      rw [bx_pow, Int.toNat_natCast]
      exact mem_range.2 ((mem_range.1 h1b).trans (Nat.lt_succ_self I))

/-- The upper end of the amplitude bins. -/
theorem eSet_le {τ A : ℝ} : ∀ e ∈ eSet τ A, ∀ i, e i ≤ (((bx A).toNat : ℕ) : ℤ) := fun e he i =>
  (mem_Icc.1 (Fintype.mem_piFinset.1 he i)).2.trans (Int.self_le_toNat _)

end Bins

/-! ### Proposition 8.12 for all choices -/

section Tops

variable {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] [Nonempty (Fin d')]
  {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} {𝓑 : Finset Band}

/-- **The size of a use is at least the threshold.** -/
theorem mkU_sz {birth : Fin d' → Set ℝ} {φ : ℝ → Fin d' → ℂ} {α : Fin d' → ℝ} {𝔐g : 𝒢 → MData Sc d' Prim l w}
    {hΨ : ∀ m, MemLp (birthColumn birth φ α m) 2 ((volume : Measure ℝ).restrict (Ro l w))}
    {β : 𝒢 → ℕ → ℤ → Fin d' → ℂ} {Jm : ℕ} {δ e₀ : ℝ} {bk : ℕ → ℕ} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {Dm h nB : ℕ}
    {t : ℤ × ℤ} {σ2 : ℝ} (hbk : BkOk Sc bk S nB) (u : Uix 𝔐g hΨ β Jm δ e₀ bk S Ac Dm h t σ2) :
    σ2 ≤ sigF (𝔐g ((mkU hbk).grp u)) hΨ Jm δ e₀ ((mkU hbk).blk u) ((mkU hbk).dp u) ((mkU hbk).pt u) ((mkU hbk).bt β u)
      ((mkU hbk).cmp u) := by
  have h1 := u.2.2.2.2.2
  have h2 := u.2.2.1.choose_spec.2
  show σ2 ≤ sigF (𝔐g u.1.1) hΨ Jm δ e₀ (bk u.1.2.1.val) u.1.2.1.val (lpt l w u.1.2.1.val (u.1.2.2.1.val : ℤ))
    (β u.1.1 (bk u.1.2.1.val) (gi l w (Sc.vb (bk u.1.2.1.val)) (lpt l w u.1.2.1.val (u.1.2.2.1.val : ℤ))))
      (((𝔐g u.1.1).sy (lpt l w u.1.2.1.val (u.1.2.2.1.val : ℤ))).F (bk u.1.2.1.val) h u.2.2.1.choose)
  rw [← h2]
  exact h1

theorem GData.Top.mono {hbk : BkOk Sc 𝒟.bk 𝒟.S 𝔅.nB} {Dm NT : ℕ} {E E' : Set ℝ} {Cp Cp' : ℝ} {j : Fin 4} {h : ℕ} {t : ℤ × ℤ}
    {e : ℤ} (H : 𝒟.Top 𝔅.nB hbk Dm E Cp NT j h t e) (hE : E ⊆ E') (hC : Cp ≤ Cp') : 𝒟.Top 𝔅.nB hbk Dm E' Cp' NT j h t e where
  Dmb := H.Dmb
  C0 := H.C0.trans hC
  nt := H.nt
  cnt := fun y hy => (H.cnt y fun h => hy (hE h)).trans (div_le_div_of_nonneg_right hC (sq_nonneg _))

/-- **Proposition 8.12 for one role** and all heights in `Hs`, types in `tyS` and exponents in `EE`.

`Rg` are the retained `v_b`-cells of the groups; `hβ`, `hZ` describe the lifted frozen output `Zl` on them; `h₁` is `tops_rows`
for the uses of the choice and `h₂` is Proposition 8.9; `herr` says that the smallest threshold dominates the additive errors. -/
theorem top_role (H : 𝒟.Ok 𝔅 𝓑) (j : Fin 4) {Dm NT : ℕ} (hDm : ∀ s ∈ 𝒟.S, s < Dm)
    (hnt : ∀ y, (univ.filter fun p : 𝒢 × Fin d' => ∃ s ∈ 𝒟.S, 𝒟.Ac p.1 s (gi l w s y) ∧
      p.2 ∈ (((𝒟.rl j).𝔐 p.1).sy y).list (𝒟.bk s)).card ≤ NT)
    (Hs : Finset ℕ) (tyS : Finset (ℤ × ℤ)) (EE : Finset ℤ) {Rg : 𝒢 → ℕ → ℤ → Prop}
    (hRg : ∀ g s (c : ℕ), 𝒟.Ac g s c → Rg g (𝒟.bk s) (gi l w (Sc.vb (𝒟.bk s)) (lpt l w s (c : ℤ)))) {Bβ : ℝ}
    (hβ : ∀ G i c, i < 𝔅.nB → Rg G i c → ∑ m ∈ Modes.avl ((𝒟.rl j).𝔐 G) i c, ‖(𝒟.rl j).β G i c m‖ ≤ Bβ) {Zl : 𝒢 → ℕ → LV d' l w}
    (hZ : ∀ G i c, i < 𝔅.nB → Rg G i c → RR (cS_meas l w (Sc.vb i) c) (Zl G i) =
      cu (𝒟.rl j).hΨ (Sc.vb i) c (Modes.avl ((𝒟.rl j).𝔐 G) i c) ((𝒟.rl j).β G i c)) {Kd : ℕ}
    (hKd : ∀ i < 𝔅.nB, Sc.tb i + 1 ≤ Sc.vb i + Kd) {κ S₁ S₂ ε : ℝ} (hκ : ∀ G, 2 * 𝔅.Dc / ((𝒟.rl j).𝔐 G).Xi + 𝔅.δc ≤ κ)
    (hW : 0 ≤ 𝔅.W) (herr : ∀ e ∈ EE, (8 * (κ ^ 2 * (𝔅.N * 𝔅.W)) + 𝒟.e₀) * Bβ ^ 2 ≤ tw (e : ℝ) ^ 2 / 4 / 2)
    (h₁ : ∀ h ∈ Hs, ∀ t ∈ tyS, ∀ e ∈ EE, ∑ k : {u // (mkU (𝔐g := (𝒟.rl j).𝔐) (hΨ := (𝒟.rl j).hΨ) (β := (𝒟.rl j).β)
      (Jm := 𝒟.Jm) (δ := 𝒟.δ) (e₀ := 𝒟.e₀) (Ac := 𝒟.Ac) (Dm := Dm) (h := h) (t := t) (σ2 := tw (e : ℝ) ^ 2 / 4) H.bkO).top u},
        ‖rP (𝒟.rl j).hΨ ((mkU H.bkO).dp k.1) ((mkU H.bkO).cl k.1 : ℤ) ((mkU H.bkO).cmp k.1)
          (Zl ((mkU H.bkO).grp k.1) ((mkU H.bkO).blk k.1))‖ ^ 2 ≤ S₁)
    (h₂ : ∑ G, ∑ i ∈ range 𝔅.nB, ‖Vs ((𝒟.rl j).𝔐 G) (Rg G) 𝒟.Jm 𝒟.δ (𝒟.rl j).hΨ ((𝒟.rl j).β G) i‖ ^ 2 ≤ S₂)
    (hS : 0 < 16 * S₁ + 16 * Kd * S₂) (hε : 0 < ε) :
    ∃ E : Set ℝ, (mur l w) E ≤ ENNReal.ofReal (ε * w) ∧ ∀ h ∈ Hs, ∀ t ∈ tyS, ∀ e ∈ EE,
      𝒟.Top 𝔅.nB H.bkO Dm E (4 * (((Hs.card * (tyS.card * EE.card) : ℕ) : ℝ) * (16 * S₁ + 16 * Kd * S₂) / (ε * w))) NT j h t e := by
  have hw := H.w0
  have hεw : 0 < ε * w := mul_pos hε hw
  -- the choices
  obtain ⟨Θs, hΘs⟩ : ∃ Θs, Θs = Hs ×ˢ (tyS ×ˢ EE) := ⟨_, rfl⟩
  have hcard : Fintype.card {p // p ∈ Θs} = Hs.card * (tyS.card * EE.card) := by
    rw [Fintype.card_coe, hΘs, card_product, card_product]
  rcases Θs.eq_empty_or_nonempty with h0 | h0
  · -- no choice
    refine ⟨∅, by rw [measure_empty]; exact bot_le, fun h hh t ht e he => ?_⟩
    have h1 : (h, t, e) ∈ Θs := by
      rw [hΘs]
      exact mem_product.2 ⟨hh, mem_product.2 ⟨ht, he⟩⟩
    rw [h0] at h1
    exact absurd h1 (notMem_empty _)
  have hmem' : ∀ z ∈ Θs, z.1 ∈ Hs ∧ z.2.1 ∈ tyS ∧ z.2.2 ∈ EE := fun z h1 => by
    rw [hΘs] at h1
    obtain ⟨q1, q2⟩ := mem_product.1 h1
    obtain ⟨q2, q3⟩ := mem_product.1 q2
    exact ⟨q1, q2, q3⟩
  have hmem : ∀ p : {p // p ∈ Θs}, p.1.1 ∈ Hs ∧ p.1.2.1 ∈ tyS ∧ p.1.2.2 ∈ EE := fun p => hmem' p.1 p.2
  have hsm : ∀ G, (2 * 𝔅.Dc / ((𝒟.rl j).𝔐 G).Xi + 𝔅.δc) * (𝔅.N * 𝔅.W) ≤ 1 := by
    intro G
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (H.ana j G).κ0) (H.sm j G)
    rcases Nat.eq_zero_or_pos 𝔅.N with h1 | h1
    · rw [h1, Nat.cast_zero, zero_mul, zero_mul]
    · have h2 : (1 : ℝ) ≤ 𝔅.N := by exact_mod_cast h1
      exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hW) h2
  have hcp : 0 < Fintype.card {p // p ∈ Θs} := by
    rw [Fintype.card_coe]
    exact card_pos.2 h0
  obtain ⟨E, hE1, hE2⟩ := prop_8_12 (𝔐g := (𝒟.rl j).𝔐) (nB := 𝔅.nB) hw (Θ := {p // p ∈ Θs}) (ht := fun p => p.1.1)
    (𝒰s := fun p => Uix (𝒟.rl j).𝔐 (𝒟.rl j).hΨ (𝒟.rl j).β 𝒟.Jm 𝒟.δ 𝒟.e₀ 𝒟.bk 𝒟.S 𝒟.Ac Dm p.1.1 p.1.2.1
      (tw (p.1.2.2 : ℝ) ^ 2 / 4)) (fun _ => mkU H.bkO) (σ2 := fun p => tw (p.1.2.2 : ℝ) ^ 2 / 4)
    (fun p => div_pos (pow_pos (tw_pos _) 2) (by norm_num)) (S := 16 * S₁ + 16 * Kd * S₂) (ε := ε) hS hε hcp fun p => by
      obtain ⟨q1, q2, q3⟩ := hmem p
      refine tops_measure (𝔘 := mkU H.bkO) (hΨ := (𝒟.rl j).hΨ) (Rg := Rg) (β := (𝒟.rl j).β) hw (H.ana j) hsm (fun u => ?_) hβ hZ
        hKd H.e00 hκ hW (fun u => mkU_sz H.bkO u) (herr _ q3) (h₁ _ q1 _ q2 _ q3) h₂
      exact hRg u.1.1 u.1.2.1.val u.1.2.2.1.val u.2.1.2.2
  refine ⟨E, hE1, fun h hh t ht e he => ?_⟩
  have hp : (h, t, e) ∈ Θs := by
    rw [hΘs]
    exact mem_product.2 ⟨hh, mem_product.2 ⟨ht, he⟩⟩
  refine ⟨hDm, mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hS.le) hεw.le), hnt, fun y hy => ?_⟩
  have h3 := hE2 y hy ⟨(h, t, e), hp⟩
  rw [hcard] at h3
  refine h3.trans (le_of_eq ?_)
  show ((Hs.card * (tyS.card * EE.card) : ℕ) : ℝ) * (16 * S₁ + 16 * Kd * S₂) / (ε * w) / (tw (e : ℝ) ^ 2 / 4) =
    4 * (((Hs.card * (tyS.card * EE.card) : ℕ) : ℝ) * (16 * S₁ + 16 * Kd * S₂) / (ε * w)) / tw (e : ℝ) ^ 2
  rw [div_div_eq_mul_div, mul_comm]

/-- **One exceptional set for the four roles.** -/
theorem top_all {hbk : BkOk Sc 𝒟.bk 𝒟.S 𝔅.nB} {Dm NT : ℕ} {Cp ε : ℝ} (hw : 0 < w) (hε : 0 ≤ ε) (Hs : Finset ℕ)
    (tyS : Finset (ℤ × ℤ)) (EE : Finset ℤ) (h : ∀ j, ∃ E : Set ℝ, (mur l w) E ≤ ENNReal.ofReal (ε * w) ∧
      ∀ h ∈ Hs, ∀ t ∈ tyS, ∀ e ∈ EE, 𝒟.Top 𝔅.nB hbk Dm E Cp NT j h t e) :
    ∃ E : Set ℝ, (mur l w) E ≤ ENNReal.ofReal (4 * ε * w) ∧ ∀ j, ∀ h ∈ Hs, ∀ t ∈ tyS, ∀ e ∈ EE,
      𝒟.Top 𝔅.nB hbk Dm E Cp NT j h t e := by
  choose E h1 h2 using h
  refine ⟨⋃ j, E j, ?_, fun j q hq t ht e he => (h2 j q hq t ht e he).mono (Set.subset_iUnion E j) (le_refl _)⟩
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine congrArg ENNReal.ofReal ?_
  push_cast
  ring

end Tops

end

end TrilinearHilbert.Manuscript.Core

/-!
# Proposition 9.3 with the finite ranges of the tests (pp. 88-90)

`cells_four` and `cells_three` with the types of components of at most `N` modes, the amplitude bins between the threshold and
the bound `A`, and the bands of the tests with cutoff `U`.  No condition on the bins is left.

* **`core_four`** — four core roles;
* **`core_three`** — three core roles with a side argument in the role `o`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open scoped Classical

noncomputable section

/-- **Four core roles on all retained cells**, equation (37). -/
theorem core_four : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} (I₀ : ℕ) (H : 𝒟.Ok 𝔅 (bandSet 𝒟.U I₀))
    {Dm NT Dd L : ℕ} {E : Set ℝ} {Cp θ η D R Am A Bβ : ℝ},
    (∀ h ∈ hup 𝒟.δ 𝒟.Jm, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * 𝒟.B h) ≤ 𝔅.Qb h) → Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (8 * 𝒟.U) ≤ 𝒟.Ξ / 2 →
    (∀ j, ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ t ∈ tySet 𝔅.N, ∀ e ∈ Icc (bx 𝒟.τ) (bx A), 𝒟.Top 𝔅.nB H.bkO Dm E Cp NT j h t e) →
    1 ≤ Cp → (NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D → 1 ≤ L →
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ) (z : ℕ × ℤ → ℂ) (err0 : ℕ × ℤ → ℝ), (∀ I ∈ cells, I.1 ∈ 𝒟.S) →
    (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) → (∀ I ∈ cells, 0 ≤ err0 I) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker L D (nW x (gs w I.1) (ker I)) ∧ Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun p : ℝ × ℝ => ker I p.1 p.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → ‖z I‖ ≤ ∑ g ∈ univ.filter (fun g => 𝒟.Ac g I.1 I.2),
      ‖fourLinearLocalForm (gs w I.1) (ker I) fun j y => ∑ m ∈ cL (fun j => (𝒟.rl j).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk I.1) x j,
        𝒟.co g I.1 x j m * (𝒟.rl j).φ y m‖ + err0 I) →
    0 ≤ Am → Am ≤ A → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am) →
    0 ≤ Bβ → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j,
      ∑ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ‖𝒟.co g s x j m‖ ≤ Bβ) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖z I‖ ≤
      η ^ (θ * (1 - p0)) * ((hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet 𝔅.N).card *
        cQ p0 θ (128 * cK L D) (cPl C 𝔅.dm 𝔅.Bn) Cp (bx A).toNat Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
        Er4 L D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) := by
  obtain ⟨C, Cres, hC, hres, HP⟩ := cells_four
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro Sc d' Prim l w 𝒢 _ _ 𝒟 𝔅 I₀ H Dm NT Dd L E Cp θ η D R Am A Bβ hr1 hr2 HT hCp hNT hθ hθ1 hη hD hL cells ker z err0 hS hret
    herr0 hker hkc hkR hz hAm0 hAA hAm hβ0 hβ
  have hc0 : 0 ≤ Cres * ((𝔅.dm : ℝ) + 1) ^ 2 := mul_nonneg hres.le (sq_nonneg _)
  exact HP H (tySet 𝔅.N) (eSet 𝒟.τ A) (Dm := Dm) (NT := NT) (E₀ := (bx A).toNat) (Dd := Dd) (L := L) (E := E) (Cp := Cp) (θ := θ)
    (η := η) (D := D) (R := R) (Am := Am) (Bβ := Bβ) hr1
    (fun b hb => (mul_le_mul_of_nonneg_left (by linarith [(band_bd H.U1 hb).2.1]) hc0).trans hr2)
    (fun j h hh t ht e he => HT j h hh t ht (e j) (Fintype.mem_piFinset.1 he j)) hCp hNT eSet_le hθ hθ1 hη hD hL cells ker z err0
    hS hret herr0 hker hkc hkR hz (fun g s x hAc h _ F hF => bins4 H I₀ hAA hAm g s x hAc h F hF) hAm0 hAm hβ0 hβ

/-- **Three core roles on all retained cells**, equation (37), with the physical side argument in the role `o`. -/
theorem core_three : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {Sc : Sched} {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝒟 : GData Sc d' Prim l w 𝒢} {𝔅 : Bud} (I₀ : ℕ) (H : 𝒟.Ok 𝔅 (bandSet 𝒟.U I₀)) (o : Fin 4)
    {sd : 𝒢 → ℕ → ℤ → ℝ → ℂ} (_ : SideO 𝒟 sd) {Dm NT Dd A₁ : ℕ} {E : Set ℝ} {Cp θ η D R Am A Bβ Sb : ℝ},
    (∀ h ∈ hup 𝒟.δ 𝒟.Jm, Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (4 * 𝒟.B h) ≤ 𝔅.Qb h) → Cres * ((𝔅.dm : ℝ) + 1) ^ 2 * (8 * 𝒟.U) ≤ 𝒟.Ξ / 2 →
    (∀ j, ∀ h ∈ hup 𝒟.δ 𝒟.Jm, ∀ t ∈ tySet 𝔅.N, ∀ e ∈ Icc (bx 𝒟.τ) (bx A), 𝒟.Top 𝔅.nB H.bkO Dm E Cp NT j h t e) →
    (∀ x, ∑ g, ∑ s ∈ 𝒟.S, (if 𝒟.ret E x g s then sz3 x (gs w s) (sd g s (gi l w s x)) else 0) ≤ Cp) →
    1 ≤ Cp → (NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ D →
    ∀ (cells : Finset (ℕ × ℤ)) (ker : ℕ × ℤ → ℝ → ℝ → ℂ) (z : ℕ × ℤ → ℂ) (err0 : ℕ × ℤ → ℝ), (∀ I ∈ cells, I.1 ∈ 𝒟.S) →
    (∀ I ∈ cells, ¬ (cS l w I.1 I.2 ⊆ E)) → (∀ I ∈ cells, 0 ≤ err0 I) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → Freq.Ker (A₁ + 1 + (A₁ + 2)) D (nW x (gs w I.1) (ker I)) ∧
      Supp4 (nW x (gs w I.1) (ker I))) →
    (∀ I ∈ cells, Continuous fun p : ℝ × ℝ => ker I p.1 p.2) → (∀ I ∈ cells, ∀ y t, ker I y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R) →
    (∀ I ∈ cells, ∀ x, gi l w I.1 x = I.2 → ‖z I‖ ≤ ∑ g ∈ univ.filter (fun g => 𝒟.Ac g I.1 I.2),
      ‖fourLinearLocalForm (gs w I.1) (ker I) (ins o (sd g I.1 I.2) fun k y =>
        ∑ m ∈ cL (fun k => (𝒟.rl (o.succAbove k)).𝔐 g) 𝒟.Jm 𝒟.δ (𝒟.bk I.1) x k,
          𝒟.co g I.1 x (o.succAbove k) m * (𝒟.rl (o.succAbove k)).φ y m)‖ + err0 I) →
    0 ≤ Am → Am ≤ A → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j h m₀, m₀ ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s) →
      𝒟.am g s x j ((((𝒟.rl j).𝔐 g).sy x).F (𝒟.bk s) h m₀) ≤ Am) →
    0 ≤ Bβ → (∀ g s x, 𝒟.Ac g s (gi l w s x) → ∀ j,
      ∑ m ∈ (((𝒟.rl j).𝔐 g).sy x).list (𝒟.bk s), ‖𝒟.co g s x j m‖ ≤ Bβ) →
    0 ≤ Sb → Sb ≤ A → (∀ g s x, 𝒟.Ac g s (gi l w s x) → sT0 x (gs w s) (sd g s (gi l w s x)) ≤ Sb) →
    ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * min η ‖z I‖ ≤
      η ^ (θ * (1 - p0)) * ((hup 𝒟.δ 𝒟.Jm ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet 𝔅.N).card *
        cQ p0 θ (256 * cE3 (A₁ + 1) A₁ D) (cPl C 𝔅.dm 𝔅.Bn) Cp (bx A).toNat Dd) * ((mur l w) Set.univ).toReal +
      ∑ I ∈ cells, ((mur l w) (cS l w I.1 I.2)).toReal * (((univ.filter fun g => 𝒟.Ac g I.1 I.2).card : ℝ) *
        Er3 A₁ I₀ D 𝒟.U 𝔅.ε (𝔅.e + 𝔅.e') 𝔅.Cf 𝒟.τ Sb Am Bβ (hup 𝒟.δ 𝒟.Jm).card 𝔅.N + err0 I) := by
  obtain ⟨C, Cres, hC, hres, HP⟩ := cells_three
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro Sc d' Prim l w 𝒢 _ _ 𝒟 𝔅 I₀ H o sd HS Dm NT Dd A₁ E Cp θ η D R Am A Bβ Sb hr1 hr2 HT hside hCp hNT hθ hθ1 hη hD cells ker
    z err0 hS hret herr0 hker hkc hkR hz hAm0 hAA hAm hβ0 hβ hSb0 hSA hSb
  have hc0 : 0 ≤ Cres * ((𝔅.dm : ℝ) + 1) ^ 2 := mul_nonneg hres.le (sq_nonneg _)
  exact HP H o HS (tySet 𝔅.N) (eSet 𝒟.τ A) (Dm := Dm) (NT := NT) (E₀ := (bx A).toNat) (Dd := Dd) (A := A₁) (I₀ := I₀) (E := E)
    (Cp := Cp) (θ := θ) (η := η) (D := D) (R := R) (Am := Am) (Bβ := Bβ) (Sb := Sb) hr1
    (fun b hb => (mul_le_mul_of_nonneg_left (by linarith [(band_bd H.U1 hb).2.1]) hc0).trans hr2)
    (fun j h hh t ht e he => HT j h hh t ht (e j) (Fintype.mem_piFinset.1 he j)) hside hCp hNT eSet_le hθ hθ1 hη hD cells ker z
    err0 hS hret herr0 hker hkc hkR hz (fun g s x hAc h _ p hp => bins3 H o HS I₀ hAA hSA hAm hSb g s x hAc h p hp) hAm0 hAm hβ0 hβ
    hSb0 hSb

end

end TrilinearHilbert.Manuscript.Core

/-!
# The parameters of Section 8.3 (pp. 66-67)

All parameters of the mode construction and of the frequency tests are given here by explicit formulas, in the order of the
paper, from the budgets `Inp` which are known beforehand:

precision `ε'`, translation bound `U`, Fourier cutoffs `n₀, n₁` → `Ξ` → `C_*, R_*, J_*` → `A₀` → the boxes `B_h, Q_h` at each height →
rational height `H` → gap factor `T` → block length `K`.

* `fou_mono`, **`fo_all`** — truncated Fourier series for all groups, uniformly in the offsets, with one constant `Cf`;
* `Inp`, `Inp.Ok` — the budgets; the definitions `Inp.pr`, …, `Inp.K` — the parameters;
* `prec`, `pre_lag` — the conditions on the precision and on the pre-lag;
* `qe`, `box_H` — the shift bounds `E_h = A₀^{h+1}` dominate the resolution boxes, and `H` dominates everything;
* `T_facts`, `K_facts` — the gap factor and the block length.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Cramer (cst)
open scoped Classical

noncomputable section

/-! ### The Fourier series -/

theorem fou_mono {d : ℕ} {𝒻 : Fou d} {𝒢 : Gau d} {e e' N₀ Cf Cf' : ℝ} (h : 𝒻.Ok 𝒢 e N₀ Cf) (he : e ≤ e') (hC : Cf ≤ Cf') :
    𝒻.Ok 𝒢 e' N₀ Cf' where
  cf := h.cf
  cm := fun j => (h.cm j).trans hC
  ca := fun j u => (h.ca j u).trans he
  rf := h.rf
  rm := h.rm.trans hC
  ra := fun x => (h.ra x).trans he

/-- **One choice of the Fourier series for all groups and offsets.** -/
theorem fo_all {𝒢 : Type*} {g₀ : ℕ} (hg : 5 ≤ g₀) {X Cf : ℝ} {dg : 𝒢 → ℕ} (gau : ∀ g, Gau (dg g))
    (hO : ∀ g, (gau g).Ok X) (hCf : ∀ g, fouK g₀ (gau g).δ X (dg g) (gau g).Q0 ≤ Cf) (n₀ : ℕ) :
    ∃ fo : ∀ g, (Fin 4 → Fin (dg g) → ℝ) → Fou (dg g), ∀ g, ∀ ρ : Fin 4 → Fin (dg g) → ℝ, (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
      (fo g ρ).Ok { gau g with ρ := ρ } (Cf / 2 ^ n₀) (2 ^ n₀) Cf := by
  have hone : ∀ g, ∀ ρ : Fin 4 → Fin (dg g) → ℝ, ∃ 𝒻 : Fou (dg g), (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) →
      𝒻.Ok { gau g with ρ := ρ } (Cf / 2 ^ n₀) (2 ^ n₀) Cf := by
    intro g ρ
    by_cases hρ : ∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1
    · have h1 : Gau.Ok { gau g with ρ := ρ } X := ⟨(hO g).mom, (hO g).δ0, (hO g).δ1, hρ, (hO g).hϑ, (hO g).Q1, (hO g).X0, (hO g).C1,
        (hO g).C2⟩
      obtain ⟨𝒻, h2⟩ := fou_exists hg h1 n₀
      have h3 : fouK g₀ (gau g).δ X (dg g) (gau g).Q0 ≤ Cf := hCf g
      exact ⟨𝒻, fun _ => fou_mono h2 (div_le_div_of_nonneg_right h3 (pow_nonneg zero_le_two n₀)) h3⟩
    · exact ⟨⟨fun _ => ∅, fun _ _ => 0, ∅, fun _ => 0⟩, fun h => absurd h hρ⟩
  choose fo hfo using hone
  exact ⟨fo, fun g ρ hρ => hfo g ρ hρ⟩

/-! ### The budgets and the parameters -/

/-- The least `n` found by the logarithm with `x ≤ 2^n`. -/
def c2 (x : ℝ) : ℕ := Nat.clog 2 ⌈x⌉₊

theorem c2_le (x : ℝ) : x ≤ 2 ^ c2 x := by
  have h1 : ⌈x⌉₊ ≤ 2 ^ c2 x := Nat.le_pow_clog one_lt_two _
  have h2 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ ((2 ^ c2 x : ℕ) : ℝ) := Nat.cast_le.2 h1
  refine (Nat.le_ceil x).trans (h2.trans (le_of_eq ?_))
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- **The budgets known before the choice of the parameters**: `D` bounds the number of modes on a path, the rational heights in
(21) and the denominator `Q₀`; `dm` is the dimension of the horizontal parameters; `M` the number of primaries at one cell; `W` the
inverse private weights; `Cf` the Fourier masses of the cutoffs and of the multiplier; `Λ` the quadratic coefficients at the first
match; `cr` the resolution constant of Proposition 9.2; `e₀` the energy tolerance; `U₀` a lower bound for the translation cutoff;
`κ₀` the tolerance of almost orthogonality; `I₀` the number of shells. -/
structure Inp where
  D : ℕ
  dm : ℕ
  I₀ : ℕ
  M : ℝ
  W : ℝ
  Cf : ℝ
  Λ : ℝ
  cr : ℝ
  e₀ : ℝ
  U₀ : ℝ
  κ₀ : ℝ

structure Inp.Ok (p : Inp) : Prop where
  D1 : 1 ≤ p.D
  M1 : 1 ≤ p.M
  W0 : 0 ≤ p.W
  Cf1 : 1 ≤ p.Cf
  Λ0 : 0 ≤ p.Λ
  cr0 : 0 ≤ p.cr
  e0 : 0 < p.e₀
  κ0 : 0 < p.κ₀

namespace Inp

variable (p : Inp)

/-- The precision `ε'`. -/
def pr : ℝ := min 1 (4 * p.e₀ / (3 * (p.Cf ^ 2 * p.D) + 1))

/-- The translation cutoff `U`. -/
def U : ℝ := max (max 1 p.U₀) (1 / p.pr)

/-- The tolerance `ε` of the tiny shifts. -/
def ε : ℝ := p.pr / (2 * Real.pi)

/-- The Fourier cutoff of the tests is `2^{n₀}`. -/
def n₀ : ℕ := c2 (2 * p.Cf / p.pr)

/-- The tolerance of almost orthogonality. -/
def κ : ℝ := min p.κ₀ (1 / (p.D * (p.D * p.W) + 1))

/-- The Fourier cutoff of the squares of the cutoffs is `Q₀ 2^{n₁}`. -/
def n₁ : ℕ := c2 (2 * p.Cf / p.κ)

/-- The frequency threshold `Ξ`. -/
def Ξ : ℝ := 1 + 16 * p.cr * p.U + 40 * p.U + 12 * 2 ^ p.I₀ + 4 * p.Cf / p.κ

/-- The Cramer constant `C_*`. -/
def C : ℕ := ∑ e ∈ range (p.dm + 1), cst e p.D + p.dm + 1

/-- The number `R_*` of heights lost at a change of rank. -/
def R : ℕ := Nat.clog 2 p.C + 11

/-- The number of heights which are not height-good for a primary. -/
def Ah : ℝ := (p.R : ℝ) * (2 * p.dm + 1)

/-- The number of heights `J_*`. -/
def J : ℕ := ⌈2 * (10 * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * p.Ah * harm ⌊p.M⌋₊) / (1 / 8192)⌉₊ + 2 ^ 15

/-- The base `A₀` of the shift bounds. -/
def A₀ : ℕ := 6 + 2 * 6 ^ p.R * (p.dm * (p.C ^ 3 * p.D)) + p.D * 2 ^ p.n₁ +
  ⌈6 ^ 8 * (288 + 4 * p.cr) * (17 * (p.D * 2 ^ p.n₀ + p.D + 1))⌉₊

/-- The box of the frequencies at the height `h`. -/
def B (h : ℕ) : ℝ := 1 + 16 * (p.D * 6 ^ (h - 10) * 2 ^ p.n₀ + p.D * (p.A₀ : ℝ) ^ (h - 10 + 1))

/-- The resolution box at the height `h`. -/
def Qb (h : ℕ) : ℝ := (288 + 4 * p.cr) * p.B h

/-- The rational height `H`. -/
def H : ℕ := p.D * 6 ^ (p.J + 2) + p.D * (p.D * p.A₀ ^ (p.J + 1))

/-- The gap factor `T`. -/
def T : ℝ := p.dm * ((∑ e ∈ range (p.dm + 1), cst e p.H : ℕ) : ℝ) + 1 + p.D * p.Ξ + 1 / p.ε + 8000 * p.U

/-- The error of freezing the coefficients at relative length one. -/
def fz : ℝ := 2 * Real.pi * (p.D * p.Ξ + p.Ξ / 8) / (p.pr / 2)

/-- The block length. -/
def K : ℕ := c2 (p.T ^ 3 + p.fz + 4 * p.Λ + 2)

variable {p}

/-! ### The precision -/

section Facts

variable (O : p.Ok)
include O

theorem pr0 : 0 < p.pr := by
  have h1 : 0 ≤ p.Cf ^ 2 * p.D := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact lt_min one_pos (div_pos (by linarith [O.e0]) (by linarith))

theorem prec : p.pr ≤ 1 ∧ (2 * p.pr ^ 2 + p.pr) * (p.Cf ^ 2 * p.D) ≤ 4 * p.e₀ := by
  have p0 := pr0 O
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = p.Cf ^ 2 * p.D := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hden : 0 < 3 * D + 1 := by linarith
  have p1 : p.pr ≤ 1 := min_le_left _ _
  have p2 : p.pr * (3 * D + 1) ≤ 4 * p.e₀ := by
    have g1 : p.pr ≤ 4 * p.e₀ / (3 * D + 1) := by
      rw [hD]
      exact min_le_right _ _
    exact (le_div_iff₀ hden).1 g1
  refine ⟨p1, ?_⟩
  rw [← hD]
  have g1 : p.pr ^ 2 ≤ p.pr := by
    have g2 := mul_le_mul_of_nonneg_left p1 p0.le
    rw [mul_one, ← sq] at g2
    exact g2
  have g3 : 2 * p.pr ^ 2 + p.pr ≤ 3 * p.pr := by linarith
  have g4 := mul_le_mul_of_nonneg_right g3 hD0
  have g5 : p.pr * (3 * D + 1) = 3 * p.pr * D + p.pr := by ring
  rw [g5] at p2
  linarith

omit O in
theorem U1 : 1 ≤ p.U := (le_max_left _ _).trans (le_max_left _ _)

omit O in
theorem U0 : p.U₀ ≤ p.U := (le_max_right _ _).trans (le_max_left _ _)

theorem ε0 : 0 < p.ε := div_pos (pr0 O) (mul_pos two_pos Real.pi_pos)

/-- The Fourier error of the tests is at most `ε'/2`. -/
theorem e_le : 0 ≤ p.Cf / 2 ^ p.n₀ ∧ p.Cf / 2 ^ p.n₀ ≤ p.pr / 2 := by
  have p0 := pr0 O
  have h2 : (0 : ℝ) < 2 ^ p.n₀ := pow_pos two_pos _
  refine ⟨div_nonneg (by linarith [O.Cf1]) h2.le, ?_⟩
  have h1 : 2 * p.Cf / p.pr ≤ 2 ^ p.n₀ := c2_le _
  have h3 := (div_le_iff₀ p0).1 h1
  rw [div_le_iff₀ h2]
  linarith

theorem two_pi_ε : 2 * Real.pi * p.ε ≤ p.pr :=
  (mul_div_cancel₀ p.pr (mul_pos two_pos Real.pi_pos).ne').le

theorem U_inv : 1 / (2 * p.U) ≤ p.pr := by
  have h1 : 1 / p.pr ≤ p.U := le_max_right _ _
  have h2 := (div_le_iff₀ (pr0 O)).1 h1
  have h3 := U1 (p := p)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * p.U)]
  linarith

/-! ### Almost orthogonality -/

theorem κ_pos : 0 < p.κ := by
  have h1 : 0 ≤ (p.D : ℝ) * (p.D * p.W) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) O.W0)
  exact lt_min O.κ0 (one_div_pos.2 (by linarith))

theorem Ξ1 : 1 ≤ p.Ξ := by
  have h1 := U1 (p := p)
  have h2 : 0 ≤ p.cr * p.U := mul_nonneg O.cr0 (by linarith)
  have h3 : (0 : ℝ) ≤ 2 ^ p.I₀ := pow_nonneg zero_le_two _
  have h4 : 0 ≤ 4 * p.Cf / p.κ := div_nonneg (by linarith [O.Cf1]) (κ_pos O).le
  unfold Inp.Ξ
  linarith

/-- The pairing error of nonadjacent modes is at most `κ`. -/
theorem κ_le : 2 * p.Cf / p.Ξ + p.Cf / 2 ^ p.n₁ ≤ p.κ := by
  have k0 := κ_pos O
  have hC := O.Cf1
  have h1 : 2 * p.Cf / p.Ξ ≤ p.κ / 2 := by
    have g1 : 4 * p.Cf / p.κ ≤ p.Ξ := by
      have h1 := U1 (p := p)
      have h2 : 0 ≤ p.cr * p.U := mul_nonneg O.cr0 (by linarith)
      have h3 : (0 : ℝ) ≤ 2 ^ p.I₀ := pow_nonneg zero_le_two _
      unfold Inp.Ξ
      linarith
    have g2 := (div_le_iff₀ k0).1 g1
    rw [div_le_iff₀ (by linarith [Ξ1 O] : (0 : ℝ) < p.Ξ)]
    linarith
  have h2 : p.Cf / 2 ^ p.n₁ ≤ p.κ / 2 := by
    have g1 : 2 * p.Cf / p.κ ≤ 2 ^ p.n₁ := c2_le _
    have g2 := (div_le_iff₀ k0).1 g1
    rw [div_le_iff₀ (pow_pos two_pos p.n₁ : (0 : ℝ) < 2 ^ p.n₁)]
    linarith
  linarith

theorem small : (2 * p.Cf / p.Ξ + p.Cf / 2 ^ p.n₁) * (p.D * (p.D * p.W)) ≤ 1 := by
  have h1 : 0 ≤ (p.D : ℝ) * (p.D * p.W) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) O.W0)
  have h2 : p.κ ≤ 1 / (p.D * (p.D * p.W) + 1) := min_le_right _ _
  have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < p.D * (p.D * p.W) + 1)).1 h2
  have h4 := mul_le_mul_of_nonneg_right (κ_le O) h1
  linarith [κ_pos O]

/-- The bands of the tests lie below the threshold `Ξ`. -/
theorem Ξ_bands : p.cr * (8 * p.U) ≤ p.Ξ / 2 ∧ 16 * p.U ≤ p.Ξ / 2 ∧ 6 * 2 ^ p.I₀ + 4 * p.U ≤ p.Ξ / 2 := by
  have h1 := U1 (p := p)
  have h2 : 0 ≤ p.cr * p.U := mul_nonneg O.cr0 (by linarith)
  have h3 : (0 : ℝ) ≤ 2 ^ p.I₀ := pow_nonneg zero_le_two _
  have h4 : 0 ≤ 4 * p.Cf / p.κ := div_nonneg (by linarith [O.Cf1]) (κ_pos O).le
  unfold Inp.Ξ
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Heights -/

omit O in
theorem cst_le {e : ℕ} (he : e ≤ p.dm) : cst e p.D ≤ p.C ∧ e + 1 ≤ p.C := by
  have h1 : cst e p.D ≤ ∑ e ∈ range (p.dm + 1), cst e p.D :=
    single_le_sum (f := fun e => cst e p.D) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le he))
  unfold Inp.C
  constructor <;> omega

omit O in
theorem R_facts : 10 < p.R ∧ p.C < 2 ^ (p.R - 10) := by
  have h1 : p.C ≤ 2 ^ Nat.clog 2 p.C := Nat.le_pow_clog one_lt_two _
  have h2 : p.R - 10 = Nat.clog 2 p.C + 1 := by
    unfold Inp.R
    omega
  refine ⟨by unfold Inp.R; omega, ?_⟩
  rw [h2, pow_succ]
  have h3 : 0 < 2 ^ Nat.clog 2 p.C := pow_pos two_pos _
  omega

omit O in
theorem J_big : 2 ^ 15 ≤ p.J := Nat.le_add_left _ _

omit O in
/-- The choice of `J_*`. -/
theorem J_chain : 2 * (((10 : ℕ) : ℝ) * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * p.Ah * harm ⌊p.M⌋₊) / (1 / 8192) ≤
    (p.J : ℝ) + 1 := by
  have h1 := Nat.le_ceil (2 * (10 * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * p.Ah * harm ⌊p.M⌋₊) / (1 / 8192))
  have h2 : ((p.J : ℕ) : ℝ) = (⌈2 * (10 * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * p.Ah * harm ⌊p.M⌋₊) /
      (1 / 8192)⌉₊ : ℝ) + 2 ^ 15 := by
    show ((⌈2 * (10 * ((⌊Real.logb (11 / 10) p.M⌋ : ℝ) + 1) + (1 / 10 : ℝ)⁻¹ * p.Ah * harm ⌊p.M⌋₊) / (1 / 8192)⌉₊ + 2 ^ 15 : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h3 : ((10 : ℕ) : ℝ) = 10 := Nat.cast_ofNat
  rw [h2, h3]
  have h4 : (0 : ℝ) ≤ 2 ^ 15 := by norm_num
  refine h1.trans ?_
  linarith

omit O in
/-- The heights of the upper range exceed the lag. -/
theorem hup_ge {h : ℕ} (hh : h ∈ hup (1 / 8192) p.J) : 16 ≤ h ∧ h ≤ p.J := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hh
  refine ⟨?_, h2⟩
  have h3 : ((2 ^ 15 : ℕ) : ℝ) ≤ p.J := Nat.cast_le.2 (J_big (p := p))
  have h4 : (4 * (1 / 8192) * p.J : ℝ) ≤ h := (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
  have h5 : (16 : ℝ) ≤ h := by
    push_cast at h3
    linarith
  exact_mod_cast h5

omit O in
theorem A₀_facts : 6 ≤ p.A₀ ∧ 2 * 6 ^ p.R * (p.dm * (p.C ^ 3 * p.D)) ≤ p.A₀ ∧ p.D * 2 ^ p.n₁ ≤ p.A₀ ∧
    6 ^ 8 * (288 + 4 * p.cr) * (17 * (p.D * 2 ^ p.n₀ + p.D + 1)) ≤ (p.A₀ : ℝ) := by
  have key : ∀ a b c : ℕ, 6 ≤ 6 + a + b + c ∧ a ≤ 6 + a + b + c ∧ b ≤ 6 + a + b + c ∧ c ≤ 6 + a + b + c := by
    intro a b c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  exact ⟨(key _ _ _).1, (key _ _ _).2.1, (key _ _ _).2.2.1, (Nat.le_ceil _).trans (Nat.cast_le.2 (key _ _ _).2.2.2)⟩

theorem B1 (h : ℕ) : 1 ≤ p.B h := by
  have h1 : (0 : ℝ) ≤ p.D * 6 ^ (h - 10) * 2 ^ p.n₀ := by positivity
  have h2 : (0 : ℝ) ≤ p.D * (p.A₀ : ℝ) ^ (h - 10 + 1) := by positivity
  unfold Inp.B
  linarith

theorem BQ (h : ℕ) : 288 * p.B h ≤ p.Qb h ∧ p.cr * (4 * p.B h) ≤ p.Qb h := by
  have h1 := B1 O h
  have h2 : 0 ≤ p.cr * p.B h := mul_nonneg O.cr0 (by linarith)
  have h3 : p.Qb h = 288 * p.B h + 4 * (p.cr * p.B h) := by
    unfold Inp.Qb
    ring
  rw [h3]
  constructor <;> linarith

/-- **The shift bound `E_h = A₀^{h+1}` dominates the resolution box at the same height.** -/
theorem qe {h : ℕ} (hh : 10 ≤ h) : 6 ^ (h - (h - 10 + 2)) * p.Qb h ≤ (p.A₀ : ℝ) ^ (h + 1) := by
  obtain ⟨a6, _, _, a4⟩ := A₀_facts (p := p)
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 10 := ⟨h - 10, by omega⟩
  have e1 : n + 10 - (n + 10 - 10 + 2) = 8 := by omega
  have e2 : n + 10 - 10 = n := by omega
  have hA6 : (6 : ℝ) ≤ p.A₀ := by exact_mod_cast a6
  have hA0 : (0 : ℝ) ≤ p.A₀ := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (p.A₀ : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact one_le_pow₀ (by linarith)
  have hN0 : (0 : ℝ) ≤ p.D * 2 ^ p.n₀ := by positivity
  have hD0 : (0 : ℝ) ≤ p.D := Nat.cast_nonneg _
  have h6 : (6 : ℝ) ^ n ≤ Y := by
    rw [hY]
    exact (pow_le_pow_left₀ (by norm_num) hA6 n).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))
  have h1 : p.B (n + 10) ≤ 17 * (p.D * 2 ^ p.n₀ + p.D + 1) * Y := by
    have g1 : (p.D : ℝ) * 6 ^ n * 2 ^ p.n₀ ≤ p.D * 2 ^ p.n₀ * Y := by
      have g2 := mul_le_mul_of_nonneg_left h6 hN0
      have g3 : (p.D : ℝ) * 6 ^ n * 2 ^ p.n₀ = p.D * 2 ^ p.n₀ * 6 ^ n := by ring
      rw [g3]
      exact g2
    have g4 : p.B (n + 10) = 1 + 16 * (p.D * 6 ^ n * 2 ^ p.n₀ + p.D * Y) := by
      unfold Inp.B
      rw [e2, hY]
    have g5 : 0 ≤ (p.D : ℝ) * 2 ^ p.n₀ * Y := mul_nonneg hN0 (by linarith)
    have g6 : 0 ≤ (p.D : ℝ) * Y := mul_nonneg hD0 (by linarith)
    have g7 : 17 * (p.D * 2 ^ p.n₀ + p.D + 1) * Y = 17 * (p.D * 2 ^ p.n₀ * Y) + 17 * (p.D * Y) + 17 * Y := by ring
    rw [g4, g7]
    linarith
  have hc : 0 ≤ 6 ^ 8 * (288 + 4 * p.cr) := mul_nonneg (by norm_num) (by linarith [O.cr0])
  rw [e1]
  unfold Inp.Qb
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have h3 : 6 ^ 8 * ((288 + 4 * p.cr) * p.B (n + 10)) = 6 ^ 8 * (288 + 4 * p.cr) * p.B (n + 10) := by ring
  have h4 : 6 ^ 8 * (288 + 4 * p.cr) * (17 * (p.D * 2 ^ p.n₀ + p.D + 1) * Y) =
      6 ^ 8 * (288 + 4 * p.cr) * (17 * (p.D * 2 ^ p.n₀ + p.D + 1)) * Y := by ring
  rw [h4] at h2
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_right a4 (by linarith : 0 ≤ Y)
  have h7 : (p.A₀ : ℝ) * Y ≤ (p.A₀ : ℝ) ^ (n + 10 + 1) := by
    have g1 : (p.A₀ : ℝ) * Y = (p.A₀ : ℝ) ^ (n + 1 + 1) := by
      rw [hY]
      ring
    rw [g1]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  exact h2.trans (h5.trans h7)

/-- **The rational height `H` dominates the boxes and the witnesses at every height.** -/
theorem box_H {h : ℕ} (h1 : 10 ≤ h) (h2 : h ≤ p.J) : 6 ^ (h - 10) * 36 ≤ p.H ∧ p.Qb h ≤ p.H ∧ p.B h ≤ p.H ∧ p.B h + p.B h ≤ p.H ∧
    4 * p.B h ≤ p.H := by
  have hD := O.D1
  obtain ⟨a6, _, _, _⟩ := A₀_facts (p := p)
  have g1 : 6 ^ (h - 10) * 36 ≤ p.H := by
    have g2 : 6 ^ (h - 10) * 36 = 6 ^ (h - 10 + 2) := by ring
    have g3 : 6 ^ (h - 10 + 2) ≤ 6 ^ (p.J + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have g4 : 6 ^ (p.J + 2) ≤ p.D * 6 ^ (p.J + 2) := Nat.le_mul_of_pos_left _ hD
    exact (g2.le.trans g3).trans (g4.trans (Nat.le_add_right _ _))
  have hQ : p.Qb h ≤ p.H := by
    have q1 := qe O h1
    have q2 : (1 : ℝ) ≤ 6 ^ (h - (h - 10 + 2)) := one_le_pow₀ (by norm_num)
    have q3 : 0 ≤ p.Qb h := by linarith [(BQ O h).1, B1 O h]
    have q4 : p.Qb h ≤ (p.A₀ : ℝ) ^ (h + 1) := (le_mul_of_one_le_left q3 q2).trans q1
    have q5 : p.A₀ ^ (h + 1) ≤ p.H := by
      have g3 : p.A₀ ^ (h + 1) ≤ p.A₀ ^ (p.J + 1) := pow_le_pow_right₀ (by omega) (by omega)
      have g4 : p.A₀ ^ (p.J + 1) ≤ p.D * (p.D * p.A₀ ^ (p.J + 1)) :=
        (Nat.le_mul_of_pos_left _ hD).trans (Nat.le_mul_of_pos_left _ hD)
      exact g3.trans (g4.trans (Nat.le_add_left _ _))
    have q6 : ((p.A₀ ^ (h + 1) : ℕ) : ℝ) ≤ p.H := Nat.cast_le.2 q5
    push_cast at q6
    exact q4.trans q6
  have hB := (BQ O h).1
  have hB1 := B1 O h
  exact ⟨g1, hQ, by linarith, by linarith, by linarith⟩

omit O in
/-- The height of the vectors in Lemma 8.3. -/
theorem H_witness : p.D * 6 ^ p.J + p.D * (p.D * p.A₀ ^ (p.J + 1)) ≤ p.H := by
  have h1 : p.D * 6 ^ p.J ≤ p.D * 6 ^ (p.J + 2) := Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num) (by omega))
  exact Nat.add_le_add_right h1 _

/-! ### The gap factor and the block length -/

/-- **The gap factor.** -/
theorem T_facts : (∀ {I : Type} [Fintype I], Fintype.card I ≤ p.dm → Tiny.sepC I p.H ≤ p.T) ∧ 1 ≤ p.T ∧ (p.D : ℝ) * p.Ξ < p.T ∧
    p.T⁻¹ ≤ p.ε ∧ 8000 * p.U < p.T := by
  have hU := U1 (p := p)
  have hε := ε0 O
  have h1 : 0 ≤ (p.dm : ℝ) * ((∑ e ∈ range (p.dm + 1), cst e p.H : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (p.D : ℝ) * p.Ξ := mul_nonneg (Nat.cast_nonneg _) (by linarith [Ξ1 O])
  have h3 : 0 < 1 / p.ε := one_div_pos.2 hε
  have hT : p.T = p.dm * ((∑ e ∈ range (p.dm + 1), cst e p.H : ℕ) : ℝ) + 1 + p.D * p.Ξ + 1 / p.ε + 8000 * p.U := rfl
  have hT1 : 1 ≤ p.T := by linarith
  refine ⟨?_, hT1, by linarith, ?_, by linarith⟩
  · intro I _ hI
    have g1 : cst (Fintype.card I) p.H ≤ ∑ e ∈ range (p.dm + 1), cst e p.H :=
      single_le_sum (f := fun e => cst e p.H) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le hI))
    have g2 : (Fintype.card I : ℝ) * (cst (Fintype.card I) p.H : ℝ) ≤
        p.dm * ((∑ e ∈ range (p.dm + 1), cst e p.H : ℕ) : ℝ) :=
      mul_le_mul (Nat.cast_le.2 hI) (Nat.cast_le.2 g1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    unfold Tiny.sepC
    linarith
  · have g1 : 1 / p.ε ≤ p.T := by linarith
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < p.T)]
    have g2 := (div_le_iff₀ hε).1 g1
    linarith

theorem fz0 : 0 ≤ p.fz := by
  have h1 := Ξ1 O
  have h2 : 0 ≤ (p.D : ℝ) * p.Ξ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (by linarith)) (half_pos (pr0 O)).le

/-- **The block length.** -/
theorem K_facts : 1 ≤ p.K ∧ p.T * p.T ^ 2 ≤ 2 ^ p.K ∧ p.fz ≤ 2 ^ p.K ∧ 4 * p.Λ ≤ 2 ^ p.K := by
  have h1 : p.T ^ 3 + p.fz + 4 * p.Λ + 2 ≤ 2 ^ p.K := c2_le _
  have h2 : 0 ≤ p.T ^ 3 := pow_nonneg (by linarith [(T_facts O).2.1]) 3
  have h3 := fz0 O
  have h4 := O.Λ0
  have h5 : p.T * p.T ^ 2 = p.T ^ 3 := by ring
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  by_contra h
  have h6 : p.K = 0 := by omega
  rw [h6, pow_zero] at h1
  linarith

end Facts

end Inp

/-! ### The density of the bad heights and the pre-lag -/

/-- The five conditions on the density `δ` hold for `δ = 2^{-13}`. -/
theorem delta_ok : (0 : ℝ) < 1 / 8192 ∧ (1 / 8192 : ℝ) ≤ 1 / 16 ∧ 8 * (1 / 8192 : ℝ) < 1 ∧
    (4 : ℝ) * (2 * (1 / 8192)) ^ ((1 : ℝ) / 4) ≤ 1 / 2 ∧ (3 : ℝ) * (2 * (1 / 8192)) ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have h1 : (2 * (1 / 8192) : ℝ) = (1 / 8) ^ (4 : ℕ) := by norm_num
    have h2 : ((1 / 8 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 / 8 := by
      have h3 : ((1 : ℝ) / 4) = (((4 : ℕ) : ℝ))⁻¹ := by norm_num
      rw [h3]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h1, h2]
    norm_num
  · have h1 : (2 * (1 / 8192) : ℝ) ≤ (1 / 6) ^ (3 : ℕ) := by norm_num
    have h2 : ((1 / 6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 1 / 6 := by
      have h3 : ((1 : ℝ) / 3) = (((3 : ℕ) : ℝ))⁻¹ := by norm_num
      rw [h3]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h4 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 * (1 / 8192)) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [h2] at h4
    linarith

/-- The ratio of the lengths of two cells. -/
theorem gs_ratio {w : ℝ} (hw : 0 < w) {v v₀ s : ℕ} (h : v + v₀ ≤ s) : gs w s / gs w v * 2 ^ v₀ ≤ 1 := by
  have hv := gs_pos hw v
  have g1 : gs w s * 2 ^ v₀ ≤ gs w v := by
    have g2 : gs w (v + v₀) * 2 ^ v₀ = gs w v := by
      show w / 2 ^ (v + v₀) * 2 ^ v₀ = w / 2 ^ v
      rw [pow_add, ← div_div, div_mul_cancel₀ _ (pow_ne_zero v₀ two_ne_zero)]
    have g3 : gs w s ≤ gs w (v + v₀) := gs_anti hw h
    rw [← g2]
    exact mul_le_mul_of_nonneg_right g3 (pow_nonneg zero_le_two _)
  rw [div_mul_eq_mul_div, div_le_one hv]
  exact g1

/-- **The pre-lag** (field `pre`): the error of freezing the coefficients is at most `ε'/2` when the actual depth is at least `K`
below the depth of the pre-cell. -/
theorem Inp.pre_lag {p : Inp} (O : p.Ok) {w : ℝ} (hw : 0 < w) {v s : ℕ} (hvs : v + p.K ≤ s) :
    2 * Real.pi * (p.D * (p.Ξ / gs w v) * gs w s + p.Ξ / 8 * (gs w s / gs w v) ^ 2) ≤ p.pr / 2 := by
  have hpi := Real.pi_pos
  have he : 0 < p.pr / 2 := half_pos (Inp.pr0 O)
  have hΞ : 0 ≤ p.Ξ := by linarith [Inp.Ξ1 O]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Real.pi * (p.D * p.Ξ + p.Ξ / 8) := ⟨_, rfl⟩
  have hNΞ : 0 ≤ (p.D : ℝ) * p.Ξ := mul_nonneg (Nat.cast_nonneg _) hΞ
  have hv₀ : A / (p.pr / 2) ≤ 2 ^ p.K := by
    rw [hA]
    exact (Inp.K_facts O).2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = gs w s / gs w v := ⟨_, rfl⟩
  have k0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg (gs_pos hw s).le (gs_pos hw v).le
  have k1 : κ * 2 ^ p.K ≤ 1 := by
    rw [hκ]
    exact gs_ratio hw hvs
  have h2n : (1 : ℝ) ≤ 2 ^ p.K := one_le_pow₀ one_le_two
  have k2 : κ ≤ 1 := (le_mul_of_one_le_right k0 h2n).trans k1
  have k3 : κ ^ 2 ≤ κ := by
    have g1 := mul_le_mul_of_nonneg_left k2 k0
    rw [mul_one, ← sq] at g1
    exact g1
  have e1 : (p.D : ℝ) * (p.Ξ / gs w v) * gs w s = p.D * p.Ξ * κ := by
    rw [hκ]
    ring
  rw [e1, ← hκ]
  have h1 : (p.D : ℝ) * p.Ξ * κ + p.Ξ / 8 * κ ^ 2 ≤ (p.D * p.Ξ + p.Ξ / 8) * κ := by
    have g1 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ p.Ξ / 8)
    rw [add_mul]
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * Real.pi)
  have h3 : 2 * Real.pi * ((p.D * p.Ξ + p.Ξ / 8) * κ) = A * κ := by
    rw [hA]
    ring
  rw [h3] at h2
  refine h2.trans ?_
  have h4 : A ≤ p.pr / 2 * 2 ^ p.K := by
    have g1 := (div_le_iff₀ he).1 hv₀
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 k0
  have h6 := mul_le_mul_of_nonneg_left k1 he.le
  have h7 : p.pr / 2 * 2 ^ p.K * κ = p.pr / 2 * (κ * 2 ^ p.K) := by ring
  rw [h7] at h5
  linarith

end

end TrilinearHilbert.Manuscript.Core
