/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_12

/-!
# Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7

## Contents

1. Section 3.2 and Lemma 5.4: fits with private coordinates
2. Lemma 5.4, the stopping construction on a dyadic tree
3. Lemma 5.4: fits on the cells of a dyadic tree
4. Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7
-/

/-!
# Section 3.2 and Lemma 5.4: fits with private coordinates

The paper adjoins to every column `φ_v` a fresh private coordinate `e_v` of weight one and projects
`(x, 0)` orthogonally onto the span of the vectors `(φ_v, e_v)`.  Here the columns are the entries of
a list `l` in an inner product space `E`, and a combination `∑ c_v (φ_v, e_v)` is recorded by its
coefficients `c`.

* `syn l c = ∑ c_v φ_v` — the physical part;  `coef l c = ∑ |c_v|²` — the private part;
* `cost x l c = ‖x - syn l c‖² + coef l c` — the squared distance from `(x, 0)`;
* `IsFit x l c` — orthogonality of the residual to every column, which is the last formula of
  Lemma 3.2: `⟨φ_v, x - ∑ c_u φ_u⟩ = c_v`;
* `exists_fit`, `cost_split`, `fit_unique` — the projection exists, minimizes, and is unique;
* `fit_energy` — `‖syn‖² + coef ≤ ‖x‖²`;
* `insert_gain` — a column with residual moment `m` lowers the cost by at least `|m|²/2`.
-/

namespace TrilinearHilbert.Manuscript.Ridge

open Finset
open scoped ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The physical part `∑ c_v φ_v`. -/
def syn (l : List E) (c : ℕ → ℂ) : E := ∑ v ∈ range l.length, c v • l.getD v 0

/-- The squared private part `∑ |c_v|²`. -/
def coef (l : List E) (c : ℕ → ℂ) : ℝ := ∑ v ∈ range l.length, ‖c v‖ ^ 2

/-- Squared distance from `(x, 0)` to `∑ c_v (φ_v, e_v)`. -/
def cost (x : E) (l : List E) (c : ℕ → ℂ) : ℝ := ‖x - syn l c‖ ^ 2 + coef l c

/-- The residual is orthogonal to every column `(φ_v, e_v)`. -/
def IsFit (x : E) (l : List E) (c : ℕ → ℂ) : Prop :=
  ∀ v < l.length, inner ℂ (l.getD v 0) (x - syn l c) = c v

theorem coef_nonneg (l : List E) (c : ℕ → ℂ) : 0 ≤ coef l c := sum_nonneg fun _ _ => sq_nonneg _

theorem cost_nonneg (x : E) (l : List E) (c : ℕ → ℂ) : 0 ≤ cost x l c :=
  add_nonneg (sq_nonneg _) (coef_nonneg l c)

theorem cost_nil (x : E) (c : ℕ → ℂ) : cost x [] c = ‖x‖ ^ 2 := by
  unfold cost syn coef
  rw [List.length_nil, range_zero, sum_empty, sum_empty, sub_zero, add_zero]

theorem syn_zero (l : List E) : syn l (fun _ => 0) = 0 :=
  sum_eq_zero fun _ _ => zero_smul ℂ _

theorem coef_zero (l : List E) : coef l (fun _ => 0) = 0 :=
  sum_eq_zero fun _ _ => by rw [norm_zero, zero_pow two_ne_zero]

theorem cost_zero (x : E) (l : List E) : cost x l (fun _ => 0) = ‖x‖ ^ 2 := by
  unfold cost
  rw [syn_zero, coef_zero, sub_zero, add_zero]

theorem syn_sub (l : List E) (c d : ℕ → ℂ) :
    syn l (fun v => c v - d v) = syn l c - syn l d := by
  unfold syn
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun v _ => sub_smul _ _ _

/-! ### Existence -/

/-- The normal equations of finitely many columns with unit private weights can be solved. -/
theorem normal_solve {n : ℕ} (φ : Fin n → E) (b : Fin n → ℂ) :
    ∃ c : Fin n → ℂ, ∀ v, c v + inner ℂ (φ v) (∑ u, c u • φ u) = b v := by
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c v => c v + inner ℂ (φ v) (∑ u, c u • φ u)
      map_add' := fun c d => by
        funext v
        show (c v + d v) + inner ℂ (φ v) (∑ u, (c u + d u) • φ u) =
          (c v + inner ℂ (φ v) (∑ u, c u • φ u)) + (d v + inner ℂ (φ v) (∑ u, d u • φ u))
        have h : ∑ u, (c u + d u) • φ u = ∑ u, c u • φ u + ∑ u, d u • φ u := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun u _ => add_smul _ _ _
        rw [h, inner_add_right]
        ring
      map_smul' := fun t c => by
        funext v
        show t * c v + inner ℂ (φ v) (∑ u, (t * c u) • φ u) =
          t * (c v + inner ℂ (φ v) (∑ u, c u • φ u))
        have h : ∑ u, (t * c u) • φ u = t • ∑ u, c u • φ u := by
          rw [smul_sum]
          exact sum_congr rfl fun u _ => mul_smul _ _ _
        rw [h, inner_smul_right]
        ring }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hv : ∀ v, c v + inner ℂ (φ v) (∑ u, c u • φ u) = 0 := fun v => congrFun hc v
    set s := ∑ u, c u • φ u with hs
    have h1 : ∑ v, conj (c v) * (c v + inner ℂ (φ v) s) = 0 :=
      sum_eq_zero fun v _ => by rw [hv v, mul_zero]
    have h2 : ∑ v, conj (c v) * inner ℂ (φ v) s = inner ℂ s s := by
      conv_rhs => rw [hs, sum_inner]
      exact sum_congr rfl fun v _ => by rw [inner_smul_left]
    have h3 : ∑ v, conj (c v) * (c v + inner ℂ (φ v) s) =
        ((∑ v, ‖c v‖ ^ 2 : ℝ) : ℂ) + ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      have e1 : (inner ℂ s s : ℂ) = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [← e1, ← h2, Complex.ofReal_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_add, Complex.ofReal_pow, Complex.conj_mul']
    rw [h3, ← Complex.ofReal_add] at h1
    have h4 : ∑ v, ‖c v‖ ^ 2 + ‖s‖ ^ 2 = 0 := by exact_mod_cast h1
    have h5 : ∑ v, ‖c v‖ ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖s‖]) (sum_nonneg fun _ _ => sq_nonneg _)
    funext v
    have h6 := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg ‖c v‖).1 h5 v (mem_univ v)
    show c v = 0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) b
  exact ⟨c, fun v => congrFun hc v⟩

/-- **The projection exists.** -/
theorem exists_fit (x : E) (l : List E) : ∃ c, IsFit x l c := by
  obtain ⟨c, hc⟩ := normal_solve (fun v : Fin l.length => l.getD (v : ℕ) 0)
    (fun v => inner ℂ (l.getD (v : ℕ) 0) x)
  refine ⟨fun v => if h : v < l.length then c ⟨v, h⟩ else 0, fun v hv => ?_⟩
  have hs : syn l (fun v => if h : v < l.length then c ⟨v, h⟩ else 0) =
      ∑ u : Fin l.length, c u • l.getD (u : ℕ) 0 := by
    unfold syn
    rw [Finset.sum_range]
    refine sum_congr rfl fun u _ => ?_
    beta_reduce
    rw [dif_pos u.isLt]
  have h := hc ⟨v, hv⟩
  show inner ℂ (l.getD v 0) (x - syn l _) = if h : v < l.length then c ⟨v, h⟩ else 0
  rw [hs, inner_sub_right, dif_pos hv]
  have h' : c ⟨v, hv⟩ + inner ℂ (l.getD v 0) (∑ u : Fin l.length, c u • l.getD (u : ℕ) 0) =
      inner ℂ (l.getD v 0) x := h
  rw [← h']
  ring

/-- The fitted coefficients. -/
def fit (x : E) (l : List E) : ℕ → ℂ := (exists_fit x l).choose

theorem fit_isFit (x : E) (l : List E) : IsFit x l (fit x l) := (exists_fit x l).choose_spec

/-! ### The Pythagoras identity -/

/-- **Pythagoras.**  The cost of any coefficients is that of the fit plus the squared norm of the
difference, in the physical and the private coordinates. -/
theorem cost_split {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) (d : ℕ → ℂ) :
    cost x l d = cost x l c + (‖syn l (fun v => d v - c v)‖ ^ 2 + coef l fun v => d v - c v) := by
  set e : ℕ → ℂ := fun v => d v - c v with he
  set R := x - syn l c with hR
  have hcv : ∀ v < l.length, inner ℂ (l.getD v 0) R = c v := hc
  have h1 : x - syn l d = R - syn l e := by
    have h0 : syn l e = syn l d - syn l c := syn_sub l d c
    rw [h0, hR]
    abel
  have h2 : inner ℂ R (syn l e) = ∑ v ∈ range l.length, e v * conj (c v) := by
    unfold syn
    rw [inner_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [inner_smul_right, ← inner_conj_symm, hcv v (mem_range.1 hv)]
  have h3 : coef l d = coef l c + 2 * (inner ℂ R (syn l e)).re + coef l e := by
    unfold coef
    rw [h2, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have hd : d v = c v + e v := by
      show d v = c v + (d v - c v)
      ring
    rw [hd, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have h4 : ‖R - syn l e‖ ^ 2 = ‖R‖ ^ 2 - 2 * (inner ℂ R (syn l e)).re + ‖syn l e‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) R (syn l e)
  unfold cost
  rw [h1, h4, h3]
  ring

theorem fit_le {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) (d : ℕ → ℂ) :
    cost x l c ≤ cost x l d := by
  rw [cost_split hc d]
  linarith [sq_nonneg ‖syn l fun v => d v - c v‖, coef_nonneg l fun v => d v - c v]

/-- **The coefficients are unique** (Lemma 3.2). -/
theorem fit_unique {x : E} {l : List E} {c d : ℕ → ℂ} (hc : IsFit x l c) (hd : IsFit x l d) :
    ∀ v < l.length, d v = c v := by
  intro v hv
  have h1 := fit_le hd c
  rw [cost_split hc d] at h1
  have h2 : coef l (fun v => d v - c v) = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖syn l fun v => d v - c v‖]) (coef_nonneg _ _)
  have h3 := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg ‖d v - c v‖).1 h2 v (mem_range.2 hv)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- The energy of the projection: `‖x‖² = cost + ‖syn‖² + coef`. -/
theorem fit_energy {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) :
    ‖x‖ ^ 2 = cost x l c + (‖syn l c‖ ^ 2 + coef l c) := by
  have h := cost_split hc fun _ => 0
  rw [cost_zero] at h
  have h1 : syn l (fun v => (0 : ℂ) - c v) = -syn l c := by
    rw [syn_sub l (fun _ => 0) c, syn_zero, zero_sub]
  have h2 : coef l (fun v => (0 : ℂ) - c v) = coef l c :=
    sum_congr rfl fun v _ => by beta_reduce; rw [zero_sub, norm_neg]
  rw [h1, h2, norm_neg] at h
  exact h

theorem fit_syn_le {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) : ‖syn l c‖ ≤ ‖x‖ := by
  have h := fit_energy hc
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  linarith [cost_nonneg x l c, coef_nonneg l c]

theorem fit_coef_le {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) : coef l c ≤ ‖x‖ ^ 2 := by
  have h := fit_energy hc
  linarith [cost_nonneg x l c, sq_nonneg ‖syn l c‖]

theorem fit_res_le {x : E} {l : List E} {c : ℕ → ℂ} (hc : IsFit x l c) :
    ‖x - syn l c‖ ≤ ‖x‖ := by
  have h := fit_energy hc
  unfold cost at h
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  linarith [sq_nonneg ‖syn l c‖, coef_nonneg l c]

/-! ### The defect -/

/-- The squared distance from `(x, 0)` to the span of the columns. -/
def defect (x : E) (l : List E) : ℝ := cost x l (fit x l)

theorem defect_nonneg (x : E) (l : List E) : 0 ≤ defect x l := cost_nonneg _ _ _

theorem defect_le (x : E) (l : List E) (c : ℕ → ℂ) : defect x l ≤ cost x l c :=
  fit_le (fit_isFit x l) c

theorem defect_nil (x : E) : defect x [] = ‖x‖ ^ 2 := cost_nil x _

/-- **Energy gain.**  If the residual has moment `m` against `φ`, `‖φ‖ ≤ 1`, then adjoining `φ` with
a fresh private coordinate lowers the squared distance by at least `|m|²/2`. -/
theorem insert_gain (x : E) (l : List E) {φ : E} (hφ : ‖φ‖ ≤ 1) :
    defect x (l ++ [φ]) + ‖(inner ℂ φ (x - syn l (fit x l)) : ℂ)‖ ^ 2 / 2 ≤ defect x l := by
  set c := fit x l with hc
  set R := x - syn l c with hR
  set m : ℂ := inner ℂ φ R with hm
  set d : ℕ → ℂ := fun v => if v = l.length then m / 2 else c v with hd
  have hlen : (l ++ [φ]).length = l.length + 1 := by simp
  have hlast : (l ++ [φ]).getD l.length 0 = φ := by simp
  have hdl : d l.length = m / 2 := if_pos rfl
  have hdv : ∀ v ∈ range l.length, d v = c v := fun v hv => if_neg (mem_range.1 hv).ne
  have h1 : syn (l ++ [φ]) d = syn l c + (m / 2) • φ := by
    unfold syn
    rw [hlen, sum_range_succ, hlast, hdl]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    rw [hdv v hv, List.getD_append _ _ _ _ (mem_range.1 hv)]
  have h2 : coef (l ++ [φ]) d = coef l c + ‖m / 2‖ ^ 2 := by
    unfold coef
    rw [hlen, sum_range_succ, hdl]
    congr 1
    exact sum_congr rfl fun v hv => by rw [hdv v hv]
  have h3 : x - syn (l ++ [φ]) d = R - (m / 2) • φ := by
    rw [h1, hR]
    abel
  have h4 : ‖R - (m / 2) • φ‖ ^ 2 =
      ‖R‖ ^ 2 - 2 * (inner ℂ R ((m / 2) • φ)).re + ‖(m / 2) • φ‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) R ((m / 2) • φ)
  have h5 : (inner ℂ R ((m / 2) • φ)).re = ‖m‖ ^ 2 / 2 := by
    rw [inner_smul_right, ← inner_conj_symm, ← hm]
    have e : m / 2 * conj m = ((‖m‖ ^ 2 / 2 : ℝ) : ℂ) := by
      have e1 := Complex.mul_conj' m
      push_cast
      rw [← e1]
      ring
    rw [e, Complex.ofReal_re]
  have hm2 : ‖m / 2‖ = ‖m‖ / 2 := by
    rw [norm_div]
    norm_num
  have h6 : ‖(m / 2) • φ‖ ^ 2 ≤ ‖m‖ ^ 2 / 4 := by
    rw [norm_smul, hm2]
    have e : ‖m‖ / 2 * ‖φ‖ ≤ ‖m‖ / 2 := mul_le_of_le_one_right (by positivity) hφ
    calc (‖m‖ / 2 * ‖φ‖) ^ 2 ≤ (‖m‖ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) e 2
      _ = ‖m‖ ^ 2 / 4 := by ring
  have h7 := defect_le x (l ++ [φ]) d
  have h8 : cost x (l ++ [φ]) d ≤ cost x l c - ‖m‖ ^ 2 / 2 := by
    unfold cost
    rw [h3, h4, h5, h2, hm2, ← hR]
    have e : (‖m‖ / 2) ^ 2 = ‖m‖ ^ 2 / 4 := by ring
    rw [e]
    linarith
  have h9 : defect x l = cost x l c := rfl
  linarith

end

end TrilinearHilbert.Manuscript.Ridge

/-!
# Lemma 5.4, the stopping construction on a dyadic tree

Cells are words in `{0,1}`, written with the most recent choice first: the children of `w` are
`false :: w` and `true :: w`, and the cell `w` has relative length `(1/2)^|w|`.  Every cell receives a
finite list of columns.  Columns are inherited from the parent and new ones are appended while the
residual is bad.  When the list would become longer than `M`, the cell is *reset*: it starts again
from the empty list.  The resets are the roots of new segments.

The paper bounds the total length of the reset cells by integrating the insertion count over the
first-excess cells and iterating the attempt.  Here one potential, `Φ = defect + κ · (number of
columns)`, does both at once: insertions and refinement do not increase it, and each reset lowers it
by at least `κ M - 1` times the length of the cell.

* `Setup` — what is used about the defect: nonnegative, subadditive under refinement, at most `1` for
  the empty list, and lowered by `κ` by some admissible column whenever the residual is bad;
* `greedy_exists` — insertion at one cell terminates;
* `cols`, `Reset` — the construction;
* `cols_good`, `cols_length`, `cols_inherit`, `cols_origin` — its properties;
* `reset_packing` — `∑ (1/2)^|w| ≤ 1/(κ M - 1)` over any finite set of reset cells of the tree.
-/

namespace TrilinearHilbert.Manuscript.TreeFit

open Finset

noncomputable section

/-- All words of length `n`. -/
def lev : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (lev n).image (List.cons false) ∪ (lev n).image (List.cons true)

theorem mem_lev : ∀ {n : ℕ} {w : List Bool}, w ∈ lev n ↔ w.length = n
  | 0, w => by
      show w ∈ ({[]} : Finset (List Bool)) ↔ _
      rw [mem_singleton, List.length_eq_zero_iff]
  | n + 1, w => by
      show w ∈ (lev n).image (List.cons false) ∪ (lev n).image (List.cons true) ↔ _
      rw [mem_union, mem_image, mem_image]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · rw [List.length_cons, mem_lev.1 hu]
        · rw [List.length_cons, mem_lev.1 hu]
      · intro h
        cases w with
        | nil => exact absurd h (Nat.succ_ne_zero n).symm
        | cons b u =>
          have hu : u ∈ lev n := mem_lev.2 (Nat.succ.inj h)
          cases b with
          | false => exact Or.inl ⟨u, hu, rfl⟩
          | true => exact Or.inr ⟨u, hu, rfl⟩

theorem sum_lev_succ (n : ℕ) (F : List Bool → ℝ) :
    ∑ w ∈ lev (n + 1), F w = ∑ w ∈ lev n, (F (false :: w) + F (true :: w)) := by
  have hinj : ∀ b : Bool, Function.Injective (List.cons b) := fun b u v h => (List.cons.inj h).2
  have hdis : Disjoint ((lev n).image (List.cons false)) ((lev n).image (List.cons true)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.1 h1
    obtain ⟨v, _, h⟩ := mem_image.1 h2
    exact Bool.noConfusion (List.cons.inj h).1
  have h : lev (n + 1) = (lev n).image (List.cons false) ∪ (lev n).image (List.cons true) := rfl
  rw [h, sum_union hdis, sum_image fun u _ v _ e => hinj false e,
    sum_image fun u _ v _ e => hinj true e, sum_add_distrib]

/-- The data used by the construction, for columns in `α`. -/
structure Setup (α : Type*) where
  /-- The cells of the normalized subtree. -/
  T : Set (List Bool)
  /-- The squared distance of the input from the span of the columns, on a cell. -/
  D : List Bool → List α → ℝ
  /-- The residual is small in the required sense. -/
  good : List Bool → List α → Prop
  /-- Columns that may be born at a cell. -/
  A : List Bool → Set α
  /-- All columns ever used. -/
  V : Set α
  /-- Gain of one insertion. -/
  κ : ℝ
  /-- Largest number of columns. -/
  M : ℕ
  hκ : 0 < κ
  hM : 2 ≤ κ * M
  parent : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T
  A_sub : ∀ w, A w ⊆ V
  D_nonneg : ∀ w l, 0 ≤ D w l
  D_nil : ∀ {w}, w ∈ T → D w [] ≤ 1
  D_split : ∀ {w}, w ∈ T → ∀ {l : List α}, (∀ φ ∈ l, φ ∈ V) →
    D (false :: w) l + D (true :: w) l ≤ 2 * D w l
  detect : ∀ {w}, w ∈ T → ∀ {l : List α}, (∀ φ ∈ l, φ ∈ V) → ¬ good w l →
    ∃ φ ∈ A w, D w (l ++ [φ]) + κ ≤ D w l

variable {α : Type*} (S : Setup α)

/-- The potential. -/
def pot (w : List Bool) (l : List α) : ℝ := S.D w l + S.κ * l.length

theorem pot_nonneg (w : List Bool) (l : List α) : 0 ≤ pot S w l :=
  add_nonneg (S.D_nonneg w l) (mul_nonneg S.hκ.le (Nat.cast_nonneg _))

/-- What one round of insertions at the cell `w` achieves. -/
def Out (w : List Bool) (l l' : List α) : Prop :=
  l <+: l' ∧ (∀ φ ∈ l', φ ∈ l ∨ φ ∈ S.A w) ∧ pot S w l' ≤ pot S w l ∧ S.good w l'

/-- **Greedy insertion terminates.** -/
theorem greedy_exists {w : List Bool} (hw : w ∈ S.T) {l : List α} (hl : ∀ φ ∈ l, φ ∈ S.V) :
    ∃ l', Out S w l l' := by
  have key : ∀ n : ℕ, ∃ l' : List α, l <+: l' ∧ (∀ φ ∈ l', φ ∈ l ∨ φ ∈ S.A w) ∧
      pot S w l' ≤ pot S w l ∧ (S.good w l' ∨ n ≤ l'.length) := by
    intro n
    induction n with
    | zero => exact ⟨l, List.prefix_rfl, fun φ h => Or.inl h, le_rfl, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨l', h1, h2, h3, h4⟩ := ih
      by_cases hg : S.good w l'
      · exact ⟨l', h1, h2, h3, Or.inl hg⟩
      have hV : ∀ φ ∈ l', φ ∈ S.V := fun φ h => (h2 φ h).elim (hl φ) fun h' => S.A_sub w h'
      obtain ⟨φ, hφ, hgain⟩ := S.detect hw hV hg
      have hlen : (l' ++ [φ]).length = l'.length + 1 := by simp
      refine ⟨l' ++ [φ], h1.trans (List.prefix_append _ _), fun ψ hψ => ?_, ?_, Or.inr ?_⟩
      · rcases List.mem_append.1 hψ with h | h
        · exact h2 ψ h
        · rw [List.mem_singleton.1 h]
          exact Or.inr hφ
      · refine le_trans ?_ h3
        unfold pot
        rw [hlen]
        push_cast
        linarith
      · rw [hlen]
        exact Nat.succ_le_succ (h4.resolve_left hg)
  obtain ⟨n, hn⟩ := exists_nat_gt (pot S w l / S.κ)
  obtain ⟨l', h1, h2, h3, h4⟩ := key n
  refine ⟨l', h1, h2, h3, h4.resolve_right fun h5 => ?_⟩
  rw [div_lt_iff₀ S.hκ] at hn
  have h6 : S.κ * (n : ℝ) ≤ S.κ * l'.length :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h5) S.hκ.le
  have h7 := S.D_nonneg w l'
  unfold pot at h3 hn
  linarith

open Classical in
/-- One round of insertions. -/
def gr (w : List Bool) (l : List α) : List α := if h : ∃ l', Out S w l l' then h.choose else l

theorem gr_spec {w : List Bool} (hw : w ∈ S.T) {l : List α} (hl : ∀ φ ∈ l, φ ∈ S.V) :
    Out S w l (gr S w l) := by
  have h := greedy_exists S hw hl
  unfold gr
  rw [dif_pos h]
  exact h.choose_spec

theorem nil_valid : ∀ φ ∈ ([] : List α), φ ∈ S.V := fun _ h => absurd h List.not_mem_nil

theorem pot_gr_nil {w : List Bool} (hw : w ∈ S.T) : pot S w (gr S w []) ≤ 1 := by
  refine (gr_spec S hw (nil_valid S)).2.2.1.trans ?_
  unfold pot
  rw [List.length_nil, Nat.cast_zero, mul_zero, add_zero]
  exact S.D_nil hw

theorem gr_nil_length {w : List Bool} (hw : w ∈ S.T) : (gr S w []).length ≤ S.M := by
  have h1 := pot_gr_nil S hw
  have h2 := S.D_nonneg w (gr S w [])
  unfold pot at h1
  have h3 : S.κ * ((gr S w []).length : ℝ) ≤ S.κ * S.M := by linarith [S.hM]
  exact_mod_cast le_of_mul_le_mul_left h3 S.hκ

/-- Insert; if the list is too long, start again from the empty list. -/
def step (w : List Bool) (l : List α) : List α :=
  if (gr S w l).length ≤ S.M then gr S w l else gr S w []

/-- **The columns available on each cell.** -/
def cols : List Bool → List α
  | [] => step S [] []
  | b :: w => step S (b :: w) (cols w)

/-- The cells at which the construction starts again. -/
def Reset (w : List Bool) : Prop :=
  match w with
  | [] => False
  | b :: u => S.M < (gr S (b :: u) (cols S u)).length

theorem step_valid {w : List Bool} (hw : w ∈ S.T) {l : List α} (hl : ∀ φ ∈ l, φ ∈ S.V) :
    ∀ φ ∈ step S w l, φ ∈ S.V := by
  intro φ hφ
  unfold step at hφ
  split_ifs at hφ
  · exact ((gr_spec S hw hl).2.1 φ hφ).elim (hl φ) fun h => S.A_sub w h
  · exact ((gr_spec S hw (nil_valid S)).2.1 φ hφ).elim (nil_valid S φ) fun h => S.A_sub w h

theorem cols_valid : ∀ {w : List Bool}, w ∈ S.T → ∀ φ ∈ cols S w, φ ∈ S.V
  | [], hw => step_valid S hw (nil_valid S)
  | _ :: _, hw => step_valid S hw (cols_valid (S.parent hw))

theorem step_good {w : List Bool} (hw : w ∈ S.T) {l : List α} (hl : ∀ φ ∈ l, φ ∈ S.V) :
    S.good w (step S w l) := by
  unfold step
  split_ifs
  · exact (gr_spec S hw hl).2.2.2
  · exact (gr_spec S hw (nil_valid S)).2.2.2

/-- **The residual is good on every cell of the tree.** -/
theorem cols_good : ∀ {w : List Bool}, w ∈ S.T → S.good w (cols S w)
  | [], hw => step_good S hw (nil_valid S)
  | _ :: _, hw => step_good S hw (cols_valid S (S.parent hw))

theorem step_length {w : List Bool} (hw : w ∈ S.T) (l : List α) : (step S w l).length ≤ S.M := by
  unfold step
  split_ifs with h
  · exact h
  · exact gr_nil_length S hw

/-- **The number of columns.** -/
theorem cols_length : ∀ {w : List Bool}, w ∈ S.T → (cols S w).length ≤ S.M
  | [], hw => step_length S hw _
  | _ :: _, hw => step_length S hw _

/-- **Inheritance** away from the resets. -/
theorem cols_inherit {b : Bool} {w : List Bool} (hw : b :: w ∈ S.T) (h : ¬ Reset S (b :: w)) :
    cols S w <+: cols S (b :: w) := by
  have h' : (gr S (b :: w) (cols S w)).length ≤ S.M := not_lt.1 h
  show cols S w <+: step S (b :: w) (cols S w)
  unfold step
  rw [if_pos h']
  exact (gr_spec S hw (cols_valid S (S.parent hw))).1

/-- **Where a column comes from.**  Either it is inherited and the cell is not a reset, or it is born
at the cell. -/
theorem cols_origin {b : Bool} {w : List Bool} (hw : b :: w ∈ S.T) :
    ∀ φ ∈ cols S (b :: w), (¬ Reset S (b :: w) ∧ φ ∈ cols S w) ∨ φ ∈ S.A (b :: w) := by
  intro φ hφ
  have hφ' : φ ∈ step S (b :: w) (cols S w) := hφ
  unfold step at hφ'
  split_ifs at hφ' with h
  · exact ((gr_spec S hw (cols_valid S (S.parent hw))).2.1 φ hφ').imp_left
      fun h1 => ⟨not_lt.2 h, h1⟩
  · exact ((gr_spec S hw (nil_valid S)).2.1 φ hφ').elim (fun h1 => absurd h1 List.not_mem_nil)
      Or.inr

theorem cols_origin_nil (hw : [] ∈ S.T) : ∀ φ ∈ cols S [], φ ∈ S.A [] := by
  intro φ hφ
  have hφ' : φ ∈ step S [] [] := hφ
  unfold step at hφ'
  have h := (gr_spec S hw (nil_valid S)).2.1 φ (by split_ifs at hφ' <;> exact hφ')
  exact h.resolve_left List.not_mem_nil

/-- Every column on a cell was born at that cell or at an ancestor. -/
theorem cols_born : ∀ {w : List Bool}, w ∈ S.T → ∀ φ ∈ cols S w, ∃ u, u <:+ w ∧ φ ∈ S.A u
  | [], hw, φ, hφ => ⟨[], List.suffix_rfl, cols_origin_nil S hw φ hφ⟩
  | b :: w, hw, φ, hφ => by
      rcases cols_origin S hw φ hφ with ⟨_, h⟩ | h
      · obtain ⟨u, hu, hA⟩ := cols_born (S.parent hw) φ h
        exact ⟨u, hu.trans (List.suffix_cons b w), hA⟩
      · exact ⟨b :: w, List.suffix_rfl, h⟩

/-! ### Packing of the resets -/

open Classical in
/-- The indicator of the reset cells in the tree. -/
def ind (w : List Bool) : ℝ := if w ∈ S.T ∧ Reset S w then 1 else 0

open Classical in
/-- The potential on the tree. -/
def P (w : List Bool) : ℝ := if w ∈ S.T then pot S w (cols S w) else 0

theorem P_nonneg (w : List Bool) : 0 ≤ P S w := by
  unfold P
  split_ifs
  · exact pot_nonneg S w _
  · exact le_rfl

theorem P_nil_le : P S [] ≤ 1 := by
  unfold P
  split_ifs with h
  · show pot S [] (step S [] []) ≤ 1
    unfold step
    rw [if_pos (gr_nil_length S h)]
    exact pot_gr_nil S h
  · exact zero_le_one

/-- At a child, the potential of the inherited list pays for the new potential and for the reset. -/
theorem child_pays {b : Bool} {w : List Bool} (hw : b :: w ∈ S.T) :
    P S (b :: w) + (S.κ * S.M - 1) * ind S (b :: w) ≤ pot S (b :: w) (cols S w) := by
  have h0 := gr_spec S hw (cols_valid S (S.parent hw))
  unfold P ind
  rw [if_pos hw]
  show pot S (b :: w) (step S (b :: w) (cols S w)) + _ ≤ _
  by_cases h : (gr S (b :: w) (cols S w)).length ≤ S.M
  · have hr : ¬ (b :: w ∈ S.T ∧ Reset S (b :: w)) := fun h1 => absurd h1.2 (not_lt.2 h)
    unfold step
    rw [if_pos h, if_neg hr, mul_zero, add_zero]
    exact h0.2.2.1
  · have hr : b :: w ∈ S.T ∧ Reset S (b :: w) := ⟨hw, not_le.1 h⟩
    unfold step
    rw [if_neg h, if_pos hr, mul_one]
    have h1 := pot_gr_nil S hw
    have h2 : S.κ * S.M ≤ pot S (b :: w) (gr S (b :: w) (cols S w)) := by
      unfold pot
      have h3 : S.κ * (S.M : ℝ) ≤ S.κ * (gr S (b :: w) (cols S w)).length :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (not_le.1 h).le) S.hκ.le
      linarith [S.D_nonneg (b :: w) (gr S (b :: w) (cols S w))]
    linarith [h0.2.2.1]

/-- One generation. -/
theorem gen_step (w : List Bool) :
    (P S (false :: w) + (S.κ * S.M - 1) * ind S (false :: w)) +
      (P S (true :: w) + (S.κ * S.M - 1) * ind S (true :: w)) ≤ 2 * P S w := by
  by_cases hw : w ∈ S.T
  · have hc : ∀ b : Bool, P S (b :: w) + (S.κ * S.M - 1) * ind S (b :: w) ≤
        pot S (b :: w) (cols S w) := by
      intro b
      by_cases hb : b :: w ∈ S.T
      · exact child_pays S hb
      · have e1 : P S (b :: w) = 0 := if_neg hb
        have e2 : ind S (b :: w) = 0 := if_neg fun h => hb h.1
        rw [e1, e2, mul_zero, add_zero]
        exact pot_nonneg S _ _
    have h1 := hc false
    have h2 := hc true
    have h3 := S.D_split hw (cols_valid S hw)
    have h4 : P S w = pot S w (cols S w) := if_pos hw
    rw [h4]
    unfold pot at h1 h2 ⊢
    linarith
  · have hc : ∀ b : Bool, P S (b :: w) + (S.κ * S.M - 1) * ind S (b :: w) = 0 := by
      intro b
      have hb : b :: w ∉ S.T := fun h => hw (S.parent h)
      have e1 : P S (b :: w) = 0 := if_neg hb
      have e2 : ind S (b :: w) = 0 := if_neg fun h => hb h.1
      rw [e1, e2, mul_zero, add_zero]
    rw [hc, hc, add_zero]
    exact mul_nonneg zero_le_two (P_nonneg S w)

theorem level_bound (N : ℕ) :
    (S.κ * S.M - 1) * ∑ n ∈ range N, (1 / 2 : ℝ) ^ (n + 1) * ∑ w ∈ lev (n + 1), ind S w +
      (1 / 2 : ℝ) ^ N * ∑ w ∈ lev N, P S w ≤ 1 := by
  induction N with
  | zero =>
    have h : lev 0 = {[]} := rfl
    rw [range_zero, sum_empty, mul_zero, zero_add, pow_zero, one_mul, h, sum_singleton]
    exact P_nil_le S
  | succ N ih =>
    refine le_trans ?_ ih
    rw [sum_range_succ, mul_add]
    have h1 : ∑ w ∈ lev (N + 1), (P S w + (S.κ * S.M - 1) * ind S w) ≤ 2 * ∑ w ∈ lev N, P S w := by
      rw [sum_lev_succ, mul_sum]
      exact sum_le_sum fun w _ => gen_step S w
    rw [sum_add_distrib, ← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1))
    have h3 : (1 / 2 : ℝ) ^ (N + 1) * (2 * ∑ w ∈ lev N, P S w) =
        (1 / 2 : ℝ) ^ N * ∑ w ∈ lev N, P S w := by
      rw [pow_succ]
      ring
    rw [h3, mul_add] at h2
    have h4 : (1 / 2 : ℝ) ^ (N + 1) * ((S.κ * S.M - 1) * ∑ w ∈ lev (N + 1), ind S w) =
        (S.κ * S.M - 1) * ((1 / 2 : ℝ) ^ (N + 1) * ∑ w ∈ lev (N + 1), ind S w) := by ring
    rw [h4] at h2
    linarith

/-- **Packing.**  The reset cells have total relative length at most `1/(κ M - 1)`. -/
theorem reset_packing (F : Finset (List Bool)) (hF : ∀ w ∈ F, w ∈ S.T ∧ Reset S w) :
    ∑ w ∈ F, (1 / 2 : ℝ) ^ w.length ≤ 1 / (S.κ * S.M - 1) := by
  have hpos : 0 < S.κ * S.M - 1 := by linarith [S.hM]
  have hind : ∀ w, 0 ≤ ind S w := fun w => by
    unfold ind
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  set N := F.sup List.length + 1 with hN
  have hmaps : ∀ w ∈ F, w.length - 1 ∈ range N := fun w hw => by
    rw [mem_range, hN]
    have h := le_sup (f := List.length) hw
    omega
  have hne : ∀ w ∈ F, w.length - 1 + 1 = w.length := fun w hw => by
    cases w with
    | nil => exact absurd (hF _ hw).2 id
    | cons b u => rfl
  have h1 : ∑ w ∈ F, (1 / 2 : ℝ) ^ w.length ≤
      ∑ n ∈ range N, (1 / 2 : ℝ) ^ (n + 1) * ∑ w ∈ lev (n + 1), ind S w := by
    rw [← sum_fiberwise_of_maps_to (g := fun w : List Bool => w.length - 1) hmaps]
    refine sum_le_sum fun n _ => ?_
    have h2 : ∀ w ∈ F.filter (fun w => w.length - 1 = n),
        (1 / 2 : ℝ) ^ w.length = (1 / 2 : ℝ) ^ (n + 1) * ind S w := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      have e : ind S w = 1 := if_pos (hF w hw1)
      rw [e, mul_one, ← hne w hw1, hw2]
    refine (sum_congr rfl h2).trans_le ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hind w
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    rw [mem_lev, ← hne w hw1, hw2]
  have h3 := level_bound S N
  have h4 : 0 ≤ (1 / 2 : ℝ) ^ N * ∑ w ∈ lev N, P S w :=
    mul_nonneg (by positivity) (sum_nonneg fun w _ => P_nonneg S w)
  rw [le_div_iff₀ hpos]
  have h5 := mul_le_mul_of_nonneg_left h1 hpos.le
  linarith

end

end TrilinearHilbert.Manuscript.TreeFit

/-!
# Lemma 5.4: fits on the cells of a dyadic tree

Cells are words, as in `Section05/Lemma5_4.lean`.  The cell `w` of `[a, a + r)` is `[ca w, ca w + cr w)`,
of length `cr w = r (1/2)^|w|`.  Functions on a cell are normalized to `[0,1)` by `nrm`, and columns
are functions on the line, so that restricting a column to a smaller cell changes nothing.

* `phys l c` — the physical part `∑ c_v φ_v` of a combination of columns;
* `cls` — the class in `L²[0,1)`; `cls_comb`, `cls_norm_sq`, `cls_inner`;
* `half_avg` — the average over a cell is the mean of the averages over its two halves;
* `dfc` — the squared distance on a cell; `dfc_split` — refinement does not increase it.
-/

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Ridge
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Cells -/

/-- Length of the cell `w` of an interval of length `r`. -/
def cr (r : ℝ) (w : List Bool) : ℝ := r * (1 / 2) ^ w.length

/-- Left endpoint of the cell `w` of `[a, a + r)`. -/
def ca (a r : ℝ) : List Bool → ℝ
  | [] => a
  | false :: w => ca a r w
  | true :: w => ca a r w + cr r w / 2

theorem cr_pos {r : ℝ} (hr : 0 < r) (w : List Bool) : 0 < cr r w := by
  unfold cr
  positivity

theorem cr_cons (r : ℝ) (b : Bool) (w : List Bool) : cr r (b :: w) = cr r w / 2 := by
  unfold cr
  rw [List.length_cons, pow_succ]
  ring

theorem nrm_false (a r : ℝ) (w : List Bool) (f : ℝ → ℂ) :
    nrm (ca a r (false :: w)) (cr r (false :: w)) f =
      fun y => nrm (ca a r w) (cr r w) f (1 / 2 * y + 0) := by
  funext y
  show f (ca a r w + cr r (false :: w) * y) = f (ca a r w + cr r w * (1 / 2 * y + 0))
  rw [cr_cons]
  congr 1
  ring

theorem nrm_true (a r : ℝ) (w : List Bool) (f : ℝ → ℂ) :
    nrm (ca a r (true :: w)) (cr r (true :: w)) f =
      fun y => nrm (ca a r w) (cr r w) f (1 / 2 * y + 1 / 2) := by
  funext y
  show f (ca a r w + cr r w / 2 + cr r (true :: w) * y) = f (ca a r w + cr r w * (1 / 2 * y + 1 / 2))
  rw [cr_cons]
  congr 1
  ring

theorem nrm_meas {f : ℝ → ℂ} (hf : Measurable f) (a r : ℝ) : Measurable (nrm a r f) :=
  hf.comp (measurable_const.add (measurable_const.mul measurable_id))

/-! ### Halving -/

theorem nu_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ y, g y ∂ν0 = ∫ y in (0 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]

theorem half_int {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : IntervalIntegrable g volume 0 1) {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) :
    IntervalIntegrable (fun y => g (1 / 2 * y + d)) volume 0 1 := by
  have h1 : IntervalIntegrable g volume d (d + 1 / 2) := by
    refine hg.mono_set ?_
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hd0 (by linarith)
  have h2 := h1.comp_add_right d
  have h3 := h2.comp_mul_left (c := 1 / 2)
  have e1 : (d - d) / (1 / 2) = 0 := by rw [sub_self, zero_div]
  have e2 : (d + 1 / 2 - d) / (1 / 2) = 1 := by
    rw [add_sub_cancel_left]
    norm_num
  rw [e1, e2] at h3
  exact h3

theorem half_avg {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    (∫ y in (0 : ℝ)..1, g (1 / 2 * y + 0)) + ∫ y in (0 : ℝ)..1, g (1 / 2 * y + 1 / 2) =
      2 * ∫ y in (0 : ℝ)..1, g y := by
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have i1 : IntervalIntegrable g volume 0 (1 / 2) := by
    refine hg.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have i2 : IntervalIntegrable g volume (1 / 2) 1 := by
    refine hg.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  rw [intervalIntegral.integral_comp_mul_add g h12 0,
    intervalIntegral.integral_comp_mul_add g h12 (1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : (1 / 2 : ℝ) * 0 + 0 = 0 := by norm_num
  have e2 : (1 / 2 : ℝ) * 1 + 0 = 1 / 2 := by norm_num
  have e3 : (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 := by norm_num
  have e4 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
  have e5 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [e1, e2, e3, e4, e5, smul_eq_mul, smul_eq_mul]
  ring

theorem sq_ii {F : ℝ → ℂ} (hF : Measurable F) :
    MemLp F 2 ν0 ↔ IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume 0 1 := by
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable,
    intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  exact Iff.rfl

theorem mem_half {F : ℝ → ℂ} (hF : Measurable F) (h : MemLp F 2 ν0) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ 1 / 2) : MemLp (fun y => F (1 / 2 * y + d)) 2 ν0 := by
  have hm : Measurable fun y : ℝ => F (1 / 2 * y + d) :=
    hF.comp ((measurable_const.mul measurable_id).add measurable_const)
  exact (sq_ii hm).2 (half_int ((sq_ii hF).1 h) hd0 hd)

/-- Square integrability passes to the two halves of a cell. -/
theorem mem_child {f : ℝ → ℂ} (hf : Measurable f) {a r : ℝ} {w : List Bool}
    (h : MemLp (nrm (ca a r w) (cr r w) f) 2 ν0) (b : Bool) :
    MemLp (nrm (ca a r (b :: w)) (cr r (b :: w)) f) 2 ν0 := by
  cases b with
  | false =>
    rw [nrm_false]
    exact mem_half (nrm_meas hf _ _) h le_rfl (by norm_num)
  | true =>
    rw [nrm_true]
    exact mem_half (nrm_meas hf _ _) h (by norm_num) le_rfl

/-- The mean square on a cell is the average of those on its halves. -/
theorem child_avg {G : ℝ → ℂ} (hG : Measurable G) {a r : ℝ} {w : List Bool}
    (h : MemLp (nrm (ca a r w) (cr r w) G) 2 ν0) :
    (∫ y, ‖nrm (ca a r (false :: w)) (cr r (false :: w)) G y‖ ^ 2 ∂ν0) +
      ∫ y, ‖nrm (ca a r (true :: w)) (cr r (true :: w)) G y‖ ^ 2 ∂ν0 =
      2 * ∫ y, ‖nrm (ca a r w) (cr r w) G y‖ ^ 2 ∂ν0 := by
  rw [nu_int, nu_int, nu_int, nrm_false, nrm_true]
  exact half_avg ((sq_ii (nrm_meas hG _ _)).1 h)

/-! ### Classes in `L²` -/

open Classical in
/-- The class of a function in `L²[0,1)`; zero if it is not square integrable. -/
def cls (h : ℝ → ℂ) : Lp ℂ 2 ν0 := if hh : MemLp h 2 ν0 then hh.toLp h else 0

theorem cls_eq {h : ℝ → ℂ} (hh : MemLp h 2 ν0) : cls h = hh.toLp h := dif_pos hh

theorem cls_coe {h : ℝ → ℂ} (hh : MemLp h 2 ν0) : (cls h : ℝ → ℂ) =ᵐ[ν0] h := by
  rw [cls_eq hh]
  exact MemLp.coeFn_toLp hh

theorem cls_norm {h : ℝ → ℂ} (hh : MemLp h 2 ν0) : eLpNorm h 2 ν0 = ENNReal.ofReal ‖cls h‖ := by
  rw [cls_eq hh, Lp.norm_toLp, ENNReal.ofReal_toReal hh.eLpNorm_ne_top]

theorem cls_norm_le {h : ℝ → ℂ} (hh : MemLp h 2 ν0) (h1 : eLpNorm h 2 ν0 ≤ 1) : ‖cls h‖ ≤ 1 := by
  rw [cls_norm hh] at h1
  exact ENNReal.ofReal_le_one.1 h1

theorem cls_inner {φ G : ℝ → ℂ} (hφ : MemLp φ 2 ν0) (hG : MemLp G 2 ν0) :
    inner ℂ (cls φ) (cls G) = ∫ y, G y * conj (φ y) ∂ν0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_coe hφ, cls_coe hG] with y h1 h2
  rw [h1, h2]
  exact RCLike.inner_apply (φ y) (G y)

theorem cls_norm_sq {G : ℝ → ℂ} (hG : MemLp G 2 ν0) : ‖cls G‖ ^ 2 = ∫ y, ‖G y‖ ^ 2 ∂ν0 := by
  have h1 : (inner ℂ (cls G) (cls G) : ℂ) = ((‖cls G‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ∫ y, G y * conj (G y) ∂ν0 = ((∫ y, ‖G y‖ ^ 2 ∂ν0 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show G y * conj (G y) = ((‖G y‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [cls_inner hG hG, h2] at h1
  exact (Complex.ofReal_injective h1).symm

/-- The physical part of a combination of columns. -/
def phys (l : List (ℝ → ℂ)) (c : ℕ → ℂ) : ℝ → ℂ :=
  fun y => ∑ v ∈ Finset.range l.length, c v * (l.getD v 0) y

theorem getD_mem {l : List (ℝ → ℂ)} {v : ℕ} (hv : v < l.length) : l.getD v 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hv]
  exact List.getElem_mem hv

theorem phys_meas {l : List (ℝ → ℂ)} (hl : ∀ φ ∈ l, Measurable φ) (c : ℕ → ℂ) :
    Measurable (phys l c) :=
  Finset.measurable_fun_sum _ fun v hv =>
    measurable_const.mul (hl _ (getD_mem (Finset.mem_range.1 hv)))

/-- Measurable columns bounded by `B`. -/
def ColB (B : ℝ) : Set (ℝ → ℂ) := {φ | Measurable φ ∧ ∀ y, ‖φ y‖ ≤ B}

/-- Bounded measurable columns. -/
def Col : Set (ℝ → ℂ) := ColB 1

theorem col_mem {B : ℝ} {φ : ℝ → ℂ} (h : φ ∈ ColB B) (a r : ℝ) : MemLp (nrm a r φ) 2 ν0 :=
  MemLp.of_bound (nrm_meas h.1 a r).aestronglyMeasurable B (ae_of_all _ fun y => h.2 _)

theorem phys_mem {l : List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) (c : ℕ → ℂ) (a r : ℝ) :
    MemLp (nrm a r (phys l c)) 2 ν0 := by
  have h : MemLp (fun y => ∑ v ∈ Finset.range l.length, c v * nrm a r (l.getD v 0) y) 2 ν0 :=
    memLp_finsetSum _ fun v hv => (col_mem (hl _ (getD_mem (Finset.mem_range.1 hv))) a r).const_mul _
  exact h

/-- The columns of a cell, as vectors. -/
def vec (a r : ℝ) (l : List (ℝ → ℂ)) : List (Lp ℂ 2 ν0) := l.map fun φ => cls (nrm a r φ)

theorem vec_length (a r : ℝ) (l : List (ℝ → ℂ)) : (vec a r l).length = l.length :=
  List.length_map _

theorem vec_getD (a r : ℝ) (l : List (ℝ → ℂ)) {v : ℕ} (hv : v < l.length) :
    (vec a r l).getD v 0 = cls (nrm a r (l.getD v 0)) := by
  have hv' : v < (vec a r l).length := by rwa [vec_length]
  rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hv]
  exact List.getElem_map (fun φ => cls (nrm a r φ))

/-- The vector `∑ c_v φ_v` is the class of the physical part. -/
theorem syn_vec {l : List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) (c : ℕ → ℂ) (a r : ℝ) :
    syn (vec a r l) c = cls (nrm a r (phys l c)) := by
  refine Lp.ext ?_
  refine Filter.EventuallyEq.trans ?_ (cls_coe (phys_mem hl c a r)).symm
  unfold syn
  rw [vec_length]
  have h1 : ∀ᵐ y ∂ν0, ∀ v ∈ Finset.range l.length,
      ((c v • (vec a r l).getD v 0 : Lp ℂ 2 ν0) : ℝ → ℂ) y = c v * nrm a r (l.getD v 0) y := by
    rw [Finset.eventually_all]
    intro v hv
    have hv' := Finset.mem_range.1 hv
    filter_upwards [Lp.coeFn_smul (c v) ((vec a r l).getD v 0),
      cls_coe (col_mem (hl _ (getD_mem hv')) a r)] with y h2 h3
    rw [h2, Pi.smul_apply, vec_getD a r l hv', h3, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range l.length)
    (fun v => c v • (vec a r l).getD v 0), h1] with y h2 h3
  rw [h2]
  exact Finset.sum_congr rfl h3

theorem cls_sub {f g : ℝ → ℂ} (hf : MemLp f 2 ν0) (hg : MemLp g 2 ν0) :
    cls f - cls g = cls fun y => f y - g y := by
  have h : MemLp (fun y => f y - g y) 2 ν0 := hf.sub hg
  rw [cls_eq hf, cls_eq hg, cls_eq h]
  exact (MemLp.toLp_sub hf hg).symm

/-- The residual of `f`. -/
def resid (f : ℝ → ℂ) (l : List (ℝ → ℂ)) (c : ℕ → ℂ) : ℝ → ℂ := fun y => f y - phys l c y

theorem resid_meas {f : ℝ → ℂ} (hf : Measurable f) {l : List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B)
    (c : ℕ → ℂ) : Measurable (resid f l c) :=
  hf.sub (phys_meas (fun φ h => (hl φ h).1) c)

theorem resid_mem {f : ℝ → ℂ} {a r : ℝ} (h : MemLp (nrm a r f) 2 ν0) {l : List (ℝ → ℂ)}
    {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) (c : ℕ → ℂ) : MemLp (nrm a r (resid f l c)) 2 ν0 := by
  have h1 : MemLp (fun y => nrm a r f y - nrm a r (phys l c) y) 2 ν0 := h.sub (phys_mem hl c a r)
  exact h1

/-- The residual vector is the class of the residual. -/
theorem res_vec {f : ℝ → ℂ} {a r : ℝ} (h : MemLp (nrm a r f) 2 ν0) {l : List (ℝ → ℂ)}
    {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) (c : ℕ → ℂ) :
    cls (nrm a r f) - syn (vec a r l) c = cls (nrm a r (resid f l c)) := by
  rw [syn_vec hl]
  exact cls_sub h (phys_mem hl c a r)

/-- The cost, as an integral. -/
theorem cost_vec {f : ℝ → ℂ} {a r : ℝ} (h : MemLp (nrm a r f) 2 ν0) {l : List (ℝ → ℂ)}
    {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) (c : ℕ → ℂ) :
    cost (cls (nrm a r f)) (vec a r l) c =
      (∫ y, ‖nrm a r (resid f l c) y‖ ^ 2 ∂ν0) + ∑ v ∈ Finset.range l.length, ‖c v‖ ^ 2 := by
  unfold cost coef
  rw [res_vec h hl, cls_norm_sq (resid_mem h hl c), vec_length]

/-! ### The defect on a cell -/

/-- Squared distance of `(f, 0)` from the span of the columns on the cell `w`. -/
def dfc (a r : ℝ) (f : ℝ → ℂ) (w : List Bool) (l : List (ℝ → ℂ)) : ℝ :=
  defect (cls (nrm (ca a r w) (cr r w) f)) (vec (ca a r w) (cr r w) l)

/-- Coefficients of the fit on the cell `w`. -/
def cf (a r : ℝ) (f : ℝ → ℂ) (w : List Bool) (l : List (ℝ → ℂ)) : ℕ → ℂ :=
  fit (cls (nrm (ca a r w) (cr r w) f)) (vec (ca a r w) (cr r w) l)

/-- **Refining does not increase the distance.** -/
theorem dfc_split {a r : ℝ} {f : ℝ → ℂ} (hf : Measurable f) {w : List Bool}
    (h : MemLp (nrm (ca a r w) (cr r w) f) 2 ν0) {l : List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B) :
    dfc a r f (false :: w) l + dfc a r f (true :: w) l ≤ 2 * dfc a r f w l := by
  set c := cf a r f w l with hc
  have h0 := defect_le (cls (nrm (ca a r (false :: w)) (cr r (false :: w)) f))
    (vec (ca a r (false :: w)) (cr r (false :: w)) l) c
  have h1 := defect_le (cls (nrm (ca a r (true :: w)) (cr r (true :: w)) f))
    (vec (ca a r (true :: w)) (cr r (true :: w)) l) c
  rw [cost_vec (mem_child hf h false) hl] at h0
  rw [cost_vec (mem_child hf h true) hl] at h1
  have h2 : dfc a r f w l = cost (cls (nrm (ca a r w) (cr r w) f)) (vec (ca a r w) (cr r w) l) c :=
    rfl
  rw [cost_vec h hl] at h2
  have h3 := child_avg (resid_meas hf hl c) (resid_mem h hl c)
  rw [h2]
  unfold dfc
  linarith

theorem dfc_nil {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h : MemLp (nrm (ca a r w) (cr r w) f) 2 ν0)
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) : dfc a r f w [] ≤ 1 := by
  have e : dfc a r f w [] = ‖cls (nrm (ca a r w) (cr r w) f)‖ ^ 2 := defect_nil _
  rw [e]
  exact pow_le_one₀ (norm_nonneg _) (cls_norm_le h h1)

/-- Adjoining a column with a large residual moment. -/
theorem dfc_gain {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h : MemLp (nrm (ca a r w) (cr r w) f) 2 ν0) {l : List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ l, φ ∈ ColB B)
    {ψ : ℝ → ℂ} (hψ : ψ ∈ Col) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : ρ ≤ ‖∫ y, nrm (ca a r w) (cr r w) (resid f l (cf a r f w l)) y *
      conj (nrm (ca a r w) (cr r w) ψ y) ∂ν0‖) :
    dfc a r f w (l ++ [ψ]) + ρ ^ 2 / 2 ≤ dfc a r f w l := by
  have hψm := col_mem hψ (ca a r w) (cr r w)
  have hψ1 : ‖cls (nrm (ca a r w) (cr r w) ψ)‖ ≤ 1 := by
    refine cls_norm_le hψm ?_
    refine (eLpNorm_le_of_ae_bound (nrm_meas hψ.1 _ _).aestronglyMeasurable
      (ae_of_all _ fun y => hψ.2 _)).trans ?_
    simp
  have h1 := insert_gain (cls (nrm (ca a r w) (cr r w) f)) (vec (ca a r w) (cr r w) l) hψ1
  have h2 : vec (ca a r w) (cr r w) (l ++ [ψ]) =
      vec (ca a r w) (cr r w) l ++ [cls (nrm (ca a r w) (cr r w) ψ)] := by
    unfold vec
    rw [List.map_append]
    rfl
  have h3 : cls (nrm (ca a r w) (cr r w) f) - syn (vec (ca a r w) (cr r w) l) (cf a r f w l) =
      cls (nrm (ca a r w) (cr r w) (resid f l (cf a r f w l))) := res_vec h hl _
  have h4 : (inner ℂ (cls (nrm (ca a r w) (cr r w) ψ)) (cls (nrm (ca a r w) (cr r w) f) -
      syn (vec (ca a r w) (cr r w) l) (fit (cls (nrm (ca a r w) (cr r w) f))
        (vec (ca a r w) (cr r w) l))) : ℂ) =
      ∫ y, nrm (ca a r w) (cr r w) (resid f l (cf a r f w l)) y *
        conj (nrm (ca a r w) (cr r w) ψ y) ∂ν0 := by
    refine (congrArg (fun x => (inner ℂ (cls (nrm (ca a r w) (cr r w) ψ)) x : ℂ)) h3).trans ?_
    exact cls_inner hψm (resid_mem h hl _)
  rw [h4, ← h2] at h1
  have h5 := pow_le_pow_left₀ hρ hm 2
  unfold dfc
  linarith

end

end TrilinearHilbert.Manuscript.LocalFit

/-!
# Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7

* `Small a r q D₀ ε R` — the condition `d_{j,I}(R) ≤ ε` for `I = [a, a+r)`: every form `H_I` with `R` in
  one slot, one input normalized in `L^q(I)` and two in `L²(I)`, is at most `ε`.  It is required for
  every slot `j`, for every distribution of the other inputs, and for every admissible kernel with
  constant `D₀`;
* `detect_col` — Lemma 4.12 as a statement about columns: if the residual is not small, then some
  atom of the cell has a large moment against it;
* `Adaptive` — the output of the lemma on a finite or infinite subtree of dyadic cells;
* **`lemma_5_4`** — for `k ≥ k₀(q, D₀)` such an output exists with at most `exp(k^C)` columns on each
  cell and complexity at most `exp(k^C)`, where `C` does not depend on `q`.

The segments of the paper are described by the set `Rst` of cells at which the construction restarts:
the segment roots are the top cell and the cells in `Rst`, and `packing` bounds their total length.
Private weights are all one, as the lemma allows.
-/

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Ridge
open scoped ENNReal ComplexConjugate

noncomputable section

/-- The condition `d_{j,I}(R) ≤ ε` on `I = [a, a + r)`, for all slots at once. -/
def Small (a r q D₀ ε : ℝ) (R : ℝ → ℂ) : Prop :=
  ∀ w : ℝ → ℝ → ℂ, Admissible a r D₀ w → ∀ (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ),
    (∀ j, Measurable (z j)) → z (σ 0) = R →
    eLpNorm (nrm a r (z (σ 1))) (ENNReal.ofReal q) ν0 ≤ 1 →
    eLpNorm (nrm a r (z (σ 2))) 2 ν0 ≤ 1 → eLpNorm (nrm a r (z (σ 3))) 2 ν0 ≤ 1 →
    ‖LocalForm.HI r w z‖ ≤ ε

/-- A column born at the cell `[a, a + r)`: after normalization it is a bounded atom. -/
def Born (g H : ℕ) (a r : ℝ) : Set (ℝ → ℂ) := {ψ | ψ ∈ Col ∧ nrm a r ψ ∈ atoms g H}

/-- An atom of `[0,1)`, transported to `[a, a + r)`. -/
theorem born_of {g H : ℕ} {φ : ℝ → ℂ} (hφ : φ ∈ atoms g H) {a r : ℝ} (hr : 0 < r) :
    (fun y => φ ((y - a) / r)) ∈ Born g H a r ∧ nrm a r (fun y => φ ((y - a) / r)) = φ := by
  have e : nrm a r (fun y => φ ((y - a) / r)) = φ := by
    funext y
    show φ ((a + r * y - a) / r) = φ y
    congr 1
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
  refine ⟨⟨⟨(Detect.atoms_measurable hφ).comp
    ((measurable_id.sub measurable_const).div measurable_const), fun y => Detect.atoms_le hφ _⟩, ?_⟩, e⟩
  rw [e]
  exact hφ

/-! ### The normalized `L²` and `L^q` conditions -/

theorem two_of_q {q : ℝ} (hq : 2 < q) {h : ℝ → ℂ} (h1 : eLpNorm h (ENNReal.ofReal q) ν0 ≤ 1) :
    eLpNorm h 2 ν0 ≤ 1 := by
  refine le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_) h1
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal hq.le

theorem mem_of_two {h : ℝ → ℂ} (h1 : eLpNorm h 2 ν0 ≤ 1) : MemLp h 2 ν0 :=
  memLp_iff.2 (h1.trans_lt ENNReal.one_lt_top)

theorem norm_vec_le {a r : ℝ} {f : ℝ → ℂ} (h1 : eLpNorm (nrm a r f) 2 ν0 ≤ 1) :
    ‖cls (nrm a r f)‖ ≤ 1 := cls_norm_le (mem_of_two h1) h1

/-- The residual of the fit has normalized `L²` norm at most one. -/
theorem fit_resid_le {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) {l : List (ℝ → ℂ)}
    (hl : ∀ φ ∈ l, φ ∈ Col) :
    eLpNorm (nrm (ca a r w) (cr r w) (resid f l (cf a r f w l))) 2 ν0 ≤ 1 := by
  have h := mem_of_two h1
  rw [cls_norm (resid_mem h hl _), ENNReal.ofReal_le_one, ← res_vec h hl]
  exact (fit_res_le (fit_isFit _ _)).trans (norm_vec_le h1)

/-- The physical part of the fit has normalized `L²` norm at most one. -/
theorem fit_phys_le {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) {l : List (ℝ → ℂ)}
    (hl : ∀ φ ∈ l, φ ∈ Col) :
    eLpNorm (nrm (ca a r w) (cr r w) (phys l (cf a r f w l))) 2 ν0 ≤ 1 := by
  rw [cls_norm (phys_mem hl _ _ _), ENNReal.ofReal_le_one, ← syn_vec hl]
  exact (fit_syn_le (fit_isFit _ _)).trans (norm_vec_le h1)

/-- The coefficients of the fit have `ℓ²` norm at most one. -/
theorem fit_cf_le {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) (l : List (ℝ → ℂ)) :
    ∑ v ∈ Finset.range l.length, ‖cf a r f w l v‖ ^ 2 ≤ 1 := by
  have h2 := fit_coef_le (fit_isFit (cls (nrm (ca a r w) (cr r w) f))
    (vec (ca a r w) (cr r w) l))
  unfold coef at h2
  rw [vec_length] at h2
  exact h2.trans (pow_le_one₀ (norm_nonneg _) (norm_vec_le h1))

/-- The last formula of Lemma 3.2: the residual moment against a column is its coefficient. -/
theorem fit_moment {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) {l : List (ℝ → ℂ)}
    (hl : ∀ φ ∈ l, φ ∈ Col) {v : ℕ} (hv : v < l.length) :
    ∫ y in (0 : ℝ)..1, nrm (ca a r w) (cr r w) (resid f l (cf a r f w l)) y *
      conj (nrm (ca a r w) (cr r w) (l.getD v 0) y) = cf a r f w l v := by
  have h := mem_of_two h1
  have h2 := fit_isFit (cls (nrm (ca a r w) (cr r w) f)) (vec (ca a r w) (cr r w) l) v
    (by rwa [vec_length])
  rw [vec_getD _ _ _ hv] at h2
  have h3 : cls (nrm (ca a r w) (cr r w) f) - syn (vec (ca a r w) (cr r w) l) (cf a r f w l) =
      cls (nrm (ca a r w) (cr r w) (resid f l (cf a r f w l))) := res_vec h hl _
  rw [← nu_int, ← cls_inner (col_mem (hl _ (getD_mem hv)) _ _) (resid_mem h hl _), ← h3]
  exact h2

/-- **Pointwise bound** by the number of columns. -/
theorem fit_sup {a r : ℝ} {f : ℝ → ℂ} {w : List Bool}
    (h1 : eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1) {l : List (ℝ → ℂ)}
    (hl : ∀ φ ∈ l, φ ∈ Col) (y : ℝ) : ‖phys l (cf a r f w l) y‖ ≤ l.length := by
  have h2 := fit_cf_le h1 l
  unfold phys
  calc ‖∑ v ∈ Finset.range l.length, cf a r f w l v * (l.getD v 0) y‖
      ≤ ∑ v ∈ Finset.range l.length, (1 : ℝ) := by
        refine norm_sum_le_of_le _ fun v hv => ?_
        have h3 : ‖cf a r f w l v‖ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (f := fun v => ‖cf a r f w l v‖ ^ 2) (fun _ _ => sq_nonneg _)
            hv).trans h2
        have h4 : ‖cf a r f w l v‖ ≤ 1 := by
          refine le_of_sq_le_sq ?_ zero_le_one
          rw [one_pow]
          exact h3
        rw [norm_mul]
        exact mul_le_one₀ h4 (norm_nonneg _)
          ((hl _ (getD_mem (Finset.mem_range.1 hv))).2 y)
    _ = l.length := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-! ### The numerical bounds -/

/-- The complexity bound supplied by Lemma 4.12 at accuracy `e^{-k}`. -/
def HH (Cq k : ℝ) (C : ℕ) : ℕ := ⌈Real.exp (Cq * (1 + k) ^ C)⌉₊

theorem HH_pos (Cq k : ℝ) (C : ℕ) : 1 ≤ HH Cq k C := Nat.ceil_pos.2 (Real.exp_pos _)

theorem count_bound {Cq : ℝ} (hC : 0 ≤ Cq) (C : ℕ) {k : ℝ} (hk1 : 1 ≤ k)
    (hk : 3 + 2 * Cq * 2 ^ C ≤ k) :
    ((4 * HH Cq k C ^ 2 : ℕ) : ℝ) ≤ Real.exp (k ^ (C + 1)) := by
  set E := Real.exp (Cq * (1 + k) ^ C) with hE
  have hk0 : 0 ≤ k := by linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h1 : (HH Cq k C : ℝ) ≤ 2 * E := by
    have h := (Nat.ceil_lt_add_one (Real.exp_pos (Cq * (1 + k) ^ C)).le).le
    have h' : (HH Cq k C : ℝ) ≤ E + 1 := h
    linarith
  have h16 : (16 : ℝ) ≤ Real.exp 3 := by
    have e1 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have e2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [e1]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e2 3
  have hkC : 1 ≤ k ^ C := one_le_pow₀ hk1
  have h2 : (1 + k) ^ C ≤ 2 ^ C * k ^ C := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) C
  have h3 : 3 + 2 * (Cq * (1 + k) ^ C) ≤ k ^ (C + 1) := by
    have h4 : Cq * (1 + k) ^ C ≤ Cq * (2 ^ C * k ^ C) := mul_le_mul_of_nonneg_left h2 hC
    calc 3 + 2 * (Cq * (1 + k) ^ C) ≤ 3 * k ^ C + 2 * (Cq * (2 ^ C * k ^ C)) := by linarith
      _ = (3 + 2 * Cq * 2 ^ C) * k ^ C := by ring
      _ ≤ k * k ^ C := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = k ^ (C + 1) := by rw [pow_succ, mul_comm]
  have hH0 : (0 : ℝ) ≤ HH Cq k C := Nat.cast_nonneg _
  push_cast
  calc 4 * (HH Cq k C : ℝ) ^ 2 ≤ 4 * (2 * E) ^ 2 := by
        have := pow_le_pow_left₀ hH0 h1 2
        linarith
    _ = 16 * E ^ 2 := by ring
    _ ≤ Real.exp 3 * E ^ 2 := mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
    _ = Real.exp (3 + 2 * (Cq * (1 + k) ^ C)) := by
        have e : E ^ 2 = Real.exp (2 * (Cq * (1 + k) ^ C)) := by
          rw [hE, sq, ← Real.exp_add]
          congr 1
          ring
        rw [e, ← Real.exp_add]
    _ ≤ Real.exp (k ^ (C + 1)) := Real.exp_le_exp.2 h3

/-! ### The output -/

/-- The output of Lemma 5.4 for the input `f` on the subtree `T` of the dyadic cells of
`[a, a + r)`, with accuracy `ε`, at most `N` columns per cell, and atoms of complexity at most `H`. -/
structure Adaptive (g H N : ℕ) (q D₀ ε a r : ℝ) (T : Set (List Bool)) (f : ℝ → ℂ) where
  /-- The columns available on a cell. -/
  col : List Bool → List (ℝ → ℂ)
  /-- The cells, other than the top one, that are segment roots. -/
  Rst : Set (List Bool)
  /-- The coefficients of the projection. -/
  c : List Bool → ℕ → ℂ
  top_not : [] ∉ Rst
  /-- The segment roots have bounded total length. -/
  packing : ∀ F : Finset (List Bool), (∀ w ∈ F, w ∈ T ∧ w ∈ Rst) → ∑ w ∈ F, cr r w ≤ r
  /-- Columns are inherited inside a segment. -/
  inherit : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → b :: w ∉ Rst → col w <+: col (b :: w)
  /-- A column is inherited inside the segment or born at the cell. -/
  origin : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → ∀ φ ∈ col (b :: w),
    (b :: w ∉ Rst ∧ φ ∈ col w) ∨ φ ∈ Born g H (ca a r (b :: w)) (cr r (b :: w))
  origin_top : [] ∈ T → ∀ φ ∈ col [], φ ∈ Born g H a r
  count : ∀ {w}, w ∈ T → (col w).length ≤ N
  bdd : ∀ {w}, w ∈ T → ∀ φ ∈ col w, φ ∈ Col
  /-- `c` gives the orthogonal projection of `(f, 0)`, by the last formula of Lemma 3.2. -/
  proj : ∀ {w}, w ∈ T → ∀ v < (col w).length,
    ∫ y in (0 : ℝ)..1, nrm (ca a r w) (cr r w) (resid f (col w) (c w)) y *
      conj (nrm (ca a r w) (cr r w) ((col w).getD v 0) y) = c w v
  /-- `d_{j,I}(f - g_I) ≤ ε`. -/
  small : ∀ {w}, w ∈ T → Small (ca a r w) (cr r w) q D₀ ε (resid f (col w) (c w))
  /-- `‖g_I‖_{2,I} ≤ 1`. -/
  two : ∀ {w}, w ∈ T → eLpNorm (nrm (ca a r w) (cr r w) (phys (col w) (c w))) 2 ν0 ≤ 1
  coeff : ∀ {w}, w ∈ T → ∑ v ∈ Finset.range (col w).length, ‖c w v‖ ^ 2 ≤ 1
  /-- The physical supremum bound. -/
  sup : ∀ {w}, w ∈ T → ∀ y, ‖phys (col w) (c w) y‖ ≤ N

/-! ### Detection for columns -/

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **Lemma 4.12 for columns.** -/
theorem detect_col (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ (q D₀ : ℝ), 2 < q → 1 ≤ D₀ → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ {k : ℝ}, 0 ≤ k →
      ∀ {a r : ℝ}, 0 < r → ∀ {R : ℝ → ℂ}, Measurable R → eLpNorm (nrm a r R) 2 ν0 ≤ 1 →
      ¬ Small a r q D₀ (Real.exp (-k)) R →
      ∃ ψ ∈ Born g (HH Cq k C) a r,
        1 / (HH Cq k C : ℝ) ≤ ‖∫ y, nrm a r R y * conj (nrm a r ψ y) ∂ν0‖ := by
  obtain ⟨C, h412⟩ := Detect.lemma_4_12 hLSS hg
  refine ⟨C, fun q D₀ hq hD => ?_⟩
  obtain ⟨Cq, hCq, hdet⟩ := h412 q D₀ hq hD
  refine ⟨Cq, hCq, ?_⟩
  intro k hk a r hr R hR hR2 hns
  unfold Small at hns
  push_neg at hns
  obtain ⟨w, hw, σ, z, hz, hz0, hz1, hz2, hz3, hbig⟩ := hns
  have hδ : 0 < Real.exp (-k) := Real.exp_pos _
  have hδ1 : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR2' : eLpNorm (nrm a r (z (σ 0))) 2 ν0 ≤ ENNReal.ofReal 1 := by
    rw [hz0, ENNReal.ofReal_one]
    exact hR2
  obtain ⟨Dd, φ, d1, d2, d3, d4⟩ := hdet hr hw σ z hz le_rfl hδ hδ1 hR2' hz1 hz2 hz3 hbig
  have hlog : 1 + Real.log 1 + Real.log (1 / Real.exp (-k)) = 1 + k := by
    rw [Real.log_one, one_div, Real.log_inv, Real.log_exp, neg_neg, add_zero]
  rw [hlog] at d2
  have hDH : Dd ≤ HH Cq k C := by
    have h := d2.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hDd0 : (0 : ℝ) < Dd := by exact_mod_cast d1
  obtain ⟨hψ, e⟩ := born_of (a := a) (atoms_conj (atoms_mono hDH d3)) hr
  refine ⟨_, hψ, ?_⟩
  rw [e, nu_int]
  refine le_trans (one_div_le_one_div_of_le hDd0 (by exact_mod_cast hDH)) (d4.trans (le_of_eq ?_))
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  show nrm a r (z (σ 0)) y * φ y = nrm a r R y * conj (conj (φ y))
  rw [hz0, Complex.conj_conj]

/-! ### The lemma -/

/-- **Lemma 5.4 (Inherited adaptive approximation)**, from Theorem 4.7.  The exponent `C` depends
only on the Gevrey order `g`. -/
theorem lemma_5_4 (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ (q D₀ : ℝ), 2 < q → 1 ≤ D₀ → ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ k : ℝ, k₀ ≤ k →
      ∃ N : ℕ, (N : ℝ) ≤ Real.exp (k ^ C) ∧
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {f : ℝ → ℂ}, Measurable f →
      (∀ w ∈ T, eLpNorm (nrm (ca a r w) (cr r w) f) (ENNReal.ofReal q) ν0 ≤ 1) →
      Nonempty (Adaptive g N N q D₀ (Real.exp (-k)) a r T f) := by
  obtain ⟨C, hdet⟩ := detect_col hLSS hg
  refine ⟨C + 1, fun q D₀ hq hD => ?_⟩
  obtain ⟨Cq, hCq, hdet⟩ := hdet q D₀ hq hD
  have hpos : 0 ≤ 2 * Cq * 2 ^ C := by positivity
  refine ⟨3 + 2 * Cq * 2 ^ C, by linarith, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by linarith
  set H := HH Cq k C with hHdef
  have hH1 : 1 ≤ H := HH_pos _ _ _
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  refine ⟨4 * H ^ 2, count_bound hCq C hk1 hk, ?_⟩
  intro a r hr T hT f hf hfq
  have hf2 : ∀ {w}, w ∈ T → eLpNorm (nrm (ca a r w) (cr r w) f) 2 ν0 ≤ 1 := fun {w} hw =>
    two_of_q hq (hfq w hw)
  have hHN : H ≤ 4 * H ^ 2 := by nlinarith [hH1]
  let S : TreeFit.Setup (ℝ → ℂ) :=
    { T := T
      D := dfc a r f
      good := fun w l => Small (ca a r w) (cr r w) q D₀ (Real.exp (-k)) (resid f l (cf a r f w l))
      A := fun w => Born g H (ca a r w) (cr r w)
      V := Col
      κ := (1 / (H : ℝ)) ^ 2 / 2
      M := 4 * H ^ 2
      hκ := by positivity
      hM := by
        have e : (1 / (H : ℝ)) ^ 2 / 2 * ((4 * H ^ 2 : ℕ) : ℝ) = 2 := by
          push_cast
          first
            | (field_simp; done)
            | (field_simp; norm_num)
        exact e.ge
      parent := fun h => hT h
      A_sub := fun w ψ h => h.1
      D_nonneg := fun w l => defect_nonneg _ _
      D_nil := fun hw => dfc_nil (mem_of_two (hf2 hw)) (hf2 hw)
      D_split := by
        intro w hw l hl
        exact dfc_split hf (mem_of_two (hf2 hw)) hl
      detect := by
        intro w hw l hl hbad
        obtain ⟨ψ, hψ, hm⟩ := hdet (by linarith) (cr_pos hr w)
          (resid_meas hf hl (cf a r f w l)) (fit_resid_le (hf2 hw) hl) hbad
        exact ⟨ψ, hψ, dfc_gain (mem_of_two (hf2 hw)) hl hψ.1 (by positivity) hm⟩ }
  have hval : ∀ {w}, w ∈ T → ∀ φ ∈ TreeFit.cols S w, φ ∈ Col := fun hw =>
    TreeFit.cols_valid S hw
  have hborn : ∀ {a' r' : ℝ} {φ : ℝ → ℂ}, φ ∈ Born g H a' r' → φ ∈ Born g (4 * H ^ 2) a' r' :=
    fun h => ⟨h.1, atoms_mono hHN h.2⟩
  have hlen : ∀ {w}, w ∈ T → (TreeFit.cols S w).length ≤ 4 * H ^ 2 := fun hw =>
    TreeFit.cols_length S hw
  refine ⟨{
    col := TreeFit.cols S
    Rst := {w | TreeFit.Reset S w}
    c := fun w => cf a r f w (TreeFit.cols S w)
    top_not := fun h => h
    packing := fun F hF => ?_
    inherit := fun hw hn => TreeFit.cols_inherit S hw hn
    origin := fun hw φ hφ => (TreeFit.cols_origin S hw φ hφ).imp_right hborn
    origin_top := fun hw φ hφ => ?_
    count := hlen
    bdd := hval
    proj := fun hw v hv => fit_moment (hf2 hw) (hval hw) hv
    small := fun hw => TreeFit.cols_good S hw
    two := fun hw => fit_phys_le (hf2 hw) (hval hw)
    coeff := fun hw => fit_cf_le (hf2 hw) _
    sup := fun hw y => (fit_sup (hf2 hw) (hval hw) y).trans (by exact_mod_cast hlen hw) }⟩
  · have h1 := TreeFit.reset_packing S F hF
    have h2 : (2 : ℝ) ≤ S.κ * S.M := S.hM
    have h3 : 1 / (S.κ * S.M - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc ∑ w ∈ F, cr r w = r * ∑ w ∈ F, (1 / 2 : ℝ) ^ w.length := by
          rw [Finset.mul_sum]
          rfl
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (h1.trans h3) hr.le
      _ = r := mul_one r
  · have h1 : φ ∈ Born g H (ca a r []) (cr r []) := TreeFit.cols_origin_nil S hw φ hφ
    have e1 : ca a r [] = a := rfl
    have e2 : cr r [] = r := by
      unfold cr
      rw [List.length_nil, pow_zero, mul_one]
    rw [e1, e2] at h1
    exact hborn h1

end

end TrilinearHilbert.Manuscript.LocalFit
