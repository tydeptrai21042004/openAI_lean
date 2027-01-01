/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Classical.MaximalTheorems
import TrilinearHilbert.InverseTheorem.Nilmanifold
import TrilinearHilbert.Section10.Parameters

/-!
# Theorem 1.1: the `L³` bound for the trilinear Hilbert transform

* `TrilinearHilbertBound` (`Statement/Theorem1_1.lean`) — the statement of Theorem 1.1: the estimate for Schwartz functions, and the unique bounded extension.
* **`main_theorem`** — Theorem 1.1.  It has no hypothesis.

The paper cites Theorem 4.7, the inverse theorem of Leng, Sah and Sawhney for the Gowers norm `U³`, without proof.  It is proved here in `InverseTheorem/`:

* `InverseU3.lengSahSawhneyNilmanifold` — in the words of the paper, with a filtered nilmanifold and a polynomial sequence;
* `InverseU3.lengSahSawhney` — in Malcev coordinates; the proof of Theorem 1.1 uses this form.

* `main_theorem_of_inverse` — Theorem 1.1 from Theorem 4.7, which shows where the inverse theorem enters.
-/

namespace TrilinearHilbert.Manuscript

/-- Theorem 1.1 from Theorem 4.7 (Leng–Sah–Sawhney) in Malcev coordinates. -/
theorem main_theorem_of_inverse (hLSS : LengSahSawhney) : TrilinearHilbertBound :=
  Sec10.theorem_1_1_classical hLSS Classic.scalar_input Classic.rdf_input

/-- **Theorem 1.1**: the trilinear Hilbert transform is bounded from `L³ × L³ × L³` to `L¹`. -/
theorem main_theorem : TrilinearHilbertBound :=
  main_theorem_of_inverse InverseU3.lengSahSawhney

end TrilinearHilbert.Manuscript
