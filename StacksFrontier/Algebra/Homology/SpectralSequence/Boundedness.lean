module

public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Order.Int.LeastGreatest
public import StacksCore.CategoryTheory.Abelian.Subobject
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Regular, coregular and bounded spectral sequences

Stacks, Homological Algebra, Section 12.24: regular, coregular and bounded spectral sequences
(0BDU) and the relations between these conditions (0BDV), for Mathlib's
`CohomologicalSpectralSequence` and the towers `Z_r`, `B_r` of
`StacksCore.Algebra.Homology.SpectralSequence.Tower`.

Also recorded here are two consequences of a vanishing term: it stays zero on every later page
(`CategoryTheory.SpectralSequence.isZero_page_of_le`), and a spectral sequence with only finitely
many nonzero terms in each total degree on some page has an infinity page at every bidegree
(`CategoryTheory.SpectralSequence.hasPageInfinityAt_of_finite_page`).
-/

@[expose] public section

section

/-
## Stacks Tag 0BDU — Boundedness conditions on spectral sequences

Let `A` be an abelian category and `(E_r, d_r)_{r ≥ r₀}` a cohomological spectral
sequence of bigraded objects with `d_r` of bidegree `(r, -r + 1) = (r, 1 - r)`.
We define when such a spectral sequence is regular, coregular, bounded, bounded
below, and bounded above.
-/

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Abelian C] {r₀ : ℤ}

end

section

/-!
## Stacks Tag 0BDV

For a spectral sequence `(E_r, d_r)_{r ≥ r₀}` with its towers of cycles `Z_r^{p,q}` and
boundaries `B_r^{p,q}` inside `E_{r₀}^{p,q}` (Stacks 011N, `SpectralSequence.Z` and
`SpectralSequence.B`):

1. the spectral sequence is regular iff for all `p, q` there is an `r = r(p,q)`
   with `Z_r^{p,q} = Z_{r+1}^{p,q} = …`;
2. it is coregular iff for all `p, q` there is an `r = r(p,q)` with
   `B_r^{p,q} = B_{r+1}^{p,q} = …`;
3. it is bounded iff it is both bounded below and bounded above;
4. if it is bounded below, then it is regular;
5. if it is bounded above, then it is coregular.

The first two rest on `Z_add_one_eq_iff` and `B_add_one_eq_iff`, valid for any spectral sequence:
`Z_{r+1} = Z_r` exactly when the differential of `E_r` out of the position vanishes, and
`B_{r+1} = B_r` exactly when the differential into it does.
-/

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : ι)

end CategoryTheory.SpectralSequence

namespace CohomologicalSpectralSequence

open SpectralSequence

variable {C : Type*} [Category C] [Abelian C] {r₀ : ℤ} (E : CohomologicalSpectralSequence C r₀)

end CohomologicalSpectralSequence

/-- A zero term stays zero on all later pages of a spectral sequence. -/
public lemma CategoryTheory.SpectralSequence.isZero_page_of_le
    {A : Type*} [Category* A] [Abelian A]
    {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence A c r₀) {r : ℤ} (hr : r₀ ≤ r) (i : ι)
    (h : IsZero ((E.page r hr).X i)) :
    ∀ r' : ℤ, r ≤ r' → ∀ hr' : r₀ ≤ r', IsZero ((E.page r' hr').X i) := by
  intro r' hle
  induction r', hle using Int.leInduction with
  | base => exact fun _ => h
  | succ m hm ih =>
    have hm0 : r₀ ≤ m := hr.trans hm
    exact fun _ => IsZero.of_iso
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih hm0))
      (E.iso m (m + 1) i rfl hm0).symm

end
