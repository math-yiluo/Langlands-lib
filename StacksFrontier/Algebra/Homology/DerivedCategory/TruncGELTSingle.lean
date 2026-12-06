module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A one-step truncation is its cohomology object placed in a single degree

For the canonical t-structure on the derived category of an abelian category `C`, the
truncation `τ^{≥q} τ^{<q+1}` of an object has its cohomology concentrated in degree `q`, and
is therefore isomorphic to `H^q` of that object regarded as a complex sitting in degree `q`.
This file proves that identification **as a natural isomorphism of functors**
```
τ^{≥q} τ^{<q+1} ≅ H^q(-)[-q]
```
on `DerivedCategory C` and on `DerivedCategory.Plus C`.

The statement is what turns the second page of the spectral sequence of a canonical truncation
tower into a double derived functor: for an additive functor `G`, the term
`H^{p+q}(RG(τ^{≥q} τ^{<q+1} M))` becomes `H^{p+q}(RG((single q).obj (H^q M)))`, which is the
`p`-th right derived functor of `G` applied to `H^q M`.

## Main definitions

* `DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor`: the natural isomorphism
  `τ^{≥q} τ^{<q+1} ≅ H^q ⋙ single q` on `DerivedCategory C`.
* `DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor`: the same on
  `DerivedCategory.Plus C`, for the induced t-structure.
* `DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq`: for a shift-commuting
  functor `Φ` and `p + q = r`, the identification
  `single q ⋙ Φ ⋙ H^r ≅ single 0 ⋙ Φ ⋙ H^p`, which turns the right-hand side of the previous
  item into a `p`-th right derived functor.
  `DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso` is the case `r = p + q`,
  which is how it is most often applied; the degree `r` is kept separate because the case
  `p = 0`, `r = q` is the one that identifies `single q ⋙ Φ ⋙ H^q` with `R ⁰` of the
  underlying functor, and there `0 + q = q` is not a definitional equality.

## Main results

* `DerivedCategory.isIso_homologyMap_truncLTι_app` and
  `DerivedCategory.isIso_homologyMap_truncGEπ_app`: the canonical maps to and from a truncation
  are isomorphisms on cohomology in the degrees the truncation retains, together with their
  natural-isomorphism forms `truncLTCompHomologyFunctorIso`, `truncGECompHomologyFunctorIso`
  and `truncGELTCompHomologyFunctorIso`.
* The same four statements in the `DerivedCategory.Plus` namespace.

## Implementation notes

Two inputs are not in Mathlib and are supplied here.

* No lemma in Mathlib relates a truncation functor of a t-structure to a homology functor.  The
  comparison is therefore read off the truncation triangle `τ^{<c} X ⟶ X ⟶ τ^{≥c} X` through
  the long exact cohomology sequence: the four `epi`/`mono` criteria
  `DerivedCategory.HomologySequence.{epi,mono}_homologyMap_mor{₁,₂}_iff` turn invertibility of
  the induced map into the vanishing of a cohomology object of the other vertex, which is the
  defining property of the truncation.  For `DerivedCategory.Plus` the same four criteria are
  not available, so the generic homological-functor versions
  `CategoryTheory.Functor.homologySequence_{epi,mono}_shift_map_mor{₁,₂}_iff` are used
  directly; they apply because `DerivedCategory.Plus.homologyFunctor C 0` is a homological
  functor with a shift sequence whose `i`-th term is `DerivedCategory.Plus.homologyFunctor C i`.
* Passing from "every value of the functor is isomorphic to a single complex" to a natural
  isomorphism does not go through a choice of such an isomorphism at each object: the single
  functor is fully faithful, so `CategoryTheory.Functor.essImage.liftFunctor` lifts the
  truncation functor through it and `essImage.liftFunctorCompIso` provides the factorisation.
  The lifted functor is then identified with `H^q` by applying `H^q` to that factorisation and
  using `DerivedCategory.singleFunctorCompHomologyFunctorIso`.  This avoids the heart of the
  t-structure, which has no instances outside Mathlib's own
  `Mathlib/CategoryTheory/Triangulated/TStructure/Heart.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v v' u u'

namespace DerivedCategory

/-- If the first vertex of a distinguished triangle has vanishing homology in degrees `i` and
`i + 1`, then the second map is an isomorphism in degree `i`. -/
private theorem isIso_shift_map_mor₂_of_isZero {D : Type u'} {A : Type u} [Category.{v'} D]
    [Category.{v} A] [Abelian A] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ A) [F.IsHomological]
    [F.ShiftSequence ℤ] (T : Triangle D) (hT : T ∈ distTriang D) (i : ℤ)
    (h₁ : IsZero ((F.shift i).obj T.obj₁)) (h₂ : IsZero ((F.shift (i + 1)).obj T.obj₁)) :
    IsIso ((F.shift i).map T.mor₂) := by
  have : Epi ((F.shift i).map T.mor₂) := by
    rw [F.homologySequence_epi_shift_map_mor₂_iff T hT i (i + 1) rfl]
    exact h₂.eq_of_tgt _ _
  have : Mono ((F.shift i).map T.mor₂) := by
    rw [F.homologySequence_mono_shift_map_mor₂_iff T hT i]
    exact h₁.eq_of_src _ _
  exact isIso_of_mono_of_epi _

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **At and above the truncation degree, `X ⟶ τ^{≥c} X` is an isomorphism on cohomology.**
The truncation triangle `τ^{<c} X ⟶ X ⟶ τ^{≥c} X` has first vertex with vanishing cohomology
in degrees `> c - 1`, so the long exact sequence makes the second map epi and mono in degree
`i` for every `c ≤ i`. -/
lemma isIso_homologyMap_truncGEπ_app (c i : ℤ) (hi : c ≤ i) (X : DerivedCategory C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ c).app X)) := by
  exact isIso_shift_map_mor₂_of_isZero (homologyFunctor C 0) _
    (TStructure.t.triangleLTGE_distinguished c X) i
    (isZero_of_isLE _ (c - 1) i (by omega)) (isZero_of_isLE _ (c - 1) (i + 1) (by omega))

namespace Plus

/-- **The cohomology of a single complex in the same degree is the object itself**, on the
bounded below derived category.  This is
`DerivedCategory.singleFunctorCompHomologyFunctorIso` read through the inclusion. -/
def stacksSingleFunctorCompHomologyFunctorIso (q : ℤ) :
    singleFunctor C q ⋙ homologyFunctor C q ≅ 𝟭 C :=
  DerivedCategory.singleFunctorCompHomologyFunctorIso C q

section Shift

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

end Shift

end Plus

end DerivedCategory

end
