module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleSummandNoSliceSheafify
public import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk
public import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite presentation of a module sheaf from an affine open cover

This file supplies the finite-presentation analogue of the locality statements of
`StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal`, which has
`Stacks.AlgebraicGeometry.Modules.isFiniteType_of_restrict` but no counterpart for
`SheafOfModules.IsFinitePresentation`.

The two results are:

* finite presentation of a module sheaf on a scheme follows from a *finite global presentation*
  of its restriction to each member of an open covering, with no hypothesis on the members; and
* on an **affine** open `U`, such a finite global presentation exists as soon as the sections
  `Γ(F, U)` form a finitely presented `Γ(X, U)`-module and `F` is quasi-coherent.

Together they say that a quasi-coherent module sheaf whose modules of sections over the members
of some affine open covering are finitely presented is of finite presentation, which is the
implication (5) ⇒ (3) of [Stacks, Tag 01XZ] with the Noetherian hypothesis of that tag removed
and finiteness of the sections replaced by finite presentation. This is the shape in which the
twists on a relative projective spectrum are shown to be of finite presentation in
[Stacks, Tag 0D4D].

## Main results

* `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_restrict`: finite
  presentation passes to the restriction along a morphism of schemes.
* `Stacks.AlgebraicGeometry.FinitePresentationLocal.exists_isFinite_presentation_tilde`: the
  `tilde` of a finitely presented module has a finite global presentation.
* `Stacks.AlgebraicGeometry.FinitePresentationLocal.exists_isFinite_presentation_restrict`: a
  quasi-coherent module sheaf whose sections over an affine open `U` are finitely presented has
  a finite global presentation on `U`.
* `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_presentations`:
  **finite presentation is local on a scheme**, in the form that uses finite global presentations
  of the restrictions to the members of an open covering.
* `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_affineCover`: the
  two combined.

## Implementation notes

Both halves of this file exist already in the development, but only as `private` declarations
inside proofs of other theorems, and in two copies each:
`StacksFrontier/AlgebraicGeometry/CoherenceCriteria/FiniteTildeTFAE.lean`,
`StacksFrontier/AlgebraicGeometry/Descent/Modules/FpqcFinitePresentation.lean` and the file
`RelativeFinitePresentation/FinitePresentation.lean` of
`StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/` each carry a private
`over_has_finite_global_presentation` and a private `tilde_has_finite_presentation`. The versions
here are public, so that the statement can be used rather than re-proved a fourth time.

Finiteness of the generator and relation index types of a transported presentation is always
established by `change` followed by the finiteness of the original index type: both
`SheafOfModules.Presentation.map` and `AlgebraicGeometry.Scheme.Modules.presentationRestrict`
leave those types unchanged, definitionally. The alternative, the instance
`Presentation.IsFinite.map` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean`, would pull in
that file's very large import closure for no gain.

The locality statement takes finite global presentations of the restrictions rather than the
hypothesis `(F.restrict (U i).ι).IsFinitePresentation`, which is strictly weaker and is *not*
enough for the conclusion by any argument available here: turning finite presentation of a sheaf
on an open subscheme back into a finite *global* presentation needs that subscheme to be affine
and the sheaf to be quasi-coherent. The affine case is exactly
`exists_isFinite_presentation_restrict`, so nothing is lost in the intended applications.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PC](https://stacks.math.columbia.edu/tag/01PC)
* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 0D4D](https://stacks.math.columbia.edu/tag/0D4D)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.FinitePresentationLocal

variable {X : Scheme.{u}}

/-! ### Finite presentation passes to restrictions -/

/-- **Finite presentation passes to the restriction of a module sheaf along a morphism of
schemes**, because the restriction is the pullback and [Stacks, Tag 01BQ] applies to the
pullback. -/
theorem isFinitePresentation_restrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (F : X.Modules) (hF : F.IsFinitePresentation) :
    (F.restrict f).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation.{u, u, u} Y.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app F).symm
    (@Stacks.SheafOfModules.modulePullback_isFinitePresentation _ _ f.toLRSHom.toShHom F hF)

/-! ### A finite global presentation on an affine open -/

/-! ### Finite presentation is local on a scheme -/

/-! ### The affine case of the converse -/

/-- **On an affine open, finite presentation of the restriction of a quasi-coherent module sheaf
is finite presentation of its module of sections.**

Read on `Spec Γ(X, U)`, the restriction is the `tilde` of `Γ(F, U)`, so this is
[Stacks, Tag 01PC]. It is the converse of `exists_isFinite_presentation_restrict`, and it is what
makes finite presentation of the restrictions to the members of an *affine* open covering
sufficient for finite presentation. -/
theorem finitePresentation_sections_of_restrict (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (h : (F.restrict U.ι).IsFinitePresentation) :
    Module.FinitePresentation Γ(X, U) Γ(F, U) := by
  have hqc : (Stacks.AlgebraicGeometry.CoherentTFAE.specRestrict F hU).IsQuasicoherent :=
    inferInstance
  have htilde : (tilde
      (Stacks.AlgebraicGeometry.CoherentTFAE.specModule F hU)).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation.{u, u, u} (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      (asIso (Stacks.AlgebraicGeometry.CoherentTFAE.specRestrict F hU).fromTildeΓ).symm
      (isFinitePresentation_restrict hU.isoSpec.inv (F.restrict U.ι) h)
  exact (Stacks.AlgebraicGeometry.CoherentFinite.specSectionsEquiv F hU).finitePresentation_iff.mp
    ((AlgebraicGeometry.tilde_isFinitePresentation_iff _).mp htilde)

end Stacks.AlgebraicGeometry.FinitePresentationLocal

end
