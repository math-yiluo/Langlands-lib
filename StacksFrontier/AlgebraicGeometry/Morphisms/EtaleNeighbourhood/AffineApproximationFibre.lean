module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
public import StacksFrontier.AlgebraicGeometry.Perfect.Limits
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen
public import StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
public import
  StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricComponentCountConstructible
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.ComponentCount
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Noetherian approximation of an affine morphism with geometrically good fibres

A morphism of affine schemes of finite presentation all of whose fibres are geometrically
irreducible, respectively geometrically connected, respectively geometrically reduced, is the base
change of such a morphism between affine schemes over a base of finite type over `Spec ℤ`.

## Main results

* `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyIrreducible`: the affine
  finite-type model can be chosen with geometrically irreducible fibres.
* `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyConnected`: the affine finite-type
  model can be chosen with geometrically connected fibres.
* `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyReduced`: the affine finite-type
  model can be chosen with geometrically reduced fibres.

## Implementation notes

The approximation diagram is `AlgebraicGeometry.FiniteTypeAffineModel` and the limit argument is
`AlgebraicGeometry.exists_finiteTypeAffineModel_fiberwise`: what has to be supplied for a
fibrewise condition is its compatibility with base change and the local constructibility of its
locus. In the irreducible case these are Tag 0555 and Tag 055B, the latter through the
identification of the locus of geometrically irreducible fibres with the level set at `1` of the
number of geometrically irreducible components of the fibres; in the connected case they are
Tag 055F and Tag 055I, through the analogous identification for the number of geometric
connected components.

Tag 055B is used in the form carrying the conclusions of Tags 0554 and 0559 as hypotheses, with
those two supplied here, rather than in its assembled form, so that this file does not depend on
the whole chain of consequences drawn from them.

In the reduced case the two ingredients are Tag 0576 and Tag 0579; the latter is available in its
affine Noetherian case, which is exactly the case the limit argument asks for, as
`AlgebraicGeometry.isLocallyConstructible_geometricallyReduced_fiber_of_isAffine`.

## References

* [Stacks Project, Tag 05FG](https://stacks.math.columbia.edu/tag/05FG)
* [Stacks Project, Tag 05FH](https://stacks.math.columbia.edu/tag/05FH)
* [Stacks Project, Tag 05FI](https://stacks.math.columbia.edu/tag/05FI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- A fibre is geometrically irreducible exactly when its number of geometrically irreducible
components is one: both say that the base change of the fibre to a separable closure of the
residue field is irreducible. -/
private theorem geometricallyIrreducible_fiber_iff_componentCount_eq_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    GeometricallyIrreducible (f.fiberToSpecResidueField y) ↔
      geometricIrreducibleComponentCount f y = 1 := by
  let k := Y.residueField y
  let ksep := SeparableClosure k
  let g := f.fiberToSpecResidueField y
  let Z := pullback g (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))
  have hgeom : GeometricallyIrreducible g ↔ IrreducibleSpace ↥Z := by
    simpa [Z] using
      (geometricallyIrreducible_tfae_of_isSepClosure k (f.fiber y) g ksep).out 1 3
  have hcount : geometricIrreducibleComponentCount f y = 1 ↔ IrreducibleSpace ↥Z := by
    rw [← encard_irreducibleComponents_geometricFiber f y ksep]
    change (irreducibleComponents Z).encard = 1 ↔ IrreducibleSpace ↥Z
    rw [Set.encard_eq_one]
    constructor
    · rintro ⟨C, hC⟩
      have hCmem : C ∈ irreducibleComponents Z := by simp [hC]
      obtain rfl : C = Set.univ := by simpa [hC] using sUnion_irreducibleComponents (X := Z)
      exact (irreducibleSpace_def Z).2 hCmem.1
    · exact fun _ => ⟨_, irreducibleComponents_eq_singleton⟩
  exact hgeom.trans hcount.symm

/-- The locus of geometrically irreducible fibres is the level set at `1` of the number of
geometrically irreducible components of the fibres, hence locally constructible by Tag 055B. -/
theorem isLocallyConstructible_geometricallyIrreducible_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : FinitePresentation f) :
    IsLocallyConstructible
      {y : Y | GeometricallyIrreducible (f.fiberToSpecResidueField y)} := by
  simp_rw [geometricallyIrreducible_fiber_iff_componentCount_eq_one]
  exact isLocallyConstructible_geometricIrreducibleComponentCount_fiber
    irreducibleComponentsLowerBoundAfterShrinking geometricallyIrreducibleAfterShrinking f hf 1

end AlgebraicGeometry
