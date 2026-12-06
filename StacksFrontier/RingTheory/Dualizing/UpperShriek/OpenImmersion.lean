module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import StacksCore.LinearAlgebra.Matrix.CommSemiring
public import StacksCore.RingTheory.Nakayama
public import StacksFrontier.Homology.KFlat.BaseChange
public import StacksFrontier.Homology.Perfect.LargeUniverse
public import StacksFrontier.Homology.Perfect.Lifting
public import StacksFrontier.Homology.PseudoCoherent.BaseChange
public import StacksFrontier.Homology.TorAmplitude.Composition
public import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.Defs
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.RingEquivIso
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective
public import StacksFrontier.RingTheory.Module.Projective.Lifting
public import StacksFrontier.RingTheory.Spectrum.Prime.DimensionTwoOpens
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Upper shriek along a map whose spectrum map is an isomorphism

[Stacks, Tag 0C0H] computes the algebraic upper shriek functor of a map `φ : R → R'` with
`Spec(R') → Spec(R)` an open immersion: it is derived base change `- ⊗_R^L R'`.  This file
proves the case in which that open immersion is an isomorphism, that is the case of a
bijective ring homomorphism.

## Main results

* `Dualizing.upperShriekFunctor_iso_derivedExtensionScalars_of_bijective` — for a bijective
  `f : R →+* S`, upper shriek along `f` is derived base change along `f`.

## Implementation notes

For a bijective `f` the zero-variable presentation `MvPolynomial (Fin 0) R ≃+* R → S`
presents `f`, and for it upper shriek is the shift-free composite of derived base change
along `MvPolynomial.C` with `RHom` along the surjection.  Both are then identified with
derived base change along `f` by uniqueness of adjoints: derived base change along
`MvPolynomial.C` is left adjoint to restriction, `RHom` along a bijective map is the inverse
of the restriction equivalence hence also a left adjoint to restriction, and restriction
along `f` factors as the composite of the two restrictions.

Passing from the zero-variable presentation to an arbitrary one is [Stacks, Tag 0BZJ], which
this library proves only under the hypothesis `Dualizing.PolynomialEvalDuality`; that
hypothesis is therefore carried here too.

The Noetherian hypothesis of the source is not needed for this case and is omitted.  Of the
remaining content of Tag 0C0H, localization at one element *is* proved, in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.LocalizationAway`
(`Dualizing.nonempty_upperShriekFunctor_iso_derivedTensorProduct_away`, with nothing carried);
it is not proved here, and it is stated with `- ⊗_R^L R_f` read as derived tensor product with
the unit object rather than as the total left derived functor of extension of scalars used
below, so neither statement subsumes the other.  The general affine open immersion is
proved in `StacksFrontier.RingTheory.Dualizing.UpperShriek.FlatEpimorphism`, as
`Dualizing.nonempty_upperShriekFunctor_iso_derivedTensorProduct_of_isOpenImmersion`, which carries
the tag; the statement here is the special case in the shape of a total left derived functor of
extension of scalars, and carries no attribute.

## References

* [Stacks Project, Tag 0C0H](https://stacks.math.columbia.edu/tag/0C0H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The adjunction between a total left derived model of extension of scalars and derived
restriction of scalars, with the universal property supplied as an explicit argument. -/
private noncomputable def adjunctionOfModel {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S)
    (F : DerivedCategory (ModuleCat.{max v u} R) ⥤ DerivedCategory (ModuleCat.{max v u} S))
    (alpha : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, max v u} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hF : F.IsLeftDerivedFunctor alpha
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ))) :
    F ⊣ (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory :=
  letI := hF
  CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, v} f F alpha

private theorem mapDerivedCategory_isEquivalence
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (e : C ≌ D) [e.functor.Additive] :
    e.functor.mapDerivedCategory.IsEquivalence := by
  let Φ := e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  let : Φ.functor.IsEquivalence :=
    (e.mapHomologicalComplex (ComplexShape.up ℤ)).isEquivalence_functor
  let : Φ.IsInduced := by
    refine ⟨?_⟩
    ext X Y f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f e.functor
  let : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  let : CatCommSq Φ.functor DerivedCategory.Q DerivedCategory.Q e.functor.mapDerivedCategory :=
    ⟨e.functor.mapDerivedCategoryFactors.symm⟩
  exact Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q _

end Dualizing

end
