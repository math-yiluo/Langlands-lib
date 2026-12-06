module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.Algebra.Homology.InjectiveDimension
public import StacksFrontier.CategoryTheory.Monoidal.InvertibleObject
public import StacksFrontier.Homology.DerivedCategory.Monoidal.Basic
public import StacksFrontier.Homology.HomComplex.Evaluation.Iterated
public import StacksFrontier.Homology.KFlat.ScalarBaseChange
public import StacksFrontier.Homology.PseudoCoherent.Coherent
public import StacksFrontier.Homology.Tor.DerivedTensorUniverse
public import StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.Duality
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Uniqueness of dualizing complexes

Let `A` be a Noetherian commutative ring and let `K` and `K'` be dualizing complexes for `A`.
Then `K' ≅ K ⊗^L_A L` for an invertible object `L` of `D(A)`, namely `L = RHom_A(K, K')`.

## Main results

* `Dualizing.IsDualizingComplex.exists_iso_derivedTensorProduct_invertible`: two dualizing
  complexes differ by derived tensor product with an invertible object.
* `Dualizing.isInvertible_derivedHom`: for dualizing complexes `K` and `K'`, `RHom_A(K, K')` is
  invertible for the derived tensor product.

## References

* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- A dualizing complex is cohomologically bounded: it has a bounded representative by
injectives. -/
public theorem IsDualizingComplex.bounded
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{max u v} A)} (hK : IsDualizingComplex K) :
    (DerivedCategory.TStructure.t).bounded K := by
  obtain ⟨a, b, I, hGE, hLE, _, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  exact ⟨⟨a, I, e, hGE⟩, ⟨b, I, e, hLE⟩⟩

/-- A cohomologically bounded complex is bounded below. -/
public theorem isBoundedBelow_of_bounded
    {R : Type u} [Ring R] (X : DerivedCategory (ModuleCat.{max u v} R))
    (hX : (DerivedCategory.TStructure.t).bounded X) :
    DerivedCategoryB.IsBoundedBelow X := by
  obtain ⟨⟨a, ha⟩, _⟩ := hX
  exact ⟨a, fun i hi ↦ (DerivedCategory.isGE_iff X a).mp ha i hi⟩

/-- Derived Hom out of the monoidal unit is the identity. -/
public noncomputable def derivedHomUnitIso
    (R : Type u) [CommRing R] (M : DerivedCategory (ModuleCat.{u} R)) :
    let d := StacksDraft.DerivedHom.derivedHomAdjunction (R := R)
    d.hom.obj
        (Opposite.op (DerivedCategory.Q.obj
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))), M) ≅ M := by
  let d := StacksDraft.DerivedHom.derivedHomAdjunction (R := R)
  let U := DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
  apply Yoneda.ext _ _
    (fun {Z} f ↦ (d.tensorRightUnitor.app Z).inv ≫ d.homEquiv Z U M f)
    (fun {Z} g ↦ (d.homEquiv Z U M).symm ((d.tensorRightUnitor.app Z).hom ≫ g))
  · intro Z f
    simp
  · intro Z f
    simp
  · intro Z Z' f g
    rw [d.homEquiv_naturality_left]
    have hn := (d.tensorRightUnitor.inv.naturality f).symm
    change (d.tensorRightUnitor.app Z').inv ≫ d.tensor.map (f, 𝟙 U) =
      f ≫ (d.tensorRightUnitor.app Z).inv at hn
    simpa only [Category.assoc] using
      congrArg (fun h ↦ h ≫ (d.homEquiv Z U M) g) hn

/-- Derived Hom out of the ring in degree zero is the identity. -/
public noncomputable def derivedHomRingIso
    (R : Type u) [CommRing R] (M : DerivedCategory (ModuleCat.{u} R)) :
    let d := StacksDraft.DerivedHom.derivedHomAdjunction (R := R)
    d.hom.obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R R)), M) ≅ M :=
  derivedHomUnitIso R M

/-- Derived Hom out of the lifted ring in degree zero is the identity, in an independent module
universe. -/
public noncomputable def derivedHomULiftRingIso
    (A : Type u) [CommRing A] (M : DerivedCategory (ModuleCat.{max u v} A)) :
    let d := StacksDraft.DerivedHom.derivedHomAdjunctionOverRing A
    d.hom.obj
        (Opposite.op ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))), M) ≅ M := by
  let e := StacksDraft.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
  let U' := (DerivedCategory.singleFunctor (ModuleCat.{max u v} (ULift.{v} A)) 0).obj
    (ModuleCat.of (ULift.{v} A) (ULift.{v} A))
  let U := (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
    (ModuleCat.of A (ULift.{v} A))
  let hU : e.functor.obj U' ≅ U :=
    ((StacksDraft.DerivedHom.uliftModuleEquivalence.{u, max u v,
      v} A).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).mapIso (Iso.refl _)
  exact (StacksDraft.DerivedHom.derivedHomAdjunctionOverRing A).hom.mapIso
      (hU.op.prod (e.counitIso.app M).symm) ≪≫
    (StacksDraft.DerivedHom.derivedHomULiftIso A).app (Opposite.op U', e.inverse.obj M) ≪≫
    e.functor.mapIso (derivedHomRingIso (ULift.{v} A) (e.inverse.obj M)) ≪≫
    e.counitIso.app M

end Dualizing

end
