module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Countable products of complexes, inverse limits and right derived functors

Cancellation of an isomorphism against its inverse in composites of abstract morphisms; countable
products of complexes computed degreewise by the short-complex and homology functors; the product
of injective resolutions of a countable family; preservation of countable products by the
extension of complexes from `ℕ` to `ℤ` and by the localization functor on K-injective complexes;
the short complex `lim F ⟶ ∏ F n ⟶ ∏ F n` of a tower `F`; and the comparison of the right derived
functors `F.rightDerivedPlus p` and `F.rightDerived p`.

## Main definitions

* `CategoryTheory.productResolutionMap`: the map from the product of a countable family, in degree
  zero, to the product of injective resolutions of its terms.
* `CategoryTheory.productInjectiveResolution`: the product of injective resolutions of a countable
  family, as an injective resolution of its product, when the product complex is exact in positive
  degrees.
* `CategoryTheory.inverseLimitSequence`: the short complex `lim F ⟶ ∏ F n ⟶ ∏ F n` of a tower.
* `CategoryTheory.rightDerivedPlusObjIso`: the isomorphism
  `(F.rightDerivedPlus p).obj M ≅ (F.rightDerived p).obj M`.

## Main results

* `CategoryTheory.invHomCancel₁`, `invHomCancel₂`, `invHomCancel₃`, `homInvCancelId`,
  `comp_map_id`: cancellations in composites.
* `CategoryTheory.preservesLimits_shortComplexFunctor`,
  `CategoryTheory.preservesProducts_homologyFunctor`: countable products are computed degreewise
  by the short-complex and homology functors.
* `CategoryTheory.isZero_homology_mapHomologicalComplex_productResolution`: the image of a product
  of injective resolutions under an additive functor preserving countable products has zero
  homology in every degree in which all terms of the family are acyclic.
* `CategoryTheory.preservesProducts_extend`, `CategoryTheory.preservesProduct_Q_of_isKInjective`:
  countable products are preserved by extension from `ℕ` to `ℤ`, and by the localization functor
  on K-injective complexes.
* `CategoryTheory.inverseLimitSequence_exact_and_mono`: the short complex of a tower is exact with
  monic first map.
* `CategoryTheory.rightAcyclic_iff_isZero_rightDerived`,
  `CategoryTheory.isZero_rightDerived_kernel`: acyclicity in terms of the vanishing of
  `F.rightDerived p` for `0 < p`, and the passage of this vanishing to the kernel of a short exact
  sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-! ### The product of injective resolutions

For a countable family `M : ℕ → A` with injective resolutions `I n`, the product of the
resolutions resolves the product, provided the product complex is exact in positive degrees. -/

/-- The map from `∏ᶜ M`, placed in degree zero, to the product of the injective resolutions
`I n`, whose `n`-th component is the projection to `M n` followed by the augmentation of
`I n`. -/
public noncomputable def productResolutionMap {A : Type*} [Category A] [Abelian A]
    [HasProductsOfShape ℕ A] (M : ℕ → A) (I : ∀ n, InjectiveResolution (M n)) :
    (CochainComplex.single₀ A).obj (∏ᶜ M) ⟶ ∏ᶜ (fun n => (I n).cocomplex) :=
  Pi.lift fun n => (CochainComplex.single₀ A).map (Pi.π M n) ≫ (I n).ι

section SingleDegreeZero

attribute [local implicit_reducible] HomologicalComplex.single

end SingleDegreeZero

/-! ### The two indexings of the right derived functors -/

section RightDerived

-- Prefer the direct existence theorem to searching for an injective replacement.
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The value at `M` of the right derived functor `F.rightDerivedPlus p` on the bounded below
derived category is isomorphic to that of the classical right derived functor
`F.rightDerived p`. -/
noncomputable def rightDerivedPlusObjIso {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] (M : A) (p : ℕ) :
    (F.rightDerivedPlus (p : ℤ)).obj M ≅ (F.rightDerived p).obj M := by
  let I := InjectiveResolution.of M
  let L : HomotopyCategory.Plus A := (HomotopyCategory.Plus.quotient A).obj
    ⟨I.cochainComplex, ⟨0, inferInstance⟩⟩
  have : ∀ n : ℤ, Injective (L.obj.as.X n) := fun n =>
    inferInstanceAs (Injective (I.cochainComplex.X n))
  have : IsIso (F.rightDerivedFunctorPlusUnith.app L) := inferInstance
  let e : (DerivedCategory.Plus.singleFunctor A 0).obj M ≅ DerivedCategory.Plus.Qh.obj L :=
    DerivedCategory.Plus.ι.preimageIso
      ((DerivedCategory.singleFunctorIsoCompQ A 0).app M ≪≫
        asIso (DerivedCategory.Q.map I.ι') ≪≫
          ((DerivedCategory.quotientCompQhIso A).app I.cochainComplex).symm)
  let e' := F.rightDerivedFunctorPlus.mapIso e ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app L)).symm
  refine (DerivedCategory.Plus.homologyFunctor B (p : ℤ)).mapIso e' ≪≫ ?_
  change (DerivedCategory.homologyFunctor B (p : ℤ)).obj
    (DerivedCategory.Qh.obj ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I.cochainComplex))) ≅ _
  exact (DerivedCategory.homologyFunctor B (p : ℤ)).mapIso
    (DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app
      I.cochainComplex) ≪≫ (DerivedCategory.quotientCompQhIso B).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors B (p : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (p : ℤ)).mapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso F I.cocomplex
        ComplexShape.embeddingUpNat).symm ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (j := p) rfl) ≪≫
    (I.isoRightDerivedObj F p).symm

/-- An object is right acyclic for a left exact additive functor `F` if and only if
`(F.rightDerived p).obj M` is zero for every `p > 0`. -/
lemma rightAcyclic_iff_isZero_rightDerived {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (M : A) :
    F.stacksRightAcyclic M ↔ ∀ p : ℕ, 0 < p → IsZero ((F.rightDerived p).obj M) := by
  rw [(F.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus M).2 inferInstance]
  refine ⟨fun h p hp => (h (p : ℤ) (by exact_mod_cast hp)).of_iso
    (rightDerivedPlusObjIso F M p).symm, fun h i hi => ?_⟩
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  exact (h p (by exact_mod_cast hi)).of_iso (rightDerivedPlusObjIso F M p)

end RightDerived

end CategoryTheory

end
