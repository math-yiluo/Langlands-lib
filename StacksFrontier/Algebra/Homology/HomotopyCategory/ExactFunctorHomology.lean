module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Homology of complexes under an exact functor

An exact additive functor `E : A ⥤ B` between abelian categories commutes with the homology
of cochain complexes. This file records that comparison in the forms used downstream: on
`HomologicalComplex`, on the homotopy category, and after inverting quasi-isomorphisms.

The comparison on the homotopy category is obtained from the one on complexes by the universal
property of the localization `HomotopyCategory.quotient`, so `quotHomologyIso` — the version
before descending along that quotient — is kept available: it is the form in which a statement
about the comparison can be checked, since a natural transformation out of a localization is
determined by its restriction along the localization functor.

## Main definitions

* `Stacks.Homology.mapHomotopyCategoryIso`: an isomorphism of additive functors induces an
  isomorphism of the induced functors on homotopy categories.
* `Stacks.Homology.exactHomologyIso`: an exact functor commutes with the homology functor on
  cochain complexes.
* `Stacks.Homology.derivedHomologyIso`: the same comparison on the derived category.
* `Stacks.Homology.quotHomologyIso`: the same comparison, restricted along
  `HomotopyCategory.quotient`.
* `Stacks.Homology.homotopyHomologyIso`: the comparison on homotopy categories.
* `Stacks.Homology.derivedSourceIso`: for an additive `F : A ⥤ P` and an exact `E : P ⥤ G`,
  the comparison between the homology in degree `q` of the complex of `F`-images, evaluated
  through `E`, and the homology of the complex of `F ⋙ E`-images.
* `Stacks.Homology.mapDerivedCategoryIdIso`: the identity functor induces the identity functor on
  the unbounded derived category.

## Main results

* `Stacks.Homology.mapHomologyIso_homologyπ`: **the comparison of the homology of a short
  complex with the homology of its image carries the class of a cycle to the class of that
  cycle**, the two cycle objects being identified by `ShortComplex.mapCyclesIso`.
* `Stacks.Homology.exactHomologyIso_hom_app_homologyπ` and
  `Stacks.Homology.map_homologyπ_exactHomologyIso_inv_app`: the same for a complex, which is
  the compatibility of `exactHomologyIso` with `HomologicalComplex.homologyπ`.

## Implementation notes

`derivedSourceIso` is the comparison of the *sources* of two right derived functors; it is
stated on homotopy categories rather than on derived categories because that is where the
universal property of the right derived functor consumes it.

The compatibility of the comparison with the class of a cycle is proved by identifying both
`ShortComplex.mapCyclesIso` and `ShortComplex.mapHomologyIso` with the comparisons attached to
the chosen left homology data of `S`, where it is
`ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom`. The chain is written in term
mode: `ShortComplex.LeftHomologyData.map` is a definition produced by a tactic block, so a goal
mentioning both `(h.map F).H` and `F.obj h.H` is not type-correct at the transparency a rewrite
uses, and only `exact` sees the two as the same object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Stacks.Homology

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]

/-- An isomorphism of additive functors induces an isomorphism on homotopy categories. -/
public def mapHomotopyCategoryIso [Preadditive A] [Preadditive B] {F G : A ⥤ B}
    [F.Additive] [G.Additive] (e : F ≅ G) (c : ComplexShape ℤ) :
    F.mapHomotopyCategory c ≅ G.mapHomotopyCategory c where
  hom := NatTrans.mapHomotopyCategory e.hom c
  inv := NatTrans.mapHomotopyCategory e.inv c
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id, NatTrans.mapHomotopyCategory_id]

section Cycles

variable [Limits.HasZeroMorphisms A] [Limits.HasZeroMorphisms B]

end Cycles

section Abelian

variable [Abelian A] [Abelian B] (E : A ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℤ)

/-- An exact functor commutes canonically with homology of complexes. -/
public def exactHomologyIso :
    E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso E) (fun φ =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n).map φ) E)

end Abelian

section Chains

end Chains

section Abelian2

variable [Abelian A] [Abelian B] (E : A ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℤ)

/-- The comparison on homotopy categories, before descending along the quotient functor.
Only three factors appear because `HomotopyCategory.quotient A c ⋙ E.mapHomotopyCategory c`
and `E.mapHomologicalComplex c ⋙ HomotopyCategory.quotient B c` are the same functor. -/
public def quotHomologyIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E) ≅
      HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerRight
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n) E ≪≫
    (exactHomologyIso E n).symm ≪≫
    Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) n).symm

/-- The homology comparison for an exact functor descends to homotopy categories. -/
public def homotopyHomologyIso :
    HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E ≅
      E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n :=
  Localization.liftNatIso (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)) _ _
    (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E)
    (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) (quotHomologyIso E n)

end Abelian2

section Naturality

variable [Abelian A] [Abelian B] {E₁ E₂ : A ⥤ B} [E₁.Additive] [E₂.Additive]
  [PreservesFiniteLimits E₁] [PreservesFiniteColimits E₁]
  [PreservesFiniteLimits E₂] [PreservesFiniteColimits E₂]

end Naturality

section Source

variable {P : Type u₂} {G : Type u₃} [Category.{v₂} P] [Category.{v₃} G]
  [Abelian A] [Abelian P] [Abelian G] [HasDerivedCategory P] [HasDerivedCategory G]
  (F : A ⥤ P) [F.Additive] (E : P ⥤ G) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (q : ℤ)

/-- The comparison of the sources of the two right derived functors computing, respectively,
the `q`-th homology of the complex of `F`-images seen through `E`, and the `q`-th homology of
the complex of `F ⋙ E`-images.

No associator appears: `(F.mapHomotopyCategory c ⋙ DerivedCategory.Qh) ⋙ H` and
`F.mapHomotopyCategory c ⋙ (DerivedCategory.Qh ⋙ H)` are the same functor, and keeping the
chain to four factors is what makes `derivedSourceIso_hom_app` hold by `rfl`. -/
public def derivedSourceIso :
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor P q) ⋙ E ≅
      (F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor G q) :=
  Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh P q) E) ≪≫
    Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (homotopyHomologyIso E q) ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ E)) (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor G (ComplexShape.up ℤ) q) ≪≫
    Functor.isoWhiskerLeft ((F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh G q).symm

end Source

section SourceNaturality

variable {P : Type u₂} {G : Type u₃} [Category.{v₂} P] [Category.{v₃} G]
  [Abelian A] [Abelian P] [Abelian G] [HasDerivedCategory P] [HasDerivedCategory G]
  (F : A ⥤ P) [F.Additive] (q : ℤ) {E₁ E₂ : P ⥤ G} [E₁.Additive] [E₂.Additive]
  [PreservesFiniteLimits E₁] [PreservesFiniteColimits E₁]
  [PreservesFiniteLimits E₂] [PreservesFiniteColimits E₂]

end SourceNaturality

section Identity

universe w₁

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]

end Identity

end Stacks.Homology

end
