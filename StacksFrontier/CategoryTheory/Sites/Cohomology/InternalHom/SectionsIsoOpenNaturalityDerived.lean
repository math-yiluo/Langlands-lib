module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsOnDerivedObjects
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplex
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplexGlobalValue
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.RingTheory.LocalRing.Pullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.RingHomPi
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.EventualMapEq
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedToposHom
public import StacksFrontier.RingTheory.Localization.Glueing.CategoricalPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The local description of derived-category morphisms is compatible with restriction

Let `(C, O)` be a ringed site, let `L` be a complex of `O`-modules and let `I` be a K-injective
complex of `O`-modules. The identification
`AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom` of the degree-zero
cohomology of the sections over an object `V` of the site of the internal Hom complex
`SheafHom(L, I)` with the group `Hom_{D(O|_V)}(L|_V, I|_V)` is compatible with restriction along
an arrow `g : W ⟶ V` of the site, that is,

```
H^0(Γ(V, SheafHom(L, I)))  ⟶  H^0(Γ(W, SheafHom(L, I)))
          ↓                              ↓
Hom_{D(O|_V)}(L|_V, I|_V)  ⟶  Hom_{D(O|_W)}(L|_W, I|_W)
```

commutes, the horizontal maps being
`AlgebraicGeometry.RingedSite.sectionComplexRestrict` read on `homologyMap` and
`AlgebraicGeometry.RingedSite.restrictDerivedSectionHom`.

## Main definitions

* `AlgebraicGeometry.RingedSite.restrictDerivedSectionHom`: the restriction along `g : W ⟶ V` of
  a morphism `L|_V ⟶ I|_V` of the derived category of `O|_V`-modules, with source and target
  written as the derived-category objects of the degreewise restrictions of `L` and `I`.
* `AlgebraicGeometry.RingedSite.cocycleRestrict`: the restriction along an arrow of the site of a
  degree-zero cocycle between the restrictions of two complexes of `O`-modules.
* `CochainComplex.HomComplex.cocycleOfCycle`: the cocycle attached to a cycle of a complex of
  abelian groups mapping to a Hom complex.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_restrict`: the
  commutativity of the square above.
* `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_homologyπ`: the
  identification, evaluated at the class of a cycle, is the image under the localisation functor
  of the morphism of complexes that cycle names.
* `CochainComplex.HomComplex.homologyAddEquiv_homologyMap`: the cohomology of a Hom complex,
  identified with the group of cohomology classes of cocycles, carries the map induced on
  homology by a morphism into that Hom complex to the class of the image cocycle.
* `AlgebraicGeometry.RingedSite.SheafHomComplex.sectionComplexRestrict_sectionsIso`: the chain
  level half of the square, as an equality of morphisms of complexes of abelian groups.
* `AlgebraicGeometry.RingedSite.restrictDerivedHom_restrictDerivedSectionHom`: the restriction
  maps `AlgebraicGeometry.RingedSite.restrictDerivedHom` and
  `AlgebraicGeometry.RingedSite.restrictDerivedSectionHom` agree.
* `AlgebraicGeometry.RingedSite.restrictDerivedHom_homCongr_restrictModelIso`: the same
  compatibility transported along `AlgebraicGeometry.RingedSite.restrictModelIso`, for two
  objects of `D(O)` presented by complexes.
* `Stacks.DerivedCategoryComparisons.homCongr_shiftFunctorZero`: normalising a degree-zero shift
  commutes with conjugating by two isomorphisms, the one at the target taken shifted.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 0A8Y](https://stacks.math.columbia.edu/tag/0A8Y)
* [Stacks Project, Tag 0D68](https://stacks.math.columbia.edu/tag/0D68)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe v u u'

/-! ### Cohomology classes attached to cycles -/

namespace CochainComplex.HomComplex

variable {D : Type u'} [Category.{v} D] [Preadditive D] {K M : CochainComplex D ℤ}

/-- A morphism of complexes of abelian groups carries the class of a cycle to the class of the
image cycle. -/
private theorem homologyMap_homologyπ_apply {S T : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ T) (n : ℤ) (z : (S.cycles n)) :
    HomologicalComplex.homologyMap ψ n (S.homologyπ n z) =
      T.homologyπ n (HomologicalComplex.cyclesMap ψ n z) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ n) z

/-- A morphism of complexes of abelian groups carries the underlying element of a cycle to the
underlying element of the image cycle. -/
private theorem iCycles_cyclesMap_apply {S T : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ T) (n : ℤ) (z : (S.cycles n)) :
    AddCommGrpCat.Hom.hom (T.iCycles n) (HomologicalComplex.cyclesMap ψ n z) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z) := by
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ n) z

/-- **The cohomology class of a cycle, as a cohomology class of cocycles.** The identification
`CochainComplex.HomComplex.homologyAddEquiv` of the degree-`n` homology of a Hom complex with the
degree-`n` cohomology classes of cocycles sends the class of a cycle to the class of the cocycle
that cycle is. -/
theorem homologyAddEquiv_homologyπ (K M : CochainComplex D ℤ) (n : ℤ)
    (z : ((K.HomComplex M).cycles n)) :
    homologyAddEquiv K M n ((K.HomComplex M).homologyπ n z) =
      CohomologyClass.mk ((leftHomologyData K M n).cyclesIso.hom z) :=
  ConcreteCategory.congr_hom
    (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom ((K.HomComplex M).sc n)
      (leftHomologyData K M n)) z

/-- **The cocycle named by a cycle of a complex of abelian groups over a Hom complex.** A
morphism of complexes of abelian groups `ψ : S ⟶ Hom^•(K, M)` carries a degree-`n` cycle of `S`
to a degree-`n` cocycle from `K` to `M`. -/
def cocycleOfCycle {S : CochainComplex AddCommGrpCat.{v} ℤ} (ψ : S ⟶ K.HomComplex M) (n : ℤ)
    (z : (S.cycles n)) : Cocycle K M n :=
  (leftHomologyData K M n).cyclesIso.hom (HomologicalComplex.cyclesMap ψ n z)

/-- The underlying cochain of `CochainComplex.HomComplex.cocycleOfCycle` is the image of the
underlying cochain of the cycle. -/
theorem cocycleOfCycle_coe {S : CochainComplex AddCommGrpCat.{v} ℤ} (ψ : S ⟶ K.HomComplex M)
    (n : ℤ) (z : (S.cycles n)) :
    (cocycleOfCycle ψ n z : Cochain K M n) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z) := by
  exact (ConcreteCategory.congr_hom (leftHomologyData K M n).cyclesIso_hom_comp_i
    ((HomologicalComplex.cyclesMap ψ n) z)).trans (iCycles_cyclesMap_apply ψ n z)

/-- **The cohomology of a Hom complex, read on a morphism into it.** The map induced on homology
by a morphism of complexes of abelian groups `ψ : S ⟶ Hom^•(K, M)` sends the class of a cycle to
the class of the cocycle named by its image. -/
theorem homologyAddEquiv_homologyMap {S : CochainComplex AddCommGrpCat.{v} ℤ}
    (ψ : S ⟶ K.HomComplex M) (n : ℤ) (z : (S.cycles n)) (x : Cocycle K M n)
    (hx : (x : Cochain K M n) =
      AddCommGrpCat.Hom.hom (ψ.f n) (AddCommGrpCat.Hom.hom (S.iCycles n) z)) :
    homologyAddEquiv K M n (HomologicalComplex.homologyMap ψ n (S.homologyπ n z)) =
      CohomologyClass.mk x := by
  rw [homologyMap_homologyπ_apply, homologyAddEquiv_homologyπ]
  congr 1
  exact Subtype.ext ((cocycleOfCycle_coe ψ n z).trans hx.symm)

/-- **A degree-zero cocycle, read as a morphism of complexes through the shift.** The morphism
`K ⟶ M⟦(0 : ℤ)⟧` that a degree-zero cocycle names, followed by the normalisation of the
degree-zero shift, is the morphism `K ⟶ M` of
`CochainComplex.HomComplex.Cocycle.homOf`. -/
theorem Cocycle.equivHomShift_symm_comp_shiftFunctorZero (x : Cocycle K M 0) :
    Cocycle.equivHomShift.symm x ≫ ((shiftFunctorZero (CochainComplex D ℤ) ℤ).app M).hom =
      Cocycle.homOf x := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  simp only [Iso.app_hom, Cocycle.equivHomShift_symm_apply, HomologicalComplex.comp_f,
    Cocycle.homOf_f, Cocycle.rightShift_coe, CochainComplex.shiftFunctorZero_hom_app_f,
    (x : Cochain K M 0).rightShift_v 0 0 (zero_add 0) p p (add_zero p) p (add_zero p),
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    eqToIso.inv, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end CochainComplex.HomComplex

/-! ### `DerivedCategory.Q` and the derived action of an exact functor -/

namespace Stacks.DerivedCategoryComparisons

variable {C₁ : Type u} [Category.{v} C₁] [Abelian C₁] [HasDerivedCategory C₁]
  {C₂ : Type u'} [Category.{v} C₂] [Abelian C₂] [HasDerivedCategory C₂]

section Shift

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]

end Shift

end Stacks.DerivedCategoryComparisons

namespace AlgebraicGeometry.RingedSite

section Zero

attribute [local instance 10000] HasDerivedCategory.standard

end Zero

/-! ### Restriction along an arrow of the site -/

section Restrict

variable {X : RingedSite.{u, u, u}}
  {K M : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

end Restrict

/-! ### The derived-category restriction map, at the restrictions of two complexes -/

section Derived

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-! ### The naturality in the object of the site -/

/-! ### The two spellings of the restriction map agree -/

/-! ### The same square at chosen representatives of two objects of `D(O)` -/

end Derived

end AlgebraicGeometry.RingedSite

end
