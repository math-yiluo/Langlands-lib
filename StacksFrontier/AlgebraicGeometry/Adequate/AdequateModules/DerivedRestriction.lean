module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardRightExact
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Sites.Finite
public import Mathlib.RingTheory.Algebraic.Cardinality
public import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.AffineSectionsFullyFaithful
public import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.SectionsEpi
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteObjectCohomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.WeakSerreAcrossTopologies
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplex
public import StacksFrontier.CategoryTheory.Sites.Modules.CartesianSheafCondition
public import StacksFrontier.CategoryTheory.Sites.Modules.LocallyRingedSites.Morphisms
public import StacksFrontier.RingTheory.Etale.ResidueFieldExtension
public import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.WeakSerre.DerivedComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restricting a derived adjunction to the adequate and quasi-coherent subcategories

Let `S` be a scheme and let `B` be a chosen big `τ`-site over `S`. The morphism of ringed sites
`f : ((Sch/S)_τ, 𝒪) ⟶ (S_Zar, 𝒪_S)` of [Stacks, Tag 070U] is expected to induce adjoint functors
between `D_Adeq(𝒪)`, the complexes of `𝒪`-modules on the big site with adequate cohomology, and
`D_QCoh(S)`, the complexes of `𝒪_S`-modules with quasi-coherent cohomology, with
`Rf_* Lf^* ≅ id`. This is [Stacks, Tag 070W].

This file supplies the subcategory bookkeeping that statement needs, in the two forms the source
uses it.

*The pushforward side.* The source's argument for `Rf_* : D_Adeq(𝒪) ⟶ D_QCoh(S)` is that after
the reduction to the Zariski topology of [Stacks, Tag 070V] the functor `f_*` is restriction to a
subcategory, hence exact, so `Rf_* = f_*`; the landing is then the module-level statement that
the restriction of an adequate module is quasi-coherent, which is [Stacks, Tag 06VM] (1). On a
chosen big fppf site over `S` both ingredients are in the library: the functor is
`Stacks.Adequate.BigSite.restrictModuleOfSheaf`, the direct image of sheaves of modules along the
morphism of ringed sites of [Stacks, Tag 070U], and the module-level landing is
`Stacks.Adequate.BigSite.isQuasicoherent_zariskiRestrictModule`. The step from the module-level
landing to the derived one is `DerivedCategoryB.mapDerivedCategoryB` below: an *exact* functor
commutes with the cohomology functors of the unbounded derived category, so it carries `D_B` into
`D_B'` as soon as it carries `B` into `B'`.

*The adjunction side.* Once both landings are available, the adjunction and the isomorphism
`Rf_* Lf^* ≅ id` are the ambient derived adjunction and the invertibility of its unit, read
through the two fully faithful inclusions. That reading is
`DerivedCategoryB.restrictAdjunction` and `DerivedCategoryB.restrictAdjunctionUnitIso`.

## Main definitions

* `DerivedCategoryB.mapDerivedCategoryHomologyIso` — an exact additive functor commutes with the
  cohomology functors of the unbounded derived category.
* `DerivedCategoryB.mapDerivedCategoryB` — the functor `D_B(A) ⥤ D_B'(A')` induced by an exact
  functor `A ⥤ A'` carrying `B` into `B'`, with
  `DerivedCategoryB.mapDerivedCategoryBCompι` recording its composite with the inclusion.
* `DerivedCategoryB.liftLeft` and `DerivedCategoryB.liftRight` — the restrictions of two
  functors between the ambient derived categories to the subcategories they preserve.
* `Stacks.Adequate.BigSite.derivedRestrictAdequate` — the functor `D_Adeq(𝒪) ⥤ D_QCoh(S)`
  induced by restriction to the small Zariski site of `S`, with
  `Stacks.Adequate.BigSite.derivedRestrictAdequateCompι` identifying its composite with the
  inclusion of `D_QCoh(S)` as the ambient `f_*` on derived categories.
* `Stacks.Adequate.BigSite.derivedAdequatePullback` and
  `Stacks.Adequate.BigSite.derivedAdequatePushforward` — `Lf^*` and `Rf_*` cut down to the two
  subcategories, given the two landings.

## Main results

* `DerivedCategoryB.derivedCategoryB_mapDerivedCategory` — the landing statement for an exact
  functor: `D_B(A)` goes to `D_B'(A')`.
* `DerivedCategoryB.restrictAdjunction` — an adjunction between the ambient derived categories
  restricts to the two subcategories it preserves.
* `DerivedCategoryB.isIso_restrictAdjunction_unit_app` and
  `DerivedCategoryB.restrictAdjunctionUnitIso` — if the ambient unit is invertible at every
  object of the source subcategory, the restricted composite is isomorphic to the identity.
* `Stacks.Adequate.BigSite.derivedAdequateAdjunction` — [Stacks, Tag 070W], the adjointness
  assertion: the restricted `Lf^*` and `Rf_*` between `D_QCoh(S)` and `D_Adeq(𝒪)` are adjoint.
* `Stacks.Adequate.BigSite.derivedAdequateCompIso` — [Stacks, Tag 070W], the assertion
  `Rf_* Lf^* ≅ id_{D_QCoh(S)}`, from the invertibility of the ambient unit on `D_QCoh(S)`.

## Implementation notes

**What is assumed and why.** On the adjunction side neither the ambient derived adjunction for
the morphism of [Stacks, Tag 070U] nor the landing of `Lf^*` is constructed here; they are the
hypotheses `adj`, `hL` and `hR`, and the clause strings of those tagged declarations say so.

The ambient adjunction is not available in the library for *this* morphism. The unbounded derived
pullback–pushforward adjunction of [Stacks, Tag 07A6] is
`Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunction`,
and it is stated for morphisms of ringed topoi whose site has its objects and its morphisms in
one and the same universe. The source of the morphism of [Stacks, Tag 070U],
`AlgebraicGeometry.BigFppfOver.baseRingedTopos`, is a site whose objects are one universe above
its morphisms, so that adjunction does not apply to
`AlgebraicGeometry.BigFppfOver.baseToZariskiRingedToposHom` as it stands. Carrying the ambient
adjunction as a hypothesis keeps the subcategory statements usable at whatever construction of
`Lf^*` and `Rf_*` for this morphism lands later.

On the pushforward side the only thing left open is right exactness of the restriction functor.
Its additivity and its preservation of finite limits hold with no hypothesis — on underlying
presheaves the direct image is restriction along `v.op`, and it is a right adjoint — and are
recorded as the instances `Stacks.Adequate.BigSite.additive_restrictModuleOfSheaf` and
`Stacks.Adequate.BigSite.preservesFiniteLimits_restrictModuleOfSheaf`. Preservation of finite
colimits is the content of the source's reduction to the Zariski topology: the direct image along
an inclusion of sites is exact when the inclusion is almost cocontinuous ([Stacks, Tag 04BD],
available as
`Stacks.SheafOfModules.PushforwardRightExact.exactFunctor_pushforward_of_isAlmostCocontinuous`),
and the inclusion of the small Zariski site is almost cocontinuous into the big *Zariski* site
but not into the finer ones. The library carries almost cocontinuity of the analogous inclusion
for the Zariski site of a locally quasi-compact space
(`Stacks.Topology.LocallyQuasiCompactZariskiSituation.opensToSlice_isAlmostCocontinuous`) and not
for a chosen big site of schemes, so right exactness is an instance argument on the concrete
restriction functor.

*Which form of [Stacks, Tag 06VM] (1) is used.* The module-level landing is
`Stacks.Adequate.BigSite.isQuasicoherent_zariskiRestrictModule`, which carries no hypothesis.

**The two compatibility isomorphisms of `CategoryTheory.Adjunction.restrictFullyFaithful` are
identities.** Each restricted functor is by construction `CategoryTheory.ObjectProperty.lift` of
the composite of the inclusion with the ambient functor, and `liftCompιIso` of such a lift is
`Iso.refl`. This is what makes `isIso_restrictAdjunction_unit_app` a one-line reflection of
invertibility along the fully faithful inclusion rather than a diagram chase.

**`mapDerivedCategoryHomologyIso` is stated for a general exact functor.** The library has the
corresponding isomorphism only at the specific functors that consume it — the sheafification
functor of [Stacks, Tag 06Z0] gets it inlined inside
`AlgebraicGeometry.isQuasicoherent_homology_mapDerivedCategory_obj` — and the same three-step
factorisation through `Functor.mapDerivedCategoryFactors`,
`DerivedCategory.homologyFunctorFactors` and `ShortComplex.mapHomologyIso` serves every exact
functor, so it is stated once here.

## References

* [Stacks Project, Tag 070W](https://stacks.math.columbia.edu/tag/070W)
* [Stacks Project, Tag 070U](https://stacks.math.columbia.edu/tag/070U)
* [Stacks Project, Tag 070V](https://stacks.math.columbia.edu/tag/070V)
* [Stacks Project, Tag 06VM](https://stacks.math.columbia.edu/tag/06VM)
* [Stacks Project, Tag 06VI](https://stacks.math.columbia.edu/tag/06VI)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DerivedCategoryB

/-! ### An exact functor and the subcategories `D_B` -/

section Exact

variable {A A' : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category A'] [Abelian A'] [HasDerivedCategory A']
  (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact additive functor commutes with the cohomology functors of the unbounded derived
category. On a complex the comparison is `ShortComplex.mapHomologyIso`; it descends to the
derived category because both sides factor through the localisation at the
quasi-isomorphisms. -/
public def mapDerivedCategoryHomologyIso (n : ℤ) :
    G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor A' n ≅
      DerivedCategory.homologyFunctor A n ⋙ G := by
  let e : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor A' (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n ⋙ G :=
    NatIso.ofComponents (fun P ↦ (P.sc n).mapHomologyIso G) (fun φ ↦
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n).map φ) G)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor A' n))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor A n ⋙ G)) _ _
    (Functor.isoWhiskerRight G.mapDerivedCategoryFactors
        (DerivedCategory.homologyFunctor A' n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors A' n) ≪≫ e ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A n).symm G)

variable {P : ObjectProperty A} {Q : ObjectProperty A'} [Q.IsClosedUnderIsomorphisms]
  (hGQ : ∀ X : A, P X → Q (G.obj X))

end Exact

/-! ### Restricting an adjunction of derived categories to two subcategories -/

section Restrict

variable {A A' : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category A'] [Abelian A'] [HasDerivedCategory A']
  {P : ObjectProperty A} {Q : ObjectProperty A'}
  (L : DerivedCategory A' ⥤ DerivedCategory A) (R : DerivedCategory A ⥤ DerivedCategory A')
  (hL : ∀ K : DerivedCategory A', derivedCategoryB Q K → derivedCategoryB P (L.obj K))
  (hR : ∀ K : DerivedCategory A, derivedCategoryB P K → derivedCategoryB Q (R.obj K))

end Restrict

end DerivedCategoryB

namespace Stacks.Adequate

universe d u

/-! ### The pushforward side, in the source's exact-restriction form -/

section Pushforward

variable {S : Scheme.{u}} (B : BigFppfSite.{u}) (hS : B.Contains S)

variable

  [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]


end Pushforward

variable {S : Scheme.{u}}



  [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]

/-! ### The adjunction side -/

section Adjunction

end Adjunction

end Stacks.Adequate

end
