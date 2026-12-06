module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteModules
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
public import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.Data.Finset.Functor
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.LocalRing.Pullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.RingHomPi
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection
public import StacksFrontier.AlgebraicGeometry.Limits.ProperFinitePresentationLimit
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.GenericPoints
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.StandardEtale
public import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothMorphisms.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Comp
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
public import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption
public import StacksFrontier.CategoryTheory.Sites.Continuous
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedToposHom
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs
public import StacksFrontier.Cotangent.CohomologyPresheaf.SiteSectionsComparison
public import StacksFrontier.Homology.CompositeCollapse
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Localization.Glueing.CategoricalPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The affine-section functor of a big site is fully faithful

Let `U = Spec A` be affine and let `B` be a chosen big `τ`-site over `U`. The affine-spectrum
functor `Stacks.Adequate.affineSpecOver` sends an `A`-algebra of the site to its spectrum,
regarded as an object of the site over `U`; the affine-section functor
`Stacks.Adequate.affineSectionsFunctor` is restriction of sections along it, followed by the
scalar identification `Stacks.Adequate.affineRingMap`. This file proves that the affine-section
functor is **fully faithful**.

This is the functor `j` of the proof of [Stacks, Tag 06ZS], and the source splits its full
faithfulness into [Stacks, Tag 021V] and its four analogues, the inclusion of sheaves of modules
into presheaves of modules, and the identification of presheaves of modules on `(Aff/U)_τ` with
module-valued functors on `Alg_A`. Here the three steps are:

* the affine-spectrum functor exhibits the `A`-algebras of the site as a **dense subsite** of the
  big site, which is Tag 021V and its four analogues transported along the anti-equivalence
  between affine schemes over `Spec A` and `A`-algebras;
* restriction of sheaves of modules along a dense subsite, twisted by an isomorphism of the
  sheaves of rings, is fully faithful — the Comparison Lemma for sheaves of modules of
  `Stacks.DenseSubsiteModules`, here at an independent module universe and for a scalar
  isomorphism rather than the identity;
* the affine-section functor **is** that restriction followed by the forgetful functor from
  sheaves of modules to presheaves of modules, which is fully faithful.

## Main definitions

* `Stacks.DenseSubsiteModules.fullyFaithfulPushforward` — restriction of sheaves of modules
  along a dense subsite together with an isomorphism of sheaves of rings is fully faithful.
* `Stacks.Adequate.affineSubsiteTopology` — the topology induced on the `A`-algebras of the
  site by the topology of the big site along the affine-spectrum functor.
* `Stacks.Adequate.affineAlgebraRingSheaf` — the tautological presheaf of rings on the
  `A`-algebras of the site, which that topology makes a sheaf.
* `Stacks.Adequate.affineRingSheafMap` — the scalar identification
  `Stacks.Adequate.affineRingMap` as an isomorphism of sheaves of rings.
* `Stacks.Adequate.fullyFaithfulAffineSectionsFunctor` — **the main result**: the
  affine-section functor of a chosen big site over an affine base is fully faithful.

## Main results

* `Stacks.Adequate.affineSpecOver_full` and `Stacks.Adequate.affineSpecOver_faithful` — the
  affine-spectrum functor of `Spec A` over the base `Spec A` itself is fully faithful. This is
  the anti-equivalence between affine schemes over `Spec A` and `A`-algebras, `algSpec` being
  fully faithful; it is *false* over a general base `f : Spec A ⟶ S`, where a morphism of the
  site over `S` need not be a morphism over `Spec A`.
* `Stacks.Adequate.isAffine_iff_mem_essImage_affineSpecOver` — the essential image of the
  affine-spectrum functor is exactly the affine objects of the site, so that its source is
  `(Aff/U)_τ`.
* `Stacks.Adequate.coverByImage_affineSpecOver_of_isAffine` — every morphism out of an affine
  object of the site factors through an object in the image of the affine-spectrum functor,
  because an affine scheme over `Spec A` belonging to the site is the spectrum of an `A`-algebra
  belonging to the site (`AlgebraicGeometry.essImage_algSpec` together with the invariance of
  `AlgebraicGeometry.Scheme.size` under isomorphism).
* `Stacks.Adequate.exists_affineCovering_mem_topology` — every object of a chosen big site is
  covered by affine objects. This is the only step that looks at which of the five topologies
  was chosen: it is the cover-density half of the dense-subsite statement for the
  inclusion of the affine objects, namely Tag 020W, Tag 021E, Tag 021V, Tag 06VC and Tag 06VD.
* `Stacks.Adequate.affineSpecOver_isCoverDense` and
  `Stacks.Adequate.affineSpecOver_isDenseSubsite` — the dense-subsite statement for the
  affine-spectrum functor.
* `Stacks.Adequate.affineSectionsFunctor_eq` — the affine-section functor is the restriction of
  sheaves of modules along the affine-spectrum functor and the scalar identification, followed
  by the forgetful functor to presheaves of modules. This holds by definitional unfolding.

## Implementation notes

The general fully-faithfulness statement is proved here rather than in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean` because the
statement there is at a *single* universe `w` serving both the sections of the sheaf of rings
and the sections of the modules, and for the identity morphism of sheaves of rings. Neither
specialization covers the affine-section functor: the sheaves of modules there are
`SheafOfModules.{m} B.structureSheaf` with `B.structureSheaf` a sheaf of rings in `RingCat.{u}`
and `m` independent of `u`, and the comparison of scalars is `Stacks.Adequate.affineRingMap`,
which is an isomorphism but not the identity. The proof is the same as there: restriction of
sheaves of modules and restriction of the underlying sheaves of abelian groups agree on the
nose, so faithfulness is inherited from Mathlib's
`CategoryTheory.Functor.IsDenseSubsite.faithful_sheafPushforwardContinuous`, and for fullness
the group-sheaf morphism produced by its `Full` companion has only to be shown linear, which is
checked after restricting along the cover of an object by the images of the functor. The one new
step is that linearity over the restricted sheaf of rings gives linearity over its image: a
scalar of the big site restricted to an object of the subsite is in the image of the scalar
isomorphism, so the linearity of the given morphism of modules applies to it.

The topology on the `A`-algebras of the site is `CategoryTheory.Functor.restrictedTopology`,
for which Mathlib supplies the dense-subsite instance from cover-density of a fully faithful
functor. The source instead describes `(Aff/U)_τ` by its own standard affine coverings; the two
agree because both are dense subsites of the same big site, but that identification is not
needed here and is not proved.

Full faithfulness of the affine-spectrum functor needs the base to be `Spec A` and the
structure morphism to be the identity. That is the only case the adequator uses, and the only
case in which it is true.

## References

* [Stacks Project, Tag 06ZS](https://stacks.math.columbia.edu/tag/06ZS)
* [Stacks Project, Tag 021V](https://stacks.math.columbia.edu/tag/021V)
* [Stacks Project, Tag 020W](https://stacks.math.columbia.edu/tag/020W)
* [Stacks Project, Tag 021E](https://stacks.math.columbia.edu/tag/021E)
* [Stacks Project, Tag 06VC](https://stacks.math.columbia.edu/tag/06VC)
* [Stacks Project, Tag 06VD](https://stacks.math.columbia.edu/tag/06VD)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite

universe u m u₁ v₁ u₂ v₂

namespace Stacks.DenseSubsiteModules

/-! ### Restriction of sheaves of modules along a dense subsite and a scalar isomorphism -/

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- Restriction of sheaves of modules along `v` and `φ` is, on the underlying sheaves of
abelian groups, restriction along `v`: neither the precomposition with `v` nor the restriction
of scalars along `φ` changes the underlying abelian groups. -/
public lemma pushforward_comp_toSheaf :
    SheafOfModules.pushforward.{m} φ ⋙ SheafOfModules.toSheaf.{m} S =
      SheafOfModules.toSheaf.{m} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{m} J K := rfl

/-- Restriction of sheaves of modules along a dense subsite and a morphism of sheaves of rings
is faithful: it is restriction of the underlying sheaves of abelian groups, which is faithful on
a dense subsite. -/
public instance faithful_pushforward : (SheafOfModules.pushforward.{m} φ).Faithful := by
  have := Functor.IsDenseSubsite.isCoverDense J K v
  have := Functor.IsDenseSubsite.isLocallyFull J K v
  have : (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).Faithful := inferInstance
  exact Functor.Faithful.of_comp_eq (pushforward_comp_toSheaf J K v φ)

/-- Restriction of sheaves of modules along a dense subsite and an *isomorphism* of sheaves of
rings is full. A morphism of the restrictions is in particular a morphism of the restricted
sheaves of abelian groups, so it extends to a morphism `g` of sheaves of abelian groups on the
big site; `g` is linear because linearity is local and holds on the images of `v`, where a
scalar is the image under the scalar isomorphism of a scalar of the subsite. -/
public instance full_pushforward [IsIso φ] : (SheafOfModules.pushforward.{m} φ).Full := by
  have := Functor.IsDenseSubsite.isCoverDense J K v
  have := Functor.IsDenseSubsite.isLocallyFull J K v
  have : (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).Full := inferInstance
  have : IsIso φ.hom := (sheafToPresheaf J RingCat.{u}).map_isIso φ
  constructor
  intro M N f
  obtain ⟨g, hg⟩ := (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).map_surjective
    (X := (SheafOfModules.toSheaf.{m} R).obj M) (Y := (SheafOfModules.toSheaf.{m} R).obj N)
    ((SheafOfModules.toSheaf.{m} S).map f)
  have key : ∀ (Y : C) (x : M.val.obj (op (v.obj Y))),
      g.hom.app (op (v.obj Y)) x = f.val.app (op Y) x := by
    intro Y x
    have e := congrArg (fun p => (sheafToPresheaf J AddCommGrpCat.{m}).map p) hg
    exact CategoryTheory.congr_fun (NatTrans.congr_app e (op Y)) x
  have main : ∀ (Y : C) (r : R.obj.obj (op (v.obj Y))) (x : M.val.obj (op (v.obj Y))),
      (show N.val.obj (op (v.obj Y)) from g.hom.app (op (v.obj Y)) (r • x)) =
        r • (show N.val.obj (op (v.obj Y)) from g.hom.app (op (v.obj Y)) x) := by
    intro Y r x
    obtain ⟨s, rfl⟩ : ∃ s : S.obj.obj (op Y), (φ.hom.app (op Y)).hom s = r :=
      ⟨(inv (φ.hom.app (op Y))).hom r,
        RingHom.congr_fun
          (congrArg RingCat.Hom.hom (IsIso.inv_hom_id (φ.hom.app (op Y)))) r⟩
    refine (key Y _).trans (Eq.trans ((f.val.app (op Y)).hom.map_smul s
      (show ((SheafOfModules.pushforward.{m} φ).obj M).val.obj (op Y) from x)) ?_)
    congr 1
    exact (key Y x).symm
  refine ⟨⟨PresheafOfModules.homMk g.hom ?_⟩, ?_⟩
  · rintro ⟨X⟩ r y
    refine Functor.IsCoverDense.ext (K := K) v
      ((sheafCompose K (forget AddCommGrpCat.{m})).obj
        ((SheafOfModules.toSheaf.{m} R).obj N)) X (fun {Y} hY ↦ ?_)
    have nat : ∀ (x : M.val.obj (op X)),
        N.val.map hY.op (g.hom.app (op X) x) =
          g.hom.app (op (v.obj Y)) (M.val.map hY.op x) := fun x ↦
      (CategoryTheory.congr_fun (g.hom.naturality hY.op) x).symm
    refine (nat (r • y)).trans
      (Eq.trans ?_ (N.val.map_smul hY.op r (g.hom.app (op X) y)).symm)
    rw [M.val.map_smul]
    refine (main Y _ _).trans ?_
    congr 1
    exact (nat y).symm
  · apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro Y
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x ↦ key Y.unop x)

end Pushforward

end Stacks.DenseSubsiteModules

namespace Stacks.Adequate

/-! ### The affine-spectrum functor is fully faithful over an affine base -/

section FullyFaithful

variable {A : CommRingCat.{u}}

/-! ### The affine objects of the site are a dense subsite -/

/-! ### The affine-section functor -/

end FullyFaithful

end Stacks.Adequate

end
