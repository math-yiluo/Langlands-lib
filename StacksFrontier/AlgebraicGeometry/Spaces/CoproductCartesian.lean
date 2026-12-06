module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Etale.Finite
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomRestriction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public import StacksFrontier.AlgebraicGeometry.SigmaPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulesAbelian
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentLocality
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections
public import StacksFrontier.CategoryTheory.Sites.WeaklyContractible
public import StacksFrontier.RingTheory.Fitting.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Arbitrary direct sums of modules cartesian on affine charts

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  An
`𝒪_F`-module `G` on the small étale site of `F` is *cartesian on affine charts*
(`AlgebraicGeometry.Space.IsCartesianOnAffineCharts`) when for every morphism `f : V ⟶ U` of
affine étale charts the base change comparison `𝒪_F(V) ⊗_{𝒪_F(U)} G(U) ⟶ G(V)` is bijective.

This file proves that **that criterion is stable under coproducts of arbitrary size**, and draws
the two consequences the direct-sum and colimit clauses of Stacks 03M1 need.  Nothing here is
conditional on a cohomological input: the only geometric fact used is that an affine étale chart
is a quasi-compact object of the site, so that the sections of a coproduct of modules over it are
the direct sum of the sections (Stacks 0935), and the rest is the distributivity of the tensor
product over a direct sum.

What the existing toolkit already has, and what this adds.

*The sections half.*  `Stacks.Sites.coproductSectionsMap` below is the **third** comparison map
in the `Stacks.Sites` namespace for the sections of a coproduct from Stacks 0935, part (2), and
both of the others live in files imported here directly:

* `Stacks.Sites.freeSectionsMap`, with `Stacks.Sites.freeSectionsMap_single`,
  `Stacks.Sites.isIso_freeSectionsMap` and `Stacks.Sites.freeSectionsIso`
  (`StacksFrontier.AlgebraicGeometry.Spaces.FreeModuleSections`), compares `I →₀ R(X)` with the
  sections of Mathlib's `SheafOfModules.free I`, the coproduct of `I` copies of the unit module.
* `Stacks.Sites.familySectionsMap`, with `Stacks.Sites.familySectionsMap_single`,
  `Stacks.Sites.familySectionsMap_apply` and `Stacks.Sites.bijective_familySectionsMap`
  (`StacksFrontier.AlgebraicGeometry.Spaces.CartesianRelations`), is the closest prior art for the
  map below: the same comparison read on an abstract colimiting cofan, hence for copies of an
  arbitrary sheaf of modules rather than only of the unit module.

Both of those are **constant** families — `I` copies of one summand — and in both the **index
type is pinned to the universe of the module sections**: `I : Type u` with
`SheafOfModules.{u} R` for the first, `I : Type s` with `SheafOfModules.{s} R` for the second.
`Stacks.Sites.coproductSectionsMap` relaxes precisely those two restrictions: the family
`G : ι → SheafOfModules.{m} R` is **arbitrary**, and its index universe `w` is **free** of the
module universe `m` and of the ring universe `r`.  Each relaxation forces one half of the change
of carrier, from `Finsupp` and a morphism of `ModuleCat` to `DirectSum` and a bare `LinearMap`:
an arbitrary family has a different module of sections at each index, so the domain has to be the
dependent `⨁ i, (G i)(X)` and cannot be `I →₀ E(X)`; and at a free index universe that direct sum
lives in `Type (max w m)`, which `ModuleCat.of` cannot accept without forcing `max w m = m`.

*The cartesian half.*
`StacksFrontier.AlgebraicGeometry.Spaces.FreeModuleCartesian` proves the criterion for the
coproducts of copies of `𝒪_F` — an arbitrary index type, but a constant family — by identifying
their sections with finitely supported families of regular functions, and
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_bijective_pi`
(`StacksFrontier.AlgebraicGeometry.Spaces.InternalHomFreeBaseCase`) proves it for a *finite*
product of an arbitrary family, carrying the bijectivity of the product of the sections over an
affine chart as a hypothesis.  The statements below need neither an identification of the
summands nor a hypothesis about their sections, and the index type is arbitrary: that is what
Stacks 0935 buys.

## Main definitions

* `Stacks.Sites.coproductSectionsMap`: the comparison map from the direct sum of the sections of
  a family of sheaves of modules over an object of the site to the sections of a coproduct of the
  family, sending the `i`-th summand through the `i`-th coproduct injection.

## Main results

* `Stacks.Sites.bijective_coproductSectionsMap`: **the sections of a coproduct of sheaves of
  modules over a quasi-compact object of the site are the direct sum of the sections.**  This is
  the elementwise form of Stacks 0935, part (2); the site, the ring and the module sections have
  independent universes and so has the index type of the family.
* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_coproduct` and
  `AlgebraicGeometry.Space.isCartesianOnAffineCharts_coproduct`: **a coproduct of `𝒪_F`-modules
  cartesian on affine charts is cartesian on affine charts**, unconditionally and at a free
  module universe.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_coproduct_of_isCartesian`: a coproduct of
  `𝒪_F`-modules cartesian on affine charts is quasi-coherent, unconditionally.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_coproduct_of_h03DX` and
  `AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_discrete_quasicoherent_of_h03DX`: **the
  direct-sum clause of Stacks 03M1, on the single hypothesis `h03DX`.**
* `AlgebraicGeometry.Space.isQuasicoherent_colimit_of_h03DX`: **the colimit clause of Stacks
  03M1 with its direct-sum hypothesis traded for the cited input `h03DX`**, so that only the
  cokernel clause and `h03DX` remain as hypotheses.

## Implementation notes

**What the comparison map is, and why it is not packaged as a morphism of `ModuleCat`.**  For
`ι : Type w` and sections in `Type m` the direct sum `⨁ i, (G i)(X)` lives in `Type (max w m)`,
while the sections of the coproduct live in `Type m`.  A `LinearMap` between modules in different
universes is perfectly well formed, so `Stacks.Sites.coproductSectionsMap` is stated as one; it
is `ModuleCat.of`, not the map, that would force `max w m = m`.

For the same reason the proof of `Stacks.Sites.bijective_coproductSectionsMap` cannot build the
inverse by the universal property of the coproduct with the direct sum as the target — that
target is not an object of `AddCommGrpCat.{m}` unless `w ≤ m`.  Both halves are therefore proved
with targets inside `AddCommGrpCat.{m}`:

* injectivity by the *preadditive projections* of the colimit cofan.  For `j : ι` the projection
  is the map out of the coproduct whose `i`-th leg is `DirectSum.component j ∘ DirectSum.lof i`;
  that leg is the Kronecker delta at `i = j` with no transport along a proof of `i = j`, which is
  what keeps the construction free of `eqToHom`.  Composing a projection with the comparison map
  gives the corresponding component of the direct sum, so an element of the kernel has all
  components zero.
* surjectivity by the *quotient* of the sections by the range of the comparison map.  The
  projection to that quotient kills every coproduct injection, hence is zero by the universal
  property, hence the range is everything.

**The hypotheses, and which are inhabited.**  The hypothesis that the summands are cartesian on
affine charts is inhabited: `AlgebraicGeometry.Space.isCartesianOnAffineCharts_unit` and
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_free` exhibit `𝒪_F` and the free modules, so
a constant family of copies of `𝒪_F` satisfies it.  `h03DX` is the implication
"quasi-coherent ⟹ cartesian on affine charts" of Descent, Proposition 03DX(2), carried in the
spelling

    (h03DX : ∀ G : Modules.{u, u} B S hS F hF,
      G.IsQuasicoherentOnSite → IsCartesianOnAffineCharts G)

which `StacksFrontier.AlgebraicGeometry.Spaces.ShortExactQuasicoherent` and
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentCokernelsOnSite` already carry verbatim, so
the same cited input serves these conclusions with no adapter.  Its converse is not a hypothesis:
it is `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isCartesianOnAffineCharts`.

**Universes.**  Everything above the two quasi-coherence statements holds at a free module
universe `m`.  The two statements that conclude quasi-coherence are at `m := u`, because
`AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isCartesianOnAffineCharts` is, and so is the
`h03DX` spelling.  The index type of the family and the shape of the diagram keep their own
independent universes throughout; in particular
`AlgebraicGeometry.Space.isQuasicoherent_colimit_of_h03DX` has the shape universes of the source,
as `AlgebraicGeometry.Space.isQuasicoherent_colimit` does.

**No `@[stacks 03M1]` attribute is claimed, and no clause of Stacks 03M1 is proved outright.**
The unconditional statements assume the summands *cartesian on affine charts*, which is formally
stronger than the quasi-coherence that clause (1) of Stacks 03M1 assumes — the implication from
quasi-coherence is exactly the unavailable `h03DX` — and the two statements that do assume only
quasi-coherence carry `h03DX`.  The colimit statement carries in addition the cokernel clause of
the same tag, as `AlgebraicGeometry.Space.isQuasicoherent_colimit` does.  What changes here is
that the direct-sum clause is no longer an input to the colimit clause.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules DirectSum

universe w w' m r v u

namespace Stacks.Sites

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The comparison map from the direct sum of the sections of a family `G` of sheaves of
`R`-modules over an object `X` of the site to the sections over `X` of a coproduct `c` of the
family: the `R(X)`-linear map carrying the `i`-th summand through the `i`-th coproduct injection.

It is bijective over a quasi-compact object of the site, by
`Stacks.Sites.bijective_coproductSectionsMap`, but not in general: a coproduct of sheaves of
modules is the sheafification of the objectwise direct sum.

It generalises the two comparison maps of this namespace that precede it, in two independent
respects.  `Stacks.Sites.freeSectionsMap`
(`StacksFrontier.AlgebraicGeometry.Spaces.FreeModuleSections`) does this for Mathlib's
`SheafOfModules.free I`, and `Stacks.Sites.familySectionsMap`
(`StacksFrontier.AlgebraicGeometry.Spaces.CartesianRelations`) for an abstract colimiting cofan of
copies of a single sheaf of modules; both are *constant* families, and both pin the index type to
the universe of the module sections.  Here the family is arbitrary and the index universe `w` is
free, and that is what changes the carrier.  Because the family is arbitrary the summands have
different modules of sections, so the domain is the dependent `⨁ i, (G i)(X)` rather than the
`Finsupp` on one module of sections that those two maps use; and because the index universe is
free the direct sum lives in
`Type (max w m)` while the sections live in `Type m`, so this is stated as a `LinearMap` rather
than as a morphism of `ModuleCat`.  See the implementation notes. -/
noncomputable def coproductSectionsMap {ι : Type w} [DecidableEq ι]
    {G : ι → SheafOfModules.{m} R} (c : Cofan G) (X : Cᵒᵖ) :
    (⨁ i, ((G i).val.obj X : Type m)) →ₗ[R.obj.obj X] (c.pt.val.obj X : Type m) :=
  DirectSum.toModule (R.obj.obj X) ι _ (fun i => ((c.inj i).val.app X).hom)

/-- The comparison map sends the `i`-th summand through the `i`-th coproduct injection. -/
theorem coproductSectionsMap_lof {ι : Type w} [DecidableEq ι]
    {G : ι → SheafOfModules.{m} R} (c : Cofan G) (X : Cᵒᵖ) (i : ι) (x : (G i).val.obj X) :
    coproductSectionsMap c X (DirectSum.lof (R.obj.obj X) ι _ i x) =
      ((c.inj i).val.app X).hom x :=
  DirectSum.toModule_lof _ _ _

section

variable {ι : Type w} {G : ι → SheafOfModules.{m} R}

/-- Sections over an object of the site, as a functor to abelian groups: the composite of the
passage to the underlying sheaf of abelian groups with evaluation. -/
private noncomputable abbrev sectionsFunctorAt (W : C) :
    SheafOfModules.{m} R ⥤ AddCommGrpCat.{m} :=
  SheafOfModules.toSheaf.{m} R ⋙ (sheafSections J AddCommGrpCat.{m}).obj (op W)

/-- The cofan of the sections of a coproduct of sheaves of modules over a quasi-compact object of
the site is a colimit cofan of abelian groups.  This is Stacks 0935, part (2), applied to the
given colimit cofan. -/
private noncomputable def isColimitSectionsCofan (c : Cofan G) (hc : IsColimit c)
    (W : C) (hW : J.IsQuasiCompactObject W) :
    IsColimit (Cofan.mk ((sectionsFunctorAt (J := J) (R := R) W).obj c.pt)
      (fun i => (sectionsFunctorAt (J := J) (R := R) W).map (c.inj i))) :=
  haveI := sheafOfModules_sections_preserves_coproducts J R W hW ι
  Cofan.isColimitMapCoconeEquiv (sectionsFunctorAt (J := J) (R := R) W) G c
    (isColimitOfPreserves (sectionsFunctorAt (J := J) (R := R) W) hc)

/-- **The sections of a coproduct of sheaves of modules over a quasi-compact object of the site
are the direct sum of the sections of the summands.**

This is the elementwise form of Stacks 0935, part (2), which gives the same statement as
preservation of coproducts by the sections functor.  Injectivity is proved by the preadditive
projections of the colimit cofan and surjectivity by the quotient of the sections by the range;
neither construction leaves the universe of the sections, which is what the direct sum itself
does.  See the implementation notes. -/
theorem bijective_coproductSectionsMap [DecidableEq ι] (c : Cofan G) (hc : IsColimit c)
    (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Bijective (coproductSectionsMap c (op W)) := by
  classical
  have hcof := isColimitSectionsCofan c hc W hW
  set A := R.obj.obj (op W) with hA
  set β : ι → Type m := fun i => ((G i).val.obj (op W) : Type m) with hβ
  set p : ∀ j : ι, (sectionsFunctorAt (J := J) (R := R) W).obj c.pt ⟶
      (sectionsFunctorAt (J := J) (R := R) W).obj (G j) := fun j =>
    Cofan.IsColimit.desc hcof (fun i => AddCommGrpCat.ofHom
      (((DirectSum.component A ι β j).comp (DirectSum.lof A ι β i)).toAddMonoidHom)) with hp
  have hpfac : ∀ (j i : ι) (x : β i),
      (p j).hom (((c.inj i).val.app (op W)).hom x) =
        DirectSum.component A ι β j (DirectSum.lof A ι β i x) := by
    intro j i x
    have h := Cofan.IsColimit.fac hcof (fun i => AddCommGrpCat.ofHom
      (((DirectSum.component A ι β j).comp (DirectSum.lof A ι β i)).toAddMonoidHom)) i
    exact ConcreteCategory.congr_hom h x
  have key : ∀ (j : ι) (z : ⨁ i, β i),
      (p j).hom (coproductSectionsMap c (op W) z) = DirectSum.component A ι β j z := by
    intro j z
    induction z using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact map_zero (p j).hom
    | of i x =>
      rw [← DirectSum.lof_eq_of A, coproductSectionsMap_lof]
      exact hpfac j i x
    | add z w hz hw =>
      rw [map_add, map_add, ← hz, ← hw]
      exact map_add (p j).hom _ _
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · refine DFinsupp.ext fun j => ?_
    have h1 := key j x
    have h2 := key j y
    rw [hxy] at h1
    exact h1.symm.trans h2
  · set H : AddSubgroup (c.pt.val.obj (op W) : Type m) :=
      (coproductSectionsMap c (op W)).toAddMonoidHom.range with hH
    set Q : AddCommGrpCat.{m} := AddCommGrpCat.of ((c.pt.val.obj (op W) : Type m) ⧸ H) with hQ
    set π : (sectionsFunctorAt (J := J) (R := R) W).obj c.pt ⟶ Q :=
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' H) with hπ
    have hzero : π = 0 := by
      refine Cofan.IsColimit.hom_ext hcof π 0 fun i => ?_
      have hi : (Cofan.mk ((sectionsFunctorAt (J := J) (R := R) W).obj c.pt)
          (fun i => (sectionsFunctorAt (J := J) (R := R) W).map (c.inj i))).inj i =
          (sectionsFunctorAt (J := J) (R := R) W).map (c.inj i) := rfl
      rw [hi, comp_zero]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      have hmem : ((c.inj i).val.app (op W)).hom x ∈ H :=
        ⟨DirectSum.lof A ι β i x, coproductSectionsMap_lof c (op W) i x⟩
      change QuotientAddGroup.mk' H (((c.inj i).val.app (op W)).hom x) = 0
      exact (QuotientAddGroup.eq_zero_iff _).2 hmem
    have hy : QuotientAddGroup.mk' H y = 0 :=
      ConcreteCategory.congr_hom hzero y
    exact (QuotientAddGroup.eq_zero_iff _).1 hy

end

end Stacks.Sites

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

end AlgebraicGeometry.Space

end
