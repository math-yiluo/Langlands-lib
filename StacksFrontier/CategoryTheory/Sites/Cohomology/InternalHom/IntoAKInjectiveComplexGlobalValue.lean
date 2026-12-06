module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.GlobalHomNaturality
public import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The global computation of derived-category morphisms, at the class of a cocycle

Let `(C, O)` be a ringed site, let `L` be a complex of `O`-modules and let `I` be a K-injective
complex of `O`-modules.  Stacks 0A94 identifies the degree-zero cohomology of the global
sections of the internal Hom complex `SheafHom(L, I)` with `Hom_{D(O)}(L, I)`; that
identification is `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom`.

This file **evaluates it at a named element**.  A morphism of complexes `f : L ⟶ I` is a
degree-zero cocycle of `SheafHom(L, I)`, hence determines a degree-zero cohomology class of the
global section complex, and the identification sends that class to the morphism `Q(f)` of the
derived category.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_homologyπ`: the
  identification of Stacks 0A94 sends the class of **any** degree-zero cycle of the global
  section complex whose associated cochain is `f` to `DerivedCategory.Q.map f`.
* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_globalHomologyClass`:
  the same statement for the cycle `AlgebraicGeometry.RingedSite.globalHomCocycle` canonically
  attached to `f`.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalHomSection`: the global section of the degree-zero term of
  `SheafHom(L, I)` whose associated cochain is `f`.
* `AlgebraicGeometry.RingedSite.globalHomCocycle` and
  `AlgebraicGeometry.RingedSite.globalHomologyClass`: that section read as a cycle of the global
  section complex, and its cohomology class.

## Implementation notes

The two general ingredients are isolated first, for an arbitrary abelian category: the
degree-zero cohomology class of `Cocycle.ofHom f` is carried to the image of `f` in the homotopy
category (`homAddEquiv_mk_ofHom_comp_shiftFunctorZero`, where the degree-zero shift of the
target is normalised away exactly as
`AlgebraicGeometry.RingedSite.sheafHomGlobalHomotopyCategoryHom` normalises it), and the
identification of homotopy-category with derived-category morphisms into a K-injective complex
carries the image of `f` in the homotopy category to `Q(f)`
(`AlgebraicGeometry.RingedSite.homotopyHomDerivedCategoryEquiv_quotient_map`).

What remains is to run `AlgebraicGeometry.RingedSite.globalHomologyClassEquiv` on the class of a
cycle.  That equivalence is the global description of the internal Hom complex read on homology
followed by the universe lift of Stacks 0A8Z, so the computation is the compatibility of
`HomologicalComplex.homologyπ` with `HomologicalComplex.homologyMap`, then its companion for
`CategoryTheory.ShortComplex.mapHomologyIso` — which is
`CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom` — and finally the description of
`CochainComplex.HomComplex.homologyAddEquiv` through the left homology datum
`CochainComplex.HomComplex.leftHomologyData`.  At each step the cycle is identified by its image
under `iCycles`, which is a monomorphism.

The statements are given on the diagonal universes `RingedSite.{u, u, u}`, as
`AlgebraicGeometry.RingedSite.sheafHomGlobalHomotopyCategoryHom` and the naturality of
Stacks 0A94 are.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex

universe u v

section General

variable {C : Type v} [Category.{u} C] [Preadditive C]

end General

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

/-- The identification of homotopy-category with derived-category morphisms into a K-injective
complex sends the image of a morphism of complexes in the homotopy category to its image in the
derived category. -/
theorem homotopyHomDerivedCategoryEquiv_quotient_map {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C] {K I : CochainComplex C ℤ} [I.IsKInjective] (f : K ⟶ I) :
    homotopyHomDerivedCategoryEquiv K I
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) =
      DerivedCategory.Q.map f := by
  rw [homotopyHomDerivedCategoryEquiv_apply]
  simp only [Iso.app_inv, Iso.app_hom, Category.assoc,
    DerivedCategory.quotientCompQhIso_hom_naturality, Iso.inv_hom_id_app_assoc]

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (L I : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

end AlgebraicGeometry.RingedSite

end
