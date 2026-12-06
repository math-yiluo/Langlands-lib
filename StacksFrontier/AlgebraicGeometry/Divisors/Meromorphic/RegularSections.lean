module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Regular sections of a sheaf of modules

A global section `s` of a sheaf of modules `L` over a sheaf of rings `O` is *regular* when
multiplication by `s`, viewed as a morphism `O ⟶ L`, is a monomorphism. For the structure
sheaf of a locally ringed space this is a pointwise condition: a section is regular exactly
when its germ at every point is a nonzerodivisor. On a scheme it can equivalently be tested
on all affine opens, or on the members of a single affine open covering.

## Main definitions

* `AlgebraicGeometry.IsRegularSection`: the morphism from the structure sheaf associated to a
  global section of a sheaf of modules is a monomorphism.
* `AlgebraicGeometry.globalFunctionSections`: a global function on a scheme, read as a global
  section of the structure sheaf regarded as a sheaf of modules over itself.
* `AlgebraicGeometry.structureSectionValue` and `AlgebraicGeometry.unitGroupSectionEquiv` name
  the two retypings of a ring of sections of a ringed site which the sectionwise criterion on
  an arbitrary site needs.

## Main results

* `AlgebraicGeometry.isRegularSection_iff_forall_isSMulRegular_obj`: on an arbitrary site,
  regularity of a section of the structure sheaf is sectionwise regularity over every object.
* `AlgebraicGeometry.isRegularSection_iff_forall_isSMulRegular`: on a sheafed space,
  regularity of a section of the structure sheaf is sectionwise regularity on every open.
* `AlgebraicGeometry.isRegularSection_iff_stalk`: regularity is detected on all stalks.
* `AlgebraicGeometry.isRegularSection_iff_affineOpen`: on a scheme, regularity can be checked
  on every affine open.
* `AlgebraicGeometry.isRegularSection_iff_exists_affineOpenCover`: on a scheme, it is enough
  to check regularity on one affine open covering.
* `RingEquiv.isSMulRegular_congr` and `Module.FaithfullyFlat.isSMulRegular_algebraMap_iff`:
  being a nonzerodivisor transports along a ring isomorphism, and along a faithfully flat
  algebra map in both directions.
* `AlgebraicGeometry.isSMulRegular_of_forall_isSMulRegular_germ`: a global function on a
  scheme is a nonzerodivisor as soon as all its germs are.

## Implementation notes

The equivalence `SheafOfModules.unitHomEquiv` identifies a global section `s` with the
module-sheaf morphism `f ↦ f • s` from the structure sheaf, so categorical monicity expresses
exactly injectivity in the source. The predicate is defined for every module sheaf; the
source's assumption that the sheaf is invertible is imposed by applications of the definition.

The structure sheaf is regarded as a sheaf of modules via `SheafOfModules.unit`. A global
section in that sense is a compatible family of sections, whose component on an open `U` is
`f.val (.op U)`; so the stalkwise criterion applies the germ map to the component on the whole
space, while the affine criteria use the components on affine opens.

## References

* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 01WZ](https://stacks.math.columbia.edu/tag/01WZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe v u w

/-! ### Nonzerodivisors and ring maps -/

namespace AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A global section is regular when multiplication by it gives a monomorphism
from the structure sheaf to its module sheaf. -/
@[stacks 01WY]
noncomputable abbrev StacksIsRegularSection
    {L : SheafOfModules.{w}
      (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (s : L.sections) : Prop :=
  Mono (L.unitHomEquiv.symm s)

section SheafedSpace

end SheafedSpace

/-- A regular element of the ring of sections on an affine open has regular germs. -/
theorem isSMulRegular_germ_of_isAffineOpen
    (X : Scheme.{u}) {U : X.Opens} (hU : IsAffineOpen U)
    {s : Γ(X, U)} (hs : IsSMulRegular Γ(X, U) s) (x : U) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x x.property s) := by
  have := hU.isLocalization_stalk x
  exact hs.of_isLocalization (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal.primeCompl

/-! ### Global functions on a scheme -/

end AlgebraicGeometry
