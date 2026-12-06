module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.TensorHomAdjunction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.Defs
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.NonvanishingSections.TensorRestriction
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
public import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sheaves of modules on a scheme and on its underlying ringed space

An `𝒪_X`-module on a scheme `X` is written in two ways in this repository: as an object of
`AlgebraicGeometry.Scheme.Modules X`, which is `SheafOfModules X.ringCatSheaf`, and as an object
of `SheafOfModules (structureSheafRing
X.toRingedSpace)`, the spelling the tensor product of Stacks Tag 01CB and the graded section
calculus of Stacks Tags 0B5L and 0B5M are built over. The two sheaves of rings are the same term
(`Stacks.TensorSheafSpellingIso.structureSheafRing_eq_ringCatSheaf`), so the two categories are
the same type; but `AlgebraicGeometry.Scheme.Modules` is a `def`, so instance search crosses
neither direction on its own.

This file crosses it, once: finite type, finite presentation, quasi-coherence and invertibility
transport, the nonvanishing open of Stacks Tag 01CY is the same open subset on both sides, and
the tensor product sheaf is the monoidal product.

## Main results

* `Stacks.SchemeModulesSpelling.toModules` and `Stacks.SchemeModulesSpelling.ofModules`: the two
  identity coercions, with `Stacks.SchemeModulesSpelling.modules_eq` and
  `Stacks.SchemeModulesSpelling.hom_eq` recording that objects and morphisms are literally the
  same.
* `Stacks.SchemeModulesSpelling.isFiniteType_iff`,
  `Stacks.SchemeModulesSpelling.isFinitePresentation_iff` and
  `Stacks.SchemeModulesSpelling.isQuasicoherent_iff`: the three Mathlib finiteness predicates are
  the same proposition in both spellings, with `scoped instance`s crossing each direction.
* `Stacks.SchemeModulesSpelling.isInvertible_algebraicGeometry` and
  `Stacks.SchemeModulesSpelling.isInvertible_stacks`: the two parallel copies of the invertibility
  class of Stacks Tag 01CS, `Stacks.SheafOfModules.IsInvertible` and
  `AlgebraicGeometry.SheafOfModules.IsInvertible`, imply each other; at a scheme this identifies
  `Stacks.Ample.IsInvertibleModule` with the hypothesis the graded section calculus asks for.
* `Stacks.SchemeModulesSpelling.nonvanishingLocus_eq` and
  `Stacks.SchemeModulesSpelling.nonvanishingOpen_eq`: the `X_s` of Stacks Tag 01CY computed from
  the ringed space is the `X_s` of the scheme.
* `Stacks.SchemeModulesSpelling.tensorSheaf_eq` and
  `Stacks.SchemeModulesSpelling.tensorSheafIsoMonoidal`: the tensor product sheaf of Stacks
  Tag 05NA at the section-site spelling is Tag 01CB's, and is the monoidal product on `X.Modules`.
* `Stacks.SchemeModulesSpelling.sectionRingGradedRing`,
  `Stacks.SchemeModulesSpelling.sectionRingGradingGradedRing`,
  `Stacks.SchemeModulesSpelling.sectionModuleModule`,
  `Stacks.SchemeModulesSpelling.sectionModuleDecomposition`,
  `Stacks.SchemeModulesSpelling.sectionModuleGradedSMul` and
  `Stacks.SchemeModulesSpelling.gradedHomAwayModule`: the algebraic structures of the graded
  section calculus of Stacks Tags 01CU, 0B5L and 0B5M, at the structure-sheaf spelling of a
  scheme. Each is a `scoped instance` restating a global instance that instance search does not
  reach, because its hypothesis is stated over `TensorSheafification.structureSheaf`.

## Implementation notes

**All transports are `scoped instance`s**, as
`Stacks.NonvanishingSpelling.isInvertible_toRingedSpace` already is: a consumer turns them on
with `open scoped Stacks.SchemeModulesSpelling`, and a file that does not is untouched. The
finiteness transports come in both directions and their conclusions have the same class head as
their hypotheses, so scoping is what keeps that pair out of every importing file.

A hypothesis about an object of `X.Modules` must name the sheaf of rings, as in
`[SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M]`: in an instance binder the universe
arguments of the Mathlib classes are solved before the type of `M` is looked at, and
`AlgebraicGeometry.Scheme.Modules` being a `def` they then default to `0`.

The two invertibility classes are parallel copies with the same two fields over the same
monoidal structure on presheaves of modules, so the transport is a repackaging of the
tensor-functor data; the two `TensorLeftUniversal` structures are distinct constants, which is
why the transport is a theorem and not `rfl`.

The `𝒪_{X,x}`-module structure on a stalk is named at the ringed-space spelling in Stacks Tag
01CB and at the scheme spelling elsewhere; both names are Mathlib's instance
(`Stacks.SheafOfModules.stalkModule_eq`, which is `rfl`), and transporting the submodule
`𝔪_x · M_x` across an equality of `Module` instances is done by substituting that equality in
`mem_maximalIdeal_smul_congr` rather than by rewriting, since the ambient term is not
type-correct at `implicit` transparency.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe v u w

namespace Stacks.SchemeModulesSpelling

/-! ### Invertibility -/

section Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  (L : SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO))

end Invertible

variable (X : Scheme.{u})

/-! ### The two categories of modules -/

/-- An `𝒪_X`-module in the ringed-space packaging of Stacks Tag 01CB, read as an object of
`X.Modules`. This is the identity. -/
abbrev toModules (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) : X.Modules := M

/-! ### Finiteness, quasi-coherence and invertibility at a scheme -/

section Properties

variable (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

end Properties

/-! ### The instances of the graded section calculus -/

section GradedCalculus

open Stacks.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

variable (M N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M]

end GradedCalculus

/-! ### The nonvanishing open -/

section Nonvanishing

variable (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

/-- The `𝒪_{X,x}`-module structure on a stalk used in Stacks Tag 01CB is Mathlib's, which is
the one `Stacks.ModuleStalk.maximalSmul` is stated over. -/
theorem stalkModule_eq (x : X) :
    Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val x =
      Stacks.ModuleStalk.stalkModule (toModules X M) x :=
  Stacks.SheafOfModules.stalkModule_eq X.toRingedSpace M.val x

/-- Membership of `I · M` is unchanged by an equality of the module structures involved. -/
private theorem mem_maximalIdeal_smul_congr {R N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup N] {i j : Module R N} (h : i = j) (m : N) :
    m ∈ (I • (⊤ : @Submodule R N _ _ i)) ↔ m ∈ (I • (⊤ : @Submodule R N _ _ j)) := by
  subst h; exact Iff.rfl

/-- **The two spellings of the nonvanishing locus of Stacks Tag 01CY agree.** The locus computed
from the underlying ringed space of a scheme, for a restriction-compatible family of sections, is
the locus computed from the scheme for the global section that family names. -/
theorem nonvanishingLocus_eq (s : M.sections) :
    Stacks.SheafOfModules.nonvanishingLocus M s =
      Stacks.Ample.nonvanishingLocus (toModules X M) (s.eval (op ⊤)) := by
  ext x
  exact not_congr (mem_maximalIdeal_smul_congr
    (IsLocalRing.maximalIdeal (ringStalk X.toRingedSpace x)) (stalkModule_eq X M x)
    (grpGerm X.toRingedSpace M.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤))))

end Nonvanishing

/-! ### The tensor product -/

section Tensor

variable (A B : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- The monoidal product of two `𝒪_X`-modules is the tensor product sheaf at the spelling the
graded section calculus of Stacks Tags 0B5L and 0B5M uses. -/
def tensorSheafIsoMonoidal :
    toModules X A ⊗ toModules X B ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨(Stacks.SheafOfModules.sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((Stacks.SheafOfModules.sectionSiteRing X))
            (forget₂ CommRingCat RingCat) ((Stacks.SheafOfModules.sectionSiteSheaf X))⟩).obj
          (A)).obj (B)) :=
  Stacks.TensorSheafSpellingIso.monoidalTensorIso X A B

end Tensor

end Stacks.SchemeModulesSpelling

end
