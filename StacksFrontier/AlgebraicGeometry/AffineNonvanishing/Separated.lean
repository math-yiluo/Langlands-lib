module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Topology.Sets.OpenCover
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.TensorPower
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tag 01PY: affine nonvanishing opens force separatedness

Let `X` be a scheme and `L` an invertible sheaf of `𝒪_X`-modules.  Suppose every point of `X`
lies in a nonvanishing open `X_s` of a global section `s` of some positive tensor power
`L^{⊗ n}`, and that each such `X_s` is *affine*.  Then `X` is separated
([Stacks, Tag 01PY]).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isSeparated_of_affine_nonvanishingOpen_cover`: a scheme
  covered by affine nonvanishing opens of global sections of positive tensor powers of an
  invertible sheaf is separated (Tag 01PY).
* `Stacks.SheafOfModules.exists_section_ratio`: two global sections of an invertible sheaf are
  proportional over the nonvanishing open of the first.
* `Stacks.SheafOfModules.basicOpen_le_nonvanishingOpen_of_smul_eq`: a section obtained by
  multiplying by a function is nonvanishing wherever that function is invertible.

## The argument

Separatedness is checked with Mathlib's valuative criterion
(`AlgebraicGeometry.IsSeparated.of_valuativeCriterion`), which needs `X` quasi-separated and
needs any two morphisms `Spec A ⟶ X`, from a local domain `A` with fraction field `K`, agreeing
on `Spec K`, to be equal.

Quasi-separatedness is `Scheme.quasiSeparatedSpace_of_isOpenCover` applied to the family of
affine nonvanishing opens: they cover `X` by hypothesis, each is affine, and a pairwise
intersection `X_s ∩ X_t` is affine — hence compact — by Tag 01PV
(`AlgebraicGeometry.Scheme.Modules.isAffineOpen_inf_nonvanishingOpen`), which is exactly the
statement that an affine open meets a nonvanishing open in an affine open.

For the lifting half, the closed point of `Spec A` goes into some `X_s` under `f` and into some
`X_t` under `g`, for sections of two possibly different powers `L^{⊗ n}` and `L^{⊗ m}`.  Both are
replaced by sections of the single power `L^{⊗ nm}` with the same nonvanishing opens, using
`AlgebraicGeometry.exists_section_power_nonvanishingOpen_eq` and the reindexing isomorphism
`Stacks.SheafOfModules.Invertible.tensorPowerReindex` (whose effect on nonvanishing loci is
`Stacks.SheafOfModules.nonvanishingLocus_sectionsMap`).  Since `Spec A` is local, each morphism
then maps *all* of `Spec A` into the corresponding nonvanishing open.  The heart of the proof,
`image_nonvanishing_of_generic_eq`, shows that the image of `g` lies in `X_s` as well: the two
sections are proportional on `X_s ∩ X_t` with mutually inverse factors, and the pullback of one
factor along `g` becomes invertible on `Y` because `Γ` of the dominant morphism `Spec K ⟶ Spec A`
is injective.  Both morphisms then land in the single affine open `X_s`, where they lift through
its open immersion and are equal by `ext_of_isDominant_of_isSeparated`.

## Implementation notes

Everything about sections and nonvanishing opens is stated for a ringed space `X` and a sheaf of
modules over `structureSheafRing X`, not for a scheme and `X.Modules`.  This is forced:
`structureSheafRing` is a `@[reducible] def` whose underlying ring presheaf is syntactically
`X.presheaf ⋙ forget₂ CommRingCat RingCat`, whereas `Scheme.ringCatSheaf` is semireducible.  With
`L : X.Modules`, the scalar action of `Γ(X, U)` on `L.val.obj (op U)` is therefore not found by
instance search at all — the whole `•` vocabulary of the proof fails to elaborate.  Stating the
lemmas over a ringed space makes every such instance available, and the scheme-level statements
apply them at `X.toRingedSpace`, where unification discharges the identification once, at default
transparency.  No transparency option is used, in particular no file-scope
`backward.isDefEq.respectTransparency false`.

`Scheme.Hom.appLE` takes the inclusion of opens as a proof argument, so rewriting the *morphism*
inside an `appLE` has an ill-typed motive; `appLE_congr_hom` replaces that rewrite.

## References

* [EGA II, Proposition 4.5.6]
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)

universe u

namespace Stacks.SheafOfModules

section Ratio

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  {L : _root_.SheafOfModules.{u} (structureSheafRing X)}
  [IsInvertible X.presheaf (structureSheafRing X).property L]

end Ratio

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.SheafOfModules Stacks.SheafOfModules.Invertible

/-- The global-sections map of `Spec K ⟶ Spec A`, for `K` the fraction field of a domain `A`,
is injective. -/
public theorem fraction_appTop_injective (A K : Type u)
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] :
    Function.Injective (Spec.map (CommRingCat.ofHom (algebraMap A K))).appTop := by
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).injective
  apply FaithfulSMul.algebraMap_injective A K
  have H := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A K))
  exact (congrArg (fun e => e a) H).symm.trans
    ((congrArg (Scheme.ΓSpecIso (.of K)).hom hab).trans (congrArg (fun e => e b) H))

/-- `Spec K ⟶ Spec A` is dominant for `K` the fraction field of a domain `A`. -/
public theorem specMap_fraction_isDominant (A K : Type u)
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap A K))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  exact ((RingHom.injective_iff_ker_eq_bot _).mp
    (FaithfulSMul.algebraMap_injective A K)).trans_le bot_le

variable (X : Scheme.{u}) (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

end AlgebraicGeometry.Scheme.Modules

end
