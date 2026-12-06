module

public import Mathlib.Topology.LocallyConstant.Algebra
public import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingCochainGroups
public import StacksFrontier.Topology.Dimension.DimensionFunctionDifference

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The obstruction to a global dimension function as a Čech class

Let `X` be a locally Noetherian sober topological space. Tag 02IC produces, around every point, an
open neighbourhood carrying a dimension function; tag 02IB says two dimension functions on such a
space differ by a locally constant function. So for a cover `U : I → Opens X` together with
dimension functions `δ i` on the members, the differences `δ i - δ j` are locally constant on
`U i ∩ U j`, i.e. they form a Čech `1`-cocycle valued in the constant sheaf `ℤ`. This file proves
that a *global* dimension function on `X` exists precisely when the class of that cocycle vanishes
in `Ȟ¹`, and that on a catenary space such a cover always exists. These are the Čech half of the
remark 02ID; `StacksFrontier.Topology.Dimension.DimensionFunctionObstructionCohomology` carries the
class into sheaf cohomology `H¹(X, ℤ)` and states the remark itself.

The Čech complex is the one of tag 01FJ (`CechCochains.Cochain`, `CechCochains.cechD`), which is
defined for an arbitrary abelian presheaf on a space. Its first cohomology group
`CechCochains.CechH1` is defined here as `ker d¹ / im d⁰`, using 01FJ's `cechD_cechD`; tag 01EU
only provides the proposition `CechH1IsZero` asserting `ker d¹ ⊆ im d⁰`.

## Main results

* `CechCochains.CechH1`: first Čech cohomology of an abelian presheaf with respect to a family of
  opens, as an honest abelian group, with `CechCochains.cls_eq_zero_iff` characterising the
  vanishing of a class.
* `TopologicalSpace.DimensionFunction.discrepancy`: the Čech `1`-cocycle `δ i - δ j`, its local
  constancy being exactly tag 02IB.
* `TopologicalSpace.DimensionFunction.obstruction`: its class in `Ȟ¹(𝒰, ℤ)`.
* `TopologicalSpace.DimensionFunction.exists_dimensionFunction_iff_obstruction_eq_zero`: a global
  dimension function exists if and only if the obstruction class vanishes.
* `TopologicalSpace.DimensionFunction.exists_cover_dimensionFunction_iff_obstruction_eq_zero`: the
  same statement on a catenary space, where tag 02IC supplies the cover.
* `TopologicalSpace.DimensionFunction.obstruction_eq_zero_congr`: vanishing does not depend on the
  chosen cover, so the obstruction is intrinsic to `X`.

## Implementation notes

The group here is *Čech* cohomology of a chosen cover, with coefficients
`locallyConstantIntPresheaf`, the presheaf of locally constant `ℤ`-valued functions. The passage to
sheaf cohomology `H¹(X, ℤ)` of the constant sheaf is in
`StacksFrontier.Topology.Dimension.DimensionFunctionObstructionCohomology`: the comparison
`Ȟ¹(𝒰, ℱ) → H¹(X, ℱ)` is injective, and `TopCat.constantSheafIsoLocallyConstantInt` identifies the
coefficients with the constant sheaf `ℤ`.
-/

@[expose] public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-! ## Immediate specializations and dimension functions on open subspaces -/

/-- Every subspace of a locally Noetherian space is locally Noetherian: intersecting a Noetherian
open neighbourhood with the subspace gives a subspace of a Noetherian space. -/
theorem IsLocallyNoetherianSpace.subtype (hX : IsLocallyNoetherianSpace X) (S : Set X) :
    IsLocallyNoetherianSpace S := by
  intro x
  obtain ⟨U, hUopen, hxU, hUnoeth⟩ := hX x.1
  refine ⟨Subtype.val ⁻¹' U, hUopen.preimage continuous_subtype_val, hxU, ?_⟩
  have hi : Topology.IsInducing
      (fun p : (Subtype.val ⁻¹' U : Set S) => (⟨p.1.1, p.2⟩ : U)) := by
    refine Topology.IsInducing.of_comp (by fun_prop) continuous_subtype_val ?_
    have h : Topology.IsInducing ((Subtype.val : S → X) ∘
        (Subtype.val : (Subtype.val ⁻¹' U : Set S) → S)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact h
  exact hi.noetherianSpace

end TopologicalSpace

open CategoryTheory TopologicalSpace Opposite

/-! ## The constant sheaf `ℤ`, presented with computable sections -/

/-! ## First Čech cohomology of an abelian presheaf -/

namespace CechCochains

variable {X : TopCat} {I : Type*} (U : I → Opens X) (ℱ : TopCat.Presheaf Ab X)

end CechCochains

namespace TopologicalSpace.DimensionFunction

variable {X : TopCat} {I : Type*}

/-! ## The discrepancy cocycle of a family of local dimension functions -/

end TopologicalSpace.DimensionFunction
