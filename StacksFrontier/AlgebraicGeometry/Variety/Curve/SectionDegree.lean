module

public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.FactorizationCriterion
public import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionDrop
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.Functoriality.AffineChartMap
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FibrePrincipalDictionary
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Cohomological
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.LiftInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.Injectivity
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Invertible modules with a nonzero section on a proper curve

Let `k` be a field, `X` a proper scheme of dimension at most one over `k` which is integral, and
`ℒ` an invertible `𝒪_X`-module with a nonzero global section `s`. Then `s` is a regular section,
its zero scheme `Z(s)` is an effective Cartier divisor finite over `k`, and

`deg(ℒ) = dim_k H⁰(Z(s), ℒ|_{Z(s)})`,

which is nonnegative: this is part (1) of [Stacks, Tag 0B40] and the identity its proof rests on.
If moreover `ℒ^{⊗ -1}` has a nonzero global section then `ℒ ≅ 𝒪_X`, which is part (3).

That dimension is positive as soon as `s` vanishes somewhere, which is part (2); and if the
degree is nonpositive then `Z(s)` is empty, so `s` vanishes nowhere and multiplication by it
trivializes `ℒ`, which is part (4).

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `isFinite_zeroScheme_of_eval_top_ne_zero`: the zero scheme of a nonzero global section of an
  invertible module on a proper scheme of dimension at most one over a field is finite over that
  field.
* `nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty`: an invertible module with a nonzero
  global section whose zero scheme is empty is isomorphic to the structure sheaf.
* `isZero_cohomologyOverField_pos_of_isAffine`: the positive-degree cohomology of a
  quasi-coherent module on an affine scheme over a field vanishes.
* `eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_isFinite`: on a scheme finite over
  a field the Euler characteristic of a coherent module is the dimension of its `H⁰`.
* `invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme`: the degree identity
  displayed above.
* `invertibleCurveDegree_nonneg_of_eval_top_ne_zero`: **part (1)** of [Stacks, Tag 0B40].
* `invertibleCurveDegree_pos_of_eval_top_ne_zero`: **part (2)** of [Stacks, Tag 0B40].
* `isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos` and
  `isTrivial_of_invertibleCurveDegree_nonpos`: **part (4)** of [Stacks, Tag 0B40], in the
  stronger form the source's proof supports and in the form the text states.
* `tensorInverseHomSection`: the global section of `ℒ ⊗ 𝒩^{⊗ -1}` attached to a morphism
  `𝒩 ⟶ ℒ`.
* `invertibleCurveDegree_le_of_hom_ne_zero`,
  `isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero` and `invertibleCurveDegree_eq_of_isIso`:
  **part (5)** of [Stacks, Tag 0B40], the inequality and both directions of its equality
  clause.
* `tensorPairing_zero_right`: the section pairing of a trivialization vanishes on a zero second
  argument.
* `nonempty_nonvanishingLocus_of_eval_top_ne_zero`: on an integral scheme the nonvanishing locus
  of a nonzero global section of an invertible module is nonempty.
* `globalSectionsMulNegOne_ne_zero`: on an integral scheme the product of a nonzero global
  section of an invertible module and a nonzero global section of its inverse is nonzero.
* `isTrivial_of_eval_top_ne_zero_of_inverse`: **part (3)** of [Stacks, Tag 0B40].

## References

* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open Stacks.SheafOfModules (tensorPairing nonvanishingLocus nonvanishingOpen)
open Stacks.SheafOfModules.Invertible (tensorPowerModule globalSectionsMulNegOne mulNegOneIso)

universe u

-- Sheafification on the opens of a space is the instance of the small site here; the instance for
-- enlarged coefficients would make the abelian structures built from it differ by unfolding.
attribute [-instance] Stacks.Cohomology.SpectralLimit.hasSheafifyOpensMax

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The zero scheme of a nonzero section -/

/-! ### The Euler characteristic on a scheme finite over the base field -/

/-! ### The degree of an invertible module with a nonzero section -/

/-! ### A section vanishing at a point -/

/-! ### A section of an invertible module of nonpositive degree -/

/-! ### An invertible module whose inverse also has a nonzero section -/

/-- The inverse `𝒩^{⊗ -1}` of an invertible module is invertible. -/
private theorem isInvertible_tensorPowerModule_neg_one (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (tensorPowerModule N (-1)) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf X.ringCatSheaf.property
    N (-1)

/-- **The section pairing of a trivialization `ℒ ⊗ 𝒩 ≅ 𝒪_X` vanishes when its second argument
does.** -/
theorem tensorPairing_zero_right
    {L N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    (ψ : ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj N ≅
          _root_.SheafOfModules.unit _) (W : X.Opens)
    (a : L.val.obj (op W)) :
    tensorPairing ψ W a (0 : N.val.obj (op W)) = 0 := by
  have hz : toTensorSheafSection X.toRingedSpace L N (op W) 0 = 0 :=
    ((Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X.toRingedSpace
      ((PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) (L.val)
        (N.val)))).app (op W)).hom.map_zero
  unfold tensorPairing
  rw [TensorProduct.tmul_zero, hz]
  exact (ψ.hom.val.app (op W)).hom.map_zero

/-! ### A nonzero map of invertible modules -/

/-- The tensor product of an invertible module with the inverse of an invertible module is
invertible. -/
theorem isInvertible_tensorSheaf_tensorPowerModule_neg_one (L N : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    [hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
          (tensorPowerModule N (-1))) :=
  have hNinv := isInvertible_tensorPowerModule_neg_one N
  have _ : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL
  have _ : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (tensorPowerModule N (-1)) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hNinv
  Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.property L
      (tensorPowerModule N (-1)))

end AlgebraicGeometry

end
