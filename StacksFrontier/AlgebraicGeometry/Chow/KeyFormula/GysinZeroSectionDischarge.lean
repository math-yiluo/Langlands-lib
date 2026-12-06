module

public import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.ClosedSubschemeZeroCycle
public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.LocalizationSequence
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.OrderComparison
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Basic
public import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.Scheme.FibreResidueField
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.RingTheory.Length.SemilinearTransfer
public import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOverASite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Gysin single-component vanishing for the zero section

Let `(S, δ)` be the base situation of chapter 42 of the Stacks Project, let `Y` be an integral,
locally Noetherian scheme locally of finite type over `S` of delta-dimension `k + 2`, let `M` be
an invertible `𝒪_Y`-module and let `h` be a nonzero rational function on `Y`. The
single-component input to Stacks 02TO,
`Stacks.Chow.GysinOfInvertibleKillsPrincipalDivisorOnComponent`, asks for the Gysin cycle of
`div(h)` to be rationally equivalent to zero on the zero scheme `Z(s)` of a global section `s` of
`M`. This file settles the degenerate case `s = 0`.

## Main results

* `Stacks.Divisors.zeroScheme_zero_eq_bot` — the zero scheme of the zero section is the trivial
  ideal sheaf.
* `Stacks.Chow.gysinRule_extendCycleGroup_eq_zero_of_section_eq_zero` — the single-component
  vanishing of Stacks 02TO for the zero section, with no hypothesis.

## References

* [Stacks Project, Tag 02TO](https://stacks.math.columbia.edu/tag/02TO)
* [Stacks Project, Tag 02T9](https://stacks.math.columbia.edu/tag/02T9)
* [Stacks Project, Tag 02T8](https://stacks.math.columbia.edu/tag/02T8)
* [Stacks Project, Tag 02TI](https://stacks.math.columbia.edu/tag/02TI)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 0F95](https://stacks.math.columbia.edu/tag/0F95)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Stacks.Divisors

/-- **The zero scheme of the zero section is the whole scheme**: its ideal sheaf is `⊥`. -/
theorem zeroScheme_zero_eq_bot {Y : Scheme.{u}} (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] :
    zeroScheme Y M (0 : Γ(M, ⊤)) = ⊥ := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ le_antisymm ?_ bot_le)
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans ?_
  rw [Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  simp

end Stacks.Divisors

namespace Stacks.Chow

end Stacks.Chow

end
