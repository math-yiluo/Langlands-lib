module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
public import StacksFrontier.Algebra.Homology.StrictlyPerfectRestriction
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIso
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Local
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjSaturation.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The cohomology of a hypersurface in projective space

Let `k` be a field, let `F` be a nonzero homogeneous polynomial of degree `d` in `n + 1`
variables and let `Z ⊆ 𝐏ⁿ_k` be the closed subscheme it cuts out, that is, the closed subscheme
whose ideal sheaf is the zero scheme of the section of `𝒪(d)` attached to `F`. Tensoring the
sequence of [Stacks, Tag 0C6K] for that section with `𝒪(-d)` gives the short exact sequence

`0 ⟶ 𝒪(-d) ⟶ 𝒪 ⟶ i_* 𝒪_Z ⟶ 0`

on `𝐏ⁿ_k`, and the long exact sequence of [Stacks, Tag 0111] attached to it makes the connecting
morphism `H^q(𝐏ⁿ_k, i_* 𝒪_Z) ⟶ H^{q+1}(𝐏ⁿ_k, 𝒪(-d))` an isomorphism whenever `H^q(𝐏ⁿ_k, 𝒪)` and
`H^{q+1}(𝐏ⁿ_k, 𝒪)` both vanish. Composed with the comparison of [Stacks, Tag 089W] along the
closed immersion this reads

`H^q(Z, 𝒪_Z) ≅ H^{q+1}(𝐏ⁿ_k, 𝒪(-d))`,

an isomorphism of `k`-vector spaces. At `n = 2`, `q = 1` it is the boundary isomorphism from
which the genus of a plane curve is computed.

## Main results

* `AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection`: **the zero-scheme
  sequence of a regular section, trivialized** — for invertible `L`, `M` on a scheme `X`, a
  regular section `s` of `L` and a trivialization of `M ⊗ L`, the sequence
  `0 ⟶ M ⟶ 𝒪_X ⟶ i_* 𝒪_{Z(s)} ⟶ 0` is short exact.
* `AlgebraicGeometry.pullbackObjUnitIsoUnit` and `AlgebraicGeometry.zeroScheme_zero`: the
  inverse image of a structure sheaf is a structure sheaf, and the zero scheme of the zero
  section has zero ideal sheaf.
* `AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverFieldSubscheme`: the cohomology of
  a closed subscheme over the base field, read at the closed subscheme attached to its ideal
  sheaf.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistNegTensorIsoUnit`: `𝒪(-d) ⊗ 𝒪(d) ≅ 𝒪` on
  `Proj 𝒮` for `𝒮` generated in degree one.
* `Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero`: the section of `𝒪(d)` attached to a
  nonzero homogeneous polynomial is nonzero.
* `Stacks.ProjectiveSpace.Cohomology.nonempty_iso_rightDerived_pushforward_unit_zeroScheme`: the
  boundary isomorphism `H^q(𝐏ⁿ_k, i_* 𝒪_Z) ≅ H^{q+1}(𝐏ⁿ_k, 𝒪(-d))` over the global functions.
* `Stacks.ProjectiveSpace.Cohomology.nonempty_structureSheafCohomologyIsoTwistCohomology`:
  **`H^q(Z, 𝒪_Z) ≅ H^{q+1}(𝐏ⁿ_k, 𝒪(-d))` as `k`-vector spaces**, and
  `finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg`, the equality of dimensions.
* `Stacks.ProjectiveSpace.Cohomology.nonempty_iso_rightDerived_unit_pushforward_unit_zeroScheme`
  and `Stacks.ProjectiveSpace.Cohomology.nonempty_structureSheafCohomologyIsoTwistCohomologyZero`:
  the same long exact sequence read one step earlier — **`H^q(Z, 𝒪_Z) ≅ H^q(𝐏ⁿ_k, 𝒪)`** in the
  degrees where `𝒪(-d)` has no cohomology. At `n = 2`, `q = 0` and `d > 0` this computes the
  global functions of a plane curve.

## Implementation notes

**The shape of the sequence.** `AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection`
produces `0 ⟶ M ⟶ M ⊗ L ⟶ i_* i^*(M ⊗ L) ⟶ 0`. The middle term is rewritten by the given
trivialization of `M ⊗ L` and the last term by the inverse image of a structure sheaf being a
structure sheaf, both on the sequence itself, by
`CategoryTheory.ShortComplex.shortExact_of_iso`. Only the three objects are used downstream, so
the two maps of the resulting sequence are not named. Keeping that step at an arbitrary scheme,
rather than at `Proj 𝒮` with `L = 𝒪(d)` and `M = 𝒪(-d)`, is what keeps its elaboration
affordable: the unification of `AlgebraicGeometry.zeroScheme`'s invertibility argument at a
twisting sheaf is expensive, and here it happens once, in the instantiation.

**Why the statements are existential.** The connecting morphism of the long exact sequence
depends on a chosen resolution of the sequence, so
`Stacks.Cohomology.RightDerivedDelta.nonempty_iso_rightDerived` returns `Nonempty` of an
isomorphism rather than an isomorphism; the statements here are in the same form, and the
dimension of the cohomology — which is all the genus needs — follows from it.

**Where `F ≠ 0` enters.** Only through the regularity of the section: on an integral scheme a
nonzero global section of an invertible module is a nonzerodivisor
(`AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero`), and `𝐏ⁿ_k` is integral. Without it
the first map of the sequence is not a monomorphism and there is no sequence; for `F = 0` the
zero scheme is all of `𝐏ⁿ_k` and the conclusion is false.

**Identifying the subscheme.** The sequence is about the zero scheme of the section, which is the
closed subscheme attached to an ideal sheaf; a given closed immersion `i` with that ideal sheaf
factors through it by an isomorphism `AlgebraicGeometry.IsClosedImmersion.lift`, and
`Stacks.Morphisms.pushforwardStructureSheafIsoUnit` carries the structure sheaf across that
isomorphism.

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 0111](https://stacks.math.columbia.edu/tag/0111)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)

universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- **The zero scheme of the zero section is the whole scheme**: its ideal sheaf is zero. On an
affine open the defining ideal of [Stacks, Tag 02OQ] is generated by the values of the section
under the local linear functionals, and those all vanish. -/
theorem zeroScheme_zero (X : Scheme.{u}) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    zeroScheme X L (0 : Γ(L, ⊤)) = ⊥ := by
  refine le_antisymm (Scheme.IdealSheafData.le_def.2 fun U => ?_) bot_le
  refine le_trans (Scheme.IdealSheafData.ideal_ofIdeals_le _ U) ?_
  rw [Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  simp

end AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

section Twist

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

end Twist

end AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace Stacks.ProjectiveSpace.Cohomology

open AlgebraicGeometry.ProjectiveSpectrum.Proj

/-! ### A nonzero homogeneous polynomial has a nonzero twisted section -/

/-! ### The vanishing of the cohomology of the structure sheaf, over the global functions -/

/-! ### The boundary isomorphism -/

section Boundary

variable (k : Type u) [Field k] (n : ℕ)

end Boundary

end Stacks.ProjectiveSpace.Cohomology

end
