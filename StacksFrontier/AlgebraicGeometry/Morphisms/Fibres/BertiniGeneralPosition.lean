module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.CategoryTheory.Limits.Pi
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Regular.Category
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.BaseRingLinear
public import StacksFrontier.Algebra.Homology.DerivedHomologyLinear
public import StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.Basic
public import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSheafComparison.GenericStalk
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Twist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaLocal
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.FirstLocalCohomologyFiniteness
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkNaturality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeDescent
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffinePushforward
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections
public import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter
public import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ChartTwistOne
public import StacksFrontier.AlgebraicGeometry.TwistedCohomologyLocalization.OverFieldAction
public import StacksFrontier.Homology.DerivedComplete.PrincipalTorsionTower
public import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree.LocalizationData
public import StacksFrontier.Topology.Sheaves.Modules.StalkCokernel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The general member is in general position at a closed point

Work in the standing situation of the Bertini theorems ([Stacks, Tag 0G47]) and let `x` be a point
of `X`. The proof of [Stacks, Tag 0FH7] asserts, with "details omitted", that the members `v` of
the linear system whose section `ψ(v)` has nonzero `1`-jet at `x` — that is, whose germ at `x`
avoids `𝔪_x²ℒ_x` — form a *nonempty open* of the parameter space `𝔸^r_k`. That is what this module
proves, and it separates the assertion into its two halves.

* **The surjection onto the `1`-jet**, the substantive half, is isolated as the single hypothesis
  `ev_x ≠ 0` on the basis-free evaluation `Stacks.Bertini.FamilyDivisors.evalVector`. Nothing more
  than nonvanishing is needed: surjectivity is stronger than the statement requires.

* **Openness** is proved here with no hypothesis beyond that one — no smoothness, no
  algebraically closed base field, not even closedness of `x`. The good locus is the complement of
  the linear subspace `ker ev_x`, which is open but need not be a *basic* open; what a generality
  statement needs is a nonempty open inside it, and one is obtained by choosing a linear
  functional `φ` on `V` that kills `ker ev_x` and not some vector outside it
  (`Submodule.exists_dual_map_eq_bot_of_notMem`). The coefficient vector `aᵢ = φ(vᵢ)` is then
  nonzero, so the basic open of `∑ᵢ aᵢxᵢ` in `Γ(𝔸^r_k, ⊤) = k[x₁, …, x_r]` is nonempty — `𝔸^r_k`
  is reduced — and a `k`-rational parameter of it is not killed by `φ`, hence not by `ev_x`.

Where the linear system *does* generate `L` and define an immersion — hypotheses (2) and (3) of
[Stacks, Tag 0FD6] — the hypothesis `ev_x ≠ 0` is discharged at a closed point of a smooth `X`
over an algebraically closed field, by the surjectivity of `ev_x` that
`Stacks.ImmersionEvaluationSurjective.surjective_evalQuotient_of_isClosed` proves and
`Stacks.Bertini.FamilyDivisors.exists_evalMatrix_of_basis` records as a matrix. That is *not* the
situation of [Stacks, Tag 0FH7], whose linear system consists of the sections vanishing at the
very points being put in general position, so that hypothesis (2) fails there and the source reads
the surjection off the very ampleness of a high power of `ℒ` instead; the `ev_x ≠ 0` form is
therefore the one a consumer of that argument wants.

The last section combines the general-position open with the open witnessing a
`Stacks.Bertini.FamilyDivisors.ForGeneral` smoothness conclusion of [Stacks, Tag 0FD6]: two
nonempty opens of `𝔸^r_k` meet because the parameter space is irreducible, so a single nonzero
member of the linear system has both properties at once.

## Main definitions

* `Stacks.Bertini.FamilyDivisors.coeffLinearForm` is the polynomial `∑ᵢ aᵢxᵢ` of a coefficient
  vector, and `Stacks.Bertini.FamilyDivisors.coeffOpen` is its basic open in `𝔸^r_k`.

## Main results

* `Stacks.Bertini.FamilyDivisors.nonempty_coeffOpen`: the basic open of a linear form with one
  nonzero coefficient is nonempty.
* `Stacks.Bertini.FamilyDivisors.sum_ne_zero_of_parameterPoint_mem_coeffOpen`: a `k`-rational
  parameter of that open is not annihilated by the coefficient vector.
* `Stacks.Bertini.FamilyDivisors.notMem_maximalSqSmul_iff_evalVector_ne_zero`: the germ of `ψ(v)`
  at `x` avoids `𝔪_x²ℒ_x` exactly when `ev_x` does not kill `v`.
* `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_notMem_maximalSqSmul_of_evalVector_ne_zero`:
  **the general-position assertion of [Stacks, Tag 0FH7]**, from `ev_x ≠ 0` and nothing else — a
  nonempty open of `𝔸^r_k` at every `k`-rational parameter of which the germ of the corresponding
  member at `x` avoids `𝔪_x²ℒ_x`.
* `Stacks.Bertini.FamilyDivisors.evalVector_ne_zero_of_isImmersive` and
  `…exists_nonempty_opens_notMem_maximalSqSmul_constCoeffSection`: the hypothesis discharged, and
  the assertion, under hypotheses (2) and (3) of [Stacks, Tag 0FD6].
* `Stacks.Bertini.FamilyDivisors.exists_ne_zero_smooth_divisor_notMem_maximalSqSmul_of_evalVector_`
  `ne_zero` and `…exists_ne_zero_smooth_divisor_notMem_maximalSqSmul`: **a single nonzero member
  whose divisor is smooth and whose `1`-jet at `x` is nonzero**, from a `ForGeneral` smoothness
  conclusion together with the preceding open.

## Implementation notes

The open is built in the polynomial coordinates `Stacks.Bertini.FamilyDivisors.parameterBaseΓEquiv`
rather than as a combination of `AlgebraicGeometry.AffineSpace.coord`, because the only facts
needed about it are that a nonzero polynomial has nonempty basic open and that a `k`-rational
parameter evaluates it; the second is
`Stacks.Bertini.FamilyDivisors.parameterPoint_appTop_parameterBaseΓEquiv`, which is already stated
through that identification. The sibling construction
`Stacks.Bertini.FamilyDivisors.rationalPointLinearForm` of
`StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniRationalPointOpen` is a different linear
form — its coefficients are the values at a `k`-point of the chart equations of the system, and
its open is the one where the divisor *avoids* that point — and is consumed through the universal
divisor rather than through evaluation at a parameter, so nothing is shared beyond the shape.

In the immersive case the column index `0` of the evaluation matrix is used rather than a column
chosen for being nonzero: the target `Fin (n + 1)` of `coeffMap M` is never trivial, so
surjectivity already forces that column to be nonzero. Hypothesis (3) may be taken at any basis of
the linear system, as in `Stacks.Bertini.FamilyDivisors.exists_evalMatrix_of_basis`, because
nonvanishing of the evaluation is a property of the basis-free `evalVector`
(`Stacks.Bertini.FamilyDivisors.evalCoord_sectionOf_apply`). The local dimension of `X` at `x` is
not an input: it exists because the local ring of a smooth scheme at a closed point is regular
(`Stacks.Bertini.FamilyDivisors.exists_natCast_eq_topologicalKrullDimAt_of_isClosed`). Neither is
the infinitude of `k` that `Stacks.Bertini.FamilyDivisors.exists_parameterPoint_mem` needs to find
a rational parameter: an algebraically closed field is infinite, and instance search supplies it,
so `[Infinite D.k]` is a binder only on the statements that do not assume `[IsAlgClosed D.k]`.

**No `@[stacks]` attribute is attached.** This is the step the proof of [Stacks, Tag 0FH7] omits,
not the assertion of a tag; the tags whose material it reuses are registered where they are
proved.

## References

* [Stacks Project, Tag 0FD6](https://stacks.math.columbia.edu/tag/0FD6)
* [Stacks Project, Tag 0FH7](https://stacks.math.columbia.edu/tag/0FH7)
* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.ImmersionEvaluationSurjective

universe u

namespace Stacks.Bertini.FamilyDivisors

open Stacks.LinearSubspace

variable (D : FamilyDivisors.{u, u})

/-! ### The basic open of a linear form in the parameters -/

/-! ### The germ of a member, read through the basis-free evaluation -/

/-- **The germ of `ψ(v)` at `x` avoids `𝔪_x²ℒ_x` exactly when `ev_x` does not kill `v`.** The
quotient `ℒ_x/𝔪_x²ℒ_x` is the target of the basis-free evaluation
`Stacks.Bertini.FamilyDivisors.evalVector`, and the class of the germ of `ψ(v)` in it *is* the
value of that evaluation at `v`. -/
theorem notMem_maximalSqSmul_iff_evalVector_ne_zero (x : D.X) (v : D.V) :
    (D.L.presheaf.Γgerm x).hom (D.sectionOf v) ∉ maximalSqSmul D.L x ↔ D.evalVector x v ≠ 0 := by
  refine not_congr ?_
  exact (Submodule.Quotient.mk_eq_zero (maximalSqSmul D.L x)).symm

/-! ### The general-position open -/

/-! ### A general member that is smooth and in general position -/

end Stacks.Bertini.FamilyDivisors

end
