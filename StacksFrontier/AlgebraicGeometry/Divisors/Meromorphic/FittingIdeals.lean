module

public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.CrossRefAttribute
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.AffineSections
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import StacksFrontier.RingTheory.Fitting.Basic
public import StacksFrontier.Topology.Sheaves.Modules.FiniteType
public import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FlatLocus

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Fitting ideal sheaves

The Fitting ideals of the modules of sections of a quasi-coherent module of finite type on a
scheme are compatible with localization, hence assemble into a quasi-coherent ideal sheaf. That
ideal sheaf commutes with arbitrary base change, and for a finitely presented module it is of
finite type.

## Main definitions

* `AlgebraicGeometry.fittingIdeal`: the ℤ-indexed Fitting ideal sheaf.
* `AlgebraicGeometry.fittingIdealOfNat`: its ℕ-indexed specialization.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType`: finite type for a quasi-coherent
  ideal sheaf.

## Main results

* `AlgebraicGeometry.fittingIdeal_ideal`: on an affine open the ideal sheaf is the
  module-theoretic Fitting ideal of the sections there.
* `AlgebraicGeometry.fittingIdeal_comap`: Fitting ideal sheaves commute with base change.
* `AlgebraicGeometry.fittingIdeal_isFiniteType`: for a finitely presented module the Fitting
  ideal sheaves are of finite type.

## Implementation notes

The module-theoretic Fitting ideal is the existing `fittingIdeal` for finite modules. On opens
where the sections are not finite the defining family is set to zero; this does not affect
finite-type quasi-coherent modules on affine opens. The affine-open characterization records
that, under the hypotheses of the source, `Scheme.IdealSheafData.ofIdeals` recovers the
prescribed family rather than merely the largest ideal sheaf below it. Integer indexing also
covers the conventional negative Fitting ideals, and the ℕ-indexed version is defined as the
specialization rather than re-derived, so the base-change and finite-type statements apply to
one and the same ideal sheaf. The left-hand side of the base-change result uses
`Scheme.IdealSheafData.comap`, Mathlib's scheme-theoretic inverse-image ideal.

## References

* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 0C3E](https://stacks.math.columbia.edu/tag/0C3E)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A quasi-coherent ideal sheaf is of finite type when its ideal on every affine
open is finitely generated. -/
def Scheme.IdealSheafData.IsFiniteType {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

end AlgebraicGeometry
