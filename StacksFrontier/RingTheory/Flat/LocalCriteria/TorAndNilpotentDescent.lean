module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.PUnit
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Flat.LocalCriteria.SquareZeroTor
public import StacksFrontier.RingTheory.Flat.LocalCriteria.SquareZeroCriterion
public import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import all StacksFrontier.RingTheory.Flat.LocalCriteria.SquareZeroTor
import all StacksFrontier.RingTheory.Flat.LocalCriteria.SquareZeroCriterion
import all StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tor against finite length modules, the away-and-quotient criterion and nilpotent descent

Stacks 00MJ (`Tor₁` against the residue field controls `Tor₁` against finite length modules),
Stacks 0H7N (flatness glued from `M_f` and `M/fM`), Stacks 051J (the local criterion along an
injective ring map with nilpotent ideal) and flatness of reductions along a localization.
-/

section

universe u v w

@[expose] public section

/-! ### Stacks 00MJ -/

section

open CategoryTheory Limits MonoidalCategory

namespace Stacks.CategoryHomology.LeftDerivedVanishing

section LeftDerived

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

variable [EnoughProjectives C]

end LeftDerived

section Tor

variable {R : Type u} [CommRing R]

end Tor

end Stacks.CategoryHomology.LeftDerivedVanishing

end

section

open CategoryTheory Limits

namespace IsLocalRing

end IsLocalRing

end

/-! ### Stacks 0H7N -/

section

namespace Stacks.Flatness.AwayAndQuotientCriterion

open TensorProduct LinearMap Pointwise

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {f : A}

end Stacks.Flatness.AwayAndQuotientCriterion

end

section

namespace Module

end Module

end

end

/-!
# The local criterion for flatness along an injective ring map

Let `φ : R → R'` be a map of commutative rings, let `I ⊆ R` be a nilpotent ideal and let `M` be
an `R`-module. This file proves Stacks 051J: if `φ` is injective, `M/IM` is flat over `R/I` and
`R' ⊗_R M` is flat over `R'`, then `M` is flat over `R`.

The source bootstraps the square-zero criterion (Stacks 051I, in this repository
`flat_quot_idealTwo_smul_top_of_flat_quot_and_flat_baseChange`) along the tower `I₁ = I`,
`I_{n+1} = φ⁻¹(φ(I_n)² R') = idealTwo I_n R'`: each step turns flatness of `M/I_nM` over `R/I_n`
into flatness of `M/I_{n+1}M` over `R/I_{n+1}`, while `φ(I_{n+1}) ⊆ φ(I_n)² R'` makes the
generated ideals `φ(I_n) R'` square at every step, so that `φ(I_n) R' ⊆ (φ(I) R')^{2ⁿ⁻¹}` vanishes
once `I` is nilpotent. Injectivity of `φ` then upgrades `φ(I_n) R' = 0` to `I_n = 0`, and the
`n`-th stage of the induction reads `M/0 = M` is flat over `R/0 = R`.

## Main results

* `Stacks.Flatness.NilpotentDescent.solution`: Stacks 051J, in the shape of
  `Module.Flat.of_flat_quotient_of_flat_tensorProduct_of_isNilpotent_of_injective`.

## Implementation notes

The tower is not built as a function `ℕ → Ideal R`. Instead the induction is run on the single
statement `flat_of_flat_quotient_of_map_pow_eq_bot`, which is universally quantified over the
ideal: at stage `n` the hypothesis is that `(φ(J) R')^{2ⁿ} = 0`, and the inductive step replaces
`J` by `idealTwo J R'`, whose image ideal squares into that of `J` by `map_idealTwo_le_sq`.
Quantifying over `J` rather than iterating a definition removes the need for any lemma about the
tower and makes the descending exponent the induction variable.

## References

* [Stacks Project, Tag 051J](https://stacks.math.columbia.edu/tag/051J)
-/

open TensorProduct

namespace Stacks.Flatness.NilpotentDescent

section Helpers

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
  {M : Type*} [AddCommGroup M] [Module R M]

end Helpers

end Stacks.Flatness.NilpotentDescent

/-!
# The local criterion for flatness along an injective ring map

Let `φ : R → R'` be a map of commutative rings, let `I ⊆ R` be a **nilpotent** ideal and let `M`
be an `R`-module. If `φ` is injective, `M/IM` is flat over `R/I`, and the base change `R' ⊗_R M`
is flat over `R'`, then `M` is flat over `R`. So flatness of a module may be tested after a base
change that is merely injective — no flatness of `φ` itself is required, in contrast with
faithfully flat descent (`Module.Flat.of_flat_tensorProduct`) — provided one already knows
flatness modulo a nilpotent ideal.

The source's proof bootstraps the square-zero case. Put `I₁ = I` and, inductively,
`I_{n+1} = φ⁻¹(φ(I_n)² R')`. The square-zero criterion (Stacks 051I) upgrades flatness of
`M/I_nM` over `R/I_n` to flatness of `M/I_{n+1}M` over `R/I_{n+1}`, so by induction `M/I_nM` is
flat over `R/I_n` for every `n ≥ 1`. Since `φ(I_{n+1}) ⊆ φ(I)^{2ⁿ} R'` and `I` is nilpotent,
`φ(I_n) = 0` for some `n`; injectivity of `φ` then forces `I_n = 0` for that `n`, and the `n`-th
stage of the induction is the assertion that `M` is flat over `R`. That is the one place
injectivity is spent, and it is spent only to convert nilpotence of `φ(I)` into nilpotence of `I`
along the tower.

## Main results

* `Module.Flat.of_flat_quotient_of_flat_tensorProduct_of_isNilpotent_of_injective`: a module is
  flat as soon as, for some nilpotent ideal `I`, the reduction `M/IM` is flat over `R/I` and the
  base change of `M` along an injective ring map is flat.

## Implementation notes

The ring map `φ` is `algebraMap R R'` for an `[Algebra R R']` structure, which is Mathlib's
spelling of a map of commutative rings and simultaneously supplies the `R'`-module structure on
the base change; hypothesis (2) is then `Function.Injective (algebraMap R R')`, and a caller
holding a `FaithfulSMul R R'` instance discharges it by `FaithfulSMul.algebraMap_injective R R'`.

The reduction `M/IM` is `M ⧸ I • (⊤ : Submodule R M)`, whose canonical `R ⧸ I`-module structure
exists because `I` annihilates it, and the base change is the concrete `R' ⊗[R] M` with `R'`
acting through the left factor, that is via `φ`. The concrete tensor product is how Mathlib states
the sibling descent theorem `Module.Flat.of_flat_tensorProduct`. The variant in which `R' ⊗[R] M`
is replaced by an arbitrary `R'`-module `N` together with an `f : M →ₗ[R] N` satisfying
`IsBaseChange R' f` — the shape taken by the Artinian specialisation
`Module.Flat.of_flat_baseChange_of_injective` (Stacks 051L) — follows by transporting flatness
along the `R'`-linear equivalence `IsBaseChange.equiv`, and conversely specialises to the form
below by `TensorProduct.isBaseChange`; nothing is lost either way.

All four hypotheses are explicit rather than instance arguments, `Module.Flat (R ⧸ I) _` not being
findable by instance search and the two flatness hypotheses being the mathematical content.

Generality deliberately not taken: nilpotence of `I` cannot be weakened to `I ≤ Ideal.jacobson ⊥`,
even for `R` a discrete valuation ring. For `R = ℤ_p`, `I = (p) = Ideal.jacobson ⊥`, `R' = ℚ_p`
and `M = ℚ_p ⧸ ℤ_p` the map is injective, `M/IM = 0` is flat over `R/I` since `M` is `p`-divisible,
and `R' ⊗_R M = 0` is flat over `ℚ_p`, yet `M` is torsion and hence not flat over `ℤ_p`. The
statements obtained by replacing nilpotence with completeness are separate tags.

Faithfulness. (1) No hypothesis is dead: for `R = ℤ`, `R' = ℚ`, `I = 2ℤ` and `M = ℤ ⧸ 2ℤ` only
nilpotence of `I` fails and the conclusion fails with it; for `R = k[x] ⧸ (x ^ 2)`, `R' = k[y]`
with `y ↦ 0`, `I = (x)` and `M = R ⧸ (x)` only injectivity fails, since `M/IM = k` is flat over
`R/I = k` and `R' ⊗_R M = k` is flat over `k`, while `M` is not flat over `R`, not being free; for
`R = k[y][x] ⧸ (x ^ 2)`, `R' = k[y, y⁻¹][x] ⧸ (x ^ 2)`, `I = (x)` and `M = R ⧸ (y)` only flatness
of the reduction fails, `φ` being injective and `R' ⊗_R M = 0` flat; and for
`R = R' = k[x] ⧸ (x ^ 2)`, `I = (x)` and `M = R ⧸ (x)` only flatness of the base change fails. (2)
The scalars and base are the source's: the reduction is flat over `R ⧸ I`, the base change over
`R'`, the conclusion is flatness of `M` over `R` itself, and nothing is localised. (3) The maps
the source names are pinned: the ring map is `algebraMap R R'`, not merely some injection; the
reduction is by the given `I` acting on `⊤`, not by an abstract submodule; and the base change is
`R' ⊗[R] M` with the `R'`-action along `φ`. (4) The instantiation is not degenerate: for
`R = ℤ ⧸ 4`, `I = (2)` and `R' = R[t]` all four hypotheses hold of `M = R` and of `M = R ^ (ℕ)`
with the conclusion true, whereas for `R' = R` and `M = ℤ ⧸ 2` hypotheses (1), (2) and (3) hold
while (4) and the conclusion both fail.

## References

* [Stacks Project, Tag 051J](https://stacks.math.columbia.edu/tag/051J)
-/

open TensorProduct

namespace Module.Flat

end Module.Flat

end

@[expose] public section

open TensorProduct

namespace Stacks.Flatness

/-- Flatness of `N/IN` over `R/I` passes to `N/(IA)N` over `A/IA` for a localization `A` of `R`
and `N` an `A`-module.

`A/IA` is the localization of `R/I` at the image of `T` (`IsLocalization.of_surjective` applied
to the two quotient maps), so `Module.flat_iff_of_isLocalization` reduces the goal to flatness
over `R/I`, and there `Ideal.smul_restrictScalars` identifies `N/(IA)N` with `N/IN`. -/
public theorem flat_quotient_map_of_isLocalization {R : Type*} [CommRing R] (T : Submonoid R)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization T A] (I : Ideal R) (N : Type*)
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (h : Module.Flat (R ⧸ I) (N ⧸ (I • (⊤ : Submodule R N)))) :
    Module.Flat (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) T)
      (A ⧸ I.map (algebraMap R A)) :=
    IsLocalization.of_surjective T A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (I.map (algebraMap R A))) Ideal.Quotient.mk_surjective rfl (by simp)
  let _ : Module (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    Module.compHom _ (algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)))
  have _ : IsScalarTower (R ⧸ I) (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower R (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
    refine IsScalarTower.of_algebraMap_smul fun r x => ?_
    calc (algebraMap R (R ⧸ I)) r • x
        = algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (algebraMap R (R ⧸ I) r) • x := rfl
      _ = algebraMap A (A ⧸ I.map (algebraMap R A)) (algebraMap R A r) • x := by
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      _ = algebraMap R A r • x := IsScalarTower.algebraMap_smul _ _ _
      _ = r • x := IsScalarTower.algebraMap_smul _ _ _
  rw [Module.flat_iff_of_isLocalization (A ⧸ I.map (algebraMap R A))
    (Algebra.algebraMapSubmonoid (R ⧸ I) T)]
  have hEq : Submodule.restrictScalars R (I.map (algebraMap R A) • (⊤ : Submodule A N))
      = I • (⊤ : Submodule R N) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (hEq ▸ Submodule.Quotient.restrictScalarsEquiv R
        (I.map (algebraMap R A) • (⊤ : Submodule A N))).symm)

end Stacks.Flatness

end
