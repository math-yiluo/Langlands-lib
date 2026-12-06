module

public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.FrameSections
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularFlatRingMap
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.RelativeFlatness
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeEffectiveCartier
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.SpreadingOut
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleComponents
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.Topology.Sheaves.Modules.StalkTensorRing
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.PrimeDivisorDimension
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.RingTheory.OrderOfVanishing.Norm
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flat pullback of a principal divisor

Let `C = (S, δ)` be the base situation of chapter 42 of the Stacks Project, let `X` and `Y` be
schemes locally of finite type over `S` with `Y` integral of delta-dimension `k`, and let
`f : X ⟶ Y` be flat of constant relative dimension `r`. For a nonzero rational function `g` on
`Y` the flat pullback of the principal divisor of `g` is

  `f^* div_Y(g) = ∑_j n_j i_{j,*} div_{X_j}(g ∘ f|_{X_j})`

as `(k + r - 1)`-cycles on `X`, where the sum runs over the irreducible components `X_j` of `X`
taken with their reduced structure, `i_j : X_j ⟶ X` is the inclusion and `n_j` is the
multiplicity of `X_j` in `X`.

## Main results

* `Stacks.Chow.flatPullback_principalDivisor_eq_sum_components` — **Stacks 0EPH**: the
  componentwise formula, read coefficientwise at each point of `X`.
* `Stacks.Chow.flatPullbackWeight_eq_length_quotient_extendedMaximalIdeal` — the flat pullback
  multiplicity at a point is the colength of the extended maximal ideal of the point below it.
* `Stacks.Chow.coheight_eq_one_of_relativeDimension_eq_sub_one` — on a scheme whose components
  all have relative dimension `n` at their generic points, relative dimension `n - 1` means
  codimension one.
* `Stacks.Chow.ord_div_algebraMap_eq_length_sub` — the order of vanishing of a quotient of two
  elements of a local ring of codimension one is the difference of their colengths.

## Implementation notes

The formula is stated coefficientwise, because the irreducible components of a locally
Noetherian scheme need not form a finite set, so neither side is a finite sum of cycles; at a
fixed point of `X` only finitely many components contribute and the right hand side is a locally
finite sum.

A reduced irreducible component is written `Stacks.Chow.integralComponentAt` of its generic
point, which is the repository's name for the reduced induced structure on the closure of a
point; `Stacks.Chow.integralComponentAt_genericPoint_eq_vanishingIdeal` identifies it with the
vanishing ideal sheaf of the component as a closed subset. That each such component is integral,
dominates `Y` and has delta-dimension `k + r` are consequences of flatness rather than extra
hypotheses, and they appear in the statement as the named lemmas
`Stacks.Chow.isIntegral_integralComponentAt`,
`Stacks.Chow.isDominant_subschemeι_integralComponentAt_comp` and
`Stacks.Chow.schemeDeltaDimension_integralComponentAt_comp` rather than as assumptions.

The proof follows the source and splits into three cases at a point `x` of `X`. Away from
relative dimension `k + r - 1` both sides vanish, because both are `(k + r - 1)`-cycles. If `x`
lies over the generic point of `Y` both sides vanish again, since `g` is a unit in the local
ring there. Otherwise write `A = 𝒪_{Y, f x}` and `B = 𝒪_{X, x}`; then `A → B` is a flat local
homomorphism of Noetherian local rings, `A` is a one-dimensional domain, `B` is
one-dimensional, and writing `g = a / b` the identity to be proved becomes

  `length_A(A/aA) · length_B(B/m_A B) = ∑_i length_{B/q_i}(B/(a, q_i)) · length_{B_{q_i}}(B_{q_i})`

summed over the minimal primes `q_i` of `B`, and similarly for `b`. The left hand side is the
flat pullback coefficient, by the length formula of Stacks 02QG applied to the flat base change
`length_B(B/aB) = length_A(A/aA) · length_B(B/m_A B)`; the right hand side is the sum over the
components of `X` through `x`, which correspond one-to-one with the minimal primes of `B`.

## References

* [Stacks Project, Tag 0EPH](https://stacks.math.columbia.edu/tag/0EPH)
* [Stacks Project, Tag 02QG](https://stacks.math.columbia.edu/tag/02QG)
* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QP](https://stacks.math.columbia.edu/tag/02QP)
* [Stacks Project, Tag 02QT](https://stacks.math.columbia.edu/tag/02QT)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
* [Stacks Project, Tag 02R8](https://stacks.math.columbia.edu/tag/02R8)
* [Stacks Project, Tag 02RB](https://stacks.math.columbia.edu/tag/02RB)
* [Stacks Project, Tag 02RO](https://stacks.math.columbia.edu/tag/02RO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

universe u

namespace AlgebraicGeometry.IdealSheafData

/-! ### Stalks of ideal sheaves -/

end AlgebraicGeometry.IdealSheafData

namespace Stacks.Chow

/-- The generic point of an irreducible component is a generic point of that component. -/
private theorem isGenericPoint_genericPoint_component {T : Type*} [TopologicalSpace T]
    [QuasiSober T] (W : irreducibleComponents T) : IsGenericPoint W.2.1.genericPoint (W : Set T) :=
  W.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents (W : Set T) W.2)

/-! ### The reduced irreducible components of a scheme -/

/-! ### Points of codimension one -/

/-- Every point of a topological space lies on an irreducible component: the closure of the
point is irreducible, hence contained in a component. -/
theorem exists_mem_irreducibleComponents {T : Type*} [TopologicalSpace T] (z : T) :
    ∃ W : irreducibleComponents T, z ∈ (W : Set T) := by
  obtain ⟨W, hW, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({z} : Set T)) (isIrreducible_iff_closure.mpr isIrreducible_singleton)
  exact ⟨⟨W, hW⟩, hsub (subset_closure rfl)⟩

/-- If every irreducible component of `X` has relative dimension `n` at its generic point, then
no point of `X` has relative dimension exceeding `n`: a point is a specialization of the generic
point of a component containing it, and relative dimension drops strictly along a nontrivial
specialization. -/
theorem relativeDimension_le_of_forall_genericPoint (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] {n : ℤ}
    (hgen : ∀ W : irreducibleComponents X,
      relativeDimension C.dimensionFunction sX W.2.1.genericPoint = n)
    (z : X) : relativeDimension C.dimensionFunction sX z ≤ n := by
  obtain ⟨d, hd⟩ := relativeDimension_isDimensionFunction C.isUniversallyCatenary
    C.dimensionFunction sX
  rw [← hd z]
  obtain ⟨W, hzW⟩ := exists_mem_irreducibleComponents z
  have hηdim : d W.2.1.genericPoint = n := by rw [hd, hgen W]
  by_cases heq : W.2.1.genericPoint = z
  · rw [← heq]
    exact hηdim.le
  · have hlt := d.strictAnti_specializes
      ((isGenericPoint_genericPoint_component W).specializes hzW) heq
    omega

/-! ### Relative dimension along a morphism of bounded relative dimension -/

/-! ### The flat pullback multiplicity as a length -/

end Stacks.Chow

namespace AlgebraicGeometry

/-! ### Colengths under a flat local homomorphism -/

end AlgebraicGeometry

namespace Stacks.Chow

/-! ### Orders of vanishing as colength differences -/

/-! ### The principal divisor on a component, pushed forward -/

/-! ### Stacks 0EPH -/

section ComponentFormula

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
  (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFiniteType f]
  [Flat f] (hbase : f ≫ sY = sX) (r : ℕ) (hf : AlgebraicGeometry.RelativeDimension f r) {k : ℤ}
  (hY : schemeDeltaDimension C sY = (k : EInt))

end ComponentFormula

end Stacks.Chow

end
