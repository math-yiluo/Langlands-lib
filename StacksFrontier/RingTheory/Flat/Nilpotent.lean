module


import StacksCore.RingTheory.Nakayama
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Tactic.Continuity
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import StacksFrontier.RingTheory.Flat.LocalCriteria.TorAndNilpotentDescent
import StacksFrontier.RingTheory.Flat.TorCriterion.NilpotentIdeal
import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness over a nilpotent thickening

Results about a flat module and its reduction along a nilpotent, or merely an arbitrary,
thickening.

## Main results

* `flat_quotient_map_quotient`: flatness of `M ⧸ KM` over `R ⧸ K` passes to the further
  quotient by a second ideal `L`.
* `injective_lift_lsmul_of_rTensor_injective`: injectivity of the multiplication map
  `J ⊗ (M ⧸ LM) → M ⧸ LM` from injectivity of `J ⊗_R M → (R ⧸ L) ⊗_R M`.
* `Module.Flat.linearIndependent_and_span_eq_top_mkQ_comp_iff_of_isNilpotent`: a family in a
  flat module is an `R`-basis exactly when its reduction modulo a nilpotent ideal `I` is an
  `R ⧸ I`-basis of the reduction.
* `Module.Flat.iff_flat_quotient_and_isZero_Tor'_one`: the local criterion for flatness over a
  local ring with nilpotent maximal ideal: for a proper ideal `I`, `M` is flat over `R` exactly
  when `M/IM` is flat over `R/I` and `Tor₁^R(R/I, M) = 0`.
* `quotientMap_pow_bijective_of_flat`: for a flat algebra, an isomorphism modulo an ideal
  induces isomorphisms modulo all its powers.

## References

* [StacksProject 0584](https://stacks.math.columbia.edu/tag/0584)
* [StacksProject 051F](https://stacks.math.columbia.edu/tag/051F)
* [StacksProject 051K](https://stacks.math.columbia.edu/tag/051K)
-/

@[expose] public section

open TensorProduct

end

/-!
# Bases of a flat module modulo a nilpotent ideal

Let `R` be a commutative ring, let `I ⊆ R` be a nilpotent ideal and let `M` be a flat `R`-module.
Then a family `(xₐ)` of elements of `M`, indexed by an arbitrary type, is an `R`-basis of `M` if
and only if the family of its reductions is an `R/I`-basis of `M/IM`; so over such a ring a basis
of a flat module may be read off its reduction, with no finiteness hypothesis on `M` or on the
index type.

## Main results

* `Module.Flat.linearIndependent_and_span_eq_top_mkQ_comp_iff_of_isNilpotent`: a family in a flat
  module is an `R`-basis if and only if its reduction modulo a nilpotent ideal is an `R/I`-basis of
  the reduced module.

## Implementation notes

The statement is made for an arbitrary nilpotent ideal of an arbitrary commutative ring; the case
of a local ring `(R, 𝔪)` with `𝔪` nilpotent is `I = IsLocalRing.maximalIdeal R`.

"Forms a basis" is spelled, on both sides, as the conjunction `LinearIndependent ∧ span … = ⊤`,
the hypotheses of `Module.Basis.mk`; the index type is arbitrary. Compare
`Module.IsLocalRing.linearCombination_bijective_of_flat`, the analogue for a finite module over an
arbitrary local ring.

`M/IM` is `M ⧸ I • (⊤ : Submodule R M)` with the `R/I`-action induced by the `R`-action, and the
reduction map is `Submodule.mkQ`. It agrees with `(R ⧸ I) ⊗[R] M` by
`TensorProduct.quotTensorEquivQuotSMul M I`, under which `1 ⊗ x` corresponds to the reduction
of `x`.

## References

* [Stacks Project, Tag 051F](https://stacks.math.columbia.edu/tag/051F)
-/

@[expose] public section

namespace Module.Flat

section Aux

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}

end Aux

universe u

/-! ### The local criterion over a local ring with nilpotent maximal ideal

Over a local ring `R` whose maximal ideal is nilpotent, `M` is flat over `R` if and only if, for a
proper ideal `I`, `M/IM` is flat over `R/I` and `Tor₁^R(R/I, M) = 0`. Here `Tor₁^R(R/I, M)` derives
the first variable (`Tor'`).
-/

end Module.Flat

/-! ### Flatness and bijectivity modulo an ideal and its powers -/

/-- Flatness descends to the quotients by an ideal of the base and its extension. -/
public theorem flat_quotient_map {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) :
    let : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    Module.Flat (R ⧸ I) (S ⧸ I.map (algebraMap R S)) := by
  let : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  exact Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv

end
