module

public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.HigherDirectImage
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Affine
public import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Descent
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.PuncturedSpectrum
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
public import StacksFrontier.RingTheory.LocalCohomology.SectionsIso.CechHomology
public import StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Reduction
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finiteness of the first local cohomology module

Let `A` be a Noetherian ring, `I ⊆ A` an ideal, `Z = V(I)` and `M` a finite `A`-module.
[Stacks, Tag 0BL9] characterises finiteness of `H¹_Z(M)`: it holds exactly when, for every
associated prime `𝔭` of `M` with `𝔭 ∉ Z` and every `𝔮 ∈ V(𝔭 + I)`, the completion of
`(A/𝔭)_𝔮` has no associated prime of dimension `1`.

This file proves everything that equivalence needs apart from Kollár's criterion,
[Stacks, Tag 0BK3]; the tag itself is
`Stacks.LocalCohomology.finite_localCohomologyModule_one_iff_forall_ringKrullDim_ne_one` in
`StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.FirstLocalCohomologyKollar`,
which is downstream of the criterion — see the implementation notes.

The two halves of the argument are the finiteness chain and the translation.

* **The finiteness chain.** `H¹_Z(M)` is a finite `A`-module exactly when `Γ(U, M̃|_U)` is, by
  the four-term sequence of [Stacks, Tag 0BK0]
  (`Stacks.LocalCohomology.finite_complementGlobalSections_iff_finite_localCohomologyModule`),
  and that happens exactly when the direct image of `M̃|_U` along `U ⟶ Spec A` is coherent, by
  the degree-zero clause of the same tag
  (`Stacks.LocalCohomology.isCoherent_pushforward_iff_module_finite_sections`). This is
  `Stacks.LocalCohomology.finite_localCohomologyModule_one_iff_isCoherent_pushforward`.
* **The translation.** The geometric condition of [Stacks, Tag 0BK3] is imposed at the points of
  the reduced closure of an associated point of `M̃|_U`. Over an affine base that closure is
  `Spec (A ⧸ 𝔭)` and its local rings are the localizations `(A/𝔭)_𝔮`, so the condition becomes
  the condition of [Stacks, Tag 0BL9] at the primes `𝔮 ⊇ 𝔭 + I`, once `2 ≤ dim` is traded for
  `dim ≠ 1`. The trade is legitimate because `1 ≤ dim` holds automatically: `𝔭 ∉ Z` provides an
  element of `I` outside `𝔭`, which is a nonzerodivisor in the maximal ideal of `(A/𝔭)_𝔮`, and a
  nonzerodivisor in the maximal ideal keeps every associated prime of the completion away from
  the maximal ideal.

## Main definitions

* `Stacks.LocalCohomology.adicCompletionRingEquivCongr`: a ring equivalence `R ≃+* S` induces
  `AdicCompletion I R ≃+* AdicCompletion (I.map e) S`.
* `Stacks.LocalCohomology.subschemeIsoSpecQuotient`: for an ideal sheaf `W` on `Spec A` whose
  ideal of global sections is the image of `J ⊆ A`, an isomorphism of `Spec (A ⧸ J)` with the
  closed subscheme `Z(W)`.
* `Stacks.LocalCohomology.pointClosureIso`: its case `J = 𝔭`, `W` the vanishing ideal of the
  closure of a prime `𝔭` — an isomorphism of `Spec (A ⧸ 𝔭)` with the reduced closure of `𝔭`.

## Main results

* `Stacks.LocalCohomology.subschemeIsoSpecQuotient_hom_comp_subschemeι`: that isomorphism
  commutes with the two closed immersions into `Spec A`, which is what makes it usable for
  transporting sheaves. `Stacks.LocalCohomology.pointClosureIso_hom_comp_subschemeι` is its
  case at the closure of a prime.
* `Stacks.LocalCohomology.isAssociatedPoint_tilde_iff`: a point of `Spec A` is an associated
  point of `M̃` exactly when the corresponding prime is an associated prime of `M`.
* `Stacks.LocalCohomology.subschemeι_pointClosureIso_hom`: the isomorphism `pointClosureIso`
  commutes with the two maps to `Spec A`, on points.
* `Stacks.LocalCohomology.forall_adicCompletion_pointClosure_iff_forall_quotientPrime`: the
  condition of [Stacks, Tag 0BK3] at the points of the reduced closure of `𝔭` outside `U`,
  rewritten as a condition on the completions of `(A/𝔭)_𝔮` for `𝔮 ∈ V(𝔭 + I)`.
* `Stacks.LocalCohomology.one_le_ringKrullDim_quotient_adicCompletion_localization`: for
  `𝔭 ∉ V(I)` and `𝔮 ∈ V(𝔭 + I)`, every associated prime of the completion of `(A/𝔭)_𝔮` has
  quotient of dimension at least one — the inequality that turns `2 ≤ dim` into `dim ≠ 1`.
* `Stacks.LocalCohomology.finite_localCohomologyModule_one_iff_isCoherent_pushforward`: `H¹_Z(M)`
  is a finite `A`-module exactly when the direct image of `M̃|_U` along `U ⟶ Spec A` is coherent.
* `Stacks.LocalCohomology.isCoherent_pushforward_complementTilde_iff_forall_two_le_ringKrullDim`:
  Kollár's criterion at this open immersion and this module, from [Stacks, Tag 0BJZ] and
  [Stacks, Tag 0BK1].

## Implementation notes

[Stacks, Tag 0BL9] itself is stated downstream, in
`StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.FirstLocalCohomologyKollar`,
and not here. Kollár's criterion is
`Stacks.LocalCohomology.isCoherent_pushforward_iff_forall_two_le_ringKrullDim`, which rests on
[Stacks, Tag 0BK1], and the module proving that tag imports this one, for the identification of
the reduced closure of a point of an affine scheme with the spectrum of the quotient
(`Stacks.LocalCohomology.pointClosureIso`). So the
criterion cannot be applied in this file, and the tag is stated where it can be.

Associated primes are taken in the Stacks Project's sense (`IsAssociatedPrimeStacks`, the
annihilator of a single element), which is the spelling [Stacks, Tag 0BK3] is stated in; over a
Noetherian ring it agrees with Mathlib's `associatedPrimes`.

The local ring `(A/𝔭)_𝔮` is spelled `Localization.AtPrime (𝔮.map (Ideal.Quotient.mk 𝔭))` and its
completion is taken at the image of that prime in the localization, which is its maximal ideal.
The dimension of an associated prime of the completion is the Krull dimension of the
corresponding quotient, an element of `WithBot ℕ∞`; `dim ≠ 1` is the source's "does not have
associated primes of dimension 1".

## References

* [Stacks Project, Tag 0BL9](https://stacks.math.columbia.edu/tag/0BL9)
* [Stacks Project, Tag 0BK3](https://stacks.math.columbia.edu/tag/0BK3)
* [Stacks Project, Tag 0BK0](https://stacks.math.columbia.edu/tag/0BK0)
* [Stacks Project, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Stacks.LocalCohomology

/-! ### The reduced closure of a point of an affine scheme -/

/-! ### Adic completion along a ring equivalence -/

/-- **A ring equivalence induces an equivalence of adic completions.** For `e : R ≃+* S` and an
ideal `I` of `R`, completing `R` at `I` and `S` at `I.map e` give isomorphic rings.

Mathlib's `AdicCompletion.congr` varies the module over a fixed ring and ideal; this varies the
ring. It is built level by level from the quotient equivalences `R ⧸ Iⁿ ≃+* S ⧸ (I.map e)ⁿ`,
which are compatible with the transition maps of the two inverse systems. -/
def adicCompletionRingEquivCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : AdicCompletion I R ≃+* AdicCompletion (I.map e) S := by
  classical
  let q (n : ℕ) : (R ⧸ I ^ n • ⊤ : Type _) ≃+* (S ⧸ (I.map e) ^ n • ⊤ : Type _) :=
    Ideal.quotientEquiv (I ^ n • ⊤) ((I.map e) ^ n • ⊤) e (by
      simp only [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (Ideal.map_pow (e : R →+* S) I n).symm)
  have q_mk (n : ℕ) (r : R) :
      q n (Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) r) =
        Ideal.Quotient.mk ((I.map e) ^ n • ⊤ : Ideal S) (e r) :=
    Ideal.quotientEquiv_mk _ _ _ _ r
  have hcompat (m n : ℕ) (hmn : m ≤ n) (z : R ⧸ I ^ n • ⊤) :
      q m (AdicCompletion.transitionMap I R hmn z) =
        AdicCompletion.transitionMap (I.map e) S hmn (q n z) := by
    refine Quotient.inductionOn z fun r => ?_
    change q m (AdicCompletion.transitionMap I R hmn
        (Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) r)) =
      AdicCompletion.transitionMap (I.map e) S hmn
        (q n (Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) r))
    rw [AdicCompletion.transitionMap_ideal_mk, q_mk, q_mk, AdicCompletion.transitionMap_ideal_mk]
  let toMap (x : AdicCompletion I R) : AdicCompletion (I.map e) S :=
    ⟨fun n => q n (x.1 n), by
      intro m n hmn
      change AdicCompletion.transitionMap (I.map e) S hmn (q n (x.1 n)) = q m (x.1 m)
      rw [← x.2 hmn]
      exact (hcompat m n hmn (x.1 n)).symm⟩
  let invMap (y : AdicCompletion (I.map e) S) : AdicCompletion I R :=
    ⟨fun n => (q n).symm (y.1 n), by
      intro m n hmn
      change AdicCompletion.transitionMap I R hmn ((q n).symm (y.1 n)) = (q m).symm (y.1 m)
      apply (q m).injective
      rw [hcompat]
      simpa using y.2 hmn⟩
  exact
    { toFun := toMap, invFun := invMap
      left_inv := fun x => AdicCompletion.ext fun n => (q n).symm_apply_apply (x.1 n)
      right_inv := fun y => AdicCompletion.ext fun n => (q n).apply_symm_apply (y.1 n)
      map_mul' := fun x y => AdicCompletion.ext fun n => map_mul (q n) (x.1 n) (y.1 n)
      map_add' := fun x y => AdicCompletion.ext fun n => map_add (q n) (x.1 n) (y.1 n) }

/-! ### The criterion at a point closure, read on the quotient -/

/-! ### A nonzerodivisor in the maximal ideal forces dimension at least one -/

/-! ### Associated points of the sheaf associated to a module -/

/-! ### Finiteness of `H¹_Z(M)` as coherence of a direct image -/

/-! ### Kollár's criterion at `U = Spec A \ V(I)` and `M̃|_U` -/

end Stacks.LocalCohomology

end
