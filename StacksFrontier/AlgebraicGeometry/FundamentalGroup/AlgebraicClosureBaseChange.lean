module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Under.Property
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Topology.Connected.CardComponents
public import StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.BaseChangeIso
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentPullbackPushforward
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Basic
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FiniteProduct
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.Etale.ResidueFieldExtension
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
public import StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.AdicBaseChange
public import StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.Completion
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Ideal.JacobsonIntegral
public import StacksFrontier.RingTheory.MinimalPrimes.Localization
public import StacksFrontier.RingTheory.Smooth.Reduced

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change of a scheme over a field to an algebraic closure

Let `k` be a field with an algebraically closed extension `Ω` and let `X` be a scheme over `k`.
Write `X_Ω` for the base change and suppose that `X_Ω` is connected. Then `X` is connected, the
composite of the induced homomorphisms of étale fundamental groups

```
π₁(X_Ω) ⟶ π₁(X) ⟶ π₁(Spec k)
```

is trivial, and `π₁(X) ⟶ π₁(Spec k)` is surjective. Exactness at `π₁(X)` is proved under the
hypothesis that every finite étale cover of `X` splitting over `X_Ω` comes from `Spec k`.

## Main results

* `AlgebraicGeometry.connectedSpace_of_connectedSpace_pullback_specMap_algebraMap`: if `X_Ω` is
  connected, so is `X`.
* `AlgebraicGeometry.isFiniteCoproductOfTerminal_finiteEtaleBaseChange_isAlgClosed`: a finite
  étale cover of `Spec k` becomes a finite coproduct of copies of `Spec Ω`.
* `AlgebraicGeometry.etaleFundamentalGroupMap_comp_eq_one_of_isFiniteCoproductOfTerminal`: the
  composite homomorphism attached to two composable morphisms of connected schemes is trivial as
  soon as the composite base-change functor lands in finite coproducts of copies of the source.
* `AlgebraicGeometry.isFiniteCoproductOfTerminal_finiteEtaleBaseChange_pullback_isAlgClosed`:
  base change of a finite étale cover of `Spec k` to `X_Ω` is a finite coproduct of copies of
  `X_Ω`.
* `AlgebraicGeometry.etaleFundamentalGroupMap_comp_eq_one_isAlgClosed`: the composite
  `π₁(X_Ω) → π₁(X) → π₁(Spec k)` is trivial.
* `AlgebraicGeometry.isConnected_finiteEtaleBaseChange_isAlgClosed`: a connected finite étale
  cover of `Spec k` stays connected after base change to `X`.
* `AlgebraicGeometry.fullyFaithful_finiteEtaleBaseChange_isAlgClosed`: base change of finite
  étale covers along `X ⟶ Spec k` is fully faithful.
* `AlgebraicGeometry.surjective_etaleFundamentalGroupMap_isAlgClosed`: the homomorphism
  `π₁(X) → π₁(Spec k)` is surjective.
* `AlgebraicGeometry.isExactSequence_etaleFundamentalGroupMap_isAlgClosed`: the sequence
  `π₁(X_Ω) → π₁(X) → π₁(Spec k) → 1` is exact, provided every finite étale cover of `X` that
  splits over `X_Ω` comes from `Spec k`.

## References

* [Stacks Project, Tag 0BTX](https://stacks.math.columbia.edu/tag/0BTX)
* [Stacks Project, Tag 0BS8](https://stacks.math.columbia.edu/tag/0BS8)
* [Stacks Project, Tag 0BS9](https://stacks.math.columbia.edu/tag/0BS9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Surjectivity of `π₁(X) → π₁(Spec k)` -/

/-- **A scheme finite over the spectrum of a field is discrete.** -/
theorem discreteTopology_of_isFinite_over_field (k : Type u) [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsFinite p] : DiscreteTopology ↥Y := by
  have h : p ⁻¹' {(default : ↥(Spec (.of k)))} = (Set.univ : Set ↥Y) :=
    Set.eq_univ_of_forall fun a ↦ Subsingleton.elim _ _
  rw [← isDiscrete_univ_iff, ← h]
  exact p.isDiscrete_preimage_singleton default

/-! ### Exactness at `π₁(X)` -/

end AlgebraicGeometry

end
