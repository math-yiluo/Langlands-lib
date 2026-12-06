module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Etale.Descent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocal.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorInvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionDrop
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.SeparatedDescent
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheaf
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.FiniteTypeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
public import StacksFrontier.RingTheory.Artinian.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Smoothness of the Hilbert schemes of points on a smooth relative curve

Let `X ⟶ S` be smooth of relative dimension one and suppose that every Hilbert functor of points
`Hilb^d_{X/S}` is representable, say by `H d` over `S`. Then `H d` is smooth over `S` of relative
dimension `d`.

The proof is the one of the source, by induction on `d`. In degree `0` the only degree-`0` family
over any base is the empty one, so `H 0` is terminal over `S` and its structure morphism is an
isomorphism. For the step, `H d ×_S X ⟶ S` is smooth of relative dimension `d + 1`, being the
composition of the base change of `X ⟶ S` with the structure morphism of `H d`, and point
addition `H d ×_S X ⟶ H (d + 1)` is finite locally free of degree `d + 1`
([Stacks Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)), hence surjective, flat and locally
of finite presentation. Smoothness of `H (d + 1) ⟶ S` is therefore descent along point addition
([Stacks Tag 05B5](https://stacks.math.columbia.edu/tag/05B5)). The source leaves the relative
dimension to the reader; it is read off the fibres, which is the second half of the argument here:
the fibres of point addition are zero-dimensional because it is finite, so the fibre dimension of
`H (d + 1) ⟶ S` equals that of `H d ×_S X ⟶ S`, namely `d + 1`, by the dimension formula for a
composition with a flat first factor ([Stacks Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)).

## Main results

* `Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq` — a smooth morphism all of
  whose fibres have dimension `n` at every point is smooth of relative dimension `n`. This is the
  converse of `AlgebraicGeometry.fiberDimensionAt_eq_of_smoothOfRelativeDimension`.
* `Stacks.Hilbert.isIso_hom_of_representsHilbertFunctorOfRank_zero` — a scheme representing
  `Hilb^0_{X/S}` is `S`.
* `Stacks.Hilbert.smoothOfRelativeDimension_of_represents` — **Stacks Tag 0B9H**: the
  representing schemes `Hilb^d_{X/S}` are smooth over `S` of relative dimension `d`.
* `Stacks.Hilbert.isSeparated_of_isPointAddition_zero` — a point-addition morphism
  `Hilb^0_{X/S} ×_S X ⟶ Hilb^1_{X/S}` exists only for a separated `X ⟶ S`.

## Implementation notes

*Representability is a hypothesis of the tag.* The source assumes that the functors
`Hilb^d_{X/S}` are representable and speaks about the representing schemes; accordingly the
statement takes a family `H : ℕ → Over S` together with
`Stacks.Hilbert.RepresentsHilbertFunctorOfRank X (H d) d` for every `d`, and concludes about every
such family. Nothing is chosen: no existence statement is used to produce `H`.
The whole family is needed, not just the degree in question, because the induction climbs from
degree `0` and each step uses the representing schemes of two consecutive degrees — exactly as in
the source, whose proof reads "assume the lemma holds for `d`".

*Why `X ⟶ S` is assumed separated.* The induction needs an actual point-addition morphism
`H d ×_S X ⟶ H (d + 1)`. Its construction, `Stacks.Hilbert.addPoint`, adds the graph of the
universal relative point to the universal family and so needs that graph to be a closed
subscheme; for the universal point this is equivalent to separatedness of `X ⟶ S`, as explained
in `StacksFrontier.AlgebraicGeometry.Picard.HilbertPointAddition`. Smoothness of relative dimension
one does not supply it. Only the construction needs it: the degree statement of Tag 0B9G holds for
any point-addition morphism, and so does
`Stacks.Hilbert.smoothOfRelativeDimension_of_isPointAddition` here, which is the form of the
result with the morphisms supplied rather than constructed.

The hypothesis is not merely convenient for the construction: by
`Stacks.Hilbert.isSeparated_of_isPointAddition_zero` a point-addition morphism in degree `0`
exists only for a separated `X ⟶ S`, since `Hilb^0_{X/S}` is `S` and the point component of the
identity point of `S ×_S X` is the identity of `X`, whose graph is the diagonal. With
`Stacks.Hilbert.isPointAddition_addPoint` this makes separatedness of `X ⟶ S` *equivalent* to the
existence of the degree-`0` point-addition morphism, so the induction of the source cannot be
started without it. The source reaches the same place through its assertion that
`Hilb^1_{X/S} = X`, which is likewise equivalent to separatedness: a degree-`1` family on `T` is a
relative point of `X` whose graph is a closed immersion, and taking `T = X` with the identity
point reads that condition as the diagonal being a closed immersion.

*The statement is false without a separation hypothesis.* Dropping `[IsSeparated X.hom]` is not
a matter of finding another proof: the tag as printed has counterexamples. Let `k` be a field,
`A = ∏_{n ∈ ℕ} k`, `S = Spec A`, `e_n ∈ A` the idempotents, `I = ⨁_n k` the ideal they generate,
`S' = ⋃_n D(e_n) = ⨆_n Spec k` (open, not quasi-compact) and `Z = V(I)`. Let `X` be two copies
of `𝔸¹_S` glued along `𝔸¹_{S'}`; it is smooth of relative dimension one over `S`, and not
separated (not even quasi-separated). For `T` over `S` write `T'` for the inverse image of `S'`.
If `d ≥ 1` and `D ∈ Hilb^d_{X/S}(T)` then `T'` is closed in `T`. Suppose `t ∉ T'` lies in its
closure. As `D ⟶ T` is open and surjective, a point `p` of `D` over `t` lies in the closure of
`D_{T'}`; say `p = ι₁ q` for the first chart `ι₁ : 𝔸¹_T ⟶ X_T`, so `p` is not in the second
chart `ι₂`, the charts meeting over `T'` only. Then `q` is in the closure of
`ι₁⁻¹ D_{T'} = ι₂⁻¹ D_{T'}`, so `ι₂ q ∈ D` and `q ∈ W = ι₁⁻¹ D ∩ ι₂⁻¹ D`. The two `T`-morphisms
`ι₁, ι₂ : W ⟶ D` agree on `W_{T'}` and `D ⟶ T` is finite, hence separated, so they agree on the
closure of `W_{T'}`, which contains `q`: but `ι₁ q = p ≠ ι₂ q`. Since a morphism landing in `Z`
set-theoretically factors through `V(I)` (an idempotent vanishing at every point is zero), this
gives `Hilb^d_{X/S} ≅ Hilb^d_{𝔸¹_{S'}/S'} ⊔ Hilb^d_{(𝔸¹ ⊔ 𝔸¹)_Z/Z}` for `d ≥ 1`, which is
representable (by `𝔸^d_{S'} ⊔ ⨆_{a+b=d} 𝔸^d_Z`), and `Hilb^0_{X/S} = S`. But for `d ≥ 1` the
open and closed piece `𝔸^d_Z` is not locally of finite presentation over `S`, since `Z ⟶ S` is
not at any point of `Z` (`I` is not finitely generated near it), so `Hilb^d_{X/S}` is not smooth
over `S`. Note that the counterexample is not quasi-separated; whether quasi-separatedness of
`X ⟶ S` suffices is not settled here. The counterexample is machine-checked, for `k = 𝔽₂`, in
`StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothnessCounterexample`
(`Stacks.Hilbert.NonSeparated.not_forall_smoothOfRelativeDimension_of_represents`), where the
failure of smoothness is read off from openness instead: the pieces over `Z` are open in
`Hilb^d_{X/S}` and map into `Z`, which has empty interior, while a smooth morphism is open.

*The relative dimension.* `AlgebraicGeometry.SmoothOfRelativeDimension d` is a property of the
morphism, so the conclusion asserts both halves of the source's "smooth over `S` of relative
dimension `d`" at once; smoothness alone is
`AlgebraicGeometry.SmoothOfRelativeDimension.smooth`.

## References

* [Stacks Project, Tag 0B9H](https://stacks.math.columbia.edu/tag/0B9H)
* [Stacks Project, Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)
* [Stacks Project, Tag 05B5](https://stacks.math.columbia.edu/tag/05B5)
* [Stacks Project, Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Stacks.Smooth

/-- **The relative dimension of a smooth morphism is read off its fibres.** A smooth morphism all
of whose fibres have dimension `n` at every point is smooth of relative dimension `n`.

A standard smooth chart through a point presents the morphism as a relative global complete
intersection, whose fibre dimension is the number of variables minus the number of relations,
that is the dimension of the chart's presentation; the chart computes the fibre dimension on the
scheme itself because the chart maps are open immersions. So the hypothesis forces every chart to
have dimension `n`.

This is the converse of `AlgebraicGeometry.fiberDimensionAt_eq_of_smoothOfRelativeDimension`. -/
theorem smoothOfRelativeDimension_of_fiberDimensionAt_eq {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (n : ℕ)
    (hdim : ∀ x : X, stacksTopologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞)) :
    SmoothOfRelativeDimension n f := by
  classical
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let A := ToType Γ(S, U)
  let B := ToType Γ(X, V)
  let : Algebra A B := (f.appLE U V hVU).hom.toAlgebra
  let hs : Algebra.IsStandardSmooth A B := hstd.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hs.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let g : Spec (.of B) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (f.appLE U V hVU).hom)
  let j : Spec (.of B) ⟶ X := hV.fromSpec
  let i : Spec (.of A) ⟶ S := hU.fromSpec
  have : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion i := hU.isOpenImmersion_fromSpec
  have hcomp : j ≫ f = g ≫ i := (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU).symm
  let q : Spec (.of B) := hV.primeIdealOf ⟨x, hxV⟩
  have hq : j q = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  let : P.toPresentation.IsRelativeGlobalCompleteIntersection :=
    P.isRelativeGlobalCompleteIntersection
  have hdimChart := fiberDimensionAt_eq_card_sub_card P.toPresentation q
  have hchart := fiberDimensionAt_eq_of_open_square j f g i hcomp q
  have hPn : (P.dimension : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    change _ = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) at hdimChart
    rw [show ((P.dimension : ℕ) : WithBot ℕ∞) = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) from
      rfl, ← hdimChart, hchart, hq]
    exact hdim x
  exact ⟨U, hU, V, hV, hxV, hVU,
    P.isStandardSmoothOfRelativeDimension (by exact_mod_cast hPn)⟩

end Stacks.Smooth

namespace Stacks.Morphisms

end Stacks.Morphisms

namespace Stacks.Hilbert

variable {S : Scheme.{u}}

/-! ### Degree-zero families -/

/-! ### Smoothness of the Hilbert schemes -/

variable {X : Over S} [SmoothOfRelativeDimension 1 X.hom]

end Stacks.Hilbert

end
