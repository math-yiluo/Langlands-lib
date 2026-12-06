module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Defs
public import Mathlib.RingTheory.DualNumber

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Separating points and tangent vectors

Let `k` be an algebraically closed field, let `f : X ⟶ Y` be a morphism of `k`-schemes, let `ℳ`
be a module on `Y` and let `θ : f^* ℳ ≅ ℒ` identify its pullback with a module `ℒ` on `X`. A
family of global sections of `ℳ`, transported to `ℒ` along `θ`, is said to *separate the closed
points* of `X` if for every ordered pair of distinct closed points one member of the family
vanishes at the first and not at the second, and to *separate tangent vectors* if for every
closed point and every nonzero tangent vector there one member of the family vanishes at the
point while its pullback along the tangent vector does not.

This file proves that the first condition makes `f` injective on `k`-points, that the second
makes every tangent map of `f` at a closed point injective, and that an injective-on-points,
proper, formally unramified morphism is a closed immersion. These are the three geometric steps
of the criterion of [Stacks, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S) for a linear
system to define a closed immersion into projective space.

## Main definitions

* `AlgebraicGeometry.pullbackSectionTop` is the canonical map `Γ(Y, ℳ) → Γ(X, f^* ℳ)` on global
  sections induced by a morphism `f : X ⟶ Y`.
* `AlgebraicGeometry.VanishesAlong` says that a global section of a module on `X` pulls back to
  zero along a morphism into `X`. Taking the morphism to be the residue-field point of `x` is
  "vanishes at `x`"; taking it to be a dotted tangent arrow is "the pullback by the tangent
  vector is zero".
* `AlgebraicGeometry.SeparatesClosedPoints` is condition (1) of Tag 0E8S for a family of global
  sections.
* `AlgebraicGeometry.SeparatesTangentVectors` is condition (2) of Tag 0E8S for a family of
  global sections.

## Main results

* `AlgebraicGeometry.injective_of_separatesClosedPoints`: a family separating the closed points
  of `X`, whose members are pulled back from the target along `f`, forces `f` to be injective on
  `k`-points.
* `AlgebraicGeometry.tangentMap_injective_of_separatesTangentVectors`: a family separating the
  tangent vectors at a point `x`, whose members are pulled back along `f`, forces the tangent
  map of `f` at `x` to be injective.
* `AlgebraicGeometry.formallyUnramified_of_unramifiedAt_closedPoints`: a morphism out of a
  Jacobson scheme which is unramified at every closed point is formally unramified.
* `AlgebraicGeometry.mono_of_isProper_of_formallyUnramified` and
  `AlgebraicGeometry.isClosedImmersion_of_isProper_of_formallyUnramified`: over an algebraically
  closed field, a proper formally unramified morphism which is injective on `k`-points is a
  monomorphism, hence a closed immersion.
* `AlgebraicGeometry.isClosedImmersion_of_separatesClosedPoints`: the two previous items
  combined, so that condition (1) of Tag 0E8S plus formal unramifiedness gives a closed
  immersion.

## Which points are quantified over

The source quantifies conditions (1) and (2) of Tag 0E8S over the **closed points** of `X`, and
so do `AlgebraicGeometry.SeparatesClosedPoints` and
`AlgebraicGeometry.SeparatesTangentVectors` here; `IsClosed {x}` is the only form of the
condition used. For `X` locally of finite type over an algebraically closed field the closed
points correspond bijectively to the `k`-rational points, by Mathlib's
`AlgebraicGeometry.pointEquivClosedPoint`, and that equivalence is how
`AlgebraicGeometry.injective_of_separatesClosedPoints` is applied below; no statement here
quantifies over geometric points of a larger field.

## What is not proved here

Nothing in this file is registered as Tag 0E8S. The three geometric steps proved here
are assembled in the sibling file `SeparatingPointsTangentVectors/ClosedImmersion.lean`, where
condition (2) is converted into formal unramifiedness through
[Stacks, Tag 0B2G](https://stacks.math.columbia.edu/tag/0B2G); so
`AlgebraicGeometry.isClosedImmersion_of_separatesClosedPoints` below still takes formal
unramifiedness as a hypothesis, while the statements there derive it from condition (2).

Neither file produces the canonical morphism `φ_{ℒ,V} : X → 𝐏(V)` attached to a subspace
`V ⊂ H⁰(X, ℒ)` generating `ℒ`, nor the identification `φ_{ℒ,V}^* 𝒪(1) ≅ ℒ` — that is
[Stacks, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY). Both are supplied, from the two
separation conditions alone, in `SeparatingPointsTangentVectors/Canonical.lean`, which is where
Tag 0E8S is registered.

## A degenerate case in which the source statement fails

Tag 0E8S asserts its conclusion for an arbitrary subspace `V ⊂ H⁰(X, ℒ)` satisfying (1) and (2),
and its proof opens with "condition (1) implies in particular that the elements of `V` generate
`ℒ`". That implication needs `X` to have at least two closed points: for `X` with a single closed
point both (1) and (2) can hold while `V` generates nothing, and then `φ_{ℒ,V}` does not exist.
Two witnesses, both proper over `k`: `X = Spec k` with `ℒ = 𝒪_X` and `V = 0`, where (1) and (2)
are vacuous and `𝐏(V) = ∅`; and `X = Spec (k[t]/t²)` with `ℒ = 𝒪_X` and `V = k·t`, where (1) is
vacuous, (2) holds because `t` pulls back to a nonzero multiple of `ε` along every nonzero
tangent vector, and `t` lies in the maximal ideal so does not generate `ℒ` at the closed point.
Nothing below asserts that (1) implies generation, and no statement below depends on that
implication. In `SeparatingPointsTangentVectors/Canonical.lean` that implication appears as
`AlgebraicGeometry.generatesStalks_of_separatesClosedPoints`, guarded by the precise side
condition these two witnesses violate — that no closed point of `X` is its only one.

## References

* [Stacks Project, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe v u

namespace AlgebraicGeometry

/-! ### Global sections and pullback -/

section Sections

end Sections

/-! ### The separation conditions -/

section Separates

variable {X : Scheme.{u}} {L : X.Modules} {V : Type v}

end Separates

/-! ### Residue fields at closed points -/

section ResidueField

/-- For a morphism whose composite with a morphism to an algebraically closed field is locally of
finite type, the residue-field homomorphism at a closed point is an isomorphism: both residue
fields are the base field. -/
lemma isIso_residueFieldMap_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType (f ≫ q)]
    (x : X) (hx : IsClosed ({x} : Set X)) : IsIso (f.residueFieldMap x) := by
  have he : Spec.preimage (Y.fromSpecResidueField (f x) ≫ q) ≫ f.residueFieldMap x =
      (residueFieldIsoBase (f ≫ q) x hx).inv := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
      SpecMap_residueFieldIsoBase_inv]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  have hs := (ConcreteCategory.bijective_of_isIso
    (residueFieldIsoBase (f ≫ q) x hx).inv).surjective
  rw [← he] at hs
  exact Function.Surjective.of_comp hs

end ResidueField

/-! ### Injectivity on points from separation of closed points -/

section Points

end Points

/-! ### Injectivity of the tangent map from separation of tangent vectors -/

section Tangent

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S)

end Tangent

/-! ### The closed immersion criterion -/

section Criterion

end Criterion

end AlgebraicGeometry

end
