module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring.Basic
public import StacksFrontier.Algebra.Homology.Resolution.Defs.ProjectiveResolution
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.BoundedAbove

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms out of K-projective complexes

Lifting and homotopy properties of K-projective complexes ([Stacks, Tag 0648], [Stacks, Tag 0649],
[Stacks, Tag 064A], [Stacks, Tag 064B], [Stacks, Tag 064D]) and the horseshoe lemma for
projective resolutions of complexes ([Stacks, Tag 064C]).
-/

section

/-!
# Projective resolutions of complexes, and morphisms out of K-projective complexes

Let `A` be an abelian category. A cochain complex `P` of `A` which is bounded above and consists
of projective objects is *K-projective*: every morphism from it to an acyclic complex is
null-homotopic. This file collects what such a `P` does, all of it dual to the K-injective
material of `StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution`.

First, a morphism `γ : P ⟶ K` out of a K-projective complex factors through any
quasi-isomorphism `α : L ⟶ K` up to homotopy. In the diagram

```text
  K  <--α--  L
  ^         ^
   \ γ     / β
     \    /
       P
```

the arrow `β` exists with `β ≫ α` homotopic to `γ`: the cone of `α` is acyclic and the
cohomological functor `Mor_{K(A)}(P, -)` kills it, so postcomposition with `α` is a bijection
`Mor_{K(A)}(P, L) → Mor_{K(A)}(P, K)`. When moreover the terms of `P` are projective and `α` is
an epimorphism in every degree the factorization holds on the nose: each component of the
homotopy factors through the epimorphism `α`, and subtracting the null homotopic map of that
family turns the homotopy into an equality. Bijectivity is injective as well as surjective, so
`β` is unique up to homotopy: two morphisms `β₁, β₂ : P ⟶ L` whose composites with `α` are
homotopic are themselves homotopic.

Secondly, morphisms out of a K-projective complex are the same in the homotopy and in the
derived category: the localization functor `Qh : K(A) ⥤ D(A)` induces a bijection
`Mor_{K(A)}(P, L) → Mor_{D(A)}(P, L)`, so no formal fraction `γ α⁻¹` is needed to describe one.
That property in fact characterizes K-projectivity, since a morphism from `P` to an acyclic `L`
dies in `D(A)`, where `L` is a zero object, hence is null-homotopic. Combined with truncation it
gives a vanishing theorem: if `P` is concentrated in degrees `≥ n` and `K` has no cohomology
above some `m < n`, then `Mor_{K(A)}(P, K) = Mor_{D(A)}(P, K) = 0`, because `K` is
quasi-isomorphic to `τ_{≤ m} K`, which vanishes in every degree `≥ n`.

Finally, resolutions can be chosen compatibly along a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of cochain complexes: given any projective resolution `π : P ⟶ X₃` of
the quotient, there are projective resolutions `π₁` of `X₁` and `π₂` of `X₂` fitting into a
short exact sequence `0 ⟶ P₁ ⟶ P₂ ⟶ P ⟶ 0` of resolving complexes with both squares commuting —
the resolution of the quotient may be the prescribed one. The middle term is the *twisted direct
sum* of `P₁` and `P` along a family `δ : Pⁿ ⟶ P₁ⁿ⁺¹`, the complex with terms `P₁ⁿ ⊞ Pⁿ` and
differential `(d, δ; 0, d)`: it is degreewise split, hence an extension of `P` by `P₁`. The
family `δ` is obtained from the defect `h ≫ d - d ≫ h` of a degreewise — not chainwise — lift `h`
of `π` along `X₂ ⟶ X₃`, which the projectivity of the terms of `P` supplies; the defect is
killed by `X₂ ⟶ X₃`, so it factors through `X₁`, and the strict factorization above lets it be
lifted through a degreewise epimorphic resolution of `X₁`. The resolution map `P₂ ⟶ X₂` is then
a quasi-isomorphism by the five lemma applied to the two long exact homology sequences.

## Main results

* `CochainComplex.IsKProjective.exists_lift_of_quasiIso`: a morphism out of a K-projective
  complex factors through a quasi-isomorphism, up to homotopy, and exactly under the extra
  hypotheses above.
* `CochainComplex.IsKProjective.nonempty_homotopy_of_comp_quasiIso`: that factorization is
  unique up to homotopy.
* `CochainComplex.isKProjective_iff_Qh_map_bijective`: `P` is K-projective if and only if `Qh`
  induces a bijection `Mor_{K(A)}(P, L) → Mor_{D(A)}(P, L)` for every object `L` of `K(A)`.
* `CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE`: no nonzero morphism, in
  `K(A)` or in `D(A)`, from a K-projective complex concentrated in degrees `≥ n` to a complex
  with no cohomology above `m < n`.
* `CochainComplex.exists_shortExact_isProjectiveResolution`: a short exact sequence of cochain
  complexes whose sub-object is bounded above, together with a prescribed projective resolution
  of its quotient, extends to a short exact sequence of projective resolutions.

## Implementation notes

Being K-projective is Mathlib's class `CochainComplex.IsKProjective`, which
`CochainComplex.isKProjective_of_projective` derives from `P.IsStrictlyLE d` (Mathlib's spelling
of `Pⁱ = 0` for `d < i`) together with `∀ n, Projective (P.X n)`. Every statement here is
therefore the source's for a complex bounded above with projective terms, and remains meaningful
for an unbounded K-projective complex; for a tag that is a generalization, never a weakening.
Being a quasi-isomorphism is the class `QuasiIso`. A `Homotopy` is data rather than a
proposition, so "commutes up to homotopy" is `Nonempty (Homotopy _ _)`, equivalently equality of
the images in `HomotopyCategory A (.up ℤ)`.

Two assertions of [Stacks 0649] are the two conjuncts of one theorem, with the hypotheses that
only the second uses attached to its own conjunct: boundedness of `P` is not among them, since a
homotopy `h : β ≫ α ≃ γ` has components `P.X i ⟶ K.X j` which lift through the epimorphisms
`α.f j` as soon as each `P.X i` is projective. Degreewise projectivity of `P` cannot be dropped
from the second part: over `ℤ`, with `P = K` the contractible complex `ℤ/2 --id--> ℤ/2` in
degrees `0, 1`, the degreewise surjective quasi-isomorphism `α : (ℤ --id--> ℤ) ⟶ K` admits no
`β` with `β ≫ α = 𝟙 K`, since `Hom(ℤ/2, ℤ) = 0`. Nor can K-projectivity be dropped from the
first: over `k[x]/(x²)` the unbounded acyclic complex `⋯ → R → R → ⋯` with differential `x`
consists of free modules but is not contractible.

[Stacks 064A] contracts the source's third arrow `γ : P ⟶ K` and its two homotopies
`βᵢ ≫ α ≃ γ` into the single hypothesis `Homotopy (β₁ ≫ α) (β₂ ≫ α)`; composing the first
homotopy with the inverse of the second gives it, and the source's form is recovered by taking
`γ := β₂ ≫ α`, so no generality is lost and `γ`, which the conclusion does not mention, is not
carried along as a dead hypothesis.

[Stacks 064B] is stated as an `iff`. Only the forward implication is the source's, and only it is
Mathlib's `CochainComplex.IsKProjective.Qh_map_bijective`; the converse is the content added
here, so that one name carries a characterization of K-projectivity rather than a second
spelling of an existing lemma. It is the K-projective form of [Stacks 070I] `(1) ↔ (3)`, and the
name mutates that of its Mathlib sibling `CochainComplex.isKProjective_iff_leftOrthogonal`. The
dual of the forward implication is [Stacks 05TG].

[Stacks 064D] replaces the source's distinguished triangle `(τ_{≤ n-1} K, K, τ_{≥ n} K)` by the
truncation itself: the third vertex is acyclic exactly because the first map is a
quasi-isomorphism, and `DerivedCategory.Q` inverts quasi-isomorphisms, so
`CochainComplex.ιTruncLE` alone does the work of the triangle together with the source's
[Stacks 0647] — itself subsumed by `CochainComplex.IsKProjective`. Its hypothesis
`Hⁱ(K) = 0` for `i ≥ n` is `K.IsLE m` for `m := n - 1`; as in Mathlib's
`DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective` the two bounds are kept as
separate variables with `m < n`, which applies without rewriting when a bound is given in
another form. `IsLE` is the *cohomological* condition, not the strict vanishing `IsStrictlyLE`
of the terms. Both halves of the source's chain of equalities of Hom-sets are stated: they are
equivalent given `P.IsKProjective`, by [Stacks 064B], which is how the source reads the first
equality, and both are kept so that the statement is the tag rather than half of it.

[Stacks 064C] is stated for a *given* projective resolution of the quotient, which is the
source's "we may assume `P₃ = P`"; the unqualified existence assertion of the source follows by
resolving the quotient with [Stacks 0646]. The source writes `Comp⁺(C)`, but a projective
resolution in the sense of [Stacks 0644] is a quasi-isomorphism from a complex bounded *above*,
so boundedness above is what is assumed, and only of the sub-object: no hypothesis on the other
two terms is used and none is imposed. The upper row is given by its components `P₁`, `P₂`, `i`,
`p` rather than as a morphism of short complexes, because that is what expresses `P₃ = P` on the
nose. Its middle term is built by hand as `twist`, a degreewise biproduct with a differential
twisted by a `1`-cocycle, rather than as `(CochainComplex.mappingCone δ)⟦-1⟧` to which it is
isomorphic: the construction needs the two morphisms `P₁ ⟶ P₂` and `P₂ ⟶ P` on the nose, with
the induced short exact sequence of complexes and no shift intervening.

Two general facts used below are absent from Mathlib and are private here:
`quasiIso_τ₂_of_shortExact`, the `τ₂` analogue of
`HomologicalComplex.HomologySequence.quasiIso_τ₃`, which unlike the variant in
`StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution` needs no hypothesis that
every degree have a predecessor and a successor; and
`hom_eq_zero_of_isStrictlyGE_of_isStrictlyLE`, that a morphism from a complex strictly `≥ n` to
one strictly `≤ m` vanishes when `m < n`.

## References

* [Stacks, Tag 0649](https://stacks.math.columbia.edu/tag/0649)
* [Stacks, Tag 064A](https://stacks.math.columbia.edu/tag/064A)
* [Stacks, Tag 064B](https://stacks.math.columbia.edu/tag/064B)
* [Stacks, Tag 064C](https://stacks.math.columbia.edu/tag/064C)
* [Stacks, Tag 064D](https://stacks.math.columbia.edu/tag/064D)
* [Stacks, Tag 0648](https://stacks.math.columbia.edu/tag/0648)
* [Stacks, Tag 05TF](https://stacks.math.columbia.edu/tag/05TF)

## Tags

K-projective complex, projective resolution, quasi-isomorphism, homotopy, derived category
-/

@[expose] public section

universe w v u u' v'

open CategoryTheory

section Homotopy

/-- Correcting a factorization by a null homotopic map. If `h` is a homotopy from `β ≫ α` to `γ`
and the family `hom` of morphisms `P.X i ⟶ L.X j` factors the components of `h` through `α`, i.e.
`hom i j ≫ α.f j = h.hom i j`, then subtracting the null homotopic map of `hom` from `β` turns
the homotopy into an equality: `(β - nullHomotopicMap hom) ≫ α = γ`.

Indeed postcomposition with `α` takes the null homotopic map of `hom` to the null homotopic map
of `fun i j => hom i j ≫ α.f j`, which is that of `h.hom` by hypothesis, hence is `β ≫ α - γ`
because a homotopy exhibits the difference of the two maps it connects as a null homotopic map. -/
private lemma sub_nullHomotopicMap_comp_eq {ι : Type*} {V : Type u} [Category.{v} V]
    [Preadditive V] {c : ComplexShape ι} {P K L : HomologicalComplex V c} {α : L ⟶ K} {β : P ⟶ L}
    {γ : P ⟶ K} (h : Homotopy (β ≫ α) γ) (hom : ∀ i j, P.X i ⟶ L.X j)
    (hα : ∀ i j, hom i j ≫ α.f j = h.hom i j) :
    (β - Homotopy.nullHomotopicMap hom) ≫ α = γ := by
  rw [Preadditive.sub_comp, Homotopy.nullHomotopicMap_comp, funext₂ hα,
    ← Homotopy.sub_eq_nullHomotopicMap h, sub_sub_cancel]

/-- A homotopy can be removed from a factorization through a degreewise epimorphism when the
source has projective terms: if `α` is an epimorphism in every degree, every term of `P` is a
projective object and `β₀ ≫ α` is homotopic to `γ`, then `γ = β ≫ α` for some `β`. Each component
of the homotopy factors through `α` by projectivity, and subtracting the null homotopic map of
the family of factorizations from `β₀` gives such a `β`. -/
private lemma exists_comp_eq_of_homotopy {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V]
    {c : ComplexShape ι} {P K L : HomologicalComplex V c} [∀ n, Projective (P.X n)] {α : L ⟶ K}
    [∀ n, Epi (α.f n)] {β₀ : P ⟶ L} {γ : P ⟶ K} (h : Homotopy (β₀ ≫ α) γ) :
    ∃ β : P ⟶ L, β ≫ α = γ :=
  ⟨β₀ - Homotopy.nullHomotopicMap fun i j => Projective.factorThru (h.hom i j) (α.f j),
    sub_nullHomotopicMap_comp_eq h _ fun _ _ => Projective.factorThru_comp _ _⟩

end Homotopy

section KProjective

/-- The image in the homotopy category of a K-projective cochain complex is colocal for the
quasi-isomorphisms: postcomposition with a quasi-isomorphism of `K(A)` is bijective on morphisms
out of it. This is K-projectivity, read as left orthogonality to the acyclic complexes, through
the identification of the quasi-isomorphisms with the class of morphisms attached to the
triangulated subcategory of acyclic complexes. -/
private lemma isColocal_quasiIso {A : Type u} [Category.{v} A] [Abelian A]
    (P : CochainComplex A ℤ) [P.IsKProjective] :
    (HomotopyCategory.quasiIso A (.up ℤ)).isColocal
      ((HomotopyCategory.quotient A (.up ℤ)).obj P) := by
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.isColocal_trW]
  exact CochainComplex.IsKProjective.leftOrthogonal P

/-- **Remark [Stacks 0648]** for a K-projective complex, the dual of [Stacks 05TF]. If `P` is a
K-projective cochain complex and `α : L ⟶ K` is a quasi-isomorphism, then postcomposition with
the image of `α` in the homotopy category is a bijection
`Hom_{K(A)}(P, L) → Hom_{K(A)}(P, K)`.

Its surjectivity is the first assertion of [Stacks 0649] and its injectivity is
[Stacks 064A]. -/
@[stacks 0648]
lemma bijective_postcomp_quotient_map {A : Type u} [Category.{v} A] [Abelian A]
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] :
    Function.Bijective (fun β : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
        (HomotopyCategory.quotient A (.up ℤ)).obj L ↦
      β ≫ (HomotopyCategory.quotient A (.up ℤ)).map α) :=
  isColocal_quasiIso P _ <| (HomotopyCategory.quotient_map_mem_quasiIso_iff α).2 <|
    (HomologicalComplex.mem_quasiIso_iff α).2 inferInstance

/-- The first assertion of [Stacks 0649]: a morphism `γ : P ⟶ K` out of a K-projective complex
factors, up to homotopy, through any quasi-isomorphism `α : L ⟶ K`. -/
private lemma exists_nonempty_homotopy_comp {A : Type u} [Category.{v} A] [Abelian A]
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] (γ : P ⟶ K) :
    ∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ) := by
  obtain ⟨β, hβ⟩ := (bijective_postcomp_quotient_map α).surjective
    ((HomotopyCategory.quotient A (.up ℤ)).map γ)
  obtain ⟨β, rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ <|
    by rw [CategoryTheory.Functor.map_comp]; exact hβ⟩⟩

/-- **Stacks 0649.** Let `A` be an abelian category, let `α : L ⟶ K` be a quasi-isomorphism of
cochain complexes in `A` and let `P` be a K-projective cochain complex — for instance one which
is bounded above and consists of projective objects, by
`CochainComplex.isKProjective_of_projective`. Then, given `γ : P ⟶ K`:
(1) there is a `β : P ⟶ L` with `β ≫ α` homotopic to `γ`, and
(2) if the terms of `P` are projective and `α` is epimorphic in every degree, there is a
`β : P ⟶ L` with `β ≫ α = γ`. -/
@[stacks 0649]
public theorem CochainComplex.IsKProjective.exists_lift_of_quasiIso {A : Type u} [Category.{v} A]
    [Abelian A] {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α]
    (γ : P ⟶ K) :
    (∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ)) ∧
      ((∀ n : ℤ, Projective (P.X n)) → (∀ n : ℤ, Epi (α.f n)) → ∃ β : P ⟶ L, β ≫ α = γ) :=
  ⟨exists_nonempty_homotopy_comp α γ, fun _ _ =>
    have ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
    exists_comp_eq_of_homotopy h⟩

end KProjective

section Localization

end Localization

section Vanishing

end Vanishing

section Horseshoe

open Category Limits Preadditive

section Twist

variable {C : Type u} [Category.{v} C] [Abelian C] {P₁ P : CochainComplex C ℤ}
  (δ : ∀ m : ℤ, P.X m ⟶ P₁.X (m + 1))

variable (hδ : ∀ m : ℤ, δ m ≫ P₁.d (m + 1) (m + 1 + 1) + P.d m (m + 1) ≫ δ (m + 1) = 0)

end Twist

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

end CochainComplex

end Horseshoe

end

end
