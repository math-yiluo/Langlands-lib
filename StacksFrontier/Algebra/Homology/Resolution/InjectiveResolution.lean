module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Tactic.CrossRefAttribute
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import StacksFrontier.Algebra.Homology.Resolution.Defs.InjectiveResolution
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Existence of injective resolutions, and morphisms into K-injective complexes

Let `A` be an abelian category. A cochain complex `K` of `A` is quasi-isomorphic to a complex
vanishing in the degrees `< n` exactly when its cohomology vanishes in those degrees, the
canonical truncation `τ_{≥ n} K` being the witness. If `A` has enough injectives, such a `K`
moreover has an injective resolution whose resolving complex again vanishes below `n`, with a
degreewise monomorphic resolution map as soon as `K` itself vanishes below `n`.

A morphism `γ : K ⟶ I` into a K-injective complex factors through any quasi-isomorphism
`α : K ⟶ L` up to homotopy: precomposition with `α` is a bijection
`Mor_{K(A)}(L, I) → Mor_{K(A)}(K, I)`, so the factorization is unique up to homotopy. When moreover
the terms of `I` are injective and `α` is a monomorphism in every degree, the factorization holds
on the nose.

Resolutions can be chosen compatibly along a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of
bounded below complexes: given any injective resolution `I₁` of `X₁`, there are resolutions `I₂`
of `X₂` and `I₃` of `X₃` fitting into a short exact sequence `0 ⟶ I₁ ⟶ I₂ ⟶ I₃ ⟶ 0` of resolving
complexes with both squares commuting.

## Main results

* `CochainComplex.isGE_iff_exists_quasiIso_isStrictlyGE`: the cohomology of `K` vanishes in
  degrees `< n` if and only if `K` admits a quasi-isomorphism to a complex that is zero in
  degrees `< n`.
* `CochainComplex.exists_injectiveResolution_isStrictlyGE`: a complex whose cohomology vanishes
  in degrees `< a` over a category with enough injectives has an injective resolution which is
  zero in degrees `< a`, degreewise monomorphic if `K` is zero in degrees `< a`.
* `CochainComplex.bijective_precomp_quotient_map`: precomposition with a quasi-isomorphism is a
  bijection on morphisms of the homotopy category into a K-injective complex.
* `CochainComplex.IsKInjective.exists_factorization_of_quasiIso`: a morphism to a K-injective
  complex factors through a quasi-isomorphism, up to homotopy, and on the nose when the terms of
  the target are injective and the quasi-isomorphism is a monomorphism in every degree.
* `CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso`: that factorization is
  unique up to homotopy.
* `CategoryTheory.ShortComplex.ShortExact.exists_shortExact_injectiveResolution`: a short exact
  sequence of bounded below complexes, together with a given injective resolution of its first
  term, extends to a short exact sequence of injective resolutions, with the degree bound
  inherited by the two resolutions that are constructed.

## References

* [Stacks, Tag 013J](https://stacks.math.columbia.edu/tag/013J)
* [Stacks, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks, Tag 013P](https://stacks.math.columbia.edu/tag/013P)
* [Stacks, Tag 013R](https://stacks.math.columbia.edu/tag/013R)
* [Stacks, Tag 013S](https://stacks.math.columbia.edu/tag/013S)
* [Stacks, Tag 05T6](https://stacks.math.columbia.edu/tag/05T6)
* [Stacks, Tag 05TF](https://stacks.math.columbia.edu/tag/05TF)
* [Stacks, Tag 05TG](https://stacks.math.columbia.edu/tag/05TG)
* [Stacks, Tag 070I](https://stacks.math.columbia.edu/tag/070I)
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

section Homotopy

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}
  {K L I : HomologicalComplex V c}

/-- A homotopy in a factorization through a degreewise monomorphism can be removed when the
target has injective terms: if `α` is a monomorphism in every degree, every term of `I` is an
injective object and `α ≫ β₀` is homotopic to `γ`, then `γ = α ≫ β` for some `β`. -/
private lemma Homotopy.exists_comp_eq [∀ n, Injective (I.X n)] {α : K ⟶ L} [∀ n, Mono (α.f n)]
    {β₀ : L ⟶ I} {γ : K ⟶ I} (h : Homotopy (α ≫ β₀) γ) :
    ∃ β : L ⟶ I, α ≫ β = γ :=
  ⟨β₀ - nullHomotopicMap fun i j ↦ Injective.factorThru (h.hom i j) (α.f i), by
    rw [Preadditive.comp_sub, comp_nullHomotopicMap,
      funext₂ fun i j ↦ Injective.comp_factorThru (h.hom i j) (α.f i),
      ← h.sub_eq_nullHomotopicMap, sub_sub_cancel]⟩

end Homotopy

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Let `A` be an abelian category with enough injectives, let `a : ℤ` and let `K` be a cochain
complex of `A` with `H ^ n (K) = 0` for `n < a`. Then `K` has an injective resolution `R` whose
resolving complex satisfies `R.cocomplex.X n = 0` for `n < a`; and if moreover `K.X n = 0` for
`n < a`, then `R` can be chosen with all the components `R.ι.f n : K.X n ⟶ R.cocomplex.X n`
monomorphisms. -/
@[stacks 013K]
public theorem exists_injectiveResolution_isStrictlyGE [EnoughInjectives A] (a : ℤ)
    (K : CochainComplex A ℤ) [K.IsGE a] :
    ∃ (R : K.InjectiveResolution) (_ : K.IsStrictlyGE a → ∀ n, Mono (R.ι.f n)),
      R.cocomplex.IsStrictlyGE a := by
  obtain ⟨L, f, hf, hinj, hmono, hLGE⟩ :=
    exists_quasiIso_prop_isStrictlyGE (isInjective A)
      (fun X ↦ ⟨Injective.under X, inferInstance, Injective.ι X, inferInstance⟩) a K
  exact ⟨{ cocomplex := L
           boundedBelow := (plus_iff A L).2 ⟨a, hLGE⟩
           injective := hinj
           ι := f
           quasiIso := hf }, hmono, hLGE⟩

section KInjective

variable {K L I : CochainComplex A ℤ}

/-- If `I` is a K-injective cochain complex and `α : K ⟶ L` is a quasi-isomorphism, then
precomposition with the image of `α` in the homotopy category `K(A)` is a bijection
`Hom_{K(A)}(L, I) → Hom_{K(A)}(K, I)`. -/
@[stacks 05TF]
lemma bijective_precomp_quotient_map [I.IsKInjective] (α : K ⟶ L) [QuasiIso α] :
    Function.Bijective (fun β : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L ⟶
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I =>
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α ≫ β) := by
  have hI := IsKInjective.rightOrthogonal I
  rw [← ObjectProperty.isLocal_trW] at hI
  refine hI _ ?_
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact ⟨inferInstance⟩

/-- A morphism `γ : K ⟶ I` to a K-injective complex factors, up to homotopy, through any
quasi-isomorphism `α : K ⟶ L`. -/
private lemma exists_nonempty_homotopy_comp [I.IsKInjective] (α : K ⟶ L) [QuasiIso α]
    (γ : K ⟶ I) : ∃ β : L ⟶ I, Nonempty (Homotopy (α ≫ β) γ) := by
  obtain ⟨β, hβ⟩ := (bijective_precomp_quotient_map α).2
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map γ)
  obtain ⟨β, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ (by rw [Functor.map_comp]; exact hβ)⟩⟩

/-- Let `A` be an abelian category, let `α : K ⟶ L` be a quasi-isomorphism of cochain complexes of
`A`, let `I` be a K-injective cochain complex of `A` and let `γ : K ⟶ I`. Then (1) there is a
morphism of complexes `β : L ⟶ I` such that `α ≫ β` is homotopic to `γ`, and (2) if every term of
`I` is an injective object and `α` is a monomorphism in every degree, then there is a `β` with
`α ≫ β = γ`. -/
@[stacks 013P "for a K-injective target, which by 013R covers the source's hypothesis that the \
  target be bounded below with injective terms; the extra hypotheses of part (2) are attached to \
  its own conjunct"]
public theorem IsKInjective.exists_factorization_of_quasiIso [I.IsKInjective] (α : K ⟶ L)
    [QuasiIso α] (γ : K ⟶ I) :
    (∃ β : L ⟶ I, Nonempty (Homotopy (α ≫ β) γ)) ∧
      (∀ [∀ n, Injective (I.X n)] [∀ n, Mono (α.f n)], ∃ β : L ⟶ I, α ≫ β = γ) := by
  refine ⟨exists_nonempty_homotopy_comp α γ, ?_⟩
  intro _ _
  obtain ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
  exact h.exists_comp_eq

end KInjective

end CochainComplex

section FiveLemma

variable {V : Type u} [Category.{v} V] [Abelian V] {ι : Type*} {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex V c)}

open HomologicalComplex HomologySequence ComposableArrows

end FiveLemma

section Bounds

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V]

end Bounds

section Twist

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {P Q : CochainComplex V ℤ}

end Twist

section TwistLift

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {P Q X Y : CochainComplex V ℤ} (δ : Q ⟶ P⟦(1 : ℤ)⟧) (p : ∀ n, X.X n ⟶ P.X n) (q : X ⟶ Q)

end TwistLift

section TwistAbelian

variable {V : Type u} [Category.{v} V] [Abelian V] {P Q : CochainComplex V ℤ}

end TwistAbelian

section Horseshoe

variable {A : Type u} [Category.{v} A] [Abelian A] {S : ShortComplex (CochainComplex A ℤ)}

end Horseshoe

namespace CategoryTheory.ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.ShortComplex.ShortExact
