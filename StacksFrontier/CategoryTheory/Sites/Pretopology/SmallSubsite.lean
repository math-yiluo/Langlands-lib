module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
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
public import Mathlib.Topology.Sheaves.Init
public import StacksFrontier.CategoryTheory.Sites.Pretopology.CombinatorialEquivalence
public import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coverings with a bounded index set (towards Stacks 000X)

Fix a category `C` together with a class `IsCov : Covering C → Prop` of *coverings* of `C`, a
covering being a family of morphisms `{φᵢ : Uᵢ ⟶ U}_{i ∈ I}` with a common target. For a
suitable cardinal `κ`, the coverings in `IsCov` whose index set has cardinality at most `κ` again
satisfy the site axioms, they contain any prescribed small set of coverings, and every covering
in `IsCov` is combinatorially equivalent to one of them. This is the cardinality half of
Stacks 000X; the class it produces is in general *not* set-sized. Stacks 000X itself, with the
`V_α` truncation that makes the class a set, is `exists_covTrunc_isSite` in
`StacksFrontier.CategoryTheory.Sites.Pretopology.SmallSubsiteTruncated`.

## Main definitions

* `Covering C`: an object of `C` together with a family of morphisms into it, i.e. a term of
  `(U : C) × PreZeroHypercover.{w} U`, with an independent index universe `w`.
* `IsoCond`, `CompositionCond`, `BaseChangeCond`: the three site axioms for a class of
  coverings, conjoined in `IsSite`.
* `CovBounded IsCov κ`: the coverings in `IsCov` whose index set has cardinality at most `κ`.

## Main results

* `exists_covBounded_isSite`: the cardinality-bounded coverings form a site representing every
  covering.

## Combinatorial equivalence is Stacks 00VU (1), not a `HEq` of morphisms

A covering is a family of morphisms with fixed target, which is Mathlib's
`CategoryTheory.PreZeroHypercover`; the object is bundled with it here only because `IsCov` and
`Cov₀` must range over the coverings of *all* objects at once. Combinatorial equivalence is
then the canonical `PreZeroHypercover.CombinatoriallyEquivalent` of Stacks 00VU (1), with the
equality of targets carried by the `Σ`.

The relation stated as `HEq (𝒰.hom i) (𝒱.hom (a i))` would be **strictly weaker** than
00VU (1). The source asks for `φᵢ = ψ_{a i}`, which presupposes an equality of *source objects*
and transports along it; `HEq` asks only that the two hom-*types* be equal, and type equality
of hom-sets does not recover object equality. In the indiscrete category on `Bool`, where every
hom-type is `PUnit`, the one-element covering of `true` with source `true` and the one with
source `false` satisfy the `HEq` relation while no index map makes their sources agree. Since
the relation occurs in the *conclusion* of clause (3) below, that would make 000X weaker than
the source.

`combEquiv_of_arrowSet_eq` derives the relation from an equality of the *sets of
`(source, morphism)` pairs*, and such an equality of `Σ`-pairs carries the source equality along
with the morphism equality.

## Implementation notes

Stacks 000X also bounds a covering by asking that it lie in a stage `V_α` of the von Neumann
cumulative hierarchy, and that is what makes `Cov(C)_{κ, α}` a set. `CovBounded` omits this
truncation: the class `CovBounded IsCov κ` lives in `Type (max u v + 1)` and is in general not
`Small.{max u v}` (one-element index types alone already form a proper class). The ordinal `α`
of `exists_covBounded_isSite` is unconstrained and the proof takes `α = ω`. The truncated,
set-sized form is `CovTrunc` and `exists_covTrunc_isSite`. "`Cov₀` is a set rather than a proper
class" reads as `Small.{max u v} Cov₀`.

The covering families and site axioms have an independent index universe `w`. The cardinal
bounds below specialize to `w = max u v`, so that both index sets and the type of
combinatorial invariants can be compared in one `Cardinal` type.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v w

/-- A *covering family* in `C`: an object together with a family of morphisms into it, indexed
by a type in an independent universe `Type w`. The object is bundled so that a class of
coverings of arbitrary objects is a single predicate `Covering C → Prop`. -/
abbrev Covering (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) :=
  (U : C) × PreZeroHypercover.{w} U

variable {C : Type u} [Category.{v} C]

namespace Covering

/-- Two coverings are *combinatorially equivalent* (Stacks 00VU (1)) if their targets agree and,
after transporting along that equality, the two families are combinatorially equivalent in the
canonical sense: index maps in both directions matching the morphisms on the nose, sources
included. -/
def CombEquiv (𝒰 𝒱 : Covering.{u, v, w} C) : Prop :=
  ∃ h : 𝒰.1 = 𝒱.1, PreZeroHypercover.CombinatoriallyEquivalent (h ▸ 𝒰.2) 𝒱.2

end Covering

/-! ### The site axioms -/

/-- **Isomorphism axiom.** For every isomorphism `f : V ⟶ U` the one-element family `{f}` is a
covering. That family is Mathlib's `PreZeroHypercover.singleton`. -/
def IsoCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ {U V : C} (f : V ⟶ U) [IsIso f], IsCov ⟨U, PreZeroHypercover.singleton.{w} f⟩

/-- **Composition axiom.** A covering `{Uᵢ ⟶ U}_{i ∈ I}` refined by coverings
`{Vᵢⱼ ⟶ Uᵢ}_{j ∈ Jᵢ}` composes to a covering `{Vᵢⱼ ⟶ U}_{(i, j) ∈ Σ i, Jᵢ}`. The composite is
Mathlib's `PreZeroHypercover.bind`, each `𝒱 i` first being pushed forward along the identification
of its target with `Uᵢ`. -/
def CompositionCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ 𝒰 : Covering C, IsCov 𝒰 →
  ∀ 𝒱 : 𝒰.2.I₀ → Covering C, (∀ i, IsCov (𝒱 i)) →
  ∀ h : ∀ i, (𝒱 i).1 = 𝒰.2.X i,
    IsCov ⟨𝒰.1, 𝒰.2.bind fun i => (𝒱 i).2.pushforward (eqToHom (h i))⟩

/-- **Base change axiom.** For a covering `{Uᵢ ⟶ U}_{i ∈ I}` and any `g : V ⟶ 𝒰.target` the
fibre products `Uᵢ ×_U V` exist and `{Uᵢ ×_U V ⟶ V}_{i ∈ I}` is a covering. Their existence is
expressed by exhibiting the objects and the projections together with `IsPullback`, so that no
`HasPullback` instance is assumed. -/
def BaseChangeCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ 𝒰 : Covering C, IsCov 𝒰 →
  ∀ (V : C) (g : V ⟶ 𝒰.1),
    ∃ (P : 𝒰.2.I₀ → C) (π₁ : ∀ i, P i ⟶ 𝒰.2.X i) (π₂ : ∀ i, P i ⟶ V),
      (∀ i, IsPullback (π₁ i) (π₂ i) (𝒰.2.f i) g) ∧ IsCov ⟨V, ⟨𝒰.2.I₀, P, π₂⟩⟩

/-- A class of coverings is a *site* if it satisfies the isomorphism, composition and base
change axioms: these are axioms (1), (2) and (3) of Stacks 00VH, as `IsoCond`, `CompositionCond`
and `BaseChangeCond`. The set `Cov(𝒞)` is the predicate `IsCov`. The coverings are families of
morphisms with fixed target, indexed by a type (Stacks 0396), not presieves, so a family may
repeat a morphism. Following the clarification after 00VH, axiom (3) asks for the fibre products
`Uᵢ ×_U V` of the members of a covering only, and for the covering property of *some* choice of
them; no other fibre products are assumed to exist.

Mathlib's `CategoryTheory.Pretopology`, which also carries Stacks 00VH, is the special case of a
category with all pullbacks, with coverings recorded as presieves and base change taken along
the chosen pullbacks; `IsSite.pretopologyBigFppfPretopology` produces it from a site when `C` has
pullbacks. Conversely `CategoryTheory.Precoverage.isSite_presieve₀_mem` produces a site from a
Mathlib precoverage with `HasIsos`, `IsStableUnderComposition`, `IsStableUnderBaseChange` and
`HasPullbacks`. -/
@[stacks 00VH "Stacks' definition of a site: no fibre products beyond those of axiom (3)."]
def IsSite (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  IsoCond IsCov ∧ CompositionCond IsCov ∧ BaseChangeCond IsCov

/-! ### Coverings with a bounded index set -/

/-- `CovBounded IsCov κ 𝒰` says that `𝒰` is a covering in `IsCov` whose index set has
cardinality at most `κ`. This is the class `Cov(C)_{κ, α}` of Stacks 000X *without* the `V_α`
truncation, so it is not set-sized in general; the truncated class is `CovTrunc`. -/
def CovBounded (IsCov : Covering.{u, v, w} C → Prop) (κ : Cardinal.{w}) (𝒰 : Covering C) : Prop :=
  IsCov 𝒰 ∧ #𝒰.2.I₀ ≤ κ

/-! ### Cardinal bounds -/

/-! ### Combinatorial representatives -/

/-! ### The main theorem -/
