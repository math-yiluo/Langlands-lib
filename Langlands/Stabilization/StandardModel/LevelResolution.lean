import Langlands.Stabilization.StandardModel.LevelSums
import Langlands.Stabilization.Global.HeckeComparison

/-! # Resolving proper and transferred components before summation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.StandardModel
open Global HeckeSpectrum Coefficient LevelSums
universe u v w k r i q
namespace LevelResolution

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}

section Regular
variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] [Fintype M] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ)

/-- Individual operator terms resolved at the joint spectral labels. -/
structure Induced where
  pair : Regular Y d → H.family.Pair
  order : ∀ p, weylOrder (AdelicGroupPoints.rationalSubgroup F X.G)
    (H.family.levi (pair p).1).MF = Nat.card (Y.Γ p.1)
  determinant : ∀ p, |(H.family.levi (pair p).1).classDet (pair p).2.val| =
    (d p.2.2.val : ℝ)
  term : Regular Y d → M → T → ℂ
  sum : ∀ p m, HasSum (term p m) (a p.2.2.val m)
  trace : ∀ j (b : T), H.proper J f j b.val = ∑ p with pair p = j,
    (Fintype.card M : ℂ)⁻¹ * ∑ m, r₀ p.2.2.val * ε p.2.2.val m * term p m b

end Regular

variable {E : Type i} (D : HeckeSystem X E) (C : D.Classes) {Q : Type q}
    (q₀ : ∀ e, ↥((D.Y e).U.CA (D.Y e).D) → Q) (c : Q) (g : D.Tests) (m : ℂ)
    (L : Type u) [Fintype L] {I : Type} [Group I] {Y : Type v} [Fintype Y]
    (B : Y → EndoscopicRegrouping.Orbit.{w} I) (σ : Sigma) (ε a : Y → ℂ)

/-- Lower stable terms on the individual Hecke classes and a separate principal prediction.
There is no level or active set in these data. -/
structure Transferred where
  datum : Pairs L B → Option E
  coefficient : ∀ p, (datum p).elim 1 D.iota =
    (Nat.card (B p.2.1).Z : ℂ)⁻¹ * (Nat.card (B p.2.1).Out : ℂ)⁻¹
  principal : m = ∑ p with datum p = none, expected B σ ε a p.2.1
  term : ∀ e, Pairs L B → ↥((D.Y e).U.CA (D.Y e).D) → ℂ
  sum : ∀ e p, datum p = some e → HasSum (term e p) (a p.2.1)
  classes : ∀ e b, (if q₀ e b = c then C e (g e) b else 0) =
    ∑ p with datum p = some e, expected B σ ε (fun _ => term e p b) p.2.1

def Proper : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] [Fintype M] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ),
    Induced H J T f Y d r₀ ε a → Nonempty (ProperAt H J T f Y d r₀ ε a)

def Stable : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type i}
    (D : HeckeSystem X E) (C : D.Classes) {Q : Type q}
    (q₀ : ∀ e, ↥((D.Y e).U.CA (D.Y e).D) → Q) (c : Q) (g : D.Tests) (m : ℂ)
    (L : Type u) [Fintype L] {I : Type} [Group I] {Y : Type v} [Fintype Y]
    (B : Y → EndoscopicRegrouping.Orbit.{w} I) (σ : Sigma) (ε a : Y → ℂ),
    D.Admissible → (∀ e, (D.Y e).Stable (C e)) → Transferred D C q₀ c g m L B σ ε a →
    ∀ (S : Finset (FinitePlace F)), X.V ⊆ S → ∀ f : X.Level S,
      (∀ e, (D.M e).Matches (includeLevel f) (g e)) →
      Nonempty (StableAt (insert none ((D.active S).image some)) (fun e => e.elim 1 D.iota)
        (fun e => e.elim m (fun j => (D.Y j).component (q₀ j) (C j) c (g j))) L B σ 1 ε a)

end LevelResolution

def LevelResolutionStatement : Prop :=
  LevelResolution.Proper.{u,v,k,r} ∧ LevelResolution.Stable.{u,v,w,i,q}

end Langlands.Stabilization.StandardModel
