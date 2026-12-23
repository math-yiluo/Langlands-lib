import Langlands.Stabilization.Descent.TripletDescent
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Triplet descent for sums of stable weighted characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Spectral

open Descent Coefficient

universe u v w

variable {F : Type} [Field F] [NumberField F] {W : Type} [Group W] [TopologicalSpace W]

/-- The parameter sum in X.4.9 (3), without the outer global and Weyl factors. -/
def centralSum (s : LeviSeries F W) (f : s.Parameter → ℂ) : ℂ :=
  ∑ᶠ x : s.Fixed, (iLevi (s.D (s.project x)) s.E : ℂ) * f (s.project x)

/-- Expansion of each stable term in target labels and, within each label,
source pairs. The order of summation is part of the hypothesis. -/
def ExpandsAtLabels (s : LeviSeries F W) (f : s.Parameter → ℂ)
    {L : Type v} {P : Type w} (g : s.Parameter → L → P → ℂ) : Prop :=
  ∀ y, (∀ l, Summable (g y l)) ∧ HasSum (fun l => ∑' p, g y l p) (f y)

/-- The first presentation has one fibre `H j` of proper endoscopic Levis per
ambient datum. In the third, relevant entries consist of a proper Levi `m`
and a datum `u` of that Levi. The other entries are indexed by `R`. -/
structure SpectralTriplets (F : Type) [Field F] [NumberField F]
    (W : Type) [Group W] [TopologicalSpace W] (J : Type u) (M : Type) (U : M → Type u) where
  H : J → Type u
  R : Type u
  [finiteR : Finite R]
  O : Type u
  [finiteO : Finite O]
  d : O → TripletBlock F W
  s : ((Σ m, U m) ⊕ R) → LeviSeries F W
  p : (Σ j, H j) → O
  q : (Σ k, (s k).Parameter) → O
  Y : O → Type u
  forget : ∀ o, {i // q i = o} → Y o
  presents : ∀ o, (d o).Presents {i // p i = o} (forget o)
  transport : ∀ k y, Nonempty ((s k).Transport y (d (q ⟨k, y⟩)))

attribute [instance] SpectralTriplets.finiteR SpectralTriplets.finiteO

namespace SpectralTriplets

variable {J : Type u} {M : Type} {U : M → Type u} (T : SpectralTriplets F W J M U)

abbrev Outer := (Σ m, U m) ⊕ T.R

abbrev series (m : M) (a : U m) := T.s (.inl ⟨m, a⟩)

def atClass (f : T.O → ℂ) (k : T.Outer) (y : (T.s k).Parameter) : ℂ := f (T.q ⟨k, y⟩)

/-- The three coefficient identifications for the chosen representatives. -/
structure Weights (z : J → ℂ) (n : M → ℕ) (b : ∀ m, U m → ℂ) : Prop where
  ambient : ∀ j h, (mwCoefficient (T.d (T.p ⟨j, h⟩)).A : ℂ) = z j
  levi : ∀ m a, (mwCoefficient (T.series m a).B : ℂ) = b m a
  weyl : ∀ m a, let s := T.series m a
    (s.R.dual.map s.family.ι).relIndex s.N = n m

/-- Stable proper terms at the ambient datum `j`, including the inverse
endoscopic Weyl orders and before the global coefficient is inserted. -/
def proper (f : T.O → ℂ) (j : J) : ℂ :=
  ∑ᶠ h : T.H j, let d := T.d (T.p ⟨j, h⟩)
    (((d.E.dual.map d.ι).relIndex (d.T ⊓ d.D.dual) : ℂ)⁻¹) * f (T.p ⟨j, h⟩)

/-- X.4.9 for nonrelevant entries. Each individual spectral input has zero
endoscopic weighted character after the sum over fixed lifts. -/
def Nonrelevant (f : T.O → ℂ) (X : T.R → Type w)
    (g : ∀ r, (T.s (.inr r)).Parameter → X r → ℂ) : Prop :=
  ∀ r, (∀ y, HasSum (g r y) (T.atClass f (.inr r) y)) ∧
    ∀ x, centralSum (T.s (.inr r)) (fun y => g r y x) = 0

variable [Fintype J] [Fintype M] [∀ m, Fintype (U m)]

/-- The inner sum after descent at one target label. -/
def atLabel (b : ∀ m, U m → ℂ) {L : M → Type v} {P : ∀ m, U m → Type w}
    (g : ∀ m a, (T.series m a).Parameter → L m → P m a → ℂ) (m : M) (l : L m) : ℂ :=
  ∑ a, b m a * ∑' p, centralSum (T.series m a) (fun y => g m a y l p)

end SpectralTriplets

/-- Descent of the proper part of the stable spectral expansions, with the
convergence of the resulting sum over the labels of each relevant Levi. -/
def SpectralTripletDescentStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F] {W : Type} [Group W] [TopologicalSpace W]
    {J : Type u} {M : Type} {U : M → Type u} [Fintype J] [Fintype M] [∀ m, Fintype (U m)]
    (T : SpectralTriplets F W J M U) (z : J → ℂ) (n : M → ℕ) (b : ∀ m, U m → ℂ),
    T.Weights z n b → ∀ (f : T.O → ℂ) {L : M → Type v} {P : ∀ m, U m → Type w}
      (g : ∀ m a, (T.series m a).Parameter → L m → P m a → ℂ),
    (∀ m a, ExpandsAtLabels (T.series m a) (T.atClass f (.inl ⟨m, a⟩)) (g m a)) →
    ∀ {X : T.R → Type w} (h : ∀ r, (T.s (.inr r)).Parameter → X r → ℂ),
    T.Nonrelevant f X h →
    (∀ j, Finite (T.H j)) ∧ (∀ k, Finite (T.s k).Fixed) ∧
    (∀ m, HasSum (T.atLabel b g m)
      (∑ a, b m a * centralSum (T.series m a) (T.atClass f (.inl ⟨m, a⟩)))) ∧
    ∑ j, z j * T.proper f j = ∑ m, (n m : ℂ)⁻¹ * ∑' l, T.atLabel b g m l

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SpectralTripletDescentStatement
