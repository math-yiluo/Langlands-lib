import Langlands.Stabilization.Spectral.AdelicTraceBases
import Langlands.Stabilization.Spectral.AdelicStability

/-! # Detecting stable support by cuspidal tests along a Levi filtration -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global AdelicTwist.Stability TraceBasis

universe j e l z

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

namespace AdelicTwist.Stability

/-- Local traces of a product of induced elliptic characters. -/
abbrev Factors (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :=
  ∀ u : Place F, (PlaceGroupPoints F G u → ℂ) → ℂ

variable (A : D.Stability) (K : AdelicLevels F G) (V : Finset (FinitePlace F))

/-- Each displayed trace vanishes on stably null local test factors. -/
def StableFactors (d : Factors F G) : Prop :=
  ∀ (h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ) (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
    ∀ u ∈ places V, A.Null u (h u) → d u (h u) = 0

/-- The spectral image of the span of stably null products on the chosen basis. -/
def nullSpan {J : Type j} (ψ : J → D.Test → ℂ) : Submodule ℂ (J → ℂ) :=
  Submodule.span ℂ ((fun f j => ψ j f) '' A.nullTests K V)

/-- Constant-term and projection hypotheses on a family of cuspidal tests.
The level increases from the ambient group towards smaller Levi subgroups.
The central character is compared only within a given Levi class. -/
structure CuspLifts {J : Type j} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : D.Test → E →ₗ[ℂ] ℂ) (Q : Basis J ℂ E) (d : J → Factors F G)
    {B : Type l} (levi : J → B) (level : B → ℕ) {Z : Type z} [Group Z]
    (central : J → Z →* ℂ) (cusp : B → Set D.Test) : Prop where
  pairing : ∀ b χ (x : E), ∃ t ∈ cusp b,
    ∀ j, levi j = b → central j = χ → tests L Q j t = ⟪x, Q j⟫_ℂ
  projection : ∀ b t, t ∈ cusp b → ∀ r : Z, ∃ f g : D.Test,
    (fun j => tests L Q j f - tests L Q j g) ∈ A.nullSpan K V (tests L Q) ∧
    (∀ j, level b ≤ level (levi j) → levi j ≠ b → tests L Q j f = 0 ∧ tests L Q j g = 0) ∧
    (∀ j, levi j = b → tests L Q j f = central j r * tests L Q j t) ∧
    (∀ j, levi j = b → ¬ A.StableFactors K V (d j) → tests L Q j g = 0)

end AdelicTwist.Stability

/-- MW X.5.5(ii) at a fixed pair of labels, for a locally finite endoscopic
expansion satisfying the indicated cuspidal and product hypotheses. -/
def StableTraceBasisStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
    (A : D.Stability) (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    {J : Type j} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : D.Test → E →ₗ[ℂ] ℂ) (Q : Basis J ℂ E) (d : J → Factors F G),
    Pairwise (fun i j => ⟪Q i, Q j⟫_ℂ = 0) →
    (∀ f : D.Test, f.val = 0 → ∀ j, tests L Q j f = 0) →
    (∀ h (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
      ∀ j, tests L Q j f = ∏ u ∈ places V, d j u (h u)) →
    ∀ {B : Type l} (levi : J → B) (level : B → ℕ) {Z : Type z} [Group Z]
      (central : J → Z →* ℂ) (cusp : B → Set D.Test),
    A.CuspLifts K V L Q d levi level central cusp →
    ∀ a : J → ℂ, TraceBasis.FiniteAtTypes (AdelicSpectrum.displayedTypes D K V) (tests L Q) a →
      (A.StableAt K V (TraceBasis.trace (tests L Q) a) ↔
        ∀ j, a j ≠ 0 → A.StableFactors K V (d j))

end Langlands.Stabilization.Spectral
