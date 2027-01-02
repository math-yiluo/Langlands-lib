import Langlands.TraceFormula.TwistedDiscrete.LevelTest

/-! # Extension of the compact trace identity in the derivative topology -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {d : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)

local notation "H" => normOneSubgroup F G
local notation "B" => FiniteAdelicGroupPoints F G

/-- Finite sum of the defining seminorms in the norm-one chart. -/
def levelSize (W : Finset (List (smoothModel F d))) (f : H → ℂ) : ℝ :=
  ∑ w ∈ W, ∫ x, ‖levelDerivative hs hG w f x‖ ∂Measure.haar

/-- A bound by finitely many derivative words at a fixed left level. -/
def LevelBound (K : Subgroup B) (J : (H → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (W : Finset (List (smoothModel F d))), 0 ≤ C ∧
    ∀ f, LevelTest hs hG K f → ‖J f‖ ≤ C * levelSize hs hG W f

/-- Linearity on tests at the indicated level. -/
def LevelLinear (K : Subgroup B) (J : (H → ℂ) → ℂ) : Prop :=
  ∀ (c : ℂ) f g, LevelTest hs hG K f → LevelTest hs hG K g →
    J (c • f + g) = c * J f + J g

/-- Continuity uses the product of the derivative maps to `L¹`. -/
def LevelContinuous (K : Subgroup B) (J : (H → ℂ) → ℂ) : Prop :=
  letI := levelTopology hs hG K
  Continuous (fun f : {f : H → ℂ // LevelTest hs hG K f} => J f.val)

/-- Union of the compact open finite levels. -/
def SpectralTest (f : H → ℂ) : Prop :=
  ∃ K : Subgroup B, IsOpen (K : Set B) ∧ IsCompact (K : Set B) ∧ LevelTest hs hG K f

/-- Linearity on the union and continuity at each stage of the inductive limit. -/
def SpectralDistribution (J : (H → ℂ) → ℂ) : Prop :=
  (∀ (c : ℂ) f g, SpectralTest hs hG f → SpectralTest hs hG g →
    J (c • f + g) = c * J f + J g) ∧
  ∀ K : Subgroup B, IsOpen (K : Set B) → IsCompact (K : Set B) → LevelContinuous hs hG K J

/-- Uniqueness refers only to values on the union of levels. -/
def ExtendsCompactIdentity (J₀ J : (H → ℂ) → ℂ) : Prop :=
  SpectralDistribution hs hG J ∧
  (∀ f, SpectralTest hs hG f → HasCompactSupport f → J f = J₀ f) ∧
  ∀ J' : (H → ℂ) → ℂ, SpectralDistribution hs hG J' →
    (∀ f, SpectralTest hs hG f → HasCompactSupport f → J' f = J₀ f) →
    ∀ f, SpectralTest hs hG f → J' f = J f

/-- Fixed-level continuity and unique extension from the compact domain,
using estimates only at levels inside a single compact open subgroup. -/
def LevelExtensionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (d : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (Kf : Subgroup (FiniteAdelicGroupPoints F G)),
    IsOpen (Kf : Set (FiniteAdelicGroupPoints F G)) →
    IsCompact (Kf : Set (FiniteAdelicGroupPoints F G)) →
    (LevelTest hs hG Kf 0 ∧
      ∀ (c : ℂ) f g, LevelTest hs hG Kf f → LevelTest hs hG Kf g →
        LevelTest hs hG Kf (c • f + g)) ∧
    (∀ J, LevelLinear hs hG Kf J → LevelBound hs hG Kf J → LevelContinuous hs hG Kf J) ∧
    ∀ J₀ J : (normOneSubgroup F G → ℂ) → ℂ,
      (∀ K : Subgroup (FiniteAdelicGroupPoints F G), K ≤ Kf →
        IsOpen (K : Set (FiniteAdelicGroupPoints F G)) →
        IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
        LevelLinear hs hG K J ∧ LevelBound hs hG K J ∧
          ∀ f, LevelTest hs hG K f → HasCompactSupport f → J f = J₀ f) →
      ExtendsCompactIdentity hs hG J₀ J

end Langlands.TraceFormula.TwistedDiscrete
