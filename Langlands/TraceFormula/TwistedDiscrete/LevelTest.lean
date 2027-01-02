import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicRightConvolutionDifferentiation

/-! # Left finite level and the integrable derivative topology -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {d : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)

local notation "H" => normOneSubgroup F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "q" => canonicalNormOneProjection hG

/-- Word in right-invariant derivatives, evaluated in the chart `x ↦ xδ`.
The empty word evaluates the input itself. -/
def levelDerivative (w : List (smoothModel F d)) (f : H → ℂ) (x : H) : ℂ :=
  w.foldr (rightConvolutionKernelDerivative hs) (f ∘ q) x.val

/-- Smooth tests in the norm-one chart at a specified left level. The
conditions of openness and compactness on `K` are imposed separately. -/
def LevelTest (K : Subgroup B) (f : H → ℂ) : Prop :=
  Continuous f ∧
  (∀ b : B, functionInfiniteSlice F G (f ∘ q) b ∈ InfinitePlotSmoothFunctions F G) ∧
  (∀ k ∈ K, ∀ x : H, f (q (ofFinite F G k) * x) = f x) ∧
  ∀ w : List (smoothModel F d), Integrable (levelDerivative hs hG w f) Measure.haar

/-- The topology induced by all maps into `L¹` given by words, including
order zero. No topology on the ambient space of all functions is used. -/
@[instance_reducible] def levelTopology (K : Subgroup B) : TopologicalSpace {f : H → ℂ // LevelTest hs hG K f} :=
  TopologicalSpace.induced (fun f : {f : H → ℂ // LevelTest hs hG K f} =>
    fun w : List (smoothModel F d) =>
      (f.property.2.2.2 w).toL1 (levelDerivative hs hG w f.val)) inferInstance

/-- Fixed-level density of the initial compact smooth domain in the space
with all right-invariant derivatives integrable. -/
def LevelTestDensityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (d : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (K : Subgroup (FiniteAdelicGroupPoints F G)),
    IsOpen (K : Set (FiniteAdelicGroupPoints F G)) →
    IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    letI := levelTopology hs hG K
    Dense {f : {f : normOneSubgroup F G → ℂ // LevelTest hs hG K f} | HasCompactSupport f.val}

end Langlands.TraceFormula.TwistedDiscrete
