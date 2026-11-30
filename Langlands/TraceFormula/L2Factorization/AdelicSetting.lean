import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct
import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicCanonicalL2Smoothing

/-!
# The local actions on the canonical `L²([G])`

The right regular representation `R` of `G(𝔸_F)` on the canonical `L²([G])`, as bounded
operators (`Rb`), and its restrictions `αinf` to `G(F_∞)` and `αq q` to `G(F_q)` at the finite
places. They preserve inner products, have continuous orbits, and commute at distinct places.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

/-- A point inserted at a finite place commutes with an inserted archimedean point. -/
theorem commute_ofPlace_ofInfinite (v : Langlands.Global.FinitePlace F)
    (y : PlaceGroupPoints F G (.inr v)) (x : InfiniteAdelicGroupPoints F G) :
    Commute (ofPlace F G (.inr v) y) (ofInfinite F G x) :=
  (RestrictedTensor.commute_infinite_of_projection_one F G x _
    (RestrictedTensor.infinite_of_finitePlace F G v y)).symm

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "L2" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)

/-- The right regular representation as bounded operators. -/
abbrev Rb : AdelicGroupPoints F G →* (L2 →L[ℂ] L2) := canonicalL2BoundedRightAction hG

/-- The action of `G(F_∞)`. -/
abbrev αinf : InfiniteAdelicGroupPoints F G →* (L2 →L[ℂ] L2) :=
  (Rb F G hG).comp (ofInfinite F G).toMonoidHom

/-- The action of `G(F_q)` at a finite place `q`. -/
abbrev αq (q : Langlands.Global.FinitePlace F) :
    PlaceGroupPoints F G (.inr q) →* (L2 →L[ℂ] L2) :=
  (Rb F G hG).comp (ofPlace F G (.inr q))

theorem inner_Rb (g : AdelicGroupPoints F G) (x y : L2) :
    inner ℂ (Rb F G hG g x) (Rb F G hG g y) = inner ℂ x y :=
  RestrictionSplitCentre.inner_canonicalL2RightAction hG g x y

theorem norm_Rb (g : AdelicGroupPoints F G) (x : L2) : ‖Rb F G hG g x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hG g x

theorem continuous_Rb (x : L2) : Continuous fun g => Rb F G hG g x :=
  continuous_canonicalL2RightAction_orbit hG x

theorem continuous_αinf (x : L2) : Continuous fun g => αinf F G hG g x :=
  (continuous_Rb F G hG x).comp (ofInfinite F G).continuous

theorem continuous_αq (q : Langlands.Global.FinitePlace F) (x : L2) :
    Continuous fun y => αq F G hG q y x :=
  (continuous_Rb F G hG x).comp (continuous_ofPlace F G (.inr q))

theorem commute_αq_αinf (q : Langlands.Global.FinitePlace F) (y : PlaceGroupPoints F G (.inr q))
    (g : InfiniteAdelicGroupPoints F G) : Commute (αq F G hG q y) (αinf F G hG g) :=
  (commute_ofPlace_ofInfinite F G q y g).map (Rb F G hG)

theorem commute_αq_αq {q q' : Langlands.Global.FinitePlace F} (h : q ≠ q')
    (y : PlaceGroupPoints F G (.inr q)) (y' : PlaceGroupPoints F G (.inr q')) :
    Commute (αq F G hG q y) (αq F G hG q' y') :=
  (ofPlace_commute F G _ _ (fun e => h (Sum.inr_injective e)) y y').map (Rb F G hG)

/-- The integrated canonical action is the Bochner integral of the right regular action. -/
theorem canonicalIntegratedAction_apply (f : AdelicGroupPoints F G → ℂ)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) (x : L2) :
    canonicalIntegratedAction F G hG f hf x = ∫ g, f g • Rb F G hG g x ∂Measure.haar :=
  rfl

end Langlands.TraceFormula.L2Factorization
