import Langlands.Analysis.Local.CompactQuotientDiscreteDecompositionProof
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicRestrictionSplitCentreFiniteVolumeProof

/-! # Discrete decomposition on the compact canonical automorphic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "X" => CanonicalQuotient K G
local notation "μ" => canonicalMeasure K G
local notation "E" => Lp ℂ 2 μ

set_option maxHeartbeats 1200000 in
/-- On a compact canonical quotient the right regular representation is a Hilbert
sum of irreducible invariant summands, each isomorphism class occurring finitely often. -/
theorem canonicalCompactL2Decomposition (hG : IsConnectedReductive G)
    (hX : CompactSpace X) :
    ∃ A : Set (Submodule ℂ E),
      (∀ P ∈ A, P ≠ ⊥ ∧ IsClosed (P : Set E) ∧
        (∀ a x, x ∈ P → canonicalL2BoundedRightAction hG a x ∈ P) ∧
        ∀ Q : Submodule ℂ E, Q ≤ P → IsClosed (Q : Set E) →
          (∀ a x, x ∈ Q → canonicalL2BoundedRightAction hG a x ∈ Q) → Q = ⊥ ∨ Q = P) ∧
      IsHilbertSum ℂ (fun P : A => (P.val : Submodule ℂ E)) (fun P => P.val.subtypeₗᵢ) ∧
      ∀ P ∈ A, ∀ hP : (∀ a x, x ∈ P → canonicalL2BoundedRightAction hG a x ∈ P),
        {Q : Submodule ℂ E | Q ∈ A ∧ ∃ U : P ≃ₗᵢ[ℂ] Q,
          ∀ a (x : P), (U ⟨canonicalL2BoundedRightAction hG a x, hP a x x.2⟩ : E) =
            canonicalL2BoundedRightAction hG a (U x)}.Finite := by
  let Γ := canonicalRationalSubgroup K G
  let hΓ : IsClosed (Γ : Set (AdelicGroupPoints K G)) :=
    isClosed_canonicalRationalSubgroup K G centralSplitTorusCharacter hG
  let : BorelSpace X := canonicalQuotient_borelSpace K G centralSplitTorusCharacter hG
  let : IsFiniteMeasure μ :=
    connectedReductiveQuotientFiniteVolume K G hG _ _
      (isSplitComponent_canonicalRestrictionComponent K G)
  let ν := canonicalSubgroupHaarMeasure K G centralSplitTorusCharacter hG
  let : ν.IsHaarMeasure := canonicalSubgroupHaarMeasure_isHaarMeasure K G
    centralSplitTorusCharacter hG
  let : SigmaCompactSpace Γ := hΓ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : SigmaFinite ν := inferInstance
  have hnorm a (x : E) : ‖canonicalL2BoundedRightAction hG a x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG a x
  have hinner a (x y : E) :
      inner ℂ (canonicalL2BoundedRightAction hG a x) (canonicalL2BoundedRightAction hG a y) =
        inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (canonicalL2BoundedRightAction hG a).toLinearMap).mp
      (hnorm a) x y
  exact compactQuotientDiscreteDecomposition Γ hΓ ν Measure.haar μ
    (canonicalMeasure_isCompatible K G centralSplitTorusCharacter hG) hX
    (canonicalL2BoundedRightAction hG) hinner
    (continuous_canonicalL2RightAction_orbit hG) fun a x =>
      coeFn_rationalQuotientL2RightTranslate K G μ
        (canonicalMeasure_rightInvariant K G centralSplitTorusCharacter hG) a x

end Langlands.TraceFormula
