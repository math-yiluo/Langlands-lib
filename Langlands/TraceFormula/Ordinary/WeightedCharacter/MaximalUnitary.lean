import Langlands.TraceFormula.Ordinary.WeightedCharacter.RankOneFactors
import Langlands.TraceFormula.Ordinary.WeightedCharacter.MaximalAxis

/-! # Rank-one normalization on the full unitary twist space of a maximal Levi -/

noncomputable section

set_option maxHeartbeats 6400000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u uV v w

open Filter
open scoped _root_.Topology
open DynamicOppositeMaximalLeviRegularity
open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual DynamicCommonLeviPairNormIdentity DynamicCommonLeviPairPoleClearing
open DynamicCommonLeviContinuation

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
open DynamicCommonLeviPairPoleData
attribute [local instance] pairDataLeviMeasurable pairDataLeviBorel pairDataLeviLocallyCompact
  pairDataLeviSecondCountable pairDataRadicalMeasurable pairDataRadicalBorel
  pairDataRadicalLocallyCompact pairDataRadicalSecondCountable pairDataIntersectionMeasurable
  pairDataIntersectionBorel pairDataQuotientMeasurable pairDataQuotientBorel

open ActualConjugateLeviCoherence (LeviNormalization)

attribute [local instance] fixedPoleTopology in
/-- One pair of inverse isometric families on the whole unitary torus. At each
base point the normalized families and the phase factor through the same
real linear coordinate, including at zeros of the clearing product. -/
def TransverseNormalization {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))}
    (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (q m d : unramifiedRegularFunctions (fun a => (rationalNormCharacters H a).toMul))
    (k : Additive (rationalDiscreteValuationImage H)) (v : rationalImageImaginaryParameters H) : Prop :=
  let Z := unitaryToUnramified H
  let σ := fun y => m.val (Z y) / d.val (Z y)
  ∃ A B U, ClearedFamily Z q J A ∧ ClearedFamily Z q J' B ∧
    BalancedUnitary.{_,_,_,0} σ A B U ∧
    (∀ ξ y, U (rationalUnitaryUnramifiedCharacterRestrict f ξ * y) = U y) ∧
    ∀ x,
      let τ := complexTwist H x v
      let ρ := unitaryTwist H x v
      (∀ b, AnalyticOnNhd ℝ (fun a => U (ρ a) b) Set.univ) ∧
      (∀ c, AnalyticOnNhd ℝ (fun a => (U (ρ a)).symm c) Set.univ) ∧
      ∃ r s : ℂ → ℂ, IsOppositePair r s ∧
        (∀ a, ∀ᶠ z in 𝓝 (axis a),
          q.val (τ z) ^ 2 * (m.val (τ z) / d.val (τ z)) = (r z * s z)⁻¹) ∧
        (∀ a, axisRatio r s (axis a) = polarPhase (σ (ρ a))) ∧
        ∀ w : rationalImageImaginaryParameters H,
          let a := (w.val k).im
          let y := unitaryTwist H x w 1
          U y = U (ρ a) ∧
          axisRatio r s (axis a) = polarPhase (σ y) ∧
          (q.val (Z y) ≠ 0 ↔ AnalyticAt ℂ r (axis a) ∧ AnalyticAt ℂ s (axis a) ∧
            r (axis a) ≠ 0 ∧ s (axis a) ≠ 0) ∧
          q.val (Z y) ^ 2 * σ y = (r (axis a) * s (axis a))⁻¹ ∧
          (∀ h : Z y ∈ Ω, (U y).toLinearIsometry.toLinearMap =
            (r (axis a))⁻¹ • J ⟨Z y, h⟩) ∧
          (∀ h : Z y ∈ Ω', (U y).symm.toLinearIsometry.toLinearMap =
            (s (axis a))⁻¹ • J' ⟨Z y, h⟩)

namespace OppositeCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (C : OppositeCompact χ)
  (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (S : C.Data hG A) (b : InvariantPositiveForm A.representation)

local notation "L" => parameterScheme χ
local notation "R" => unramifiedRegularFunctions (normCharacters χ)

/-- A single clearing product and residual fraction giving both the canonical
scalar identity and the rank-one description on the twist space. -/
def MaximalNormalization (k : Additive (rationalDiscreteValuationImage L))
    (v : rationalImageImaginaryParameters L) : Prop :=
  ∃ (qs : List (RationalUnitaryBasisPole L)) (m d : R),
    let q := rationalUnitaryPoleProduct L qs
    algebraMap R _ (q ^ 2 * m) / algebraMap R _ d = S.scalar⁻¹ ∧
    FixedNormalization.{u,_,_,0} (Dynamic.Affine.centralizerHom χ)
      (C.forward hG A S b) (C.reverse hG A S b) q m d ∧
    TransverseNormalization (Dynamic.Affine.centralizerHom χ)
      (C.forward hG A S b) (C.reverse hG A S b) q m d k v

end OppositeCompact

/-- For a maximal proper parabolic, the transverse direction and coordinate
can be chosen independently of the square-integrable representation, compact
model, intertwining data and invariant positive form. -/
def MaximalUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    IsMaximalProper χ hG → ∃ k v, TransverseAxis (Dynamic.Affine.centralizerHom χ) k v ∧
      ∀ (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (_D : LeviNormalization χ A),
        Nonempty (OppositeCompact χ) ∧ ∀ C : OppositeCompact χ,
          Nonempty (C.Data hG A) ∧ Nonempty (InvariantPositiveForm A.representation) ∧
            ∀ (S : C.Data hG A) (b : InvariantPositiveForm A.representation),
              OppositeCompact.MaximalNormalization C hG A S b k v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
