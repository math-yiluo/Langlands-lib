import Langlands.Representation.Plancherel.DynamicCommonLeviPairPoleData
import Langlands.Representation.Plancherel.StandardIntertwiningAmbientTwistLaws

/-! # Ambient twists in the compact standard integral -/

noncomputable section

set_option maxHeartbeats 6400000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u uV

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

/-- In the compact picture, translation by an ambient twist trivial on
both radicals and the compact preserves the domain and operator, including
comparison of arbitrary continuations on their common regular locus. -/
def AmbientTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (hψK : ∀ g : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
    (hψ'K : ∀ g : RationalPoint F G.X,
      ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
      (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (τ : unramifiedCharacters (normCharacters χ))
    (eta : Induction.SmoothCharacter ℂ (RationalPoint F G.X)),
    radical ψ ≤ eta.toMonoidHom.ker → radical ψ' ≤ eta.toMonoidHom.ker →
    K.toSubgroup ≤ eta.toMonoidHom.ker →
    (∀ m : levi χ, (parameterTransport χ τ).val m = eta.toMonoidHom m.val) →
    let Ω := pairFullDomainRegion χ K hK ψ hψ ψ' A
    let J := compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A
    (∀ z, τ * z ∈ Ω ↔ z ∈ Ω) ∧
    (∀ z (hz : z ∈ Ω) (ht : τ * z ∈ Ω), J ⟨τ * z, ht⟩ = J ⟨z,hz⟩) ∧
    ∀ (p q : RationalOperatorContinuationData Ω J) (D : Set (unramifiedCharacters (normCharacters χ))),
      IsOpen D → D.Nonempty → D ⊆ Ω →
      ∀ z (hz : z ∈ q.regularRegion) (ht : τ * z ∈ p.regularRegion),
        p.continuedOperator ⟨τ * z,ht⟩ = q.continuedOperator ⟨z,hz⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
