import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolation

/-! # Realizing stabilizer sums on normalized induction -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
open Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylDescent InvariantComparison Association

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

set_option hygiene false in
local notation "Reps" => InvariantComparison.Representatives.{u, uV} a ha mu

/-- The inducing stabilizer sum is in the image of evaluation of the Fourier family.
The corresponding endomorphism is itself a Schwartz operator. -/
def WeylImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ p, IsAffine (T p).X.left]
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, (rationalPoints.map (a p)).range.Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    [∀ p, (mu p).IsInvInvariant]
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (_hspecial : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (_hsrc : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup)
    (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (_hρ : IsClosedSubgroup ρ)
    (_hd : ∀ p, (d p).compact = K)
    (_hmu : ∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK)
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))
    (_hQ : ∀ t, (Q t).compact = K)
    (_hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation)
    (t : Theta)
    (lift : WeylClasses C t → C.Lift t t.1),
    (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
    ∀ (A : Reps t) (z : orbitFiber A.val),
      letI := hG.finite_relativeWeylGroup i hi
      letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
      letI : Nonempty (CompactOpenSubgroup (rationalPoints G)) := ⟨⟨K, hK⟩⟩
      letI : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
      let hsq := unitaryOrbitRepresentative_isDiscreteSeries _ _ _ _ _
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
          (mu t.1) t.2) A
      let E := (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj
      let e := rationalSemistandardFourierTensorEquiv hG t.1 (d t.1) (hdelta t.1) A.val.obj
        _ _ (mu t.1) hsq
      let hE := rationalSemistandardFourierAdmissible t.1 (d t.1) A.val.obj _ _ (mu t.1) hsq
      (∃ f : RationalSchwartzSpace hK hPK ρ,
        rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT f t A =
          stabilizerSum C t lift A z) ∧
      ∃ g : RationalSchwartzSpace hK hPK ρ,
        schwartzAction (rationalL2Weights K.isOpen hK hPK ρ hsw) hE (hT t.1 A.val hsq) g =
          coefficientTensorToEnd E (e (stabilizerSum C t lift A z))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
