import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceInvariantFourierWeylSumProof

/-! # Weyl sums for packets of individual smooth sections -/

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

/-- Relative Weyl classes from the inducing Levi to itself. -/
abbrev WeylClasses (t : Theta) :=
  SemistandardWeylConjugacyQuotient i t.1.toLevi t.1.toLevi (C.centralizer_le t.1)

/-- The actual smooth comparison at a compact lift, extended by zero to the other
orbits of the same parabolic. -/
def packetSummand (t : Theta) (n : C.Lift t t.1) (v : Sections t) :
    ∀ O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1), Sections ⟨t.1, O⟩ := by
  classical
  exact Pi.single (M := fun O => ↥(Sections ⟨t.1, O⟩)) (targetOrbit C t t.1 n)
    (C.smoothComparison t t.1 n v)

/-- The sum at each orbit retains the separate comparisons even when several
classes have the same target orbit. -/
def packetSection [Finite (relativeWeylGroup i)] (t : Theta)
    (lift : WeylClasses C t → C.Lift t t.1) (v : Sections t)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)) : Sections ⟨t.1, O⟩ :=
  ∑ w ∈ @Finset.univ _ (Fintype.ofFinite (WeylClasses C t)), packetSummand C t (lift w) v O

/-- The Fourier family of an individual Schwartz packet on the same parabolic,
with the source compact and measure normalizations. -/
def WeylPacketStatement : Prop :=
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
    (hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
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
    (t : Theta) (v : Sections t)
    (lift : WeylClasses C t → C.Lift t t.1),
    (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
    ∀ O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1),
      letI := hG.finite_relativeWeylGroup i hi
      (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK;
        rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT
          (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t v) ⟨t.1, O⟩) =
        (sourceWeylScale hG C.presentation hK t.1 : ℂ) • (packetSection C t lift v O).val

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
