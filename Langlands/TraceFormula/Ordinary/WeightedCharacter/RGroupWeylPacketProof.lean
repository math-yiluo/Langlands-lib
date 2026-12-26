import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylPacket

/-! # Fourier transform of a single component by regrouping the constant term -/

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

set_option maxHeartbeats 800000 in
omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
private def leviEval (t : Theta) (ω : GlobalForm.OrbitPoint a ha mu t)
    (x : rationalPoints G × rationalPoints G) (y : levi t.1) : Sections t →ₗ[ℂ] ℂ where
  toFun v := orbitLeviCoefficient a ha mu d t v ω x y
  map_add' v v' := by
    unfold orbitLeviCoefficient unitaryOrbitLeviCoefficient productInducedLeviCoefficient
    rw [← LocallyConstant.add_apply, ← map_add]
    rfl
  map_smul' c v := by
    unfold orbitLeviCoefficient unitaryOrbitLeviCoefficient productInducedLeviCoefficient
    rw [RingHom.id_apply, ← LocallyConstant.smul_apply, ← map_smul]
    rfl

theorem packetSummand_at (t : Theta) (n : C.Lift t t.1) (v : Sections t) :
    packetSummand C t n v (targetOrbit C t t.1 n) = C.smoothComparison t t.1 n v := by
  classical
  exact Pi.single_eq_same (M := fun O => ↥(Sections ⟨t.1, O⟩)) (targetOrbit C t t.1 n)
    (C.smoothComparison t t.1 n v)

theorem packetSummand_off (t : Theta) (n : C.Lift t t.1) (v : Sections t)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1))
    (hne : O ≠ targetOrbit C t t.1 n) : packetSummand C t n v O = 0 := by
  classical
  exact Pi.single_eq_of_ne (M := fun O => ↥(Sections ⟨t.1, O⟩)) hne
    (C.smoothComparison t t.1 n v)

section Regroup

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  [Finite (relativeWeylGroup i)] (t : Theta) (lift : WeylClasses C t → C.Lift t t.1)
  (v : Sections t) (x : rationalPoints G × rationalPoints G) (y : levi t.1)

set_option hygiene false in
local notation "measureAt" => GlobalSynthesis.componentOrbitMeasure a ha mu hindex
set_option hygiene false in
local notation "OrbitOf" => OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
set_option hygiene false in
local notation "allClasses" => @Finset.univ _ (Fintype.ofFinite (WeylClasses C t))

private theorem regroup (Z : Finset (OrbitOf))
    (hZ : ∀ w, targetOrbit C t t.1 (lift w) ∈ Z)
    (hint : ∀ w, Integrable (fun ω => constantTermWeylOrbit C (lift w) v ω x y)
      (measureAt t)) :
    (∑ w ∈ allClasses, ∫ ω, constantTermWeylOrbit C (lift w) v ω x y ∂measureAt t) =
      ∑ O ∈ Z, ∫ ω, orbitLeviCoefficient a ha mu d ⟨t.1, O⟩ (packetSection C t lift v O) ω x y
        ∂measureAt ⟨t.1, O⟩ := by
  classical
  let L (O : OrbitOf) (w : WeylClasses C t) (ω : GlobalForm.OrbitPoint a ha mu ⟨t.1, O⟩) :=
    leviEval (d := d) ⟨t.1, O⟩ ω x y (packetSummand C t (lift w) v O)
  have hx (w : WeylClasses C t) := integral_constantTermWeylOrbit_eq C (lift w) hindex v
    (C.smoothComparison t t.1 (lift w) v) (C.smoothComparison_apply t t.1 (lift w) v) x y
  have hz (O : OrbitOf) (w : WeylClasses C t) (hne : O ≠ targetOrbit C t t.1 (lift w)) :
      L O w = 0 := by
    funext ω
    unfold L
    rw [packetSummand_off C t _ v O hne, map_zero]
    rfl
  have hi (O : OrbitOf) (w : WeylClasses C t) : Integrable (L O w) (measureAt ⟨t.1, O⟩) := by
    by_cases h : O = targetOrbit C t t.1 (lift w)
    · subst O
      simp only [L, packetSummand_at]
      exact (hx w).1.mp (hint w)
    · rw [hz O w h]
      exact integrable_zero _ _ _
  have he (O : OrbitOf) : (∫ ω, orbitLeviCoefficient a ha mu d ⟨t.1, O⟩
      (packetSection C t lift v O) ω x y ∂measureAt ⟨t.1, O⟩) =
      ∑ w ∈ allClasses, ∫ ω, L O w ω ∂measureAt ⟨t.1, O⟩ := by
    rw [← integral_finsetSum _ (fun w _ => hi O w)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact map_sum (leviEval (d := d) ⟨t.1, O⟩ ω x y) (fun w => packetSummand C t (lift w) v O)
      allClasses
  rw [Finset.sum_congr rfl (fun O _ => he O), Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (hZ w) (fun O _ h => by simp only [hz O w h,
    Pi.zero_apply, integral_zero])]
  simp only [L, packetSummand_at]
  exact (hx w).2

end Regroup

set_option maxHeartbeats 5000000 in
/-- Apply the common-Levi constant term and Fourier inversion on the Levi to
an arbitrary smooth component. -/
theorem weylPacket : WeylPacketStatement.{u, uV} := by
  classical
  intro F _ _ _ _ G _ _ hG S i T _ a ha _ _ _ _ mu _ d C _ hi ν hν K hK hPK hspecial hsrc
    N _ ρ hρ hd hmu hindex Q hQ hmem hsw hdelta hT t v lift hlift O
  have := hG.finite_relativeWeylGroup i hi
  have := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  -- the source normalizations
  obtain ⟨_, _, _, _, x0, _, hprop, heq⟩ := id hspecial
  have hSpecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup :=
    heq ▸ hprop
  have hn : SourceMeasure.IntrinsicQuotientNormalization a mu d := fun p => by
    rw [hd p, hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  have hhaar : ∀ p, SourceLeviQuotientHaar a mu (K := K) p := fun p => by
    unfold SourceLeviQuotientHaar
    rw [hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  have hsource : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) :=
    ⟨hSpecial, hd, hQ⟩
  have hmatch := leviNormalizationMatches_of_intrinsic C hn t
  have hVI := commonLeviConstantTerm C hindex Q hK hPK ρ hi hν hρ hspecial hsource hhaar
    hmem t v t.1 rfl hmatch lift hlift
  -- the analytic inputs of VII.1.2 on the Levi of `t`
  have hsq := orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
    (mu t.1) O
  obtain ⟨ΞL, hin⟩ := fourierAnalyticAt hK hPK ρ (chosenLeviModel t.1) (d t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) O)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    hG hi hν hSpecial hρ (hd t.1) hsq
  have : Nonempty (CompactOpenSubgroup (levi t.1)) := by
    obtain ⟨L, hLc, _⟩ := compactOpenCofinal t.1 (d t.1) ⊤
    exact ⟨⟨L, hLc⟩⟩
  let := hin.levi_left
  let := hin.levi_right
  let := hin.levi_inv
  -- the source measures on the split centre and the quotient
  let : MeasurableSpace
      (QuotientIntegration.LeftQuotient ((chosenLeviModel t.1).splitCenter (a t.1))) := borel _
  have : BorelSpace
      (QuotientIntegration.LeftQuotient ((chosenLeviModel t.1).splitCenter (a t.1))) := ⟨rfl⟩
  obtain ⟨nuQ, hνc, hνμ⟩ := SourceMeasure.exists_isCompatible_splitCenterSourceHaar
    (chosenLeviModel t.1) (a t.1) (ha t.1) K hK
  have hνμ' := hνμ.trans (hmu t.1).symm
  have hmass := SourceMeasure.mem_sourceCompact_of_mem_splitCenter (chosenLeviModel t.1)
    (a t.1) (ha t.1) hsrc
  have hmass1 := SourceMeasure.splitCenterSourceHaar_normKernel (chosenLeviModel t.1) (a t.1)
    (ha t.1) K hK hmass
  have hfin : SourceMeasure.splitCenterSourceHaar (chosenLeviModel t.1) (a t.1) (ha t.1) K hK
      (Subtype.val ⁻¹' (commonNormKernel (chosenLeviModel t.1).normCharacters :
        Set (levi t.1))) < ⊤ := by
    rw [hmass1]
    exact ENNReal.one_lt_top
  funext A
  apply productInducedCoefficientObject_ext
  intro x
  refine (rationalSemistandardFourierOrbit_eval_constantTerm hG hi hν hK hPK ρ hsw t.1
    (chosenLeviModel t.1) (d t.1) (hdelta t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) O)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsq
    (fun A => hT t.1 A.val (unitaryOrbitRepresentative_isDiscreteSeries _ _ _ _ _ hsq A))
    _ _ _ _ hin _ A x).trans ?_
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
    ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩
  let W := @Finset.univ _ (Fintype.ofFinite (WeylClasses C t))
  let Z := insert O (W.image fun w => targetOrbit C t t.1 (lift w))
  have hZ (w : WeylClasses C t) : targetOrbit C t t.1 (lift w) ∈ Z :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, @Finset.mem_univ _ (Fintype.ofFinite _) w, rfl⟩)
  have hO : O ∈ Z := Finset.mem_insert_self _ _
  have h5b := SourceMeasure.coefficientFourierTransform_leviOrbitSum (chosenLeviModel t.1)
    (a t.1) (ha t.1) (hindex t.1) (mu t.1)
    (μA := SourceMeasure.splitCenterSourceHaar (chosenLeviModel t.1) (a t.1) (ha t.1) K hK)
    hfin hνc hνμ' (d t.1) (packetSection C t lift v) Z id O A x
    (sourceWeylScale hG C.presentation hK t.1 : ℂ)
    hin.levi_weights (hin.orbit_tempered A) hin.levi_xi_inv hin.levi_height_inv
    (Space.constantTermInd hin.constant_term hin.constant_term_estimate
      (rationalTranslationWeights K.isOpen hK hPK ρ) hin.levi_translations
      (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t v) x) ?hf
  case hf =>
    intro y
    refine ((hVI x y).2.2).trans ?_
    rw [Complex.real_smul]
    congr 1
    unfold semistandardWeylConjugacySum
    rw [integral_finsetSum _ (fun w _ => (hVI x y).2.1 w)]
    exact regroup C hindex t lift v x y Z hZ (hVI x y).2.1
  refine h5b.trans ?_
  simp only [hmass1, ENNReal.toReal_one, Complex.ofReal_one, one_mul, id_eq,
    Finset.sum_ite_eq', hO, ite_true, Pi.smul_apply, semistandardCoefficientEval_smul]

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
