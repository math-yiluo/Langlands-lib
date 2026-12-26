import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolation
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylPacketProof

/-! # Finite interpolation at the inverse images of one inducing class -/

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

set_option hygiene false in
local notation "Reps" => InvariantComparison.Representatives.{u, uV} a ha mu

variable (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
  (n : C.Lift t t.1) (A : Reps t)

set_option hygiene false in
local notation "model" => chosenLeviModel t.1
set_option hygiene false in
local notation "orbitType" => OrbitClass (model) (a t.1) (ha t.1) (mu t.1)

set_option maxHeartbeats 800000 in
private theorem summand_eval (v : Sections t) (B : Reps t)
    (e : (C.representative t t.1 n B).val.obj.representation.Equiv A.val.obj.representation) :
    (packetSummand C t n v t.2).val A =
      productInducedCoefficientTransport (decomposition t.1) (isClosed_radical t.1) e
        (C.fiberComparison t t.1 n B (v.val B)) := by
  have he (O : orbitType) (D : Reps ⟨t.1, O⟩)
      (E : D.val.obj.representation.Equiv A.val.obj.representation) :
      (packetSummand C t n v t.2).val A =
        productInducedCoefficientTransport (decomposition t.1) (isClosed_radical t.1) E
          ((packetSummand C t n v O).val D) := by
    have hO : O = t.2 := by
      have hD := SourceMeasure.mk_orbitClassBase_orbit (model) (a t.1) (ha t.1) (mu t.1) O
        (GlobalSynthesis.componentOrbitPoint a ha mu ⟨t.1, O⟩ D)
      have hA := SourceMeasure.mk_orbitClassBase_orbit (model) (a t.1) (ha t.1) (mu t.1) t.2
        (GlobalSynthesis.componentOrbitPoint a ha mu t A)
      refine hD.symm.trans (Eq.trans ?_ hA)
      exact congrArg (Quotient.mk _) (Subtype.ext
        (Quotient.sound ⟨IrreducibleAdmissibleRep.isoMk (SmoothRep.mkIso E)⟩))
    subst O
    exact (packetSummand C t n v t.2).property.1 D A E
  have h := he (targetOrbit C t t.1 n) (C.representative t t.1 n B) e
  rw [packetSummand_at] at h
  exact h.trans (congrArg (productInducedCoefficientTransport (decomposition t.1)
    (isClosed_radical t.1) e) (C.smoothComparison_apply t t.1 n v B))

private theorem exists_preimage (h : targetOrbit C t t.1 n = t.2) :
    ∃ B : Reps t, Nonempty ((C.representative t t.1 n B).val.obj.representation.Equiv
      A.val.obj.representation) := by
  have aux (O : orbitType) (ho : O = t.2) : ∃ D : Reps ⟨t.1, O⟩, D.val = A.val := by
    subst O
    exact ⟨A, rfl⟩
  obtain ⟨D, hD⟩ := aux _ h
  let D' := unitaryOrbitRepresentativeBaseEquiv (model).normCharacters
    (base a ha mu (C.target t t.1 n))
    (targetBaseMember a ha mu d t t.1 (C.centralizer_le t.1) n) D
  obtain ⟨B, hB⟩ := conjugateRepresentative_cover (C.centralizer_le t.1) (d t.1).compact n
    (model) (model) (base a ha mu t) D'
  refine ⟨B, ?_⟩
  have he : D'.val = A.val := hD
  rw [← he]
  exact hB

set_option maxHeartbeats 800000 in
private theorem finite_constraints :
    ∃ Φ : Set (Reps t), Φ.Finite ∧
      (∀ B ∈ Φ, (Quotient.mk _ B.val : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t.1)) ≠
        Quotient.mk _ A.val) ∧
      ∀ v : Sections t, (∀ B ∈ Φ, v.val B = 0) →
        (packetSummand C t n v t.2).val A = stabilizerTerm C t n A (v.val A) := by
  classical
  by_cases hfix : FixesInducing C t n A
  · refine ⟨∅, Set.finite_empty, by simp, fun v _ => ?_⟩
    rw [stabilizerTerm, dite_eq_left hfix]
    exact summand_eval C t n A v A (Classical.choice hfix)
  by_cases ho : targetOrbit C t t.1 n = t.2
  · obtain ⟨B, ⟨e⟩⟩ := exists_preimage C t n A ho
    refine ⟨{B}, Set.finite_singleton _, ?_, ?_⟩
    · rintro D (rfl : D = B) hd
      obtain ⟨f⟩ := Quotient.exact hd.symm
      let g := SmoothRep.equivOfIso
        ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t.1)).ι.mapIso f)
      exact hfix ⟨(conjugateInducingEquiv (model) (d t.1) (C.centralizer_le t.1) n
        (base a ha mu t) (A := A) (B := D) g).trans e⟩
    · intro v hv
      rw [summand_eval C t n A v B e, hv B (Set.mem_singleton _), map_zero,
        stabilizerTerm, dite_eq_right hfix]
      exact map_zero (productInducedCoefficientTransport (decomposition t.1)
        (isClosed_radical t.1) e)
  · refine ⟨∅, Set.finite_empty, by simp, fun v _ => ?_⟩
    rw [packetSummand_off C t n v _ (Ne.symm ho), stabilizerTerm, dite_eq_right hfix]
    rfl

set_option maxHeartbeats 1200000 in
theorem weylIsolation : WeylIsolationStatement.{u, uV} := by
  classical
  intro F _ _ _ _ G _ _ hG S i T _ a ha _ _ _ _ mu _ d C _ t lift hindex A z
  choose Φ hΦ hdiff he using fun w => finite_constraints C t (lift w) A
  let m := chosenLeviModel t.1
  let π := base a ha mu t
  have hsq := orbitRepresentative_isSquareIntegrable m (a t.1) (ha t.1) (mu t.1) t.2
  let := SourceMeasure.finite_literalDiscreteSeriesStabilizer m (a t.1) (ha t.1) hindex
    (mu t.1) (SourceMeasure.orbitClassBase m (a t.1) (ha t.1) (mu t.1) t.2)
  let : Finite (unitaryClassTwistStabilizer m.normCharacters (Quotient.mk _ π)) :=
    Finite.of_injective _ (unitaryClassStabilizerEquivDiscreteSeries m.normCharacters π
      (m.splitCenter (a t.1)) (m.splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsq).injective
  let := (isClosed_parabolic t.1).locallyCompactSpace
  obtain ⟨v, hv, hzero⟩ := exists_productInducedSmoothOrbitSection_finiteClasses
    m.normCharacters π m.unitaryCoordinates.toMulEquiv (decomposition t.1) (isClosed_radical t.1)
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact m.continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization A (⋃ w, Φ w) (Set.finite_iUnion hΦ)
    (by
      intro B hB
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hB
      exact hdiff w B hw) z
  have hvA : v.val A = z := hv
  have hterm (w : WeylClasses C t) :
      (packetSummand C t (lift w) v t.2).val A = stabilizerTerm C t (lift w) A z := by
    rw [← hvA]
    exact he w v (fun B hB => hzero B (Set.mem_iUnion.mpr ⟨w, hB⟩))
  refine ⟨v, hvA, hterm, ?_⟩
  simp only [packetSection, stabilizerSum, Submodule.coe_sum, Finset.sum_apply, hterm]

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
