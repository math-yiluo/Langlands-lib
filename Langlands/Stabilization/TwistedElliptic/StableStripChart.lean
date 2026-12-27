import Langlands.Stabilization.TwistedElliptic.StableNormOneVolume
import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaInputs
import Langlands.Stabilization.TwistedElliptic.SplitMeasureReduction
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup

/-! # Strip charts and covolumes for groups with a central split component of the neutral group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I : GroupScheme (Spec (CommRingCat.of F))}

/-- Compute the covolume of an arbitrary Haar scale by its expression in the chart. -/
theorem hasCovolumes_of_stripChart [IsAffine I.X.left] [LocallyOfFiniteType I.X.hom]
    (htor : Finite (characterTorsion I)) (B : StripChart F I)
    (hfin : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F I)) : HasCovolumes I := by
  intro m hm
  obtain ⟨a, ha, hma⟩ := B.exists_eq_chartMeasure m
  let c := normOneRationalQuotientHaarMeasure F I Set.univ
  have hc : 0 < c.toReal := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (normOneRationalQuotientHaarMeasure_ne_zero F I))
    (measure_ne_top _ _)
  have hk : 0 < (Nat.card (characterTorsion I) : ℝ) := by
    have : Nonempty (characterTorsion I) := ⟨0⟩
    exact_mod_cast Nat.card_pos (α := characterTorsion I)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ha
  refine ⟨(Nat.card (characterTorsion I) : ℝ) * (a * c.toReal),
    hm, mul_pos hk (mul_pos ha' hc), htor, ⟨_, B.basis, B.isBasis⟩,
    ⟨_, LeftCosetSpace.isFundamentalDomain _ (isDiscrete_rationalSubgroup F I) m⟩, ?_⟩
  intro n χ hχ D hD
  rw [hma] at hD ⊢
  rw [B.chartMeasure_strip _ hχ hD, Measure.smul_apply, Measure.nnreal_smul_coe_apply,
    StripChart.haar_normOneDomain, ENNReal.toReal_mul, ENNReal.coe_toReal]

variable [Smooth I.X.hom] [IsAffineHom I.X.hom]

/-- Points of the positive centre commute with every adelic point and
come from the identity component. -/
theorem positiveCentre_lift_commute [IsAffine I.X.left] (x : positiveCentre I) :
    x.val ∈ adelicImage (identityComponentι I) ∧
    ∀ y : AdelicGroupPoints F I, x.val * y = y * x.val := by
  obtain ⟨A, a, hs⟩ := exists_isSplitComponent I
  have hx : x.val ∈ PositiveRealTorus.imageSubgroup F A I a :=
    positiveCentre_eq_imageSubgroup hs ▸ x.property
  obtain ⟨z, _, hz⟩ := hx
  change AdelicGroupPoints.map F A.toGrp I a z = x.val at hz
  rw [← hz]
  refine ⟨?_, StripChart.map_mul_comm_of_isCentral hs.1.2 z⟩
  obtain ⟨b, hb, _⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus I hs.1.1.1 a
  rw [← hb, map_comp_apply_of_hom]
  exact ⟨_, rfl⟩

/-- The inverse of a logarithmic chart of the positive centre supplies the
section required for the strip formula. -/
theorem hasCovolumes_of_centreLog [IsAffine I.X.left] [Module.Finite ℤ (rationalCharacters I)]
    (hL : LogBox.IsLogChart (centreLog I))
    (hi : Function.Injective (realCharacterDualMap F (identityComponent I) I (identityComponentι I))) :
    HasCovolumes I := by
  obtain ⟨n, χ, hχ⟩ := LogBox.exists_isBasis (X := rationalCharacters I)
  let e := LogBox.chart hL hχ
  let B : StripChart F I := {
    rank := n
    basis := χ
    isBasis := hχ
    lift := fun v => (e.symm v).val
    continuous := continuous_subtype_val.comp e.symm.continuous
    coordinates := LogBox.apply_chart_symm hL hχ
    commute := fun v q _ => (positiveCentre_lift_commute (e.symm v)).2 q }
  apply hasCovolumes_of_stripChart LogBox.finite_torsion B
  exact normOneFiniteVolume_of_identityComponent hi B
    (fun v => (positiveCentre_lift_commute (e.symm v)).1)

omit [NumberField F] in
/-- A split component of the identity component that is central in the full
group is maximal there as well. -/
theorem isSplitComponent_comp_identityComponentι
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ identityComponent I}
    (hs : IsSplitComponent a) (hc : IsCentral (a ≫ identityComponentι I)) :
    IsSplitComponent (a ≫ identityComponentι I) := by
  have hj := IdentityComponent.isClosedSubgroup_identityComponentι I
  refine ⟨⟨hs.1.1.comp hj, hc⟩, ?_⟩
  intro T t ht f hf
  obtain ⟨b, hb, _⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus I ht.1.1 t
  rw [← hb] at ht hf
  have hm : Mono (identityComponentι I).hom.hom := Over.mono_of_mono_left _
  apply hs.2 T b ⟨IsSplitSubtorus.of_comp hj ht.1, IsCentral.of_comp hm ht.2⟩ f
  apply (cancel_mono (identityComponentι I)).mp
  rw [Category.assoc, hf]

omit [NumberField F] [Smooth I.X.hom] [IsAffineHom I.X.hom] in
/-- The hypotheses on character restriction for the full group force injectivity
on real duals from the connected group if its split component stays central. -/
theorem injective_realCharacterDualMap_of_splitComponent
    {C : GroupScheme (Spec (CommRingCat.of F))} (i : C ⟶ I) (hC : IsConnectedReductive C)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ C}
    (hs : IsSplitComponent a) (hfi : (characterRestrict (a ≫ i)).range.FiniteIndex) :
    Function.Injective (realCharacterDualMap F C I i) := by
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hC hs
  have := characterRestrictionFiniteIndexStatement F C hC A a hs
  have hk : (characterRestrict a).ker ≤ AddCommGroup.torsion (rationalCharacters C) := by
    intro x hx
    rw [hinj (hx.trans (map_zero _).symm)]
    exact zero_mem _
  have hsurj : Function.Surjective (realCharacterDualMap F A.toGrp C a) :=
    (realCharacterDualTorsionEquiv F C A.toGrp a hk).surjective
  intro x y h
  obtain ⟨v, rfl⟩ := hsurj x
  obtain ⟨w, rfl⟩ := hsurj y
  rw [realCharacterDualMap_comp_apply, realCharacterDualMap_comp_apply] at h
  rw [realCharacterDualMap_injective_of_finiteIndex _ hfi h]

/-- The character and centrality inputs for the existence of covolumes. -/
theorem hasCovolumes_of_splitComponent [IsAffine I.X.left] [Module.Finite ℤ (rationalCharacters I)]
    (hC : IsConnectedReductive (identityComponent I))
    (hcent : ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ identityComponent I),
      IsSplitComponent a → IsCentral (a ≫ identityComponentι I))
    (hsplit : ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ I),
      IsSplitComponent a →
        (characterRestrict a).ker ≤ AddCommGroup.torsion (rationalCharacters I) ∧
        (characterRestrict a).range.FiniteIndex) : HasCovolumes I := by
  apply hasCovolumes_of_centreLog (isLogChart_of_isSplitComponent hsplit)
  have : IsAffine (identityComponent I).X.left := isAffine_of_isAffineHom (identityComponent I).X.hom
  obtain ⟨A, a, ha⟩ := exists_isSplitComponent (identityComponent I)
  have hs := isSplitComponent_comp_identityComponentι ha (hcent A a ha)
  exact injective_realCharacterDualMap_of_splitComponent (identityComponentι I) hC ha
    (hsplit A _ hs).2

end Langlands.Stabilization.TwistedElliptic
