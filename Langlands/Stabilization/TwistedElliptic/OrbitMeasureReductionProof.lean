import Langlands.Stabilization.TwistedElliptic.OrbitMeasure
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Analysis.Local.NormalSubgroupModularCharacter
import Langlands.Global.AdelicParabolicModulusProof
import Langlands.Global.AdelicGroupPolish
import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof
import Langlands.Stabilization.TwistedElliptic.OrbitMeasureReduction

/-! # Orbit measures from reductivity of the stable identity component: proof

If the adelic points of a closed subgroup and of the ambient group are unimodular, quotient
measures exist and are unique. Reductivity of the identity component `I⁰` of the stable
centralizer makes `I⁰(𝔸)` unimodular; the modular character of `I(𝔸)` is then trivial on the
normal subgroup `I⁰(𝔸)` with compact coset space, hence trivial.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NNReal RestrictedProduct

namespace Langlands.Stabilization.TwistedElliptic

universe u

namespace OrbitMeasureReductionProof

open GroupScheme Global Centralizer QuotientIntegration

section Generic

/-- A continuous character to `ℝ≥0` trivial on a subgroup with compact coset space is trivial. -/
theorem eq_one_of_compact_leftQuotient {X : Type*} [Group X] [TopologicalSpace X]
    (N : Subgroup X) [CompactSpace (LeftQuotient N)] (φ : X →* ℝ≥0) (hφ : Continuous φ)
    (hN : ∀ n ∈ N, φ n = 1) (x : X) : φ x = 1 := by
  have hinv : ∀ y z : X, (QuotientGroup.rightRel N) y z → φ y = φ z := by
    intro y z hyz
    have h := hN _ (QuotientGroup.rightRel_apply.mp hyz)
    rw [map_mul, map_inv] at h
    have hy : φ y ≠ 0 := by
      intro h0
      have h1 := congrArg φ (mul_inv_cancel y)
      rw [map_mul, h0, zero_mul, map_one] at h1
      exact zero_ne_one h1
    have := congrArg (· * φ y) h
    simp only [one_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one] at this
    exact this.symm
  let ψ : LeftQuotient N → ℝ≥0 := Quotient.lift φ hinv
  have hψ : Continuous ψ := continuous_quot_lift _ hφ
  obtain ⟨M, hM⟩ := (isCompact_range hψ).bddAbove
  have hbound : ∀ y : X, φ y ≤ M := fun y => hM ⟨Quotient.mk _ y, rfl⟩
  have hle : ∀ y : X, φ y ≤ 1 := by
    intro y
    by_contra hy
    replace hy := not_le.mp hy
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hy
    have := hbound (y ^ n)
    rw [map_pow] at this
    exact absurd this (not_le.mpr hn)
  apply le_antisymm (hle x)
  have h1 : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  by_contra hx
  replace hx := not_le.mp hx
  have : φ x⁻¹ * φ x < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle x⁻¹)) hx
  exact absurd h1 this.ne

end Generic

section Measures

variable {F : Type u} [Field F] [NumberField F]

theorem adelicImageEquiv_apply {I G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine I.X.left] [IsAffine G.X.left] (i : I ⟶ G)
    (hemb : IsEmbedding (AdelicGroupPoints.map F I G i)) (x : AdelicGroupPoints F I) :
    AdelicGroupPoints.rangeEquiv F i hemb x = (AdelicGroupPoints.map F I G i).toMonoidHom.rangeRestrict x :=
  rfl

/-- If the adelic points of the source and target are unimodular and the adelic map is a closed
embedding, every pair of Haar measures has a unique compatible quotient measure. -/
theorem hasOrbitMeasures_of_modularCharacter {I G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine I.X.left] [LocallyOfFiniteType I.X.hom] [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (i : I ⟶ G)
    (hemb : IsClosedEmbedding (AdelicGroupPoints.map F I G i))
    (hI : ∀ x : AdelicGroupPoints F I, modularCharacter x = 1)
    (hG : ∀ x : AdelicGroupPoints F G, modularCharacter x = 1) :
    HasOrbitMeasures i := by
  unfold HasOrbitMeasures IsOrbitMeasure
  refine ⟨hemb, fun m dg hm hdg => ?_⟩
  let H := adelicImage i
  have hH : IsClosed (H : Set (AdelicGroupPoints F G)) := hemb.isClosed_range
  let : MeasurableSpace (Orbit i) := borel _
  let : BorelSpace (Orbit i) := ⟨rfl⟩
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (H : Set (AdelicGroupPoints F G)))
  let e : AdelicGroupPoints F I ≃ₜ* H := AdelicGroupPoints.rangeEquiv F i hemb.isEmbedding
  have he : onImage i m = m.map e := rfl
  have : m.IsHaarMeasure := hm
  have : dg.IsHaarMeasure := hdg
  have : (onImage i m).IsHaarMeasure := by rw [he]; infer_instance
  have : (onImage i m).Regular := by rw [he]; exact Regular.map e.toHomeomorph
  have : dg.Regular := inferInstance
  have hH1 : ∀ h : H, modularCharacter h = 1 := by
    intro h
    obtain ⟨x, rfl⟩ := e.surjective h
    rw [Langlands.Aubert.General.modularCharacter_continuousMulEquiv e x, hI x]
  have : (onImage i m).IsMulRightInvariant :=
    Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one hH1 _
  have : dg.IsMulRightInvariant :=
    Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one hG _
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH dg (onImage i m)
  refine ⟨ν, ⟨hm, hdg, inferInstance, hν⟩, ?_⟩
  rintro dq ⟨-, -, _, hdq⟩
  exact IsCompatible.unique hH hdq hν

end Measures

section Component

variable {F : Type u} [Field F] [NumberField F]

/-- The adelic points of the identity component form a normal subgroup. -/
theorem adelicImage_identityComponentι_normal (H : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth H.X.hom] [IsAffineHom H.X.hom] : (adelicImage (identityComponentι H)).Normal where
  conj_mem n hn g := by
    obtain ⟨y, rfl⟩ := hn
    obtain ⟨z, hz⟩ := IdentityComponent.isNormal_range_identityComponentι H _ g
      (AdelicGroupPoints.map F _ H (identityComponentι H) y) (Subgroup.mem_top g) ⟨y, rfl⟩
    exact ⟨z, hz⟩

/-- If a closed subgroup with normal adelic image has unimodular adelic points and the adelic
coset space is compact, the ambient group has unimodular adelic points. -/
theorem modularCharacter_eq_one_of_normal {K H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (j : K ⟶ H)
    (hemb : IsClosedEmbedding (AdelicGroupPoints.map F K H j)) (hnormal : (adelicImage j).Normal)
    (h0 : ∀ x : AdelicGroupPoints F K, modularCharacter x = 1)
    (hcpt : HasCompactOrbit j) (x : AdelicGroupPoints F H) :
    modularCharacter x = 1 := by
  let N := adelicImage j
  have hN : IsClosed (N : Set (AdelicGroupPoints F H)) := hemb.isClosed_range
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  let e : AdelicGroupPoints F K ≃ₜ* N := AdelicGroupPoints.rangeEquiv F j hemb.isEmbedding
  have hN1 : ∀ n ∈ N, modularCharacter n = 1 := by
    intro n hn
    let : MeasurableSpace (LeftQuotient N) := borel _
    let : BorelSpace (LeftQuotient N) := ⟨rfl⟩
    let : MeasurableSpace (AdelicGroupPoints F H ⧸ N) := borel _
    let : BorelSpace (AdelicGroupPoints F H ⧸ N) := ⟨rfl⟩
    refine Eq.trans (modularCharacter_normalSubgroup N hN ⟨n, hn⟩).symm ?_
    obtain ⟨y, hy⟩ := e.surjective ⟨n, hn⟩
    rw [← hy, Langlands.Aubert.General.modularCharacter_continuousMulEquiv e y, h0 y]
  have : CompactSpace (LeftQuotient N) := hcpt
  exact eq_one_of_compact_leftQuotient N modularCharacter
    Langlands.Haar.continuous_modularCharacter_of_locallyCompact hN1 x

end Component

section Assembly

/-- The orbit measure statement, from reductivity of the identity component of the stable
centralizer and compactness of the adelic component quotient. -/
theorem orbitMeasureStatement_of_inputs
    (hred : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      letI := hG.isAffineHom
      IsQuasiSemisimple θ p → IsConnectedReductive (identityComponent (stable hG θ p)))
    (hcpt : ∀ {F : Type u} [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F)))
      [Smooth H.X.hom] [IsAffineHom H.X.hom], HasCompactOrbit (identityComponentι H)) :
    OrbitMeasureStatement.{u} := by
  intro F _ _ G hG θ p hp
  let := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : LocallyOfFiniteType G.X.hom := by have := hG.smooth; infer_instance
  let I := stable hG θ p
  have : IsAffineHom (identityComponent I).X.hom :=
    IdentityComponent.isAffineHom_identityComponent I
  have : Smooth (identityComponent I).X.hom := IdentityComponent.smooth_identityComponent I
  have : IsAffine (identityComponent I).X.left :=
    isAffine_of_isAffineHom (identityComponent I).X.hom
  have : LocallyOfFiniteType (identityComponent I).X.hom := inferInstance
  have hI0 := AdelicGroupPoints.modularCharacter_eq_one_of_isConnectedReductive F
    (identityComponent I) (hred hG θ p hp)
  have hcI := hcpt I
  have hI :=
    modularCharacter_eq_one_of_normal (identityComponentι I) (AdelicGroupPoints.isClosedEmbedding_map F _ _ _)
      (adelicImage_identityComponentι_normal I) hI0 hcI
  have hGu : ∀ x : AdelicGroupPoints F G, modularCharacter x = 1 :=
    AdelicGroupPoints.modularCharacter_eq_one_of_isConnectedReductive F G hG
  have hcl : IsClosedImmersion (stableι hG θ p).hom.hom.left := (stableCentralizer hG θ p).1
  refine ⟨?_, ?_, hcI⟩
  · exact hasOrbitMeasures_of_modularCharacter _ (AdelicGroupPoints.isClosedEmbedding_map F _ _ _) hI hGu
  · exact hasOrbitMeasures_of_modularCharacter _ (AdelicGroupPoints.isClosedEmbedding_map F _ _ _) hI0 hI

end Assembly

end OrbitMeasureReductionProof

/-- Reductivity of the identity component of the stable centralizer implies
`OrbitMeasureStatement`. -/
theorem orbitMeasureReduction : OrbitMeasureReductionStatement.{u} :=
  fun hred => OrbitMeasureReductionProof.orbitMeasureStatement_of_inputs hred
    adelicComponentCompact

end Langlands.Stabilization.TwistedElliptic
