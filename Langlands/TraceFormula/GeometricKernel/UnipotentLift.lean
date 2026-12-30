import Langlands.TraceFormula.GeometricKernel.TorusSemisimple
import Langlands.TraceFormula.GeometricKernel.RationalJordan
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Unipotent lifts along homomorphisms with central kernel -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.GaloisPointComparison

/-- The identity point is semisimple in every representation. -/
theorem isSemisimpleSection_one {F : Type w} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} :
    IsSemisimpleSection (1 : rationalPoints G) := by
  intro r ρ
  rw [map_one, Units.val_one, Matrix.toLin'_one]
  exact Module.End.isSemisimple_id

section AlgClosed

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {G A : GroupScheme (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- Over an algebraically closed field, a central rational point of a connected reductive
group is semisimple in every representation, since it lies in a maximal torus. -/
theorem isSemisimpleSection_of_mem_center (hG : IsConnectedReductive G) {z : rationalPoints G}
    (hz : z ∈ (center G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
    IsSemisimpleSection z := by
  have := hG.smooth
  have := hG.isAffineHom
  obtain ⟨T, j, hj⟩ := maximalTorusExistence k G
  have h := center_le_torusCentralizer j _ hz
  rw [maximalTorusCentralizer k G hG T j hj] at h
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp h
  exact isSemisimpleSection_of_isMaximalTorus hj t

/-- Two unipotent points with the same image under a homomorphism with central kernel are
equal: their quotient is central, hence semisimple, and Jordan decomposition is unique. -/
theorem unipotent_eq_of_map_eq (hG : IsConnectedReductive G) (q : G ⟶ A)
    (hq : IsCentral (kernelι q)) {u₁ u₂ : rationalPoints G} (h₁ : IsUnipotentSection u₁)
    (h₂ : IsUnipotentSection u₂) (h : rationalPoints.map q u₁ = rationalPoints.map q u₂) :
    u₁ = u₂ := by
  have := hG.smooth
  have := hG.isAffineHom
  have hz1 : (u₁⁻¹ * u₂) ≫ q.hom.hom = 1 := by
    change rationalPoints.map q (u₁⁻¹ * u₂) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hzc := (isCentral_kernelι_iff q).mp hq _ _ hz1
  have hcomm : (u₁⁻¹ * u₂) * u₁ = u₁ * (u₁⁻¹ * u₂) := (commute_of_mem_center hzc u₁).eq
  have hmul : (u₁⁻¹ * u₂) * u₁ = 1 * u₂ := by
    rw [hcomm, one_mul, mul_inv_cancel_left]
  exact (semisimple_unipotent_unique (isSemisimpleSection_of_mem_center hG hzc) h₁ hcomm
    isSemisimpleSection_one h₂ (by rw [one_mul, mul_one]) hmul).2

/-- Over an algebraically closed field, a unipotent point of the target of a surjective
homomorphism lifts to a unipotent point: lift it, and take the unipotent Jordan part. -/
theorem exists_unipotent_lift (hG : IsConnectedReductive G) (hA : IsConnectedReductive A)
    (q : G ⟶ A) [Surjective q.hom.hom.left] [LocallyOfFiniteType q.hom.hom.left]
    {v : rationalPoints A} (hv : IsUnipotentSection v) :
    ∃ u : rationalPoints G, IsUnipotentSection u ∧ rationalPoints.map q u = v := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hA.smooth
  have := hA.isAffineHom
  have hg : rationalPointLift q v ≫ q.hom.hom = v := rationalPointLift_comp q v
  obtain ⟨s, u, hsu, hc, hs, hu⟩ := exists_semisimple_mul_unipotent_point (rationalPointLift q v)
  have h := semisimple_unipotent_unique (hs.map q) (hu.map_of_hom q)
    (by rw [← map_mul, ← map_mul, hc]) isSemisimpleSection_one hv (by rw [one_mul, mul_one])
    (by rw [← map_mul, hsu, one_mul]; exact hg)
  exact ⟨u, hu, h.2⟩

end AlgClosed

section Rational

variable {F : Type w} [Field F] [CharZero F] {G A : GroupScheme (Spec (CommRingCat.of F))}

/-- Unipotence of a rational point persists over the algebraic closure. -/
theorem isUnipotentSection_rationalExtend (hG : IsConnectedReductive G) {u : rationalPoints G}
    (hu : IsUnipotentSection u) :
    IsUnipotentSection (rationalExtend F (AlgebraicClosure F) G u) := by
  have hGK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom (baseChanged F (AlgebraicClosure F) G).X.hom := hGK.isAffineHom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have hρK := isClosedSubgroup_baseChange_rep (AlgebraicClosure F) ρ hρ
  refine isUnipotentSection_of_isClosedSubgroup _ hρK ?_
  rw [RealCompactForm.rationalMatrix_baseChange_extend]
  obtain ⟨m, hm⟩ := hu n ρ
  refine ⟨m, ?_⟩
  change ((algebraMap F (AlgebraicClosure F)).mapMatrix
    (ρ.rationalMatrix u : Matrix (Fin n) (Fin n) F) - 1) ^ m = 0
  rw [← map_one (algebraMap F (AlgebraicClosure F)).mapMatrix, ← map_sub, ← map_pow, hm,
    map_zero]

/-- Unipotence over the algebraic closure descends to the ground field. -/
theorem isUnipotentSection_of_rationalExtend (hG : IsConnectedReductive G)
    {u : rationalPoints G}
    (hu : IsUnipotentSection (rationalExtend F (AlgebraicClosure F) G u)) :
    IsUnipotentSection u := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  refine isUnipotentSection_of_isClosedSubgroup ρ hρ ?_
  have h := hu n (ρ.baseChange (baseMap F (AlgebraicClosure F)))
  rw [RealCompactForm.rationalMatrix_baseChange_extend] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  apply Matrix.map_injective (algebraMap F (AlgebraicClosure F)).injective
  beta_reduce
  rw [Matrix.map_zero _ (map_zero _), ← hk]
  change (algebraMap F _).mapMatrix _ = _
  rw [map_pow, map_sub, map_one]
  rfl

/-- Conjugating the coefficients of a unipotent point gives a unipotent point. -/
theorem isUnipotentSection_rationalConjugate (hG : IsConnectedReductive G)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    {y : rationalPoints (baseChanged F (AlgebraicClosure F) G)} (hy : IsUnipotentSection y) :
    IsUnipotentSection (rationalConjugate F (AlgebraicClosure F) G σ y) := by
  have hGK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom (baseChanged F (AlgebraicClosure F) G).X.hom := hGK.isAffineHom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have hρK := isClosedSubgroup_baseChange_rep (AlgebraicClosure F) ρ hρ
  refine isUnipotentSection_of_isClosedSubgroup _ hρK ?_
  have hmat : ((ρ.baseChange (baseMap F (AlgebraicClosure F))).rationalMatrix
        (rationalConjugate F (AlgebraicClosure F) G σ y) :
          Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =
      ((ρ.baseChange (baseMap F (AlgebraicClosure F))).rationalMatrix y :
          Matrix (Fin n) (Fin n) (AlgebraicClosure F)).map σ.toRingHom := by
    rw [RealCompactForm.rationalMatrix_baseChange_conjugate ρ σ y]
    rfl
  rw [hmat, ← Matrix.map_one σ.toRingHom (map_zero _) (map_one _),
    ← Matrix.map_sub _ (map_sub σ.toRingHom)]
  exact (hy n _).map σ.toRingHom.mapMatrix

/-- **Unique unipotent lifts.** Let `q : G ⟶ A` be a surjective homomorphism, locally of finite
presentation, with central kernel, between connected reductive groups over a field of
characteristic zero. Every unipotent rational point of `A` is the image of exactly one
unipotent rational point of `G`. -/
theorem existsUnique_unipotent_lift (hG : IsConnectedReductive G) (hA : IsConnectedReductive A)
    (q : G ⟶ A) [Surjective q.hom.hom.left] [LocallyOfFinitePresentation q.hom.hom.left]
    (hq : IsCentral (kernelι q)) {v : rationalPoints A} (hv : IsUnipotentSection v) :
    ∃! u : rationalPoints G, IsUnipotentSection u ∧ rationalPoints.map q u = v := by
  let K := AlgebraicClosure F
  let b := baseMap F K
  have hGK := connectedReductiveFieldExtensionStatement F K G hG
  have hAK := connectedReductiveFieldExtensionStatement F K A hA
  let qK := (GroupScheme.baseChange b).map q
  have : Surjective qK.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b q.hom.hom inferInstance
  have : LocallyOfFinitePresentation qK.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) b q.hom.hom
      inferInstance
  have hqK : IsCentral (kernelι qK) := by
    have hc := (hq.baseChange b).comp (kernelBaseChangeIso b q).inv
    simpa only [kernelBaseChangeIso_inv_ι] using hc
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have hinj : ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left],
      Function.Injective (rationalExtend F K H) := by
    intro H _ x y h
    apply (rationalCoeffEquiv F H).injective
    apply GaloisPoint.extend_injective F K H
    simpa only [baseChangeCoeffEquiv_rationalExtend] using
      congrArg (baseChangeCoeffEquiv F K H) h
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨u', hu', hqu'⟩ := exists_unipotent_lift hGK hAK qK (isUnipotentSection_rationalExtend hA hv)
  have hfix : ∀ σ : K ≃ₐ[F] K, rationalConjugate F K G σ u' = u' := by
    intro σ
    apply unipotent_eq_of_map_eq hGK qK hqK (isUnipotentSection_rationalConjugate hG σ hu') hu'
    calc rationalPoints.map qK (rationalConjugate F K G σ u')
        = rationalConjugate F K G σ u' ≫ qK.hom.hom := rfl
      _ = rationalConjugate F K A σ (u' ≫ qK.hom.hom) :=
          (rationalConjugate_naturality F K q σ u').symm
      _ = rationalConjugate F K A σ (rationalExtend F K A v) := congrArg _ hqu'
      _ = rationalExtend F K A v := rationalConjugate_rationalExtend' K σ v
      _ = rationalPoints.map qK u' := hqu'.symm
  obtain ⟨u, hu⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K u' hfix
  refine ⟨u, ⟨isUnipotentSection_of_rationalExtend hG (hu ▸ hu'), hinj A ?_⟩, ?_⟩
  · rw [GaloisPointComparison.rationalExtend_map F K q u, hu, hqu']
  · rintro u₂ ⟨hu₂, hqu₂⟩
    apply hinj G
    rw [hu]
    apply unipotent_eq_of_map_eq hGK qK hqK (isUnipotentSection_rationalExtend hG hu₂) hu'
    rw [← GaloisPointComparison.rationalExtend_map F K q u₂, hqu₂, hqu']

end Rational

end Langlands.TraceFormula.GeometricKernel
