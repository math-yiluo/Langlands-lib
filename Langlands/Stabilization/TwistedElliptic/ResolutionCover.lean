import Langlands.Stabilization.TwistedElliptic.ResolutionCharacters
import Langlands.Stabilization.TwistedElliptic.StableCovolumeProof
import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.GroupScheme.CentralIsogeny.ProjectionCentralIsogeny
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.AlgebraicGeometry.Picard.FieldDualSchemeSurjectionProof

/-! # A product cover of the stable centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

namespace TorusResolution

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

private theorem lift_over {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)}
    {X Y : Over (Spec (CommRingCat.of F))} (q : X ⟶ Y) [Surjective q.left]
    [LocallyOfFiniteType q.left] (y : Over.mk b ⟶ Y) : ∃ x, x ≫ q = y := by
  obtain ⟨x,hx⟩ := exists_lift_of_surjective (K := K) q.left y.left
  refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
  rw [← Over.w q, ← Category.assoc, hx, Over.w]

/-- Decomposition of points of the identity component, with the central
factor taken in the full group. -/
theorem decompose_neutral
    (hc : ∀ {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
      (a : A ⟶ identityComponent I), IsCentral a → IsCentral (a ≫ identityComponentι I))
    {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)}
    (x : Over.mk b ⟶ (identityComponent I).X) :
    ∃ z ∈ (center I).carrier (Over.mk b), ∃ c : Over.mk b ⟶ R.CI.X,
      z * (c ≫ R.derivedMap.hom.hom) = x ≫ (identityComponentι I).hom.hom := by
  obtain ⟨A,a,hA,hft,_,_,ha,hs⟩ := reductiveCentralTorusSurjectivity F _ _ R.dI
    R.coverI.isConnectedReductive R.coverI.isDerivedSubgroup
  have hD := R.coverI.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have hC := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hD.smooth
  have := hC.smooth
  have : Surjective (subgroupProductMap a R.dI).left := ⟨hs⟩
  have : LocallyOfFiniteType (subgroupProductMap a R.dI).left := by
    have : LocallyOfFiniteType ((subgroupProductMap a R.dI).left ≫ (identityComponent I).X.hom) := by
      rw [Over.w, Over.tensorObj_hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (identityComponent I).X.hom
  have : Surjective R.πI.hom.hom.left := R.coverI.isSimplyConnectedCover.isCentralIsogeny.surjective
  have : LocallyOfFiniteType R.πI.hom.hom.left := by
    have : LocallyOfFiniteType (R.πI.hom.hom.left ≫ R.DI.X.hom) := by rw [Over.w]; infer_instance
    exact locallyOfFiniteType_of_comp _ R.DI.X.hom
  obtain ⟨y, rfl⟩ := lift_over (subgroupProductMap a R.dI) x
  obtain ⟨c,hc'⟩ := lift_over R.πI.hom.hom (y ≫ snd _ _)
  refine ⟨_, hc a ha _ (y ≫ fst _ _), c, ?_⟩
  rw [subgroupProductMap, MonObj.comp_mul, MonObj.mul_comp, derivedMap]
  rw [← Category.assoc y (snd _ _), ← hc']
  simp only [Grp.comp_hom_hom, Category.assoc]

/-- Surjectivity of multiplication by the full centre and the derived cover
on geometric points gives an fpqc product cover. -/
theorem nonempty_productCover
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)) (x : Over.mk b ⟶ I.X),
      ∃ z ∈ (center I).carrier (Over.mk b), ∃ c : Over.mk b ⟶ R.CI.X,
        z * (c ≫ R.derivedMap.hom.hom) = x) : Nonempty R.ProductCover := by
  obtain ⟨Z,z,hz,hr⟩ := center_hasClosedRepresentative (G := I)
  have hzc : IsCentral z := (isCentral_iff_range_le_center z).mpr hr.2.le
  have : Mono z.hom.hom := hr.1
  have : Mono R.toralPartι.hom.hom := R.toralPartι_closed.mono_overHom
  obtain ⟨j,hj⟩ := SubgroupFunctor.exists_factor_of_range_le (hr.2.le.trans R.center_le_toralPart)
  let m := commutingSubgroupMultiplicationHom z R.derivedMap (hzc.commute_values _)
  have hm : Surjective m.hom.hom.left := by
    apply AbelianScheme.surjective_of_algClosed_point_lifting m.hom.hom
    intro K _ _ b x
    obtain ⟨w,hw,c,he⟩ := h K b x
    obtain ⟨a,rfl⟩ := SubgroupFunctor.mem_range.mp (hr.2.ge _ hw)
    exact ⟨CartesianMonoidalCategory.lift a c, (comp_subgroupMultiplication z R.derivedMap a c).trans he⟩
  have : IsClosedImmersion z.hom.hom.left := hz
  have : IsAffineHom Z.X.hom := hz.isAffineHom
  have : LocallyOfFiniteType Z.X.hom := by rw [← Over.w z.hom.hom]; infer_instance
  have hC := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  have := hC.smooth
  have : LocallyOfFiniteType (Z ⊗ R.CI).X.hom := by
    change LocallyOfFiniteType (Z.X ⊗ R.CI.X).hom
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsAffineHom (Z ⊗ R.CI).X.hom := by
    have : IsAffineHom (pullback.fst Z.X.hom R.CI.X.hom) :=
      MorphismProperty.pullback_fst _ _ hC.isAffineHom
    change IsAffineHom (Z.X ⊗ R.CI.X).hom
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsAffine (Z ⊗ R.CI).X.left := isAffine_of_isAffineHom (Z ⊗ R.CI).X.hom
  have : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  refine ⟨⟨Z ⊗ R.CI, m, fst _ _ ≫ j, snd _ _, ?_, inferInstance, flat_of_surjective m, hm⟩⟩
  intro U x
  rw [Grp.comp_hom_hom, Category.assoc, ← Grp.comp_hom_hom j, hj, Grp.fst_hom_hom,
    Grp.snd_hom_hom, commutingSubgroupMultiplicationHom_hom, subgroupMultiplication,
    MonObj.comp_mul]

end TorusResolution

namespace Centralizer

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- Every geometric point of the stable centralizer is a central point
times a point in its own identity component. -/
theorem stable_center_neutral {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)}
    (x : Over.mk b ⟶ (stable hG θ p).X) :
    ∃ z ∈ (center (stable hG θ p)).carrier (Over.mk b),
      ∃ d : Over.mk b ⟶ (identityComponent (stable hG θ p)).X,
        z * (d ≫ (identityComponentι _).hom.hom) = x := by
  have := projection_surjective hG θ p
  have := projection_locallyOfFiniteType hG θ p
  have : Mono (stableι hG θ p).hom.hom := (stableCentralizer hG θ p).1.mono_overHom
  obtain ⟨w,hw⟩ := TorusResolution.lift_over (AffineHomImage.projection (multiplication hG θ p)).hom.hom x
  obtain ⟨e, he⟩ := exists_stableIdentityIso hG θ p
  have he' : identityComponentι (full hG θ p).group ≫ (full hG θ p).hom =
      e.inv ≫ identityComponentι (stable hG θ p) ≫ stableι hG θ p := by
    rw [← he, e.inv_hom_id_assoc]
  let d : Over.mk b ⟶ (identityComponent (stable hG θ p)).X :=
    w ≫ snd (centralPart hG θ p).X (identityComponent (full hG θ p).group).X ≫ e.inv.hom.hom
  let t := d ≫ (identityComponentι (stable hG θ p)).hom.hom
  refine ⟨x * t⁻¹, ?_, d, inv_mul_cancel_right x t⟩
  apply center_comap_le_of_mono (stableι hG θ p) (Over.mk b)
  change (x * t⁻¹) ≫ (stableι hG θ p).hom.hom ∈ (center G).carrier (Over.mk b)
  rw [MonObj.mul_comp, GrpObj.inv_comp, ← hw, Category.assoc, comp_projection_stableι]
  have he'' := congrArg (fun f => f.hom.hom) he'
  simp only [Grp.comp_hom_hom] at he''
  have hz := centralPart_mem_center hG θ p _ (w ≫ fst _ _)
  rw [Category.assoc] at hz
  simpa only [t, d, Category.assoc, he'', mul_inv_cancel_right] using hz

/-- A product cover for every torus resolution of the stable centralizer. -/
def resolutionCover (R : TorusResolution (stableι hG θ p)) : R.ProductCover :=
  Classical.choice (R.nonempty_productCover (by
    intro K _ _ b x
    obtain ⟨z,hz,d,rfl⟩ := stable_center_neutral hG θ p x
    obtain ⟨w,hw,c,hc⟩ := R.decompose_neutral (isCentral_stable_of_identityComponent hG θ p) d
    exact ⟨z * w, ((center _).carrier _).mul_mem hz hw, c, by rw [mul_assoc, hc]⟩))

end Centralizer

end Langlands.Stabilization.TwistedElliptic
