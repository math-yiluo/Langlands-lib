import Langlands.Stabilization.TwistedElliptic.ToralCorrectionProof

/-! # The transport on adelic classes of a corrected alignment -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H} {A : R.Alignment S e}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace Alignment.Correction

variable (B : A.Correction)

include B

/-- Restrict the discrepancy on the covering torus to the stable covering torus. -/
theorem actA (σ : Gal F) (x : Geom R.Ssc.toGrp) :
    σ • geomIso A.a x = geomIso A.a (σ • x) *
      atGeom (B.Z σ) (onPoints R.r (σ • onPoints R.f x)) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_rf_eq_one S
  obtain ⟨y, rfl⟩ := geom_divisible R.maxSsc.1 hn x
  have hc : onPoints R.v (onPoints R.r (onPoints R.f y)) = 1 := by
    rw [← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp]
    exact R.complex _ y
  have he : onPoints S.f (σ • geomIso A.a y /
      (geomIso A.a (σ • y) * atGeom (B.Z σ) (onPoints R.r (σ • onPoints R.f y)))) = 1 := by
    rw [map_div, div_eq_one, onPoints_smul S.f, A.stable, B.actB, map_mul (onPoints S.f),
      A.stable, onPoints_smul R.f, hc, smul_one]
    simp only [atGeom, map_one, mul_one]
  have h := hk _ ((congrArg (onPoints S.r) he).trans (map_one _))
  rw [div_pow, div_eq_one, mul_pow] at h
  simpa only [atGeom, map_pow, smul_pow'] using h

/-- The three-action identity for the second homotopy on geometric points. -/
theorem actW (σ τ υ : Gal F) (x : Geom R.V.toGrp) :
    σ • atGeom (B.W τ υ) ((τ * υ) • x) =
      atGeom (B.W (σ * τ) υ) (((σ * τ) * υ) • x) *
        atGeom (B.W σ τ) ((σ * τ) • (υ • x)) / atGeom (B.W σ (τ * υ)) ((σ * (τ * υ)) • x) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_rf_eq_one S
  obtain ⟨y, rfl⟩ := geom_divisible R.torusV hn x
  have he : onPoints S.f ((σ • atGeom (B.W τ υ) ((τ * υ) • y)) /
      (atGeom (B.W (σ * τ) υ) (((σ * τ) * υ) • y) *
        atGeom (B.W σ τ) ((σ * τ) • (υ • y)) / atGeom (B.W σ (τ * υ)) ((σ * (τ * υ)) • y))) = 1 := by
    simp only [map_div, map_mul, onPoints_smul, B.second]
    simp only [smul_div', smul_mul', ← mul_smul, mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one]
    abel
  have h := hk _ ((congrArg (onPoints S.r) he).trans (map_one _))
  rw [div_pow, div_eq_one, div_pow, mul_pow] at h
  simpa only [atGeom, map_pow, smul_pow'] using h

end Alignment.Correction

variable [NumberField F]

private theorem wide_action_mul (T : GroupScheme (Spec (CommRingCat.of F)))
    (σ τ : Gal F) (x : WidePoints T) :
    action T (σ * τ) x = action T σ (action T τ x) := by
  rw [map_mul]
  rfl

namespace Alignment

theorem stable_wide (A : R.Alignment S e) (x : WidePoints R.Ssc.toGrp) :
    atWide A.b.hom (wideMap R.f x) = wideMap S.f (atWide A.a.hom x) := by
  have h : (bc).map R.f ≫ A.b.hom = A.a.hom ≫ (bc).map S.f := by
    apply hom_ext_geom_torus R.maxSsc.1 S.maxTsc.1
    intro y
    simp only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
    exact (A.stable y).symm
  rw [← atWide_baseChange, ← atWide_comp, h, atWide_comp, atWide_baseChange]

theorem differential_wide (A : R.Alignment S e) (x : WidePoints R.Tsc.toGrp) :
    atWide A.c.hom (wideMap (R.r ≫ R.v) x) = wideMap (S.r ≫ S.v) (atWide A.b.hom x) := by
  have h : (bc).map (R.r ≫ R.v) ≫ A.c.hom = A.b.hom ≫ (bc).map (S.r ≫ S.v) := by
    apply hom_ext_geom_torus R.maxTsc.1 S.torusV
    intro y
    simp only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
      StableIndexCount.onPoints_comp, ← WeylPoints.geomIso_eq_atGeom, A.cover, A.quotient]
  rw [← atWide_baseChange, ← atWide_comp, h, atWide_comp, atWide_baseChange]

namespace Correction

variable (B : A.Correction)

include B

theorem actA_wide (σ : Gal F) (x : WidePoints R.Ssc.toGrp) :
    action S.Ssc.toGrp σ (atWide A.a.hom x) = atWide A.a.hom (action R.Ssc.toGrp σ x) *
      atWide (B.Z σ) (wideMap R.r (action R.Tsc.toGrp σ (wideMap R.f x))) := by
  let g := A.a.hom * ((bc).map R.f ≫ (bc).map R.r ≫ B.Z σ)
  have hg : ∀ y, atGeom g (σ • y) = σ • atGeom A.a.hom y := by
    intro y
    simpa only [g, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
      ← onPoints_smul, WeylPoints.geomIso_eq_atGeom] using (B.actA σ y).symm
  rw [action_atWide_of_geom R.maxSsc.1 S.maxSsc.1 σ A.a.hom g hg, action_wideMap]
  simp only [g, atWide_mul, atWide_comp, atWide_baseChange]

theorem actB_wide (σ : Gal F) (x : WidePoints R.Tsc.toGrp) :
    action S.Tsc.toGrp σ (atWide A.b.hom x) = atWide A.b.hom (action R.Tsc.toGrp σ x) *
      wideMap S.f (atWide (B.Z σ) (wideMap R.r (action R.Tsc.toGrp σ x))) *
        atWide (B.V σ) (action R.V.toGrp σ (wideMap (R.r ≫ R.v) x)) := by
  let g := A.b.hom * (((bc).map R.r ≫ B.Z σ ≫ (bc).map S.f) *
    ((bc).map (R.r ≫ R.v) ≫ B.V σ))
  have hg : ∀ y, atGeom g (σ • y) = σ • atGeom A.b.hom y := by
    intro y
    simpa only [g, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
      StableIndexCount.onPoints_comp, ← onPoints_smul, WeylPoints.geomIso_eq_atGeom]
      using (B.actB σ y).symm
  rw [action_atWide_of_geom R.maxTsc.1 S.maxTsc.1 σ A.b.hom g hg, action_wideMap]
  simp only [g, atWide_mul, atWide_comp, atWide_baseChange, mul_assoc]

theorem actC_wide (σ : Gal F) (x : WidePoints R.V.toGrp) :
    action S.V.toGrp σ (atWide A.c.hom x) = atWide A.c.hom (action R.V.toGrp σ x) *
      wideMap (S.r ≫ S.v) (atWide (B.V σ) (action R.V.toGrp σ x)) := by
  rw [action_atWide_of_geom R.torusV S.torusV σ A.c.hom _ (B.twistC_apply σ)]
  simp only [twistC, atWide_mul, atWide_comp, atWide_baseChange, wideMap_comp]

theorem actU_wide (σ τ : Gal F) (x : WidePoints R.Tsc.toGrp) :
    action S.Ssc.toGrp σ (atWide (B.Z τ) (wideMap R.r (action R.Tsc.toGrp τ x))) =
      atWide (B.Z (σ * τ)) (wideMap R.r (action R.Tsc.toGrp (σ * τ) x)) /
        (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (wideMap (R.r ≫ R.v) x)) *
          atWide (B.Z σ) (wideMap R.r (action R.Tsc.toGrp σ (action R.Tsc.toGrp τ x)))) := by
  simpa only [wideMap_comp, action_wideMap] using B.secondZ_wide σ τ (wideMap R.r x)

theorem actV_wide (σ τ : Gal F) (x : WidePoints R.V.toGrp) :
    action S.Tsc.toGrp σ (atWide (B.V τ) (action R.V.toGrp τ x)) =
      wideMap S.f (atWide (B.W σ τ) (action R.V.toGrp (σ * τ) x)) *
        atWide (B.V (σ * τ)) (action R.V.toGrp (σ * τ) x) /
          atWide (B.V σ) (action R.V.toGrp σ (action R.V.toGrp τ x)) := by
  have hg : ∀ y, atGeom (B.twistV σ τ) (σ • y) = σ • atGeom (B.V τ) y := by
    intro y
    obtain ⟨z, rfl⟩ := MulAction.surjective τ y
    simpa only [mul_smul] using B.twistV_apply σ τ z
  rw [action_atWide_of_geom R.torusV S.maxTsc.1 σ _ _ hg]
  simp only [twistV, atWide_div, atWide_mul, atWide_comp, atWide_baseChange, wide_action_mul]

omit [NumberField F] in
private theorem actW_conjugate (σ τ υ : Gal F) (y : Geom R.V.toGrp) :
    atGeom (B.W (σ * τ) υ * B.W σ τ / B.W σ (τ * υ)) (σ • y) =
      σ • atGeom (B.W τ υ) y := by
  obtain ⟨z, rfl⟩ := MulAction.surjective (τ * υ) y
  simpa only [atGeom_div, atGeom_mul, mul_smul] using (B.actW σ τ υ z).symm

theorem actW_wide (σ τ υ : Gal F) (x : WidePoints R.V.toGrp) :
    action S.Ssc.toGrp σ (atWide (B.W τ υ) (action R.V.toGrp (τ * υ) x)) =
      atWide (B.W (σ * τ) υ) (action R.V.toGrp ((σ * τ) * υ) x) *
        atWide (B.W σ τ) (action R.V.toGrp (σ * τ) (action R.V.toGrp υ x)) /
          atWide (B.W σ (τ * υ)) (action R.V.toGrp (σ * (τ * υ)) x) := by
  rw [action_atWide_of_geom R.torusV S.maxSsc.1 σ _ _ (B.actW_conjugate σ τ υ)]
  simp only [atWide_div, atWide_mul, wide_action_mul]

end Correction
end Alignment

/-- Descent of a geometric homomorphism to adelic classes. -/
def atClasses {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (h : overClosure T.toGrp ⟶ overClosure U.toGrp) : Classes T →* Classes U :=
  QuotientGroup.map _ _ (wideTransport h) (by
    rintro _ ⟨x, rfl⟩
    exact atWide_diagonal_mem h x)

theorem atClasses_proj {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (h : overClosure T.toGrp ⟶ overClosure U.toGrp) (x : WidePoints T.toGrp) :
    atClasses h (proj T x) = proj U (atWide h x) := rfl

/-- The transport on adelic classes with the Galois action applied to the
input of each correction. -/
def Alignment.Correction.transport (B : A.Correction) :
    R.tori.classes.Transport S.tori.classes where
  a := atClasses A.a.hom
  b := atClasses A.b.hom
  c := atClasses A.c.hom
  squareF x := by
    induction x using QuotientGroup.induction_on with
    | _ y => exact congrArg (proj S.Tsc) (A.stable_wide y)
  squareG x := by
    induction x using QuotientGroup.induction_on with
    | _ y => exact congrArg (proj S.V) (A.differential_wide y)
  U σ := (atClasses (B.Z σ)).comp ((classMap R.r).comp (classAction R.Tsc σ))
  V σ := (atClasses (B.V σ)).comp (classAction R.V σ)
  W σ τ := (atClasses (B.W σ τ)).comp (classAction R.V (σ * τ))
  lcU x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      exact (B.lcZ.prodMk (AdelicCoefficient.isLocallyConstant_points R.Tsc R.maxTsc.1 y)).comp
        fun p => proj S.Ssc (atWide p.1 (wideMap R.r p.2))
  lcV x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      exact (B.lcV.prodMk (AdelicCoefficient.isLocallyConstant_points R.V R.torusV y)).comp
        fun p => proj S.Tsc (atWide p.1 p.2)
  lcW x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := AdelicCoefficient.isLocallyConstant_points R.V R.torusV y
      exact (B.lcW.prodMk (h.comp_continuous (continuous_fst.mul continuous_snd))).comp
        fun p => proj S.Ssc (atWide p.1 p.2)
  actA σ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Ssc) (B.actA_wide σ y)
      rw [map_mul (proj S.Ssc)] at h
      exact h
  actB σ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Tsc) (B.actB_wide σ y)
      rw [map_mul (proj S.Tsc), map_mul (proj S.Tsc)] at h
      exact h
  actC σ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.V) (B.actC_wide σ y)
      rw [map_mul (proj S.V)] at h
      exact h
  actU σ τ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Ssc) (B.actU_wide σ τ y)
      rw [map_div (proj S.Ssc), map_mul (proj S.Ssc)] at h
      exact h
  actV σ τ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Tsc) (B.actV_wide σ τ y)
      rw [map_div (proj S.Tsc), map_mul (proj S.Tsc)] at h
      exact h
  actW σ τ υ x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj S.Ssc) (B.actW_wide σ τ υ y)
      rw [map_div (proj S.Ssc), map_mul (proj S.Ssc)] at h
      exact h

/-- All six prescriptions hold by evaluation on representatives. -/
theorem inducedTransport : InducedTransportStatement.{u} := by
  intro F _ _ G H I J _ _ _ _ i j R S e A B
  exact ⟨B.transport, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

end Langlands.Stabilization.TwistedElliptic.TorusResolution
