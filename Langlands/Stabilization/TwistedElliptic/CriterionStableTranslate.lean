import Langlands.Stabilization.TwistedElliptic.CriterionNormalization
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Endoscopy.Rigid.DerivedCentreStructure

/-! # Stable translation in the enlarged group -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R)

omit [NumberField F] in
private theorem onPoints_comp {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) (g : B ⟶ C) (x : Geom A) :
    GaloisH1.onPoints (f ≫ g) x = GaloisH1.onPoints g (GaloisH1.onPoints f x) :=
  (Category.assoc x f.hom.hom g.hom.hom).symm

/-- Over the algebraic closure, an enlarged stable point is a product
of an added central point and an original stable point. -/
theorem stable_geometric_factors (c : Geom P.I) :
    ∃ (z : Geom P.Z.toGrp) (v : Geom L.group), v ∈ L.I q ∧
      GaloisH1.onPoints P.i c = GaloisH1.onPoints P.z z * GaloisH1.onPoints P.j v := by
  have := P.reductive.isAffineHom
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : Surjective (subgroupMultiplication P.z P.j).left := P.surjective
  have : LocallyOfFinitePresentation (subgroupMultiplication P.z P.j).left := P.presentation
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  have : IsAffine P.Z.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus P.Z.toGrp P.torus
  have : CompactSpace (P.Z.toGrp.X ⊗ L.group.X).left :=
    inferInstanceAs (CompactSpace (Limits.pullback P.Z.toGrp.X.hom L.group.X.hom : Scheme.{u}))
  obtain ⟨x, hx⟩ := exists_affinePoint_lift (K := AlgebraicClosure F)
    (subgroupMultiplication P.z P.j) (GaloisH1.onPoints P.i c)
  rw [← CartesianMonoidalCategory.lift_comp_fst_snd x, comp_subgroupMultiplication] at hx
  let z : Geom P.Z.toGrp := x ≫ CartesianMonoidalCategory.fst _ _
  let v : Geom L.group := x ≫ CartesianMonoidalCategory.snd _ _
  refine ⟨z, v, ?_, hx.symm⟩
  have hv : v ∈ ((SubgroupFunctor.range P.i).comap P.j).carrier _ := by
    have hz : GaloisH1.onPoints P.z z ∈ (SubgroupFunctor.range P.i).carrier _ :=
      P.contains _ ⟨z, rfl⟩
    have hi : GaloisH1.onPoints P.z z * GaloisH1.onPoints P.j v ∈
        (SubgroupFunctor.range P.i).carrier _ := ⟨c, hx.symm⟩
    exact (Subgroup.mul_mem_cancel_left _ hz).mp hi
  rw [P.restrict] at hv
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hv
  let a' := (geomEquiv M.I).symm a
  have hmem : rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i) a' ∈
      (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _)) := by
    rw [← M.geometric]
    exact ⟨a', rfl⟩
  refine ⟨_, hmem, ?_⟩
  have hr := GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i a'
  change _ = M.I.affinePointsTarget M.i _ (geomEquiv M.I a') at hr
  rw [show geomEquiv M.I a' = a from MulEquiv.apply_symm_apply _ _] at hr
  exact hr.trans ha

/-- An identity between two homomorphisms on the enlarged stable
group intertwined by a geometric point holds also over the geometric adeles. -/
theorem wide_intertwine (f g : P.I ⟶ P.H) (b : Geom P.H)
    (h : ∀ t : Geom P.I, GaloisH1.onPoints f t * b = b * GaloisH1.onPoints g t)
    (v : WidePoints P.I) :
    wideMap f v * diagonal P.H b = diagonal P.H b * wideMap g v := by
  let K := AlgebraicClosure F
  let I := overClosure P.I
  let H := overClosure P.H
  let bc := GroupScheme.baseChange (toAlgebraicClosure F)
  let b' := (geomEquiv P.H).symm b
  have : Smooth I.X.hom :=
    (connectedReductiveFieldExtensionStatement F K P.I P.connected).smooth
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K I.X.left I.X.hom
  have : IsAffineHom H.X.hom :=
    (connectedReductiveFieldExtensionStatement F K P.H P.reductive).isAffineHom
  let lift (j : P.I ⟶ P.H) : I ⟶ H := bc.map j
  have he : (lift f).hom.hom * H.constantPoint b' I.X =
      H.constantPoint b' I.X * (lift g).hom.hom := by
    apply hom_ext_rationalPoints
    intro t
    simp only [MonObj.comp_mul, constantPoint_naturality, constantPoint_self]
    apply (geomEquiv P.H).injective
    have hm (j : P.I ⟶ P.H) :
        geomEquiv P.H (t ≫ (lift j).hom.hom) = GaloisH1.onPoints j (geomEquiv P.I t) :=
      GaloisPointComparison.baseChangeCoeffEquiv_map F K j t
    rw [map_mul, map_mul, hm, hm, show geomEquiv P.H b' = b from MulEquiv.apply_symm_apply _ _]
    exact h _
  let e := Lie.affineBaseChangeEquiv F K P.I (GeomAdeles F)
  let W := (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K (GeomAdeles F)))
  let w : W ⟶ I.X := e.symm v
  have hw := congrArg (fun a => w ≫ a) he
  simp only [MonObj.comp_mul, constantPoint_naturality] at hw
  let e' := Lie.affineBaseChangeEquiv F K P.H (GeomAdeles F)
  have hb : e' (H.constantPoint b' W) = diagonal P.H b := affineBaseChangeEquiv_constantPoint _ _
  have hi (j : P.I ⟶ P.H) : e' (w ≫ (lift j).hom.hom) = wideMap j v := by
    refine (Lie.affineBaseChangeEquiv_target F K j (A := GeomAdeles F) (e.symm v)).trans ?_
    exact congrArg (fun a => a ≫ j.hom.hom) (e.apply_symm_apply v)
  have hh := congrArg e' hw
  rw [map_mul, map_mul, hb, hi, hi] at hh
  exact hh

private theorem stable_fixed {v : Geom L.group} (hv : v ∈ L.I q) :
    v * q = q * GaloisH1.onPoints L.twist.hom v := by
  obtain ⟨r, hr, rfl⟩ := hv
  let p := (geomEquiv L.group).symm q
  have h : r ∈ (SubgroupFunctor.range (full L.reductiveClosure L.twistClosure p).hom).carrier
      (Over.mk (𝟙 _)) := by
    rw [(full L.reductiveClosure L.twistClosure p).represents.2]
    exact stable_le_full L.reductiveClosure L.twistClosure p _ hr
  rw [StableIndexCount.mem_full_iff, constantPoint_self, mul_inv_eq_iff_eq_mul] at h
  have he := congrArg (geomEquiv L.group) h.symm
  have hm : geomEquiv L.group (r ≫ L.twistClosure.hom.hom.hom) =
      GaloisH1.onPoints L.twist.hom (geomEquiv L.group r) :=
    GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) L.twist.hom r
  rw [map_mul, map_mul, hm, show geomEquiv L.group p = q from MulEquiv.apply_symm_apply _ _] at he
  exact he

/-- The enlarged stable group fixes the twisted point in the enlargement. -/
theorem stable_mul_constant (v : WidePoints P.I) :
    wideMap P.i v * P.constantPoint q =
      P.constantPoint q * wideMap P.twist.hom (wideMap P.i v) := by
  simp only [constantPoint, MonoidHom.comp_apply, wideMap_diagonal, ← wideMap_comp]
  apply P.wide_intertwine
  intro t
  change GaloisH1.onPoints P.i t * GaloisH1.onPoints P.j q =
    GaloisH1.onPoints P.j q * GaloisH1.onPoints (P.i ≫ P.twist.hom) t
  obtain ⟨z, a, ha, ht⟩ := P.stable_geometric_factors t
  have hz : Commute (GaloisH1.onPoints P.z z) (GaloisH1.onPoints P.j q) :=
    commute_of_mem_center (P.central _ ⟨z, rfl⟩) _
  have h := congrArg (GaloisH1.onPoints P.j) (stable_fixed ha)
  rw [map_mul, map_mul] at h
  rw [onPoints_comp, ht, map_mul, ← onPoints_comp, P.onCenter, ← onPoints_comp,
    P.onGroup, onPoints_comp, mul_assoc, h, ← mul_assoc, hz.eq, mul_assoc]

/-- The geometric centre of `J` commutes with all enlarged stable points. -/
theorem commute_stable_point {b : Geom L.group} (hb : b ∈ L.centerJ q) (v : WidePoints P.I) :
    Commute (P.constantPoint b) (wideMap P.i v) := by
  symm
  change wideMap P.i v * P.constantPoint b = P.constantPoint b * wideMap P.i v
  simp only [constantPoint, MonoidHom.comp_apply, wideMap_diagonal]
  apply P.wide_intertwine
  intro t
  obtain ⟨z, a, ha, ht⟩ := P.stable_geometric_factors t
  rw [ht]
  exact (Commute.mul_left (commute_of_mem_center (P.central _ ⟨z, rfl⟩) _)
    ((QuasiSplitChart.commute_I_of_centerJ hb ha).symm.map (GaloisH1.onPoints P.j))).eq

/-- Left translation by any geometric adelic point of the enlarged
stable group preserves both transporter requirements. -/
theorem isTransporter_stable_mul (D : TwistedInnerForm θ L)
    {δ : Lie.AffinePoints G 𝔸[F]} {x : WidePoints P.H}
    (hx : P.IsTransporter D δ x) (v : WidePoints P.I) :
    P.IsTransporter D δ (wideMap P.i v * x) := by
  obtain ⟨ht, b, d, hb, hd, hJ, hdisc⟩ := hx
  have hv : IsLocallyConstant fun σ => action P.I σ v := by
    have : IsAffineHom P.I.X.hom := P.connected.isAffineHom
    have : Smooth P.I.X.hom := P.connected.smooth
    obtain ⟨U, hU, h⟩ := AdelicCoefficient.exists_open_fix P.I v
    exact AdelicCoefficient.isLocallyConstant_orbit _ v hU U.one_mem h
  refine ⟨?_, b, fun σ => v * d σ * (action P.I σ v)⁻¹, hb,
    (hd.comp (v * ·)).mul hv.inv, hJ, fun σ => ?_⟩
  · rw [map_mul, mul_inv_rev, mul_assoc (wideMap P.i v), ← mul_assoc _ (wideMap P.twist.hom x)⁻¹,
      mul_assoc (wideMap P.i v), ht]
    exact (mul_inv_eq_iff_eq_mul).mpr (P.stable_mul_constant v)
  · have h : P.discrepancy D (wideMap P.i v * x) σ =
        wideMap P.i v * P.discrepancy D x σ * (wideMap P.i (action P.I σ v))⁻¹ := by
      rw [discrepancy, discrepancy, map_mul (action P.H σ), action_wideMap]
      group
    have hcomm := (P.commute_stable_point (hJ σ) v).symm.eq
    simp only [constantPoint, MonoidHom.comp_apply] at hcomm
    rw [h, hdisc, ← mul_assoc, hcomm, map_mul, map_mul, map_inv]
    group

end Enlargement

end Langlands.Stabilization.TwistedElliptic
