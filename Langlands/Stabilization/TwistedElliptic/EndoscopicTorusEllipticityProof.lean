import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusEllipticity
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement
import Langlands.GroupScheme.SimplyConnected.CoverDynamicLift
import Langlands.GroupScheme.CentralIsogeny.AlmostSimpleTransfer
import Langlands.GroupScheme.Torus.CocharacterAnisotropy
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Ellipticity via cocharacters of the transported toral centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy Endoscopy.SimultaneousTransfer Centralizer
open EllipticTransport

universe u

variable {F : Type u} [Field F]

set_option quotPrecheck false in
local notation "𝔾ₘ" => (Gm (Spec (CommRingCat.of F))).toGrp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem centralizer_of_geom [CharZero F]
    {A B H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
    [IsAffineHom B.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType A.X.hom]
    [LocallyOfFiniteType B.X.hom] (f : A ⟶ H) (g : B ⟶ H)
    (h : ∀ (x : Geom A) (y : Geom B), Commute (onPoints f x) (onPoints g y)) :
    SubgroupFunctor.range f ≤ (SubgroupFunctor.range g).centralizer := by
  have : IsAffineHom (A ⊗ B).X.hom := by
    let : IsAffineHom (Limits.pullback.fst A.X.hom B.X.hom) :=
      MorphismProperty.pullback_fst _ _ inferInstance
    change IsAffineHom (Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
    infer_instance
  have : LocallyOfFiniteType (A ⊗ B).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
    infer_instance
  have key : (CartesianMonoidalCategory.fst A.X B.X ≫ f.hom.hom) *
      (CartesianMonoidalCategory.snd A.X B.X ≫ g.hom.hom) =
      (CartesianMonoidalCategory.snd A.X B.X ≫ g.hom.hom) *
      (CartesianMonoidalCategory.fst A.X B.X ≫ f.hom.hom) := by
    refine Langlands.Endoscopy.Rigid.hom_ext_of_affinePoints (G := A ⊗ B) (AlgebraicClosure F)
      _ _ fun z => ?_
    simp only [MonObj.comp_mul, ← Category.assoc]
    exact (h (z ≫ CartesianMonoidalCategory.fst A.X B.X)
      (z ≫ CartesianMonoidalCategory.snd A.X B.X)).eq
  intro U t ht V a w hw
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hw
  have e := congrArg (fun m => CartesianMonoidalCategory.lift (a ≫ x) y ≫ m) key
  simp only [MonObj.comp_mul, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc] at e
  exact (commute_iff_eq _ _).mpr (by simpa only [Category.assoc] using e)

variable {L : QuasiSplitChart F} {q : Geom L.group}

private theorem central_lift {H D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ H} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π)
    (ν : 𝔾ₘ ⟶ C) (hc : IsCentral (ν ≫ π ≫ d)) : ν.hom.hom = 1 := by
  have hd := h.isDerivedSubgroup
  have hπ := h.isSimplyConnectedCover.isCentralIsogeny
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have hν : IsCentral ν := by
    rw [isCentral_iff_dynamicCentralizer_eq_top, ← torusCentralizer_gm_eq_dynamicCentralizer,
      ← hπ.torusCentralizer_comap isSplitTorus_gm.isTorus ν,
      torusCentralizer_gm_eq_dynamicCentralizer, Dynamic.centralizer_eq_comap_of_mono (ν ≫ π) d,
      Category.assoc, (isCentral_iff_dynamicCentralizer_eq_top _).mp hc,
      SubgroupFunctor.comap_top, SubgroupFunctor.comap_top]
  have ht : IsSplitTorus 𝔾ₘ := isSplitTorus_gm
  have := ht.isAffineHom
  have := ht.smooth
  have := ht.connectedSpace
  exact hν.eq_one_of_hasFiniteCenter h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.hasFiniteCenter

variable [NumberField F]

set_option maxHeartbeats 1000000 in
private theorem range_le_model (M : StableModel L q) (ψ : 𝔾ₘ ⟶ L.group)
    (hψ : ∀ x : Geom 𝔾ₘ, q * geomAut L.twist (onPoints ψ x) = onPoints ψ x * q) :
    SubgroupFunctor.range ψ ≤ SubgroupFunctor.range M.i := by
  let b := toAlgebraicClosure F
  let v := (geomEquiv L.group).symm q
  let C := full L.reductiveClosure L.twistClosure v
  let ψ' := (GroupScheme.baseChange b).map ψ
  have ht : IsSplitTorus (overClosure 𝔾ₘ) := isSplitTorus_gm.baseChange b
  have := ht.smooth
  have := ht.connectedSpace
  have : IsReduced (overClosure 𝔾ₘ).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure 𝔾ₘ).X.hom
  have hle : SubgroupFunctor.range ψ' ≤ SubgroupFunctor.range C.hom := by
    apply SubgroupFunctor.range_le_of_algClosed_points C.closed
    intro z hz
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    change rationalPoints.map ψ' x ∈ (SubgroupFunctor.range
      (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).hom).carrier _
    rw [StableIndexCount.mem_full_iff, constantPoint_self, mul_inv_eq_iff_eq_mul,
      ← (geomEquiv L.group).injective.eq_iff, map_mul, map_mul, MulEquiv.apply_symm_apply]
    have h := hψ (geomEquiv 𝔾ₘ x)
    have e : geomEquiv L.group (rationalPoints.map ψ' x) = onPoints ψ (geomEquiv 𝔾ₘ x) :=
      GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) ψ x
    rw [← e, geomAut, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨f, hf⟩ := C.represents.exists_comp_eq ψ' (by rw [← C.represents.2]; exact hle)
  have hfac : IdentityComponent.factor C.group f ≫ (identityComponentι C.group ≫ C.hom) = ψ' := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hf]
  have := M.closed.mono_overHom
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc (k := F) (K := AlgebraicClosure F)
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) M.i
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, M.geometric]
  change SubgroupFunctor.range ψ' ≤ SubgroupFunctor.range (L.stableInclusion q)
  rw [← hfac]
  exact (SubgroupFunctor.range_comp_le _ _).trans
    (neutral_le_stable L.reductiveClosure L.twistClosure v)

namespace EndoscopicTorus

variable (Y : EndoscopicTorus L)

omit [NumberField F] in
private theorem commute_incl {x z : Geom L.group} (hx : x ∈ Y.incl.range)
    (hz : z ∈ Y.incl.range) : Commute x z := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨u, rfl⟩ := hz
  exact (Commute.all t u).map Y.incl

set_option maxHeartbeats 1000000 in
private theorem central_of_transport (M : StableModel L q)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (a : S.toGrp ⟶ M.I)
    (hS : IsTorus S.toGrp)
    (hc : ∀ χ : 𝔾ₘ ⟶ L.group,
      SubgroupFunctor.range χ ≤ toralCentralizer M.i a → IsCentral χ)
    (y : Geom L.group) (hr : (geomChart L.twist).conj y q ∈ Y.incl.range)
    (hy : ∀ σ : Gal F, y⁻¹ * (σ • y) ∈ Y.incl.range)
    (ha : ∀ t : Geom S.toGrp, y⁻¹ * onPoints (a ≫ M.i) t * y ∈ Y.incl.range)
    (χ : 𝔾ₘ ⟶ L.group) (hχ : SubgroupFunctor.range χ ≤ SubgroupFunctor.range Y.i) :
    IsCentral χ := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.quasiSplit.isConnectedReductive.smooth
  have := hS.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hS.isConnectedReductive_of_fieldSplitting.smooth
  have ht : IsSplitTorus 𝔾ₘ := isSplitTorus_gm
  have := ht.isAffineHom
  have := ht.smooth
  have hfix (x : Geom 𝔾ₘ) : onPoints χ x ∈ Y.incl.range ∧
      geomAut L.twist (onPoints χ x) = onPoints χ x := by
    have h := (Y.fixed _ (onPoints χ x)).mp (hχ _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))
    rw [InnerFormTransport.geomAut_apply]
    exact ⟨h.1, h.2⟩
  obtain ⟨ψ, hψ⟩ := exists_conj_descent χ y (by
    intro σ x
    have e := (Y.commute_incl (hy σ) (hfix x).1).eq
    calc
      _ = y * (y⁻¹ * (σ • y) * onPoints χ x) * (σ • y)⁻¹ := by group
      _ = _ := by rw [e]; group)
  have hi : SubgroupFunctor.range ψ ≤ SubgroupFunctor.range M.i := by
    apply range_le_model M
    intro x
    obtain ⟨hx, hf⟩ := hfix x
    have e : y⁻¹ * q * geomAut L.twist y * onPoints χ x =
        onPoints χ x * (y⁻¹ * q * geomAut L.twist y) := (Y.commute_incl hr hx).eq
    rw [hψ, map_mul, map_mul, map_inv, hf]
    calc
      _ = y * (y⁻¹ * q * geomAut L.twist y * onPoints χ x) * (geomAut L.twist y)⁻¹ := by
        group
      _ = _ := by rw [e]; group
  have hz : SubgroupFunctor.range ψ ≤ (SubgroupFunctor.range (a ≫ M.i)).centralizer := by
    apply centralizer_of_geom
    intro x t
    have e := (Y.commute_incl (hfix x).1 (ha t)).eq
    rw [commute_iff_eq, hψ]
    calc
      _ = y * (onPoints χ x * (y⁻¹ * onPoints (a ≫ M.i) t * y)) * y⁻¹ := by group
      _ = _ := by rw [e]; group
  have hp := hc ψ (fun U _ hu => ⟨hi U hu, hz U hu⟩)
  apply isCentral_of_geom
  intro x z
  have e := (central_commute hp x y).eq
  have hx : onPoints χ x = onPoints ψ x := by
    calc
      _ = y⁻¹ * onPoints ψ x * y := by rw [hψ]; group
      _ = _ := by rw [mul_assoc, e]; group
  rw [hx]
  exact central_commute hp x z

omit [NumberField F] in
private theorem fixed_projection (ν : 𝔾ₘ ⟶ Y.Usc.toGrp) :
    SubgroupFunctor.range ((ν ≫ Y.j ≫ Y.R.tsc) ≫ Y.R.πG ≫ Y.R.dG) ≤
      SubgroupFunctor.range Y.i := by
  intro U z hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  have hj : Y.j ≫ Y.twistSc.hom = Y.j := by
    apply GroupScheme.hom_ext_points
    intro V w
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact (Y.fixedSc V (w ≫ Y.j.hom.hom)).mp (SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩)
  apply (Y.fixed U _).mpr
  constructor
  · rw [Category.assoc, Category.assoc, ← Y.R.r_spec, ← Category.assoc Y.j,
      ← Category.assoc ν, Grp.comp_hom_hom, ← Category.assoc]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  · have he : ((ν ≫ Y.j ≫ Y.R.tsc) ≫ Y.R.πG ≫ Y.R.dG) ≫ L.twist.hom =
        (ν ≫ Y.j ≫ Y.R.tsc) ≫ Y.R.πG ≫ Y.R.dG := by
      rw [Category.assoc, ← Y.lifts, ← Category.assoc, Category.assoc ν, Category.assoc Y.j,
        ← Y.restrictsSc, ← Category.assoc Y.j, hj]
    rw [Category.assoc, ← Grp.comp_hom_hom, he]

end EndoscopicTorus

theorem endoscopicTorusEllipticity : EndoscopicTorusEllipticityStatement.{u} := by
  intro F _ _ L q M S a hS hc Y y hr hy ha
  apply isAnisotropic_of_cocharacter_eq_zero
  intro ν
  have h := Y.central_of_transport M a hS hc y hr hy ha _ (Y.fixed_projection
    (CommGroupScheme.groupHom ν))
  have hz := central_lift Y.R.coverG _ h
  have := Y.closed.mono_overHom
  have := Y.R.maxTsc.2.1.mono_overHom
  apply CommGroupScheme.hom_ext_points
  intro U x
  apply (cancel_mono Y.j.hom.hom).mp
  apply (cancel_mono Y.R.tsc.hom.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
    ← Grp.comp_hom_hom, hz, MonObj.comp_one, comp_groupHom_zero, MonObj.one_comp]

end Langlands.Stabilization.TwistedElliptic
