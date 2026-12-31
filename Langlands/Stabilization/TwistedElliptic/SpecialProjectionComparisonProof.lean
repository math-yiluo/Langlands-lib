import Langlands.Stabilization.TwistedElliptic.SpecialProjectionComparison
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.Endoscopy.Weighted.DiagramCentralDecomposition

/-! # The rational image of the stable subgroup under a special projection -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution WeylPoints InnerFormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace Enlargement.InnerProjection

variable {F : Type u} [Field F] [NumberField F]
  {G A B H J : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- The central factor is independent of the stable part of a geometric point. -/
private theorem part_iff (P : Enlargement M R) (z : Geom P.Z.toGrp) (g : Geom L.group) :
    onPoints P.z z * onPoints P.j g ∈ (onPoints P.i).range ↔ g ∈ L.I q := by
  have hz : onPoints P.z z ∈ (onPoints P.i).range :=
    P.contains _ (SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩)
  rw [Subgroup.mul_mem_cancel_left _ hz, ← M.range_onPoints]
  change (g ≫ P.j.hom.hom) ∈ (SubgroupFunctor.range P.i).carrier _ ↔
    g ∈ (SubgroupFunctor.range M.i).carrier _
  rw [← SubgroupFunctor.mem_comap, P.restrict]

private theorem stable_points (P : Enlargement M R) (x : Geom P.H) :
    x ∈ (onPoints P.i).range ↔ ∃ (z : Geom P.Z.toGrp) (g : Geom L.group),
      g ∈ L.I q ∧ onPoints P.z z * onPoints P.j g = x := by
  constructor
  · intro hx
    have := P.surjective
    have := P.presentation
    obtain ⟨a, ha⟩ := Endoscopy.Weighted.exists_affinePoint_lift_of_surjective
      (subgroupMultiplication P.z P.j) (AlgebraicClosure F) x
    rw [← CartesianMonoidalCategory.lift_comp_fst_snd a, comp_subgroupMultiplication] at ha
    let z : Geom P.Z.toGrp := a ≫ CartesianMonoidalCategory.fst P.Z.toGrp.X L.group.X
    let g : Geom L.group := a ≫ CartesianMonoidalCategory.snd P.Z.toGrp.X L.group.X
    have h : onPoints P.z z * onPoints P.j g = x := ha
    exact ⟨z, g, (part_iff P z g).mp (h.symm ▸ hx), h⟩
  · rintro ⟨z, g, hg, rfl⟩
    exact (part_iff P z g).mpr hg

omit [NumberField F] in
private theorem lift_point (p : A ⟶ B) [Surjective p.hom.hom.left]
    [LocallyOfFiniteType p.hom.hom.left] (x : Geom B) : ∃ a, onPoints p a = x :=
  Endoscopy.Weighted.exists_affinePoint_lift_of_surjective p.hom.hom (AlgebraicClosure F) x

/-- A central projection replaces the auxiliary torus and keeps the original
stable part. Surjectivity is used only over the algebraic closure. -/
private theorem image_points (f : InnerProjection Y Z) (j : J ⟶ Q.H) (π : P.I ⟶ J)
    (hsq : π ≫ j = P.i ≫ f.base.hom) [Surjective π.hom.hom.left]
    [LocallyOfFinitePresentation π.hom.hom.left] (x : Geom Q.H) :
    x ∈ (onPoints j).range ↔ ∃ (z : Geom Q.Z.toGrp) (g : Geom L.group),
      g ∈ L.I q ∧ onPoints Q.z z * onPoints Q.j g = x := by
  have he (a : Geom P.I) (z : Geom P.Z.toGrp) (g : Geom L.group)
      (ha : onPoints P.z z * onPoints P.j g = onPoints P.i a) :
      onPoints j (onPoints π a) = onPoints Q.z (onPoints f.base.aux z) * onPoints Q.j g := by
    rw [← StableIndexCount.onPoints_comp, hsq, StableIndexCount.onPoints_comp, ← ha, map_mul,
      ← StableIndexCount.onPoints_comp P.z, ← StableIndexCount.onPoints_comp P.j,
      f.base.onTorus, f.base.onGroup, StableIndexCount.onPoints_comp]
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := lift_point π b
    obtain ⟨z, g, hg, ha⟩ := (stable_points P _).mp ⟨a, rfl⟩
    exact ⟨onPoints f.base.aux z, g, hg, (he a z g ha).symm⟩
  · rintro ⟨t, g, hg, rfl⟩
    have := f.base.surjective
    have := P.torus.isConnectedReductive_of_fieldSplitting.smooth
    have : LocallyOfFiniteType (f.base.aux.hom.hom.left ≫ Q.Z.toGrp.X.hom) := by
      rw [Over.w f.base.aux.hom.hom]
      infer_instance
    have : LocallyOfFiniteType f.base.aux.hom.hom.left :=
      locallyOfFiniteType_of_comp _ Q.Z.toGrp.X.hom
    obtain ⟨z, rfl⟩ := lift_point f.base.aux t
    obtain ⟨a, ha⟩ := (part_iff P z g).mpr hg
    exact ⟨onPoints π a, he a z g ha.symm⟩

private theorem conjugate_parts (Q : Enlargement N S) (a g : Geom L.group)
    (z : Geom Q.Z.toGrp) :
    onPoints Q.j a * (onPoints Q.z z * onPoints Q.j g) * (onPoints Q.j a)⁻¹ =
      onPoints Q.z z * onPoints Q.j (a * g * a⁻¹) := by
  have hc := EllipticTransport.central_commute
    ((isCentral_iff_range_le_center Q.z).mpr Q.central) z (onPoints Q.j a)
  rw [← mul_assoc, ← hc.eq]
  simp only [mul_assoc, map_mul, map_inv]

private def conjugator (Q : Enlargement N S) (y : Geom L.group) :
    overClosure Q.H ≅ overClosure Q.H :=
  (overClosure Q.H).innerIso ((geomEquiv Q.H).symm (onPoints Q.j y⁻¹))

private theorem conjugator_apply (Q : Enlargement N S) (y g : Geom L.group)
    (z : Geom Q.Z.toGrp) :
    geomIso (conjugator Q y) (onPoints Q.z z * onPoints Q.j g) =
      onPoints Q.z z * onPoints Q.j (y⁻¹ * g * y) := by
  rw [conjugator, geomIso_innerIso, conjugate_parts, inv_inv]

omit [NumberField F] in
/-- An inclusion on geometric points suffices for a smooth source and a
closed target. The result applies to morphisms defined over the closure. -/
private theorem range_le (i : overClosure A ⟶ overClosure H) (j : overClosure B ⟶ overClosure H)
    [Smooth A.X.hom] (hj : IsClosedSubgroup j)
    (h : ∀ x : Geom A, ∃ y : Geom B, atGeom j y = atGeom i x) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  have : IsReduced (overClosure A).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure A).X.hom
  apply SubgroupFunctor.range_le_of_algClosed_points hj
  intro t ht
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  obtain ⟨y, hy⟩ := h (geomEquiv A x)
  refine SubgroupFunctor.mem_range.mpr ⟨(geomEquiv B).symm y, ?_⟩
  unfold atGeom at hy
  rw [MulEquiv.symm_apply_apply] at hy
  exact (geomEquiv H).injective hy

private theorem image_conjugate (f : InnerProjection Y Z) (hy : D.Identifies q r y)
    (j : J ⟶ Q.H) (hj : IsClosedSubgroup j) (π : P.I ⟶ J)
    (hsq : π ≫ j = P.i ≫ f.base.hom) [Surjective π.hom.hom.left]
    [LocallyOfFinitePresentation π.hom.hom.left] [Smooth J.X.hom] :
    SubgroupFunctor.range ((bc).map j ≫ (conjugator Q y).hom) =
      SubgroupFunctor.range ((bc).map Q.i) := by
  have := Q.connected.smooth
  apply le_antisymm
  · apply range_le _ _ (Q.closedI.baseChange _)
    intro x
    simp only [atGeom_comp', ← onPoints_eq_atGeom, ← geomIso_eq_atGeom]
    obtain ⟨z, g, hg, he⟩ := (image_points f j π hsq _).mp ⟨x, rfl⟩
    rw [← he, conjugator_apply]
    exact (part_iff Q _ _).mpr (hy.conj_mem hg)
  · apply range_le _ _ ((hj.baseChange _).comp_iso (conjugator Q y))
    intro x
    simp only [atGeom_comp', ← onPoints_eq_atGeom, ← geomIso_eq_atGeom]
    obtain ⟨z, g, hg, he⟩ := (stable_points Q _).mp ⟨x, rfl⟩
    have hg' := hy.symm.conj_mem hg
    rw [inv_inv] at hg'
    obtain ⟨b, hb⟩ := (image_points f j π hsq _).mpr ⟨z, _, hg', rfl⟩
    refine ⟨b, ?_⟩
    rw [hb, conjugator_apply, show y⁻¹ * (y * g * y⁻¹) * y = g by group, he]

/-- Lift the discrepancy on the original stable model into the enlarged
stable subgroup. The auxiliary factor commutes with the conjugating point. -/
private theorem image_inner (f : InnerProjection Y Z) (hy : D.Identifies q r y)
    (j : J ⟶ Q.H) (π : P.I ⟶ J) (hsq : π ≫ j = P.i ≫ f.base.hom)
    [Surjective π.hom.hom.left] [LocallyOfFinitePresentation π.hom.hom.left]
    (e : overClosure J ≅ overClosure Q.I)
    (he : e.hom ≫ (bc).map Q.i = (bc).map j ≫ (conjugator Q y).hom) :
    ∀ σ : Gal F, ∃ c : Geom Q.I, ∀ x : Geom J,
      geomIso e (σ • x) = c * (σ • geomIso e x) * c⁻¹ := by
  obtain ⟨c, _, hm, hc⟩ := hy.inner M N
  intro σ
  have hm' : onPoints Q.j (c σ) ∈ (onPoints Q.i).range := by
    simpa only [map_one, one_mul] using (part_iff Q 1 _).mpr (hm σ)
  obtain ⟨d, hd⟩ := hm'
  refine ⟨d, fun x => ?_⟩
  obtain ⟨z, g, hg, hx⟩ := (image_points f j π hsq _).mp ⟨x, rfl⟩
  have : Mono Q.i.hom.hom := Q.closedI.mono_overHom
  apply StableIndexCount.onPoints_injective Q.i
  rw [InnerComparison.square he, map_mul, map_mul, map_inv, hd, onPoints_smul,
    onPoints_smul, InnerComparison.square he, ← hx, conjugator_apply, smul_mul',
    ← onPoints_smul, ← onPoints_smul, conjugator_apply, hc σ g hg]
  conv_rhs => rw [smul_mul', ← onPoints_smul, ← onPoints_smul, conjugate_parts]

/-- The kernel of the ambient projection already lies in the source stable
subgroup. Factoring the projection through its image preserves that kernel. -/
private theorem restrict_kernel (f : InnerProjection Y Z)
    (j : J ⟶ Q.H) (hj : IsClosedSubgroup j) (π : P.I ⟶ J)
    (hsq : π ≫ j = P.i ≫ f.base.hom) [Flat π.hom.hom.left] [Surjective π.hom.hom.left]
    [LocallyOfFinitePresentation π.hom.hom.left]
    {K : CommGroupScheme (Spec (CommRingCat.of F))} (i : K.toGrp ⟶ P.H)
    (hi : CentralSequence (K := K) i f.base.hom)
    (hle : SubgroupFunctor.range i ≤ SubgroupFunctor.range P.i) :
    ∃ l : K.toGrp ⟶ P.I, CentralSequence (K := K) l π ∧ l ≫ P.i = i := by
  have : Mono P.i.hom.hom := P.closedI.mono_overHom
  have : Mono j.hom.hom := hj.mono_overHom
  have hrep : (SubgroupFunctor.range P.i).IsRepresentedBy P.i := ⟨inferInstance, rfl⟩
  let l := hrep.factorHom i hle
  have hl : l ≫ P.i = i := hrep.factorHom_comp i hle
  have hcl : IsClosedSubgroup l := IsClosedSubgroup.of_comp P.closedI (by rw [hl]; exact hi.1)
  have hc : IsCentral l := by
    apply IsCentral.of_comp P.closedI.mono_overHom
    rw [hl]
    exact (isCentral_iff_range_le_center i).mpr hi.2.1
  refine ⟨l, ⟨hcl, (isCentral_iff_range_le_center l).mp hc,
    inferInstance, inferInstance, inferInstance, ?_⟩, hl⟩
  have hleq : l.hom.hom ≫ P.i.hom.hom = i.hom.hom := congrArg (fun g => g.hom.hom) hl
  have hsq' : π.hom.hom ≫ j.hom.hom = P.i.hom.hom ≫ f.base.hom.hom.hom :=
    congrArg (fun g => g.hom.hom) hsq
  ext T x
  rw [mem_range_kernelι_iff, ← cancel_mono j.hom.hom, MonObj.one_comp, Category.assoc,
    hsq', ← Category.assoc, ← mem_range_kernelι_iff, hi.2.2.2.2.2,
    SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [← hleq, ← Category.assoc, cancel_mono]

/-- Form the smooth image and identify it geometrically with the target
stable subgroup, respecting the two presentations of the kernel torus. -/
theorem nonempty_comparison (f : InnerProjection Y Z) (hy : D.Identifies q r y) :
    Nonempty (f.Comparison y) := by
  have := P.connected.smooth
  have := P.connected.connectedSpace
  have := P.connected.isAffineHom
  have := Q.reductive.smooth
  have := Q.reductive.isAffineHom
  obtain ⟨J, j, π, hj, hsq, hflat, hsurj, _, hfp, hsm, _, _⟩ :=
    HomImage.exists_image (P.i ≫ f.base.hom)
  have ha := (hj.baseChange (toAlgebraicClosure F)).comp_iso (conjugator Q y)
  have hb := Q.closedI.baseChange (toAlgebraicClosure F)
  have hr := image_conjugate f hy j hj π hsq
  let e := ha.sourceIsoOfRangeEq hb hr
  have he : e.hom ≫ (bc).map Q.i = (bc).map j ≫ (conjugator Q y).hom :=
    ha.sourceIsoOfRangeEq_hom_comp hb hr
  have hJ : IsConnectedReductive J :=
    IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure F)
      (IsConnectedReductive.of_iso e Q.connected.baseChange_toAlgebraicClosure)
  obtain ⟨K, k, i, hK, hk, hkc, hkq, hi, hic, hiq, hle, hki⟩ := f.jointKernel
  obtain ⟨l, hl, hli⟩ := restrict_kernel f j hj π hsq (K := K) i ⟨hi, hic, hiq⟩ hle
  exact ⟨{
    J := J
    reductive := hJ
    j := j
    closed := hj
    π := π
    square := hsq
    e := e
    conj := he
    descent := image_inner f hy j π hsq e he
    K := K
    torus := hK
    k := k
    l := l
    ambient := ⟨hk, hkc, hkq⟩
    stable := hl
    compatible := by rw [hli, hki] }⟩

end Enlargement.InnerProjection

theorem specialProjectionComparison : SpecialProjectionComparisonStatement.{u} := by
  intro F _ _ G θ L D q r M R N S P Q Y Z f y hy
  exact f.nonempty_comparison hy

end Langlands.Stabilization.TwistedElliptic
