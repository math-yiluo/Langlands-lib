import Langlands.Stabilization.TwistedElliptic.CocenterTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.CentralExactness
import Langlands.Stabilization.TwistedElliptic.CocenterPoints
import Langlands.GroupScheme.ZExtensionCentralSurjectionProof
import Langlands.GroupScheme.ZExtensionPushout
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.SubgroupFunctor.FppfComap
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.CentralIsogeny.TorusLift

/-! # Passing a central extension to cocenters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme CocenterIntegration

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F]
    {D B H : GroupScheme (Spec (CommRingCat.of F))}
    {K V W : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B} {π : B ⟶ H} {i : D ⟶ B}
    {q : B ⟶ V.toGrp} {r : H ⟶ W.toGrp} {p : V.toGrp ⟶ W.toGrp}

private theorem same_derived (h : CentralSequence k π) (hB : IsConnectedReductive B)
    (hH : IsConnectedReductive H) (hsc : HasSimplyConnectedDerivedGroup H) :
    ∃ (A : GroupScheme (Spec (CommRingCat.of F))) (a : A ⟶ B),
      IsSimplyConnected A ∧ IsDerivedSubgroup a ∧ IsDerivedSubgroup (a ≫ π) := by
  have : Surjective π.hom.hom.left := h.2.2.2.1
  have hc : IsCentral (kernelι π) := by
    rw [isCentral_iff_range_le_center, h.2.2.2.2.2]
    exact h.2.1
  obtain ⟨A,a,ha,hA⟩ := HasSimplyConnectedDerivedGroup.of_centralSurjection hB hH π hc hsc
  obtain ⟨U,b,hb,hU⟩ := hsc
  have he := ha.isCentralIsogeny_map hb π hB hH hc
  have : IsIso (ha.map hb π) := hU.central_isogeny_isIso A _ hA.isSemisimple he
  refine ⟨A,a,hA,ha,?_⟩
  rw [← ha.map_comp hb π]
  exact ⟨(IsClosedSubgroup.of_iso (asIso (ha.map hb π))).comp hb.1,
    (SubgroupFunctor.range_precomp_iso (asIso (ha.map hb π)) b).trans hb.2⟩

private theorem mono_kernel (h : CentralSequence k π) (hi : IsDerivedSubgroup (i ≫ π))
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q) :
    Mono (k ≫ q).hom.hom := by
  have := hi.1.mono_overHom
  have := h.1.mono_overHom
  apply ZExtensionPushout.mono_of_comp_eq_one
  intro T x hx
  rw [Grp.comp_hom_hom, ← Category.assoc] at hx
  obtain ⟨y,hy⟩ := (kernel_iff hq _).mpr hx
  have he : y = 1 := by
    apply (cancel_mono (i ≫ π).hom.hom).mp
    rw [MonObj.one_comp, Grp.comp_hom_hom, ← Category.assoc, hy]
    exact (h.point_kernel _).mpr ⟨x,rfl⟩
  apply (cancel_mono k.hom.hom).mp
  rw [← hy, he, MonObj.one_comp, MonObj.one_comp]

private theorem cocenter_kernel (h : CentralSequence k π)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (i ≫ π)) r)
    (e : q ≫ p = π ≫ r) [Mono (k ≫ q).hom.hom] :
    SubgroupFunctor.range (kernelι p) = SubgroupFunctor.range (k ≫ q) := by
  have := hq.1
  have := hq.2.1
  have := hq.2.2.1
  apply SubgroupFunctor.range_eq_of_comap_eq_of_fppf q
  ext T x
  change (x ≫ q.hom.hom) ∈ (SubgroupFunctor.range (kernelι p)).carrier T ↔
    (x ≫ q.hom.hom) ∈ (SubgroupFunctor.range (k ≫ q)).carrier T
  rw [mem_range_kernelι_iff, Category.assoc, ← Grp.comp_hom_hom, e,
    Grp.comp_hom_hom, ← Category.assoc, ← kernel_iff hr]
  constructor
  · rintro ⟨y,hy⟩
    rw [Grp.comp_hom_hom, ← Category.assoc] at hy
    have hx : (x * (y ≫ i.hom.hom)⁻¹) ≫ π.hom.hom = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hy, mul_inv_cancel]
    obtain ⟨z,hz⟩ := (h.point_kernel _).mp hx
    have hy' := (kernel_iff hq (y ≫ i.hom.hom)).mp ⟨y,rfl⟩
    refine SubgroupFunctor.mem_range.mpr ⟨z,?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hz, MonObj.mul_comp, GrpObj.inv_comp,
      hy', inv_one, mul_one]
  · intro hx
    obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc] at hz
    have hker : (x * (z ≫ k.hom.hom)⁻¹) ≫ q.hom.hom = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hz, mul_inv_cancel]
    obtain ⟨y,hy⟩ := (kernel_iff hq _).mpr hker
    have hz' := (h.point_kernel (z ≫ k.hom.hom)).mpr ⟨z,rfl⟩
    refine ⟨y,?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, MonObj.mul_comp, GrpObj.inv_comp,
      hz', inv_one, mul_one]

private theorem descend (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hi : IsDerivedSubgroup (i ≫ π))
    (hV : IsTorus V.toGrp) (hW : IsTorus W.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (i ≫ π)) r) :
    ∃ p : V.toGrp ⟶ W.toGrp, q ≫ p = π ≫ r ∧ CentralSequence (k ≫ q) p := by
  have := hK.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hB.isAffineHom
  have := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine V.X.left := isAffine_of_isAffineHom V.X.hom
  have : QuasiCompact q.hom.hom.left := inferInstance
  have := hq.1
  have := hq.2.1
  have hk : kernelι q ≫ (π ≫ r) = 0 := by
    apply Grp.hom_ext
    change (kernelι q).hom.hom ≫ (π ≫ r).hom.hom = 1
    obtain ⟨y,hy⟩ := (kernel_iff hq (kernelι q).hom.hom).mpr
      (kernelPointsEquiv q _ (𝟙 _)).property
    rw [Grp.comp_hom_hom, ← Category.assoc, ← kernel_iff hr]
    exact ⟨y, by rw [Grp.comp_hom_hom, ← Category.assoc, hy]⟩
  let p := FpqcHomDescent.hom q (π ≫ r) hk
  have e : q ≫ p = π ≫ r := FpqcHomDescent.fac q _ hk
  have := mono_kernel h hi hq
  have := hV.smooth
  have := hW.smooth
  have hs : Surjective p.hom.hom.left := by
    have := h.2.2.2.1
    have := hr.2.1
    have : Surjective (q.hom.hom.left ≫ p.hom.hom.left) := by
      change Surjective (q ≫ p).hom.hom.left
      rw [e, Grp.comp_hom_hom, Over.comp_left]
      infer_instance
    exact Surjective.of_comp q.hom.hom.left p.hom.hom.left
  refine ⟨p,e,hK.isClosedSubgroup_of_mono _,?_,hV.flat_of_surjective_hom hW _ hs,hs,?_,
    cocenter_kernel h hq hr e⟩
  · intro U x _
    rw [mem_center]
    intro T a y
    exact mul_comm _ _
  · have : IsLocallyNoetherian W.toGrp.X.left :=
      LocallyOfFiniteType.isLocallyNoetherian W.toGrp.X.hom
    have : LocallyOfFiniteType p.hom.hom.left := by
      have : LocallyOfFiniteType (p.hom.hom.left ≫ W.toGrp.X.hom) := by rw [Over.w]; infer_instance
      exact locallyOfFiniteType_of_comp _ W.toGrp.X.hom
    infer_instance

/-- Present both cocenters using one simply connected derived subgroup. -/
theorem cocenters (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (hsc : HasSimplyConnectedDerivedGroup H) :
    ∃ (A : GroupScheme (Spec (CommRingCat.of F))) (a : A ⟶ B)
      (V W : CommGroupScheme (Spec (CommRingCat.of F))) (q : B ⟶ V.toGrp)
      (r : H ⟶ W.toGrp) (p : V.toGrp ⟶ W.toGrp),
      IsSimplyConnected A ∧ IsDerivedSubgroup a ∧ IsDerivedSubgroup (a ≫ π) ∧
      IsTorus V.toGrp ∧ IsTorus W.toGrp ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range a) q ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (a ≫ π)) r ∧
      q ≫ p = π ≫ r ∧ CentralSequence (k ≫ q) p := by
  obtain ⟨A,a,hA,ha,hb⟩ := same_derived h hB hH hsc
  obtain ⟨V,q,_,hq,hV,-⟩ := cocenterQuotientExistence F B A a hB ha
  obtain ⟨W,r,_,hr,hW,-⟩ := cocenterQuotientExistence F H A (a ≫ π) hH hb
  obtain ⟨p,e,hp⟩ := descend h hK hB hb hV hW hq hr
  exact ⟨A,a,V,W,q,r,p,hA,ha,hb,hV,hW,hq,hr,e,hp⟩

end Langlands.Stabilization.TwistedElliptic.CentralSequence
