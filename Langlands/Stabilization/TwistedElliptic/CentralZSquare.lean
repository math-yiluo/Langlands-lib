import Langlands.Stabilization.TwistedElliptic.CentralExactness
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.ZExtensionCentralSurjectionProof
import Langlands.GroupScheme.Reductive.TorusKernelAscent
import Langlands.GroupScheme.SubgroupIntersection

/-! # The pullback of a central torus extension along a z-extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F]
    {B H A C : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B} {π : B ⟶ H} {q : A ⟶ B} {p : A ⟶ C} {r : C ⟶ H}

/-- A z-extension is in particular a central sequence. -/
theorem of_z (h : IsZExtension k π) : CentralSequence k π :=
  ⟨h.closed,(isCentral_iff_range_le_center k).mp h.central,h.quotient⟩

private theorem base_change (h : CentralSequence k π)
    (pb : IsPullback q.hom.hom p.hom.hom π.hom.hom r.hom.hom)
    (pbs : IsPullback q.hom.hom.left p.hom.hom.left π.hom.hom.left r.hom.hom.left)
    {j : K.toGrp ⟶ A} (hj : j ≫ q = k) (hj' : j ≫ p = 0) : CentralSequence j p := by
  have hjq : j.hom.hom ≫ q.hom.hom = k.hom.hom := congrArg (fun f => f.hom.hom) hj
  have hjp : j.hom.hom ≫ p.hom.hom = 1 := congrArg (fun f => f.hom.hom) hj'
  have := h.1.mono_overHom
  have hjm : Mono j.hom.hom := by
    constructor
    intro T x y he
    apply (cancel_mono k.hom.hom).mp
    rw [← hjq, ← Category.assoc, he, Category.assoc]
  have he : SubgroupFunctor.range (kernelι p) = SubgroupFunctor.range j := by
    ext T x
    rw [mem_range_kernelι_iff, SubgroupFunctor.mem_range]
    constructor
    · intro hx
      have hq : (x ≫ q.hom.hom) ≫ π.hom.hom = 1 := by
        rw [Category.assoc, pb.w, ← Category.assoc, hx, MonObj.one_comp]
      obtain ⟨z,hz⟩ := (h.point_kernel _).mp hq
      refine ⟨z,pb.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hjq, hz]
      · rw [Category.assoc, hjp, MonObj.comp_one, hx]
    · rintro ⟨z,rfl⟩
      rw [Category.assoc, hjp, MonObj.comp_one]
  refine ⟨?_, ?_, MorphismProperty.of_isPullback pbs h.2.2.1,
    MorphismProperty.of_isPullback pbs h.2.2.2.1,
    MorphismProperty.of_isPullback pbs h.2.2.2.2.1, he⟩
  · have hrep : (SubgroupFunctor.range (kernelι p)).IsRepresentedBy j := ⟨hjm,he.symm⟩
    have hk : (SubgroupFunctor.range (kernelι p)).IsRepresentedBy (kernelι p) := ⟨inferInstance,rfl⟩
    have : IsSeparated C.X.hom := fieldSeparated F C
    rw [← hrep.isoOfIsRepresentedBy_hom_comp hk]
    apply (IsClosedSubgroup.of_iso _).comp
    exact inferInstanceAs (IsClosedImmersion (kernelι p).hom.hom.left)
  · rw [← isCentral_iff_range_le_center]
    intro T x U b y
    show _ * _ = _ * _
    apply pb.hom_ext
    · simp only [MonObj.mul_comp, Category.assoc, hjq]
      exact ((isCentral_iff_range_le_center _).mpr h.2.1 T x U b (y ≫ q.hom.hom)).eq
    · simp only [MonObj.mul_comp, Category.assoc, hjp, MonObj.comp_one, one_mul, mul_one]

private theorem trivial_comp (h : CentralSequence k π) : k ≫ π = 0 := by
  apply Grp.hom_ext
  change k.hom.hom ≫ π.hom.hom = 1
  exact (h.point_kernel _).mpr ⟨𝟙 _, Category.id_comp _⟩

/-- Pull back to a square whose vertical extensions have the same induced
kernel and whose horizontal extensions have the original kernel. -/
theorem z_square (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    ∃ (A C : GroupScheme (Spec (CommRingCat.of F)))
      (Z : CommGroupScheme (Spec (CommRingCat.of F))) (j : K.toGrp ⟶ A) (p : A ⟶ C)
      (a : Z.toGrp ⟶ A) (b : Z.toGrp ⟶ C) (q : A ⟶ B) (r : C ⟶ H),
      CentralSequence j p ∧ IsZExtension a q ∧ IsZExtension b r ∧
        j ≫ q = k ∧ a ≫ p = b ∧ q ≫ π = p ≫ r := by
  obtain ⟨z⟩ := zExtensionExistence F H hH
  let A := subgroupIntersection π z.p
  let q : A ⟶ B := subgroupIntersectionFst π z.p
  let p : A ⟶ z.H := subgroupIntersectionSnd π z.p
  have hr := of_z z.isZExtension
  have ej : k ≫ π = (0 : K.toGrp ⟶ z.H) ≫ z.p := by rw [trivial_comp h]; simp
  have ea : (0 : z.Z.toGrp ⟶ B) ≫ π = z.i ≫ z.p := by rw [trivial_comp hr]; simp
  let j : K.toGrp ⟶ A := pullback.lift k 0 ej
  let a : z.Z.toGrp ⟶ A := pullback.lift 0 z.i ea
  have hj : j ≫ q = k := pullback.lift_fst _ _ _
  have hj' : j ≫ p = 0 := pullback.lift_snd _ _ _
  have ha : a ≫ p = z.i := pullback.lift_snd _ _ _
  have ha' : a ≫ q = 0 := pullback.lift_fst _ _ _
  have pb := subgroupIntersection_isPullback π z.p
  have ps := subgroupIntersection_isPullback_scheme π z.p
  have hp : CentralSequence j p := base_change h pb ps hj hj'
  have hq : CentralSequence a q := base_change hr pb.flip ps.flip ha ha'
  have hC := z.isZExtension.source_reductive
  have : IsAffineHom A.X.hom := by
    have := hB.isAffineHom
    have := hH.isAffineHom
    have := hC.isAffineHom
    have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
    have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    have : IsAffineHom p.hom.hom.left := MorphismProperty.of_isPullback ps inferInstance
    rw [← Over.w p.hom.hom]
    infer_instance
  have hA := IsConnectedReductive.of_torusKernel j hp.1 hK hp.2.2 hC
  have : Surjective p.hom.hom.left := hp.2.2.2.1
  have hc : IsCentral (kernelι p) := by
    rw [isCentral_iff_range_le_center, hp.2.2.2.2.2]
    exact hp.2.1
  have hsc := HasSimplyConnectedDerivedGroup.of_centralSurjection hA hC p hc
    z.isZExtension.derived_simplyConnected
  exact ⟨A,z.H,z.Z,j,p,a,z.i,q,z.p,hp,⟨z.isZExtension.induced,hq.1,
      (isCentral_iff_range_le_center _).mpr hq.2.1,hq.2.2,hA,hB,hsc⟩,
    z.isZExtension,hj,ha,subgroupIntersection_condition π z.p⟩

end Langlands.Stabilization.TwistedElliptic.CentralSequence
