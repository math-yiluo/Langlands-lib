import Langlands.Stabilization.TwistedElliptic.CentralAmbientPair
import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.Torus.CentralExtensionProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.SimplyConnected.UniversalPropertyProof
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Torus.CentralizerSmooth
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.CentralIsogeny.TorusLift

/-! # Two torus quotients of the preimage of a resolving maximal torus -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralAmbientGeometry

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F]
    {D B H : GroupScheme (Spec (CommRingCat.of F))}
    {K Q W V : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B} {π : B ⟶ H} {i : D ⟶ B} {q : B ⟶ Q.toGrp}

open SubgroupPreimage in
private theorem preimage (hK : IsTorus K.toGrp) (h : CentralSequence k π)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    {t : W.toGrp ⟶ H} (ht : IsMaximalTorus t) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ B)
      (j : K.toGrp ⟶ A.toGrp) (p : A.toGrp ⟶ W.toGrp),
      IsMaximalTorus a ∧ IsClosedSubgroup j ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) p ∧ j ≫ a = k ∧ a ≫ π = p ≫ t ∧
      ∀ {S : GroupScheme (Spec (CommRingCat.of F))} (b : S ⟶ B) (r : S ⟶ W.toGrp),
        b ≫ π = r ≫ t → ∃ s : S ⟶ A.toGrp, s ≫ a = b ∧ s ≫ p = r := by
  let := h.1.mono_overHom
  let := ht.2.1.mono_overHom
  let := hB.isAffineHom
  let := hH.isAffineHom
  have : IsAffineHom (π.hom.hom.left ≫ H.X.hom) := by rw [Over.w]; infer_instance
  have hπ : IsAffineHom π.hom.hom.left := IsAffineHom.of_comp _ H.X.hom
  have hc : IsCentral k := (isCentral_iff_range_le_center k).mpr h.2.1
  have hj := isClosedSubgroup_quotientKernelInclusion π t k h.2.2 h.1 ht.2.1
  have hp := isFppfQuotient_projection_of_kernel π t k h.2.2
  have hA : IsTorus (groupScheme π t) :=
    centralTorusExtensionStatement F _ K (quotientKernelInclusion π t k h.2.2)
      hK hj (isCentral_quotientKernelInclusion π t k h.2.2 hc) W (projection π t) ht.1
      (MorphismProperty.of_isPullback (isPullback_scheme π t) hπ) hp
  let A : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { groupScheme π t with comm := hA.isCommMonObj }
  let a : A.toGrp ⟶ B := inclusion π t
  let p : A.toGrp ⟶ W.toGrp := projection π t
  let : Flat p.hom.hom.left := hp.1
  let : Surjective p.hom.hom.left := hp.2.1
  let : IsAffineHom p.hom.hom.left := MorphismProperty.of_isPullback (isPullback_scheme π t) hπ
  have hs : a ≫ π = p ≫ t := subgroupIntersection_condition π t
  refine ⟨A, a, quotientKernelInclusion π t k h.2.2, p,
    isMaximalTorus_of_torusCentralizer_eq (T := A) hA
      (SubgroupPreimage.isClosedSubgroup π t ht.2.1) ?_, hj, hp,
    quotientKernelInclusion_comp π t k h.2.2, hs, ?_⟩
  · have hmap : torusCentralizer (T := A) a ≤
        (torusCentralizer (T := A) (a ≫ π)).comap π := by
      intro U x hx V' b y
      have hc' := (hx V' b y).map ((yonedaGrp.map π).app (Opposite.op V')).hom
      change Commute ((b ≫ x) ≫ π.hom.hom) ((y ≫ a.hom.hom) ≫ π.hom.hom) at hc'
      change Commute (b ≫ x ≫ π.hom.hom) (y ≫ (a ≫ π).hom.hom)
      simpa only [Grp.comp_hom_hom, Category.assoc] using hc'
    apply le_antisymm _ (range_le_torusCentralizer (T := A) a)
    rw [hs, torusCentralizer_comp_of_fpqc (T₁ := A) (T₂ := W) p t,
      maximalTorusCentralizer F H hH W t ht] at hmap
    exact hmap.trans_eq (range_inclusion π t).symm
  · intro S b r he
    exact ⟨pullback.lift b r he, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

variable [Smooth H.X.hom] [IsAffineHom H.X.hom] (R : TorusResolution (𝟙 H))

private theorem cover (h : CentralSequence k π) (hB : IsConnectedReductive B)
    (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D) :
    ∃ ψ : R.CG ≅ D, (ψ.hom ≫ i) ≫ π = R.πG ≫ R.dG := by
  have : Surjective π.hom.hom.left := h.2.2.2.1
  have hc : IsCentral (kernelι π) := by
    rw [isCentral_iff_range_le_center, h.2.2.2.2.2]
    exact h.2.1
  have hd := R.coverG.isDerivedSubgroup
  have hf := hi.isCentralIsogeny_map hd π hB R.coverG.isConnectedReductive hc
  have hsc := R.coverG.isSimplyConnectedCover
  have hcov : IsSimplyConnectedCover (hi.map hd π) :=
    ⟨hsc.isSemisimple, hD, hf, simplyConnectedCentralCoverUniversalProperty F _ _ _ hD
      hsc.isSemisimple hf⟩
  refine ⟨hsc.iso hcov, ?_⟩
  rw [Category.assoc, ← hi.map_comp hd π, ← Category.assoc, hsc.iso_hom_comp hcov]

private theorem restrict (hB : IsConnectedReductive B) (hi : IsDerivedSubgroup i)
    (hQ : IsTorus Q.toGrp) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    {a : V.toGrp ⟶ B} (ha : IsMaximalTorus a) {p : V.toGrp ⟶ R.T.toGrp}
    (hap : a ≫ π = p ≫ R.t) (ψ : R.CG ≅ D) (hψ : (ψ.hom ≫ i) ≫ π = R.πG ≫ R.dG)
    {s : R.Tsc.toGrp ⟶ V.toGrp} (hs : s ≫ a = R.tsc ≫ ψ.hom ≫ i) :
    IsClosedSubgroup s ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) (a ≫ q) := by
  have hcl : IsClosedSubgroup (ψ.hom ≫ i) := (IsClosedSubgroup.of_iso ψ).comp hi.1
  have hsc : IsClosedSubgroup s := by
    apply IsClosedSubgroup.of_comp ha.2.1
    rw [hs]
    exact R.maxTsc.2.1.comp hcl
  have := hQ.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hsurj := hi.surjective_comp_of_surjective_product a q
    (derivedMaximalTorusProductSurjectivity F B D V i a hB hi ha) hq.2.1
  refine ⟨hsc, ha.1.flat_of_surjective_hom hQ _ hsurj, hsurj, ?_, ?_⟩
  · have := hQ.smooth
    have := ha.1.smooth
    have : IsLocallyNoetherian Q.toGrp.X.left :=
      LocallyOfFiniteType.isLocallyNoetherian Q.toGrp.X.hom
    have : LocallyOfFiniteType (a ≫ q).hom.hom.left := by
      have : LocallyOfFiniteType ((a ≫ q).hom.hom.left ≫ Q.toGrp.X.hom) := by
        rw [Over.w]
        infer_instance
      exact locallyOfFiniteType_of_comp _ Q.toGrp.X.hom
    infer_instance
  · have hkg : SubgroupFunctor.range (kernelι q) = SubgroupFunctor.range (ψ.hom ≫ i) :=
      hq.2.2.2.trans (SubgroupFunctor.range_precomp_iso ψ i).symm
    have : Mono a.hom.hom := ha.2.1.mono_overHom
    have he : s.hom.hom ≫ a.hom.hom = R.tsc.hom.hom ≫ (ψ.hom ≫ i).hom.hom :=
      congrArg (fun g => g.hom.hom) hs
    ext U x
    rw [mem_range_kernelι_iff, Grp.comp_hom_hom, ← Category.assoc,
      ← mem_range_kernelι_iff, hkg]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := SubgroupFunctor.mem_range.mp hx
      have hy' : y ∈ ((SubgroupFunctor.range R.t).comap (R.πG ≫ R.dG)).carrier U := by
        refine ⟨x ≫ p.hom.hom, ?_⟩
        change (x ≫ p.hom.hom) ≫ R.t.hom.hom = y ≫ (R.πG ≫ R.dG).hom.hom
        rw [Category.assoc, ← Grp.comp_hom_hom, ← hap, ← hψ, Grp.comp_hom_hom,
          Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hy]
      rw [← R.preimage] at hy'
      obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hy'
      refine SubgroupFunctor.mem_range.mpr ⟨z, (cancel_mono a.hom.hom).mp ?_⟩
      rw [Category.assoc, he, ← Category.assoc, hz, hy]
    · intro hx
      obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp hx
      exact SubgroupFunctor.mem_range.mpr ⟨z ≫ R.tsc.hom.hom,
        by rw [Category.assoc, ← he, Category.assoc]⟩

/-- The inverse image of the resolving torus has two exact presentations,
compatible with the original differential and the kernel-to-cocenter map. -/
theorem diagram (hK : IsTorus K.toGrp) (h : CentralSequence k π)
    (hB : IsConnectedReductive B) (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hQ : IsTorus Q.toGrp) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (j : K.toGrp ⟶ A.toGrp)
      (s : R.Tsc.toGrp ⟶ A.toGrp) (p : A.toGrp ⟶ R.T.toGrp) (v : A.toGrp ⟶ Q.toGrp),
      IsTorus A.toGrp ∧ IsClosedSubgroup j ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) p ∧ IsClosedSubgroup s ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) v ∧ s ≫ p = R.r ∧ j ≫ v = k ≫ q := by
  obtain ⟨A,a,j,p,ha,hj,hp,hja,hap,lift⟩ :=
    preimage hK h hB R.coverG.isConnectedReductive R.maxT
  obtain ⟨ψ,hψ⟩ := cover R h hB hi hD
  obtain ⟨s,hs,hsp⟩ := lift (R.tsc ≫ ψ.hom ≫ i) R.r (by rw [Category.assoc, hψ, R.r_spec])
  obtain ⟨hsc,hv⟩ := restrict R hB hi hQ hq ha hap ψ hψ hs
  exact ⟨A,j,s,p,a ≫ q,ha.1,hj,hp,hsc,hv,hsp, by rw [← Category.assoc, hja]⟩

end Langlands.Stabilization.TwistedElliptic.CentralAmbientGeometry
