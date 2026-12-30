import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof
import Langlands.GroupScheme.QuasiSemisimpleFixedProof
import Langlands.GroupScheme.Absolute.BorelNormalizerProof

/-! # Dynamic Borels and normalizers of neutral fixed groups

The argument of `DiagramPinnedNormalizerProof.forward` uses finite order only to
obtain reductivity. Here the dynamic Borel comparison works for any closed connected
reductive subgroup containing the two regular directions. For a pinned automorphism
we use it with the neutral fixed group, where `fixedNeutralReductive` applies also
when the action on the central torus has infinite order.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.MW.DynamicBorel
open Endoscopy.Weighted Endoscopy.Weighted.FixedLeviCentralizerProof
open Endoscopy.Weighted.DiagramPinnedNormalizerProof Endoscopy.Weighted.DiagramRegularWeylProof
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 450000

section Comparison
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- A regular direction of the large group living in the subgroup cuts out a Borel there. -/
theorem restrict_borel {k : Type u} [Field k] [IsAlgClosed k]
    {G J : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    (hG : IsConnectedReductive G) (hJ : IsConnectedReductive J)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t) (i : J ⟶ G) [Mono i.hom.hom]
    (ν : cocharacterLattice T) (hr : IsRegularCocharacter (k := k) (T := T) (G := G) t ν)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ J) (he : χ ≫ i = CommGroupScheme.groupHom ν ≫ t) :
    IsBorelSubgroup (Dynamic.Affine.parabolicHom χ) := by
  have := hG.smooth
  have := hJ.smooth
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  have hT := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨S, s, f, νs, hs, hS, hf, hm, hmf, _⟩ := exists_torus hG t hT ht i ν hr χ he
  have hr' := regular_of_factor hT hS t i s f hf hr hmf
  exact (regularCocharacterBorel k J hJ S s hS hs).1 νs hr' _ _
    (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)
    (by rw [hm]; exact Dynamic.Affine.isRepresentedBy_parabolicHom χ)

/-- Conjugate the second induced Borel to the first by a normalizer of the ambient torus. -/
theorem compareBorels {k : Type u} [Field k] [IsAlgClosed k]
    {G J : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    (hG : IsConnectedReductive G) (hJ : IsConnectedReductive J)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t) (i : J ⟶ G) [Mono i.hom.hom]
    (ν0 ν1 : cocharacterLattice T) (hreg0 : IsRegularCocharacter (k := k) (T := T) (G := G) t ν0)
    (hreg1 : IsRegularCocharacter (k := k) (T := T) (G := G) t ν1) (χ0J χ1J : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ J)
    (hχ0J : χ0J ≫ i = CommGroupScheme.groupHom ν0 ≫ t)
    (hχ1J : χ1J ≫ i = CommGroupScheme.groupHom ν1 ≫ t) :
    ∃ a : rationalPoints J, a ≫ i.hom.hom ∈ normalizerPoints t ∧
      Dynamic.parabolic χ0J = Dynamic.parabolic (χ1J ≫ (J.innerIso a⁻¹).hom) := by
  have := hG.smooth
  have := hJ.smooth
  have := hJ.connectedSpace
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  have hT := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨S, s, f, ν0S, hs, hS, hf, hν0S, hν0Sf, hTC⟩ := exists_torus hG t
    hT ht i ν0 hreg0 χ0J hχ0J
  obtain ⟨ν1S, hν1S, hν1Sf⟩ := exists_factor hJ s hs i t f hf ν1 χ1J hχ1J
  have hreg0S := regular_of_factor hT hS t i s f hf hreg0 hν0Sf
  have hreg1S := regular_of_factor hT hS t i s f hf hreg1 hν1Sf
  -- the two dynamic parabolics in `J` are Borel subgroups containing `S`
  have hBJ := regularCocharacterBorel k J hJ S s hS hs
  have hrep0 := Dynamic.Affine.isRepresentedBy_parabolicHom χ0J
  have hrep1 := Dynamic.Affine.isRepresentedBy_parabolicHom χ1J
  have hB0 : IsBorelSubgroup (Dynamic.Affine.parabolicHom χ0J) :=
    hBJ.1 ν0S hreg0S _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ0J)
      (by rw [hν0S]; exact hrep0)
  have hB1 : IsBorelSubgroup (Dynamic.Affine.parabolicHom χ1J) :=
    hBJ.1 ν1S hreg1S _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ1J)
      (by rw [hν1S]; exact hrep1)
  have hs0 : SubgroupFunctor.range s ≤
      SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ0J) := by
    rw [hrep0.2, ← hν0S]
    exact range_le_parabolic s ν0S
  have hs1 : SubgroupFunctor.range s ≤
      SubgroupFunctor.range (Dynamic.Affine.parabolicHom χ1J) := by
    rw [hrep1.2, ← hν1S]
    exact range_le_parabolic s ν1S
  obtain ⟨a, ha, hab⟩ :=
    (weylBorelSimplyTransitive k J S s hs _ _ hB0 hs0).1 _ _ hB1 hs1
  have hPJ : Dynamic.parabolic χ0J = Dynamic.parabolic (χ1J ≫ (J.innerIso a⁻¹).hom) := by
    rw [← smul_parabolic, ← hrep1.2, ← hab, ← SubgroupFunctor.basePoint_smul_range, hrep0.2,
      smul_smul, inv_mul_cancel, one_smul]
  -- its image `g` in `G` normalizes `T`
  obtain ⟨σ, hσ⟩ := ha
  have hσ0 : s ≫ (J.innerIso a).hom = CommGroupScheme.groupHom σ.hom ≫ s := hσ
  have hσ' : (s ≫ i) ≫ (G.innerIso (a ≫ i.hom.hom)).hom =
      CommGroupScheme.groupHom σ.hom ≫ s ≫ i := by
    rw [Category.assoc, ← innerIso_hom_comp, ← Category.assoc, hσ0, Category.assoc]
  have hgN : a ≫ i.hom.hom ∈ normalizerPoints t := by
    rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, ← hTC]
    exact smul_torusCentralizer (s ≫ i) _ σ hσ'
  exact ⟨a, hgN, hPJ⟩

end Comparison

/-- Lifting a commuting Weyl action when reductivity is given directly. -/
theorem pinned_forward {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p) (hJ : IsConnectedReductive J) (i : J ⟶ G)
    (hi : IsConnectedFixed ⟨θ.groupIso⟩ i) (w : p.torus ≅ p.torus)
    (x : rationalPoints G) (hx : IsNormalizingPoint p.inclusion x w)
    (hwθ : w.hom ≫ θ.torusIso.hom = θ.torusIso.hom ≫ w.hom) :
    ∃ y : rationalPoints J, IsNormalizingPoint p.inclusion (rationalPoints.map i y) w := by
  classical
  have hG := p.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  have hic : IsClosedSubgroup i := by
    obtain ⟨_, C, f, j, hrep, ho, hj⟩ := id hi
    have : IsOpenImmersion j.hom.hom.left := ho
    have hf := hrep.isClosedSubgroup_of_isClosedRepresentable
      (endomorphismFixedSubgroup_isClosedRepresentable _)
    have : IsClosedImmersion f.hom.hom.left := hf
    have : IsClosedImmersion j.hom.hom.left :=
      IsClosedImmersion.of_isPreimmersion _ (FieldOpenSubgroup.isClosed_range j.hom.hom)
    rw [← hj]
    change IsClosedImmersion (j.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  have : Mono i.hom.hom := hic.mono_overHom
  have := hJ.isAffineHom
  have : Smooth J.X.hom := hJ.smooth
  have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  -- the regular dominant fixed cocharacter `ν0` and its transport `ν0 ≫ w`
  obtain ⟨ν0, hreg0, hfix0, hdom0⟩ := exists_regular_fixed_dominant p θ
  have hreg1 : IsRegularCocharacter p.inclusion (ν0 ≫ w.hom) := regular_comp hx hreg0
  have hfix1 : (ν0 ≫ w.hom) ≫ θ.torusIso.hom = ν0 ≫ w.hom := by
    rw [Category.assoc, hwθ, ← Category.assoc, hfix0]
  have hθχ (ν : cocharacterLattice p.torus) (hν : ν ≫ θ.torusIso.hom = ν) :
      (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ (⟨θ.groupIso⟩ : Aut G).asIso.hom =
        CommGroupScheme.groupHom ν ≫ p.inclusion := by
    change (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ θ.groupIso.hom = _
    rw [Category.assoc, θ.square, ← Category.assoc]
    change CommGroupScheme.groupHom (ν ≫ θ.torusIso.hom) ≫ p.inclusion = _
    rw [hν]
  obtain ⟨χ0J, hχ0J⟩ := exists_lift_of_isConnectedFixed hi
    (CommGroupScheme.groupHom ν0 ≫ p.inclusion) (hθχ ν0 hfix0)
  obtain ⟨χ1J, hχ1J⟩ := exists_lift_of_isConnectedFixed hi
    (CommGroupScheme.groupHom (ν0 ≫ w.hom) ≫ p.inclusion) (hθχ _ hfix1)
  have hx' : p.inclusion ≫ (G.innerIso x).hom =
      CommGroupScheme.groupHom w.hom ≫ p.inclusion := hx
  have hχ1 : CommGroupScheme.groupHom (ν0 ≫ w.hom) ≫ p.inclusion =
      (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫ (G.innerIso x).hom := by
    rw [Category.assoc, hx']
    rfl
  obtain ⟨a, hgN, hPJ⟩ := compareBorels hG hJ p.inclusion p.isMaximalTorus i ν0 _ hreg0 hreg1
    χ0J χ1J hχ0J hχ1J
  obtain ⟨τ, hτ⟩ := hgN
  have hn := isNormalizingPoint_inv_mul_of_transporters hx' hτ
  have hn' : p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom =
      CommGroupScheme.groupHom (w ≪≫ τ.symm).hom ≫ p.inclusion := hn
  have hμreg : IsRegularCocharacter p.inclusion (ν0 ≫ (w ≪≫ τ.symm).hom) :=
    regular_comp hn hreg0
  have hχn : (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫
      (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom =
      CommGroupScheme.groupHom (ν0 ≫ (w ≪≫ τ.symm).hom) ≫ p.inclusion := by
    rw [Category.assoc, hn']
    rfl
  -- the total pinning vector shows that the transported cocharacter is dominant
  have heP := (mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion ν0 _).mp
    (sum_mem_nonneg p ν0 hdom0)
  obtain ⟨z, hz⟩ := exists_lie_lift hi _ (fixes_sum p θ)
  have hzP : z.val ∈ (Dynamic.parabolic χ0J).carrier _ := by
    rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ0J i hic, SubgroupFunctor.mem_comap, hz,
      hχ0J]
    exact heP
  rw [hPJ] at hzP
  have hzG := Dynamic.parabolic_le_comap _ i _ hzP
  rw [SubgroupFunctor.mem_comap, hz] at hzG
  have hginv : a⁻¹ ≫ i.hom.hom = (a ≫ i.hom.hom)⁻¹ := by
    have := map_inv (rationalPoints.map i) a
    rwa [rationalPoints.map_apply, rationalPoints.map_apply] at this
  have hcomp : (χ1J ≫ (J.innerIso a⁻¹).hom) ≫ i =
      CommGroupScheme.groupHom (ν0 ≫ (w ≪≫ τ.symm).hom) ≫ p.inclusion := by
    rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, hχ1J, hχ1, hginv, Category.assoc,
      ← innerIso_mul_hom, hχn]
  rw [hcomp] at hzG
  have hμdom := dominant_of_mem p _
    ((mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion _ _).mpr hzG)
  have hPμ := parabolic_eq_of_dominant p hμreg hμdom hreg0 hdom0
  -- hence the difference `g⁻¹ x` fixes the Borel subgroup of `ν0`, so it centralizes `T`
  have hrepG := Dynamic.Affine.isRepresentedBy_parabolicHom
    (CommGroupScheme.groupHom ν0 ≫ p.inclusion)
  have hBG : IsBorelSubgroup
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) :=
    (regularCocharacterBorel K G hG p.torus p.inclusion p.isSplitTorus
      p.isMaximalTorus).1 ν0 hreg0 _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom _) hrepG
  have hjb : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) := by
    rw [hrepG.2]
    exact range_le_parabolic p.inclusion ν0
  have hnB : SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion) ≫
        (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom) = SubgroupFunctor.range
      (Dynamic.Affine.parabolicHom (CommGroupScheme.groupHom ν0 ≫ p.inclusion)) := by
    rw [← SubgroupFunctor.basePoint_smul_range, hrepG.2, smul_parabolic, hχn, hPμ]
  have hnC := (weylBorelSimplyTransitive K G p.torus p.inclusion p.isMaximalTorus _ _ hBG
    hjb).2.2 _ ⟨_, hn⟩ hnB
  have hnC' : p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom = p.inclusion :=
    hnC.trans (Category.id_comp _)
  refine ⟨a, ?_⟩
  rw [rationalPoints.map_apply]
  calc p.inclusion ≫ (G.innerIso (a ≫ i.hom.hom)).hom
      = (p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom)⁻¹ * x)).hom) ≫
          (G.innerIso (a ≫ i.hom.hom)).hom := by rw [hnC']
    _ = p.inclusion ≫ (G.innerIso ((a ≫ i.hom.hom) * ((a ≫ i.hom.hom)⁻¹ * x))).hom := by
        rw [innerIso_mul_hom (g := a ≫ i.hom.hom), Category.assoc]
    _ = p.inclusion ≫ (G.innerIso x).hom := by rw [mul_inv_cancel_left]
    _ = CommGroupScheme.groupHom w.hom ≫ p.inclusion := hx'

/-- Factor a torus normalizer through the neutral fixed group and the torus. -/
theorem pinned_factor {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p) (hJ : IsConnectedReductive J) (j : J ⟶ G) (hj : IsConnectedFixed ⟨θ.groupIso⟩ j)
    (g : rationalPoints G)
    (hg : ∀ x : rationalPoints p.torus.toGrp, ∃ y : rationalPoints p.torus.toGrp,
      g * rationalPoints.map p.inclusion x * g⁻¹ = rationalPoints.map p.inclusion y)
    (hg' : ∀ x : rationalPoints p.torus.toGrp, ∃ y : rationalPoints p.torus.toGrp,
      g⁻¹ * rationalPoints.map p.inclusion x * g = rationalPoints.map p.inclusion y)
    (h3 : ∀ x : rationalPoints p.torus.toGrp,
      rationalPoints.map θ.groupIso.hom (g * rationalPoints.map p.inclusion x * g⁻¹) =
        g * rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion x) * g⁻¹) :
    ∃ (y : rationalPoints J) (s : rationalPoints p.torus.toGrp),
      g = rationalPoints.map j y * rationalPoints.map p.inclusion s := by
  have hmono : Mono p.inclusion.hom.hom := IsClosedSubgroup.mono_overHom p.isMaximalTorus.2.1
  have hcent := maximalTorusCentralizer K G p.isConnectedReductive p.torus p.inclusion
    p.isMaximalTorus
  have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  have : IsReduced p.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      p.torus.toGrp.X.hom
  obtain ⟨w, hw⟩ := exists_normalizing p.inclusion hmono hcent g hg hg'
  have hc := normalizing_comm p.inclusion hmono θ.groupIso.hom θ.torusIso.hom θ.square g w hw h3
  obtain ⟨y, hy⟩ := pinned_forward p θ hJ j hj w g hw hc
  have h0 := hy.inv.mul hw
  rw [Iso.self_symm_id] at h0
  have h5 := (mem_torusCentralizer_base_iff p.inclusion _).2 (isNormalizingPoint_refl_iff.1 h0)
  rw [hcent] at h5
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.1 h5
  refine ⟨y, s, ?_⟩
  rw [show rationalPoints.map p.inclusion s = _ from hs, mul_inv_cancel_left]

end Langlands.Stabilization.TwistedElliptic.MW.DynamicBorel

namespace Langlands.Stabilization.TwistedElliptic.MW.DynamicBorel

/-- The positive-coroot argument of `QuasiSemisimpleFixed.exists_fixed_cocharacter`,
retaining the parabolic of the direction as well as its regularity. -/
theorem fixed_direction {k : Type u} [Field k] [IsAlgClosed k]
    {G B : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (a : G ≅ G)
    (b : B ⟶ G) (t : T.toGrp ⟶ G) (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ a.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ a.hom) = SubgroupFunctor.range t) :
    ∃ νs : cocharacterLattice T, IsRegularCocharacter (T := T) t νs ∧
      (CommGroupScheme.groupHom νs ≫ t) ≫ a.hom = CommGroupScheme.groupHom νs ≫ t ∧
      SubgroupFunctor.range b = Dynamic.parabolic (CommGroupScheme.groupHom νs ≫ t) := by
  have := hG.isAffineHom
  obtain ⟨hB, hm, f, hf⟩ := hp
  have hT := hm.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have ht₁ : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨hm.2.1.mono_overHom, rfl⟩
  have ht₂ : (SubgroupFunctor.range t).IsRepresentedBy (t ≫ a.hom) :=
    ⟨(ht₁.comp_iso a).1, ht⟩
  let e : T ≅ T := CommGroupScheme.isoOfGroupIso (ht₂.isoOfIsRepresentedBy ht₁)
  have he : t ≫ a.hom = CommGroupScheme.groupHom e.hom ≫ t :=
    (ht₂.isoOfIsRepresentedBy_hom_comp ht₁).symm
  obtain ⟨ν, hν, hpar⟩ := (regularCocharacterBorel k G hG T t hT hm).2.2 B b f hB hf
  have hb' : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t)).comap a.inv =
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t) :=
    (hpar.comp_iso a).2.symm.trans (hb.trans hpar.2)
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistenceIndependent k G hG T hT t hm
  let := Fintype.ofFinite J
  have hreg : ∀ i, P.root' i ν ≠ 0 := by
    intro i
    change P.toLinearMap (P.root i) ν ≠ 0
    rw [hP.1]
    exact hν _ (hP.2.1 ▸ Set.mem_range_self i)
  obtain ⟨d, hd⟩ := Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support P ν hreg
  have hpos : ∀ i, d.IsPos i ↔ 0 < latticePairing T (P.root i) ν := by
    rw [← hP.1]
    apply RootPairing.Base.isPos_iff_positive_functional P d (P.flip.toLinearMap ν)
    intro i hi
    have hi' : i ∈ IsAddIndecomposable.baseOf P.root
        ((P.flip.toLinearMap ν) : _ →+ ℤ) := hd ▸ (show i ∈ (d.support : Set J) from hi)
    exact hi'.1
  let D := borelCompatibleRootDatumComparison hG hG hT hT hm hm d d a e he hP hP
    ν ν hν hν hpos hpos hb'
  let νs := BasedBorelExponent.positiveCorootSum P d
  have hμ : νs ≫ e.hom = νs :=
    (D.cocharacters νs).symm.trans
      (BasedBorelExponent.positiveCorootSum_coweightMap d d D.rootEquiv
        fun i => (D.simple_iff i).symm)
  have hr : IsRegularCocharacter (T := T) t νs := by
    intro χ hχ
    obtain ⟨i, rfl⟩ := hP.2.1.symm ▸ hχ
    rw [← hP.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero P d i
  refine ⟨νs, hr, ?_, hpar.2.trans ?_⟩
  · rw [Category.assoc, he, ← Category.assoc]
    exact congrArg (fun x => CommGroupScheme.groupHom x ≫ t) hμ
  · apply ((regularCocharacterBorel k G hG T t hT hm).2.1 ν νs hν hr).mpr
    intro χ hχ
    obtain ⟨i, rfl⟩ := hP.2.1.symm ▸ hχ
    rw [← hpos, ← hP.1]
    apply RootPairing.Base.isPos_iff_positive_functional P d (P.flip.toLinearMap νs)
    intro j hj
    change 0 < P.toLinearMap (P.root j) (BasedBorelExponent.positiveCorootSum P d)
    rw [BasedBorelExponent.pairing_root_positiveCorootSum,
      RootPairing.Base.height_one_of_mem_support hj]
    norm_num

end Langlands.Stabilization.TwistedElliptic.MW.DynamicBorel
