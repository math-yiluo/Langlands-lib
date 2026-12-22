import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Rational.RootGeneratedBruhatCovering
import Langlands.GroupScheme.Rational.TorusTransporterOrbit
import Langlands.GroupScheme.Reductive.SteinbergBigCellGeometry
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup
import Langlands.GroupScheme.Unipotent.CharZeroConnectedProof
import Langlands.GroupScheme.UnipotentClosedSubgroupProof

/-! # Preserved Borel pairs and the auxiliary group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

namespace PreservedTori

set_option backward.isDefEq.respectTransparency false

/-- In a refined Bruhat expression `x = a n b`, the condition `α x = x t`
forces both `a` and `n b n⁻¹` to be fixed. -/
private theorem fixed_factors {M : Type*} [Group M] (α : M ≃* M)
    (U V N : Subgroup M) (a b n t : M)
    (ha : a ∈ U) (hb : b ∈ U) (hn : n ∈ N) (ht : t ∈ N) (hv : n⁻¹ * a * n ∈ V)
    (hU : ∀ x ∈ U, α x ∈ U) (hV : ∀ x ∈ V, α x ∈ V) (hN : ∀ x ∈ N, α x ∈ N)
    (htu : t ∈ Subgroup.normalizer U) (htv : t ∈ Subgroup.normalizer V)
    (hdisj : ∀ x ∈ V, x ∈ U → x = 1)
    (hsep : ∀ m ∈ N, ∀ m' ∈ N, ∀ u ∈ U, ∀ v ∈ U, m' = u * m * v → m' = m)
    (hx : α (a * n * b) = a * n * b * t) :
    α a = a ∧ α (n * b * n⁻¹) = n * b * n⁻¹ := by
  rw [map_mul, map_mul] at hx
  have hu : t⁻¹ * b * t ∈ U := by
    simpa using ((Subgroup.mem_normalizer_iff.mp (show t⁻¹ ∈ Subgroup.normalizer (U : Set M) from (Subgroup.normalizer (U : Set M)).inv_mem htu)) b).mp hb
  have hnt : α n = n * t := by
    refine hsep _ (N.mul_mem hn ht) _ (hN n hn) _ (U.mul_mem (U.inv_mem (hU a ha)) ha)
      _ (U.mul_mem hu (U.inv_mem (hU b hb))) ?_
    calc
      α n = (α a)⁻¹ * (α a * α n * α b) * (α b)⁻¹ := by group
      _ = _ := by rw [hx]; group
  have hv' : n⁻¹ * α a * n ∈ V := by
    have hh := hV _ hv
    rw [map_mul, map_mul, map_inv, hnt] at hh
    have hh' := (Subgroup.mem_normalizer_iff.mp htv _).mp hh
    convert hh' using 1
    group
  have he : (n⁻¹ * a * n)⁻¹ * (n⁻¹ * α a * n) = t * (t⁻¹ * b * t * (α b)⁻¹) * t⁻¹ := by
    rw [hnt] at hx
    calc
      _ = n⁻¹ * a⁻¹ * (α a * (n * t) * α b) * (α b)⁻¹ * t⁻¹ := by group
      _ = _ := by rw [hx]; group
  have h1 := hdisj _ (V.mul_mem (V.inv_mem hv) hv') (he.symm ▸
    (Subgroup.mem_normalizer_iff.mp htu _).mp (U.mul_mem hu (U.inv_mem (hU b hb))))
  have hfix := mul_left_cancel (mul_right_cancel (inv_mul_eq_one.mp h1).symm)
  refine ⟨hfix, ?_⟩
  rw [map_mul, map_inv, map_mul]
  calc
    _ = (α a)⁻¹ * (α a * α n * α b) * (α n)⁻¹ := by group
    _ = _ := by rw [hx, hfix, hnt]; group

variable {k : Type u} [Field k]
  {G H B : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

private theorem post_range {H' : GroupScheme S} {i : H ⟶ G} {j : H' ⟶ G}
    (h : SubgroupFunctor.range i = SubgroupFunctor.range j) (f : G ⟶ G) :
    SubgroupFunctor.range (i ≫ f) = SubgroupFunctor.range (j ≫ f) := by
  have aux (A : GroupScheme S) (a : A ⟶ G) (X : Over S) (x : X ⟶ G.X) :
      x ∈ (SubgroupFunctor.range (a ≫ f)).carrier X ↔
      ∃ y ∈ (SubgroupFunctor.range a).carrier X, y ≫ f.hom.hom = x := by
    rw [SubgroupFunctor.mem_range]
    simp only [SubgroupFunctor.mem_range, Grp.comp_hom_hom]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, Category.assoc _ _ _⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (Category.assoc _ _ _).symm⟩
  ext X x
  rw [aux, aux, h]

private theorem map_transporter {H' : GroupScheme S} {i : H ⟶ G} {j : H' ⟶ G}
    (e : G ≅ G) (hi : SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ e.hom) = SubgroupFunctor.range j)
    {x : rationalPoints G} (hx : x • SubgroupFunctor.range i = SubgroupFunctor.range j) :
    rationalPoints.mapEquiv e x • SubgroupFunctor.range i = SubgroupFunctor.range j := by
  rw [SubgroupFunctor.basePoint_smul_range] at hx ⊢
  have h := post_range hx e.hom
  rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, post_range hi, hj] at h
  exact h

private theorem pair_difference [IsAlgClosed k] (hG : IsConnectedReductive G)
    {i : B ⟶ G} {j : T.toGrp ⟶ G} (h : IsBorelPair i j)
    (x y : rationalPoints G) (hb : y • SubgroupFunctor.range i = x • SubgroupFunctor.range i)
    (ht : y • SubgroupFunctor.range j = x • SubgroupFunctor.range j) :
    x⁻¹ * y ∈ centralizerPoints j := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  have : IsClosedImmersion j.hom.hom.left := h.2.1.2.1
  have hjb : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    obtain ⟨f, hf⟩ := h.2.2
    rw [← hf]
    intro X z hz
    obtain ⟨p,rfl⟩ := SubgroupFunctor.mem_range.mp hz
    exact SubgroupFunctor.mem_range.mpr ⟨p ≫ f.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  apply (weylBorelSimplyTransitive k G T j h.2.1 B i h.1 hjb).2.2
  · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
      ht, inv_smul_smul]
  · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul, hb, inv_smul_smul]

open Dynamic in
private theorem opposite_eq (hG : IsConnectedReductive G) (χ ψ : (Gm S).toGrp ⟶ G)
    (hp : parabolic ψ = parabolic χ) (hz : centralizer ψ = centralizer χ) :
    parabolic (oppositeCocharacter ψ) = parabolic (oppositeCocharacter χ) ∧
      unipotent (oppositeCocharacter ψ) = unipotent (oppositeCocharacter χ) := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply oppositeDynamicParabolicUniqueness k G hG χ (oppositeCocharacter ψ)
  · rw [centralizer_oppositeCocharacter, hz]
  · rw [← hp, ← hz, ← parabolic_inf_opposite_eq_centralizer]
    rfl

open Dynamic in
private theorem preserves_radicals (hG : IsConnectedReductive G) (e : G ≅ G)
    (χ : (Gm S).toGrp ⟶ G) (hp : parabolic (χ ≫ e.hom) = parabolic χ)
    (hz : centralizer (χ ≫ e.hom) = centralizer χ) :
    (∀ x ∈ RationalPoint.unipotent χ, rationalPoints.mapEquiv e x ∈ RationalPoint.unipotent χ) ∧
    (∀ x ∈ RationalPoint.unipotent (oppositeCocharacter χ),
      rationalPoints.mapEquiv e x ∈ RationalPoint.unipotent (oppositeCocharacter χ)) := by
  obtain ⟨hp', hv⟩ := opposite_eq hG _ _ hp hz
  have hu := (opposite_eq hG _ _ hp' (by rw [centralizer_oppositeCocharacter,
    centralizer_oppositeCocharacter, hz])).2
  simp only [oppositeCocharacter_oppositeCocharacter] at hu
  constructor
  · intro x hx
    rw [RationalPoint.unipotent, unipotent_eq_comap_of_iso χ e, hu] at hx
    exact hx
  · intro x hx
    have he : oppositeCocharacter χ ≫ e.hom = oppositeCocharacter (χ ≫ e.hom) :=
      Category.assoc _ _ _
    rw [RationalPoint.unipotent, unipotent_eq_comap_of_iso _ e, he, hv] at hx
    exact hx

private theorem dynamic_image (e : G ≅ G) (j : H ⟶ G)
    (A A' : SubgroupFunctor G) (ha : A = A'.comap e.hom)
    (hj : SubgroupFunctor.range j = A)
    (he : SubgroupFunctor.range (j ≫ e.hom) = SubgroupFunctor.range j) : A' = A := by
  rw [← hj, ← he]
  ext X x
  have hh : x ∈ A'.carrier X ↔ x ≫ e.inv.hom.hom ∈ (SubgroupFunctor.range j).carrier X := by
    rw [hj, ha, SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom,
      e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  rw [hh, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, by rw [hz, Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z, by rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id,
      Grp.id_hom_hom, Category.comp_id]⟩

/-- Over a characteristic zero field the intersection of a closed unipotent
subgroup with any smooth closed subgroup lands in its neutral component. -/
private theorem mem_neutral [CharZero k] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {C : GroupScheme S} [IsAffineHom C.X.hom] [Smooth C.X.hom]
    (i : H ⟶ G) (j : C ⟶ G) (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (hH : IsUnipotent H) {x : rationalPoints G}
    (hx : x ∈ (SubgroupFunctor.range i).carrier pt)
    (hy : x ∈ (SubgroupFunctor.range j).carrier pt) : x ∈ neutralPoints j := by
  let := hi.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi
  have : LocallyOfFiniteType H.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  let a := subgroupIntersectionFst i j
  let b := subgroupIntersectionSnd i j
  have ha : IsClosedSubgroup a := isClosedSubgroup_subgroupIntersectionFst i hj
  have : IsClosedImmersion a.hom.hom.left := ha
  have hft : LocallyOfFiniteType (subgroupIntersection i j).X.hom := by
    rw [← Over.w a.hom.hom]; infer_instance
  let : ConnectedSpace (subgroupIntersection i j).X.left :=
    charZeroUnipotentConnected k _ ha.isAffineHom hft (unipotentClosedSubgroup k H _ a ha hH)
  have hm : x ∈ (SubgroupFunctor.range (subgroupIntersectionHom i j)).carrier pt := by
    rw [range_subgroupIntersectionHom]
    exact ⟨hx,hy⟩
  obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp hm
  refine ⟨z ≫ (IdentityComponent.factor C b).hom.hom, ?_⟩
  rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    IdentityComponent.factor_identityComponentι_assoc, subgroupIntersectionHom,
    subgroupIntersection_condition]
set_option maxHeartbeats 800000 in
/-- Removing the normalizer factor from a transporter leaves a product of
fixed unipotents, which therefore lies in the connected fixed subgroup. -/
private theorem adjust [IsAlgClosed k] [CharZero k] (hG : IsConnectedReductive G)
    {i : B ⟶ G} {j : T.toGrp ⟶ G} (h : IsBorelPair i j)
    (e : G ≅ G) (hi : SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ e.hom) = SubgroupFunctor.range j)
    {C : GroupScheme S} [IsAffineHom C.X.hom] [Smooth C.X.hom]
    (c : C ⟶ G) (hc : IsClosedSubgroup c)
    (hr : SubgroupFunctor.range c = endomorphismFixedSubgroup e.hom)
    (x : rationalPoints G) (hx : x⁻¹ * rationalPoints.mapEquiv e x ∈ centralizerPoints j) :
    ∃ d ∈ neutralPoints c, d • SubgroupFunctor.range j = x • SubgroupFunctor.range j := by
  let := hG.isAffineHom
  let := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion j.hom.hom.left := h.2.1.2.1
  obtain ⟨hb, ht, f, hf⟩ := h
  have hs := ht.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hm := ht.isMaximalSplitTorus hs
  obtain ⟨ν,hν,hP⟩ := (regularCocharacterBorel k G hG T j hs ht).2.2 B i f hb hf
  let χ := CommGroupScheme.groupHom ν ≫ j
  let U := RationalPoint.unipotent χ
  let V := RationalPoint.unipotent (Dynamic.oppositeCocharacter χ)
  let α := rationalPoints.mapEquiv e
  let t := x⁻¹ * α x
  have hZ := genericCentralizer k G hG T j hm ν hν
  have hz : Dynamic.centralizer χ = SubgroupFunctor.range j :=
    hZ.trans (maximalTorusCentralizer k G hG T j ht)
  obtain ⟨hU,hV⟩ := preserves_radicals hG e χ
    (dynamic_image e i _ _ (Dynamic.parabolic_eq_comap_of_iso χ e) hP.2 hi)
    (dynamic_image e j _ _ (Dynamic.centralizer_eq_comap_of_iso χ e) hz.symm hj)
  have hN (z : rationalPoints G) (hz : z ∈ normalizerPoints j) : α z ∈ normalizerPoints j := by
    rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff] at hz ⊢
    exact map_transporter e hj hj hz
  obtain ⟨n,u,v,huv⟩ := unipotentNormalizerCovering_of_parabolicNormalizerCovering j ν hZ
    (rationalBruhat k G hG T j hm ν hν).1 x
  obtain ⟨a,b,hab,ha,hb'⟩ := hasUnipotentWeylFactorization_of_oppositeCell j ν
    oppositeCellStatement hZ n u
  let w := n.val⁻¹ * b.val * n.val * v.val
  have hw : w ∈ U := U.mul_mem hb' v.property
  have hxw : x = a.val * n.val * w := by
    rw [huv, hab]
    dsimp only [w]
    group
  have htl : t ∈ RationalPoint.levi χ := by
    rw [rationalLevi_eq_centralizerPoints_of_eq j ν hZ]
    exact hx
  have htl' : t ∈ RationalPoint.levi (Dynamic.oppositeCocharacter χ) := by
    rw [RationalPoint.levi, Dynamic.centralizer_oppositeCocharacter]
    exact htl
  have hsep := hasUnipotentNormalizerSeparation_of_isConnectedReductive j ν hG hm hν
  obtain ⟨hfa,hfw⟩ := fixed_factors α U V (normalizerPoints j) a.val w n.val t
    a.property hw n.property (centralizerPoints_le_normalizerPoints j hx) ha hU hV hN
    (RationalPoint.levi_le_normalizer_unipotent χ htl)
    (RationalPoint.levi_le_normalizer_unipotent _ htl')
    (fun _ hv hu => Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ hv
      (RationalPoint.unipotent_le_parabolic χ hu))
    (fun m hm m' hm' u hu v hv he => congrArg Subtype.val
      (hsep ⟨m,hm⟩ ⟨m',hm'⟩ ⟨u,hu⟩ ⟨v,hv⟩ he))
    (by rw [← hxw]; exact (mul_inv_cancel_left x (α x)).symm)
  let r := Dynamic.Affine.unipotentHom χ
  have hr' := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hcl := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have hun := Dynamic.isUnipotent_of_isRepresentedBy_unipotent χ hr' hcl
  have hn₁ : a.val ∈ neutralPoints c := by
    apply mem_neutral r c hcl hc hun
    · rw [hr'.2]; exact a.property
    · rw [hr]; exact hfa
  have hn₂ : n.val * w * n.val⁻¹ ∈ neutralPoints c := by
    apply mem_neutral _ c (hcl.comp_iso (G.innerIso n.val)) hc hun
    · rw [← SubgroupFunctor.basePoint_smul_range, hr'.2, SubgroupFunctor.mem_basePoint_smul,
        constantPoint_self, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
      exact hw
    · rw [hr]; exact hfw
  refine ⟨_, (neutralPoints c).mul_mem hn₁ hn₂, ?_⟩
  have hn : n.val • SubgroupFunctor.range j = SubgroupFunctor.range j := by
    rw [← MulAction.mem_stabilizer_iff, stabilizer_range_eq_normalizerPoints]
    exact n.property
  rw [hxw, show a.val * (n.val * w * n.val⁻¹) = a.val * n.val * w * n.val⁻¹ by group,
    mul_smul, inv_smul_eq_iff.mpr hn.symm]

set_option maxHeartbeats 600000 in
private theorem conjugate_tori [IsAlgClosed k] [CharZero k] (hG : IsConnectedReductive G)
    {B' : GroupScheme S} {T' : CommGroupScheme S}
    {i : B ⟶ G} {j : T.toGrp ⟶ G} {i' : B' ⟶ G} {j' : T'.toGrp ⟶ G}
    (h : IsBorelPair i j) (h' : IsBorelPair i' j')
    (e : G ≅ G) (hi : SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ e.hom) = SubgroupFunctor.range j)
    (hi' : SubgroupFunctor.range (i' ≫ e.hom) = SubgroupFunctor.range i')
    (hj' : SubgroupFunctor.range (j' ≫ e.hom) = SubgroupFunctor.range j')
    {C : GroupScheme S} [IsAffineHom C.X.hom] [Smooth C.X.hom]
    (c : C ⟶ G) (hc : IsClosedSubgroup c)
    (hr : SubgroupFunctor.range c = endomorphismFixedSubgroup e.hom) :
    ∃ d ∈ neutralPoints c, d • SubgroupFunctor.range j = SubgroupFunctor.range j' := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨x,φ,ψ,hb,ht⟩ := borelPairConjugacy k G B B' T T' i j i' j' h h'
  have hb' : x • SubgroupFunctor.range i = SubgroupFunctor.range i' := by
    rw [SubgroupFunctor.basePoint_smul_range, hb, SubgroupFunctor.range_iso_comp]
  have ht' : x • SubgroupFunctor.range j = SubgroupFunctor.range j' := by
    rw [SubgroupFunctor.basePoint_smul_range, ht]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso ψ) j'
  have hx := pair_difference hG h x (rationalPoints.mapEquiv e x)
    ((map_transporter e hi hi' hb').trans hb'.symm)
    ((map_transporter e hj hj' ht').trans ht'.symm)
  obtain ⟨d,hd,he⟩ := adjust hG h e hi hj c hc hr x hx
  exact ⟨d,hd,he.trans ht'⟩

end PreservedTori

/-- The auxiliary subgroup of Labesse II.1 can be generated with the torus
of any one preserved Borel pair. -/
theorem QuasiSplitChart.J_eq {F : Type u} [Field F] [CharZero F]
    (L : QuasiSplitChart F) (q : Geom L.group) (P : L.PreservedPair q) :
    L.J q = L.connectedPoints q ⊔ L.pairTorus q P := by
  unfold QuasiSplitChart.J
  refine le_antisymm (sup_le le_sup_left (iSup_le fun Q => ?_))
    (sup_le_sup_left (le_iSup (L.pairTorus q) P) _)
  let C := full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)
  obtain ⟨d,hd,he⟩ := PreservedTori.conjugate_tori L.reductiveClosure P.pair Q.pair
    (L.actionAt q) P.preservesBorel P.preservesTorus Q.preservesBorel Q.preservesTorus
    C.hom C.closed C.represents.2
  rintro _ ⟨x,hx,rfl⟩
  have hx' : x ∈ (SubgroupFunctor.range Q.t).carrier (Over.mk (𝟙 _)) := hx
  rw [← he, SubgroupFunctor.mem_basePoint_smul, constantPoint_self] at hx'
  let E := (geomEquiv L.group).toMonoidHom
  let H := L.connectedPoints q ⊔ L.pairTorus q P
  have h1 : E d ∈ H := (show L.connectedPoints q ≤ H from le_sup_left) ⟨d,hd,rfl⟩
  have h2 : E (d⁻¹ * x * d) ∈ H := (show L.pairTorus q P ≤ H from le_sup_right) ⟨_,hx',rfl⟩
  have h3 := H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)
  rw [← map_mul, ← map_inv, ← map_mul, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h3
  exact h3

end Langlands.Stabilization.TwistedElliptic
