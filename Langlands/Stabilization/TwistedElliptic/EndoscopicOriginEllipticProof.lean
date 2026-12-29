import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbitalParts
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.MarkedRangeProof
import Langlands.Stabilization.TwistedElliptic.StableGroupTorus
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.GroupScheme.Rational.CentralSurjectionMaximalSplitTorusImageProof
import Langlands.GroupScheme.Absolute.BorelContaining

/-! # Ellipticity in the adjoint chart of a linked conorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open Endoscopy Endoscopy.TransferFactor GroupScheme GroupScheme.GaloisPointComparison GaloisH1 Centralizer Endoscopy.SimultaneousTransfer EllipticTransport

universe u

set_option backward.isDefEq.respectTransparency false

namespace OriginElliptic

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
private theorem central_comm_target {H : GroupScheme (Spec (CommRingCat.of F))}
    (b : H ⟶ T.toGrp) : IsCentral b := by
  intro U x V f y
  exact mul_comm _ _

omit [NumberField F] in
/-- When all rational characters extend, the split part of a maximal torus is central. -/
private theorem central_of_extension (hG : IsConnectedReductive G) {j : T.toGrp ⟶ G}
    (hj : IsMaximalTorus j) (he : Function.Surjective (characterRestrict j))
    {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsSplitTorus H)
    (b : H ⟶ T.toGrp) : IsCentral (b ≫ j) := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffineHom T.toGrp.X.hom := hj.2.1.isAffineHom
  have := hj.1.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  obtain ⟨A,a,ha⟩ := exists_isSplitComponent G
  obtain ⟨B,i,hi⟩ := exists_isSplitComponent T.toGrp
  have hle : SubgroupFunctor.range a ≤ SubgroupFunctor.range j := by
    rw [← maximalTorusCentralizer F G hG T j hj]
    rintro U z hz V f t
    exact commute_of_mem_center ((center G).comp_mem f ((isCentral_iff_range_le_center a).mp ha.1.2 U hz)) _
  obtain ⟨c,hc,hcj⟩ := ha.1.1.factorInClosedSubgroup hj.2.1 hle
  obtain ⟨f,hf⟩ := hi.exists_factor hc.1 (central_comm_target c)
  have hfcl : IsClosedSubgroup f := IsClosedSubgroup.of_comp hi.1.1.2 (by rw [hf]; exact hc.2)
  have : IsClosedImmersion f.hom.hom.left := hfcl
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  have hinj := (characterRestriction F G hG A a ha).1
  have hfin := CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict i hi.1
  let N := (characterRestrict i).range.index
  have hN : N ≠ 0 := hfin.index_ne_zero
  have hres (χ : rationalCharacters B.toGrp) :
      ∃ ψ, characterRestrict (i ≫ j) ψ = N • χ := by
    obtain ⟨φ,hφ⟩ := (characterRestrict i).range.nsmul_index_mem χ
    obtain ⟨ψ,rfl⟩ := he φ
    exact ⟨ψ, by rw [characterRestrict_comp]; exact hφ⟩
  have hiso : IsIso f := by
    apply CentralSurjectionImage.isIso_of_characterRestrict_injective hc.1 hi.1.1.1
    intro χ ξ h
    obtain ⟨ψ,hψ⟩ := hres χ
    obtain ⟨φ,hφ⟩ := hres ξ
    have heq : ψ = φ := by
      apply hinj
      rw [← hcj, ← hf, Category.assoc, characterRestrict_comp, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, hψ, hφ, map_nsmul, map_nsmul, h]
    rw [heq, hφ] at hψ
    obtain ⟨I,hI,⟨e⟩⟩ := hi.1.1.1
    let E := (AddEquiv.ofBijective (characterRestrict e.inv)
      (CentralSurjectionImage.characterRestrict_bijective_of_iso e.symm)).trans
      (CentralSurjectionImage.splitCharEquiv I)
    apply E.injective
    have h' := congrArg E hψ.symm
    rw [map_nsmul, map_nsmul] at h'
    exact nsmul_right_injective hN h'
  obtain ⟨g,hg⟩ := hi.exists_factor hH (central_comm_target b)
  have hfac : (g ≫ inv f) ≫ a = b ≫ j := by
    rw [← hcj, ← hf, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc, hg]
  rw [← hfac]
  exact ha.1.2.comp _

local notation "bc" => GroupScheme.baseChange (IdentityComponent.specMap (algebraMap F (AlgebraicClosure F)))

set_option maxHeartbeats 35000 in
omit [NumberField F] in
private theorem neutral_compare {M N H : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth M.X.hom] [IsAffineHom M.X.hom] [Smooth N.X.hom] [IsAffineHom N.X.hom]
    {f : M ⟶ G} {g : N ⟶ G} {j : H ⟶ G} {S : SubgroupFunctor G}
    (hf : S.IsRepresentedBy f) (hg : S.IsRepresentedBy g)
    (h : StableGroupTransport.neutral f ≤ SubgroupFunctor.range j) :
    StableGroupTransport.neutral g ≤ SubgroupFunctor.range j := by
  unfold StableGroupTransport.neutral
  rw [← hg.identityComponentIso_hom_comp hf, SubgroupFunctor.range_iso_comp]
  exact h

set_option maxHeartbeats 35000 in
omit [NumberField F] in
private theorem neutral_bc {M H : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth M.X.hom] [IsAffineHom M.X.hom] {f : M ⟶ G} {j : H ⟶ G}
    (h : StableGroupTransport.neutral f ≤ SubgroupFunctor.range j) :
    StableGroupTransport.neutral ((bc).map f) ≤ SubgroupFunctor.range ((bc).map j) := by
  have h' := SubgroupFunctor.baseChange_mono (IdentityComponent.specMap (algebraMap F (AlgebraicClosure F))) h
  unfold StableGroupTransport.neutral at h' ⊢
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp] at h'
  rw [← IdentityComponent.baseChangeIso_hom_identityComponentι, Category.assoc,
    SubgroupFunctor.range_iso_comp] at h'
  exact h'

omit [NumberField F] in
private theorem geometric_adjoint (hG : IsConnectedReductive G) (φ : G ≅ G) (p : Geom G)
    (hp : ∀ x, onPoints φ.hom x = p * x * p⁻¹) :
    (bc).map (adjointAt φ 1).hom = (adjointAt (Iso.refl _) ((geomEquiv G).symm p)).hom := by
  have := hG.isAffineHom
  have := hG.smooth
  have : Smooth (overClosure G).X.hom := IdentityComponent.smooth_baseChange G
    (algebraMap F (AlgebraicClosure F))
  simp only [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id,
    Iso.refl_hom, Category.id_comp]
  have : IsReduced (overClosure G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) (overClosure G).X.left (overClosure G).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro t
  have ht := geomEquiv_symm_onPoints φ.hom (geomEquiv G t)
  rw [hp, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply] at ht
  rw [comp_innerIso_hom, constantPoint_self]
  exact ht.symm

set_option maxHeartbeats 45000 in
/-- The neutral part of the geometric centralizer belongs to the base change
of the stable centralizer. -/
private theorem neutral_le (hG : IsConnectedReductive G) (φ : G ≅ G) (q : rationalPoints ((bc).obj G))
    (he : (bc).map (adjointAt φ 1).hom = (adjointAt (Iso.refl _) q).hom)
    (hK : IsConnectedReductive ((bc).obj G)) :
    StableGroupTransport.neutral (full hK (Iso.refl _) q).hom ≤
      SubgroupFunctor.range ((bc).map (stableι hG φ 1)) := by
  have hr : (endomorphismFixedSubgroup ((bc).map (adjointAt φ 1).hom)).IsRepresentedBy
      ((bc).map (full hG φ 1).hom) :=
    by
      rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
      exact (full hG φ 1).represents.baseChange _
  rw [he] at hr
  have h := neutral_bc (f := (full hG φ 1).hom) (j := stableι hG φ 1) (neutral_le_stable hG φ 1)
  exact neutral_compare hr (full hK (Iso.refl _) q).represents h

private theorem commutes_of_neutral {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H M N : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    (p : rationalPoints H) {j : M ⟶ H} {i : N ⟶ M} (hi : IsCentral i)
    (h : StableGroupTransport.neutral (full hH (Iso.refl _) p).hom ≤ SubgroupFunctor.range j)
    (t : rationalPoints N) (c : rationalPoints H) (hc : c ∈ stablePoints hH (Iso.refl _) p) :
    Commute (rationalPoints.map (i ≫ j) t) c := by
  rw [StableGroupTransport.stable_points_product] at hc
  obtain ⟨z,hz,d,hd,rfl⟩ := hc
  apply Commute.mul_right
  · exact (commute_of_mem_center hz.1 _).symm
  · obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp (h _ hd)
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    exact (commute_of_mem_center (hi _ t) y).map (rationalPoints.map j)

variable {L : QuasiSplitChart F} (A : EllipticEndoscopy L)

private theorem central_commutes {φ : A.M.group ≅ A.M.group} {p : Geom A.M.group}
    (hp : ∀ x, onPoints φ.hom x = p * x * p⁻¹)
    {i : T.toGrp ⟶ stable A.M.reductive φ 1} (hi : IsCentral i) (t : Geom T.toGrp)
    {c : Geom A.M.group} (hc : c ∈ A.stableGroup p) :
    Commute (onPoints (i ≫ stableι A.M.reductive φ 1) t) c := by
  have hn := neutral_le A.M.reductive φ _ (geometric_adjoint A.M.reductive φ p hp) A.geomReductive
  have h := commutes_of_neutral A.geomReductive _ (hi.baseChange (toAlgebraicClosure F)) hn
    ((geomEquiv T.toGrp).symm t) _ ((A.mem_stableGroup_iff c p).mp hc)
  show _ * _ = _ * _
  apply (geomEquiv A.M.group).symm.injective
  rw [map_mul, map_mul, geomEquiv_symm_onPoints, Functor.map_comp]
  exact h

private theorem range_inner {k : Type u} [Field k] {M H : GroupScheme (Spec (CommRingCat.of k))}
    (j : M ⟶ H) (p : rationalPoints M) :
    SubgroupFunctor.range (j ≫ (H.innerIso (rationalPoints.map j p)).hom) =
      SubgroupFunctor.range j := by
  rw [rationalPoints.map_apply, ← GroupScheme.innerIso_hom_comp, SubgroupFunctor.range_iso_comp]

private theorem fixed_pair {k : Type u} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {t : S.toGrp ⟶ H} (ht : IsMaximalTorus t)
    {p : rationalPoints H} {s : rationalPoints S.toGrp} (hs : rationalPoints.map t s = p) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (i : B ⟶ H), IsBorelPair i t ∧
      SubgroupFunctor.range (i ≫ (H.innerIso p).hom) = SubgroupFunctor.range i ∧
      SubgroupFunctor.range (t ≫ (H.innerIso p).hom) = SubgroupFunctor.range t := by
  have := hH.isAffineHom
  have := hH.smooth
  have hsplit := ht.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨B,i,f,hi,hf⟩ := exists_isBorelSubgroup_containing_splitTorus t hsplit ht.2.1
  rw [← hs]
  refine ⟨B,i,⟨hi,ht,f,hf⟩,?_,range_inner t s⟩
  have he : rationalPoints.map t s = rationalPoints.map i (rationalPoints.map f s) := by
    rw [← hf, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]; rfl
  rw [he, range_inner]

omit [NumberField F] in
/-- A geometric conjugate of an element of a maximal torus preserves a Borel pair. -/
private theorem qs (hG : IsConnectedReductive G) {φ : G ≅ G} {p : Geom G}
    (hp : ∀ x, onPoints φ.hom x = p * x * p⁻¹) {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j)
    {b : Geom T.toGrp} {x : Geom G} (hx : x⁻¹ * p * x = onPoints j b) :
    IsQuasiSemisimple φ 1 := by
  have := hG.smooth
  have := hG.isAffineHom
  have hK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have := hK.isAffineHom
  have := hK.smooth
  let TK := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T
  let t := (bc).map j ≫ ((overClosure G).innerIso ((geomEquiv G).symm x)).hom
  have ht : IsMaximalTorus (T := TK) t :=
    (maximalTorusBaseChangeForward F (AlgebraicClosure F) G T j hj).comp_iso _
  let s := (geomEquiv T.toGrp).symm b
  have hs : rationalPoints.map t s = (geomEquiv G).symm p := by
    have h := geomEquiv_symm_onPoints j b
    rw [← hx, map_mul, map_mul, map_inv] at h
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      constantPoint_self]
    change _ * rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map j)
      ((geomEquiv T.toGrp).symm b) * _ = _
    rw [← h]
    group
  obtain ⟨B,i,hbi,hb,ht'⟩ := fixed_pair hK ht hs
  have e : (bc).map (adjointAt φ 1).hom = ((overClosure G).innerIso ((geomEquiv G).symm p)).hom := by
    rw [geometric_adjoint hG φ p hp, adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  refine ⟨B,TK,i,t,hbi,?_,?_⟩
  · change SubgroupFunctor.range (i ≫ (bc).map (adjointAt φ 1).hom) = _
    rw [e, hb]
  · change SubgroupFunctor.range (t ≫ (bc).map (adjointAt φ 1).hom) = _
    rw [e, ht']

/-- A split torus whose geometric image centralizes the marking is central. -/
private theorem marked_central {ψ : T.toGrp ⟶ A.M.group} (hT : IsSplitTorus T.toGrp)
    (hψ : ∀ s, A.H.Acts (onPoints ψ s) 1) : IsCentral ψ := by
  have := hT.smooth
  have := hT.isAffineHom
  have := A.M.reductive.smooth
  have := A.M.reductive.isAffineHom
  have hr : SubgroupFunctor.range ψ ≤ SubgroupFunctor.range A.H.i := by
    apply range_le_of_algebraicClosurePoints ψ A.H.i A.H.maximal.2.1
    intro z
    obtain ⟨z',hz'⟩ := exists_pt z
    obtain ⟨w,hw⟩ := A.exists_incl_of_acts_one (hψ z')
    obtain ⟨w',hw'⟩ := exists_pt' w
    refine SubgroupFunctor.mem_range.mpr ⟨w', ?_⟩
    apply Over.OverMorphism.ext
    change onPoints A.H.i w = onPoints ψ z' at hw
    have hw2 := congrArg CommaMorphism.left hw
    simp only [GaloisH1.onPoints, affinePointsTarget_apply, Over.comp_left] at hw2
    simp only [Over.comp_left, hw', hw2, hz']
  have hrep : (SubgroupFunctor.range A.H.i).IsRepresentedBy A.H.i := by
    have : IsClosedImmersion A.H.i.hom.hom.left := A.H.maximal.2.1
    exact ⟨Over.mono_of_mono_left _, rfl⟩
  have he : Function.Surjective (characterRestrict A.H.i) := fun χ =>
    MarkedCharacters.extends_of_maximalTorus _ _ A.H.maximal (MarkedCharacters.endoscopic_annihilator A χ)
  rw [← hrep.liftOfLE_comp ψ hr]
  exact central_of_extension A.M.reductive A.H.maximal he hT _

omit [NumberField F] in
private theorem back_forth {M : GroupScheme (Spec (CommRingCat.of F))} (e : M ≅ G) (s : Geom G) :
    onPoints e.hom (onPoints e.inv s) = s := by
  change (s ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = s
  rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

private theorem descend {p : Geom A.M.group} (x : Geom A.M.group)
    (hx : ∀ σ : Gal F, x * (σ • x)⁻¹ ∈ A.stableGroup p)
    {j : T.toGrp ⟶ A.M.group} (hT : IsSplitTorus T.toGrp)
    (hc : ∀ t, ∀ c ∈ A.stableGroup p, Commute (onPoints j t) c) :
    ∃ ψ : T.toGrp ⟶ A.M.group, ∀ t, onPoints ψ t = x⁻¹ * onPoints j t * x := by
  have := hT.smooth
  have := hT.isAffineHom
  have := A.M.reductive.isAffineHom
  have h (σ : Gal F) (t : Geom T.toGrp) :
      (σ • x⁻¹) * onPoints j t * (σ • x⁻¹)⁻¹ = x⁻¹ * onPoints j t * (x⁻¹)⁻¹ := by
    rw [smul_inv', inv_inv, inv_inv]
    have e := (hc t _ (hx σ)).eq
    calc
      _ = x⁻¹ * ((x * (σ • x)⁻¹) * onPoints j t) * (σ • x) := by group
      _ = x⁻¹ * (onPoints j t * (x * (σ • x)⁻¹)) * (σ • x) := by rw [e]
      _ = _ := by group
  obtain ⟨ψ,hψ⟩ := exists_conj_descent j x⁻¹ h
  exact ⟨ψ, fun t => by rw [hψ, inv_inv]⟩

/-- Conjugate a central split subtorus of the stable centralizer back to the
marked representative. Its centrality removes the transporter defect. -/
private theorem central_split (B : EllipticEndoscopy L) (e : B.M.group ≅ A.M.group)
    (b : B.I.T.Target) {p : Geom A.M.group} (h : A.Stable p (onPoints e.hom (B.M.incl b)))
    {φ : A.M.group ≅ A.M.group} (hp : ∀ x, onPoints φ.hom x = p * x * p⁻¹)
    {i : T.toGrp ⟶ stable A.M.reductive φ 1} (hi : IsCentralSplitTorus i) :
    IsCentral (i ≫ stableι A.M.reductive φ 1) := by
  obtain ⟨x,hx,hs⟩ := h
  let j := i ≫ stableι A.M.reductive φ 1
  have hc : ∀ t, ∀ c ∈ A.stableGroup p, Commute (onPoints j t) c :=
    fun t _ h => central_commutes A hp hi.2 t h
  obtain ⟨ψ,hψ⟩ := descend A x hs hi.1.1 hc
  have hmark : IsCentral (ψ ≫ e.inv) := by
    apply marked_central B hi.1.1
    intro s a
    rw [MulAut.one_apply]
    have ha := (B.mem_stableGroup_iso A e _ _).mp (B.incl_mem_stableGroup a b)
    rw [← hx, A.mem_stableGroup_conj] at ha
    have hcomm := (hc s _ ha).eq
    change onPoints j s * (x * onPoints e.hom (onPoints B.H.i a) * x⁻¹) =
      x * onPoints e.hom (onPoints B.H.i a) * x⁻¹ * onPoints j s at hcomm
    apply (Function.LeftInverse.injective (f := onPoints e.hom) (g := onPoints e.inv)
      (back_forth e.symm))
    rw [map_mul, map_mul, map_inv, onPoints_comp, back_forth, hψ]
    calc
      _ = x⁻¹ * (onPoints j s * (x * onPoints e.hom (onPoints B.H.i a) * x⁻¹)) * (onPoints j s)⁻¹ * x := by group
      _ = _ := by rw [hcomm]; group
  have := hi.1.1.isAffineHom
  have := hi.1.1.smooth
  have := A.M.reductive.smooth
  have := A.M.reductive.isAffineHom
  apply isCentral_of_geom
  intro s y
  have hz (z : Geom A.M.group) : Commute (onPoints ψ s) z := by
    have h' := (central_commute hmark s (onPoints e.inv z)).map (onPoints e.hom)
    rw [onPoints_comp, back_forth, back_forth] at h'
    exact h'
  have he : onPoints j s = onPoints ψ s := by
    have h' := (hz x).eq
    rw [hψ] at h' ⊢
    calc
      _ = x * (x⁻¹ * onPoints j s * x) * x⁻¹ := by group
      _ = _ := by rw [← h']; group
  exact he.symm ▸ hz y

private theorem elliptic_of_central (hG : IsConnectedReductive G) (φ : G ≅ G)
    (hq : IsQuasiSemisimple φ 1)
    (hc : ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ stable hG φ 1},
      IsCentralSplitTorus i → IsCentral (i ≫ stableι hG φ 1)) : IsElliptic hG φ 1 := by
  have := hG.isAffineHom
  have := hG.smooth
  have hι := (stableCentralizer hG φ 1).1
  have : IsClosedImmersion (stableι hG φ 1).hom.hom.left := hι
  have : Mono (stableι hG φ 1).hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom (stable hG φ 1).X.hom := hι.isAffineHom
  have : IsAffine (stable hG φ 1).X.left := isAffine_of_isAffineHom (stable hG φ 1).X.hom
  have : LocallyOfFiniteType (stable hG φ 1).X.hom := by
    rw [← Over.w (stableι hG φ 1).hom.hom]
    infer_instance
  obtain ⟨S,i,hi⟩ := exists_isSplitComponent (stable hG φ 1)
  refine ⟨hq,S,i,hi,hi.1.1.comp hι,?_,?_⟩
  · intro U y hy
    refine ⟨(isCentral_iff_range_le_center _).mp (hc hi.1) U hy, ?_⟩
    have h := stable_le_full hG φ 1
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id] at h
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp hy
    apply h U
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ i.hom.hom, Category.assoc _ _ _⟩
  · intro B b hb hz
    obtain ⟨a,ha,he⟩ := hb.factorInClosedSubgroup hι (hz.trans (twistedCenter_le_stable hG φ 1))
    have hca : IsCentral a := by
      apply IsCentral.of_comp (j := stableι hG φ 1) inferInstance
      rw [he]
      exact (isCentral_iff_range_le_center _).mpr (hz.trans (twistedCenter_le_center φ))
    obtain ⟨g,hg⟩ := hi.exists_factor ha.1 hca
    have hgb : g ≫ i ≫ stableι hG φ 1 = b := by rw [← Category.assoc, hg, he]
    intro U y hy
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp hy
    refine SubgroupFunctor.mem_range.mpr ⟨z ≫ g.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hgb]

end OriginElliptic

open OriginElliptic in
/-- The unit in any adjoint chart at a linked endoscopic point is elliptic. -/
theorem endoscopicOriginElliptic : EndoscopicOriginEllipticStatement.{u} := by
  intro F _ _ L G _ θ D A p U h φ hp
  obtain ⟨_,_,e,_,hs⟩ := h
  apply elliptic_of_central A.M.reductive φ
  · obtain ⟨x,hx,_⟩ := hs
    apply qs A.M.reductive hp (U.A.H.maximal.comp_iso e) (b := U.c) (x := x)
    rw [onPoints_comp]
    exact hx
  · intro S i hi
    exact central_split A U.A e U.c hs hp hi

end Langlands.Stabilization.TwistedElliptic
