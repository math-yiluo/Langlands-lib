import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.EnlargementInnerProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentralDescent
import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementReductionProof
import Langlands.Stabilization.TwistedElliptic.TorusResolutionProof
import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints
import Langlands.Stabilization.TwistedElliptic.RationalCosetChart
import Langlands.GroupScheme.Reductive.CommutingMultiplicationKernelProjection
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.RelativeSelfNormalizerProof

/-! # Rational frames of a special enlargement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Adelic GaloisH1 Enlargement InnerFormTransport

universe u

namespace FrameConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}

private theorem range_le [IsAffineHom H.X.hom] [Smooth I.X.hom]
    (i : I ⟶ H) (j : J ⟶ H) (hj : IsClosedSubgroup j)
    (h : ∀ g : Geom I, onPoints i g ∈ (onPoints j).range) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  apply range_le_of_algebraicClosurePoints i j hj
  intro z
  obtain ⟨z', hz'⟩ := EllipticTransport.exists_pt z
  obtain ⟨w, hw⟩ := h z'
  obtain ⟨w', hw'⟩ := EllipticTransport.exists_pt' w
  refine SubgroupFunctor.mem_range.mpr ⟨w', ?_⟩
  apply Over.OverMorphism.ext
  have hw2 := congrArg CommaMorphism.left hw
  simp only [onPoints, affinePointsTarget_apply, Over.comp_left] at hw2
  simp only [Over.comp_left, hw', hw2, hz']

/-- A connected reductive source mapping onto all geometric points gives an fppf map. -/
private theorem fppf (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (hf : Function.Surjective (onPoints f)) :
    Flat f.hom.hom.left ∧ Surjective f.hom.hom.left ∧
      LocallyOfFinitePresentation f.hom.hom.left := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have := hH.smooth
  have := hH.isAffineHom
  obtain ⟨D, i, π, hi, he, hfl, hs, _, hl, _⟩ := HomImage.exists_image f
  have hle := range_le (𝟙 H) i hi (by
    intro g
    obtain ⟨t, ht⟩ := hf (onPoints (𝟙 H) g)
    exact ⟨onPoints π t, by rw [← EllipticTransport.onPoints_comp, he, ht]⟩)
  have hmem : 𝟙 H.X ∈ (SubgroupFunctor.range (𝟙 H)).carrier H.X :=
    SubgroupFunctor.mem_range.mpr ⟨𝟙 H.X, by rw [Grp.id_hom_hom, Category.id_comp]⟩
  obtain ⟨s, hs'⟩ := SubgroupFunctor.mem_range.mp (hle H.X hmem)
  have : Mono i.hom.hom := hi.mono_overHom
  have : IsIso i.hom.hom := ⟨⟨s, (cancel_mono i.hom.hom).mp (by simp [hs']), hs'⟩⟩
  have : IsIso i.hom.hom.left := (Over.forget _).map_isIso i.hom.hom
  rw [← he, Grp.comp_hom_hom, Over.comp_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem factors (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (hZ : IsTorus Z.toGrp)
    (z : Z.toGrp ⟶ H) (j : G ⟶ H) (hs : Surjective (subgroupMultiplication z j).left)
    (hl : LocallyOfFinitePresentation (subgroupMultiplication z j).left) (g : Geom H) :
    ∃ (a : Geom Z.toGrp) (b : Geom G), g = onPoints z a * onPoints j b := by
  have := hG.isAffineHom
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom Z.toGrp.X.hom := hZ.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine Z.toGrp.X.left := isAffine_of_isAffineHom Z.toGrp.X.hom
  have : CompactSpace (Z.toGrp.X ⊗ G.X).left :=
    inferInstanceAs (CompactSpace (pullback Z.toGrp.X.hom G.X.hom : Scheme.{u}))
  obtain ⟨x, hx⟩ := exists_affinePoint_lift (K := AlgebraicClosure F) (subgroupMultiplication z j) g
  refine ⟨x ≫ fst _ _, x ≫ snd _ _, hx.symm.trans ?_⟩
  exact (congrArg (fun v => v ≫ subgroupMultiplication z j)
    (CartesianMonoidalCategory.lift_comp_fst_snd x).symm).trans
      (comp_subgroupMultiplication z j _ _)

local notation "K" => AlgebraicClosure F
local notation "B" => toAlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

variable [NumberField F] {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- Descent of the two factors of the central product into the prescribed inner form. -/
private theorem descend (hG : IsConnectedReductive G) (Y : P.Inner D) :
    ∃ (j : G ⟶ Y.B) (z : P.Z.toGrp ⟶ Y.B),
      (bc).map j ≫ Y.e.hom = D.groupIso.hom ≫ (bc).map P.j ∧
      (bc).map z ≫ Y.e.hom = (bc).map P.z ∧ IsClosedSubgroup j ∧ IsClosedSubgroup z ∧
      SubgroupFunctor.range z ≤ center Y.B := by
  have := hG.smooth
  have := hG.isAffineHom
  have := P.torus.isConnectedReductive_of_fieldSplitting.smooth
  have := P.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := Y.reductive.isAffineHom
  have : Surjective B := (fieldExtension_fpqc F K).1
  have : Flat B := (fieldExtension_fpqc F K).2.1
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine P.Z.toGrp.X.left := isAffine_of_isAffineHom P.Z.toGrp.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨j, hj⟩ := descends_of_geom_equivariant
    (D.groupIso.hom ≫ (bc).map P.j ≫ Y.e.symm.hom) (by
      intro σ x
      simp only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
        ← WeylPoints.geomIso_eq_atGeom, InnerFormCochain.geomIso_symm_apply]
      apply (geomIso Y.e).injective
      rw [MulEquiv.apply_symm_apply, Y.descent, MulEquiv.apply_symm_apply, D.group_descent,
        map_mul, map_mul, map_inv, onPoints_smul])
  obtain ⟨z, hz⟩ := descends_of_geom_equivariant ((bc).map P.z ≫ Y.e.symm.hom) (by
    intro σ x
    rw [InnerComparison.atGeom_comp_iso, InnerComparison.atGeom_comp_iso,
        InnerFormCochain.geomIso_symm_apply, InnerFormCochain.geomIso_symm_apply]
    apply (geomIso Y.e).injective
    rw [MulEquiv.apply_symm_apply, Y.descent, MulEquiv.apply_symm_apply, ← onPoints_smul]
    have hc : IsCentralPoint (onPoints P.z (σ • x)) := P.central _ ⟨_, rfl⟩
    rw [← (Enlargement.commute_of_isCentralPoint hc _).eq, mul_inv_cancel_right])
  refine ⟨j, z, by simp [hj], by simp [hz], ?_, ?_, ?_⟩
  · apply IsClosedSubgroup.of_baseChange_of_isAffine B
    rw [hj]
    exact (IsClosedSubgroup.of_iso D.groupIso).comp ((P.closedJ.baseChange B).comp_iso Y.e.symm)
  · apply IsClosedSubgroup.of_baseChange_of_isAffine B
    rw [hz]
    exact (P.closedZ.baseChange B).comp_iso Y.e.symm
  · apply (isCentral_iff_range_le_center z).mp
    apply IsCentral.of_baseChange B
    rw [hz]
    exact (((isCentral_iff_range_le_center P.z).mpr P.central).baseChange B).comp_iso Y.e.symm

private theorem closed_smooth (hG : IsConnectedReductive G) (i : I ⟶ G)
    (hi : IsClosedSubgroup i) : Smooth I.X.hom := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsClosedImmersion i.hom.hom.left := hi
  apply affineCartierSmooth F I <;> rw [← Over.w i.hom.hom] <;> infer_instance

omit [NumberField F] in
private theorem central_iff (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : Geom G ≃* Geom H) (x : Geom G) : IsCentralPoint x ↔ IsCentralPoint (e x) := by
  constructor
  · intro h
    apply InnerFormCochain.isCentralPoint_of_commute hH
    intro y
    obtain ⟨t, rfl⟩ := e.surjective y
    exact (Enlargement.commute_of_isCentralPoint h t).map e
  · intro h
    apply InnerFormCochain.isCentralPoint_of_commute hG
    intro y
    exact e.injective (by rw [map_mul, map_mul, (Enlargement.commute_of_isCentralPoint h (e y)).eq])

omit [NumberField F] in
private theorem twisted_center (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (g : Geom G) : g ∈ (twistedCenter θ).carrier Ω ↔
      geomIso D.groupIso g ∈ (twistedCenter L.twist).carrier Ω := by
  change IsCentralPoint g ∧ G.affinePointsTarget θ.hom _ g = g ↔
    IsCentralPoint (geomIso D.groupIso g) ∧ L.group.affinePointsTarget L.twist.hom _
      (geomIso D.groupIso g) = geomIso D.groupIso g
  rw [← geomAut_apply, ← geomAut_apply, central_iff hG L.quasiSplit.isConnectedReductive
    (geomIso D.groupIso)]
  apply and_congr_right
  intro hc
  rw [← (geomIso D.groupIso).injective.eq_iff, D.compatible_apply]
  have hh := InnerFormCochain.commute_map (geomAut L.twist)
    (Enlargement.commute_of_isCentralPoint hc) D.origin
  rw [← hh.eq, mul_inv_cancel_right]

/-- Recover the overlap over the ground field from the geometric cartesian square. -/
private theorem overlap (hG : IsConnectedReductive G) (Y : P.Inner D)
    (j : G ⟶ Y.B) (z : P.Z.toGrp ⟶ Y.B) (hz : IsClosedSubgroup z)
    (hj' : ∀ g, geomIso Y.e (onPoints j g) = onPoints P.j (geomIso D.groupIso g))
    (hz' : ∀ t, geomIso Y.e (onPoints z t) = onPoints P.z t) :
    (SubgroupFunctor.range z).comap j = twistedCenter θ := by
  have he (g : Geom G) : onPoints j g ∈ (onPoints z).range ↔
      g ∈ (twistedCenter θ).carrier Ω := by
    rw [twisted_center hG D, ← P.overlap, SubgroupFunctor.mem_comap]
    change _ ↔ onPoints P.j (geomIso D.groupIso g) ∈ (onPoints P.z).range
    rw [← hj']
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (hz' t).symm.trans (congrArg _ ht)⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (geomIso Y.e).injective ((hz' t).trans ht)⟩
  obtain ⟨ZL, zl, _, _, hzl, hzl', _⟩ := exists_twistedCenter_torus hG θ
  have := hG.isAffineHom
  have := closed_smooth hG zl hzl
  have hi := SubgroupPreimage.isClosedSubgroup j z hz
  have := closed_smooth hG _ hi
  rw [← SubgroupPreimage.range_inclusion, ← hzl']
  apply le_antisymm
  · apply range_le _ _ hzl
    intro x
    change _ ∈ (SubgroupFunctor.range zl).carrier Ω
    rw [hzl', ← he]
    change _ ∈ ((SubgroupFunctor.range z).comap j).carrier Ω
    rw [← SubgroupPreimage.range_inclusion]
    exact ⟨x, rfl⟩
  · apply range_le _ _ hi
    intro x
    change _ ∈ (SubgroupFunctor.range (SubgroupPreimage.inclusion j z)).carrier Ω
    rw [SubgroupPreimage.range_inclusion, SubgroupFunctor.mem_comap]
    exact (he _).mpr (by rw [← hzl']; exact ⟨x, rfl⟩)

omit [NumberField F] in
private theorem product_kernel (j : G ⟶ H) (z : I ⟶ H) (hz : IsClosedSubgroup z)
    (hc : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X) (y : U ⟶ I.X),
      Commute (x ≫ j.hom.hom) (y ≫ z.hom.hom)) :
    let f := commutingSubgroupMultiplicationHom j z hc
    IsClosedSubgroup (kernelι f ≫ fst G I) ∧
      SubgroupFunctor.range (kernelι f ≫ fst G I) = (SubgroupFunctor.range z).comap j := by
  intro f
  have hp := commutingMultiplicationKernelRightProjection_isPullback j z hc
  constructor
  · have : IsClosedImmersion z.hom.hom.left := hz
    have : IsIso (ι[H.X]).left := (Over.forget _).map_isIso ι[H.X]
    change IsClosedImmersion ((kernelι f).hom.hom ≫ fst G.X I.X).left
    exact MorphismProperty.of_isPullback (hp.flip.map (Over.forget (Spec (CommRingCat.of F))))
      (show IsClosedImmersion (z.hom.hom ≫ ι[H.X]).left by rw [Over.comp_left]; infer_instance)
  · apply SubgroupFunctor.ext
    intro U
    apply Subgroup.ext
    intro g
    rw [SubgroupFunctor.mem_comap]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp h
      let w := x ≫ (commutingMultiplicationKernelRightProjection j z hc).hom.hom
      refine SubgroupFunctor.mem_range.mpr ⟨w⁻¹, ?_⟩
      rw [GrpObj.inv_comp]
      change (w ≫ z.hom.hom)⁻¹ = (x ≫ ((kernelι f).hom.hom ≫ fst G.X I.X)) ≫ j.hom.hom
      unfold f at x ⊢
      conv_rhs => rw [Category.assoc, hp.w]
      simp only [w, Hom.inv_def, Category.assoc]
    · intro h
      obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp h
      have h' : g ≫ j.hom.hom = w⁻¹ ≫ z.hom.hom ≫ ι[H.X] := by
        rw [← Category.assoc, GrpObj.inv_comp, hw, ← Hom.inv_def, inv_inv]
      exact SubgroupFunctor.mem_range.mpr ⟨hp.lift g w⁻¹ h', hp.lift_fst _ _ _⟩

variable {hG : IsConnectedReductive G} {p : rationalPoints G}
  {T : TorusResolution (stableι hG θ p)} {O : AdelicPair T}

/-- Keep the ambient quotient and both embeddings in the generation construction. -/
private theorem fromQuotient (T : TorusResolution (stableι hG θ p))
    (X : CentralTorusQuotient hG θ) (e : overClosure X.H ≅ overClosure P.H)
    (hd : ∀ (σ : Gal F) (g : Geom X.H), let u := onPoints P.j (D.u σ)
      geomIso e (σ • g) = u * (σ • geomIso e g) * u⁻¹)
    (hj : (bc).map X.j ≫ e.hom = D.groupIso.hom ≫ (bc).map P.j)
    (hz0 : ∀ t, geomIso e (onPoints X.z t) ∈ (onPoints P.z).range) :
    ∃ (O : AdelicPair T) (W : RationalFrame P D O),
      (bc).map O.j ≫ W.e.hom = D.groupIso.hom ≫ (bc).map P.j ∧
      ∀ t, geomIso W.e (onPoints O.z t) ∈ (onPoints P.z).range := by
  let I := stable hG θ p
  let i := stableι hG θ p
  have hi := T.closed
  have hI := T.coverI.isConnectedReductive
  have hover := (center_inf_stable hG θ p).symm
  have hgen (N : GroupScheme (Spec (CommRingCat.of F))) (c : N ⟶ G)
      (hc : IsClosedSubgroup c)
      (hg : SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range c)
      (hZ : twistedCenter θ ≤ SubgroupFunctor.range c) :
      SubgroupFunctor.range i ≤ SubgroupFunctor.range c :=
    range_stableι_le hG θ p c hc hZ ((range_identityComponent_full_le hG θ p).trans hg)
  have hZL : twistedCenter θ ≤ SubgroupFunctor.range i :=
    fun U _ hx => (hover.le U hx).2
  obtain ⟨S₀, s₁, f₀, hs₁, hf₀⟩ := exists_maximalTorus_identityComponent_le T
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono (identityComponentι I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι I).mono_overHom
  have : Mono (identityComponentι I ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range i := by
    rw [X.rangeι]
    exact hZL
  have ha : SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have gen : SubgroupFunctor.range i ≤
      (SubgroupFunctor.range (X.subImageι (identityComponentι I ≫ i) hI)).comap X.j := by
    have hc := SubgroupPreimage.isClosedSubgroup X.j
      (X.subImageι (identityComponentι I ≫ i) hI)
      (X.subImageι_closed (identityComponentι I ≫ i) hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine hgen _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
  have hwker : SubgroupFunctor.range (kernelι T.v) = (SubgroupFunctor.range i).comap T.t :=
    T.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq i _ T.t T.centralizes)
  have hk := X.kernel_torusImageπ_comp T.t T.maxT.1 i T.v hwker hz
  have : Surjective T.v.hom.hom.left := T.quotient.2.1
  have hfl := X.torusV_flat_lfp T.t T.maxT.1 T.v hk T.torusV
  exact ⟨{
    H := X.H
    reductive := X.reductive
    Z := X.Z
    torus := X.torus
    j := X.j
    z := X.z
    closedJ := X.closedJ
    closedZ := X.closedZ
    central := X.central
    overlap := X.overlap.trans hover
    flat := inferInstance
    surjective := inferInstance
    presentation := inferInstance
    A := X.subImage (identityComponentι I ≫ i) hI
    connected := X.subImage_reductive (identityComponentι I ≫ i) hI
    a := X.subImageι (identityComponentι I ≫ i) hI
    closedA := X.subImageι_closed (identityComponentι I ≫ i) hI
    contains := X.range_z_le _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    restrict := X.comap_j_eq _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI) i ha hz gen
    T := X.torusImage T.t T.maxT.1
    t := X.torusImageι T.t T.maxT.1
    maxT := X.torusImage_isMaximalTorus T.t T.maxT.1 T.maxT
    incl := X.torusIncl T.t T.maxT.1
    incl_spec := X.torusIncl_spec T.t T.maxT.1
    restrictT := X.torusImage_comap_j T.t T.maxT.1 T.maxT
    S := X.sImage T.t T.maxT.1 hs₁.1 f₀
    s := X.sImageι T.t T.maxT.1 hs₁.1 f₀
    torusS := X.sImage_isTorus T.t T.maxT.1 hs₁.1 f₀
    closedS := X.sImageι_closed T.t T.maxT.1 hs₁.1 f₀
    intersection := X.range_sImageι T.t T.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁
    v := X.torusV T.t T.maxT.1 T.v hk
    quotient := ⟨hfl.1, X.torusV_surjective T.t T.maxT.1 T.v hk, hfl.2,
      X.range_kernel_torusV T.t T.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁ i T.v hk hwker ha hz gen⟩
    v_spec := X.torusIncl_torusV T.t T.maxT.1 T.v hk }, ⟨e, hd⟩, hj, hz0⟩

/-- The inner model, presented as a central quotient using the descended factors. -/
private theorem ambient (T : TorusResolution (stableι hG θ p)) (Y : P.Inner D) :
    ∃ (O : AdelicPair T) (W : RationalFrame P D O),
      (bc).map O.j ≫ W.e.hom = D.groupIso.hom ≫ (bc).map P.j ∧
      ∀ t, geomIso W.e (onPoints O.z t) ∈ (onPoints P.z).range := by
  obtain ⟨j, z, hj, hz, cj, cz, central⟩ := descend hG Y
  have hj' (g : Geom G) : geomIso Y.e (onPoints j g) = onPoints P.j (geomIso D.groupIso g) :=
    (InnerComparison.square hj.symm g).symm
  have hz' (a : Geom P.Z.toGrp) : geomIso Y.e (onPoints z a) = onPoints P.z a := by
    rw [← InnerComparison.atGeom_comp_iso, hz, ← WeylPoints.onPoints_eq_atGeom]
  have hc : ∀ (U : Over (Spec (CommRingCat.of F))) (g : U ⟶ G.X) (a : U ⟶ P.Z.X),
      Commute (g ≫ j.hom.hom) (a ≫ z.hom.hom) :=
    fun U g a => (commute_of_mem_center (central U ⟨a, rfl⟩) (g ≫ j.hom.hom)).symm
  let f := commutingSubgroupMultiplicationHom j z hc
  have hf := fppf ((directProductReductive F G P.Z.toGrp).2.1 hG
    P.torus.isConnectedReductive_of_fieldSplitting) Y.reductive f (by
      intro g
      obtain ⟨a, b, hg⟩ := factors L.quasiSplit.isConnectedReductive P.reductive P.torus P.z P.j
        P.surjective P.presentation (geomIso Y.e g)
      let t := (geomIso D.groupIso).symm b
      refine ⟨lift t a, ?_⟩
      change lift t a ≫ subgroupMultiplication j z = g
      rw [comp_subgroupMultiplication, (hc Ω t a).eq]
      change onPoints z a * onPoints j t = g
      apply (geomIso Y.e).injective
      rw [map_mul, hz', hj', hg, show geomIso D.groupIso t = b from MulEquiv.apply_symm_apply _ _])
  have hk := product_kernel j z cz hc
  let X : CentralTorusQuotient hG θ := {
    ZL := GroupScheme.kernel f
    zl := kernelι f ≫ fst G P.Z.toGrp
    closedι := hk.1
    rangeι := hk.2.trans (overlap hG Y j z cz hj' hz')
    Z := P.Z
    torus := P.torus
    e := kernelι f ≫ snd G P.Z.toGrp
    closedE := commutingMultiplicationKernelRightProjection_isClosedSubgroup j z hc cj
    H := Y.B
    q := f
    smoothH := Y.reductive.smooth
    affineH := Y.reductive.isAffineHom
    quotient := by
      refine ⟨hf.1, hf.2.1, hf.2.2, ?_⟩
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp }
  have hXj : X.j = j := by
    apply Grp.hom_ext
    change (prodInl G P.Z.toGrp).hom.hom ≫ subgroupMultiplication j z = j.hom.hom
    simp only [subgroupMultiplication, MonObj.comp_mul,
      ZExtensionPushout.prodInl_hom_fst_assoc, ZExtensionPushout.prodInl_hom_snd_assoc,
      MonObj.one_comp, mul_one]
  have hXz : X.z = z := by
    apply Grp.hom_ext
    change (prodInr G P.Z.toGrp).hom.hom ≫ subgroupMultiplication j z = z.hom.hom
    simp only [subgroupMultiplication, MonObj.comp_mul,
      ZExtensionPushout.prodInr_hom_fst_assoc, ZExtensionPushout.prodInr_hom_snd_assoc,
      MonObj.one_comp, one_mul]
  refine fromQuotient (P := P) (D := D) T X Y.e Y.descent ?_ ?_
  · rw [hXj]
    exact hj
  · rw [hXz]
    exact fun t => ⟨t, (hz' t).symm⟩

private def transported (W : RationalFrame P D O) (w : Geom L.group) :
    overClosure O.H ≅ overClosure P.H :=
  W.e ≪≫ (overClosure P.H).innerIso ((geomEquiv P.H).symm (onPoints P.j w))

private theorem transported_apply (W : RationalFrame P D O) (w : Geom L.group) (x : Geom O.H) :
    geomIso (transported W w) x = onPoints P.j w * geomIso W.e x * (onPoints P.j w)⁻¹ := by
  rw [transported, geomIso_trans, geomIso_innerIso]

private theorem restrict_mem (P : Enlargement M R) (b : Geom L.group) :
    onPoints P.j b ∈ (onPoints P.i).range ↔ b ∈ L.I q := by
  rw [← M.range_onPoints]
  change _ ↔ b ∈ (SubgroupFunctor.range M.i).carrier Ω
  rw [← P.restrict, SubgroupFunctor.mem_comap]
  rfl

private theorem stabilizer_points (W : RationalFrame P D O) {w : Geom L.group}
    (hw : D.translate w (geometricPoint p) = q)
    (hj : (bc).map O.j ≫ W.e.hom = D.groupIso.hom ≫ (bc).map P.j)
    (hz : ∀ t, geomIso W.e (onPoints O.z t) ∈ (onPoints P.z).range) (g : Geom O.H) :
    g ∈ (onPoints O.a).range ↔ geomIso (transported W w) g ∈ (onPoints P.i).range := by
  obtain ⟨a, b, rfl⟩ := factors hG O.reductive O.torus O.z O.j O.surjective O.presentation g
  have ha : onPoints O.z a ∈ (onPoints O.a).range := O.contains Ω ⟨a, rfl⟩
  have ha' : geomIso W.e (onPoints O.z a) ∈ (onPoints P.i).range := P.contains Ω (hz a)
  have hc : Commute (onPoints P.j w) (geomIso W.e (onPoints O.z a)) :=
    (commute_of_mem_center (P.central Ω (hz a)) _).symm
  have hb : onPoints O.j b ∈ (onPoints O.a).range ↔ b ∈ geomStable hG θ p := by
    change _ ↔ b ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier Ω
    rw [← O.restrict, SubgroupFunctor.mem_comap]
    rfl
  have he : geomIso (transported W w) (onPoints O.z a * onPoints O.j b) =
      geomIso W.e (onPoints O.z a) * onPoints P.j (geomIso (SpecialPrenormInner.transport D w) b) := by
    rw [transported_apply, map_mul, ← InnerComparison.square hj.symm, ← mul_assoc, hc.eq,
      SpecialPrenormInner.geomIso_transport]
    simp only [map_mul, map_inv, mul_assoc]
  rw [he, mul_mem_cancel_left ha, mul_mem_cancel_left ha', hb, restrict_mem]
  exact SpecialPrenormInner.mem_geomStable_iff_mem_I hG p D hw b

open TorusResolution in
omit [NumberField F] in
private theorem mem_atGeom_range (a : overClosure I ⟶ overClosure H)
    (x : rationalPoints (overClosure H)) :
    x ∈ (SubgroupFunctor.range a).carrier (Over.mk (𝟙 _)) ↔
      ∃ y : Geom I, atGeom a y = geomEquiv H x := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨geomEquiv I t, ?_⟩
    rw [atGeom, MulEquiv.symm_apply_apply, rationalPoints.map_apply]
  · rintro ⟨y, hy⟩
    refine ⟨(geomEquiv I).symm y, (geomEquiv H).injective ?_⟩
    exact hy

private theorem stabilizer_range (W : RationalFrame P D O) {w : Geom L.group}
    (h : ∀ g : Geom O.H, g ∈ (onPoints O.a).range ↔
      geomIso (transported W w) g ∈ (onPoints P.i).range) :
    SubgroupFunctor.range ((bc).map O.a ≫ (transported W w).hom) =
      SubgroupFunctor.range ((bc).map P.i) := by
  have := O.connected.smooth
  have := P.connected.smooth
  have := SpecialPrenormInner.smooth_baseChange B O.A
  have := SpecialPrenormInner.smooth_baseChange B P.I
  have : IsReduced (overClosure O.A).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (overClosure O.A).X.hom
  have : IsReduced (overClosure P.I).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (overClosure P.I).X.hom
  have he (x : rationalPoints (overClosure P.H)) :
      x ∈ (SubgroupFunctor.range ((bc).map O.a ≫ (transported W w).hom)).carrier (Over.mk (𝟙 _)) ↔
      x ∈ (SubgroupFunctor.range ((bc).map P.i)).carrier (Over.mk (𝟙 _)) := by
    rw [mem_atGeom_range, mem_atGeom_range]
    simp only [InnerComparison.atGeom_comp_iso, ← WeylPoints.onPoints_eq_atGeom]
    obtain ⟨g, hg⟩ := (geomIso (transported W w)).surjective (geomEquiv P.H x)
    rw [← hg]
    simp only [(geomIso (transported W w)).injective.eq_iff]
    exact h g
  apply le_antisymm
  · apply SubgroupFunctor.range_le_of_algClosed_points (P.closedI.baseChange B)
    intro x hx
    exact (he x).mp hx
  · apply SubgroupFunctor.range_le_of_algClosed_points
      ((O.closedA.baseChange B).comp_iso (transported W w))
    intro x hx
    exact (he x).mpr hx

/-- Central factors do not affect agreement of conjugations on the stabilizer. -/
private theorem conjugations (P : Enlargement M R) {b k : Geom L.group}
    (he : ∀ t ∈ L.I q, b * t * b⁻¹ = k * t * k⁻¹)
    {g : Geom P.H} (hg : g ∈ (onPoints P.i).range) :
    onPoints P.j b * g * (onPoints P.j b)⁻¹ = onPoints P.j k * g * (onPoints P.j k)⁻¹ := by
  obtain ⟨a, t, rfl⟩ := factors L.quasiSplit.isConnectedReductive P.reductive P.torus P.z P.j
    P.surjective P.presentation g
  have ha : onPoints P.z a ∈ (onPoints P.i).range := P.contains Ω ⟨a, rfl⟩
  have ht := (restrict_mem P t).mp ((mul_mem_cancel_left ha).mp hg)
  have hc (x : Geom L.group) : Commute (onPoints P.j x) (onPoints P.z a) :=
    (commute_of_mem_center (P.central Ω ⟨a, rfl⟩) _).symm
  have eq (x : Geom L.group) : onPoints P.j x * (onPoints P.z a * onPoints P.j t) *
      (onPoints P.j x)⁻¹ = onPoints P.z a * onPoints P.j (x * t * x⁻¹) := by
    rw [← mul_assoc, (hc x).eq]
    simp only [map_mul, map_inv, mul_assoc]
  rw [eq b, eq k, he t ht]

private theorem discrepancy (W : RationalFrame P D O) (w : Geom L.group)
    (σ : Gal F) (x : Geom O.H) :
    geomIso (transported W w) (σ • x) = onPoints P.j (D.translatedCochain w σ) *
      (σ • geomIso (transported W w) x) * (onPoints P.j (D.translatedCochain w σ))⁻¹ := by
  rw [transported_apply, transported_apply, W.descent, TwistedInnerForm.translatedCochain,
    map_mul, map_mul, map_inv, onPoints_smul, smul_mul', smul_mul', smul_inv']
  group

private theorem subgroup_inner (W : RationalFrame P D O) {w : Geom L.group}
    (hA : ∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a)
    {f : overClosure O.A ≅ overClosure P.I}
    (hf : f.hom ≫ (bc).map P.i = (bc).map O.a ≫ (transported W w).hom) (σ : Gal F) :
    ∃ k : Geom P.I, ∀ g : Geom O.A, geomIso f (σ • g) = k * (σ • geomIso f g) * k⁻¹ := by
  obtain ⟨A, rfl, hs, ha⟩ := hA
  obtain ⟨c, hc, he⟩ := hs.2 σ
  obtain ⟨k, hk⟩ := (restrict_mem P c).mpr hc
  refine ⟨k, fun g => ?_⟩
  have : Mono P.i.hom.hom := P.closedI.mono_overHom
  apply StableIndexCount.onPoints_injective P.i
  rw [InnerComparison.square hf, onPoints_smul, discrepancy, ha,
    map_mul, map_mul, map_inv, hk, onPoints_smul, InnerComparison.square hf]
  apply conjugations P he
  exact ⟨σ • geomIso f g, by rw [onPoints_smul, InnerComparison.square hf]⟩

open Global CosetChart

variable {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
local notation "testIso" => Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)

private def localMap (W : RationalFrame P D O) (y : (Over.map B).obj U ⟶ O.H.X) :
    (Over.map B).obj U ⟶ P.H.X :=
  baseChangePointsEquiv B P.H U
    ((baseChangePointsEquiv B O.H U).symm y ≫ W.e.hom.hom.hom)

private theorem localMap_div (W : RationalFrame P D O) (y z : (Over.map B).obj U ⟶ O.H.X) :
    localMap W (y * z⁻¹) = localMap W y * (localMap W z)⁻¹ := by
  unfold localMap
  rw [map_mul, map_inv, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv]

private theorem localMap_j (W : RationalFrame P D O)
    (hj : (bc).map O.j ≫ W.e.hom = D.groupIso.hom ≫ (bc).map P.j)
    (y : (Over.map B).obj U ⟶ G.X) :
    localMap W (y ≫ O.j.hom.hom) = psi D y ≫ P.j.hom.hom := by
  let t := (baseChangePointsEquiv B G U).symm y
  have ht : (baseChangePointsEquiv B O.H U).symm (y ≫ O.j.hom.hom) =
      t ≫ ((bc).map O.j).hom.hom := by
    apply (baseChangePointsEquiv B O.H U).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_comp]
    simp only [t, MulEquiv.apply_symm_apply]
  have hh : ((bc).map O.j).hom.hom ≫ W.e.hom.hom.hom =
      D.groupIso.hom.hom.hom ≫ ((bc).map P.j).hom.hom := congrArg (fun a => a.hom.hom) hj
  rw [localMap, ht, Category.assoc, hh, ← Category.assoc, baseChangePointsEquiv_comp]
  rfl

private theorem localMap_wide (W : RationalFrame P D O) (u : U ⟶ wideTest F)
    (x : WidePoints O.H) : localMap W (forgetTest u ≫ x) = forgetTest u ≫ W.model.wide x := by
  have h : (baseChangePointsEquiv B O.H U).symm ((Over.map B).map u ≫ (testIso).hom ≫ x) =
      u ≫ (baseChangePointsEquiv B O.H (wideTest F)).symm ((testIso).hom ≫ x) := by
    apply (baseChangePointsEquiv B O.H U).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  rw [forgetTest, Category.assoc, Category.assoc, localMap, h, Category.assoc,
    baseChangePointsEquiv_naturality]
  change _ = (Over.map B).map u ≫ (testIso).hom ≫ (testIso).inv ≫
    localMap W ((testIso).hom ≫ x)
  rw [Iso.hom_inv_id_assoc]
  rfl

/-- Membership in the enlarged subgroup on arbitrary geometric adelic test schemes. -/
private theorem local_mem (W : RationalFrame P D O) {w : Geom L.group}
    (hr : SubgroupFunctor.range ((bc).map O.a ≫ (transported W w).hom) =
      SubgroupFunctor.range ((bc).map P.i)) (u : U ⟶ wideTest F)
    (y : (Over.map B).obj U ⟶ O.H.X) :
    y ∈ (SubgroupFunctor.range O.a).carrier _ ↔
      (forgetTest u ≫ P.constantPoint w) * localMap W y * (forgetTest u ≫ P.constantPoint w)⁻¹ ∈
        (SubgroupFunctor.range P.i).carrier _ := by
  let t := (baseChangePointsEquiv B O.H U).symm y
  have h := SubgroupFunctor.mem_range_comp_iso_iff ((bc).map O.a) (transported W w) t
  rw [hr, SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.mem_baseChange, SubgroupFunctor.mem_baseChange] at h
  have hd : P.constantPoint w = diagonal P.H (onPoints P.j w) := Category.assoc _ w P.j.hom.hom
  simp only [transported, Iso.trans_hom, Grp.comp_hom_hom] at h
  rw [← Category.assoc t, comp_innerIso_hom, map_mul, map_mul, map_inv, chart_constant u, ← hd] at h
  simp only [t, MulEquiv.apply_symm_apply] at h
  exact h.symm

private theorem wide_mem (W : RationalFrame P D O) {w : Geom L.group}
    (hr : SubgroupFunctor.range ((bc).map O.a ≫ (transported W w).hom) =
      SubgroupFunctor.range ((bc).map P.i)) (g : WidePoints O.H) :
    g ∈ (wideMap O.a).range ↔
      P.constantPoint w * W.model.wide g * (P.constantPoint w)⁻¹ ∈ (wideMap P.i).range := by
  let u := 𝟙 (wideTest F)
  have h := local_mem W hr u (forgetTest u ≫ g)
  rw [localMap_wide, ← GrpObj.comp_inv, ← MonObj.comp_mul, ← MonObj.comp_mul] at h
  have hu : forgetTest u = (testIso).hom := by
    rw [forgetTest, show u = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hu] at h
  change g ∈ (SubgroupFunctor.range O.a).carrier (geomAdelicSpec F) ↔
    _ ∈ (SubgroupFunctor.range P.i).carrier (geomAdelicSpec F)
  constructor
  · intro hg
    have hx := (SubgroupFunctor.range P.i).comp_mem (testIso).inv
      (h.mp ((SubgroupFunctor.range O.a).comp_mem (testIso).hom hg))
    rwa [Iso.inv_hom_id_assoc] at hx
  · intro hg
    have hx := (SubgroupFunctor.range O.a).comp_mem (testIso).inv
      (h.mpr ((SubgroupFunctor.range P.i).comp_mem (testIso).hom hg))
    rwa [Iso.inv_hom_id_assoc] at hx

private theorem adelic_stabilizer (W : RationalFrame P D O) {w : Geom L.group}
    (h : ∀ g : WidePoints O.H, g ∈ (wideMap O.a).range ↔
      P.constantPoint w * W.model.wide g * (P.constantPoint w)⁻¹ ∈ (wideMap P.i).range) :
    W.model.stabilizer (P.constantPoint w) = adelicImage O.a := by
  have := O.connected.isAffineHom
  have := O.reductive.isAffineHom
  have : IsAffine O.A.X.left := isAffine_of_isAffineHom O.A.X.hom
  have : IsAffine O.H.X.left := isAffine_of_isAffineHom O.H.X.hom
  apply Subgroup.ext
  intro g
  rw [Inner.mem_stabilizer, ← h]
  constructor
  · intro hg
    obtain ⟨t, ht, he⟩ := GeometricTransport.exists_adelicImage O.a O.closedA hg
      (fun σ => action_extend O.H σ g)
    rwa [← GeometricTransport.extend_inj O.H he]
  · rintro ⟨t, rfl⟩
    exact ⟨extend O.A t, (GeometricTransport.extend_map O.a t).symm⟩

private theorem sections (W : RationalFrame P D O) {w : Geom L.group}
    (hj : (bc).map O.j ≫ W.e.hom = D.groupIso.hom ≫ (bc).map P.j)
    (hr : SubgroupFunctor.range ((bc).map O.a ≫ (transported W w).hom) =
      SubgroupFunctor.range ((bc).map P.i)) (x : O.Rep) (g : AdelicGroupPoints F O.H)
    (c : AdelicCoset (stableι hG θ p)) (hc : O.Presents c (x.val * extend O.H g)) :
    P.Corresponds D w c (W.model.acts (W.lift w x) g) := by
  intro V u y
  have h := (hc _ (forgetTest u) y).trans (local_mem W hr u _)
  rw [localMap_div, localMap_j W hj, localMap_wide, map_mul] at h
  have he : W.model.acts (W.lift w x) g =
      P.constantPoint w * (W.model.wide x.val * W.model.wide (extend O.H g)) := mul_assoc _ _ _
  rw [he]
  dsimp only
  simpa only [forgetTest, MonObj.comp_mul, mul_inv_rev, mul_assoc] using h

end FrameConstruction

open FrameConstruction in
/-- Construct the ordinary enlargement in the specified inner coordinates and identify
its stabilizer and its coset sections. -/
theorem specialRationalFrame : SpecialRationalFrameStatement.{u} := by
  intro F _ _ G hG θ L D q M R P _ p w hqs hw hA
  obtain ⟨T, _⟩ := (torusResolution hG θ p hqs).1
  obtain ⟨Y⟩ := enlargementInner D P
  obtain ⟨O, W, hj, hz⟩ := ambient T Y
  have hr := stabilizer_range W (w := w) (stabilizer_points W hw hj hz)
  have hi := (O.closedA.baseChange (toAlgebraicClosure F)).comp_iso (transported W w)
  have hi' := P.closedI.baseChange (toAlgebraicClosure F)
  let f := hi.sourceIsoOfRangeEq hi' hr
  have hf := hi.sourceIsoOfRangeEq_hom_comp hi' hr
  have hwide := wide_mem W hr
  refine ⟨T, O, W, ⟨adelic_stabilizer W hwide, f, ?_, subgroup_inner W hA hf⟩, hwide,
    sections W hj hr⟩
  intro g
  exact (InnerComparison.square hf g).trans (transported_apply W w _)

end Langlands.Stabilization.TwistedElliptic
