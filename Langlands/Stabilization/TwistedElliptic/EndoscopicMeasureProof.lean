import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure
import Langlands.GroupScheme.TwistedFixedLift
import Langlands.Stabilization.TwistedElliptic.MarkedRangeProof
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.CentralCocharacterDescent
import Langlands.GroupScheme.Rational.FiniteFieldMaximalTorusTransporterReduction
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Algebra.Category.Grp.Injective

/-! # The split conorm isomorphism of Labesse V.4 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

set_option autoImplicit false

variable {F : Type u} [Field F] [NumberField F]

theorem extend_injective (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    Function.Injective (extend G) :=
  TwistedFixed.affineMap_injective (H := G) _
    (Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective)

variable {L : QuasiSplitChart F} {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

theorem EllipticEndoscopy.IsSplitConorm.unique {A : EllipticEndoscopy L}
    {D : TwistedInnerForm θ L} {n n' : positiveTwistedCentre θ ≃ₜ* positiveCentre A.M.group}
    (h : A.IsSplitConorm D n) (h' : A.IsSplitConorm D n') : n = n' := by
  have := A.M.reductive.isAffineHom
  have := A.E.torus.R.maxT.2.1.mono_overHom
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨t, ht, hn⟩ := h z
  obtain ⟨t', ht', hn'⟩ := h' z
  have e : t = t' := InnerAbCore.wideMap_injective _ (ht.trans ht'.symm)
  subst e
  exact Subtype.ext (extend_injective _ (hn.symm.trans hn'))

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport a central torus map through the inner twist and lift it to the marked torus. -/
theorem exists_central_marked_lift (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (hG : IsConnectedReductive G) {S : GroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus S) (a : S ⟶ G) (ha : IsCentral a) :
    ∃ c : S ⟶ A.E.torus.R.T.toGrp, IsCentral (c ≫ A.E.torus.R.t) ∧
      (bc).map (c ≫ A.E.torus.R.t) = (bc).map a ≫ D.groupIso.hom := by
  have h := (ha.baseChange (toAlgebraicClosure F)).comp_iso D.groupIso
  have hL := L.quasiSplit.isConnectedReductive
  let _ := hL.isAffineHom
  let _ := hL.smooth
  let _ := hS.isAffineHom
  obtain ⟨g,hg⟩ := Descent.GaloisHom.exists_hom (k := F) (L := AlgebraicClosure F)
    ((bc).map a ≫ D.groupIso.hom) (by
      intro σ
      apply (descentConjugate_eq_iff _ _ _ _).mp
      rw [descentConjugate_comp, descentConjugate_baseChange,
        show descentConjugate _ _ _ D.groupIso.hom = _ from
          MarkedCharacters.conjugate_groupIso D hG σ, ← Category.assoc]
      exact h.comp_innerIso_hom _)
  have hc : IsCentral g := by
    apply IsCentral.of_faithful_baseChange (toAlgebraicClosure F)
    rw [hg]
    exact h
  obtain ⟨c, rfl⟩ := IsCentral.exists_factor_of_isMaximalTorus hS.isTorus hc A.E.torus.R.maxT
  exact ⟨c, hc, hg⟩

namespace SplitConorm

open Global.AdelicGroupPoints Global.PositiveRealTorus MarkedCharacters
open scoped NumberField NumberField.AdeleRing

variable (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (a : S.toGrp ⟶ G)
  (c : S.toGrp ⟶ A.E.torus.R.T.toGrp)

abbrev conormMap : A.E.torus.R.T.toGrp ⟶ A.M.group := A.E.torus.norm ≫ A.H.i

local notation "q" => conormMap A

theorem central_norm (hS : IsSplitTorus S.toGrp) (hc : IsCentral (c ≫ A.E.torus.R.t)) :
    IsCentral (c ≫ q) := by
  let _ := hS.smooth
  let _ := hS.isAffineHom
  let _ := A.M.reductive.smooth
  let _ := A.M.reductive.isAffineHom
  apply EllipticTransport.isCentral_of_geom
  intro s y
  have ht : IsCentralPoint (A.E.torus.incl (GaloisH1.onPoints c s)) := by
    change (s ≫ c.hom.hom) ≫ A.E.torus.R.t.hom.hom ∈ _
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact hc _ s
  have hn := commute_of_mem_center (A.H.central _ ht) y
  change Commute (s ≫ (c ≫ q).hom.hom) y
  unfold conormMap
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  exact hn

theorem positive_of_central {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (hS : IsSplitTorus S.toGrp) (f : S.toGrp ⟶ H)
    (hf : IsCentral f) :
    imageSubgroup F S H f ≤ positiveCentre H := by
  let _ := hH.isAffineHom
  let _ := hH.smooth
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨B, b, hb⟩ := exists_isSplitComponent H
  obtain ⟨d, hd⟩ := hb.exists_comp_eq_of_isCentral (finiteType_coordinateAlgebra H) f hS hf
  rw [positiveCentre_eq_imageSubgroup hb]
  exact imageSubgroup_le_of_factor F H (Additive.ofMul d) hd

private abbrev geometricAdelic (H : GroupScheme (Spec (CommRingCat.of F))) :=
  Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)

private theorem map_geometricAdelic {H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : WidePoints G) :
    (geometricAdelic H).symm (wideMap f x) =
      (geometricAdelic G).symm x ≫ ((bc).map f).hom.hom := by
  apply (geometricAdelic H).injective
  rw [MulEquiv.apply_symm_apply]
  unfold geometricAdelic
  erw [Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]
  rfl

private theorem map_extend {H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : AdelicGroupPoints F G) :
    wideMap f (extend G x) = extend H (AdelicGroupPoints.map F G H f x) := by
  change wideMap f (extend G x) = extend H (G.affinePointsTarget f (CommAlgCat.of F 𝔸[F]) x)
  simp only [extend, wideMap, Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

set_option maxHeartbeats 600000 in
theorem graph (hc : (bc).map (c ≫ A.E.torus.R.t) = (bc).map a ≫ D.groupIso.hom)
    (s : AdelicGroupPoints F S.toGrp) :
    ∃ t : WidePoints A.E.torus.R.T.toGrp,
      wideMap A.E.torus.R.t t = D.linearPart (AdelicGroupPoints.map F _ _ a s) ∧
      wideMap q t = extend A.M.group (AdelicGroupPoints.map F _ _ (c ≫ q) s) := by
  refine ⟨wideMap c (extend _ s), ?_, ?_⟩
  · rw [← wideMap_comp, TwistedInnerForm.linearPart, D.phiAdelic_eq,
      mul_inv_cancel_right, ← map_extend, D.psiAdelic_apply]
    apply (geometricAdelic L.group).symm.injective
    rw [map_geometricAdelic, hc, Grp.comp_hom_hom]
    erw [MulEquiv.symm_apply_apply]
    rw [← Category.assoc]
    exact congrArg (fun x => x ≫ D.groupIso.hom.hom.hom)
      (map_geometricAdelic a (extend _ s)).symm
  · rw [← wideMap_comp, map_extend]

theorem log_eq (hc : (bc).map (c ≫ A.E.torus.R.t) = (bc).map a ≫ D.groupIso.hom)
    (χ : rationalCharacters A.M.group) (ψ : Fixed θ) (he : endoscopic A χ = ambient A D ψ)
    (s : AdelicGroupPoints F S.toGrp) :
    characterLog F A.M.group (AdelicGroupPoints.map F _ _ (c ≫ q) s) χ =
      characterLog F G (AdelicGroupPoints.map F _ _ a s) ψ.val := by
  have hr : characterRestrict (c ≫ q) χ = characterRestrict a ψ.val := by
    apply rationalCharacters.baseChange_injective (toAlgebraicClosure F)
    rw [characterRestrict_comp, AddMonoidHom.comp_apply,
      rationalCharacters.baseChange_characterRestrict,
      rationalCharacters.baseChange_characterRestrict (toAlgebraicClosure F) a]
    change characterRestrict _ (endoscopic A χ) = _
    rw [he]
    change characterRestrict ((bc).map c)
      (characterRestrict ((bc).map A.E.torus.R.t ≫ D.groupIso.inv)
        (rationalCharacters.baseChange (toAlgebraicClosure F) ψ.val)) = _
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, ← Category.assoc,
      ← Functor.map_comp, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [characterLog_map, characterLog_map]
  exact congrArg (characterLog F S.toGrp s) hr

section Dual

omit [NumberField F]

private theorem factor {X : Type*} [AddCommGroup X] (d : X →ₗ[ℤ] X) (v : X →+ ℝ)
    (hv : ∀ χ ∈ LinearMap.ker d, v χ = 0) : ∃ w : X →+ ℝ, ∀ χ, w (d χ) = v χ := by
  let : DivisibleBy ℝ ℤ := divisibleByIntOfCharZero
  let B := LinearMap.ker d
  let j := B.liftQ d le_rfl
  have hj : Function.Injective j :=
    LinearMap.ker_eq_bot.mp (B.ker_liftQ_eq_bot d le_rfl le_rfl)
  let f := B.liftQ v.toIntLinearMap (fun χ hχ => LinearMap.mem_ker.mpr (hv χ hχ))
  obtain ⟨w, hw⟩ := (Module.Baer.of_divisible ℝ).extension_property j hj f
  exact ⟨w.toAddMonoidHom, fun χ => LinearMap.congr_fun hw (B.mkQ χ)⟩

private theorem transpose (v : RealCharacterDual F G) (χ : rationalCharacters G) :
    splitDifference θ v χ = v (((twistOnCharacters θ).toLinearMap - 1) χ) := by
  change v (characterRestrict θ.hom χ) - v χ = v (characterRestrict θ.hom χ - χ)
  exact (map_sub (show rationalCharacters G →+ ℝ from v) _ _).symm

theorem fixed_ext (hr : SplitRegular θ) {v w : RealCharacterDual F G}
    (hv : v ∈ fixedSpace θ) (hw : w ∈ fixedSpace θ)
    (he : ∀ χ : Fixed θ, v χ.val = w χ.val) : v = w := by
  obtain ⟨u, hu⟩ := factor ((twistOnCharacters θ).toLinearMap - 1) (v - w)
    (fun χ hχ => sub_eq_zero.mpr (he ⟨χ, hχ⟩))
  have e : splitDifference θ u = v - w := by
    apply AddMonoidHom.ext
    intro χ
    exact (transpose u χ).trans (hu χ)
  have hk : u ∈ fixedSpace θ := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply ((Module.End.isUnit_iff _).mp hr).1
    rw [map_zero]
    change (fixedSpace θ).mkQ (splitDifference θ u) = 0
    rw [e]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((fixedSpace θ).sub_mem hv hw)
  exact sub_eq_zero.mp (e.symm.trans (LinearMap.mem_ker.mp hk))

theorem fixed_extend (hr : SplitRegular θ) (f : Fixed θ →+ ℝ) :
    ∃ v ∈ fixedSpace θ, ∀ χ : Fixed θ, v χ.val = f χ := by
  let : DivisibleBy ℝ ℤ := divisibleByIntOfCharZero
  obtain ⟨u, hu⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (Fixed θ).subtype (Fixed θ).injective_subtype f.toIntLinearMap
  let w : RealCharacterDual F G := u.toAddMonoidHom
  obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).mp hr).2 ((fixedSpace θ).mkQ w)
  obtain ⟨v, rfl⟩ := (fixedSpace θ).mkQ_surjective y
  change (fixedSpace θ).mkQ (splitDifference θ v) = _ at hy
  refine ⟨w - splitDifference θ v, ?_, fun χ => ?_⟩
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    change (fixedSpace θ).mkQ _ = 0
    rw [map_sub, hy, sub_self]
  · change w χ.val - splitDifference θ v χ.val = _
    rw [transpose, LinearMap.mem_ker.mp χ.property]
    have hv : v 0 = 0 := map_zero (show rationalCharacters G →+ ℝ from v)
    rw [hv, sub_zero]
    exact LinearMap.congr_fun hu χ

end Dual

theorem bijective (hG : IsConnectedReductive G) (hr : SplitRegular θ)
    (e : rationalCharacters A.M.group ≃+ Fixed θ)
    (n : positiveTwistedCentre θ →* positiveCentre A.M.group)
    (he : ∀ z χ, characterLog F A.M.group (n z).val χ = characterLog F G z.val (e χ).val) :
    Function.Bijective n := by
  have hH := (finiteDimensional_and_bijective (F := F) A.M.reductive).2
  constructor
  · intro z z' hz
    have hg := (finiteDimensional_and_bijective (F := F) hG).2.1
    suffices (⟨z.val, z.property.1⟩ : positiveCentre G) = ⟨z'.val, z'.property.1⟩ from
      Subtype.ext (congrArg (fun x : positiveCentre G => x.val) this)
    apply hg
    apply fixed_ext hr (log_mem_fixedSpace θ z) (log_mem_fixedSpace θ z')
    intro ψ
    obtain ⟨χ, rfl⟩ := e.surjective ψ
    rw [← he, ← he, hz]
  · intro y
    let v : rationalCharacters A.M.group →+ ℝ := characterLog F A.M.group y.val
    obtain ⟨u, hu, huv⟩ := fixed_extend hr (v.comp e.symm.toAddMonoidHom)
    obtain ⟨z, hz⟩ := (show u ∈ Set.range (fun z : positiveTwistedCentre θ =>
      characterLog F G z.val) by rw [range_characterLog_positiveTwistedCentre hG]; exact hu)
    refine ⟨z, hH.1 ?_⟩
    apply AddMonoidHom.ext
    intro χ
    change characterLog F A.M.group (n z).val χ = v χ
    change characterLog F G z.val = u at hz
    rw [he, hz, huv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]

theorem coordinates (hG : IsConnectedReductive G) (ha : IsTwistedSplitComponent θ a) :
    ∃ e : intrinsicSubgroup F S ≃ₜ* positiveTwistedCentre θ,
      ∀ s, (e s).val = AdelicGroupPoints.map F _ _ a s.val := by
  let _ := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion a.hom.hom.left := ha.1.2
  let : IsAffine S.X.left := isAffine_of_isAffineHom a.hom.hom.left
  let p := positivePointMap F G S a
  have hp := isClosedEmbedding_positivePointMap F G S a
  let j := p.toMonoidHom.codRestrict (positiveTwistedCentre θ)
    (fun s => ha.imageSubgroup_le ⟨s.val, s.property, rfl⟩)
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ he => hp.injective (congrArg Subtype.val he), ?_⟩
    rintro ⟨x, hx⟩
    rw [positiveTwistedCentre_eq_imageSubgroup hG ha] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := MulEquiv.ofBijective j hj
  refine ⟨⟨e, p.continuous.subtype_mk _, ?_⟩, fun _ => rfl⟩
  apply hp.isEmbedding.continuous_iff.mpr
  have h : p ∘ e.symm = (Subtype.val : positiveTwistedCentre θ → _) :=
    funext fun z => congrArg Subtype.val (e.apply_symm_apply z)
  change Continuous (p ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

theorem exists_hom (hG : IsConnectedReductive G) (ha : IsTwistedSplitComponent θ a)
    (hc : IsCentral (c ≫ A.E.torus.R.t))
    (hl : (bc).map (c ≫ A.E.torus.R.t) = (bc).map a ≫ D.groupIso.hom) :
    ∃ n : positiveTwistedCentre θ →* positiveCentre A.M.group, Continuous n ∧
      (∀ z, ∃ t : WidePoints A.E.torus.R.T.toGrp,
        wideMap A.E.torus.R.t t = D.linearPart z.val ∧ wideMap q t = extend A.M.group (n z).val) ∧
      ∀ z χ ψ, endoscopic A χ = ambient A D ψ →
        characterLog F A.M.group (n z).val χ = characterLog F G z.val ψ.val := by
  obtain ⟨e, he⟩ := coordinates a hG ha
  have hpos := positive_of_central A.M.reductive ha.1.1 _ (central_norm A c ha.1.1 hc)
  let p := positivePointMap F A.M.group S (c ≫ q)
  let m := p.toMonoidHom.codRestrict (positiveCentre A.M.group)
    (fun s => hpos ⟨s.val, s.property, rfl⟩)
  have hm : Continuous m := p.continuous.subtype_mk _
  refine ⟨m.comp e.symm.toMulEquiv.toMonoidHom, hm.comp e.symm.continuous, ?_, ?_⟩
  · intro z
    have h := graph A D a c hl (e.symm z).val
    rw [← he, e.apply_symm_apply] at h
    exact h
  · intro z χ ψ hχ
    have h := log_eq A D a c hl χ ψ hχ (e.symm z).val
    rw [← he, e.apply_symm_apply] at h
    exact h

theorem continuous_inverse (hG : IsConnectedReductive G)
    (n : positiveTwistedCentre θ ≃* positiveCentre A.M.group) (hc : Continuous n) :
    Continuous n.symm := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := A.M.reductive.isAffineHom
  let _ := A.M.reductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  let : LocallyCompactSpace (positiveTwistedCentre θ) :=
    (closed_twistedCentre splitCentreStatement hG θ).locallyCompactSpace
  let : SecondCountableTopology (positiveTwistedCentre θ) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G) Subtype.val
  have hH : IsClosed (positiveCentre A.M.group : Set (AdelicGroupPoints F A.M.group)) := by
    obtain ⟨T, i, hi⟩ := exists_isSplitComponent A.M.group
    let : IsClosedImmersion i.hom.hom.left := hi.1.1.2
    let : IsAffine T.X.left := isAffine_of_isAffineHom i.hom.hom.left
    rw [positiveCentre_eq_imageSubgroup hi]
    exact isClosed_imageSubgroup F A.M.group T i
  let : LocallyCompactSpace (positiveCentre A.M.group) := hH.locallyCompactSpace
  exact n.toEquiv.continuous_symm_iff.mpr (n.toMonoidHom.isOpenMap_of_sigmaCompact n.surjective hc)

theorem existsUnique_of_ranges (hG : IsConnectedReductive G) (hr : SplitRegular θ)
    (h : (endoscopic A).range = (ambient A D).range) :
    ∃! n, A.IsSplitConorm D n := by
  obtain ⟨T, t, ht⟩ := exists_isTwistedSplitComponent hG θ
  obtain ⟨d, hd, hl⟩ := exists_central_marked_lift A D hG ht.1.1 t ht.isCentralSplitTorus.2
  obtain ⟨n, hn, hg, he⟩ := exists_hom A D t d hG ht hd hl
  let e := MulEquiv.ofBijective n (bijective A hG hr (transport A D h) n
    (fun z χ => he z χ _ (transport_spec A D h χ)))
  let f : positiveTwistedCentre θ ≃ₜ* positiveCentre A.M.group :=
    ⟨e, hn, continuous_inverse A hG e hn⟩
  have hf : A.IsSplitConorm D f := hg
  exact ⟨f, hf, fun _ h' => h'.unique hf⟩

end SplitConorm

/-- The split conorm in the comparison of the positive centres in Labesse V.4. -/
theorem endoscopicMeasureStatement : EndoscopicMeasureStatement.{u} := by
  intro F _ _ L G hG θ hr D A
  exact SplitConorm.existsUnique_of_ranges A D hG hr (markedRangeStatement hG D A)

end Langlands.Stabilization.TwistedElliptic
