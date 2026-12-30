import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof
import Langlands.Stabilization.TwistedElliptic.TorusRealizationDescent
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.CharacterIsomorphism
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.GroupScheme.Reductive.PinnedIsomorphismReduction
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.SplitExistence.IntegralBase
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois
import Langlands.GroupScheme.Reductive.PinnedGaloisStarAction
import Langlands.GroupScheme.Reductive.StarActionFiniteStageLift
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness

/-! # Realization of a Galois-stable system of roots and coroots on a torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot StarActionIndependence

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace TorusRealization

variable {F : Type u} [Field F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

section Action

variable {J : Type u} [Finite J] (P : RootDatum J (Ch S) (Adelic.X S))

/-- Pair stability gives an action by root datum automorphisms. The coweight map of
an automorphism in the root pairing convention uses the inverse Galois element. -/
theorem exists_action (hp : P.toLinearMap = latticePairing (geometric S))
    (hs : Stable (Set.range fun a => (P.root a, P.coroot a))) :
    ∃ ρ : Gal F →* P.Aut, ∀ (σ : Gal F) (χ : Ch S),
      (ρ σ).weightMap χ = characterLattice.galoisRepresentation F Ω S σ χ := by
  classical
  let X := characterLattice.galoisRepresentation F Ω S
  let Y := Adelic.latticeAction S
  have hm (σ : Gal F) (a : J) : ∃ b, P.root b = X σ (P.root a) ∧
      P.coroot b = Y σ (P.coroot a) := by
    obtain ⟨b, hb⟩ := hs σ _ (Set.mem_range_self a)
    exact ⟨b, Prod.ext_iff.mp hb⟩
  choose t ht ht' using hm
  have hinj (σ : Gal F) : Function.Injective (t σ) := by
    intro a b h
    apply P.root.injective
    apply (characterLattice.galoisEquiv F Ω S σ).injective
    change X σ (P.root a) = X σ (P.root b)
    rw [← ht, ← ht, h]
  let e (σ : Gal F) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj σ))
  let g (σ : Gal F) : P.Aut := {
    weightMap := X σ
    coweightMap := Y σ⁻¹
    indexEquiv := e σ
    weight_coweight_transpose := by
      ext ν χ
      change P.toLinearMap (X σ χ) ν = P.toLinearMap χ (Y σ⁻¹ ν)
      rw [hp]
      simpa only [inv_inv] using (latticePairing_galoisRepresentation_right F Ω S σ⁻¹ χ ν).symm
    root_weightMap := funext fun a => (ht σ a).symm
    coroot_coweightMap := by
      funext a
      apply (cocharacterLattice.galoisEquiv F Ω S σ).injective
      change Y σ (Y σ⁻¹ (P.coroot a)) = Y σ (P.coroot ((e σ).symm a))
      rw [Representation.self_inv_apply, ← ht']
      exact congrArg P.coroot ((e σ).apply_symm_apply a).symm
    bijective_weightMap := (characterLattice.galoisEquiv F Ω S σ).bijective
    bijective_coweightMap := (cocharacterLattice.galoisEquiv F Ω S σ⁻¹).bijective }
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_ }, fun _ _ => rfl⟩
  · apply equiv_ext_of_weightMap
    intro χ
    change X 1 χ = χ
    rw [map_one]
    rfl
  · intro σ τ
    apply equiv_ext_of_weightMap
    intro χ
    change X (σ * τ) χ = X σ (X τ χ)
    rw [map_mul]
    rfl

omit [Finite J] in
/-- Restriction to a finite Galois splitting field suffices on the whole datum,
since the character action determines the automorphism. -/
theorem finite_action (hS : IsTorus S.toGrp) (ρ : Gal F →* P.Aut)
    (hρ : ∀ (σ : Gal F) (χ : Ch S),
      (ρ σ).weightMap χ = characterLattice.galoisRepresentation F Ω S σ χ) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (r : (L ≃ₐ[F] L) →* P.Aut), ∀ σ : Gal F, r (σ.restrictNormal L) = ρ σ := by
  obtain ⟨L, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside Ω S.toGrp hS
  let q : Gal F →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := ↥L) Ω
  have hk : q.ker ≤ ρ.ker := by
    unfold q
    rw [IntermediateField.restrictNormalHom_ker]
    intro σ hσ
    change ρ σ = 1
    apply equiv_ext_of_weightMap
    intro χ
    rw [hρ]
    exact WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup S L hsplit hσ χ
  exact ⟨L, hfin, hgal, q.liftOfSurjective hq ⟨ρ, hk⟩,
    q.liftOfRightInverse_comp_apply (Function.surjInv hq) (Function.rightInverse_surjInv hq) ⟨ρ, hk⟩⟩

end Action

section Descent

open WeylComparison StarActionFiniteStage SplitExistence.ChevalleyData

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y}

/-- Pinned descent of the based projection of an arbitrary action. On the lifted
absolute datum the original action agrees with the torus action modulo the Weyl group. -/
theorem descend_projection (L : IntermediateField F Ω) [FiniteDimensional F L] [IsGalois F L]
    {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (e : RootPairing.Equiv P p.rootDatum)
    (r : (L ≃ₐ[F] L) →* P.Aut) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (_ : IsQuasiSplit H) (d : GaloisPinningData F Ω H)
      (a : RootPairing.Equiv P d.toSplitPinning.rootDatum),
        ∀ σ : Gal F, conjAut a (r (σ.restrictNormal L)) * (d.galoisAction σ)⁻¹ ∈
          d.toSplitPinning.rootDatum.weylGroup := by
  let δ := (conjAut e).comp r
  let q := p.basedRootDatumProjection.comp δ
  let s := p.galoisTorusSolution q
  let H := s.group.obj
  have hH : IsQuasiSplit H := p.isQuasiSplit_galoisQuasiSplitSolution q
  have : IsAffineHom H.X.hom := s.reductive.isAffineHom
  have : Smooth H.X.hom := s.reductive.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  obtain ⟨d, b, -, hb⟩ := exists_lift s.pinningData (algebraBaseMap_comp_algebraBaseMap F L Ω)
  let f := b.comp s.rootEquiv
  refine ⟨H, inferInstance, inferInstance, hH, d, f.comp e, fun σ => ?_⟩
  let τ := σ.restrictNormal L
  have hi : conjAut f (q τ).val = (d.starAction σ).val := by
    apply conjAut_eq_of_comp
    have h := hb τ σ (fun x => (σ.restrictNormal_commutes L x).symm)
    unfold f
    rw [RootPairing.Equiv.comp_assoc, s.starAction_intertwine,
      ← RootPairing.Equiv.comp_assoc b, h, RootPairing.Equiv.comp_assoc]
  have hc : (q τ).val * (δ τ)⁻¹ ∈ p.rootDatum.weylGroup :=
    p.basedRootDatumProjection_correction _
  have hw := conjAut_mem_weylGroup f hc
  rw [map_mul, map_inv, hi] at hw
  have hm := mul_mem (inv_mem hw) (d.starAction_mul_galoisAction_inv_mem σ)
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hm
  rw [conjAut_comp]
  exact hm

/-- Choose the pinning of the Chevalley group over a finite splitting field. -/
theorem exists_model [Finite J] [Module.Finite ℤ X] [P.IsReduced]
    (ρ : Gal F →* P.Aut) (L : IntermediateField F Ω) [FiniteDimensional F L] [IsGalois F L]
    (r : (L ≃ₐ[F] L) →* P.Aut) (hr : ∀ σ : Gal F, r (σ.restrictNormal L) = ρ σ) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (_ : IsQuasiSplit H) (d : GaloisPinningData F Ω H)
      (a : RootPairing.Equiv P d.toSplitPinning.rootDatum),
        ∀ σ : Gal F, conjAut a (ρ σ) * (d.galoisAction σ)⁻¹ ∈
          d.toSplitPinning.rootDatum.weylGroup := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  obtain ⟨base⟩ := SplitExistence.nonempty_base_int P
  let M := basedChevGroup L P base
  obtain ⟨H, ha, hl, hH, d, a, hw⟩ := descend_projection L M.splitPinning
    (RootPairing.Equiv.symm _ _ M.splitPinningEquiv) r
  refine ⟨H, ha, hl, hH, d, a, fun σ => ?_⟩
  rw [← hr]
  exact hw σ

end Descent

open TorusResolution WeylPoints GaloisH1

section Comparison

variable {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {H : GroupScheme (Spec (CommRingCat.of F))}

/-- Realize the character part of an isomorphism of data over the algebraic closure. -/
theorem exists_torus_iso (hS : IsSplitTorus (geometric S).toGrp)
    (hU : IsSplitTorus (geometric U).toGrp) (a : Ch S ≃ₗ[ℤ] Ch U) :
    ∃ φ : geometric S ≅ geometric U, ∀ χ : Ch S, a χ = φ.inv ≫ χ := by
  obtain ⟨t, ht⟩ := hS.exists_hom_of_characterMap (T := geometric U)
    a.toAddEquiv.toAddMonoidHom
  have he : (fun χ : Ch S => t ≫ χ) = (fun χ => a χ) := funext ht
  obtain ⟨e, rfl⟩ := hU.exists_iso_of_bijective_characterPullback hS t (by
    rw [he]
    exact a.bijective)
  exact ⟨e.symm, fun χ => (ht χ).symm⟩

open GaloisPointComparison in
/-- Forgetting commutativity takes transport to the descent conjugate. -/
theorem groupHom_transport (σ : Gal F) (f : geometric S ⟶ geometric U) :
    CommGroupScheme.groupHom (galoisHomTransport σ f) =
      descentConjugate (baseMap F Ω) (galoisBaseMap F Ω σ) (galoisBaseMap_over F Ω σ)
        (G := S.toGrp) (H := U.toGrp) (CommGroupScheme.groupHom f) := rfl

open GaloisPointComparison

/-- Carry an intertwining relation from rational points of the base changes
to geometric points of the original groups. We spell out the base change of
`g` to match the expression for `descentConjugate` on rational points. -/
theorem atGeom_of_intertwining {G K : GroupScheme (Spec (CommRingCat.of F))}
    (σ : Gal F) (f : baseChanged F Ω G ⟶ baseChanged F Ω K)
    (g : (GroupScheme.baseChange (baseMap F Ω)).obj G ⟶
      (GroupScheme.baseChange (baseMap F Ω)).obj K)
    (h : ∀ x : rationalPoints (baseChanged F Ω G),
      rationalPoints.map g (rationalConjugate F Ω G σ x) =
        rationalConjugate F Ω K σ (rationalPoints.map f x)) (y : Geom G) :
    atGeom g (σ • y) = σ • atGeom f y := by
  apply (geomEquiv K).symm.injective
  unfold atGeom
  rw [geomEquiv_symm_smul, geomEquiv_symm_smul, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply]
  exact h _

/-- Evaluation of the Galois transport of a geometric homomorphism. -/
theorem transport_points {G K : GroupScheme (Spec (CommRingCat.of F))}
    (σ : Gal F) (f : baseChanged F Ω G ⟶ baseChanged F Ω K) (y : Geom G) :
    atGeom (descentConjugate (baseMap F Ω) (galoisBaseMap F Ω σ)
      (galoisBaseMap_over F Ω σ) f) (σ • y) = σ • atGeom f y :=
  atGeom_of_intertwining σ f _ (map_descentConjugate_rationalConjugate σ f) y

variable {J : Type u} {P : RootDatum J (Ch S) (Adelic.X S)}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

/-- A Weyl discrepancy on the characters is induced by a normalizing point.
The resulting conjugacy works simultaneously on all points of the source torus. -/
theorem conjugate_embedding (d : GaloisPinningData F Ω H)
    (a : RootPairing.Equiv P d.toSplitPinning.rootDatum)
    (φ : geometric S ≅ geometric d.torus) (hφ : ∀ χ : Ch S, a.weightMap χ = φ.inv ≫ χ)
    (σ : Gal F) (r : P.Aut)
    (hr : ∀ χ, r.weightMap χ = characterLattice.galoisRepresentation F Ω S σ χ)
    (hw : conjAut a r * (d.galoisAction σ)⁻¹ ∈ d.toSplitPinning.rootDatum.weylGroup) :
    ∃ g : Geom H, ∀ y : Geom S.toGrp,
      atGeom (CommGroupScheme.groupHom φ.hom ≫ (B).map d.inclusion) (σ • y) =
        g * (σ • atGeom (CommGroupScheme.groupHom φ.hom ≫ (B).map d.inclusion) y) * g⁻¹ := by
  let w := conjAut a r * (d.galoisAction σ)⁻¹
  have : IsClosedImmersion d.toSplitPinning.inclusion.hom.hom.left := d.isMaximalTorus.2.1
  have hW := (Langlands.GroupScheme.weylGroup Ω _ d.isConnectedReductive
    d.toSplitPinning.torus d.isSplitTorus d.toSplitPinning.inclusion d.isMaximalTorus
    d.toSplitPinning.rootIndex d.toSplitPinning.rootDatum d.isRootDatum).1
  have hwi : RootPairing.Equiv.weightHom d.toSplitPinning.rootDatum w ∈
      weylImage d.toSplitPinning.inclusion := by
    rw [hW]
    exact Subgroup.mem_map_of_mem _ hw
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.1 hwi
  let θ := normalizingAut d.toSplitPinning.inclusion n
  have hθ := isNormalizingPoint_normalizingAut d.toSplitPinning.inclusion n
  have hθχ : ∀ χ, w.weightMap χ = θ.inv ≫ χ := fun χ => (DFunLike.congr_fun hn χ).symm
  have ha : ∀ χ, a.weightEquiv.symm χ = φ.hom ≫ χ := by
    intro χ
    apply a.weightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change χ = a.weightMap (φ.hom ≫ χ)
    rw [hφ, Iso.inv_hom_id_assoc]
  have hm : w * d.galoisAction σ = conjAut a r := inv_mul_cancel_right _ _
  have he : φ.hom ≫ θ.inv = galoisHomTransport σ φ.hom := by
    apply d.isSplitTorus.hom_ext_of_characters
    intro ψ
    obtain ⟨χ, rfl⟩ := (d.galoisAction σ).weightEquiv.surjective ψ
    change (φ.hom ≫ θ.inv) ≫ (d.galoisAction σ).weightMap χ =
      galoisHomTransport σ φ.hom ≫ (d.galoisAction σ).weightMap χ
    rw [Category.assoc, ← hθχ]
    change φ.hom ≫ (w * d.galoisAction σ).weightMap χ = _
    have ha' : ∀ χ, a.weightEquiv χ = φ.inv ≫ χ := hφ
    have hr' : ∀ χ, r.weightEquiv χ = characterLattice.galoisRepresentation F Ω S σ χ := hr
    rw [hm, conjAut_weightMap, ha, hr', ha', Iso.hom_inv_id_assoc,
      galoisAction_weightMap_apply, galoisHomTransport_comp]
  have he' : galoisHomTransport σ φ.hom ≫ θ.hom = φ.hom := by
    rw [← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨geomEquiv H n, fun y => ?_⟩
  rw [atGeom_comp', atGeom_comp', ← onPoints_eq_atGeom, ← onPoints_eq_atGeom,
    ← onPoints_smul, ← transport_points, ← groupHom_transport,
    conj_onPoints_of_isNormalizingPoint _ _ _ hθ,
    ← atGeom_comp', ← WeylComparison.groupHom_comp, he']

end Comparison

/-- Closedness and maximality of the image can both be tested geometrically. -/
theorem maximal_of_geometric {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {i : S.toGrp ⟶ H} (hi : IsMaximalTorus (T := geometric S) ((B).map i)) :
    IsMaximalTorus i := by
  have hS : IsTorus S.toGrp := IsTorus.of_baseChange hi.1
  let : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus _ hS
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : Flat (toAlgebraicClosure F) := (fieldExtension_fpqc F Ω).2.1
  let : Surjective (toAlgebraicClosure F) := (fieldExtension_fpqc F Ω).1
  have hc := IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F) hi.2.1
  exact IsMaximalTorus.of_baseChange hc hi

end TorusRealization

open TorusRealization in
set_option maxHeartbeats 1600000 in
/-- Quasi-split realization of a torus with Galois-stable geometric root-coroot pairs. -/
theorem torusRealization : TorusRealizationStatement.{u} := by
  intro F _ _ S R hS hR hs
  obtain ⟨J, hJ, P, hred, hp, rfl⟩ := hR
  have hsplit : IsSplitTorus (geometric S).toGrp :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure S hS
  have : Module.Finite ℤ (Ch S) := hsplit.finite_characterLattice
  obtain ⟨ρ, hρ⟩ := exists_action P hp hs
  obtain ⟨L, hfin, hgal, r, hr⟩ := finite_action P hS ρ hρ
  obtain ⟨H, hA, hL, hH, d, a, hw⟩ := exists_model ρ L r hr
  have ht : IsMaximalTorus d.inclusion := maximal_of_geometric d.isMaximalTorus
  obtain ⟨φ, hφ⟩ := exists_torus_iso (U := d.torus) hsplit d.isSplitTorus a.weightEquiv
  obtain ⟨i, e, hi⟩ := descend_embedding hH hS d.inclusion ht φ
    (fun σ => conjugate_embedding d a φ hφ σ (ρ σ) (hρ σ) (hw σ))
  have hm : IsMaximalTorus (T := geometric S)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) := by
    rw [hi]
    exact (IsMaximalTorus.precomp_torusIso φ d.isMaximalTorus).comp_iso e
  have : IsAffineHom (overClosure H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom (toAlgebraicClosure F))
    infer_instance
  have hP : IsRootDatumOf (T := geometric S)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) P := by
    rw [hi]
    exact (IsRootDatumOf.precomp_torusIso φ d.isRootDatum hp a hφ).comp_iso e
  refine ⟨H, hH, i, maximal_of_geometric hm, Set.ext fun p => ?_⟩
  exact WeylComparison.mem_pairs_iff hH.isConnectedReductive i hsplit hm hP p

end Langlands.Stabilization.TwistedElliptic
