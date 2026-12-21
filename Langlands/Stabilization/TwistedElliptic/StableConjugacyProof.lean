import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Stable conjugacy and the transport of schematic centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer QuotientIntegration
open GroupScheme.GaloisPointComparison

universe u

namespace StableConjugacy

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "B" => Spec (CommRingCat.of F)
local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

private theorem geometric_eq (p : rationalPoints G) : geometricPoint p = G.constantPoint p Ω := by
  apply Over.OverMorphism.ext
  change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G p).left =
    baseMap F (AlgebraicClosure F) ≫ p.left
  rw [rationalCoeffEquiv_left]

private theorem reverse_endpoint {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}
    (hx : endpoint θ p x = geometricPoint q) : endpoint θ q x⁻¹ = geometricPoint p := by
  rw [endpoint, ← hx, endpoint, inv_inv, map_inv]
  group

private theorem conjugate_fixed {A : Type*} [Group A] (p q x y t v : A)
    (hx : x⁻¹ * p * y = q) :
    q * v * q⁻¹ = t ↔ p * (y * v * y⁻¹) * p⁻¹ = x * t * x⁻¹ := by
  subst q
  rw [← (MulAut.conj x).injective.eq_iff, MulAut.conj_apply, MulAut.conj_apply]
  group

variable (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}

private theorem full_iff {U : Over B} (p : rationalPoints G) (θ : G ≅ G) (t : U ⟶ G.X) :
    t ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier U ↔
      G.constantPoint p U * (t ≫ θ.hom.hom.hom) * (G.constantPoint p U)⁻¹ = t := by
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]

private theorem full_transport (hx : endpoint θ p x = geometricPoint q) :
    TransportsSubgroup x (SubgroupFunctor.range (full hG θ q).hom)
      (SubgroupFunctor.range (full hG θ p).hom) := by
  intro U s t
  rw [full_iff, full_iff, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  apply conjugate_fixed
  change x⁻¹ * geometricPoint p * (x ≫ θ.hom.hom.hom) = geometricPoint q at hx
  rw [geometric_eq, geometric_eq] at hx
  have he := congrArg (fun z => s ≫ z) hx
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, constantPoint_naturality] using he

variable [CharZero F]

omit [CharZero F] in
private theorem neutral_lift {H : GroupScheme B} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {V : Over B} [ConnectedSpace V.left] (y : V ⟶ H.X) (e : Ω ⟶ V) (he : e ≫ y = 1) :
    ∃ d : V ⟶ (identityComponent H).X, d ≫ (identityComponentι H).hom.hom = y := by
  have hr : Set.range y.left ⊆ Set.range (identityComponentι H).hom.hom.left := by
    rw [IdentityComponent.range_identityComponentι]
    apply (isConnected_range y.left.continuous).isPreconnected.subset_connectedComponent
    let a : (Ω).left := IsLocalRing.closedPoint (AlgebraicClosure F)
    refine ⟨e.left a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, CategoryTheory.Hom.one_def,
      Over.comp_left, Scheme.Hom.comp_apply, IdentityComponent.unit_left_apply]
  exact ⟨FiniteEtaleImage.liftOver _ y hr, FiniteEtaleImage.liftOver_fac _ _ _⟩

private theorem neutral_transport (hx : endpoint θ p x = geometricPoint q)
    {U : Over B} (s : U ⟶ Ω) (d : U ⟶ (identityComponent (full hG θ q).group).X) :
    ∃ b : U ⟶ (identityComponent (full hG θ p).group).X,
      b ≫ (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom).hom.hom =
        (s ≫ x) * (d ≫ (identityComponentι (full hG θ q).group ≫ (full hG θ q).hom).hom.hom) *
          (s ≫ x)⁻¹ := by
  let D := identityComponent (full hG θ q).group
  let i := identityComponentι (full hG θ q).group
  let j := (full hG θ q).hom
  -- Conjugate the universal point of the neutral component over the algebraic closure.
  let V := Ω ⊗ D.X
  let a : V ⟶ Ω := fst _ _
  let r : V ⟶ D.X := snd _ _
  have hV : ConnectedSpace V.left := by
    change ConnectedSpace ↥(Limits.pullback (Ω).hom D.X.hom : Scheme.{u})
    have : ConnectedSpace (Ω).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum (AlgebraicClosure F)))
    infer_instance
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    ((full_transport hG hx V a (r ≫ (i ≫ j).hom.hom)).mp
      (SubgroupFunctor.mem_range.mpr ⟨r ≫ i.hom.hom, by rw [Category.assoc, Grp.comp_hom_hom]⟩))
  let e : Ω ⟶ V := lift (𝟙 _) 1
  have he : e ≫ y = 1 := by
    apply (full hG θ p).represents.1.right_cancellation
    rw [Category.assoc, hy, MonObj.one_comp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc e r, show e ≫ r = 1 from lift_snd _ _, MonObj.one_comp, mul_one,
      mul_inv_cancel]
  obtain ⟨z, hz⟩ := neutral_lift y e he
  refine ⟨lift s d ≫ z, ?_⟩
  rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc z, hz, hy, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc _ a, ← Category.assoc _ r]
  rw [show lift s d ≫ a = s from lift_fst _ _, show lift s d ≫ r = d from lift_snd _ _]

omit [CharZero F] in
private theorem central_transport (hx : endpoint θ p x = geometricPoint q)
    {U : Over B} (s : U ⟶ Ω) (z : U ⟶ (centralPart hG θ q).X) :
    ∃ w : U ⟶ (centralPart hG θ p).X,
      w ≫ (centralPartι hG θ p ≫ (full hG θ p).hom).hom.hom =
        (s ≫ x) * (z ≫ (centralPartι hG θ q ≫ (full hG θ q).hom).hom.hom) * (s ≫ x)⁻¹ := by
  let t := z ≫ (centralPartι hG θ q ≫ (full hG θ q).hom).hom.hom
  have h : t ∈ (SubgroupFunctor.range (subgroupIntersectionHom (full hG θ q).hom
      (ambientCenter hG).hom)).carrier U := SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩
  rw [range_subgroupIntersectionHom, (ambientCenter hG).represents.2] at h
  have ht : (s ≫ x) * t * (s ≫ x)⁻¹ ∈ (SubgroupFunctor.range
      (subgroupIntersectionHom (full hG θ p).hom (ambientCenter hG).hom)).carrier U := by
    rw [range_subgroupIntersectionHom, (ambientCenter hG).represents.2]
    refine ⟨(full_transport hG hx U s t).mp h.1, ?_⟩
    rw [← (commute_of_mem_center h.2 (s ≫ x)).eq, mul_inv_cancel_right]
    exact h.2
  exact SubgroupFunctor.mem_range.mp ht

omit [CharZero F] in
private theorem image_transport {D H K : GroupScheme B} (u : D ⟶ H) (i : H ⟶ G) (j : K ⟶ G)
    [IsSchemeTheoreticallyDominant u.hom.hom.left] [QuasiCompact u.hom.hom.left]
    [IsClosedImmersion j.hom.hom.left]
    (h : ∀ (V : Over B) (a : V ⟶ Ω) (d : V ⟶ D.X),
      (a ≫ x) * (d ≫ (u ≫ i).hom.hom) * (a ≫ x)⁻¹ ∈ (SubgroupFunctor.range j).carrier V)
    {U : Over B} (s : U ⟶ Ω) (t : U ⟶ G.X) (ht : t ∈ (SubgroupFunctor.range i).carrier U) :
    (s ≫ x) * t * (s ≫ x)⁻¹ ∈ (SubgroupFunctor.range j).carrier U := by
  let g : Ω ⊗ H.X ⟶ G.X := (fst _ _ ≫ x) * (snd _ _ ≫ i.hom.hom) * (fst _ _ ≫ x)⁻¹
  have : IsSchemeTheoreticallyDominant (Ω ◁ u.hom.hom).left :=
    ImageGeneration.isSchemeTheoreticallyDominant_whiskerLeft _ _
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (h (Ω ⊗ D.X) (fst _ _) (snd _ _))
  -- The target inclusion is closed, so the factorization descends along this projection.
  obtain ⟨v, hv⟩ := exists_over_factor_of_schematic_precomp j.hom.hom
    (Ω ◁ u.hom.hom) g w (by
      rw [hw]
      simp only [g, MonObj.comp_mul, GrpObj.comp_inv, whiskerLeft_fst_assoc,
        whiskerLeft_snd_assoc, Grp.comp_hom_hom])
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  refine SubgroupFunctor.mem_range.mpr ⟨lift s y ≫ v, ?_⟩
  rw [Category.assoc, hv]
  simp only [g, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc]

private theorem product_eval (θ : G ≅ G) (p : rationalPoints G) {U : Over B}
    (d : U ⟶ (centralPart hG θ p).X ⊗ (identityComponent (full hG θ p).group).X) :
    d ≫ (AffineHomImage.projection (multiplication hG θ p) ≫ (stableι hG θ p)).hom.hom =
      ((d ≫ fst _ _) ≫ (centralPartι hG θ p ≫ (full hG θ p).hom).hom.hom) *
      ((d ≫ snd _ _) ≫ (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom).hom.hom) := by
  rw [stableι, ← Category.assoc, AffineHomImage.projection_inclusion, Grp.comp_hom_hom,
    Centralizer.multiplication, commutingSubgroupMultiplicationHom_hom, subgroupMultiplication,
    MonObj.mul_comp, MonObj.comp_mul]
  simp only [Grp.comp_hom_hom, Category.assoc]

private theorem stable_forward (hx : endpoint θ p x = geometricPoint q)
    {U : Over B} (s : U ⟶ Ω) (t : U ⟶ G.X)
    (ht : t ∈ (SubgroupFunctor.range (stableι hG θ q)).carrier U) :
    (s ≫ x) * t * (s ≫ x)⁻¹ ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier U := by
  have : IsClosedImmersion (full hG θ p).hom.hom.hom.left := (full hG θ p).closed
  have : IsClosedImmersion (stableι hG θ p).hom.hom.left := by
    rw [stableι, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : QuasiCompact (AffineHomImage.projection (multiplication hG θ q)).hom.hom.left :=
    inferInstanceAs (QuasiCompact (AffineHomImage.projectionOver (multiplication hG θ q)).left)
  refine image_transport (AffineHomImage.projection (multiplication hG θ q))
    (stableι hG θ q) (stableι hG θ p) ?_ s t ht
  intro V a d
  rw [product_eval]
  obtain ⟨w, hw⟩ := central_transport hG hx a (d ≫ fst _ _)
  obtain ⟨b, hb⟩ := neutral_transport hG hx a (d ≫ snd _ _)
  refine SubgroupFunctor.mem_range.mpr
    ⟨lift w b ≫ (AffineHomImage.projection (multiplication hG θ p)).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, product_eval, lift_fst, lift_snd, hw, hb]
  group

private theorem stable_transport (hx : endpoint θ p x = geometricPoint q) :
    TransportsSubgroup x (SubgroupFunctor.range (stableι hG θ q))
      (SubgroupFunctor.range (stableι hG θ p)) := by
  intro U s t
  refine ⟨stable_forward hG hx s t, fun ht => ?_⟩
  have h := stable_forward hG (reverse_endpoint hx) s _ ht
  rwa [GrpObj.comp_inv, inv_inv, mul_assoc (s ≫ x) t, inv_mul_cancel_left,
    inv_mul_cancel_right] at h

private theorem geom_transport (hx : endpoint θ p x = geometricPoint q) (t : Geom G) :
    t ∈ geomStable hG θ q ↔ x * t * x⁻¹ ∈ geomStable hG θ p := by
  have h := stable_transport hG hx Ω (𝟙 _) t
  rw [Category.id_comp] at h
  exact h

omit [CharZero F] in
private theorem inner (x : Geom G) : InnerTransport x := by
  intro σ t
  dsimp only [TwistedConjugacy.boundary]
  rw [smul_mul', smul_mul', smul_inv']
  group

private theorem stable_equivalence (θ : G ≅ G) : Equivalence (StablyConjugate hG θ) := by
  constructor
  · intro p
    refine ⟨1, by simp [endpoint], fun σ => ?_⟩
    simp [TwistedConjugacy.boundary]
  · rintro p q ⟨x, hx, hs⟩
    refine ⟨x⁻¹, reverse_endpoint hx, fun σ => (geom_transport hG hx _).mpr ?_⟩
    have he : x * TwistedConjugacy.boundary (Gal F) x⁻¹ σ * x⁻¹ =
        (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ := by
      simp [TwistedConjugacy.boundary, smul_inv']
    rw [he]
    exact (geomStable hG θ p).inv_mem (hs σ)
  · rintro p q r ⟨x, hx, hs⟩ ⟨y, hy, ht⟩
    refine ⟨x * y, ?_, fun σ => ?_⟩
    · rw [← hy, endpoint, endpoint, ← hx, endpoint, map_mul]
      group
    · have he : TwistedConjugacy.boundary (Gal F) (x * y) σ =
          (x * TwistedConjugacy.boundary (Gal F) y σ * x⁻¹) *
            TwistedConjugacy.boundary (Gal F) x σ := by
        rw [TwistedConjugacy.boundary, TwistedConjugacy.boundary, TwistedConjugacy.boundary,
          smul_mul']
        group
      rw [he]
      exact (geomStable hG θ p).mul_mem ((geom_transport hG hx _).mp (ht σ)) (hs σ)

omit [CharZero F] in
private theorem geomFull_iff (θ : G ≅ G) (p : rationalPoints G) (x : Geom G) :
    x ∈ geomFull hG θ p ↔ endpoint θ p x = geometricPoint p := by
  change x ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier Ω ↔
    x⁻¹ * geometricPoint p * (x ≫ θ.hom.hom.hom) = geometricPoint p
  rw [full_iff, ← geometric_eq, mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]

private theorem stable_le_full (θ : G ≅ G) (p : rationalPoints G) :
    geomStable hG θ p ≤ geomFull hG θ p := by
  intro t ht
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp
    (show t ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier Ω from ht)
  refine ⟨z ≫ (AffineHomImage.inclusion (Centralizer.multiplication hG θ p)).hom.hom, ?_⟩
  rw [affinePointsTarget_apply, stableι, Grp.comp_hom_hom, Category.assoc]

private theorem same_endpoint {y : Geom G} (h : y * x⁻¹ ∈ geomStable hG θ p) :
    endpoint θ p y = endpoint θ p x := by
  have he := (geomFull_iff hG θ p _).mp (stable_le_full hG θ p h)
  calc
    _ = x⁻¹ * endpoint θ p (y * x⁻¹) * G.affinePointsTarget θ.hom _ x := by
      rw [endpoint, endpoint, map_mul, map_inv]
      group
    _ = _ := by rw [he]; rfl

private theorem same_transporter (hs : IsStableTransporter hG θ p x) {y : Geom G}
    (h : y * x⁻¹ ∈ geomStable hG θ p) : IsStableTransporter hG θ p y := by
  intro σ
  have hσ : σ • (y * x⁻¹) ∈ geomStable hG θ p := by
    exact (SubgroupFunctor.range (stableι hG θ p)).comp_mem
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) (x := y * x⁻¹) h
  have he : TwistedConjugacy.boundary (Gal F) y σ =
      (y * x⁻¹) * TwistedConjugacy.boundary (Gal F) x σ * (σ • (y * x⁻¹))⁻¹ := by
    rw [TwistedConjugacy.boundary, TwistedConjugacy.boundary, smul_mul', smul_inv']
    group
  rw [he]
  exact (geomStable hG θ p).mul_mem ((geomStable hG θ p).mul_mem h (hs σ))
    ((geomStable hG θ p).inv_mem hσ)

private theorem rational_endpoint (hs : IsStableTransporter hG θ p x) :
    ∃ q : rationalPoints G, geometricPoint q = endpoint θ p x := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hf : endpoint θ p x ∈ GaloisPoint.fixedSubgroup F (AlgebraicClosure F) G := by
    intro σ
    change σ • endpoint θ p x = endpoint θ p x
    refine Eq.trans ?_ (same_endpoint hG (x := σ • x) (y := x) (hs σ)).symm
    have hp : σ • geometricPoint p = geometricPoint p := GaloisPoint.conjugate_extend _ _ _ σ _
    rw [endpoint, endpoint, smul_mul', smul_mul', smul_inv', hp]
    exact congrArg (fun z => (σ • x)⁻¹ * geometricPoint p * z)
      (DFunLike.congr_fun (G.affinePointsTarget_naturality θ.hom (CommAlgCat.ofHom σ.toAlgHom)) x)
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G _).mpr hf
  obtain ⟨q, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  exact ⟨q, hz⟩

private theorem fixed_cosets (θ : G ≅ G) (p : rationalPoints G) :
    ∃ f : FixedCosets hG θ p → {q // StablyConjugate hG θ p q},
      Function.Surjective f ∧
      (∀ c x, Quotient.mk _ x = c.val → geometricPoint (f c).val = endpoint θ p x) ∧
      (∀ c, (f c).val = p ↔ InCentralizer hG θ p c) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have inj : Function.Injective (geometricPoint (G := G)) := fun _ _ h =>
    (rationalCoeffEquiv F G).injective (GaloisPoint.extend_injective F (AlgebraicClosure F) G h)
  -- Specify the rational point simultaneously for all representatives.
  have desc (c : FixedCosets hG θ p) : ∃ q : {q // StablyConjugate hG θ p q},
      ∀ y, Quotient.mk _ y = c.val → geometricPoint q.val = endpoint θ p y := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
    have hs := c.property x hx
    obtain ⟨q, hq⟩ := rational_endpoint hG hs
    refine ⟨⟨q, x, hq.symm, hs⟩, fun y hy => hq.trans (same_endpoint hG ?_).symm⟩
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact (hx.trans hy.symm))
  choose f hf using desc
  refine ⟨f, ?_, hf, ?_⟩
  · rintro ⟨q, x, hx, hs⟩
    let c : FixedCosets hG θ p := ⟨Quotient.mk _ x, fun _ hy =>
      same_transporter hG hs (QuotientGroup.rightRel_apply.mp (Quotient.exact hy.symm))⟩
    exact ⟨c, Subtype.ext (inj ((hf c x rfl).trans hx))⟩
  · intro c
    constructor
    · intro he
      obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
      exact ⟨x, (geomFull_iff hG θ p x).mpr ((hf c x hx).symm.trans (congrArg geometricPoint he)), hx⟩
    · rintro ⟨x, h, hx⟩
      exact inj ((hf c x hx).trans ((geomFull_iff hG θ p x).mp h))

end StableConjugacy

open StableConjugacy

/-- Stable conjugacy is an equivalence. Fixed cosets parametrize the rational stable
class with the stated fibre, and the transporter identifies both centralizer schemes. -/
theorem stableConjugacy : StableConjugacyStatement.{u} := by
  intro F _ _ G hG θ
  refine ⟨stable_equivalence hG θ, fun p => ⟨fixed_cosets hG θ p, ?_⟩⟩
  intro q x hx _
  exact ⟨stable_transport hG hx, full_transport hG hx, inner x⟩

end Langlands.Stabilization.TwistedElliptic
