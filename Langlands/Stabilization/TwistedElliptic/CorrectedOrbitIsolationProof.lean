import Langlands.Stabilization.TwistedElliptic.CorrectedOrbitIsolation
import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetectionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicStableTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.RationalCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.PrenormTransport
import Langlands.Stabilization.TwistedElliptic.EllipticClassesProof
import Langlands.Stabilization.Descent.UnitaryCentralizerProof

/-! # Separation of adelic coset endpoints by twisted invariants -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Filter
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer SpecialSupport
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)
open private preserved_phi from Langlands.Stabilization.TwistedElliptic.SpecialIsolation
open private phi_eq geomIso_id from
  Langlands.Stabilization.TwistedElliptic.EndoscopicStableTransportReductionProof

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {hG : IsConnectedReductive G}

local notation "K" => AlgebraicClosure F

namespace Kappa

variable (D : TwistedInnerForm θ L) (p : EllipticPoint hG θ) (c : Space p)

/-- After pulling back the coset cover, its local representative gives a
conjugator in the geometric chart. -/
private theorem local_conjugator :
    ∃ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X),
      Flat v.left ∧ Surjective v.left ∧ LocallyOfFinitePresentation v.left ∧
      v ≫ D.phiAdelic (endpoint p c) = g⁻¹ * (v ≫ diagonal L.group (D.phi (geometricPoint p.val))) *
        (g ≫ L.twist.hom.hom.hom) := by
  have he : c.HasEndpoint θ p.val (endpoint p c) :=
    Classical.epsilon_spec ((adelicCoset hG θ p.val p.property.1).1 c).exists
  obtain ⟨U, u, hfl, hsu, hlfp, x, hx⟩ := c.localSection
  let a := AdelicPair.scalarExtension F
  let W : Over (Spec (CommRingCat.of F)) := Over.mk (pullback.fst a.left u.left ≫ (geomAdelicSpec F).hom)
  let v : W ⟶ geomAdelicSpec F := Over.homMk (pullback.fst a.left u.left) rfl
  have hw : pullback.snd a.left u.left ≫ U.hom = pullback.fst a.left u.left ≫ (geomAdelicSpec F).hom := by
    rw [← Over.w u, ← Over.w a, ← Category.assoc, ← Category.assoc, pullback.condition]
  let w : W ⟶ U := Over.homMk (pullback.snd a.left u.left) hw
  have hp : w ≫ u = v ≫ a := Over.OverMorphism.ext (by simpa [v, w] using pullback.condition.symm)
  have ht := he _ _ _ (c.pull u w x hx)
  rw [hp] at ht
  refine ⟨W, v, CosetChart.chart D v (w ≫ x), inferInstanceAs (Flat (pullback.fst a.left u.left)),
    inferInstanceAs (Surjective (pullback.fst a.left u.left)),
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst a.left u.left)), ?_⟩
  rw [← D.phiAdelic_adelicPoint]
  exact CosetChart.chart_conj D v _ ht

/-- The affine refinement argument of `SpecialSupport.affine_conj` applied
to the coset cover. -/
private theorem affine_conjugator :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A) (e : GeomAdeles F →ₐ[F] A),
      Function.Injective e ∧ ∃ g : Lie.AffinePoints L.group A,
        Lie.affineMap L.group e (D.phiAdelic (endpoint p c)) = g⁻¹ *
          Lie.affineMap L.group e (diagonal L.group (D.phi (geometricPoint p.val))) *
          (g ≫ L.twist.hom.hom.hom) := by
  obtain ⟨U, v, g, hf, hs, hp, he⟩ := local_conjugator D p c
  have : IsAffine (geomAdelicSpec F).left := inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (GeomAdeles F))))
  obtain ⟨C, π, w, hc, hfp, _, hsp, hw⟩ := FppfAffineModel.exists_affine_refinement v.left
  let A := Γ(C, ⊤)
  let e₀ : CommRingCat.of (GeomAdeles F) ⟶ A := Spec.preimage (C.isoSpec.inv ≫ π)
  have he₀ : Spec.map e₀ = C.isoSpec.inv ≫ π := Spec.map_preimage _
  have hinj : Function.Injective e₀.hom := by
    apply RingHom.FaithfullyFlat.injective
    apply (flat_and_surjective_SpecMap_iff e₀).mp
    rw [he₀]
    exact ⟨inferInstance, inferInstance⟩
  let : Algebra F A := (e₀.hom.comp (algebraMap F (GeomAdeles F))).toAlgebra
  let e : GeomAdeles F →ₐ[F] A := ⟨e₀.hom, fun _ => rfl⟩
  let b := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e).op
  have hb : b.left = C.isoSpec.inv ≫ w ≫ v.left := by rw [hw]; exact he₀
  let a : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F A)) ⟶ U :=
    Over.homMk (C.isoSpec.inv ≫ w) (by
      rw [← Over.w v, ← Category.assoc, Category.assoc C.isoSpec.inv w, ← hb, Over.w b])
  have ha : a ≫ v = b := Over.OverMorphism.ext (by
    change (C.isoSpec.inv ≫ w) ≫ v.left = b.left
    rw [Category.assoc, hb])
  refine ⟨A, inferInstance, inferInstance, e, hinj, a ≫ g, ?_⟩
  change b ≫ D.phiAdelic (endpoint p c) = _ * (b ≫ diagonal L.group (D.phi (geometricPoint p.val))) * _
  rw [← ha, Category.assoc, he, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    Category.assoc, Category.assoc]

/-- Equality of invariant values descends from the splitting algebra. -/
theorem invariant_endpoint [IsAffineHom (overClosure L.group).X.hom]
    (s : Lie.coordinateAlgebra (overClosure L.group))
    (hs : ∀ (A : Type u) [CommRing A] [Algebra K A]
        (g p : Lie.AffinePoints (overClosure L.group) A),
        Lie.pointCoordinates (overClosure L.group) (g⁻¹ * p * (g ≫ L.twistClosure.hom.hom.hom)) s =
          Lie.pointCoordinates (overClosure L.group) p s) :
    Lie.pointCoordinates (overClosure L.group) (liftPoint L.group (GeomAdeles F) (D.phiAdelic (endpoint p c))) s =
      Lie.pointCoordinates (overClosure L.group) (liftPoint L.group K (D.phi (geometricPoint p.val))) s ⊗ₜ[F] (1 : 𝔸[F]) := by
  obtain ⟨A, cA, aA, e, hinj, g, he⟩ := affine_conjugator D p c
  let eK := e.comp (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F)
  let : Algebra K A := eK.toRingHom.toAlgebra
  let : IsScalarTower F K A := IsScalarTower.of_algebraMap_eq fun r => (eK.commutes r).symm
  let φ : GeomAdeles F →ₐ[K] A := ⟨e.toRingHom, fun _ => rfl⟩
  have htw : liftPoint L.group A (g ≫ L.twist.hom.hom.hom) =
      liftPoint L.group A g ≫ L.twistClosure.hom.hom.hom := by
    apply (Lie.affineBaseChangeEquiv F K L.group A).injective
    refine Eq.trans ?_ (affineBaseChangeEquiv_comp F K L.twist.hom A (liftPoint L.group A g)).symm
    simp only [liftPoint, MulEquiv.apply_symm_apply]
  have hi : Lie.pointCoordinates (overClosure L.group)
        (liftPoint L.group (GeomAdeles F) (D.phiAdelic (endpoint p c))) s =
      Lie.pointCoordinates (overClosure L.group)
        (liftPoint L.group (GeomAdeles F) (diagonal L.group (D.phi (geometricPoint p.val)))) s := by
    apply (show Function.Injective φ from hinj)
    have hφeval (z : Lie.AffinePoints (overClosure L.group) (GeomAdeles F)) :
        φ (Lie.pointCoordinates (overClosure L.group) z s) =
        Lie.pointCoordinates (overClosure L.group) (Lie.affineMap (overClosure L.group) φ z) s := by
      rw [Lie.pointCoordinates_naturality, AlgHom.comp_apply]
    rw [hφeval, hφeval, liftPoint_map, liftPoint_map]
    have hφ : φ.restrictScalars F = e := rfl
    rw [hφ, he, map_mul (liftPoint L.group A), map_mul (liftPoint L.group A),
      map_inv (liftPoint L.group A), htw]
    exact hs A _ _
  rw [hi, liftPoint_diagonal, Lie.pointCoordinates_naturality, AlgHom.comp_apply]
  rfl

/-- The two origins may have different twists, as happens on a central form. -/
theorem isolate_chart :
    ∃ U ∈ 𝓝 (adelicPoint p.val), ∀ δ ∈ U, ∀ {τ : G ≅ G} (E : TwistedInnerForm τ L)
      (q : EllipticPoint hG τ) (b : Space q), D.phiAdelic δ = E.phiAdelic (endpoint q b) →
      ∃ y, (geomChart L.twist).conj y (D.phi (geometricPoint p.val)) = E.phi (geometricPoint q.val) := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨S, hS, hInv, hSep⟩ := twistedOrbitSeparation L
  let t := fun s => Lie.pointCoordinates (overClosure L.group) (universalImage D) s
  let v := fun q : Geom L.group => Lie.pointCoordinates (overClosure L.group) (liftPoint L.group K q)
  let r := D.phi (geometricPoint p.val)
  have h0 (s) : specialize (evalAdelic G) (adelicPoint p.val) (t s) = v r s ⊗ₜ[F] (1 : 𝔸[F]) := by
    dsimp only [v,t,r]
    trans Lie.pointCoordinates (overClosure L.group)
      (liftPoint L.group (GeomAdeles F) (D.phiAdelic (adelicPoint p.val))) s
    · rw [← specialize_image, Lie.pointCoordinates_naturality, AlgHom.comp_apply]
    · rw [D.phiAdelic_adelicPoint, liftPoint_diagonal, Lie.pointCoordinates_naturality,
        AlgHom.comp_apply]
      rfl
  have hev : ∀ᶠ δ in 𝓝 (adelicPoint p.val : AdelicGroupPoints F G), ∀ s ∈ S, ∀ a : K,
      specialize (evalAdelic G) δ (t s) = a ⊗ₜ[F] (1 : 𝔸[F]) → v r s = a :=
    (eventually_all_finite hS).mpr fun s _ => isolate_constant (evalAdelic G)
      (continuous_evalAdelic G) (t s) _ _ (h0 s)
  refine ⟨_, hev, ?_⟩
  intro δ hδ τ E q b he
  apply hSep _ _ (preserved_phi D p.val p.property.1) (preserved_phi E q.val q.property.1)
  intro s hs
  apply hδ s hs (v (E.phi (geometricPoint q.val)) s)
  refine Eq.trans ?_ (invariant_endpoint E q b s (fun B _ _ g x => hInv B g x s hs))
  dsimp only [t]
  rw [← he, ← specialize_image, Lie.pointCoordinates_naturality, AlgHom.comp_apply]

end Kappa

open StableIndexCount Corrected.Unitary

/-- When the full and stable centralizers agree, any geometric transporter
between rational endpoints has stable coboundary. -/
theorem stablyConjugate_of_full {p q : rationalPoints G} {x : Geom G}
    (h : geomStable hG θ p = geomFull hG θ p) (hx : endpoint θ p x = geometricPoint q) :
    StablyConjugate hG θ p q := by
  refine ⟨x, hx, fun σ => ?_⟩
  have hσ : endpoint θ p (σ • x) = geometricPoint q := by
    have e := congrArg (σ • ·) hx
    change σ • (x⁻¹ * geometricPoint p * GaloisH1.onPoints θ.hom x) = _ at e
    rw [smul_mul', smul_mul', smul_inv', ← GaloisH1.onPoints_smul, geometricPoint_smul,
      geometricPoint_smul] at e
    exact e
  rw [h, mem_geomFull_iff]
  change endpoint θ p (x * (σ • x)⁻¹) = geometricPoint p
  rw [EllipticClasses.endpoint_mul θ hx]
  exact reverse_endpoint hσ

theorem correctedOrbitIsolation : CorrectedOrbitIsolationStatement.{u} := by
  constructor
  · intro C
    obtain ⟨U, hu, h⟩ := Kappa.isolate_chart C.D (one C)
    have h1 : adelicPoint (one C).val = 1 := by simp [one, adelicPoint]
    rw [h1] at hu
    obtain ⟨s, hs, hd, ht⟩ := (correctedUnitaryDetection C).2 U hu
    refine ⟨s, hd, ht, ?_⟩
    intro p c hc
    obtain ⟨y, hy⟩ := h _ (hs hc) C.D p c rfl
    obtain ⟨x, rfl⟩ := (geomIso C.D.groupIso).surjective y
    apply stablyConjugate_of_full (x := x) C.geomStable_eq_full
    apply PrenormTransport.phi_injective C.D
    rw [PrenormTransport.phi_endpoint]
    exact hy
  · intro F _ _ G θ L D A p m
    obtain ⟨U, hu, h⟩ := Kappa.isolate_chart m.innerForm m.unitPoint
    have h1 : adelicPoint m.unitPoint.val = 1 := by simp [adelicPoint]
    rw [h1] at hu
    refine ⟨U, hu, ?_⟩
    rintro q r hn c ⟨δ, hδ, he⟩
    have he' : m.innerForm.phiAdelic δ = r.innerForm.phiAdelic (Kappa.endpoint r.unitPoint c) := by
      rw [phi_eq, phi_eq]
      exact congrArg Subtype.val he
    obtain ⟨x, hx⟩ := h δ hδ r.innerForm r.unitPoint c he'
    change Geom A.M.group at x
    apply hn
    refine ⟨x, ?_⟩
    have hp (z : A.M.FPoints D) (w : A.OrbitalData D z) :
        w.innerForm.phi (geometricPoint w.unitPoint.val) = z.val := by
      change geomIso (Iso.refl _) (geometricPoint (1 : rationalPoints A.M.group)) * z.val = z.val
      simp [geometricPoint]
    rw [hp p m, hp q r] at hx
    change x⁻¹ * p.val * geomAut (Iso.refl A.M.group) x = q.val at hx
    rw [geomAut, Functor.mapIso_refl, geomIso_id] at hx
    exact hx

end Langlands.Stabilization.TwistedElliptic
