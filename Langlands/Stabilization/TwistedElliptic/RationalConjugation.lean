import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaIso
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.BaseChangeReflection

/-! # Rational transport of the stable centralizer, its index and twisted orbital integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.RationalConjugation

open GroupScheme Global Global.AdelicGroupPoints Centralizer QuotientIntegration
  Endoscopy Endoscopy.SimultaneousTransfer StableIndexCount CovolumeIso

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

section Groups

variable [CharZero F] (hG : IsConnectedReductive G) {θ : G ≅ G}
    {p q x : rationalPoints G}

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

theorem transporter (θ : G ≅ G) (p x : rationalPoints G) :
    IsStableTransporter hG θ p (geometricPoint x) := by
  intro σ
  rw [TwistedConjugacy.boundary, geometricPoint_smul, mul_inv_cancel]
  exact Subgroup.one_mem _

/-- Descend the geometric conjugation of the stable subgroup to the ground field. -/
theorem stableIso (hx : x⁻¹ * p * rationalPoints.map θ.hom x = q) :
    ∃ c : stable hG θ q ≅ stable hG θ p,
      c.hom ≫ stableι hG θ p = stableι hG θ q ≫ (G.innerIso x).hom := by
  have he : endpoint θ p (geometricPoint x) = geometricPoint q := by
    rw [endpoint_geometricPoint, hx]
  have ht := (((stableConjugacy hG θ).2 p).2 q _ he (transporter hG θ p x)).1
  have hq := (stableCentralizer hG θ q).1.comp_iso (G.innerIso x)
  have hp := (stableCentralizer hG θ p).1
  suffices hr : SubgroupFunctor.range (stableι hG θ q ≫ (G.innerIso x).hom) =
      SubgroupFunctor.range (stableι hG θ p) from
    ⟨hq.sourceIsoOfRangeEq hp hr, hq.sourceIsoOfRangeEq_hom_comp hp hr⟩
  have : Mono (stableι hG θ q ≫ (G.innerIso x).hom).hom.hom := hq.mono_overHom
  have : Mono (stableι hG θ p).hom.hom := hp.mono_overHom
  obtain ⟨hs,hf,hc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let : Surjective (toAlgebraicClosure F) := hs
  let : Flat (toAlgebraicClosure F) := hf
  let : QuasiCompact (toAlgebraicClosure F) := hc
  apply SubgroupFunctor.range_eq_of_baseChange_eq (toAlgebraicClosure F)
  ext U t
  rw [SubgroupFunctor.mem_baseChange, SubgroupFunctor.mem_baseChange]
  let V := (Over.map (toAlgebraicClosure F)).obj U
  let s : V ⟶ Ω := Over.homMk U.hom rfl
  obtain ⟨y,hy⟩ := (isoPointsEquiv (G.innerIso x) V).surjective
    (baseChangePointsEquiv (toAlgebraicClosure F) G U t)
  rw [← hy, pointRange (i := stableι hG θ q) (j := stableι hG θ q ≫ (G.innerIso x).hom)
    (Iso.refl _) (G.innerIso x) (Category.id_comp _) V y, isoPointsEquiv_apply, comp_innerIso_hom]
  have ht' := ht V s y
  rw [geometricPoint_eq_constantPoint, constantPoint_naturality] at ht'
  exact ht'

/-- Conjugation gives a bijection on rational full centralizers modulo their
stable subgroups. -/
theorem index (hx : x⁻¹ * p * rationalPoints.map θ.hom x = q) :
    iota hG θ p = iota hG θ q := by
  have he : endpoint θ p (geometricPoint x) = geometricPoint q := by
    rw [endpoint_geometricPoint, hx]
  have ht := transporter hG θ p x
  let e := MulAut.conj x
  have hf (y : rationalPoints G) : e y ∈ (rationalTwist θ).centralizer p ↔
      y ∈ (rationalTwist θ).centralizer q := by
    rw [← geometricPoint_mem_geomFull_iff hG θ, ← geometricPoint_mem_geomFull_iff hG θ,
      geomFull_transport hG he ht (geometricPoint y)]
    simp only [e, MulAut.conj_apply, geometricPoint_mul, geometricPoint_inv]
  have hm (r y : rationalPoints G) : y ∈ stablePoints hG θ r ↔
      geometricPoint y ∈ geomStable hG θ r :=
    ⟨geometricPoint_mem_geomStable hG θ r, mem_stablePoints_of_geometricPoint hG θ r⟩
  have hi (y : rationalPoints G) : e y ∈ stablePoints hG θ p ↔ y ∈ stablePoints hG θ q := by
    rw [hm, hm, geomStable_transport hG he ht (geometricPoint y)]
    simp only [e, MulAut.conj_apply, geometricPoint_mul, geometricPoint_inv]
  let d : (rationalTwist θ).centralizer q ≃* (rationalTwist θ).centralizer p := {
    toEquiv := e.toEquiv.subtypeEquiv (fun y => (hf y).symm)
    map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val) }
  symm
  exact Nat.card_congr (cosets d (P := (stablePoints hG θ q).subgroupOf _)
    (Q := (stablePoints hG θ p).subgroupOf _) (fun y => hi y.val))

end Groups

variable [NumberField F] {hG : IsConnectedReductive G} {θ : G ≅ G}
    {p q : EllipticPoint hG θ} {x : rationalPoints G}

theorem adelic_constant (a : rationalPoints G) :
    adelicPoint a = G.constantPoint a (adelicSpec F) := by
  simpa only [Category.id_comp] using AdelicCoset.comp_adelicPoint a (𝟙 (adelicSpec F))

theorem adelic_inner (x : rationalPoints G) (a : AdelicGroupPoints F G) :
    adelicPointsIso F (G.innerIso x) a = adelicPoint x * a * (adelicPoint x)⁻¹ := by
  rw [adelic_constant]
  exact G.comp_innerIso_hom x (adelicSpec F) a

theorem translate (hx : x⁻¹ * p.val * rationalPoints.map θ.hom x = q.val)
    (a : AdelicGroupPoints F G) :
    adelicEndpoint θ p.val (adelicPoint x * a) = adelicEndpoint θ q.val a := by
  have hw : adelicPoint q.val = (adelicPoint x)⁻¹ * adelicPoint p.val *
      AdelicGroupPoints.map F G G θ.hom (adelicPoint x) := by
    rw [← hx]
    simp only [adelicPoint, map_mul, map_inv, GaloisPointComparison.rationalCoeffEquiv_map]
    exact congrArg (fun z => (adelicPoint x)⁻¹ * adelicPoint p.val * z)
      (DFunLike.congr_fun (rational_naturality F G θ.hom)
        (GaloisPointComparison.rationalCoeffEquiv F G x))
  rw [adelicEndpoint, adelicEndpoint, hw, mul_inv_rev, map_mul]
  simp only [mul_assoc]

/-- On the contributing orbits every representative computes the integrand. -/
theorem integrand (p : EllipticPoint hG θ) {ω : Character G} (f : Test G)
    (hω : TrivialOnStable ω p) (a : AdelicGroupPoints F G) :
    orbitIntegrand p ω f (toOrbit (stableι hG θ p.val) a) =
      (ω a : ℂ) * f (adelicEndpoint θ p.val a) := by
  let t := toOrbit (stableι hG θ p.val) a
  have hh : t.out * a⁻¹ ∈ adelicImage (stableι hG θ p.val) :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq t).symm)
  have he := AdelicCoset.twistedConjugate_mul_of_mem hG θ p.val (U := adelicSpec F)
    a (h := t.out * a⁻¹) hh
  rw [inv_mul_cancel_right, AdelicCoset.twistedConjugate, AdelicCoset.twistedConjugate,
    ← adelic_constant] at he
  have hω' := hω _ hh
  rw [map_mul, map_inv, mul_inv_eq_one] at hω'
  change (ω t.out : ℂ) * f (adelicEndpoint θ p.val t.out) = _
  rw [hω', show adelicEndpoint θ p.val t.out = adelicEndpoint θ p.val a from he]

/-- The ambient Tamagawa measure is invariant under the adelic inner automorphism. -/
theorem ambient (M : EllipticMeasures hG θ) (x : rationalPoints G) :
    M.dg.map (adelicPointsIso F (G.innerIso x)) = M.dg := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have : M.dg.IsHaarMeasure := M.ambient.isHaarMeasure
  have : M.dg.IsMulRightInvariant :=
    Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (AdelicGroupPoints.modularCharacter_eq_one_of_isConnectedReductive F G hG) M.dg
  have he : ⇑(adelicPointsIso F (G.innerIso x)) =
      (· * (adelicPoint x)⁻¹) ∘ (adelicPoint x * ·) := funext (adelic_inner x)
  rw [he, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
    map_mul_left_eq_self, map_mul_right_eq_self]

section Orbits

variable (M : EllipticMeasures hG θ)
    (c : stable hG θ q.val ≅ stable hG θ p.val)
    (h : c.hom ≫ stableι hG θ p.val = stableι hG θ q.val ≫ (G.innerIso x).hom)

include h in
theorem trivial_iff (ω : Character G) : TrivialOnStable ω p ↔ TrivialOnStable ω q := by
  have ha (a : AdelicGroupPoints F G) : ω (adelicPointsIso F (G.innerIso x) a) = ω a := by
    rw [adelic_inner, map_mul, map_mul, map_inv, mul_comm (ω (adelicPoint x)),
      mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · intro hw a ha'
    rw [← ha]
    exact hw _ ((image_iff c _ h a).mpr ha')
  · intro hw b hb
    obtain ⟨a,rfl⟩ := (adelicPointsIso F (G.innerIso x)).surjective b
    rw [ha]
    exact hw _ ((image_iff c _ h a).mp hb)

include h in
/-- Conjugation transports the compatible quotient measure. -/
theorem quotient_map (hd : @Measure.map _ _
      (AdelicGroupPoints.measurableSpace F (stable hG θ q.val))
      (AdelicGroupPoints.measurableSpace F (stable hG θ p.val))
      (adelicPointsIso F c) (M.di q) = M.di p) :
    letI : MeasurableSpace (RationalOrbit q) := borel _
    letI : MeasurableSpace (RationalOrbit p) := borel _
    (M.dq q).map (orbitEquiv c (G.innerIso x) h) = M.dq p := by
  let := hG.isAffineHom
  let : MeasurableSpace (RationalOrbit p) := borel _
  let : MeasurableSpace (RationalOrbit q) := borel _
  have hq := orbitMeasure_map c (G.innerIso x) h (M.quotient q)
  rw [hd, ambient M x] at hq
  exact ((orbitMeasure hG θ p.val p.property.1).1.2 _ _
    (M.quotient p).1 (M.quotient p).2.1).unique hq (M.quotient p)

include h in
/-- Follow conjugation by right translation to obtain left translation by `x`.
Both maps preserve the specified quotient measures. -/
theorem orbital (hd : @Measure.map _ _
      (AdelicGroupPoints.measurableSpace F (stable hG θ q.val))
      (AdelicGroupPoints.measurableSpace F (stable hG θ p.val))
      (adelicPointsIso F c) (M.di q) = M.di p)
    (hx : x⁻¹ * p.val * rationalPoints.map θ.hom x = q.val)
    (ω : Character G) (f : Test G) (hω : TrivialOnRational ω) :
    M.orbital p ω f = M.orbital q ω f := by
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : MeasurableSpace (RationalOrbit p) := borel _
  let : MeasurableSpace (RationalOrbit q) := borel _
  let : BorelSpace (RationalOrbit p) := ⟨rfl⟩
  let : BorelSpace (RationalOrbit q) := ⟨rfl⟩
  have hw := trivial_iff c h ω
  by_cases hp : TrivialOnStable ω p
  · have hq := hw.mp hp
    let D := orbitEquiv c (G.innerIso x) h
    let R := rightTranslate (adelicImage (stableι hG θ p.val)) (adelicPoint x)
    let E := (D.trans R).toMeasurableEquiv
    have hD : MeasurePreserving D (M.dq q) (M.dq p) :=
      ⟨D.continuous.measurable, quotient_map M c h hd⟩
    obtain ⟨_,_,_,hcomp⟩ := M.quotient p
    have hE : MeasurePreserving E (M.dq q) (M.dq p) :=
      (hcomp.right_invariant (adelicPoint x)).comp hD
    have hval (a : AdelicGroupPoints F G) : E (toOrbit (stableι hG θ q.val) a) =
        toOrbit (stableι hG θ p.val) (adelicPoint x * a) := by
      change toOrbit _ (adelicPointsIso F (G.innerIso x) a * adelicPoint x) = _
      rw [adelic_inner, inv_mul_cancel_right]
    have hωx : ω (adelicPoint x) = 1 := hω _ ⟨GaloisPointComparison.rationalCoeffEquiv F G x, rfl⟩
    simp only [EllipticMeasures.orbital, ite_eq_left hp, ite_eq_left hq]
    rw [← hE.map_eq, integral_map_equiv]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro a
    induction a using Quotient.inductionOn with
    | h b =>
      change orbitIntegrand p ω f (E (toOrbit (stableι hG θ q.val) b)) =
        orbitIntegrand q ω f (toOrbit (stableι hG θ q.val) b)
      rw [hval, integrand _ _ hp, integrand _ _ hq, map_mul, hωx, one_mul, translate hx]
  · rw [M.orbital_zero p ω f hp, M.orbital_zero q ω f (mt hw.mpr hp)]

end Orbits

end Langlands.Stabilization.TwistedElliptic.RationalConjugation
