import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.EndoscopicDisplacement

/-! # Composition of corrected lifts of pre-endoscopic comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution Adelic EndoscopicTorus GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace PreIndex.Lift

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {I J K : PreIndex L}
  {w : I.TorusMap J} {v : J.TorusMap K} {A : I.Lift J w} {D : J.Lift K v}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "f₂" => J.P.i ≫ J.T.j
local notation "f₃" => K.P.i ≫ K.T.j

namespace Correction

variable (B : A.Correction) (E : D.Correction)

section Actions

include B

theorem actT (σ : Gal F) (x : Geom I.T.R.T.toGrp) :
    σ • geomIso A.t x = geomIso A.t (σ • x) *
      onPoints J.T.R.r (onPoints (f₂) (atGeom (B.Z σ) (σ • x)) *
        atGeom (B.V σ) (σ • onPoints I.T.R.v x)) :=
  div_eq_iff_eq_mul'.mp (B.displacement σ x)

/-- Lift the displacement along the covering map by divisibility of the source torus. -/
theorem actB (σ : Gal F) (x : Geom I.T.R.Tsc.toGrp) :
    σ • geomIso A.b x = geomIso A.b (σ • x) *
      (onPoints (f₂) (atGeom (B.Z σ) (onPoints I.T.R.r (σ • x))) *
        atGeom (B.V σ) (σ • onPoints I.T.R.v (onPoints I.T.R.r x))) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_r_eq_one J.T.R
  obtain ⟨y, rfl⟩ := geom_divisible I.T.R.maxTsc.1 hn x
  have he : onPoints J.T.R.r (σ • geomIso A.b y /
      (geomIso A.b (σ • y) * (onPoints (f₂) (atGeom (B.Z σ) (onPoints I.T.R.r (σ • y))) *
        atGeom (B.V σ) (σ • onPoints I.T.R.v (onPoints I.T.R.r y))))) = 1 := by
    rw [map_div, div_eq_one, onPoints_smul, A.cover, map_mul, A.cover, onPoints_smul, B.actT]
  have h := hk _ he
  rw [div_pow, div_eq_one, mul_pow, mul_pow] at h
  simpa only [atGeom, map_pow, smul_pow'] using h

/-- On the quotient the pre-endoscopic term vanishes by the complex relation. -/
theorem actC (σ : Gal F) (x : Geom I.T.R.V.toGrp) :
    σ • geomIso A.c x = geomIso A.c (σ • x) *
      onPoints J.T.R.v (onPoints J.T.R.r (atGeom (B.V σ) (σ • x))) := by
  obtain ⟨y, hy⟩ := (I.T.R.geometricExact (AlgebraicClosure F)).1 x
  change onPoints I.T.R.v y = x at hy
  have hc : ∀ z : Geom J.P.A.toGrp,
      onPoints J.T.R.v (onPoints J.T.R.r (onPoints (f₂) z)) = 1 := by
    intro z
    rw [onPoints_comp_apply]
    change (z ≫ (f₂).hom.hom) ≫ (J.T.R.r ≫ J.T.R.v).hom.hom = 1
    rw [Category.assoc]
    exact (preComplex J.P).complex _ z
  rw [← hy, ← A.quotient, ← onPoints_smul, B.actT, map_mul, A.quotient,
    onPoints_smul, map_mul, map_mul, hc, one_mul]

end Actions

/- As for corrected alignments, the correction identities give explicit locally constant
   formulas for the conjugates of the three geometric maps. -/
def twistT (σ : Gal F) : overClosure I.T.R.T.toGrp ⟶ overClosure J.T.R.T.toGrp :=
  A.t.hom * (((B.Z σ ≫ (bc).map (f₂)) * ((bc).map I.T.R.v ≫ B.V σ)) ≫ (bc).map J.T.R.r)

def twistC (σ : Gal F) : overClosure I.T.R.V.toGrp ⟶ overClosure J.T.R.V.toGrp :=
  A.c.hom * (B.V σ ≫ (bc).map J.T.R.r ≫ (bc).map J.T.R.v)

def twistV (σ τ : Gal F) : overClosure I.T.R.V.toGrp ⟶ overClosure J.T.R.Tsc.toGrp :=
  (B.W σ τ ≫ (bc).map (f₂)) * B.V (σ * τ) / B.V σ

theorem lcTwistT : IsLocallyConstant B.twistT :=
  (B.lcZ.prodMk B.lcV).comp fun p =>
    A.t.hom * (((p.1 ≫ (bc).map (f₂)) * ((bc).map I.T.R.v ≫ p.2)) ≫ (bc).map J.T.R.r)

theorem lcTwistC : IsLocallyConstant B.twistC :=
  B.lcV.comp fun f => A.c.hom * (f ≫ (bc).map J.T.R.r ≫ (bc).map J.T.R.v)

theorem lcTwistV : IsLocallyConstant fun p : Gal F × Gal F => B.twistV p.1 p.2 :=
  ((B.lcW.comp fun f => f ≫ (bc).map (f₂)).mul
    (B.lcV.comp_continuous (continuous_fst.mul continuous_snd))).div
      (B.lcV.comp_continuous continuous_fst)

theorem twistT_apply (σ : Gal F) (x : Geom I.T.R.T.toGrp) :
    atGeom (B.twistT σ) (σ • x) = σ • geomIso A.t x := by
  rw [B.actT]
  simp only [twistT, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, onPoints_smul]
  rfl

theorem twistC_apply (σ : Gal F) (x : Geom I.T.R.V.toGrp) :
    atGeom (B.twistC σ) (σ • x) = σ • geomIso A.c x := by
  rw [B.actC]
  simp only [twistC, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
  rfl

theorem twistV_apply (σ τ : Gal F) (x : Geom I.T.R.V.toGrp) :
    atGeom (B.twistV σ τ) ((σ * τ) • x) = σ • atGeom (B.V τ) (τ • x) := by
  simp only [twistV, atGeom_div, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, B.second,
    div_mul_cancel, mul_div_cancel_right]

def compositeZ (σ : Gal F) : overClosure I.T.R.T.toGrp ⟶ overClosure K.P.A.toGrp :=
  (B.Z σ ≫ D.a.hom) * (B.twistT σ ≫ E.Z σ)

def compositeV (σ : Gal F) : overClosure I.T.R.V.toGrp ⟶ overClosure K.T.R.Tsc.toGrp :=
  (B.V σ ≫ D.b.hom) * (B.twistC σ ≫ E.V σ)

def compositeW (σ τ : Gal F) : overClosure I.T.R.V.toGrp ⟶ overClosure K.P.A.toGrp :=
  (B.W σ τ ≫ D.a.hom) * (B.twistV σ τ ≫ (bc).map J.T.R.r ≫ E.Z σ) *
    (B.twistC (σ * τ) ≫ E.W σ τ)

theorem compositeV_apply (σ : Gal F) (x : Geom I.T.R.V.toGrp) :
    atGeom (B.compositeV E σ) (σ • x) =
      geomIso D.b (atGeom (B.V σ) (σ • x)) * atGeom (E.V σ) (σ • geomIso A.c x) := by
  rw [compositeV, atGeom_mul, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', twistC_apply]
  rfl

theorem compositeZ_apply (σ : Gal F) (x : Geom I.T.R.T.toGrp) :
    atGeom (B.compositeZ E σ) (σ • x) =
      geomIso D.a (atGeom (B.Z σ) (σ • x)) * atGeom (E.Z σ) (σ • geomIso A.t x) := by
  rw [compositeZ, atGeom_mul, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', twistT_apply]
  rfl

theorem compositeW_apply (σ τ : Gal F) (x : Geom I.T.R.V.toGrp) :
    atGeom (B.compositeW E σ τ) ((σ * τ) • x) =
      geomIso D.a (atGeom (B.W σ τ) ((σ * τ) • x)) *
        atGeom (E.Z σ) (onPoints J.T.R.r (σ • atGeom (B.V τ) (τ • x))) *
          atGeom (E.W σ τ) ((σ * τ) • geomIso A.c x) := by
  simp only [compositeW, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, twistV_apply,
    twistC_apply]
  rfl

theorem composite_discrepancy (σ : Gal F) (x : Geom I.T.R.T.toGrp) :
    σ • geomIso D.t (geomIso A.t x) / geomIso D.t (geomIso A.t (σ • x)) =
      onPoints K.T.R.r (onPoints (f₃) (atGeom (B.compositeZ E σ) (σ • x)) *
        atGeom (B.compositeV E σ) (σ • onPoints I.T.R.v x)) := by
  rw [compositeZ_apply, compositeV_apply, E.actT, A.quotient, B.actT]
  simp only [map_mul, D.pre, D.cover]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- The displacement of `D.b` gives the mixed term, while that of `A.c` combines
the two contributions from `E.V σ`. -/
theorem composite_second (σ τ : Gal F) (x : Geom I.T.R.V.toGrp) :
    onPoints (f₃) (atGeom (B.compositeW E σ τ) ((σ * τ) • x)) =
      (σ • atGeom (B.compositeV E τ) (τ • x)) *
      atGeom (B.compositeV E σ) ((σ * τ) • x) /
      atGeom (B.compositeV E (σ * τ)) ((σ * τ) • x) := by
  have hσ : atGeom (B.compositeV E σ) ((σ * τ) • x) =
      geomIso D.b (atGeom (B.V σ) ((σ * τ) • x)) *
        atGeom (E.V σ) (σ • geomIso A.c (τ • x)) := by
    rw [mul_smul, compositeV_apply]
  have hv : atGeom (E.V σ) ((σ * τ) • geomIso A.c x) =
      atGeom (E.V σ) (σ • geomIso A.c (τ • x)) *
        atGeom (E.V σ) (σ • onPoints J.T.R.v (onPoints J.T.R.r (atGeom (B.V τ) (τ • x)))) := by
    rw [mul_smul, B.actC, smul_mul']
    simp only [atGeom, map_mul]
  rw [compositeW_apply, hσ, compositeV_apply, compositeV_apply, smul_mul', E.actB,
    map_mul, map_mul, D.pre, B.second, E.second, hv, map_div, map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- The mixed term in `compositeW` accounts for the contribution of the
first `V` to the second `Z`. -/
def compose : (A.trans D).Correction where
  Z := B.compositeZ E
  V := B.compositeV E
  W := B.compositeW E
  lcZ := (B.lcZ.comp fun f => f ≫ D.a.hom).mul
    ((B.lcTwistT.prodMk E.lcZ).comp fun p => p.1 ≫ p.2)
  lcV := (B.lcV.comp fun f => f ≫ D.b.hom).mul
    ((B.lcTwistC.prodMk E.lcV).comp fun p => p.1 ≫ p.2)
  lcW := ((B.lcW.comp fun f => f ≫ D.a.hom).mul
    ((B.lcTwistV.prodMk (E.lcZ.comp_continuous continuous_fst)).comp fun p =>
      p.1 ≫ (bc).map J.T.R.r ≫ p.2)).mul
      (((B.lcTwistC.comp_continuous (continuous_fst.mul continuous_snd)).prodMk E.lcW).comp
        fun p => p.1 ≫ p.2)
  center σ x hx hc := by
    have ht : atGeom (B.twistT σ) x = geomIso A.t x := by
      simp only [twistT, atGeom_mul, WeylPoints.atGeom_comp',
        ← WeylPoints.onPoints_eq_atGeom, hx, B.center σ x hx hc]
      simp only [atGeom, map_one, mul_one]
      rfl
    have hq : onPoints J.T.R.v (geomIso A.t x) = 1 := by rw [A.quotient, hx, map_one]
    have hz : IsCentralPoint (J.T.incl (geomIso A.t x)) := by
      rw [A.ambient, ← (commute_of_mem_center hc A.x).eq, mul_inv_cancel_right]
      exact hc
    rw [compositeZ, atGeom_mul, WeylPoints.atGeom_comp',
      WeylPoints.atGeom_comp', ht, B.center σ x hx hc,
      E.center σ _ hq hz, mul_one]
    simp only [atGeom, map_one]
  displacement σ x := by
    change σ • geomIso (A.t ≪≫ D.t) x / geomIso (A.t ≪≫ D.t) (σ • x) = _
    rw [InnerFormTransport.geomIso_trans, InnerFormTransport.geomIso_trans]
    exact B.composite_discrepancy E σ x
  second := B.composite_second E

variable [NumberField F]

/-- A formula giving a conjugate on geometric points also gives it on geometric adeles. -/
private theorem wide_conjugate {G H : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsTorus G) (hH : IsTorus H) (σ : Gal F) (f g : overClosure G ⟶ overClosure H)
    (h : ∀ x, atGeom g (σ • x) = σ • atGeom f x) (x : WidePoints G) :
    atWide g (action G σ x) = action H σ (atWide f x) := by
  have he := (Represents.hom g).wide_eq (.conj σ f) hG (torus_geom hH)
    (fun y => by simpa only [smul_inv_smul] using h (σ⁻¹ • y)) (action G σ x)
  rwa [act_cancel] at he

theorem twistT_wide (σ : Gal F) (x : WidePoints I.T.R.Tsc.toGrp) :
    atWide (B.twistT σ) (wideMap I.T.R.r (action I.T.R.Tsc.toGrp σ x)) =
      wideMap J.T.R.r (action J.T.R.Tsc.toGrp σ (atWide A.b.hom x)) := by
  rw [wideMap_action, wideMap_action, A.wide_cover]
  exact wide_conjugate I.T.R.maxT.1 J.T.R.maxT.1 σ A.t.hom _ (B.twistT_apply σ) _

theorem twistC_wide (σ : Gal F) (x : WidePoints I.T.R.V.toGrp) :
    atWide (B.twistC σ) (action I.T.R.V.toGrp σ x) =
      action J.T.R.V.toGrp σ (atWide A.c.hom x) :=
  wide_conjugate I.T.R.torusV J.T.R.torusV σ A.c.hom _ (B.twistC_apply σ) x

theorem twistV_wide (σ τ : Gal F) (x : WidePoints I.T.R.V.toGrp) :
    atWide (B.twistV σ τ) (action I.T.R.V.toGrp (σ * τ) x) =
      action J.T.R.Tsc.toGrp σ (atWide (B.V τ) (action I.T.R.V.toGrp τ x)) := by
  rw [act_mul]
  apply wide_conjugate I.T.R.torusV J.T.R.maxTsc.1
  intro y
  simpa only [mul_smul, smul_inv_smul] using B.twistV_apply σ τ (τ⁻¹ • y)

end Correction

variable {B : A.Correction} {E : D.Correction} [NumberField F]
  {φ : (preClasses I.P).Transport (preClasses J.P)}
  {ψ : (preClasses J.P).Transport (preClasses K.P)}

/-- The mixed factor in the second homotopy evaluates to the outer `U` on the inner `V`. -/
private theorem Induces.composeW (h : A.Induces B φ) (h' : D.Induces E ψ)
    (σ τ : Gal F) (x : WidePoints I.T.R.V.toGrp) :
    ψ.a (φ.W σ τ (proj I.T.R.V x)) * ψ.U σ (φ.V τ (proj I.T.R.V x)) *
        ψ.W σ τ (φ.c (proj I.T.R.V x)) =
      proj K.P.A (atWide (B.compositeW E σ τ) (action I.T.R.V.toGrp (σ * τ) x)) := by
  rw [h.2.2.2.2.2, h'.1, h.2.2.2.2.1, h'.2.2.2.1, h.2.2.1, h'.2.2.2.2.2]
  simp only [Correction.compositeW, atWide_mul, map_mul (proj K.P.A), atWide_comp,
    atWide_baseChange, B.twistV_wide, B.twistC_wide]

/-- The six evaluations on representatives agree with composition of transports. -/
theorem Induces.compose (h : A.Induces B φ) (h' : D.Induces E ψ) :
    (A.trans D).Induces (B.compose E) (φ.comp ψ) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun σ x => ?_, fun σ x => ?_,
    fun σ τ x => ?_⟩
  · change ψ.a (φ.a (proj I.P.A x)) = proj K.P.A (atWide (A.a.hom ≫ D.a.hom) x)
    rw [h.1, h'.1, atWide_comp]
  · change ψ.b (φ.b (proj I.T.R.Tsc x)) = proj K.T.R.Tsc (atWide (A.b.hom ≫ D.b.hom) x)
    rw [h.2.1, h'.2.1, atWide_comp]
  · change ψ.c (φ.c (proj I.T.R.V x)) = proj K.T.R.V (atWide (A.c.hom ≫ D.c.hom) x)
    rw [h.2.2.1, h'.2.2.1, atWide_comp]
  · change ψ.a (φ.U σ (proj I.T.R.Tsc x)) * ψ.U σ (φ.b (proj I.T.R.Tsc x)) =
      proj K.P.A (atWide (B.compositeZ E σ) (wideMap I.T.R.r (action I.T.R.Tsc.toGrp σ x)))
    rw [h.2.2.2.1, h'.1, h.2.1, h'.2.2.2.1, Correction.compositeZ, atWide_mul,
      map_mul, atWide_comp, atWide_comp, B.twistT_wide]
  · change ψ.b (φ.V σ (proj I.T.R.V x)) * ψ.V σ (φ.c (proj I.T.R.V x)) =
      proj K.T.R.Tsc (atWide (B.compositeV E σ) (action I.T.R.V.toGrp σ x))
    rw [h.2.2.2.2.1, h'.2.1, h.2.2.1, h'.2.2.2.2.1, Correction.compositeV, atWide_mul,
      map_mul, atWide_comp, atWide_comp, B.twistC_wide]
  · exact h.composeW h' σ τ x

end PreIndex.Lift

/-- Any two induced transports compose using the composite lift and its product correction. -/
theorem endoscopicComposition : CompositionStatement.{u} := by
  intro F _ _ L I J K _ _ _ w v _ _ A D B E φ ψ h h'
  exact ⟨B.compose E, h.compose h'⟩

end Langlands.Stabilization.TwistedElliptic
