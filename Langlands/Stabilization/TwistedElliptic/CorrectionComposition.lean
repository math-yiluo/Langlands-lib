import Langlands.Stabilization.TwistedElliptic.CorrectionClasses
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.TransportCalculus

/-! # Composing corrected alignments -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment

open GroupScheme GaloisH1 Adelic InnerFormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F]
  {G H K I J L : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  [Smooth L.X.hom] [IsAffineHom L.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {l : L ⟶ K}
  {R : TorusResolution i} {S : TorusResolution j} {T : TorusResolution l}
  {e : Geom G → Geom H} {d : Geom H → Geom K} {u : Geom G → Geom K}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

variable (A : R.Alignment S e) (D : S.Alignment T d)

/-- Compose the four torus isomorphisms once the ambient alignment is given. -/
def compose (k : Geom L) (hk : ∀ x, onPoints T.t (geomIso D.t (geomIso A.t x)) =
    onPoints l k * u (onPoints R.t x) * (onPoints l k)⁻¹) : R.Alignment T u where
  k := k
  t := A.t ≪≫ D.t
  a := A.a ≪≫ D.a
  b := A.b ≪≫ D.b
  c := A.c ≪≫ D.c
  ambient x := by rw [geomIso_trans, hk]
  cover x := by rw [geomIso_trans, geomIso_trans, D.cover, A.cover]
  stable x := by rw [geomIso_trans, geomIso_trans, D.stable, A.stable]
  quotient x := by rw [geomIso_trans, geomIso_trans, D.quotient, A.quotient]

variable {A D} (B : A.Correction) (E : D.Correction)

namespace Correction

def compositeZ (σ : Gal F) : overClosure R.T.toGrp ⟶ overClosure T.Ssc.toGrp :=
  (B.Z σ ≫ D.a.hom) * (B.twistT σ ≫ E.Z σ)

def compositeV (σ : Gal F) : overClosure R.V.toGrp ⟶ overClosure T.Tsc.toGrp :=
  (B.V σ ≫ D.b.hom) * (B.twistC σ ≫ E.V σ)

def compositeW (σ τ : Gal F) : overClosure R.V.toGrp ⟶ overClosure T.Ssc.toGrp :=
  (B.W σ τ ≫ D.a.hom) * (B.twistV σ τ ≫ (bc).map S.r ≫ E.Z σ) *
    (B.twistC (σ * τ) ≫ E.W σ τ)

theorem compositeV_apply (σ : Gal F) (x : Geom R.V.toGrp) :
    atGeom (B.compositeV E σ) (σ • x) =
      geomIso D.b (atGeom (B.V σ) (σ • x)) * atGeom (E.V σ) (σ • geomIso A.c x) := by
  rw [compositeV, atGeom_mul, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', twistC_apply]
  rfl

theorem compositeZ_apply (σ : Gal F) (x : Geom R.T.toGrp) :
    atGeom (B.compositeZ E σ) (σ • x) =
      geomIso D.a (atGeom (B.Z σ) (σ • x)) * atGeom (E.Z σ) (σ • geomIso A.t x) := by
  rw [compositeZ, atGeom_mul, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', twistT_apply]
  rfl

theorem compositeW_apply (σ τ : Gal F) (x : Geom R.V.toGrp) :
    atGeom (B.compositeW E σ τ) ((σ * τ) • x) =
      geomIso D.a (atGeom (B.W σ τ) ((σ * τ) • x)) *
        atGeom (E.Z σ) (onPoints S.r (σ • atGeom (B.V τ) (τ • x))) *
          atGeom (E.W σ τ) ((σ * τ) • geomIso A.c x) := by
  simp only [compositeW, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, twistV_apply,
    twistC_apply]
  rfl

theorem composite_discrepancy (σ : Gal F) (x : Geom R.T.toGrp) :
    σ • geomIso D.t (geomIso A.t x) / geomIso D.t (geomIso A.t (σ • x)) =
      onPoints T.r (onPoints T.f (atGeom (B.compositeZ E σ) (σ • x)) *
        atGeom (B.compositeV E σ) (σ • onPoints R.v x)) := by
  rw [compositeZ_apply, compositeV_apply, E.actT, A.quotient, B.actT]
  simp only [map_mul, D.stable, D.cover]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

theorem composite_second (σ τ : Gal F) (x : Geom R.V.toGrp) :
    onPoints T.f (atGeom (B.compositeW E σ τ) ((σ * τ) • x)) =
      (σ • atGeom (B.compositeV E τ) (τ • x)) *
      atGeom (B.compositeV E σ) ((σ * τ) • x) /
      atGeom (B.compositeV E (σ * τ)) ((σ * τ) • x) := by
  have hσ : atGeom (B.compositeV E σ) ((σ * τ) • x) =
      geomIso D.b (atGeom (B.V σ) ((σ * τ) • x)) *
        atGeom (E.V σ) (σ • geomIso A.c (τ • x)) := by
    rw [mul_smul, compositeV_apply]
  have hv : atGeom (E.V σ) ((σ * τ) • geomIso A.c x) =
      atGeom (E.V σ) (σ • geomIso A.c (τ • x)) *
        atGeom (E.V σ) (σ • onPoints S.v (onPoints S.r (atGeom (B.V τ) (τ • x)))) := by
    rw [mul_smul, B.actC, smul_mul']
    simp only [atGeom, map_mul]
  rw [compositeW_apply, hσ, compositeV_apply, compositeV_apply, smul_mul', E.actB,
    map_mul, map_mul, D.stable, B.second, E.second, hv, map_div, map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

variable (k : Geom L) (hk : ∀ x, onPoints T.t (geomIso D.t (geomIso A.t x)) =
    onPoints l k * u (onPoints R.t x) * (onPoints l k)⁻¹)
  (hz : ∀ x, IsCentralPoint (onPoints R.t x) → IsCentralPoint (onPoints S.t (geomIso A.t x)))

/-- The mixed term in `compositeW` accounts for the contribution of the
first `V` to the second `Z`. -/
def compose : (A.compose D k hk).Correction where
  Z := B.compositeZ E
  V := B.compositeV E
  W := B.compositeW E
  lcZ := (B.lcZ.comp fun f => f ≫ D.a.hom).mul
    ((B.lcTwistT.prodMk E.lcZ).comp fun p => p.1 ≫ p.2)
  lcV := (B.lcV.comp fun f => f ≫ D.b.hom).mul
    ((B.lcTwistC.prodMk E.lcV).comp fun p => p.1 ≫ p.2)
  lcW := ((B.lcW.comp fun f => f ≫ D.a.hom).mul
    ((B.lcTwistV.prodMk (E.lcZ.comp_continuous continuous_fst)).comp fun p =>
      p.1 ≫ (bc).map S.r ≫ p.2)).mul
      (((B.lcTwistC.comp_continuous (continuous_fst.mul continuous_snd)).prodMk E.lcW).comp
        fun p => p.1 ≫ p.2)
  center σ x hx hc := by
    have ht : atGeom (B.twistT σ) x = geomIso A.t x := by
      simp only [twistT, atGeom_mul, WeylPoints.atGeom_comp',
        ← WeylPoints.onPoints_eq_atGeom, hx, B.center σ x hx hc]
      simp only [atGeom, map_one, mul_one]
      rfl
    have hq : onPoints S.v (geomIso A.t x) = 1 := by rw [A.quotient, hx, map_one]
    rw [compositeZ, atGeom_mul, WeylPoints.atGeom_comp',
      WeylPoints.atGeom_comp', ht, B.center σ x hx hc,
      E.center σ _ hq (hz x hc), mul_one]
    simp only [atGeom, map_one]
  discrepancy σ x := by
    change σ • geomIso (A.t ≪≫ D.t) x / geomIso (A.t ≪≫ D.t) (σ • x) = _
    rw [geomIso_trans, geomIso_trans]
    exact B.composite_discrepancy E σ x
  second := B.composite_second E

end Correction

variable [NumberField F] {B E}
  {φ : R.tori.classes.Transport S.tori.classes}
  {ψ : S.tori.classes.Transport T.tori.classes}

/-- The composition on the coefficient complexes is induced by the
composite correction. -/
theorem Induces.compose (h : A.Induces B φ) (h' : D.Induces E ψ)
    (k : Geom L) (hk : ∀ x, onPoints T.t (geomIso D.t (geomIso A.t x)) =
      onPoints l k * u (onPoints R.t x) * (onPoints l k)⁻¹)
    (hz : ∀ x, IsCentralPoint (onPoints R.t x) → IsCentralPoint (onPoints S.t (geomIso A.t x))) :
    (A.compose D k hk).Induces (B.compose E k hk hz) (φ.comp ψ) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun σ x => ?_, fun σ x => ?_,
    fun σ τ x => ?_⟩
  · change ψ.a (φ.a (proj R.Ssc x)) = proj T.Ssc (atWide (A.a.hom ≫ D.a.hom) x)
    rw [h.1, h'.1, atWide_comp]
  · change ψ.b (φ.b (proj R.Tsc x)) = proj T.Tsc (atWide (A.b.hom ≫ D.b.hom) x)
    rw [h.2.1, h'.2.1, atWide_comp]
  · change ψ.c (φ.c (proj R.V x)) = proj T.V (atWide (A.c.hom ≫ D.c.hom) x)
    rw [h.2.2.1, h'.2.2.1, atWide_comp]
  · change ψ.a (φ.U σ (proj R.Tsc x)) * ψ.U σ (φ.b (proj R.Tsc x)) =
      proj T.Ssc (atWide (B.compositeZ E σ) (wideMap R.r (action R.Tsc.toGrp σ x)))
    rw [h.2.2.2.1, h'.1, h.2.1, h'.2.2.2.1, Correction.compositeZ, atWide_mul,
      map_mul, atWide_comp, atWide_comp, atWide_proj_congr (E.Z σ) (h.twistT_proj σ x)]
  · change ψ.b (φ.V σ (proj R.V x)) * ψ.V σ (φ.c (proj R.V x)) =
      proj T.Tsc (atWide (B.compositeV E σ) (action R.V.toGrp σ x))
    rw [h.2.2.2.2.1, h'.2.1, h.2.2.1, h'.2.2.2.2.1, Correction.compositeV, atWide_mul,
      map_mul, atWide_comp, atWide_comp, atWide_proj_congr (E.V σ) (h.twistC_proj σ x)]
  · change ψ.a (φ.W σ τ (proj R.V x)) * ψ.U σ (φ.V τ (proj R.V x)) *
        ψ.W σ τ (φ.c (proj R.V x)) =
      proj T.Ssc (atWide (B.compositeW E σ τ) (action R.V.toGrp (σ * τ) x))
    have hm := atWide_proj_congr ((bc).map S.r ≫ E.Z σ) (h.twistV_proj σ τ x)
    simp only [atWide_comp, atWide_baseChange] at hm
    rw [h.2.2.2.2.2, h'.1, h.2.2.2.2.1, h'.2.2.2.1, h.2.2.1, h'.2.2.2.2.2]
    simp only [Correction.compositeW, atWide_mul, map_mul (proj T.Ssc), atWide_comp,
      atWide_baseChange, hm, atWide_proj_congr (E.W σ τ) (h.twistC_proj (σ * τ) x)]

end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment
