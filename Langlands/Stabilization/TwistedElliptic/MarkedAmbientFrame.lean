import Langlands.Stabilization.TwistedElliptic.MarkedNorm

/-! # A geometric frame from a twist-fixed conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus FixedTate

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}

abbrev points (e : geometric U ≅ geometric V) : Geom U.toGrp ≃* Geom V.toGrp :=
  geomIso (CommGroupScheme.groupIso e)

theorem points_apply (e : geometric U ≅ geometric V) (a : Geom U.toGrp) :
    points e a = atGeom (CommGroupScheme.groupHom e.hom) a := rfl

theorem twist_conjugate (hT : T.Geometric) (hS : S.Geometric) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (t : geometric T.R.T ≅ geometric S.R.T)
    (hc : ∀ a, x * T.incl a * x⁻¹ = S.incl (points t a)) :
    geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom := by
  apply WeylPoints.hom_ext_atGeom T.isSplitTorus S.isSplitTorus
  intro a
  rw [at_comp,at_comp]
  change points t (T.twist a) = S.twist (points t a)
  apply hS.1
  rw [← hc, hT.2.2.1, hS.2.2.1, ← hc, map_mul, map_mul, map_inv, hx]

theorem Frame.twist_at (B : Frame T S) (a : T.Points) :
    points B.t (T.twist a) = S.twist (points B.t a) := by
  have h := congrArg (fun g => atGeom (CommGroupScheme.groupHom g) a) B.twist
  simp only [at_comp] at h
  exact h

theorem Frame.norm_at (B : Frame T S) (a : T.Points) :
    points B.e (T.conorm a) = S.conorm (points B.t a) := by
  have h := congrArg (fun g => atGeom (CommGroupScheme.groupHom g) a) B.norm
  simp only [at_comp, at_base] at h
  exact h

theorem Frame.carries (B : Frame T S) (x : Geom L.group)
    (hc : ∀ a, x * T.incl a * x⁻¹ = S.incl (points B.t a)) :
    T.Carries S x (points B.e) := by
  constructor
  · intro a
    exact ⟨_,hc a, by rw [hc, B.twist_at], B.norm_at a⟩
  · intro b
    obtain ⟨a,rfl⟩ := (points B.t).surjective b
    refine ⟨a,?_,?_,?_⟩
    · rw [← hc]; group
    · rw [← B.twist_at, ← hc]; group
    · rw [← B.norm_at, MulEquiv.symm_apply_apply]

theorem ambient_frame_of_data [NumberField F] (ht : TorusData L) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ (T : EndoscopicTorus L) (B : Frame T S), T.Carries S x⁻¹ (points B.e) := by
  obtain ⟨T,t,htor⟩ := obtain_torus_of_data ht x hx hw
  have hc : ∀ a, x⁻¹ * T.incl a * (x⁻¹)⁻¹ = S.incl (points t a) := by
    intro a
    have h : T.incl a = x * S.incl (points t a) * x⁻¹ := by
      unfold EndoscopicTorus.incl
      rw [WeylPoints.onPoints_eq_atGeom,WeylPoints.onPoints_eq_atGeom]
      change atGeom T.geomT a = x * atGeom S.geomT (points t a) * x⁻¹
      rw [htor,WeylPoints.atGeom_comp',WeylPoints.atGeom_comp',inner_apply,points_apply]
    rw [h]; group
  have htw := twist_conjugate (ht.2 T) (ht.2 S) x⁻¹ (by rw [map_inv,hx]) t hc
  obtain ⟨e,he⟩ := norm_iso t htw
  have hr : T.geomT ≫ (inner x).inv = CommGroupScheme.groupHom t.hom ≫ S.geomT := by
    rw [Iso.comp_inv_eq,Category.assoc,htor]
  let B : Frame T S := ⟨t,e,htw,he,pairs_iff L.quasiSplit.isConnectedReductive T.R.t S.R.t t
    (inner x).symm hr⟩
  exact ⟨T,B,B.carries _ hc⟩

theorem ambient_frame [NumberField F] (ht : EndoscopicPairStatement.{u}) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ (T : EndoscopicTorus L) (B : Frame T S), T.Carries S x⁻¹ (points B.e) :=
  ambient_frame_of_data (torusData_of_pair ht) x hx hw

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
