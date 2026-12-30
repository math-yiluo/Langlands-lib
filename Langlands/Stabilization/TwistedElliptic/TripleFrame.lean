import Langlands.Stabilization.TwistedElliptic.SpecialTateTransport
import Langlands.Stabilization.TwistedElliptic.MarkedAmbientFrame
import Langlands.Stabilization.TwistedElliptic.MarkedOrbits
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry

/-! # A geometric frame from an alignment of special points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialTate

open GroupScheme GaloisH1 GeometricRoot Adelic TorusResolution MarkedIndex
open EndoscopicTorus (geomTorusMap_comp geomTorusMap_id toTorusX)
open FixedTate (at_comp at_base)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

private def overGeom {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S.toGrp ≅ T.toGrp) : geometric S ≅ geometric T where
  hom := geomTorusMap f.hom
  inv := geomTorusMap f.inv
  hom_inv_id := by rw [← geomTorusMap_comp, f.hom_inv_id, geomTorusMap_id]
  inv_hom_id := by rw [← geomTorusMap_comp, f.inv_hom_id, geomTorusMap_id]

private def commIso {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure S.toGrp ≅ overClosure T.toGrp) : geometric S ≅ geometric T where
  hom := Additive.ofMul f.hom
  inv := Additive.ofMul f.inv
  hom_inv_id := congrArg Additive.ofMul f.hom_inv_id
  inv_hom_id := congrArg Additive.ofMul f.inv_hom_id

private theorem torus_commute (T : EndoscopicTorus L) {q : Geom L.group}
    (hq : q ∈ T.incl.range) (a : T.Points) : q * T.incl a = T.incl a * q := by
  obtain ⟨c,rfl⟩ := hq
  rw [← map_mul, ← map_mul, mul_comm]

private theorem twist_square {T S : EndoscopicTorus L} (ht : T.Geometric) (hs : S.Geometric)
    (t : geometric T.R.T ≅ geometric S.R.T) {y q r : Geom L.group}
    (hq : q ∈ T.incl.range) (hr : r ∈ S.incl.range)
    (hy : (geomChart L.twist).conj y⁻¹ q = r)
    (hc : ∀ a, y * T.incl a * y⁻¹ = S.incl (points t a)) :
    geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom := by
  have he : geomAut L.twist y = r⁻¹ * y * q := by
    change (y⁻¹)⁻¹ * q * geomAut L.twist y⁻¹ = r at hy
    rw [inv_inv, map_inv] at hy
    rw [← hy]; group
  apply WeylPoints.hom_ext_atGeom T.isSplitTorus S.isSplitTorus
  intro a
  rw [at_comp,at_comp]
  change points t (T.twist a) = S.twist (points t a)
  apply hs.1
  rw [hs.2.2.1,← hc a,map_mul,map_mul,map_inv,he,← ht.2.2.1]
  calc
    _ = r⁻¹ * S.incl (points t (T.twist a)) * r := by
      rw [mul_assoc,← torus_commute S hr,inv_mul_cancel_left]
    _ = _ := by
      rw [← hc, mul_assoc (r⁻¹ * y) q, torus_commute T hq]; group

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} (U V : AdmissibleTriple D)
  {x : Geom L.group} (b : U.pair.base.R.Alignment V.pair.base.R (fun z => x⁻¹ * z * x))

/-- The full torus comparison in the coordinates of the triples. -/
def full : geometric U.A.I.T.R.T ≅ geometric V.A.I.T.R.T :=
  overGeom U.alignment.torus ≪≫ commIso b.t ≪≫ (overGeom V.alignment.torus).symm

private theorem full_at (a : U.A.I.T.Points) :
    points (full U V b) a = onPoints V.alignment.torus.inv
      (geomIso b.t (onPoints U.alignment.torus.hom a)) := by
  rw [points_apply]
  change atGeom (CommGroupScheme.groupHom (geomTorusMap U.alignment.torus.hom ≫
    (commIso b.t).hom ≫ geomTorusMap V.alignment.torus.inv)) a = _
  rw [at_comp,at_base,at_comp,at_base]
  rfl

theorem full_conjugation (a : U.A.I.T.Points) :
    onPoints V.pair.base.model.i b.k * x⁻¹ * U.A.I.T.incl a *
      (onPoints V.pair.base.model.i b.k * x⁻¹)⁻¹ = V.A.I.T.incl (points (full U V b) a) := by
  rw [full_at]
  unfold EndoscopicTorus.incl
  have hv : V.alignment.torus.inv ≫ V.A.I.T.R.t = V.pair.base.R.t := by
    change V.alignment.torus.inv ≫ V.A.E.torus.R.t = _
    rw [← V.alignment.overTorus, Iso.inv_hom_id_assoc]
  erw [← StableIndexCount.onPoints_comp V.alignment.torus.inv V.A.I.T.R.t,
    hv,b.ambient,← StableIndexCount.onPoints_comp U.alignment.torus.hom U.pair.base.R.t,
    U.alignment.overTorus]
  change _ = onPoints V.pair.base.model.i b.k * (x⁻¹ * onPoints U.A.I.T.R.t a * x) * _
  group

/-- The special alignment carries both the absolute root pairs and the twist. -/
theorem exists_frame (hy : (geomChart L.twist).conj
    (onPoints V.pair.base.model.i b.k * x⁻¹)⁻¹ U.pair.base.point = V.pair.base.point) :
    ∃ B : Frame U.A.I.T V.A.I.T, B.t = full U V b := by
  let y := onPoints V.pair.base.model.i b.k * x⁻¹
  have ht := twist_square U.A.geometric V.A.geometric (full U V b)
    U.alignment.contains V.alignment.contains hy (full_conjugation U V b)
  obtain ⟨e,he⟩ := norm_iso _ ht
  have h : U.A.I.T.geomT ≫ (inner y).hom =
      CommGroupScheme.groupHom (full U V b).hom ≫ V.A.I.T.geomT := by
    apply hom_ext_geom_reductive U.A.I.T.R.maxT.1.isConnectedReductive_of_fieldSplitting
      L.quasiSplit.isConnectedReductive
    intro a
    rw [WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', inner_apply]
    change y * atGeom ((GroupScheme.baseChange (toAlgebraicClosure F)).map U.A.I.T.R.t) a * y⁻¹ =
      atGeom ((GroupScheme.baseChange (toAlgebraicClosure F)).map V.A.I.T.R.t)
        (points (full U V b) a)
    rw [← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]
    exact full_conjugation U V b a
  exact ⟨⟨full U V b,e,ht,he,pairs_iff L.quasiSplit.isConnectedReductive U.A.I.T.R.t
    V.A.I.T.R.t (full U V b) (inner y) h⟩,rfl⟩

private theorem cover_square : (commIso b.b).hom ≫ geomTorusMap V.pair.base.R.r =
    geomTorusMap U.pair.base.R.r ≫ (commIso b.t).hom := by
  apply WeylPoints.hom_ext_atGeom (FixedTate.split U.pair.base.R.maxTsc.1)
    (FixedTate.split V.pair.base.R.maxT.1)
  intro a
  rw [at_comp,at_comp,at_base,at_base]
  exact b.cover a

private theorem arrow_square : geomTorusMap (arrow U) ≫ geomTorusMap U.pair.base.R.r =
    geomTorusMap U.A.I.T.j ≫ geomTorusMap U.A.I.T.R.r ≫ (overGeom U.alignment.torus).hom := by
  change _ = geomTorusMap U.A.I.T.j ≫ geomTorusMap U.A.I.T.R.r ≫ geomTorusMap U.alignment.torus.hom
  rw [← geomTorusMap_comp, ← geomTorusMap_comp, ← geomTorusMap_comp]
  unfold arrow
  rw [Category.assoc,← U.alignment.square]
  rfl

private theorem cancel_r {ν ν' : X V.pair.base.R.Tsc}
    (h : ν ≫ geomTorusMap V.pair.base.R.r = ν' ≫ geomTorusMap V.pair.base.R.r) : ν = ν' := by
  apply (cancel_mono (overGeom V.alignment.sc).inv).mp
  apply V.A.I.T.r_injective
  have he : (overGeom V.alignment.sc).inv ≫ geomTorusMap V.A.I.T.R.r =
      geomTorusMap V.pair.base.R.r ≫ (overGeom V.alignment.torus).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    change geomTorusMap V.A.E.torus.R.r ≫ geomTorusMap V.alignment.torus.hom =
      geomTorusMap V.alignment.sc.hom ≫ geomTorusMap V.pair.base.R.r
    rw [← geomTorusMap_comp, ← geomTorusMap_comp,V.alignment.square]
  change (ν ≫ _) ≫ geomTorusMap V.A.I.T.R.r = (ν' ≫ _) ≫ geomTorusMap V.A.I.T.R.r
  erw [Category.assoc,Category.assoc,he,← Category.assoc,← Category.assoc,h]

/-- The map of fixed cocharacters from the frame is the one seen by the alignment. -/
theorem move_matches (B : Frame U.A.I.T V.A.I.T) (hB : B.t = full U V b) (ν : X U.A.I.T.Usc) :
    ν ≫ moved U V b = B.move ν ≫ geomTorusMap (arrow V) := by
  have h := B.move_spec ν
  rw [hB] at h
  change B.move ν ≫ geomTorusMap V.A.I.T.j ≫ geomTorusMap V.A.I.T.R.r =
    (ν ≫ geomTorusMap U.A.I.T.j ≫ geomTorusMap U.A.I.T.R.r) ≫ (full U V b).hom at h
  apply cancel_r V
  change (ν ≫ geomTorusMap (arrow U) ≫ (commIso b.b).hom) ≫ geomTorusMap V.pair.base.R.r = _
  rw [Category.assoc,Category.assoc,cover_square,← Category.assoc (geomTorusMap (arrow U)),
    arrow_square, Category.assoc (B.move ν),arrow_square]
  change _ = (B.move ν) ≫ geomTorusMap V.A.I.T.j ≫ geomTorusMap V.A.I.T.R.r ≫
    (overGeom V.alignment.torus).hom
  have h' := congrArg (fun g => g ≫ (overGeom V.alignment.torus).hom) h
  dsimp only [full,Iso.trans_hom,Iso.symm_hom] at h'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h' ⊢
  exact h'.symm

end Langlands.Stabilization.TwistedElliptic.SpecialTate
