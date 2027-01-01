import Langlands.Stabilization.TwistedElliptic.CorrectedMarking
import Langlands.Stabilization.TwistedElliptic.PrenormExistenceProof
import Langlands.Stabilization.TwistedElliptic.RegularPrenormPair
import Langlands.Stabilization.TwistedElliptic.AdmissibleTorusTransportProof
import Langlands.Stabilization.TwistedElliptic.MarkedAmbientFrame
import Langlands.Stabilization.TwistedElliptic.MWParametersProof
import Langlands.Stabilization.TwistedElliptic.FixedWeylProof

/-! # Simultaneous transport of a preserved torus, a point and its cochain -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Corrected

open GroupScheme Centralizer GaloisH1 Endoscopy.SimultaneousTransfer
open TorusResolution SpecialPrenormInner RegularPrenormPair InnerFormTransport
open EndoscopicTorus WeylPoints

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}

/-- Transport the preserved pair, keeping the full image of the given rational torus. -/
theorem translated_pair (D : TwistedInnerForm θ L) (h : R.HasFixedData (adjointAt θ p.val))
    (x : Geom L.group) :
    ∃ P : L.PreservedPair (D.translate x (geometricPoint p.val)),
      ∀ g, g ∈ L.pairTorus _ P ↔ ∃ s, geomIso (transport D x) (onPoints R.t s) = g := by
  obtain ⟨B, b, ⟨hborel, hmax, f, hf⟩, hb, ht⟩ := h.1
  let q := D.translate x (geometricPoint p.val)
  let e := transport D x
  let c := GroupScheme.baseChange (toAlgebraicClosure F)
  have he : c.map (adjointAt θ p.val).hom ≫ e.hom = e.hom ≫ (L.actionAt q).hom :=
    transport_intertwines D x p.val
  let P : L.PreservedPair q := {
    borel := B
    torus := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj R.T
    b := b ≫ e.hom
    t := c.map R.t ≫ e.hom
    pair := ⟨hborel.comp_iso e, hmax.comp_iso e, f, by rw [← Category.assoc, hf]⟩
    preservesBorel := by
      rw [Category.assoc, ← he, ← Category.assoc]
      exact RationalQuasiSemisimple.range_comp_congr _ hb
    preservesTorus := by
      rw [Category.assoc, ← he, ← Category.assoc]
      exact RationalQuasiSemisimple.range_comp_congr _ ht }
  have heval (s : Geom R.T.toGrp) : geomIso e (onPoints R.t s) = atGeom P.t s := by
    change geomIso e (onPoints R.t s) = atGeom (c.map R.t ≫ e.hom) s
    rw [geomIso_eq_atGeom, onPoints_eq_atGeom, atGeom_comp']
  refine ⟨P, fun g => ?_⟩
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨geomEquiv R.T.toGrp s, by rw [heval, atGeom, MulEquiv.symm_apply_apply]; rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (heval s).symm⟩

/-- Toral descent of the cochain makes the image torus Galois stable. -/
private theorem stable_image {x q : Geom L.group} (P : L.PreservedPair q)
    (hr : ∀ g, g ∈ L.pairTorus q P ↔ ∃ s, geomIso (transport D x) (onPoints R.t s) = g)
    (hx : ∀ σ, D.translatedCochain x σ ∈ L.pairTorus q P)
    (σ : Gal F) (g : Geom L.group) : σ • g ∈ L.pairTorus q P ↔ g ∈ L.pairTorus q P := by
  have aux (τ : Gal F) {u : Geom L.group} (hu : u ∈ L.pairTorus q P) :
      τ • u ∈ L.pairTorus q P := by
    obtain ⟨s, rfl⟩ := (hr _).mp hu
    have hs := (hr _).mpr ⟨τ • s, rfl⟩
    rw [onPoints_smul, geomIso_transport_smul] at hs
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (L.pairTorus q P).mul_mem ((L.pairTorus q P).mul_mem
        ((L.pairTorus q P).inv_mem (hx τ)) hs) (hx τ)
  exact ⟨fun h => by simpa only [inv_smul_smul] using aux σ⁻¹ h, aux σ⟩

open private PreservedPairTransport.discrepancy from
  Langlands.Stabilization.TwistedElliptic.PreservedPairTransportProof

/-- Choose a rational endoscopic torus by correcting the Weyl class of a
conjugation of pairs. The cochain can be any torus-valued descent cochain. -/
private theorem correct_pair (D : TwistedInnerForm θ L) {q : Geom L.group}
    (P : L.PreservedPair q) {a : Gal F → Geom L.group} (hd : D.Descent q a)
    (ha : ∀ σ, a σ ∈ L.pairTorus q P)
    (hp : ∀ (σ : Gal F) g, σ • g ∈ L.pairTorus q P ↔ g ∈ L.pairTorus q P) :
    ∃ (T : EndoscopicTorus L) (d : Geom L.group), d⁻¹ * q * geomAut L.twist d ∈ T.incl.range ∧
      (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ T.incl.range) ∧
      ∀ z, d * z * d⁻¹ ∈ L.pairTorus q P ↔ z ∈ T.incl.range := by
  obtain ⟨J⟩ := (mwParameters L).1
  obtain ⟨y, hr, hy⟩ := PreservedPairTransport.conjugate P J.P
  rw [← J.torus] at hr hy
  have hq (σ : Gal F) : q * (σ • q)⁻¹ ∈ L.pairTorus q P := by
    have hz := (hy _).mpr (J.T.mem_incl_range_of_central _ (D.z_central σ))
    rw [← (commute_of_isCentralPoint (D.z_central σ) y).eq, mul_inv_cancel_right] at hz
    have e : q * (σ • q)⁻¹ = geomIso (L.actionAt q) (a σ)⁻¹ * a σ * (D.z σ)⁻¹ := by
      rw [hd σ, geomIso_actionAt]
      change q * (D.z σ * ((a σ)⁻¹ * q * geomAut L.twist (a σ)))⁻¹ = _
      rw [map_inv]
      group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (actionAt_mem_pairTorus q P (Subgroup.inv_mem _ (ha σ))) (ha σ)) (Subgroup.inv_mem _ hz)
  have hn (σ : Gal F) := PreservedPairTransport.discrepancy (geomAut L.twist) _ _ q y σ (smul_geomAut L.twist σ y)
    (hp σ) (AdmissibleTransport.smul_range J.T.R.t σ) (hq σ) hr hy
  obtain ⟨b, hb, hc⟩ := fixedWeylCorrection fixedWeyl J.T J.geometric y hn
  have hw (σ : Gal F) : ∃ r, J.T.Carries J.T (b⁻¹ * σ • b) r := by
    obtain ⟨r, hr'⟩ := carries_of_normalizer_class J.geometric (hn σ).1 (hn σ).2
    have h := hr'.trans (carries_refl_of_mem_range (hc σ)).symm
    rw [show (y⁻¹ * σ • y * (σ • b)⁻¹ * b)⁻¹ * (y⁻¹ * σ • y) = b⁻¹ * σ • b by group] at h
    exact ⟨_, h⟩
  obtain ⟨T, B, hB⟩ := MarkedIndex.ambient_frame_of_data
    ⟨endoscopicTorusModel L, endoscopicTorusGeometric L⟩ b hb hw
  have hT (z : Geom L.group) : z ∈ T.incl.range ↔ b⁻¹ * z * b ∈ J.T.incl.range := by
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨u, hu, _⟩ := hB.1 t
      exact ⟨u, by rw [← hu, inv_inv]⟩
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht, _⟩ := hB.2 u
      exact ⟨t, by rw [← ht, hu]; group⟩
  refine ⟨T, y * b⁻¹, (hT _).mpr ?_, fun σ => (hT _).mpr ?_, fun z => ?_⟩
  · rw [map_mul, map_inv, hb, show b⁻¹ * ((y * b⁻¹)⁻¹ * q * (geomAut L.twist y * b⁻¹)) * b =
      y⁻¹ * q * geomAut L.twist y by group]
    exact hr
  · rw [smul_mul', smul_inv', show b⁻¹ * ((y * b⁻¹)⁻¹ * (σ • y * (σ • b)⁻¹)) * b =
      y⁻¹ * σ • y * (σ • b)⁻¹ * b by group]
    exact hc σ
  · rw [hT, ← hy, show y * b⁻¹ * z * (y * b⁻¹)⁻¹ = y * (b⁻¹ * z * b) * y⁻¹ by group]

/-- A single transporter makes both the point and its descent cochain toral,
with exactly the image of the prescribed torus as the endoscopic torus. -/
theorem toral_transport (D : TwistedInnerForm θ L) (h : R.HasFixedData (adjointAt θ p.val)) :
    ∃ (T : EndoscopicTorus L) (x : Geom L.group),
      D.translate x (geometricPoint p.val) ∈ T.incl.range ∧
      (∀ σ, D.translatedCochain x σ ∈ T.incl.range) ∧
      ∀ g, g ∈ T.incl.range ↔ ∃ s, geomIso (transport D x) (onPoints R.t s) = g := by
  obtain ⟨x, hx⟩ := quasiSplitTorusTransfer hG L.quasiSplit D.groupIso D.u D.group_descent R.t R.maxT
  obtain ⟨P, hr⟩ := translated_pair D h x
  have ha (σ : Gal F) : D.translatedCochain x σ ∈ L.pairTorus _ P := by
    obtain ⟨s, hs⟩ := hx σ
    exact (hr _).mpr ⟨s, by rw [geomIso_transport]; exact hs.symm⟩
  have hd := ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p.val) x).mp ⟨p.val, rfl⟩
  obtain ⟨T, d, ht, hc, he⟩ := correct_pair D P hd ha (stable_image P hr ha)
  refine ⟨T, d⁻¹ * x, ?_, ?_, ?_⟩
  · convert ht using 1
    change ((d⁻¹ * x)⁻¹)⁻¹ * D.phi (geometricPoint p.val) * geomAut L.twist (d⁻¹ * x)⁻¹ =
      d⁻¹ * ((x⁻¹)⁻¹ * D.phi (geometricPoint p.val) * geomAut L.twist x⁻¹) * geomAut L.twist d
    rw [mul_inv_rev, inv_inv, map_mul]
    group
  · intro σ
    have hu := (he (d⁻¹ * D.translatedCochain x σ * d)).mp (by
      rw [show d * (d⁻¹ * D.translatedCochain x σ * d) * d⁻¹ = D.translatedCochain x σ by group]
      exact ha σ)
    convert T.incl.range.mul_mem hu (hc σ) using 1
    unfold TwistedInnerForm.translatedCochain
    rw [smul_mul', smul_inv']
    group
  · intro g
    rw [← he, hr]
    apply exists_congr
    intro s
    rw [geomIso_transport, geomIso_transport, show d⁻¹ * x * geomIso D.groupIso (onPoints R.t s) *
      (d⁻¹ * x)⁻¹ = d⁻¹ * (x * geomIso D.groupIso (onPoints R.t s) * x⁻¹) * d by group]
    constructor
    · intro h'
      rw [h']; group
    · intro h'
      rw [← h']; group

end Langlands.Stabilization.TwistedElliptic.Corrected
