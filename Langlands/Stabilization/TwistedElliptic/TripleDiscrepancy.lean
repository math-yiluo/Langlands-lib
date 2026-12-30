import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicIndexReduction
import Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof

/-! # Special cochains and the target-side discrepancy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 PrenormTransport InnerFormTransport Endoscopy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable {T S : EndoscopicTorus L} {x : TwistedElliptic.Geom L.group} {w : T.Target ≃* S.Target}

theorem Carries.galois (h : T.Carries S x w) (σ : Gal F) :
    T.Carries S (σ • x) (((T.gal σ)⁻¹).trans w |>.trans (S.gal σ)) := by
  exact ⟨WeylCorrection.moves_galois h.1 σ, by
    rw [← smul_inv']
    exact WeylCorrection.moves_galois h.2 σ⟩

theorem carries_incl (t : T.Points) : T.Carries T (T.incl t) (.refl _) := by
  simpa using T.carries_one.incl_mul t

end EndoscopicTorus

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L}

namespace AdmissibleTriple

private theorem split_cochain (A : LPair D) (ha : A.Special) (T : EndoscopicTorus L)
    (ht : A.point ∈ T.incl.range) (σ : Gal F) :
    ∃ c ∈ L.I A.point, ∃ t : T.Points, A.a σ = c * T.incl t ∧
      σ • A.point = D.z σ * (geomChart L.twist).conj (T.incl t) A.point := by
  obtain ⟨c,hc,he⟩ := ha.2 σ
  have hm : c⁻¹ * A.a σ ∈ T.incl.range := by
    apply T.mem_range_of_centralizes_I ht
    intro y hy
    calc
      _ = c⁻¹ * (A.a σ * y * (A.a σ)⁻¹) * A.a σ := by group
      _ = _ := by rw [he y hy]; group
  obtain ⟨t,ht⟩ := hm
  have h : A.a σ = c * T.incl t := by rw [ht,mul_inv_cancel_left]
  refine ⟨c,hc,t,h,?_⟩
  rw [A.descent σ,h,TwistedSpace.conj_mul,(specialCentre L _ A.quasiSemisimple).2.1 c hc]

omit [NumberField F] in
private theorem fixes_target {q r x a b : Geom L.group} (σ : Gal F)
    (hq : (geomChart L.twist).conj x q = r)
    (ha : σ • q = D.z σ * (geomChart L.twist).conj a q)
    (hb : σ • r = D.z σ * (geomChart L.twist).conj b r) :
    (geomChart L.twist).conj (x⁻¹ * a * (σ • x) * b⁻¹) r = r := by
  have hinv : (geomChart L.twist).conj x⁻¹ r = q := by
    rw [← hq, ← TwistedSpace.conj_mul, mul_inv_cancel]
    exact ((geomChart L.twist).centralizer q).one_mem
  have eq : (geomChart L.twist).conj (x⁻¹ * a * (σ • x)) r =
      (geomChart L.twist).conj b r := by
    apply mul_left_cancel (a := D.z σ)
    rw [← hb, TwistedSpace.conj_mul, TwistedSpace.conj_mul, hinv, ← hq]
    change D.z σ * ((σ • x)⁻¹ * (a⁻¹ * q * geomAut L.twist a) * geomAut L.twist (σ • x)) =
      σ • (x⁻¹ * q * geomAut L.twist x)
    rw [smul_mul',smul_mul',smul_inv',smul_geomAut,ha]
    change _ = (σ • x)⁻¹ * (D.z σ * (a⁻¹ * q * geomAut L.twist a)) * _
    rw [← mul_assoc (σ • x)⁻¹ (D.z σ),
      ← (InnerFormTransport.commute_of_isCentralPoint (D.z_central σ) (σ • x)⁻¹).eq]
    simp only [mul_assoc]
  rw [TwistedSpace.conj_mul,eq,← TwistedSpace.conj_mul,mul_inv_cancel]
  exact ((geomChart L.twist).centralizer r).one_mem

private theorem cochain_iff {q r x a b c d : Geom L.group} (σ : Gal F)
    (hq : (geomChart L.twist).conj x q = r) (hc : c ∈ L.I q) (hd : d ∈ L.I r) :
    x * (d * b) * (σ • x)⁻¹ * (c * a)⁻¹ ∈ L.I q ↔
      x⁻¹ * a * (σ • x) * b⁻¹ ∈ L.I r := by
  have hd' : x * d * x⁻¹ ∈ L.I q := (I_conj L q x d).mp (hq.symm ▸ hd)
  rw [← hq,I_conj]
  let z := x * (x⁻¹ * a * (σ • x) * b⁻¹) * x⁻¹
  have he : x * (d * b) * (σ • x)⁻¹ * (c * a)⁻¹ = (x * d * x⁻¹) * z⁻¹ * c⁻¹ := by
    dsimp only [z]; group
  rw [he, Subgroup.mul_mem_cancel_right _ (inv_mem hc), Subgroup.mul_mem_cancel_left _ hd',
    Subgroup.inv_mem_iff]

variable (hG : IsConnectedReductive G) (hk : CentralWeylCriterionStatement.{u})
  (U V : AdmissibleTriple D) {x : Geom L.group} {w : U.A.I.TorusMap V.A.I}

include hG hk in
private theorem cochain_iff_discrepancy (hx : U.A.I.T.Carries V.A.I.T x⁻¹ w)
    (hq : (geomChart L.twist).conj x U.pair.base.point = V.pair.base.point)
    (A B : LPair D) (ha : A.point = U.pair.base.point) (hb : B.point = V.pair.base.point)
    (hs : A.Special) (ht : B.Special) (σ : Gal F) :
    x * B.a σ * (σ • x)⁻¹ * (A.a σ)⁻¹ ∈ L.I U.pair.base.point ↔
      U.A.I.discrepancy V.A.I w σ ∈ V.A.centralWeyl V.c := by
  obtain ⟨c,hc,a,ea,da⟩ := split_cochain A hs U.A.I.T (ha.symm ▸ U.alignment.contains) σ
  obtain ⟨d,hd,b,eb,db⟩ := split_cochain B ht V.A.I.T (hb.symm ▸ V.alignment.contains) σ
  rw [ha] at hc da
  rw [hb] at hd db
  rw [ea,eb,cochain_iff σ hq hc hd]
  apply hk hG V _ _ (fixes_target σ hq da db)
  have h := hx.symm.galois σ
  rw [inv_inv] at h
  have hl := ((EndoscopicTorus.carries_incl b).symm.trans h).trans
    ((EndoscopicTorus.carries_incl a).trans hx)
  rw [← mul_assoc] at hl
  exact hl

include hG hk in
/-- Assuming the stable Weyl criterion and twisted conjugacy, discrepancy membership
is equivalent to identification of the special points. -/
theorem identifies_iff_discrepancy (hx : U.A.I.T.Carries V.A.I.T x⁻¹ w)
    (hq : (geomChart L.twist).conj x U.pair.base.point = V.pair.base.point) :
    D.Identifies U.pair.base.point V.pair.base.point x ↔
      ∀ σ, U.A.I.discrepancy V.A.I w σ ∈ V.A.centralWeyl V.c := by
  constructor
  · rintro ⟨-,A,B,ha,hb,hs,ht,he⟩ σ
    exact (cochain_iff_discrepancy hG hk U V hx hq A B ha hb hs ht σ).mp (he σ)
  · intro h
    obtain ⟨A,ha,hs⟩ := U.pair.base.special
    obtain ⟨B,hb,ht⟩ := V.pair.base.special
    exact ⟨hq,A,B,ha,hb,hs,ht,fun σ =>
      (cochain_iff_discrepancy hG hk U V hx hq A B ha hb hs ht σ).mpr (h σ)⟩

end AdmissibleTriple
end Langlands.Stabilization.TwistedElliptic
