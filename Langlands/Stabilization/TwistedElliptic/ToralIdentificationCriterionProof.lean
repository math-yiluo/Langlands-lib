import Langlands.Stabilization.TwistedElliptic.ToralIdentificationCriterion
import Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof

/-! # Factoring the adjusted discrepancy at the original representative -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme PrenormTransport

universe u

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ToralIdentification

section Group

variable {M : Type*} [Group M] {I J : Subgroup M} {x y : M}

private theorem move (d : M) (hd : ∀ z, z ∈ I ↔ d * z * d⁻¹ ∈ J)
    (hx : ∃ a ∈ I, ∀ z ∈ I, x * z * x⁻¹ = a * z * a⁻¹) :
    ∃ b ∈ J, ∀ z ∈ J, d * x * d⁻¹ * z * (d * x * d⁻¹)⁻¹ = b * z * b⁻¹ := by
  obtain ⟨a,ha,h⟩ := hx
  refine ⟨_,(hd _).mp ha,fun z hz => ?_⟩
  have hz' : d⁻¹ * z * d ∈ I := (hd _).mpr (by
    rw [show d * (d⁻¹ * z * d) * d⁻¹ = z by group]
    exact hz)
  calc
    _ = d * (x * (d⁻¹ * z * d) * x⁻¹) * d⁻¹ := by group
    _ = _ := by rw [h _ hz']; group

private theorem compose {a b v : M} (ha : a ∈ I) (hb : b ∈ I) (hv : v ∈ I)
    (hx : ∀ z ∈ I, x * z * x⁻¹ = a * z * a⁻¹)
    (hy : ∀ z ∈ I, y * z * y⁻¹ = b * z * b⁻¹) :
    ∃ c ∈ I, ∀ z ∈ I, (x⁻¹ * v⁻¹ * y) * z * (x⁻¹ * v⁻¹ * y)⁻¹ = c * z * c⁻¹ := by
  let c := a⁻¹ * v⁻¹ * b
  have hc : c ∈ I := mul_mem (mul_mem (inv_mem ha) (inv_mem hv)) hb
  refine ⟨c,hc,fun z hz => ?_⟩
  have e := hx _ (I.mul_mem (I.mul_mem hc hz) (I.inv_mem hc))
  calc
    _ = x⁻¹ * (v⁻¹ * (y * z * y⁻¹) * v) * x := by group
    _ = x⁻¹ * (a * (c * z * c⁻¹) * a⁻¹) * x := by rw [hy _ hz]; unfold c; group
    _ = _ := by rw [← e]; group

end Group

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

theorem discrepancy {q y : Geom L.group}
    (h : D.Identifies q ((geomChart L.twist).conj y q) y) (σ : Gal F) :
    ∃ c ∈ L.I q, ∀ z ∈ L.I q,
      ((σ • y) * y⁻¹) * z * ((σ • y) * y⁻¹)⁻¹ = c * z * c⁻¹ := by
  obtain ⟨A,B,hA,hB,hs,ht,hv⟩ := h.2
  have ha := hs.2 σ
  have hb := ht.2 σ
  rw [hA] at ha
  rw [hB] at hb
  obtain ⟨a,hma,hea⟩ := ha
  obtain ⟨b,hmb,heb⟩ := move y (I_conj L q y) hb
  have e := compose hma hmb (hv σ) hea heb
  rw [show (A.a σ)⁻¹ * (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹)⁻¹ * (y * B.a σ * y⁻¹) =
    (σ • y) * y⁻¹ by group] at e
  exact e

private theorem factor {Y : EndoscopicTorus L} {r x : Geom L.group}
    (hr : r ∈ Y.incl.range) (hx : x ∈ Y.incl.range) :
    (∃ c ∈ L.I r, ∀ z ∈ L.I r, x * z * x⁻¹ = c * z * c⁻¹) ↔
      ∃ c ∈ L.I r, c ∈ Y.incl.range ∧ c⁻¹ * x ∈ L.centerJ r := by
  obtain ⟨P,_⟩ := Y.exists_preserved_pair hr
  have hi := specialCentre L r ⟨P⟩
  constructor
  · rintro ⟨c,hc,he⟩
    have hcomm (z) (hz : z ∈ L.I r) : c⁻¹ * x * z = z * (c⁻¹ * x) := by
      calc
        _ = c⁻¹ * (x * z * x⁻¹) * x := by group
        _ = _ := by rw [he z hz]; group
    have hy := Y.mem_range_of_centralizes_I hr hcomm
    refine ⟨c,hc,?_,hi.2.2.1 _ ?_ hcomm⟩
    · have h := Y.incl.range.mul_mem hx (Y.incl.range.inv_mem hy)
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h
      exact h
    · rw [Y.J_eq_sup hr]
      exact (show Y.incl.range ≤ L.I r ⊔ Y.incl.range from le_sup_right) hy
  · rintro ⟨c,hc,_,hz⟩
    refine ⟨c,hc,fun z h => ?_⟩
    have he : z * (c⁻¹ * x) = c⁻¹ * x * z := hz.2 z (hi.1 h)
    calc
      _ = c * (c⁻¹ * x * z) * x⁻¹ := by group
      _ = _ := by rw [← he]; group

omit [NumberField F] in
theorem translated_mem (Y : EndoscopicTorus L) {d q t : Geom L.group}
    (hr : (geomChart L.twist).conj d q ∈ Y.incl.range) (ht : t ∈ Y.incl.range) :
    (geomChart L.twist).conj (d * t) q ∈ Y.incl.range := by
  have he : geomAut L.twist t ∈ Y.incl.range := by
    obtain ⟨a,rfl⟩ := ht
    exact ⟨Y.twist a,(endoscopicTorusGeometric L Y).2.2.1 a⟩
  change (d * t)⁻¹ * q * geomAut L.twist (d * t) ∈ _
  rw [map_mul, show (d * t)⁻¹ * q * (geomAut L.twist d * geomAut L.twist t) =
    t⁻¹ * (d⁻¹ * q * geomAut L.twist d) * geomAut L.twist t by group]
  exact Y.incl.range.mul_mem (Y.incl.range.mul_mem (Y.incl.range.inv_mem ht) hr) he

end ToralIdentification

open ToralIdentification

theorem toralIdentificationCriterion : ToralIdentificationCriterionStatement.{u} := by
  intro F _ _ L G θ D X Y d r hr hd t ht
  have hg (σ : Gal F) : σ • t ∈ Y.incl.range := by
    obtain ⟨a,rfl⟩ := ht
    exact ⟨σ • a,Y.incl_smul σ a⟩
  have he (σ : Gal F) : d⁻¹ * (σ • d) * (σ • t) * t⁻¹ ∈ Y.incl.range :=
    mul_mem (mul_mem (hd σ) (hg σ)) (inv_mem ht)
  constructor
  · intro h σ
    apply (factor hr (he σ)).mp
    have hmem (z) : z ∈ L.I X.point ↔ d⁻¹ * z * (d⁻¹)⁻¹ ∈ L.I r := by
      dsimp only [r]
      rw [I_conj, show d * (d⁻¹ * z * (d⁻¹)⁻¹) * d⁻¹ = z by group]
    have h' := move d⁻¹ hmem (discrepancy h σ)
    rw [smul_mul', show d⁻¹ * ((σ • d * σ • t) * (d * t)⁻¹) * (d⁻¹)⁻¹ =
      d⁻¹ * σ • d * σ • t * t⁻¹ by group] at h'
    exact h'
  · intro h
    apply specialToralTransport X Y _ _ rfl (translated_mem Y hr ht)
    intro σ
    have h' := move d (I_conj L X.point d) ((factor hr (he σ)).mpr (h σ))
    rw [smul_mul', show σ • d * σ • t * (d * t)⁻¹ =
      d * (d⁻¹ * σ • d * σ • t * t⁻¹) * d⁻¹ by group]
    exact h'

end Langlands.Stabilization.TwistedElliptic
