import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner

/-! # A necessary condition for a special prenorm at a Galois involution -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer SpecialPrenormInner

universe u

namespace SpecialPrenormObstruction

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

omit [CharZero F] in
/-- Transport the translated cochain value back to the original group.
The product of its Galois conjugate with itself is independent of the transporter. -/
theorem norm_transport (D : TwistedInnerForm θ L) (x : Geom L.group)
    (σ : Gal F) (hσ : σ * σ = 1) (m : Geom G)
    (hm : geomIso (transport D x) m = D.translatedCochain x σ) :
    geomIso D.groupIso ((σ • m) * m) = D.u σ * (σ • D.u σ) := by
  have h : geomIso (transport D x) ((σ • m) * m) =
      x * (D.u σ * (σ • D.u σ)) * x⁻¹ := by
    rw [map_mul, geomIso_transport_smul, hm, TwistedInnerForm.translatedCochain,
      smul_mul', smul_mul', smul_inv', ← mul_smul, hσ, one_smul]
    group
  rw [geomIso_transport] at h
  exact mul_left_cancel (mul_right_cancel h)

/-- If `K` contains both the stable subgroup and every product `σ(z) z`
for `z` centralizing the stable subgroup, specialness forces the product
`u(σ) σ(u(σ))` to lie in the image of `K`. -/
theorem norm_mem (hG : IsConnectedReductive G) (p : rationalPoints G)
    (σ : Gal F) (hσ : σ * σ = 1) (K : Subgroup (Geom G))
    (hK : geomStable hG θ p ≤ K)
    (hn : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → (σ • z) * z ∈ K)
    {q : Geom L.group} (hp : D.SpecialPrenorm p q) :
    (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) ∈ K := by
  obtain ⟨A, -, hA, x, hx, ha⟩ := hp
  obtain ⟨b, hb, hbt⟩ := hA.2 σ
  obtain ⟨m, hm⟩ := (geomIso (transport D x)).surjective (A.a σ)
  obtain ⟨c, hc⟩ := (geomIso (transport D x)).surjective b
  have hcS : c ∈ geomStable hG θ p :=
    (mem_geomStable_iff_mem_I hG p D hx c).mpr (by rw [hc]; exact hb)
  have hz : ∀ t ∈ geomStable hG θ p, c⁻¹ * m * t = t * (c⁻¹ * m) := by
    intro t ht
    have he : m * t * m⁻¹ = c * t * c⁻¹ := by
      apply (geomIso (transport D x)).injective
      simp only [map_mul, map_inv, hm, hc]
      exact hbt _ ((mem_geomStable_iff_mem_I hG p D hx t).mp ht)
    calc c⁻¹ * m * t = c⁻¹ * (m * t * m⁻¹) * m := by group
      _ = c⁻¹ * (c * t * c⁻¹) * m := by rw [he]
      _ = t * (c⁻¹ * m) := by group
  have hnorm := norm_transport D x σ hσ m (by rw [ha, hm])
  rw [← hnorm, MulEquiv.symm_apply_apply]
  have hcσ := StableIndexCount.smul_mem_geomStable hG θ p hcS σ
  have heq : (σ • m) * m = (σ • c) * ((σ • (c⁻¹ * m)) * (c⁻¹ * m)) * c := by
    rw [mul_assoc _ _ c, mul_assoc _ _ c, hz c hcS, smul_mul', smul_inv']
    group
  rw [heq]
  exact K.mul_mem (K.mul_mem (hK hcσ) (hn _ hz)) (hK hcS)

/-- Failure of the norm condition at one rational quasi-semisimple point
contradicts the singular existence assertion of III.4.9. -/
theorem not_specialPrenormStatement (hG : IsConnectedReductive G) (p : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) (D : TwistedInnerForm θ L)
    (σ : Gal F) (hσ : σ * σ = 1) (K : Subgroup (Geom G))
    (hK : geomStable hG θ p ≤ K)
    (hn : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → (σ • z) * z ∈ K)
    (hu : (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) ∉ K) :
    ¬ SpecialPrenormStatement.{u} := by
  intro h
  obtain ⟨q, hq, -⟩ := ((h hG θ L D).2 p hp).1.1
  exact hu (norm_mem hG p σ hσ K hK hn hq)

end SpecialPrenormObstruction

end Langlands.Stabilization.TwistedElliptic
