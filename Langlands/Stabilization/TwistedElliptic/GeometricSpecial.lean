import Langlands.Stabilization.TwistedElliptic.SpecialPrenormMatrix
import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Special points in a geometric twisted orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer SpecialPrenormInner

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- A special point occurs in the geometric orbit. This condition puts no
compatibility requirement on the cochain of the conjugating element. -/
def TwistedInnerForm.GeometricallySpecial (D : TwistedInnerForm θ L) (p : rationalPoints G) : Prop :=
  ∃ x : Geom L.group, D.IsSpecialPoint (D.translate x (geometricPoint p))

namespace SpecialPrenormObstruction

variable (hG : IsConnectedReductive G) (p : rationalPoints G) (D : TwistedInnerForm θ L)

private theorem descent_difference (x : Geom L.group) (A : LPair D)
    (hx : D.translate x (geometricPoint p) = A.point) (σ : Gal F) (t : Geom G)
    (ht : geomIso (transport D x) t = D.translatedCochain x σ * (A.a σ)⁻¹) :
    t ∈ geomFull hG θ p := by
  let B := geomChart L.twist
  have htr := (D.descent_step σ (geometricPoint p) x).mpr
    (congrArg D.phi (StableIndexCount.geometricPoint_smul σ p))
  rw [hx] at htr
  have he : B.conj (D.translatedCochain x σ) A.point = B.conj (A.a σ) A.point :=
    mul_left_cancel (htr.symm.trans (A.descent σ))
  have hu : B.conj (geomIso (transport D x) t) A.point = A.point := by
    rw [ht,B.conj_mul,he,← B.conj_mul,mul_inv_cancel]
    exact (B.centralizer A.point).one_mem
  rw [← hx, TwistedInnerForm.translate, geomIso_transport] at hu
  change B.conj _ (B.conj x⁻¹ _) = B.conj x⁻¹ _ at hu
  rw [← B.conj_mul, ← mul_assoc, inv_mul_cancel_left, B.conj_mul] at hu
  apply (StableIndexCount.mem_geomFull_iff hG θ p t).mpr
  apply D.phi_injective
  rw [PrenormTransport.phi_endpoint p D]
  have hc := congrArg (B.conj x) hu
  simp only [← B.conj_mul x⁻¹ x, inv_mul_cancel] at hc
  simpa only [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one] using hc

/-- At a geometric special point the transported discrepancy is a product
of a member of the full centralizer and an element commuting with the stable one. -/
theorem geometric_factor (hp : D.GeometricallySpecial p) (σ : Gal F) :
    ∃ (x : Geom L.group) (d z : Geom G), d ∈ geomFull hG θ p ∧
      (∀ t ∈ geomStable hG θ p, z * t = t * z) ∧
      geomIso (transport D x) (d * z) = D.translatedCochain x σ := by
  obtain ⟨x,A,hx,hA⟩ := hp
  obtain ⟨b,hb,hbt⟩ := hA.2 σ
  let e := geomIso (transport D x)
  obtain ⟨m,hm⟩ := e.surjective (A.a σ)
  obtain ⟨c,hc⟩ := e.surjective b
  obtain ⟨w,hw⟩ := e.surjective (D.translatedCochain x σ)
  have hcw : c ∈ geomStable hG θ p :=
    (mem_geomStable_iff_mem_I hG p D hx.symm c).mpr (hc.symm ▸ hb)
  have hd : w * m⁻¹ ∈ geomFull hG θ p := by
    apply descent_difference hG p D x A hx.symm σ
    change e (w * m⁻¹) = _
    rw [map_mul, map_inv, hw, hm]
  refine ⟨x, w * m⁻¹ * c, c⁻¹ * m, (geomFull hG θ p).mul_mem hd
    (StableIndexCount.geomStable_le_geomFull hG θ p hcw), ?_, ?_⟩
  · intro t ht
    have he : m * t * m⁻¹ = c * t * c⁻¹ := by
      apply e.injective
      simp only [map_mul, map_inv, hm, hc]
      exact hbt _ ((mem_geomStable_iff_mem_I hG p D hx.symm t).mp ht)
    calc c⁻¹ * m * t = c⁻¹ * (m * t * m⁻¹) * m := by group
         _ = c⁻¹ * (c * t * c⁻¹) * m := by rw [he]
         _ = t * (c⁻¹ * m) := by group
  · rw [show w * m⁻¹ * c * (c⁻¹ * m) = w by group]
    exact hw

/-- The norm obstruction on a geometric orbit uses the full centralizer. -/
theorem full_norm_mem (σ : Gal F) (hσ : σ * σ = 1)
    (hn : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) →
      (∀ d ∈ geomFull hG θ p, z * d = d * z) ∧ (σ • z) * z ∈ geomFull hG θ p)
    (hp : D.GeometricallySpecial p) :
    (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) ∈ geomFull hG θ p := by
  obtain ⟨x,d,z,hd,hz,he⟩ := geometric_factor hG p D hp σ
  obtain ⟨hcomm,hm⟩ := hn z hz
  have hdσ : σ • d ∈ geomFull hG θ p := by
    obtain ⟨b,rfl⟩ := (StableIndexCount.mem_geomFull_range hG θ p d).mp hd
    exact (StableIndexCount.mem_geomFull_range hG θ p _).mpr ⟨σ • b, GaloisH1.onPoints_smul _ σ b⟩
  rw [← norm_transport D x σ hσ _ he, MulEquiv.symm_apply_apply, smul_mul', ← hcomm d hd,
    mul_assoc, ← mul_assoc (σ • z)]
  exact (geomFull hG θ p).mul_mem hdσ ((geomFull hG θ p).mul_mem hm hd)

open private stable_matrices scalar_of_stable scalar_norm_mem bar_fourth
  scalar_not_mem origin_norm origin from
  Langlands.Stabilization.TwistedElliptic.SpecialPrenormMatrix

variable {k : Type v} [Field k] [CharZero k] [IsAlgClosed k]
local notation "Mat" => Matrix (Fin 4) (Fin 4) k

/-- In the degree-four unitary example even the geometric orbit avoids
the special locus. No connectedness assumption on the full centralizer is needed. -/
theorem unitary_geometric_obstruction
    (σ : Gal F) (hσ : σ * σ = 1) (ρ : Geom G →* Mat)
    (bar : k →+* k) (a : k) (ha : a ^ 4 = -1) (hb : bar a * a = 1)
    (hi : Function.Injective ρ) (hdet : ∀ t, (ρ t).det = 1)
    (hsurj : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hgal : ∀ t, ρ (σ • t) * diagonal ![1, 1, 1, -1] * ((ρ t).map bar)ᵀ = diagonal ![1, 1, 1, -1])
    (horig : ρ ((geomIso D.groupIso).symm (D.u σ)) =
      !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0])
    (hfull : ∀ t, t ∈ geomFull hG θ p ↔
      ρ t * diagonal ![1, 1, 1, -1] * (ρ t)ᵀ = diagonal ![1, 1, 1, -1]) :
    ¬ D.GeometricallySpecial p := by
  obtain ⟨h₁,h₂,h₃⟩ := stable_matrices hG θ p ρ a ha hsurj hfull
  intro hp
  have hm := full_norm_mem hG p D σ hσ (fun z hz => by
    obtain ⟨c, hcz, hc4⟩ := scalar_of_stable hG θ p ρ a ha hdet h₁ h₂ h₃ z hz
    constructor
    · intro d _
      apply hi
      rw [map_mul, map_mul, hcz, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    · exact (hfull _).mpr (scalar_norm_mem ρ z (σ • z) bar (hgal z) c hcz hc4
        (bar_fourth bar a ha hb c hc4))) hp
  let g := (geomIso D.groupIso).symm (D.u σ)
  have he : (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) = (σ • g) * g := by
    apply (geomIso D.groupIso).injective
    rw [MulEquiv.apply_symm_apply, map_mul, D.group_descent, show geomIso D.groupIso g = D.u σ
      from MulEquiv.apply_symm_apply _ _, inv_mul_cancel_right]
  rw [he] at hm
  have hg := hgal g
  change ρ g = origin a at horig
  rw [horig] at hg
  refine scalar_not_mem ρ _ a ha ?_ ((hfull _).mp hm)
  rw [map_mul, horig, origin_norm bar a hb _ hg]

end SpecialPrenormObstruction
end Langlands.Stabilization.TwistedElliptic
