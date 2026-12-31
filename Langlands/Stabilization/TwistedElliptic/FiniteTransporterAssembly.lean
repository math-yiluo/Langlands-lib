import Langlands.Stabilization.TwistedElliptic.FiniteTransporterAmbient
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof
import Langlands.Stabilization.TwistedElliptic.SpecialRational

/-! # Realization with unchanged geometric cochains -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TransporterConcrete TransporterAlgebra.Frame

universe u

namespace Enlargement.Factorization

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x y : WidePoints P.H}
  (A : P.Factorization D x)

/-- Admissibility is unchanged if the geometric factor of the discrepancy is
unchanged. Its descent witness can be different from that geometric factor. -/
theorem admissible_of_same_b (B : P.Factorization D y) (hb : B.b = A.b)
    (hx : P.Admissible D x) : P.Admissible D y := by
  obtain ⟨b, hl, hd, hc, h⟩ := hx
  refine ⟨b, hl, hd, hc, fun σ => ?_⟩
  let I := (wideMap P.i).range
  have hk (k : WidePoints R.CI) : wideMap P.stableCover k ∈ I :=
    SubgroupFunctor.mem_range.mp (stableCover_mem P k)
  have hs (s : WidePoints P.S.toGrp) : wideMap P.stableTorus s ∈ I :=
    SubgroupFunctor.mem_range.mp (stableTorus_mem P s)
  have hσ := h σ
  rw [A.discrepancy_eq] at hσ
  have h₀ : (P.constantPoint (b σ))⁻¹ * P.constantPoint (A.b σ) ∈ I := by
    have h₁ := I.mul_mem (I.mul_mem hσ (I.inv_mem (hs (A.s σ)))) (I.inv_mem (hk (A.k σ)))
    simpa only [← mul_assoc, mul_inv_cancel_right] using h₁
  rw [B.discrepancy_eq, hb, ← mul_assoc, ← mul_assoc]
  exact I.mul_mem (I.mul_mem h₀ (hk (B.k σ))) (hs (B.s σ))

set_option maxHeartbeats 1600000 in
/-- The original representative of the finite cycle is realized on the nose. -/
theorem realize_finite_cycle (hin : Inputs P) (hS : L.SemiSpecial q)
    (neutralize : AdelicToralNeutralizationStatement.{u}) (h₁ : A.HasFiniteCoboundaries)
    (hx : P.Admissible D x) (z : R.tori.adelic.Triples) (hz : A.Computes z)
    (c : R.tori.adelic.cycles) (hc : R.TrivialAtInfinity c) :
    ∃ (y : WidePoints P.H) (B : P.Factorization D y), P.Admissible D y ∧
      (∀ v, atInfinity P.H v y = atInfinity P.H v x) ∧ B.Computes (z * c.val) := by
  obtain ⟨a, r, hv, ha, hr, hrInf, he⟩ := P.finite_torus_correction c hc
  obtain ⟨k, hl, hk, hstable⟩ := A.change_stable hin hS neutralize hz.1 hc hr hrInf he
  let Φ := frame hin hS D
  let X := toFact hin hS A
  have hw := (ambient_iff hin hS A _).mpr hz.2.1
  have hcomp : X.Compatible (A.t * a) (A.s * r) (z.2.1 * c.val.2.1) :=
    X.compatible_mul (X.compatible_old hw) he
  obtain ⟨E, hE, hsol⟩ := A.change_ambient hin hS h₁ hz.1 hz.2.1 hc ha hcomp hl hk hstable
  let t := A.t * a
  let y := wideMap P.t t * wideMap P.ambientCover E
  let B : P.Factorization D y := {
    U := A.U, z := A.z, U_cont := A.U_cont, z_cont := A.z_cont
    central := A.central, twist_eq := A.twist_eq
    X := Φ.Ad t E, t := t, point_eq := forward_point (Φ := Φ) t E
    b := A.b, k := k, s := A.s * r
    b_cont := A.b_cont, k_cont := hl, s_cont := A.s_cont.mul hr, centerJ := A.centerJ
    discrepancy_eq := by
      intro σ
      rw [stableTorus_eq]
      exact X.discrepancy_of_ambientCochain (k := k) (E := E) hcomp σ (hsol σ) }
  refine ⟨y, B, A.admissible_of_same_b B rfl hx, ?_, ?_, ?_, ?_⟩
  · intro v
    have hrev : wideMap P.t A.t * wideMap P.ambientCover (Φ.Ad A.t⁻¹ A.X) = x :=
      (reverse_point (Φ := Φ) A.t A.X).trans A.point_eq.symm
    refine Eq.trans ?_ (congrArg (atInfinity P.H v) hrev)
    unfold y t
    rw [map_mul, map_mul (atInfinity P.H v), atInfinity_wideMap,
      atInfinity_wideMap, atInfinity_wideMap,
      atInfinity_wideMap P.ambientCover v (Φ.Ad A.t⁻¹ A.X), hE, map_mul, ha, mul_one]
  · apply (stable_iff hin hS B _).mp
    exact hstable
  · apply (ambient_iff hin hS B _).mp
    intro σ
    exact (X.ambientCochain_iff (k := k) hcomp E σ).mp (hsol σ)
  · change z.2.2 * c.val.2.2 = wideMap P.v (A.t * a)
    rw [map_mul, hv, hz.2.2]
    rfl

end Enlargement.Factorization

end Langlands.Stabilization.TwistedElliptic
