import Langlands.Stabilization.Spectral.SharpPoints

/-! # Descent of twisted conjugation modulo the fixed centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open GroupScheme TwistedElliptic

universe u

namespace Sharp

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

private theorem factor {x y : Geom G} (h : quotient θ x = quotient θ y) :
    ∃ z ∈ fixedCenter θ, x = z * y := by
  refine ⟨x * y⁻¹, ?_, (inv_mul_cancel_right x y).symm⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change quotient θ (x * y⁻¹) = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

private theorem same_endpoint (p : rationalPoints G) {x y : Geom G}
    (h : quotient θ x = quotient θ y) : endpoint θ p x = endpoint θ p y := by
  obtain ⟨z, hz, rfl⟩ := factor h
  rw [endpoint, endpoint, map_mul, hz.2, mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (TwistedElliptic.geometricPoint p), Subgroup.mem_center_iff.mp hz.1,
    mul_assoc z, inv_mul_cancel_left, mul_assoc]

private theorem same_commutator {x y x' y' : Geom G}
    (hx : quotient θ x' = quotient θ x) (hy : quotient θ y' = quotient θ y) :
    x' * y' * x'⁻¹ * y'⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := factor hx
  obtain ⟨b, hb, rfl⟩ := factor hy
  have ca := Subgroup.mem_center_iff.mp ha.1
  have cb := Subgroup.mem_center_iff.mp hb.1
  rw [mul_inv_rev, mul_inv_rev, mul_assoc a x, mul_assoc a, ← ca,
    ← mul_assoc _ x⁻¹ a⁻¹, inv_mul_cancel_right, ← mul_assoc x b y, cb x,
    mul_assoc b, mul_assoc b, mul_assoc b, ← cb, ← mul_assoc _ y⁻¹ b⁻¹,
    inv_mul_cancel_right]

private theorem descends [CharZero F] [IsAffine G.X.left] (x : Geom G)
    (h : ∀ σ : Gal F, σ • x = x) : ∃ p : rationalPoints G, geometricPoint p = x := by
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G x).mpr h
  obtain ⟨p, rfl⟩ := (GaloisPointComparison.rationalCoeffEquiv F G).surjective z
  exact ⟨p, hz⟩

private theorem exists_conjugate [CharZero F] [IsAffine G.X.left] (a : Points θ)
    (p : rationalPoints G) : ∃! q, Conjugates θ a p q := by
  obtain ⟨x, hx, he⟩ := a.property
  have hs (σ : Gal F) : σ • endpoint θ p x = endpoint θ p x := by
    refine Eq.trans ?_ (same_endpoint p (hx σ))
    have hp : σ • geometricPoint p = geometricPoint p := GaloisPoint.conjugate_extend _ _ _ σ _
    rw [endpoint, endpoint, smul_mul', smul_mul', smul_inv', hp]
    exact congrArg (fun z => (σ • x)⁻¹ * geometricPoint p * z)
      (DFunLike.congr_fun (G.affinePointsTarget_naturality θ.hom (CommAlgCat.ofHom σ.toAlgHom)) x)
  obtain ⟨q, hq⟩ := descends _ hs
  refine ⟨q, fun y hy => (same_endpoint p (hy.trans he.symm)).trans hq.symm, ?_⟩
  intro r hr
  exact (GaloisPointComparison.rationalCoeffEquiv F G).injective
    (GaloisPoint.extend_injective F (AlgebraicClosure F) G ((hr x he).symm.trans hq.symm))

private theorem mul_conjugates {a b : Points θ} {p q r : rationalPoints G}
    (ha : Conjugates θ a p q) (hb : Conjugates θ b q r) : Conjugates θ (a * b) p r := by
  obtain ⟨x, _, hx⟩ := a.property
  obtain ⟨y, _, hy⟩ := b.property
  intro z hz
  have he : quotient θ z = quotient θ (x * y) := by rw [map_mul, hx, hy, hz]; rfl
  rw [same_endpoint p he, ← hb y hy, endpoint, endpoint, ← ha x hx, endpoint,
    mul_inv_rev, map_mul]
  simp only [mul_assoc]

private theorem commutator_mem [CharZero F] [IsAffine G.X.left] (a b : Points θ) :
    a * b * a⁻¹ * b⁻¹ ∈ (rational θ).range := by
  obtain ⟨x, hx, he⟩ := a.property
  obtain ⟨y, hy, hf⟩ := b.property
  have hs (σ : Gal F) : σ • (x * y * x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ := by
    simp only [smul_mul', smul_inv']
    exact same_commutator (hx σ) (hy σ)
  obtain ⟨p, hp⟩ := descends _ hs
  refine ⟨p, Subtype.ext ?_⟩
  change quotient θ (geometricPoint p) = a.val * b.val * a.val⁻¹ * b.val⁻¹
  rw [hp, map_mul, map_mul, map_mul, map_inv, map_inv, he, hf]

end Sharp

theorem sharpPoints : SharpPointsStatement.{u} := by
  intro F _ _ G _ θ
  refine ⟨Sharp.exists_conjugate, ?_, fun _ _ _ _ _ => Sharp.mul_conjugates, Sharp.commutator_mem⟩
  intro p x hx
  have he : Sharp.quotient θ x = Sharp.quotient θ 1 := hx.trans (map_one _).symm
  rw [Sharp.same_endpoint p he, endpoint, inv_one, one_mul, map_one, mul_one]

end Langlands.Stabilization.Spectral
