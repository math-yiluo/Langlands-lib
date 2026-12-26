import Langlands.Stabilization.TwistedElliptic.InducedTransport

/-! # Transport before eliminating the stable torus -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport

open Additive

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}
    (φ : D.Transport E) {Q : Type u} [CommGroup Q]
    (ρ : Γ →* Monoid.End Q) (r : D.B →* Q) (v : Q →* D.C)

/-- An extension of the first correction to the ambient torus of an
unreduced square. The homomorphisms include the action of `σ` on their input. -/
structure ToralExtension where
  Z : Γ → Q →* E.A
  lc : ∀ t, IsLocallyConstant fun σ => Z σ t
  restrict : ∀ σ b, Z σ (r b) = φ.U σ b
  second : ∀ σ τ t, E.α σ (Z τ t) = Z (σ * τ) t / (φ.W σ τ (v t) * Z σ (ρ τ t))

namespace ToralExtension

variable {φ ρ r v} (K : φ.ToralExtension ρ r v)

/-- Formulas at a factorization with ambient toral part `t` and stable toral
parts `s`. The two triples are in the reduced complexes. -/
structure Matches (s : Γ → Q) (t : Q) (x : D.Triples) (y : E.Triples) : Prop where
  last : x.2.2 = v t
  toral : ∀ σ, s σ * ρ σ t = r (x.2.1 σ) * t
  stable : ∀ σ τ, y.1 (σ, τ) = φ.a (x.1 (σ, τ)) * K.Z σ (s τ)
  ambient : ∀ σ, y.2.1 σ = φ.b (x.2.1 σ) * E.f (K.Z σ t) * φ.V σ (v t)
  quotient : y.2.2 = φ.c (v t)

variable {K} {s : Γ → Q} {t : Q} {x : D.Triples} {y : E.Triples}

/-- Eliminating the stable torus changes the transferred triple by the
boundary of the degree `-1` cochain `(σ ↦ Z σ t, 1)`. -/
theorem Matches.boundary (h : K.Matches s t x y) :
    E.boundary (⟨fun σ => K.Z σ t, K.lc t⟩, 1) = (φ.triples x)⁻¹ * y := by
  ext p
  · rcases p with ⟨σ, τ⟩
    have hs : K.Z σ (s τ) = φ.U σ (x.2.1 τ) * K.Z σ t / K.Z σ (ρ τ t) := by
      apply eq_div_of_mul_eq'
      rw [← map_mul, h.toral, map_mul, K.restrict]
    simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      h.stable, h.last, K.second, hs]
    apply ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv,
      Pi.mul_apply, Pi.inv_apply, map_one, h.ambient, h.last]
    apply ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.snd_mul, Prod.snd_inv, map_one, h.quotient, h.last, inv_mul_cancel]

theorem Matches.onH0 (h : K.Matches s t x y) (hx : x ∈ D.cycles) (hy : y ∈ E.cycles) :
    φ.onH0 (D.classOf ⟨x, hx⟩) = E.classOf ⟨y, hy⟩ := by
  change (QuotientGroup.mk (φ.cycles ⟨x, hx⟩) : E.H0) = QuotientGroup.mk ⟨y, hy⟩
  rw [QuotientGroup.eq]
  exact ⟨_, h.boundary⟩

end ToralExtension

end Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport
