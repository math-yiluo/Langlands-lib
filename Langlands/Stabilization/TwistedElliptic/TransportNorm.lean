import Langlands.Stabilization.TwistedElliptic.CochainTransport

/-! # Transport of a norm in the last term of a complex -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport

universe u

set_option autoImplicit false

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G] [Fintype G]
  {D E : CoeffComplex Γ} (φ : D.Transport E)
  (q : Γ →* G) (s : G → Γ) (hs : ∀ g, q (s g) = g)

omit [TopologicalSpace Γ] in
include hs in
private theorem shifted_product {M : Type u} [CommMonoid M] (f : Γ → M)
    (hf : ∀ σ τ, q σ = q τ → f σ = f τ) (ρ : Γ) :
    ∏ g, f (ρ * s g) = ∏ g, f (s g) := by
  refine Fintype.prod_equiv (Equiv.mulLeft (q ρ)) _ _ fun g => hf _ _ ?_
  change q (ρ * s g) = q (s (q ρ * g))
  rw [map_mul, hs, hs]

omit [Group G] in
private theorem lc_product (z : D.C) :
    IsLocallyConstant fun σ => ∏ g, φ.W σ (s g) z := by
  classical
  suffices ∀ t : Finset G, IsLocallyConstant fun σ => ∏ g ∈ t, φ.W σ (s g) z from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const _
  | @insert g t hg ih =>
    simp only [Finset.prod_insert hg]
    exact ((φ.lcW z).comp_continuous (continuous_id.prodMk (continuous_const (y := s g)))).mul ih

include hs in
/-- Transport carries an edge represented by the norm of `z` to the edge of the norm
of `c z` when the two corrections at `z` factor in their last index through `q`. -/
theorem onH0_norm {P Q : Type u} [CommGroup P] [CommGroup Q]
    (i : P →* D.C) (hi : ∀ σ x, D.γ σ (i x) = i x)
    (j : Q →* E.C) (hj : ∀ σ x, E.γ σ (j x) = j x)
    (z : D.C) (hV : ∀ τ τ', q τ = q τ' → φ.V τ z = φ.V τ' z)
    (hW : ∀ σ τ τ', q τ = q τ' → φ.W σ τ z = φ.W σ τ' z)
    (x : P) (y : Q) (hx : i x = ∏ g, D.γ (s g) z)
    (hy : j y = ∏ g, E.γ (s g) (φ.c z)) :
    φ.onH0 (D.edge i hi x) = E.edge j hj y := by
  let p : LocallyConstant Γ E.A := ⟨fun σ => ∏ g, φ.W σ (s g) z, lc_product φ s z⟩
  let b := ∏ g, φ.V (s g) z
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ∃ d, E.boundary d = φ.triples (1, 1, i x) / (1, 1, j y)
  refine ⟨(p, b⁻¹), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext ⟨σ, ρ⟩
    change E.α σ (p ρ) * p σ / p (σ * ρ) = (φ.a 1 * φ.U σ 1 * φ.W σ ρ (i x)) / 1
    have he := shifted_product q s hs (fun τ => φ.W σ τ z) (hW σ) ρ
    simp only [p, LocallyConstant.coe_mk, hx, map_one, one_mul, div_one, map_prod, φ.actW,
      Finset.prod_div_distrib, Finset.prod_mul_distrib, he]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · funext σ
    change E.f (p σ) * E.β σ b⁻¹ / b⁻¹ = (φ.b 1 * φ.V σ (i x)) / 1
    have he := shifted_product q s hs (fun τ => φ.V τ z) hV σ
    simp only [p, b, LocallyConstant.coe_mk, hx, map_inv, map_one, one_mul, div_one, map_prod,
      φ.actV, Finset.prod_div_distrib, Finset.prod_mul_distrib, he]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · change E.g b⁻¹ = φ.c (i x) / j y
    simp only [b, hx, hy, map_inv, map_prod, φ.actC, Finset.prod_mul_distrib]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel

end Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport
