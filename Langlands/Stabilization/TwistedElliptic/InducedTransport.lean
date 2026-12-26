import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Homotopies of cochain transports and transports induced by alignments -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GaloisH1

universe u

namespace CoeffComplex.Transport

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}

/-- A homotopy from `φ` to `ψ`: maps `H : B → A'` and `K : C → B'` lowering
degree by one, and a locally constant family `L σ : C → A'` lowering degree
by two, which change the six maps of `φ` into those of `ψ`. -/
structure Homotopy (φ ψ : D.Transport E) where
  H : D.B →* E.A
  K : D.C →* E.B
  L : Γ → D.C →* E.A
  lcL : ∀ z, IsLocallyConstant fun σ => L σ z
  eqA : ∀ x, ψ.a x = φ.a x * H (D.f x)
  eqB : ∀ y, ψ.b y = φ.b y * E.f (H y) * K (D.g y)
  eqC : ∀ z, ψ.c z = φ.c z * E.g (K z)
  eqU : ∀ σ y, ψ.U σ y = φ.U σ y * E.α σ (H y) / H (D.β σ y) * L σ (D.g y)
  eqV : ∀ σ z, ψ.V σ z = φ.V σ z * E.β σ (K z) / K (D.γ σ z) / E.f (L σ z)
  eqW : ∀ σ τ z, ψ.W σ τ z =
    φ.W σ τ z * L (σ * τ) z / (E.α σ (L τ z) * L σ (D.γ τ z))

/-- On a cycle `(x,y,z)` the two corrected triples differ by the boundary of
`(σ ↦ H(y σ) / L σ z, K z)`, so homotopic transports agree on classes. -/
theorem Homotopy.onH0_eq {φ ψ : D.Transport E} (h : φ.Homotopy ψ) : φ.onH0 = ψ.onH0 := by
  ext x
  change (QuotientGroup.mk (φ.cycles x) : E.H0) = QuotientGroup.mk (ψ.cycles x)
  rw [QuotientGroup.eq]
  obtain ⟨⟨a, b, c⟩, hx⟩ := x
  have hx' : D.IsCycle (a, b, c) := hx
  obtain ⟨-, hb, -, db, dc⟩ := hx'
  change ∃ y, E.boundary y = (φ.triples (a, b, c))⁻¹ * ψ.triples (a, b, c)
  refine ⟨(⟨fun σ => h.H (b σ) / h.L σ c, (hb.comp h.H).div (h.lcL c)⟩, h.K c), ?_⟩
  ext p
  · rcases p with ⟨σ, τ⟩
    have hf : D.f (a (σ, τ)) = D.β σ (b τ) * b σ / b (σ * τ) :=
      eq_div_of_mul_eq' (db σ τ).symm
    simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      h.eqA, h.eqU, h.eqW, dc, hf, map_mul, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv,
      Pi.mul_apply, Pi.inv_apply, h.eqB, h.eqV, dc, map_mul, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.snd_mul, Prod.snd_inv, h.eqC]
    group

end CoeffComplex.Transport

namespace TorusResolution

/-- Every alignment with a correction induces a transport of the complexes of
class groups. -/
def InducedTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} (R : TorusResolution i) (S : TorusResolution j)
    (e : Geom G → Geom H) (A : R.Alignment S e) (B : A.Correction),
    ∃ φ : R.tori.classes.Transport S.tori.classes, A.Induces B φ

/-- A transport induced by an alignment and a correction is bijective on
degree-zero classes. -/
def InducedBijectiveStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} (R : TorusResolution i) (S : TorusResolution j)
    (e : Geom G → Geom H) (A : R.Alignment S e) (B : A.Correction)
    (φ : R.tori.classes.Transport S.tori.classes),
    A.Induces B φ → Function.Bijective φ.onH0

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
