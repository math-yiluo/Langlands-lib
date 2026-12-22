import Langlands.Stabilization.TwistedElliptic.SpecialOrbital

/-! # The bracket on the inner form and the special character sum -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

/-- The linear part `ψ(g)` of the change to quasi-split coordinates. -/
def TwistedInnerForm.linearPart (D : TwistedInnerForm θ L) (g : AdelicGroupPoints F G) :
    WidePoints L.group :=
  D.phiAdelic g * (diagonal L.group D.origin)⁻¹

namespace TorusResolution

variable (R : TorusResolution M.i) (D : TwistedInnerForm θ L)

/-- Abelianization on `G(𝔸)` with values in the ambient torus complex for
`G*`. Compare `ψ(g) uσ` and `uσ σ(ψ(g))` on the simply connected cover. -/
def HasInnerAb (g : AdelicGroupPoints F G) (z : R.AmbientH0) : Prop :=
  ∃ (X : WidePoints R.CG) (t : WidePoints R.T.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) (U : Gal F → Geom R.CG),
    D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t ∧
    IsLocallyConstant U ∧
    (∀ σ : Gal F, IsCentralPoint
      (D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹)) ∧
    (∀ σ : Gal F, ∃ y : WidePoints R.CG,
      LiftedConjugation (R.πG ≫ R.dG) (center L.group) (wideMap R.t t)
        (diagonal R.CG (U σ)) y ∧
      X * y = diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ)) ∧
    ∃ h : (1, w, t) ∈ R.ambient.cycles, R.ambient.classOf ⟨(1, w, t), h⟩ = z

/-- The restriction `[κ*] = ω` evaluated on the original adelic group. -/
def InnerMatches (κ : R.K) (ω : Character G) : Prop :=
  ∀ g z, R.HasInnerAb D g z → R.bracket κ z = ω g

abbrev Fibre (ω : Character G) := {κ : R.K // R.InnerMatches D κ ω}

/-- The annihilator of the full adelic image in relative class cohomology. -/
def K₀ : Subgroup R.K where
  carrier := {χ | ∀ z : R.AdelicH0, χ (R.tori.projection.onH0 z) = 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro χ ψ h k z
    change χ _ * ψ _ = 1
    rw [h z, k z, one_mul]
  inv_mem' := by
    intro χ h z
    change (χ _)⁻¹ = 1
    rw [h z, inv_one]

theorem K₀_le_K₁ : R.K₀ ≤ R.K₁ := fun _ h z => h (R.fromAmbient.onH0 z)

variable {D} {ω : Character G}

theorem innerMatches_mul {κ : R.K} (h : R.InnerMatches D κ ω) (χ : R.K₀) :
    R.InnerMatches D (χ.val * κ) ω := by
  intro g z hz
  change χ.val (R.ambientToClasses z) * R.bracket κ z = ω g
  rw [R.K₀_le_K₁ χ.property z, one_mul, h g z hz]

/-- Translation by any character trivial on adelic classes permutes
the matching characters, including when the fibre is empty. -/
def permute (D : TwistedInnerForm θ L) (ω : Character G) (χ : R.K₀) :
    Equiv.Perm (R.Fibre D ω) where
  toFun κ := ⟨χ.val * κ.val, R.innerMatches_mul κ.property χ⟩
  invFun κ := ⟨χ.val⁻¹ * κ.val, R.innerMatches_mul κ.property χ⁻¹⟩
  left_inv κ := Subtype.ext (inv_mul_cancel_left χ.val κ.val)
  right_inv κ := Subtype.ext (mul_inv_cancel_left χ.val κ.val)

end TorusResolution

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- Right translation of a special transporter by an original adelic point. -/
def RightTranslate (a : P.Space D) (g : AdelicGroupPoints F G) (b : P.Space D) : Prop :=
  ∀ x : WidePoints P.H, Quotient.mk _ x = a.val →
    Quotient.mk _ (x * wideMap P.j (D.linearPart g)) = b.val

namespace Volume

variable {P D} (dx : P.Volume D) (ω : Character G) (f : Test G)

/-- The sum of Proposition V.3.1. -/
def characterSum : ℂ := ∑' κ : R.Fibre D ω, dx.orbital κ.val f

theorem sum_twist (χ : R.K₀) (z : Circle)
    (hχ : ∀ a : P.Space D, χ.val (P.classOf D a) = z) :
    (z : ℂ) * dx.characterSum ω f = dx.characterSum ω f := by
  unfold characterSum
  rw [← tsum_mul_left]
  refine Eq.trans ?_ ((R.permute D ω χ).tsum_eq (fun κ => dx.orbital κ.val f))
  exact tsum_congr fun κ => (dx.orbital_mul χ.val κ.val f z hχ).symm

theorem sum_zero (χ : R.K₀) (z : Circle) (hz : z ≠ 1)
    (hχ : ∀ a : P.Space D, χ.val (P.classOf D a) = z) :
    dx.characterSum ω f = 0 := by
  by_contra hne
  apply hz
  apply Subtype.ext
  apply mul_right_cancel₀ hne
  exact (dx.sum_twist ω f χ z hχ).trans (one_mul _).symm

end Volume
end Enlargement

/-- The inner-form abelianization is a continuous homomorphism and controls
the change in relative class under right translation. -/
def SpecialBracketStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q →
    (∃ b : AdelicGroupPoints F G →ₜ* R.AmbientH0, ∀ g z, R.HasInnerAb D g z ↔ b g = z) ∧
    (∀ κ : R.K, R.InnerMatches D κ 1 → κ ∈ R.K₁) ∧
    ∀ (P : Enlargement M R) (a : P.Space D) (g : AdelicGroupPoints F G),
      (∃! b, P.RightTranslate D a g b) ∧
      ∀ b z, P.RightTranslate D a g b → R.HasInnerAb D g z →
        P.classOf D b = P.classOf D a * R.ambientToClasses z

end Langlands.Stabilization.TwistedElliptic
