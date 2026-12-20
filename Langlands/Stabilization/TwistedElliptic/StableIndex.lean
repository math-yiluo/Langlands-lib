import Langlands.Stabilization.TwistedElliptic.StableConjugacy

/-! # The two centralizer indices

Labesse III.1.3. The quotient of rational points and the fixed points of
the geometric quotient are counted separately.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy QuotientIntegration

universe u

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Locally constant left cocycles with values in the geometric points. -/
abbrev GaloisZ1 (G : GroupScheme (Spec (CommRingCat.of F))) :=
  {z : TwistedConjugacy.Cocycle (Gal F) (Geom G) // IsLocallyConstant z.val}

/-- Continuous nonabelian degree-one cohomology for discrete geometric points. -/
abbrev GaloisH1 (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Quotient (Setoid.comap (fun z : GaloisZ1 G => z.val)
    (TwistedConjugacy.cohomologySetoid (Gal F) (Geom G)))

namespace GaloisH1

/-- The distinguished class. -/
def neutral (G : GroupScheme (Spec (CommRingCat.of F))) : GaloisH1 G :=
  Quotient.mk _ ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩

/-- A morphism of groups over the base field, evaluated on geometric points. -/
def onPoints (f : G ⟶ H) : Geom G →* Geom H :=
  G.affinePointsTarget f (CommAlgCat.of F (AlgebraicClosure F))

theorem onPoints_smul (f : G ⟶ H) (σ : Gal F) (x : Geom G) :
    onPoints f (σ • x) = σ • onPoints f x :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom σ.toAlgHom)).symm x

/-- Postcomposition with the morphism on geometric points. -/
def push (f : G ⟶ H) (z : GaloisZ1 G) : GaloisZ1 H :=
  ⟨⟨onPoints f ∘ z.val.val, fun σ τ => by
      simp only [Function.comp_apply, z.val.property, map_mul, onPoints_smul]⟩,
    z.property.comp (onPoints f)⟩

/-- The induced map of pointed sets. -/
def map (f : G ⟶ H) : GaloisH1 G → GaloisH1 H :=
  Quotient.map (push f) (by
    rintro z t ⟨a, ha⟩
    refine ⟨onPoints f a, fun σ => ?_⟩
    change onPoints f (t.val.val σ) =
      (onPoints f a)⁻¹ * onPoints f (z.val.val σ) * σ • onPoints f a
    rw [ha σ, map_mul, map_mul, map_inv, onPoints_smul])

/-- Fibre over the distinguished class. -/
abbrev Kernel (f : G ⟶ H) := {k : GaloisH1 G // map f k = neutral H}

end GaloisH1

namespace Centralizer

open SimultaneousTransfer

variable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- The inclusion `I_p → G_p`. -/
def intoFull : stable hG θ p ⟶ (full hG θ p).group :=
  AffineHomImage.inclusion (multiplication hG θ p)

/-- The kernel of the inclusion on pointed cohomology sets. -/
abbrev IndexKernel := GaloisH1.Kernel (intoFull hG θ p)

/-- `H⁰(F, I_p \ G_p)` in the ambient quotient. -/
abbrev FixedComponents := {c : FixedCosets hG θ p // InCentralizer hG θ p c}

/-- `I_p(F) \ G_p(F)` in the rational twisted chart. -/
abbrev RationalComponents :=
  LeftQuotient ((stablePoints hG θ p).subgroupOf ((rationalTwist θ).centralizer p))

/-- The cardinality of the cohomological kernel in III.1.3. -/
def j : ℕ := Nat.card (IndexKernel hG θ p)

/-- The number of Galois-fixed geometric cosets in the centralizer. -/
def tildeIota : ℕ := Nat.card (FixedComponents hG θ p)

/-- Specification of the connecting map by the coboundary of each representative. -/
def IsBoundary (d : FixedComponents hG θ p → IndexKernel hG θ p) : Prop :=
  ∀ (c : FixedComponents hG θ p) (x : Geom G), Quotient.mk _ x = c.val.val →
    ∃ z : GaloisZ1 (stable hG θ p), (d c).val = Quotient.mk _ z ∧
      ∀ σ : Gal F, GaloisH1.onPoints (stableι hG θ p) (z.val.val σ) =
        TwistedConjugacy.boundary (Gal F) x σ

end Centralizer

open Centralizer

/-- Labesse III.1.3, with the fibres of the connecting map specified as sets. -/
def StableIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    (∃ d : FixedComponents hG θ p → IndexKernel hG θ p,
      IsBoundary hG θ p d ∧ Function.Surjective d ∧
      ∀ k, Nonempty ({c // d c = k} ≃ RationalComponents hG θ p)) ∧
    0 < tildeIota hG θ p ∧ 0 < j hG θ p ∧
    tildeIota hG θ p = iota hG θ p * j hG θ p ∧
    ∀ q, StablyConjugate hG θ p q → tildeIota hG θ p = tildeIota hG θ q

end Langlands.Stabilization.TwistedElliptic
