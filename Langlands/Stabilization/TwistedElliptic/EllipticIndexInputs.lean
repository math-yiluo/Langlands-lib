import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Three inputs for the elliptic index and the reduction to them -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- Finiteness of `H¹ab(𝔸_F/F,G)` for a connected reductive group, in the
ambient complex `[Tsc → T]` of any torus resolution (Labesse 2001, p. 425). -/
def AmbientClassFiniteStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ [Smooth I.X.hom] [IsAffineHom I.X.hom] (i : I ⟶ G)
      (R : TorusResolution i), Finite R.AmbientClassH1

/-- For a fixed quasi-semisimple point, the order of the degree-one cokernel
does not depend on the torus resolution (Labesse 2004, I.2 and IV.1). -/
def ResolutionIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R S : TorusResolution (stableι hG θ p), R.d = S.d

/-- Two elliptic points admit resolutions with the same order of the
degree-one cokernel, once each admits a resolution (Labesse 2004, IV.1.3). -/
def EllipticComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p q : rationalPoints G),
    IsElliptic hG θ p → IsElliptic hG θ q →
    Nonempty (TorusResolution (stableι hG θ p)) →
    Nonempty (TorusResolution (stableι hG θ q)) →
      ∃ (R : TorusResolution (stableι hG θ p)) (S : TorusResolution (stableι hG θ q)),
        R.d = S.d

/-- The conjunction of the three inputs. -/
def EllipticIndexInputs : Prop :=
  AmbientClassFiniteStatement.{u} ∧ ResolutionIndexStatement.{u} ∧
    EllipticComparisonStatement.{u}

/-- The three inputs imply `EllipticIndexStatement`. -/
theorem ellipticIndexStatement_of_inputs (h : EllipticIndexInputs.{u}) :
    EllipticIndexStatement.{u} := by
  obtain ⟨hfin, hres, hcmp⟩ := h
  intro F _ _ G hG θ p hp R
  refine ⟨?_, ?_⟩
  · have : Finite R.AmbientClassH1 := hfin hG (stableι hG θ p) R
    exact Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  · intro hpe q hqe S
    obtain ⟨R', S', h⟩ := hcmp hG θ p q hpe hqe ⟨R⟩ ⟨S⟩
    rw [hres hG θ p hp R R', h, hres hG θ q hqe.1 S' S]

end Langlands.Stabilization.TwistedElliptic
