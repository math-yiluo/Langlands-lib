import Langlands.Global.AdelicSpectralTransformSpaces

/-! # Right translations of continuous normalized inducing sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

/-- Faithful restriction and norm-continuous isometric right translation for continuous
sections in the half-modulus convention. No finiteness condition under `K` is imposed. -/
def InducedSectionNormStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    [IsClosedImmersion (iU ≫ p).hom.hom.left] (π : P ⟶ M),
    IsConnectedReductive G → IsParabolicSubgroup p → IsRationalLeviSubgroup l →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsIso (subgroupMultiplication l iU) →
    l ≫ π = 𝟙 M →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure],
      IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ),
      Continuous β → HasCompactSupport β → (∀ z, 0 ≤ β z) → (∫ z, β z) = 1 →
    ∀ φ : AdelicGroupPoints F G → ℂ, Continuous φ →
      IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ →
      IsSplitComponentEquivariant p l φ →
    let μI := inducedL2Measure K hK.isCompact l μM e β
    let f := fun y : AdelicGroupPoints F G => inducedRestriction K p l (fun g => φ (g * y))
    MemLp (inducedRestriction K p l φ) 2 μI →
      ((inducedRestriction K p l φ =ᵐ[μI] 0) → φ = 0) ∧
      (∀ y, eLpNorm (f y) 2 μI = eLpNorm (inducedRestriction K p l φ) 2 μI) ∧
      ∃ h : ∀ y, MemLp (f y) 2 μI, Continuous (fun y => (h y).toLp (f y))

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
