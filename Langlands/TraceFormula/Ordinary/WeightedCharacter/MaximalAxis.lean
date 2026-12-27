import Langlands.TraceFormula.Ordinary.WeightedCharacter.TwistLine
import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedPoleProduct
import Langlands.Representation.Plancherel.DynamicOppositeMaximalLeviRegularity

/-! # A transverse parameter for maximal proper parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

open DynamicOppositeStandardIntertwining DynamicOppositeMaximalLeviRegularity

attribute [local instance] fixedPoleTopology in
/-- A generator of the valuation kernel gives an actual linear coordinate
for imaginary twists modulo twists from the ambient group. -/
def TransverseAxis {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    (k : Additive (rationalDiscreteValuationImage H))
    (v : rationalImageImaginaryParameters H) : Prop :=
  (∀ b : Additive (rationalDiscreteValuationImage H),
    rationalValuationImageMap f b.toMul = 1 ↔ ∃ n : ℤ, b = n • k) ∧
  (k ≠ 0 → v.val k = Complex.I) ∧
  ∀ x : unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul),
    let τ := complexTwist H x v
    let ρ := unitaryTwist H x v
    ρ 0 = x ∧
    (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation _ g (τ z)) Set.univ) ∧
    (∀ a, τ (axis a) = unitaryToUnramified H (ρ a)) ∧
    (∀ y, ∃ ξ a, y = rationalUnitaryUnramifiedCharacterRestrict f ξ * ρ a) ∧
    ∀ w : rationalImageImaginaryParameters H, ∃ ξ,
      unitaryTwist H x w 1 =
        rationalUnitaryUnramifiedCharacterRestrict f ξ * ρ (w.val k).im

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

/-- Every cocharacter defining a maximal proper rational parabolic admits
a transverse axis through every unitary base point of its Levi. -/
def MaximalAxisStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G),
    IsMaximalProper χ hG → ∃ k v, TransverseAxis (Dynamic.Affine.centralizerHom χ) k v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
