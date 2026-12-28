import Langlands.TraceFormula.Ordinary.WeightedCharacter.SquareUnitary

/-! # Invariance of a torus normalization from the forward operator -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

attribute [local instance] fixedPoleTopology in
/-- If the forward operator is unchanged by restricted unitary characters
on a dense open set, the clearing product, residual scalar and normalized
operators are invariant on their full tori. -/
def DenseSymmetryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))}
    (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (qs : List (RationalUnitaryBasisPole H))
    (m d : unramifiedRegularFunctions (fun a => (rationalNormCharacters H a).toMul)),
    let Z := unitaryToUnramified H
    let res := rationalUnitaryUnramifiedCharacterRestrict f
    let q := rationalUnitaryPoleProduct H qs
    TorusNormalization.{t} Z J J' q m d →
    ∀ D : Set (unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul)),
      Dense D → IsOpen D → ∀ h : ∀ y ∈ D, Z y ∈ Ω,
      (∀ x y (hy : y ∈ D) (ht : res x * y ∈ D),
        J ⟨Z (res x * y), h _ ht⟩ = J ⟨Z y, h y hy⟩) →
      FixedNormalization.{u,v,w,t} f J J' q m d


end Langlands.TraceFormula.Ordinary.WeightedCharacter
