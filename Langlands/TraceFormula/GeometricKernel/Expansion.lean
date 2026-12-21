import Langlands.TraceFormula.GeometricKernel.Relative
import Langlands.TraceFormula.GeometricKernel.CutoffBounds
import Langlands.Global.ArthurSiegelSetsStatement

/-! # Regrouping the geometric diagonal by the ordinary lower parabolic -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- The relative summand descends to `Q(F) \ G(𝔸)`. For fixed `Q` and `x` it
has finite support on the rational cosets, and summing gives the diagonal. -/
def ExpansionStatement : Prop :=
  CutoffBoundsStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G) (b : BasedAction i ν θ)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
      (T₁ : V T), C.compactSubgroup = K → IsSiegelCovering hG hi hK hρ C T₁ →
    IsRelativeSiegelPartition hG hi D hK hρ →
    let A := AdelicGroupPoints F G
    let Γ := rationalSubgroup F G
    let L := (simpleFinset ν hG hi).powerset
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
    (∀ I : Index b.perm, let J := roots b.perm I
      ∀ t ∈ parabolic i ν J, ∀ y, kernel i ν hG J θ ω f s (t * y) (t * y) =
        kernel i ν hG J θ ω f s y y) →
    let W := fun Q y => (siegelIndicator hG hi D hK hρ C Q T₁ p y : ℂ) *
      relativeKernel hG hi D b hK hρ Q p ω f s y
    (∀ Q ∈ L, ∀ t ∈ parabolic i ν Q, ∀ y, W Q (t * y) = W Q y) ∧
    ∀ x : A,
    let R := fun (Q : Finset (characterLattice T)) (δ : LeftCosetSpace ((parabolic i ν Q).subgroupOf Γ)) =>
      W Q ((δ.out : Γ).val * x)
    (∀ Q ∈ L, (Function.support (R Q)).Finite) ∧
    diagonal hG hi D b hK hρ p ω f s x = ∑ Q ∈ L, ∑' δ, R Q δ

end Langlands.TraceFormula.GeometricKernel.Adelic
