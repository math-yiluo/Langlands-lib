import Langlands.Stabilization.TwistedElliptic.ParameterSelection

/-! # Full pair expansion with a complementary rational series -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

set_option autoImplicit false

/-- A corrected reindexing of the elliptic trace. Any selection of whole
elliptic special parameters is allowed, including `MW.tripleLabels`. On its
complement the stable blocks sum to the original normalized rational subseries. -/
def CorrectedPairExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (ω : Character G), TrivialOnRational ω →
      Nonempty (MW.Frame L) ∧ Nonempty (EllipticMeasures hG θ) ∧ Nonempty (StableMeasures hG θ) ∧
      (∃ Γ, IsGamma hG θ Γ) ∧ (∃ S, IsSigma hG θ S) ∧
      (∃ P : Set (AdmissiblePair D), IsPairSystem ω P) ∧
      ∀ (A : MW.Frame L) (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
        (Γ S : Set (EllipticPoint hG θ)) (P : Set (AdmissiblePair D)),
        IsGamma hG θ Γ → IsSigma hG θ S → IsPairSystem ω P → ∀ f : Test G, IsTest hG f →
        (Summable fun B : P => B.val.term (fixedAverage M.dz f)) ∧
        (Summable fun q : Γ => M.term ω f q.val) ∧
        ∀ C : Set (MW.Stab A D), C ⊆ MW.specialLabels D A →
          let pairs := fun B : {B : P // MW.specialLabel A B.val.base ∈ C} =>
            B.val.val.term (fixedAverage M.dz f)
          let rest := fun p : {p : S // MW.ellipticLabel D A p.val ∉ C} =>
            M.characterBlock N ω f p.val.val
          let rational := fun q : Γ => M.term ω f q.val / ((M.ambientTau : ℂ) / N.index)
          HasSum pairs (∑' q : {q : Γ // MW.ellipticLabel D A q.val ∈ C}, rational q.val) ∧
          HasSum rest (∑' q : {q : Γ // MW.ellipticLabel D A q.val ∉ C}, rational q.val) ∧
          M.ellipticTrace Γ ω f = (M.twistedTau N : ℂ) * ((∑' B, pairs B) + ∑' p, rest p)

end Langlands.Stabilization.TwistedElliptic
