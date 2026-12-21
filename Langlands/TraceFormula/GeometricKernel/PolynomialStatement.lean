import Langlands.TraceFormula.Ordinary.Truncation
import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.TraceFormula.TwistedParabolic.Character
import Langlands.Global.AdelicLocalFinitenessStatement

/-! # Polynomiality of the integrated geometric kernel, including the coarse classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic GeometricKernel
  GeometricKernel.Adelic RestrictionSplitCentre

namespace Ordinary.Truncation.Data

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G

/-- On each compact support bound a common truncation threshold works for
the total integral, all coarse classes, and linear combinations of tests.
The bound `d` is the number of orbits of simple roots in the application. -/
def HasExpansion {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : A →* Circle)
    (d : ℕ) : Prop :=
  ∀ Ω : Set A, IsCompact Ω →
    ∃ (c : ℝ) (S : Finset (Classes θ)),
    ∀ f : A → ℂ, IsAdelicTestFunction F G f → Function.support f ⊆ Ω →
      let J := fun s => D.integrated b ω s f
      (∀ s : Set A, s = Set.univ ∨ (∃ o : Classes θ, s = o.val) →
        ∃ P ∈ polynomialFunctions (V D.torus) d,
          (∀ z : V D.torus, (∀ a, D.chamber.root a z = 0) → ∀ t, P (t + z) = P t) ∧
          ∀ t, D.chamber.Deep c t →
            let k := quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa
              D.restriction t ω f s
            (∀ x : A, k (LeftCosetSpace.mk (canonicalRationalSubgroup F G) x) =
              GeometricKernel.Adelic.diagonal D.reductive D.maximal D.reflections b
                D.iwasawa D.restriction t ω f s x) ∧
            Integrable k (canonicalMeasure F G) ∧ J s t = P t ∧
            ∀ g : A → ℂ, IsAdelicTestFunction F G g → Function.support g ⊆ Ω →
              ∀ a : ℂ, D.integrated b ω s (a • f + g) t =
                a * J s t + D.integrated b ω s g t) ∧
      ∀ t, D.chamber.Deep c t →
        (∀ o : Classes θ, o ∉ S → J o.val t = 0) ∧
        (∑ o ∈ S, J o.val t) = J Set.univ t

end Ordinary.Truncation.Data

namespace GeometricKernel

/-- Existence of common geometric choices for the ordinary and twisted
polynomial expansions. The origin satisfies Arthur's normalizer equations. -/
def PolynomialStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (θ : G ≅ G), FixesPair i ν θ →
    IsCompl (fixedDual θ) (LinearMap.range (realCharacterDualMap F G G θ.hom - LinearMap.id)) →
    ∃ (b : BasedAction i ν θ) (R : RelativeRootReflectionData i)
      (K : Subgroup (AdelicGroupPoints F G)) (hmax : IsMaximalCompactSubgroup F G K)
      (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (p : V T)
      (hp : ∀ (n : normalizerPoints i) (χ : characterLattice T),
        eval T χ (height hi hK hρ (rational F G (basePointEquiv (n : Over.mk _ ⟶ G.X)))⁻¹) =
          eval T χ p - eval T (weylAction i n χ) p),
    let D : Ordinary.Truncation.Data F G :=
      { reductive := hG, torus := T, i := i, maximal := hi, ν := ν, generic := hν,
        reflections := R, K := K, maximalCompact := hmax, iwasawa := hK,
        restriction := hρ, origin := p, origin_eq := hp }
    b.Transports ∧ D.HasExpansion D.identityAction 1 D.degree ∧
      ∀ ω : AdelicGroupPoints F G →* Circle, Continuous ω →
        (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, ω g = 1) →
        (∀ z ∈ canonicalSubgroup F G, ω z = 1) →
        D.HasExpansion b ω (Nat.card (Orbit b.perm))

end GeometricKernel
end Langlands.TraceFormula
