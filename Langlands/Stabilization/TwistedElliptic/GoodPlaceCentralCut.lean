import Langlands.Stabilization.TwistedElliptic.GoodPlaceAwayFactor

/-! # Excluding nonidentity rational central elements at a common auxiliary place -/

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Automorphic.GroupSchemeFunctions TraceDensity

universe u

namespace TraceDensity

/-- A normalized test with all translated proper radical integrals zero. -/
def IsNormalizedRadicalTest {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    [LocallyOfFiniteType A.X.hom] (hA : IsSemisimple A) (f : C_c(AdelicGroupPoints F A, ℂ)) : Prop :=
  f 1 = 1 ∧ IsAdelicTestFunction F A f ∧
    ∀ (P : ProperRationalParabolic A) (x y : AdelicGroupPoints F A),
      ∫ n, f (x * (n : AdelicGroupPoints F A) * y)
        ∂properParabolicHaarMeasure F A parabolicDynamic hA.isConnectedReductive P = 0

/-- The local cutoff preserves the test conditions and removes the entire local
slice through every nontrivial rational point of the scheme-theoretic centre. -/
def HasCentralCut {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    [LocallyOfFiniteType A.X.hom] (hA : IsSemisimple A) (f : C_c(AdelicGroupPoints F A, ℂ))
    (v : FinitePlace F) (V : Set (PlaceGroupPoints F A (.inr v))) : Prop :=
  ∃ g : C_c(AdelicGroupPoints F A, ℂ), IsNormalizedRadicalTest hA g ∧
    (∀ x, g x = f x * V.indicator (fun _ => (1 : ℂ)) (atPlace F A (.inr v) x)) ∧
    ∀ q : RationalGroupPoints F A, q ∈ (center A).carrier _ → q ≠ 1 →
      ∀ x, atPlace F A (.inr v) x = atPlace F A (.inr v) (rational F A q) → g x = 0

end TraceDensity

/-- At a good place a common arbitrarily small compact open level removes
all nonidentity rational central terms on both groups. Every refinement works. -/
def GoodPlaceCentralCutStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {A B : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] [IsAffine B.X.left]
    [LocallyOfFiniteType A.X.hom] [LocallyOfFiniteType B.X.hom]
    (hA : IsSemisimple A) (hB : IsSemisimple B)
    (f : C_c(AdelicGroupPoints F A, ℂ)) (f₀ : C_c(AdelicGroupPoints F B, ℂ)),
    IsNormalizedRadicalTest hA f → IsNormalizedRadicalTest hB f₀ →
    ∀ᶠ v : FinitePlace F in cofinite,
    ∀ (i : PlaceGroupPoints F A (.inr v) ≃ₜ* PlaceGroupPoints F B (.inr v))
      (U : Set (PlaceGroupPoints F A (.inr v))), U ∈ 𝓝 1 →
    ∃ K : OpenSubgroup (PlaceGroupPoints F A (.inr v)),
      IsCompact (K : Set (PlaceGroupPoints F A (.inr v))) ∧
      (K : Set (PlaceGroupPoints F A (.inr v))) ⊆ U ∧
      ∀ J : OpenSubgroup (PlaceGroupPoints F A (.inr v)), J ≤ K →
      HasCentralCut hA f v (J : Set (PlaceGroupPoints F A (.inr v))) ∧
      HasCentralCut hB f₀ v (i.symm ⁻¹' (J : Set (PlaceGroupPoints F A (.inr v))))

end Langlands.Stabilization.TwistedElliptic
