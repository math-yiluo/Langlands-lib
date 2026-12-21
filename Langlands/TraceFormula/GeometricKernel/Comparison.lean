import Langlands.TraceFormula.GeometricKernel.Adelic

/-! # Comparison with the full radical integral in right coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic

/-- The quotient and the two full radical formulas for each standard twisted
parabolic, including the absolute exchange and the norm-one specialization. -/
def ComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (_hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (θ : G ≅ G), FixesPair i ν θ → ∀ (b : BasedAction i ν θ),
    let A := AdelicGroupPoints F G
    let H := normOneSubgroup F G
    let τ := adelicPointsIso F θ
    let e := RestrictionSplitCentre.canonicalNormOneQuotientHomeomorph F G hG
    MeasurePreserving e (normOneRationalQuotientHaarMeasure F G)
      (RestrictionSplitCentre.canonicalMeasure F G) ∧
    ∀ f : A → ℂ, Continuous f → HasCompactSupport f →
      let f₁ := average hG f
      Continuous (fun x : H => f₁ x.val) ∧ HasCompactSupport (fun x : H => f₁ x.val) ∧
      ∀ (ω : A →* Circle) (I : Index b.perm),
        let J := roots b.perm I
        let M := levi i ν J
        let N := unipotent i ν J
        haveI : IsClosed (N : Set A) :=
          AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
        let dn := AdelicSubgroupPoints.normalizedHaarMeasure F G (radical i ν J)
        let K := kernel i ν hG J θ ω f Set.univ
        (∀ (x y : H) (m : M) (n : N), x.val⁻¹ * m.val * τ (n.val * y.val) ∈ H) ∧
        ∀ x y : A,
          let R := fun (m : M) (n : N) => (ω y : ℂ) * f₁ (x⁻¹ * m.val * τ (n.val * y))
          (∀ n, Summable (fun m => R m n)) ∧
          (∀ m, Integrable (R m) dn) ∧
          Summable (fun m => ∫ n, ‖R m n‖ ∂dn) ∧
          Integrable (fun n => ∑' m, R m n) dn ∧
          HasSum (fun m => ∫ n, R m n ∂dn) (K x y) ∧
          K x y = ∫ n, ∑' m, R m n ∂dn ∧
          K x y = unfolded i ν hG J θ ω f x y

end Langlands.TraceFormula.GeometricKernel.Adelic
