import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylSmoothCompression
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylDimension

/-! # A dimension criterion on the fixed vectors of normalized inductions -/

noncomputable section

open scoped NNReal ContDiff
open Langlands.Aubert.General Langlands.Jacquet Langlands.Plancherel Langlands.GMFamily

universe u v w r s p q

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- A system of quotient maps on the actual twists suffices. Continuity is
tested against algebraic functionals on the inducing space. The compact
picture identifies the tests at zero with tests of the projective action. -/
def WeylFixedDimensionStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (P M N : Subgroup G) (d : IsSemidirectDecomposition P M N)
    (K : OpenSubgroup G) (hN : IsClosed (N : Set G)) (hP : IsClosed (P : Set G))
    (hK : IsCompact (K : Set G)) (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
    (I : Type v) (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
    (hr : Continuous d.projection) (π : SmoothRep.{0, u, w} ℂ M)
    (V : Type r) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (χ : V → unramifiedCharacters ν), (∀ m : M, ContDiff ℝ ∞ (fun t => ((χ t).val m : ℂ))) →
    ∀ (H : OpenSubgroup G) (hH : IsCompact (H : Set G)), H ≤ K →
    let E := (normalizedInductionFunctor d hN).obj π
    let D := fun t => (normalizedInductionFunctor d hN).obj
      (π.twist (χ t).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (χ t)))
    let κ := normalizedInductionCompactEquiv d K hN hP hK hPK π
    let κ' := fun t => unramifiedNormalizedInductionCompactEquiv d K hN hP hK hPK ν hν hr (χ t) π
    let X := fixedVectors E.representation H.toSubgroup
    let X' := fun t => fixedVectors (D t).representation H.toSubgroup
    FiniteDimensional ℂ X →
    ∀ (W : Type s) [Group W] [Finite W] (L : Type p) [NormedAddCommGroup L]
      [NormedSpace ℂ L] [Nontrivial L] (A : WeylAction W L) (J : X →ₗ[ℂ] L) (ev : L →ₗ[ℂ] π)
      (ι : Type q) [Fintype ι] (tag : W → ι) (B : Set ι) (Y : ι → Submodule ℂ π)
      (F : ι → ∀ t : V, (D t) →ₗ[ℂ] π) (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ (g : G) (c : ℂ) (a : ι → ℂ) (b : ι → V →L[ℝ] ℝ) (ρ : ℝ),
    let T := fun t => c • compressedAction (D t).representation (D t).isSmooth H hH g
    let μ := fun i t => a i * Complex.exp (imaginaryFactor (b i) t)
    let F₀ := fun i (x : X) => F i 0 ((κ' 0).symm (κ x.val))
    (∀ i, ‖a i‖ = 1) → (∀ i, ∃ v, ∀ j, i ≠ j → b j v < b i v) →
    (∀ i (x : CompactInductionPicture d K π) (φ : Module.Dual ℂ π),
      ContinuousOn (fun t => φ (F i t ((κ' t).symm x))) U) →
    (∀ t i (x : X' t), F i t x.val ∈ Y i) →
    (∀ t i y, y ∈ Y i → ∃ x : X' t, F i t x.val = y) →
    (∀ t ∈ U, ∀ i (x : X' t), F i t (T t x).val = μ i t • F i t x.val) →
    ρ < 1 → (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ z : ℂ, ∀ x : X' t,
      (∀ i, F i t x.val = 0) → x ≠ 0 → T t x = z • x → ‖z‖ ≤ ρ) →
    (∀ w, tag w ∈ B ↔ w ∈ A.scalarSubgroup) →
    (∀ w x, F₀ (tag w) x = 0 ↔ ev (A.op w (J x)) = 0) →
    (∃ x, ev (J x) ≠ 0) →
    (∀ i ∈ B, ∀ j ∉ B, ∀ y ∈ Y i, ∀ z ∈ Y j, ∃ x : X, F₀ i x = y ∧ F₀ j x = z) →
    (∃ x, ev (J x) ≠ 0 ∧ ∀ w ∉ A.scalarSubgroup, ev (A.op w (J x)) = 0) ∧
    (∀ t : A.Representatives, LinearIndependent ℂ (A.op ∘ t.rep)) ∧
    Nat.card A.R = Module.finrank ℂ (Submodule.span ℂ (Set.range A.op))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

