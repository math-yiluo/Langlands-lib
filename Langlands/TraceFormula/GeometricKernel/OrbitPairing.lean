import Langlands.TraceFormula.GeometricKernel.Relative

/-! # Pairing twisted indices over an ordinary parabolic -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global TwistedParabolic

/-- On the truncated chamber, every active upper Levi has root coordinates
bounded below. Near the fixed space, in every unbounded direction one can
toggle a whole orbit of large roots without changing any coefficient. -/
def OrbitPairingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G), FixesPair i ν θ →
    ∀ b : BasedAction i ν θ, b.Transports → ∀ T₁ p : V T,
    ∃ r : ℝ, 0 < r ∧ ∀ d t₀ : ℝ, ∃ B : ℝ, 0 < B ∧
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ H : V T, (∀ α ∈ Q, 0 < eval T α (H - T₁)) →
    (∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) →
    let a := fun I => relativeCoefficient hG hi D b Q I (H - p)
    (∀ I, a I ≠ 0 → ∀ α ∈ roots b.perm I, -r ≤ eval T α H) ∧
    ((∀ α : simpleRelativeRoots i ν, |eval T α.val H - eval T (b.perm α).val H| ≤ d) →
      (∃ I, a I ≠ 0) →
      (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B) ∨
      ∃ (o : Orbit b.perm) (t : ℝ), max 1 t₀ ≤ t ∧
        Disjoint (Q : Set (characterLattice T)) (roots b.perm {o}) ∧
        (∀ α ∈ roots b.perm {o}, t ≤ eval T α H) ∧
        (∀ α ∈ simpleRelativeRoots i ν, |eval T α H| ≤ B * t) ∧
        ∀ I : Index b.perm, o ∉ I → a I = a (insert o I))

end Langlands.TraceFormula.GeometricKernel.Adelic
