import Langlands.TraceFormula.Local.EquisingularJLawsStatement

/-! # Semisimple descent for the finiteness of twisted orbital mass -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- Compact control of the semisimple factor and descent of the orbital mass
condition to unipotent conjugation in its full twisted centralizer. -/
def EquisingularJDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (_ : IsConnectedReductive G) {θ : G ≅ G} (_ : FiniteGeometricOuterOrder θ)
    {s : rationalPoints G} (A : SemisimpleModel θ s) {z : rationalPoints G}
    (_ : z ∈ neutralPoints A.i) (_ : IsUnipotentRational z)
    (C : PointCentralizer θ (z * s))
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints C.i)),
    let Z := neutralPoints C.i
    let H := (rationalTwist θ).centralizer s
    ∃ hle : Z ≤ H,
      (∀ S : Set (rationalPoints G), IsCompact S → ∃ D : Set (rationalPoints G), IsCompact D ∧
        ∀ x, (rationalTwist θ).conj x (z * s) ∈ S → (rationalTwist θ).conj x s ∈ D) ∧
      ∀ (dh : Measure H) [dh.IsHaarMeasure],
        (∀ S : Set (rationalPoints G), IsCompact S →
          m.ν (cosetOrbit (rationalTwist θ) (z * s)
            (schemeCentralizer G θ (z * s) C.Z C.i C.represents).2.1 ⁻¹' S) ≠ ⊤) ↔
        (∀ T : Set (rationalPoints G), IsCompact T → ∃ b : H → ℝ≥0∞,
          Measurable b ∧ (∫⁻ h, b h ∂dh) ≠ ⊤ ∧
          ∀ y : H, y.val⁻¹ * z * y.val ∈ T → 1 ≤ ∫⁻ l : Z, b (Subgroup.inclusion hle l * y) ∂m.dh)

end Langlands.TraceFormula.Local
