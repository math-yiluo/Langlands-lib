import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbital

/-! # Prescribing orbital integrals in the central form -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

namespace EllipticEndoscopy

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {p : A.M.FPoints D}

/-- The endpoint in the central form, expressed in the chart at the rational point. -/
noncomputable def OrbitalData.endpoint (m : A.OrbitalData D p) (c : Kappa.Space m.unitPoint) : A.APoints D :=
  A.chart D (A.diagonalPoint D p) (Kappa.endpoint m.unitPoint c)

/-- A test supported in this chart neighbourhood cannot contribute to `m`. -/
def OrbitalData.Avoids (m : A.OrbitalData D p) (q : A.M.FPoints D)
    (U : Set (AdelicGroupPoints F A.M.group)) : Prop :=
  ∀ c, m.endpoint c ∉ A.chart D (A.diagonalPoint D q) '' U

end EllipticEndoscopy

/-- A prescribed scalar on one orbit with support control, and interpolation on a
finite family for all orbital data that either agree with or avoid each summand. -/
def EndoscopicInterpolationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
    (A : EllipticEndoscopy L),
    (∀ (p : A.M.FPoints D) (m : A.OrbitalData D p) (b : ℂ)
      (U : Set (AdelicGroupPoints F A.M.group)), U ∈ 𝓝 1 →
      ∃ g : A.FunctionSpace D, A.TestFunction D g ∧ m.orbital g = b ∧
        Function.support g ⊆ A.chart D (A.diagonalPoint D p) '' U) ∧
    ∀ {I : Type u} [Fintype I] (p : I → A.M.FPoints D) (m : ∀ i, A.OrbitalData D (p i))
      (b : I → ℂ) (U : I → Set (AdelicGroupPoints F A.M.group)), (∀ i, U i ∈ 𝓝 1) →
      ∃ g : A.FunctionSpace D, A.TestFunction D g ∧
        ∀ (q : A.M.FPoints D) (r : A.OrbitalData D q) (s : Finset I),
          (∀ i ∈ s, ∀ f : A.FunctionSpace D, A.TestFunction D f → r.orbital f = (m i).orbital f) →
          (∀ i ∉ s, r.Avoids (p i) (U i)) → r.orbital g = ∑ i ∈ s, b i

end Langlands.Stabilization.TwistedElliptic
