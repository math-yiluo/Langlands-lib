import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa

/-! # Quotient measures on rational adelic orbits and on the group of components -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ G)

/-- The subgroup in the ambient adelic group. -/
def adelicImage : Subgroup (AdelicGroupPoints F G) :=
  (AdelicGroupPoints.map F I G i).toMonoidHom.range

/-- Space of left cosets of the actual image, with quotient topology. -/
abbrev Orbit := LeftQuotient (adelicImage i)

def toOrbit (x : AdelicGroupPoints F G) : Orbit i :=
  Quotient.mk _ x

theorem toOrbit_mul (h : AdelicGroupPoints F I) (x : AdelicGroupPoints F G) :
    toOrbit i (AdelicGroupPoints.map F I G i h * x) = toOrbit i x := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  exact (adelicImage i).inv_mem ⟨h, rfl⟩

/-- Haar measure transported from the abstract stabilizer to its image. -/
def onImage (m : AdelicMeasure I) : Measure (adelicImage i) :=
  m.map (AdelicGroupPoints.map F I G i).toMonoidHom.rangeRestrict

/-- Borel measures on the orbit. -/
abbrev OrbitMeasure := @Measure (Orbit i) (borel _)

/-- The Weil formula with the specified Haar measures and the right action. -/
def IsOrbitMeasure [IsAffineHom G.X.hom]
    (m : AdelicMeasure I) (dg : AdelicMeasure G) (dq : OrbitMeasure i) : Prop :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : MeasurableSpace (Orbit i) := borel _
  letI : BorelSpace (Orbit i) := ⟨rfl⟩
  m.IsHaarMeasure ∧ dg.IsHaarMeasure ∧
  ∃ _h : (onImage i m).IsMulRightInvariant, IsCompatible (adelicImage i) dg (onImage i m) dq

/-- The orbit integration property for every normalization of the two Haar measures. -/
def HasOrbitMeasures [IsAffineHom G.X.hom] : Prop :=
  IsClosedEmbedding (AdelicGroupPoints.map F I G i) ∧
  ∀ (m : AdelicMeasure I) (dg : AdelicMeasure G), m.IsHaarMeasure → dg.IsHaarMeasure →
    ∃! dq : OrbitMeasure i, IsOrbitMeasure i m dg dq

def HasCompactOrbit : Prop := CompactSpace (Orbit i)

/-- Quotients by the stable centralizer and by its identity component. -/
def OrbitMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    letI := hG.isAffineHom
    IsQuasiSemisimple θ p →
      HasOrbitMeasures (stableι hG θ p) ∧
      HasOrbitMeasures (identityComponentι (stable hG θ p)) ∧
      HasCompactOrbit (identityComponentι (stable hG θ p))

end Langlands.Stabilization.TwistedElliptic
