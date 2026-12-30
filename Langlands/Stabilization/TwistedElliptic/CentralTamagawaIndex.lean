import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReduction

/-! # Indices in the connected Tamagawa integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints

universe u

namespace CentralSequence

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Index of the restrictions of rational characters in the characters of the kernel. -/
def characterIndex (k : K.toGrp ⟶ B) : ℕ := (characterRestrict k).range.index

/-- Index of the rational image among rational points lifting adelically. -/
def liftingIndex (π : B ⟶ H) : ℕ :=
  let p := (AdelicGroupPoints.map F B H π).toMonoidHom
  ((rationalSubgroup F B).map p).relIndex (rationalSubgroup F H ⊓ p.range)

/-- Index after adjoining the rational points to the adelic image. -/
def adelicIndex (π : B ⟶ H) : ℕ :=
  (rationalSubgroup F H ⊔ (AdelicGroupPoints.map F B H π).toMonoidHom.range).index

end CentralSequence

open CentralSequence

/-- The cohomological order formula for a central torus extension. -/
def CentralTamagawaIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), IsTorus K.toGrp → CentralSequence k π →
    ∀ (hK : IsConnectedReductive K.toGrp) (hB : IsConnectedReductive B)
      (hH : IsConnectedReductive H) (x y z : ℝ),
      0 < x → 0 < y → 0 < z →
      HasConnectedOrder hK x → HasConnectedOrder hB y → HasConnectedOrder hH z →
      0 < characterIndex k ∧ 0 < liftingIndex π ∧ 0 < adelicIndex π ∧
        x * z * liftingIndex π = y * characterIndex k * adelicIndex π

/-- The index formula suffices for integration of nonnegative measurable functions. -/
def CentralTamagawaIntegrationReductionStatement : Prop :=
  CentralTamagawaIndexStatement.{u} → CentralTamagawaIntegrationStatement.{u}

end Langlands.Stabilization.TwistedElliptic
