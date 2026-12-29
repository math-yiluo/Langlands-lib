import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureInputs

/-! # Comparing connected enlargements through central torus extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G H B : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The central extension on group schemes. -/
def CentralSequence (k : K.toGrp ⟶ B) (π : B ⟶ H) : Prop :=
  IsClosedSubgroup k ∧ SubgroupFunctor.range k ≤ center B ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) π

namespace CentralSequence

/-- Integration over a torus fibre, extended by zero off the adelic image. -/
def Average (k : K.toGrp ⟶ B) (π : B ⟶ H) (dk : AdelicMeasure K.toGrp)
    (f : AdelicGroupPoints F B → ℝ≥0∞) (g : AdelicGroupPoints F H → ℝ≥0∞) : Prop :=
  (∀ h, h ∉ Set.range (AdelicGroupPoints.map F B H π) → g h = 0) ∧
  ∀ b, g (AdelicGroupPoints.map F B H π b) =
    ∫⁻ t, f (AdelicGroupPoints.map F K.toGrp B k t * b) ∂dk

/-- The integration identity for measures on the ambient groups, including
measures supported on closed subgroups. -/
def Integrates (k : K.toGrp ⟶ B) (π : B ⟶ H) (dk : AdelicMeasure K.toGrp)
    (db : AdelicMeasure B) (dh : AdelicMeasure H) : Prop :=
  ∀ (f : AdelicGroupPoints F B → ℝ≥0∞) (g : AdelicGroupPoints F H → ℝ≥0∞),
    Measurable f → Measurable g → Average k π dk f g → (∫⁻ h, g h ∂dh) = ∫⁻ b, f b ∂db

end CentralSequence

/-- Compatibility of the connected normalization with division by a central torus. -/
def CentralTamagawaIntegrationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), IsTorus K.toGrp → CentralSequence k π →
    ∀ (dk : AdelicMeasure K.toGrp) (db : AdelicMeasure B) (dh : AdelicMeasure H),
      IsConnectedTamagawa dk → IsConnectedTamagawa db → IsConnectedTamagawa dh →
      CentralSequence.Integrates k π dk db dh

namespace AdelicPair

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}

/-- A map between enlargements over the original group. The two central
extensions have the same torus as kernel. -/
structure Refinement (Q : AdelicPair S) (P : AdelicPair R) where
  K : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus K.toGrp
  k : K.toGrp ⟶ Q.H
  l : K.toGrp ⟶ Q.A
  π : Q.H ⟶ P.H
  α : Q.A ⟶ P.A
  ambient : CentralSequence k π
  subgroup : CentralSequence l α
  kernel : l ≫ Q.a = k
  square : Q.a ≫ π = α ≫ P.a
  original : Q.j ≫ π = P.j
  preimage : (SubgroupFunctor.range P.a).comap π = SubgroupFunctor.range Q.a

/-- The trace density condition at a single place, on two stabilizer measures. -/
def DensityAt (P : AdelicPair R) (x y : P.Rep) (v : Place F)
    (a : Measure (P.stab x)) (b : Measure (P.stab y)) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation P.H (Fin n)), IsClosedSubgroup ρ →
    ∀ C : Set (TraceDensity.away (P.stab x) v), IsCompact C → C ∈ 𝓝 1 →
      TraceDensity.Compare ρ (TraceDensity.atOnly (P.stab x) v) (TraceDensity.atOnly (P.stab y) v)
        (Subtype.val '' C) (a.map Subtype.val) (b.map Subtype.val) v

end AdelicPair

/-- There is a common refinement of any two connected enlargements. -/
def CommonEnlargementStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R)
      (R' : TorusResolution (stableι hG θ p)) (P' : AdelicPair R'),
      ∃ (S : TorusResolution (stableι hG θ p)) (Q : AdelicPair S),
        Nonempty (Q.Refinement P) ∧ Nonempty (Q.Refinement P')

open TraceDensity CentralSequence

/-- A change at one place preserves the integration identity when both pairs
of stabilizer measures have the specified relative trace density. -/
def CentralDensityStepStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (S : TorusResolution (stableι hG θ p)) (Q : AdelicPair S)
      (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R) (r : Q.Refinement P)
      (x y : Q.Rep) (z w : P.Rep) (v : Place F),
      wideMap r.π x.val = z.val → wideMap r.π y.val = w.val →
      away (Q.stab x) v = away (Q.stab y) v →
      away (P.stab z) v = away (P.stab w) v ∧
      ∀ (dk : AdelicMeasure r.K.toGrp) (a : Measure (Q.stab x)) (b : Measure (Q.stab y))
        (c : Measure (P.stab z)) (d : Measure (P.stab w)),
        dk.IsHaarMeasure → a.IsHaarMeasure → b.IsHaarMeasure → c.IsHaarMeasure → d.IsHaarMeasure →
        Q.DensityAt x y v a b → P.DensityAt z w v c d →
        Integrates r.k r.π dk (a.map Subtype.val) (c.map Subtype.val) →
        Integrates r.k r.π dk (b.map Subtype.val) (d.map Subtype.val)

/-- The group normalizations and the change at one place suffice to compare
the measures computed in any two enlargements. -/
def EnlargementIndependenceReductionStatement : Prop :=
  ConnectedTamagawaStatement.{u} → AdelicTransportStatement.{u} →
  CommonEnlargementStatement.{u} → CentralTamagawaIntegrationStatement.{u} →
  CentralDensityStepStatement.{u} → EnlargementIndependenceStatement.{u}

end Langlands.Stabilization.TwistedElliptic
