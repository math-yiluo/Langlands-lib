import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTerms
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # Standard proper terms from geometric transport and central characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

universe u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G

/-- Geometric presentations and character conditions for the proper terms.
The transport is over the chosen representative of each regular class. -/
structure StandardTermsGeometry (D : InductionData F G) (θ : Ad ≃* Ad) (ω ξ : Ad →* Circle)
    {κ : Type u} (levi : κ → LeviDatum Ad (rationalSubgroup F G) θ) where
  proper : ∀ l, (levi l).IsProper
  M : κ → GroupScheme (Spec (CommRingCat.of F))
  [affine : ∀ l, IsAffine (M l).X.left]
  [finiteType : ∀ l, LocallyOfFiniteType (M l).X.hom]
  P : ∀ l, InducingParabolic D (M l)
  Q : ∀ i : Σ l, RegularClass (levi l), InducingParabolic D (M i.1)
  leviImage : ∀ l, (levi l).MF = parabolicLeviRationalImage F (P l).p (P l).l
  radical : ∀ l, (levi l).UP = parabolicUnipotentImage F (P l).p (P l).iU
  transport : ∀ i : Σ l, RegularClass (levi l), (P i.1).Transport (Q i) (adjoint θ i.2.rep)
  trivial_ω : ∀ l, ∀ x ∈ (levi l).MF ⊔ (levi l).UP, ω x = 1
  rational_ω : ∀ x ∈ rationalSubgroup F G, ω x = 1
  continuous_ω : Continuous ω
  continuous_ξ : Continuous ξ
  trivial_ξ : ∀ x ∈ normOneSubgroup F G, ξ x = 1
  central : ∀ i : Σ l, RegularClass (levi l),
    ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (adjoint θ i.2.rep z) = ξ z * ω z

namespace StandardTermsGeometry

attribute [instance] affine finiteType

variable {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
  {ω ξ : AdelicGroupPoints F G →* Circle} {κ : Type u}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
  (C : StandardTermsGeometry D θ ω ξ levi)

/-- Identification of the radical in each transported presentation. -/
def Conjugate : Prop := ∀ i, parabolicUnipotentImage F (C.Q i).p (C.Q i).iU =
  (levi i.1).UP.map (adjoint θ i.2.rep).toMonoidHom

/-- A choice of evaluated actions on the original presentations. -/
abbrev Sources := ∀ l, (C.P l).RealizedAction ξ ((levi l).MF ⊔ (levi l).UP)

/-- A choice of evaluated actions on the transported presentations. -/
abbrev Targets := ∀ i : Σ l, RegularClass (levi l), (C.Q i).RealizedAction ξ
  (((levi i.1).MF ⊔ (levi i.1).UP).map (adjoint θ i.2.rep).toMonoidHom)

/-- Install the same realizations for every adelic point and every selection. -/
def data (hc : C.Conjugate) (B : C.Sources) (E : C.Targets) (a : AdelicGroupPoints F G)
    (T : ∀ i : Σ l, RegularClass (levi l), (C.P i.1).Space ≃ₗᵢ[ℂ] (C.Q i).Space)
    (hT : ∀ i : Σ l, RegularClass (levi l),
      RealizesTransfer θ ω _ (C.trivial_ω i.1) i.2.rep a (B i.1).R (E i).R (T i))
    (S : ∀ l, Set (isotypicParts (characterTwist (B l).ρ ξ)
      (norm_characterTwist (B l).right.norm ξ))) : StandardTermsData D θ ω a levi where
  proper := C.proper
  M := C.M
  affine := C.affine
  finiteType := C.finiteType
  P := C.P
  Q := C.Q
  compatible i := (C.transport i).compatible
  leviImage := C.leviImage
  radical := C.radical
  conjugate := hc
  ξ := ξ
  continuous := C.continuous_ξ
  ρP l := (B l).ρ
  ρQ i := (E i).ρ
  rightP l := (B l).right
  rightQ i := (E i).right
  trivial_ω := C.trivial_ω
  RP l := (B l).R
  RQ i := (E i).R
  transferOp := T
  realizes := hT
  selected := S

end StandardTermsGeometry

/-- Simultaneous realization of all proper terms from the geometric and
character data, with a common standard operator for every point and selection. -/
def RealizedStandardTermsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    {ω ξ : AdelicGroupPoints F G →* Circle} {κ : Type u}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
    (C : StandardTermsGeometry D θ ω ξ levi),
    ∃ (hc : C.Conjugate) (B : C.Sources) (E : C.Targets)
      (T : AdelicGroupPoints F G → ∀ i : Σ l, RegularClass (levi l),
        (C.P i.1).Space ≃ₗᵢ[ℂ] (C.Q i).Space)
      (hT : ∀ a (i : Σ l, RegularClass (levi l)),
        RealizesTransfer θ ω _ (C.trivial_ω i.1) i.2.rep a (B i.1).R (E i).R (T a i))
      (I : ∀ i : Σ l, RegularClass (levi l), (C.Q i).Space ≃ₗᵢ[ℂ] (C.P i.1).Space)
      (hI : ∀ i, IsIntertwiner (characterTwist (E i).ρ ξ) (characterTwist (B i.1).ρ ξ) (I i)),
      ∀ (ν : Measure (AdelicGroupPoints F G)) (a : AdelicGroupPoints F G)
        (S : ∀ l, Set (isotypicParts (characterTwist (B l).ρ ξ)
          (norm_characterTwist (B l).right.norm ξ))),
        let R := (C.data hc B E a (T a) (hT a) S).assemble ν I hI
        ∀ i, (C.Q i).IsStandardAtZero (C.P i.1)
            (R.intertwiningOp i).toContinuousLinearEquiv.toContinuousLinearMap ∧
          TwistCovariant (R.ρP i.1) (adjoint θ a) ω (R.twistOp i)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
