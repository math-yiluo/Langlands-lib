import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroAction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder
import Langlands.Global.AdelicGroupPolish

/-! # Installation of the standard global operators in the proper terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Endoscopy.RationalPullback Langlands.Analysis Langlands.TraceFormula.L2Factorization

universe u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G

/-- Data of the proper terms before inserting the standard operators. The
presentations at each index use a common embedded Levi. -/
structure StandardTermsData (D : InductionData F G) (θ : Ad ≃* Ad) (ω : Ad →* Circle)
    (a : Ad) {κ : Type u} (levi : κ → LeviDatum Ad (rationalSubgroup F G) θ) where
  proper : ∀ l, (levi l).IsProper
  M : κ → GroupScheme (Spec (CommRingCat.of F))
  [affine : ∀ l, IsAffine (M l).X.left]
  [finiteType : ∀ l, LocallyOfFiniteType (M l).X.hom]
  P : ∀ l, InducingParabolic D (M l)
  Q : ∀ i : Σ l, RegularClass (levi l), InducingParabolic D (M i.1)
  compatible : ∀ i, (Q i).Compatible (P i.1)
  leviImage : ∀ l, (levi l).MF = parabolicLeviRationalImage F (P l).p (P l).l
  radical : ∀ l, (levi l).UP = parabolicUnipotentImage F (P l).p (P l).iU
  conjugate : ∀ i, parabolicUnipotentImage F (Q i).p (Q i).iU =
    (levi i.1).UP.map (adjoint θ i.2.rep).toMonoidHom
  ξ : Ad →* Circle
  continuous : Continuous ξ
  ρP : ∀ l, Representation ℂ Ad (P l).Space
  ρQ : ∀ i, Representation ℂ Ad (Q i).Space
  rightP : ∀ l, (P l).IsRightAction (ρP l)
  rightQ : ∀ i, (Q i).IsRightAction (ρQ i)
  trivial_ω : ∀ l, ∀ x ∈ (levi l).MF ⊔ (levi l).UP, ω x = 1
  RP : ∀ l, Realization (characterTwist (ρP l) ξ) ((levi l).MF ⊔ (levi l).UP)
  RQ : ∀ i : Σ l, RegularClass (levi l), Realization (characterTwist (ρQ i) ξ)
    (((levi i.1).MF ⊔ (levi i.1).UP).map (adjoint θ i.2.rep).toMonoidHom)
  transferOp : ∀ i : Σ l, RegularClass (levi l), (P i.1).Space ≃ₗᵢ[ℂ] (Q i).Space
  realizes : ∀ i : Σ l, RegularClass (levi l),
    RealizesTransfer θ ω _ (trivial_ω i.1) i.2.rep a (RP i.1) (RQ i) (transferOp i)
  selected : ∀ l, Set (isotypicParts (characterTwist (ρP l) ξ)
    (norm_characterTwist (rightP l).norm ξ))

namespace StandardTermsData

attribute [instance] affine finiteType

variable {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
  {ω : AdelicGroupPoints F G →* Circle} {a : AdelicGroupPoints F G} {κ : Type u}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
  (B : StandardTermsData D θ ω a levi)

/-- Fill exactly the two intertwining fields, using strong continuity for
measurability of the character-twisted action. -/
def assemble (ν : Measure (AdelicGroupPoints F G))
    (I : ∀ i : Σ l, RegularClass (levi l), (B.Q i).Space ≃ₗᵢ[ℂ] (B.P i.1).Space)
    (hI : ∀ i, IsIntertwiner (characterTwist (B.ρQ i) B.ξ)
      (characterTwist (B.ρP i.1) B.ξ) (I i)) :
    ProperTerms ν θ ω a (rationalSubgroup F G) levi
      (fun l => (B.P l).Space) (fun i => (B.Q i).Space) where
  proper := B.proper
  ρP l := characterTwist (B.ρP l) B.ξ
  norm_ρP l := norm_characterTwist (B.rightP l).norm B.ξ
  measurable l x := by
    simp only [boundedAction_apply, characterTwist_apply]
    let : SecondCountableTopologyEither (AdelicGroupPoints F G) (B.P l).Space :=
      ⟨.inl inferInstance⟩
    exact ((continuous_subtype_val.comp B.continuous).smul
      ((B.rightP l).continuous x)).aestronglyMeasurable
  trivial_ω := B.trivial_ω
  RP := B.RP
  selected := B.selected
  ρQ i := characterTwist (B.ρQ i) B.ξ
  norm_ρQ i := norm_characterTwist (B.rightQ i).norm B.ξ
  RQ := B.RQ
  transferOp := B.transferOp
  realizes := B.realizes
  intertwiningOp := I
  intertwines := hI

end StandardTermsData

/-- The proper terms admit the standard operator at zero on every regular
class, with the right actions, realizations, transfer and selection fixed. -/
def StandardTermsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    {ω : AdelicGroupPoints F G →* Circle} {a : AdelicGroupPoints F G} {κ : Type u}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
    (B : StandardTermsData D θ ω a levi)
    (ν : Measure (AdelicGroupPoints F G)),
    ∃ (I : ∀ i : Σ l, RegularClass (levi l), (B.Q i).Space ≃ₗᵢ[ℂ] (B.P i.1).Space)
      (hI : ∀ i, IsIntertwiner (characterTwist (B.ρQ i) B.ξ)
        (characterTwist (B.ρP i.1) B.ξ) (I i)),
      ∀ i, (B.Q i).IsStandardAtZero (B.P i.1)
        ((B.assemble ν I hI).intertwiningOp i : (B.Q i).Space →L[ℂ] (B.P i.1).Space)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
