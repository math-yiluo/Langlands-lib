import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTerms
import Langlands.TraceFormula.TwistedDiscrete.Selection

/-! # Independence of the realized proper Levi terms under change of parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean

universe u v uA uH uL

namespace StandardTermsGeometry

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Ad" => AdelicGroupPoints F G

variable {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
  {χ ξ : AdelicGroupPoints F G →* Circle} {κ : Type u}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
  (C : StandardTermsGeometry D θ χ ξ levi)

/-- A second choice of parabolics for the same embedded Levi groups and regular classes.
The two changes of presentation respect the parameter measures. -/
structure Change where
  P : ∀ l, InducingParabolic D (C.M l)
  Q : ∀ i : Σ l, RegularClass (levi l), InducingParabolic D (C.M i.1)
  compatibleP : ∀ l, (C.P l).Compatible (P l)
  compatibleQ : ∀ i, (C.Q i).Compatible (Q i)
  transport : ∀ i : Σ l, RegularClass (levi l), (P i.1).Transport (Q i) (adjoint θ i.2.rep)
  trivial_ω : ∀ l, ∀ x ∈ (levi l).MF ⊔ parabolicUnipotentImage F (P l).p (P l).iU, χ x = 1

variable {C}

/-- Only the radical changes in the rational data. In particular `RegularClass` and
the coefficient are definitionally unchanged. -/
def Change.leviData (J : C.Change) (l : κ) : LeviDatum Ad (rationalSubgroup F G) θ :=
  { levi l with UP := parabolicUnipotentImage F (J.P l).p (J.P l).iU }

/-- The new presentation, retaining the character conditions and the embedded Levi. -/
def Change.geometry (J : C.Change) : StandardTermsGeometry D θ χ ξ J.leviData where
  proper := C.proper
  M := C.M
  affine := C.affine
  finiteType := C.finiteType
  P := J.P
  Q := J.Q
  leviImage l := by
    change (levi l).MF = parabolicLeviRationalImage F (J.P l).p (J.P l).l
    rw [C.leviImage l]
    unfold parabolicLeviRationalImage
    rw [(J.compatibleP l).levi]
  radical _ := rfl
  transport := J.transport
  trivial_ω := J.trivial_ω
  rational_ω := C.rational_ω
  continuous_ω := C.continuous_ω
  continuous_ξ := C.continuous_ξ
  trivial_ξ := C.trivial_ξ
  central := C.central

variable (C)

/-- The choices of actions, transfers and return operators in `RealizedStandardTermsStatement`,
uniform in the adelic point, test measure and spectral selection. -/
structure RealizationData where
  conjugate : C.Conjugate
  B : C.Sources
  E : C.Targets
  T : Ad → ∀ i : Σ l, RegularClass (levi l), (C.P i.1).Space ≃ₗᵢ[ℂ] (C.Q i).Space
  realizes : ∀ a (i : Σ l, RegularClass (levi l)),
    RealizesTransfer θ χ _ (C.trivial_ω i.1) i.2.rep a (B i.1).R (E i).R (T a i)
  I : ∀ i : Σ l, RegularClass (levi l), (C.Q i).Space ≃ₗᵢ[ℂ] (C.P i.1).Space
  intertwines : ∀ i, IsIntertwiner (characterTwist (E i).ρ ξ) (characterTwist (B i.1).ρ ξ) (I i)
  standard : ∀ i, (C.Q i).IsStandardAtZero (C.P i.1)
    (I i).toContinuousLinearEquiv.toContinuousLinearMap

variable {C}

/-- The actual `ProperTerms` assembled with these choices. -/
def RealizationData.terms (R : C.RealizationData) (m : Measure Ad) (a : Ad)
    (S : ∀ l, Set (isotypicParts (characterTwist (R.B l).ρ ξ)
      (norm_characterTwist (R.B l).right.norm ξ))) :
    ProperTerms m θ χ a (rationalSubgroup F G) levi
      (fun l => (C.P l).Space) (fun i => (C.Q i).Space) :=
  (C.data R.conjugate R.B R.E a (R.T a) (R.realizes a) S).assemble m R.I R.intertwines

end StandardTermsGeometry

/-- For the same spectral selection the two presentations admit realizations, and any
such realizations give the same selected traces and hence the same finite remainder. -/
def RealizedStandardTermsIndependenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    {χ ξ : AdelicGroupPoints F G →* Circle} {κ : Type u}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
    (C : StandardTermsGeometry D θ χ ξ levi) (J : C.Change),
    Nonempty C.RealizationData ∧ Nonempty J.geometry.RealizationData ∧
    ∀ (R : C.RealizationData) (R' : J.geometry.RealizationData)
      (m : Measure (AdelicGroupPoints F G)) (a : AdelicGroupPoints F G)
      {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
      {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ A H) [I.Boundaryless]
      {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L]
      [LieGroup I (minSmoothness ℝ 3) L] (j : L →* AdelicGroupPoints F G)
      (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
      (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ)
      {τ : Type v} (test : τ → AdelicGroupPoints F G → ℂ) (htest : ∀ f, Integrable (test f) m),
      let P := R.terms m a fun l => selectedParts I (characterTwist (R.B l).ρ ξ)
        (norm_characterTwist (R.B l).right.norm ξ) j ν K GV c
      let P' := R'.terms m a fun l => selectedParts I (characterTwist (R'.B l).ρ ξ)
        (norm_characterTwist (R'.B l).right.norm ξ) j ν K GV c
      P.TraceClassInput test htest →
        P'.TraceClassInput test htest ∧
        (∀ i f, operatorTrace (P'.compression test htest i f) =
          operatorTrace (P.compression test htest i f)) ∧
        ∀ [Fintype κ] [hR : ∀ l, Fintype (RegularClass (levi l))] (f : τ),
          letI : ∀ l, Fintype (RegularClass (J.leviData l)) := hR
          P'.remainder test htest f = P.remainder test htest f

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
