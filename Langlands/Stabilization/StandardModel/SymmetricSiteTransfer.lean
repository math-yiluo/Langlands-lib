import Langlands.Stabilization.StandardModel.SiteTransfer

/-! # Transfer for symmetric source tests at an ordinary site -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.StandardModel
open Langlands.Global Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
  Langlands.Stabilization.Global Global.HeckeData Coefficient ParameterImage LocalSign
  FibreComparison EmbeddedPrincipal LevelSums Ordinary.Spectral.DiscreteInduction
universe v r l k q w u

/-- Assemble the inputs for the stable sum in the ordinary recursion, including
an independent principal prediction. -/
def SymmetricSiteTransferStatement : Prop :=
  SitePredictionStatement.{v,r,l} → ParameterImageStatement.{0,v,0} → OrbitComponentsStatement →
  EmbeddedPrincipalStatement.{0,v} → SiteWeightStatement → DatumTransportStatement.{0,0} →
  HeckeKernelsStatement.{0} → KerOneStatement →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {J : Diagram.{w,u} F Idx}
    (D : HeckeDiagram J) (j : Idx) {σ : Symmetries F (D.X j).G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} {X : ComponentForms ψ (D.X j).D σ p}
    {T : Fibres X} {hs : FinitePlaceProductStatement} {ha : AdjointSignStatement.{0,v,0}}
    {U : LocalSign.Values.{0,r} F} {a : Maps U P} (R : SiteEmbedded.Realization (Z := D.X j) X T hs ha U a),
    R.Factors → ∀ (τ : Sigma), SigmaSupport τ → SigmaQuotient τ →
    ∀ {O : Type} [Group O] (H : Subgroup O) {A : Type l} [Fintype A] (e : A ≃ (O ⧸ H))
      (δ : ∀ d, Symmetries F ((D.proper j).Y d).G),
    (∀ f : (D.X j).D.symmetric σ, ∀ d, ∃ g : ((D.proper j).Y d).D.symmetric (δ d),
      ((D.proper j).M d).Matches ⟨f.val,f.property.1⟩ ⟨g.val,g.property.1⟩) →
    ∀ (N : SiteTransfer.Lower.{v,r,l,k} R A (D.proper j) δ) (C : (D.proper j).Classes)
      {Q : Type q} (q₀ : ∀ d, ↥(((D.proper j).Y d).U.CA ((D.proper j).Y d).D) → Q) (c : Q),
    N.Multiplicity τ C q₀ c → N.Characters →
    (∀ d (i : N.I d), SiteWeight.Cyclic (J.link j d).rep ∧
      SiteWeight.Matched (R.family.entry (N.index d i)).D (J.link j d).rep) →
    ∀ f : (D.X j).D.symmetric σ, ∃ g : (D.proper j).Tests,
      (∀ d, ((D.proper j).M d).Matches ⟨f.val,f.property.1⟩ (g d)) ∧
      Nonempty (LevelResolution.Transferred (D.proper j) C q₀ c g
        (SitePrediction.form (Z := D.X j) X hs ha τ H f) A R.orbits τ R.sign ((R.toOrbits H e).value f))

end Langlands.Stabilization.StandardModel
