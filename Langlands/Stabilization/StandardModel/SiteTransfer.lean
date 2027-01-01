import Langlands.Stabilization.StandardModel.SitePrediction
import Langlands.Stabilization.StandardModel.SiteWeight

/-! # Transfer from ordinary stable multiplicities to the embedded pairs -/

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
namespace SiteTransfer
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} {X : ComponentForms ψ Z.D σ p}
    {T : Fibres X} {hs : FinitePlaceProductStatement} {ha : AdjointSignStatement.{0,v,0}}
    {U : LocalSign.Values.{0,r} F} {a : Maps U P} (R : SiteEmbedded.Realization (Z := Z) X T hs ha U a)
    (A : Type l) {E : Type} (B : HeckeSystem Z E) (δ : ∀ d, Symmetries F (B.Y d).G)

/-- The lower parameters over the chosen ambient label. Only proper data have a lower list.
Each parameter has one Hecke class and one stable character on the symmetric tests. -/
structure Lower where
  datum : Pairs A R.orbits → Option E
  principal : ∀ t, datum t = none ↔ Principal R.family t.2.1
  I : E → Type k
  [finite : ∀ d, Fintype (I d)]
  pair : ∀ d, I d ≃ {t // datum t = some d}
  label : ∀ d, I d → ↥((B.Y d).U.CA (B.Y d).D)
  form : ∀ d, I d → (B.Y d).D.symmetric (δ d) →ₗ[ℂ] ℂ

attribute [instance] Lower.finite

variable {R A B δ} (N : Lower.{v,r,l,k} R A B δ)

/-- The full elliptic class attached to a lower parameter. -/
abbrev Lower.index (d : E) (i : N.I d) : R.family.Y := (N.pair d i).val.2.1

/-- Stable summand, using the embedded lift of the parameter. -/
def Lower.stable (τ : Sigma) (d : E) (i : N.I d) (g : (B.Y d).D.symmetric (δ d)) : ℂ :=
  let y := N.index d i
  let D := R.family.entry y
  let φ := DatumSign.lift D.D ψ D.lands
  (Nat.card φ.Components : ℂ)⁻¹ * τ (neutral D.comparison.barred.group) *
    (((ha (R.signed y).roots).1.exists.choose φ.s : ℤ) : ℂ) * N.form d i g

/-- Proper stable multiplicity at each Hecke class over the specified label. -/
structure Lower.Multiplicity (τ : Sigma) (C : B.Classes) {Q : Type q}
    (q₀ : ∀ d, ↥((B.Y d).U.CA (B.Y d).D) → Q) (c : Q) : Prop where
  projects : ∀ d i, q₀ d (N.label d i) = c
  expansion : ∀ d (g : (B.Y d).D.symmetric (δ d)) b, q₀ d b = c →
    C d ⟨g.val,g.property.1⟩ b = ∑ i with b = N.label d i, N.stable τ d i g

/-- Transfer of each individual stable character on matching symmetric tests. -/
def Lower.Characters : Prop :=
  ∀ d i (f : Z.D.symmetric σ) (g : (B.Y d).D.symmetric (δ d)),
    (B.M d).Matches ⟨f.val,f.property.1⟩ ⟨g.val,g.property.1⟩ →
    N.form d i g = X.endo hs (ψ.s * SiteOrbits.label (Z := Z) X
      (fun y => X.barred.proj (R.family.t y)) (N.index d i)) f

end SiteTransfer

/-- Assemble the inputs for the stable sum in the ordinary recursion, including
an independent principal prediction. -/
def SiteTransferStatement : Prop :=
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
      (δ : ∀ d, Symmetries F ((D.proper j).Y d).G), (D.proper j).SymmetricTransfer δ →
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
