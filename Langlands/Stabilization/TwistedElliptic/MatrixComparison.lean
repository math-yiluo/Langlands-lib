import Langlands.Stabilization.TwistedElliptic.MarkedNormalizer
import Langlands.Stabilization.TwistedElliptic.InnerCentreDuality
import Langlands.Stabilization.TwistedElliptic.IndexComparison

/-! # Coefficients and trace identities for paired matrix realizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion OrbitalAverage

universe u

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A : EllipticEndoscopy L}

/-- The component and cohomology diagram can use any one elliptic point. -/
def HasDiagram (hG : IsConnectedReductive G) (θ : G ≅ G) (U : EndoscopicDatum B b) : Prop :=
  ∃ (p : EllipticPoint hG θ) (R : Kappa.Resolution p) (T : Type)
    (_ : AddGroup T), Nonempty (RestrictionIndices p R U T)

section Single

variable (P : MatrixPairing A.E.torus A.M.group U) (c : P.Cartan) (ht : P.Transports)
  (h : InnerCentreDualityStatement)
  (hx : MarkedCharacters.Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)
  (hy : MarkedCharacters.Extends A.M.reductive A.H.i) (m : A.Measures D ha)
  (hd : HasDiagram hG θ U)

include c ht h hx hy hd

/-- Use the same ambient torus for the rational pairing and the comparison
of conorms, and the marked endoscopic torus for the comparison of lifts. -/
theorem comparisonWitness : ComparisonWitness hG m P.globalData where
  diagonal := P.diagonal c
  pairing := ⟨P.pairing D hG hx⟩
  ambient := h.ambient D hG A.E.torus.choice
  endoscopic := h.quasiSplit A.H.quasiSplit P.choiceH
  lifts := ⟨P.lifts, inferInstance, ⟨P.automorphismLifts c ht⟩⟩
  conorm := ⟨MarkedCharacters.identification m
    (MarkedCharacters.ranges_of_annihilators A D hG hx hy)⟩
  diagram := hd

theorem coefficients (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (hB : B.toMatrixLGroup.IsReductiveModel) (htau : ConnectedTamagawaStatement.{0})
    (hm : SplitMeasureStatement.{0}) (hi : EllipticIndexStatement.{0}) :
    jacobian θ = (j P.globalData : ℝ) ∧ 0 < jacobian θ ∧
    m.coefficient M N = (ksCoefficient P.globalData : ℝ) ∧
    (ksCoefficient P.globalData : ℝ) = jacobian θ * (mwCoefficient P.globalData : ℝ) ∧
    m.coefficient M N / jacobian θ = (mwCoefficient P.globalData : ℝ) ∧
    (m.coefficient M N = (mwCoefficient P.globalData : ℝ) ↔ jacobian θ = 1) :=
  (P.comparisonWitness c ht h hx hy m hd).formulas M N hB htau hm hi

end Single

variable {Q : Set (EllipticEndoscopy L)} {a : Q → W → ComplexGL B.n}
  {d : ∀ A, EndoscopicDatum B (a A)}
  (P : ∀ A : Q, MatrixPairing A.val.E.torus A.val.M.group (d A))

/-- Assemble the models of a fixed system of representatives. -/
def family : NormalizedExpansion.Family B Q where
  cocycle := a
  datum := d
  model A := (P A).globalData

theorem of_matching (M : EllipticMeasures hG θ) (meas : (A : Q) → A.val.Measures D ha)
    (he : EllipticStabilizationStatement.{0}) (hB : B.toMatrixLGroup.IsReductiveModel)
    (htau : ConnectedTamagawaStatement.{0}) (hm : SplitMeasureStatement.{0})
    (hi : EllipticIndexStatement.{0}) (h : InnerCentreDualityStatement)
    (c : ∀ A, (P A).Cartan) (ht : ∀ A, (P A).Transports)
    (hx : ∀ A : Q, MarkedCharacters.Extends L.quasiSplit.isConnectedReductive A.val.E.torus.R.t)
    (hy : ∀ A : Q, MarkedCharacters.Extends A.val.M.reductive A.val.H.i)
    (hd : ∀ A, HasDiagram hG θ (d A)) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    {ω : Character G} (hw : TrivialOnRational ω) (hQ : IsEndoscopicSystem D ω Q)
    {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
    {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}
    (hf : IsTest hG f) (hg : ∀ A : Q, A.val.TestFunction D (g A))
    (hmatch : ∀ A : Q, MatchesTranslates (meas A) f (g A)) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω :=
  NormalizedExpansion.of_matching (family P) M meas he hB htau hm hi hθ hr hw hQ
    (fun A => (P A).comparisonWitness (c A) (ht A) h (hx A) (hy A) (meas A) (hd A))
    hΓ hf hg hmatch

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
