import Langlands.Stabilization.TwistedElliptic.InnerDiagram
import Langlands.Stabilization.TwistedElliptic.CentralMarking
import Langlands.Stabilization.TwistedElliptic.MarkedArithmetic

/-! # A single rational alignment for the normalized elliptic expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion OrbitalAverage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A₀ : EllipticEndoscopy L}
  {P₀ : MatrixPairing A₀.E.torus A₀.M.group U} (h₀ : P₀.NormMark)
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  (r : A₀.E.torus.InnerTorusAlignment D R)
  (x₀ : MarkedCharacters.Extends L.quasiSplit.isConnectedReductive A₀.E.torus.R.t)
  (hB : B.toMatrixLGroup.IsReductiveModel) (hm : SplitMeasureStatement.{0})
  (M : EllipticMeasures hG θ)

/-- Use the restriction at the auxiliary point for any compatible marking. -/
def NormMark.indicesFor {c : W → ComplexGL B.n} {V : EndoscopicDatum B c}
    {A : EllipticEndoscopy L} {P : MatrixPairing A.E.torus A.M.group V}
    (h : P.NormMark) (agree : P₀.CompatibleEmbedding P) :
    RestrictionIndices p R V (CentralComponents (fixedG B)) :=
  h₀.transportIndices h agree hB (P₀.diagonal P₀.cartan) (P.diagonal P.cartan)
    (h₀.innerIndices r hB (P₀.diagonal P₀.cartan) x₀ hm M
      (P₀.pairing D hG x₀).coordinates.regular)

variable {Q : Set (EllipticEndoscopy L)} {a : Q → W → ComplexGL B.n}
  {d : ∀ A, EndoscopicDatum B (a A)}
  (P : ∀ A : Q, MatrixPairing A.val.E.torus A.val.M.group (d A))
  (agree : ∀ A, P₀.CompatibleEmbedding (P A))
  (meas : (A : Q) → A.val.Measures D ha)
  (he : EllipticStabilizationStatement.{0}) (htau : ConnectedTamagawaStatement.{0})
  (hi : EllipticIndexStatement.{0}) (h : InnerCentreDualityStatement)
  (hx : ∀ A : Q, MarkedCharacters.Extends L.quasiSplit.isConnectedReductive A.val.E.torus.R.t)
  (hy : ∀ A : Q, MarkedCharacters.Extends A.val.M.reductive A.val.H.i)
  (hθ : IsQuasiSemisimple θ 1) {ω : Character G} (hw : TrivialOnRational ω)
  (hQ : IsEndoscopicSystem D ω Q) {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
  {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}
  (hf : IsTest hG f) (hg : ∀ A : Q, A.val.TestFunction D (g A))
  (hmatch : ∀ A : Q, MatchesTranslates (meas A) f (g A))

include h₀ r x₀ hB hm agree he htau hi h hx hy hθ hw hQ hΓ hf hg hmatch

/-- The auxiliary endoscopy need not belong to the system of representatives. -/
theorem of_matching_of_innerAlignment (marks : ∀ A, (P A).NormMark)
    (ht : ∀ A, (P A).Transports) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω := by
  have hd (A : Q) : HasDiagram hG θ (d A) :=
    ⟨p, R, CentralComponents (fixedG B), inferInstance,
      ⟨h₀.indicesFor r x₀ hB hm M (marks A) (agree A)⟩⟩
  exact of_matching P M meas he hB htau hm hi h (fun A => (P A).cartan) ht hx hy hd
    hθ (P₀.pairing D hG x₀).coordinates.regular hw hQ hΓ hf hg hmatch

/-- The character tests at one arithmetic level per representative supply
the transport of automorphisms needed in the coefficient comparison. -/
theorem of_matching_of_arithmeticTests [IsTopologicalGroup W] [BaireSpace W]
    (marks : ∀ A, (P A).AmbientMarking)
    (hpre : PreCharacterStatement.{0}) (functorial : ∀ A : Q, A.val.I.Functorial A.val.I)
    (tests : ∀ A : Q, ∃ level : (P A).ArithmeticLevel, (P A).ArithmeticTests (P A) level) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω := by
  apply of_matching_of_innerAlignment h₀ r x₀ hB hm M P agree meas he htau hi h hx hy hθ
    hw hQ hΓ hf hg hmatch (fun A => (marks A).normMark)
  intro A
  obtain ⟨level,hl⟩ := tests A
  exact (P A).transports ((P A).characterComparison_of_tests (P A) level
    (marks A) (marks A) rfl rfl (functorial A) hpre hl)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
