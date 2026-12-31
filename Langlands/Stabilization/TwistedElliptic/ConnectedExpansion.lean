import Langlands.Stabilization.TwistedElliptic.ArithmeticExpansion
import Langlands.Stabilization.TwistedElliptic.InnerCocenterOrder
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.SplitMeasureProof
import Langlands.Stabilization.TwistedElliptic.EllipticIndexProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof

/-! # Coefficient comparison and normalized expansion for connected reductive groups -/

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
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}

variable {A₀ : EllipticEndoscopy L} {P₀ : MatrixPairing A₀.E.torus A₀.M.group U}
  (h₀ : P₀.NormMark) {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  (r : A₀.E.torus.InnerTorusAlignment D R)
  (hB : B.toMatrixLGroup.IsReductiveModel) (M : EllipticMeasures hG θ)

section Single

variable {c : W → ComplexGL B.n} {V : EndoscopicDatum B c}
  {A : EllipticEndoscopy L} {P : MatrixPairing A.E.torus A.M.group V}
  (mark : P.NormMark) (agree : P₀.CompatibleEmbedding P)

/-- Transport the restriction diagram of the auxiliary point to a compatible
marking using extension from the maximal torus and the split measure theorem. -/
def NormMark.connectedIndices (h₀ : P₀.NormMark) (r : A₀.E.torus.InnerTorusAlignment D R)
    (hB : B.toMatrixLGroup.IsReductiveModel) (M : EllipticMeasures hG θ)
    (mark : P.NormMark) (agree : P₀.CompatibleEmbedding P) :
    RestrictionIndices p R V (CentralComponents (fixedG B)) :=
  h₀.indicesFor r (MarkedCharacters.extends_of_isMaximalTorus _ A₀.E.torus.R.maxT)
    hB splitMeasureStatement M mark agree

include h₀ r hB M mark agree

/-- One auxiliary point supplies the diagram. Both groups have the required
localization orders by connected reductivity. -/
theorem NormMark.connectedWitness (m : A.Measures D ha) (ht : P.Transports) :
    ComparisonWitness hG m P.globalData :=
  P.comparisonWitness_of_shaOrder m connectedTamagawa (shaOrder_of_connectedReductive hG)
    (shaOrder_of_connectedReductive A.M.reductive) ht
    ⟨p, R, CentralComponents (fixedG B), inferInstance, ⟨h₀.connectedIndices r hB M mark agree⟩⟩

/-- Compare the two conventions before summing over representatives. -/
theorem NormMark.connectedFormulas (N : StableMeasures hG θ) (m : A.Measures D ha)
    (ht : P.Transports) :
    jacobian θ = (j P.globalData : ℝ) ∧ 0 < jacobian θ ∧
    m.coefficient M N = (ksCoefficient P.globalData : ℝ) ∧
    (ksCoefficient P.globalData : ℝ) = jacobian θ * (mwCoefficient P.globalData : ℝ) ∧
    m.coefficient M N / jacobian θ = (mwCoefficient P.globalData : ℝ) ∧
    (m.coefficient M N = (mwCoefficient P.globalData : ℝ) ↔ jacobian θ = 1) :=
  (h₀.connectedWitness r hB M mark agree m ht).formulas M N hB connectedTamagawa
    splitMeasureStatement ellipticIndex

end Single

variable {Q : Set (EllipticEndoscopy L)}
  {a : Q → W → ComplexGL B.n} {d : ∀ A, EndoscopicDatum B (a A)}
  (P : ∀ A : Q, MatrixPairing A.val.E.torus A.val.M.group (d A))
  (agree : ∀ A, P₀.CompatibleEmbedding (P A))
  (meas : (A : Q) → A.val.Measures D ha)
  {ω : Character G} {Γ : Set (EllipticPoint hG θ)}
  {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}

include h₀ r hB agree

/-- Convert an individual convergent expansion without a stabilization
hypothesis for other test functions or groups. -/
theorem NormMark.of_expansion (N : StableMeasures hG θ) (marks : ∀ A, (P A).NormMark)
    (ht : ∀ A, (P A).Transports) (hs : Summable fun p : Γ => M.term ω f p.val)
    (hx : EndoscopicExpansion.Identity M N meas f g Γ ω) :
    NormalizedExpansion.Identity (family P) M meas f g Γ ω := by
  refine NormalizedExpansion.convert (family P) ?_ splitCentreStatement ellipticIndex
    (P₀.rationalPairing D hG).coordinates.regular hs hx
  exact NormalizedExpansion.compatible_of_witnesses (family P) M N meas hB connectedTamagawa
    splitMeasureStatement ellipticIndex fun A =>
      h₀.connectedWitness r hB M (marks A) (agree A) (meas A) (ht A)

variable (he : EllipticStabilizationStatement.{0}) (hθ : IsQuasiSemisimple θ 1)
  (hw : TrivialOnRational ω) (hQ : IsEndoscopicSystem D ω Q) (hΓ : IsGamma hG θ Γ)
  (hf : IsTest hG f) (hg : ∀ A : Q, A.val.TestFunction D (g A))
  (hmatch : ∀ A : Q, MatchesTranslates (meas A) f (g A))

include he hθ hw hQ hΓ hf hg hmatch

/-- Normalize the elliptic identity on matching translates. -/
theorem NormMark.of_matching (marks : ∀ A, (P A).NormMark) (ht : ∀ A, (P A).Transports) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω :=
  of_matching_of_shaOrder h₀ r hB splitMeasureStatement M P agree meas he connectedTamagawa
    ellipticIndex (shaOrder_of_connectedReductive hG)
    (fun A => shaOrder_of_connectedReductive A.val.M.reductive) hθ hw hQ hΓ hf hg hmatch marks ht

/-- Character tests for the marked models suffice to establish transport. -/
theorem of_arithmeticTests [IsTopologicalGroup W] [BaireSpace W]
    (marks : ∀ A, (P A).AmbientMarking) (functorial : ∀ A : Q, A.val.I.Functorial A.val.I)
    (tests : ∀ A : Q, ∃ level : (P A).ArithmeticLevel, (P A).ArithmeticTests (P A) level) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω :=
  of_arithmeticTests_of_shaOrder h₀ r hB splitMeasureStatement M P agree meas he connectedTamagawa
    ellipticIndex (shaOrder_of_connectedReductive hG)
    (fun A => shaOrder_of_connectedReductive A.val.M.reductive) hθ hw hQ hΓ hf hg hmatch marks
    preCharacter functorial tests

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
