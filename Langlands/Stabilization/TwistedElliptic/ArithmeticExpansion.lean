import Langlands.Stabilization.TwistedElliptic.FamilyDiagram
import Langlands.Stabilization.TwistedElliptic.ShaOrder
import Langlands.Stabilization.TwistedElliptic.CorootExtension

/-! # The normalized elliptic expansion from localization orders -/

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

/-- The rational pairing for a marked model over a number field. -/
def rationalPairing {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
    (P : MatrixPairing T H U) (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G) :
    RationalPairing θ P.globalData :=
  P.pairing D hG (MarkedCharacters.extends_of_isMaximalTorus _ T.R.maxT)

/-- A comparison at one representative needs the localization orders of
only the original group and this endoscopic group. -/
theorem comparisonWitness_of_shaOrder {A : EllipticEndoscopy L}
    (P : MatrixPairing A.E.torus A.M.group U) (m : A.Measures D ha)
    (htau : ConnectedTamagawaStatement.{0}) (sG : HasShaOrder hG)
    (sH : HasShaOrder A.M.reductive) (ht : P.Transports) (hd : HasDiagram hG θ U) :
    ComparisonWitness hG m P.globalData where
  diagonal := P.diagonal P.cartan
  pairing := ⟨P.rationalPairing D hG⟩
  ambient := (centreDuality_iff_shaOrder hG A.E.torus.choice D.groupIso
    (D.isInnerGeometric hG) htau).mpr sG
  endoscopic := (centreDuality_iff_shaOrder A.M.reductive P.choiceH (Iso.refl _)
    (isInnerGeometric_refl _) htau).mpr sH
  lifts := ⟨P.lifts, inferInstance, ⟨P.automorphismLifts P.cartan ht⟩⟩
  conorm := ⟨MarkedCharacters.identification m
    (MarkedCharacters.ranges_of_annihilators A D hG
      (MarkedCharacters.extends_of_isMaximalTorus _ A.E.torus.R.maxT)
      (MarkedCharacters.extends_of_isMaximalTorus _ A.H.maximal))⟩
  diagram := hd

variable {A₀ : EllipticEndoscopy L} {P₀ : MatrixPairing A₀.E.torus A₀.M.group U}
  (h₀ : P₀.NormMark) {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  (r : A₀.E.torus.InnerTorusAlignment D R)
  (hB : B.toMatrixLGroup.IsReductiveModel) (hm : SplitMeasureStatement.{0})
  (M : EllipticMeasures hG θ) {Q : Set (EllipticEndoscopy L)}
  {a : Q → W → ComplexGL B.n} {d : ∀ A, EndoscopicDatum B (a A)}
  (P : ∀ A : Q, MatrixPairing A.val.E.torus A.val.M.group (d A))
  (agree : ∀ A, P₀.CompatibleEmbedding (P A))
  (meas : (A : Q) → A.val.Measures D ha)
  (he : EllipticStabilizationStatement.{0}) (htau : ConnectedTamagawaStatement.{0})
  (hi : EllipticIndexStatement.{0}) (sG : HasShaOrder hG)
  (sH : ∀ A : Q, HasShaOrder A.val.M.reductive)
  (hθ : IsQuasiSemisimple θ 1) {ω : Character G} (hw : TrivialOnRational ω)
  (hQ : IsEndoscopicSystem D ω Q) {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
  {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}
  (hf : IsTest hG f) (hg : ∀ A : Q, A.val.TestFunction D (g A))
  (hmatch : ∀ A : Q, MatchesTranslates (meas A) f (g A))

include h₀ r hB hm agree he htau hi sG sH hθ hw hQ hΓ hf hg hmatch

/-- Compare the normalized coefficients using one auxiliary rational point. -/
theorem of_matching_of_shaOrder (marks : ∀ A, (P A).NormMark)
    (ht : ∀ A, (P A).Transports) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω := by
  refine NormalizedExpansion.of_matching (family P) M meas he hB htau hm hi hθ
    (P₀.rationalPairing D hG).coordinates.regular hw hQ ?_ hΓ hf hg hmatch
  intro A
  exact (P A).comparisonWitness_of_shaOrder (meas A) htau sG (sH A) (ht A)
    ⟨p, R, CentralComponents (fixedG B), inferInstance,
      ⟨h₀.indicesFor r (MarkedCharacters.extends_of_isMaximalTorus _ A₀.E.torus.R.maxT)
        hB hm M (marks A) (agree A)⟩⟩

/-- Character tests can supply the required transport of automorphisms. -/
theorem of_arithmeticTests_of_shaOrder [IsTopologicalGroup W] [BaireSpace W]
    (marks : ∀ A, (P A).AmbientMarking)
    (hpre : PreCharacterStatement.{0}) (functorial : ∀ A : Q, A.val.I.Functorial A.val.I)
    (tests : ∀ A : Q, ∃ level : (P A).ArithmeticLevel, (P A).ArithmeticTests (P A) level) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧
    NormalizedExpansion.Identity (family P) M meas f g Γ ω := by
  apply of_matching_of_shaOrder h₀ r hB hm M P agree meas he htau hi sG sH hθ
    hw hQ hΓ hf hg hmatch (fun A => (marks A).normMark)
  intro A
  obtain ⟨level,hl⟩ := tests A
  exact (P A).transports ((P A).characterComparison_of_tests (P A) level
    (marks A) (marks A) rfl rfl (functorial A) hpre hl)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
