import Langlands.Stabilization.TwistedElliptic.AdelicTransport

/-! # Tamagawa measure on the adelic homogeneous space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}

/-- Borel measure with its topology on the adelic homogeneous space. -/
structure CosetMeasure (i : I ⟶ G) where
  topology : TopologicalSpace (AdelicCoset i)
  measure : @Measure (AdelicCoset i) (@borel _ topology)

namespace CosetMeasure

variable (dx : CosetMeasure i)

/-- Local compactness, separability conditions and regularity for integration. -/
def Regular : Prop :=
  letI := dx.topology
  letI := borel (AdelicCoset i)
  T2Space (AdelicCoset i) ∧ LocallyCompactSpace (AdelicCoset i) ∧
    SecondCountableTopology (AdelicCoset i) ∧ dx.measure.Regular ∧
    IsFiniteMeasureOnCompacts dx.measure ∧ dx.measure.IsOpenPosMeasure

/-- The right action in the original group preserves the Borel measure. -/
def Invariant : Prop :=
  letI := dx.topology
  letI := borel (AdelicCoset i)
  ∀ g : AdelicGroupPoints F G, ∃ e : AdelicCoset i ≃ₜ AdelicCoset i,
    (∀ c c', c.IsTranslate g c' ↔ e c = c') ∧ MeasurePreserving e dx.measure dx.measure

end CosetMeasure

variable [Smooth I.X.hom] [IsAffineHom I.X.hom]

namespace AdelicPair

variable {R : TorusResolution i} (P : AdelicPair R)

/-- One orbit for the enlarged group. -/
abbrev Fibre (x : P.Rep) := LeftQuotient (P.stab x)

def project (x : P.Rep) (g : AdelicGroupPoints F P.H) : P.Fibre x :=
  Quotient.mk _ g

theorem project_mul (x : P.Rep) (a : P.stab x) (g : AdelicGroupPoints F P.H) :
    P.project x (a.val * g) = P.project x g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  exact (P.stab x).inv_mem a.property

/-- Identify the orbit as an open subset. Its induced measure is fixed by
the Weil formula using the transported stabilizer measure. -/
def MeasuredFibre (dx : CosetMeasure i) (dh : AdelicMeasure P.H)
    (m : P.Family) (x : P.Rep) : Prop :=
  letI := dx.topology
  letI := P.reductive.isAffineHom
  letI : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  letI := borel (P.Fibre x)
  letI : BorelSpace (P.Fibre x) := ⟨rfl⟩
  ∃ (e : P.Fibre x → AdelicCoset i) (dq : Measure (P.Fibre x))
    (_h : (m x).IsMulRightInvariant),
    IsOpenEmbedding e ∧
    (∀ (g : AdelicGroupPoints F P.H) (c : AdelicCoset i),
      P.Presents c (x.val * extend P.H g) ↔ e (P.project x g) = c) ∧
    IsCompatible (P.stab x) dh (m x) dq ∧
    ∀ s, MeasurableSet s → dq s = dx.measure (e '' s)

/-- Counting on the orbit set of the connected enlargement, and Tamagawa
quotient measure on each orbit. -/
def Measures (dx : CosetMeasure i) : Prop :=
  P.Comparison ∧
  (∃ S : Set P.Rep, S.Countable ∧
    ∀ c, ∃ x ∈ S, ∃ g : AdelicGroupPoints F P.H, P.Presents c (x.val * extend P.H g)) ∧
  ∃ (dh : AdelicMeasure P.H) (m : P.Family),
    IsConnectedTamagawa dh ∧ P.IsTransport m ∧ ∀ x, P.MeasuredFibre dx dh m x

end AdelicPair

/-- Normalization computed in some connected enlargement. -/
def IsCosetTamagawa (dx : CosetMeasure i) : Prop :=
  ∃ (R : TorusResolution i) (P : AdelicPair R), P.Measures dx

/-- The computed Borel measure and topology exist, are independent of the
resolution and enlargement, and are preserved by the original group. -/
def HomogeneousMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∃! dx : CosetMeasure (stableι hG θ p), IsCosetTamagawa dx) ∧
    ∀ dx : CosetMeasure (stableι hG θ p), IsCosetTamagawa dx →
      dx.Regular ∧ dx.Invariant ∧
      ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R), P.Measures dx

end Langlands.Stabilization.TwistedElliptic
