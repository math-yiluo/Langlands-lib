import Langlands.Stabilization.TwistedElliptic.OrbitMeasure
import Langlands.Stabilization.TwistedElliptic.AdelicAbelianization
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldWeilRestrictionTopology
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.GroupScheme.MatrixRepresentation

/-! # Transporting the Tamagawa measure to an adelic inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u v

namespace TraceDensity

variable {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
  {K : Type u} [NontriviallyNormedField K] {n d : ℕ}

/-- A parametrization near the identity of a one-place subgroup, with strict
derivatives of the matrix entries. The parameter dimension is `d`. -/
structure Chart (S : Subgroup B) (M : B → Matrix (Fin n) (Fin n) K) (d : ℕ) where
  param : (Fin d → K) → S
  origin : param 0 = 1
  radius : ℝ
  positive : 0 < radius
  chart : IsOpenEmbedding (fun x : Metric.ball (0 : Fin d → K) radius => param x.val)
  deriv : Fin n → Fin n → (Fin d → K) →L[K] K
  strict : ∀ i j, HasStrictFDerivAt (fun x => M (param x) i j) (deriv i j) 0

namespace Chart

variable {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d)

def tangent (i : Fin d) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => c.deriv a b (Pi.single i 1)

def gram : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => Matrix.trace (c.tangent i * c.tangent j)

/-- Square root of the modulus of the Gram determinant. -/
def density (mult : ℕ) : ℝ := Real.sqrt (‖c.gram.det‖ ^ mult)

omit [MeasurableSpace B] in
theorem density_pos (mult : ℕ) (h : c.gram.det ≠ 0) : 0 < c.density mult :=
  Real.sqrt_pos.2 (pow_pos (norm_pos_iff.mpr h) _)

/-- Thicken a local ball by a fixed compact set at the other places. -/
def tube (C : Set B) (r : ℝ) : Set B :=
  {g | ∃ x ∈ Metric.ball (0 : Fin d → K) r, ∃ h ∈ C, g = (c.param x : B) * h}

end Chart

/-- The same transversal Haar factor is used in both tubes. -/
def Agrees (M : B → Matrix (Fin n) (Fin n) K) (mult : ℕ)
    (S T : Subgroup B) (C : Set B) (m m' : Measure B) : Prop :=
  ∃ (d : ℕ) (c : Chart S M d) (c' : Chart T M d),
    c.gram.det ≠ 0 ∧ c'.gram.det ≠ 0 ∧
    Tendsto (fun r => (m' (c'.tube C r)).toReal / (m (c.tube C r)).toReal)
      (𝓝[>] 0) (𝓝 (c'.density mult / c.density mult))

end TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {I G H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

/-- Matrices are evaluated at the place whose factor is changing. -/
def Compare {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (S T : Subgroup (AdelicGroupPoints F H)) (C : Set (AdelicGroupPoints F H))
    (m m' : AdelicMeasure H) : Place F → Prop
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    Agrees (K := w.Completion) (fun g =>
      (ρ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F H w g)).val) w.mult S T C m m'
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    Agrees (K := FiniteCompletion F v) (fun g =>
      (ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F H v g)).val) 1 S T C m m'

def away (S : Subgroup (AdelicGroupPoints F H)) (p : Place F) :=
  S ⊓ (AdelicGroupPoints.atPlace F H p).toMonoidHom.ker

def atOnly (S : Subgroup (AdelicGroupPoints F H)) (p : Place F) :=
  S ⊓ ⨅ q : Place F, ⨅ _ : q ≠ p, (AdelicGroupPoints.atPlace F H q).toMonoidHom.ker

end TraceDensity

namespace AdelicPair

open TraceDensity

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

/-- Representatives in the connected model of the homogeneous space. -/
abbrev Rep := {x : WidePoints P.H // P.Invariant x}

/-- Adelic points of the inner form `x⁻¹ A x` as a subgroup of the enlarged group. -/
def stab (x : P.Rep) : Subgroup (AdelicGroupPoints F P.H) :=
  (wideMap P.a).range.comap ((MulAut.conj x.val).toMonoidHom.comp (extend P.H))

theorem mem_stab (x : P.Rep) (g : AdelicGroupPoints F P.H) :
    g ∈ P.stab x ↔ x.val * extend P.H g * x.val⁻¹ ∈ (wideMap P.a).range := Iff.rfl

abbrev Family := ∀ x : P.Rep, Measure (P.stab x)

def push (m : P.Family) (x : P.Rep) : AdelicMeasure P.H :=
  (m x).map Subtype.val

/-- Characterization by the base measure, adelic conjugation and one-place
transport of invariant volume. -/
def IsTransport (m : P.Family) : Prop :=
  (∀ x, (m x).IsHaarMeasure ∧ (m x).IsMulRightInvariant) ∧
  (∃ da : AdelicMeasure P.A, IsConnectedTamagawa da ∧
    ∀ x : P.Rep, x.val = 1 →
      P.push m x = da.map (AdelicGroupPoints.map F P.A P.H P.a)) ∧
  (∀ (x y : P.Rep) (g : AdelicGroupPoints F P.H),
    y.val * (x.val * extend P.H g)⁻¹ ∈ (wideMap P.a).range →
    P.push m y = (P.push m x).map (fun a => g⁻¹ * a * g)) ∧
  ∀ (x y : P.Rep) (p : Place F), away (P.stab x) p = away (P.stab y) p →
    ∀ (n : ℕ) (ρ : MatrixRepresentation P.H (Fin n)), IsClosedSubgroup ρ →
    ∀ C : Set (away (P.stab x) p), IsCompact C → C ∈ 𝓝 1 →
      Compare ρ (atOnly (P.stab x) p) (atOnly (P.stab y) p) (Subtype.val '' C)
        (P.push m x) (P.push m y) p

end AdelicPair

/-- Existence and uniqueness of the transported measures in the connected model. -/
def AdelicTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R),
      (∀ x : P.Rep, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H))) ∧
      ∃! m : P.Family, P.IsTransport m

end Langlands.Stabilization.TwistedElliptic
