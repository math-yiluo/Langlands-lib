import Langlands.Stabilization.Spectral.SharpDiscrete
import Langlands.Stabilization.Descent.ExceptionalParameters
import Langlands.Stabilization.Descent.ClassSupport
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Orbital coefficients and the exceptional classes in MW X.8.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer AdelicTwist.Stability
open Descent.GeometricCoefficients Descent.StableCorrespondence
open Endoscopy.Weighted.OrbitalGerm

universe u t

variable {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}

/-- A point `uγ` with semisimple part in the specified stable class.
Unipotence is tested in all algebraic matrix representations. -/
structure JordanPoint {A : Input F (places V)} (O : A.Class) where
  semi : Descent.StableCorrespondence.Points A.X.space (places V)
  member : semi ∈ members O
  unip : ∀ v : ↥(places V), rationalPoints (atCompletion A.X.space v).group
  centralizes : ∀ v : ↥(places V),
    (rationalTwist (atCompletion A.X.space v).twist).conj (unip v) (semi v).val = (semi v).val
  nilpotent : ∀ (v : ↥(places V)) n (ρ : MatrixRepresentation (atCompletion A.X.space v).group (Fin n)),
    IsNilpotent ((ρ.rationalMatrix (unip v) : Matrix (Fin n) (Fin n) (Geometric.AtPlace F v)) - 1)

def JordanPoint.point {A : Input F (places V)} {O : A.Class} (x : JordanPoint (A := A) O)
    (v : ↥(places V)) := x.unip v * (x.semi v).val

/-- The VI.2.3 and VI.5.4 expansions in common orbital coordinates.
`orbital` supplies the normalized orbital integrals in the chosen chart. -/
structure OrbitalCoefficients (C : System.{u} F (places V)) (j : C.I) where
  orbital : (∀ v : ↥(places V), rationalPoints (atCompletion (C.input j).X.space v).group) →
    Dist (C.input j).ordinary
  n : (C.input j).Class → ℕ
  rep : ∀ O, Fin (n O) → JordanPoint (A := C.input j) O
  a : ∀ O, Fin (n O) → ℂ
  b : ∀ O, Fin (n O) → ℂ
  invariant : ∀ O, (C.input j).invariant O = ∑ k, a O k • orbital (rep O k).point
  endoscopic : ∀ O, C.AE j O = ∑ k, b O k • orbital (rep O k).point

/-- A comparison of the adelic and geometric test spaces at one level.
`exceptional` is the remaining locus after geometric reduction. -/
structure GeometricSide (D : AdelicTwist F G) (K : AdelicLevels F G) (V : Finset (FinitePlace F)) where
  C : System.{u} F (places V)
  j : C.I
  group : (C.input j).G = G
  twist : HEq (C.input j).X.twist D.theta.asIso
  levels : ∀ p ∉ V, HEq ((C.input j).levelGroup (.inr p)) (K.L p).toSubgroup
  origin : ∀ p ∉ V, (C.input j).origin (.inr p) ∈ (C.input j).levelGroup (.inr p)
  tests : D.Test → (C.input j).ordinary.Q
  rows : OrbitalCoefficients C j
  exceptional : Set (C.input j).Class
  reduced : ∀ O ∉ exceptional, C.AE j O = (C.input j).invariant O

namespace GeometricSide

variable (B : GeometricSide.{u} D K V)

abbrev Class := (B.C.input B.j).Class

def value (O : B.Class) (k : Fin (B.rows.n O)) (g : D.Test) : ℂ :=
  B.rows.orbital (B.rows.rep O k).point (B.tests g)

def term (O : B.Class) (g : D.Test) : ℂ :=
  (B.C.input B.j).invariant O (B.tests g) - B.C.AE B.j O (B.tests g)

/-- The regrouped geometric difference from VI.6.11 after proper Levi cancellation. -/
def difference (g : D.Test) : ℂ := ∑ᶠ O, B.term O g

/-- Unit tests isolating one class among the remaining classes. -/
def isolates (O : B.Class) : Set D.Test :=
  {g | IsUnitOff K.L V g.val ∧ ∀ R ∈ B.exceptional, R ≠ O → ∀ k, B.value R k g = 0}

/-- Independence of the `uγ` orbital integrals on isolating tests. -/
def Independent : Prop :=
  ∀ O ∈ B.exceptional, LinearIndependent ℂ (fun k => fun g : ↥(B.isolates O) => B.value O k g)

/-- The joint local kernel, tested on all pure products with this factor. -/
def kernel (A : Sharp.GlobalAction.{t} D) (p : FinitePlace F) : Set (A.Factor (.inr p)) :=
  {y | ∀ (hp : (Sum.inr p : Place F) ∈ places V) (f : A.Factors (places V)),
    f ⟨.inr p, hp⟩ = y → ∀ g, Sharp.Represents K V f g →
      ∀ O ∈ B.exceptional, ∀ k, B.value O k g = 0}

end GeometricSide

/-- The two uses of the reduction to exceptional classes in X.8.1 and X.8.5. -/
def OrbitalCoefficientsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {V : Finset (FinitePlace F)} (B : GeometricSide.{u} D K V),
    (∀ O g, B.term O g = ∑ k, (B.rows.a O k - B.rows.b O k) * B.value O k g) ∧
    (∀ (A : Sharp.GlobalAction.{t} D) (p : FinitePlace F)
      (hp : (Sum.inr p : Place F) ∈ places V) (f : A.Factors (places V)),
      f ⟨.inr p, hp⟩ ∈ B.kernel A p → ∀ g, Sharp.Represents K V f g → B.difference g = 0) ∧
    (B.Independent → (∀ g : D.Test, IsUnitOff K.L V g.val → B.difference g = 0) →
      (∀ O ∈ B.exceptional, B.rows.a O = B.rows.b O) ∧
      ∀ O, B.C.AE B.j O = (B.C.input B.j).invariant O)

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficientsStatement
#check Langlands.Stabilization.Spectral.Theorem.GeometricSide.Independent
