import Langlands.Stabilization.StandardModel.ComponentForms

/-! # Comparison of the regular Weyl and elliptic fibres -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Coefficient Global Global.HeckeData

universe u v

namespace FibreComparison

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {S : Set (ComplexGL n)}

/-- The regular terms in the full Weyl coset, before factoring out a common value. -/
def spectral (D : WeylFibre G S) (a : D.W → ℂ) : ℂ :=
  letI := D.finite
  (↑(↑((Fintype.card D.W : ℚ)⁻¹) : ℝ) : ℂ) *
    ∑ w : D.W with (D.action w - 1).det ≠ 0,
      (↑(↑(rootSign D.base.positive (D.action w) *
        ((D.action w - 1).det.natAbs : ℚ)⁻¹) : ℝ) : ℂ) * a w

/-- The terms after translating the elliptic variable by the distinguished element. -/
def endoscopic (σ : Sigma) (G : Subgroup (ComplexGL n)) (R : Finset (ComplexGL n))
    (b : ComplexGL n → ℂ) : ℂ :=
  ∑ s ∈ R, (↑((componentOrder (cent G s) : ℝ)⁻¹ * σ (neutral (cent G s))) : ℂ) * b s

/-- This comparison also works on the single twisted fibre when its two weights
are identified by the twisted coefficient formula. -/
def Single : Prop := ∀ {n : ℕ} {G : Subgroup (ComplexGL n)} {S : Set (ComplexGL n)}
    (σ : Sigma) (D : WeylFibre G S) (R : Finset (ComplexGL n))
    (a : D.W → ℂ) (b : ComplexGL n → ℂ) (A B : ℂ),
    (∀ w, (D.action w - 1).det ≠ 0 → a w = A) → (∀ s ∈ R, b s = B) →
    spectral D a = iWeight D * A ∧ endoscopic σ G R b = eWeight σ G R * B ∧
      (iWeight D = eWeight σ G R → endoscopic σ G R b - spectral D a = iWeight D * (B - A))

/-- An invariant distribution and the two remainders after removing the expected terms. -/
structure Distributions (H : Type) where
  invariant : H → ℂ
  zeroR : H → ℂ
  zeroS : H → ℂ

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    {D : HeckeData F H} {σ : Symmetries F H} {p : FinitePlace F}
    (X : ComponentForms ψ D σ p)

/-- Representatives and the two test values on each fibre. The second value
already includes the translation by the distinguished element. -/
structure Fibres where
  weyl : ∀ x : ψ.Components, WeylFibre X.barred.group (X.barred.component (ψ.barredEquiv X.barred x))
  reps : ψ.Components → Finset (ComplexGL X.barred.m)
  elliptic : ∀ x, EllReps X.barred.group (X.barred.component (ψ.barredEquiv X.barred x)) (reps x)
  op : ∀ x, (weyl x).W → D.symmetric σ → ℂ
  endo : ψ.Components → ComplexGL X.barred.m → D.symmetric σ → ℂ

variable (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    (h : SigmaStatement) (A : Distributions (D.symmetric σ)) (c : ℝ)

def i (x : ψ.Components) : ℝ := X.barred.iPsi h.1 (ψ.barredEquiv X.barred x)

def e (x : ψ.Components) : ℝ := X.barred.ePsi h.1 h.constants (ψ.barredEquiv X.barred x)

/-- The two grouped expansions before constancy on fibres is used. -/
structure Grouped (T : Fibres X) : Prop where
  spectral_eq : ∀ f, A.invariant f - A.zeroR f = (c : ℂ) *
    ∑ x : (X.terms hs ha).S, (((X.terms hs ha).sign x : ℤ) : ℂ) *
      spectral (T.weyl x) (fun w => T.op x w f)
  endoscopic_eq : ∀ f, A.invariant f - A.zeroS f = (c : ℂ) *
    ∑ x : (X.terms hs ha).S, (((X.terms hs ha).sign x : ℤ) : ℂ) *
      endoscopic h.constants X.barred.group (T.reps x) (fun s => T.endo x s f)

/-- The two constancy assertions are independent. -/
def Descends (T : Fibres X) : Prop :=
  (∀ x w, ((T.weyl x).action w - 1).det ≠ 0 → ∀ f, T.op x w f = X.op hs x f) ∧
  (∀ x s, s ∈ T.reps x → ∀ f, T.endo x s f = X.endo hs (ψ.s * x) f)

/-- The two component expansions, the comparison with sign in the order
stable minus spectral, and the consequence of global intertwining. -/
structure Compared : Prop where
  spectral_eq : ∀ f, A.invariant f - A.zeroR f = (c : ℂ) *
    ∑ x : (X.terms hs ha).S, (i X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) * X.op hs x f
  endoscopic_eq : ∀ f, A.invariant f - A.zeroS f = (c : ℂ) *
    ∑ x : (X.terms hs ha).S, (e X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) *
      X.endo hs ((X.terms hs ha).sPsi * x) f
  weight : ∀ x, i X h x = e X h x
  difference : ∀ f, A.zeroS f - A.zeroR f = (c : ℂ) *
    ∑ x : (X.terms hs ha).S, (i X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) *
      (X.op hs x f - X.endo hs ((X.terms hs ha).sPsi * x) f)
  intertwining : (∀ x, X.op hs x = X.endo hs (ψ.s * x)) → A.zeroR = A.zeroS

end FibreComparison

open FibreComparison

def FibreComparisonStatement : Prop := Single ∧
  (SigmaApplicationStatement.{u,v} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0}) (h : SigmaStatement)
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    {D : HeckeData F H} {σ : Symmetries F H} {p : FinitePlace F}
    (X : ComponentForms ψ D σ p) (A : Distributions (D.symmetric σ)) (c : ℝ) (T : Fibres X),
    Grouped X hs ha h A c T → Descends X hs T → Compared X hs ha h A c)

end Langlands.Stabilization.StandardModel
