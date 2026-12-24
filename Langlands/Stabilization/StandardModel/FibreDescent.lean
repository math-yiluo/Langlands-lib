import Langlands.Stabilization.StandardModel.FixedTorus
import Langlands.Stabilization.StandardModel.FibreComparison
import Langlands.Stabilization.StandardModel.RankOne
import Langlands.Stabilization.StandardModel.TorusComparison
import Langlands.Stabilization.Global.HeckeMatching

/-! # Descent on the regular and elliptic fibres of a critical parameter -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Global Global.HeckeData Coefficient FibreComparison

universe u v

namespace FibreDescent

/-- At most one regular normalizer class in the fibre. -/
def AtMostOneRegular {n : ℕ} {G : Subgroup (ComplexGL n)} {S : Set (ComplexGL n)} (D : WeylFibre G S) : Prop :=
  ∀ i j, (D.action i - 1).det ≠ 0 → (D.action j - 1).det ≠ 0 → i = j

/-- Choose a fibre with at most one regular element, including the
exceptional rank-one case where the whole fibre has size two. -/
def Choice : Prop :=
  ∀ {n : ℕ} {S Z : Subgroup (ComplexGL n)} (B : Barred S Z), Finite B.Components →
    (Nonempty (TorusChart (neutral B.group)) ∨ Nonempty (RankOneBlock B.group)) →
    ∀ x : B.Components, ∃ D : WeylFibre B.group (B.component x), AtMostOneRegular D

variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}

/-- Passage to a common Levi. At each translate by the connected fixed
subgroup one can transfer a test, then take its constant term. The resulting
test on the Levi matches the original under a single transfer. -/
structure Levi (Z : HeckeStage F) (σ : Symmetries F Z.G) {n : ℕ}
    (T : Subgroup (ComplexGL n)) (s z : ComplexGL n)
    (b : ComplexGL n → Z.D.symmetric σ →ₗ[ℂ] ℂ) where
  target : HeckeStage F
  direct : HeckeMatching Z target
  form : target.D.space →ₗ[ℂ] ℂ
  stable : target.Stable form
  Y : fixedTorus T s → HeckeStage F
  transfer : ∀ v, HeckeMatching Z (Y v)
  lower : ∀ v, (Y v).D.space →ₗ[ℂ] ℂ
  constant : ∀ v, (Y v).D.space →ₗ[ℂ] target.D.space
  induction : ∀ v g, lower v g = form (constant v g)
  matching : ∀ (v : fixedTorus T s) (f : Z.D.symmetric σ),
    ∃ g, (transfer v).Matches ⟨f.val, f.property.1⟩ g ∧ b (z * (v.val * s)) f = lower v g
  compatible : ∀ v f g, (transfer v).Matches f g → direct.Matches f (constant v g)

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (x : ψ.Components)

/-- The product at one regular class suffices when the regular set is nonempty. -/
def Operator : Prop :=
  AtMostOneRegular (T.weyl x) ∧ ((∃ j, ((T.weyl x).action j - 1).det ≠ 0) →
    ∃ j, ((T.weyl x).action j - 1).det ≠ 0 ∧ ∃ A : Z.D.symmetric σ →ₗ[ℂ] ℂ,
      T.op x j = A ∧ ∀ f g, A (Z.D.prodAt σ (.inr p) X.split f g) = X.opHere x f * X.opAway x g)

/-- A based representative before translation and endoscopic values after
translation. The product is required only at the based representative. -/
structure Endoscopic where
  base : BasedTorus X.barred.group
  s : ComplexGL X.barred.m
  component : s ∈ X.barred.component (ψ.barredEquiv X.barred x)
  normalizes : s ∈ Subgroup.normalizer (base.T : Set _)
  finiteOrder : ∃ m : ℕ, 0 < m ∧ ∀ t ∈ base.T, s ^ m * t = t * s ^ m
  based : ∀ r ∈ T.reps x, ∃ g ∈ neutral X.barred.group, ∃ t ∈ base.T, g * r * g⁻¹ = t * s
  b : ComplexGL X.barred.m → Z.D.symmetric σ →ₗ[ℂ] ℂ
  iso : ∀ g ∈ neutral X.barred.group, ∀ y, b (g * y * g⁻¹) = b y
  translated : ∀ r ∈ T.reps x, T.endo x r = b ((X.barred.proj ψ.distinguished).val * r)
  levi : Levi Z σ base.T s (X.barred.proj ψ.distinguished).val b
  product : ∀ f g, b ((X.barred.proj ψ.distinguished).val * s)
    (Z.D.prodAt σ (.inr p) X.split f g) = X.endoHere (ψ.s * x) f * X.endoAway (ψ.s * x) g

/-- Pass to the two forms on the entire symmetric test space. -/
def Descent : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement),
    (∀ x, Operator (Z := Z) X T x) →
    (∀ x, (T.reps x).Nonempty → Nonempty (Endoscopic (Z := Z) X T x)) → Descends X hs T

end FibreDescent

/-- Descent in the critical ordinary fibres without identifying the two
component forms with each other. -/
def FibreDescentStatement : Prop :=
  (SigmaEnumerations → TorusComparisonStatement → RankOneStatement.{u,v} → FibreDescent.Choice) ∧
  (FixedTorusStatement → ParameterImageStatement.{u,v,0} → FibreDescent.Descent.{u,v})

end Langlands.Stabilization.StandardModel
