import Langlands.Stabilization.StandardModel.AdjointSign
import Langlands.Stabilization.StandardModel.CriticalComponents
import Langlands.Stabilization.StandardModel.FinitePlaceProduct
import Langlands.Endoscopy.Tempered.ComponentSum

/-! # Component distributions on the symmetric adelic Hecke module -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Coefficient Global Global.HeckeData ParameterImage

universe u v i

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- The two structural properties of the component group needed for summation. -/
structure ParameterImage.FiniteAbelian (ψ : ParameterImage L P) : Prop where
  finite : Finite ψ.Components
  comm : ∀ x y : ψ.Components, x * y = y * x

/-- The parameter and adjoint data and the four factors at a distinguished
finite place. The two endoscopic factors are indexed before shifting by `sψ`. -/
structure ComponentForms (ψ : ParameterImage L P) (D : HeckeData F G)
    (σ : Symmetries F G) (p : FinitePlace F) where
  components : ψ.FiniteAbelian
  barred : Barred ψ.centralizer (fixedG L.untwisted)
  adjoint : ψ.AdjointBasis
  roots : RootNumbers adjoint F
  split : D.Splits σ (.inr p)
  opHere : ψ.Components → D.localTests σ (.inr p) →ₗ[ℂ] ℂ
  opAway : ψ.Components → D.awayTests σ (.inr p) →ₗ[ℂ] ℂ
  endoHere : ψ.Components → D.localTests σ (.inr p) →ₗ[ℂ] ℂ
  endoAway : ψ.Components → D.awayTests σ (.inr p) →ₗ[ℂ] ℂ

namespace ComponentForms

variable {ψ : ParameterImage L P} {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
    (X : ComponentForms ψ D σ p) (hs : FinitePlaceProductStatement)
    (ha : AdjointSignStatement.{u,v,0})

/-- The global operator form on the entire symmetric module. -/
def op (x : ψ.Components) : D.symmetric σ →ₗ[ℂ] ℂ :=
  (hs D σ p X.split |>.2 (X.opHere x) (X.opAway x)).exists.choose

/-- The global endoscopic form on the entire symmetric module. -/
def endo (x : ψ.Components) : D.symmetric σ →ₗ[ℂ] ℂ :=
  (hs D σ p X.split |>.2 (X.endoHere x) (X.endoAway x)).exists.choose

/-- Geometric component terms with the sign specified by the adjoint action. -/
def terms : ComponentTerms := by
  letI : Finite ψ.Components := X.components.finite
  letI : Fintype ψ.Components := Fintype.ofFinite _
  exact {
    S := ψ.Components
    commGroup := { (inferInstance : Group ψ.Components) with mul_comm := X.components.comm }
    ell := (ψ.ellipticSet X.barred).toFinset
    sign := (ha X.roots).1.exists.choose
    sPsi := ψ.s
    H := ↥(D.symmetric σ)
    op := fun x => X.op hs x
    endo := fun x => X.endo hs x }

/-- The two separate products, retaining the same source test. -/
def Factorizes : Prop :=
  ∀ (x : ψ.Components) f g,
    (X.terms hs ha).op x (D.prodAt σ (.inr p) X.split f g) = X.opHere x f * X.opAway x g ∧
    (X.terms hs ha).endo x (D.prodAt σ (.inr p) X.split f g) = X.endoHere x f * X.endoAway x g

/-- The sign, ellipticity, product formulas, generic specialization and
implication of the local intertwining identities for a fixed component. -/
def Identities : Prop :=
  X.Factorizes hs ha ∧
  (∀ x : ψ.Components, x ∈ (X.terms hs ha).ell ↔ x ∈ ψ.ellipticSet X.barred) ∧
  (∀ g, (((X.terms hs ha).sign (ψ.proj g) : ℤ) : ℂ) = X.roots.value g) ∧
  (ψ.Generic → (X.terms hs ha).Generic) ∧
  ∀ x : ψ.Components, X.opHere x = X.endoHere (ψ.s * x) →
    X.opAway x = X.endoAway (ψ.s * x) → X.op hs x = X.endo hs (ψ.s * x)

end ComponentForms

/-- Assemble the geometric terms and their product formulas, and supply the
finite abelian input from any determinant presentation. -/
def ComponentFormsStatement : Prop :=
  ParameterImageStatement.{u,v,i} → ComponentSignsStatement.{u,v,i} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P),
    (∀ {I : Type i} [Fintype I] {B : Signs I}, Determinants B ψ → ψ.FiniteAbelian) ∧
    ∀ {F : Type} [Field F] [NumberField F]
      {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
      (X : ComponentForms ψ D σ p), X.Identities hs ha

end Langlands.Stabilization.StandardModel
