import Langlands.Stabilization.StandardModel.LevelComparison
import Langlands.Stabilization.StandardModel.DatumClass
import Langlands.Stabilization.StandardModel.LocalSignRestriction
import Langlands.Stabilization.StandardModel.SpectralSign

/-! # Sign comparisons on the two fibres of a component -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
open Global Global.HeckeData ParameterImage Coefficient FibreComparison
open DatumSign LocalSign
universe u v r i j
namespace FibreSigns

variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})

/-- A lift of a regular Weyl representative, with the relative root expansion
and the determinant extension on weight zero. -/
def Levi (x : ψ.Components) (w : (T.weyl x).W) (r₀ ε : ℂ) : Prop :=
  let D := T.weyl x
  ∃ s : ψ.centralizer, (X.barred.proj s).val = D.rep w ∧
    ∃ Φ : Finset (Fin D.base.chart.rank → ℤ),
    ∃ d : SpectralSign.Family X.roots s Φ (D.action w),
      r₀ = (∏ α ∈ SpectralSign.inversions Φ (D.action w),
        (-1 : ℂ) ^ SpectralSign.mult d α) * (rootSign D.base.positive (D.action w) : ℂ) ∧
      ε = SpectralSign.leviSign d

/-- A representative before translation and the datum represented by its
translate. The datum sign uses the same local prescription. -/
def Datum [TopologicalSpace W] (r₀ : ComplexGL X.barred.m) (ε : ℂ) : Prop :=
  ∃ t : ψ.centralizer, (X.barred.proj t).val = r₀ ∧
    ∃ D : StandardEndoscopicDatum L, Represents D ψ (ψ.distinguished * t) ∧
    ∃ (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)
      (A : (lift D ψ h).AdjointBasis) (R : RootNumbers A F)
      (U : Values.{0,r} F) (a b : Maps U P),
      Conjugate b a ∧ Uses U a X.roots ∧ Uses U b R ∧
      ε = (((ha R).1.exists.choose (lift D ψ h).s : ℤ) : ℂ)

def Regular : Prop :=
  SpectralSignStatement.{u,v,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0}),
    let I := (X.terms hs ha).S
    ∀ {N M : Type} [Fintype N] [Fintype M]
      (A : WeylRegrouping.Diagram (I := I) T.weyl N M) (d : N → ℕ) (r₀ : N → ℂ)
      (ε a : N → M → ℂ) (f : Z.D.symmetric σ),
      (∀ x w, d (A.horizontal ⟨x,w⟩).1 = ((T.weyl x).action w - 1).det.natAbs) →
      (∀ x w, ((T.weyl x).action w - 1).det ≠ 0 →
        let h := A.horizontal ⟨x,w⟩
        Levi (Z := Z) X T x w (r₀ h.1) (ε h.1 h.2) ∧ a h.1 h.2 = T.op x w f) →
      WeylRegrouping.Matches (I := I) T.weyl A 1 d r₀ ε a
        (fun x => (((X.terms hs ha).sign x : ℤ) : ℂ)) (fun x w => T.op x w f)

def Elliptic : Prop :=
  ParameterImageStatement.{u,v,0} → DatumClassStatement.{u,v} → DatumSignStatement.{u,v,0} →
  LocalSignRestrictionStatement.{u,v,u,0,r} → FixedSignStatement.{u,v,u,0} →
  TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} → AdjointSpectrumStatement.{u,v} →
  EigenCopiesStatement.{u,v} → EndoscopicSignStatement.{u,v,u,v,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0}),
    Algebraic L.dual → CenterSemisimple L →
    let I := (X.terms hs ha).S
    let z := (X.barred.proj ψ.distinguished).val
    ∀ {Y : Type i} (B : Y → EndoscopicRegrouping.Orbit.{j} I)
      (e : EndoscopicRegrouping.Classes T.reps B) (ε a : Y → ℂ) (f : Z.D.symmetric σ),
      (∀ y c, let t := e ⟨y,c⟩
        EndoscopicRegrouping.QuotientAt (B y) (cent X.barred.group (z * t.2.val)) ∧
        Datum.{u,v,r} (Z := Z) X ha t.2.val (ε y) ∧ a y = T.endo t.1 t.2.val f) →
      ∃ b : I → ComplexGL X.barred.m → ℂ,
        EndoscopicRegrouping.Matches X.barred.group T.reps B e z ψ.s
          (fun y c => ψ.s * (e ⟨y,c⟩).1) ε a (fun x => (((X.terms hs ha).sign x : ℤ) : ℂ)) b ∧
        ∀ x s, s ∈ T.reps x → b (ψ.s * x) (z * s) = T.endo x s f

end FibreSigns

def FibreSignsStatement : Prop := FibreSigns.Regular.{u,v} ∧ FibreSigns.Elliptic.{u,v,r,i,j}

end Langlands.Stabilization.StandardModel
