import Langlands.Stabilization.Spectral.Theorem.SpectralStabilization

/-! # Closing the global induction in MW X.8.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme AdelicTwist.Stability Descent

universe v w v' w' u r t z

/-- The data whose spectral and geometric identities are proved together,
before the trace formula and induction hypotheses are imposed. -/
structure Situation (F : Type) [Field F] [NumberField F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  [localFinite : LocallyOfFiniteType G.X.hom]
  [affineHom : IsAffineHom G.X.hom]
  D : AdelicTwist F G
  K : AdelicLevels F G
  ram : Finset (FinitePlace F)
  I : Type w
  S : AdelicSpectrum.{v,w} D K ram I
  N : AdelicSpectralNorms D
  P : AdelicDiscreteModel D
  d : I → ℂ
  E : AdelicEndoscopicFamily.{v,w,v',w',u} S
  geometry : ∀ V, ram ⊆ V → GeometricSide.{r} D K V

attribute [instance] Situation.affine Situation.localFinite Situation.affineHom

namespace Situation

variable {F : Type} [Field F] [NumberField F] (C : Situation.{v,w,v',w',u,r} F)

/-- Inputs of the induction step, including the local comparisons, the proper
spectral induction, the geometric regrouping and independence on isolating tests. -/
def Inputs : Prop :=
  C.P.Realizes C.K C.S C.N C.d ∧ C.E.Inputs C.N ∧ C.E.Exhausts false ∧
  (∀ V hr, (C.geometry V hr).Independent) ∧
  ∃ X : Formula.{v,w,v',w',u,r} C.E C.d, X.geometry = C.geometry ∧ X.Induction ∧
    Formula.Separation.{v,w,v',w',u,r,t,z} X C.N

/-- The spectral identities and the geometric identity on *all* stable
semisimple classes, with individual coefficient recovery on the remaining locus. -/
def GlobalIdentities : Prop :=
  C.S.trace C.d = C.E.distribution ∧ C.E.SpectralIdentity C.d ∧ C.E.TraceIdentity C.P ∧
  ∀ V hr, let B := C.geometry V hr
    (∀ O ∈ B.exceptional, B.rows.a O = B.rows.b O) ∧
    ∀ O, B.C.AE B.j O = (B.C.input B.j).invariant O

/-- The particular occurrence of the triplet at level `V`. -/
def occurrence (V : Finset (FinitePlace F)) (hr : C.ram ⊆ V) :
    Σ S : GeometricCoefficients.System.{r} F (places V), S.I :=
  ⟨(C.geometry V hr).C, (C.geometry V hr).j⟩

/-- The family contains a realization of every occurrence in the geometric system. -/
def Covers (family : Set (Situation.{v,w,v',w',u,r} F)) (V : Finset (FinitePlace F))
    (S : GeometricCoefficients.System.{r} F (places V)) : Prop :=
  ∀ j : S.I, ∃ C ∈ family, ∃ hr : C.ram ⊆ V, C.occurrence V hr = ⟨S, j⟩

end Situation

/-- X.8.5(1) and simultaneous induction on the dimensions of the twisted spaces. -/
def ClosingStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ C : Situation.{v,w,v',w',u,r} F, Situation.Inputs.{v,w,v',w',u,r,t,z} C →
      C.GlobalIdentities) ∧
    ∀ family : Set (Situation.{v,w,v',w',u,r} F),
      (∀ C ∈ family, (∀ B ∈ family, B.D.dim < C.D.dim → B.GlobalIdentities) →
        Situation.Inputs.{v,w,v',w',u,r,t,z} C) →
      (∀ C ∈ family, C.GlobalIdentities) ∧
      ∀ (V : Finset (FinitePlace F)) (S : GeometricCoefficients.System.{r} F (places V)),
        Situation.Covers family V S → S.VI54Statement ∧
          ∀ P : S.Parameters, P.ExceptionalVI54Statement

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.ClosingStatement
#check Langlands.Stabilization.Spectral.Theorem.Situation.Inputs
#check Langlands.Stabilization.Spectral.Theorem.Situation.GlobalIdentities
#check Langlands.Stabilization.Spectral.Theorem.Situation.Covers
