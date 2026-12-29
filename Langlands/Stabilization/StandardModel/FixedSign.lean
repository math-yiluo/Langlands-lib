import Langlands.Stabilization.StandardModel.EigenCopies
import Langlands.Stabilization.StandardModel.AdjointSpectrum

/-! # The endoscopic sign from the fixed Lie algebra -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic ParameterImage EndoscopicSign TensorTypes EigenCopies
universe u v w f
namespace FixedSign

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (A : ψ.AdjointBasis)
  {W' : Type w} [Group W'] {L' : MatrixLGroup W'} {ψ' : ParameterImage L' P}
  (A' : ψ'.AdjointBasis)

/-- An identification on tangent spans intertwining the action of the common
parameter group. The ambient linear map need only be injective on that span. -/
structure Embedding (s : ψ.centralizer) where
  map : Mat L'.n →ₗ[ℂ] Mat L.n
  inj : Set.InjOn map (space A')
  image : (space A').map map = fixedSpace A s
  intertwines : ∀ p h X, X ∈ space A' →
    map (conj (ψ'.matrix (p,h)) X) = conj (ψ.matrix (p,h)) (map X)

variable {A A'} {F : Type f} [Field F] [NumberField F]

def Compatible (R : RootNumbers A F) (R' : RootNumbers A' F) : Prop :=
  ∀ k l, Equivalent (A'.factor k).mu (A.factor l).mu →
    ∀ v, R'.localValue v (A'.factor k).mu = R.localValue v (A.factor l).mu

end FixedSign

/-- The arithmetic compatibility is imposed on the individual local values,
without a matching of summand indices or multiplicity spaces. -/
def FixedSignStatement : Prop := TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} →
  AdjointSpectrumStatement.{u,v} → EigenCopiesStatement.{u,v} → EigenCopiesStatement.{w,v} →
  EndoscopicSignStatement.{u,v,w,v,f} →
  ∀ (ha : AdjointSignStatement.{u,v,f}) (ha' : AdjointSignStatement.{w,v,f})
    {F : Type f} [Field F] [NumberField F] {P : Type v} [Group P]
    {W : Type u} [Group W] {L : MatrixLGroup W} {ψ : ParameterImage L P}
    {A : ψ.AdjointBasis} (R : RootNumbers A F)
    {W' : Type w} [Group W'] {L' : MatrixLGroup W'} {ψ' : ParameterImage L' P}
    {A' : ψ'.AdjointBasis} (R' : RootNumbers A' F) (s : ψ.centralizer),
    Module.End.IsSemisimple (Matrix.toLin' s.val.val) → FixedSign.Embedding A A' s →
    FixedSign.Compatible R R' → Nonempty (Restriction R R' s) ∧
      (ha' R').1.exists.choose ψ'.s = (ha R).1.exists.choose (ψ.s * ψ.proj s)

end Langlands.Stabilization.StandardModel
