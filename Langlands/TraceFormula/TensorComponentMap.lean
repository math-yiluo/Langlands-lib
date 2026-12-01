import Langlands.Group.GL.Basic
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.FiniteAdelicGL.LocalFactor

/-! # The component maps of the completed tensor algebra on matrix groups

For a finite place `v` of a number field `F`, a finite extension `E/F` and a place `w` of `E`
above `v`, the `w`-component of the canonical comparison `finiteTensorMap v` of `F_v ⊗_F E` with
the product of the completions of `E` above `v` induces a homomorphism of general linear groups
`GL_n(F_v ⊗_F E) → GL_n(E_w)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe uF uE

/-- The matrix group map induced by the `w`-component of the completion tensor map. -/
def tensorComponentMap {F : Type uF} {E : Type uE} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v) :
    GeneralLinear n (v.adicCompletion F ⊗[F] E) →* FiniteLocalGL E n w.1 :=
  Matrix.GeneralLinearGroup.map
    ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
      (finiteTensorMap v).toRingHom)

end Langlands.TraceFormula
