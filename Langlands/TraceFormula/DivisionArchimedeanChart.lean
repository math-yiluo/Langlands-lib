import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology
import Langlands.Global.AdelicGroupPointTopology
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement

/-!
# The archimedean points of the units of a split algebra and `GL_n(E_∞)`

Let `E` be a number field, `A` a finite-dimensional `E`-algebra and
`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)` a matrix chart of `A` over the archimedean adele ring
`E_∞ = InfiniteAdeleRing E`. The chart induces an isomorphism of topological groups
`divisionInfiniteChart` from the archimedean points `G'(E_∞)` of the unit group scheme
`G' = Aˣ` to `GL_n(E_∞)`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] (n : ℕ)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The isomorphism of topological groups from the archimedean points `G'(E_∞)` of the unit
group scheme of `A` to `GL_n(E_∞)` induced by a matrix chart
`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`. -/
def divisionInfiniteChart
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E)) :
    InfiniteAdelicGroupPoints E Gₐ ≃ₜ* InfiniteAdelicGL E n := by
  letI : TopologicalSpace (InfiniteAdeleRing E ⊗[E] A) := moduleTopology (InfiniteAdeleRing E) _
  letI : IsModuleTopology (InfiniteAdeleRing E) (InfiniteAdeleRing E ⊗[E] A) := ⟨rfl⟩
  let : IsModuleTopology (InfiniteAdeleRing E) (Matrix (Fin n) (Fin n) (InfiniteAdeleRing E)) :=
    inferInstanceAs (IsModuleTopology (InfiniteAdeleRing E)
      (Fin n → Fin n → InfiniteAdeleRing E))
  let : ContinuousAdd (InfiniteAdeleRing E ⊗[E] A) :=
    IsModuleTopology.toContinuousAdd (InfiniteAdeleRing E) _
  let f : (InfiniteAdeleRing E ⊗[E] A)ˣ ≃ₜ* (Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))ˣ :=
    { toMulEquiv := Units.mapEquiv sInf.toRingEquiv.toMulEquiv
      continuous_toFun :=
        (IsModuleTopology.continuous_of_linearMap sInf.toLinearMap).units_map _
      continuous_invFun :=
        (IsModuleTopology.continuous_of_linearMap sInf.symm.toLinearMap).units_map _ }
  exact (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := InfiniteAdeleRing E)
    (Module.finBasis E A)).trans f

omit [NumberField E] in
/-- The chart `divisionInfiniteChart` is the matrix chart `sInf` applied to the units of
`E_∞ ⊗[E] A`. -/
theorem divisionInfiniteChart_apply
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (x : InfiniteAdelicGroupPoints E Gₐ) :
    divisionInfiniteChart E A n sInf x =
      Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x) :=
  rfl

end Langlands.TraceFormula
