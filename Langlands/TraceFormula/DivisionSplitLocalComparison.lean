import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.TraceFormula.GeneralLinearLocalHeckeCommutative
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement

/-!
# The local points of the units of a split algebra and of `GL_n`

Let `E` be a number field, `A` a finite-dimensional `E`-algebra and `p` a finite place of `E`
with a matrix chart `s : E_p ⊗[E] A ≃ M_n(E_p)`. The chart induces an isomorphism of topological
groups `divisionSplitLocalEquiv` from the local points `G'(E_p)` of the unit group scheme
`G' = Aˣ` to the local points `GL_n(E_p)` of the group scheme `GL_n` over `E`. Under it the
preimage of `GL_n(O_p)` under the chart corresponds to `GL_n(O_p)`, so the Hecke algebra of
`G'(E_p)` relative to this subgroup is commutative and the space of its fixed vectors in an
irreducible admissible representation of `G'(E_p)` has dimension `0` or `1`. See the paired
Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.GroupScheme

namespace Langlands.TraceFormula

local instance divisionSplitComparisonIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance divisionSplitComparisonSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] (n : ℕ) (p : Langlands.Global.FinitePlace E)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The isomorphism of topological groups from the local points `G'(E_p)` of the unit group
scheme of `A` to the local points `GL_n(E_p)` of the group scheme `GL_n` induced by a matrix
chart `s : E_p ⊗[E] A ≃ M_n(E_p)`. -/
def divisionSplitLocalEquiv
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p)) :
    PlaceGroupPoints E Gₐ (.inr p) ≃ₜ* PlaceGroupPoints E GLₙ (.inr p) := by
  let : IsModuleTopology (FiniteCompletion E p) (Matrix (Fin n) (Fin n) (FiniteCompletion E p)) :=
    inferInstanceAs (IsModuleTopology (FiniteCompletion E p)
      (Fin n → Fin n → FiniteCompletion E p))
  exact (finiteAlgebraLocalChartContinuousEquiv E A p s).trans
    (localGLHomeomorph E n (.inr p)).symm

/-- In matrix coordinates `divisionSplitLocalEquiv` is the chart `s` applied to the units of
`E_p ⊗[E] A`. -/
theorem localGLEquiv_divisionSplitLocalEquiv
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))
    (x : PlaceGroupPoints E Gₐ (.inr p)) :
    localGLEquiv E n (.inr p) (divisionSplitLocalEquiv E A n p s x) =
      Units.mapEquiv s.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p x) := by
  change localGLHomeomorph E n (.inr p) ((localGLHomeomorph E n (.inr p)).symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- A point of `G'(E_p)` lies in the preimage of `GL_n(O_p)` under the chart `s` if and only if
its image under `divisionSplitLocalEquiv` lies in `GL_n(O_p)`. -/
theorem divisionSplitLocalEquiv_mem_glIntegralSubgroup_iff
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))
    (x : PlaceGroupPoints E Gₐ (.inr p)) :
    divisionSplitLocalEquiv E A n p s x ∈ glIntegralSubgroup E n p ↔
      x ∈ (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom := by
  change localGLEquiv E n (.inr p) (divisionSplitLocalEquiv E A n p s x) ∈
    Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (p.adicCompletionIntegers E).toSubring ↔ _
  rw [localGLEquiv_divisionSplitLocalEquiv]
  rfl

/-- The Hecke algebra of `G'(E_p)` relative to a compact open subgroup with underlying subgroup
the preimage of `GL_n(O_p)` under a matrix chart is commutative. -/
theorem corner_mul_comm_placeGroupPoints_split
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))
    (μp : Measure (PlaceGroupPoints E Gₐ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hU' : IsCompact (U' : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    (f g : Hecke.HeckeAlgebra.Corner μp U' hU') : f * g = g * f := by
  let e := divisionSplitLocalEquiv E A n p s
  have : (μp.map e).IsHaarMeasure := e.isHaarMeasure_map μp
  have hreg' : (μp.map e).Regular := Measure.Regular.map e.toHomeomorph
  have hKL : ∀ x : PlaceGroupPoints E Gₐ (.inr p),
      x ∈ U' ↔ e x ∈ glIntegralSubgroup E n p := by
    intro x
    change x ∈ U'.toSubgroup ↔ _
    rw [hUv, divisionSplitLocalEquiv_mem_glIntegralSubgroup_iff]
  let L : OpenSubgroup (PlaceGroupPoints E GLₙ (.inr p)) :=
    ⟨glIntegralSubgroup E n p, isOpen_glIntegralSubgroup E n p⟩
  have hL : IsCompact (L : Set (PlaceGroupPoints E GLₙ (.inr p))) := by
    have h : (L : Set (PlaceGroupPoints E GLₙ (.inr p))) = e '' (U' : Set _) := by
      ext y
      constructor
      · intro hy
        refine ⟨e.symm y, (hKL _).mpr ?_, e.apply_symm_apply y⟩
        rw [e.apply_symm_apply]
        exact hy
      · rintro ⟨x, hx, rfl⟩
        exact (hKL x).mp hx
    rw [h]
    exact hU'.image e.continuous
  exact Hecke.HeckeAlgebra.Corner.mul_comm_of_pullback e μp (μp.map e) U' hU' L hL
    ⟨e.continuous.measurable, rfl⟩ hKL
    (corner_mul_comm_placeGroupPoints_generalLinear E n p (μp.map e) hreg' L hL rfl) f g

/-- The space of vectors of an irreducible admissible representation of `G'(E_p)` fixed by the
preimage of `GL_n(O_p)` under a matrix chart has dimension `0` or `1`. -/
theorem finrank_fixedVectors_split_integral
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin n) (Fin n) (FiniteCompletion E p))
    (μp : Measure (PlaceGroupPoints E Gₐ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hU' : IsCompact (U' : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors ρ U'.toSubgroup) = 0 ∨
      Module.finrank ℂ (fixedVectors ρ U'.toSubgroup) = 1 :=
  Hecke.finrank_fixedVectors_eq_zero_or_one_of_corner_comm μp ρ hρ.1 U' hU'
    (corner_mul_comm_placeGroupPoints_split E A n p s μp hreg U' hU' hUv) hirr (hρ.2 U')

end Langlands.TraceFormula
