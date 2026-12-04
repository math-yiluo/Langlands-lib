import Langlands.Algebra.MatrixAlgEquivInnerProof
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Representation.Hecke.Intertwiner
import Langlands.Representation.Unitary.CornerFormGluing

/-! # Transport of spherical coefficients and integral levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula

universe uG uV uW

section Coefficients

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem normalizedRankOne_coefficient_eq (e : ρ.Equiv ρ')
    (ψ : Module.Dual ℂ V) (w : V) (ψ' : Module.Dual ℂ W) (w' : W)
    (hw : ψ w = 1) (hw' : ψ' w' = 1)
    (hP : ∀ v, e (ψ v • w) = ψ' (e v) • w') (g : G) :
    ψ (ρ g w) = ψ' (ρ' g w') := by
  let a := ψ' (e w)
  have hew : e w = a • w' := by simpa only [hw, one_smul] using hP w
  have ha : a ≠ 0 := by
    intro h
    have hew₀ : e w = 0 := by rw [hew, h, zero_smul]
    have hw₀ : w = 0 := e.toLinearEquiv.injective (hew₀.trans e.toLinearEquiv.map_zero.symm)
    rw [hw₀, map_zero] at hw
    exact zero_ne_one hw
  have hψ (v : V) : ψ' (e v) = ψ v * a := by
    have h := congrArg ψ' (hP v)
    simpa only [map_smul, hw', smul_eq_mul, mul_one, a] using h.symm
  apply mul_right_cancel₀ ha
  calc ψ (ρ g w) * a = ψ' (e (ρ g w)) := (hψ (ρ g w)).symm
    _ = ψ' (ρ' g (e w)) := congrArg ψ'
      (Representation.IntertwiningMap.isIntertwining ρ ρ' e.toIntertwiningMap g w)
    _ = ψ' (ρ' g w') * a := by rw [hew, map_smul, map_smul, smul_eq_mul, mul_comm]

/-- Equivalent smooth models have the same normalized coefficient when their rank-one
operators are the averages over the same compact open level. -/
def SphericalCoefficientTransportStatement (haar : Measure G) [haar.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : Prop :=
  ∀ (hρ : IsSmooth ρ) (hρ' : IsSmooth ρ') (_e : ρ.Equiv ρ')
    (ψ : Module.Dual ℂ V) (w : V) (ψ' : Module.Dual ℂ W) (w' : W),
    ψ w = 1 → ψ' w' = 1 →
    ψ.smulRight w = Hecke.heckeAction haar ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator haar K hK) →
    ψ'.smulRight w' = Hecke.heckeAction haar ρ' hρ' (Hecke.HeckeAlgebra.normalizedIndicator haar K hK) →
    ∀ g, ψ (ρ g w) = ψ' (ρ' g w')

variable (haar : Measure G) [haar.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- Integrating the intertwining identity for the common normalized indicator gives the
intertwining identity of the two rank-one operators. -/
theorem sphericalCoefficientTransport : SphericalCoefficientTransportStatement (ρ := ρ)
    (ρ' := ρ') haar K hK := by
  intro hρ hρ' e ψ w ψ' w' hw hw' hP hP' g
  apply normalizedRankOne_coefficient_eq e ψ w ψ' w' hw hw' _ g
  intro v
  have h := Hecke.integratedAction_intertwiner haar hρ hρ' e.toIntertwiningMap
    (Hecke.HeckeAlgebra.toTestFunction haar (Hecke.HeckeAlgebra.normalizedIndicator haar K hK)) v
  change e (Hecke.heckeAction haar ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator haar K hK) v) =
    Hecke.heckeAction haar ρ' hρ' (Hecke.HeckeAlgebra.normalizedIndicator haar K hK) (e v) at h
  rw [← hP, ← hP', LinearMap.smulRight_apply, LinearMap.smulRight_apply] at h
  exact h

end Coefficients

/-- Conjugating an open subgroup preserves the dimension of its fixed space. -/
theorem finrank_fixedVectors_conj_eq {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : OpenSubgroup G) (a : G) :
    Module.finrank ℂ (fixedVectors ρ (CornerFormGluing.conjOpenSubgroup a K).toSubgroup) =
      Module.finrank ℂ (fixedVectors ρ K.toSubgroup) := by
  let K' := CornerFormGluing.conjOpenSubgroup a K
  have hK : CornerFormGluing.conjOpenSubgroup a⁻¹ K' = K := by
    ext x
    rw [CornerFormGluing.mem_conjOpenSubgroup, inv_inv]
    change a * x * a⁻¹ ∈ CornerFormGluing.conjOpenSubgroup a K ↔ _
    rw [CornerFormGluing.mem_conjOpenSubgroup, show a⁻¹ * (a * x * a⁻¹) * a = x by group]
  let e : fixedVectors ρ K.toSubgroup ≃ₗ[ℂ] fixedVectors ρ K'.toSubgroup :=
    { toFun := fun v => ⟨ρ a (v : V), CornerFormGluing.mem_fixedVectors_conj ρ v.property a⟩
      invFun := fun v => ⟨ρ a⁻¹ (v : V), hK ▸
        CornerFormGluing.mem_fixedVectors_conj ρ v.property a⁻¹⟩
      left_inv := fun v => Subtype.ext (by
        change ρ a⁻¹ (ρ a (v : V)) = (v : V)
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
      right_inv := fun v => Subtype.ext (by
        change ρ a (ρ a⁻¹ (v : V)) = (v : V)
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
      map_add' := fun v w => Subtype.ext (map_add (ρ a) (v : V) (w : V))
      map_smul' := fun c v => Subtype.ext (map_smul (ρ a) c (v : V)) }
  exact e.finrank_eq.symm

section SplitCharts

open Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.FiniteAlgebraUnits.PlaceChart

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  (p : FinitePlace F) (r : ℕ)

local notation "K" => FiniteCompletion F p
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)
local notation "Gₚ" => PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (Sum.inr p)

/-- The levels attached to two split charts are conjugate by a point of the local unit group. -/
theorem exists_conj_integralOpenSubgroup (s t : (K ⊗[F] A) ≃ₐ[K] M) :
    ∃ a : Gₚ, integralOpenSubgroup A p r t =
      CornerFormGluing.conjOpenSubgroup a⁻¹ (integralOpenSubgroup A p r s) := by
  obtain ⟨m, hm⟩ := Langlands.MatrixAlgebra.exists_unit_conj_of_charts s t
  let a : Gₚ := (matrixChart A p r s).symm m
  have ha : matrixChart A p r s a = m := (matrixChart A p r s).apply_symm_apply m
  have ht (g : Gₚ) : matrixChart A p r t g = m * matrixChart A p r s g * m⁻¹ := by
    apply Units.ext
    exact hm ((FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
      (placeCompletion F (.inr p)) g).val)
  refine ⟨a, ?_⟩
  ext g
  rw [CornerFormGluing.mem_conjOpenSubgroup, inv_inv]
  change matrixChart A p r t g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
    (p.adicCompletionIntegers F).toSubring ↔
      matrixChart A p r s (a * g * a⁻¹) ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
        (p.adicCompletionIntegers F).toSubring
  rw [ht, map_mul, map_mul, map_inv, ha]

end SplitCharts

end Langlands.TraceFormula
