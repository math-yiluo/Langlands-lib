import Langlands.Stabilization.StandardModel.ParameterImage

/-! # Component classes of a parameter representative -/

namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy.Generic Endoscopy.Parameter

universe u v t

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P)

private theorem fixed_le_centralizer : fixedG L.untwisted ≤ ψ.centralizer := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact congrArg Prod.fst (hz.2 _ (ψ.overWeil x))

theorem distinguished_central : ψ.distinguished ∈ Subgroup.center ψ.centralizer := by
  rw [Subgroup.mem_center_iff]
  intro x
  exact Subtype.ext (x.property.2 _ ⟨(1, -1), rfl⟩).symm

theorem s_sq : ψ.s ^ 2 = 1 := by
  have h : ψ.distinguished * ψ.distinguished = 1 := by
    apply Subtype.ext
    change ψ.matrix (1, -1) * ψ.matrix (1, -1) = 1
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, neg_mul, mul_neg, one_mul, neg_neg]
    exact ψ.matrix.map_one
  rw [s, sq, ← map_mul, h, map_one]

theorem s_eq_one (h : ψ.Generic) : ψ.s = 1 := by
  have h1 : ψ.distinguished = 1 := Subtype.ext (h (-1))
  rw [s, h1, map_one]

theorem mem_twisted_iff (θ y : ComplexGL L.n) (hy : y ∈ ψ.twisted θ)
    (x : ComplexGL L.n) : x ∈ ψ.twisted θ ↔ x * y⁻¹ ∈ ψ.centralizer := by
  let C := Subgroup.centralizer (Set.range ψ.matrix)
  constructor
  · intro hx
    refine ⟨?_, C.mul_mem hx.2 (C.inv_mem hy.2)⟩
    simpa [mul_assoc] using L.dual.mul_mem hx.1 (L.dual.inv_mem hy.1)
  · intro hx
    constructor
    · simpa [mul_assoc] using L.dual.mul_mem hx.1 hy.1
    · simpa [mul_assoc] using C.mul_mem hx.2 hy.2

theorem presentation {X : Type t} [CommGroup X] (d : ψ.centralizer →* X)
    (hd : Function.Surjective d) (hk : d.ker = Subgroup.connectedComponentOfOne ψ.centralizer) :
    ∃ e : ψ.Components ≃* X ⧸ ψ.scalars.map d, ∀ x, e (ψ.proj x) = QuotientGroup.mk' _ (d x) := by
  let f := (QuotientGroup.mk' (ψ.scalars.map d)).comp d
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp hd
  have hker : ψ.componentKernel = f.ker := by
    unfold f
    rw [componentKernel, ← MonoidHom.comap_ker,
      QuotientGroup.ker_mk', Subgroup.comap_map_eq, hk, sup_comm]
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf), fun x => ?_⟩
  rfl

end ParameterImage

theorem parameterImage : ParameterImageStatement.{u,v,t} :=
  fun ψ => ⟨ψ.fixed_le_centralizer, ψ.distinguished_central, ψ.s_sq, ψ.s_eq_one, ψ.mem_twisted_iff,
    fun d => ψ.presentation d⟩

end Langlands.Stabilization.StandardModel
