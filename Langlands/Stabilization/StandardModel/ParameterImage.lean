import Langlands.Stabilization.Coefficient.Geometry
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Centralizers of a global parameter representative -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u v t

/-- The image data of a representative `ℒψ × SL₂ → ᴸG` over the Weil projection.
`P` is the source before the Arthur factor. -/
structure ParameterImage {W : Type u} [Group W] (L : MatrixLGroup W)
    (P : Type v) [Group P] where
  projection : P →* W
  matrix : P × SL₂ →* ComplexGL L.n
  overWeil : ∀ x, (matrix x, projection x.1) ∈ L.group

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P)

/-- The centralizer `Sψ` in the dual group. -/
def centralizer : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ Subgroup.centralizer (Set.range ψ.matrix)

/-- The fixed centre viewed in `Sψ`. -/
def scalars : Subgroup ψ.centralizer :=
  (fixedG L.untwisted).subgroupOf ψ.centralizer

/-- The kernel of the projection to `𝒮ψ` in Arthur §1.4. -/
def componentKernel : Subgroup ψ.centralizer :=
  Subgroup.connectedComponentOfOne ψ.centralizer ⊔ ψ.scalars

private theorem scalar_commutes {z : ComplexGL L.n} (hz : z ∈ fixedG L.untwisted)
    {x : ComplexGL L.n × W} (hx : x ∈ L.group) : x.1 * z = z * x.1 := by
  exact congrArg Prod.fst (hz.2 x hx)

instance componentKernel_normal : ψ.componentKernel.Normal := by
  have h : (Subgroup.connectedComponentOfOne ψ.centralizer).Normal := by
    constructor
    intro x hx g
    have hc : Continuous (fun y : ψ.centralizer => g * y * g⁻¹) := by fun_prop
    have hm := hc.mapsTo_connectedComponent 1 hx
    change g * x * g⁻¹ ∈ connectedComponent (1 : ψ.centralizer)
    simpa using hm
  have hs : ψ.scalars.Normal := by
    apply Subgroup.normal_of_le_center
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro x
    exact Subtype.ext (scalar_commutes (L := L) hz (x := (x.val, 1)) x.property.1)
  unfold componentKernel
  infer_instance

/-- The component group after removing the fixed dual centre. -/
abbrev Components := ψ.centralizer ⧸ ψ.componentKernel

/-- The quotient projection. -/
def proj : ψ.centralizer →* ψ.Components := QuotientGroup.mk' _

/-- The central element of `Sψ` given by the negative identity in the Arthur factor. -/
def distinguished : ψ.centralizer := by
  refine ⟨ψ.matrix (1, -1), ?_, ?_⟩
  · change (ψ.matrix (1, -1), (1 : W)) ∈ L.group
    simpa using ψ.overWeil (1, -1)
  · rintro _ ⟨x, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp [mul_neg, neg_mul]

/-- The image `sψ` in the component group. -/
def s : ψ.Components := ψ.proj ψ.distinguished

/-- Triviality on the Arthur factor. -/
def Generic : Prop := ∀ a : SL₂, ψ.matrix (1, a) = 1

/-- Twisted centralizer in the dual coset for the specified twist. -/
def twisted (θ : ComplexGL L.n) : Set (ComplexGL L.n) :=
  {x | x * θ⁻¹ ∈ L.dual ∧ x ∈ Subgroup.centralizer (Set.range ψ.matrix)}

end ParameterImage

/-- Centralizer identities in Arthur §1.4, p. 32, with transport to a
presentation of the component group before removing the fixed centre. -/
def ParameterImageStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P),
    (fixedG L.untwisted ≤ ψ.centralizer) ∧
    (ψ.distinguished ∈ Subgroup.center ψ.centralizer) ∧
    (ψ.s ^ 2 = 1) ∧ (ψ.Generic → ψ.s = 1) ∧
    (∀ θ y : ComplexGL L.n, y ∈ ψ.twisted θ →
      ∀ x, x ∈ ψ.twisted θ ↔ x * y⁻¹ ∈ ψ.centralizer) ∧
    (∀ {X : Type t} [CommGroup X] (d : ψ.centralizer →* X),
      Function.Surjective d → d.ker = Subgroup.connectedComponentOfOne ψ.centralizer →
      ∃ e : ψ.Components ≃* X ⧸ ψ.scalars.map d,
        ∀ x, e (ψ.proj x) = QuotientGroup.mk' _ (d x))

end Langlands.Stabilization.StandardModel
