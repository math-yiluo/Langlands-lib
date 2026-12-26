import Langlands.Stabilization.Coefficient.DeterminantProof
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # The index from invariant characters to coinvariants -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Representation Endoscopy.Data Endoscopy.Parameter

variable {X : Type*} [AddCommGroup X]

/-- Factor the two indices through the image of `d`. This argument works
without a direct sum decomposition of the integral lattice. -/
private theorem image_index (d : X →+ X) (S : AddSubgroup X)
    (h : d.range ≤ S) (hd : Disjoint S d.ker) :
    (d.ker ⊔ d.range).index = (S.map d).relIndex S := by
  have hs : S ⊔ (d.ker ⊔ d.range) = S ⊔ d.ker := by
    rw [← sup_assoc, sup_eq_left.mpr (h.trans le_sup_left)]
  have hi : (d.ker ⊔ d.range) ⊓ S = d.range := by
    rw [sup_comm, sup_inf_assoc_of_le _ h, inf_comm, hd.eq_bot, sup_bot_eq]
  have hm : (S.map d).relIndex d.range = (S ⊔ d.ker).index := by
    simpa only [AddSubgroup.map_top, top_sup_eq, AddSubgroup.relIndex_top_right] using
      AddSubgroup.relIndex_map_map d S ⊤
  have hsub : S.map d ≤ d.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hsub h, hm,
    ← AddSubgroup.relIndex_mul_index (show d.ker ⊔ d.range ≤ S ⊔ (d.ker ⊔ d.range) from le_sup_right),
    AddSubgroup.relIndex_sup_right, hs, ← AddSubgroup.inf_relIndex_right, hi, mul_comm]

/-- The projection of fixed characters to coinvariants under the twist. -/
def invariantProjection (θ : X ≃ₗ[ℤ] X) :
    LinearMap.ker (θ.toLinearMap - 1) →+ Coinvariants (twistPowers θ) :=
  (Coinvariants.mk (twistPowers θ)).toAddMonoidHom.comp
    (LinearMap.ker (θ.toLinearMap - 1)).subtype.toAddMonoidHom

private theorem projection_index (θ : X ≃ₗ[ℤ] X) :
    (invariantProjection θ).range.index =
      ((θ.toLinearMap - 1).toAddMonoidHom.ker ⊔ (θ.toLinearMap - 1).toAddMonoidHom.range).index := by
  let f := (Coinvariants.mk (twistPowers θ)).toAddMonoidHom
  have hk : f.ker = (θ.toLinearMap - 1).toAddMonoidHom.range := by
    ext x
    exact (Coinvariants.mk_eq_zero _).trans (by rw [twistPowers_ker]; rfl)
  have hr : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr (Coinvariants.mk_surjective _)
  unfold invariantProjection
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map, hk, hr, AddSubgroup.index_top, mul_one]
  have hsub : (LinearMap.ker (θ.toLinearMap - 1)).subtype.toAddMonoidHom.range =
      (θ.toLinearMap - 1).toAddMonoidHom.ker := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hsub]

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The natural projection is injective and its index is the absolute
quotient determinant, including the torsion of the coinvariants. -/
theorem invariantProjection_index (θ : X ≃ₗ[ℤ] X)
    (hθ : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0) :
    Function.Injective (invariantProjection θ) ∧
    (quotientDet ℚ θ : ℝ) = ((invariantProjection θ).range.index : ℝ) := by
  let d := (θ.toLinearMap - 1).toAddMonoidHom
  let S := (movingLattice θ).toAddSubgroup
  have hd : Disjoint S d.ker := by
    exact disjoint_iff.mpr (show S ⊓ d.ker = ⊥ from
      congrArg Submodule.toAddSubgroup (movingLattice_disjoint_ker θ hθ).eq_bot)
  have hs : d.range ≤ S := by
    intro x hx
    exact (mem_movingLattice_iff θ x).mpr ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  constructor
  · intro x y h
    have hh := (Coinvariants.mk_eq_zero (twistPowers θ)).mp
      (show Coinvariants.mk (twistPowers θ) (x.val - y.val) = 0 by rw [map_sub]; exact sub_eq_zero.mpr h)
    rw [twistPowers_ker] at hh
    exact Subtype.ext (sub_eq_zero.mp (AddSubgroup.disjoint_def.mp hd (hs hh)
      (d.ker.sub_mem x.property y.property)))
  let m := (movingTwist θ).toLinearMap - 1
  have hm : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (AddSubgroup.disjoint_def.mp hd x.property (congrArg Subtype.val hx))
  have hi : (S.map d).addSubgroupOf S = m.toAddMonoidHom.range := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
  have hc : (LinearMap.det m).natAbs = m.toAddMonoidHom.range.index :=
    Submodule.natAbs_det_equiv m.range (LinearEquiv.ofInjective m hm)
  obtain ⟨_, hq, hr, _⟩ := quotientDeterminant θ hθ
  rw [hq, hr, projection_index, image_index d S hs hd, AddSubgroup.relIndex, hi, ← hc,
    movingDet, LinearMap.det_baseChange, Nat.cast_natAbs, Int.cast_abs]
  rfl

private theorem free_split (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    Module.Free ℤ (M ⧸ Submodule.torsion ℤ M) ∧
      Module.Finite ℤ (M ⧸ Submodule.torsion ℤ M) := ⟨inferInstance, inferInstance⟩

/-- In the matrix model this index computes the moving factor `j`. -/
theorem j_eq_projection_index {W : Type*} [Group W] [TopologicalSpace W]
    {F : Type} [Field F] [NumberField F] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (A : GlobalData F D) :
    Function.Injective (invariantProjection A.θ) ∧
    (j A : ℝ) = ((invariantProjection A.θ).range.index : ℝ) := by
  have h := @free_split (Coinvariants A.G.ρ) _ (Coinvariants.instFinite A.G.ρ)
  exact @invariantProjection_index A.G.splitLattice _ h.1 h.2 A.θ A.semisimple

end Langlands.Stabilization.TwistedElliptic
