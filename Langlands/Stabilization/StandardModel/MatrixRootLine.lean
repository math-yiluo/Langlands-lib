import Langlands.Stabilization.StandardModel.MatrixTangentLie
import Langlands.Stabilization.StandardModel.MatrixSchemeStatement
import Langlands.Stabilization.StandardModel.MatrixRootSchemeStatement
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.GroupScheme.Torus.WeightDecomposition

/-! # Multiplicity one for charted matrix root spaces -/
noncomputable section
namespace Langlands.Stabilization.StandardModel.MatrixRootLine

open Endoscopy.Parameter Coefficient MatrixTangentLie TangentExp

variable {n : ℕ} {H T : Subgroup (ComplexGL n)}

def weight (ha : Algebraic H) (c : TorusChart T) (α : Fin c.rank → ℤ) :
    Submodule ℂ (Mat n) where
  carrier := {X | Tangent H X ∧
    ∀ z, (c.coord z).val.val * X = torusCharacter α z • (X * (c.coord z).val.val)}
  zero_mem' := ⟨(space ha).zero_mem,by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨(space ha).add_mem hx hy,fun z => by
      rw [Matrix.mul_add,ex,ey,Matrix.add_mul,smul_add]⟩
  smul_mem' := by
    rintro a X ⟨hx,ex⟩
    exact ⟨(space ha).smul_mem a hx,fun z => by
      rw [Matrix.mul_smul,ex,Matrix.smul_mul,smul_comm]⟩

theorem mem (ha : Algebraic H) (c : TorusChart T) (α : Fin c.rank → ℤ) (X : Mat n) :
    X ∈ weight ha c α ↔ Tangent H X ∧
      ∀ z, (c.coord z).val.val * X = torusCharacter α z • (X * (c.coord z).val.val) := Iff.rfl

theorem root_iff (ha : Algebraic H) (c : TorusChart T) (α : Fin c.rank → ℤ) :
    IsRoot H c α ↔ α ≠ 0 ∧ weight ha c α ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  exact ⟨fun ⟨h,X,hx,ht,he⟩ => ⟨h,X,⟨ht,he⟩,hx⟩,fun ⟨h,X,⟨ht,he⟩,hx⟩ => ⟨h,X,hx,ht,he⟩⟩

open Langlands.GroupScheme

private theorem weight_map {V : Type} [AddCommGroup V] [Module ℂ V]
    (ha : Algebraic H) (c : TorusChart T) (α : Fin c.rank → ℤ)
    (L : V →ₗ[ℂ] Mat n) (hR : Set.range L = {Y | Tangent H Y}) (W : Submodule ℂ V)
    (hW : ∀ Y, Y ∈ W ↔ ∀ z,
      (c.coord z).val.val * L Y = torusCharacter α z • (L Y * (c.coord z).val.val)) :
    W.map L = weight ha c α := by
  ext Y
  rw [mem,Submodule.mem_map]
  constructor
  · rintro ⟨U,hU,rfl⟩
    exact ⟨show L U ∈ {Y | Tangent H Y} by rw [← hR]; exact ⟨U,rfl⟩,(hW U).mp hU⟩
  · rintro ⟨ht,hy⟩
    obtain ⟨U,rfl⟩ := (show Y ∈ Set.range L by rw [hR]; exact ht)
    exact ⟨U,(hW U).mpr hy,rfl⟩

private theorem of_internal {V I J : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq J]
    (L : V →ₗ[ℂ] Mat n) (hL : Function.Injective L) (W : J → Submodule ℂ V)
    (hW : DirectSum.IsInternal W) (f : I → J) (hf : Function.Bijective f) :
    iSupIndep (fun a => (W (f a)).map L) ∧
      (⨆ a, (W (f a)).map L) = LinearMap.range L := by
  refine ⟨L.iSupIndep_map hL (hW.submodule_iSupIndep.comp hf.1),?_⟩
  rw [← Submodule.map_iSup,hf.2.iSup_comp,hW.submodule_iSup_eq_top,Submodule.map_top]

set_option backward.isDefEq.respectTransparency false in
theorem decomposition (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive H) (hh : neutral H = H) (c : TorusChart T) (hl : T ≤ H) :
    iSupIndep (weight hr.1 c) ∧ iSup (weight hr.1 c) = space hr.1 := by
  classical
  obtain ⟨G,ρ,hG,hρ,hH,hs⟩ := hm H hr hh
  obtain ⟨S,i,hS,hi,_,_,e,X,he,hX⟩ := hs T c hl
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨_,L,hL,hR,hW⟩ := hw H T c G ρ hG hρ hH S i hS hi e X he hX
  have hd := isInternal_weightSpace_of_isSplitTorus ℂ G S hS i
  have h : weight hr.1 c = fun a => (weightSpace i (X a)).map L :=
    funext fun a => (weight_map hr.1 c a L hR _ (hW a)).symm
  rw [h]
  have hd' := of_internal L hL (fun a => weightSpace i a) hd X X.bijective
  exact ⟨hd'.1,hd'.2.trans (SetLike.coe_injective hR)⟩

set_option backward.isDefEq.respectTransparency false in
theorem line (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive H) (hh : neutral H = H) (c : TorusChart T) (hl : T ≤ H)
    (hmax : ∀ U, T ≤ U → U ≤ H → Nonempty (TorusChart U) → U = T)
    {α : Fin c.rank → ℤ} (ha : IsRoot H c α) :
    IsRoot H c (-α) ∧ Module.finrank ℂ (weight hr.1 c α) = 1 := by
  obtain ⟨G,ρ,hG,hρ,hH,hs⟩ := hm H hr hh
  obtain ⟨S,i,hS,hi,hT,_,e,X,he,hX⟩ := hs T c hl
  have := hG.isAffineHom
  obtain ⟨hroot,L,hL,hR,hW⟩ := hw H T c G ρ hG hρ hH S i hS hi e X he hX
  have hx := (hroot α).mp ha
  constructor
  · obtain ⟨J,_,P,hP,_⟩ := rootDatumExistence ℂ G hG S hS i (hT hmax)
    rw [hroot,map_neg,← hP.2.1]
    rw [← hP.2.1] at hx
    exact P.neg_mem_range_root_iff.mpr hx
  · obtain ⟨f⟩ := splitRootLieLine ℂ G hG S hS i (hT hmax) (X α) hx
    have h := weight_map hr.1 c α L hR _ (hW α)
    rw [← h,← (Submodule.equivMapOfInjective L hL _).finrank_eq,← f.finrank_eq,Module.finrank_self]

end Langlands.Stabilization.StandardModel.MatrixRootLine
