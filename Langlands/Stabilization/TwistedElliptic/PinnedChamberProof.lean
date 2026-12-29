import Langlands.Stabilization.TwistedElliptic.PinnedChamber
import Langlands.GroupScheme.Reductive.DominantMultiplePinning

/-! # The fixed sum of the pinned root vectors detects a chamber -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PinnedChamber

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem sum_fixed (e : p.Iso p) :
    Lie.targetMapLinear e.groupIso.hom (CommRingCat.of k) (∑ a, p.pinning.rootVector a) =
      ∑ a, p.pinning.rootVector a := by
  rw [map_sum]
  apply Finset.sum_equiv (e.indexEquiv.subtypeEquiv e.simple_iff)
  · simp
  · exact fun a _ => e.rootVector_eq a

private theorem simple_nonneg (psi : cocharacterLattice p.torus)
    (h : (∑ a, p.pinning.rootVector a) ∈ nonnegativeWeightSpan p.inclusion psi)
    (a : p.base.support) : 0 ≤ latticePairing p.torus (p.rootDatum.root a) psi := by
  classical
  have := p.isConnectedReductive.smooth
  by_contra ha
  let α := p.rootDatum.root a
  let M := ⨆ (χ : characterLattice p.torus) (_ : χ ≠ α), weightSpace p.inclusion χ
  have hle : nonnegativeWeightSpan p.inclusion psi ≤ M := by
    refine iSup₂_le fun χ hχ => le_iSup₂_of_le χ ?_ le_rfl
    intro e
    subst χ
    exact ha hχ
  have hrest : (∑ b ∈ Finset.univ.erase a, p.pinning.rootVector b) ∈ M := by
    refine Submodule.sum_mem M fun b hb => ?_
    have hba : p.rootDatum.root b ≠ α := fun e =>
      (Finset.mem_erase.mp hb).1 (Subtype.ext (p.rootDatum.root.injective e))
    have hbM : weightSpace p.inclusion (p.rootDatum.root b) ≤ M := by
      exact le_iSup₂_of_le (p.rootDatum.root b) hba le_rfl
    exact hbM (p.pinning.rootVector_mem b)
  have hm : p.pinning.rootVector a ∈ M := by
    have hs := hle h
    rw [← Finset.sum_erase_add _ p.pinning.rootVector (Finset.mem_univ a)] at hs
    exact (M.add_mem_iff_right hrest).mp hs
  have hd := weightSpace_disjoint_iSup p.isSplitTorus p.inclusion
    (p := fun χ => χ ≠ α) (χ := α) (not_not.mpr rfl)
  exact p.pinning.rootVector_ne_zero a
    (Submodule.disjoint_def.mp hd _ (p.pinning.rootVector_mem a) hm)

end PinnedChamber

/-- The fixed sum lies in the first Lie algebra. Its components force the second
cocharacter to be strictly dominant as well. -/
theorem pinnedChamber : PinnedChamberStatement.{u} := by
  intro k _ G _ p e nu psi hnu hpsi hinc
  have := p.isConnectedReductive.smooth
  let X := ∑ a, p.pinning.rootVector a
  have hX : X ∈ nonnegativeWeightSpan p.inclusion nu := by
    refine Submodule.sum_mem _ fun a _ => ?_
    have ha : weightSpace p.inclusion (p.rootDatum.root a) ≤
        nonnegativeWeightSpan p.inclusion nu := by
      unfold nonnegativeWeightSpan
      exact le_iSup₂_of_le (p.rootDatum.root a) (hnu _ a.property).le le_rfl
    exact ha (p.pinning.rootVector_mem a)
  have hY := (mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion psi X).mpr
    (hinc X (PinnedChamber.sum_fixed p e)
      ((mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion nu X).mp hX))
  have hp (a) (ha : a ∈ p.base.support) : 0 < latticePairing p.torus (p.rootDatum.root a) psi := by
    have hne := hpsi (p.rootDatum.root a) (by rw [← p.isRootDatum.2.1]; exact ⟨a,rfl⟩)
    exact lt_of_le_of_ne (PinnedChamber.simple_nonneg p psi hY ⟨a,ha⟩) (Ne.symm hne)
  exact le_antisymm
    (DominantMultiple.parabolic_le_of_dominant p nu psi hnu (fun a ha => (hp a ha).le)).1
    (DominantMultiple.parabolic_le_of_dominant p psi nu hp (fun a ha => (hnu a ha).le)).1

end Langlands.Stabilization.TwistedElliptic
