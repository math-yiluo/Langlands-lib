import Langlands.Stabilization.TwistedElliptic.LowRankOrder

/-! # The rank-two even orthogonal coroot lattice and orthogonal localization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme OrthogonalMatrix
open SymplecticMatrix (weightCoord weightCoord_inl weightCoord_inr)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

section Coroot

universe u

variable {l : Type} [Fintype l] [DecidableEq l] {k : Type u} [Field k]

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift l)

/-- Each coordinate of an even orthogonal root belongs to `[-1, 1]`. -/
theorem root_coordinate_bound {χ : characterLattice 𝔻}
    (hχ : χ ∈ roots (diagonalTorus l (CommRingCat.of k))) (c : l) :
    GeneralLinear.characterCoordEquiv l k χ c ∈ Set.Icc (-1 : ℤ) 1 := by
  obtain ⟨x, y, hxy, hc⟩ := (mem_roots_iff χ).mp hχ
  rw [hc, Pi.sub_apply, Set.mem_Icc]
  by_cases hx : c = index x
  · subst c
    rw [weightCoord_apply_index, weightCoord_apply_of_ne y hxy]
    have := sgn_eq x
    omega
  rw [weightCoord_apply_of_ne x hx]
  by_cases hy : c = index y
  · subst c
    rw [weightCoord_apply_index]
    have := sgn_eq y
    omega
  rw [weightCoord_apply_of_ne y hy]
  omega

variable {J : Type u} {P : RootDatum J
    (characterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift l)))
    (cocharacterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift l)))}
  (hP : IsRootDatumOf (identityTorus l k) P)

include hP in
/-- Changing just one sign in a root gives a root perpendicular to it. -/
theorem pairing_flip_zero {r i : J} {x y : l ⊕ l} (hxy : index x ≠ index y)
    (hr : P.root r = weightChar l k x + weightChar l k y)
    (hi : P.root i = weightChar l k x + weightChar l k y.swap) : P.pairing i r = 0 := by
  have hmem : P.root (P.reflectionPerm r i) ∈ roots (diagonalTorus l (CommRingCat.of k)) := by
    rw [← roots_identityTorus l k, ← hP.2.1]
    exact ⟨_, rfl⟩
  rw [P.root_reflectionPerm, P.reflection_apply_root, hi, hr] at hmem
  have hbound := root_coordinate_bound hmem
  simp only [map_sub, map_add, map_zsmul, characterCoordEquiv_weightChar, weightCoord_swap,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hbound
  have hx := hbound (index x)
  have hy := hbound (index y)
  rw [weightCoord_apply_index, weightCoord_apply_of_ne y hxy] at hx
  rw [weightCoord_apply_index, weightCoord_apply_of_ne x hxy.symm] at hy
  rcases sgn_eq x with ex | ex <;> rcases sgn_eq y with ey | ey <;>
    rw [ex] at hx <;> rw [ey] at hy <;> simp only [neg_zero, add_zero, zero_add, mul_one,
      mul_neg, neg_neg] at hx hy <;> omega

include hP in
/-- In rank two the root and its one-sign flip determine both coroot coordinates. -/
theorem coroot_coordinates_two (hl : Fintype.card l = 2) {r : J} {x y : l ⊕ l}
    (h₁ : x ≠ y) (h₂ : x ≠ y.swap) (hr : P.root r = weightChar l k x + weightChar l k y) :
    GeneralLinear.cocharacterCoordEquiv l k (P.coroot r) = weightCoord l x + weightCoord l y := by
  have hxy : index x ≠ index y := fun h => (eq_or_eq_swap_of_index_eq h).elim h₁ h₂
  obtain ⟨i, hi⟩ : weightChar l k x + weightChar l k y.swap ∈ Set.range P.root := by
    rw [hP.2.1, roots_identityTorus l k]
    exact weightChar_add_mem_roots h₂ (by simpa using h₁)
  have hp := pairing_flip_zero hP hxy hr hi
  have ht := P.pairing_same r
  rw [← P.root_coroot_eq_pairing, hP.1, hi, map_add, LinearMap.add_apply,
    latticePairing_weightChar, latticePairing_weightChar, index_swap] at hp
  rw [← P.root_coroot_eq_pairing, hP.1, hr, map_add, LinearMap.add_apply,
    latticePairing_weightChar, latticePairing_weightChar] at ht
  have hs : sgn y.swap = -sgn y := by cases y <;> simp
  rw [hs] at hp
  have he : ({index x, index y} : Finset l) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hl, hxy])
  funext c
  have hc : c ∈ ({index x, index y} : Finset l) := he.symm ▸ Finset.mem_univ c
  rw [Pi.add_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h
  · rw [h, weightCoord_apply_index, weightCoord_apply_of_ne y hxy]
    rcases sgn_eq x with ex | ex <;> rcases sgn_eq y with ey | ey <;>
      rw [ex, ey] at ht hp <;> rw [ex] <;> omega
  · rw [h, weightCoord_apply_index, weightCoord_apply_of_ne x hxy.symm]
    rcases sgn_eq x with ex | ex <;> rcases sgn_eq y with ey | ey <;>
      rw [ex, ey] at ht hp <;> rw [ey] <;> omega

include hP in
theorem map_corootSpan_two (hl : Fintype.card l = 2) :
    (P.corootSpan ℤ).map (GeneralLinear.cocharacterCoordEquiv l k).toLinearMap =
      TypeDParityLattice.pairLattice l := by
  have : Nontrivial l := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  change (Submodule.span ℤ (Set.range P.coroot)).map _ = _
  rw [Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    have hmem : P.root r ∈ roots (diagonalTorus l (CommRingCat.of k)) := by
      rw [← roots_identityTorus l k, ← hP.2.1]
      exact ⟨r, rfl⟩
    obtain ⟨x, y, h₁, h₂, hr⟩ := exists_eq_weightChar_add_of_mem_roots hmem
    change GeneralLinear.cocharacterCoordEquiv l k (P.coroot r) ∈ _
    rw [coroot_coordinates_two hP hl h₁ h₂ hr, TypeDParityLattice.pairLattice_eq_ker_sumParity]
    change TypeDParityLattice.sumParity l (weightCoord l x + weightCoord l y) = 0
    rw [map_add, weightCoord_eq_single, weightCoord_eq_single,
      TypeDParityLattice.sumParity_single, TypeDParityLattice.sumParity_single]
    rcases sgn_eq x with ex | ex <;> rcases sgn_eq y with ey | ey <;>
      rw [ex, ey] <;> decide
  · have hgen (x y : l ⊕ l) (h₁ : x ≠ y) (h₂ : x ≠ y.swap) :
        weightCoord l x + weightCoord l y ∈ Set.range
          ((GeneralLinear.cocharacterCoordEquiv l k).toLinearMap ∘ P.coroot) := by
      obtain ⟨r, hr⟩ : weightChar l k x + weightChar l k y ∈ Set.range P.root := by
        rw [hP.2.1, roots_identityTorus l k]
        exact weightChar_add_mem_roots h₁ h₂
      exact ⟨r, coroot_coordinates_two hP hl h₁ h₂ hr⟩
    apply Submodule.span_le.mpr
    rintro v ⟨a, b, hab, hv⟩
    apply Submodule.subset_span
    rcases hv with rfl | rfl
    · exact hgen (.inl a) (.inl b) (by simpa using hab) (by simp)
    · simpa only [weightCoord_inl, weightCoord_inr, Pi.single_neg, sub_eq_add_neg] using
        hgen (.inl a) (.inr b) (by simp) (by simpa using hab)

/-- The cocharacter quotient in every even orthogonal rank at least two. -/
def orthogonalCorootQuotientEquiv [Nontrivial l] (h : IsRootDatumOf (identityTorus l k) P) :
    (cocharacterLattice 𝔻 ⧸ P.corootSpan ℤ) ≃ₗ[ℤ] ZMod 2 := by
  have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial l)
  by_cases hl : Fintype.card l = 2
  · exact (Submodule.Quotient.equiv (P.corootSpan ℤ) (TypeDParityLattice.pairLattice l)
      (GeneralLinear.cocharacterCoordEquiv l k) (map_corootSpan_two h hl)).trans
        TypeDParityLattice.quotientEquiv
  · exact corootQuotientEquiv h (by omega)

end Coroot

open Quaternionic FirstKindInvolution Elliptic Coefficient AlgebraicFundamentalGroup

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G)

local notation "K" => AlgebraicClosure F

theorem trivial_of_evenOrthogonalForm [CharZero F] {l : Type} [Fintype l] [DecidableEq l]
    [Nontrivial l] (φ : overClosure G ≅ identityComponent (groupScheme l (CommRingCat.of K))) :
    (fundamentalGroupGalois F G K hG).ker = ⊤ := by
  have hH := isConnectedReductive_identityComponent l K
  have hT := SymplecticMatrix.isSplitTorus_diagonalTorus l K
  have hi := isMaximalTorus_identityTorus l K
  obtain ⟨_, _, P, hP, -⟩ := rootDatumExistence K _ hH _ hT _ hi
  exact trivial_of_geometricCoroot hG hH P φ.symm hT hi hP (orthogonalCorootQuotientEquiv hP)

variable [NumberField F]

theorem shaOrder_of_fourSpecialOrthogonal {q : (scalar F).QuadraticForms (Fin 4)}
    (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG := by
  let φ := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e ≪≫
    evenOrthogonalIso (m := 2) le_rfl hq
  exact (shaOrder_iff_hasse_of_trivial hG
    (trivial_of_evenOrthogonalForm hG φ)).mpr (hasse_of_specialOrthogonal hq e)

/-- The localization order identity for every positive-dimensional nondegenerate scalar form. -/
theorem shaOrder_of_specialOrthogonal {n : ℕ} [NeZero n]
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG := by
  rcases lt_trichotomy n 4 with h | h | h
  · exact shaOrder_of_smallSpecialOrthogonal hG (by omega) hq e
  · subst n
    exact shaOrder_of_fourSpecialOrthogonal hG hq e
  · exact shaOrder_of_specialOrthogonal_of_five_le hG h hq e

theorem shaOrder_specialOrthogonal {n : ℕ} [NeZero n]
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q) :
    HasShaOrder (reductive_specialOrthogonal hq) :=
  shaOrder_of_specialOrthogonal _ hq (Iso.refl _)

end Langlands.Stabilization.TwistedElliptic
