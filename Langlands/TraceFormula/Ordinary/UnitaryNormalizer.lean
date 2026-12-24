import Langlands.TraceFormula.Ordinary.NormalWeights
import Langlands.GroupScheme.Dynamic.StarLeviIwasawa

/-! # Representatives of the Levi normalizer in a unitary compact -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme GroupScheme.GeneralLinear Group.MatrixPolarCompact

set_option backward.isDefEq.respectTransparency false

section Groups

variable {G M G' M' : Type*} [Group G] [Group M] [Group G'] [Group M']

/-- The subgroup `K` contains representatives modulo the image for every element
normalizing the image of `j`. -/
def RepresentsNormalizer (j : M →* G) (K : Subgroup G) : Prop :=
  ∀ g ∈ Subgroup.normalizer j.range, ∃ m : M, (j m)⁻¹ * g ∈ K

theorem RepresentsNormalizer.map {j : M →* G} {K : Subgroup G}
    (h : RepresentsNormalizer j K) (e : G ≃* G') (f : M ≃* M')
    {j' : M' →* G'} (hc : ∀ m, e (j m) = j' (f m)) :
    RepresentsNormalizer j' (K.map e.toMonoidHom) := by
  have he (x : G) : x ∈ j.range ↔ e x ∈ j'.range := by
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨f m, (hc m).symm⟩
    · rintro ⟨m', hm⟩
      obtain ⟨m, rfl⟩ := f.surjective m'
      exact ⟨m, e.injective ((hc m).trans hm)⟩
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ Subgroup.normalizer j.range := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    rw [he, he (x * a * x⁻¹), map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp hy _
  obtain ⟨m, hm⟩ := h x hx
  exact ⟨f m, _, hm, show e _ = _ by rw [map_mul, map_inv, hc]⟩

end Groups

section Matrix

variable {k : Type*} [RCLike k] {G P M : GroupScheme (Spec (CommRingCat.of k))}
  {d : ℕ} {ρ : MatrixRepresentation G (Fin d)}
  {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {e : Fin d → ℤ} {p : P ⟶ G} {j : M ⟶ G}

local notation "A" => CommAlgCat.of k k

/-- The unitary compact of a star-stable diagonal realization represents the full
normalizer of the specified Levi on points. -/
theorem representsNormalizer_unitary [IsAffine G.X.left]
    (h : Dynamic.IsDiagonalLeviPair ρ χ e p j)
    (hs : ∀ q ∈ (ρ.affineMatrix A).range, star q ∈ (ρ.affineMatrix A).range) :
    RepresentsNormalizer (M.affinePointsTarget j A) (ρ.affineUnitarySubgroup (S := k)) := by
  let L := (M.affinePointsTarget j A).range
  let r := ρ.affineMatrix A
  have hL : L.map r ≤ blockLeviSubgroup k e := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.mem_levi_range_iff A x).mp hx
  have hstar : ∀ x ∈ L.map r, star x ∈ L.map r := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hs _ ⟨x, rfl⟩
    refine ⟨y, (h.mem_levi_range_iff A y).mpr ?_, hy⟩
    rw [hy]
    exact blockLevi_star_condition e ((h.mem_levi_range_iff A x).mp hx)
  have hD : diagonalUnits k e (positiveTwoUnit k) ∈ L.map r := by
    let t := positiveTwoUnit k
    refine ⟨Dynamic.cocharacterPointHom χ A t, ?_, ?_⟩
    · change _ ∈ (SubgroupFunctor.range j).carrier _
      rw [h.2.2.2.2]
      exact Dynamic.range_le_centralizer χ _ (SubgroupFunctor.mem_range.mpr
        ⟨(Gm.algebraPointsEquiv k).symm t, rfl⟩)
    · exact (ρ.affineMatrix_cocharacterPointHom_eq_cocharacterUnitsHom χ t).trans (by
        rw [h.2.1, cocharacterUnitsHom_diagonalCocharacter])
  intro g hg
  have hn : r g ∈ Subgroup.normalizer (L.map r) :=
    Subgroup.le_normalizer_map r ⟨g, hg, rfl⟩
  have hw := HasNormalWeights.of_normalizes (L.map r) hL hstar hD hn
  have hcover := (h.isLeviCompatibleDecomposition_affineUnitarySubgroup hs).2.1
  have hmem := hcover.ge (Set.mem_univ g)
  obtain ⟨a, ha, u, hu, hau⟩ := hmem
  have hm : a ∈ L := by
    apply (h.mem_levi_range_iff A a).mpr
    exact hw.mem_blockLevi ((h.mem_parabolic_range_iff A a).mp ha)
      ((mem_unitarySubgroup r u).mp hu) ((map_mul r a u).symm.trans (congrArg r hau))
  obtain ⟨m, rfl⟩ := hm
  exact ⟨m, by rw [← hau, inv_mul_cancel_left]; exact hu⟩

end Matrix

end Langlands.TraceFormula.Ordinary.Truncation
