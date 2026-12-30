import Langlands.TraceFormula.GeometricKernel.TransportedDiagonal
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterDiagonal
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.MatrixRepresentation

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

local notation "U" => Over.mk (𝟙 (Spec (CommRingCat.of F)))
local notation "t" => Units.mk0 (2 : F) (by norm_num : (2 : F) ≠ 0)

/-- A single rational point distinguishing all integral weights of a cocharacter. -/
def cocharacterAtTwo : rationalPoints G := gmRationalPoint (t) ≫ χ.hom.hom

private theorem labels_injective : Function.Injective (fun a : ℤ => (((t) ^ a : Fˣ) : F)) := by
  intro a b h
  simp only [Units.val_zpow_eq_zpow_val,Units.val_mk0] at h
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
  apply Rat.cast_injective (α := F)
  simpa only [Rat.cast_zpow,Rat.cast_ofNat] using h

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CharZero F] in
private theorem exists_cocharacterDiagonal :
    ∃ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)) (e : Fin N → ℤ), IsClosedSubgroup ρ ∧
      χ ≫ ρ = GeneralLinear.diagonalCocharacter (Fin N) (CommRingCat.of F) e := by
  obtain ⟨N,ρ,hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  obtain ⟨g,e,he⟩ := GeneralLinear.exists_innerIso_comp_eq_diagonalCocharacter F (χ ≫ ρ)
  let u := (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : IsIso u.hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso u)).hom)
  refine ⟨N,ρ ≫ u.hom,e,?_,by rw [← Category.assoc]; exact he⟩
  exact (inferInstance : IsClosedImmersion (ρ.hom.hom.left ≫ u.hom.hom.hom.left))

set_option maxHeartbeats 800000 in
/-- The rational centralizer of the cocharacter is already detected at `2`. -/
theorem mem_dynamicCentralizer_iff_commute_two (x : rationalPoints G) :
    x ∈ (Dynamic.centralizer χ).carrier (U) ↔ Commute x (cocharacterAtTwo χ) := by
  constructor
  · intro h
    rw [← torusCentralizer_gm_eq_dynamicCentralizer,mem_torusCentralizer] at h
    have hh := h (U) (𝟙 _) (gmRationalPoint (t))
    rw [Category.id_comp] at hh
    exact hh
  · intro h
    obtain ⟨N,ρ,e,hρ,he⟩ := exists_cocharacterDiagonal χ
    have hcomm := (h.symm.map ρ.rationalMatrix).map (Units.coeHom _)
    unfold cocharacterAtTwo at hcomm
    rw [rationalMatrix_gmRationalPoint_comp he] at hcomm
    let d : Fin N → F := fun i => (((t) ^ e i : Fˣ) : F)
    change Commute (Matrix.diagonal d) (ρ.rationalMatrix x).val at hcomm
    have hb : Commute (transportedDiagonal 1 d) (ρ.rationalMatrix x).val := by
      simpa [transportedDiagonal] using hcomm
    rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup χ ρ hρ,SubgroupFunctor.mem_comap,
      he,GeneralLinear.centralizer_diagonalCocharacter,GeneralLinear.mem_blockLevi]
    intro i j hij
    have h0 := (transportedDiagonal_commute_iff _ _ _).mp hb i j
      (fun h' => hij (labels_injective (F := F) h'))
    have hz : (ρ.rationalMatrix x).val i j = 0 := by simpa using h0
    apply (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.injective
    exact hz.trans (map_zero _).symm

set_option maxHeartbeats 800000 in
/-- Pairwise commuting rational conjugates of this point form a finite set. -/
theorem finite_range_conjugate_cocharacterAtTwo {idx : Type*} (g : idx → rationalPoints G)
    (hc : ∀ a b, Commute ((g a)⁻¹ * cocharacterAtTwo χ * g a)
      ((g b)⁻¹ * cocharacterAtTwo χ * g b)) :
    (Set.range fun a => (g a)⁻¹ * cocharacterAtTwo χ * g a).Finite := by
  obtain ⟨N,ρ,e,hρ,he⟩ := exists_cocharacterDiagonal χ
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  let M := (Units.coeHom _).comp ρ.rationalMatrix
  let d : Fin N → F := fun i => (((t) ^ e i : Fˣ) : F)
  let v := fun a => (g a)⁻¹ * cocharacterAtTwo χ * g a
  have hm : Function.Injective M := fun _ _ h => ρ.rationalMatrix_injective (Units.ext h)
  have hv : ∀ a, M (v a) = transportedDiagonal (ρ.rationalMatrix (g a)) d := by
    intro a
    unfold M v cocharacterAtTwo
    rw [MonoidHom.comp_apply,map_mul ρ.rationalMatrix,map_mul ρ.rationalMatrix,map_inv,
      rationalMatrix_gmRationalPoint_comp he]
    rfl
  have hf := finite_range_transportedDiagonal (ρ.rationalMatrix ∘ g) d (by
    intro a b
    rw [Function.comp_apply,Function.comp_apply,← hv,← hv]
    exact (hc a b).map M)
  refine Set.Finite.of_finite_image (f := M) ?_ hm.injOn
  rw [← Set.range_comp]
  exact hf.subset (by rintro _ ⟨a,rfl⟩; exact ⟨a,(hv a).symm⟩)

end Langlands.TraceFormula.GeometricKernel.Adelic
