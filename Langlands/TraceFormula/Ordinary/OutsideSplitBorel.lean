import Langlands.TraceFormula.Ordinary.OutsideSplitDiagonal
import Langlands.GroupScheme.SpecialLinearBinaryUpperParabolic
import Langlands.Global.AdelicIwasawaWithInfiniteCompact
import Langlands.Global.AdelicMaximalCompactFactors

/-! # An adelic Iwasawa chart for the upper Borel of split SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper

open Local.ConstantTerm
open Matrix.SpecialLinearGroup

variable (F : Type) [Field F] [NumberField F]

local notation "G₀" => AdelicGroupPoints F (ambientGroup F)
local notation "M₀" => AdelicGroupPoints F (group F)
local notation "R₀" => CommRingCat.of F
local notation "A₀" => CommAlgCat.of F (Adeles F)

private local instance : T2Space (Adeles F) := adeles_t2Space F

/-- The entries used in the triangular decomposition. -/
def entry (i j : Fin 2) (g : G₀) : Adeles F := (matrix F g).val i j

theorem continuous_entry (i j : Fin 2) : Continuous (entry F i j) :=
  (_root_.continuous_apply j).comp
    (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_matrix F) i)

theorem entry_mul (i j : Fin 2) (g h : G₀) :
    entry F i j (g * h) =
      entry F i 0 g * entry F 0 j h + entry F i 1 g * entry F 1 j h := by
  simp only [entry, map_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem entry_inv (g : G₀) :
    entry F 1 0 g⁻¹ = -entry F 1 0 g ∧ entry F 0 0 g⁻¹ = entry F 1 1 g := by
  simp [entry, coe_inv, Matrix.adjugate_fin_two]

theorem entry_det {g : G₀} (h : entry F 1 0 g = 0) :
    entry F 0 0 g * entry F 1 1 g = 1 := by
  have hd := det_coe (matrix F g)
  rw [Matrix.det_fin_two, show (matrix F g).val 1 0 = 0 from h, mul_zero, sub_zero] at hd
  exact hd

/-- The adelic upper unitriangular subgroup. -/
def radical : Subgroup G₀ where
  carrier := {g | entry F 1 0 g = 0 ∧ entry F 0 0 g = 1}
  one_mem' := by simp [entry]
  mul_mem' := by
    rintro g h ⟨hg,ha⟩ ⟨hh,hb⟩
    change entry F 1 0 (g * h) = 0 ∧ entry F 0 0 (g * h) = 1
    simp [entry_mul, hg, ha, hh, hb]
  inv_mem' := by
    rintro g ⟨hg,ha⟩
    have hd := entry_det F hg
    rw [ha, one_mul] at hd
    exact ⟨by rw [(entry_inv F g).1, hg, neg_zero], (entry_inv F g).2.trans hd⟩

theorem closed_radical : IsClosed (radical F : Set G₀) :=
  (isClosed_eq (continuous_entry F 1 0) continuous_const).inter
    (isClosed_eq (continuous_entry F 0 0) continuous_const)

theorem entry_embed (m : M₀) :
    entry F 1 0 (embed F m) = 0 ∧ entry F 0 0 (embed F m) = (adelicCoordinate F m : Adeles F) := by
  unfold entry
  rw [matrix_embed]
  simp

theorem normal_radical (m : M₀) (u : G₀) (hu : u ∈ radical F) :
    embed F m * u * (embed F m)⁻¹ ∈ radical F := by
  obtain ⟨h0,h1⟩ := hu
  change entry F 1 0 _ = 0 ∧ entry F 0 0 _ = 1
  rw [← map_inv]
  simp only [entry_mul, (entry_embed F m).1, (entry_embed F m).2, h0, h1,
    (entry_embed F m⁻¹).1, (entry_embed F m⁻¹).2, zero_mul, mul_zero, mul_one,
    zero_add, add_zero]
  simp only [map_inv, Units.mul_inv, and_self]

/-- The closed upper triangular locus. -/
def borel : Set G₀ := {g | entry F 1 0 g = 0}

theorem closed_borel : IsClosed (borel F) :=
  isClosed_eq (continuous_entry F 1 0) continuous_const

/-- On the Borel the top-left entry is a unit with inverse the bottom-right entry. -/
def diagonalUnit (g : borel F) : Ideles F :=
  ⟨entry F 0 0 g.val, entry F 1 1 g.val, entry_det F g.property,
    (mul_comm _ _).trans (entry_det F g.property)⟩

theorem continuous_diagonalUnit : Continuous (diagonalUnit F) :=
  Units.continuous_iff.mpr ⟨(continuous_entry F 0 0).comp continuous_subtype_val,
    (continuous_entry F 1 1).comp continuous_subtype_val⟩

def project (g : borel F) : M₀ := (adelicCoordinate F).symm (diagonalUnit F g)

theorem continuous_project : Continuous (project F) :=
  (adelicCoordinate F).symm.continuous.comp (continuous_diagonalUnit F)

theorem to_borel (m : M₀) (u : radical F) : embed F m * u.val ∈ borel F := by
  change entry F 1 0 (embed F m * u.val) = 0
  rw [entry_mul, (entry_embed F m).1, u.property.1, zero_mul, mul_zero, add_zero]

theorem project_mul (m : M₀) (u : radical F) :
    project F ⟨_, to_borel F m u⟩ = m := by
  apply (adelicCoordinate F).injective
  rw [project, ContinuousMulEquiv.apply_symm_apply]
  apply Units.ext
  change entry F 0 0 (embed F m * u.val) = _
  rw [entry_mul, u.property.1, u.property.2, mul_one, mul_zero, add_zero, (entry_embed F m).2]

theorem remainder_radical (g : borel F) :
    (embed F (project F g))⁻¹ * g.val ∈ radical F := by
  change entry F 1 0 _ = 0 ∧ entry F 0 0 _ = 1
  have hg : entry F 1 0 g.val = 0 := g.property
  rw [← map_inv, entry_mul, entry_mul, (entry_embed F _).1, (entry_embed F _).2, hg,
    project, map_inv (adelicCoordinate F), ContinuousMulEquiv.apply_symm_apply]
  simp only [zero_mul, mul_zero, add_zero]
  exact ⟨trivial, (diagonalUnit F g).inv_val⟩

/-- The multiplication map is a homeomorphism onto the upper triangular locus. -/
def coordinates : M₀ × radical F ≃ₜ borel F where
  toFun p := ⟨_, to_borel F p.1 p.2⟩
  invFun g := (project F g, ⟨_, remainder_radical F g⟩)
  left_inv := by
    rintro ⟨m,u⟩
    apply Prod.ext
    · exact project_mul F m u
    · apply Subtype.ext
      change (embed F (project F ⟨_, to_borel F m u⟩))⁻¹ * (embed F m * u.val) = u.val
      rw [project_mul, inv_mul_cancel_left]
  right_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  continuous_toFun := (((embed F).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_project F).prodMk
    ((((embed F).continuous.comp (continuous_project F)).inv.mul continuous_subtype_val).subtype_mk _)

open SpecialLinear.BinaryUpper

abbrev upperInclusion :=
  AdelicGroupPoints.map F (SpecialLinear.BinaryUpper.groupScheme R₀) (ambientGroup F)
    (SpecialLinear.BinaryUpper.inclusion R₀)

set_option maxHeartbeats 800000 in
theorem upperInclusion_mem (x : AdelicGroupPoints F (SpecialLinear.BinaryUpper.groupScheme R₀)) :
    upperInclusion F x ∈ borel F := by
  let T := (algSpec R₀).obj (op A₀)
  let y : T ⟶ (ambientGroup F).X := x ≫ (SpecialLinear.BinaryUpper.inclusion R₀).hom.hom
  have hy : (SpecialLinear.pointsEquiv (Fin 2) R₀ T y).val 1 0 = 0 :=
    inclusion_lowerEntry R₀ T x
  have he := GeneralLinear.affinePointsEquiv_eq_map_pointsEquiv (R := R₀) A₀
    (n := Fin 2) (y ≫ (SpecialLinear.inclusion (Fin 2) R₀).hom.hom)
  rw [SpecialLinear.FinSucc.affinePointsEquiv_inclusion, SpecialLinear.pointsEquiv_inclusion] at he
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (Adeles F) => g.val 1 0) he
  let a := (Corepresented.affineSectionsIso (R := R₀) A₀).hom.hom.toRingHom
  change entry F 1 0 (upperInclusion F x) =
    a ((SpecialLinear.pointsEquiv (Fin 2) R₀ T y).val 1 0) at h
  change entry F 1 0 (upperInclusion F x) = 0
  rw [h, hy]
  exact map_zero a

private theorem range_factor {G X : Type} [Group G] {f : X → G} {s : Set G}
    (h : Set.range f * s = Set.univ) (g : G) : ∃ x, ∃ k ∈ s, g = f x * k := by
  have hg : g ∈ Set.range f * s := h.symm ▸ Set.mem_univ g
  obtain ⟨_, ⟨x, rfl⟩, k, hk, rfl⟩ := hg
  exact ⟨x, k, hk, rfl⟩

theorem factor_upper (x : AdelicGroupPoints F (SpecialLinear.BinaryUpper.groupScheme R₀)) :
    ∃ m : M₀, ∃ u ∈ radical F, upperInclusion F x = embed F m * u := by
  let b : borel F := ⟨_, upperInclusion_mem F x⟩
  exact ⟨project F b, _, remainder_radical F b, (mul_inv_cancel_left _ _).symm⟩

/-- The chart with a chosen Iwasawa compact for the algebraic upper Borel. -/
def chart (K : Subgroup G₀)
    (hK : IsParabolicIwasawaCompact F (ambientGroup F) _ (SpecialLinear.BinaryUpper.inclusion R₀) K) :
    IwasawaChart G₀ M₀ where
  i := embed F
  U := radical F
  K := K
  closed := closed_radical F
  compact := hK.1.1
  normal := normal_radical F
  levi := (closed_borel F).isClosedEmbedding_subtypeVal.comp (coordinates F).isClosedEmbedding
  factor g := by
    obtain ⟨x,k,hk,hg⟩ := range_factor (f := upperInclusion F) (s := K) hK.2 g
    obtain ⟨m,u,hu,hx⟩ := factor_upper F x
    exact ⟨m, u, hu, k, hk, hg.trans (congrArg (· * k) hx)⟩

variable (C : TestCompacts F (ambientGroup F))
  (hC : Langlands.CompactIwasawa.IsMaximalCompact C.K)

include hC in
theorem exists_chart :
    ∃ I : IwasawaChart G₀ M₀, I.i = embed F ∧ I.U = radical F ∧
      IsMaximalCompactSubgroup F (ambientGroup F) I.K ∧
      ∀ k : I.K, infinite F (ambientGroup F) k.val ∈ C.K := by
  obtain ⟨K,hK,h⟩ := iwasawaWithInfiniteCompact F (ambientGroup F) _
    (SpecialLinear.BinaryUpper.inclusion R₀) (reductive_ambient F)
    (isParabolicSubgroup_inclusion F) C.K hC
  refine ⟨chart F K hK, rfl, rfl, hK.1, fun k => ?_⟩
  rw [← h]
  exact ((hK.1.mem_iff k.val).mp k.property).1

/-- Choose an Iwasawa chart with the prescribed maximal compact at infinity. -/
def testChart : IwasawaChart G₀ M₀ := (exists_chart F C hC).choose

theorem testChart_embed : (testChart F C hC).i = embed F :=
  (exists_chart F C hC).choose_spec.1

theorem testChart_radical : (testChart F C hC).U = radical F :=
  (exists_chart F C hC).choose_spec.2.1

theorem testChart_maximal : IsMaximalCompactSubgroup F (ambientGroup F) (testChart F C hC).K :=
  (exists_chart F C hC).choose_spec.2.2.1

theorem testChart_infinite (k : (testChart F C hC).K) :
    infinite F (ambientGroup F) k.val ∈ C.K :=
  (exists_chart F C hC).choose_spec.2.2.2 k

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
