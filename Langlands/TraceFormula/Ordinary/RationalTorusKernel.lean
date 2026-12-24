import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.RationalIdeleSignExtension
import Langlands.Global.EisensteinGenericInjectivity.PlaceHeight

/-! # The infinite projection of a norm-one split torus over the rationals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField Topology Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.SectionProfiles

section Ideles

open RationalIdeleSign

private theorem real_norm (t : ℝˣ) :
    ((IdeleAbsoluteValue.full ℚ (realInclusion t) : ℝ≥0) : ℝ) = |(t : ℝ)| := by
  classical
  change ((IdeleAbsoluteValue.full ℚ (infiniteIdelesInclusion ℚ
    (Units.map (PositiveRealIdeles.infiniteRealEmbedding ℚ).toMonoidHom t)) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.full_infiniteIdelesInclusion, IdeleAbsoluteValue.coe_infinite]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  exact PositiveRealIdeles.norm_realEmbedding ℚ Rat.infinitePlace t.val

private theorem infinite_eq_one_near_one :
    ∀ᶠ x : Ideles ℚ in 𝓝 1, IdeleAbsoluteValue.full ℚ x = 1 → x.val.1 = 1 := by
  have hp : ∀ᶠ x : Ideles ℚ in 𝓝 1, 0 < (realProjection x : ℝ) :=
    (isOpen_lt continuous_const (Units.continuous_val.comp realProjection.continuous)).mem_nhds
      (by simp)
  have hf : ∀ᶠ x : Ideles ℚ in 𝓝 1,
      RationalIdeleSign.finiteProjection x ∈ IdeleAbsoluteValue.allIntegral ℚ :=
    ((IdeleAbsoluteValue.allIntegral ℚ).isOpen.preimage
      RationalIdeleSign.finiteProjection.continuous).mem_nhds (by simp)
  filter_upwards [hp, hf] with x hpos hfin hn
  have h : IdeleAbsoluteValue.finite ℚ (RationalIdeleSign.finiteProjection x) = 1 :=
    Units.ext (IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral ℚ _ hfin)
  rw [← realInclusion_mul_finiteInclusion x, map_mul,
    IdeleAbsoluteValue.full_finiteIdelesInclusion, h, mul_one] at hn
  have hr : realProjection x = 1 := by
    apply Units.ext
    have ht := real_norm (realProjection x)
    rw [hn, abs_of_pos hpos] at ht
    exact ht.symm
  rw [← realInclusion_mul_finiteInclusion x, hr, map_one, one_mul]
  rfl

end Ideles

variable {M : GroupScheme (Spec (CommRingCat.of ℚ))} [IsAffine M.X.left]

local notation "N" => normOneSubgroup ℚ M
local notation "R∞" => CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)

/-- The norm-one points with trivial archimedean component. -/
def infiniteKernel (M : GroupScheme (Spec (CommRingCat.of ℚ))) [IsAffine M.X.left] :
    Subgroup (normOneSubgroup ℚ M) :=
  ((infinite ℚ M).toMonoidHom.comp (normOneSubgroup ℚ M).subtype).ker

private theorem eventually_character (χ : AlgebraicCharacter ℚ M) :
    ∀ᶠ x : N in 𝓝 1, characterUnits ℚ M χ (R∞) (infinite ℚ M x.val) = 1 := by
  have ht : Tendsto (fun x : N => character ℚ M χ x.val) (𝓝 1) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((character ℚ M χ).continuous.comp continuous_subtype_val).tendsto (1 : N)
  filter_upwards [ht.eventually infinite_eq_one_near_one] with x hx
  have h := hx ((mem_normOneSubgroup ℚ M _).mp x.property χ)
  rw [EisensteinGenericInjectivity.character_val_fst] at h
  exact Units.ext h

/-- Over `ℚ`, the infinite projection of the norm-one part of a split torus
has open kernel. This is an assertion on the adelic topology of the source. -/
theorem isOpen_infiniteKernel (hM : IsSplitTorus M) :
    IsOpen (infiniteKernel M : Set (N)) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hM
  let : Fintype I := Fintype.ofFinite I
  let T := splitTorus (Spec (CommRingCat.of ℚ)) I
  let χ (i : I) : AlgebraicCharacter ℚ T :=
    CategoryTheory.Limits.Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of ℚ))).toGrp) i
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [eventually_all.mpr (fun i => eventually_character (e.hom ≫ χ i))] with x hx
  change infinite ℚ M x.val = 1
  have h : M.affinePointsTarget e.hom (R∞) (infinite ℚ M x.val) = 1 := by
    apply (splitTorus.affineUnitsEquiv I (CommRingCat.of ℚ) (R∞)).injective
    rw [map_one]
    funext i
    have hi := hx i
    rw [characterUnits_comp] at hi
    exact hi
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 M.X :=
    congrArg (fun f => f.hom.hom) e.hom_inv_id
  have hy := congrArg (T.affinePointsTarget e.inv (R∞)) h
  rw [map_one] at hy
  simpa only [GroupScheme.affinePointsTarget_apply, Category.assoc, he, Category.comp_id] using hy

end Langlands.TraceFormula.Ordinary.SectionProfiles
