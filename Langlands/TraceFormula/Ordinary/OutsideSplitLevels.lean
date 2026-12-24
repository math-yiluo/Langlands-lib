import Langlands.TraceFormula.Ordinary.OutsideSplitSpectrum
import Langlands.TraceFormula.Ordinary.SplitTorusProduct
import Langlands.GroupScheme.Torus.UniversalPoint
import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Langlands.Stabilization.Spectral.AdelicLabelTransfer

/-! # Integral adelic levels on the split torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Classical Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme.splitTorus
open Langlands.Global.Arithmetic.IdeleSUnits Langlands.Global.HeckeFunctionalEquation
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral Langlands.Shimura

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable (K : Type) [Field K] [NumberField K]
local notation "Rₖ" => CommRingCat.of K
local notation "A" => AdelicGroupPoints K (group K)

scoped instance affine_group : IsAffine (group K).X.left := by
  have : IsAffineHom (group K).X.hom := Langlands.GroupScheme.isAffineHom_splitTorus_spec Rₖ Unit
  exact isAffine_of_isAffineHom (group K).X.hom

/-- Split coordinate over the full adele ring. -/
def adelicCoordinate : A ≃ₜ* Ideles K where
  toFun x := affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K)) x ()
  invFun t := (affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K))).symm (fun _ => t)
  left_inv x := (affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K))).symm_apply_apply x
  right_inv t := congrFun
    ((affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K))).apply_symm_apply (fun _ => t)) ()
  map_mul' x y := congrFun (map_mul (affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K))) x y) ()
  continuous_toFun := (continuous_apply ()).comp
    (continuous_affinePointsEquiv Unit Rₖ (CommAlgCat.of K (Adeles K)))
  continuous_invFun := (continuous_affinePointsEquiv_symm Unit Rₖ (CommAlgCat.of K (Adeles K))).comp
    (continuous_pi fun _ => continuous_id)

theorem finite_coord (v : FinitePlace K) (x : A) :
    coordinate v (atPlace K (group K) (.inr v) x) =
      finiteIdeleProjection K v (adelicCoordinate K x) :=
  congrFun (algebraPointsEquiv_naturality (R := Rₖ) Unit (adeleProjection K (.inr v)) x) ()

theorem infinite_coord (x : A) :
    affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (InfiniteAdeles K)) (infinite K (group K) x) () =
      (ideleProductEquiv K (adelicCoordinate K x)).1 :=
  congrFun (algebraPointsEquiv_naturality (R := Rₖ) Unit
    (AlgHom.fst K (InfiniteAdeles K) (FiniteAdeles K)) x) ()

theorem infinite_one (x : A) :
    infinite K (group K) x = 1 ↔ (ideleProductEquiv K (adelicCoordinate K x)).1 = 1 := by
  rw [← infinite_coord]
  constructor
  · intro h
    rw [h, map_one]
    rfl
  · intro h
    apply (affineUnitsEquiv Unit Rₖ (CommAlgCat.of K (InfiniteAdeles K))).injective
    rw [map_one]
    funext i
    cases i
    exact h

theorem level_iff (v : FinitePlace K) (x : A) :
    atPlace K (group K) (.inr v) x ∈ level v ↔ ideleExponent v (adelicCoordinate K x) = 1 := by
  rw [ideleExponent_eq_one_iff]
  refine (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := K) (v := v) (a := coordinate v (atPlace K (group K) (.inr v) x))).trans ?_
  rw [finite_coord]
  rfl

theorem eventual_level (x : A) :
    ∀ᶠ v : FinitePlace K in cofinite, atPlace K (group K) (.inr v) x ∈ level v := by
  filter_upwards [(nonunitPlaces (adelicCoordinate K x)).finite_toSet.compl_mem_cofinite] with v hv
  let u := integralUnitAt (adelicCoordinate K x) v hv
  change coordinate v (atPlace K (group K) (.inr v) x) ∈
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units
  rw [finite_coord]
  exact ⟨u.val.property, u.inv.property⟩

variable (V : Finset (FinitePlace K))
local notation "B" => awayPoints K (group K) V

theorem mem_away (x : A) :
    x ∈ B ↔ adelicCoordinate K x ∈ SplitTorus.Away K V := by
  change infinite K (group K) x = 1 ∧ (∀ v ∈ V, atPlace K (group K) (.inr v) x = 1) ↔
    SplitTorus.atPlaces K V (adelicCoordinate K x) = 1
  rw [infinite_one, Prod.ext_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext v
    change finiteIdeleProjection K v.val (adelicCoordinate K x) = 1
    rw [← finite_coord, h _ v.property, map_one]
  · intro h v hv
    apply (coordinate v).injective
    rw [finite_coord, map_one]
    exact congrFun h ⟨v, hv⟩

/-- Restriction to points trivial at infinity and at the places in `V`. -/
def awayCoordinate : B ≃ₜ* SplitTorus.Away K V where
  toFun x := ⟨adelicCoordinate K x.val, (mem_away K V x.val).mp x.property⟩
  invFun t := ⟨(adelicCoordinate K).symm t.val, (mem_away K V _).mpr (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact t.property)⟩
  left_inv x := Subtype.ext ((adelicCoordinate K).symm_apply_apply x.val)
  right_inv t := Subtype.ext ((adelicCoordinate K).apply_symm_apply t.val)
  map_mul' x y := Subtype.ext (map_mul (adelicCoordinate K) x.val y.val)
  continuous_toFun := ((adelicCoordinate K).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((adelicCoordinate K).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Pull back the compact open group of outside integral idèles. -/
def awayLevel : CompactOpenLevel B where
  openSubgroup := {
    toSubgroup := (SplitTorus.awayCompact K V).comap (awayCoordinate K V).toMulEquiv.toMonoidHom
    isOpen' := (SplitTorus.awayCompact_open K V).preimage (awayCoordinate K V).continuous }
  isCompact := (awayCoordinate K V).toHomeomorph.isCompact_preimage.mpr
    (SplitTorus.awayCompact_compact K V)

theorem mem_awayLevel (x : B) :
    x ∈ (awayLevel K V).subgroup ↔
      ∀ v ∉ V, atPlace K (group K) (.inr v) x.val ∈ level v := by
  change adelicCoordinate K x.val ∈ sUnitIdeles K V ↔ _
  simp only [mem_sUnitIdeles_iff, level_iff]

theorem awayLevel_map :
    (awayLevel K V).subgroup.map (awayPoints K (group K) V).subtype =
      CanonicalSelectedTrace.outside (G := group K) level V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property.1, y.property.2, (mem_awayLevel K V y).mp hy⟩
  · rintro ⟨hx, hv, hl⟩
    exact ⟨⟨x, hx, hv⟩, (mem_awayLevel K V _).mpr hl, rfl⟩

/-- The level system whose finite subgroups are those of `spectrum`. -/
def levels : AdelicLevels K (group K) where
  L := level
  compact := compact_level
  eventual := eventual_level K
  away := awayLevel K
  away_eq := awayLevel_map K

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
