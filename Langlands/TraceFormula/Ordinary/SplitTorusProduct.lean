import Langlands.TraceFormula.Ordinary.SplitTorusLocal

/-! # Splitting idèles into the selected and complementary places -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.SplitTorus

open Langlands.Global Langlands.Global.NormOneIdeleClass
open Langlands.Global.Arithmetic.IdeleSUnits Langlands.Global.Arithmetic.SUnitIdeleTopology
open Langlands.ClassFieldTheory.Global
open scoped Classical RestrictedProduct NNReal

variable (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F))

/-- Projection of all idèles to the archimedean places and the places of `S`. -/
def atPlaces : Ideles F →ₜ* ProductAt F S where
  toFun x := ((ideleProductEquiv F x).1, fun v => finiteIdeleProjection F v.val x)
  map_one' := by apply Prod.ext <;> rfl
  map_mul' _ _ := by apply Prod.ext <;> rfl
  continuous_toFun := (continuous_fst.comp (ideleProductEquiv F).continuous).prodMk
    (continuous_pi fun v => (finiteIdeleProjection F v.val).continuous)

private def fill (x : ProductAt F S) : model F S :=
  (x.1, fun v => if hv : v ∈ S then
    ⟨x.2 ⟨v, hv⟩, (mem_localFactor_iff F S v _).mpr (fun hn => (hn hv).elim)⟩ else 1)

/-- Insert the selected coordinates with identity outside. -/
def insertAt : ProductAt F S →ₜ* Ideles F where
  toFun x := assemble F S (fill F S x)
  map_one' := by
    have h : fill F S 1 = 1 := by
      refine Prod.ext (by rfl) ?_
      funext v
      by_cases hv : v ∈ S <;> simp only [fill, hv, dite_true, dite_false] <;> rfl
    rw [h, map_one]
  map_mul' x y := by
    have h : fill F S (x * y) = fill F S x * fill F S y := by
      refine Prod.ext (by rfl) ?_
      funext v
      by_cases hv : v ∈ S
      · simp only [fill, hv, dite_true, Prod.snd_mul, Pi.mul_apply]
        rfl
      · simp only [fill, hv, dite_false, Prod.snd_mul, Pi.mul_apply, mul_one]
    rw [h, map_mul]
  continuous_toFun := by
    apply (continuous_assemble F S).comp
    refine continuous_fst.prodMk (continuous_pi fun v => ?_)
    by_cases hv : v ∈ S
    · simp only [hv, dite_true]
      exact ((continuous_apply (⟨v, hv⟩ : S)).comp continuous_snd).subtype_mk _
    · simp only [hv, dite_false]
      exact continuous_const

@[simp] theorem atPlaces_insertAt (x : ProductAt F S) : atPlaces F S (insertAt F S x) = x := by
  refine Prod.ext (by rfl) ?_
  funext v
  change (if hv : v.val ∈ S then
    (⟨x.2 ⟨v.val, hv⟩, (mem_localFactor_iff F S _ _).mpr (fun hn => (hn hv).elim)⟩ :
      localFactor F S v.val) else 1).val = x.2 v
  rw [dite_eq_left v.property]

theorem insertAt_mem (x : ProductAt F S) : insertAt F S x ∈ sUnitIdeles F S :=
  assemble_mem_sUnitIdeles F S _

/-- The complementary idèles are the idèles trivial at the selected places. -/
abbrev Away := (atPlaces F S).toMonoidHom.ker

/-- The unit subgroup of the complementary idèles. -/
abbrev awayCompact := (sUnitIdeles F S).subgroupOf (Away F S)

def awayPart (x : Ideles F) : Away F S :=
  ⟨(insertAt F S (atPlaces F S x))⁻¹ * x, by
    change atPlaces F S _ = 1
    rw [map_mul, map_inv, atPlaces_insertAt, inv_mul_cancel]⟩

/-- Product decomposition with all archimedean places in the first factor. -/
def placesEquiv : Ideles F ≃ₜ* ProductAt F S × Away F S where
  toFun x := (atPlaces F S x, awayPart F S x)
  invFun p := insertAt F S p.1 * p.2.val
  left_inv x := mul_inv_cancel_left _ _
  right_inv := by
    rintro ⟨x, y⟩
    have hy : atPlaces F S y.val = 1 := y.property
    have h : atPlaces F S (insertAt F S x * y.val) = x := by
      rw [map_mul, atPlaces_insertAt, hy, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (insertAt F S (atPlaces F S (insertAt F S x * y.val)))⁻¹ * _ = _
    rw [h, inv_mul_cancel_left]
  map_mul' x y := by
    refine Prod.ext (map_mul (atPlaces F S) x y) (Subtype.ext ?_)
    change (insertAt F S (atPlaces F S (x * y)))⁻¹ * (x * y) =
      ((insertAt F S (atPlaces F S x))⁻¹ * x) * ((insertAt F S (atPlaces F S y))⁻¹ * y)
    rw [map_mul, map_mul, mul_inv]
    ac_rfl
  continuous_toFun := (atPlaces F S).continuous.prodMk
    ((((insertAt F S).continuous.comp (atPlaces F S).continuous).inv.mul continuous_id).subtype_mk _)
  continuous_invFun := ((insertAt F S).continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

theorem awayPart_mem (x : Ideles F) : awayPart F S x ∈ awayCompact F S ↔ x ∈ sUnitIdeles F S :=
  (sUnitIdeles F S).mul_mem_cancel_left ((sUnitIdeles F S).inv_mem (insertAt_mem F S _))

theorem awayCompact_open : IsOpen (awayCompact F S : Set (Away F S)) :=
  (isOpen_sUnitIdeles F S).preimage continuous_subtype_val

/-- Logarithm of the full idèlic absolute value, in multiplicative notation. -/
def logHeight : Ideles F →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log ((IdeleAbsoluteValue.full F x : ℝ≥0) : ℝ))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Units.val_mul, NNReal.coe_mul,
      Real.log_mul (IdeleAbsoluteValue.full_pos F x).ne' (IdeleAbsoluteValue.full_pos F y).ne',
      ofAdd_add]

theorem logHeight_eq_one (x : Ideles F) : logHeight F x = 1 ↔ x ∈ normOneIdeles F := by
  change Multiplicative.ofAdd (Real.log ((IdeleAbsoluteValue.full F x : ℝ≥0) : ℝ)) = 1 ↔
    IdeleAbsoluteValue.full F x = 1
  constructor
  · intro hx
    have h : Real.log ((IdeleAbsoluteValue.full F x : ℝ≥0) : ℝ) = 0 := congrArg Multiplicative.toAdd hx
    exact Units.ext (NNReal.eq ((Real.exp_log (IdeleAbsoluteValue.full_pos F x)).symm.trans
      (by rw [h, Real.exp_zero]; rfl)))
  · intro hx
    simp [hx]

def atHeight : ProductAt F S →* Multiplicative ℝ :=
  (logHeight F).comp (insertAt F S).toMonoidHom

def awayHeight : Away F S →* Multiplicative ℝ :=
  (logHeight F).comp (Away F S).subtype

theorem logHeight_split (x : Ideles F) :
    atHeight F S (atPlaces F S x) * awayHeight F S (awayPart F S x) = logHeight F x := by
  change logHeight F (insertAt F S (atPlaces F S x)) * logHeight F (awayPart F S x).val = _
  rw [← map_mul]
  exact congrArg (logHeight F) ((placesEquiv F S).symm_apply_apply x)

theorem awayCompact_normOne {w : Away F S} (hw : w ∈ awayCompact F S) :
    w.val ∈ normOneIdeles F := by
  have h : atPlaces F S w.val = 1 := w.property
  have hInf : (w.val : Adeles F).1 = 1 := congrArg (fun p : ProductAt F S => p.1.val) h
  have hint : w.val ∈ integralIdeles F := by
    intro v
    by_cases hv : v ∈ S
    · have he : finiteIdeleProjection F v w.val = 1 :=
        congrArg (fun p : ProductAt F S => p.2 ⟨v, hv⟩) h
      change Valued.v (finiteIdeleProjection F v w.val : FiniteCompletion F v) = 1
      rw [he, Units.val_one, map_one]
    · exact (ideleExponent_eq_one_iff v w.val).mp (mem_sUnitIdeles_iff.mp hw v hv)
  change IdeleAbsoluteValue.full F w.val = 1
  apply Units.ext
  apply NNReal.eq
  rw [full_eq_of_mem_integralIdeles hint, hInf]
  simp
  refine Finset.prod_eq_one fun v _ => ?_
  change ‖(1 : v.Completion)‖ ^ v.mult = (1 : ℝ)
  rw [norm_one, one_pow]

@[simp] theorem awayPart_val (w : Away F S) : awayPart F S w.val = w := by
  apply Subtype.ext
  change (insertAt F S (atPlaces F S w.val))⁻¹ * w.val = w.val
  rw [show atPlaces F S w.val = 1 from w.property, map_one, inv_one, one_mul]

theorem awayCompact_compact : IsCompact (awayCompact F S : Set (Away F S)) := by
  let f : level F S → Away F S := fun x => awayPart F S x.val.val
  have hf : Continuous f := ((placesEquiv F S).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).snd
  have heq : f '' (project F S ⁻¹' {project F S 1}) = (awayCompact F S : Set (Away F S)) := by
    ext w
    constructor
    · rintro ⟨x, _, rfl⟩
      exact (awayPart_mem F S x.val.val).mpr x.property
    · intro hw
      let x : level F S := ⟨⟨w.val, awayCompact_normOne F S hw⟩, hw⟩
      refine ⟨x, ?_, awayPart_val F S w⟩
      change project F S x = project F S 1
      apply Subtype.ext
      change atPlaces F S w.val = atPlaces F S 1
      rw [map_one]
      exact w.property
  rw [← heq]
  exact (isCompact_preimage_project F S isCompact_singleton).image hf

theorem awayHeight_unit (w : Away F S) (hw : w ∈ awayCompact F S) : awayHeight F S w = 1 :=
  (logHeight_eq_one F _).mpr (awayCompact_normOne F S hw)

theorem mem_slice (x : ProductAt F S) : x ∈ Slice F S ↔ atHeight F S x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    have hw := (awayPart_mem F S y.val.val).mpr y.property
    have h := logHeight_split F S y.val.val
    rw [awayHeight_unit F S _ hw, mul_one, (logHeight_eq_one F _).mpr y.val.property] at h
    exact h
  · intro h
    have hx := (logHeight_eq_one F (insertAt F S x)).mp h
    exact ⟨⟨⟨_, hx⟩, insertAt_mem F S x⟩, atPlaces_insertAt F S x⟩

end Langlands.TraceFormula.Ordinary.SplitTorus
