import Langlands.TraceFormula.Ordinary.SplitTorus
import Langlands.Global.Arithmetic.SUnitIdeleTopology

/-! # Unramified extension on the norm-one split torus -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.SplitTorus

open Langlands.Global Langlands.Global.NormOneIdeleClass
open Langlands.Global.Arithmetic.IdeleSUnits Langlands.Global.Arithmetic.SUnitIdeleTopology
open Langlands.ClassFieldTheory.Global
open scoped Classical RestrictedProduct

variable (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F))

/-- The outside support of the unit test on the norm-one group. -/
abbrev level : Subgroup (normOneIdeles F) :=
  (sUnitIdeles F S).subgroupOf (normOneIdeles F)

theorem level_open : IsOpen (level F S : Set (normOneIdeles F)) :=
  (isOpen_sUnitIdeles F S).preimage continuous_subtype_val

/-- All the infinite components and the finite components in `S`. -/
abbrev ProductAt := (InfiniteAdeles F)ˣ × ((v : S) → (FiniteCompletion F v.val)ˣ)

def restrictAt (x : level F S) : ProductAt F S :=
  ((ideleProductEquiv F x.val.val).1, fun v => finiteIdeleProjection F v.val x.val.val)

/-- The norm-one slice, with the subspace topology in the local product. -/
abbrev Slice := Set.range (restrictAt F S)

def project (x : level F S) : Slice F S := ⟨restrictAt F S x, x, rfl⟩

theorem continuous_project : Continuous (project F S) := by
  have h : Continuous (fun x : level F S => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.subtype_mk
  exact (continuous_fst.comp ((ideleProductEquiv F).continuous.comp h)).prodMk
    (continuous_pi fun v => (finiteIdeleProjection F v.val).continuous.comp h)

private theorem compact_units (v : FinitePlace F) : CompactSpace (localUnits v) := by
  have hc := isCompact_adicCompletionIntegers F v
  let I := (v.adicCompletionIntegers F : Set (FiniteCompletion F v))
  have h : IsCompact (I ×ˢ (MulOpposite.unop ⁻¹' I)) :=
    hc.prod (MulOpposite.opHomeomorph.isCompact_preimage.mp hc)
  apply isCompact_iff_compactSpace.mp
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage h using 1
  ext x
  rw [SetLike.mem_coe, mem_localUnits_iff]
  change Valued.v (x : FiniteCompletion F v) = 1 ↔
    Valued.v (x : FiniteCompletion F v) ≤ 1 ∧
    Valued.v ((x⁻¹ : (FiniteCompletion F v)ˣ) : FiniteCompletion F v) ≤ 1
  rw [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2
    ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))), le_antisymm_iff]

private abbrev UnitsAt := (v : FinitePlace F) → localUnits v

private def combine (z : ProductAt F S × UnitsAt F) : model F S :=
  (z.1.1, fun v => if hv : v ∈ S then
    ⟨z.1.2 ⟨v, hv⟩, (mem_localFactor_iff F S v _).2 fun hn => (hn hv).elim⟩
    else ⟨(z.2 v).1, (mem_localFactor_iff F S v _).2 fun _ =>
      (mem_localUnits_iff v _).1 (z.2 v).2⟩)

private theorem continuous_combine : Continuous (combine F S) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun v => ?_)
  by_cases hv : v ∈ S
  · simp only [dite_eq_left hv]
    apply Continuous.subtype_mk
    exact (continuous_apply (⟨v, hv⟩ : S)).comp (continuous_snd.comp continuous_fst)
  · simp only [dite_eq_right hv]
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((continuous_apply v).comp continuous_snd)

private def unitsPart (x : level F S) : UnitsAt F := fun v =>
  if hv : v ∈ S then 1 else
    ⟨finiteIdeleProjection F v x.val.val, (mem_localUnits_iff v _).2
      ((ideleExponent_eq_one_iff v x.val.val).1 (mem_sUnitIdeles_iff.1 x.property v hv))⟩

private theorem assemble_combine (x : level F S) :
    assemble F S (combine F S (restrictAt F S x, unitsPart F S x)) = x.val.val := by
  apply Units.ext
  apply Prod.ext
  · rfl
  · ext v : 1
    change (↑((combine F S (restrictAt F S x, unitsPart F S x)).2 v).1 :
      FiniteCompletion F v) = _
    by_cases hv : v ∈ S <;> simp only [combine, unitsPart, hv, dite_true, dite_false] <;> rfl

/-- Compactness of the outside unit factors makes the projection proper. -/
theorem isCompact_preimage_project {K : Set (Slice F S)} (hK : IsCompact K) :
    IsCompact (project F S ⁻¹' K) := by
  let : ∀ v : FinitePlace F, CompactSpace (localUnits v) := compact_units F
  have hb := ((hK.image continuous_subtype_val).prod (isCompact_univ (X := UnitsAt F))).image
    ((continuous_assemble F S).comp (continuous_combine F S))
  have hn : IsClosed (normOneIdeles F : Set (Ideles F)) :=
    isClosed_singleton.preimage (IdeleAbsoluteValue.full F).continuous
  have hl := Subgroup.isClosed_of_isOpen _ (level_open F S)
  have h := hl.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hn.isClosedEmbedding_subtypeVal.isCompact_preimage hb)
  refine h.of_isClosed_subset (hK.isClosed.preimage (continuous_project F S)) ?_
  intro x hx
  exact ⟨(restrictAt F S x, unitsPart F S x),
    ⟨⟨project F S x, hx, rfl⟩, Set.mem_univ _⟩, assemble_combine F S x⟩

/-- Compact continuous tests on the local height slice. -/
abbrev SliceTest := CompactlySupportedContinuousMap (Slice F S) ℂ

variable {F S}

private theorem compact_pullback (f : SliceTest F S) :
    HasCompactSupport (fun x => f (project F S x)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_preimage_project F S f.hasCompactSupport.isCompact)
  exact fun _ hx => subset_tsupport f hx

private def extended (f : SliceTest F S) : Test F := by
  have : T2Space (FiniteAdeles F) := inferInstanceAs
    (T2Space (Πʳ v : FinitePlace F, [FiniteCompletion F v, v.adicCompletionIntegers F]))
  have : T2Space (Adeles F) := inferInstanceAs (T2Space (InfiniteAdeles F × FiniteAdeles F))
  exact ⟨⟨Function.extend (fun x : level F S => x.val) (fun x => f (project F S x)) 0,
    HasCompactSupport.continuous_extend_zero (level_open F S)
      (f.continuous.comp (continuous_project F S)) (compact_pullback f)⟩,
    (compact_pullback f).extend_zero continuous_subtype_val⟩

private theorem extended_apply (f : SliceTest F S) (x : normOneIdeles F) :
    extended f x = if h : x ∈ level F S then f (project F S ⟨x, h⟩) else 0 := by
  by_cases hx : x ∈ level F S
  · rw [dite_eq_left hx]
    exact Subtype.val_injective.extend_apply (fun y => f (project F S y)) 0 (⟨x, hx⟩ : level F S)
  · rw [dite_eq_right hx]
    exact Function.extend_apply' (f := fun y : level F S => y.val)
      (fun y => f (project F S y)) 0 x (by
      rintro ⟨y, rfl⟩
      exact hx y.property)

/-- Extend by the unit test outside `S`, with unit subgroup volume one. -/
def unramifiedExtension (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) :
    SliceTest F S →ₗ[ℂ] Test F where
  toFun := extended
  map_add' f g := by
    ext x
    change extended (f + g) x = extended f x + extended g x
    simp only [extended_apply]
    split <;> simp
  map_smul' z f := by
    ext x
    change extended (z • f) x = z • extended f x
    simp only [extended_apply]
    split <;> simp

theorem unramifiedExtension_apply (f : SliceTest F S) (x : normOneIdeles F) :
    unramifiedExtension F S f x =
      if h : x ∈ level F S then f (project F S ⟨x, h⟩) else 0 :=
  extended_apply f x

theorem unramifiedExtension_injective :
    Function.Injective (unramifiedExtension F S) := by
  intro f g h
  ext y
  obtain ⟨y, x, rfl⟩ := y
  have he := congrArg (fun a : Test F => a x.val) h
  simp only [unramifiedExtension_apply, dite_eq_left x.property] at he
  exact he

end Langlands.TraceFormula.Ordinary.SplitTorus
