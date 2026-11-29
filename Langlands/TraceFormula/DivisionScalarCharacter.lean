import Langlands.TraceFormula.DivisionScalarPoints
import Langlands.Global.HeckeCharacterFiniteOrder
import Langlands.Global.PositiveRealTorusEmbedding

/-! # Scalar characters at the principal and positive adelic points -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)
local notation "Z" => algebraUnitsScalar K A R𝔸

set_option maxHeartbeats 2000000

@[simp] theorem rational_algebraUnitsScalar (t : Kˣ) :
    rational K Gₐ (algebraUnitsScalar K A (CommAlgCat.of K K) t) =
      Z (diagonalUnits K t) :=
  algebraUnitsScalar_map K A _ (CommAlgCat.ofHom (Algebra.ofId K (Adeles K))) t

@[simp] theorem atFinite_algebraUnitsScalar (v : Langlands.Global.FinitePlace K) (t : Ideles K) :
    atPlace K Gₐ (.inr v) (Z t) =
      algebraUnitsScalar K A (placeCompletion K (.inr v)) (finiteIdeleProjection K v t) :=
  algebraUnitsScalar_map K A _ (CommAlgCat.ofHom (adeleProjection K (.inr v))) t

/-- Scalar insertion into the adelic group agrees with the single-place idele map. -/
theorem ofPlace_algebraUnitsScalar (v : Langlands.Global.FinitePlace K)
    (t : (FiniteCompletion K v)ˣ) :
    ofPlace K Gₐ (.inr v) (algebraUnitsScalar K A (placeCompletion K (.inr v)) t) =
      Z (finiteIdeleInclusion K v t) := by
  classical
  apply ext_atPlace K Gₐ
  intro i
  by_cases hi : i = .inr v
  · subst i
    rw [atPlace_ofPlace_same, atFinite_algebraUnitsScalar, finiteIdeleProjection_inclusion]
  · rw [atPlace_ofPlace_of_ne K Gₐ _ _ hi]
    rw [show atPlace K Gₐ i (Z (finiteIdeleInclusion K v t)) =
        algebraUnitsScalar K A (placeCompletion K i)
          (Units.map (adeleProjection K i).toMonoidHom (finiteIdeleInclusion K v t)) from
      algebraUnitsScalar_map K A _ (CommAlgCat.ofHom (adeleProjection K i)) _]
    suffices Units.map (adeleProjection K i).toMonoidHom (finiteIdeleInclusion K v t) = 1 by
      rw [this, map_one]
    apply Units.ext
    rcases i with w | w
    · rfl
    · change Pi.mulSingle (M := fun w => FiniteCompletion K w) v t.val w = 1
      exact Pi.mulSingle_eq_of_ne (M := fun w => FiniteCompletion K w)
        (fun h => hi (congrArg Sum.inr h)) t.val

section Centre

variable [Algebra.IsCentral K A]

/-- Every point of the canonical positive split centre is scalar. -/
theorem canonicalSubgroup_le_scalar : canonicalSubgroup K Gₐ ≤ (Z).range := by
  rw [algebraUnitsScalar_range]
  exact subgroup_le_center K Gₐ _ _
    (isSplitComponent_canonicalRestrictionComponent K Gₐ).1.2

/-- A finite-order Hecke character is trivial on the scalar ideles in the
canonical positive split centre. -/
theorem onIdeles_eq_one_of_mem_canonicalSubgroup (ω : HeckeCharacter K)
    (hω : ω.HasFiniteOrder) {t : Ideles K} (ht : Z t ∈ canonicalSubgroup K Gₐ) :
    ω.onIdeles t = 1 := by
  let T := canonicalTorus K Gₐ
  let i := canonicalComponent K Gₐ
  have hi := isSplitComponent_canonicalComponent K Gₐ
  obtain ⟨I, _, ⟨e⟩⟩ := hi.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let f : (I → ℝ≥0ˣ) →* G𝔸 := (PositiveRealTorus.pointMap K T.toGrp Gₐ (Adeles K) i).comp
    (PositiveRealTorus.full K I T e)
  have hfr : f.range = canonicalSubgroup K Gₐ := by
    rw [canonicalSubgroup_eq_imageSubgroup, PositiveRealTorus.imageSubgroup_eq_map K I T e]
    exact MonoidHom.range_comp (PositiveRealTorus.pointMap K T.toGrp Gₐ (Adeles K) i)
      (PositiveRealTorus.full K I T e)
  have hf : Continuous f :=
    (GroupScheme.continuous_affinePointPostcomp T.toGrp R𝔸 i.hom.hom).comp
      (PositiveRealTorus.continuousFull K I T e).continuous
  let E := (isEmbedding_algebraUnitsScalar K A R𝔸).toHomeomorph
  have hfZ (a : I → ℝ≥0ˣ) : f a ∈ Set.range Z :=
    canonicalSubgroup_le_scalar K A (hfr ▸ (show f a ∈ f.range from ⟨a, rfl⟩))
  let g : (I → ℝ≥0ˣ) → Ideles K := fun a => E.symm ⟨f a, hfZ a⟩
  have hg : Continuous g := E.symm.continuous.comp (hf.subtype_mk _)
  have hg_eq (a : I → ℝ≥0ˣ) : Z (g a) = f a :=
    congrArg Subtype.val (E.apply_symm_apply ⟨f a, hfZ a⟩)
  have hinj := (isEmbedding_algebraUnitsScalar K A R𝔸).injective
  obtain ⟨a, ha⟩ := hfr.symm ▸ ht
  have hga : g a = t := hinj ((hg_eq a).trans ha)
  have hg₁ : g 1 = 1 := hinj (by rw [hg_eq, map_one, map_one])
  let : ConnectedSpace {x : ℝ // 0 < x} :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
  let : ConnectedSpace ℝ≥0ˣ := (Nonneg.unitsHomeomorphPos ℝ).connectedSpace_iff.mpr inferInstance
  have hl := hω.isLocallyConstant_pullback ((ideleClassMap K).continuous.comp hg)
  have h := hl.apply_eq_of_preconnectedSpace a 1
  change ω.onIdeles (g a) = ω.onIdeles (g 1) at h
  simpa only [hga, hg₁, map_one] using h

end Centre

end Langlands.TraceFormula
