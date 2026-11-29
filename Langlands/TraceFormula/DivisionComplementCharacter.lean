import Langlands.Global.AdelicFiniteFactors
import Langlands.TraceFormula.DivisionScalarCharacter
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # The scalar character on the complement of prescribed finite factors -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open scoped CategoryTheory.MonObj BigOperators
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)
local notation "Z" => algebraUnitsScalar K A R𝔸

set_option maxHeartbeats 2000000

/-- The embedding of the chosen finite places among all places. -/
def finitePlaceSelection (S : Finset (Langlands.Global.FinitePlace K)) : S ↪ Place K :=
  ⟨fun v => .inr v.val, fun _ _ h => Subtype.ext (Sum.inr_injective h)⟩

variable (S : Finset (Langlands.Global.FinitePlace K))

local notation "j" => finitePlaceSelection K S
local notation "H" => finiteFactorComplement K Gₐ j

/-- The scalar ideles whose point lies in the complement. -/
def complementScalarSubgroup : Subgroup H :=
  (Z).range.comap (H).subtype

local notation "Zₕ" => complementScalarSubgroup K A S

theorem isClosed_complementScalarSubgroup [Algebra.IsCentral K A] :
    IsClosed (Zₕ : Set H) := by
  let : T2Space (Adeles K) := adeles_t2Space K
  exact (isClosedEmbedding_algebraUnitsScalar K A R𝔸).isClosed_range.preimage
    continuous_subtype_val

theorem complementScalar_commute (z : Zₕ) (g : H) : Commute (z : H) g := by
  obtain ⟨t, ht⟩ := z.property
  change Z t = (z.val : G𝔸) at ht
  apply Subtype.ext
  change ((z.val : G𝔸) * (g : G𝔸)) = (g : G𝔸) * (z.val : G𝔸)
  rw [← ht]
  exact algebraUnitsScalar_commute K A R𝔸 t g

private def scalarIdeleEquiv : Ideles K ≃ₜ* (Z).range where
  toMulEquiv := MonoidHom.ofInjective (isEmbedding_algebraUnitsScalar K A R𝔸).injective
  continuous_toFun := (continuous_algebraUnitsScalar K A R𝔸).subtype_mk _
  continuous_invFun := by
    apply (isEmbedding_algebraUnitsScalar K A R𝔸).isInducing.continuous_iff.mpr
    have he : (Z) ∘ (MonoidHom.ofInjective
        (isEmbedding_algebraUnitsScalar K A R𝔸).injective).invFun =
          (fun z : (Z).range => (z : G𝔸)) := by
      funext z
      exact MonoidHom.apply_ofInjective_symm
        (isEmbedding_algebraUnitsScalar K A R𝔸).injective z
    rw [he]
    exact continuous_subtype_val

private def complementScalarIdeles : Zₕ →ₜ* Ideles K where
  toMonoidHom := (scalarIdeleEquiv K A).symm.toMonoidHom.comp
    { toFun := fun z => ⟨z.val.val, z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  continuous_toFun := (scalarIdeleEquiv K A).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

@[simp] private theorem algebraUnitsScalar_complementScalarIdeles (z : Zₕ) :
    Z (complementScalarIdeles K A S z) = (z.val : G𝔸) :=
  MonoidHom.apply_ofInjective_symm (isEmbedding_algebraUnitsScalar K A R𝔸).injective _

/-- Pull the given Hecke character back to the scalar subgroup of the complement. -/
def complementScalarCharacter (ω : HeckeCharacter K) : Zₕ →ₜ* ℂˣ :=
  ω.onIdeles.comp (complementScalarIdeles K A S)

theorem isLocallyConstant_complementScalarCharacter (ω : HeckeCharacter K)
    (hω : ω.HasFiniteOrder) : IsLocallyConstant (complementScalarCharacter K A S ω) :=
  hω.isLocallyConstant_pullback ((ideleClassMap K).continuous.comp
    (complementScalarIdeles K A S).continuous)

private theorem atPlace_scalar (i : Place K) (t : Ideles K) :
    atPlace K Gₐ i (Z t) = algebraUnitsScalar K A (placeCompletion K i)
      (Units.map (adeleProjection K i).toMonoidHom t) :=
  algebraUnitsScalar_map K A _ (CommAlgCat.ofHom (adeleProjection K i)) _

private theorem project_singleIdele_of_ne {v : Langlands.Global.FinitePlace K} {i : Place K}
    (hi : i ≠ .inr v) (t : (FiniteCompletion K v)ˣ) :
    Units.map (adeleProjection K i).toMonoidHom (finiteIdeleInclusion K v t) = 1 := by
  classical
  apply Units.ext
  rcases i with w | w
  · rfl
  · change Pi.mulSingle (M := fun w => FiniteCompletion K w) v t.val w = 1
    exact Pi.mulSingle_eq_of_ne (M := fun w => FiniteCompletion K w)
      (fun h => hi (congrArg Sum.inr h)) t.val

/-- Simultaneous insertion of local scalar units agrees with the product of
their single-place ideles. -/
theorem insertFiniteFactors_algebraUnitsScalar (t : ∀ v : S, (FiniteCompletion K v.val)ˣ) :
    insertFiniteFactors K Gₐ j
      (fun v => algebraUnitsScalar K A (placeCompletion K (j v)) (t v)) =
      Z (∏ v : S, finiteIdeleInclusion K v.val (t v)) := by
  classical
  apply ext_atPlace K Gₐ
  intro i
  rw [atPlace_scalar, map_prod]
  by_cases hi : i ∈ Set.range j
  · obtain ⟨v, rfl⟩ := hi
    rw [atPlace_insertFiniteFactors, Finset.prod_eq_single v]
    · exact congrArg (algebraUnitsScalar K A (placeCompletion K (j v)))
        (finiteIdeleProjection_inclusion K v.val (t v)).symm
    · intro w _ hw
      exact project_singleIdele_of_ne K (i := j v)
        (fun h => hw ((j).injective h).symm) (t w)
    · simp
  · rw [atPlace_insertFiniteFactors_of_notMem K Gₐ j _ hi,
      Finset.prod_eq_one (fun v _ => project_singleIdele_of_ne K (i := i)
        (fun h => hi ⟨v, h.symm⟩) (t v)), map_one]

private theorem coe_dropFiniteFactors_scalar (t : Ideles K) :
    (dropFiniteFactors K Gₐ j (Z t) : G𝔸) =
      Z (t * (∏ v : S, finiteIdeleInclusion K v.val (finiteIdeleProjection K v.val t))⁻¹) := by
  have hp : projectFiniteFactors K Gₐ j (Z t) = fun v =>
      algebraUnitsScalar K A (placeCompletion K (j v)) (finiteIdeleProjection K v.val t) :=
    funext fun v => atFinite_algebraUnitsScalar K A v.val t
  have h := dropFiniteFactors_mul_insertFiniteFactors K Gₐ j (Z t)
  rw [hp, insertFiniteFactors_algebraUnitsScalar] at h
  rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq]
  exact h

/-- The scalar part of an idele after the selected local factors are deleted. -/
def dropScalarFactors (t : Ideles K) : Zₕ :=
  ⟨dropFiniteFactors K Gₐ j (Z t), _, (coe_dropFiniteFactors_scalar K A S t).symm⟩

theorem complementScalarCharacter_mul_finiteComponents (ω : HeckeCharacter K) (t : Ideles K) :
    complementScalarCharacter K A S ω (dropScalarFactors K A S t) *
      ∏ v : S, ω.finiteComponent v.val (finiteIdeleProjection K v.val t) = ω.onIdeles t := by
  have he : complementScalarIdeles K A S (dropScalarFactors K A S t) =
      t * (∏ v : S, finiteIdeleInclusion K v.val (finiteIdeleProjection K v.val t))⁻¹ := by
    apply (isEmbedding_algebraUnitsScalar K A R𝔸).injective
    rw [algebraUnitsScalar_complementScalarIdeles]
    exact coe_dropFiniteFactors_scalar K A S t
  change ω.onIdeles (complementScalarIdeles K A S (dropScalarFactors K A S t)) *
    (∏ v : S, ω.onIdeles (finiteIdeleInclusion K v.val (finiteIdeleProjection K v.val t))) =
      ω.onIdeles t
  rw [he, map_mul, map_inv, map_prod]
  simp [mul_assoc]

end Langlands.TraceFormula
