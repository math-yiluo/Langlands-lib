import Langlands.TraceFormula.NormOneFinitePlaceSplit
import Langlands.Global.AdelicGroupPolish

/-! # Separating two finite factors of an adelic group -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (p₁ p₂ : FinitePlace F)

local notation "L₁" => PlaceGroupPoints F G (Sum.inr p₁)
local notation "L₂" => PlaceGroupPoints F G (Sum.inr p₂)

omit [IsAffine G.X.left] in
/-- The simultaneous projection to the two actual finite local groups. -/
def twoFinitePlaceProjection : AdelicGroupPoints F G →ₜ* (L₁ × L₂) :=
  (atPlace F G (.inr p₁)).prod (atPlace F G (.inr p₂))

omit [IsAffine G.X.left] in
/-- The subgroup of full adelic points with identity at the two designated places. -/
abbrev awayTwoFinitePlaces : Subgroup (AdelicGroupPoints F G) :=
  (twoFinitePlaceProjection F G p₁ p₂).toMonoidHom.ker

omit [IsAffine G.X.left] in
theorem mem_awayTwoFinitePlaces (x : AdelicGroupPoints F G) :
    x ∈ awayTwoFinitePlaces F G p₁ p₂ ↔
      atPlace F G (.inr p₁) x = 1 ∧ atPlace F G (.inr p₂) x = 1 :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

theorem isClosed_awayTwoFinitePlaces :
    IsClosed (awayTwoFinitePlaces F G p₁ p₂ : Set (AdelicGroupPoints F G)) :=
  isClosed_singleton.preimage (twoFinitePlaceProjection F G p₁ p₂).continuous

instance awayTwoFinitePlaces_locallyCompact [LocallyOfFiniteType G.X.hom] :
    LocallyCompactSpace (awayTwoFinitePlaces F G p₁ p₂) :=
  (isClosed_awayTwoFinitePlaces F G p₁ p₂).locallyCompactSpace

instance awayTwoFinitePlaces_sigmaCompact [LocallyOfFiniteType G.X.hom] :
    SigmaCompactSpace (awayTwoFinitePlaces F G p₁ p₂) :=
  (isClosed_awayTwoFinitePlaces F G p₁ p₂).sigmaCompactSpace

private theorem finitePlacePointInclusion_commute
    (p : FinitePlace F) (a : PlaceGroupPoints F G (.inr p))
    (x : AdelicGroupPoints F G) (hx : atPlace F G (.inr p) x = 1) :
    Commute (finitePlacePointInclusion F G p a) x := by
  apply ext_atPlace F G
  intro j
  rw [map_mul, map_mul]
  by_cases hj : j = Sum.inr p
  · subst j
    rw [hx, mul_one, one_mul]
  · rw [atPlace_finitePlacePointInclusion_of_ne F G p j hj, one_mul, mul_one]

variable (hne : p₁ ≠ p₂)

/-- Insert a pair of local points, with all other places equal to identity. -/
def twoFinitePlaceInclusion : (L₁ × L₂) →ₜ* AdelicGroupPoints F G where
  toFun x := finitePlacePointInclusion F G p₁ x.1 * finitePlacePointInclusion F G p₂ x.2
  map_one' := by simp
  map_mul' x y := by
    change finitePlacePointInclusion F G p₁ (x.1 * y.1) *
      finitePlacePointInclusion F G p₂ (x.2 * y.2) = _
    rw [map_mul, map_mul]
    exact (finitePlacePointInclusion_commute F G p₁ y.1 _ (atPlace_finitePlacePointInclusion_of_ne
      F G p₂ (.inr p₁) (fun h => hne (Sum.inr.inj h)) x.2)).mul_mul_mul_comm _ _
  continuous_toFun := ((finitePlacePointInclusion F G p₁).continuous.comp continuous_fst).mul
    ((finitePlacePointInclusion F G p₂).continuous.comp continuous_snd)

@[simp] theorem twoFinitePlaceProjection_inclusion (x : L₁ × L₂) :
    twoFinitePlaceProjection F G p₁ p₂ (twoFinitePlaceInclusion F G p₁ p₂ hne x) = x := by
  apply Prod.ext
  · change atPlace F G (.inr p₁) (finitePlacePointInclusion F G p₁ x.1 *
      finitePlacePointInclusion F G p₂ x.2) = x.1
    rw [map_mul, atPlace_finitePlacePointInclusion,
      atPlace_finitePlacePointInclusion_of_ne F G p₂ (.inr p₁) (fun h => hne (Sum.inr.inj h)), mul_one]
  · change atPlace F G (.inr p₂) (finitePlacePointInclusion F G p₁ x.1 *
      finitePlacePointInclusion F G p₂ x.2) = x.2
    rw [map_mul, atPlace_finitePlacePointInclusion,
      atPlace_finitePlacePointInclusion_of_ne F G p₁ (.inr p₂) (fun h => hne (Sum.inr.inj h).symm),
      one_mul]

theorem atPlace_twoFinitePlaceInclusion_of_ne (j : Place F)
    (h₁ : j ≠ .inr p₁) (h₂ : j ≠ .inr p₂) (x : L₁ × L₂) :
    atPlace F G j (twoFinitePlaceInclusion F G p₁ p₂ hne x) = 1 := by
  change atPlace F G j (finitePlacePointInclusion F G p₁ x.1 *
    finitePlacePointInclusion F G p₂ x.2) = 1
  rw [map_mul, atPlace_finitePlacePointInclusion_of_ne F G p₁ j h₁,
    atPlace_finitePlacePointInclusion_of_ne F G p₂ j h₂, one_mul]

theorem twoFinitePlaceInclusion_commute (x : L₁ × L₂)
    (y : awayTwoFinitePlaces F G p₁ p₂) :
    Commute (twoFinitePlaceInclusion F G p₁ p₂ hne x) (y : AdelicGroupPoints F G) := by
  obtain ⟨h₁, h₂⟩ := (mem_awayTwoFinitePlaces F G p₁ p₂ y).mp y.property
  change Commute (finitePlacePointInclusion F G p₁ x.1 * finitePlacePointInclusion F G p₂ x.2)
    (y : AdelicGroupPoints F G)
  exact (finitePlacePointInclusion_commute F G p₁ x.1 y h₁).mul_left
    (finitePlacePointInclusion_commute F G p₂ x.2 y h₂)

/-- The full adelic group is the product of the two local groups and the away subgroup. -/
def twoFinitePlaceDecomposition :
    ((L₁ × L₂) × awayTwoFinitePlaces F G p₁ p₂) ≃ₜ* AdelicGroupPoints F G :=
  splitProjectionMulHomeomorph (twoFinitePlaceProjection F G p₁ p₂)
    (twoFinitePlaceInclusion F G p₁ p₂ hne)
    (twoFinitePlaceProjection_inclusion F G p₁ p₂ hne)
    (twoFinitePlaceInclusion_commute F G p₁ p₂ hne)

@[simp] theorem twoFinitePlaceDecomposition_symm_fst (x : AdelicGroupPoints F G) :
    ((twoFinitePlaceDecomposition F G p₁ p₂ hne).symm x).1 =
      twoFinitePlaceProjection F G p₁ p₂ x := rfl

/-- The projection to the away subgroup in the full product decomposition. -/
def awayTwoFinitePlaceProjection :
    AdelicGroupPoints F G →ₜ* awayTwoFinitePlaces F G p₁ p₂ :=
  (ContinuousMonoidHom.snd _ _).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (twoFinitePlaceDecomposition F G p₁ p₂ hne).symm)

theorem atPlace_awayTwoFinitePlaceProjection_of_ne (j : Place F)
    (h₁ : j ≠ .inr p₁) (h₂ : j ≠ .inr p₂) (x : AdelicGroupPoints F G) :
    atPlace F G j (awayTwoFinitePlaceProjection F G p₁ p₂ hne x) = atPlace F G j x := by
  change atPlace F G j ((twoFinitePlaceInclusion F G p₁ p₂ hne
    (twoFinitePlaceProjection F G p₁ p₂ x))⁻¹ * x) = _
  rw [map_mul, map_inv, atPlace_twoFinitePlaceInclusion_of_ne F G p₁ p₂ hne j h₁ h₂, inv_one, one_mul]

end Langlands.TraceFormula
