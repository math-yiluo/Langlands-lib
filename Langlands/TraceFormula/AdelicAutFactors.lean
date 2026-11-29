import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.Global.AdelicLocalInclusion
import Langlands.GroupScheme.AffinePointTopologicalGroup

/-! # The local and infinite actions of a group-scheme adelic automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.TraceFormula.AdelicGroupAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable (F : Type u) [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (a : Aut G)

/-- The automorphism of the group at an actual place induced by the scheme automorphism. -/
def placeAut (v : Place F) : PlaceGroupPoints F G v ≃ₜ* PlaceGroupPoints F G v :=
  { toHomeomorph := affinePointsIsoHomeomorph a.asIso (placeCompletion F v)
    map_mul' := affinePointsIsoHomeomorph_map_mul a.asIso (placeCompletion F v) }

/-- The induced automorphism of the whole infinite adelic factor. -/
def infiniteAut : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G :=
  { toHomeomorph := affinePointsIsoHomeomorph a.asIso (CommAlgCat.of F (InfiniteAdeleRing F))
    map_mul' := affinePointsIsoHomeomorph_map_mul a.asIso (CommAlgCat.of F (InfiniteAdeleRing F)) }

@[simp] theorem placeAut_apply (v : Place F) (x : PlaceGroupPoints F G v) :
    placeAut F a v x = G.affinePointsTarget a.asIso.hom (placeCompletion F v) x := rfl

@[simp] theorem placeAut_inv_apply (v : Place F) (x : PlaceGroupPoints F G v) :
    placeAut F a⁻¹ v x = (placeAut F a v).symm x := rfl

variable [IsAffine G.X.left]

/-- An adelic automorphism from the group scheme commutes with local projections and
inclusions, including the projection and inclusion of the whole infinite factor. -/
def AdelicAutFactorsStatement : Prop :=
  (∀ v x, atPlace F G v (adelicAut F a x) = placeAut F a v (atPlace F G v x)) ∧
  (∀ v x, adelicAut F a (ofPlace F G v x) = ofPlace F G v (placeAut F a v x)) ∧
  (∀ x, infinite F G (adelicAut F a x) = infiniteAut F a (infinite F G x)) ∧
  ∀ x, adelicAut F a (ofInfinite F G x) = ofInfinite F G (infiniteAut F a x)

theorem adelicAutFactors : AdelicAutFactorsStatement F a := by
  have hp (v : Place F) (x : AdelicGroupPoints F G) :
      atPlace F G v (adelicAut F a x) = placeAut F a v (atPlace F G v x) :=
    atPlace_map F G a.asIso.hom v x
  refine ⟨hp, ?_, ?_, map_ofInfinite (F := F) a.asIso.hom⟩
  · intro v x
    apply ext_atPlace F G
    intro w
    rw [hp]
    by_cases hw : w = v
    · subst w
      rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    · rw [atPlace_ofPlace_of_ne F G v w hw, atPlace_ofPlace_of_ne F G v w hw, map_one]
  · intro x
    exact DFunLike.congr_fun (G.affinePointsTarget_naturality a.asIso.hom
      (CommAlgCat.ofHom (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))) x

end Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open AdelicGroupAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

private local instance autFactorsGLAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance autFactorsGLSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (σ : L ≃ₐ[K] L)

local notation "W" => cyclicWeilGroup K L n
local notation "α" => unitGaloisAut K L (cyclicBaseGroup K n) σ

/-- The cyclic Galois twist preserves the actual integral subgroup at each place. -/
theorem unitGalois_placeAut_mem_localIntegralFamily (v : Place K)
    (x : PlaceGroupPoints K W v) :
    placeAut K α v x ∈ localIntegralFamily K L n v ↔ x ∈ localIntegralFamily K L n v := by
  refine ⟨fun hx => ?_, fun hx => twist_mem_localIntegralFamily K L σ n v x hx⟩
  have hm := twist_mem_localIntegralFamily K L σ⁻¹ n v (placeAut K α v x) hx
  change placeAut K (unitGaloisAut K L (cyclicBaseGroup K n) σ⁻¹) v (placeAut K α v x) ∈
    localIntegralFamily K L n v at hm
  have hi : unitGaloisAut K L (cyclicBaseGroup K n) σ⁻¹ = α⁻¹ :=
    map_inv (unitGaloisAutHom K L (cyclicBaseGroup K n)) σ
  rwa [hi, placeAut_inv_apply, ContinuousMulEquiv.symm_apply_apply] at hm

end Langlands.TraceFormula
