import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.Global.AdelicLocalInclusion

/-! # Local factors of an adelic group-scheme automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.AdelicGroupAutomorphism

universe u

variable (F : Type u) [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private theorem adelicAut_ofPlace_eq (a : Aut G) (i : Place F) (x : PlaceGroupPoints F G i) :
    adelicAut F a (ofPlace F G i x) =
      ofPlace F G i (atPlace F G i (adelicAut F a (ofPlace F G i x))) := by
  apply ext_atPlace F G
  intro j
  by_cases hj : j = i
  · subst j
    rw [atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne F G i j hj, adelicAut_apply, atPlace_map,
      atPlace_ofPlace_of_ne F G i j hj, map_one]

/-- The action at a place is the restriction of the adelic automorphism to the actual
embedded local factor, read via its projection. -/
def localAdelicAut (a : Aut G) (i : Place F) : PlaceGroupPoints F G i ≃ₜ* PlaceGroupPoints F G i where
  toFun x := atPlace F G i (adelicAut F a (ofPlace F G i x))
  invFun x := atPlace F G i (adelicAut F a⁻¹ (ofPlace F G i x))
  left_inv x := by
    change atPlace F G i (adelicAut F a⁻¹
      (ofPlace F G i (atPlace F G i (adelicAut F a (ofPlace F G i x))))) = x
    rw [← adelicAut_ofPlace_eq F a i x]
    change atPlace F G i ((adelicAut F a).symm (adelicAut F a (ofPlace F G i x))) = x
    rw [ContinuousMulEquiv.symm_apply_apply, atPlace_ofPlace_same]
  right_inv x := by
    change atPlace F G i (adelicAut F a
      (ofPlace F G i (atPlace F G i (adelicAut F a⁻¹ (ofPlace F G i x))))) = x
    rw [← adelicAut_ofPlace_eq F a⁻¹ i x]
    change atPlace F G i (adelicAut F a ((adelicAut F a).symm (ofPlace F G i x))) = x
    rw [ContinuousMulEquiv.apply_symm_apply, atPlace_ofPlace_same]
  map_mul' x y := by simp only [map_mul]
  continuous_toFun := (atPlace F G i).continuous.comp
    ((adelicAut F a).continuous.comp (continuous_ofPlace F G i))
  continuous_invFun := (atPlace F G i).continuous.comp
    ((adelicAut F a⁻¹).continuous.comp (continuous_ofPlace F G i))

/-- Local insertion intertwines the local and adelic twists. -/
theorem adelicAut_ofPlace (a : Aut G) (i : Place F) (x : PlaceGroupPoints F G i) :
    adelicAut F a (ofPlace F G i x) = ofPlace F G i (localAdelicAut F a i x) :=
  adelicAut_ofPlace_eq F a i x

/-- Projection to any place also intertwines the twists. -/
theorem atPlace_adelicAut (a : Aut G) (i : Place F) (g : AdelicGroupPoints F G) :
    atPlace F G i (adelicAut F a g) = localAdelicAut F a i (atPlace F G i g) := by
  change atPlace F G i (adelicAut F a g) =
    atPlace F G i (adelicAut F a (ofPlace F G i (atPlace F G i g)))
  simp only [adelicAut_apply, atPlace_map, atPlace_ofPlace_same]

end Langlands.TraceFormula.AdelicGroupAutomorphism
