import Langlands.TraceFormula.AdelicOrbitalSplit
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal

/-!
# Continuity and compact support of restricted tensor products of local functions

Let `φ` on `G(𝔸_F)` be the restricted tensor product of local functions `φ_i`, `i ∈ S`, and of
the indicators of subgroups `U_i` outside `S` (`IsAdelicFactorization`).  If the set of adelic
points lying in `U_i` at every `i ∉ S` is open and the `φ_i` are continuous, then `φ` is
continuous.  If the `φ_i` have compact support, the `U_i` are compact and the family is
uniformly integral, then `φ` has compact support.  See `AdelicFactorizationTopology.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable (F : Type u) [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (S : Finset (Place F)) (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i))

/-- The adelic points lying in `U_i` at every place outside `S`, as a subgroup. -/
def awayUnitAdelicSubgroup : Subgroup (AdelicGroupPoints F G) where
  carrier := {x | ∀ i ∉ S, atPlace F G i x ∈ U i}
  one_mem' i _ := by
    rw [map_one]
    exact (U i).one_mem
  mul_mem' {x y} hx hy i hi := by
    rw [map_mul]
    exact (U i).mul_mem (hx i hi) (hy i hi)
  inv_mem' {x} hx i hi := by
    rw [map_inv]
    exact (U i).inv_mem (hx i hi)

omit [IsAffine G.X.left] in
/-- Translation by a point trivial outside `S` translates the factors at `S`. -/
theorem IsAdelicFactorization.mul_left {φloc ψloc : ∀ i, PlaceGroupPoints F G i → ℂ}
    {φ : AdelicGroupPoints F G → ℂ} {a : AdelicGroupPoints F G}
    (hφ : IsAdelicFactorization F S φloc U φ)
    (ha : ∀ i ∉ S, atPlace F G i a = 1)
    (hψ : ∀ i ∈ S, ∀ x, ψloc i x = φloc i (atPlace F G i a * x)) :
    IsAdelicFactorization F S ψloc U (fun x => φ (a * x)) := by
  classical
  intro x
  let V : Set (AdelicGroupPoints F G) := {y | ∀ i ∉ S, atPlace F G i y ∈ U i}
  have hmem : a * x ∈ V ↔ x ∈ V := by
    change (∀ i ∉ S, atPlace F G i (a * x) ∈ U i) ↔ ∀ i ∉ S, atPlace F G i x ∈ U i
    exact forall_congr' fun i => imp_congr_right fun hi => by rw [map_mul, ha i hi, one_mul]
  change φ (a * x) = V.indicator (fun y => ∏ i ∈ S, ψloc i (atPlace F G i y)) x
  rw [show φ (a * x) = V.indicator (fun y => ∏ i ∈ S, φloc i (atPlace F G i y)) (a * x) from hφ _]
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i hi => by rw [hψ i hi, map_mul]
  · rw [Set.indicator_of_notMem (fun h => hx (hmem.mp h)), Set.indicator_of_notMem hx]

theorem continuous_of_isAdelicFactorization
    (hopen : IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ S, atPlace F G i x ∈ U i})
    (φloc : (i : Place F) → PlaceGroupPoints F G i → ℂ) (hc : ∀ i ∈ S, Continuous (φloc i))
    (φ : AdelicGroupPoints F G → ℂ) (hφ : IsAdelicFactorization F S φloc U φ) :
    Continuous φ := by
  have hV : IsClopen (awayUnitAdelicSubgroup F S U : Set (AdelicGroupPoints F G)) :=
    ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
  have hg : Continuous (fun y : AdelicGroupPoints F G => ∏ i ∈ S, φloc i (atPlace F G i y)) :=
    continuous_finsetProd _ fun i hi => (hc i hi).comp (atPlace F G i).continuous
  have heq : φ = (awayUnitAdelicSubgroup F S U : Set (AdelicGroupPoints F G)).indicator
      (fun y => ∏ i ∈ S, φloc i (atPlace F G i y)) := funext hφ
  rw [heq]
  exact continuous_indicator (by rw [hV.frontier_eq]; simp) hg.continuousOn

theorem hasCompactSupport_of_isAdelicFactorization (huni : IsUniformlyIntegral F G U)
    (hUc : ∀ i ∉ S, IsCompact (U i : Set (PlaceGroupPoints F G i)))
    (φloc : (i : Place F) → PlaceGroupPoints F G i → ℂ)
    (hcs : ∀ i ∈ S, HasCompactSupport (φloc i))
    (φ : AdelicGroupPoints F G → ℂ) (hφ : IsAdelicFactorization F S φloc U φ) :
    HasCompactSupport φ := by
  let D := finiteSetDecomposition F G S
  let C : Set (AdelicGroupPoints F G) := D '' (Set.pi Set.univ
    (fun i : S => tsupport (φloc i)) ×ˢ (awayUnitSubgroup (T := S) U : Set (awayKernel F G S)))
  have hC : IsCompact C := by
    refine IsCompact.image (IsCompact.prod ?_ (isCompact_awayUnitSubgroup U huni hUc))
      D.continuous
    exact isCompact_univ_pi fun i => hcs i i.property
  refine HasCompactSupport.intro hC fun x hx => ?_
  rw [hφ x]
  by_contra hne
  apply hx
  have hmem : x ∈ {y : AdelicGroupPoints F G | ∀ i ∉ S, atPlace F G i y ∈ U i} := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  rw [Set.indicator_of_mem hmem] at hne
  refine ⟨D.symm x, ⟨?_, ?_⟩, D.apply_symm_apply x⟩
  · intro i _
    apply subset_tsupport
    rw [Function.mem_support, finiteSetDecomposition_symm_fst]
    intro h0
    exact hne (Finset.prod_eq_zero i.property h0)
  · intro j hj
    rw [atPlace_finiteSetDecomposition_symm_snd_of_not_mem F G S x hj]
    exact hmem j hj

end Langlands.TraceFormula
