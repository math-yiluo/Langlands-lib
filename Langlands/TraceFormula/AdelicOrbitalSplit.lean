import Langlands.Global.AdelicFiniteSetSplit
import Langlands.TraceFormula.PiTwistedOrbitalProduct

/-!
# Adelic points split at a finite set of places, indexed by `Fin m`, with twists and unit tails

For an affine group scheme `G` over a number field `F`, a finite set `T` of places and an
enumeration `e : Fin m ≃ T`, the actual adelic points are `Π k, G(F_{e k}) × G(𝔸_F)^T`.
Endomorphisms of `G(𝔸_F)` acting place by place act componentwise.  For a family `U` of local
subgroups, the points of `G(𝔸_F)^T` lying in `U` outside `T` form a subgroup, open and compact
under explicit hypotheses, and local coset conditions outside `T` give the coset condition in
`G(𝔸_F)^T`.  See `AdelicOrbitalSplit.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

section Generic

/-- Reindexing a product of topological groups along an equivalence of index types. -/
def piCongrLeftContinuousMulEquiv {α β : Type*} {Y : β → Type*} [∀ j, Group (Y j)]
    [∀ j, TopologicalSpace (Y j)] (e : α ≃ β) : (∀ i, Y (e i)) ≃ₜ* ∀ j, Y j where
  toEquiv := Equiv.piCongrLeft _ e
  map_mul' a b := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [Equiv.piCongrLeft_apply_apply]
  continuous_toFun := (Homeomorph.piCongrLeft e).continuous
  continuous_invFun := (Homeomorph.piCongrLeft e).symm.continuous

theorem piCongrLeftContinuousMulEquiv_apply_apply {α β : Type*} {Y : β → Type*}
    [∀ j, Group (Y j)] [∀ j, TopologicalSpace (Y j)] (e : α ≃ β) (a : ∀ i, Y (e i)) (i : α) :
    piCongrLeftContinuousMulEquiv e a (e i) = a i :=
  Equiv.piCongrLeft_apply_apply _ e a i

/-- `E × id` for a topological group isomorphism `E`. -/
def prodCongrLeftContinuousMulEquiv {M N P : Type*} [Group M] [Group N] [Group P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] (E : M ≃ₜ* N) :
    (M × P) ≃ₜ* (N × P) where
  toFun p := (E p.1, p.2)
  invFun p := (E.symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by simp
  continuous_toFun := (E.continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (E.symm.continuous.comp continuous_fst).prodMk continuous_snd

end Generic

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (T : Finset (Place F)) {m : ℕ} (e : Fin m ≃ T)

/-- The splitting `G(𝔸_F) = Π_{k < m} G(F_{e k}) × G(𝔸_F)^T`. -/
def finiteSetDecompositionFin :
    ((∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T) ≃ₜ*
      AdelicGroupPoints F G :=
  (prodCongrLeftContinuousMulEquiv
    (piCongrLeftContinuousMulEquiv (Y := fun i : T => PlaceGroupPoints F G i) e)).trans
    (finiteSetDecomposition F G T)

theorem finiteSetDecompositionFin_symm_fst (x : AdelicGroupPoints F G) (k : Fin m) :
    ((finiteSetDecompositionFin F G T e).symm x).1 k = atPlace F G (e k) x := rfl

theorem finiteSetDecompositionFin_symm_snd (x : AdelicGroupPoints F G) :
    ((finiteSetDecompositionFin F G T e).symm x).2 = ((finiteSetDecomposition F G T).symm x).2 :=
  rfl

theorem atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem (x : AdelicGroupPoints F G)
    {j : Place F} (h : j ∉ T) :
    atPlace F G j (((finiteSetDecompositionFin F G T e).symm x).2 : AdelicGroupPoints F G) =
      atPlace F G j x :=
  atPlace_finiteSetDecomposition_symm_snd_of_not_mem F G T x h

theorem atPlace_finiteSetDecompositionFin_of_mem
    (p : (∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T) (k : Fin m) :
    atPlace F G (e k) (finiteSetDecompositionFin F G T e p) = p.1 k := by
  rw [← finiteSetDecompositionFin_symm_fst, ContinuousMulEquiv.symm_apply_apply]

theorem atPlace_finiteSetDecompositionFin_of_not_mem
    (p : (∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T) {j : Place F}
    (h : j ∉ T) :
    atPlace F G j (finiteSetDecompositionFin F G T e p) = atPlace F G j (p.2 : AdelicGroupPoints F G) :=
  atPlace_finiteSetDecomposition_of_not_mem F G T _ h

section Twist

variable {F G T e} (Θ : AdelicGroupPoints F G →* AdelicGroupPoints F G)
  (θloc : ∀ i : Place F, PlaceGroupPoints F G i →* PlaceGroupPoints F G i)
  (hloc : ∀ x i, atPlace F G i (Θ x) = θloc i (atPlace F G i x))

include hloc in
theorem twist_mem_awayKernel {x : AdelicGroupPoints F G} (hx : x ∈ awayKernel F G T) :
    Θ x ∈ awayKernel F G T := by
  intro i hi
  rw [hloc, hx i hi, map_one]

/-- The restriction of a placewise endomorphism to `G(𝔸_F)^T`. -/
def awayKernelTwist : awayKernel F G T →* awayKernel F G T where
  toFun x := ⟨Θ x, twist_mem_awayKernel Θ θloc hloc x.property⟩
  map_one' := Subtype.ext (map_one Θ)
  map_mul' x y := Subtype.ext (map_mul Θ (x : AdelicGroupPoints F G) y)

@[simp] theorem awayKernelTwist_coe (x : awayKernel F G T) :
    (awayKernelTwist Θ θloc hloc x : AdelicGroupPoints F G) = Θ x := rfl

theorem continuous_awayKernelTwist (hΘ : Continuous Θ) :
    Continuous (awayKernelTwist (T := T) Θ θloc hloc) :=
  (hΘ.comp continuous_subtype_val).subtype_mk _

include hloc in
/-- Placewise endomorphisms act componentwise on the splitting. -/
theorem twist_finiteSetDecompositionFin
    (p : (∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T) :
    Θ (finiteSetDecompositionFin F G T e p) =
      finiteSetDecompositionFin F G T e
        (piTwist (fun k => θloc (e k)) p.1, awayKernelTwist Θ θloc hloc p.2) := by
  apply ext_atPlace F G
  intro j
  rw [hloc]
  by_cases hj : j ∈ T
  · obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
    have hj' : j = (e k : Place F) := by rw [hk]
    subst hj'
    rw [atPlace_finiteSetDecompositionFin_of_mem, atPlace_finiteSetDecompositionFin_of_mem]
    rfl
  · rw [atPlace_finiteSetDecompositionFin_of_not_mem F G T e _ hj,
      atPlace_finiteSetDecompositionFin_of_not_mem F G T e _ hj, awayKernelTwist_coe, hloc]

end Twist

section Unit

variable {F G T} (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i))

/-- The points of `G(𝔸_F)^T` whose components outside `T` lie in `U`. -/
def awayUnitSubgroup : Subgroup (awayKernel F G T) where
  carrier := {x | ∀ i ∉ T, atPlace F G i (x : AdelicGroupPoints F G) ∈ U i}
  one_mem' i _ := by
    rw [OneMemClass.coe_one, map_one]
    exact (U i).one_mem
  mul_mem' {x y} hx hy i hi := by
    rw [Subgroup.coe_mul, map_mul]
    exact (U i).mul_mem (hx i hi) (hy i hi)
  inv_mem' {x} hx i hi := by
    rw [InvMemClass.coe_inv, map_inv]
    exact (U i).inv_mem (hx i hi)

theorem mem_awayUnitSubgroup (x : awayKernel F G T) :
    x ∈ awayUnitSubgroup U ↔ ∀ i ∉ T, atPlace F G i (x : AdelicGroupPoints F G) ∈ U i :=
  Iff.rfl

/-- The unit subgroup of `G(𝔸_F)^T` as an open subgroup, given openness of the set of adelic
points lying in `U` outside `T`. -/
def awayUnitOpenSubgroup
    (hopen : IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i}) :
    OpenSubgroup (awayKernel F G T) where
  toSubgroup := awayUnitSubgroup U
  isOpen' := hopen.preimage continuous_subtype_val

theorem isCompact_awayUnitSubgroup (huni : IsUniformlyIntegral F G U)
    (hcpt : ∀ i ∉ T, IsCompact (U i : Set (PlaceGroupPoints F G i))) :
    IsCompact (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) := by
  classical
  let U' : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i) := fun i =>
    if i ∈ T then ⊥ else U i
  have hU'ev : ∀ᶠ i in cofinite, U' i = U i := by
    filter_upwards [eventually_not_mem_finset F T] with i hi
    simp [U', hi]
  have huni' : IsUniformlyIntegral F G U' := huni.of_eventuallyEq hU'ev
  have hcpt' : ∀ i, IsCompact (U' i : Set (PlaceGroupPoints F G i)) := by
    intro i
    by_cases hi : i ∈ T
    · simp only [U', hi, ite_true, Subgroup.coe_bot]
      exact isCompact_singleton
    · simp only [U', hi, ite_false]
      exact hcpt i hi
  have hK := (huni'.compactProductLift).isCompact_coordinateSubgroup
    (fun a b h => ext_atPlace F G h) hcpt'
  have himage : ((↑) : awayKernel F G T → AdelicGroupPoints F G) ''
      (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) =
      (CoordinateCompactAssembly.coordinateSubgroup
        (fun i => (atPlace F G i : AdelicGroupPoints F G →* PlaceGroupPoints F G i)) U' :
          Set (AdelicGroupPoints F G)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, CoordinateCompactAssembly.mem_coordinateSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      by_cases hi : i ∈ T
      · simp only [U', hi, ite_true, Subgroup.mem_bot]
        exact y.property i hi
      · simp only [U', hi, ite_false]
        exact hy i hi
    · intro hx
      have hxT : x ∈ awayKernel F G T := fun i hi => by
        have := hx i
        simp only [U', hi, ite_true, Subgroup.mem_bot] at this
        exact this
      refine ⟨⟨x, hxT⟩, fun i hi => ?_, rfl⟩
      have := hx i
      simp only [U', hi, ite_false] at this
      exact this
  rw [← himage] at hK
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK

/-- Local coset conditions outside `T` glue to the coset condition in `G(𝔸_F)^T`. -/
theorem isTwistedCosetCondition_awayUnit
    (Θ : AdelicGroupPoints F G →* AdelicGroupPoints F G)
    (θloc : ∀ i : Place F, PlaceGroupPoints F G i →* PlaceGroupPoints F G i)
    (hloc : ∀ x i, atPlace F G i (Θ x) = θloc i (atPlace F G i x))
    (huni : IsUniformlyIntegral F G U) (δ : awayKernel F G T)
    (hcos : ∀ i ∉ T, IsTwistedCosetCondition (θloc i)
      (atPlace F G i (δ : AdelicGroupPoints F G)) (U i : Set (PlaceGroupPoints F G i))) :
    IsTwistedCosetCondition (awayKernelTwist Θ θloc hloc) δ
      (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) := by
  classical
  intro x hx
  have hloc' : ∀ i ∉ T, (atPlace F G i (x : AdelicGroupPoints F G))⁻¹ *
      atPlace F G i (δ : AdelicGroupPoints F G) * θloc i (atPlace F G i x) ∈ U i := by
    intro i hi
    have := hx i hi
    simpa only [Subgroup.coe_mul, InvMemClass.coe_inv, awayKernelTwist_coe, map_mul, map_inv,
      hloc] using this
  have hfac : ∀ i, ∃ k : PlaceGroupPoints F G i, (i ∈ T → k = 1) ∧ (i ∉ T → k ∈ U i ∧
      atPlace F G i (x : AdelicGroupPoints F G) * k⁻¹ ∈
        twistedCentralizer (θloc i) (atPlace F G i (δ : AdelicGroupPoints F G))) := by
    intro i
    by_cases hi : i ∈ T
    · exact ⟨1, fun _ => rfl, fun h => (h hi).elim⟩
    · obtain ⟨c, hc, k, hk, hxk⟩ := hcos i hi _ (hloc' i hi)
      refine ⟨k, fun h => (hi h).elim, fun _ => ⟨hk, ?_⟩⟩
      rw [hxk, mul_inv_cancel_right]
      exact hc
  choose kf hkf using hfac
  let U' : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i) := fun i =>
    if i ∈ T then ⊥ else U i
  have huni' : IsUniformlyIntegral F G U' := huni.of_eventuallyEq (by
    filter_upwards [eventually_not_mem_finset F T] with i hi
    simp [U', hi])
  have hkf_mem : ∀ i, kf i ∈ U' i := by
    intro i
    by_cases hi : i ∈ T
    · simp only [U', hi, ite_true, Subgroup.mem_bot]
      exact (hkf i).1 hi
    · simp only [U', hi, ite_false]
      exact ((hkf i).2 hi).1
  let kfam : ∀ i, U' i := fun i => ⟨kf i, hkf_mem i⟩
  let k : AdelicGroupPoints F G := (huni'.compactProductLift).lift kfam
  have hk_at : ∀ i, atPlace F G i k = kf i :=
    (huni'.compactProductLift).eval_lift kfam
  have hkT : k ∈ awayKernel F G T := by
    intro i hi
    rw [hk_at]
    exact (hkf i).1 hi
  let kJ : awayKernel F G T := ⟨k, hkT⟩
  have hkU : kJ ∈ awayUnitSubgroup U := by
    intro i hi
    change atPlace F G i k ∈ U i
    rw [hk_at]
    exact ((hkf i).2 hi).1
  refine ⟨x * kJ⁻¹, ?_, kJ, hkU, by group⟩
  rw [mem_twistedCentralizer]
  apply Subtype.ext
  apply ext_atPlace F G
  intro i
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, awayKernelTwist_coe, map_mul, map_inv, hloc]
  change (atPlace F G i (x : AdelicGroupPoints F G) * (atPlace F G i k)⁻¹)⁻¹ *
      atPlace F G i (δ : AdelicGroupPoints F G) *
      (θloc i (atPlace F G i (x : AdelicGroupPoints F G)) * (θloc i (atPlace F G i k))⁻¹) =
    atPlace F G i (δ : AdelicGroupPoints F G)
  rw [hk_at]
  by_cases hi : i ∈ T
  · rw [x.property i hi, (hkf i).1 hi, δ.property i hi]
    simp
  · have hc := ((hkf i).2 hi).2
    rw [mem_twistedCentralizer, map_mul, map_inv] at hc
    exact hc

end Unit

end Langlands.TraceFormula
