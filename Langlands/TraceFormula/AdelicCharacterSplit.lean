import Langlands.TraceFormula.GeneralLinearBaseChangeFullMatching
import Langlands.TraceFormula.WeightedOrbitalFullFactor

/-!
# Splitting adelic characters and centralizers at a finite set of places

Generic lemmas for comparing orbital integrals on adelic groups through the splitting
`G(𝔸_F) = ∏_{k} G(F_{e k}) × G(𝔸_F)^T` of `finiteSetDecompositionFin`:

* a character `ω` of `G(𝔸_F)` with values in a commutative group is the product of its
  restrictions to the factors at `T` and of its value on the component in `G(𝔸_F)^T`
  (`map_finiteSetDecompositionFin`);
* the factor at a place, inserted into `G(𝔸_F)`, is `ofPlace` (`finiteSetDecompositionFin_mulSingle`);
* commutativity of the full centralizer descends to the centralizer in `G(𝔸_F)^T`, and the
  boxes of centralizer elements with prescribed components are measurable and described place
  by place.

See `AdelicCharacterSplit.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GeneralLinearGroup Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

section FiniteSplit

variable {K : Type u} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  {T : Finset (Place K)} {m : ℕ} (d : Fin m ≃ T)

/-- The factor at the place `d k`, inserted through the splitting, is the local inclusion. -/
theorem finiteSetDecompositionFin_mulSingle (k : Fin m) (y : PlaceGroupPoints K G (d k)) :
    finiteSetDecompositionFin K G T d (Pi.mulSingle k y, 1) = ofPlace K G (d k) y := by
  let : DecidableEq (Place K) := Classical.decEq _
  apply ext_atPlace K G
  intro j
  by_cases hj : j ∈ T
  · obtain ⟨k', hk'⟩ := d.surjective ⟨j, hj⟩
    have hj' : j = d k' := congrArg Subtype.val hk'.symm
    subst hj'
    rw [atPlace_finiteSetDecompositionFin_of_mem, atPlace_ofPlace]
    by_cases hkk : k' = k
    · subst hkk
      simp
    · have hne : ((d k' : T) : Place K) ≠ d k := fun h => hkk (d.injective (Subtype.ext h))
      change (Pi.mulSingle (M := fun k : Fin m => PlaceGroupPoints K G (d k)) k y) k' = _
      rw [Pi.mulSingle_eq_of_ne hkk]
      exact (Pi.mulSingle_eq_of_ne hne y).symm
  · rw [atPlace_finiteSetDecompositionFin_of_not_mem _ _ _ _ _ hj, atPlace_ofPlace]
    have hne : j ≠ d k := fun h => hj (h ▸ (d k).property)
    refine Eq.trans ?_ (Pi.mulSingle_eq_of_ne hne y).symm
    change atPlace K G j ((1 : awayKernel K G T) : AdelicGroupPoints K G) = 1
    rw [OneMemClass.coe_one, map_one]

/-- The component in `G(𝔸_F)^T`, inserted through the splitting, is itself. -/
theorem finiteSetDecompositionFin_one_left (y : awayKernel K G T) :
    finiteSetDecompositionFin K G T d (1, y) = (y : AdelicGroupPoints K G) := by
  apply ext_atPlace K G
  intro j
  by_cases hj : j ∈ T
  · obtain ⟨k', hk'⟩ := d.surjective ⟨j, hj⟩
    have hj' : j = d k' := congrArg Subtype.val hk'.symm
    subst hj'
    rw [atPlace_finiteSetDecompositionFin_of_mem]
    exact (y.property _ (d k').property).symm
  · rw [atPlace_finiteSetDecompositionFin_of_not_mem _ _ _ _ _ hj]

/-- A character with values in a commutative group splits along the decomposition. -/
theorem map_finiteSetDecompositionFin {C : Type*} [CommGroup C]
    (ω : AdelicGroupPoints K G →* C)
    (p : (∀ k : Fin m, PlaceGroupPoints K G (d k)) × awayKernel K G T) :
    ω (finiteSetDecompositionFin K G T d p) =
      (∏ k, ω (ofPlace K G (d k) (p.1 k))) * ω (p.2 : AdelicGroupPoints K G) := by
  classical
  let D := finiteSetDecompositionFin K G T d
  have hsplit : p = (p.1, 1) * (1, p.2) := by
    ext <;> simp
  have h2 : D (1, p.2) = (p.2 : AdelicGroupPoints K G) := by
    apply ext_atPlace K G
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨k', hk'⟩ := d.surjective ⟨j, hj⟩
      have hj' : j = d k' := congrArg Subtype.val hk'.symm
      subst hj'
      rw [atPlace_finiteSetDecompositionFin_of_mem]
      exact (p.2.property _ (d k').property).symm
    · rw [atPlace_finiteSetDecompositionFin_of_not_mem _ _ _ _ _ hj]
  let χ : (∀ k : Fin m, PlaceGroupPoints K G (d k)) →* C :=
    (ω.comp D.toMonoidHom).comp (MonoidHom.inl _ _)
  have h1 : χ p.1 = ∏ k, ω (ofPlace K G (d k) (p.1 k)) := by
    have hp := congrArg χ (Finset.noncommProd_mulSingle p.1)
    rw [← hp, Finset.map_noncommProd, Finset.noncommProd_eq_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    change ω (D (Pi.mulSingle k (p.1 k), 1)) = _
    rw [finiteSetDecompositionFin_mulSingle]
  calc ω (D p) = ω (D ((p.1, 1) * (1, p.2))) := by rw [← hsplit]
    _ = χ p.1 * ω (D (1, p.2)) := by rw [map_mul, map_mul]; rfl
    _ = _ := by rw [h1, h2]

/-- An element of the centralizer of the component of `q` in `G(𝔸_F)^T` centralizes `q`. -/
theorem mem_centralizer_of_mem_tail (q : AdelicGroupPoints K G) (c : awayKernel K G T)
    (hc : c ∈ twistedCentralizer (MonoidHom.id (awayKernel K G T))
      ((finiteSetDecompositionFin K G T d).symm q).2) :
    (c : AdelicGroupPoints K G) ∈ twistedCentralizer (MonoidHom.id (AdelicGroupPoints K G)) q := by
  let D := finiteSetDecompositionFin K G T d
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hc ⊢
  have hq : q = D (D.symm q) := (D.apply_symm_apply q).symm
  rw [← finiteSetDecompositionFin_one_left d c, hq, ← map_mul, ← map_mul]
  congr 1
  ext1
  · simp
  · exact hc

/-- A weighted orbital integral at `q` of a function split at `T`, with a unit indicator in
`G(𝔸_F)^T`, as the ordinary orbital integral of the split function whose factors are the
orbit-weighted local functions (scaled by constants of product `1`), when the component of `q` in
`G(𝔸_F)^T` satisfies the coset condition and `ω` is trivial on the unit subgroup there. -/
theorem weightedOrbitalIntegral_eq_split (U : ∀ i, Subgroup (PlaceGroupPoints K G i))
    (ω : AdelicGroupPoints K G →* Circle) (q : AdelicGroupPoints K G)
    (hωq : ∀ c ∈ twistedCentralizer (MonoidHom.id (AdelicGroupPoints K G)) q, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (AdelicGroupPoints K G)) q))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (AdelicGroupPoints K G)) q)))
    (φloc : ∀ k, PlaceGroupPoints K G (d k) → ℂ) (φ : AdelicGroupPoints K G → ℂ)
    (hφ : φ = splitProductFunction (finiteSetDecompositionFin K G T d) φloc
      (awayUnitSubgroup (T := T) U : Set (awayKernel K G T)))
    (c : Fin m → ℂ) (hc : ∏ k, c k = 1)
    (hcos : IsTwistedCosetCondition (MonoidHom.id (awayKernel K G T))
      ((finiteSetDecompositionFin K G T d).symm q).2
      (awayUnitSubgroup (T := T) U : Set (awayKernel K G T)))
    (hωU : ∀ u ∈ awayUnitSubgroup (T := T) U, ω (u : AdelicGroupPoints K G) = 1)
    (hωk : ∀ k, ∀ y ∈ twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (d k)))
      (atPlace K G (d k) q), ω (ofPlace K G (d k) y) = 1) :
    weightedOrbitalIntegral ω q hωq ν φ =
      orbitalIntegral q ν (splitProductFunction (finiteSetDecompositionFin K G T d)
        (fun k g => c k * orbitWeight (ω.comp (ofPlace K G (d k))) (atPlace K G (d k) q)
          (φloc k) g)
        (awayUnitSubgroup (T := T) U : Set (awayKernel K G T))) := by
  classical
  let D := finiteSetDecompositionFin K G T d
  rw [weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight]
  apply orbitalIntegral_congr_conj
  intro x
  rw [orbitWeight_conj ω q hωq φ x, hφ]
  have hcomp : D.symm (x⁻¹ * q * x) = (D.symm x)⁻¹ * D.symm q * D.symm x := by
    rw [map_mul, map_mul, map_inv]
  have hω_split : (ω x : ℂ) =
      (∏ k, (ω (ofPlace K G (d k) ((D.symm x).1 k)) : ℂ)) * (ω ((D.symm x).2 : AdelicGroupPoints K G) : ℂ) := by
    conv_lhs => rw [← D.apply_symm_apply x]
    rw [map_finiteSetDecompositionFin d ω (D.symm x), Circle.coe_mul]
    congr 1
    exact map_prod Circle.coeHom _ _
  unfold splitProductFunction
  rw [hcomp]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply]
  have hloc : ∀ k, orbitWeight (ω.comp (ofPlace K G (d k))) (atPlace K G (d k) q) (φloc k)
      (((D.symm x).1 k)⁻¹ * (D.symm q).1 k * (D.symm x).1 k) =
      (ω (ofPlace K G (d k) ((D.symm x).1 k)) : ℂ) *
        φloc k (((D.symm x).1 k)⁻¹ * (D.symm q).1 k * (D.symm x).1 k) := by
    intro k
    have hq : (D.symm q).1 k = atPlace K G (d k) q := rfl
    rw [hq]
    exact orbitWeight_conj _ _ (fun y hy => hωk k y hy) _ _
  simp only [hloc]
  by_cases hU : ((D.symm x).2)⁻¹ * (D.symm q).2 * (D.symm x).2 ∈
      (awayUnitSubgroup (T := T) U : Set (awayKernel K G T))
  · rw [Set.indicator_of_mem hU, mul_one, mul_one, hω_split]
    obtain ⟨c', hc', u, hu, hcu⟩ := hcos (D.symm x).2 hU
    have hJ : (ω ((D.symm x).2 : AdelicGroupPoints K G) : ℂ) = 1 := by
      rw [hcu, Subgroup.coe_mul, map_mul, hωq _ (mem_centralizer_of_mem_tail d q c' hc'),
        hωU u hu, mul_one]
      rfl
    rw [hJ, mul_one]
    simp only [← mul_assoc]
    simp only [Finset.prod_mul_distrib, hc, one_mul]
  · rw [Set.indicator_of_notMem hU, mul_zero, mul_zero, mul_zero]

end FiniteSplit

section FiniteSplitCentralizers

variable {K : Type u} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  {T : Finset (Place K)} {m : ℕ} (d : Fin m ≃ T)


variable (Θ : AdelicGroupPoints K G →* AdelicGroupPoints K G)
  (θ : ∀ i, PlaceGroupPoints K G i →* PlaceGroupPoints K G i)
  (hΘ : ∀ x i, atPlace K G i (Θ x) = θ i (atPlace K G i x)) (δ : AdelicGroupPoints K G)

local notation "D" => finiteSetDecompositionFin K G T d
local notation "θJ" => awayKernelTwist (T := T) Θ θ hΘ
set_option quotPrecheck false in
local notation "δJ" => ((D).symm δ).2
local notation "hsplit" => twist_finiteSetDecompositionFin (e := d) Θ θ hΘ
local notation "C" => twistedCentralizer Θ δ
local notation "CJ" => twistedCentralizer θJ δJ

set_option maxHeartbeats 1500000 in
/-- Commutativity of the full centralizer descends to the tail centralizer. -/
theorem splitTailCentralizer_mul_comm (hcomm : ∀ c d : C, c * d = d * c) (a b : CJ) :
    a * b = b * a := by
  let P := twistedCentralizerProductEquiv D (piTwist fun k => θ (d k)) θJ Θ hsplit δ
  let lift : CJ →* C := P.toMonoidHom.comp
    { toFun := fun c => ⟨(1, c.val), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, c.property⟩⟩
      map_one' := rfl
      map_mul' := fun c b => Subtype.ext (Prod.ext (one_mul _).symm rfl) }
  have hInj : Function.Injective lift := by
    intro c b h
    apply Subtype.ext
    exact congrArg (fun p => p.val.2) (P.injective h)
  apply hInj
  rw [map_mul, map_mul]
  exact hcomm _ _

set_option maxHeartbeats 1500000 in
theorem mem_splitCentralizerBox_atPlace'
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) (c : C) :
    c ∈ splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (awayUnitSubgroup (T := T) U : Set _)) ↔
    (∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧ ∀ i ∉ T, atPlace K G i c.val ∈ U i := by
  change ((∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧
    ((D).symm c.val).2 ∈ awayUnitSubgroup U) ↔ _
  rw [mem_awayUnitSubgroup]
  exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G T d c.val hi]

set_option maxHeartbeats 1500000 in
theorem measurableSet_splitCentralizerBox_awayUnit' [LocallyOfFiniteType G.X.hom]
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (hB : ∀ k, MeasurableSet (B k)) (U : OpenSubgroup (awayKernel K G T)) :
    MeasurableSet (splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (U : Set _))) := by
  have heq : splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (U : Set _)) =
      (⋂ k, (fun c : C => splitCentralizerEval D (fun j => θ (d j)) θJ Θ hsplit δ c k) ⁻¹' B k) ∩
        (fun c : C => ((D).symm c.val).2) ⁻¹' (U : Set (awayKernel K G T)) := by
    ext c
    simp only [splitCentralizerBox, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    apply (hB k).preimage
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact (atPlace K G (d k)).continuous.comp continuous_subtype_val
  · exact U.isOpen.measurableSet.preimage (continuous_snd.comp
      ((D).symm.continuous.comp continuous_subtype_val)).measurable

end FiniteSplitCentralizers

end Langlands.TraceFormula
