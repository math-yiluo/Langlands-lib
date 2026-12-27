import Langlands.TraceFormula.GeometricKernel.KernelFamily
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.AdelicTwistedPairingIntegrand

/-! # Radical invariance of relative Siegel indicators -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
  (T₁ p : V T)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleFinset ν hG hi
local notation "J" => Finset (characterLattice T)
local notation "PΓ" S => parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set (characterLattice T)))
local notation "Y(" R "," S ")" => RelativeCosets (F := F) (i := i) (ν := ν) (R : Set (characterLattice T)) (S : Set (characterLattice T))
local notation "F₀(" R ")" => siegelIndicator hG hi D hK hρ C R T₁ p

/-- The contribution from one lower parabolic to the relative partition. -/
def siegelBlock (R S : J) (x : A) : ℂ :=
  ∑' d : Y(R,S), (relativePartitionCoefficient hG hi D hK hρ C T₁ p R S
    (((d.out : PΓ S).val : A) * x) : ℂ)

local notation "L" => siegelBlock hG hi D hK hρ C T₁ p

/-- The diagonal block is just the projected Siegel indicator. -/
theorem siegelBlock_self (S : J) (x : A) : L S S x = (F₀(S) x : ℂ) := by
  let H := (PΓ S).subgroupOf (PΓ S)
  let e := LeftCosetSpace.mk H 1
  have he (d : Y(S,S)) : d = e := by
    refine (Quotient.out_eq d).symm.trans ?_
    exact (LeftCosetSpace.mk_eq_mk_iff H d.out 1).mpr (1 * (d.out : PΓ S)⁻¹).property
  unfold siegelBlock
  rw [tsum_eq_single e (fun d hd => (hd (he d)).elim)]
  have ht := (mem_parabolicRationalSubgroup_iff_mem_parabolicRationalImage _).mp
    (e.out : PΓ S).property
  unfold relativePartitionCoefficient
  rw [siegelIndicator_mul_left hG hi D hK hρ C T₁ p S ht]
  have hτ : ArthurRelative.tau hG hi ν D (S : Set (characterLattice T)) S
      (height hi hK hρ (((e.out : PΓ S).val : A) * x) - p) = 1 := ArthurCombinatorics.tau_self _ _
  rw [hτ,mul_one]

include hν in
set_option maxHeartbeats 1200000 in
/-- The contribution of `R` is measurable and invariant under the upper
radical as soon as the lower indicator has these properties for its own radical. -/
theorem siegelBlock_radical {R S : J} (hRS : R ⊆ S)
    (hS : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)
    (hm : Measurable fun x => (F₀(R) x : ℂ))
    (hiR : ∀ n : unipotent i ν R, ∀ x, F₀(R) (n.val * x) = F₀(R) x) :
    Measurable (L R S) ∧ ∀ n : unipotent i ν S, ∀ x, L R S (n.val * x) = L R S x := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G)
  constructor
  · unfold siegelBlock relativePartitionCoefficient
    simp only [Int.cast_mul]
    refine Measurable.tsum fun d => ?_
    exact (hm.mul (measurable_tau_relative hG hi D hK hρ _ hS p)).comp
      (measurable_const.mul measurable_id)
  intro n x
  refine tsum_congr fun d => ?_
  let a := ((d.out : PΓ S).val : A)
  have ha : a ∈ parabolic i ν S := (d.out : PΓ S).property
  let v : unipotent i ν R := ⟨a * n.val * a⁻¹,
    Idempotence.unipotentRange_le hG hi hν (show (R : Set (characterLattice T)) ⊆ S from hRS) hS _
      (parabolic_conj_mem_unipotent i ν S ha n.property)⟩
  have he : a * (n.val * x) = v.val * (a * x) := by dsimp [v]; group
  have hR : (R : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => hS (hRS ha)
  change (relativePartitionCoefficient hG hi D hK hρ C T₁ p R S (a * (n.val * x)) : ℂ) = _
  rw [he]
  unfold relativePartitionCoefficient
  rw [hiR v,Idempotence.height_radical_mul hG hi hν hK hρ hR v]

/-- Solve the relative partition for its upper indicator. -/
theorem siegelIndicator_rec (S : J)
    (hpart : ∀ x : A,
      (∀ R ∈ S.powerset, (Function.support fun d : Y(R,S) =>
        relativePartitionCoefficient hG hi D hK hρ C T₁ p R S (((d.out : PΓ S).val : A) * x)).Finite) ∧
      ∑ R ∈ S.powerset, ∑' d : Y(R,S),
        relativePartitionCoefficient hG hi D hK hρ C T₁ p R S (((d.out : PΓ S).val : A) * x) = 1)
    (x : A) : (F₀(S) x : ℂ) = 1 - ∑ R ∈ S.powerset.erase S, L R S x := by
  obtain ⟨hf,he⟩ := hpart x
  have hsum : ∑ R ∈ S.powerset, L R S x = 1 := by
    rw [← Int.cast_one (R := ℂ),← he,Int.cast_sum]
    exact Finset.sum_congr rfl fun R hR => ExpansionProof.cast_tsum_int_of_finite_support (hf R hR)
  rw [← siegelBlock_self,eq_sub_iff_add_eq]
  exact (Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))).trans hsum

include hν in
set_option maxHeartbeats 1300000 in
/-- At sufficient depth the relative partition forces measurability and
left invariance under the adelic radical, simultaneously for all standard parabolics. -/
theorem siegelIndicator_radical (hC : C.compactSubgroup = K)
    (hcov : IsSiegelCovering hG hi hK hρ C T₁)
    (hpart : IsRelativeSiegelPartition hG hi D hK hρ) :
    ∃ c : ℝ, ∀ q : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α q) →
    ∀ S ⊆ Δ, Measurable (fun x => (siegelIndicator hG hi D hK hρ C S T₁ q x : ℂ)) ∧
    ∀ n : unipotent i ν S, ∀ x, siegelIndicator hG hi D hK hρ C S T₁ q (n.val * x) =
      siegelIndicator hG hi D hK hρ C S T₁ q x := by
  obtain ⟨c,hc⟩ := hpart C T₁ hC hcov
  refine ⟨c + 1, fun q hq S => ?_⟩
  have hp := hc q fun α hα => by linarith [hq α hα]
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    have hS' : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun _ ha => (mem_simpleFinset hG hi).mp (hS ha)
    have hb (R : J) (hR : R ∈ S.powerset.erase S) := by
      have hRS := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hR)
      have hlt : R ⊂ S := ⟨hRS, fun h => Finset.ne_of_mem_erase hR (Finset.Subset.antisymm hRS h)⟩
      obtain ⟨hm,hn⟩ := ih R hlt (hRS.trans hS)
      exact siegelBlock_radical hG hi hν D hK hρ C T₁ q hRS hS' hm hn
    have he := siegelIndicator_rec hG hi D hK hρ C T₁ q S (hp S (Finset.mem_powerset.mpr hS))
    constructor
    · simp_rw [he]
      exact measurable_const.sub (Finset.measurable_sum _ fun R hR => (hb R hR).1)
    intro n x
    apply Int.cast_injective (α := ℂ)
    rw [he,he]
    exact congrArg (fun z : ℂ => 1 - z) (Finset.sum_congr rfl fun R hR => (hb R hR).2 n x)

end Langlands.TraceFormula.GeometricKernel.Adelic
