import Langlands.Global.AdelicFiniteFactorSplitting
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.TraceFormula.DivisionComplementCharacter
import Langlands.TraceFormula.RestrictedTensor.ProductIntegration
import Mathlib.MeasureTheory.Integral.Pi

/-! # Integration of a product at a finite block of adelic places and its complement -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (S : Finset (FinitePlace F))

local notation "Ad" => AdelicGroupPoints F G
local notation "sel" => finitePlaceSelection F S
local notation "C" => finiteFactorComplement F G sel
local notation "Gp" => fun p : FinitePlace F => PlaceGroupPoints F G (Sum.inr p)

/-- The selected tuple inserted by `insertFiniteFactors` is the product over `S.toList`
of the single-place insertions. -/
theorem insertFiniteFactors_eq_list_prod (z : ∀ p : FinitePlace F, Gp p) :
    insertFiniteFactors F G sel (fun p => z p.val) =
      (S.toList.map fun p => ofPlace F G (.inr p) (z p)).prod := by
  classical
  apply ext_atPlace F G
  intro i
  let f (p : FinitePlace F) := atPlace F G i (ofPlace F G (.inr p) (z p))
  rw [map_list_prod, List.map_map]
  change atPlace F G i (insertFiniteFactors F G sel (fun p => z p.val)) = (S.toList.map f).prod
  by_cases hi : i ∈ Set.range sel
  · obtain ⟨p, rfl⟩ := hi
    rw [atPlace_insertFiniteFactors F G sel _ p]
    have hprod := List.prod_map_eq_pow_single (l := S.toList) p.val f fun q hq _ =>
      atPlace_ofPlace_of_ne F G (.inr q) (.inr p.val) (fun h => hq (Sum.inr_injective h).symm) (z q)
    rw [hprod, List.count_eq_one_of_mem (Finset.nodup_toList S) (Finset.mem_toList.mpr p.property),
      pow_one]
    exact (atPlace_ofPlace_same F G (.inr p.val) (z p.val)).symm
  · rw [atPlace_insertFiniteFactors_of_notMem F G sel _ hi]
    symm
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact atPlace_ofPlace_of_ne F G (.inr p) i
      (fun h => hi ⟨⟨p, Finset.mem_toList.mp hp⟩, h.symm⟩) (z p)

/-- The chosen Haar measures in the finite block admit a complementary Haar measure giving
exact product integration for the original adelic Haar measure. -/
def AdelicFiniteBlockHaarStatement [LocallyOfFiniteType G.X.hom]
    (localHaar : ∀ p : S, Measure (PlaceGroupPoints F G (Sum.inr p.val)))
    (ambientHaar : Measure (AdelicGroupPoints F G))
    [∀ p, (localHaar p).IsHaarMeasure] [ambientHaar.IsHaarMeasure] : Prop :=
  ∃ complementHaar : Measure C, complementHaar.IsHaarMeasure ∧
    MeasurePreserving (finiteFactorSplitting F G sel) ((Measure.pi localHaar).prod complementHaar)
      ambientHaar ∧
    ∀ (f : Ad → ℂ) (b : C → ℂ) (a : ∀ p : S, PlaceGroupPoints F G (Sum.inr p.val) → ℂ),
      (∀ (z : ∀ p : S, PlaceGroupPoints F G (Sum.inr p.val)) (k : C),
        f (insertFiniteFactors F G sel z * k.val) = (∏ p, a p (z p)) * b k) →
      (∫ g, f g ∂ambientHaar) = (∏ p, ∫ x, a p x ∂localHaar p) * ∫ k, b k ∂complementHaar

variable [LocallyOfFiniteType G.X.hom]

/-- Use Haar uniqueness on the actual product decomposition and apply Fubini to its finite
block and its complement. -/
theorem adelicFiniteBlockHaar
    (localHaar : ∀ p : S, Measure (PlaceGroupPoints F G (Sum.inr p.val)))
    (ambientHaar : Measure (AdelicGroupPoints F G))
    [∀ p, (localHaar p).IsHaarMeasure] [ambientHaar.IsHaarMeasure] :
    AdelicFiniteBlockHaarStatement F G S localHaar ambientHaar := by
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology (C : Set Ad))
  let e := finiteFactorSplitting F G sel
  obtain ⟨complementHaar, hHaar, hmap⟩ :=
    RestrictedTensor.exists_productHaar e (Measure.pi localHaar) ambientHaar
  let : complementHaar.IsHaarMeasure := hHaar
  refine ⟨complementHaar, hHaar, ⟨e.continuous.measurable, hmap⟩, ?_⟩
  intro f b a h
  calc
    (∫ g, f g ∂ambientHaar) =
        ∫ q, f (e q) ∂(Measure.pi localHaar).prod complementHaar := by
      rw [← hmap]
      exact e.toHomeomorph.measurableEmbedding.integral_map f
    _ = ∫ q, (∏ p, a p (q.1 p)) * b q.2 ∂(Measure.pi localHaar).prod complementHaar :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => h q.1 q.2)
    _ = (∫ z, (∏ p, a p (z p)) ∂Measure.pi localHaar) * ∫ k, b k ∂complementHaar :=
      integral_prod_mul («μ» := Measure.pi localHaar) («ν» := complementHaar)
        (fun z => ∏ p, a p (z p)) b
    _ = (∏ p, ∫ x, a p x ∂localHaar p) * ∫ k, b k ∂complementHaar :=
      congrArg (fun z : ℂ => z * ∫ k, b k ∂complementHaar)
        (integral_fintype_prod_eq_prod («μ» := localHaar) a)

end Langlands.TraceFormula
