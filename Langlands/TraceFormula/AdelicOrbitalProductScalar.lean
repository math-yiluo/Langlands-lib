import Langlands.TraceFormula.GeneralLinearBaseChangeFullMatching
import Langlands.TraceFormula.AdelicCharacterSplit
import Langlands.TraceFormula.SplitOrbitalProductScalar

/-! # The ordinary adelic orbital product at a finite level -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism

universe u

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

variable {K : Type u} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {U : ∀ i, Subgroup (PlaceGroupPoints K G i)} {S : Finset (Place K)}
  (NH : AdelicHaarFactors K G U S) {n : ℕ} (d : Fin n ≃ S)

local notation "X" => AdelicGroupPoints K G
local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

set_option maxHeartbeats 1500000 in
/-- For an adelic point with commutative local centralizers and an
integral tail satisfying the ordinary coset condition, its orbital
integral on every factored test is the product of the local orbital
integrals times one positive scalar. -/
def AdelicOrbitalProductScalarStatement : Prop :=
  ∀ [(Measure.haar : Measure X).IsMulRightInvariant]
    (r : X),
    let CFull := C[r]
    let Cloc (i : Place K) := C[atPlace K G i r]
    (∀ i, ∀ x y : Cloc i, x * y = y * x) →
    (∀ i ∉ S, atPlace K G i r ∈ U i ∧
      IsTwistedCosetCondition (MonoidHom.id _) (atPlace K G i r) (U i : Set _)) →
    ∀ (μX : Measure X) (s : ℝ≥0), 0 < s → μX = s • (Measure.haar : Measure X) →
    ∀ (M : Measure CFull) [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient CFull)), IsCompatible CFull μX M ν →
    ∃ (μi : ∀ i, Measure (Cloc (d i)))
      (_ : ∀ i, (μi i).IsHaarMeasure) (hr : ∀ i, (μi i).IsMulRightInvariant)
      (νi : ∀ i, Measure (LeftQuotient (Cloc (d i)))) (c : ℝ),
      letI := hr
      (∀ i, IsCompatible (Cloc (d i)) (NH.localMeasure (d i)) (μi i) (νi i)) ∧ 0 < c ∧
      ∀ (floc : ∀ i, PlaceGroupPoints K G i → ℂ) (f : X → ℂ),
        IsAdelicFactorization K S floc U f →
        orbitalIntegral r ν f =
          (c : ℂ) * ∏ i, orbitalIntegral (atPlace K G (d i) r) (νi i) (floc (d i))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Decompose at the chosen level and use normalized Haar measure on the
away group. The assumed coset condition gives a positive tail mass. -/
theorem adelicOrbitalProductScalar : AdelicOrbitalProductScalarStatement NH d := by
  intro _ r _ _ hcomm htail μX s hs hμ M _ _ _ ν hν
  classical
  let D := finiteSetDecompositionFin K G S d
  let rJ := (D.symm r).2
  let hSS : S ⊆ S := Finset.Subset.rfl
  let UJ := awayUnitOpenSubgroup (T := S) U (NH.away_unit_open S)
  let μJ := NH.tailMeasure hSS
  have : μJ.IsHaarMeasure := inferInstanceAs (NH.tailMeasure hSS).IsHaarMeasure
  have : μJ.IsMulRightInvariant := NH.tail_rightInvariant hSS
  have hUJ : IsCompact (UJ : Set (awayKernel K G S)) :=
    isCompact_awayUnitSubgroup U NH.uniformlyIntegral NH.unit_compact
  have hrJ : rJ ∈ UJ := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G S d r hi]
    exact (htail i hi).1
  have hcJ : IsTwistedCosetCondition (MonoidHom.id _) rJ (UJ : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ (MonoidHom.id _) (fun _ => MonoidHom.id _)
      (fun _ _ => rfl) NH.uniformlyIntegral rJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G S d r hi]
    exact (htail i hi).2
  let Cᵢ (i : Fin n) := C[(D.symm r).1 i]
  let CJ := C[rJ]
  have : ∀ i, LocallyCompactSpace (Cᵢ i) := fun i =>
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (atPlace K G (d i) r)).locallyCompactSpace
  have : LocallyCompactSpace CJ :=
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id rJ).locallyCompactSpace
  let μi : ∀ i, Measure (Cᵢ i) := fun _ => Measure.haar
  let μCJ : Measure CJ := Measure.haar
  have hH : ∀ i, (μi i).IsHaarMeasure := fun i => inferInstanceAs (Measure.haar : Measure (Cᵢ i)).IsHaarMeasure
  have hR : ∀ i, (μi i).IsMulRightInvariant :=
    fun i => isMulRightInvariant_of_forall_mul_comm (μi i) (hcomm (d i))
  let _ : ∀ i, (μi i).IsHaarMeasure := hH
  let _ : ∀ i, (μi i).IsMulRightInvariant := hR
  have : μCJ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure CJ).IsHaarMeasure
  have : μCJ.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm μCJ
    (splitTailCentralizer_mul_comm (d := d) (MonoidHom.id _) (fun _ => MonoidHom.id _)
      (fun _ _ => rfl) r
      (centralizerAtPlace_mul_comm (MonoidHom.id _) (fun _ => MonoidHom.id _) (fun _ _ => rfl) hcomm))
  have hμX :
      μX = (s * NH.scalar) • Measure.map D ((Measure.pi fun k => NH.localMeasure (d k)).prod μJ) := by
    rw [hμ, NH.ambient_eq_smul hSS d, smul_smul]
    rfl
  have : ∀ k, (NH.localMeasure (d k)).IsHaarMeasure := fun k => NH.local_isHaar (d k)
  have : ∀ k, (NH.localMeasure (d k)).IsMulRightInvariant := fun k => NH.local_rightInvariant (d k)
  obtain ⟨νi, c, hνi, hc, hOrb⟩ := splitOrbitalProductScalar D r
    (fun k => NH.localMeasure (d k)) μi μJ μCJ UJ hUJ hrJ hcJ
      μX (s * NH.scalar) (mul_pos hs NH.scalar_pos) hμX M ν hν
  refine ⟨μi, hH, hR, νi, c, hνi, hc, ?_⟩
  intro floc f hf
  have hf' := splitProductFunction_eq_of_factorization d hSS hf (f' := floc) (fun _ _ => rfl)
    (fun _ hi hn => (hn hi).elim)
  exact hf' ▸ hOrb (fun k => floc (d k))

end Langlands.TraceFormula
