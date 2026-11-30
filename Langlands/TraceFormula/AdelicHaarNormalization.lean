import Langlands.TraceFormula.AdelicSplitMeasure
import Langlands.TraceFormula.SplitOrbitalMatching
import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.Representation.RankinSelberg.Measures

/-! # Normalization of adelic Haar measure at finitely many places -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.RankinSelberg

namespace Langlands.TraceFormula

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (U : ∀ i, Subgroup (PlaceGroupPoints F G i))

/-- Haar measure on the complement of `T`, giving its compact open integral subgroup mass one. -/
def normalizedAdelicTailHaar (T : Finset (Place F))
    (hopen : IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i})
    (huni : IsUniformlyIntegral F G U)
    (hcompact : ∀ i ∉ T, IsCompact (U i : Set (PlaceGroupPoints F G i))) :
    Measure (awayKernel F G T) :=
  normalizedCompactOpenHaar (awayUnitOpenSubgroup U hopen)
    (isCompact_awayUnitSubgroup U huni hcompact)

instance normalizedAdelicTailHaar_isHaar (T : Finset (Place F))
    (hopen : IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i})
    (huni : IsUniformlyIntegral F G U)
    (hcompact : ∀ i ∉ T, IsCompact (U i : Set (PlaceGroupPoints F G i))) :
    (normalizedAdelicTailHaar F G U T hopen huni hcompact).IsHaarMeasure :=
  normalizedCompactOpenHaar_isHaar _ _

omit [LocallyOfFiniteType G.X.hom] in
@[simp] theorem normalizedAdelicTailHaar_unit (T : Finset (Place F))
    (hopen : IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i})
    (huni : IsUniformlyIntegral F G U)
    (hcompact : ∀ i ∉ T, IsCompact (U i : Set (PlaceGroupPoints F G i))) :
    normalizedAdelicTailHaar F G U T hopen huni hcompact
      (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) = 1 :=
  normalizedCompactOpenHaar_self _ _

omit U in
/-- The scalar comparing ambient Haar with the product at the original finite set. -/
def splitHaarScalar (S : Finset (Place F)) {m : ℕ} (e : Fin m ≃ S)
    (mLocal : ∀ i, Measure (PlaceGroupPoints F G i)) [∀ i, (mLocal i).IsHaarMeasure]
    (mTail : Measure (awayKernel F G S)) [mTail.IsHaarMeasure] : ℝ≥0 :=
  haarScalarFactor (haar : Measure (AdelicGroupPoints F G))
    (splitProductMeasure F G S e (fun j => mLocal (e j)) mTail)

omit U in
theorem splitHaarScalar_pos (S : Finset (Place F)) {m : ℕ} (e : Fin m ≃ S)
    (mLocal : ∀ i, Measure (PlaceGroupPoints F G i)) [∀ i, (mLocal i).IsHaarMeasure]
    (mTail : Measure (awayKernel F G S)) [mTail.IsHaarMeasure] :
    0 < splitHaarScalar F G S e mLocal mTail :=
  haarScalarFactor_pos_of_isHaarMeasure _ _

omit U in
theorem ambientHaar_eq_smul_splitProductMeasure (S : Finset (Place F)) {m : ℕ} (e : Fin m ≃ S)
    (mLocal : ∀ i, Measure (PlaceGroupPoints F G i)) [∀ i, (mLocal i).IsHaarMeasure]
    (mTail : Measure (awayKernel F G S)) [mTail.IsHaarMeasure] :
    (haar : Measure (AdelicGroupPoints F G)) = splitHaarScalar F G S e mLocal mTail •
      splitProductMeasure F G S e (fun j => mLocal (e j)) mTail :=
  isMulLeftInvariant_eq_smul _ _

omit U in
/-- The factors of a split Haar product inherit right invariance from ambient Haar. -/
theorem splitProductMeasure_rightInvariant_factors (T : Finset (Place F)) {m : ℕ}
    (e : Fin m ≃ T) (mLocal : ∀ j, Measure (PlaceGroupPoints F G (e j)))
    [∀ j, (mLocal j).IsHaarMeasure] (mTail : Measure (awayKernel F G T)) [mTail.IsHaarMeasure]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant] :
    (∀ j, (mLocal j).IsMulRightInvariant) ∧ mTail.IsMulRightInvariant := by
  classical
  let D := finiteSetDecompositionFin F G T e
  have hprod : ((Measure.pi mLocal).prod mTail).IsMulRightInvariant :=
    isMulRightInvariant_of_continuousMulEquiv D haar _
  obtain ⟨V, hVc, hVn⟩ := exists_compact_mem_nhds (1 : awayKernel F G T)
  have hV0 := (measure_pos_of_mem_nhds mTail hVn).ne'
  have hVtop : mTail V ≠ ∞ := hVc.measure_lt_top.ne
  have hpi : (Measure.pi mLocal).IsMulRightInvariant :=
    isMulRightInvariant_fst_of_prod _ _ V hVc.isClosed.measurableSet hV0 hVtop
  have hboxes : ∀ j, ∃ B : Set (PlaceGroupPoints F G (e j)), IsCompact B ∧ B ∈ 𝓝 1 :=
    fun _ => exists_compact_mem_nhds _
  choose B hBc hBn using hboxes
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j => (hBc j).isClosed.measurableSet
  have hB0 : ∀ j, mLocal j (B j) ≠ 0 := fun j => (measure_pos_of_mem_nhds _ (hBn j)).ne'
  have hBtop : ∀ j, mLocal j (B j) ≠ ∞ := fun j => (hBc j).measure_lt_top.ne
  refine ⟨isMulRightInvariant_of_pi _ B hBmeas hB0 hBtop, ?_⟩
  refine isMulRightInvariant_snd_of_prod (Measure.pi mLocal) mTail (Set.pi Set.univ B)
    (MeasurableSet.univ_pi hBmeas) ?_ ?_
  · rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
    exact fun j _ => hB0 j
  · rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun j _ => hBtop j

/-- Local Haar measures that give the integral subgroups outside `S` volume one, with the
topological data for normalizing Haar on the adelic complement of any enlargement of `S`. -/
structure AdelicHaarFactors (S : Finset (Place F)) where
  localMeasure : ∀ i, Measure (PlaceGroupPoints F G i)
  local_isHaar : ∀ i, (localMeasure i).IsHaarMeasure
  unit_open : ∀ i, IsOpen (U i : Set (PlaceGroupPoints F G i))
  unit_compact : ∀ i ∉ S, IsCompact (U i : Set (PlaceGroupPoints F G i))
  unit_volume : ∀ i ∉ S, localMeasure i (U i) = 1
  uniformlyIntegral : IsUniformlyIntegral F G U
  away_unit_open : ∀ T : Finset (Place F),
    IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i}

namespace AdelicHaarFactors

open Classical in
/-- Extend the prescribed measures at `S` using normalized compact open Haar outside `S`. -/
def ofLocalMeasures (S : Finset (Place F))
    (mLocal : ∀ i, Measure (PlaceGroupPoints F G i))
    (hHaar : ∀ i ∈ S, (mLocal i).IsHaarMeasure)
    (hopen : ∀ i, IsOpen (U i : Set (PlaceGroupPoints F G i)))
    (hcompact : ∀ i ∉ S, IsCompact (U i : Set (PlaceGroupPoints F G i)))
    (huni : IsUniformlyIntegral F G U) (haway : ∀ T : Finset (Place F),
      IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i}) :
    AdelicHaarFactors F G U S where
  localMeasure i :=
    if hi : i ∈ S then mLocal i
    else normalizedCompactOpenHaar ⟨U i, hopen i⟩ (hcompact i hi)
  local_isHaar i := by
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact hHaar i hi
    · rw [dite_eq_right hi]
      exact normalizedCompactOpenHaar_isHaar _ _
  unit_open := hopen
  unit_compact := hcompact
  unit_volume i hi := by
    rw [dite_eq_right hi]
    exact normalizedCompactOpenHaar_self _ _
  uniformlyIntegral := huni
  away_unit_open := haway

omit [LocallyOfFiniteType G.X.hom] in
theorem ofLocalMeasures_localMeasure_of_mem (S : Finset (Place F))
    (mLocal : ∀ i, Measure (PlaceGroupPoints F G i))
    (hHaar : ∀ i ∈ S, (mLocal i).IsHaarMeasure)
    (hopen : ∀ i, IsOpen (U i : Set (PlaceGroupPoints F G i)))
    (hcompact : ∀ i ∉ S, IsCompact (U i : Set (PlaceGroupPoints F G i)))
    (huni : IsUniformlyIntegral F G U) (haway : ∀ T : Finset (Place F),
      IsOpen {x : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i x ∈ U i})
    {i : Place F} (hi : i ∈ S) :
    (ofLocalMeasures F G U S mLocal hHaar hopen hcompact huni haway).localMeasure i =
      mLocal i :=
  dite_eq_left hi

variable {F G U} {S T : Finset (Place F)} (N : AdelicHaarFactors F G U S)

instance (i : Place F) : (N.localMeasure i).IsHaarMeasure :=
  N.local_isHaar i

/-- The complement of an enlargement of `S` with volume one on its integral subgroup. -/
def tailMeasure (hST : S ⊆ T) : Measure (awayKernel F G T) :=
  normalizedAdelicTailHaar F G U T (N.away_unit_open T) N.uniformlyIntegral
    (fun i hi => N.unit_compact i (fun h => hi (hST h)))

instance (hST : S ⊆ T) : (N.tailMeasure hST).IsHaarMeasure :=
  normalizedAdelicTailHaar_isHaar F G U T _ _ _

omit [LocallyOfFiniteType G.X.hom] in
@[simp] theorem tailMeasure_unit (hST : S ⊆ T) :
    N.tailMeasure hST (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) = 1 :=
  normalizedAdelicTailHaar_unit F G U T _ _ _

/-- The ratio of ambient Haar to the product at `S` with the normalized complement. -/
def scalar : ℝ≥0 :=
  splitHaarScalar F G S S.equivFin.symm N.localMeasure (N.tailMeasure (Finset.Subset.refl S))

theorem scalar_pos : 0 < N.scalar :=
  splitHaarScalar_pos F G S _ _ _

/-- Every enlargement of `S` gives the same ratio between ambient and product Haar. -/
theorem ambient_eq_smul (hST : S ⊆ T) {m : ℕ} (e : Fin m ≃ T) :
    (haar : Measure (AdelicGroupPoints F G)) =
      N.scalar • splitProductMeasure F G T e (fun j => N.localMeasure (e j))
        (N.tailMeasure hST) := by
  have hmeas (R : Finset (Place F)) :
      MeasurableSet (awayUnitSubgroup (T := R) U : Set (awayKernel F G R)) :=
    (awayUnitOpenSubgroup U (N.away_unit_open R)).isClosed.measurableSet
  have henlarge := splitProductMeasure_enlarge F G S T hST S.equivFin.symm e N.localMeasure U
    (fun i => (Subgroup.isClosed_of_isOpen (U i) (N.unit_open i)).measurableSet)
    (fun i _ hi => N.unit_volume i hi)
    (N.tailMeasure (Finset.Subset.refl S)) (hmeas S) (N.tailMeasure_unit _)
    (N.tailMeasure hST) (hmeas T) (N.tailMeasure_unit _)
  rw [henlarge]
  exact ambientHaar_eq_smul_splitProductMeasure F G S _ _ _

theorem local_rightInvariant [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (i : Place F) : (N.localMeasure i).IsMulRightInvariant := by
  classical
  let R := insert i S
  have hSR : S ⊆ R := Finset.subset_insert _ _
  let j : R := ⟨i, Finset.mem_insert_self _ _⟩
  have h := (splitProductMeasure_rightInvariant_factors F G R R.equivFin.symm
    (fun k => N.localMeasure (R.equivFin.symm k)) (N.tailMeasure hSR)).1 (R.equivFin j)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem tail_rightInvariant [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (hST : S ⊆ T) : (N.tailMeasure hST).IsMulRightInvariant :=
  (splitProductMeasure_rightInvariant_factors F G T T.equivFin.symm
    (fun k => N.localMeasure (T.equivFin.symm k)) (N.tailMeasure hST)).2

section Coordinates

variable {i : Place F} {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- The local factor in any topological group coordinates. -/
def coordinateMeasure (D : PlaceGroupPoints F G i ≃ₜ* H) : Measure H :=
  Measure.map D (N.localMeasure i)

instance (D : PlaceGroupPoints F G i ≃ₜ* H) : (N.coordinateMeasure D).IsHaarMeasure :=
  D.isHaarMeasure_map _

theorem coordinate_rightInvariant [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (D : PlaceGroupPoints F G i ≃ₜ* H) : (N.coordinateMeasure D).IsMulRightInvariant := by
  let := N.local_rightInvariant i
  exact isMulRightInvariant_map D (N.localMeasure i)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup H] in
theorem coordinateMeasure_unit (D : PlaceGroupPoints F G i ≃ₜ* H)
    (V : Set H) (hpre : D ⁻¹' V = U i) (hi : i ∉ S) :
    N.coordinateMeasure D V = 1 := by
  calc
    N.coordinateMeasure D V = N.localMeasure i (D ⁻¹' V) :=
      D.toHomeomorph.toMeasurableEquiv.map_apply V
    _ = 1 := hpre ▸ N.unit_volume i hi

end Coordinates

end AdelicHaarFactors

end Langlands.TraceFormula
