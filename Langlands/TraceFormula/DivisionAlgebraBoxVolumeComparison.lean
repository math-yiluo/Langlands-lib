import Langlands.TraceFormula.CanonicalNormOneLintegralBox
import Langlands.TraceFormula.DivisionAlgebraProductOrbitalMatching
import Langlands.TraceFormula.DivisionAlgebraInfiniteSpecialization
import Langlands.Global.InfiniteAdelicModularCharacter
import Langlands.TraceFormula.NormOneThreePlaceOrbital

/-!
# Haar volumes of corresponding product sets for `GL_n` and a division algebra

Let `A` be a central division algebra over a number field `F` which is a division algebra at
two finite places `p₁ ≠ p₂`, with split charts elsewhere. This module compares the Haar
volumes of the set of adelic points of `GL_n` with infinite component in `W`, components in
`V₁`, `V₂` at `p₁`, `p₂` and integral components elsewhere, and of the corresponding set of
adelic points of `Aˣ`. The comparison constant is the quotient `c₂ / κ` of the scale `c₂` of
the canonical positive averages and the scale `κ` of the Haar measures of the norm-one away
groups.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.BaseChange
open FiniteAlgebraUnits.PlaceChart (placeChart)

section AwayBox

variable {F : Type} [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left]

/-- Two adelic points with the same components at the archimedean places have the same
infinite component. -/
theorem infinite_eq_of_atPlace_inl {x y : AdelicGroupPoints F H}
    (h : ∀ w : NumberField.InfinitePlace F, atPlace F H (.inl w) x = atPlace F H (.inl w) y) :
    AdelicGroupPoints.infinite F H x = AdelicGroupPoints.infinite F H y := by
  apply (InfiniteAdelicGroupPoints.completions F H).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, InfiniteAdelicGroupPoints.completions_apply,
    ← atInfinitePlace_eq_atPlace_infinite, ← atInfinitePlace_eq_atPlace_infinite]
  exact h w

/-- Right multiplication by a point at a finite place does not change the infinite
component. -/
theorem infinite_mul_finitePlacePointInclusion (p : Langlands.Global.FinitePlace F)
    (z : AdelicGroupPoints F H) (y : PlaceGroupPoints F H (.inr p)) :
    AdelicGroupPoints.infinite F H (z * finitePlacePointInclusion F H p y) =
      AdelicGroupPoints.infinite F H z :=
  infinite_eq_of_atPlace_inl H fun w => by
    rw [map_mul, atPlace_finitePlacePointInclusion_of_ne F H p (.inl w) Sum.inl_ne_inr y,
      mul_one]

/-- The projection to the away group does not change the infinite component. -/
theorem infinite_awayTwoFinitePlaceProjection {p₁ p₂ : Langlands.Global.FinitePlace F}
    (hne : p₁ ≠ p₂) (x : AdelicGroupPoints F H) :
    AdelicGroupPoints.infinite F H (awayTwoFinitePlaceProjection F H p₁ p₂ hne x) =
      AdelicGroupPoints.infinite F H x :=
  infinite_eq_of_atPlace_inl H fun w =>
    atPlace_awayTwoFinitePlaceProjection_of_ne F H p₁ p₂ hne (.inl w) Sum.inl_ne_inr
      Sum.inl_ne_inr x

variable {H}

/-- The adelic points with infinite component in `W` and component in `K p` at every finite
place `p` other than `p₁` and `p₂`. -/
def awayBox (p₁ p₂ : Langlands.Global.FinitePlace F) (W : Set (InfiniteAdelicGroupPoints F H))
    (K : ∀ p : Langlands.Global.FinitePlace F, Set (PlaceGroupPoints F H (.inr p))) :
    Set (AdelicGroupPoints F H) :=
  {y | AdelicGroupPoints.infinite F H y ∈ W ∧
    ∀ p : Langlands.Global.FinitePlace F, p ≠ p₁ → p ≠ p₂ → atPlace F H (.inr p) y ∈ K p}

/-- An away box with measurable infinite condition and closed local conditions is
measurable. -/
theorem measurableSet_awayBox {p₁ p₂ : Langlands.Global.FinitePlace F}
    {W : Set (InfiniteAdelicGroupPoints F H)} (hW : MeasurableSet W)
    {K : ∀ p : Langlands.Global.FinitePlace F, Set (PlaceGroupPoints F H (.inr p))}
    (hK : ∀ p : Langlands.Global.FinitePlace F, p ≠ p₁ → p ≠ p₂ → IsClosed (K p)) :
    MeasurableSet (awayBox p₁ p₂ W K) := by
  have hc : IsClosed {y : AdelicGroupPoints F H |
      ∀ p : Langlands.Global.FinitePlace F, p ≠ p₁ → p ≠ p₂ →
        atPlace F H (.inr p) y ∈ K p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun h₁ => isClosed_iInter fun h₂ =>
      (hK p h₁ h₂).preimage (atPlace F H (.inr p)).continuous
  exact ((AdelicGroupPoints.infinite F H).continuous.measurable hW).inter hc.measurableSet

/-- An away box is invariant under right multiplication by the points at `p₁` and at
`p₂`. -/
theorem mul_finitePlacePointInclusion_mem_awayBox_iff {p₁ p₂ : Langlands.Global.FinitePlace F}
    (W : Set (InfiniteAdelicGroupPoints F H))
    (K : ∀ p : Langlands.Global.FinitePlace F, Set (PlaceGroupPoints F H (.inr p)))
    {v : Langlands.Global.FinitePlace F} (hv : v = p₁ ∨ v = p₂)
    (z : AdelicGroupPoints F H) (y : PlaceGroupPoints F H (.inr v)) :
    z * finitePlacePointInclusion F H v y ∈ awayBox p₁ p₂ W K ↔ z ∈ awayBox p₁ p₂ W K := by
  refine and_congr (by rw [infinite_mul_finitePlacePointInclusion])
    (forall_congr' fun p => forall_congr' fun h₁ => forall_congr' fun h₂ => ?_)
  have hpv : p ≠ v := by
    intro h
    rcases hv with hv | hv
    · exact h₁ (h.trans hv)
    · exact h₂ (h.trans hv)
  rw [atPlace_mul_finitePlacePointInclusion_of_ne F H hpv]

/-- A point lies in an away box if and only if its projection to the away group does. -/
theorem awayTwoFinitePlaceProjection_mem_awayBox_iff {p₁ p₂ : Langlands.Global.FinitePlace F}
    (hne : p₁ ≠ p₂) (W : Set (InfiniteAdelicGroupPoints F H))
    (K : ∀ p : Langlands.Global.FinitePlace F, Set (PlaceGroupPoints F H (.inr p)))
    (x : AdelicGroupPoints F H) :
    (awayTwoFinitePlaceProjection F H p₁ p₂ hne x : AdelicGroupPoints F H) ∈
        awayBox p₁ p₂ W K ↔ x ∈ awayBox p₁ p₂ W K := by
  refine and_congr (by rw [infinite_awayTwoFinitePlaceProjection H hne x])
    (forall_congr' fun p => forall_congr' fun h₁ => forall_congr' fun h₂ => ?_)
  rw [atPlace_awayTwoFinitePlaceProjection_of_ne F H p₁ p₂ hne (.inr p)
    (fun h => h₁ (Sum.inr.inj h)) (fun h => h₂ (Sum.inr.inj h)) x]

end AwayBox

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "P" => Langlands.Global.FinitePlace F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance boxVolumeMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance boxVolumeMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

local instance boxVolumeValuativeRel (p : P) : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
local instance boxVolumeLocalField (p : P) : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
  FiniteCompletion.isNonarchimedeanLocalField p
local instance boxVolumeMatrixMeasurable (p : P) : MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) := borel _
local instance boxVolumeMatrixBorel (p : P) : BorelSpace (GeneralLinear n (FiniteCompletion F p)) := ⟨rfl⟩
local instance boxVolumeMatrixT2 (p : P) : T2Space (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F p) n
local instance boxVolumeMatrixLocallyCompact (p : P) : LocallyCompactSpace (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n
local instance boxVolumeMatrixSecondCountable (p : P) : SecondCountableTopology (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_secondCountableTopology (FiniteCompletion F p) n

variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion F p₁) Δ₁]
  [FiniteDimensional (FiniteCompletion F p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion F p₁) Δ₁] [IsTopologicalRing Δ₁]
  {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion F p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion F p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂]
  [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion F p₂) Δ₂] [IsTopologicalRing Δ₂]

local instance boxVolumeUnitsMeasurable₁ : MeasurableSpace Δ₁ˣ := borel _
local instance boxVolumeUnitsBorel₁ : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance boxVolumeUnitsMeasurable₂ : MeasurableSpace Δ₂ˣ := borel _
local instance boxVolumeUnitsBorel₂ : BorelSpace Δ₂ˣ := ⟨rfl⟩

omit [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] in
/-- The Haar volume of a matrix product set: the set of points of `GL_n(𝔸)` with infinite
component in `W`, components in `V₁`, `V₂` at `p₁`, `p₂` and integral components elsewhere
has volume `m₁(V₁) m₂(V₂) ∫ W_B dμ_J`, where `W_B` is the lower Lebesgue canonical average of
the indicator of the away box. -/
theorem haar_matrixBox (hG : IsConnectedReductive G) (hne : p₁ ≠ p₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂)) [μJ.IsHaarMeasure]
    (hmapG : Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F G hG) hne
        (finiteMatrixChart (n := n) p₁) (finiteMatrixChart (n := n) p₂)) ((m₁.prod m₂).prod μJ) =
      (Measure.haar : Measure (normOneSubgroup F G)))
    (W : Set (InfiniteAdelicGroupPoints F G))
    (V₁ : Set (GeneralLinear n (FiniteCompletion F p₁)))
    (V₂ : Set (GeneralLinear n (FiniteCompletion F p₂)))
    (hW : MeasurableSet W) (hV₁ : MeasurableSet V₁) (hV₂ : MeasurableSet V₂) :
    (Measure.haar : Measure (AdelicGroupPoints F G))
        {y | AdelicGroupPoints.infinite F G y ∈ W ∧
          localGLEquiv F n (.inr p₁) (atPlace F G (.inr p₁) y) ∈ V₁ ∧
          localGLEquiv F n (.inr p₂) (atPlace F G (.inr p₂) y) ∈ V₂ ∧
          ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F G (.inr p) y ∈ glIntegralSubgroup F n p} =
      m₁ V₁ * m₂ V₂ * ∫⁻ j, canonicalNormOneLintegralAverage F G hG
        ((awayBox p₁ p₂ W fun p => (glIntegralSubgroup F n p : Set _)).indicator 1) j.val ∂μJ := by
  have hJ : IsClosed (normOneAwayTwoFinitePlaces F G p₁ p₂ : Set (normOneSubgroup F G)) :=
    isClosed_eq (normOneTwoFinitePlaceProjection F G p₁ p₂).continuous continuous_const
  have : LocallyCompactSpace (normOneAwayTwoFinitePlaces F G p₁ p₂) := hJ.locallyCompactSpace
  have : SecondCountableTopology (normOneAwayTwoFinitePlaces F G p₁ p₂) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hB : MeasurableSet (awayBox p₁ p₂ W fun p => (glIntegralSubgroup F n p : Set _)) :=
    measurableSet_awayBox hW fun p _ _ =>
      Subgroup.isClosed_of_isOpen _ (isOpen_glIntegralSubgroup F n p)
  have h := haar_twoFinitePlaceBox hG (canonicalNormOneProjection F G hG) hne
    (finiteMatrixChart (n := n) p₁) (finiteMatrixChart (n := n) p₂) m₁ m₂ μJ hmapG hV₁ hV₂ hB
    (mul_finitePlacePointInclusion_mem_awayBox_iff W _ (Or.inl rfl))
    (mul_finitePlacePointInclusion_mem_awayBox_iff W _ (Or.inr rfl))
  refine Eq.trans (congrArg _ (Set.ext fun y => ?_)) h
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h1, h2, h0, h3⟩, fun ⟨h1, h2, h0, h3⟩ => ⟨h0, h1, h2, h3⟩⟩

omit [Algebra.IsCentral F A] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂] in
/-- The Haar volume of a division product set: the set of points of `Aˣ(𝔸)` with infinite
component mapped into `W` by `e`, components in `V'₁`, `V'₂` at `p₁`, `p₂` through `t₁`, `t₂` and
components in `K' p` elsewhere has volume `m'₁(V'₁) m'₂(V'₂) ∫ W_{B'} dμ'_J`, where `W_{B'}` is the lower
Lebesgue canonical average of the indicator of the away box. -/
theorem haar_divisionBox (hD : IsConnectedReductive D) (hne : p₁ ≠ p₂)
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure] (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure]
    (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂)) [μJ'.IsHaarMeasure]
    (hmapD : Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F D hD) hne
        (placeChart A p₁ t₁) (placeChart A p₂ t₂)) ((m₁'.prod m₂').prod μJ') =
      (Measure.haar : Measure (normOneSubgroup F D)))
    (e : InfiniteAdelicGroupPoints F D → InfiniteAdelicGroupPoints F G)
    (W : Set (InfiniteAdelicGroupPoints F G)) (K' : ∀ p : P, Subgroup (PlaceGroupPoints F D (.inr p)))
    (hB' : MeasurableSet (awayBox p₁ p₂ (e ⁻¹' W) fun p => (K' p : Set _)))
    (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ) (hV'₁ : MeasurableSet V'₁) (hV'₂ : MeasurableSet V'₂) :
    (Measure.haar : Measure (AdelicGroupPoints F D))
        {y | e (AdelicGroupPoints.infinite F D y) ∈ W ∧
          Units.mapEquiv t₁.toRingEquiv.toMulEquiv
              (finiteAlgebraPlaceUnitEquiv F A p₁ (atPlace F D (.inr p₁) y)) ∈ V'₁ ∧
          Units.mapEquiv t₂.toRingEquiv.toMulEquiv
              (finiteAlgebraPlaceUnitEquiv F A p₂ (atPlace F D (.inr p₂) y)) ∈ V'₂ ∧
          ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F D (.inr p) y ∈ K' p} =
      m₁' V'₁ * m₂' V'₂ * ∫⁻ j, canonicalNormOneLintegralAverage F D hD
        ((awayBox p₁ p₂ (e ⁻¹' W) fun p => (K' p : Set _)).indicator 1) j.val ∂μJ' := by
  have : T2Space Δ₁ˣ := units_t2Space (FiniteCompletion F p₁) Δ₁
  have : T2Space Δ₂ˣ := units_t2Space (FiniteCompletion F p₂) Δ₂
  have : LocallyCompactSpace Δ₁ˣ := units_locallyCompactSpace (FiniteCompletion F p₁) Δ₁
  have : LocallyCompactSpace Δ₂ˣ := units_locallyCompactSpace (FiniteCompletion F p₂) Δ₂
  have : SecondCountableTopology Δ₁ˣ :=
    DivisionWeylTorus.units_secondCountableTopology (F := FiniteCompletion F p₁)
  have : SecondCountableTopology Δ₂ˣ :=
    DivisionWeylTorus.units_secondCountableTopology (F := FiniteCompletion F p₂)
  have hJ' : IsClosed (normOneAwayTwoFinitePlaces F D p₁ p₂ : Set (normOneSubgroup F D)) :=
    isClosed_eq (normOneTwoFinitePlaceProjection F D p₁ p₂).continuous continuous_const
  have : LocallyCompactSpace (normOneAwayTwoFinitePlaces F D p₁ p₂) := hJ'.locallyCompactSpace
  have : SecondCountableTopology (normOneAwayTwoFinitePlaces F D p₁ p₂) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have h := haar_twoFinitePlaceBox hD (canonicalNormOneProjection F D hD) hne
    (placeChart A p₁ t₁) (placeChart A p₂ t₂) m₁' m₂' μJ' hmapD hV'₁ hV'₂ hB'
    (mul_finitePlacePointInclusion_mem_awayBox_iff _ _ (Or.inl rfl))
    (mul_finitePlacePointInclusion_mem_awayBox_iff _ _ (Or.inr rfl))
  refine Eq.trans (congrArg _ (Set.ext fun y => ?_)) h
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h1, h2, h0, h3⟩, fun ⟨h1, h2, h0, h3⟩ => ⟨h0, h1, h2, h3⟩⟩

namespace DivisionAlgebraAwayCharts

variable (C : DivisionAlgebraAwayCharts A n p₁ p₂)

/-- The infinite component of a point of `Aˣ`, as a point of `GL_n` through the infinite
chart of `C`. -/
def infiniteMatrixPoint (z : InfiniteAdelicGroupPoints F D) : InfiniteAdelicGroupPoints F G :=
  (GeneralLinearGroupPoints.infiniteEquiv F n).symm
    (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv F A z))

omit [Algebra.IsCentral F A] in
/-- On the away group, the charted infinite component is the infinite component of the image
under the away isomorphism. -/
theorem infiniteMatrixPoint_infinite (x : awayTwoFinitePlaces F D p₁ p₂) :
    C.infiniteMatrixPoint (AdelicGroupPoints.infinite F D x) =
      AdelicGroupPoints.infinite F G (C.awayHomeomorph x) := by
  unfold infiniteMatrixPoint
  rw [← C.infinite_awayHomeomorph x, MulEquiv.symm_apply_apply]

omit [Algebra.IsCentral F A] in
/-- If the levels of `C` at all finite places other than `p₁`, `p₂` are the chart preimages of
the integral subgroups, a point of the away group of `Aˣ` lies in the division away box if and
only if its image under the away isomorphism lies in the matrix away box. -/
theorem mem_awayBox_awayHomeomorph_iff
    (hlev : ∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      x ∈ C.levels (.inr p) ↔
        finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p)
    (W : Set (InfiniteAdelicGroupPoints F G)) (x : awayTwoFinitePlaces F D p₁ p₂) :
    (x : AdelicGroupPoints F D) ∈
        awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W) (fun p => (C.levels (.inr p) : Set _)) ↔
      (C.awayHomeomorph x : AdelicGroupPoints F G) ∈
        awayBox p₁ p₂ W (fun p => (glIntegralSubgroup F n p : Set _)) := by
  refine and_congr (by rw [Set.mem_preimage, C.infiniteMatrixPoint_infinite x])
    (forall_congr' fun p => forall_congr' fun h₁ => forall_congr' fun h₂ => ?_)
  rw [SetLike.mem_coe, SetLike.mem_coe, hlev p h₁ h₂, C.atPlace_awayHomeomorph_finite p h₁ h₂]

omit [Algebra.IsCentral F A] in
/-- The division away box is measurable. -/
theorem measurableSet_divisionAwayBox
    (hlev : ∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      x ∈ C.levels (.inr p) ↔
        finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p)
    (hne : p₁ ≠ p₂) {W : Set (InfiniteAdelicGroupPoints F G)} (hW : MeasurableSet W) :
    MeasurableSet
      (awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W) (fun p => (C.levels (.inr p) : Set _))) := by
  let φ : AdelicGroupPoints F D → AdelicGroupPoints F G := fun y =>
    (C.awayHomeomorph (awayTwoFinitePlaceProjection F D p₁ p₂ hne y) : AdelicGroupPoints F G)
  have hφ : Continuous φ :=
    continuous_subtype_val.comp
      (C.awayHomeomorph.continuous.comp (awayTwoFinitePlaceProjection F D p₁ p₂ hne).continuous)
  have hset : awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W) (fun p => (C.levels (.inr p) : Set _)) =
      φ ⁻¹' awayBox p₁ p₂ W (fun p => (glIntegralSubgroup F n p : Set _)) := by
    ext y
    rw [Set.mem_preimage, ← C.mem_awayBox_awayHomeomorph_iff hlev W,
      awayTwoFinitePlaceProjection_mem_awayBox_iff hne]
  rw [hset]
  exact hφ.measurable (measurableSet_awayBox hW fun p _ _ =>
    Subgroup.isClosed_of_isOpen _ (isOpen_glIntegralSubgroup F n p))

omit [Algebra.IsCentral F A] in
/-- The away integrals of the lower Lebesgue canonical averages of the indicators of the
corresponding away boxes differ by the factor `c₂ / κ`, when the norm-one away isomorphism
carries `μ_J` to `κ μ'_J` and the canonical lower Lebesgue averages of functions corresponding
under the away isomorphism differ by the factor `c₂`. -/
theorem lintegral_divisionAwayBox_eq
    (hlev : ∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      x ∈ C.levels (.inr p) ↔
        finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p)
    (hn : 0 < n) (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (κ c₂ : ℝ≥0) (hκ : κ ≠ 0)
    (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂))
    (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂))
    (hΦ : Measure.map (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
        (canonicalNormOneProjection F G hG)).symm μJ = κ • μJ')
    (hlc₂ : ∀ (hwD : AdelicGroupPoints F D → ℝ≥0∞) (hwG : AdelicGroupPoints F G → ℝ≥0∞),
      (∀ y : awayTwoFinitePlaces F D p₁ p₂, hwD y.val = hwG (C.awayHomeomorph y).val) →
      ∀ a : normOneAwayTwoFinitePlaces F D p₁ p₂,
        canonicalNormOneLintegralAverage F D hD hwD a.val =
          (c₂ : ℝ≥0∞) * canonicalNormOneLintegralAverage F G hG hwG
            (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
              (canonicalNormOneProjection F G hG) a).val)
    (W : Set (InfiniteAdelicGroupPoints F G)) :
    ∫⁻ j, canonicalNormOneLintegralAverage F D hD
        ((awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W)
          (fun p => (C.levels (.inr p) : Set _))).indicator 1) j.val ∂μJ' =
      ((c₂ / κ : ℝ≥0) : ℝ≥0∞) * ∫⁻ j, canonicalNormOneLintegralAverage F G hG
        ((awayBox p₁ p₂ W fun p => (glIntegralSubgroup F n p : Set _)).indicator 1) j.val ∂μJ := by
  classical
  generalize C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
    (canonicalNormOneProjection F G hG) = Φ at hΦ hlc₂
  set B := awayBox p₁ p₂ W fun p => (glIntegralSubgroup F n p : Set (PlaceGroupPoints F G (.inr p)))
    with hBdef
  set B' := awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W)
    (fun p => (C.levels (.inr p) : Set (PlaceGroupPoints F D (.inr p)))) with hB'def
  have hpt (a : normOneAwayTwoFinitePlaces F D p₁ p₂) :
      canonicalNormOneLintegralAverage F D hD (B'.indicator 1) a.val =
        (c₂ : ℝ≥0∞) * canonicalNormOneLintegralAverage F G hG (B.indicator 1) (Φ a).val := by
    refine hlc₂ _ _ (fun y => ?_) a
    by_cases hy : (y : AdelicGroupPoints F D) ∈ B'
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem ((C.mem_awayBox_awayHomeomorph_iff hlev W y).mp hy)]
      rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (fun h => hy ((C.mem_awayBox_awayHomeomorph_iff hlev W y).mpr h))]
  have h1 : ∫⁻ j, canonicalNormOneLintegralAverage F D hD (B'.indicator 1) j.val ∂μJ' =
      (c₂ : ℝ≥0∞) *
        ∫⁻ a, canonicalNormOneLintegralAverage F G hG (B.indicator 1) (Φ a).val ∂μJ' := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_congr hpt
  have h3 : ∫⁻ a, canonicalNormOneLintegralAverage F G hG (B.indicator 1) (Φ a).val
      ∂(Measure.map Φ.symm μJ) =
        ∫⁻ j, canonicalNormOneLintegralAverage F G hG (B.indicator 1) j.val ∂μJ := by
    rw [show (⇑Φ.symm : normOneAwayTwoFinitePlaces F G p₁ p₂ →
        normOneAwayTwoFinitePlaces F D p₁ p₂) =
        ⇑Φ.symm.toHomeomorph.toMeasurableEquiv from rfl,
      lintegral_map_equiv]
    refine lintegral_congr fun j => ?_
    change canonicalNormOneLintegralAverage F G hG (B.indicator 1) (Φ (Φ.symm j)).val = _
    rw [Φ.apply_symm_apply]
  rw [hΦ, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at h3
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hκ
  apply (ENNReal.mul_right_inj hκ0 ENNReal.coe_ne_top).mp
  rw [h1, ← h3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    mul_comm κ c₂, mul_div_cancel₀ c₂ hκ, ENNReal.coe_mul]

omit [Algebra.IsCentral F A] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂] in
/-- The Haar volumes of corresponding product sets of `GL_n(𝔸)` and `Aˣ(𝔸)`.

Let `μ_J`, `μ'_J` be Haar measures on the norm-one away groups such that the products
`(m₁ × m₂) × μ_J` and `(m'₁ × m'₂) × μ'_J` are carried to the Haar measures of the norm-one
groups by the charted decompositions, and such that the norm-one away isomorphism carries
`μ_J` to `κ μ'_J`; let `c₂` be the scale of the canonical lower Lebesgue averages under the
away isomorphism. If the levels of `C` away from `p₁` and `p₂` are the chart preimages of the
integral subgroups, then with `k = κ / c₂`,

`k⁻¹ · vol(B) · m'₁(V'₁) · m'₂(V'₂) = vol(B') · m₁(V₁) · m₂(V₂)`. -/
theorem haar_box_eq_of_scales
    (hlev : ∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      x ∈ C.levels (.inr p) ↔
        finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p)
    (hn : 0 < n) (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hne : p₁ ≠ p₂)
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure]
    (κ c₂ : ℝ≥0) (hκ : κ ≠ 0)
    (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂))
    (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂))
    [μJ.IsHaarMeasure] [μJ'.IsHaarMeasure]
    (hmapG : Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F G hG) hne
        (finiteMatrixChart (n := n) p₁) (finiteMatrixChart (n := n) p₂)) ((m₁.prod m₂).prod μJ) =
      (Measure.haar : Measure (normOneSubgroup F G)))
    (hmapD : Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F D hD) hne
        (placeChart A p₁ t₁) (placeChart A p₂ t₂)) ((m₁'.prod m₂').prod μJ') =
      (Measure.haar : Measure (normOneSubgroup F D)))
    (hΦ : Measure.map (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
        (canonicalNormOneProjection F G hG)).symm μJ = κ • μJ')
    (hlc₂ : ∀ (hwD : AdelicGroupPoints F D → ℝ≥0∞) (hwG : AdelicGroupPoints F G → ℝ≥0∞),
      (∀ y : awayTwoFinitePlaces F D p₁ p₂, hwD y.val = hwG (C.awayHomeomorph y).val) →
      ∀ a : normOneAwayTwoFinitePlaces F D p₁ p₂,
        canonicalNormOneLintegralAverage F D hD hwD a.val =
          (c₂ : ℝ≥0∞) * canonicalNormOneLintegralAverage F G hG hwG
            (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
              (canonicalNormOneProjection F G hG) a).val)
    (W : Set (InfiniteAdelicGroupPoints F G))
    (V₁ : Set (GeneralLinear n (FiniteCompletion F p₁)))
    (V₂ : Set (GeneralLinear n (FiniteCompletion F p₂)))
    (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ)
    (hW : MeasurableSet W) (hV₁ : MeasurableSet V₁) (hV₂ : MeasurableSet V₂)
    (hV'₁ : MeasurableSet V'₁) (hV'₂ : MeasurableSet V'₂) :
    ENNReal.ofReal (((κ / c₂ : ℝ≥0) : ℝ)⁻¹) *
        (Measure.haar : Measure (AdelicGroupPoints F G))
          {y | AdelicGroupPoints.infinite F G y ∈ W ∧
            localGLEquiv F n (.inr p₁) (atPlace F G (.inr p₁) y) ∈ V₁ ∧
            localGLEquiv F n (.inr p₂) (atPlace F G (.inr p₂) y) ∈ V₂ ∧
            ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F G (.inr p) y ∈ glIntegralSubgroup F n p} *
        m₁' V'₁ * m₂' V'₂ =
      (Measure.haar : Measure (AdelicGroupPoints F D))
          {y | (GeneralLinearGroupPoints.infiniteEquiv F n).symm
                (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
                  (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D y))) ∈ W ∧
            Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                (finiteAlgebraPlaceUnitEquiv F A p₁ (atPlace F D (.inr p₁) y)) ∈ V'₁ ∧
            Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                (finiteAlgebraPlaceUnitEquiv F A p₂ (atPlace F D (.inr p₂) y)) ∈ V'₂ ∧
            ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F D (.inr p) y ∈ C.levels (.inr p)} *
        m₁ V₁ * m₂ V₂ := by
  have eG := haar_matrixBox hG hne m₁ m₂ μJ hmapG W V₁ V₂ hW hV₁ hV₂
  have eD : (Measure.haar : Measure (AdelicGroupPoints F D))
          {y | (GeneralLinearGroupPoints.infiniteEquiv F n).symm
                (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
                  (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D y))) ∈ W ∧
            Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                (finiteAlgebraPlaceUnitEquiv F A p₁ (atPlace F D (.inr p₁) y)) ∈ V'₁ ∧
            Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                (finiteAlgebraPlaceUnitEquiv F A p₂ (atPlace F D (.inr p₂) y)) ∈ V'₂ ∧
            ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F D (.inr p) y ∈ C.levels (.inr p)} =
        m₁' V'₁ * m₂' V'₂ * ∫⁻ j, canonicalNormOneLintegralAverage F D hD
          ((awayBox p₁ p₂ (C.infiniteMatrixPoint ⁻¹' W)
            (fun p => (C.levels (.inr p) : Set _))).indicator 1) j.val ∂μJ' :=
    haar_divisionBox hD hne t₁ t₂ m₁' m₂' μJ' hmapD C.infiniteMatrixPoint W
      (fun p => C.levels (.inr p)) (C.measurableSet_divisionAwayBox hlev hne hW)
      V'₁ V'₂ hV'₁ hV'₂
  have eX := C.lintegral_divisionAwayBox_eq hlev hn hD hG hdiv κ c₂ hκ μJ μJ' hΦ hlc₂ W
  have hr : ENNReal.ofReal (((κ / c₂ : ℝ≥0) : ℝ)⁻¹) = ((c₂ / κ : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, inv_div]
  rw [eG, eD, eX, hr]
  generalize ((c₂ / κ : ℝ≥0) : ℝ≥0∞) = r
  generalize ∫⁻ j, canonicalNormOneLintegralAverage F G hG
    ((awayBox p₁ p₂ W fun p => (glIntegralSubgroup F n p : Set _)).indicator 1) j.val ∂μJ = X
  ring

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
