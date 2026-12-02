import Langlands.TraceFormula.SummandFactorization
import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement

/-!
# The constant of the cuspidal trace comparison and the constants of trace factorizations

Let `E` be a number field, `A` a central division algebra of dimension `n²` over `E` with unit
group scheme `G'`, and `G = GL_n`. The cuspidal trace comparison
(`DivisionAlgebraCuspidalProductTraceComparisonStatement`) holds with a constant `c > 0`
determined by the volumes of compact open boxes in `G(𝔸_E)` and `G'(𝔸_E)`. The exact trace
factorization of a summand of `L²([G])` or of `L²([G'])` (`SummandFactorization`) has a
constant determined by the volume of a box as well. This module shows that `c` times the
constant of a summand of `L²([G])` is the constant of a summand of `L²([G'])` when the local
Haar measures and compact open subgroups correspond. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands

namespace Langlands.TraceFormula

/-- **Cancellation of box volumes.** If `X₂ = c₂ · w · (m₁ · (m₂ · π))`,
`X₁ = c₁ · w · (m'₁ · (m'₂ · π))` and `c · X₂ · m'₁ · m'₂ = X₁ · m₁ · m₂` with all of
`w, m₁, m₂, m'₁, m'₂, π` nonzero and finite and `c, c₁ ≥ 0`, then `c · c₂ = c₁`. -/
theorem constant_mul_eq_of_boxes {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {w m₁ m₂ m'₁ m'₂ π X₁ X₂ : ENNReal}
    (hw : w ≠ 0) (hw' : w ≠ ⊤) (hm₁ : m₁ ≠ 0) (hm₁' : m₁ ≠ ⊤) (hm₂ : m₂ ≠ 0) (hm₂' : m₂ ≠ ⊤)
    (hn₁ : m'₁ ≠ 0) (hn₁' : m'₁ ≠ ⊤) (hn₂ : m'₂ ≠ 0) (hn₂' : m'₂ ≠ ⊤)
    (hπ : π ≠ 0) (hπ' : π ≠ ⊤)
    (h₂ : X₂ = ENNReal.ofReal c₂ * w * (m₁ * (m₂ * π)))
    (h₁ : X₁ = ENNReal.ofReal c₁ * w * (m'₁ * (m'₂ * π)))
    (hGT : ENNReal.ofReal c * X₂ * m'₁ * m'₂ = X₁ * m₁ * m₂) :
    c * c₂ = c₁ := by
  set Q : ENNReal := w * m₁ * m₂ * m'₁ * m'₂ * π with hQ
  have hQ0 : Q ≠ 0 := by
    simp only [hQ, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨hw, hm₁⟩, hm₂⟩, hn₁⟩, hn₂⟩, hπ⟩
  have hQt : Q ≠ ⊤ := by
    simp only [hQ]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hw' hm₁') hm₂') hn₁') hn₂') hπ'
  have key : Q * ENNReal.ofReal (c * c₂) = Q * ENNReal.ofReal c₁ := by
    rw [ENNReal.ofReal_mul hc]
    rw [h₁, h₂] at hGT
    calc Q * (ENNReal.ofReal c * ENNReal.ofReal c₂)
        = ENNReal.ofReal c * (ENNReal.ofReal c₂ * w * (m₁ * (m₂ * π))) * m'₁ * m'₂ := by
          simp only [hQ]; ring
      _ = ENNReal.ofReal c₁ * w * (m'₁ * (m'₂ * π)) * m₁ * m₂ := hGT
      _ = Q * ENNReal.ofReal c₁ := by simp only [hQ]; ring
  have h := (ENNReal.mul_right_inj hQ0 hQt).mp key
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hc hc₂) hc₁).mp h

local instance comparisonConstantIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance comparisonConstantSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance comparisonConstantMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance comparisonConstantBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {n : ℕ}
  {hD : IsConnectedReductive Gₐ} {hG : IsConnectedReductive GLₙ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
  {U₁ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
  {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
  {μp₁ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
  [∀ v, (μp₁ v).IsHaarMeasure]
  {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
  {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v))}
  {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E GLₙ (.inr v)))}
  {μp₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLₙ (.inr v))}
  [∀ v, (μp₂ v).IsHaarMeasure]
  {μinf₂ : Measure (InfiniteAdelicGroupPoints E GLₙ)} [μinf₂.IsHaarMeasure]

/-- The volume of a compact open subgroup for a Haar measure is nonzero. -/
theorem measure_openSubgroup_ne_zero {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    [μH.IsHaarMeasure] (V : OpenSubgroup H) : μH (V : Set H) ≠ 0 :=
  V.isOpen.measure_ne_zero μH ⟨1, V.one_mem⟩

set_option maxHeartbeats 3200000 in
/-- **The constant of the cuspidal trace comparison.** Let `s`, `sInf`, `U'` and `c` satisfy the
box clause `hbox` of the cuspidal trace comparison. Let `D₁` be factorization data of a summand
of `L²([G'])` for compact open subgroups `U₁ p` equal to `U' p` at the finite places
`p ≠ p₁, p₂`, and `D₂` factorization data of a summand of `L²([G])` for the subgroups
`U₂ p = GL_n(O_p)`. Suppose that the boxes `V_j`, `V'_j` at `p_j` correspond to `U₂ p_j` and
`U₁ p_j` with the same volumes, that the archimedean sets `W` and `W₁` correspond through the
charts with the same volume, and that `U₁ p` and `U₂ p` have the same volume at every other
finite place. Then `c · c₂ = c₁` for the constants `c₂` of `D₂` and `c₁` of `D₁`. -/
theorem constant_mul_eq_of_cuspidalComparison
    (p₁ p₂ : Langlands.Global.FinitePlace E) (hp : p₁ ≠ p₂)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsTopologicalRing Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (Δ₂ : Type) [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsTopologicalRing Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    [MeasurableSpace Δ₁ˣ] [MeasurableSpace Δ₂ˣ]
    (μ₁ : Measure (GeneralLinear n (FiniteCompletion E p₁)))
    (μ'₁ : Measure Δ₁ˣ)
    (μ₂ : Measure (GeneralLinear n (FiniteCompletion E p₂)))
    (μ'₂ : Measure Δ₂ˣ)
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)) (c : ℝ) (hc : 0 < c)
    (hbox : ∀ (μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)) [μinf.IsHaarMeasure]
          (W : Set (InfiniteAdelicGroupPoints E GLₙ))
          (V₁ : Set (GeneralLinear n (FiniteCompletion E p₁)))
          (V₂ : Set (GeneralLinear n (FiniteCompletion E p₂)))
          (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ),
        MeasurableSet W → μinf W ≠ 0 → μinf W ≠ ⊤ →
        MeasurableSet V₁ → μ₁ V₁ ≠ 0 → μ₁ V₁ ≠ ⊤ →
        MeasurableSet V₂ → μ₂ V₂ ≠ 0 → μ₂ V₂ ≠ ⊤ →
        MeasurableSet V'₁ → μ'₁ V'₁ ≠ 0 → μ'₁ V'₁ ≠ ⊤ →
        MeasurableSet V'₂ → μ'₂ V'₂ ≠ 0 → μ'₂ V'₂ ≠ ⊤ →
        ENNReal.ofReal c *
            (Measure.haar : Measure (AdelicGroupPoints E GLₙ))
              {y | infinite E GLₙ y ∈ W ∧
                localGLEquiv E n (.inr p₁) (atPlace E GLₙ (.inr p₁) y) ∈ V₁ ∧
                localGLEquiv E n (.inr p₂) (atPlace E GLₙ (.inr p₂) y) ∈ V₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E GLₙ (.inr p) y ∈ glIntegralSubgroup E n p} *
            μ'₁ V'₁ * μ'₂ V'₂ =
          (Measure.haar : Measure (AdelicGroupPoints E Gₐ))
              {y | (GeneralLinearGroupPoints.infiniteEquiv E n).symm
                    (Units.mapEquiv sInf.toRingEquiv.toMulEquiv
                      (finiteAlgebraInfiniteUnitEquiv E A (infinite E Gₐ y))) ∈ W ∧
                Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₁ (atPlace E Gₐ (.inr p₁) y)) ∈ V'₁ ∧
                Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv E A p₂ (atPlace E Gₐ (.inr p₂) y)) ∈ V'₂ ∧
                ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
                  atPlace E Gₐ (.inr p) y ∈ U' (.inr p)} *
            μ₁ V₁ * μ₂ V₂)
    (hU₁v : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (U₁ p).toSubgroup = U' (.inr p))
    (hU₂v : ∀ p : Langlands.Global.FinitePlace E, (U₂ p).toSubgroup = glIntegralSubgroup E n p)
    {P₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ))}
    [CompleteSpace P₁] (D₁ : SummandFactorization hD U₁ hU₁ μp₁ μinf₁ P₁)
    {P₂ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ))}
    [CompleteSpace P₂] (D₂ : SummandFactorization hG U₂ hU₂ μp₂ μinf₂ P₂)
    (V₁ : Set (GeneralLinear n (FiniteCompletion E p₁))) (hV₁m : MeasurableSet V₁)
    (hV₁ : ∀ y, localGLEquiv E n (.inr p₁) y ∈ V₁ ↔ y ∈ U₂ p₁)
    (hμV₁ : μ₁ V₁ = μp₂ p₁ (U₂ p₁))
    (V₂ : Set (GeneralLinear n (FiniteCompletion E p₂))) (hV₂m : MeasurableSet V₂)
    (hV₂ : ∀ y, localGLEquiv E n (.inr p₂) y ∈ V₂ ↔ y ∈ U₂ p₂)
    (hμV₂ : μ₂ V₂ = μp₂ p₂ (U₂ p₂))
    (V'₁ : Set Δ₁ˣ) (hV'₁m : MeasurableSet V'₁)
    (hV'₁ : ∀ y, Units.mapEquiv t₁.toRingEquiv.toMulEquiv
      (finiteAlgebraPlaceUnitEquiv E A p₁ y) ∈ V'₁ ↔ y ∈ U₁ p₁)
    (hμV'₁ : μ'₁ V'₁ = μp₁ p₁ (U₁ p₁))
    (V'₂ : Set Δ₂ˣ) (hV'₂m : MeasurableSet V'₂)
    (hV'₂ : ∀ y, Units.mapEquiv t₂.toRingEquiv.toMulEquiv
      (finiteAlgebraPlaceUnitEquiv E A p₂ y) ∈ V'₂ ↔ y ∈ U₁ p₂)
    (hμV'₂ : μ'₂ V'₂ = μp₁ p₂ (U₁ p₂))
    (W : Set (InfiniteAdelicGroupPoints E GLₙ)) (hWm : MeasurableSet W)
    (hW0 : μinf₂ W ≠ 0) (hWt : μinf₂ W ≠ ⊤)
    (W₁ : Set (InfiniteAdelicGroupPoints E Gₐ)) (hW₁m : MeasurableSet W₁)
    (hW₁ : ∀ x, (GeneralLinearGroupPoints.infiniteEquiv E n).symm
      (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)) ∈ W ↔
        x ∈ W₁)
    (hμW : μinf₁ W₁ = μinf₂ W)
    (hloc : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      μp₁ p (U₁ p) = μp₂ p (U₂ p)) :
    c * D₂.c = D₁.c := by
  classical
  -- the box of the split side
  have hs₂ : {y : AdelicGroupPoints E GLₙ | infinite E GLₙ y ∈ W ∧
      localGLEquiv E n (.inr p₁) (atPlace E GLₙ (.inr p₁) y) ∈ V₁ ∧
      localGLEquiv E n (.inr p₂) (atPlace E GLₙ (.inr p₂) y) ∈ V₂ ∧
      ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
        atPlace E GLₙ (.inr p) y ∈ glIntegralSubgroup E n p} =
      {y | infinite E GLₙ y ∈ W ∧ ∀ p, atPlace E GLₙ (.inr p) y ∈ U₂ p} := by
    ext y
    simp only [Set.mem_ofPred_eq, hV₁, hV₂, ← hU₂v, OpenSubgroup.mem_toSubgroup]
    constructor
    · rintro ⟨hW, h1, h2, h⟩
      refine ⟨hW, fun p => ?_⟩
      by_cases hp1 : p = p₁
      · rw [hp1]; exact h1
      by_cases hp2 : p = p₂
      · rw [hp2]; exact h2
      exact h p hp1 hp2
    · rintro ⟨hW, h⟩
      exact ⟨hW, h p₁, h p₂, fun p _ _ => h p⟩
  -- the box of the division side
  have hs₁ : {y : AdelicGroupPoints E Gₐ | (GeneralLinearGroupPoints.infiniteEquiv E n).symm
          (Units.mapEquiv sInf.toRingEquiv.toMulEquiv
            (finiteAlgebraInfiniteUnitEquiv E A (infinite E Gₐ y))) ∈ W ∧
      Units.mapEquiv t₁.toRingEquiv.toMulEquiv
          (finiteAlgebraPlaceUnitEquiv E A p₁ (atPlace E Gₐ (.inr p₁) y)) ∈ V'₁ ∧
      Units.mapEquiv t₂.toRingEquiv.toMulEquiv
          (finiteAlgebraPlaceUnitEquiv E A p₂ (atPlace E Gₐ (.inr p₂) y)) ∈ V'₂ ∧
      ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
        atPlace E Gₐ (.inr p) y ∈ U' (.inr p)} =
      {y | infinite E Gₐ y ∈ W₁ ∧ ∀ p, atPlace E Gₐ (.inr p) y ∈ U₁ p} := by
    ext y
    simp only [Set.mem_ofPred_eq, hW₁, hV'₁, hV'₂]
    constructor
    · rintro ⟨hW, h1, h2, h⟩
      refine ⟨hW, fun p => ?_⟩
      by_cases hp1 : p = p₁
      · rw [hp1]; exact h1
      by_cases hp2 : p = p₂
      · rw [hp2]; exact h2
      have h' := h p hp1 hp2
      rw [← hU₁v p hp1 hp2] at h'
      exact h'
    · rintro ⟨hW, h⟩
      refine ⟨hW, h p₁, h p₂, fun p hp1 hp2 => ?_⟩
      rw [← hU₁v p hp1 hp2]
      exact h p
  -- the finite set of places and the products of volumes
  set T : Finset (Langlands.Global.FinitePlace E) := D₁.Ebad ∪ D₂.Ebad ∪ {p₁, p₂} with hT
  set T₂ : Finset (Langlands.Global.FinitePlace E) := (T.erase p₁).erase p₂ with hT₂
  have hp₁T : p₁ ∈ T := by simp [hT]
  have hp₂T : p₂ ∈ T.erase p₁ := by simp [hT, Ne.symm hp]
  have hprod₁ : ∏ p ∈ D₁.Ebad, μp₁ p (U₁ p) =
      μp₁ p₁ (U₁ p₁) * (μp₁ p₂ (U₁ p₂) * ∏ p ∈ T₂, μp₁ p (U₁ p)) := by
    rw [hT₂, Finset.mul_prod_erase (T.erase p₁) (fun p => μp₁ p (U₁ p)) hp₂T,
      Finset.mul_prod_erase T (fun p => μp₁ p (U₁ p)) hp₁T]
    exact Finset.prod_subset (by intro p hp; simp [hT, hp]) fun p _ hp => D₁.measure_eq_one p hp
  have hprod₂ : ∏ p ∈ D₂.Ebad, μp₂ p (U₂ p) =
      μp₂ p₁ (U₂ p₁) * (μp₂ p₂ (U₂ p₂) * ∏ p ∈ T₂, μp₂ p (U₂ p)) := by
    rw [hT₂, Finset.mul_prod_erase (T.erase p₁) (fun p => μp₂ p (U₂ p)) hp₂T,
      Finset.mul_prod_erase T (fun p => μp₂ p (U₂ p)) hp₁T]
    exact Finset.prod_subset (by intro p hp; simp [hT, hp]) fun p _ hp => D₂.measure_eq_one p hp
  have hπ : ∏ p ∈ T₂, μp₁ p (U₁ p) = ∏ p ∈ T₂, μp₂ p (U₂ p) := by
    refine Finset.prod_congr rfl fun p hpT => ?_
    have h2 : p ≠ p₂ := Finset.ne_of_mem_erase hpT
    have h1 : p ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hpT)
    exact hloc p h1 h2
  -- nonvanishing and finiteness
  have hne₁ : ∀ p, μp₁ p (U₁ p) ≠ 0 := fun p => measure_openSubgroup_ne_zero (μp₁ p) (U₁ p)
  have hne₂ : ∀ p, μp₂ p (U₂ p) ≠ 0 := fun p => measure_openSubgroup_ne_zero (μp₂ p) (U₂ p)
  have hfin₁ : ∀ p, μp₁ p (U₁ p) ≠ ⊤ := fun p => (hU₁ p).measure_lt_top.ne
  have hfin₂ : ∀ p, μp₂ p (U₂ p) ≠ ⊤ := fun p => (hU₂ p).measure_lt_top.ne
  have hGT := hbox μinf₂ W V₁ V₂ V'₁ V'₂ hWm hW0 hWt
    hV₁m (hμV₁ ▸ hne₂ p₁) (hμV₁ ▸ hfin₂ p₁) hV₂m (hμV₂ ▸ hne₂ p₂) (hμV₂ ▸ hfin₂ p₂)
    hV'₁m (hμV'₁ ▸ hne₁ p₁) (hμV'₁ ▸ hfin₁ p₁) hV'₂m (hμV'₂ ▸ hne₁ p₂) (hμV'₂ ▸ hfin₁ p₂)
  rw [hs₂, hs₁, hμV₁, hμV₂, hμV'₁, hμV'₂] at hGT
  have hbox₂ := D₂.box W hWm hW0 hWt
  have hbox₁ := D₁.box W₁ hW₁m (hμW ▸ hW0) (hμW ▸ hWt)
  rw [hprod₂] at hbox₂
  rw [hprod₁, hμW, hπ] at hbox₁
  exact constant_mul_eq_of_boxes hc.le D₁.c_pos.le D₂.c_pos.le hW0 hWt
    (hne₂ p₁) (hfin₂ p₁) (hne₂ p₂) (hfin₂ p₂) (hne₁ p₁) (hfin₁ p₁) (hne₁ p₂) (hfin₁ p₂)
    (Finset.prod_ne_zero_iff.mpr fun p _ => hne₂ p) (ENNReal.prod_ne_top fun p _ => hfin₂ p)
    hbox₂ hbox₁ hGT

end Langlands.TraceFormula
