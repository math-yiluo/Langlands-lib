import Langlands.TraceFormula.DivisionAlgebraRationalOrbitalComparison
import Langlands.TraceFormula.AwayTestFactor
import Langlands.TraceFormula.PositiveAverageAwayComparison

/-!
# Orbital integrals of locally matching restricted products at corresponding rational points

For restricted product test functions on `GL_n` and on the unit group of a central division
algebra over a number field whose factors match at the two division places and correspond
through the charts elsewhere, the orbital integrals of the canonical averages at corresponding
rational points agree up to one positive constant, for all centralizer measures with equal
rational covolumes.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Polynomial
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange
open FiniteAlgebraUnits.PlaceChart (placeChart)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance productOrbitalMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance productOrbitalMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

local instance (p : Langlands.Global.FinitePlace F) : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
local instance (p : Langlands.Global.FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
  FiniteCompletion.isNonarchimedeanLocalField p
local instance (p : Langlands.Global.FinitePlace F) : MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) := borel _
local instance (p : Langlands.Global.FinitePlace F) : BorelSpace (GeneralLinear n (FiniteCompletion F p)) := ⟨rfl⟩
local instance (p : Langlands.Global.FinitePlace F) : T2Space (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F p) n
local instance (p : Langlands.Global.FinitePlace F) : LocallyCompactSpace (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n
local instance (p : Langlands.Global.FinitePlace F) : SecondCountableTopology (GeneralLinear n (FiniteCompletion F p)) :=
  LocalFieldTopology.generalLinear_secondCountableTopology (FiniteCompletion F p) n

variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion F p₁) Δ₁]
  [FiniteDimensional (FiniteCompletion F p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion F p₁) Δ₁] [IsTopologicalRing Δ₁]
  {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion F p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion F p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂]
  [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion F p₂) Δ₂] [IsTopologicalRing Δ₂]

local instance : MeasurableSpace Δ₁ˣ := borel _
local instance : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance : MeasurableSpace Δ₂ˣ := borel _
local instance : BorelSpace Δ₂ˣ := ⟨rfl⟩

section Linearity

omit [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] in
/-- The canonical average commutes with multiplication by a constant. -/
theorem canonicalNormOneAverage_const_mul (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H) (a : ℂ)
    (f : AdelicGroupPoints F H → ℂ) :
    canonicalNormOneAverage F H hH (fun x => a * f x) =
      fun y => a * canonicalNormOneAverage F H hH f y := by
  funext y
  unfold canonicalNormOneAverage
  exact integral_const_mul a _

end Linearity

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- One constant for the comparison of the orbital integrals of the canonical averages of
locally matching restricted products at all corresponding rational points. -/
theorem exists_productOrbitalScale
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hne : p₁ ≠ p₂)
    (hcpt : CompactSpace (LeftQuotient (rationalNormOneSubgroup F D)))
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      (∃ κ c₂ : ℝ≥0, κ ≠ 0 ∧ c₂ ≠ 0 ∧ c = κ / c₂ ∧
        (∃ (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂))
            (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂)),
          μJ.IsHaarMeasure ∧ μJ'.IsHaarMeasure ∧
          Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F G hG) hne
              (finiteMatrixChart (n := n) p₁) (finiteMatrixChart (n := n) p₂))
              ((m₁.prod m₂).prod μJ) =
            (Measure.haar : Measure (normOneSubgroup F G)) ∧
          Measure.map (chartedNormOneDecomposition (canonicalNormOneProjection F D hD) hne
              (placeChart A p₁ t₁) (placeChart A p₂ t₂)) ((m₁'.prod m₂').prod μJ') =
            (Measure.haar : Measure (normOneSubgroup F D)) ∧
          Measure.map (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
            (canonicalNormOneProjection F G hG)).symm μJ = κ • μJ') ∧
        ∀ (hwD : AdelicGroupPoints F D → ℝ≥0∞) (hwG : AdelicGroupPoints F G → ℝ≥0∞),
          (∀ y : awayTwoFinitePlaces F D p₁ p₂, hwD y.val = hwG (C.awayHomeomorph y).val) →
          ∀ a : normOneAwayTwoFinitePlaces F D p₁ p₂,
            canonicalNormOneLintegralAverage F D hD hwD a.val =
              (c₂ : ℝ≥0∞) * canonicalNormOneLintegralAverage F G hG hwG
                (C.normOneAwayHomeomorph hn hD hdiv (canonicalNormOneProjection F D hD)
                  (canonicalNormOneProjection F G hG) a).val) ∧
      ∀ (S : Finset (Langlands.Global.FinitePlace F)), C.exceptional ⊆ S →
      ∀ (aInf : GeneralLinear n (InfiniteAdeleRing F) → ℂ)
        (b : ∀ p : Langlands.Global.FinitePlace F, GeneralLinear n (FiniteCompletion F p) → ℂ)
        (f₁' : Δ₁ˣ → ℂ) (f₂' : Δ₂ˣ → ℂ),
        AreMatching m₁ m₁' (b p₁) f₁' → AreMatching m₂ m₂' (b p₂) f₂' →
      ∀ (φ' : ∀ p : Langlands.Global.FinitePlace F, PlaceGroupPoints F D (.inr p) → ℂ),
        (∀ x : PlaceGroupPoints F D (.inr p₁), φ' p₁ x =
          f₁' (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₁ x))) →
        (∀ x : PlaceGroupPoints F D (.inr p₂), φ' p₂ x =
          f₂' (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₂ x))) →
        (∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
          φ' p x = b p (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
            (finiteAlgebraPlaceUnitEquiv F A p x))) →
      ∀ (f : AdelicGroupPoints F G → ℂ) (f' : AdelicGroupPoints F D → ℂ),
        IsAdelicInfiniteFactorization F G S
          (fun x => aInf (GeneralLinearGroupPoints.infiniteEquiv F n x))
          (fun p x => b p (localGLEquiv F n (.inr p) x))
          (fun p => glIntegralSubgroup F n p) f →
        IsAdelicInfiniteFactorization F D S
          (fun x => aInf (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
            (finiteAlgebraInfiniteUnitEquiv F A x)))
          φ' (fun p => C.levels (.inr p)) f' →
      ∀ (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D),
        Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
          (finiteAlgebraRationalUnit r') →
        let δ := rationalNormOne F G r
        let δ' := rationalNormOne F D r'
        ∀ (μC : Measure Z[δ]) [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC]
          [μC.IsOpenPosMeasure]
          (μC' : Measure Z[δ']) [μC'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC']
          [μC'.IsOpenPosMeasure]
          (ν : Measure (LeftQuotient Z[δ]))
          (νR : Measure (LeftQuotient ((rationalNormOneSubgroup F G).subgroupOf Z[δ])))
          (ν' : Measure (LeftQuotient Z[δ']))
          (νR' : Measure (LeftQuotient ((rationalNormOneSubgroup F D).subgroupOf Z[δ']))),
          IsCompatible Z[δ] (Measure.haar : Measure (normOneSubgroup F G)) μC ν →
          IsCompatible ((rationalNormOneSubgroup F G).subgroupOf Z[δ]) μC Measure.count νR →
          IsCompatible Z[δ'] (Measure.haar : Measure (normOneSubgroup F D)) μC' ν' →
          IsCompatible ((rationalNormOneSubgroup F D).subgroupOf Z[δ']) μC' Measure.count νR' →
          νR Set.univ = νR' Set.univ →
          orbitalIntegral δ ν (canonicalNormOneAverage F G hG f) =
            orbitalIntegral δ' ν'
              (canonicalNormOneAverage F D hD (fun x => ((c : ℝ) : ℂ) * f' x)) := by
  let qD := canonicalNormOneProjection F D hD
  let qG := canonicalNormOneProjection F G hG
  obtain ⟨κ, hκ0, hμ, hκ⟩ := exists_divisionRationalOrbitalScale C hn hD hG hdiv qD qG hne hcpt
    t₁ t₂ m₁ m₁' m₂ m₂'
  obtain ⟨c₂, hc₂0, hlc₂, hc₂⟩ := exists_canonicalAverage_awayScale hD hG C.awayHomeomorph
    (C.awayHomeomorph_mem_canonicalSubgroup_iff hn hD hdiv)
    (DivisionAlgebraAwayCharts.canonicalSubgroup_division_le_away hD hdiv)
    (DivisionAlgebraAwayCharts.canonicalSubgroup_matrix_le_away hn) qD qG
  refine ⟨κ / c₂, div_ne_zero hκ0 hc₂0, ⟨κ, c₂, hκ0, hc₂0, rfl, hμ, hlc₂⟩, ?_⟩
  intro S hS aInf b f₁' f₂' hm₁ hm₂ φ' hφ₁ hφ₂ hφ f f' hf hf' r r' hcorr δ δ'
    μC _ _ _ μC' _ _ _ ν νR ν' νR' hν hνR hν' hνR' hmass
  have hp₁ : p₁ ∈ S := hS C.left_mem
  have hp₂ : p₂ ∈ S := hS C.right_mem
  let awG := awayTestFactor F G p₁ p₂ S
    (fun x => aInf (GeneralLinearGroupPoints.infiniteEquiv F n x))
    (fun p x => b p (localGLEquiv F n (.inr p) x)) (fun p => glIntegralSubgroup F n p)
  let awD := awayTestFactor F D p₁ p₂ S
    (fun x => aInf (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
      (finiteAlgebraInfiniteUnitEquiv F A x)))
    φ' (fun p => C.levels (.inr p))
  let DG := chartedNormOneDecomposition qG hne (finiteMatrixChart (n := n) p₁)
    (finiteMatrixChart (n := n) p₂)
  let DD := chartedNormOneDecomposition qD hne (placeChart A p₁ t₁) (placeChart A p₂ t₂)
  let Φ₁ := C.normOneAwayHomeomorph hn hD hdiv qD qG
  let WG : normOneAwayTwoFinitePlaces F G p₁ p₂ → ℂ := fun a =>
    canonicalNormOneAverage F G hG awG a.val
  let W' : normOneAwayTwoFinitePlaces F D p₁ p₂ → ℂ := fun a => WG (Φ₁ a)
  have hfG : canonicalNormOneAverage F G hG f = fun y =>
      b p₁ (DG.symm y).1.1 * b p₂ (DG.symm y).1.2 * W' (Φ₁.symm (DG.symm y).2) := by
    rw [eq_mul_awayTestFactor F G p₁ p₂ S _ _ _ f hf hp₁ hp₂ hne]
    have h := canonicalNormOneAverage_charted qG hne (finiteMatrixChart (n := n) p₁)
      (finiteMatrixChart (n := n) p₂) hG (b p₁) (b p₂) awG
      (fun z y => awayTestFactor_mul_inclusion F G p₁ p₂ S _ _ _ p₁ hp₁ (Or.inl rfl) z y)
      (fun z y => awayTestFactor_mul_inclusion F G p₁ p₂ S _ _ _ p₂ hp₂ (Or.inr rfl) z y)
    refine h.trans ?_
    funext y
    change _ * WG (DG.symm y).2 = _ * WG (Φ₁ (Φ₁.symm (DG.symm y).2))
    rw [Φ₁.apply_symm_apply]
  have hfD : canonicalNormOneAverage F D hD f' = fun y => ((c₂ : ℝ) : ℂ) *
      (f₁' (DD.symm y).1.1 * f₂' (DD.symm y).1.2 * W' (DD.symm y).2) := by
    rw [eq_mul_awayTestFactor F D p₁ p₂ S _ _ _ f' hf' hp₁ hp₂ hne]
    have hfun : (fun z => φ' p₁ (atPlace F D (.inr p₁) z) * φ' p₂ (atPlace F D (.inr p₂) z) *
        awD z) = fun z => f₁' (placeChart A p₁ t₁ (atPlace F D (.inr p₁) z)) *
          f₂' (placeChart A p₂ t₂ (atPlace F D (.inr p₂) z)) * awD z := by
      funext z
      rw [hφ₁, hφ₂]
      rfl
    have h := canonicalNormOneAverage_charted qD hne (placeChart A p₁ t₁) (placeChart A p₂ t₂)
      hD f₁' f₂' awD
      (fun z y => awayTestFactor_mul_inclusion F D p₁ p₂ S _ _ _ p₁ hp₁ (Or.inl rfl) z y)
      (fun z y => awayTestFactor_mul_inclusion F D p₁ p₂ S _ _ _ p₂ hp₂ (Or.inr rfl) z y)
    refine (congrArg (canonicalNormOneAverage F D hD) hfun).trans (h.trans ?_)
    funext y
    have hW := hc₂ awD awG (fun y => C.awayTestFactor_awayHomeomorph S hS aInf b φ' hφ y)
      (DD.symm y).2
    exact (congrArg (fun t => f₁' (DD.symm y).1.1 * f₂' (DD.symm y).1.2 * t) hW).trans
      (mul_left_comm _ _ _)
  have key := hκ r r' hcorr (b p₁) (b p₂) f₁' f₂' W' hm₁ hm₂ μC μC' ν νR ν' νR'
    hν hνR hν' hνR' hmass
  rw [hfG, canonicalNormOneAverage_const_mul, hfD]
  refine key.trans ?_
  have hc : (((κ / c₂ : ℝ≥0) : ℝ) : ℂ) * ((c₂ : ℝ) : ℂ) = ((κ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← NNReal.coe_mul, div_mul_cancel₀ κ hc₂0]
  have hX : ∀ X : ℂ, ((κ : ℝ) : ℂ) * X =
      (((κ / c₂ : ℝ≥0) : ℝ) : ℂ) * (((c₂ : ℝ) : ℂ) * X) := fun X => by
    rw [← mul_assoc, hc]
  congr 1
  funext y
  exact hX _

end Langlands.TraceFormula
