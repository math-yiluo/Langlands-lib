import Langlands.TraceFormula.RationalOrbitalScale
import Langlands.TraceFormula.LocalRationalCentralizerIso
import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv
import Langlands.Analysis.Local.CocompactCentralizerCovolume
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Langlands.JacquetLanglands.DivisionWeylMeasure
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.BaseChange.GeneralLinearFiniteAlgebra

/-!
# Orbital integrals at corresponding rational points of `GL_n` and a division algebra

For a central division algebra over a number field that remains a division algebra at two
finite places, and for the norm-one adelic groups of `GL_n` and of its unit group decomposed
at these places, the orbital integrals of factorizable functions with matching local factors
at corresponding rational points agree up to one positive constant.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Polynomial
open scoped CategoryTheory.MonObj TensorProduct NNReal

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

local instance divisionRationalOrbitalMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance divisionRationalOrbitalMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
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

set_option synthInstance.maxHeartbeats 400000 in
/-- One constant for the comparison of the orbital integrals at all corresponding rational
points, for factorizable functions with matching factors at the two division places. -/
theorem exists_divisionRationalOrbitalScale
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G) (hne : p₁ ≠ p₂)
    (hcpt : CompactSpace (LeftQuotient (rationalNormOneSubgroup F D)))
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (∃ (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂))
          (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂)),
        μJ.IsHaarMeasure ∧ μJ'.IsHaarMeasure ∧
        Measure.map (chartedNormOneDecomposition qG hne (finiteMatrixChart (n := n) p₁)
            (finiteMatrixChart (n := n) p₂)) ((m₁.prod m₂).prod μJ) =
          (Measure.haar : Measure (normOneSubgroup F G)) ∧
        Measure.map (chartedNormOneDecomposition qD hne (placeChart A p₁ t₁)
            (placeChart A p₂ t₂)) ((m₁'.prod m₂').prod μJ') =
          (Measure.haar : Measure (normOneSubgroup F D)) ∧
        Measure.map (C.normOneAwayHomeomorph hn hD hdiv qD qG).symm μJ = κ • μJ') ∧
      ∀ (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D),
        Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
          (finiteAlgebraRationalUnit r') →
        let DG := chartedNormOneDecomposition qG hne (finiteMatrixChart (n := n) p₁)
          (finiteMatrixChart (n := n) p₂)
        let DD := chartedNormOneDecomposition qD hne (placeChart A p₁ t₁) (placeChart A p₂ t₂)
        let Φ₁ := C.normOneAwayHomeomorph hn hD hdiv qD qG
        let δ := rationalNormOne F G r
        let δ' := rationalNormOne F D r'
        ∀ (f₁ : GeneralLinear n (FiniteCompletion F p₁) → ℂ)
          (f₂ : GeneralLinear n (FiniteCompletion F p₂) → ℂ) (f₁' : Δ₁ˣ → ℂ) (f₂' : Δ₂ˣ → ℂ)
          (W' : normOneAwayTwoFinitePlaces F D p₁ p₂ → ℂ),
        AreMatching m₁ m₁' f₁ f₁' → AreMatching m₂ m₂' f₂ f₂' →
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
          orbitalIntegral δ ν
              (fun y => f₁ (DG.symm y).1.1 * f₂ (DG.symm y).1.2 * W' (Φ₁.symm (DG.symm y).2)) =
            orbitalIntegral δ' ν' (fun y => ((κ : ℝ) : ℂ) *
              (f₁' (DD.symm y).1.1 * f₂' (DD.symm y).1.2 * W' (DD.symm y).2)) := by
  have := hcpt
  have : T2Space Δ₁ˣ := units_t2Space (FiniteCompletion F p₁) Δ₁
  have : T2Space Δ₂ˣ := units_t2Space (FiniteCompletion F p₂) Δ₂
  have : LocallyCompactSpace Δ₁ˣ := units_locallyCompactSpace (FiniteCompletion F p₁) Δ₁
  have : LocallyCompactSpace Δ₂ˣ := units_locallyCompactSpace (FiniteCompletion F p₂) Δ₂
  have : SecondCountableTopology Δ₁ˣ :=
    DivisionWeylTorus.units_secondCountableTopology (F := FiniteCompletion F p₁)
  have : SecondCountableTopology Δ₂ˣ :=
    DivisionWeylTorus.units_secondCountableTopology (F := FiniteCompletion F p₂)
  have : m₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₁
  have : m₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₂
  have : m₁'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₁'
  have : m₂'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₂'
  have : m₁.IsMulRightInvariant := generalLinear_haar_rightInvariant (FiniteCompletion F p₁) n m₁
  have : m₂.IsMulRightInvariant := generalLinear_haar_rightInvariant (FiniteCompletion F p₂) n m₂
  have : m₁'.IsMulRightInvariant := divisionUnits_haar_rightInvariant (FiniteCompletion F p₁) Δ₁ m₁'
  have : m₂'.IsMulRightInvariant := divisionUnits_haar_rightInvariant (FiniteCompletion F p₂) Δ₂ m₂'
  obtain ⟨κ, hκ0, hμ, hκ⟩ := exists_rationalOrbitalScale C hn hD hG hdiv qD qG hne
    (finiteMatrixChart (n := n) p₁) (finiteMatrixChart (n := n) p₂)
    (placeChart A p₁ t₁) (placeChart A p₂ t₂) m₁ m₂ m₁' m₂'
  refine ⟨κ, hκ0, hμ, ?_⟩
  intro r r' hcorr _ _ _ δ δ' f₁ f₂ f₁' f₂' W' hm₁ hm₂ μC _ _ _ μC' _ _ _ ν νR ν' νR'
    hν hνR hν' hνR' hmass
  obtain ⟨Ψ₁, hΨ₁, hM₁⟩ := exists_localCentralizerIso p₁ t₁ r r' hcorr m₁ m₁'
  obtain ⟨Ψ₂, hΨ₂, hM₂⟩ := exists_localCentralizerIso p₂ t₂ r r' hcorr m₂ m₂'
  have hcomm : ∀ a b : Z[δ], a * b = b * a :=
    centralizer_commutative_of_isRegularSemisimple δ
      (GeneralLinearGroupPoints.adelicHomeomorph_rational F n r) hcorr.1.1
  have hfin' : νR' Set.univ ≠ ⊤ := by
    have := hνR'.regular
    exact measure_univ_ne_top_of_cocompact_centralizer (rationalNormOneSubgroup F D) δ'
      ⟨r', rfl⟩ νR'
  have hfin : νR Set.univ ≠ ⊤ := hmass ▸ hfin'
  exact hκ r r' hcorr Ψ₁ Ψ₂ hΨ₁ hΨ₂ f₁ f₂ f₁' f₂' W' (hM₁ f₁ f₁' hm₁) (hM₂ f₂ f₂' hm₂) hcomm
    μC μC' ν νR ν' νR' hν hνR hν' hνR' hfin hmass

end Langlands.TraceFormula
