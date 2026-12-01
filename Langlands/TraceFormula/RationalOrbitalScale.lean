import Langlands.TraceFormula.MatchingOrbitalScale
import Langlands.TraceFormula.RationalCentralizerPartners
import Langlands.TraceFormula.DivisionAlgebraAwayPartners
import Langlands.Global.AdelicNormOneHaarRightInvariantProof

/-!
# The scale in the comparison of rational orbital integrals

For `GL_n` and the unit group of a central division algebra over a number field, with the
norm-one adelic groups decomposed at two finite places in local charts, this module produces
one positive constant `κ` such that, for all corresponding rational points and all local
data matching through isomorphisms of centralizers compatible with the rational centralizers,
the orbital integrals of factorizable functions on the two norm-one groups agree up to `κ`
for all centralizer measures with equal finite rational covolumes.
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
open Langlands.QuotientIntegration Langlands.JacquetLanglands

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance rationalOrbitalScaleMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance rationalOrbitalScaleMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {X₁ X₂ X₁' X₂' : Type} [Group X₁] [Group X₂] [Group X₁'] [Group X₂']
  [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₁'] [TopologicalSpace X₂']
  [IsTopologicalGroup X₁] [IsTopologicalGroup X₂] [IsTopologicalGroup X₁']
  [IsTopologicalGroup X₂']
  [T2Space X₁] [T2Space X₂] [T2Space X₁'] [T2Space X₂']
  [LocallyCompactSpace X₁] [LocallyCompactSpace X₂] [LocallyCompactSpace X₁']
  [LocallyCompactSpace X₂']
  [SecondCountableTopology X₁] [SecondCountableTopology X₂] [SecondCountableTopology X₁']
  [SecondCountableTopology X₂']
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₁'] [MeasurableSpace X₂']
  [BorelSpace X₁] [BorelSpace X₂] [BorelSpace X₁'] [BorelSpace X₂']

set_option synthInstance.maxHeartbeats 400000 in
/-- One constant for the comparison of the orbital integrals at all corresponding rational
points of `GL_n` and of the unit group of a central division algebra. -/
theorem exists_rationalOrbitalScale
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G) (hne : p₁ ≠ p₂)
    (c₁ : PlaceGroupPoints F G (.inr p₁) ≃ₜ* X₁) (c₂ : PlaceGroupPoints F G (.inr p₂) ≃ₜ* X₂)
    (c₁' : PlaceGroupPoints F D (.inr p₁) ≃ₜ* X₁') (c₂' : PlaceGroupPoints F D (.inr p₂) ≃ₜ* X₂')
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (μ₁' : Measure X₁') (μ₂' : Measure X₂')
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure]
    [μ₂'.IsMulRightInvariant] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (∃ (μJ : Measure (normOneAwayTwoFinitePlaces F G p₁ p₂))
          (μJ' : Measure (normOneAwayTwoFinitePlaces F D p₁ p₂)),
        μJ.IsHaarMeasure ∧ μJ'.IsHaarMeasure ∧
        Measure.map (chartedNormOneDecomposition qG hne c₁ c₂) ((μ₁.prod μ₂).prod μJ) =
          (Measure.haar : Measure (normOneSubgroup F G)) ∧
        Measure.map (chartedNormOneDecomposition qD hne c₁' c₂') ((μ₁'.prod μ₂').prod μJ') =
          (Measure.haar : Measure (normOneSubgroup F D)) ∧
        Measure.map (C.normOneAwayHomeomorph hn hD hdiv qD qG).symm μJ = κ • μJ') ∧
      ∀ (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D),
        Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r)
          (finiteAlgebraRationalUnit r') →
        let DG := chartedNormOneDecomposition qG hne c₁ c₂
        let DD := chartedNormOneDecomposition qD hne c₁' c₂'
        let Φ₁ := C.normOneAwayHomeomorph hn hD hdiv qD qG
        let δ := rationalNormOne F G r
        let δ' := rationalNormOne F D r'
        ∀ (Ψ₁ : Z[(DG.symm δ).1.1] ≃ₜ* Z[(DD.symm δ').1.1])
          (Ψ₂ : Z[(DG.symm δ).1.2] ≃ₜ* Z[(DD.symm δ').1.2]),
        (∀ (P : F[X]) (z : RationalGroupPoints F G) (z' : RationalGroupPoints F D),
          (GeneralLinearGroupPoints.rationalEquiv F n z).val =
            aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P →
          (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P →
          ∀ hmem : (DG.symm (rationalNormOne F G z)).1.1 ∈ Z[(DG.symm δ).1.1],
            (Ψ₁ ⟨_, hmem⟩).val = (DD.symm (rationalNormOne F D z')).1.1) →
        (∀ (P : F[X]) (z : RationalGroupPoints F G) (z' : RationalGroupPoints F D),
          (GeneralLinearGroupPoints.rationalEquiv F n z).val =
            aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P →
          (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P →
          ∀ hmem : (DG.symm (rationalNormOne F G z)).1.2 ∈ Z[(DG.symm δ).1.2],
            (Ψ₂ ⟨_, hmem⟩).val = (DD.symm (rationalNormOne F D z')).1.2) →
        ∀ (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (f₁' : X₁' → ℂ) (f₂' : X₂' → ℂ)
          (W' : normOneAwayTwoFinitePlaces F D p₁ p₂ → ℂ),
        OrbitalMatchingVia (DG.symm δ).1.1 (DD.symm δ').1.1 Ψ₁ μ₁ μ₁' f₁ f₁' →
        OrbitalMatchingVia (DG.symm δ).1.2 (DD.symm δ').1.2 Ψ₂ μ₂ μ₂' f₂ f₂' →
        (∀ a b : Z[δ], a * b = b * a) →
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
          νR Set.univ ≠ ⊤ → νR Set.univ = νR' Set.univ →
          orbitalIntegral δ ν
              (fun y => f₁ (DG.symm y).1.1 * f₂ (DG.symm y).1.2 * W' (Φ₁.symm (DG.symm y).2)) =
            orbitalIntegral δ' ν' (fun y => ((κ : ℝ) : ℂ) *
              (f₁' (DD.symm y).1.1 * f₂' (DD.symm y).1.2 * W' (DD.symm y).2)) := by
  let DG := chartedNormOneDecomposition qG hne c₁ c₂
  let DD := chartedNormOneDecomposition qD hne c₁' c₂'
  let Φ₁ := C.normOneAwayHomeomorph hn hD hdiv qD qG
  have := AdelicGroupPoints.normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have := AdelicGroupPoints.normOneHaarRightInvariant F D hD.smooth hD.connectedSpace
  have hJ : IsClosed (normOneAwayTwoFinitePlaces F G p₁ p₂ : Set (normOneSubgroup F G)) :=
    isClosed_eq (normOneTwoFinitePlaceProjection F G p₁ p₂).continuous continuous_const
  have hJ' : IsClosed (normOneAwayTwoFinitePlaces F D p₁ p₂ : Set (normOneSubgroup F D)) :=
    isClosed_eq (normOneTwoFinitePlaceProjection F D p₁ p₂).continuous continuous_const
  have : LocallyCompactSpace (normOneAwayTwoFinitePlaces F G p₁ p₂) := hJ.locallyCompactSpace
  have : LocallyCompactSpace (normOneAwayTwoFinitePlaces F D p₁ p₂) := hJ'.locallyCompactSpace
  have : SecondCountableTopology (normOneAwayTwoFinitePlaces F G p₁ p₂) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (normOneAwayTwoFinitePlaces F D p₁ p₂) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨κ, hκ0, hμ, hκ⟩ := exists_orbitalIntegralScale DG DD Φ₁.symm μ₁ μ₂ μ₁' μ₂'
    (Measure.haar : Measure (normOneSubgroup F G)) (Measure.haar : Measure (normOneSubgroup F D))
  refine ⟨κ, hκ0, hμ, ?_⟩
  intro r r' hcorr _ _ _ δ δ' Ψ₁ Ψ₂ hΨ₁ hΨ₂ f₁ f₂ f₁' f₂' W' hm₁ hm₂ hcomm
    μC _ _ _ μC' _ _ _ ν νR ν' νR' hν hνR hν' hνR' hfin hmass
  obtain ⟨h, hr⟩ := C.exists_awayConjugator hne r r' hcorr.1.1 hcorr.2.2
  let x := normOneAwayProjection F G p₁ p₂ qG h
  have hx := C.normOneAwayHomeomorph_symm_conj_awayFactor hn hD hdiv qD qG hne h r r r' r' X
    (by rw [aeval_X]) (by rw [aeval_X]) hr
  refine hκ δ δ' Ψ₁ Ψ₂ x hx f₁ f₂ f₁' f₂' W' hm₁ hm₂ hcomm (rationalNormOneSubgroup F G)
    (rationalNormOneSubgroup F D) (RationalPartners r r') ?_
    (exists_rationalPartner_of_split r r' hcorr) (exists_rationalPartner_of_division r r' hcorr)
    μC μC' ν νR ν' νR' hν hνR hν' hνR' hfin hmass
  rintro c c' ⟨P, z, z', rfl, rfl, hz, hz'⟩ h₁ h₂ h₃
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact (hΨ₁ P z z' hz hz' h₁).symm
  · exact (hΨ₂ P z z' hz hz' h₂).symm
  · exact (C.normOneAwayHomeomorph_symm_conj_awayFactor hn hD hdiv qD qG hne h r z r' z' P
      hz hz' hr).symm

end Langlands.TraceFormula
