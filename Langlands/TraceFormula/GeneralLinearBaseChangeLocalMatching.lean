import Langlands.TraceFormula.GeneralLinearBaseChangeHaarData
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData
import Langlands.TraceFormula.UnitCosetTransfer

/-! # Local centralizer and measure comparison for adelic norm pairs -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.BaseChange
open Langlands.JacquetLanglands Langlands.QuotientIntegration

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option maxRecDepth 4000

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l n : ℕ)

/-- The automorphism of the place group of `Res_{L/K} GL_n` induced by `σ`. -/
abbrev weilPlaceTwist (i : Place K) : PlaceGroupPoints K Wₙ i →* PlaceGroupPoints K Wₙ i :=
  GroupScheme.affinePointsTarget Wₙ (unitGaloisAut K L GLₙ σ).asIso.hom (placeCompletion K i)

omit [NumberField L] in
theorem continuous_weilPlaceTwist (i : Place K) :
    Continuous (weilPlaceTwist K L σ n i) :=
  GroupScheme.continuous_affinePointsTarget Wₙ _ _

omit [NumberField L] in
/-- The adelic automorphism acts place by place. -/
theorem atPlace_weilAmbientTwist (g : AdelicGroupPoints K Wₙ) (i : Place K) :
    atPlace K Wₙ i (adelicAut K (unitGaloisAut K L GLₙ σ) g) =
      weilPlaceTwist K L σ n i (atPlace K Wₙ i g) := by
  rw [adelicAut_apply, atPlace_map]

theorem localize_weil_rational (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    {r : AdelicGroupPoints K Wₙ} {a : GL (Fin n) L}
    (hr : weilAdelicMap K L n r = AdelicGL.rational L n a) (i : Place K) :
    localPointsEquiv K L n i (atPlace K Wₙ i r) =
      Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom a := by
  have he : Matrix.GeneralLinearGroup.map (placeRingHom K L i) (weilAdelicMap K L n r) =
      localPointsEquiv K L n i (atPlace K Wₙ i r) := hloc K L n r i
  rw [← he, hr, map_placeRingHom_rational]

theorem localize_gl_rational {q : AdelicGroupPoints K GLₙ} {Q₀ : GL (Fin n) K}
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n q = AdelicGL.rational K n Q₀)
    (i : Place K) :
    localGLEquiv K n i (atPlace K GLₙ i q) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) Q₀ := by
  rw [← map_adeleProjection_adelicHomeomorph, hq]
  ext a b
  exact (adeleProjection K i).commutes (Q₀ a b)

set_option maxHeartbeats 1200000 in
/-- An adelic norm relation localizes with the same rational conjugating matrix at each place. -/
theorem localize_adelic_norm_relation (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    {r : AdelicGroupPoints K Wₙ} {q : AdelicGroupPoints K GLₙ} {y : GL (Fin n) L}
    (h : weilAdelicMap K L n (weilAdelicNorm K L n σ l r) * AdelicGL.rational L n y =
      AdelicGL.rational L n y * glAdelicMap K L n q) (i : Place K) :
    let x := Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom y
    x⁻¹ * cyclicNorm (localGalois K L σ i) l (localPointsEquiv K L n i (atPlace K Wₙ i r)) * x =
      Langlands.BaseChange.baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
        (localGLEquiv K n i (atPlace K GLₙ i q)) := by
  have hproj (g : AdelicGroupPoints K Wₙ) :
      Matrix.GeneralLinearGroup.map (placeRingHom K L i) (weilAdelicMap K L n g) =
        localPointsEquiv K L n i (atPlace K Wₙ i g) := hloc K L n g i
  have hh := congrArg (Matrix.GeneralLinearGroup.map (n := Fin n) (placeRingHom K L i)) h
  simp only [map_mul, hproj, map_placeRingHom_rational, glAdelicMap, map_placeRingHom_inclusion,
    weilAdelicNorm, localPointsEquiv_atPlace_norm] at hh
  dsimp only
  rw [mul_assoc, hh, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Local cyclicity, regularity and the localized conjugacy identities of an adelic norm pair. -/
structure AdelicNormPairLocalData (r : AdelicGroupPoints K Wₙ) (q : AdelicGroupPoints K GLₙ)
    (y : GL (Fin n) L) : Prop where
  cyclic : IsCyclicAlgebra σ l
  regular : ∀ i, IsRegularSemisimple (localGLEquiv K n i (atPlace K GLₙ i q))
  relation : ∀ i : Place K,
    let x := Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom y
    x⁻¹ * cyclicNorm (localGalois K L σ i) l (localPointsEquiv K L n i (atPlace K Wₙ i r)) * x =
      Langlands.BaseChange.baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
        (localGLEquiv K n i (atPlace K GLₙ i q))

set_option maxHeartbeats 1200000 in
theorem adelicNormPairLocalData_of_rational (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (hσ : IsCyclicAlgebra σ l) {r : AdelicGroupPoints K Wₙ} {q : AdelicGroupPoints K GLₙ}
    {y : GL (Fin n) L} {Q₀ : GL (Fin n) K}
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n q = AdelicGL.rational K n Q₀)
    (hs : IsRegularSemisimple Q₀)
    (h : weilAdelicMap K L n (weilAdelicNorm K L n σ l r) * AdelicGL.rational L n y =
      AdelicGL.rational L n y * glAdelicMap K L n q) :
    AdelicNormPairLocalData K L σ l n r q y := by
  refine ⟨hσ, fun i => ?_, localize_adelic_norm_relation K L σ l n hloc h⟩
  rw [localize_gl_rational K n hq]
  change ((Q₀ : Matrix (Fin n) (Fin n) K).map
    (algebraMap K (placeCompletion K i))).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact (Polynomial.separable_map _).mpr hs

namespace AdelicNormPairLocalData

variable {K L σ l n} {r : AdelicGroupPoints K Wₙ} {q : AdelicGroupPoints K GLₙ} {y : GL (Fin n) L}
  (h : AdelicNormPairLocalData K L σ l n r q y) (i : Place K)

local notation "P" => localPointsHomeomorph K L n i
local notation "Q" => localGLHomeomorph K n i
local notation "θᵢ" => weilPlaceTwist K L σ n i
local notation "rᵢ" => atPlace K Wₙ i r
local notation "qᵢ" => atPlace K GLₙ i q
local notation "idᵢ" => MonoidHom.id (PlaceGroupPoints K GLₙ i)
local notation "xᵢ" =>
  Matrix.GeneralLinearGroup.map (AlgHom.toRingHom (upperRationalLocalMap K L i)) y

/-- The local centralizer comparison attached to the rational conjugator. -/
def centralizerEquiv : twistedCentralizer θᵢ rᵢ ≃ₜ* twistedCentralizer idᵢ qᵢ :=
  localCentralizerEquiv P θᵢ (localPointsEquiv_twist K L σ n i) Q rᵢ qᵢ
    (isCyclicAlgebra_localGalois K L σ l i h.cyclic) (h.regular i) xᵢ (h.relation i)
    (isEmbedding_localBaseChange K L n i)

theorem baseChange_centralizerEquiv (t : twistedCentralizer θᵢ rᵢ) :
    Langlands.BaseChange.baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
      (Q (h.centralizerEquiv i t).val) = xᵢ⁻¹ * P t.val * xᵢ :=
  baseChange_localCentralizerEquiv P θᵢ (localPointsEquiv_twist K L σ n i) Q rᵢ qᵢ
    (isCyclicAlgebra_localGalois K L σ l i h.cyclic) (h.regular i) xᵢ (h.relation i)
    (isEmbedding_localBaseChange K L n i) t

omit [NumberField L] in
include h in
theorem ordinaryCentralizer_mul_comm (a b : twistedCentralizer idᵢ qᵢ) : a * b = b * a := by
  let e := subgroupContinuousMulEquiv Q (twistedCentralizer idᵢ qᵢ) (glCentralizer (Q qᵢ))
    (map_mem_glCentralizer_iff Q qᵢ)
  apply e.injective
  rw [map_mul, map_mul]
  exact glCentralizer_mul_comm (h.regular i) _ _

include h in
theorem twistedCentralizer_mul_comm (a b : twistedCentralizer θᵢ rᵢ) : a * b = b * a := by
  apply (h.centralizerEquiv i).injective
  rw [map_mul, map_mul]
  exact h.ordinaryCentralizer_mul_comm i _ _

set_option maxHeartbeats 1200000 in
/-- Local concordance gives equality for the chosen measures and transported centralizer Haar. -/
theorem orbitalIntegral_eq {S : Finset (Place K)}
    (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
    (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)
    (φ : GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
    (f : GeneralLinear n (placeCompletion K i) → ℂ)
    (hconc : AreConcordant (localGalois K L σ i) l
      (NF.coordinateMeasure Q) (NE.coordinateMeasure P) φ f)
    (mC : Measure (twistedCentralizer θᵢ rᵢ)) [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer θᵢ rᵢ)))
    (ν₂ : Measure (LeftQuotient (twistedCentralizer idᵢ qᵢ)))
    (h₁ : IsCompatible _ (NE.localMeasure i) mC ν₁)
    (h₂ : IsCompatible _ (NF.localMeasure i) (Measure.map (h.centralizerEquiv i) mC) ν₂) :
    twistedOrbitalIntegral θᵢ rᵢ ν₁ (φ ∘ P) =
      twistedOrbitalIntegral idᵢ qᵢ ν₂ (f ∘ Q) := by
  have hE : Measure.map (P).symm (NE.coordinateMeasure P) = NE.localMeasure i :=
    MeasurableEquiv.map_symm_map (P).toHomeomorph.toMeasurableEquiv
  have hF : Measure.map (Q).symm (NF.coordinateMeasure Q) = NF.localMeasure i :=
    MeasurableEquiv.map_symm_map (Q).toHomeomorph.toMeasurableEquiv
  exact twistedOrbitalIntegral_eq_of_concordant P θᵢ (localPointsEquiv_twist K L σ n i)
    Q rᵢ qᵢ (isCyclicAlgebra_localGalois K L σ l i h.cyclic) (h.regular i) xᵢ (h.relation i)
    (isEmbedding_localBaseChange K L n i) _ _ φ f hconc mC ν₁ ν₂ (hE ▸ h₁) (hF ▸ h₂)

end AdelicNormPairLocalData

/-- A left-invariant measure on a group with commutative multiplication is right invariant. -/
theorem isMulRightInvariant_of_forall_mul_comm {G : Type*} [Mul G] [MeasurableSpace G]
    (m : Measure G) [m.IsMulLeftInvariant] (h : ∀ a b : G, a * b = b * a) :
    m.IsMulRightInvariant := by
  constructor
  intro g
  rw [show (· * g) = (g * ·) from funext (fun x => h x g)]
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self g

end Langlands.TraceFormula
