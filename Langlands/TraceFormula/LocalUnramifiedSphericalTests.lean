import Langlands.TraceFormula.LocalUnramifiedSphericalConcordance
import Langlands.Global.FiniteAdelicGL.PadicComparison

/-! # Unramified spherical tests on the completion groups -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain
open Langlands.BaseChange Langlands.Correspondence Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField FiniteExtension PlaceCompletion

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private def sphericalTestWithTopology {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (r : ℕ) (t : TopologicalSpace (GeneralLinear (r + 1) F.Carrier))
    (ht : t = F.canonicalGeneralLinearTopology (r + 1))
    (φ : SphericalHeckeAlgebra F r) : @SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) t :=
  ⟨φ, by subst t; exact φ.val.locallyConstant,
    by subst t; exact φ.val.hasCompactSupport⟩

/-- Read a spherical Hecke element as a test in the specified base completion. -/
def finiteSphericalTest {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K) (r : ℕ)
    (φ : SphericalHeckeAlgebra (CompletionPadic.padicField v) r) :
    SchwartzBruhat (FiniteLocalGL K (r + 1) v) :=
  sphericalTestWithTopology (CompletionPadic.padicField v) r _
    (FiniteAdelicGL.localGL_topology_eq K v (r + 1)) φ

@[simp] theorem finiteSphericalTest_apply {K : Type u} [Field K] [NumberField K]
    (v : Langlands.Global.FinitePlace K) (r : ℕ) (φ : SphericalHeckeAlgebra (CompletionPadic.padicField v) r)
    (g : FiniteLocalGL K (r + 1) v) : finiteSphericalTest v r φ g = φ g := rfl

/-- Read the upper spherical element as a test on the completion above the
specified base place, using the tower's residue-prime index. -/
def finiteTowerSphericalTest {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {v : Langlands.Global.FinitePlace K} (q : FinitePlacesAbove L v) (r : ℕ)
    (φ : SphericalHeckeAlgebra (towerPadicField v q.1) r) :
    SchwartzBruhat (FiniteLocalGL L (r + 1) q.1) :=
  sphericalTestWithTopology (towerPadicField v q.1) r _ (by
    unfold PadicField.canonicalGeneralLinearTopology PadicField.TopologicalData.generalLinearTopology
    rw [← tower_topology_eq v q.1]) φ

@[simp] theorem finiteTowerSphericalTest_apply {K L : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Langlands.Global.FinitePlace K} (q : FinitePlacesAbove L v) (r : ℕ)
    (φ : SphericalHeckeAlgebra (towerPadicField v q.1) r) (g : FiniteLocalGL L (r + 1) q.1) :
    finiteTowerSphericalTest q r φ g = φ g := rfl

section Local

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K) (r : ℕ)

local notation "Fv" => v.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "GF" => GeneralLinear (r + 1) Fv
local notation "GE" => GeneralLinear (r + 1) Ev
local notation "JF" => (FiniteAdelicGL.localIntegral K (r + 1) v : Set GF)
local notation "JE" => (GeneralLinearGroup.integralSubgroup (Fin (r + 1))
  (localIntegers K L v) : Set GE)

private def concordanceAt (σ : L ≃ₐ[K] L) (l : ℕ)
    (t : TopologicalSpace Fv) (ht : @IsTopologicalRing Fv t _)
    (upper : GE → ℂ) (lower : GF → ℂ) : Prop :=
  letI := t
  letI := ht
  letI : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (Sum.inr v)
  ∀ (μF : Measure GF) (μE : Measure GE), μF.IsHaarMeasure → μE.IsHaarMeasure →
    μF JF = 1 → μE JE = 1 →
    AreConcordant (F := Fv) (E := Ev) (localGalois K L σ (Sum.inr v)) l μF μE upper lower

omit [NumberField L] in
private theorem completionConcordance_of_canonical (σ : L ≃ₐ[K] L) (l : ℕ)
    (upper : GE → ℂ) (lower : GF → ℂ)
    (h : concordanceAt K L v r σ l (CompletionPadic.padicField v).canonicalTopologicalData.topology
      (by
        let F := CompletionPadic.padicField v
        let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
        let := heckeFieldValuativeRel F
        let := heckeFieldLocalField F
        exact inferInstanceAs (IsTopologicalRing F.Carrier)) upper lower) :
    concordanceAt K L v r σ l (inferInstanceAs (TopologicalSpace Fv)) inferInstance upper lower := by
  have htop (t₁ t₂ : TopologicalSpace Fv) (h : t₁ = t₂)
      (h₁ : @IsTopologicalRing Fv t₁ _) (h₂ : @IsTopologicalRing Fv t₂ _) :
      concordanceAt K L v r σ l t₁ h₁ upper lower ↔
        concordanceAt K L v r σ l t₂ h₂ upper lower := by
    subst t₂
    rfl
  exact (htop _ _ (CompletionPadic.completion_topology_eq v) _ _).mpr h

end Local

/-- The field fundamental lemma supplies concordant spherical arrays in the
actual completion topologies, for any Haar choices of integral mass one. -/
def LocalUnramifiedSphericalTestsStatement : Prop :=
  FundamentalLemmaStatement.{u, u} →
    ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
      (σ : L ≃ₐ[K] L) (l r : ℕ), IsCyclicAlgebra σ l →
      (∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
      let F := CompletionPadic.padicField v
      let P := fun q : FinitePlacesAbove L v => towerPadicField v q.1
      let E := LocalBaseChangeAlgebra K L (Sum.inr v)
      letI : Algebra (v.adicCompletion K) E := LocalBaseChangeAlgebra.algebra K L (.inr v)
      haveI : CommMonoid (SphericalHeckeAlgebra F r) :=
        { toMonoid := inferInstance, mul_comm := sphericalHeckeAlgebra_mul_comm F r }
      ∀ (b : ∀ q : FinitePlacesAbove L v,
        SphericalHeckeAlgebra (P q) r →ₐ[ℂ] SphericalHeckeAlgebra F r),
        (∀ q : FinitePlacesAbove L v, IsUnramifiedBaseChangeHom F (P q)
          (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b q)) →
        ∀ (μF : Measure (FiniteLocalGL K (r + 1) v)) [μF.IsHaarMeasure]
          (μE : Measure (GeneralLinear (r + 1) E)) [μE.IsHaarMeasure],
          μF (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) = 1 →
          μE (GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v) :
            Set (GeneralLinear (r + 1) E)) = 1 →
          ∀ ψ : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (P q) r,
            AreConcordant (F := v.adicCompletion K) (E := E) (localGalois K L σ (.inr v)) l μF μE
              (fun x => ∏ q : FinitePlacesAbove L v,
                finiteTowerSphericalTest q r (ψ q) (tensorComponentMap (r + 1) v q x))
              (finiteSphericalTest v r (∏ q : FinitePlacesAbove L v, b q (ψ q)))

set_option maxHeartbeats 1000000 in
/-- Compare normalized Haar measures on the canonical model, then transport
concordance through equality of the two completion topologies. -/
theorem localUnramifiedSphericalTests : LocalUnramifiedSphericalTestsStatement.{u} := by
  classical
  intro hFL K L _ _ _ _ _ _ v σ l r hσ hunram
  dsimp only
  intro b hb μF hμF μE hμE hmassF hmassE ψ
  let F := CompletionPadic.padicField v
  let E := LocalBaseChangeAlgebra K L (Sum.inr v)
  let : Algebra (v.adicCompletion K) E := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : CommMonoid (SphericalHeckeAlgebra F r) :=
    { toMonoid := inferInstance, mul_comm := sphericalHeckeAlgebra_mul_comm F r }
  let upper := fun x : GeneralLinear (r + 1) E =>
    ∏ q : FinitePlacesAbove L v, ψ q (tensorComponentMap (r + 1) v q x)
  let lower := fun x : FiniteLocalGL K (r + 1) v =>
    (∏ q : FinitePlacesAbove L v, b q (ψ q)) x
  change AreConcordant (F := v.adicCompletion K) (E := E) (localGalois K L σ (.inr v)) l μF μE upper lower
  apply completionConcordance_of_canonical K L v r σ l upper lower _ μF μE hμF hμE hmassF hmassE
  intro νF νE hF hE hvolF hvolE
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let := heckeFieldValuativeRel F
  let := heckeFieldLocalField F
  let : LocallyCompactSpace (GeneralLinear (r + 1) F.Carrier) :=
    F.canonicalGeneralLinearLocallyCompactSpace _
  let : SecondCountableTopology (GeneralLinear (r + 1) F.Carrier) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier _
  let : (sphericalHaar F r).IsHaarMeasure := sphericalHaar_isHaar F r
  let : νF.IsHaarMeasure := hF
  let : νE.IsHaarMeasure := hE
  let J := (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v))
  have hJ : J = (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) :=
    congrArg (fun H : Subgroup (FiniteLocalGL K (r + 1) v) =>
      (H : Set (FiniteLocalGL K (r + 1) v)))
      (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r)
  have hνF : νF = sphericalHaar F r := by
    have hv := Measure.isMulLeftInvariant_eq_smul νF (sphericalHaar F r)
    have hscale : Measure.haarScalarFactor νF (sphericalHaar F r) = 1 := by
      have hh := congrArg (fun ν : Measure (GeneralLinear (r + 1) F.Carrier) => ν J) hv
      rw [hvolF, Measure.smul_apply, hJ, sphericalHaar_self, ENNReal.smul_def, smul_eq_mul,
        mul_one] at hh
      exact_mod_cast hh.symm
    rw [hv, hscale, one_smul]
  rw [hνF]
  exact localUnramifiedSphericalConcordance hFL K L v σ l r hσ hunram b hb νE hvolE ψ

end Langlands.TraceFormula
