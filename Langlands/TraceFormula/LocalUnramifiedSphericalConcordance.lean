import Langlands.BaseChange.CyclicProductSphericalReduction
import Langlands.BaseChange.SphericalHeckeFieldPullback
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.TraceFormula.LocalCyclicProductCompletionCoordinates

/-! # Spherical concordance on the actual unramified finite-place algebra -/

noncomputable section

open MeasureTheory Topology
open scoped BigOperators

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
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

@[instance_reducible]
private def sphericalHeckeCommMonoid {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ) :
    CommMonoid (SphericalHeckeAlgebra F r) where
  toMonoid := inferInstance
  mul_comm := sphericalHeckeAlgebra_mul_comm F r

private theorem baseChange_comp_fieldPullback {p : ℕ} [Fact p.Prime]
    (F P Q : PadicField.{u} p) (a : P.Carrier ≃ₐ[Padic p] Q.Carrier) (d r : ℕ)
    {b : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra F r}
    (hb : IsUnramifiedBaseChangeHom F P d r b) :
    IsUnramifiedBaseChangeHom F Q d r (b.comp (sphericalHeckeFieldPullback P Q a r)) := by
  intro s χF χQ hF hQ
  obtain ⟨χP, hP⟩ := (satakeCharacter p P r).1 (s.power d)
  have h₁ : χF.comp b = χP := hb s χF χP hF hP
  have hpull := (isUnramifiedBaseChangeHom_one_iff P Q a r).2 rfl
  have hQ' : IsSatakeCharacter Q r ((s.power d).power 1) χQ := by
    rw [Eigenvalues.power_one]
    exact hQ
  rw [← AlgHom.comp_assoc, h₁]
  exact hpull (s.power d) χP χQ hP hQ'

section Completions

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)

local notation "Kᵥ" => v.adicCompletion K
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Places" => FinitePlacesAbove L v
local notation "P₀" => CompletionPadic.padicField v

private local instance : Algebra Kᵥ B := LocalBaseChangeAlgebra.algebra K L (.inr v)

omit [FiniteDimensional K L] in
private theorem tower_ramificationIndex_eq (q : Places)
    (h : q.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (towerPadicField v q.1).canonicalTopologicalData.ramificationIndex =
      (P₀).canonicalTopologicalData.ramificationIndex := by
  have htop : towerTopologicalData v q.1 = (towerPadicField v q.1).canonicalTopologicalData :=
    LocalFactor.PadicAbelian.topologicalData_ext (tower_topology_eq v q.1) rfl
  simpa only [htop, CompletionPadic.topologicalData_eq_canonicalTopologicalData v] using
    (ramificationIndex_eq_of_ramificationIdx_eq_one v q.1 h).symm

omit [FiniteDimensional K L] in
private theorem mem_towerIntegers_iff (q : Places) (x : q.1.adicCompletion L) :
    x ∈ (towerPadicField v q.1).canonicalTopologicalData.Integers ↔
      x ∈ q.1.adicCompletionIntegers L := by
  rw [← (towerPadicField v q.1).canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
    mem_adicCompletionIntegers, ← PadicField.canonicalValuation_coe, NNReal.coe_le_one]
  exact (tower_valued_isEquiv v q.1).le_one_iff_le_one.symm

omit [FiniteDimensional K L] in
private theorem mem_towerSphericalSubgroup_iff (q : Places) (r : ℕ)
    (x : GeneralLinear (r + 1) (q.1.adicCompletion L)) :
    x ∈ sphericalSubgroup (towerPadicField v q.1) r ↔
      (∀ i j, x i j ∈ q.1.adicCompletionIntegers L) ∧
      (∀ i j, x⁻¹ i j ∈ q.1.adicCompletionIntegers L) := by
  change x ∈ Conductor.integralSubgroup (towerPadicField v q.1).canonicalTopologicalData.Integers r ↔ _
  rw [Conductor.mem_integralSubgroup]
  simp only [mem_towerIntegers_iff K L v q]

omit [FiniteDimensional K L] in
private theorem tower_isScalarTower (q : Places) :
    letI := (P₀).algebra
    letI := (towerPadicField v q.1).algebra
    IsScalarTower (Padic (CompletionPadic.residuePrime v)) Kᵥ (q.1.adicCompletion L) := by
  let := (P₀).algebra
  let := (towerPadicField v q.1).algebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The product of the field base change homomorphisms of the actual upper
completions gives the lower concordant spherical test at an unramified place. -/
def LocalUnramifiedSphericalConcordanceStatement : Prop :=
  FundamentalLemmaStatement.{u, u} →
    ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
      (σ : L ≃ₐ[K] L) (l r : ℕ), IsCyclicAlgebra σ l →
      (∀ q : FinitePlacesAbove L v, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
      let F := CompletionPadic.padicField v
      let P := fun q : FinitePlacesAbove L v => towerPadicField v q.1
      letI : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
      letI := heckeFieldValuativeRel F
      letI := heckeFieldLocalField F
      letI := sphericalHeckeCommMonoid F r
      let E := LocalBaseChangeAlgebra K L (Sum.inr v)
      let σᵥ : E ≃ₐ[F.Carrier] E := localGalois K L σ (.inr v)
      let S := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v)
      ∀ (b : ∀ q : FinitePlacesAbove L v,
        SphericalHeckeAlgebra (P q) r →ₐ[ℂ] SphericalHeckeAlgebra F r),
        (∀ q : FinitePlacesAbove L v, IsUnramifiedBaseChangeHom F (P q)
          (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b q)) →
        ∀ (μE : Measure (GeneralLinear (r + 1) E)) [μE.IsHaarMeasure], μE S = 1 →
        ∀ ψ : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (P q) r,
          AreConcordant σᵥ l (sphericalHaar F r) μE
            (fun x => ∏ q : FinitePlacesAbove L v, ψ q (tensorComponentMap (r + 1) v q x))
            ⇑(∏ q : FinitePlacesAbove L v, b q (ψ q))

set_option maxHeartbeats 1600000 in
/-- Transfer the actual upper factors to the cyclic product chart, apply the
field fundamental lemma there, and compare the normalized measures. -/
theorem localUnramifiedSphericalConcordance : LocalUnramifiedSphericalConcordanceStatement.{u} := by
  classical
  intro hFL K L _ _ _ _ _ _ v σ l r hσ hunram
  dsimp only
  intro b hb μE hμE hmass ψ
  obtain ⟨q, m, d, τ, c, e, a, hl, hτ, hc, hc', hshift, hwrap, hint, hcoord⟩ :=
    localCyclicProductCompletionCoordinates K L v σ l hσ
  subst l
  let F := CompletionPadic.padicField v
  let P (q' : FinitePlacesAbove L v) := towerPadicField v q'.1
  let Q := P q
  let E := LocalBaseChangeAlgebra K L (Sum.inr v)
  let : Algebra F.Carrier E := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let := F.algebra
  let : ∀ q' : FinitePlacesAbove L v, Algebra (Padic (CompletionPadic.residuePrime v)) (P q').Carrier :=
    fun q' => (P q').algebra
  let : ∀ q' : FinitePlacesAbove L v, Algebra F.Carrier (P q').Carrier := fun q' =>
    inferInstanceAs (Algebra (v.adicCompletion K) (q'.1.adicCompletion L))
  have : ∀ q' : FinitePlacesAbove L v,
      IsScalarTower (Padic (CompletionPadic.residuePrime v)) F.Carrier (P q').Carrier :=
    tower_isScalarTower K L v
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let : TopologicalSpace Q.Carrier := Q.canonicalTopologicalData.topology
  let := heckeFieldValuativeRel F
  let := heckeFieldLocalField F
  let := heckeFieldValuativeRel Q
  let := heckeFieldLocalField Q
  let : IsModuleTopology F.Carrier E := by
    change @IsModuleTopology F.Carrier F.canonicalTopologicalData.topology E _ _ _
    rw [← CompletionPadic.completion_topology_eq v]
    exact LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  have hc₁ : Continuous c := by
    change Continuous[_, @Pi.topologicalSpace _ _ (fun _ => Q.canonicalTopologicalData.topology)] c
    rw [← tower_topology_eq v q.1]
    exact hc
  have hc₂ : Continuous c.symm := by
    change Continuous[@Pi.topologicalSpace _ _ (fun _ => Q.canonicalTopologicalData.topology), _] c.symm
    rw [← tower_topology_eq v q.1]
    exact hc'
  let σᵥ : E ≃ₐ[F.Carrier] E := localGalois K L σ (.inr v)
  have hcE : IsCyclicAlgebra σᵥ ((m + 1) * d) :=
    isCyclicAlgebra_localGalois K L σ ((m + 1) * d) (.inr v) hσ
  have hd (q' : FinitePlacesAbove L v) :
      Module.finrank F.Carrier (P q').Carrier = q'.1.asIdeal.inertiaDeg (𝓞 K) := by
    change Module.finrank (v.adicCompletion K) (q'.1.adicCompletion L) = _
    rw [localDegree_eq v q'.1, hunram q', one_mul]
  have hdq : d = q.1.asIdeal.inertiaDeg (𝓞 K) := hτ.2.1.symm.trans (hd q)
  have hdj (j : Fin (m + 1)) : d = (e j).1.asIdeal.inertiaDeg (𝓞 K) :=
    hτ.2.1.symm.trans ((a j).toLinearEquiv.finrank_eq.symm.trans (hd (e j)))
  have hb₀ : IsUnramifiedBaseChangeHom F Q d r (b q) := hdq.symm ▸ hb q
  let aPadic (j : Fin (m + 1)) :
      (P (e j)).Carrier ≃ₐ[Padic (CompletionPadic.residuePrime v)] Q.Carrier :=
    (a j).restrictScalars _
  let pull (j : Fin (m + 1)) := sphericalHeckeFieldPullback Q (P (e j)) (aPadic j).symm r
  let φ (j : Fin (m + 1)) := pull j (ψ (e j))
  have hcomp (j : Fin (m + 1)) : (b q).comp (pull j) = b (e j) := by
    have hproduct := baseChange_comp_fieldPullback F Q (P (e j)) (aPadic j).symm d r hb₀
    have hbj : IsUnramifiedBaseChangeHom F (P (e j)) d r (b (e j)) := (hdj j).symm ▸ hb (e j)
    exact (unramifiedBaseChangeHom (CompletionPadic.residuePrime v) F (P (e j)) d r).unique
      hproduct hbj
  let : CommMonoid (SphericalHeckeAlgebra F r) := sphericalHeckeCommMonoid F r
  let : CommMonoid (SphericalHeckeAlgebra Q r) := sphericalHeckeCommMonoid Q r
  have hLower : (b q) (List.ofFn φ).prod = ∏ q' : FinitePlacesAbove L v, b q' (ψ q') := by
    rw [List.prod_ofFn, map_prod]
    exact Fintype.prod_equiv e (fun j => b q (φ j)) (fun q' => b q' (ψ q')) (fun j =>
      congrArg (fun k : SphericalHeckeAlgebra (P (e j)) r →ₐ[ℂ] SphericalHeckeAlgebra F r =>
        k (ψ (e j))) (hcomp j))
  have hmatch := cyclicProductSphericalReduction hFL (CompletionPadic.residuePrime v) F Q E
    σᵥ τ m d r hcE hτ (tower_ramificationIndex_eq K L v q (hunram q)) c hc₁ hc₂ hshift hwrap
    (b q) hb₀ φ
  let n := r + 1
  let H := GeneralLinear n E
  let G := GeneralLinear n Q.Carrier
  let κ := cyclicProductGLCoordinates (n := n) c hc₁ hc₂
  have hUpper : (fun x : H => ∏ j, φ j (κ x j)) =
      (fun x : H => ∏ q' : FinitePlacesAbove L v, ψ q' (tensorComponentMap n v q' x)) := by
    funext x
    apply Fintype.prod_equiv e
    intro j
    change ψ (e j) (padicMatrixFieldEquiv Q (P (e j)) (aPadic j).symm n (κ x j)) = _
    apply congrArg (fun g => ψ (e j) g)
    apply Units.ext
    apply Matrix.ext
    intro i k
    change (a j).symm (c (x i k) j) = finiteTensorMap (L := L) v (x i k) (e j)
    rw [hcoord, AlgEquiv.symm_apply_apply]
  let S := GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)
  let S' := Set.pi Set.univ (fun _ : Fin (m + 1) => (sphericalSubgroup Q r : Set G))
  have hmem (x : H) : x ∈ S ↔ κ x ∈ S' := by
    rw [GeneralLinearGroup.mem_integralSubgroup]
    simp only [S', Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      refine (mem_towerSphericalSubgroup_iff K L v q r _).mpr ⟨?_, ?_⟩
      · intro i k
        change c (x i k) j ∈ q.1.adicCompletionIntegers L
        exact (hint _).mp (hx.1 i k) j
      · intro i k
        rw [← Pi.inv_apply, ← map_inv]
        change c (x⁻¹ i k) j ∈ q.1.adicCompletionIntegers L
        exact (hint _).mp (hx.2 i k) j
    · intro hx
      refine ⟨fun i k => (hint _).mpr (fun j => ?_), fun i k => (hint _).mpr (fun j => ?_)⟩
      · rw [← cyclicProductGLCoordinates_apply_apply c hc₁ hc₂]
        exact ((mem_towerSphericalSubgroup_iff K L v q r _).mp (hx j)).1 i k
      · rw [← cyclicProductGLCoordinates_apply_apply c hc₁ hc₂, map_inv, Pi.inv_apply]
        exact ((mem_towerSphericalSubgroup_iff K L v q r _).mp (hx j)).2 i k
  let μ := sphericalHaar Q r
  let μprod : Measure (Fin (m + 1) → G) := Measure.pi fun _ => μ
  let μ₀ : Measure H := Measure.map κ.symm μprod
  let : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace Q.Carrier n
  let : SecondCountableTopology G :=
    LocalFieldTopology.generalLinear_secondCountableTopology Q.Carrier n
  let : μ.IsHaarMeasure := sphericalHaar_isHaar Q r
  let : μprod.IsHaarMeasure := Measure.pi.isHaarMeasure (fun _ : Fin (m + 1) => μ)
  let : LocallyCompactSpace H := κ.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology H := κ.toHomeomorph.secondCountableTopology
  let : μ₀.IsHaarMeasure := κ.symm.isHaarMeasure_map μprod
  have hopen : IsOpen (S : Set H) :=
    GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_localIntegers K L v)
  have hvol : μ₀ S = 1 := by
    have hpre : (κ.symm : (Fin (m + 1) → G) → H) ⁻¹' (S : Set H) = S' := by
      ext x
      change κ.symm x ∈ S ↔ x ∈ S'
      rw [hmem, ContinuousMulEquiv.apply_symm_apply]
    change Measure.map κ.symm μprod (S : Set H) = 1
    have hcont : Measurable (κ.symm : (Fin (m + 1) → G) → H) := κ.symm.continuous.measurable
    rw [Measure.map_apply hcont hopen.measurableSet, hpre]
    change (Measure.pi fun _ : Fin (m + 1) => μ)
      (Set.pi Set.univ fun _ => (sphericalOpenSubgroup Q r : Set G)) = 1
    rw [Measure.pi_pi]
    have hone : μ (sphericalOpenSubgroup Q r : Set G) = 1 := sphericalHaar_self Q r
    simp only [hone, Finset.prod_const_one]
  have hμ : μE = μ₀ := by
    have h := Measure.isMulLeftInvariant_eq_smul μE μ₀
    have hscale : Measure.haarScalarFactor μE μ₀ = 1 := by
      have hx := congrArg (fun ν : Measure H => ν (S : Set H)) h
      have hmass' : μE (S : Set H) = 1 := hmass
      simp only [hmass', hvol, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hx
      exact_mod_cast hx.symm
    rw [h, hscale, one_smul]
  change AreConcordant σᵥ ((m + 1) * d) (sphericalHaar F r) μE _ _
  rw [hμ, ← hUpper, ← hLower]
  exact hmatch

end Completions

end Langlands.TraceFormula
