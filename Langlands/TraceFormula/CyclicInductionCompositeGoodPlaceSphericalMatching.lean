import Langlands.BaseChange.CyclicInductionUnramifiedPlaceUnitMatching
import Langlands.BaseChange.CyclicInductionMatchingTransport
import Langlands.TraceFormula.CyclicInductionGoodPlaceSphericalMatching
import Langlands.TraceFormula.CyclicInductionPadicCompositeSphericalMatching
import Langlands.TraceFormula.CyclicInductionProductSphericalExpansion
import Langlands.TraceFormula.GeneralLinearIntegralFamilyCoordinates

/-! # Spherical tests at good places of an arbitrary cyclic extension -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.GeneralLinear Langlands.Unramified Langlands.RankinSelberg
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "Q" q => towerPadicField v (q : W).1
set_option hygiene false in local notation "Pᵤ" q => CompletionPadic.padicField (q : W).1
set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (r + 1) v
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L (m + 1) v

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private theorem sum_single_apply {A : Type u} {N : ℕ} (a : Fin N → A) (f : A → ℂ) :
    (∑ j, Finsupp.single (a j) (1 : ℂ)).sum (fun β z => z * f β) = ∑ j, f (a j) := by
  classical
  change Finsupp.linearCombination ℂ f (∑ j, Finsupp.single (a j) 1) = _
  simp only [map_sum, Finsupp.linearCombination_single, one_smul]

omit [FiniteDimensional K L] in
private theorem finiteIntegralHaar_map_sphericalHaar (n : ℕ) (g :
    @ContinuousMulEquiv (GeneralLinear (n + 1) Fᵥ) inferInstance (GeneralLinear (n + 1) (P).Carrier)
      ((P).canonicalGeneralLinearTopology (n + 1)) _ _) (hg : ∀ x, g x = x) :
    @Measure.map (GeneralLinear (n + 1) Fᵥ) (GeneralLinear (n + 1) (P).Carrier)
      (borel _) (heckeGeneralLinearMeasurable P (n + 1)) g (finiteIntegralHaar K (n + 1) v) =
        sphericalHaar P n := by
  refine @FieldTransport.normalizedCompactOpenHaar_map
    (GeneralLinear (n + 1) Fᵥ) (GeneralLinear (n + 1) (P).Carrier)
    inferInstance inferInstance inferInstance (borel _) ⟨rfl⟩
    inferInstance ((P).canonicalGeneralLinearTopology (n + 1))
    ((P).canonicalGeneralLinearTopologicalGroup (n + 1))
    (heckeGeneralLinearMeasurable P (n + 1)) (heckeGeneralLinearBorel P (n + 1))
    g (FiniteAdelicGL.localIntegral K (n + 1) v)
    (FiniteAdelicGL.isCompact_localIntegral K (n + 1) v) (sphericalOpenSubgroup P n)
    (sphericalOpenSubgroup_isCompact P n) (fun x => ?_)
  change g x ∈ sphericalSubgroup P n ↔ x ∈ (FiniteAdelicGL.localIntegral K (n + 1) v).toSubgroup
  rw [hg, FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v n]

variable (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary)

set_option maxHeartbeats 3200000 in
/-- Good-place spherical insertion for every decomposition type of a cyclic
extension. At an unramified place the completed restriction basis is assumed
integral, the transfer scalar is a unit, and the residue characteristic
exceeds the lower rank. -/
def CyclicInductionCompositeGoodPlaceSphericalMatchingStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, u} →
  IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  r + 1 < CompletionPadic.residuePrime v →
  (∀ y : Eᵥ, y ∈ localIntegers K L v ↔
    ∀ i, (b.baseChange Fᵥ).repr y i ∈ v.adicCompletionIntegers K) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  (∀ w : W, w.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
    algebraMap L (w.1.adicCompletion L) e₀ ∈ w.1.adicCompletionIntegers L ∧
    algebraMap L (w.1.adicCompletion L) e₀⁻¹ ∈ w.1.adicCompletionIntegers L) →
  HasCyclicInductionSphericalMatchingAt (m := m) v σ b e₀ χ hχ

set_option maxHeartbeats 8500000 in
theorem cyclicInductionCompositeGoodPlaceSphericalMatching :
    CyclicInductionCompositeGoodPlaceSphericalMatchingStatement (m := m) v σ b e₀ χ hχ := by
  classical
  intro hFL hσ hNorm hLarge hb hNZ hSign hGood
  obtain ⟨q, k, d, τ, c, hd, hτ, hc, hc', hshift, hwrap, hInt⟩ :=
    exists_localCyclicProductCoordinates K L v σ (l + 1) hσ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Module.finrank_pos.trans_eq hτ.2.1).ne'
  have hl : l = (k + 1) * j + k := Nat.succ.inj hd
  subst l
  let l := (k + 1) * j + k
  let t := (m + 1) * k + m
  let Q₀ := Q q
  let : q.1.asIdeal.LiesOver v.asIdeal := q.2
  let : Algebra (Padic (CompletionPadic.residuePrime v)) (P).Carrier := (P).algebra
  let : Algebra (Padic (CompletionPadic.residuePrime v)) Q₀.Carrier := Q₀.algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime v)) (P).Carrier Q₀.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hModule : @IsModuleTopology (P).Carrier (P).canonicalTopologicalData.topology Q₀.Carrier _ _
      Q₀.canonicalTopologicalData.topology := by
    rw [← CompletionPadic.completion_topology_eq v, ← tower_topology_eq v q.1]
    exact isModuleTopology_adicCompletion q
  have htopQ : towerTopologicalData v q.1 = Q₀.canonicalTopologicalData :=
    LocalFactor.PadicAbelian.topologicalData_ext (tower_topology_eq v q.1) rfl
  have hRam : Q₀.canonicalTopologicalData.ramificationIndex =
      (P).canonicalTopologicalData.ramificationIndex := by
    simpa only [htopQ, CompletionPadic.topologicalData_eq_canonicalTopologicalData v] using
      (ramificationIndex_eq_of_ramificationIdx_eq_one v q.1 (hGood q).1).symm
  have hc₁ : @Continuous Eᵥ (Fin (k + 1) → Q₀.Carrier) _
      (@Pi.topologicalSpace _ _ fun _ => Q₀.canonicalTopologicalData.topology) c := by
    rw [← tower_topology_eq v q.1]
    exact hc
  have hc₂ : @Continuous (Fin (k + 1) → Q₀.Carrier) Eᵥ
      (@Pi.topologicalSpace _ _ fun _ => Q₀.canonicalTopologicalData.topology) _ c.symm := by
    rw [← tower_topology_eq v q.1]
    exact hc'
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  let κ := cyclicInductionPlaceCharacter χ hχ (.inr v)
  have hκ : κ.ker = LocalClassField.normSubgroup (P).Carrier Q₀.Carrier :=
    cyclicInductionPlaceCharacter_ker_finite v q χ hχ hNorm
  obtain ⟨b₀, hb₀⟩ := exists_basis_adicCompletionIntegers v q
  let b' : Module.Basis (Fin (j + 1)) (P).Carrier Q₀.Carrier := b₀.reindex (finCongr hτ.2.1)
  let absP := @LocalField.residueNormalizedAbsoluteValue (P).Carrier inferInstance
    (P).canonicalTopologicalData.valuativeRel (P).canonicalTopologicalData.topology
    (P).canonicalTopologicalData.localField
  let absQ := @LocalField.residueNormalizedAbsoluteValue Q₀.Carrier inferInstance
    Q₀.canonicalTopologicalData.valuativeRel Q₀.canonicalTopologicalData.topology
    Q₀.canonicalTopologicalData.localField
  have hP (x : Fᵥ) : absP x ≤ 1 ↔
      x ∈ v.adicCompletionIntegers K :=
    (padicField_residueNormalizedAbsoluteValue_le_one_iff P x).trans
      (CompletionPadic.mem_adicCompletionIntegers_iff v x).symm
  have hQ (x : Q₀.Carrier) : absQ x ≤ 1 ↔
      x ∈ q.1.adicCompletionIntegers L :=
    (padicField_residueNormalizedAbsoluteValue_le_one_iff Q₀ x).trans
      (towerPadicField_canonicalNorm_le_one_iff v q x)
  have hb' (x : Q₀.Carrier) : absQ x ≤ 1 ↔
      ∀ i, absP (b'.repr x i) ≤ 1 := by
    refine (hQ x).trans ((hb₀ x).trans ?_)
    simp only [b', Module.Basis.repr_reindex_apply, hP]
    exact (finCongr hτ.2.1).symm.forall_congr_right.symm
  let eD : Eᵥ := Algebra.TensorProduct.includeRight e₀
  let eD' : Eᵥ := Algebra.TensorProduct.includeRight e₀⁻¹
  have hEig : localGalois K L σ (.inr v) eD = (-1) ^ ((m + 1) * ((l + 1) - 1)) * eD := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hSign, map_mul, map_pow, map_neg, map_one]
  have hint (z : L) (hz : ∀ w : W, algebraMap L (w.1.adicCompletion L) z ∈
      w.1.adicCompletionIntegers L) :
      (Algebra.TensorProduct.includeRight z : Eᵥ) ∈ localIntegers K L v := by
    refine (mem_localIntegers_iff_finiteTensorCoordinates K L v _).mpr fun w => ?_
    change finiteTensorMap v (1 ⊗ₜ[K] z) w ∈ _
    rw [finiteTensorMap_one_tmul]
    exact hz w
  have heD : absQ (c eD 0) = 1 := by
    apply padicField_residueNormalizedAbsoluteValue_eq_one Q₀
      ((towerPadicField_canonicalNorm_le_one_iff v q _).mpr
        ((hInt eD).mp (hint e₀ fun w => (hGood w).2.1) 0))
      ((towerPadicField_canonicalNorm_le_one_iff v q _).mpr
        ((hInt eD').mp (hint e₀⁻¹ fun w => (hGood w).2.2) 0))
    rw [← Pi.mul_apply, ← map_mul]
    have he : eD * eD' = 1 := by
      let inc : L →ₐ[K] Eᵥ := Algebra.TensorProduct.includeRight
      change inc e₀ * inc e₀⁻¹ = 1
      exact (map_mul inc _ _).symm.trans (by rw [mul_inv_cancel₀ hNZ, map_one])
    rw [he, map_one, Pi.one_apply]
  let bD : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ := b.baseChange Fᵥ
  have hLocal := cyclicInductionPadicCompositeSphericalMatching P Q₀ (E := Eᵥ) m k (j + 1) r rfl
    hFL (localGalois K L σ (.inr v)) τ (isCyclicAlgebra_localGalois K L σ _ (.inr v) hσ)
    hτ hRam hLarge c hc₁ hc₂ hshift hwrap (localIntegers K L v)
    (fun y => (hInt y).trans (forall_congr' fun i => (hQ (c y i)).symm))
    bD (fun y => (hb y).trans (forall_congr' fun i => (hP (bD.repr y i)).symm))
    b' hb' κ hκ eD hEig heD μH inferInstance (finiteWeilProductHaar_self K L (m + 1) v)
  obtain ⟨C, hC, hLocal⟩ := hLocal
  intro φ
  obtain ⟨N, a, ha, haSatake⟩ := cyclicInductionProductSphericalExpansion v q k m c (C φ)
  let Upper := ∀ w : W, SphericalHeckeAlgebra (Pᵤ w) m
  let u : Upper →₀ ℂ := ∑ j, Finsupp.single (a j) 1
  refine ⟨u, ?_, ?_⟩
  · have hTop := CompletionPadic.completion_topology_eq v
    have hcont : @Continuous Fᵥ (P).Carrier inferInstance (P).canonicalTopologicalData.topology
        (RingEquiv.refl Fᵥ) := by
      rw [← hTop]
      exact continuous_id
    have hinv : @Continuous (P).Carrier Fᵥ (P).canonicalTopologicalData.topology inferInstance
        (RingEquiv.refl Fᵥ).symm := by
      rw [← hTop]
      exact continuous_id
    let eG := @generalLinearRingEquiv Fᵥ (P).Carrier inferInstance inferInstance inferInstance
      (P).canonicalTopologicalData.topology (r + 1) (RingEquiv.refl Fᵥ) hcont hinv
    let eH := ContinuousMulEquiv.refl (GeneralLinear (m + 1) Eᵥ)
    have heG (g : GeneralLinear (r + 1) Fᵥ) : eG g = g := by
      apply Units.ext
      rfl
    have hμG := finiteIntegralHaar_map_sphericalHaar v r eG heG
    have hμH : (μH).map eH = μH := Measure.map_id
    let ω : GeneralLinear (r + 1) Fᵥ →* Circle := κ.comp GeneralLinear.determinant
    let Δ := algebraInductionTransferFactor (m := m + 1)
      absP.toMonoidHom bD κ
      (localGalois K L σ (.inr v)) eD
    let f : GeneralLinear (m + 1) Eᵥ → ℂ :=
      sphericalBlockConstantTermTest Q₀ (cyclicInductionSplitBlockShape (m + 1) (k + 1) (Nat.succ_pos m))
        (C φ) ∘ compositeBlockEquiv (Nat.succ_pos m) c
    let ι := algebraRestrictionEmbedding bD (m + 1)
    have hι : Continuous ι := continuous_localRestriction K L b (m + 1) (.inr v)
    have hConj : @Continuous (GeneralLinear (m + 1) Eᵥ) (GeneralLinear (r + 1) (P).Carrier) _
        ((P).canonicalGeneralLinearTopology (r + 1)) ι := by
      rw [← FiniteAdelicGL.localGL_topology_eq K v (r + 1)]
      exact hι
    have hMeas : @Measurable (GeneralLinear (m + 1) Eᵥ) (GeneralLinear (r + 1) (P).Carrier)
        (borel _) (heckeGeneralLinearMeasurable P (r + 1)) ι := by
      let : TopologicalSpace (GeneralLinear (r + 1) (P).Carrier) :=
        (P).canonicalGeneralLinearTopology (r + 1)
      let : MeasurableSpace (GeneralLinear (r + 1) (P).Carrier) := heckeGeneralLinearMeasurable P (r + 1)
      let : BorelSpace (GeneralLinear (r + 1) (P).Carrier) := heckeGeneralLinearBorel P (r + 1)
      exact hConj.measurable
    have hRing : @IsTopologicalRing (P).Carrier (P).canonicalTopologicalData.topology inferInstance := by
      rw [← hTop]
      infer_instance
    let ρ := @GeneralLinear.reindexContinuous (P).Carrier inferInstance (Fin (r + 1)) (Fin (r + 1))
      inferInstance inferInstance inferInstance inferInstance (P).canonicalTopologicalData.topology
      (finCongr rfl)
    have hreindex : ⇑ρ = (id : GeneralLinear (r + 1) (P).Carrier → GeneralLinear (r + 1) (P).Carrier) :=
      funext fun g => Units.ext rfl
    have hreindex' : ρ.invFun = (id : GeneralLinear (r + 1) (P).Carrier → GeneralLinear (r + 1) (P).Carrier) :=
      funext fun g => Units.ext rfl
    let φ₀ : GeneralLinear (r + 1) (P).Carrier → ℂ := φ
    have hLocal₀ := hLocal φ
    change @AreWeightedTransferMatching (P).Carrier inferInstance (P).canonicalTopologicalData.topology
      hRing Eᵥ inferInstance inferInstance inferInstance (l + 1) (m + 1)
      (heckeGeneralLinearMeasurable P (r + 1)) (heckeGeneralLinearBorel P (r + 1)) (borel _) ⟨rfl⟩
      ι ω Δ (@Measure.map _ _ (heckeGeneralLinearMeasurable P (r + 1))
        (heckeGeneralLinearMeasurable P (r + 1)) ρ (sphericalHaar P r))
      μH (φ₀ ∘ ρ.invFun) f at hLocal₀
    rw [hreindex, hreindex', Measure.map_id, Function.comp_id, ← hμG, ← hμH] at hLocal₀
    have hPull := @cyclicInductionMatchingTransport Fᵥ Eᵥ (P).Carrier Eᵥ
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (P).canonicalTopologicalData.topology inferInstance inferInstance inferInstance
      hRing inferInstance
      (m + 1) (l + 1) (borel _) ⟨rfl⟩ (borel _) ⟨rfl⟩
      (heckeGeneralLinearMeasurable P (r + 1)) (heckeGeneralLinearBorel P (r + 1)) (borel _) ⟨rfl⟩
      eG eH ι ι hι.measurable hMeas
      (fun x => heG (ι x)) (fun x hx => (heG (ι x)).symm ▸ hx) ω Δ μG μH φ₀ f hLocal₀
    have hω : ω.comp eG.toMonoidHom = ω := MonoidHom.ext fun g => congrArg ω (heG g)
    have hφ : (φ₀ ∘ eG) = (finiteSphericalTest v r φ : GeneralLinear (r + 1) Fᵥ → ℂ) :=
      funext fun g => congrArg φ₀ (heG g)
    have hΔ : Δ ∘ eH = cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀ (.inr v) := by
      unfold cyclicInductionPlaceFactor
      have hAbs : cyclicInductionPlaceAbs (.inr v) = (absP : Fᵥ → ℝ) :=
        (funext (cyclicInductionPlaceAbs_eq_normalizedAbs v)).trans
          (padicField_residueNormalizedAbsoluteValue_toMonoidHom P).symm
      rw [hAbs]
      rfl
    have hf : f ∘ eH = (fun x => u.sum fun β z =>
        z * ∏ w : W, β w (finiteTensorGLCoordinates K L v (m + 1) x w)) := by
      funext x
      exact (ha x).trans (sum_single_apply a fun β : Upper =>
        ∏ w, β w (finiteTensorGLCoordinates K L v (m + 1) x w)).symm
    let Matches (ω' : GeneralLinear (r + 1) Fᵥ →* Circle)
        (Δ' : GeneralLinear (m + 1) Eᵥ → ℂ) (φ' : GeneralLinear (r + 1) Fᵥ → ℂ)
        (f' : GeneralLinear (m + 1) Eᵥ → ℂ) : Prop :=
      AreWeightedTransferMatching ι ω' Δ' μG μH φ' f'
    have hResult : Matches (ω.comp eG.toMonoidHom) (Δ ∘ eH) (φ₀ ∘ eG) (f ∘ eH) := hPull
    rw [hω, hΔ, hφ, hf] at hResult
    exact hResult
  · intro s S ω η hω hη hEuler
    obtain ⟨index, chart, -⟩ := productUpperPlaceCoordinates v q c
    have hInertia (w : W) : w.1.asIdeal.inertiaDeg (𝓞 K) = j + 1 := by
      let : w.1.asIdeal.LiesOver v.asIdeal := w.2
      have h := localDegree_eq v w.1
      rw [(hGood w).1, one_mul] at h
      exact h.symm.trans ((chart w).toLinearEquiv.finrank_eq.symm.trans hτ.2.1)
    have hRank : (∑ i : Fin (k + 1), ((fun _ : Fin (k + 1) => m) i + 1)) = t + 1 := by
      simp [t, Nat.mul_comm (k + 1), Nat.mul_succ (m + 1) k, Nat.add_assoc]
    obtain ⟨S₀, hS₀⟩ := exists_eulerPolynomial_eq_prod hRank (fun i => S (index.symm i))
    have hProd : S₀.eulerPolynomial = ∏ w : W, (S w).eulerPolynomial := hS₀.trans
      (Fintype.prod_equiv index _ _ fun w => congrArg (fun z => (S z).eulerPolynomial)
        (index.symm_apply_apply w).symm).symm
    obtain ⟨η₀, hη₀⟩ := (satakeCharacter (CompletionPadic.residuePrime v) Q₀ t).1 S₀
    have hExpand : s.eulerPolynomial = Polynomial.expand ℂ (j + 1) S₀.eulerPolynomial := by
      rw [hProd, map_prod]
      simpa only [hInertia] using hEuler
    exact (DFunLike.congr_fun (hC s S₀ ω η₀ hExpand hω hη₀) φ).symm.trans
      ((haSatake S₀ S η₀ η hη₀ hη hProd).trans
        (sum_single_apply a (fun β : Upper => ∏ w, η w (β w))).symm)

set_option maxHeartbeats 3200000 in
/-- A restriction basis consisting of algebraic integers gives spherical
matching outside a finite level containing prescribed base and upper places. -/
def CyclicInductionCompositeCofiniteSphericalMatchingStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, u} →
  IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  (∀ i, ∃ y : 𝓞 L, (y : L) = b i) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  ∀ (T : Finset (Langlands.Global.FinitePlace K)) (U : Finset (Langlands.Global.FinitePlace L)),
    ∃ S : Finset (Langlands.Global.FinitePlace K), T ⊆ S ∧ U ⊆ cyclicInductionUpperLevel (E := L) S ∧
      ∀ p ∉ S, χ.IsUnramifiedAt p ∧
        (∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
        HasCyclicInductionSphericalMatchingAt (m := m) p σ b e₀ χ hχ

set_option maxHeartbeats 2500000 in
theorem cyclicInductionCompositeCofiniteSphericalMatching :
    CyclicInductionCompositeCofiniteSphericalMatchingStatement (m := m) σ b e₀ χ hχ := by
  intro hFL hσ hNorm hInt hNZ hSign T U
  classical
  let e : Fin (l + 1) ≃ ULift.{u} (Fin (l + 1)) := Equiv.ulift.symm
  have hBasis := GeneralLinearIntegralFamily.eventually_mem_localIntegers_iff (b.reindex e)
    fun i => by rw [Module.Basis.reindex_apply]; exact hInt _
  let badBasis := (Filter.eventually_cofinite.mp hBasis).toFinset
  obtain ⟨S, hS, hU, hGood⟩ :=
    cyclicInductionFiniteLevel (F := K) (E := L) (T ∪ badBasis) U χ e₀ (r + 1)
  refine ⟨S, fun p hp => hS (Finset.mem_union_left _ hp), hU, fun p hp => ?_⟩
  obtain ⟨hUnram, hLarge, hLocal⟩ := hGood p hp
  have hb : p ∉ badBasis := fun h => hp (hS (Finset.mem_union_right _ h))
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
  have hb₀ : b.baseChange (p.adicCompletion K) =
      (Algebra.TensorProduct.basis (p.adicCompletion K) (b.reindex e)).reindex e.symm :=
    Module.Basis.eq_of_apply_eq fun i => by simp
  refine ⟨hUnram, fun w => (hLocal w).1,
    cyclicInductionCompositeGoodPlaceSphericalMatching (m := m) p σ b e₀ χ hχ
      hFL hσ hNorm hLarge ?_ hNZ hSign hLocal⟩
  intro y
  rw [hb₀, hb y]
  exact e.forall_congr_right.symm

end Langlands.TraceFormula
