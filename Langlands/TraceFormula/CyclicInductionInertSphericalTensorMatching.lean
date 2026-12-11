import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.TraceFormula.CyclicInductionInertSphericalInsertion
import Langlands.TraceFormula.CyclicInductionNonregularOrbitVanishing
import Langlands.TraceFormula.LocalUnramifiedSphericalTests
import Langlands.TraceFormula.SphericalCornerCompletionCoordinates

/-! # Inert spherical matching in the completed tensor algebra -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.RankinSelberg
open scoped NumberField TensorProduct FiniteExtension Langlands.TraceFormula.PlaceCompletion WithZero

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : Langlands.Global.FinitePlace K)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "P" => CompletionPadic.padicField v

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData v).localField
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

/-- The absolute value in the adelic transfer factor equals the local residue normalization. -/
theorem cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue :
    cyclicInductionPlaceAbs (.inr v) =
      (LocalField.residueNormalizedAbsoluteValue Fᵥ : Fᵥ → ℝ) := by
  refine funext (fun x : Fᵥ => ?_)
  change ‖x‖ = _
  refine Eq.trans ?_ ((CompletionPadic.topologicalData v).residueNormalizedAbsoluteValue_eq_normalizedAbs x).symm
  by_cases hx : x = 0
  · rw [hx, norm_zero, PadicField.TopologicalData.normalizedAbs_zero]
  · have hv : (Valued.v : Valuation Fᵥ ℤᵐ⁰) x ≠ 0 := (map_ne_zero _).mpr hx
    rw [NumberField.FinitePlace.norm_def,
      (CompletionPadic.topologicalData v).normalizedAbs_of_ne_zero hx,
      HeckeEulerProduct.residueCardinality_eq, PadicField.TopologicalData.ord,
      FiniteExtension.topologicalData_discreteValuation,
      neg_neg, WithZeroMulInt.toNNReal_neg_apply _ hv]
    norm_cast

variable [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
  (w : FinitePlacesAbove L v) (hw : ∀ q, q = w)

private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2

set_option hygiene false in local notation "E𝓌" => w.1.adicCompletion L
set_option hygiene false in local notation "Q" => FiniteExtension.towerPadicField v w.1
set_option hygiene false in local notation "Q₀" => CompletionPadic.padicField w.1

omit [FiniteDimensional K L] in
/-- The circle-valued local component of the adelic norm-kernel character has
kernel the norm group of the completion. -/
theorem cyclicInductionPlaceCharacter_ker_finite (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hNorm : χ.HasNormKernel L) :
    (cyclicInductionPlaceCharacter χ hχ (.inr v)).ker = LocalClassField.normSubgroup Fᵥ E𝓌 := by
  ext a
  have hn := SetLike.ext_iff.mp (HeckeCharacter.finiteComponent_ker_eq_localNorm v w.1 hNorm) a
  have hκ : Circle.toUnits (cyclicInductionPlaceCharacter χ hχ (.inr v) a) =
      χ.finiteComponent v a := Units.ext rfl
  have hi : Function.Injective Circle.toUnits := fun _ _ h =>
    Circle.coe_injective (congrArg Units.val h)
  change cyclicInductionPlaceCharacter χ hχ (.inr v) a = 1 ↔ _
  rw [← hi.eq_iff, hκ, map_one]
  exact hn

private theorem baseHaar_map (r : ℕ) (g :
    @ContinuousMulEquiv (GeneralLinear (r + 1) Fᵥ) inferInstance (GeneralLinear (r + 1) (P).Carrier)
      ((P).canonicalGeneralLinearTopology (r + 1)) _ _) (hg : ∀ x, g x = x) :
    @Measure.map (GeneralLinear (r + 1) Fᵥ) (GeneralLinear (r + 1) (P).Carrier)
      (borel _) (heckeGeneralLinearMeasurable P (r + 1)) g (finiteIntegralHaar K (r + 1) v) =
        sphericalHaar P r := by
  refine @FieldTransport.normalizedCompactOpenHaar_map
    (GeneralLinear (r + 1) Fᵥ) (GeneralLinear (r + 1) (P).Carrier)
    inferInstance inferInstance inferInstance (borel _) ⟨rfl⟩
    inferInstance ((P).canonicalGeneralLinearTopology (r + 1))
    ((P).canonicalGeneralLinearTopologicalGroup (r + 1))
    (heckeGeneralLinearMeasurable P (r + 1)) (heckeGeneralLinearBorel P (r + 1))
    g (FiniteAdelicGL.localIntegral K (r + 1) v)
    (FiniteAdelicGL.isCompact_localIntegral K (r + 1) v) (sphericalOpenSubgroup P r)
    (sphericalOpenSubgroup_isCompact P r) (fun x => ?_)
  change g x ∈ sphericalSubgroup P r ↔
    x ∈ (FiniteAdelicGL.localIntegral K (r + 1) v).toSubgroup
  rw [hg, FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r]

omit [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] in
include hw in
set_option maxHeartbeats 1300000 in
private theorem upperHaar_map (m : ℕ) (g :
    @ContinuousMulEquiv (GeneralLinear (m + 1) Eᵥ) inferInstance (GeneralLinear (m + 1) (Q).Carrier)
      ((Q).canonicalGeneralLinearTopology (m + 1)) _ _)
    (hg : ∀ x, g x = finiteTensorGLCoordinates K L v (m + 1) x w) :
    @Measure.map (GeneralLinear (m + 1) Eᵥ) (GeneralLinear (m + 1) (Q).Carrier)
      (borel _) (heckeGeneralLinearMeasurable Q (m + 1)) g (finiteWeilProductHaar K L (m + 1) v) =
        sphericalHaar Q m := by
  have hS (y : GeneralLinear (m + 1) (Q).Carrier) :
      y ∈ sphericalSubgroup Q m ↔
        y ∈ GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (w.1.adicCompletionIntegers L).toSubring :=
    (SetLike.ext_iff.mp (localIntegral_eq_towerSphericalSubgroup v w.1 m) y).symm
  have hPre : g ⁻¹' (sphericalSubgroup Q m : Set (GeneralLinear (m + 1) (Q).Carrier)) =
      (GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (localIntegers K L v) :
        Set (GeneralLinear (m + 1) Eᵥ)) := by
    ext x
    change g x ∈ sphericalSubgroup Q m ↔ x ∈ GeneralLinearGroup.integralSubgroup _ _
    rw [hg, hS, mem_integralSubgroup_localIntegers_iff]
    constructor
    · intro h q
      have hq := hw q
      subst q
      exact h
    · exact fun h => h w
  let μ := finiteWeilProductHaar K L (m + 1) v
  let : TopologicalSpace (Q).Carrier := (Q).canonicalTopologicalData.topology
  let : ValuativeRel (Q).Carrier := (Q).canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField (Q).Carrier := (Q).canonicalTopologicalData.localField
  let : TopologicalSpace (GeneralLinear (m + 1) (Q).Carrier) :=
    (Q).canonicalGeneralLinearTopology (m + 1)
  let : IsTopologicalGroup (GeneralLinear (m + 1) (Q).Carrier) :=
    (Q).canonicalGeneralLinearTopologicalGroup (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) (Q).Carrier) :=
    heckeGeneralLinearMeasurable Q (m + 1)
  let : BorelSpace (GeneralLinear (m + 1) (Q).Carrier) := heckeGeneralLinearBorel Q (m + 1)
  let S := sphericalOpenSubgroup Q m
  let C := compactOpenPositive S (sphericalOpenSubgroup_isCompact Q m)
  let ν := μ.map g
  let : ν.IsHaarMeasure := g.isHaarMeasure_map μ
  have hMeas : Measurable (g : GeneralLinear (m + 1) Eᵥ → GeneralLinear (m + 1) (Q).Carrier) :=
    g.continuous.measurable
  refine ((Measure.haarMeasure_eq_iff C ν).mpr ?_).symm
  change μ.map g (S : Set (GeneralLinear (m + 1) (Q).Carrier)) = 1
  rw [Measure.map_apply hMeas S.isOpen.measurableSet]
  change μ (g ⁻¹' (sphericalSubgroup Q m : Set (GeneralLinear (m + 1) (Q).Carrier))) = 1
  rw [hPre]
  exact finiteWeilProductHaar_self K L (m + 1) v

variable {l m : ℕ}

set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (r + 1) v
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L (m + 1) v

/-- At an unramified unique place, the spherical induction map matches for the
adelic transfer factor and the normalized measures on the actual local groups. -/
def CyclicInductionInertSphericalTensorMatchingStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : Langlands.Global.FinitePlace K) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (w : FinitePlacesAbove L v) (hw : ∀ q, q = w) {l m : ℕ} (σ : L ≃ₐ[K] L)
    (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L → w.1.asIdeal.ramificationIdx (𝓞 K) = 1 →
  r + 1 < CompletionPadic.residuePrime v →
  (∀ x : E𝓌, x ∈ w.1.adicCompletionIntegers L ↔
    ∀ i, (inductionBasisAtUniquePlace w hw b).repr x i ∈ v.adicCompletionIntegers K) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  algebraMap L E𝓌 e₀ ∈ w.1.adicCompletionIntegers L →
  algebraMap L E𝓌 e₀⁻¹ ∈ w.1.adicCompletionIntegers L →
  ∃ A : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q₀ m,
    (∀ φ : SphericalHeckeAlgebra P r,
      AreWeightedTransferMatching (algebraRestrictionEmbedding
        (show Module.Basis (Fin (l + 1)) Fᵥ Eᵥ from b.baseChange Fᵥ) (m + 1))
        ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH (finiteSphericalTest v r φ)
        (fun x => A φ (finiteTensorGLCoordinates K L v (m + 1) x w))) ∧
    ∀ (s : Eigenvalues (r + 1)) (t : Eigenvalues (m + 1))
      (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ) (η : SphericalHeckeAlgebra Q₀ m →ₐ[ℂ] ℂ),
      IsSatakeCharacter P r s ω → IsSatakeCharacter Q₀ m t η →
      s.eulerPolynomial = Polynomial.expand ℂ (l + 1) t.eulerPolynomial →
      η.comp A = ω

set_option maxHeartbeats 3600000 in
theorem cyclicInductionInertSphericalTensorMatching
    (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) :
    CyclicInductionInertSphericalTensorMatchingStatement (m := m) v w hw σ b e₀ χ hχ := by
  intro hFL hσ hNorm hRam hLarge hBasis hNZ hSign hInt hIntInv
  let F := Fᵥ
  let D := Eᵥ
  let P₀ := P
  let Q₁ := Q
  let τ : D ≃ₐ[F] D := tensorFactorAut F σ
  let θ := uniquePlaceCompletionAutEquiv w hw σ
  let e : D ≃ₐ[F] E𝓌 := tensorUniqueCompletion v w hw
  let : Field D := IsField.toField (e.toRingEquiv.toMulEquiv.isField (Field.toIsField E𝓌))
  let bD : Module.Basis (Fin (l + 1)) F D := b.baseChange F
  let eD : D := Algebra.TensorProduct.includeRight e₀
  let a := algebraMap L E𝓌 e₀
  let κ : Fᵥˣ →* Circle := cyclicInductionPlaceCharacter χ hχ (.inr v)
  have hFactor : cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀ (.inr v) =
      inductionTransferFactor bD κ τ eD := by
    funext x
    unfold cyclicInductionPlaceFactor
    rw [cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v]
    exact algebraInductionTransferFactor_eq_inductionTransferFactor bD κ τ eD x
  have hκ := cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm
  have hSign₀ : θ a = (-1) ^ ((m + 1) * ((l + 1) - 1)) * a := by
    change θ (algebraMap L E𝓌 e₀) = _
    rw [uniquePlaceCompletionAutEquiv_algebraMap, hSign, map_mul, map_pow, map_neg, map_one]
  let hr : r + 1 = (m + 1) * (l + 1) := rfl
  have hInert := cyclicInductionInertSphericalInsertion w hw σ (l + 1) r m hr
    hFL hσ hRam hLarge κ (inductionBasisAtUniquePlace w hw b) a hκ hBasis
    ((map_ne_zero _).mpr hNZ) hInt (by simpa only [map_inv₀] using hIntInv) hSign₀
  obtain ⟨A, hMatch, hSatake⟩ := hInert
  refine ⟨A, ?_, hSatake⟩
  intro φ
  have hP : @Continuous F P₀.Carrier inferInstance P₀.canonicalTopologicalData.topology
      (RingEquiv.refl F) := by
    rw [← CompletionPadic.completion_topology_eq v]
    exact continuous_id
  have hP' : @Continuous P₀.Carrier F P₀.canonicalTopologicalData.topology inferInstance
      (RingEquiv.refl F).symm := by
    rw [← CompletionPadic.completion_topology_eq v]
    exact continuous_id
  have hQ : @Continuous D Q₁.Carrier inferInstance Q₁.canonicalTopologicalData.topology e := by
    rw [← FiniteExtension.tower_topology_eq v w.1]
    exact (tensorUniqueCompletion_bicontinuous v w hw).1
  have hQ' : @Continuous Q₁.Carrier D Q₁.canonicalTopologicalData.topology inferInstance e.symm := by
    rw [← FiniteExtension.tower_topology_eq v w.1]
    exact (tensorUniqueCompletion_bicontinuous v w hw).2
  let tF : TopologicalSpace F := (CompletionPadic.topologicalData v).topology
  let tG : TopologicalSpace (GeneralLinear (r + 1) F) := inferInstance
  let mG : MeasurableSpace (GeneralLinear (r + 1) F) := @borel _ tG
  let bG : @BorelSpace (GeneralLinear (r + 1) F) tG mG := ⟨rfl⟩
  let tD : TopologicalSpace D := inferInstance
  let : TopologicalSpace P₀.Carrier := P₀.canonicalTopologicalData.topology
  let : ValuativeRel P₀.Carrier := P₀.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField P₀.Carrier := P₀.canonicalTopologicalData.localField
  let : TopologicalSpace Q₁.Carrier := Q₁.canonicalTopologicalData.topology
  let : ValuativeRel Q₁.Carrier := Q₁.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField Q₁.Carrier := Q₁.canonicalTopologicalData.localField
  have hModule : IsModuleTopology P₀.Carrier Q₁.Carrier := by
    change @IsModuleTopology (P).Carrier (P).canonicalTopologicalData.topology
      (Q).Carrier _ _ (Q).canonicalTopologicalData.topology
    rw [← CompletionPadic.completion_topology_eq v, ← FiniteExtension.tower_topology_eq v w.1]
    exact isModuleTopology_adicCompletion w
  let eG := @generalLinearRingEquiv F P₀.Carrier _ _ tF P₀.canonicalTopologicalData.topology
    (r + 1) (RingEquiv.refl F) hP hP'
  let eH := generalLinearRingEquiv (R := D) (S := Q₁.Carrier) (n := m + 1) e.toRingEquiv hQ hQ'
  have heG (g : GeneralLinear (r + 1) F) : eG g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have heH (g : GeneralLinear (m + 1) D) :
      eH g = finiteTensorGLCoordinates K L v (m + 1) g w := by
    rw [finiteWeilMatrixCoordinates_apply]
    rfl
  have hG := baseHaar_map v r eG heG
  have hH := upperHaar_map v w hw m eH heH
  let b' := inductionBasisAtUniquePlace w hw b
  have hb' : basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv e.commutes bD = b' := by
    apply DFunLike.coe_injective
    funext i
    have he : e.toRingEquiv (bD i) = b' i := by
      change e (bD i) = uniquePlaceTensorEquiv w hw (bD i)
      rw [uniquePlaceTensorEquiv_apply]
      rfl
    let c := basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv e.commutes bD
    apply c.repr.injective
    apply Finsupp.ext
    intro j
    have hRepr : c.repr (e.toRingEquiv (bD i)) j = bD.repr (bD i) j :=
      basisUnderRingEquiv_repr_apply (RingEquiv.refl F) e.toRingEquiv e.commutes bD (bD i) j
    rw [← he, hRepr, c.repr_self, bD.repr_self]
  have heD : e eD = a := by
    change tensorUniqueCompletion v w hw (1 ⊗ₜ[K] e₀) = _
    rw [tensorUniqueCompletion_tmul, map_one, one_mul]
  let d := Units.mapEquiv (Matrix.reindexAlgEquiv F F (finCongr hr)).toMulEquiv
  have hd : (d : GeneralLinear (r + 1) F → GeneralLinear (r + 1) F) = id := by
    funext g
    apply Units.ext
    rfl
  have hd' : (d.symm : GeneralLinear (r + 1) F → GeneralLinear (r + 1) F) = id := by
    funext g
    apply d.injective
    rw [d.apply_symm_apply]
    exact (congrFun hd g).symm
  let φ₀ : GeneralLinear (r + 1) P₀.Carrier → ℂ := φ
  let f₀ : GeneralLinear (m + 1) Q₁.Carrier → ℂ := A φ
  let Matches (c : Module.Basis (Fin (l + 1)) P₀.Carrier Q₁.Carrier) (z : Q₁.Carrier)
      (νG : @Measure (GeneralLinear (r + 1) P₀.Carrier) (heckeGeneralLinearMeasurable P₀ (r + 1)))
      (νH : @Measure (GeneralLinear (m + 1) Q₁.Carrier) (heckeGeneralLinearMeasurable Q₁ (m + 1)))
      (u : GeneralLinear (r + 1) P₀.Carrier → ℂ) : Prop :=
    @AreKappaMatching P₀.Carrier inferInstance P₀.canonicalTopologicalData.valuativeRel
      P₀.canonicalTopologicalData.topology P₀.canonicalTopologicalData.localField
      Q₁.Carrier inferInstance inferInstance Q₁.canonicalTopologicalData.topology inferInstance
      (l + 1) (m + 1)
      (heckeGeneralLinearMeasurable P₀ (r + 1)) (heckeGeneralLinearBorel P₀ (r + 1))
      (heckeGeneralLinearMeasurable Q₁ (m + 1)) (heckeGeneralLinearBorel Q₁ (m + 1)) c κ θ z νG νH u f₀
  have hφ : Matches b' a
      (@Measure.map _ _ (heckeGeneralLinearMeasurable P₀ (r + 1))
        (heckeGeneralLinearMeasurable P₀ (r + 1)) d (sphericalHaar P₀ r))
      (sphericalHaar Q₁ m) (φ₀ ∘ d.symm) :=
    hMatch φ
  rw [hd, hd', Measure.map_id, Function.comp_id, ← hG, ← hH, ← hb', ← heD] at hφ
  have hPull := @cyclicInductionMatchingRingEquiv F D P₀.Carrier Q₁.Carrier
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    tF (CompletionPadic.topologicalData v).valuativeRel (CompletionPadic.topologicalData v).localField
    P₀.canonicalTopologicalData.topology P₀.canonicalTopologicalData.valuativeRel
    P₀.canonicalTopologicalData.localField
    tD inferInstance inferInstance inferInstance
    Q₁.canonicalTopologicalData.topology inferInstance inferInstance hModule
    (m + 1) (l + 1) mG bG (borel _) ⟨rfl⟩
    (heckeGeneralLinearMeasurable P₀ (r + 1)) (heckeGeneralLinearBorel P₀ (r + 1))
    (heckeGeneralLinearMeasurable Q₁ (m + 1)) (heckeGeneralLinearBorel Q₁ (m + 1))
    (RingEquiv.refl F) e.toRingEquiv hP hP' hQ hQ' e.commutes bD τ θ
    (tensorUniqueCompletion_congr v w hw σ) κ eD μG μH φ₀ f₀ hφ
  have hChar : κ.comp (Units.map (RingEquiv.refl F).toMonoidHom) = κ := by
    ext a'
    rfl
  have hWeighted := (@areWeightedTransferMatching_iff_areKappaMatching
    F inferInstance (CompletionPadic.topologicalData v).valuativeRel tF
    (CompletionPadic.topologicalData v).localField D inferInstance inferInstance tD inferInstance
    (l + 1) (m + 1) mG bG (borel _) ⟨rfl⟩ bD κ τ eD μG μH (φ₀ ∘ eG) (f₀ ∘ eH)).mpr
      (hChar ▸ hPull)
  rw [hFactor]
  exact hWeighted

end Langlands.TraceFormula
