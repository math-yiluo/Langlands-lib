import Langlands.TraceFormula.CyclicAdelicConvolution
import Langlands.TraceFormula.CyclicAdelicSpectralConditions
import Langlands.TraceFormula.CyclicRationalClassIsolation
import Langlands.TraceFormula.RationalEllipticSingleOrbitTwistedTrace
import Langlands.TraceFormula.WeilGeneralLinearSplitComponent
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.GeneralLinearWeilTwistedClosedOrbitProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof

/-! # Tempered twisted traces detect σ-elliptic orbital integrals: the global argument

See `CyclicEllipticDetection.md`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NumberField CompactlySupported BigOperators Pointwise

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open Global.FunctionalEquationComparison GlobalizationTensor HarmonicAnalysis
open AdelicGroupAutomorphism GroupScheme JacquetLanglands
open Langlands.Global.PositiveRealTorus Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open scoped FiniteExtension

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uF uE uW

section Helpers

/-- A finite product of values in `{0, 1}` equal to one has every factor equal to one. -/
theorem eq_one_of_prod_eq_one_of_binary {X : Type*} [Fintype X] (f : X → ℂ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (h : ∏ i, f i = 1) (i : X) : f i = 1 := by
  rcases hf i with h0 | h1
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at h
    exact absurd h zero_ne_one
  · exact h1

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- Inserting a finite local point through the norm-one construction agrees with the adelic
insertion at that place. -/
theorem finitePlacePointInclusion_eq_ofPlace (v : FinitePlace K)
    (x : PlaceGroupPoints K G (.inr v)) :
    finitePlacePointInclusion K G v x = ofPlace K G (.inr v) x := by
  apply ext_atPlace K G
  intro j
  by_cases hj : j = .inr v
  · subst hj
    rw [atPlace_finitePlacePointInclusion, atPlace_ofPlace_same]
  · rw [atPlace_finitePlacePointInclusion_of_ne K G _ _ hj, atPlace_ofPlace_of_ne K G _ _ hj]

end Helpers

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

section LowerFactor

variable (n : ℕ)

set_option hygiene false in
local notation "Wn" => cyclicWeilGroup K L n

/-- A lower-place factor is determined by its values on localized adelic points. -/
theorem cyclicLowerTestFactor_eq_of_prod
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u}) (p : FinitePlace K)
    (ψ : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (φ : PlaceGroupPoints K Wn (.inr p) → ℂ)
    (h : ∀ g : AdelicGroupPoints K Wn,
      (∏ w : FinitePlacesAbove L p, ψ w (finiteComponent L n w.val (cyclicWeilAdelicMap K L n g))) =
        φ (atPlace K Wn (.inr p) g)) :
    cyclicLowerTestFactor K L n p ψ = φ := by
  funext x
  have hx := atPlace_ofPlace_same K Wn (.inr p) x
  rw [← hx, cyclicLowerTestFactor_atPlace K L n p hL ψ, h]

end LowerFactor

variable (r m : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L (r + 1)

private local instance (p : FinitePlace K) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance (p : FinitePlace K) : ValuativeRel (p.adicCompletion K) :=
  (CompletionPadic.topologicalData p).valuativeRel
private local instance (p : FinitePlace K) : IsNonarchimedeanLocalField (p.adicCompletion K) :=
  (CompletionPadic.topologicalData p).localField

attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Global elliptic detection.** Let `L/K` be a cyclic extension of number fields of degree
`m + 1` generated by `s`, and let `p₀, p₁, p₂` be distinct finite places of `K`. Suppose the
completed tensor algebra at `p₀` is identified with a cyclic local field extension `E/F`
carrying `s` to `σ`, and the completed tensor algebras at `p₁, p₂` are split with `s` acting by
the cyclic shift. Then no test function on `GL_{r+1}(E)` killing all irreducible tempered
twisted traces has a nonzero σ-orbital integral at a σ-elliptic element. -/
theorem cyclicEllipticDetection_false
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (s : L ≃ₐ[K] L) (hs : IsCyclicAlgebra s (m + 1))
    (p₀ p₁ p₂ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    {E : Type uE} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [ValuativeRel E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Algebra F E] [IsModuleTopology F E]
    [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]
    (σ : E ≃ₐ[F] E) {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (eE : LocalBaseChangeAlgebra K L (.inr p₀) ≃+* E) (he : Continuous eE)
    (he' : Continuous eE.symm)
    (heσ : ∀ z, eE (localGalois K L s (.inr p₀) z) = σ (eE z))
    (c₁ : LocalBaseChangeAlgebra K L (.inr p₁) ≃ₐ[p₁.adicCompletion K]
      (Fin (m + 1) → p₁.adicCompletion K))
    (hc₁ : ∀ z, c₁ (localGalois K L s (.inr p₁) z) =
      splitCyclicShift (p₁.adicCompletion K) (m + 1) (c₁ z))
    (c₂ : LocalBaseChangeAlgebra K L (.inr p₂) ≃ₐ[p₂.adicCompletion K]
      (Fin (m + 1) → p₂.adicCompletion K))
    (hc₂ : ∀ z, c₂ (localGalois K L s (.inr p₂) z) =
      splitCyclicShift (p₂.adicCompletion K) (m + 1) (c₂ z))
    (haar : Measure (GeneralLinear (r + 1) E)) [haar.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E))
    (hzero : ∀ (V : Type uW) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (r + 1) E) V) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → IsTemperedRep ρ → ∀ A : SigmaIntertwiner σ (r + 1) ρ,
        twistedDistribution haar ρ hρ A.toLinearMap φ = 0)
    (δ : GeneralLinear (r + 1) E) (hδ : IsSigmaElliptic σ l δ)
    (μC : Measure (sigmaCentralizer σ (r + 1) δ)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (sigmaCentralizer σ (r + 1) δ)))
    (hν : IsCompatible _ haar μC ν) (hne : sigmaOrbitalIntegral σ (r + 1) δ ν φ ≠ 0) :
    False := by
  classical
  -- The global group, its central split torus, and the Haar invariance.
  have hPD : ParabolicDynamicStatement.{u} := parabolicDynamic
  have hG : IsConnectedReductive W :=
    WeilGeneralLinearSplitComponent.isConnectedReductive_weilGroup K L (r + 1)
  have : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    normOneHaarRightInvariant K W hG.smooth hG.connectedSpace
  obtain ⟨T, i, I, _, eT, hi, hfi, hc, hfix⟩ :=
    WeilGeneralLinearSplitComponent.exists_galoisFixed_centralSplitTorus K L (r + 1)
      (Nat.succ_pos r) s
  have := hfi
  let τ := unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s
  let : MeasurableSpace (PlaceGroupPoints K W (.inr p₀)) := borel _
  have : BorelSpace (PlaceGroupPoints K W (.inr p₀)) := ⟨rfl⟩
  let : MeasurableSpace (PlaceGroupPoints K W (.inr p₁)) := borel _
  have : BorelSpace (PlaceGroupPoints K W (.inr p₁)) := ⟨rfl⟩
  let bE := weilFinitePlaceGroupEquiv K L r p₀ eE he he'
  let κ₂ := weilSplitFinitePlaceGLCoordinates K L r p₂ m c₂
  -- Local tests at the three places.
  obtain ⟨U₀, hU₀, hU₀ne, hU₀nv⟩ := exists_distinguishedLocalOrbitalNeighborhood K L r p₀ eE he he'
    s σ hσ heσ haar φ δ hδ μC ν hν hne
  obtain ⟨φ₁, ψ₁, U₁, hU₁, hU₁ne, hU₁nv, hψ₁, w₁, hw₁⟩ :=
    exists_splitWeilCuspidalTest K L r p₁ m hL s c₁ hc₁
  obtain ⟨hU₂, hU₂ne⟩ := splitWeilEllipticProduct_isOpen_nonempty K L r p₂ m c₂
  -- The rational point.
  obtain ⟨t, ht₀, ht₁, ht₂⟩ := exists_cyclicRationalNormOnePoint_mem_three_finite_places K L r
    p₀ p₁ p₂ h₀₁ h₀₂ h₁₂ hU₀ hU₁ hU₂ hU₀ne hU₁ne hU₂ne
  let δr := cyclicRationalNormOnePoint K L r t
  have hell : IsSigmaElliptic s (m + 1) t := by
    refine isSigmaElliptic_of_splitWeil_twistedConj K L r p₂ m s c₂ hc₂ hs t
      (1 : PlaceGroupPoints K W (.inr p₂)) ?_
    rw [inv_one, one_mul, map_one, mul_one]
    exact ht₂
  have hreg : IsSigmaRegular s (m + 1) t := by
    obtain ⟨g₀, hg₀, hg₀e⟩ := hell
    exact ⟨g₀, hg₀, hg₀e.isRegularSemisimple⟩
  have hra : Φ ((δr : normOneSubgroup K W) : AdelicGroupPoints K W) =
      AdelicGL.rational L (r + 1) t :=
    cyclicWeilAdelicMap_cyclicRationalNormOnePoint K L r hL p₀ t
  have hO : IsClosed (TwistedOrbit (normOneAut K τ) (δr : normOneSubgroup K W)) :=
    generalLinearWeilTwistedClosedOrbit.{u} K L s (m + 1) hs (r + 1) δr t hra hell
  have hcomm : ∀ x y : twistedCentralizer (normOneAut K τ).toMonoidHom
      (δr : normOneSubgroup K W), x * y = y * x :=
    twistedCentralizer_commutative_of_isSigmaElliptic.{u} K L s (m + 1) hs (r + 1) δr t hra hell
  -- Archimedean kernels and exterior finite factors.
  obtain ⟨α, hαnn, hαpos⟩ := exists_nonneg_kernel_pos L (r + 1) 1
  obtain ⟨α', hα'nn, hα'pos⟩ := exists_nonneg_kernel_pos L (r + 1)
    (AdelicGL.infinite L (r + 1) (Φ ((δr : normOneSubgroup K W) : AdelicGroupPoints K W)))
  let P : Finset (FinitePlace K) := {p₀, p₁, p₂}
  have hp₀P : p₀ ∈ P := by simp [P]
  have hp₁P : p₁ ∈ P := by simp [P]
  obtain ⟨S, hS, hδS, b, hb, hbδ⟩ := exists_positiveCyclicTestExterior K L (r + 1) P
    (Φ ((δr : normOneSubgroup K W) : AdelicGroupPoints K W))
  -- The distinguished factor over the unique upper place.
  obtain ⟨w₀, ψ₀, hw₀, hψ₀⟩ := exists_distinguishedUpperPlaceTest K L r p₀ eE he he' hL φ
  let F₀ : ∀ w : FinitePlacesAbove L p₀, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val) :=
    fun w => (hw₀ w).symm ▸ ψ₀
  have hF₀ : cyclicLowerTestFactor K L (r + 1) p₀ F₀ = fun x => φ (bE x) := by
    refine cyclicLowerTestFactor_eq_of_prod K L (r + 1) hL p₀ F₀ _ fun g => ?_
    rw [Fintype.prod_eq_single w₀ fun w hw => absurd (hw₀ w) hw]
    exact hψ₀ g
  have hF₁ : cyclicLowerTestFactor K L (r + 1) p₁ ψ₁ = φ₁ :=
    cyclicLowerTestFactor_eq_of_prod K L (r + 1) hL p₁ ψ₁ φ₁ hψ₁
  -- Families of upper factors with a variable factor over `p₂`.
  let d : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p,
      SchwartzBruhat (FiniteLocalGL L (r + 1) w.val) := fun _ w => b w.val
  let Fam (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p,
        SchwartzBruhat (FiniteLocalGL L (r + 1) w.val) :=
    Function.update (Function.update (Function.update d p₀ F₀) p₁ ψ₁) p₂ F₂
  have hFam₀ (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      Fam F₂ p₀ = F₀ := by
    change Function.update (Function.update (Function.update d p₀ F₀) p₁ ψ₁) p₂ F₂ p₀ = F₀
    rw [Function.update_of_ne h₀₂, Function.update_of_ne h₀₁, Function.update_self]
  have hFam₁ (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      Fam F₂ p₁ = ψ₁ := by
    change Function.update (Function.update (Function.update d p₀ F₀) p₁ ψ₁) p₂ F₂ p₁ = ψ₁
    rw [Function.update_of_ne h₁₂, Function.update_self]
  have hFam₂ (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      Fam F₂ p₂ = F₂ := Function.update_self _ _ _
  -- Every tensor of this shape is the distinguished factor times an invariant exterior.
  have h3 (c : InfiniteAdelicGL L (r + 1) → ℂ)
      (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val))
      (g : AdelicGroupPoints K W) :
      archimedeanFiniteTensor L (r + 1) c (finiteTest L (r + 1) S
          (extendUpperTests K L (r + 1) P (fun p => Fam F₂ p.val) b)) (Φ g) =
        φ (bE (atPlace K W (.inr p₀) g)) * (φ₁ (atPlace K W (.inr p₁) g) *
          (cyclicLowerTestFactor K L (r + 1) p₂ F₂ (atPlace K W (.inr p₂) g) *
            cyclicTestExterior K L (r + 1) P S c b (Φ g))) := by
    have hT := congrFun (archimedeanFiniteTensor_eq_threePlaceTensor K L (r + 1) P S hL
      p₀ p₁ p₂ h₀₁ h₀₂ h₁₂ rfl hS c (Fam F₂) b) g
    rw [hT]
    simp only [threePlaceTensor, hFam₀, hFam₁, hFam₂, hF₀, hF₁]
  -- The local nonvanishing hypotheses at `p₀` and `p₁`.
  have ht₀' (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      LocalTwistedOrbitalNonvanishingAt K W p₀ τ
        (normOneFinitePlaceProjection K W p₀ (δr : normOneSubgroup K W))
        (cyclicLowerTestFactor K L (r + 1) p₀ (Fam F₂ p₀)) := by
    rw [hFam₀, hF₀]
    exact hU₀nv _ ht₀
  have ht₁' (F₂ : ∀ w : FinitePlacesAbove L p₂, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) :
      LocalTwistedOrbitalNonvanishingAt K W p₁ τ
        (normOneFinitePlaceProjection K W p₁ (δr : normOneSubgroup K W))
        (cyclicLowerTestFactor K L (r + 1) p₁ (Fam F₂ p₁)) := by
    rw [hFam₁, hF₁]
    exact hU₁nv _ ht₁
  -- A coarse cutoff at `p₂` inside the regular elliptic locus.
  have : CharZero (p₂.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (p₂.adicCompletion K)).injective
  obtain ⟨hEll, -⟩ := splitEllipticProduct_isOpen_nonempty (p₂.adicCompletion K) r m
  obtain ⟨φc, ψc, hφct, hφcbin, -, hφcA, hψc, -⟩ :=
    exists_splitWeilOrbitTest K L r p₂ m hL s c₂ hc₂ hs ∅ hreg hEll ht₂
  have hFc : cyclicLowerTestFactor K L (r + 1) p₂ ψc = φc :=
    cyclicLowerTestFactor_eq_of_prod K L (r + 1) hL p₂ ψc φc hψc
  -- The compact region containing the support of every convolution test considered.
  let bFc := finiteTest L (r + 1) S (extendUpperTests K L (r + 1) P (fun p => Fam ψc p.val) b)
  let Cα : Set (InfiniteAdelicGL L (r + 1)) :=
    tsupport (fun z => α.val.val z) * tsupport (fun z => α'.val.val z)
  let Ωad : Set (AdelicGroupPoints K W) :=
    {g | AdelicGL.infinite L (r + 1) (Φ g) ∈ Cα ∧
      AdelicGL.finite L (r + 1) (Φ g) ∈ tsupport (bFc.val : FiniteAdelicGL L (r + 1) → ℂ)}
  have hΩad : IsCompact Ωad := by
    have hX : IsCompact ((AdelicGL.split L (r + 1)).toHomeomorph ⁻¹'
        (Cα ×ˢ tsupport (bFc.val : FiniteAdelicGL L (r + 1) → ℂ))) :=
      (AdelicGL.split L (r + 1)).toHomeomorph.isCompact_preimage.mpr
        ((α.property.mul α'.property).prod bFc.property)
    have hY := (cyclicWeilAdelicEquiv K L (r + 1)).toHomeomorph.isCompact_preimage.mpr hX
    have hEq : Ωad = (cyclicWeilAdelicEquiv K L (r + 1)).toHomeomorph ⁻¹'
        ((AdelicGL.split L (r + 1)).toHomeomorph ⁻¹'
          (Cα ×ˢ tsupport (bFc.val : FiniteAdelicGL L (r + 1) → ℂ))) := by
      ext g
      change _ ↔ (AdelicGL.infinite L (r + 1) (cyclicWeilAdelicEquiv K L (r + 1) g) ∈ Cα ∧
        AdelicGL.finite L (r + 1) (cyclicWeilAdelicEquiv K L (r + 1) g) ∈
          tsupport (bFc.val : FiniteAdelicGL L (r + 1) → ℂ))
      rw [cyclicWeilAdelicEquiv_coe]
      rfl
    rw [hEq]
    exact hY
  obtain ⟨Ω₁, hΩ₁, -, hΩ₁f⟩ := positiveAverageOrbitSupport.{u} K W T i hi I eT Ωad hΩad
  have hcontc : Continuous fun z : normOneSubgroup K W =>
      φc (atPlace K W (.inr p₂) (z : AdelicGroupPoints K W)) :=
    (SchwartzBruhat.continuous φc).comp
      ((atPlace K W (.inr p₂)).continuous.comp continuous_subtype_val)
  let Ω : Set (normOneSubgroup K W) :=
    Ω₁ ∩ {z | φc (atPlace K W (.inr p₂) (z : AdelicGroupPoints K W)) = 1}
  have hΩ : IsCompact Ω := hΩ₁.inter_right (isClosed_eq hcontc continuous_const)
  have hΩell : ∀ z ∈ Ω,
      IsRegularElliptic (List.ofFn (κ₂ (atPlace K W (.inr p₂) (z : AdelicGroupPoints K W)))).prod := by
    intro z hz
    have h1 : φc (atPlace K W (.inr p₂) (z : AdelicGroupPoints K W)) ≠ 0 := by
      rw [hz.2]
      exact one_ne_zero
    exact hφcA _ h1
  -- The isolating cutoff at `p₂`.
  let A₂ : Set (Fin (m + 1) → GeneralLinear (r + 1) (p₂.adicCompletion K)) :=
    {y | φc (κ₂.symm y) ≠ 0}
  have hA₂ : IsOpen A₂ :=
    isOpen_ne_fun ((SchwartzBruhat.continuous φc).comp κ₂.symm.continuous) continuous_const
  have htA₂ : κ₂ (atPlace K W (.inr p₂) ((δr : normOneSubgroup K W) : AdelicGroupPoints K W)) ∈
      A₂ := by
    change φc (κ₂.symm (κ₂ _)) ≠ 0
    rw [ContinuousMulEquiv.symm_apply_apply, hφct]
    exact one_ne_zero
  obtain ⟨φ₂, ψ₂, hφ₂t, -, hψ₂bin, hφ₂A, hψ₂, hiso⟩ :=
    exists_isolatingSplitWeilOrbitTest K L r p₂ m hL s c₂ hc₂ hs Ω hΩ hΩell hreg hA₂ htA₂
  have hF₂ : cyclicLowerTestFactor K L (r + 1) p₂ ψ₂ = φ₂ :=
    cyclicLowerTestFactor_eq_of_prod K L (r + 1) hL p₂ ψ₂ φ₂ hψ₂
  have hφ₂c (x : PlaceGroupPoints K W (.inr p₂)) (hx : φ₂ x ≠ 0) : φc x ≠ 0 := by
    have h := hφ₂A x hx
    change φc (κ₂.symm (κ₂ x)) ≠ 0 at h
    rwa [ContinuousMulEquiv.symm_apply_apply] at h
  have hF₂bin : ∀ w x, Fam ψ₂ p₂ w x = 0 ∨ Fam ψ₂ p₂ w x = 1 := by
    rw [hFam₂]
    exact hψ₂bin
  have hF₂δ : ∀ w : FinitePlacesAbove L p₂, Fam ψ₂ p₂ w
      (finiteComponent L (r + 1) w.val (Φ ((δr : normOneSubgroup K W) : AdelicGroupPoints K W))) =
        1 := by
    rw [hFam₂]
    intro w
    refine eq_one_of_prod_eq_one_of_binary (fun w => ψ₂ w (finiteComponent L (r + 1) w.val
      (Φ ((δr : normOneSubgroup K W) : AdelicGroupPoints K W)))) (fun w => hψ₂bin w _) ?_ w
    exact (hψ₂ _).trans hφ₂t
  -- The convolution test and its nonvanishing orbital integral.
  obtain ⟨K', hK', hform, hnv⟩ := exists_cyclicConvolution_twistedOrbital_ne_zero K L (r + 1)
    P S T i hi I eT hc τ hL hfix p₀ p₁ p₂ h₀₁ h₀₂ h₁₂ rfl hS (δr : normOneSubgroup K W) hO hcomm
    hδS b hb hbδ (Fam ψ₂) hF₂bin hF₂δ (ht₀' ψ₂) (ht₁' ψ₂) α α' hαnn hαpos hα'nn hα'pos
  let μG : Measure (AdelicGroupPoints K W) := Measure.haar
  let bF := finiteTest L (r + 1) S (extendUpperTests K L (r + 1) P (fun p => Fam ψ₂ p.val) b)
  let f₁ := cyclicAdelicTensor K L (r + 1) α (CompactFiniteGLTest.subgroupIndicator L (r + 1) K' hK')
  let f₂ := cyclicAdelicTensor K L (r + 1) α' bF
  let fC := cyclicConvolutionTest K L (r + 1) μG f₁ f₂
  let cK := cyclicArchimedeanConvolution K L (r + 1) μG K' α α'
  have hform' (g : AdelicGroupPoints K W) :
      fC g = φ (bE (atPlace K W (.inr p₀) g)) * (φ₁ (atPlace K W (.inr p₁) g) *
        (φ₂ (atPlace K W (.inr p₂) g) * cyclicTestExterior K L (r + 1) P S cK b (Φ g))) := by
    rw [← hF₂]
    exact (hform g).trans (h3 cK ψ₂ g)
  -- Support of the convolution test.
  have hsupp : Function.support (fC : AdelicGroupPoints K W → ℂ) ⊆ Ωad := by
    intro y hy
    have hy' : fC y ≠ 0 := hy
    have hy3 := hy'
    rw [hform'] at hy3
    obtain ⟨hA₀, hy3⟩ := mul_ne_zero_iff.mp hy3
    obtain ⟨hA₁, hy3⟩ := mul_ne_zero_iff.mp hy3
    obtain ⟨hA₂', hX⟩ := mul_ne_zero_iff.mp hy3
    have hc : archimedeanFiniteTensor L (r + 1) cK bFc (Φ y) ≠ 0 := by
      rw [h3 cK ψc y, hFc]
      exact mul_ne_zero hA₀ (mul_ne_zero hA₁ (mul_ne_zero (hφ₂c _ hA₂') hX))
    obtain ⟨hcK, hbFc⟩ := mul_ne_zero_iff.mp hc
    exact ⟨cyclicArchimedeanConvolution_mem_of_ne_zero K L (r + 1) μG K' α α' _ hcK,
      subset_tsupport _ hbFc⟩
  -- Spectral hypotheses for the trace formula.
  have hcusp : HasVanishingConstantTerms
      ((extendUpperTests K L (r + 1) P (fun p => Fam ψ₂ p.val) b w₁.val :
        FiniteLocalGL L (r + 1) w₁.val → ℂ)) := by
    rw [extendUpperTests_of_above K L (r + 1) P (fun p => Fam ψ₂ p.val) b ⟨p₁, hp₁P⟩ w₁]
    change HasVanishingConstantTerms (⇑(Fam ψ₂ p₁ w₁))
    rw [hFam₁]
    exact hw₁
  have hw₁S : w₁.val ∈ S := hS ((mem_finitePlacesOver P w₁.val).mpr
    ((finitePlacesAbove_under p₁ w₁).symm ▸ hp₁P))
  have hrad₂ := cyclicWeil_radicalIntegral_eq_zero_of_tensor K L r hPD hG f₂ S
    (extendUpperTests K L (r + 1) P (fun p => Fam ψ₂ p.val) b)
    (ArchimedeanGL.kernelToContinuousMap L (r + 1) α')
    (fun g => cyclicAdelicTensor_apply K L (r + 1) α' _ g) w₁.val hw₁S hcusp
  obtain ⟨d₀⟩ := nonempty_twistedGeometricMeasures_of_commutative
    (Γ := rationalNormOneSubgroup K W) (θ := (normOneAut K τ).toMonoidHom)
    (δ := (δr : normOneSubgroup K W)) (μG := (Measure.haar : Measure (normOneSubgroup K W)))
    (isDiscrete_rationalNormOneSubgroup K W) (normOneAut K τ).continuous hcomm
  have hTF := generalLinearRationalEllipticSingleOrbitTwistedTrace.{u} K L s (m + 1) hs (r + 1)
    hPD hG T i hi I eT hc hfix f₁ f₂
    (fun h => cyclicAdelicTensor_isHilbertSchmidt K L r hPD hG T i hi I eT hc α _ h)
    (fun h => cyclicAdelicTensor_isHilbertSchmidt K L r hPD hG T i hi I eT hc α' _ h)
    hrad₂ δr d₀
  obtain ⟨hΘ, hΘμ, h, hTC, hfin, htr⟩ := hTF (by
    intro q hq
    obtain ⟨x, hx⟩ := hq
    obtain ⟨hzΩ₁, y, hy, hyz⟩ := (hΩ₁f (normalizedPositiveHaarMeasure K W T i hi I eT hc) fC
      hsupp).1 _ hx
    have hy' : fC y ≠ 0 := hy
    rw [hform'] at hy'
    have hφ₂y : φ₂ (atPlace K W (.inr p₂) y) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy').2).2).1
    rw [hyz p₂] at hφ₂y
    have hφcz := hφ₂c _ hφ₂y
    have hzΩ : x⁻¹ * (q : normOneSubgroup K W) * normOneAut K τ x ∈ Ω :=
      ⟨hzΩ₁, (hφcbin _).resolve_left hφcz⟩
    exact hiso q ⟨x, hzΩ, hφ₂y⟩)
  -- The twisted trace vanishes by the local hypothesis at `p₀`.
  let fw : AdelicGroupPoints K W → ℂ := fun g => φ₁ (atPlace K W (.inr p₁) g) *
    (φ₂ (atPlace K W (.inr p₂) g) * cyclicTestExterior K L (r + 1) P S cK b (Φ g))
  have hfeq : (fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG) =
      fun g => φ (bE (atPlace K W (.inr p₀) g)) * fw g :=
    funext hform'
  have hfw : ∀ g x, fw (g * ofPlace K W (.inr p₀) x) = fw g := by
    intro g x
    have h01 : (Sum.inr p₁ : Place K) ≠ .inr p₀ := fun h => h₀₁ (Sum.inr.inj h).symm
    have h02 : (Sum.inr p₂ : Place K) ≠ .inr p₀ := fun h => h₀₂ (Sum.inr.inj h).symm
    have hX := cyclicTestExterior_mul_finitePlacePointInclusion K L (r + 1) P S hL hS cK b
      ⟨p₀, hp₀P⟩ g x
    rw [finitePlacePointInclusion_eq_ofPlace] at hX
    simp only [fw, map_mul, atPlace_ofPlace_of_ne K W _ _ h01, atPlace_ofPlace_of_ne K W _ _ h02,
      mul_one]
    rw [hX]
  have hf : Integrable (fun g => φ (bE (atPlace K W (.inr p₀) g)) * fw g) μG := by
    rw [← hfeq]
    exact h
  have hcongr : ∀ (f' : AdelicGroupPoints K W → ℂ)
      (hf' : f' = fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG) (h' : Integrable f' μG),
      haarQuotientL2IntegratedAction K W T i hi I eT hc μG f' h' =
        haarQuotientL2IntegratedAction K W T i hi I eT hc μG _ h := by
    rintro f' rfl h'
    rfl
  have hcuspR (ψ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K W T i)) :
      haarQuotientL2IntegratedAction K W T i hi I eT hc μG _ h ψ ∈
        fullAEL2CuspidalSubmodule K W hPD hG T i hi I eT hc :=
    cyclicWeil_integratedAction_mem_cuspidal_of_tensor K L r hPD hG T i hi I eT hc fC S
      (extendUpperTests K L (r + 1) P (fun p => Fam ψ₂ p.val) b) cK hform w₁.val hw₁S hcusp h ψ
  have hvan := weilTwistedTrace_eq_zero_of_tempered K L s r p₀ σ eE he he' hPD hG T i hi I eT hc
    l hσ.pos hσ.pow_eq_one heσ hΘ hΘμ haar φ hzero μG fw hfw hf
  dsimp only at hvan
  rw [hcongr _ hfeq.symm hf] at hvan
  have htr0 := hvan hTC hcuspR
  -- The geometric side is nonzero.
  have := d₀.rightInvariant
  have := d₀.finiteOnCompacts
  have := d₀.openPos
  have hO' : d₀.orbitalValue (fun x : normOneSubgroup K W =>
      ∫ a, (fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG)
        (positivePointMap K W T i a * (x : AdelicGroupPoints K W))
          ∂normalizedPositiveHaarMeasure K W T i hi I eT hc) ≠ 0 :=
    hnv d₀.centralizer d₀.orbital d₀.orbital_compatible
  have hrat0 : d₀.rational Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr d₀.rational_compatible.nonzero
  have hratT : d₀.rational Set.univ ≠ ⊤ := hfin hO'
  have hterm : d₀.term (fun x : normOneSubgroup K W =>
      ∫ a, (fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG)
        (positivePointMap K W T i a * (x : AdelicGroupPoints K W))
          ∂normalizedPositiveHaarMeasure K W T i hi I eT hc) ≠ 0 := by
    unfold TwistedGeometricMeasures.term
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hrat0, hratT⟩)) hO'
  exact hterm (htr.symm.trans htr0)

end Langlands.TraceFormula
