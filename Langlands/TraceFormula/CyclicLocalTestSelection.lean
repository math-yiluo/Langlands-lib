import Langlands.BaseChange.SigmaEllipticOrbitalNeighborhood
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Langlands.TraceFormula.LocalTwistedOrbitalTransport
import Langlands.TraceFormula.SplitCuspidalEllipticTest
import Langlands.TraceFormula.SplitUpperPlaceTests
import Langlands.TraceFormula.WeilTemperedTwistedTraceVanishing

/-! # Cyclic test factors on Weil restriction points -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open GroupScheme HarmonicAnalysis QuotientIntegration AdelicGroupAutomorphism
open scoped FiniteExtension BigOperators

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace

universe u uF uE

local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (p : FinitePlace K)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "M" => PlaceGroupPoints K W (Sum.inr p)
set_option hygiene false in
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)
set_option hygiene false in
local notation "Gᵥ" => GeneralLinear (r + 1) (p.adicCompletion K)

set_option hygiene false in
local notation "a[" s "]" => unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s
set_option hygiene false in
local notation "θ[" s "]" => (W).affinePointsTarget (a[s]).asIso.hom (placeCompletion K (.inr p))

section Distinguished

variable {E : Type uE} [Field E] [TopologicalSpace E]
  (e : Eᵥ ≃+* E) (he : Continuous e) (he' : Continuous e.symm)

set_option hygiene false in
local notation "b" => weilFinitePlaceGroupEquiv K L r p e he he'

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- At the distinguished place the pullback test on the Weil points is the test
on the unique upper completion evaluated on the adelic image. -/
theorem exists_distinguishedUpperPlaceTest
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E)) :
    ∃ (w : FinitePlacesAbove L p) (ψ : SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)),
      (∀ w' : FinitePlacesAbove L p, w' = w) ∧
      ∀ g : AdelicGroupPoints K W,
        ψ (GlobalizationTensor.finiteComponent L (r + 1) w.val (cyclicWeilAdelicMap K L (r + 1) g)) =
          φ (b (atPlace K W (.inr p) g)) := by
  let : Subsingleton (FinitePlacesAbove L p) := subsingleton_finitePlacesAbove_of_tensorField p e
  let w := placeAbove L p
  let hw (w' : FinitePlacesAbove L p) : w' = w := Subsingleton.elim _ _
  let d : Eᵥ ≃+* w.val.adicCompletion L := (tensorUniqueCompletion p w hw).toRingEquiv
  have hd : Continuous d := (tensorUniqueCompletion_bicontinuous p w hw).1
  have hd' : Continuous d.symm := (tensorUniqueCompletion_bicontinuous p w hw).2
  let c : FiniteLocalGL L (r + 1) w.val ≃ₜ* GeneralLinear (r + 1) E :=
    generalLinearRingEquiv (d.symm.trans e) (he.comp hd') (hd.comp he')
  refine ⟨w, Hecke.TestFunction.pullback c.toHomeomorph φ, hw, fun g => ?_⟩
  rw [Hecke.TestFunction.pullback_apply, finiteComponent_cyclicWeilAdelicMap K L p w (r + 1) h]
  apply congrArg φ
  let x := localPointsEquiv K L (r + 1) (.inr p) (atPlace K W (.inr p) g)
  apply Units.ext
  apply Matrix.ext
  intro i j
  change e (d.symm (finiteTensorComponent K L p w (x i j))) = e (x i j)
  exact congrArg e (d.symm_apply_apply (x i j))

variable [IsTopologicalRing E] {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F E] [IsModuleTopology F E]
  [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]
  [MeasurableSpace M] [BorelSpace M]

omit [NumberField L] in
open scoped PlaceCompletion in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- The distinguished test has nonzero local orbital integrals throughout an open
set of Weil points obtained from an elliptic nonvanishing point. -/
theorem exists_distinguishedLocalOrbitalNeighborhood (s : L ≃ₐ[K] L)
    (σ : E ≃ₐ[F] E) {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (heσ : ∀ z, e (localGalois K L s (.inr p) z) = σ (e z))
    (haar : Measure (GeneralLinear (r + 1) E)) [haar.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E)) (δ : GeneralLinear (r + 1) E)
    (hδ : IsSigmaElliptic σ l δ) (μC : Measure (sigmaCentralizer σ (r + 1) δ))
    [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (sigmaCentralizer σ (r + 1) δ)))
    (hν : IsCompatible _ haar μC ν) (hne : sigmaOrbitalIntegral σ (r + 1) δ ν φ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, LocalTwistedOrbitalNonvanishingAt K W p (a[s]) x (φ ∘ b) := by
  obtain ⟨U, hU, hδU, hUorb⟩ :=
    exists_isOpen_sigmaElliptic_orbital_ne_zero_of_point hσ haar φ δ hδ μC ν hν hne
  refine ⟨b ⁻¹' U, hU.preimage (b).continuous,
    ⟨(b).symm δ, show b ((b).symm δ) ∈ U from ((b).apply_symm_apply δ).symm ▸ hδU⟩, ?_⟩
  intro x hx
  have hb (y : M) : b (θ[s] y) = entrywiseAut σ (r + 1) (b y) :=
    (congrArg (generalLinearRingEquiv e he he')
      (localPointsEquiv_twist K L s (r + 1) (.inr p) y)).trans
        (generalLinearRingEquiv_entrywiseAut e he he' heσ _)
  obtain ⟨-, μx, hμx, hRx, νx, hνx, hOx⟩ := hUorb (b x) hx
  exact localTwistedOrbitalNonvanishingAt_of_equiv K W p (a[s]) b
    (entrywiseAut σ (r + 1)) hb x φ haar μx (hHaarC := hμx) (hRightC := hRx) νx hνx hOx

end Distinguished

section Split

variable (m : ℕ)

private local instance : Algebra (p.adicCompletion K) Eᵥ :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance : ValuativeRel (p.adicCompletion K) :=
  (CompletionPadic.topologicalData p).valuativeRel
private local instance : IsNonarchimedeanLocalField (p.adicCompletion K) :=
  (CompletionPadic.topologicalData p).localField

/-- Ordered split matrix coordinates on the actual Weil local points. -/
def weilSplitFinitePlaceGLCoordinates
    (c : Eᵥ ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K)) :
    M ≃ₜ* (Fin (m + 1) → Gᵥ) :=
  (localPointsHomeomorph K L (r + 1) (.inr p)).trans
    (splitFinitePlaceGLCoordinates K L (r + 1) p m c)

attribute [local irreducible] AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

omit [NumberField L] in
set_option maxHeartbeats 1200000 in
/-- In ordered split coordinates the Galois action advances each coordinate,
wrapping the last one to the first. -/
theorem weilSplitFinitePlaceGLCoordinates_twist
    (s : L ≃ₐ[K] L)
    (c : Eᵥ ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    (hc : ∀ z, c (localGalois K L s (.inr p) z) =
      splitCyclicShift (p.adicCompletion K) (m + 1) (c z)) :
    let κ := weilSplitFinitePlaceGLCoordinates K L r p m c
    (∀ (x : M) (j : Fin m), κ (θ[s] x) j.castSucc = κ x j.succ) ∧
      (∀ x : M, κ (θ[s] x) (Fin.last m) = κ x 0) := by
  let κ := weilSplitFinitePlaceGLCoordinates K L r p m c
  have hκ (x : M) (i : Fin (m + 1)) : κ (θ[s] x) i = κ x (finRotate (m + 1) i) := by
    change splitFinitePlaceGLCoordinates K L (r + 1) p m c
      (localPointsEquiv K L (r + 1) (.inr p) (θ[s] x)) i = _
    rw [localPointsEquiv_twist]
    exact splitFinitePlaceGLCoordinates_twist K L (r + 1) p m s c hc _ i
  constructor
  · intro x j
    rw [hκ]
    have hj : finRotate (m + 1) j.castSucc = j.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))
    exact congrArg (κ x) hj
  · intro x
    rw [hκ, finRotate_last]

private theorem splitUnitTensor_eq_prod {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] (haar : Measure G)
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (ψ : SchwartzBruhat G) (x : Fin (m + 1) → G) :
    let f := (↑(haar (J : Set G)).toReal⁻¹ : ℂ) •
      Hecke.TestFunction.characteristic ⟨J.isClosed, J.isOpen⟩ hJ
    splitUnitTensor haar J ψ x =
      ∏ i, (Fin.snoc (α := fun _ => SchwartzBruhat G) (fun _ : Fin m => f) ψ i) (x i) := by
  classical
  intro f
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change _ = (∏ i : Fin m,
    (↑(haar (J : Set G)).toReal⁻¹ : ℂ) * (J : Set G).indicator (fun _ => 1) (x i.castSucc)) *
      ψ (x (Fin.last m))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_pow]
  rw [splitUnitTensor]
  by_cases hx : ∀ i : Fin m, x i.castSucc ∈ (J : Set G)
  · have hm : Fin.init x ∈ Set.pi Set.univ (fun _ : Fin m => (J : Set G)) :=
      fun i _ => hx i
    rw [Set.indicator_of_mem hm]
    simp [Set.indicator_of_mem (hx _)]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hm : Fin.init x ∉ Set.pi Set.univ (fun _ : Fin m => (J : Set G)) :=
      fun hm => hi (hm i (Set.mem_univ _))
    rw [Set.indicator_of_notMem hm,
      Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]

variable [MeasurableSpace M] [BorelSpace M]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
/-- At a split place a local test with nonzero orbital integrals on an open set
is a product of tests on the actual upper completions, one of which is cuspidal. -/
theorem exists_splitWeilCuspidalTest
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u}) (s : L ≃ₐ[K] L)
    (c : Eᵥ ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    (hc : ∀ z, c (localGalois K L s (.inr p) z) =
      splitCyclicShift (p.adicCompletion K) (m + 1) (c z)) :
    letI : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
    ∃ (φ : SchwartzBruhat M) (ψ : ∀ w : FinitePlacesAbove L p,
        SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)) (U : Set M),
      IsOpen U ∧ U.Nonempty ∧
      (∀ x ∈ U, LocalTwistedOrbitalNonvanishingAt K W p (a[s]) x φ) ∧
      (∀ g : AdelicGroupPoints K W,
        (∏ w : FinitePlacesAbove L p,
          ψ w (GlobalizationTensor.finiteComponent L (r + 1) w.val (cyclicWeilAdelicMap K L (r + 1) g))) =
            φ (atPlace K W (.inr p) g)) ∧
      ∃ w : FinitePlacesAbove L p, HasVanishingConstantTerms (⇑(ψ w)) := by
  let : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
  let : MeasurableSpace Gᵥ := borel Gᵥ
  let : BorelSpace Gᵥ := ⟨rfl⟩
  let : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
  let κ := weilSplitFinitePlaceGLCoordinates K L r p m c
  obtain ⟨hshift, hwrap⟩ := weilSplitFinitePlaceGLCoordinates_twist K L r p m s c hc
  have hθ : Continuous (θ[s]) := (W).continuous_affinePointsTarget _ (a[s]).asIso.hom
  obtain ⟨f, J, U, hf, hJ, hU, hUne, hO⟩ :=
    exists_splitCuspidalEllipticTest (p.adicCompletion K) r (H := M) κ (θ[s]) hθ hshift hwrap
  let haar : Measure Gᵥ := Measure.haar
  let f₀ : SchwartzBruhat Gᵥ := (↑(haar (J : Set Gᵥ)).toReal⁻¹ : ℂ) •
    Hecke.TestFunction.characteristic ⟨J.isClosed, J.isOpen⟩ hJ
  let f₁ : Fin (m + 1) → SchwartzBruhat Gᵥ := Fin.snoc (fun _ : Fin m => f₀) f
  let φ := Hecke.TestFunction.pullback κ.toHomeomorph (SchwartzBruhat.piTensor f₁)
  obtain ⟨j, ψ, hψ, hcuspidal, -⟩ := exists_splitUpperPlaceTests K L (r + 1) p m h s c hc f₁
  refine ⟨φ, ψ, U, hU, hUne, ?_, hψ, j.symm (Fin.last m), hcuspidal _ ?_⟩
  · intro x hx
    obtain ⟨-, μx, hμx, μC, hμC, hRC, ν, hν, hne⟩ := hO haar x hx
    let : μC.IsHaarMeasure := hμC
    refine ⟨μx, hμx, μC, hRC, inferInstance, inferInstance, ν, hν, ?_⟩
    have htest : ⇑φ = splitUnitTensor haar J f ∘ κ := by
      funext y
      exact (splitUnitTensor_eq_prod m haar J hJ f (κ y)).symm
    rwa [htest]
  · change HasVanishingConstantTerms (⇑(f₁ (j (j.symm (Fin.last m)))))
    simpa only [j.apply_symm_apply, f₁, Fin.snoc_last] using hf

end Split

end Langlands.TraceFormula
