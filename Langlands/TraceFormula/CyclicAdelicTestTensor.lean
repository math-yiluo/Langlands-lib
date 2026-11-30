import Langlands.Global.Factors.NumberFieldEquationGrouping
import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof
import Langlands.TraceFormula.GlobalizationFiniteTest
import Langlands.TraceFormula.WeilFinitePlaceProjection

/-! # Adelic tests with prescribed lower-place factors -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NumberField CompactlySupported

namespace Langlands.TraceFormula

open Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open Global.FunctionalEquationComparison GlobalizationTensor HarmonicAnalysis

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (n : ℕ) (P : Finset (FinitePlace K)) (S : Finset (FinitePlace L))

local instance : DecidableEq (FinitePlace L) := Classical.decEq _

/-- Combine upper factors prescribed over selected lower places with a family
of factors at the other upper places. -/
def extendUpperTests
    (F : ∀ p : P, ∀ w : FinitePlacesAbove L p.val, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (w : FinitePlace L) : SchwartzBruhat (FiniteLocalGL L n w) := by
  classical
  exact if hw : w.under (𝓞 K) ∈ P then
    F ⟨w.under (𝓞 K), hw⟩ ⟨w, liesOver_under w⟩ else b w

omit [NumberField K] in
theorem extendUpperTests_of_above
    (F : ∀ p : P, ∀ w : FinitePlacesAbove L p.val, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (p : P) (w : FinitePlacesAbove L p.val) :
    extendUpperTests K L n P F b w.val = F p w := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨w, hw⟩ := w
  have hu : p = w.under (𝓞 K) :=
    (finitePlacesAbove_under p (⟨w, hw⟩ : FinitePlacesAbove L p)).symm
  subst p
  simp only [extendUpperTests, hp, dite_true]

private theorem prod_finitePlacesOver (f : FinitePlace L → ℂ) :
    ∏ w ∈ finitePlacesOver P, f w =
      ∏ p : P, ∏ w : FinitePlacesAbove L p.val, f w.val := by
  classical
  rw [Finset.prod_coe_sort P (fun p => ∏ w : FinitePlacesAbove L p, f w.val)]
  unfold finitePlacesOver
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl
    intro p _
    rw [Finset.prod_map]
    rfl
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro w hpw hqw
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hpw
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hqw
    have hab : a.val = b.val := ha.trans hb.symm
    exact hpq ((finitePlacesAbove_under p a).symm.trans
      ((congrArg (fun v : FinitePlace L => v.under (𝓞 K)) hab).trans (finitePlacesAbove_under q b)))

/-- The adelic function `g ↦ c(g_∞) b(g_f)` for an arbitrary archimedean factor `c`. -/
def archimedeanFiniteTensor (c : InfiniteAdelicGL L n → ℂ) (b : CompactFiniteGLTest L n)
    (g : AdelicGL L n) : ℂ :=
  c (AdelicGL.infinite L n g) * b.val (AdelicGL.finite L n g)

theorem adelicTestTensor_eq_archimedeanFiniteTensor (a : ArchimedeanGL.SmoothCompactKernel L n)
    (b : CompactFiniteGLTest L n) :
    adelicTestTensor L n a b =
      archimedeanFiniteTensor L n (ArchimedeanGL.kernelToContinuousMap L n a) b :=
  rfl

/-- The archimedean and finite factors outside the prescribed lower places. -/
def cyclicTestExterior (c : InfiniteAdelicGL L n → ℂ)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (g : AdelicGL L n) : ℂ :=
  c (AdelicGL.infinite L n g) *
    ((∏ w ∈ S \ finitePlacesOver P, b w (finiteComponent L n w g)) *
      awayCharacteristic L n S (awayComponent L n S g))

/-- Group the factors of the upper adelic tensor over the selected lower places. -/
theorem archimedeanFiniteTensor_extendUpperTests
    (hS : finitePlacesOver P ⊆ S) (c : InfiniteAdelicGL L n → ℂ)
    (F : ∀ p : P, ∀ w : FinitePlacesAbove L p.val, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w)) (g : AdelicGL L n) :
    archimedeanFiniteTensor L n c (finiteTest L n S (extendUpperTests K L n P F b)) g =
      (∏ p : P, ∏ w : FinitePlacesAbove L p.val, F p w (finiteComponent L n w.val g)) *
        cyclicTestExterior K L n P S c b g := by
  change c (AdelicGL.infinite L n g) *
      ((∏ w : S, extendUpperTests K L n P F b w (finiteComponent L n w g)) *
        awayCharacteristic L n S (awayComponent L n S g)) = _
  rw [Finset.prod_coe_sort S (fun w => extendUpperTests K L n P F b w (finiteComponent L n w g)),
    ← Finset.prod_sdiff hS,
    prod_finitePlacesOver]
  have houter :
      (∏ w ∈ S \ finitePlacesOver P, extendUpperTests K L n P F b w (finiteComponent L n w g)) =
        ∏ w ∈ S \ finitePlacesOver P, b w (finiteComponent L n w g) := by
    apply Finset.prod_congr rfl
    intro w hw
    have hwp : w.under (𝓞 K) ∉ P :=
      fun h => (Finset.mem_sdiff.mp hw).2 ((mem_finitePlacesOver P w).mpr h)
    simp only [extendUpperTests, hwp, dite_false]
  rw [houter]
  simp only [extendUpperTests_of_above, cyclicTestExterior]
  ring

/-- A finite exceptional set containing every place over `P`, with
compact open factors equal to one at the specified point. -/
theorem exists_positiveCyclicTestExterior (g : AdelicGL L n) :
    ∃ (S : Finset (FinitePlace L)), finitePlacesOver P ⊆ S ∧
      (∀ w ∉ S, finiteComponent L n w g ∈ FiniteAdelicGL.localIntegral L n w) ∧
      ∃ (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w)),
        (∀ w x, b w x = 0 ∨ b w x = 1) ∧
        (∀ w, b w (finiteComponent L n w g) = 1) := by
  let e := FiniteAdelicGL.eventually_localIntegral L n (AdelicGL.finite L n g)
  let T : Finset (FinitePlace L) := (Filter.eventually_cofinite.mp e).toFinset
  refine ⟨finitePlacesOver P ∪ T, Finset.subset_union_left, ?_, ?_⟩
  · intro w hw
    have ht : w ∉ T := fun h => hw (Finset.mem_union_right _ h)
    change FiniteAdelicGL.localProjection L n w (AdelicGL.finite L n g) ∈ _
    simpa only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using ht
  · let t (w : FinitePlace L) := Homeomorph.mulLeft (finiteComponent L n w g)
    let B (w : FinitePlace L) :=
      t w '' (FiniteAdelicGL.localIntegral L n w : Set (FiniteLocalGL L n w))
    have hBc (w : FinitePlace L) : IsCompact (B w) :=
      (FiniteAdelicGL.isCompact_localIntegral L n w).image (t w).continuous
    have hBcl (w : FinitePlace L) : IsClopen (B w) :=
      ⟨(t w).isClosed_image.mpr (FiniteAdelicGL.localIntegral L n w).isClosed,
        (t w).isOpen_image.mpr (FiniteAdelicGL.localIntegral L n w).isOpen⟩
    have hBmem (w : FinitePlace L) : finiteComponent L n w g ∈ B w := by
      refine ⟨1, (FiniteAdelicGL.localIntegral L n w).one_mem, ?_⟩
      exact mul_one _
    refine ⟨fun w => Hecke.TestFunction.characteristic (hBcl w) (hBc w), ?_, ?_⟩
    · intro w x
      by_cases h : x ∈ B w
      · exact Or.inr (Set.indicator_of_mem h _)
      · exact Or.inl (Set.indicator_of_notMem h _)
    · exact fun w => Set.indicator_of_mem (hBmem w) _

/-- At an adelic point where the exterior finite factors have value one,
the exterior test evaluates to its archimedean factor. -/
theorem cyclicTestExterior_eq_archimedean (c : InfiniteAdelicGL L n → ℂ)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w)) (g : AdelicGL L n)
    (hi : ∀ w ∉ S, finiteComponent L n w g ∈ FiniteAdelicGL.localIntegral L n w)
    (hb : ∀ w, b w (finiteComponent L n w g) = 1) :
    cyclicTestExterior K L n P S c b g = c (AdelicGL.infinite L n g) := by
  have haway := (FiniteAdelicGL.mem_awayIntegral L n (· ∈ S) (awayComponent L n S g)).mpr
    (fun w => hi w.val w.property)
  simp only [cyclicTestExterior, hb, Finset.prod_const_one,
    awayCharacteristic_of_mem L n S haway, mul_one]

variable [FiniteDimensional K L]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
private theorem prod_threePlaces (p₀ p₁ p₂ : FinitePlace K)
    (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    (f : FinitePlace K → ℂ) :
    ∏ p ∈ ({p₀, p₁, p₂} : Finset (FinitePlace K)), f p = f p₀ * (f p₁ * f p₂) := by
  rw [Finset.prod_insert (by simp [h₀₁, h₀₂]), Finset.prod_insert (by simp [h₁₂]),
    Finset.prod_singleton]

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L n

/-- The adelic Weil comparison with its topological group structure. -/
def cyclicWeilAdelicEquiv : AdelicGroupPoints K W ≃ₜ* AdelicGL L n :=
  (generalLinearWeilAdelicTwist K L n).1.choose

theorem cyclicWeilAdelicEquiv_coe : ⇑(cyclicWeilAdelicEquiv K L n) = Φ :=
  (generalLinearWeilAdelicTwist K L n).1.choose_spec

/-- Pull an upper-field adelic tensor back to a compactly supported test on the Weil group. -/
def cyclicAdelicTensor (a : ArchimedeanGL.SmoothCompactKernel L n)
    (b : CompactFiniteGLTest L n) : C_c(AdelicGroupPoints K W, ℂ) :=
  let f := CompactSmoothAdelicGLTest.tensor L n a b
  let e := cyclicWeilAdelicEquiv K L n
  ⟨⟨fun g => f.val (e g), (CompactSmoothAdelicGLTest.continuous L n f).comp e.continuous⟩,
    (CompactSmoothAdelicGLTest.hasCompactSupport L n f).comp_homeomorph e.toHomeomorph⟩

theorem cyclicAdelicTensor_apply (a : ArchimedeanGL.SmoothCompactKernel L n)
    (b : CompactFiniteGLTest L n) (g : AdelicGroupPoints K W) :
    cyclicAdelicTensor K L n a b g = adelicTestTensor L n a b (Φ g) :=
  congrArg (adelicTestTensor L n a b) (congrFun (cyclicWeilAdelicEquiv_coe K L n) g)

variable (p : FinitePlace K)

/-- The lower-place factor obtained by projecting to each upper place and
multiplying the supplied local test values. -/
def cyclicLowerTestFactor
    (F : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (x : PlaceGroupPoints K W (.inr p)) : ℂ :=
  ∏ w : FinitePlacesAbove L p,
    F w (finiteTensorMatrixComponent K L p w n (localPointsEquiv K L n (.inr p) x))

theorem cyclicLowerTestFactor_atPlace
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (F : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (g : AdelicGroupPoints K W) :
    cyclicLowerTestFactor K L n p F (atPlace K W (.inr p) g) =
      ∏ w : FinitePlacesAbove L p, F w (finiteComponent L n w.val (Φ g)) := by
  unfold cyclicLowerTestFactor
  exact Finset.prod_congr rfl fun w _ =>
    congrArg (fun z => F w z) (finiteComponent_cyclicWeilAdelicMap K L p w n hL g).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- An upper adelic tensor with factors prescribed over three lower places
has the lower three-place factorization. -/
theorem archimedeanFiniteTensor_eq_threePlaceTensor
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (p₀ p₁ p₂ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    (hP : P = {p₀, p₁, p₂}) (hS : finitePlacesOver P ⊆ S)
    (c : InfiniteAdelicGL L n → ℂ)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w)) :
    (fun g => archimedeanFiniteTensor L n c (finiteTest L n S
        (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g)) =
      threePlaceTensor K W p₀ p₁ p₂
        (cyclicLowerTestFactor K L n p₀ (F p₀))
        (cyclicLowerTestFactor K L n p₁ (F p₁))
        (cyclicLowerTestFactor K L n p₂ (F p₂))
        (fun g => cyclicTestExterior K L n P S c b (Φ g)) := by
  funext g
  let f (p : FinitePlace K) := ∏ w : FinitePlacesAbove L p,
    F p w (finiteComponent L n w.val (Φ g))
  rw [archimedeanFiniteTensor_extendUpperTests K L n P S hS]
  change (∏ p : P, f p.val) * _ = _
  rw [Finset.prod_coe_sort P f, hP, prod_threePlaces K p₀ p₁ p₂ h₀₁ h₀₂ h₁₂]
  simp only [threePlaceTensor, cyclicLowerTestFactor_atPlace K L n _ hL, f, mul_assoc]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1700000 in
/-- Multiplying by a local insertion at a selected lower place fixes the exterior. -/
theorem cyclicTestExterior_mul_finitePlacePointInclusion
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u}) (hS : finitePlacesOver P ⊆ S)
    (c : InfiniteAdelicGL L n → ℂ)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (p : P) (g : AdelicGroupPoints K W) (x : PlaceGroupPoints K W (.inr p.val)) :
    cyclicTestExterior K L n P S c b (Φ (g * finitePlacePointInclusion K W p.val x)) =
      cyclicTestExterior K L n P S c b (Φ g) := by
  obtain ⟨E, hE⟩ := (generalLinearWeilAdelicTwist K L n).1
  change ⇑E = Φ at hE
  let j := AdelicGroupPoints.ofPlace K W (.inr p.val) x
  have hj : finitePlacePointInclusion K W p.val x = j := by
    apply AdelicGroupPoints.ext_atPlace K W
    intro v
    by_cases hv : v = .inr p.val
    · subst v
      rw [atPlace_finitePlacePointInclusion, atPlace_ofPlace_same]
    · rw [atPlace_finitePlacePointInclusion_of_ne K W _ _ hv, atPlace_ofPlace_of_ne K W _ _ hv]
  have hinf : AdelicGL.infinite L n (Φ j) = 1 :=
    infinite_cyclicWeilAdelicMap_ofPlace K L n hL p.val x
  have hfin (w : FinitePlace L) (hw : w ∉ finitePlacesOver P) :
      finiteComponent L n w (Φ j) = 1 := by
    have hpw : w.under (𝓞 K) ≠ p.val :=
      fun h => hw ((mem_finitePlacesOver P w).mpr (h.symm ▸ p.property))
    exact finiteComponent_cyclicWeilAdelicMap_ofPlace_of_ne K L (w.under (𝓞 K))
      ⟨w, liesOver_under w⟩ n hL p.val hpw x
  have haway : awayComponent L n S (Φ j) = 1 := by
    apply RestrictedProduct.ext
    intro w
    rw [awayComponent_apply, hfin w.val (fun h => w.property (hS h))]
    rfl
  have hg : Φ (g * j) = Φ g * Φ j := by rw [← hE, map_mul]
  simp only [hj, cyclicTestExterior, hg, map_mul, hinf, haway, mul_one]
  congr 2
  apply Finset.prod_congr rfl
  intro w hw
  rw [hfin w (Finset.mem_sdiff.mp hw).2, mul_one]

end Langlands.TraceFormula
