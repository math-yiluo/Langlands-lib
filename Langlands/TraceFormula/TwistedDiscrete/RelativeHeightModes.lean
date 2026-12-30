import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSections
import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightSection
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Analysis.ConeSquareIntegrableExponents
import Langlands.Analysis.PolynomialExponentialSpace

/-! # Normalized height modes of an arbitrary standard constant term -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "Λ" => ComplexCharacterParameter F P
local notation "ρ" => halfModulusParameter F P
local notation "pair" => complexParameterPairing F P
local notation "L" => corootHeight fam J
local notation "δ" => fam.relativeSplitCoordinateDensity J
local notation "z" => fam.relativeSplitAdelicPoint J
set_option quotPrecheck false in
local notation "a" => fun c => fam.relativeParabolicSplitPoint J
  ((fam.relativeSplitCoordinatesEquiv J).symm c)

/-- The span of the profiles in relative coroot coordinates, including the
square root of the modular density. The base point ranges over all adeles. -/
def relativeHeightModes (ψ : A → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (Set.range fun g : A => fun c : X => Real.sqrt (δ c).toReal • ψ (z c * g))

theorem relativeHeightModes.mem (ψ : A → ℂ) (g : A) :
    (fun c : X => Real.sqrt (δ c).toReal • ψ (z c * g)) ∈ relativeHeightModes fam J ψ :=
  Submodule.subset_span ⟨g, rfl⟩

private theorem single_mode {lam : Λ} {ψ : A → ℂ} (h : fam.HasExponent J lam ψ) :
    ∃ n : ℕ, ∀ g : A, ∃ q ∈ polynomialFunctions X n, ∀ c : X,
      Real.sqrt (δ c).toReal • ψ (z c * g) = q c * Complex.exp (pair lam (L c)) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun g => ?_⟩
  obtain ⟨Q, hQ, he⟩ := hn g
  refine ⟨Q ∘ L, polynomialFunctions_comp_linear L hQ, fun c => ?_⟩
  have hlog : characterLog F P ((a) c) = L c := fam.characterLog_relativeParabolicSplitPoint J c
  have hact := he ((a) c) (fam.relativeParabolicSplitPoint_mem J _)
  rw [parameterPower, hlog, map_neg, LinearMap.neg_apply, Complex.exp_neg] at hact
  rw [Complex.real_smul, sqrt_relativeSplitCoordinateDensity, Function.comp_apply, ← hact,
    StandardParabolicFamily.normalizedAction, fam.map_relativeParabolicSplitPoint]
  field_simp [Complex.exp_ne_zero]

/-- Restriction to relative coroot coordinates can identify several exponents.
The same space works for all base points and their finite linear combinations. -/
theorem relativeHeightModes.le_of_decomposition {ψ : A → ℂ}
    {S : Finset Λ} {b : Λ → A → ℂ} (he : ψ = ∑ lam ∈ S, b lam)
    (hb : ∀ lam ∈ S, fam.HasUnnormalizedExponent J lam (b lam)) :
    ∃ n : ℕ, relativeHeightModes fam J ψ ≤
      polyExpSpace (fun k : S => (pair (k.val - ρ)).comp L) n := by
  have hm (k : S) : fam.HasExponent J (k.val - ρ) (b k.val) := by
    rw [fam.hasExponent_iff, sub_add_cancel]
    exact hb _ k.property
  choose d hd using fun k => single_mode fam J (hm k)
  let n := Finset.univ.sup d
  refine ⟨n, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g, rfl⟩
  choose q hq hv using fun k => hd k g
  refine ⟨fun k => ⟨q k, PolyExpLimit.pol_mono (Finset.le_sup (f := d) (Finset.mem_univ k))
    (hq k)⟩, ?_⟩
  funext c
  have hsum : ψ = ∑ k : S, b k.val := he.trans (Finset.sum_coe_sort S b).symm
  simp only [polyExpCombination_apply, hsum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => (hv k c).symm

variable {𝓓 : InductionData F G} {n : ℕ} {Y : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : Lp ℂ 2 (canonicalMeasure F G)}
  {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
set_option quotPrecheck false in
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom
local notation "ψ₀" => fam.constantTerm J (evaluate F G f.val)
local notation "W" => relativeHeightModes fam J ψ₀

/-- Only automorphy of the representative is needed. There is no restriction
on the number of omitted roots or on constant terms farther down the flag. -/
theorem RepresentsEigenrow.relative_modes (hf : RepresentsEigenrow 𝓓 Y U x s f)
    (hI : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) 𝓓.K)
    (hM : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) :
    FiniteDimensional ℂ W ∧
    ∃ (B : Set (X →ₗ[ℝ] ℂ)) (l : ℕ), B.Finite ∧ ∀ u ∈ W, IsPolyExpWithin B l u := by
  let φ := evaluate F G f.val
  have ht := (fam.isAutomorphicOn_top_iff 𝓓.rho 𝓓.hsmooth 𝓓.hcalc K∞ φ).mpr hf.1
  have hct := constantTermAutomorphy F G fam K∞ 𝓓.rho 𝓓.hsmooth 𝓓.hrho fam.top J
    (fam.le_top J) φ ht
  obtain ⟨S, b, he, hb⟩ := automorphicExponentDecomposition F G fam 𝓓.K 𝓓.hmax hI hM
    𝓓.rho 𝓓.hsmooth 𝓓.hrho J ψ₀ hct
  obtain ⟨d, hd⟩ := relativeHeightModes.le_of_decomposition fam J he (fun k hk => (hb k hk).2.1)
  let r (k : S) := (pair (k.val - ρ)).comp L
  let _ := finiteDimensional_polyExpSpace r d
  exact ⟨Submodule.finiteDimensional_of_le hd, Set.range r, Fintype.card S * (d + 1),
    Set.finite_range r, fun _ hu => isPolyExpWithin_of_mem_polyExpSpace (hd hu)⟩

theorem relativeHeightModes.integral_mem {ψ : A → ℂ}
    (hd : FiniteDimensional ℂ (relativeHeightModes fam J ψ))
    {Z : Type*} [MeasurableSpace Z] (mY : Measure Z) {u : Z → X → ℂ}
    (hu : ∀ y, u y ∈ relativeHeightModes fam J ψ) (hi : ∀ c, Integrable (fun y => u y c) mY) :
    (fun c => ∫ y, u y c ∂mY) ∈ relativeHeightModes fam J ψ :=
  Langlands.Archimedean.InductionStages.integral_mem mY _ hu hi

/-- For a single represented row, one rate works for all square-integrable
profiles in the span, including integrable averages with fixed weights. -/
theorem RepresentsEigenrow.relative_decay (hf : RepresentsEigenrow 𝓓 Y U x s f)
    (hI : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) 𝓓.K)
    (hM : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    {Ω : Set X} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {r : ℕ} (w : Fin r → X) (hw : ∀ j, IsForwardDirection Ω (w j)) :
    ∃ (l : ℕ) (rate C : ℝ), 0 < rate ∧ 0 ≤ C ∧
      ∀ u ∈ W, MemLp u 2 (volume.restrict Ω) → ∀ (b : X) (M : ℝ),
        (∀ t : Fin r → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ l) → ‖u (b + ∑ j, t j • w j)‖ ≤ M) →
        ∀ t : Fin r → ℝ, (∀ j, 0 ≤ t j) →
          ‖u (b + ∑ j, t j • w j)‖ ≤ C * M * Real.exp (-rate * ∑ j, t j) := by
  obtain ⟨-, B, l, hB, hmem⟩ := hf.relative_modes fam J hI hM
  obtain ⟨rate, C, hrate, hC, h⟩ := exists_uniform_decay_of_memLp hB ho hne w hw l
    zero_lt_one volume
  refine ⟨l, rate, C, hrate, hC, fun u hu hi b M hb => h u (hmem u hu) hi b M ?_⟩
  simpa only [mul_one] using hb

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
