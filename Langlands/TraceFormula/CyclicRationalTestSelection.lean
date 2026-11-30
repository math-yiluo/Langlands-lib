import Langlands.TraceFormula.CyclicLocalTestSelection
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.TraceFormula.GeneralLinearBaseChangeNormPairing

/-! # Rational points and split finite-place cutoffs -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj BigOperators TensorProduct

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open AdelicGroupAutomorphism GroupScheme HarmonicAnalysis JacquetLanglands
open scoped FiniteExtension

universe u

local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "M[" p "]" => PlaceGroupPoints K W (Sum.inr p)
set_option hygiene false in
local notation "θ[" p "," s "]" => (W).affinePointsTarget
  (unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s).asIso.hom (placeCompletion K (.inr p))

omit [NumberField L] in
/-- The rational norm-one point corresponding to an upper rational matrix. -/
def cyclicRationalNormOnePoint (t : GeneralLinear (r + 1) L) :
    rationalNormOneSubgroup K W :=
  let q := (rationalWeilGLEquiv K L (r + 1)).symm t
  ⟨rationalNormOne K W q, q, rfl⟩

set_option hygiene false in
local notation "loc[" p "," t "]" =>
  atPlace K W (.inr p) (cyclicRationalNormOnePoint K L r t).val.val

omit [NumberField L] in
set_option maxRecDepth 4000 in
/-- Localizing a rational norm-one point extends the coefficients of its rational matrix. -/
theorem localPointsEquiv_cyclicRationalNormOnePoint (p : FinitePlace K)
    (t : GeneralLinear (r + 1) L) :
    localPointsEquiv K L (r + 1) (.inr p) (loc[p, t]) =
      upperRationalLocalGL K L (r + 1) p t := by
  change localPointsEquiv K L (r + 1) (.inr p)
    (atPlace K W (.inr p) (rational K W ((rationalWeilGLEquiv K L (r + 1)).symm t))) = _
  rw [localPointsEquiv_atPlace_rational, MulEquiv.apply_symm_apply]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The adelic matrix of the rational norm-one point is the diagonal rational matrix. -/
theorem cyclicWeilAdelicMap_cyclicRationalNormOnePoint
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u}) (p : FinitePlace K)
    (t : GeneralLinear (r + 1) L) :
    cyclicWeilAdelicMap K L (r + 1) (cyclicRationalNormOnePoint K L r t).val.val =
      AdelicGL.rational L (r + 1) t := by
  let q := cyclicRationalNormOnePoint K L r t
  obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_weil_iff q.val).mp q.property
  change AdelicGL.rational L (r + 1) a = cyclicWeilAdelicMap K L (r + 1) q.val.val at ha
  change cyclicWeilAdelicMap K L (r + 1) q.val.val = _
  rw [← ha]
  apply congrArg (AdelicGL.rational L (r + 1))
  let w := placeAbove L p
  have hw := finiteComponent_cyclicWeilAdelicMap K L p w (r + 1) hL q.val.val
  rw [← ha, show localPointsEquiv K L (r + 1) (.inr p) (atPlace K W (.inr p) q.val.val) =
    upperRationalLocalGL K L (r + 1) p t from localPointsEquiv_cyclicRationalNormOnePoint K L r p t] at hw
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (algebraMap L (w.val.adicCompletion L)).injective
  have hentry := congrArg (fun g : FiniteLocalGL L (r + 1) w.val => g i j) hw
  change algebraMap L (w.val.adicCompletion L) (a i j) =
    finiteTensorMap p ((1 : p.adicCompletion K) ⊗ₜ[K] t i j) w at hentry
  simpa only [finiteTensorMap_one_tmul] using hentry

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- A rational norm-one point can meet three prescribed open sets in the actual
local Weil groups. -/
theorem exists_cyclicRationalNormOnePoint_mem_three_finite_places
    (p₀ p₁ p₂ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    {U₀ : Set M[p₀]} {U₁ : Set M[p₁]} {U₂ : Set M[p₂]}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (hn₀ : U₀.Nonempty) (hn₁ : U₁.Nonempty) (hn₂ : U₂.Nonempty) :
    ∃ t : GeneralLinear (r + 1) L, loc[p₀, t] ∈ U₀ ∧ loc[p₁, t] ∈ U₁ ∧ loc[p₂, t] ∈ U₂ := by
  let b (p : FinitePlace K) := localPointsHomeomorph K L (r + 1) (.inr p)
  obtain ⟨t, ht₀, ht₁, ht₂⟩ := exists_rationalGL_mem_three_finite_places K L (r + 1)
    p₀ p₁ p₂ h₀₁ h₀₂ h₁₂
    ((b p₀).isOpenMap U₀ h₀) ((b p₁).isOpenMap U₁ h₁) ((b p₂).isOpenMap U₂ h₂)
    (hn₀.image (b p₀)) (hn₁.image (b p₁)) (hn₂.image (b p₂))
  have key (p : FinitePlace K) (U : Set M[p])
      (ht : upperRationalLocalGL K L (r + 1) p t ∈ b p '' U) : loc[p, t] ∈ U := by
    obtain ⟨x, hx, hxt⟩ := ht
    have hl : b p (loc[p, t]) = upperRationalLocalGL K L (r + 1) p t :=
      localPointsEquiv_cyclicRationalNormOnePoint K L r p t
    exact (b p).injective (hl.trans hxt.symm) ▸ hx
  exact ⟨t, key p₀ U₀ ht₀, key p₁ U₁ ht₁, key p₂ U₂ ht₂⟩

section Split

variable (p : FinitePlace K) (m : ℕ)

local notation "Fᵥ" => p.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)
local notation "Gᵥ" => GeneralLinear (r + 1) Fᵥ

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData p).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ := (CompletionPadic.topologicalData p).localField

set_option hygiene false in
local notation "κ[" c "]" => weilSplitFinitePlaceGLCoordinates K L r p m c

omit [NumberField L] in
/-- At a split place the regular elliptic ordered product locus is nonempty and open. -/
theorem splitWeilEllipticProduct_isOpen_nonempty
    (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ)) :
    let U := {x : M[p] | IsRegularElliptic (List.ofFn (κ[c] x)).prod}
    IsOpen U ∧ U.Nonempty := by
  let : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K Fᵥ).injective
  obtain ⟨hopen, x, hx⟩ := splitEllipticProduct_isOpen_nonempty Fᵥ r m
  refine ⟨hopen.preimage (κ[c]).continuous, (κ[c]).symm x, ?_⟩
  change IsRegularElliptic (List.ofFn (κ[c] ((κ[c]).symm x))).prod
  rwa [ContinuousMulEquiv.apply_symm_apply]

attribute [local irreducible] AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

omit [NumberField L] in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- A rational point is σ-elliptic if one split local twisted conjugate has
regular elliptic ordered product. -/
theorem isSigmaElliptic_of_splitWeil_twistedConj
    (s : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L s (.inr p) z) = splitCyclicShift Fᵥ (m + 1) (c z))
    (hs : IsCyclicAlgebra s (m + 1)) (t : GeneralLinear (r + 1) L) (y : M[p])
    (h : IsRegularElliptic (List.ofFn (κ[c] (y⁻¹ * loc[p, t] * θ[p, s] y))).prod) :
    IsSigmaElliptic s (m + 1) t := by
  obtain ⟨hshift, hwrap⟩ := weilSplitFinitePlaceGLCoordinates_twist K L r p m s c hc
  have hprod := orderedProduct_twistedConj (κ[c]) (θ[p, s]) (MonoidHom.id Gᵥ)
    hshift hwrap (loc[p, t]) y
  change IsRegularElliptic (List.ofFn (κ[c] (twistedConj (θ[p, s]) y (loc[p, t])))).prod at h
  rw [hprod] at h
  let g := (List.ofFn (κ[c] (loc[p, t]))).prod
  let b := κ[c] y 0
  have hcpoly : (b⁻¹ * g * b).val.charpoly = g.val.charpoly := by
    simpa only [Units.val_mul, Matrix.coe_units_inv] using Matrix.charpoly_units_conj' b g.val
  change IsRegularElliptic (b⁻¹ * g * b) at h
  unfold IsRegularElliptic IsRegularSemisimple at h
  rw [hcpoly] at h
  have hell : IsRegularElliptic (List.ofFn (κ[c] (loc[p, t]))).prod := h
  apply isSigmaElliptic_of_splitLocalization K L (r + 1) p m s c hc hs t
  change IsRegularElliptic (List.ofFn (splitFinitePlaceGLCoordinates K L (r + 1) p m c
    (localPointsEquiv K L (r + 1) (.inr p) (loc[p, t])))).prod at hell
  rwa [localPointsEquiv_cyclicRationalNormOnePoint] at hell

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
/-- Compact open split coordinate boxes give upper-place test factors cutting
out one rational twisted class within a finite list. -/
theorem exists_splitWeilOrbitTest
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (s : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L s (.inr p) z) = splitCyclicShift Fᵥ (m + 1) (c z))
    (hs : IsCyclicAlgebra s (m + 1)) (R : Finset (GeneralLinear (r + 1) L))
    {t : GeneralLinear (r + 1) L} (ht : IsSigmaRegular s (m + 1) t)
    {A : Set (Fin (m + 1) → Gᵥ)} (hA : IsOpen A) (htA : κ[c] (loc[p, t]) ∈ A) :
    letI : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
    ∃ (φ : SchwartzBruhat M[p])
      (ψ : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)),
      φ (loc[p, t]) = 1 ∧
      (∀ x, φ x = 0 ∨ φ x = 1) ∧
      (∀ w x, ψ w x = 0 ∨ ψ w x = 1) ∧
      (∀ x, φ x ≠ 0 → κ[c] x ∈ A) ∧
      (∀ g : AdelicGroupPoints K W,
        (∏ w : FinitePlacesAbove L p, ψ w (GlobalizationTensor.finiteComponent L (r + 1) w.val
          (cyclicWeilAdelicMap K L (r + 1) g))) = φ (atPlace K W (.inr p) g)) ∧
      ∀ q ∈ R, (∃ y : M[p], φ (y⁻¹ * loc[p, q] * θ[p, s] y) ≠ 0) →
        ∃ z : GeneralLinear (r + 1) L, z⁻¹ * q * entrywiseAut s (r + 1) z = t := by
  classical
  let : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
  have htA' : splitFinitePlaceGLCoordinates K L (r + 1) p m c
      (upperRationalLocalGL K L (r + 1) p t) ∈ A := by
    change splitFinitePlaceGLCoordinates K L (r + 1) p m c
      (localPointsEquiv K L (r + 1) (.inr p) (loc[p, t])) ∈ A at htA
    rwa [localPointsEquiv_cyclicRationalNormOnePoint] at htA
  obtain ⟨B, hB, hBA, hIso⟩ := exists_splitLocalizationOrbitCutoff K L (r + 1) p m s c hc hs
    R ht hA htA'
  let f (j : Fin (m + 1)) : SchwartzBruhat Gᵥ :=
    Hecke.TestFunction.characteristic (hB j).2.1 (hB j).1
  let φ := Hecke.TestFunction.pullback (κ[c]).toHomeomorph (SchwartzBruhat.piTensor f)
  have hφ (x : M[p]) : φ x = (Set.pi Set.univ B).indicator (fun _ => 1) (κ[c] x) := by
    rw [Hecke.TestFunction.pullback_apply, SchwartzBruhat.piTensor_apply]
    by_cases hx : ∀ j, κ[c] x j ∈ B j
    · have hm : κ[c] x ∈ Set.pi Set.univ B := fun j _ => hx j
      rw [Set.indicator_of_mem hm]
      refine Finset.prod_eq_one fun j _ => ?_
      exact Set.indicator_of_mem (hx j) _
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      have hm : κ[c] x ∉ Set.pi Set.univ B := fun h => hj (h j (Set.mem_univ _))
      rw [Set.indicator_of_notMem hm]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact Set.indicator_of_notMem hj _
  have htB : κ[c] (loc[p, t]) ∈ Set.pi Set.univ B := by
    change splitFinitePlaceGLCoordinates K L (r + 1) p m c
      (localPointsEquiv K L (r + 1) (.inr p) (loc[p, t])) ∈ _
    rw [localPointsEquiv_cyclicRationalNormOnePoint]
    exact fun j _ => (hB j).2.2
  have hmem (x : M[p]) (hx : φ x ≠ 0) : κ[c] x ∈ Set.pi Set.univ B := by
    by_contra h
    exact hx ((hφ x).trans (Set.indicator_of_notMem h _))
  obtain ⟨a, ψ, hψ, -, hval⟩ := exists_splitUpperPlaceTests K L (r + 1) p m hL s c hc f
  refine ⟨φ, ψ, (hφ _).trans (Set.indicator_of_mem htB _), ?_, ?_,
    fun x hx => hBA (hmem x hx), hψ, ?_⟩
  · intro x
    by_cases hx : κ[c] x ∈ Set.pi Set.univ B
    · exact Or.inr ((hφ x).trans (Set.indicator_of_mem hx _))
    · exact Or.inl ((hφ x).trans (Set.indicator_of_notMem hx _))
  · intro w x
    obtain ⟨y, hy⟩ := hval w x
    rw [hy]
    by_cases hy' : y ∈ B (a w)
    · exact Or.inr (Set.indicator_of_mem hy' _)
    · exact Or.inl (Set.indicator_of_notMem hy' _)
  · rintro q hq ⟨y, hy⟩
    have hy' := hmem _ hy
    apply hIso q hq
    let b := localPointsEquiv K L (r + 1) (.inr p)
    refine ⟨b y, ?_⟩
    change splitFinitePlaceGLCoordinates K L (r + 1) p m c
      (b (y⁻¹ * loc[p, q] * θ[p, s] y)) ∈ _ at hy'
    have he : b (y⁻¹ * loc[p, q] * θ[p, s] y) =
        (b y)⁻¹ * upperRationalLocalGL K L (r + 1) p q *
          entrywiseAut (localGalois K L s (.inr p)) (r + 1) (b y) := by
      simp only [map_mul, map_inv]
      rw [show b (θ[p, s] y) = _ from localPointsEquiv_twist K L s (r + 1) (.inr p) y,
        show b (loc[p, q]) = _ from localPointsEquiv_cyclicRationalNormOnePoint K L r p q]
    rwa [he] at hy'

end Split

end Langlands.TraceFormula
