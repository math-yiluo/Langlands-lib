import Langlands.TraceFormula.CyclicRationalTestSelection
import Langlands.TraceFormula.GeneralLinearRationalEllipticTwistedTraceFormulaProof

/-! # Isolation of a rational twisted class at a split place -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open AdelicGroupAutomorphism GroupScheme HarmonicAnalysis JacquetLanglands

universe u

section Localize

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K)))

/-- Localization carries a norm-one twisted conjugate to the local twisted conjugate. -/
theorem atPlace_normOne_twistedConj (p : Place K) (a : Aut G) (q y : normOneSubgroup K G) :
    atPlace K G p (twistedConj (normOneAut K a) y q : normOneSubgroup K G).val =
      twistedConj (G.affinePointsTarget a.asIso.hom (placeCompletion K p))
        (atPlace K G p y.val) (atPlace K G p q.val) := by
  change atPlace K G p (y.val⁻¹ * q.val * (normOneAut K a y).val) = _
  rw [map_mul, map_mul, map_inv, normOneAut_val, atPlace_map]
  rfl

end Localize

local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "H" => normOneSubgroup K W
set_option hygiene false in
local notation "R" => rationalNormOneSubgroup K W
set_option hygiene false in
local notation "Q" => cyclicRationalNormOnePoint K L r

omit [NumberField L] in
/-- Every principal norm-one point comes from its upper rational matrix. -/
theorem cyclicRationalNormOnePoint_surjective : Function.Surjective (Q) := by
  rintro ⟨x, q, hq⟩
  refine ⟨rationalWeilGLEquiv K L (r + 1) q, Subtype.ext ?_⟩
  change rationalNormOne K W ((rationalWeilGLEquiv K L (r + 1)).symm
    (rationalWeilGLEquiv K L (r + 1) q)) = x
  rwa [MulEquiv.symm_apply_apply]

variable (p : FinitePlace K) (m : ℕ)

local notation "Fᵥ" => p.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)
local notation "Gᵥ" => GeneralLinear (r + 1) Fᵥ
set_option hygiene false in
local notation "M" => PlaceGroupPoints K W (Sum.inr p)

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr p)

set_option hygiene false in
local notation "τ[" s "]" => unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s
set_option hygiene false in
local notation "θ[" s "]" => normOneAut K (τ[s])
set_option hygiene false in
local notation "loc" => atPlace K W (.inr p)
set_option hygiene false in
local notation "κ[" c "]" => weilSplitFinitePlaceGLCoordinates K L r p m c

attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.normOneAut AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
/-- The split local cutoff can isolate one rational twisted class among the
classes meeting a compact norm-one set with regular elliptic split products. -/
theorem exists_isolatingSplitWeilOrbitTest
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (s : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Fᵥ] (Fin (m + 1) → Fᵥ))
    (hc : ∀ z, c (localGalois K L s (.inr p) z) = splitCyclicShift Fᵥ (m + 1) (c z))
    (hs : IsCyclicAlgebra s (m + 1)) (Ω : Set H) (hΩ : IsCompact Ω)
    (hΩell : ∀ z ∈ Ω, IsRegularElliptic (List.ofFn (κ[c] (loc z.val))).prod)
    {t : GeneralLinear (r + 1) L} (ht : IsSigmaRegular s (m + 1) t)
    {A : Set (Fin (m + 1) → Gᵥ)} (hA : IsOpen A) (htA : κ[c] (loc (Q t).val.val) ∈ A) :
    letI : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
    ∃ (φ : SchwartzBruhat M)
      (ψ : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L (r + 1) w.val)),
      φ (loc (Q t).val.val) = 1 ∧
      (∀ x, φ x = 0 ∨ φ x = 1) ∧
      (∀ w x, ψ w x = 0 ∨ ψ w x = 1) ∧
      (∀ x, φ x ≠ 0 → κ[c] x ∈ A) ∧
      (∀ g : AdelicGroupPoints K W,
        (∏ w : FinitePlacesAbove L p, ψ w (GlobalizationTensor.finiteComponent L (r + 1) w.val
          (cyclicWeilAdelicMap K L (r + 1) g))) = φ (loc g)) ∧
      ∀ q : R, (∃ y : H, twistedConj (θ[s]) y q.val ∈ Ω ∧
          φ (loc (twistedConj (θ[s]) y q.val).val) ≠ 0) →
        (∃ a : GeneralLinear (r + 1) L,
          cyclicWeilAdelicMap K L (r + 1) q.val.val = AdelicGL.rational L (r + 1) a ∧
          IsSigmaElliptic s (m + 1) a) ∧ IsTwistedConjugate R (θ[s]) q.val (Q t).val := by
  classical
  let : Fintype (FinitePlacesAbove L p) := Fintype.ofFinite _
  let S : Set R := {q | ∃ y : H, twistedConj (θ[s]) y q.val ∈ Ω}
  have hS (q : R) (hq : q ∈ S) : ∃ a : GeneralLinear (r + 1) L,
      cyclicWeilAdelicMap K L (r + 1) q.val.val = AdelicGL.rational L (r + 1) a ∧
      IsSigmaElliptic s (m + 1) a := by
    obtain ⟨a, rfl⟩ := cyclicRationalNormOnePoint_surjective K L r q
    obtain ⟨y, hy⟩ := hq
    refine ⟨a, cyclicWeilAdelicMap_cyclicRationalNormOnePoint K L r hL p a, ?_⟩
    have he := hΩell _ hy
    rw [atPlace_normOne_twistedConj] at he
    exact isSigmaElliptic_of_splitWeil_twistedConj K L r p m s c hc hs a (loc y.val) he
  obtain ⟨k, f, -, -, hcover⟩ :=
    exists_twistedClass_representatives_of_sigmaElliptic hs Ω hΩ S (fun _ h => h) hS
  choose d hd using fun j => cyclicRationalNormOnePoint_surjective K L r (f j)
  let D : Finset (GeneralLinear (r + 1) L) := Finset.univ.image d
  obtain ⟨φ, ψ, htφ, hbin, hψbin, hφA, hψ, hiso⟩ :=
    exists_splitWeilOrbitTest K L r p m hL s c hc hs D ht hA htA
  refine ⟨φ, ψ, htφ, hbin, hψbin, hφA, hψ, ?_⟩
  rintro q ⟨y, hy, hφ⟩
  have hq : q ∈ S := ⟨y, hy⟩
  refine ⟨hS q hq, ?_⟩
  obtain ⟨j, x, hx, hxq⟩ := hcover q hq
  have he : twistedConj (θ[s]) y q.val = twistedConj (θ[s]) (x * y) (f j).val := by
    rw [← twistedConj_mul, show twistedConj (θ[s]) x (f j).val = q.val from hxq]
  rw [he, ← hd j, atPlace_normOne_twistedConj] at hφ
  obtain ⟨z, hz⟩ := hiso (d j) (Finset.mem_image_of_mem d (Finset.mem_univ j))
    ⟨loc (x * y).val, hφ⟩
  obtain ⟨w, hw, hwt⟩ := isTwistedConjugate_of_rational_coordinates (σ := s)
    (f j) (Q t) (d j) t z
    (by rw [← hd j]; exact cyclicWeilAdelicMap_cyclicRationalNormOnePoint K L r hL p _)
    (cyclicWeilAdelicMap_cyclicRationalNormOnePoint K L r hL p t) hz
  refine ⟨x⁻¹ * w, (R).mul_mem ((R).inv_mem hx) hw, ?_⟩
  change twistedConj (θ[s]) (x⁻¹ * w) q.val = (Q t).val
  rw [← show twistedConj (θ[s]) x (f j).val = q.val from hxq, twistedConj_mul, mul_inv_cancel_left]
  exact hwt

end Langlands.TraceFormula
