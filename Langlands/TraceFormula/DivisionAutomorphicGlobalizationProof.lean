import Langlands.TraceFormula.DivisionCoefficientProduct
import Langlands.TraceFormula.DivisionScalarCutoff
import Langlands.TraceFormula.DivisionScalarPeriodization
import Langlands.TraceFormula.CanonicalCompactL2Decomposition
import Langlands.TraceFormula.IsotypicTrace.CommonVectorSummand
import Langlands.Global.GlobalPlaceTopologyFacts
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Automorphic occurrence of prescribed local division-unit factors -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise BigOperators ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace Langlands.QuotientIntegration

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Prescribed compact-modulo-scalars coefficients give a common nonzero
vector in the canonical regular representation. Its irreducible projection
has all the prescribed local occurrences and the specified scalar character. -/
theorem divisionAutomorphicGlobalization : DivisionAutomorphicGlobalizationStatement := by
  classical
  intro K _ _ A _ _ _ _ hG hX ω hω S
  dsimp only
  intro V _ _ ρ hρ hρZ hlocal
  let G := FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
  let GA := AdelicGroupPoints K G
  let GK := RationalGroupPoints K G
  let Z := algebraUnitsScalar K A (CommAlgCat.of K (Adeles K))
  let sel := finitePlaceSelection K S
  let H := finiteFactorComplement K G sel
  let HZ := complementScalarSubgroup K A S
  let χ := complementScalarCharacter K A S ω
  choose x ℓ hℓ hx using fun v : S =>
    exists_normalized_divisionCoefficient K A S ρ v (hρ v).1 (hρ v).2.1
  obtain ⟨b, hb₁, hbZ, hbcomp, -⟩ := exists_centralEquivariantBump HZ
    (isClosed_complementScalarSubgroup K A S) (complementScalar_commute K A S)
    χ (isLocallyConstant_complementScalarCharacter K A S ω hω)
    (U := (Set.univ : Set H)) isOpen_univ (Set.mem_univ 1)
  let c := divisionCoefficientProduct K A S ρ ℓ b
  choose C hC hcs using fun y : ∀ v : S, V v =>
    divisionCoefficientProduct_compact_support K A S ρ ℓ b hbcomp
      (fun v z => hlocal v z (ℓ v) (hℓ v)) y
  let : Infinite (Langlands.Global.FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset S
  obtain ⟨a, ha₁, haZ, hacut⟩ := exists_divisionScalarCutoff K A w (hC x)
  let cut : GA → ℂ := fun g => a (atPlace K G (.inr w) g)
  let f (y : ∀ v : S, V v) (g : GA) := c y g * cut g
  have hfZ (y : ∀ v : S, V v) (g : GA) (t : Ideles K) :
      f y (g * Z t) = (ω.onIdeles t : ℂ) * f y g := by
    have hcut : cut (g * Z t) = cut g := by
      change a (atPlace K G (.inr w) (g * Z t)) = a (atPlace K G (.inr w) g)
      rw [map_mul, atFinite_algebraUnitsScalar, haZ]
    have hc : c y (g * Z t) = (ω.onIdeles t : ℂ) * c y g :=
      divisionCoefficientProduct_mul_scalar K A S ρ ℓ b ω hρZ hbZ y g t
    change c y (g * Z t) * cut (g * Z t) = (ω.onIdeles t : ℂ) * (c y g * cut g)
    rw [hcut, hc, mul_assoc]
  have hcont (y : ∀ v : S, V v) : Continuous (f y) :=
    (continuous_divisionCoefficientProduct K A S ρ ℓ b (fun v => (hρ v).2.1) y).mul
      (a.continuous.comp (atPlace K G (.inr w)).continuous)
  have hfs (y : ∀ v : S, V v) : Function.support (f y) ⊆ C y * (Z.range : Set GA) := by
    intro g hg
    apply hcs y
    intro h
    apply hg
    change c y g = 0 at h
    change c y g * cut g = 0
    rw [h, zero_mul]
  have hf₁ : f x 1 = 1 := by
    change c x 1 * a (atPlace K G (.inr w) 1) = 1
    rw [map_one, ha₁, mul_one]
    exact divisionCoefficientProduct_one K A S ρ ℓ b hb₁ x hx
  have hfcut (q : GK) (hq : f x (rational K G q) ≠ 0) :
      ∃ t : Kˣ, q = algebraUnitsScalar K A (CommAlgCat.of K K) t := by
    apply hacut q (hfs x hq)
    intro h
    apply hq
    change c x (rational K G q) * a (atPlace K G (.inr w) (rational K G q)) = 0
    rw [h, mul_zero]
  let Γ := canonicalRationalSubgroup K G
  let X := CanonicalQuotient K G
  let measureX := canonicalMeasure K G
  let : CompactSpace X := hX
  let : BorelSpace X := canonicalQuotient_borelSpace K G centralSplitTorusCharacter hG
  let : IsFiniteMeasure measureX :=
    connectedReductiveQuotientFiniteVolume K G hG _ _
      (isSplitComponent_canonicalRestrictionComponent K G)
  let : measureX.IsOpenPosMeasure := canonicalMeasure_isOpenPosMeasure K G centralSplitTorusCharacter hG
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let φ (y : ∀ v : S, V v) : C(X, ℂ) :=
    ⟨divisionQuotientPeriodization K A ω hω (f y) (hfZ y),
      continuous_divisionQuotientPeriodization K A ω hω (hfZ y) (hcont y) (hC y) (hfs y)⟩
  have hφ (y : ∀ v : S, V v) (g : GA) :
      φ y (LeftCosetSpace.mk Γ g) = divisionScalarPeriodization K A (f y) g := rfl
  have hφ₁ : φ x (LeftCosetSpace.mk Γ 1) = 1 := by
    rw [hφ, divisionScalarPeriodization_one K A ω (f x) (hfZ x) hfcut, hf₁]
  let L : C(X, ℂ) →L[ℂ] Lp ℂ 2 measureX := ContinuousMap.toLp 2 measureX ℂ
  let X₀ := L (φ x)
  have hX₀ : X₀ ≠ 0 := by
    intro h
    have hL : Function.Injective L := ContinuousMap.toLp_injective measureX
    have he : φ x = 0 := hL (h.trans (map_zero L).symm)
    rw [he, ContinuousMap.zero_apply] at hφ₁
    exact zero_ne_one hφ₁
  let π := canonicalL2BoundedRightAction hG
  let hInv := canonicalMeasure_rightInvariant K G centralSplitTorusCharacter hG
  have hLcoe (u : C(X, ℂ)) : L u =ᵐ[measureX] (u : X → ℂ) := ContinuousMap.coeFn_toLp measureX u
  have hLright (a' : GA) (u v : C(X, ℂ))
      (hv : ∀ g, u (LeftCosetSpace.mk Γ (g * a')) = v (LeftCosetSpace.mk Γ g)) :
      π a' (L u) = L v := by
    apply Lp.ext
    have h₁ := coeFn_rationalQuotientL2RightTranslate K G measureX hInv a' (L u)
    have h₂ := (hLcoe u).comp_tendsto (hInv a').quasiMeasurePreserving.tendsto_ae
    have h₃ (q : X) : u (LeftCosetSpace.rightTranslate Γ a' q) = v q := by
      obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
      exact hv g
    have h₄ : (fun q => u (LeftCosetSpace.rightTranslate Γ a' q)) =ᵐ[measureX]
        (v : X → ℂ) := Eventually.of_forall h₃
    exact h₁.trans (h₂.trans (h₄.trans (hLcoe v).symm))
  have hχ (t : Ideles K) : π (Z t) X₀ = (ω.onIdeles t : ℂ) • X₀ := by
    change π (Z t) (L (φ x)) = (ω.onIdeles t : ℂ) • L (φ x)
    rw [← map_smul]
    apply hLright
    intro g
    rw [ContinuousMap.smul_apply, hφ, hφ,
      divisionScalarPeriodization_mul_scalar K A ω (f x) (hfZ x)]
    rfl
  have hf_add (v : S) (y y' : V v) (g : GA) :
      f (Function.update x v (y + y')) g =
        f (Function.update x v y) g + f (Function.update x v y') g := by
    simp only [f, c, divisionCoefficientProduct_update, map_add, Pi.add_apply,
      mul_add, add_mul]
  have hf_smul (v : S) (a' : ℂ) (y : V v) (g : GA) :
      f (Function.update x v (a' • y)) g = a' * f (Function.update x v y) g := by
    simp only [f, c, divisionCoefficientProduct_update, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  let J (v : S) : V v →ₗ[ℂ] C(X, ℂ) :=
    { toFun := fun y => φ (Function.update x v y)
      map_add' := fun y y' => by
        apply ContinuousMap.ext
        intro q
        obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
        simp only [ContinuousMap.add_apply, hφ, divisionScalarPeriodization, hf_add]
        exact (summable_divisionScalarPeriodization K A (hC (Function.update x v y))
          (hfs (Function.update x v y)) g).tsum_add
            (summable_divisionScalarPeriodization K A (hC (Function.update x v y'))
              (hfs (Function.update x v y')) g)
      map_smul' := fun a' y => by
        apply ContinuousMap.ext
        intro q
        obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, hφ, divisionScalarPeriodization,
          hf_smul, tsum_mul_left, smul_eq_mul] }
  let J₂ (v : S) : V v →ₗ[ℂ] Lp ℂ 2 measureX := L.toLinearMap.comp (J v)
  have hJ (v : S) : X₀ ∈ LinearMap.range (J₂ v) := by
    refine ⟨x v, ?_⟩
    change L (φ (Function.update x v (x v))) = L (φ x)
    rw [Function.update_eq_self]
  let insertLocal (v : S) := ofPlace K G (.inr v.val)
  have hJπ (v : S) (k : PlaceGroupPoints K G (.inr v.val)) (y : V v) :
      J₂ v (ρ v k y) = π (insertLocal v k) (J₂ v y) := by
    change L (φ (Function.update x v (ρ v k y))) =
      π (insertLocal v k) (L (φ (Function.update x v y)))
    symm
    apply hLright
    intro g
    rw [hφ, hφ]
    apply tsum_congr
    intro q
    have he : c (Function.update x v y) ((rational K G q.out * g) * insertLocal v k) =
        c (Function.update x v (ρ v k y)) (rational K G q.out * g) :=
      divisionCoefficientProduct_mul_ofPlace K A S ρ ℓ b x v y (rational K G q.out * g) k
    have hcut : ∀ p : GA, cut (p * insertLocal v k) = cut p := by
      intro p
      change a (atPlace K G (.inr w) (p * ofPlace K G (.inr v.val) k)) =
        a (atPlace K G (.inr w) p)
      rw [map_mul, atPlace_ofPlace_of_ne K G _ _
        (fun h => hw (by
          have he : w = v.val := Sum.inr_injective h
          rw [he]
          exact v.property)), mul_one]
    rw [← mul_assoc]
    change c (Function.update x v y) ((rational K G q.out * g) * insertLocal v k) *
        cut ((rational K G q.out * g) * insertLocal v k) =
      c (Function.update x v (ρ v k y)) (rational K G q.out * g) * cut (rational K G q.out * g)
    rw [hcut, he]
  obtain ⟨W, hW, hsum, -⟩ := canonicalCompactL2Decomposition hG hX
  have hinner g (u v : Lp ℂ 2 measureX) : inner ℂ (π g u) (π g v) = inner ℂ u v :=
    (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mp
      (norm_canonicalL2RightAction hG g) u v
  obtain ⟨P, hPW, hPZ, hPJ⟩ := exists_commonVectorSummand π hinner W hW hsum Z
    (fun t => (ω.onIdeles t : ℂ)) (algebraUnitsScalar_commute K A _) insertLocal ρ X₀ hX₀ hχ J₂ hJ hJπ
  obtain ⟨hP, hclosed, hinv, hirr⟩ := hW P hPW
  exact ⟨P, hP, hclosed, hinv, hirr, hPZ, hPJ⟩

end Langlands.TraceFormula
