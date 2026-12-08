import Langlands.TraceFormula.CyclicInductionAveragedOrbitalNonvanishing
import Langlands.TraceFormula.CyclicInductionAdelicOrbitAgreement
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest
import Langlands.TraceFormula.AdelicRegularConjugacy
import Langlands.TraceFormula.AdelicFactorizationTopology

/-! # A positive comparison test for a factored induction orbital integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism

universe u

section RestrictedProduct

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {U : ∀ v, Subgroup (PlaceGroupPoints F G v)} {S : Finset (Place F)}

/-- The product of the retained local factors times the indicator of the
integral subgroup in the complement. -/
def adelicRestrictedProductFunction (S : Finset (Place F))
    (U : ∀ v, Subgroup (PlaceGroupPoints F G v)) (loc : ∀ v, PlaceGroupPoints F G v → ℂ) :
    AdelicGroupPoints F G → ℂ :=
  {y : AdelicGroupPoints F G | ∀ v ∉ S, atPlace F G v y ∈ U v}.indicator
    (fun y => ∏ v ∈ S, loc v (atPlace F G v y))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem isAdelicFactorization_adelicRestrictedProductFunction (loc : ∀ v, PlaceGroupPoints F G v → ℂ) :
    IsAdelicFactorization F S loc U (adelicRestrictedProductFunction S U loc) := fun _ => rfl

/-- Compactly supported local functions give a compactly supported
continuous restricted product for an integral Haar factorization. -/
def adelicRestrictedProductTest (N : AdelicHaarFactors F G U S)
    (loc : ∀ v, PlaceGroupPoints F G v → ℂ) (hc : ∀ v ∈ S, Continuous (loc v))
    (hs : ∀ v ∈ S, HasCompactSupport (loc v)) : C_c(AdelicGroupPoints F G, ℂ) :=
  ⟨⟨adelicRestrictedProductFunction S U loc,
    continuous_of_isAdelicFactorization F S U (N.away_unit_open S) loc hc _
      (isAdelicFactorization_adelicRestrictedProductFunction loc)⟩,
    hasCompactSupport_of_isAdelicFactorization F S U N.uniformlyIntegral N.unit_compact loc hs _
      (isAdelicFactorization_adelicRestrictedProductFunction loc)⟩

end RestrictedProduct

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m : ℕ} {S : Finset (Place K)}

set_option hygiene false in local notation "GLₘ" =>
  GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in local notation "Wₘ" =>
  weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in local notation "A" => AdelicGroupPoints L GLₘ
set_option hygiene false in local notation "AW" => AdelicGroupPoints K Wₘ
set_option hygiene false in local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in local notation "R" => rationalNormOneSubgroup L GLₘ
set_option hygiene false in local notation "P" => weilAdelicComparison K L m
set_option hygiene false in local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m
set_option hygiene false in local notation "U" => localIntegralFamily K L m
local notation "C[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable (N : AdelicHaarFactors K Wₘ U S)
  (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ GLₘ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)
  (hc : IsCentral i)

set_option hygiene false in local notation "α" => normalizedPositiveHaarMeasure L GLₘ T i hi I e hc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- The averaged geometric term at an elliptic rational point is nonzero
when the infinite product is nonnegative and positive there and all
finite factors have nonzero local orbital integrals. -/
def CyclicInductionFactoredOrbitalNonvanishingStatement : Prop :=
  ∀ [(Measure.haar : Measure H).IsMulRightInvariant]
    (w : FinitePlace L) (r : R),
    let rW := (P).symm r.val.val
    let proj (v : Place K) := atPlace K Wₘ v rW
    IsRegularElliptic (FiniteAdelicGL.localProjection L m w
      (AdelicGL.finite L m (E r.val.val))) →
    IsClosed (Set.range fun x : H => twistedConj (MonoidHom.id H) x r.val) →
    (∀ v, ∀ x y : C[proj v], x * y = y * x) →
    (∀ w : InfinitePlace K, (Sum.inl w : Place K) ∈ S) →
    (∀ v ∉ S, proj v ∈ U v ∧ IsTwistedCosetCondition (MonoidHom.id _) (proj v) (U v : Set _)) →
  ∀ (f : C_c(A, ℂ)) (loc : ∀ v, PlaceGroupPoints K Wₘ v → ℂ),
    IsAdelicFactorization K S loc U (f ∘ P) →
    (∀ v ∈ S, Continuous (loc v)) → (∀ v ∈ S, HasCompactSupport (loc v)) →
    let arch (x : AW) := ∏ w : InfinitePlace K, loc (.inl w) (atPlace K Wₘ (.inl w) x)
    (∀ x, 0 ≤ (arch x).re) → 0 < (arch rW).re →
    (∀ (p : FinitePlace K), (Sum.inr p : Place K) ∈ S →
      ∀ (μT : Measure (C[proj (.inr p)])) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (νp : Measure (LeftQuotient (C[proj (.inr p)]))),
      IsCompatible (C[proj (.inr p)]) (N.localMeasure (.inr p)) μT νp →
        orbitalIntegral (proj (.inr p)) νp (loc (.inr p)) ≠ 0) →
    ∀ D : TwistedGeometricMeasures R (MonoidHom.id H) r.val Measure.haar,
      D.term (fun x => ∫ a, f (positivePointMap L GLₘ T i a * x.val) ∂α) ≠ 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Keep the infinite factors and use translates of compact open unit
subgroups at the retained finite places to obtain a positive baseline. -/
theorem cyclicInductionFactoredOrbitalNonvanishing :
    CyclicInductionFactoredOrbitalNonvanishingStatement N T i hi I e hc := by
  intro _ w r rW proj hEll hClosed hComm hS hTail f loc hf hloc hSupp arch hNonneg hPos hLocal D
  classical
  let gloc : ∀ v, PlaceGroupPoints K Wₘ v → ℂ
    | .inl a => loc (.inl a)
    | .inr p => fun z => (U (.inr p) : Set (PlaceGroupPoints K Wₘ (.inr p))).indicator 1
      ((proj (.inr p))⁻¹ * z)
  have hgb (p : FinitePlace K) : IsClopen (U (.inr p) : Set (PlaceGroupPoints K Wₘ (.inr p))) :=
    ⟨Subgroup.isClosed_of_isOpen _ (N.unit_open (.inr p)), N.unit_open (.inr p)⟩
  have hgc (v : Place K) (hv : v ∈ S) : Continuous (gloc v) := by
    cases v with
    | inl a => exact hloc _ hv
    | inr p =>
      exact (continuous_indicator (by rw [(hgb p).frontier_eq]; simp) continuousOn_const).comp
        (continuous_const.mul continuous_id)
  have hgs (v : Place K) (hv : v ∈ S) : HasCompactSupport (gloc v) := by
    cases v with
    | inl a => exact hSupp _ hv
    | inr p =>
      have hb : HasCompactSupport ((U (.inr p) : Set (PlaceGroupPoints K Wₘ (.inr p))).indicator
          (1 : PlaceGroupPoints K Wₘ (.inr p) → ℂ)) :=
        HasCompactSupport.intro (isCompact_localIntegralSubgroup K L m p)
          (fun _ hz => Set.indicator_of_notMem hz _)
      exact hb.comp_homeomorph (Homeomorph.mulLeft ((proj (.inr p))⁻¹))
  let gW := adelicRestrictedProductTest N gloc hgc hgs
  let g : C_c(A, ℂ) := ⟨⟨gW ∘ (P).symm, gW.continuous.comp (P).symm.continuous⟩,
    gW.hasCompactSupport.comp_homeomorph (P).symm.toHomeomorph⟩
  have hg : IsAdelicFactorization K S gloc U (g ∘ P) := by
    intro x
    change gW ((P).symm (P x)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  let V : Finset (Place K) := Finset.univ.image Sum.inl
  have hV : V ⊆ S := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact hS a
  have hArch (x : AW) : ∏ v ∈ V, gloc v (atPlace K Wₘ v x) = arch x := by
    rw [Finset.prod_image (fun _ _ _ _ hh => Sum.inl.inj hh)]
  have hOne (p : FinitePlace K) : gloc (.inr p) (proj (.inr p)) = 1 := by
    change (U (.inr p) : Set (PlaceGroupPoints K Wₘ (.inr p))).indicator 1
      ((proj (.inr p))⁻¹ * proj (.inr p)) = 1
    rw [inv_mul_cancel, Set.indicator_of_mem ((U (.inr p)).one_mem)]
    rfl
  let tail : Set AW := {x | ∀ v ∉ S, atPlace K Wₘ v x ∈ U v}
  have hg' (x : AW) : g (P x) = tail.indicator (fun z => ∏ v ∈ S, gloc v (atPlace K Wₘ v z)) x :=
    hg x
  have hvalue (x : AW) (hx : x ∈ tail)
      (hb : ∀ p : FinitePlace K, (Sum.inr p : Place K) ∈ S → gloc (.inr p) (atPlace K Wₘ (.inr p) x) = 1) :
      g (P x) = arch x := by
    rw [hg', Set.indicator_of_mem hx, ← hArch x]
    symm
    apply Finset.prod_subset hV
    rintro (a | p) hv hv'
    · exact (hv' (Finset.mem_image_of_mem _ (Finset.mem_univ a))).elim
    · exact hb p hv
  have hgnn (y : A) : 0 ≤ (g y).re := by
    let x := (P).symm y
    have hy : P x = y := (P).apply_symm_apply y
    rw [← hy]
    by_cases hmem : x ∈ tail
    · by_cases hb : ∀ p : FinitePlace K, (Sum.inr p : Place K) ∈ S →
          gloc (.inr p) (atPlace K Wₘ (.inr p) x) = 1
      · rw [hvalue x hmem hb]
        exact hNonneg x
      · push Not at hb
        obtain ⟨p, hp, hn⟩ := hb
        have hz : gloc (.inr p) (atPlace K Wₘ (.inr p) x) = 0 := by
          let a := (proj (.inr p))⁻¹ * atPlace K Wₘ (.inr p) x
          have ha : a ∉ U (.inr p) := fun h => hn (Set.indicator_of_mem h _)
          exact Set.indicator_of_notMem ha _
        rw [hg', Set.indicator_of_mem hmem, Finset.prod_eq_zero hp hz, Complex.zero_re]
    · rw [hg', Set.indicator_of_notMem hmem, Complex.zero_re]
  have hgpos : 0 < (g r.val.val).re := by
    rw [← (P).apply_symm_apply r.val.val, hvalue rW (fun v hv => (hTail v hv).1) (fun p _ => hOne p)]
    exact hPos
  let _ := D.rightInvariant
  let _ := D.finiteOnCompacts
  let _ := D.openPos
  obtain ⟨hFin, hInt⟩ := generalLinearEllipticCentralizer L m w r hEll
    D.centralizer D.orbital D.rational D.orbital_compatible D.rational_compatible
  have hgOrb := normOnePositiveAverage_orbitalIntegral_ne_zero L GLₘ T i hi I e hc
    g hgnn r.val hgpos D.centralizer D.orbital D.orbital_compatible hInt
  have hfOrb := cyclicInductionAveragedOrbitalNonvanishing N T i hi I e hc r.val
    hClosed hComm hS hTail
      (fun a p => atPlace_weilComparison_symm_positivePointMap T i ⟨I, inferInstance, ⟨e⟩⟩ p a)
    f g loc gloc hf hg (fun _ => rfl) hLocal D.centralizer D.orbital D.orbital_compatible hgOrb
  have hRat : D.rational Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr D.rational_compatible.nonzero
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hRat, hFin⟩)) hfOrb

end Langlands.TraceFormula
