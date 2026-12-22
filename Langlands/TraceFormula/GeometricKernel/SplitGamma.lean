import Langlands.TraceFormula.GeometricKernel.WeightedProfile
import Langlands.Global.AdelicParabolicChartTorus

/-! # The translated Gamma factor in relative split coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
local notation "R" => roots b.perm
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "W" => fun J => LeviCoordinates.weightedProfile fam₀ (j₀ J) (K := D.K)
local notation "M₁" => fun J => normOneSubgroup F (StandardParabolicFamily.M fam₀ (j₀ J))
local notation "mG" => fun J => AdelicGroupPoints.map F (StandardParabolicFamily.M fam₀ (j₀ J)) G
  (StandardParabolicFamily.l fam₀ (j₀ J) ≫ StandardParabolicFamily.p fam₀ (j₀ J))
local notation "X" => fun J => (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ)
/-- Reconstruct the split height on the minimal space of the truncation datum. -/
def splitHeight (J : Index b.perm) : X J →ₗ[ℝ] V D.torus :=
  (fam₀).relativeSplitVector (j₀ J)

local notation "v₀" => splitHeight D b
local notation "a₀" => fun J => StandardParabolicFamily.relativeSplitAdelicPoint fam₀ (j₀ J)
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Γ₀" => gamma D.reductive D.maximal D.generic D.reflections b
local notation "g₀" => shiftGamma D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

set_option maxHeartbeats 800000 in
/-- The projected height ignores left translation by the norm-one Levi. -/
theorem project_height_levi_mul (J : Index b.perm) (m : M₁ J) (x : A) :
    L₀ J (ht (mG J m.val * x)) = L₀ J (ht x) := by
  have hS := roots_subset b.perm J
  have hker := (parabolicSpacesComparison F G D.reductive D.torus D.i D.maximal D.ν D.generic
    D.reflections (R J) hS).2.2.2.1
  rw [← sub_eq_zero, ← map_sub]
  refine LinearMap.mem_ker.mp (project_zero D.reductive D.maximal D.generic D.reflections b J
    (Submodule.mem_sup_left ?_))
  change _ ∈ Submodule.span ℝ (D.reflections.realCorootsOf (R J))
  rw [← hker, LinearMap.mem_ker, map_sub,
    Idempotence.toCharacterDual_height D.reductive D.maximal D.generic D.iwasawa D.restriction hS,
    Idempotence.toCharacterDual_height D.reductive D.maximal D.generic D.iwasawa D.restriction hS,
    sub_eq_zero]
  let : IsClosedImmersion ((fam₀).p (j₀ J)).hom.hom.left := (fam₀).isClosedImmersion_p (j₀ J)
  let : IsAffine ((fam₀).P (j₀ J)).X.left :=
    inferInstanceAs (IsAffine (Standard.parabolicScheme D.i D.ν (R J)).X.left)
  have hK := (fam₀).isIwasawaCompact_index (K := D.K) D.iwasawa (j₀ J)
  rw [map_comp_apply_of_hom]
  refine (hK.height_map_mul (AdelicGroupPoints.map F _ _ ((fam₀).l (j₀ J)) m.val) x).trans ?_
  rw [characterLog_map,
    (characterLog_eq_zero_iff F _ m.val).mpr m.property, map_zero, zero_add]
  rfl

set_option maxHeartbeats 800000 in
theorem project_height_split_mul (J : Index b.perm) (u : X J) (m : M₁ J) (x : A) :
    L₀ J (ht (a₀ J u * (mG J m.val * x))) = L₀ J (v₀ J u + ht x) := by
  let a := ((fam₀).relativeSplitCoordinatesEquiv (j₀ J)).symm u
  have hadd : ht (a₀ J u * (mG J m.val * x)) = ht (a₀ J u) + ht (mG J m.val * x) :=
    (fam₀).minimalHeight_relativeSplit_mul (j₀ J) (K := D.K) D.iwasawa a _
  have ha : ht (a₀ J u) = v₀ J u := by
    have h := (fam₀).minimalHeight_relativeSplitPoint (j₀ J) (K := D.K) D.iwasawa a
    unfold a at h
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  rw [hadd, ha, map_add, map_add, project_height_levi_mul]

omit [LocallyOfFiniteType G.X.hom] in
private theorem height_compact_zero (k : D.K) : ht k.val = 0 := by
  have hk : D.iwasawa.height k.val = 0 := by
    rw [D.iwasawa.height_eq (q := 1) k.property (by rw [map_one, one_mul]), characterLog_one]
  simp only [height, hk, toA0, map_zero, LinearMap.zero_comp]

/-- The shift is evaluated at the compact coordinate followed by the translation. -/
def splitGamma (J : Index b.perm) (t : V D.torus) (z : A) (u : X J) (k : D.K) : ℤ :=
  Γ₀ (v₀ J u - t) (-(ht (k.val * z))) J Set.univ

set_option maxHeartbeats 800000 in
theorem shiftGamma_split (J : Index b.perm) (t : V D.torus) (z : A) (u : X J)
    (m : M₁ J) (k : D.K) :
    g₀ J t (a₀ J u * (mG J m.val * k.val)) z = D.splitGamma b J t z u k := by
  have hx := D.project_height_split_mul b J u m k.val
  rw [D.height_compact_zero, add_zero] at hx
  apply gamma_congr
  · rw [map_sub, map_sub, hx]
  · simp only [map_sub, mul_assoc, hx, D.project_height_split_mul b J u m (k.val * z),
      map_add, map_neg]
    abel

/-- Separation of the weighted profile into a kernel factor and the translated cutoff. -/
theorem weightedProfile_eq_mul_splitGamma (J : Index b.perm) (t : V D.torus) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (z : A) (u : X J) (m : M₁ J) (k : D.K) :
    W J (f₀ J t ω f s z) (u,m,k) =
      W J (D₀ J t ω f s) (u,m,k) * (D.splitGamma b J t z u k : ℂ) := by
  unfold LeviCoordinates.weightedProfile LeviCoordinates.splitProfile relativeIntegrand
  rw [smul_mul_assoc, ← D.shiftGamma_split b J t z u m k]
  rfl

/-- On the support the projected distance from the truncation parameter
is bounded uniformly for compact sets of translations. -/
theorem splitGamma_projected_bound (J : Index b.perm) {U : Set A} (hU : IsCompact U)
    (o : ↥(Jᶜ : Set (Orbit b.perm))) :
    ∃ M : ℝ, ∀ (t : V D.torus) (z : A), z ∈ U → ∀ (u : X J) (k : D.K),
      D.splitGamma b J t z u k ≠ 0 → |L₀ J (v₀ J u - t) o| ≤ M := by
  obtain ⟨C,hC,hd⟩ := bounded_displacementSize D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction J hU
  obtain ⟨M,hM⟩ := gamma_projected_bound D.reductive D.maximal D.generic D.reflections b J C hC o.val
  refine ⟨M, fun t z hz u k hn => ?_⟩
  have hx := hd k.val z hz
  rw [D.height_compact_zero, zero_sub] at hx
  rw [← project_fixedLevel D.reductive D.maximal D.generic D.reflections b J]
  exact hM _ _ hx hn

theorem norm_splitGamma_le_one (J : Index b.perm) (t : V D.torus) (z : A) (u : X J) (k : D.K) :
    ‖(D.splitGamma b J t z u k : ℂ)‖ ≤ 1 := by
  let := orbitFintype D.reductive D.maximal b
  simp only [splitGamma, gamma, ConeMatrices.transition_apply _ _ (Set.subset_univ J),
    Int.cast_prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun o _ => ?_)
  unfold rootTest weightTest
  split <;> split <;> simp

set_option maxHeartbeats 800000 in
theorem measurable_splitGamma (J : Index b.perm) (t : V D.torus) (z : A) :
    Measurable (fun p : X J × D.K => (D.splitGamma b J t z p.1 p.2 : ℂ)) := by
  have ha : Continuous (a₀ J) := by
    let : IsAffineHom ((fam₀).M (j₀ J)).X.hom :=
      ((fam₀).isCompatible (j₀ J)).levi.isConnectedReductive.isAffineHom
    exact (mG J).continuous.comp
      ((PositiveRealTorus.positivePointMap F _ _ ((fam₀).a (j₀ J))).continuous.comp
        (continuous_subtype_val.comp ((fam₀).relativeSplitCoordinatesEquiv (j₀ J)).symm.continuous))
  have he (u : X J) (k : D.K) : D.splitGamma b J t z u k = g₀ J t (a₀ J u * k.val) z := by
    rw [← D.shiftGamma_split b J t z u 1 k, Subgroup.coe_one, map_one, one_mul]
  simp only [he]
  exact (measurable_shiftGamma D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction J t z).comp ((ha.measurable.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd))

end Langlands.TraceFormula.Ordinary.Truncation.Data
