import Langlands.TraceFormula.GeometricKernel.RegularCentralizerBound
import Langlands.TraceFormula.GeometricKernel.RegularAdelic
import Langlands.TraceFormula.GeometricKernel.LeviVolumes

/-! # Signed and absolute volumes of Levi cells at arbitrary depth -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (T : CentreMeasures D.reductive θ)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))

local notation "N" => flagHeightKernel D b hθ hb s

/-- Integral of the absolute signed flag weight on the height quotient,
without the rational covolume. -/
def FlagMeasures.leviMass (p : V D.torus) (x : H) : ℝ :=
  ∫ q, ‖L.heightDensity 1 p x q‖ ∂L.heights

theorem FlagMeasures.leviMass_nonneg (p : V D.torus) (x : H) : 0 ≤ L.leviMass p x :=
  integral_nonneg fun _ => norm_nonneg _

theorem FlagMeasures.leviMass_mul (p : V D.torus) (a : C) (x : H) :
    L.leviMass p (a.val * x) = L.leviMass p x := by
  have hn : ∀ u ∈ N, (1 : A →* Circle) u.val.val = 1 := fun _ _ => rfl
  have := L.right
  refine Eq.trans ?_ ((L.heights_compatible.right_invariant a).integral_comp
    (rightTranslate (N) a).toMeasurableEquiv.measurableEmbedding
    (fun q => ‖L.heightDensity 1 p x q‖))
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  obtain ⟨c,rfl⟩ := Quotient.exists_rep q
  change ‖L.heightDensity 1 p (a.val * x) (leftQuotientMap (N) c)‖ =
    ‖L.heightDensity 1 p x (leftQuotientMap (N) (c * a))‖
  rw [L.heightDensity_mk hn,L.heightDensity_mk hn]
  simp only [MonoidHom.one_apply,Subgroup.coe_mul,mul_assoc]

theorem FlagMeasures.norm_heightWeight_le (ω : A →* Circle) (p : V D.torus) (x : H) :
    ‖L.heightWeight ω p x‖ ≤ L.leviMass p x := by
  unfold heightWeight
  split
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [leviMass,heightDensity,norm_mul,Circle.norm_coe,one_mul]
  · rw [norm_zero]
    exact L.leviMass_nonneg p x

variable (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

local notation "E" => centralizerParameter s m
local notation "a₀" => leviCuts D b hθ hb s m S
local notation "w₀" => leviCellCoefficient D b hθ hb s
local notation "σ₀" => centralizerChart D b hθ hb s m S

section Compact

variable (D b hθ hb s)
include hθ hb

set_option maxHeartbeats 1100000 in
/-- Uniform compact support in real coordinates, independent of the section
and of the character, at any fixed truncation parameter. -/
theorem parameterDensity_compact_bound_all (p : V D.torus) (X : Set (H)) (hX : IsCompact X) :
    ∃ K : Set (centralizerParameter s m), IsCompact K ∧ ∃ B : ℝ,
      ∀ (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle), ∀ x ∈ X,
        Function.support (parameterDensity D b s m S ω p x) ⊆ K ∧
        ∀ v, ‖parameterDensity D b s m S ω p x v‖ ≤ B := by
  obtain ⟨K,hK,B,hB⟩ := D.regularFlagDensity_bound b hθ hb s p X hX
  refine ⟨_,hK.image (continuous_rationalCentralizerLog s m),B,?_⟩
  intro S ω x hx
  obtain ⟨hs,hbnd⟩ := hB 1 x hx
  constructor
  · intro v hv
    have hn := norm_ne_zero_iff.mpr (Function.mem_support.mp hv)
    rw [D.norm_parameterDensity_eq b hb s m S ω p x v] at hn
    exact ⟨_,hs (norm_ne_zero_iff.mp hn),centralizerLog_section s m S v⟩
  · intro v
    rw [D.norm_parameterDensity_eq b hb s m S ω p x v]
    exact hbnd _

set_option maxHeartbeats 800000 in
theorem leviCell_subset (p : V D.torus) (X : Set (H)) (hX : IsCompact X) :
    ∃ K : Set (centralizerParameter s m), IsCompact K ∧
      ∀ (S : TorusSection (identityComponent m.Z)), ∀ x ∈ X, ∀ J : Set (D.LeviWall b s),
        D.leviCellCoefficient b hθ hb s J ≠ 0 → (D.leviCuts b hθ hb s m S p x).cell J ⊆ K := by
  obtain ⟨K,hK,_,h⟩ := D.parameterDensity_compact_bound_all b hθ hb s m p X hX
  refine ⟨K,hK,?_⟩
  intro S x hx J hJ
  have hs := (h S 1 x hx).1
  rw [D.parameterDensity_one_eq_leviCells b hθ hb] at hs
  exact ((D.leviCuts b hθ hb s m S p x).cell_subset_support _ hJ).trans hs

end Compact

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

set_option maxHeartbeats 800000 in
theorem FlagMeasures.leviMass_eq_integral (p : V D.torus) (x : H) :
    L.leviMass p x = ∫ v, ‖D.parameterDensity b s m S 1 p x v‖ ∂L.parameterMeasure m S := by
  have he : MeasurableEmbedding (σ₀) := (σ₀).toMeasurableEquiv.measurableEmbedding
  have hn : ∀ a ∈ N, (1 : A →* Circle) a.val.val = 1 := fun _ _ => rfl
  rw [parameterMeasure,he.integral_map]
  apply integral_congr_ae
  exact ae_of_all _ fun q => congrArg norm (congrFun (L.parameterDensity_comp m S hn p x).symm q)

include m S in
set_option maxHeartbeats 1000000 in
theorem FlagMeasures.leviMass_bound (p : V D.torus) (X : Set (H)) (hX : IsCompact X) :
    ∃ B : ℝ, ∀ x ∈ X, L.leviMass p x ≤ B := by
  have := L.parameterMeasure_haar m S
  obtain ⟨K,hK,B,hB⟩ := D.parameterDensity_compact_bound_all b hθ hb s m p X hX
  refine ⟨B * (L.parameterMeasure m S).real K,fun x hx => ?_⟩
  rw [L.leviMass_eq_integral m S]
  obtain ⟨hs,hbound⟩ := hB S 1 x hx
  have hz (v : E) (hv : v ∉ K) : ‖D.parameterDensity b s m S 1 p x v‖ = 0 :=
    norm_eq_zero.mpr (Classical.byContradiction fun h => hv (hs h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_)
  intro v _
  rw [norm_norm]
  exact hbound v

set_option maxHeartbeats 1100000 in
theorem FlagMeasures.measurable_leviMass (p : V D.torus) : Measurable (L.leviMass p) := by
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  have := centralizerParameter_finite s m
  have : SigmaCompactSpace (centralizerParameter s m) :=
    (Module.finBasis ℝ (centralizerParameter s m)).equivFunL.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have := L.parameterMeasure_haar m S
  have hm : Measurable (fun y : (centralizerParameter s m) × (H) =>
      parameterDensity D b s m S 1 p y.2 y.1) := by
    have hu : Continuous (fun y : (centralizerParameter s m) × (H) =>
        (centralizerSection s m S y.1).val.val * y.2.val) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_centralizerSection s m S).comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)
    exact measurable_const.mul ((measurable_flagWeight D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction p (d)).comp hu.measurable)
  rw [funext (L.leviMass_eq_integral m S p)]
  exact hm.norm.stronglyMeasurable.integral_prod_left'.measurable

set_option maxHeartbeats 1000000 in
/-- Absolute values are taken after grouping the signs on each cell. -/
theorem FlagMeasures.leviMass_eq_volumes (p : V D.torus) (x : H) :
    letI := D.finite_leviWall b hθ hb s
    (L.leviMass p x : ℂ) = (a₀ p x).volumeSum (fun J => |w₀ J|) (L.parameterMeasure m S) := by
  let := D.finite_leviWall b hθ hb s
  have := L.parameterMeasure_haar m S
  obtain ⟨K,hK,_,h⟩ := D.parameterDensity_support b hθ hb s m S p x
  have hs := (h 1).1
  rw [L.leviMass_eq_integral m S,← integral_complex_ofReal]
  rw [D.parameterDensity_one_eq_leviCells b hθ hb] at hs ⊢
  have he (z : ℤ) : (‖(z : ℂ)‖ : ℂ) = (|z| : ℤ) := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,← Int.cast_abs,
      Complex.ofReal_intCast]
  simp only [he]
  refine ((a₀ p x).integral_eq_volumeSum (fun J => |w₀ J|) (L.parameterMeasure m S) hK ?_).2
  intro v hv
  apply hs
  simpa only [Function.mem_support,ne_eq,Int.cast_eq_zero,abs_eq_zero] using hv

set_option maxHeartbeats 800000 in
theorem FlagMeasures.leviVolumes_eq (p : V D.torus) (x : H) :
    L.leviVolumes m S p x = L.heightWeight 1 p x := by
  obtain ⟨K,hK,_,h⟩ := D.parameterDensity_support b hθ hb s m S p x
  exact (L.heightWeight_eq_leviVolumes m S p x hK (h 1).1).2.symm

theorem FlagMeasures.norm_leviVolumes_le (p : V D.torus) (x : H) :
    ‖L.leviVolumes m S p x‖ ≤ L.leviMass p x := by
  rw [L.leviVolumes_eq]
  exact L.norm_heightWeight_le 1 p x

open Langlands.TraceFormula.Truncation

theorem FlagMeasures.leviVolumes_extrapolate (p u : V D.torus) (x : H) {n : ℕ}
    (hn : D.regularFlagCount b s ≤ n) :
    extrapolate n (fun k => L.leviVolumes m S (p + (k + 1) • u) x) = L.leviVolumes m S p x := by
  simp only [L.leviVolumes_eq]
  exact L.heightWeight_extrapolate m S p u x hn

theorem FlagMeasures.leviOrbitalFunction_eq (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) :
    L.leviOrbitalFunction T m S ω f p = L.fullOrbitalFunction T ω f p := by
  funext q
  unfold leviOrbitalFunction fullOrbitalFunction fullHeightWeight
  rw [L.leviVolumes_eq]

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hr : SplitRegular θ)

include hω hΓ hZ hr

set_option maxHeartbeats 900000 in
/-- Absolute convergence and the finite signed-volume expression throughout
parameter space, including the canonical term. -/
theorem FlagMeasures.integrated_regularLeviOrbital_all (f : tests F G) (p : V D.torus) :
    Integrable (L.leviOrbitalFunction T m S ω f.val p) (T.fullOrbitMeasure M) ∧
    D.integrated b ω (regularClass s).val f.val p = L.leviOrbital T m S ω f.val p := by
  unfold leviOrbital
  rw [L.leviOrbitalFunction_eq]
  exact L.integrated_regularFullOrbital_all T hω hΓ hZ hr f p

end Langlands.TraceFormula.Ordinary.Truncation.Data
