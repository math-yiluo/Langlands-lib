import Langlands.TraceFormula.GeometricKernel.RegularLeviMass

/-! # Individual signed Levi cells on a regular orbit -/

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
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
variable (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

local notation "E" => centralizerParameter s m
local notation "a₀" => leviCuts D b hθ hb s m S
local notation "w₀" => leviCellCoefficient D b hθ hb s
local notation "W" => LeviWall D b s
local notation "j₀" => regularCentralizerInclusion s
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)
local notation "e₀" => fun I => flagLeviClassEquiv D.reductive D.maximal D.generic b hb I hθ s

open TwistedParabolic.OrbitCones

section Walls
variable (D b hθ hb s)

/-- Only cells with a nonzero total coefficient enter the formula. -/
def leviPatterns : Finset (Set (D.LeviWall b s)) :=
  letI := D.finite_leviWall b hθ hb s
  letI := Fintype.ofFinite (Set (D.LeviWall b s))
  Finset.univ.filter fun J => D.leviCellCoefficient b hθ hb s J ≠ 0

set_option maxHeartbeats 1000000 in
theorem leviCuts_positive_mul (p : V D.torus) (a : C) (x : H) (v : E) :
    (a₀ p (a.val * x)).positive v = (a₀ p x).positive (v + centralizerLog s m a) := by
  ext w
  rcases w with ⟨I,o,r⟩
  let q := (e₀ I).symm o
  have h := flagHeight_translate D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hθ s I q (j₀ a) x.val p
  rw [← D.flagLinear_log b hθ hb s m S I q a] at h
  simp only [AffineCuts.positive,Set.mem_ofPred_eq,leviCuts,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,map_add]
  change -(L₀ I (ht (t₀ I q * ((j₀ a).val * x.val)) - p)) r < _ ↔ _
  rw [h,Pi.add_apply]
  dsimp only [q]
  constructor <;> intro hlt <;> linarith

set_option maxHeartbeats 1000000 in
theorem continuous_leviCuts_level (p : V D.torus) (w : W) :
    Continuous (fun x : H => (a₀ p x).level w) := by
  rcases w with ⟨I,o,r⟩
  let q := (e₀ I).symm o
  have hc : Continuous (fun g : A => L₀ I (ht g)) :=
    continuous_pi fun u => continuous_orbitWeight_height D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction u.val
  simp only [leviCuts,map_sub,Pi.sub_apply]
  exact ((((continuous_apply r).comp hc).comp
    (continuous_const.mul continuous_subtype_val)).sub continuous_const).neg

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

set_option maxHeartbeats 1000000 in
theorem measurableSet_leviCell (p : V D.torus) (J : Set (W)) :
    MeasurableSet {z : (E) × (H) | z.1 ∈ (a₀ p z.2).cell J} := by
  have := D.finite_leviWall b hθ hb s
  have he : {z : (E) × (H) | z.1 ∈ (a₀ p z.2).cell J} =
      ⋂ w : W, if w ∈ J then {z : (E) × (H) | (a₀ p z.2).level w < (a₀ p 1).linear w z.1}
      else {z : (E) × (H) | (a₀ p 1).linear w z.1 ≤ (a₀ p z.2).level w} := by
    ext z
    simp only [Set.mem_ofPred_eq,AffineCuts.cell_eq_iInter,Set.mem_iInter]
    apply forall_congr'
    intro w
    split <;> rfl
  rw [he]
  apply MeasurableSet.iInter
  intro w
  have hl : Measurable (fun z : (E) × (H) => (a₀ p z.2).level w) :=
    (D.continuous_leviCuts_level b hθ hb s m S p w).measurable.comp measurable_snd
  have hv : Measurable (fun z : (E) × (H) => (a₀ p 1).linear w z.1) :=
    ((a₀ p 1).linear w).continuous.measurable.comp measurable_fst
  split
  · exact measurableSet_lt hl hv
  · exact measurableSet_le hv hl

end Walls

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

/-- Contribution of one sign pattern to the weight, including its signed multiplicity. -/
def FlagMeasures.leviCellWeight (J : Set (W)) (p : V D.torus) (x : H) : ℂ :=
  ∫ v, ((a₀ p x).cell J).indicator (fun _ => (w₀ J : ℂ)) v ∂L.parameterMeasure m S

omit [BorelSpace (centralizerParameter s m)] in
theorem FlagMeasures.leviCellWeight_independent (S' : TorusSection (identityComponent m.Z)) :
    L.leviCellWeight m S = L.leviCellWeight m S' := by
  funext J p x
  unfold leviCellWeight
  rw [D.leviCuts_independent b hθ hb s m S p x S',L.parameterMeasure_independent m S S']

theorem FlagMeasures.leviCellWeight_eq (J : Set (W)) (p : V D.torus) (x : H) :
    L.leviCellWeight m S J p x = (L.parameterMeasure m S).real ((a₀ p x).cell J) • (w₀ J : ℂ) := by
  have := D.finite_leviWall b hθ hb s
  exact integral_indicator_const _ ((a₀ p x).measurableSet_cell J)

theorem FlagMeasures.leviCellWeight_mul (J : Set (W)) (p : V D.torus) (a : C) (x : H) :
    L.leviCellWeight m S J p (a.val * x) = L.leviCellWeight m S J p x := by
  have := L.parameterMeasure_haar m S
  refine Eq.trans ?_ (integral_add_right_eq_self
    (((a₀ p x).cell J).indicator (fun _ => (w₀ J : ℂ))) (centralizerLog s m a))
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [Set.indicator,AffineCuts.cell,Set.mem_ofPred_eq,D.leviCuts_positive_mul b hθ hb]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false]

theorem FlagMeasures.measurable_leviCellWeight (J : Set (W)) (p : V D.torus) :
    Measurable (L.leviCellWeight m S J p) := by
  have := centralizerParameter_finite s m
  have : SigmaCompactSpace (centralizerParameter s m) :=
    (Module.finBasis ℝ (centralizerParameter s m)).equivFunL.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have := L.parameterMeasure_haar m S
  have hm : Measurable (fun z : (E) × (H) =>
      ((a₀ p z.2).cell J).indicator (fun _ => (w₀ J : ℂ)) z.1) :=
    measurable_const.indicator (D.measurableSet_leviCell b hθ hb s m S p J)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

local notation "𝓙" => leviPatterns D b hθ hb s

theorem FlagMeasures.sum_leviCellWeight (p : V D.torus) (x : H) :
    (∑ J ∈ 𝓙, L.leviCellWeight m S J p x) = L.heightWeight 1 p x := by
  rw [← L.leviVolumes_eq m S]
  exact Finset.sum_congr rfl fun J _ => L.leviCellWeight_eq m S J p x

theorem FlagMeasures.sum_norm_leviCellWeight (p : V D.torus) (x : H) :
    (∑ J ∈ 𝓙, ‖L.leviCellWeight m S J p x‖) = L.leviMass p x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,L.leviMass_eq_volumes m S p x]
  unfold AffineCuts.volumeSum leviPatterns
  simp only [ne_eq,abs_eq_zero]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [L.leviCellWeight_eq,norm_smul,Real.norm_of_nonneg measureReal_nonneg,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,← Int.cast_abs,
    Complex.ofReal_mul,Complex.ofReal_intCast,Complex.real_smul]

end Langlands.TraceFormula.Ordinary.Truncation.Data
