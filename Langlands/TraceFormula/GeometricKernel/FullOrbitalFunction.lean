import Langlands.TraceFormula.GeometricKernel.MovingAverage
import Langlands.TraceFormula.GeometricKernel.FullCharacter
import Langlands.TraceFormula.GeometricKernel.CentralizerHaar

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic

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
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)

set_option maxHeartbeats 1200000 in
/-- Joint measurability before integrating the weight follows by choosing
a continuous section of the real parameter space. -/
theorem FlagMeasures.measurable_heightWeight_one (p : V D.torus) :
    Measurable (L.heightWeight 1 p) := by
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  have := centralizerParameter_finite s m
  have : SigmaCompactSpace (centralizerParameter s m) :=
    (Module.finBasis ℝ (centralizerParameter s m)).equivFunL.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have := L.parameterMeasure_haar m S
  have hn : ∀ a ∈ D.flagHeightKernel b hθ hb s, (1 : A →* Circle) a.val.val = 1 :=
    fun _ _ => rfl
  have hm : Measurable (fun y : (centralizerParameter s m) × (H) =>
      parameterDensity D b s m S 1 p y.2 y.1) := by
    have hu : Continuous (fun y : (centralizerParameter s m) × (H) =>
        (centralizerSection s m S y.1).val.val * y.2.val) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_centralizerSection s m S).comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)
    exact measurable_const.mul ((measurable_flagWeight D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction p (d)).comp hu.measurable)
  rw [funext (L.heightWeight_eq_integral m S hn p)]
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem FlagMeasures.measurable_fullHeightWeight (p : V D.torus) :
    Measurable (L.fullHeightWeight p) := by
  let w := fun q : LeftQuotient (C) => L.heightWeight 1 p q.out
  have hw : Measurable w := by
    apply (measurable_quotient_iff (C)
      (isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _) w).2
    have he : w ∘ leftQuotientMap (C) = L.heightWeight 1 p := by
      funext x
      exact LeftCosetSpace.apply_out_mk (C) (f := L.heightWeight 1 p)
        (fun c hc => L.heightWeight_one_mul p ⟨c,hc⟩) x
    rw [he]
    exact L.measurable_heightWeight_one p
  exact hw.comp (measurable_snd.comp (e).symm.continuous.measurable)

/-- The full regular integrand. A character nontrivial on the centralizer
gives zero. The remaining central average is over the fixed part alone. -/
def FlagMeasures.fullOrbitalFunction (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (q : LeftQuotient (B)) : ℂ :=
  if ∀ a : B, ω a.val = 1 then
    L.fullHeightWeight p q * (ω q.out : ℂ) *
      T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)
  else 0

variable {ω : AdelicGroupPoints F G →* Circle}

theorem FlagMeasures.fullOrbitalFunction_mk (f : A → ℂ) (p : V D.torus) (x : A) :
    L.fullOrbitalFunction T ω f p (leftQuotientMap (B) x) =
    if ∀ a : B, ω a.val = 1 then
      L.fullHeightWeight p (leftQuotientMap (B) x) * (ω x : ℂ) *
        T.fixedAverage f (x⁻¹ * (d) * (τ) x)
    else 0 := by
  unfold fullOrbitalFunction
  split
  · rename_i ht
    apply LeftCosetSpace.apply_out_mk (B) (f := fun y =>
      L.fullHeightWeight p (leftQuotientMap (B) x) * (ω y : ℂ) *
        T.fixedAverage f (y⁻¹ * (d) * (τ) y))
    intro a ha y
    rw [map_mul,show ω a = 1 from ht ⟨a,ha⟩,one_mul,twistedConj_left_mul (τ) (d) ⟨a,ha⟩ y]
  · rfl

theorem FlagMeasures.measurable_fullOrbitalFunction (hω : Continuous ω)
    {f : A → ℂ} (hf : Continuous f) (p : V D.torus) :
    Measurable (L.fullOrbitalFunction T ω f p) := by
  apply (measurable_quotient_iff (B) (isClosed_twistedCentralizer (τ) (τ).continuous _) _).2
  simp only [Function.comp_def,L.fullOrbitalFunction_mk]
  by_cases ht : ∀ a : B, ω a.val = 1
  · simp only [ite_eq_left ht]
    have hu : Continuous (fun x : A => x⁻¹ * (d) * (τ) x) :=
      (continuous_id.inv.mul_const (d)).mul (τ).continuous
    exact (((L.measurable_fullHeightWeight p).comp
      (leftQuotient_isOpenQuotientMap (B)).continuous.measurable).mul
      (continuous_subtype_val.comp hω).measurable).mul
        ((T.measurable_fixedAverage hf).comp hu.measurable)
  · simp only [ite_eq_right ht]
    exact measurable_const

/-- In product coordinates the fixed average varies only through the
central shift of the twisted conjugate. -/
theorem FlagMeasures.fullOrbitalFunction_product (hZ : ∀ a ∈ Z, ω a = 1)
    (f : A → ℂ) (p : V D.torus) (q : Q) (r : LeftQuotient (C)) :
    L.fullOrbitalFunction T ω f p ((e) (q,r)) =
      L.heightWeight ω p r.out * (ω r.out.val : ℂ) *
      T.movingAverage f (r.out.val⁻¹ * (d) * (τ) r.out.val) q := by
  have hu : ∀ u : fixedPositiveCentre θ, ω u.val.val = 1 :=
    fun u => hZ _ u.val.property
  have he : (e) (q,r) = leftQuotientMap (B) (q.out.val * r.out.val) := by
    have h := fullOrbitProduct_mk D.reductive θ (regularPoint s) q.out r.out
    rw [Quotient.out_eq,Quotient.out_eq] at h
    exact h
  rw [he,L.fullOrbitalFunction_mk,L.fullHeightWeight_mk,L.heightWeight_fullCharacter hu,
    map_mul,hZ _ q.out.property,one_mul,twistedConj_centre]
  split
  · rfl
  · rw [zero_mul,zero_mul]

end Langlands.TraceFormula.Ordinary.Truncation.Data
