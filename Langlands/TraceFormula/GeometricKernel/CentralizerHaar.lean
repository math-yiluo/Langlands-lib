import Langlands.TraceFormula.GeometricKernel.CentralizerSection
import Langlands.TraceFormula.GeometricKernel.HeightOrbital
import Langlands.Analysis.Local.QuotientMass

/-! # Additive Haar measure in relative centralizer coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "N" => D.flagHeightKernel b hθ hb s
local notation "E" => centralizerParameter s m
local notation "σ" => centralizerSection s m S
local notation "e" => centralizerChart D b hθ hb s m S

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

/-- The quotient measure in real coordinates, with its scale fixed by the
compatible centralizer and kernel measures. -/
def FlagMeasures.parameterMeasure : Measure (E) := Measure.map (e) L.heights

omit [BorelSpace (centralizerParameter s m)] in
theorem FlagMeasures.parameterMeasure_independent (S' : TorusSection (identityComponent m.Z)) :
    L.parameterMeasure m S = L.parameterMeasure m S' := rfl

set_option maxHeartbeats 1000000 in
theorem FlagMeasures.parameterMeasure_haar : (L.parameterMeasure m S).IsAddHaarMeasure := by
  have := L.right
  have h := L.heights_compatible
  have : L.heights.Regular := h.regular
  have : L.heights.IsOpenPosMeasure := h.isOpenPosMeasure
  refine { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map L.heights (e)
           toIsOpenPosMeasure := (e).continuous.isOpenPosMeasure_map (e).surjective
           toIsAddLeftInvariant := ⟨fun v => ?_⟩ }
  have hshift : (fun w => v + w) ∘ (e) = (e) ∘ rightTranslate (N) ((σ) v) := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change v + centralizerLog s m a = centralizerLog s m (a * (σ) v)
      rw [centralizerLog_mul,centralizerLog_section,add_comm]
  unfold parameterMeasure
  rw [Measure.map_map (measurable_const_add v) (e).continuous.measurable,hshift,
    ← Measure.map_map (e).continuous.measurable (rightTranslate (N) ((σ) v)).continuous.measurable,
    (h.right_invariant ((σ) v)).map_eq]

variable {ω : AdelicGroupPoints F G →* Circle} (hN : ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1)

/-- Evaluate the character and the signed flag sum on a positive representative. -/
def parameterDensity (D : Data F G) (b : BasedAction D.i D.ν θ)
    (s : Regular θ) (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
    (ω : A →* Circle) (p : V D.torus) (x : H) (v : centralizerParameter s m) : ℂ :=
  let a := centralizerSection s m S v
  (ω a.val.val : ℂ) * flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
    p (regularPoint s).val (a.val.val * x.val)

omit [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)] in
include hN in
set_option maxHeartbeats 700000 in
theorem FlagMeasures.parameterDensity_comp (p : V D.torus) (x : H) :
    parameterDensity D b s m S ω p x ∘ (e) = L.heightDensity ω p x := by
  funext q
  have h := L.heightDensity_mk hN p x ((σ) ((e) q))
  change L.heightDensity ω p x ((e).symm ((e) q)) = parameterDensity D b s m S ω p x ((e) q) at h
  rw [Homeomorph.symm_apply_apply] at h
  exact h.symm

include hN in
theorem FlagMeasures.parameterDensity_integrable_iff (p : V D.torus) (x : H) :
    Integrable (parameterDensity D b s m S ω p x) (L.parameterMeasure m S) ↔
      Integrable (L.heightDensity ω p x) L.heights := by
  have he : MeasurableEmbedding (e) := (e).toMeasurableEquiv.measurableEmbedding
  rw [parameterMeasure,he.integrable_map_iff,L.parameterDensity_comp m S hN]

include hN in
theorem FlagMeasures.heightWeight_eq_integral (p : V D.torus) (x : H) :
    L.heightWeight ω p x = ∫ v, parameterDensity D b s m S ω p x v ∂L.parameterMeasure m S := by
  have he : MeasurableEmbedding (e) := (e).toMeasurableEquiv.measurableEmbedding
  rw [heightWeight,ite_eq_left hN,parameterMeasure,he.integral_map]
  exact congrArg (fun f : LeftQuotient (N) → ℂ => ∫ q, f q ∂L.heights)
    (L.parameterDensity_comp m S hN p x).symm

end Langlands.TraceFormula.Ordinary.Truncation.Data
