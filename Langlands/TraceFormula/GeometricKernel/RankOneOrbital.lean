import Langlands.TraceFormula.GeometricKernel.RankOneLength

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
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "Y" => LeftQuotient (C)

variable (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
  [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
  [Unique (Orbit b.perm)] (P : D.RankOnePair b hθ hb s m S)

/-- The full quotient integrand with the signed length of the two opposite Levi walls. -/
def FlagMeasures.rankOneOrbitalFunction (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (q : LeftQuotient (B)) : ℂ :=
  if ∀ a : B, ω a.val = 1 then
    (L.rankOneLength m S P p ((e).symm q).2.out : ℂ) * (ω q.out : ℂ) *
      T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)
  else 0

/-- Regular orbital term with the Jacobian and centralizer covolume outside. -/
def FlagMeasures.rankOneOrbital (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (j : ℂ) * ((L.covolume : ℂ) * ∫ q, L.rankOneOrbitalFunction T m S P ω f p q ∂T.fullOrbitMeasure M)

variable (D b hθ hb) in
include hθ hb in
set_option maxHeartbeats 1400000 in
/-- The full orbital integral in the regular class for deep parameters has
weight given by the signed length. -/
theorem integrated_regularRankOneOrbital_deep (hr : SplitRegular θ) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ Z, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M) (T : CentreMeasures D.reductive θ)
      (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
      [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      (P : D.RankOnePair b hθ hb s m S) (f : tests F G),
    Integrable (L.rankOneOrbitalFunction T m S P ω f.val p) (T.fullOrbitMeasure M) ∧
    D.integrated b ω (regularClass s).val f.val p = L.rankOneOrbital T m S P ω f.val p := by
  obtain ⟨c₁,h₁⟩ := D.eventually_heightWeight_eq_rankOneLength b hθ hb
  obtain ⟨c₂,h₂⟩ := D.integrated_regularFullOrbital b hθ hb hr
  refine ⟨max c₁ c₂,?_⟩
  intro p hp ω hω hΓ hZ s M L T m S _ _ P f
  have he : L.fullOrbitalFunction T ω f.val p = L.rankOneOrbitalFunction T m S P ω f.val p := by
    funext q
    unfold FlagMeasures.fullOrbitalFunction FlagMeasures.fullHeightWeight
      FlagMeasures.rankOneOrbitalFunction
    rw [(h₁ p (hp.mono (le_max_left _ _)) s M L m S P _)]
  unfold FlagMeasures.rankOneOrbital
  rw [← he]
  exact h₂ p (hp.mono (le_max_right _ _)) ω hω hΓ hZ s M L T f

local notation "Φ" => L.rankOneOrbitalFunction T m S P
local notation "J" => L.rankOneOrbital T m S P

theorem FlagMeasures.rankOneLength_extrapolate (p u : V D.torus) (x : H) :
    L.rankOneLength m S P p x = L.rankOneLength m S P (p + u) x -
      (L.rankOneLength m S P (p + u + u) x - L.rankOneLength m S P (p + u) x) := by
  rw [L.rankOneLength_add m S P (p + u) u,L.rankOneLength_add m S P p u]
  ring

set_option maxHeartbeats 1300000 in
/-- The signed length depends only on the norm-one orbit, independently
of the model, section and choice of orientation. -/
theorem FlagMeasures.rankOneLength_congr (m' : RegularModel θ s.val)
    (S' : TorusSection (identityComponent m'.Z))
    [MeasurableSpace (centralizerParameter s m')] [BorelSpace (centralizerParameter s m')]
    (P' : D.RankOnePair b hθ hb s m' S') (p : V D.torus) (x y : H)
    (he : leftQuotientMap (C) x = leftQuotientMap (C) y) :
    L.rankOneLength m S P p x = L.rankOneLength m' S' P' p y := by
  obtain ⟨c,hc⟩ := D.eventually_heightWeight_eq_rankOneLength b hθ hb
  have h (t : V D.torus) (ht : D.chamber.Deep c t) :
      L.rankOneLength m S P t x = L.rankOneLength m' S' P' t y := by
    apply Complex.ofReal_injective
    rw [← hc t ht s M L m S P x,← hc t ht s M L m' S' P' y]
    have hq (z : H) := LeftCosetSpace.apply_out_mk (C) (f := L.heightWeight 1 t)
      (fun a ha => L.heightWeight_one_mul t ⟨a,ha⟩) z
    exact (hq x).symm.trans ((congrArg (fun q : LeftQuotient (C) =>
      L.heightWeight 1 t q.out) he).trans (hq y))
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  have h₁ := h _ (hu 0)
  have h₂ := h _ (hu 1)
  simp only [zero_add,add_smul,one_smul,← add_assoc] at h₁ h₂
  rw [L.rankOneLength_extrapolate m S P p u,L.rankOneLength_extrapolate m' S' P' p u,h₁,h₂]

set_option maxHeartbeats 1300000 in
theorem FlagMeasures.rankOneOrbitalFunction_mk (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (z : Z) (x : H) :
    Φ ω f p (leftQuotientMap (B) (z.val * x.val)) =
    if ∀ a : B, ω a.val = 1 then
      (L.rankOneLength m S P p x : ℂ) * (ω (z.val * x.val) : ℂ) *
        T.fixedAverage f ((z.val * x.val)⁻¹ * (d) * (τ) (z.val * x.val))
    else 0 := by
  unfold rankOneOrbitalFunction
  have hw : L.rankOneLength m S P p ((e).symm (leftQuotientMap (B) (z.val * x.val))).2.out =
      L.rankOneLength m S P p x := by
    apply L.rankOneLength_congr m S P m S P
    rw [show leftQuotientMap (B) (z.val * x.val) = _ from
      (fullOrbitProduct_mk D.reductive θ (regularPoint s) z x).symm,Homeomorph.symm_apply_apply]
    exact Quotient.out_eq _
  rw [hw]
  split
  · rename_i ht
    apply LeftCosetSpace.apply_out_mk (B) (f := fun y =>
      (L.rankOneLength m S P p x : ℂ) * (ω y : ℂ) * T.fixedAverage f (y⁻¹ * (d) * (τ) y))
    intro a ha y
    rw [map_mul,show ω a = 1 from ht ⟨a,ha⟩,one_mul,twistedConj_left_mul (τ) (d) ⟨a,ha⟩ y]
  · rfl

set_option maxHeartbeats 1100000 in
theorem FlagMeasures.rankOneOrbitalFunction_extrapolate (ω : A →* Circle) (f : A → ℂ)
    (p u : V D.torus) :
    Φ ω f p = fun q => Φ ω f (p + u) q - (Φ ω f (p + u + u) q - Φ ω f (p + u) q) := by
  funext q
  unfold rankOneOrbitalFunction
  split
  · rw [L.rankOneLength_add m S P (p + u) u,L.rankOneLength_add m S P p u]
    simp only [Complex.ofReal_add]
    ring
  · simp

set_option maxHeartbeats 1800000 in
/-- At every parameter the regular class integral in twisted rank one is
an absolutely convergent full orbital integral with signed length weight. -/
theorem FlagMeasures.integrated_regularRankOneOrbital {ω : A →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (hZ : ∀ a ∈ Z, ω a = 1) (hr : SplitRegular θ)
    (f : tests F G) (p : V D.torus) :
    Integrable (Φ ω f.val p) (T.fullOrbitMeasure M) ∧
    D.integrated b ω (regularClass s).val f.val p = J ω f.val p := by
  obtain ⟨c,hc⟩ := D.integrated_regularRankOneOrbital_deep b hθ hb hr
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  have h (k : ℕ) := hc _ (hu k) ω hω hΓ hZ s M L T m S P f
  have hp := (L.fullOrbital_continues T hω hΓ hZ hr f).1
  rw [show Nat.card (Orbit b.perm) = 1 by simp] at hp
  have he := TraceFormula.Truncation.extrapolate_eq hp p u
    (fun k => J ω f.val (p + (k + 1) • u)) (fun k _ => (h k).2.symm)
  have h₁ := (h 0).1
  have h₂ := (h 1).1
  simp only [TraceFormula.Truncation.extrapolate,zero_add,add_smul,one_smul,← add_assoc] at he h₁ h₂
  rw [← he]
  constructor
  · rw [L.rankOneOrbitalFunction_extrapolate T m S P ω f.val p u]
    exact h₁.sub (h₂.sub h₁)
  · unfold rankOneOrbital
    rw [L.rankOneOrbitalFunction_extrapolate T m S P ω f.val p u,
      integral_sub h₁ (h₂.sub' h₁), integral_sub h₂ h₁]
    ring

end Langlands.TraceFormula.Ordinary.Truncation.Data
