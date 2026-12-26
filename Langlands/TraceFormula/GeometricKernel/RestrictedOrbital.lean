import Langlands.TraceFormula.GeometricKernel.RegularOrbital
import Langlands.TraceFormula.Ordinary.Evaluation

/-! # Elliptic expansions on norm-one restrictions and the identity twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints RestrictionSplitCentre
  ArthurTruncation TwistedParabolic GeometricKernel GeometricKernel.Adelic QuotientIntegration
  BaseChange

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "mH" => (Measure.haar : Measure (H))

namespace GeometricKernel.Adelic

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem normOneTwist_refl : normOneTwist (Iso.refl G) = MonoidHom.id (H) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change x.val ≫ 𝟙 _ = x.val
  exact Category.comp_id x.val

/-- The compatible measures indexed by the endomorphism of the norm-one group. -/
abbrev normOneOrbitalMeasures (τ : H →* H) (d : Γ) :=
  TwistedGeometricMeasures (Γ₁) τ (normOnePoint d) (mH)

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) {S : Set (AdelicGroupPoints F G)}
  (hs : S = Set.univ ∨ ∃ O : Classes θ, S = O.val) (he : D.IsEllipticSelection b S)

attribute [local instance] Data.mono
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The twisted geometric integral with trivial character on norm-one restrictions. -/
def restrictedFunctional (t : V D.torus) : restrictions F G →ₗ[ℂ] ℂ :=
  (D.integralFunctional b hθ hb (ω := 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    hs t).comp (liftTest D.reductive)

theorem restrictedFunctional_apply (t : V D.torus) (f : restrictions F G) :
    D.restrictedFunctional b hθ hb hs t f =
      D.integrated b 1 S (liftTest D.reductive f).val t := by
  exact D.integralFunctional_apply b hθ hb (ω := 1) continuous_const (fun _ _ => rfl)
    (fun _ _ => rfl) hs t (liftTest D.reductive f)

private theorem support_lift (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ K : Set A, IsCompact K ∧ ∀ f : restrictions F G, Function.support f.val ⊆ Ω →
      Function.support (liftTest D.reductive f).val ⊆ K := by
  obtain ⟨K,hK,h⟩ := exists_support_fibreLift D.reductive Ω hΩ
  refine ⟨K,hK,?_⟩
  rintro ⟨_,g,rfl⟩ hg
  exact h g.val hg

private theorem lift_average (f : restrictions F G) :
    (fun x : H => GeometricKernel.Adelic.average D.reductive (liftTest D.reductive f).val x.val) =
      f.val := funext (average_liftTest D.reductive f)

include he in
set_option maxHeartbeats 1200000 in
theorem restricted_elliptic (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ K : Set A, IsCompact K ∧ ∃ R : OrbitRepresentatives θ S K,
      (∀ j, Nonempty (normOneOrbitalMeasures (normOneTwist θ) (R.rep j))) ∧
      ∀ (M : ∀ j, normOneOrbitalMeasures (normOneTwist θ) (R.rep j)) (f : restrictions F G),
        Function.support f.val ⊆ Ω →
        (∀ j, (M j).rational Set.univ ≠ ⊤ ∧
          Integrable (twistedOrbitFunction (normOneTwist θ) (normOnePoint (R.rep j)) f.val)
            (M j).orbital) ∧
        ∀ t, D.restrictedFunctional b hθ hb hs t f = ∑ j, (M j).term f.val := by
  obtain ⟨K,hK,hL⟩ := D.support_lift Ω hΩ
  obtain ⟨R,hM,hR⟩ := D.elliptic_orbital_expansion b hθ hb (ω := 1) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) hs he K hK
  refine ⟨K,hK,R,hM,fun M f hf => ?_⟩
  obtain ⟨hi,ht⟩ := hR M (liftTest D.reductive f) (hL f hf)
  refine ⟨fun j => ⟨(hi j).1,?_⟩,fun t => ?_⟩
  · simpa only [ellipticOrbitalFunction_one,D.lift_average] using (hi j).2
  · rw [restrictedFunctional,LinearMap.comp_apply,ht]
    simp only [ellipticOrbitalTerm_one,D.lift_average]

local notation "sel" s => Or.inr (Exists.intro (regularClass s) rfl)

set_option maxHeartbeats 1000000 in
theorem restricted_regular (s : Endoscopy.SimultaneousTransfer.Regular θ)
    (h : D.IsEllipticSelection b (regularClass s).val) :
    Nonempty (normOneOrbitalMeasures (normOneTwist θ) (regularPoint s)) ∧
    ∀ (M : normOneOrbitalMeasures (normOneTwist θ) (regularPoint s)) (f : restrictions F G),
      M.rational Set.univ ≠ ⊤ ∧
      Integrable (twistedOrbitFunction (normOneTwist θ) (normOnePoint (regularPoint s)) f.val)
        M.orbital ∧
      ∀ t, D.restrictedFunctional b hθ hb (sel s) t f = M.term f.val := by
  refine ⟨D.regular_measures b hθ hb s h,fun M f => ?_⟩
  obtain ⟨hv,hi,ht⟩ := D.regular_elliptic_term b hθ hb (ω := 1) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) s h M (liftTest D.reductive f)
  refine ⟨hv,?_,fun t => ?_⟩
  · simpa only [ellipticOrbitalFunction_one,D.lift_average] using hi
  · rw [restrictedFunctional,LinearMap.comp_apply,ht,ellipticOrbitalTerm_one,D.lift_average]

variable (hs₁ : S = Set.univ ∨ ∃ O : Classes (Iso.refl G), S = O.val)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem identity_fixesPair : FixesPair D.i D.ν (Iso.refl G) := by
  simp [FixesPair,Preserves,SubgroupFunctor.comap_id]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem identity_transports : D.identityAction.Transports :=
  (based F G D.reductive D.torus D.i D.maximal D.ν D.generic _ D.identity_fixesPair).2
    D.identityAction

theorem restrictedFunctional_identity :
    D.restrictedFunctional D.identityAction D.identity_fixesPair D.identity_transports hs₁ D.origin =
      normOneEvaluation D.ordinaryExpansion hs₁ := by
  apply LinearMap.ext
  intro f
  change D.continued D.identityAction 1 (Nat.card (Orbit D.identityAction.perm)) S
    (liftTest D.reductive f).val D.origin =
    D.continued D.identityAction 1 D.degree S (liftTest D.reductive f).val D.origin
  rw [identityOrbit_card]

include hs₁ in
set_option maxHeartbeats 1500000 in
theorem ordinary_elliptic (h : D.IsEllipticSelection D.identityAction S)
    (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ K : Set A, IsCompact K ∧ ∃ R : OrbitRepresentatives (Iso.refl G) S K,
      (∀ j, Nonempty (normOneOrbitalMeasures (MonoidHom.id (H)) (R.rep j))) ∧
      ∀ (M : ∀ j, normOneOrbitalMeasures (MonoidHom.id (H)) (R.rep j)) (f : restrictions F G),
        Function.support f.val ⊆ Ω →
        (∀ j, (M j).rational Set.univ ≠ ⊤ ∧
          Integrable (twistedOrbitFunction (MonoidHom.id (H)) (normOnePoint (R.rep j)) f.val)
            (M j).orbital) ∧
        normOneEvaluation D.ordinaryExpansion hs₁ f = ∑ j, ((M j).rational Set.univ).toReal *
          orbitalIntegral (normOnePoint (R.rep j)) (M j).orbital f.val := by
  have e := D.restricted_elliptic D.identityAction D.identity_fixesPair D.identity_transports
    hs₁ h Ω hΩ
  rw [normOneTwist_refl] at e
  obtain ⟨K,hK,R,hM,hR⟩ := e
  refine ⟨K,hK,R,hM,fun M f hf => ⟨(hR M f hf).1,?_⟩⟩
  rw [← restrictedFunctional_identity]
  exact (hR M f hf).2 D.origin

set_option maxHeartbeats 1200000 in
theorem ordinary_regular (s : Endoscopy.SimultaneousTransfer.Regular (Iso.refl G))
    (h : D.IsEllipticSelection D.identityAction (regularClass s).val) :
    Nonempty (normOneOrbitalMeasures (MonoidHom.id (H)) (regularPoint s)) ∧
    ∀ (M : normOneOrbitalMeasures (MonoidHom.id (H)) (regularPoint s)) (f : tests F G),
      M.rational Set.univ ≠ ⊤ ∧
      Integrable (twistedOrbitFunction (MonoidHom.id (H)) (normOnePoint (regularPoint s))
        (restrictTest F G f)) M.orbital ∧
      D.valueOn (regularClass s).val f.val = M.rational.real Set.univ *
        orbitalIntegral (normOnePoint (regularPoint s)) M.orbital (restrictTest F G f) := by
  have e := D.restricted_regular D.identityAction D.identity_fixesPair D.identity_transports s h
  rw [normOneTwist_refl] at e
  refine ⟨e.1,fun M f => ?_⟩
  obtain ⟨hv,hi,ht⟩ := e.2 M ((restrictTest F G).rangeRestrict f)
  refine ⟨hv,hi,?_⟩
  rw [← normOneEvaluation_apply D.ordinaryExpansion (sel s),← restrictedFunctional_identity]
  exact ht D.origin

end Ordinary.Truncation.Data
end Langlands.TraceFormula
