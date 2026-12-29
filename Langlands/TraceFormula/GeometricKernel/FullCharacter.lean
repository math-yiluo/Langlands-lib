import Langlands.TraceFormula.GeometricKernel.FullCentralizer
import Langlands.TraceFormula.GeometricKernel.CentralizerCharacter

/-! # Full centralizer vanishing and descent of the regular height weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration
  GeometricKernel GeometricKernel.Adelic ArthurTruncation TwistedParabolic
  Endoscopy.SimultaneousTransfer BaseChange

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G

namespace GeometricKernel.Adelic

variable (hG : IsConnectedReductive G) (θ : G ≅ G) (d : AdelicGroupPoints.rationalSubgroup F G)
  {R : Type*} [Group R] {ω : AdelicGroupPoints F G →* R}

include hG in
/-- It suffices for this test that the character kill the fixed positive centre. -/
theorem character_fullCentralizer_iff (hU : ∀ u : fixedPositiveCentre θ, ω u.val.val = 1) :
    (∀ a : twistedCentralizer (adelicPointsIso F θ) d.val, ω a.val = 1) ↔
      ∀ a : twistedCentralizer (normOneTwist θ) (normOnePoint d), ω a.val.val = 1 := by
  refine ⟨fun h a => h ⟨a.val.val,(mem_normOneCentralizer θ d a.val).mp a.property⟩,?_⟩
  intro h a
  obtain ⟨p,rfl⟩ := (fullCentralizerProduct hG θ d).surjective a
  rw [fullCentralizerProduct_apply,map_mul,hU,h,one_mul]

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (adelicPointsIso F θ) (Subtype.val (regularPoint s))
local notation "N" => D.flagHeightKernel b hθ hb s

theorem character_flagHeightKernel_full_iff {R : Type*} [CommGroup R] {ω : A →* R}
    (hU : ∀ u : fixedPositiveCentre θ, ω u.val.val = 1) :
    (∀ a ∈ N, ω a.val.val = 1) ↔ ∀ a : B, ω a.val = 1 := by
  rw [D.character_flagHeightKernel_iff b hθ hb s,
    character_fullCentralizer_iff D.reductive θ (regularPoint s) hU]

include hθ hb in
/-- Nontriviality on the full adelic twisted centralizer kills the entire
integrated polynomial of a regular class. -/
theorem integrated_regular_eq_zero_of_fullCentralizer {ω : A →* Circle}
    (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
    (hω : Continuous ω) (hZ : ∀ z ∈ Z, ω z = 1)
    (hne : ¬ ∀ a : B, ω a.val = 1) (f : tests F G) :
    D.integrated b ω (regularClass s).val f.val = 0 := by
  have hU : ∀ u : fixedPositiveCentre θ, ω u.val.val = 1 := fun u => hZ _ u.val.property
  rw [character_fullCentralizer_iff D.reductive θ (regularPoint s) hU] at hne
  exact D.integrated_regular_eq_zero_of_centralizer b hθ hb s hΓ hω hZ hne f

open ArthurParabolicSpaces

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)

theorem FlagMeasures.heightWeight_fullCharacter {ω : A →* Circle}
    (hU : ∀ u : fixedPositiveCentre θ, ω u.val.val = 1) (p : V D.torus) (x : H) :
    L.heightWeight ω p x = if ∀ a : B, ω a.val = 1 then L.heightWeight 1 p x else 0 := by
  rw [character_fullCentralizer_iff D.reductive θ (regularPoint s) hU]
  exact L.heightWeight_character ω p x

/-- The character-free weight is invariant under the entire norm-one centralizer. -/
theorem FlagMeasures.heightWeight_one_mul (p : V D.torus) (a : C) (x : H) :
    L.heightWeight 1 p (a.val * x) = L.heightWeight 1 p x := by
  have hn : ∀ u ∈ N, (1 : A →* Circle) u.val.val = 1 := fun _ _ => rfl
  have := L.right
  simp only [heightWeight,ite_eq_left hn]
  refine Eq.trans ?_ ((L.heights_compatible.right_invariant a).integral_comp
    (rightTranslate (N) a).toMeasurableEquiv.measurableEmbedding (L.heightDensity 1 p x))
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  obtain ⟨c,rfl⟩ := Quotient.exists_rep q
  change L.heightDensity 1 p (a.val * x) (leftQuotientMap (N) c) =
    L.heightDensity 1 p x (leftQuotientMap (N) (c * a))
  rw [L.heightDensity_mk hn,L.heightDensity_mk hn]
  simp only [MonoidHom.one_apply,Subgroup.coe_mul,mul_assoc]

/-- Character-free weight on the full orbit, constant in the moving central coordinate. -/
def FlagMeasures.fullHeightWeight (p : V D.torus) (q : LeftQuotient (B)) : ℂ :=
  L.heightWeight 1 p ((fullOrbitProduct D.reductive θ (regularPoint s)).symm q).2.out

theorem FlagMeasures.fullHeightWeight_mk (p : V D.torus) (z : Z) (x : H) :
    L.fullHeightWeight p (leftQuotientMap (B) (z.val * x.val)) = L.heightWeight 1 p x := by
  unfold fullHeightWeight
  rw [show leftQuotientMap (B) (z.val * x.val) = _ from
    (fullOrbitProduct_mk D.reductive θ (regularPoint s) z x).symm, Homeomorph.symm_apply_apply]
  exact LeftCosetSpace.apply_out_mk (C) (f := L.heightWeight 1 p)
    (fun c hc => L.heightWeight_one_mul p ⟨c,hc⟩) x

end Ordinary.Truncation.Data

end Langlands.TraceFormula
