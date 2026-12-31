import Langlands.TraceFormula.GeometricKernel.RegularElliptic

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

open TwistedParabolic.OrbitCones

local notation "a₁" => rankOneCuts D b hθ hb s m S
local notation "ω₁" => orbitWeight D.reductive D.maximal D.reflections b.perm default
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

include P in
omit [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)] in
set_option maxHeartbeats 1200000 in
/-- The signed weight has compact support even at shallow parameters.
There are no further constant walls. -/
theorem RankOnePair.support_subset (p : V D.torus) (x : H) :
    Function.support (D.parameterDensity b s m S 1 p x) ⊆
      P.coord.symm '' Set.uIcc ((a₁ p x).lowerEnd P) ((a₁ p x).level P.right) := by
  rw [D.parameterDensity_one_eq_facetWeight b hθ hb]
  let a := a₁ p x
  intro v hv
  refine ⟨P.coord v,?_,P.coord.symm_apply_apply v⟩
  change a.linear P.right v ∈ Set.uIcc (a.lowerEnd P) (a.level P.right)
  change a.facetWeight v ≠ 0 at hv
  have hleft : P.left ∈ a.positive v ↔ a.linear P.right v < a.lowerEnd P := by
    change a.level P.left < (a₁ 0 1).linear P.left v ↔
      (a₁ 0 1).linear P.right v < a.level P.left / (a₁ 0 1).linear P.left P.axis
    rw [lt_div_iff_of_neg P.left_neg,← P.linear_eq P.left v]
  have hright : P.right ∈ a.positive v ↔ a.level P.right < a.linear P.right v := Iff.rfl
  change min _ _ ≤ _ ∧ _ ≤ max _ _
  constructor
  · by_contra! h
    obtain ⟨hl,hr⟩ := lt_min_iff.mp h
    have he : a.positive v = {P.left} := by
      ext i
      rcases P.exhaust i with rfl | rfl
      · simp [hright,P.distinct,not_lt.mpr hr.le]
      · simp [hleft,hl]
    exact hv (by simp [AffineCuts.facetWeight,he])
  · by_contra! h
    obtain ⟨hl,hr⟩ := max_lt_iff.mp h
    have he : a.positive v = {P.right} := by
      ext i
      rcases P.exhaust i with rfl | rfl
      · simp [hright,hr]
      · simp [hleft,P.distinct.symm,not_lt.mpr hl.le]
    exact hv (by simp [AffineCuts.facetWeight,he])

theorem FlagMeasures.heightWeight_rankOne (p : V D.torus) (x : H) :
    L.heightWeight 1 p x = (L.rankOneLength m S P p x : ℂ) :=
  L.heightWeight_eq_rankOneLength m S P p x (isCompact_uIcc.image P.coord.symm.continuous)
    (RankOnePair.support_subset m S P p x)

variable (D b) in
/-- A canonical displacement whose unique orbit weight is one. -/
def rankOneUnit : V D.torus := (D.fixedLift b ∅ (fun _ => 1)).val

variable (D b) in
omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem orbitWeight_rankOneUnit : ω₁ (D.rankOneUnit b) = 1 := by
  have h : project D.reductive D.maximal D.reflections b.perm ∅ (D.rankOneUnit b) =
      (fun _ => 1) := (D.fixedLift b ∅).symm_apply_apply _
  exact congrFun h ⟨default,by simp⟩

variable (D b s M) in
/-- Real increment of the rational centralizer weight per unit orbit weight.
It uses only the original orbital measures. -/
def regularSlope : ℝ :=
  (weight (D.rankOneUnit b) (regularPoint s) 1 M 1 - weight 0 (regularPoint s) 1 M 1).re

set_option maxHeartbeats 1200000 in
theorem FlagMeasures.regularSlope_eq :
    D.regularSlope b s M = L.covolume * L.rankOneSlope m S P := by
  unfold regularSlope
  rw [← zero_add (D.rankOneUnit b),L.centralizerFlagWeight_eq (ω := 1) continuous_const
    (fun _ _ => rfl), L.centralizerFlagWeight_eq (ω := 1) continuous_const (fun _ _ => rfl),
    L.heightWeight_rankOne m S P,L.heightWeight_rankOne m S P,L.rankOneLength_add m S P,
    D.orbitWeight_rankOneUnit,mul_one,← mul_sub,← Complex.ofReal_sub,add_sub_cancel_left,
    ← Complex.ofReal_mul,Complex.ofReal_re]

variable (D b hθ hb s M) in
include hθ hb in
set_option maxHeartbeats 1200000 in
theorem regularSlope_dichotomy :
    (D.IsEllipticSelection b (regularClass s).val ∧ D.regularSlope b s M = 0) ∨
    (¬ D.IsEllipticSelection b (regularClass s).val ∧ 0 < D.regularSlope b s M) := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  by_cases he : D.IsEllipticSelection b (regularClass s).val
  · refine .inl ⟨he,?_⟩
    unfold regularSlope
    simp only [L.centralizerFlagWeight_eq (ω := 1) continuous_const (fun _ _ => rfl),
      L.covolume_mul_heightWeight_elliptic he,sub_self,Complex.zero_re]
  refine .inr ⟨he,?_⟩
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  have : Nontrivial (centralizerParameter s m) := not_subsingleton_iff_nontrivial.mp
    (mt (D.regular_elliptic_iff_subsingleton b hθ hb s m).mpr he)
  obtain ⟨P⟩ := D.nonempty_rankOnePair b hθ hb s m S
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  rw [L.regularSlope_eq m S P]
  exact mul_pos L.covolume_pos (L.rankOneSlope_pos m S P)

variable (D b hθ hb s M) in
include hθ hb in
set_option maxHeartbeats 1400000 in
/-- Displacement of the centralizer integral before removing the
covolume. The coefficient is independent of the norm-one argument. -/
theorem centralizerFlagWeight_rankOne_add (p u : V D.torus) (x : H) :
    weight (p + u) (regularPoint s) 1 M x = weight p (regularPoint s) 1 M x +
      (D.regularSlope b s M : ℂ) * ω₁ u := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  simp only [L.centralizerFlagWeight_eq (ω := 1) continuous_const (fun _ _ => rfl)]
  rcases D.regularSlope_dichotomy b hθ hb s M with ⟨he,h⟩ | ⟨he,_⟩
  · simp [L.covolume_mul_heightWeight_elliptic he,h]
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  have : Nontrivial (centralizerParameter s m) := not_subsingleton_iff_nontrivial.mp
    (mt (D.regular_elliptic_iff_subsingleton b hθ hb s m).mpr he)
  obtain ⟨P⟩ := D.nonempty_rankOnePair b hθ hb s m S
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  rw [L.regularSlope_eq m S P,L.heightWeight_rankOne m S P,L.heightWeight_rankOne m S P,
    L.rankOneLength_add m S P]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,mul_add,mul_assoc]

end Langlands.TraceFormula.Ordinary.Truncation.Data
