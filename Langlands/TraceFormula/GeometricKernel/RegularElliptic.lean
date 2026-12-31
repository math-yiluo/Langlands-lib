import Langlands.TraceFormula.GeometricKernel.RankOneClasses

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

local notation "O₀" => fun I => regularLeviClasses b I s
local notation "W" => LeviWall D b s
local notation "ell" => IsEllipticSelection D b (Subtype.val (regularClass s))
local notation "w₀" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction

section
variable (D b hθ hb s)

include hθ hb in
set_option maxHeartbeats 1300000 in
/-- A regular class meets a proper standard twisted parabolic if and only
if there is a rational Levi wall. -/
theorem regular_elliptic_iff_no_wall : (ell) ↔ IsEmpty (W) := by
  constructor
  · intro he
    refine ⟨fun ⟨I,o,r⟩ => ?_⟩
    obtain ⟨x,⟨hx,hs⟩,_⟩ := o.property
    have hI : I ≠ Set.univ := Set.nonempty_compl.mp ⟨r.val,r.property⟩
    exact Set.disjoint_left.mp (he I hI) hs (levi_le_parabolic D.i D.ν (roots b.perm I) hx)
  intro hw I hI
  apply Set.disjoint_left.mpr
  intro x hs hx
  obtain ⟨r,hr⟩ := Set.nonempty_compl.mpr hI
  obtain ⟨u,hu,_⟩ := existsUnique_regularLeviConjugator D.reductive D.maximal D.generic
    b hb I hθ s hx hs
  have hΓ : principal F G u.val ∈ Γ := mem_rationalSubgroup_iff_principal.mpr ⟨_,rfl⟩
  have hstab := (D.coarse_stability b hθ hb (Or.inr ⟨regularClass s,rfl⟩)).2
    _ (inv_mem hΓ) _ (parabolic_le_rational D.i D.ν (roots b.perm I) hx)
  rw [inv_inv,map_inv] at hstab
  exact hw.false ⟨I,⟨_,_,⟨hu,hstab.mpr hs⟩,rfl⟩,⟨r,hr⟩⟩

include hθ hb in
/-- Ellipticity is equivalent to vanishing of the relative logarithm space. -/
theorem regular_elliptic_iff_subsingleton (m : RegularModel θ s.val) :
    (ell) ↔ Subsingleton (centralizerParameter s m) := by
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  rw [D.regular_elliptic_iff_no_wall b hθ hb s,← not_nonempty_iff,
    D.nonempty_leviWall_iff b hθ hb s m S,not_nontrivial_iff_subsingleton]

include hθ hb in
theorem regular_elliptic_iff_no_minimal [Unique (Orbit b.perm)] :
    (ell) ↔ IsEmpty (O₀ ∅) := by
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  rw [D.regular_elliptic_iff_subsingleton b hθ hb s m,← not_nonempty_iff,
    D.nonempty_minimalClass_iff b hθ hb s m S,not_nontrivial_iff_subsingleton]

include hθ hb in
set_option maxHeartbeats 1300000 in
theorem flagWeight_regular_elliptic (he : ell) (p : V D.torus) (x : A) :
    w₀ p (d) x = 1 := by
  let := indices D.reductive D.maximal b.perm
  let := D.leviClassFintype b hθ hb s
  have hw := (D.regular_elliptic_iff_no_wall b hθ hb s).mp he
  rw [D.flagWeight_eq_regularLeviSum b hθ hb s p x, regularLeviSum,Finset.sum_eq_single Set.univ]
  · have hc := D.card_leviClasses_univ b hθ hb s
    rw [Nat.card_eq_fintype_card] at hc
    have h (o : O₀ Set.univ) : D.leviCutoff b s Set.univ p x o = 1 := by
      obtain ⟨q,rfl⟩ := (flagLeviClassEquiv D.reductive D.maximal D.generic b hb Set.univ hθ s).surjective o
      rw [D.leviCutoff_flagLeviClass b hθ hb]
      simp only [RankOne.tauHat_univ]
    simp [h,exponent,hc]
  · intro I _ hI
    obtain ⟨r,hr⟩ := Set.nonempty_compl.mpr hI
    have : IsEmpty (O₀ I) := ⟨fun o => hw.false ⟨I,o,⟨r,hr⟩⟩⟩
    simp
  · simp
end

set_option maxHeartbeats 1100000 in
theorem FlagMeasures.covolume_mul_heightWeight_elliptic (he : ell) (p : V D.torus) (x : H) :
    (L.covolume : ℂ) * L.heightWeight 1 p x = ((M.rational Set.univ).toReal : ℂ) := by
  rw [← L.centralizerFlagWeight_eq (ω := 1) continuous_const (fun _ _ => rfl)]
  simp [centralizerFlagWeight,fiberWeight,D.flagWeight_regular_elliptic b hθ hb s he,
    Measure.real]

section
variable (D s)

/-- Unweighted regular integrand on the full adelic quotient. -/
def regularOrbitFunction
    (ω : A →* Circle) (f : A → ℂ) (q : LeftQuotient (B)) : ℂ :=
  if ∀ a : B, ω a.val = 1 then
    (ω q.out : ℂ) * T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)
  else 0

/-- The unweighted integral, including the moving centre Jacobian but
without a rational centralizer covolume. -/
def regularOrbitIntegral
    (M : OrbitalMeasures θ (regularPoint s)) (ω : A →* Circle) (f : A → ℂ) : ℂ :=
  (j : ℂ) * ∫ q, D.regularOrbitFunction s T ω f q ∂T.fullOrbitMeasure M

theorem regularOrbitFunction_mk (ω : A →* Circle) (f : A → ℂ) (x : A) :
    D.regularOrbitFunction s T ω f (leftQuotientMap (B) x) =
    if ∀ a : B, ω a.val = 1 then
      (ω x : ℂ) * T.fixedAverage f (x⁻¹ * (d) * (τ) x)
    else 0 := by
  unfold regularOrbitFunction
  split
  · rename_i ht
    apply LeftCosetSpace.apply_out_mk (B) (f := fun y =>
      (ω y : ℂ) * T.fixedAverage f (y⁻¹ * (d) * (τ) y))
    intro a ha y
    rw [map_mul,show ω a = 1 from ht ⟨a,ha⟩,one_mul,twistedConj_left_mul (τ) (d) ⟨a,ha⟩ y]
  · rfl
end

theorem FlagMeasures.fullOrbitalFunction_elliptic (he : ell) (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) :
    (L.covolume : ℂ) * L.fullOrbitalFunction T ω f p q =
      ((M.rational Set.univ).toReal : ℂ) * D.regularOrbitFunction s T ω f q := by
  unfold fullOrbitalFunction fullHeightWeight regularOrbitFunction
  split
  · rw [← mul_assoc,← mul_assoc,L.covolume_mul_heightWeight_elliptic he,mul_assoc]
  · simp

variable (D b hθ hb s M) in
include hθ hb in
set_option maxHeartbeats 1900000 in
/-- For an elliptic regular class the full quotient gives a single
absolutely convergent unweighted orbital integral at every parameter. -/
theorem integrated_regularElliptic (he : ell) {ω : A →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (hZ : ∀ a ∈ Z, ω a = 1) (hr : SplitRegular θ)
    (f : tests F G) :
    M.rational Set.univ ≠ ⊤ ∧
    Integrable (D.regularOrbitFunction s T ω f.val) (T.fullOrbitMeasure M) ∧
    ∀ p, D.integrated b ω (regularClass s).val f.val p =
      ((M.rational Set.univ).toReal : ℂ) * D.regularOrbitIntegral s T M ω f.val := by
  obtain ⟨hfin,_,hconst⟩ := D.regular_elliptic_term b hθ hb hω hΓ hZ s he M f
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  obtain ⟨c,hc⟩ := D.integrated_regularFullOrbital b hθ hb hr
  obtain ⟨u,hu⟩ := D.chamber.exists_step c 0
  let p : V D.torus := 0 + (0 + 1 : ℕ) • u
  obtain ⟨hi,hp⟩ := hc p (hu 0) ω hω hΓ hZ s M L T f
  let v := (M.rational Set.univ).toReal
  have hv : 0 < v := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr M.rational_compatible.nonzero) hfin
  have hmul : (fun q => (L.covolume : ℂ) * L.fullOrbitalFunction T ω f.val p q) =
      fun q => (v : ℂ) * D.regularOrbitFunction s T ω f.val q :=
    funext (L.fullOrbitalFunction_elliptic T he ω f.val p)
  refine ⟨hfin,?_,?_⟩
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (show (v : ℂ) ≠ 0 by exact_mod_cast hv.ne')) _).mp
    rw [← hmul]
    exact hi.const_mul _
  intro t
  have ht := (hconst t).trans (hconst p).symm
  simp only [integralFunctional_apply] at ht
  rw [ht,hp,FlagMeasures.fullOrbital,← integral_const_mul,hmul,integral_const_mul,
    regularOrbitIntegral,mul_left_comm]

end Langlands.TraceFormula.Ordinary.Truncation.Data
