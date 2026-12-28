import Langlands.TraceFormula.GeometricKernel.FlagVolume

/-! # Regular orbital expansion on the quotient by the kernel of flag heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "N" => D.flagHeightKernel b hθ hb s
local notation "j₀" => regularCentralizerInclusion s
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "density" => centralizerFlagDensity D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

open scoped Classical
open ArthurParabolicSpaces

local notation "orb" => flagOrbitalFunction D.reductive D.maximal D.reflections b D.iwasawa
  D.restriction
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "λ₀" => flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
  D.restriction hb hθ s
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  {ω : AdelicGroupPoints F G →* Circle}
  (hN : ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1)

include hN in
/-- Evaluation at any representative of the height class. -/
theorem FlagMeasures.heightDensity_mk (p : V D.torus) (x : H) (a : C) :
    L.heightDensity ω p x (leftQuotientMap (N) a) =
      (ω a.val.val : ℂ) * W p (regularPoint s).val (a.val.val * x.val) := by
  exact LeftCosetSpace.apply_out_mk (N) (f := fun c : C =>
    (ω c.val.val : ℂ) * W p (regularPoint s).val (c.val * x).val)
    (fun u hu => heightDensity_invariant hN p x ⟨u,hu⟩) a

include hN in
set_option maxHeartbeats 800000 in
/-- The signed affine cones defining the weight on the height quotient. -/
theorem FlagMeasures.heightDensity_affine (p : V D.torus) (x : H) (a : C) :
    L.heightDensity ω p x (leftQuotientMap (N) a) =
    letI := indices D.reductive D.maximal b.perm
    (ω a.val.val : ℂ) * ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑' q : incidentFlags b I s,
        (strict b.perm I (λ₀ I q (j₀ a) + L₀ I (ht (t₀ I q * x.val) - p)) : ℂ) := by
  rw [L.heightDensity_mk hN]
  exact congrArg ((ω a.val.val : ℂ) * ·) (flagWeight_centralizer D.reductive D.maximal D.generic
    D.reflections b D.iwasawa D.restriction hb hθ s (j₀ a) x.val p)

/-- Character integral on the height quotient, with the zero contribution
from characters nontrivial on the kernel. -/
def FlagMeasures.heightWeight (ω : A →* Circle) (p : V D.torus) (x : H) : ℂ :=
  if ∀ a ∈ N, ω a.val.val = 1 then ∫ q, L.heightDensity ω p x q ∂L.heights else 0

/-- Orbital integrand after the rational covolume has been separated. -/
def FlagMeasures.heightOrbitalFunction (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (q : LeftQuotient (C)) : ℂ :=
  L.heightWeight ω p q.out * orbitSummand D.reductive θ ω f (regularPoint s).val q.out.val

/-- The regular orbital term, with covolume and height integral separated. -/
def FlagMeasures.heightOrbital (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (L.covolume : ℂ) * ∫ q, L.heightOrbitalFunction ω f p q ∂M.orbital

variable (hω : Continuous ω) (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)

include hω hΓ in
theorem FlagMeasures.centralizerFlagWeight_eq (p : V D.torus) (x : H) :
    weight p (regularPoint s) ω M x = (L.covolume : ℂ) * L.heightWeight ω p x := by
  unfold heightWeight
  split_ifs with h
  · exact (L.integral_heightDensity hω h p x).2
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h
    rw [mul_zero]
    exact D.centralizerFlagWeight_eq_zero b hθ hb s hΓ ha ha' M x p

include hω hΓ in
theorem FlagMeasures.flagOrbitalFunction_eq (f : A → ℂ) (p : V D.torus) :
    orb p (regularPoint s) ω f M = fun q => (L.covolume : ℂ) * L.heightOrbitalFunction ω f p q := by
  funext q
  change weight p (regularPoint s) ω M q.out *
    orbitSummand D.reductive θ ω f (regularPoint s).val q.out.val = _
  rw [L.centralizerFlagWeight_eq hω hΓ,mul_assoc]
  rfl

include hω hΓ in
/-- The product of the height weight with the orbital summand is independent
of the representative on the outer quotient. -/
theorem FlagMeasures.heightOrbitalFunction_mk (f : A → ℂ) (p : V D.torus) (x : H) :
    L.heightOrbitalFunction ω f p (leftQuotientMap (C) x) =
      L.heightWeight ω p x * orbitSummand D.reductive θ ω f (regularPoint s).val x.val := by
  apply mul_left_cancel₀ (show (L.covolume : ℂ) ≠ 0 by exact_mod_cast L.covolume_pos.ne')
  rw [← mul_assoc,← L.centralizerFlagWeight_eq hω hΓ,← flagOrbitalFunction_mk D.reductive
    D.maximal D.generic D.reflections b D.iwasawa D.restriction p (regularPoint s) ω f M hb hΓ,
    L.flagOrbitalFunction_eq hω hΓ]

include hω hΓ in
theorem FlagMeasures.heightOrbital_eq (f : A → ℂ) (p : V D.torus) :
    L.heightOrbital ω f p = D.regularFlagOrbital b ω s M f p := by
  unfold heightOrbital regularFlagOrbital flagOrbitalTerm
  rw [L.flagOrbitalFunction_eq hω hΓ,integral_const_mul]

variable (D b hθ hb) in
include hθ hb in
set_option maxHeartbeats 1400000 in
/-- A common chamber for absolute convergence and the height orbital
formula for every regular class and all the compatible measures. -/
theorem integrated_regularHeightOrbital :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M) (f : tests F G),
    ((∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1) →
      ∀ x : H, Integrable (L.heightDensity ω p x) L.heights) ∧
    Integrable (L.heightOrbitalFunction ω f.val p) M.orbital ∧
    D.integrated b ω (regularClass s).val f.val p = L.heightOrbital ω f.val p := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlagOrbital b hθ hb
  refine ⟨c,?_⟩
  intro p hp ω hω hΓ hZ s M L f
  obtain ⟨hinner,houter,he⟩ := hc p hp ω hω hΓ hZ s M f
  refine ⟨fun hn x => (L.integral_heightDensity hω hn p x).1.mp (hinner x),?_,
    he.trans (L.heightOrbital_eq hω hΓ f.val p).symm⟩
  rw [L.flagOrbitalFunction_eq hω hΓ] at houter
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (L.covolume : ℂ) ≠ 0 by exact_mod_cast L.covolume_pos.ne')) _).mp houter

include hω hΓ in
/-- The polynomial obtained from the height integral is independent of
both measure decompositions. -/
theorem FlagMeasures.heightOrbital_continues (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (f : tests F G) :
    D.chamber.Continues (Nat.card (Orbit b.perm)) (L.heightOrbital ω f.val)
      (D.integrated b ω (regularClass s).val f.val) := by
  rw [funext (L.heightOrbital_eq hω hΓ f.val)]
  exact D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M f

end Langlands.TraceFormula.Ordinary.Truncation.Data
