import Langlands.Stabilization.TwistedElliptic.AmbientApproximation

/-! # Localization and measures for orbital Poisson summation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Adelic Kappa

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

namespace Kappa.Poisson

variable (p : EllipticPoint hG θ) (R : Resolution p)

abbrev Kernel := RationalKernel hG θ p.val

/-- The adelic pointed set, as the quotient by actual right translations. -/
def D := Quot (fun c c' : Space p => ∃ g, c.IsTranslate g c')

def orbit : Space p → D p := Quot.mk _

def relative (c : Space p) : R.ClassH0 := R.tori.projection.onH0 (ab p R c)

/-- The obstruction descends to orbits because translation changes the class by an
ambient image. -/
def obstruction (ha : R.Abelianization) : D p → R.E :=
  Quot.lift (fun c => QuotientGroup.mk' R.ambientToClasses.range (relative p R c)) (by
    intro c c' h
    obtain ⟨g, hg⟩ := h
    obtain ⟨a, ha'⟩ := ha.2.2.1
    have hz : R.HasAb c (ab p R c) := Classical.epsilon_spec (ha.2.1 c).exists
    have hx := ha.2.2.2.2 _ _ _ _ _ hg hz ((ha' g (a g)).mpr rfl)
    unfold relative
    rw [ab_eq p R ha hx, map_mul, map_mul]
    have ho : QuotientGroup.mk' R.ambientToClasses.range
        (R.tori.projection.onH0 (R.fromAmbient.onH0 (a g))) = 1 :=
      QuotientGroup.eq_one_iff _ |>.mpr ⟨a g, rfl⟩
    rw [ho]
    exact (mul_one (QuotientGroup.mk' R.ambientToClasses.range (relative p R c))).symm)

abbrev Neutral (ha : R.Abelianization) := {d : D p // obstruction p R ha d = 1}

/-- The locally trivial part of the rational kernel. -/
abbrev B := {k : Kernel p // IsLocallyTrivial k.val}

def b := Nat.card (B p)

variable (r : Kernel p → EllipticPoint hG θ)

/-- Diagonal transporters at the prescribed rational endpoints, together with
properties of their orbits and projected classes. -/
structure Localization (l : Kernel p → Space p) : Prop where
  diagonalPoint : ∀ k, ∃ x : Geom G, TwistedElliptic.endpoint θ p.val x = geometricPoint (r k).val ∧
    HasInvariant hG θ p.val x k ∧
    diagonal G x ∈ (l k).sections _ (AdelicPair.scalarExtension F)
  endpoint : ∀ k, (l k).HasEndpoint θ p.val (adelicPoint (r k).val)
  translate : ∀ k g c, (l k).IsTranslate g c →
    c.HasEndpoint θ p.val (adelicEndpoint θ (r k).val g)
  stabilizer : ∀ k g, (l k).IsTranslate g (l k) ↔ g ∈ adelicImage (stableι hG θ (r k).val)
  principal : ∀ k, relative p R (l k) = 1

variable (ha : R.Abelianization) (l : Kernel p → Space p)

/-- Exactness at the adelic orbit set and the sizes of the twisted fibres. -/
structure Exact : Prop where
  image : ∀ d, obstruction p R ha d = 1 ↔ ∃ k, orbit p (l k) = d
  twist : ∀ k, Finite (B (r k)) ∧ Nonempty ({j // orbit p (l j) = orbit p (l k)} ≃ B (r k))

abbrev Haar := @Measure R.E (borel _)

variable (dx : Volume p) (M : EllipticMeasures hG θ)

abbrev Fibres := D p → @Measure (Space p) (@borel _ dx.topology)

def piece (ν : Fibres p dx) (φ : Space p → ℂ) (d : D p) : ℂ :=
  letI := dx.topology
  letI := borel (Space p)
  ∫ c, φ c ∂ν d

def density (ν : Fibres p dx) (φ : Space p → ℂ) (e : R.E) : ℂ :=
  ∑' d : {d // obstruction p R ha d = e}, piece p dx ν φ d.val

/-- The measure on a rational orbit comes from the quotient normalized by `M`. -/
def RationalMeasures (ν : Fibres p dx) : Prop :=
  letI := dx.topology
  letI := borel (Space p)
  ∀ k, letI := borel (RationalOrbit (r k))
       ∃ y : RationalOrbit (r k) → Space p,
         (∀ g, (l k).IsTranslate g (y (toOrbit (stableι hG θ (r k).val) g))) ∧
         MeasurableEmbedding y ∧ ν (orbit p (l k)) = (M.dq (r k)).map y

/-- Integration along the obstruction map, with counting on each discrete
obstruction fibre of the orbit set. Continuity fixes the value at the identity. -/
def Compatible (de : Haar p R) (ν : Fibres p dx) : Prop :=
  letI := dx.topology
  letI := borel (Space p)
  letI := borel R.E
  de.IsHaarMeasure ∧ RationalMeasures p r l dx M ν ∧
  (∀ d, ∀ᵐ c ∂ν d, orbit p c = d) ∧
  ∀ φ : Space p → ℂ, Continuous φ → HasCompactSupport φ →
    Continuous (density p R ha dx ν φ) ∧
    (∀ e, (Function.support (fun d : {d // obstruction p R ha d = e} =>
      piece p dx ν φ d.val)).Finite) ∧
    ∀ w : R.E → ℂ, Continuous w →
      (∫ c, w (obstruction p R ha (orbit p c)) * φ c ∂dx.measure) =
        ∫ e, w e * density p R ha dx ν φ e ∂de

/-- The smooth averaged tests give densities with open periods. -/
def SmoothDensity (ν : Fibres p dx) : Prop :=
  ∀ (κ : R.K) (f : Test G), IsTest hG f →
    ∃ U : OpenSubgroup R.E, ∀ e, ∀ u ∈ U,
      density p R ha dx ν (integrand p R κ (fixedAverage M.dz f)) (u * e) =
      density p R ha dx ν (integrand p R κ (fixedAverage M.dz f)) e

end Kappa.Poisson

open Kappa.Poisson

/-- Labesse (2001), Lemma 3.8 with twisting of each rational fibre. -/
def PoissonOrbitExactnessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p) (ha : R.Abelianization)
      (r : Kernel p → EllipticPoint hG θ), (∀ k, Represents hG θ p.val k (r k).val) →
      ∃ l, Localization p R r l ∧ Exact p R r ha l

/-- Character descent and extension from the image of the full ambient map. -/
def PoissonMatchingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p), R.Abelianization → R.CharacterProperties →
    ∀ (ω : Character G), TrivialOnRational ω →
      (∀ g z, R.HasAmbientAb g z → R.ambientToClasses z = 1 → ω g = 1) →
      Nonempty (Matching p R ω)

/-- A character detecting the kernel acts nontrivially on the transporters of
a rational localization fibre whenever the stabilizer convention allows a contribution. -/
def PoissonTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p) (ha : R.Abelianization)
      (r : Kernel p → EllipticPoint hG θ) (l : Kernel p → Space p),
    Localization p R r l → Exact p R r ha l → ∀ (ω : Character G), TrivialOnRational ω →
    ∀ g z, R.HasAmbientAb g z → R.ambientToClasses z = 1 → ω g ≠ 1 →
    ∀ d : Neutral p R ha, let A := {k // orbit p (l k) = d.val}
      (∀ k : A, ¬TrivialOnStable ω (r k.val)) ∨
      ∃ w : Circle, w ≠ 1 ∧ ∃ σ : Equiv.Perm A, ∀ k : A,
        TrivialOnStable ω (r k.val) ∧
        ∃ u, (l (σ k).val).IsTranslate u (l k.val) ∧ ω u = w

/-- Measure compatibility for the original group and smoothness in the obstruction variable. -/
def PoissonDisintegrationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p) (ha : R.Abelianization),
    R.CharacterProperties → ∀ (r : Kernel p → EllipticPoint hG θ) (l : Kernel p → Space p),
    Localization p R r l → Exact p R r ha l → ∀ dx : Volume p, IsCosetTamagawa dx → dx.Regular →
    ∀ M : EllipticMeasures hG θ, ∃ de ν,
      Compatible p R r ha l dx M de ν ∧ SmoothDensity p R ha dx M ν ∧
      letI := dx.topology
      ∀ C : Set (Space p), IsCompact C →
        {d : Neutral p R ha | ∃ c ∈ C, orbit p c = d.val}.Finite

/-- Labesse (2001), Proposition 3.7 at every rational twist, for the compatible Haar measure. -/
def PoissonVolumeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (R : Resolution p) (ha : R.Abelianization),
    R.CharacterProperties → ∀ (r : Kernel p → EllipticPoint hG θ) (l : Kernel p → Space p),
    Localization p R r l → Exact p R r ha l → ∀ dx : Volume p, IsCosetTamagawa dx →
    ∀ (M : EllipticMeasures hG θ) (t : ℝ), IsCovolume M.dg t → ∀ de ν,
    Compatible p R r ha l dx M de ν → ∀ k,
      de.real Set.univ * t = M.tau (r k) * b (r k) * R.d

/-- Reduction of the full signed identity, with detection and unconditional sums. -/
def OrbitalPoissonReductionStatement : Prop :=
  AmbientClassApproximationStatement.{u} → AdelicAbelianizationStatement.{u} →
  EndoscopicCharacterStatement.{u} → EllipticIndexStatement.{u} →
  HomogeneousMeasureStatement.{u} → OrbitalSignStatement.{u} → KappaOrbitalStatement.{u} →
  PoissonOrbitExactnessStatement.{u} → PoissonMatchingStatement.{u} →
  PoissonTransportStatement.{u} → PoissonDisintegrationStatement.{u} →
  PoissonVolumeStatement.{u} → OrbitalPoissonStatement.{u}

end Langlands.Stabilization.TwistedElliptic
