import Langlands.Stabilization.TwistedElliptic.EndoscopicPartition

/-! # Test functions and stable orbital integrals on the endoscopic central form -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 Adelic Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)

/-- Adelic points of the central form by descent, with the central twist on the right. -/
abbrev APoints := {y : WidePoints A.M.group // ∀ σ : Gal F,
  action A.M.group σ y = y * diagonal A.M.group (A.M.z D σ)}

def diagonalPoint (p : A.M.FPoints D) : A.APoints D := by
  refine ⟨diagonal A.M.group p.val,fun σ => ?_⟩
  rw [action_diagonal, ← map_mul]
  apply congrArg (diagonal A.M.group)
  change σ • p.val = p.val * A.M.z D σ
  have hp : (A.M.z D σ)⁻¹ * (σ • p.val) = p.val := p.property σ
  exact (inv_mul_eq_iff_eq_mul.mp hp).trans (commute_of_mem_center (A.M.z_central D σ) _).eq

/-- Coordinates $g y$ at an adelic origin $y$. -/
def chart (y : A.APoints D) (g : AdelicGroupPoints F A.M.group) : A.APoints D := by
  refine ⟨extend A.M.group g * y.val,fun σ => ?_⟩
  rw [map_mul, action_extend, y.property, mul_assoc]

theorem chart_mul (y : A.APoints D) (g h : AdelicGroupPoints F A.M.group) :
    A.chart D (A.chart D y h) g = A.chart D y (g * h) := by
  apply Subtype.ext
  change _ * (_ * _) = extend A.M.group (g * h) * y.val
  rw [map_mul, mul_assoc]

abbrev FunctionSpace := A.APoints D → ℂ

def TestFunction (f : A.FunctionSpace D) : Prop :=
  ∀ y : A.APoints D, IsTest A.M.reductive (f ∘ A.chart D y)

def average (dz : SplitMeasure A.M.group) (f : A.FunctionSpace D) : A.FunctionSpace D :=
  fun y => ∫ z : positiveCentre A.M.group, f (A.chart D y z.val) ∂dz

def pull (p : A.M.FPoints D) (f : A.FunctionSpace D) : Test A.M.group :=
  f ∘ A.chart D (A.diagonalPoint D p)

theorem pull_average (p : A.M.FPoints D) (dz : SplitMeasure A.M.group) (f : A.FunctionSpace D)
    (g : AdelicGroupPoints F A.M.group) :
    A.pull D p (A.average D dz f) g = ∫ z : positiveCentre A.M.group, A.pull D p f (z.val * g) ∂dz := by
  simp only [pull, Function.comp_apply, average, chart_mul]

/-- The rational adjoint automorphism at an elliptic point of the central form. -/
structure Origin (p : A.M.FPoints D) where
  φ : A.M.group ≅ A.M.group
  adjoint : ∀ x, onPoints φ.hom x = p.val * x * p.val⁻¹
  elliptic : IsElliptic A.M.reductive φ 1
  regular : SplitRegular φ

/-- A chart with the normalized measure on the homogeneous space. -/
structure OrbitalData (p : A.M.FPoints D) where
  origin : A.Origin D p
  R : Kappa.Resolution (⟨1,origin.elliptic⟩ : EllipticPoint A.M.reductive origin.φ)
  dx : Kappa.Volume (⟨1,origin.elliptic⟩ : EllipticPoint A.M.reductive origin.φ)
  normalized : IsCosetTamagawa dx

theorem orbitalData_exists (hm : HomogeneousMeasureStatement.{u}) (p : A.M.FPoints D)
    (o : A.Origin D p) : Nonempty (A.OrbitalData D p) := by
  obtain ⟨N⟩ := StableMeasures.exists_of_measures hm A.M.reductive o.φ
  let t : EllipticPoint A.M.reductive o.φ := ⟨1,o.elliptic⟩
  exact ⟨⟨o,N.resolution t,N.dx t,N.normalized t⟩⟩

namespace OrbitalData

variable {A D} {p : A.M.FPoints D} (m : A.OrbitalData D p)

abbrev unitPoint : EllipticPoint A.M.reductive m.origin.φ := ⟨1,m.origin.elliptic⟩

/-- Stable orbital integral with the trivial endoscopic character. -/
def orbital (f : A.FunctionSpace D) : ℂ := Kappa.orbital m.unitPoint m.R m.dx 1 (A.pull D p f)

def Good (f : A.FunctionSpace D) : Prop := Kappa.Good m.unitPoint m.R m.dx 1 (A.pull D p f)

theorem good (hk : KappaOrbitalStatement.{u}) {f : A.FunctionSpace D} (hf : A.TestFunction D f) :
    m.Good f :=
  (((hk A.M.reductive m.origin.φ m.origin.elliptic.1 m.origin.regular m.unitPoint m.dx
    m.normalized).2 m.R 1).2 (A.pull D p f) (hf _)).1

end OrbitalData

/-- Stable conjugacy invariance both before and after averaging. -/
def StableIntegrals (p : A.M.FPoints D) : Prop :=
  ∀ q : A.M.FPoints D, A.Stable p.val q.val →
    ∀ (m : A.OrbitalData D p) (n : A.OrbitalData D q) (f : A.FunctionSpace D),
    A.TestFunction D f → m.orbital f = n.orbital f ∧
      ∀ dz : SplitMeasure A.M.group, IsSplitHaar dz →
        m.Good (A.average D dz f) ∧ m.orbital (A.average D dz f) = n.orbital (A.average D dz f)

end EllipticEndoscopy

/-- Geometric and measure comparisons for the stable orbital integral of V.4. -/
def EndoscopicOrbitalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L),
    (∀ y : A.APoints D, Function.Bijective (A.chart D y)) ∧
    ∀ p : A.M.FPoints D, (∀ U : AdmissibleTriple D, U.A.Links A D U.point p →
      Nonempty (A.Origin D p)) ∧ A.StableIntegrals D p

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
  (ha : EndoscopicAutomorphismStatement.{u})

/-- One chart and homogeneous measure per relevant stable class. -/
abbrev StableData := ∀ z : A.ConormClasses D ha, A.OrbitalData D z.val.out

theorem stableData_exists (hG : IsConnectedReductive G) (ho : EndoscopicOrbitalStatement.{u})
    (hm : HomogeneousMeasureStatement.{u}) : Nonempty (A.StableData D ha) := by
  have h (z : A.ConormClasses D ha) : Nonempty (A.OrbitalData D z.val.out) := by
    obtain ⟨U,hU⟩ := z.property
    obtain ⟨o⟩ := ((ho hG D A).2 z.val.out).1 U hU
    exact A.orbitalData_exists D hm _ o
  exact ⟨fun z => (h z).some⟩

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
