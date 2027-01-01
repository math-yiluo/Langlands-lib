import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization
import Langlands.Stabilization.Descent.UnitaryChart
import Langlands.Stabilization.TwistedElliptic.EllipticStabilizationSupportProof
import Langlands.Stabilization.TwistedElliptic.SpecialIsolation
import Langlands.Stabilization.TwistedElliptic.RationalExpansionProof

/-! # Detection and transfer at the rational unitary identity -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Endoscopy OrbitalAverage Corrected
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Corrected.Unitary

variable (C : Chart)

def one : EllipticPoint C.hG C.θ := ⟨1, C.elliptic⟩

/-- Even the weaker condition that the parameter come from some old triple fails. -/
theorem uncovered (J : MW.Frame C.L) (X : LPair C.D) (hx : X.IsPrenorm 1) :
    ¬ Covered J X := by
  rintro ⟨U, hu⟩
  obtain ⟨x, h, _⟩ := hx
  obtain ⟨y, hy, _⟩ := (MW.parameter_eq mwAssociation J _ _).mp hu
  apply C.missed U.pair.base.point U.pair.base.special (y⁻¹ * x)
  rw [TwistedInnerForm.translate, mul_inv_rev, inv_inv, TwistedSpace.conj_mul]
  exact (congrArg ((geomChart C.L.twist).conj y) h).trans
    (hy.trans U.pair.base.special.choose_spec.1)

/-- The test is isolated from all adelic special endpoints. -/
structure Trial where
  M : EllipticMeasures C.hG C.θ
  Γ : Set (EllipticPoint C.hG C.θ)
  gamma : IsGamma C.hG C.θ Γ
  mem : one C ∈ Γ
  U : Set (AdelicGroupPoints ℚ C.G)
  isOpen : IsOpen U
  contains : 1 ∈ U
  isolated : Disjoint U (SpecialSupport.specialLocus C.D)
  f : Test C.G
  test : IsTest C.hG f
  nonneg : ∀ x, 0 ≤ (f x).re
  positive : 0 < (f 1).re
  vanish : ∀ x, x ∉ U → f x = 0

theorem trial_exists : Nonempty (Trial C) := by
  have hno : ¬ C.D.GeometricallySpecial 1 := by
    rintro ⟨y, hy⟩
    exact C.missed _ hy y rfl
  obtain ⟨V, hv, hi⟩ := SpecialSupport.isolation_one C.hG C.D C.ss hno
  obtain ⟨U, huv, ho, hu⟩ := mem_nhds_iff.mp hv
  obtain ⟨f, hf, hn, hp, hz⟩ := EllipticStabilization.test_near C.hG 1 (ho.mem_nhds hu)
  obtain ⟨Γ, hΓ, he⟩ := EllipticStabilization.gamma_mem (one C)
  obtain ⟨M⟩ := (rationalExpansion C.hG C.θ C.ss C.regular).1
  refine ⟨⟨M, Γ, hΓ, he, U, ho, hu, ?_, f, hf, hn, hp, hz⟩⟩
  rw [Set.disjoint_left]
  rintro δ hδ ⟨q, Y, R, P, hP⟩
  exact hi P δ (huv hδ) hP

variable {C}

namespace Trial

variable (s : Trial C)

/-- Positive identity term with a summable, nonnegative real part on the entire system. -/
def Detected : Prop :=
  0 < (s.M.term 1 s.f (one C)).re ∧ (∀ p : s.Γ, 0 ≤ (s.M.term 1 s.f p.val).re) ∧
  (Summable fun p : s.Γ => s.M.term 1 s.f p.val) ∧ 0 < (s.M.ellipticTrace s.Γ 1 s.f).re

theorem detected : s.Detected := by
  have ht (p : EllipticPoint C.hG C.θ) : 0 ≤ (s.M.term 1 s.f p).re ∧
      (0 < (s.f (adelicPoint p.val)).re → 0 < (s.M.term 1 s.f p).re) := by
    have hτ : 0 < s.M.tau p := (s.M.centralizer p).choose_spec.2.2.1
    have hι : (0 : ℝ) < iota C.hG C.θ p.val :=
      Nat.cast_pos.mpr (stableCentralizer C.hG C.θ p.val).2.2.2.2.2.2.2
    have h := EllipticStabilization.orbital_detects C.ss C.regular s.M s.test s.nonneg p
    rw [EllipticMeasures.term, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact ⟨mul_nonneg (div_pos hτ hι).le h.1, fun he => mul_pos (div_pos hτ hι) (h.2 he)⟩
  have hp : 0 < (s.f (adelicPoint (one C).val)).re := by
    simpa [one, adelicPoint] using s.positive
  have hs := ((rationalExpansion C.hG C.θ C.ss C.regular).2.2 s.M s.Γ s.gamma 1 s.f
    (fun _ _ => rfl) s.test).2.2.1
  exact ⟨(ht _).2 hp, fun p => (ht p.val).1, hs,
    EllipticStabilization.trace_pos C.ss C.regular s.M s.test s.nonneg hs ⟨one C, s.mem⟩ hp⟩

theorem old_zero {ha : EndoscopicAutomorphismStatement.{0}} {B : EllipticEndoscopy C.L}
    (b : B.Measures C.D ha) : B.TestFunction C.D 0 ∧ MatchesTranslates b s.f 0 := by
  constructor
  · let := B.M.reductive.isAffineHom
    let : IsAffine B.M.group.X.left := isAffine_of_isAffineHom B.M.group.X.hom
    intro y
    exact AdelicGroupPoints.isAdelicTestFunction_zero
  apply EllipticStabilization.matches_zero
  intro X a z
  let := C.centre
  rw [Subsingleton.elim z 1, Subgroup.coe_one, one_mul]
  apply s.vanish
  intro h
  have hd := (specialSpaceStatement C.hG C.D X.P X.special).1
  exact Set.disjoint_left.mp s.isolated h ⟨X.point, X.model, X.R, X.P,
    (X.P.locallyEverywhere_iff C.D hd X.special _).mpr ⟨a, rfl⟩⟩

end Trial

/-- Realization of the corrected indices and nonvanishing on the rational side,
before requiring existence of transfer. -/
structure Realization (s : Trial C) where
  ha : EndoscopicAutomorphismStatement.{0}
  J : MW.Frame C.L
  Q : Set (EllipticEndoscopy C.L)
  indices : Indexing C.hG C.D 1 J Q ha
  N : StableMeasures C.hG C.θ
  m : (B : Q) → Measures C.hG C.D 1 J B.val ha
  positive : ∀ B : Q, 0 < (m B).base.coefficient s.M N ∧ 0 < (m B).base.ratio s.M ∧
    (∀ z : B.val.ConormClasses C.D ha, 0 < B.val.classIndex C.D ha z.val) ∧
    ∀ z : Extra C.hG C.D 1 J B.val ha, 0 < B.val.classIndex C.D ha z.val
  v : Lift (hG := C.hG) C.D 1
  source : v.p = one C
  character : v.κ.val = 1
  B : Q
  z : Extra C.hG C.D 1 J B.val ha
  link : v.Links B.val z.val.out
  raw : v.orbital N s.f ≠ 0
  averaged : v.orbital N (fixedAverage s.M.dz s.f) ≠ 0

namespace Realization

variable {s : Trial C} (e : Realization s)

theorem missed : ¬ Covered e.J e.v.a.X := by
  apply uncovered C
  exact (congrArg e.v.a.X.IsPrenorm (congrArg Subtype.val e.source)).mp e.v.a.prenorm

theorem raw_eq (k : e.B.val.FunctionSpace C.D) (h : (e.m e.B).Matches e.N s.f k) :
    ((e.m e.B).extra e.z).orbital k = e.v.orbital e.N s.f := by
  simpa only [map_one, shift_one, translate_one] using
    h.2 1 e.v e.missed _ e.link ((e.m e.B).extra e.z)

theorem zero_fails : ¬ (e.m e.B).Matches e.N s.f 0 := by
  intro h
  apply e.raw
  rw [← e.raw_eq 0 h]
  simp [EllipticEndoscopy.OrbitalData.orbital, Kappa.orbital, Kappa.integrand,
    EllipticEndoscopy.pull]

/-- Existence of a full family on the very same test, indices and measures. -/
def Transfer : Prop :=
  ∃ g : (B : e.Q) → B.val.FunctionSpace C.D,
    Matched e.N e.m s.f g ∧ Comparison s.M e.N e.m s.f g s.Γ ∧
    g e.B ≠ 0 ∧ ((e.m e.B).extra e.z).orbital (g e.B) ≠ 0 ∧
    ((e.m e.B).base.coefficient s.M e.N : ℂ) * ((e.m e.B).base.tau : ℂ) *
      (e.m e.B).term (g e.B) e.z ≠ 0

/-- Explicitly distinguish the old and new tests at the isolated identity. -/
def TestCase : Prop :=
  s.Detected ∧ (∀ B : e.Q, B.val.TestFunction C.D 0 ∧ MatchesTranslates (e.m B).base s.f 0) ∧
  ¬ Covered e.J e.v.a.X ∧ ¬ e.B.val.Relevant C.D e.ha e.z.val ∧
  ¬ (e.m e.B).Matches e.N s.f 0 ∧ e.Transfer

/-- For a realized source, full matching and the comparison on just this family
give all the stated detection properties. -/
theorem testCase_of_comparison (g : (B : e.Q) → B.val.FunctionSpace C.D)
    (hm : Matched e.N e.m s.f g) (hc : Comparison s.M e.N e.m s.f g s.Γ) : e.TestCase := by
  refine ⟨s.detected, fun B => s.old_zero (e.m B).base, e.missed, e.indices.disjoint e.B e.z,
    e.zero_fails, g, hm, hc, ?_, ?_, ?_⟩
  · intro h
    have hh := hm.2.2 e.B
    rw [h] at hh
    exact e.zero_fails hh
  · rw [e.raw_eq _ (hm.2.2 e.B)]
    exact e.raw
  · have hp := e.positive e.B
    apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.1.ne')
      (Complex.ofReal_ne_zero.mpr (e.m e.B).base.tau_pos.ne'))
    rw [Measures.term, (hc.1 e.B).2 e.z e.v e.missed e.link]
    have hr : 0 < ((e.m e.B).base.ratio s.M : ℝ) := hp.2.1
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') e.averaged)
      (Nat.cast_ne_zero.mpr (hp.2.2.2 e.z).ne')

end Realization

end Corrected.Unitary

/-- Genuine nonvanishing for the rational unitary example, including analytic transfer. -/
def CorrectedUnitaryNonvanishingStatement : Prop :=
  ∃ (C : Chart) (s : Corrected.Unitary.Trial C) (e : Corrected.Unitary.Realization s), e.TestCase

end Langlands.Stabilization.TwistedElliptic
