import Langlands.Stabilization.TwistedElliptic.PeriodIntegral
import Langlands.Stabilization.TwistedElliptic.OverlapIndex
import Langlands.Stabilization.TwistedElliptic.MatrixComparison

/-! # Assembling the two period diagrams from integral character restriction -/

noncomputable section

open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme TorusClass Elliptic PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
  Coefficient RelativeCentre SplitExponential Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] SplitExponential.free SplitExponential.finite EndoscopicTorus.freeV

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {T : EndoscopicTorus L} {H G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {P : MatrixPairing T H U}
  {R : RationalPairing θ P.globalData} {p : EllipticPoint hG θ}

/-- Geometric restriction of the integral forms to the stable centralizer.
The kernel consists exactly of pullbacks along the quotient torus. -/
structure FormRestriction (P : MatrixPairing T H U) (R : RationalPairing θ P.globalData)
    (p : EllipticPoint hG θ) where
  r : P.characterForms →+ rationalCharacters (stable hG θ p.val)
  onto : Function.Surjective r
  kernel : ∀ φ, r φ = 0 ↔ ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V),
    ψ.comp (cocharacterMap T.R.v).toLinearMap = φ.val
  split : ∀ χ, r (P.splitForm (R.lattice χ)) = characterRestrict (stableι hG θ p.val) χ

namespace FormRestriction

variable (a : P.FormRestriction R p)

theorem zero_iff (φ : P.characterForms) : a.r φ = 0 ↔ P.formClass φ = 0 :=
  (a.kernel φ).trans (T.integralClass_zero φ.val).symm

/-- The logarithm class of a rational character of the stable centralizer. -/
def chars : rationalCharacters (stable hG θ p.val) →+ T.Periods :=
  (a.r.toIntLinearMap.liftOfSurjective a.onto
    ⟨P.formClass.toIntLinearMap, fun φ hφ => (a.zero_iff φ).mp hφ⟩).toAddMonoidHom

theorem chars_r (φ : P.characterForms) : a.chars (a.r φ) = P.formClass φ :=
  LinearMap.equivOfSurjective_apply (f := a.r.toIntLinearMap) (g := P.formClass.toIntLinearMap)
    (m := φ) a.onto (fun x hx => (a.zero_iff x).mp hx)

theorem chars_injective : Function.Injective a.chars := by
  apply (injective_iff_map_eq_zero _).mpr
  intro χ hχ
  obtain ⟨φ, rfl⟩ := a.onto χ
  rw [a.chars_r] at hχ
  exact (a.zero_iff φ).mpr hχ

theorem chars_range : a.chars.range = P.formClass.range := by
  ext e
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨φ, rfl⟩ := a.onto χ
    exact ⟨φ, (a.chars_r φ).symm⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨_, a.chars_r φ⟩

theorem chars_restrict (χ : rationalCharacters G) :
    a.chars (restrictCoinvariants hG θ p.val (Coinvariants.mk (twistPowers (twistOnCharacters θ)) χ)) =
      P.splitLog (periods P.globalData.G.splitLattice (R.lattice χ)) := by
  rw [restrictCoinvariants_mk, ← a.split, a.chars_r, P.formClass_splitForm]

theorem restriction_range :
    (a.chars.comp (restrictCoinvariants hG θ p.val)).range = P.matrixExp.ker ⊓ P.splitLog.range := by
  ext e
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ χ
    rw [AddMonoidHom.comp_apply, a.chars_restrict]
    exact ⟨show _ ∈ (P.matrixExp.comp P.splitLog).ker from
      P.splitLog_periods.symm ▸ (show _ ∈ (periods P.globalData.G.splitLattice).range from
        ⟨R.lattice x, rfl⟩), ⟨_, rfl⟩⟩
  · rintro ⟨he, v, rfl⟩
    change v ∈ (P.matrixExp.comp P.splitLog).ker at he
    rw [P.splitLog_periods] at he
    obtain ⟨φ, rfl⟩ := he
    obtain ⟨χ, rfl⟩ := R.lattice.surjective φ
    exact ⟨_, a.chars_restrict χ⟩

end FormRestriction

/-- The logarithm in split coordinates of an ambient character. -/
def ambientPeriod (R : RationalPairing θ P.globalData) :
    rationalCharacters G →+ Coords P.globalData.G.splitLattice :=
  (periods P.globalData.G.splitLattice).comp R.lattice.toAddEquiv.toAddMonoidHom

theorem ambientPeriod_range (R : RationalPairing θ P.globalData) :
    (ambientPeriod R).range = (periods P.globalData.G.splitLattice).range := by
  ext v
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨R.lattice χ, rfl⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨χ, rfl⟩ := R.lattice.surjective φ
    exact ⟨χ, rfl⟩

theorem diff_ambientPeriod (R : RationalPairing θ P.globalData) (χ : rationalCharacters G) :
    PeriodSpace.diff P.globalData.θ (ambientPeriod R χ) =
      ambientPeriod R (twistOnCharacters θ χ - χ) := by
  apply (linear P.globalData.G.splitLattice).injective
  simp only [ambientPeriod, AddMonoidHom.comp_apply, linear_diff, linear_periods]
  apply LinearMap.ext
  intro x
  change integral _ (R.lattice χ) (P.globalData.θ x) - integral _ (R.lattice χ) x =
    integral _ (R.lattice (twistOnCharacters θ χ - χ)) x
  rw [integral_apply, integral_apply, integral_apply, map_sub, LinearMap.sub_apply,
    twistOnCharacters_apply, R.lattice_adjoint, Int.cast_sub]

namespace NormMark

variable {A : EllipticEndoscopy L} {Q : MatrixPairing A.E.torus A.M.group U}
  (h : Q.NormMark) (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
  {S : RationalPairing θ Q.globalData} (a : Q.FormRestriction S p)

/-- Periods of the dual torus modulo integral pullbacks from the moving torus. -/
def torusPeriods : TorusPeriods (restrictCoinvariants hG θ p.val) U A.E.torus.Periods where
  exp := Q.matrixExp
  fixed := A.E.torus.fixedPeriods
  moving := A.E.torus.movingPeriods
  split := Q.splitLog.range
  split_fixed := Q.splitLog_fixed
  exp_split := Q.neutral_iff_splitLog
  chars := a.chars
  faithful := a.chars_injective
  characters := a.chars_range.trans Q.formClass_range
  restriction := a.restriction_range
  lifts := h.periodLifts hB hU
  exp_lifts := h.matrixExp_periodLifts hB hU
  lifts_zero := h.periodLifts_eq_zero hB hU
  image := h.mem_periodLifts_range hB hU
  split_image := h.split_image hB hU

/-- The periods of the split logarithms and the twist difference acting on them. -/
def splitPeriods : SplitPeriods (h.torusPeriods hB hU a) (Coords Q.globalData.G.splitLattice) where
  q := Q.splitLog
  image := rfl
  continuous := Q.splitLog_continuous
  openMap := Q.splitLog_open
  period := ambientPeriod S
  faithful := (periods_injective _).comp S.lattice.injective
  periods := (ambientPeriod_range S).trans Q.splitLog_periods.symm
  discrete := by
    rw [ambientPeriod_range]
    exact periods_discrete _
  on_chars := fun χ => (a.chars_restrict χ).symm
  d := PeriodSpace.diff Q.globalData.θ
  on_periods := diff_ambientPeriod S
  on_lifts := fun v z hz => h.periodLifts_atLog hB hU v z (hz.trans (Q.matrixExp_splitLog v))

include h hB hU a in
/-- Construct the component diagram from restriction of integral forms
and the comparison in degree one. -/
theorem hasDiagram (hs : SplitCentreStatement.{0}) (hm : SplitMeasureStatement.{0})
    (M : EllipticMeasures hG θ) (hr : SplitRegular θ) (K : Kappa.Resolution p)
    (hd : (CentralDifference.projection U).range ≃ K.DegreeOneCokernel) :
    HasDiagram hG θ U := by
  exact ⟨p, K, CentralComponents (fixedG B), inferInstance,
    ⟨restrictionIndicesOfPeriods Q.globalData hB hU S.lattice S.lattice_adjoint
      hs hm M hr p K (h.torusPeriods hB hU a) (h.splitPeriods hB hU a) hd⟩⟩

end NormMark

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
