import Langlands.TraceFormula.Ordinary.LevelHaar
import Langlands.TraceFormula.Ordinary.DiagonalSections
import Langlands.Analysis.Local.QuotientAutomorphismProof

/-! # Level-compatible local measures for global spectral labels -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe w w' r

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] CentralDatum.invariant CentralDatum.finite DiscreteComponent.haar

namespace DiscreteComponent

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (D : DiscreteComponent.{w} F G)

theorem dz_ne_zero : D.A.dz ≠ 0 := by
  let _ := D.quotientMeasurable
  obtain ⟨f,hf⟩ := exists_compact_integral_ne_zero D.dg (NeZero.ne D.dg)
  intro hz
  apply hf
  rw [← D.compatible.integral_quotientAverageReal f f.continuous f.hasCompactSupport]
  have he : quotientAverageReal (kernel D.A.Z) D.A.dz f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [quotientAverageReal_mk, hz, integral_zero_measure]; rfl
  simp only [he, Pi.zero_apply, integral_zero]

theorem dz_haar : D.A.dz.IsHaarMeasure := by
  have : LocallyCompactSpace (kernel D.A.Z) := D.A.kernel_closed.locallyCompactSpace
  have : SecondCountableTopology (kernel D.A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel D.A.Z : Set (normOneSubgroup F G))
  have : NeZero D.A.dz := ⟨D.dz_ne_zero⟩
  have : D.A.dz.IsMulLeftInvariant := by
    constructor
    intro z
    have he : (z * ·) = (· * z) := by
      funext y
      exact Subtype.ext (Subgroup.mem_center_iff.mp (D.A.central_kernel z.property) y.val).symm
    rw [he]
    exact map_mul_right_eq_self _ _
  exact { toIsFiniteMeasureOnCompacts := D.A.finite
          toIsMulLeftInvariant := inferInstance
          toIsOpenPosMeasure := inferInstance }

theorem dg_right : D.dg.IsMulRightInvariant := by
  have := normOneHaarRightInvariant F G D.data.induction.hG.smooth
    D.data.induction.hG.connectedSpace
  rw [Measure.isMulLeftInvariant_eq_smul D.dg Measure.haar]
  infer_instance

theorem exists_borel_quotient {A : CentralDatum F G} (hA : D.A = A)
    [MeasurableSpace (LeftQuotient (kernel A.Z))] [BorelSpace (LeftQuotient (kernel A.Z))] :
    ∃ ν : Measure (LeftQuotient (kernel A.Z)), IsCompatible (kernel A.Z) D.dg A.dz ν := by
  subst A
  have : LocallyCompactSpace (kernel D.A.Z) := D.A.kernel_closed.locallyCompactSpace
  have : SecondCountableTopology (kernel D.A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel D.A.Z : Set (normOneSubgroup F G))
  have := D.dz_haar
  have := D.dg_right
  exact compatibleMeasureExists (kernel D.A.Z) D.A.kernel_closed D.dg D.A.dz

end DiscreteComponent

namespace LeviInputs.Level.GlobalLabels

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} (C : GlobalLabels.{w} P t) (N : S.Levi)

variable (hd : IsClosed (CentralFibre.domain (B.group N).A.Z :
  Set (AdelicGroupPoints F (B.group N).G)))

include hd in
theorem exists_normalized :
    let _ : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)) := borel _
    ∃ (d : (L.atLevi N).Measures) (ν : Measure (LeftQuotient (kernel (B.group N).A.Z))),
      @BorelSpace (LeftQuotient (L.atLevi N).centre) _ d.quot ∧
      IsCompatible (kernel (B.group N).A.Z) (C.component N).dg (B.group N).A.dz ν ∧
      CentralDatum.Level.AtLevel d ν := by
  let : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)) := borel _
  have : BorelSpace (LeftQuotient (kernel (B.group N).A.Z)) := ⟨rfl⟩
  obtain ⟨ν,hν⟩ := (C.component N).exists_borel_quotient (C.central N)
  obtain ⟨d,hb,hn⟩ := (L.atLevi N).exists_atLevel (C.component N).data.induction.hG hd hν
  exact ⟨d,ν,hb,hν,hn⟩

/-- Local measures with quotient volume fixed by the global component Haar. -/
def normalizedMeasures : (L.atLevi N).Measures := (C.exists_normalized N hd).choose

theorem normalizedMeasures_borel :
    @BorelSpace (LeftQuotient (L.atLevi N).centre) _ (C.normalizedMeasures N hd).quot :=
  (C.exists_normalized N hd).choose_spec.choose_spec.1

private theorem choose_eq_of_iff {X : Type*} {p q : X → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (he : ∀ x, p x ↔ q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (he x)
  rfl

theorem normalizedMeasures_congr {P' : L.InducingFamilies.{0}} {t' : ℝ}
    (C' : GlobalLabels.{w'} P' t') (he : (C.component N).dg = (C'.component N).dg) :
    C.normalizedMeasures N hd = C'.normalizedMeasures N hd := by
  apply choose_eq_of_iff
  intro d
  rw [he]

theorem levelMeasures (W : L.SpectralOperators.{0,r}) (he : W.measures N = C.normalizedMeasures N hd) :
    SectionFamily.LevelMeasures W C N := by
  let : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)) := borel _
  obtain ⟨ν,_,hν,hn⟩ := (C.exists_normalized N hd).choose_spec
  refine ⟨borel _,ν,hν,?_⟩
  rw [he]
  exact hn

end LeviInputs.Level.GlobalLabels
end Langlands.TraceFormula.Ordinary
