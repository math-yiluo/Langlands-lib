import Langlands.TraceFormula.Ordinary.OutsideSplitSelection
import Langlands.TraceFormula.Ordinary.LabelExpansion
import Langlands.Representation.Hecke.GelfandTrick

/-! # Outside classes on the support of a split torus test -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Classical MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Spectral Langlands.Stabilization.Global Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary

universe w

namespace DiscreteData

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : DiscreteData.{w} F G)

/-- A representative acting trivially by conjugation cannot be regular on
the height quotient of a proper Levi. -/
theorem regular_noncentral (i : D.Pair) :
    i.2.rep ∉ Subgroup.center (AdelicGroupPoints F G) := by
  intro hz
  let X := D.parabolics.P i.1
  let e := MulEquiv.refl (AdelicGroupPoints F G)
  have hc (g : AdelicGroupPoints F G) : adjoint e i.2.rep g = g := by
    change i.2.rep * g * i.2.rep⁻¹ = g
    rw [← Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  have hid : LeviHeight.IsAction X e i.2.rep 1 := by
    refine ⟨fun x hx => hx, fun m m' he => ?_⟩
    have h := (D.isAction i).2
    exact (h m m (hc _).symm).symm.trans (h m m' he)
  have ha : (D.levi i.1).act i.2.rep = 1 :=
    (D.height_action i.1 i.2.rep i.2.val.out.property).unique (D.isAction i) hid
  let W := (D.levi i.1).aG
  let _ : Nontrivial ((Fin (D.levi i.1).dim → ℝ) ⧸ W) :=
    Submodule.Quotient.nontrivial_iff.mpr (D.height_proper i.1)
  apply i.2.property
  rw [← Quotient.out_eq i.2.val, LeviDatum.classDet_mk, LeviDatum.det]
  rw [quotientDet_eq_pow _ _ _ 0, zero_pow (Module.finrank_pos.ne' : Module.finrank ℝ
    ((Fin (D.levi i.1).dim → ℝ) ⧸ W) ≠ 0)]
  intro v
  change ((D.levi i.1).act i.2.rep - 1) v - (0 : ℝ) • v ∈ _
  simp [ha]

theorem aDisc_of_comm (hc : ∀ x y : AdelicGroupPoints F G, x * y = y * x)
    (π : UnitaryClass.{0,0} (normOneSubgroup F G)) :
    D.aDisc π = (mainTerm D.induction.hG).coefficient π := by
  let _ : IsEmpty D.Pair :=
    ⟨fun i => D.regular_noncentral i (Subgroup.mem_center_iff.mpr fun y => hc y _)⟩
  rw [D.aDisc_eq, Fintype.sum_empty, add_zero]

end DiscreteData

namespace OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

variable {K : Type} [Field K] [NumberField K] {V T : Finset (FinitePlace K)}

scoped instance affineHom_group (K : Type) [Field K] : IsAffineHom (group K).X.hom :=
  isAffineHom_splitTorus_spec (CommRingCat.of K) Unit

open Langlands.Hecke in
theorem sphericalOff (K : Type) [Field K] [NumberField K] (V : Finset (FinitePlace K)) :
    OutsideAlgebra.SphericalOff (levels K) V := by
  intro v _ a b
  let θ : Points v ≃ₜ* Points v :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => by
        rw [mul_inv_rev]
        apply (coordinate v).injective
        rw [map_mul, map_mul, mul_comm]
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }
  have ht : θ ⁻¹' (level v : Set (Points v)) = level v :=
    Set.ext fun x => (level v).inv_mem_iff
  have hp := measurePreserving_of_preimage_eq Measure.haar (level v) (compact_level v) θ ht
  apply LevelCorner.toCorner_injective Measure.haar (level v) (compact_level v)
  have hm := LevelCorner.toCorner_mul Measure.haar (level v) (compact_level v)
  refine (hm a b).trans ((HeckeAlgebra.Corner.mul_comm_of_measurePreserving
    Measure.haar (level v) (compact_level v) θ hp ?_ _ _).trans (hm b a).symm)
  exact fun x => ⟨1, 1, by simp [show θ x = x⁻¹ from rfl]⟩

variable (D : DiscreteComponent.{w} K (group K)) {t : ℝ}
    {π : UnitaryClass.{0,0} (normOneSubgroup K (group K))}

theorem occurs_main (hπ : π ∈ D.support t) :
    π ∈ Set.range (mainTerm (reductive K)).classOf := by
  have h := ((D.mem_support t π).mp hπ).1.2
  rw [D.data.aDisc_of_comm (fun x y => (adelicCoordinate K).injective
    (by rw [map_mul, map_mul, mul_comm]))] at h
  exact of_not_not fun hn => h ((mainTerm (reductive K)).coefficient_zero hn)

/-- An outside parameter selected on the given irreducible at the standard
level, with the full away Hecke character realized by its classes. -/
def SelectedParameter (D : DiscreteComponent.{w} K (group K))
    (π : UnitaryClass.{0,0} (normOneSubgroup K (group K))) (q : (spectrum K).Family V) : Prop :=
  ∃ (ν : CanonicalInfinitesimalCharacter K (group K) D.data.induction.hsmooth)
    (c : (levels K).Character V), π.HasLabel (reductive K) (levels K).L V
      (heckeLabel D.data.induction.hsmooth V ((levels K).away V) (ν, c)) ∧
    AdelicLevels.Realizes c q

attribute [local instance] DiscreteComponent.haar

theorem existsUnique_of_test (hπ : π ∈ D.support t) (B : D.A.Level)
    (hB : B.MatchesOutside (levels K) V) (f : B.space)
    (hn : π.character D.dg (B.lift f).val ≠ 0) :
    ∃! q : (spectrum K).Family V, SelectedParameter D π q := by
  have hm := occurs_main D hπ
  obtain ⟨s, hs, -⟩ := D.label_of_nonzero (levels K) V t B hB (sphericalOff K V) f π hπ hn
  obtain ⟨⟨ν, c⟩, he⟩ := s.property.1.1
  rw [← he] at hs
  let q := discreteFamily π hm hs
  refine ⟨q, ⟨ν, c, hs, (discreteFamily_iff π hm hs q).mpr rfl⟩, ?_⟩
  rintro r ⟨ν', c', hs', hr⟩
  exact (discreteFamily_iff π hm hs' r).mp hr

theorem estimate_of_support (hπ : π ∈ D.support t) {q : (spectrum K).Family V}
    (hq : SelectedParameter D π q) {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (fun x : ↥(axis ⊓ Lᗮ) => axisOutside (axisTranslate q x.val) L) := by
  obtain ⟨ν, c, hl, hr⟩ := hq
  exact selected_estimate π (occurs_main D hπ) hl hr hL

theorem restrict_of_support (hπ : π ∈ D.support t) {q : (spectrum K).Family V}
    (hq : SelectedParameter D π q) (i : V ⊆ T) {r : (spectrum K).Family T}
    (hr : SelectedParameter D π r) : q.restrict i = r := by
  obtain ⟨ν, c, hl, hc⟩ := hq
  obtain ⟨ν', b, hl', hb⟩ := hr
  have hm := occurs_main D hπ
  rw [(discreteFamily_iff π hm hl q).mp hc, (discreteFamily_iff π hm hl' r).mp hb]
  rfl

theorem split_of_support (hπ : π ∈ D.support t) {q : (spectrum K).Family V}
    (hq : SelectedParameter D π q) (i : V ⊆ T) {r : (spectrum K).Family T}
    (hr : SelectedParameter D π r) {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis)
    (x : ℝ) :
    axisOutside (axisTranslate q x) L = OutsideSplitting.convolution (subsystem roots L) axis
      (axisOutside (axisTranslate r x))
      (axisFinite (axisTranslate q x) (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)) := by
  rw [← restrict_of_support D hπ hq i hr]
  obtain ⟨ν, c, hl, hc⟩ := hq
  exact selected_split π (occurs_main D hπ) hl hc hL i x

end OutsideRatios.SplitDual
end Langlands.TraceFormula.Ordinary
