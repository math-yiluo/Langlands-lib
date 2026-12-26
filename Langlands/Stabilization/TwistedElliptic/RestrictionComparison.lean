import Langlands.Stabilization.TwistedElliptic.CentralizerCharacters
import Langlands.Stabilization.TwistedElliptic.ConormLattice
import Langlands.Stabilization.TwistedElliptic.DualProjection

/-! # The elliptic coefficient comparison on the character restriction diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient GroupScheme Global Adelic AdelicGroupPoints Centralizer
open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Representation

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Measures

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {hG : IsConnectedReductive G}

/-- Equal pushforwards of the split measures force the image of every
positive centralizer point to lie in the closed twisted split centre. -/
theorem CompatibleSplitHaar.mem (hs : SplitCentreStatement.{u})
    (M : EllipticMeasures hG θ) {ν : SplitMeasure I} (hν : IsSplitHaar ν)
    {j : I ⟶ G} (hc : CompatibleSplitHaar θ j M.dz ν) (z : positiveCentre I) :
    AdelicGroupPoints.map F I G j z.val ∈ positiveTwistedCentre θ := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ := hν.1
  let f := fun a : positiveCentre I => AdelicGroupPoints.map F I G j a.val
  have hf : Continuous f := (AdelicGroupPoints.map F I G j).continuous.comp continuous_subtype_val
  let S := (positiveTwistedCentre θ : Set (AdelicGroupPoints F G))ᶜ
  have ho : IsOpen S := (closed_twistedCentre hs hG θ).isOpen_compl
  by_contra hz
  have hp : 0 < ν (f ⁻¹' S) := (ho.preimage hf).measure_pos ν ⟨z, hz⟩
  have he : ν.map f = Measure.map (fun a : positiveTwistedCentre θ => a.val) M.dz := hc
  rw [← Measure.map_apply hf.measurable ho.measurableSet, he,
    Measure.map_apply measurable_subtype_coe ho.measurableSet] at hp
  have hempty : (fun a : positiveTwistedCentre θ => a.val) ⁻¹' S = ∅ :=
    Set.eq_empty_of_forall_notMem fun a h => h a.property
  rw [hempty, measure_empty] at hp
  exact lt_irrefl _ hp

/-- The two conditions on the integral identification of the endoscopic
characters with the invariant ambient characters. -/
structure ConormIdentification {L : QuasiSplitChart F} {A : EllipticEndoscopy L}
    {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{u}}
    (m : A.Measures D ha) where
  chars : rationalCharacters A.M.group ≃+ LinearMap.ker ((twistOnCharacters θ).toLinearMap - 1)
  logs : ∀ z : positiveTwistedCentre θ, ∀ χ : rationalCharacters A.M.group,
    characterLog F A.M.group (m.n z).val χ = characterLog F G z.val (chars χ).val

variable {L : QuasiSplitChart F} {A : EllipticEndoscopy L}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{u}}

namespace EllipticEndoscopy.Measures

private theorem source_torsionFree {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] {K : Submodule ℤ X} (e : Y ≃+ K) : Module.IsTorsionFree ℤ Y := by
  let f := K.subtype.comp e.toIntLinearEquiv.toLinearMap
  have hf : Function.Injective f := K.subtype_injective.comp e.injective
  exact hf.moduleIsTorsionFree f (map_smul f)

theorem ratio_eq_restriction [Module.Free ℤ (rationalCharacters G)]
    (m : A.Measures D ha) (M : EllipticMeasures hG θ)
    (hs : SplitCentreStatement.{u}) (hm : SplitMeasureStatement.{u})
    (p : EllipticPoint hG θ) (B : ConormIdentification m)
    (hf : Function.Injective ((restrictCoinvariants hG θ p.val).comp
      (invariantProjection (twistOnCharacters θ))))
    (hi : ((restrictCoinvariants hG θ p.val).comp
      (invariantProjection (twistOnCharacters θ))).range.index ≠ 0) :
    (m.ratio M : ℝ) = (((restrictCoinvariants hG θ p.val).comp
      (invariantProjection (twistOnCharacters θ))).range.index : ℝ) := by
  obtain ⟨ν, hν⟩ := ((hm hG θ).2.1 p.val p.property.1).exists
  have hc := M.split.2 p.val p.property ν hν
  let i : positiveCentre (Centralizer.stable hG θ p.val) → positiveTwistedCentre θ :=
    fun z => ⟨_, CompatibleSplitHaar.mem hs M hν hc z⟩
  let g := (restrictCoinvariants hG θ p.val).comp (invariantProjection (twistOnCharacters θ))
  let f := g.comp B.chars.toAddMonoidHom
  have hr : f.range = g.range := by
    rw [show f = g.comp B.chars.toAddMonoidHom from rfl, AddMonoidHom.range_comp,
      AddMonoidHom.range_eq_top.mpr B.chars.surjective, AddSubgroup.map_top]
  have he (z : positiveCentre (Centralizer.stable hG θ p.val)) (χ : rationalCharacters A.M.group) :
      characterLog F A.M.group ((m.n ∘ i) z).val χ =
        characterLog F (Centralizer.stable hG θ p.val) z.val (f χ) := by
    rw [Function.comp_apply, B.logs]
    change characterLog F G (AdelicGroupPoints.map F _ _ (stableι hG θ p.val) z.val)
      (B.chars χ).val = _
    rw [characterLog_map]
    rfl
  let _ := source_torsionFree B.chars
  let C := ConormCharacters.ofFiniteIndex (φ := m.n ∘ i) hν f (hf.comp B.chars.injective)
    (by rw [hr]; exact hi) he
  exact (m.ratio_eq_character_index M hs p.val p.property hν i (fun _ => rfl) C).trans
    (congrArg (fun R => (AddSubgroup.index R : ℝ)) hr)

end EllipticEndoscopy.Measures

end Measures

section Comparison

/-- Components of a topological group, in additive notation for the
boundary map from the cokernel of restriction. -/
abbrev CentralComponents (Z : Type*) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] :=
  Additive (Z ⧸ Subgroup.connectedComponentOfOne Z)

theorem connectedComponent_normal (Z : Type*) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] :
    (Subgroup.connectedComponentOfOne Z).Normal := by
  constructor
  intro x hx z
  have h : Continuous (fun a : Z => z * a * z⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have he := h.mapsTo_connectedComponent 1 (show x ∈ connectedComponent (1 : Z) from hx)
  change z * x * z⁻¹ ∈ connectedComponent (1 : Z)
  simpa only [mul_one, mul_inv_cancel] using he

attribute [local instance] connectedComponent_normal

theorem card_centralComponents (Z : Type*) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] :
    Nat.card (CentralComponents Z) = componentOrder Z := rfl

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G}
  {L : QuasiSplitChart F} {A : EllipticEndoscopy L} {D : TwistedInnerForm θ L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type v} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {a : W → ComplexGL B.n} {U : EndoscopicDatum B a}

/-- The boundary and order comparisons for the character map of a fixed
elliptic point and the degree-one cokernel of its resolution. -/
abbrev RestrictionIndices (p : EllipticPoint hG θ) (R : Kappa.Resolution p)
    (U : EndoscopicDatum B a) (T : Type*) [AddGroup T] :=
  CoefficientIndices (invariantProjection (twistOnCharacters θ))
    (restrictCoinvariants hG θ p.val) (CentralComponents (centralQuotient U)) T
    R.DegreeOneCokernel (CentralComponents (overlap U))

private theorem split_free (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
    Module.Free ℤ (X ⧸ Submodule.torsion ℤ X) ∧
    Module.Finite ℤ (X ⧸ Submodule.torsion ℤ X) := ⟨inferInstance, inferInstance⟩

/-- The order identity for the two actual measure systems. The determinant
is expressed on the split lattice of the dual group. -/
theorem restriction_comparison (m : A.Measures D ha) (M : EllipticMeasures hG θ)
    (N : StableMeasures hG θ) (C : GlobalData F U)
    (hs : SplitCentreStatement.{0}) (hm : SplitMeasureStatement.{0})
    (hi : EllipticIndexStatement.{0}) (hC : 0 < componentOrder (centralQuotient U))
    (E : rationalCharacters G ≃ₗ[ℤ] Module.Dual ℤ C.G.splitLattice)
    (hE : ∀ χ x, E (characterRestrict θ.hom χ) x = E χ (C.θ x))
    (H : ConormIdentification m) (p : EllipticPoint hG θ) (R : Kappa.Resolution p)
    {T : Type*} [AddGroup T] (P : RestrictionIndices p R U T) :
    (j C : ℝ) * componentOrder (centralQuotient U) =
      N.index * (m.ratio M : ℝ) * componentOrder (overlap U) := by
  have hh := @split_free (Coinvariants C.G.ρ) _ (Coinvariants.instFinite C.G.ρ)
  let _ : Module.Free ℤ C.G.splitLattice := hh.1
  let _ : Module.Finite ℤ C.G.splitLattice := hh.2
  let _ := Module.Free.of_equiv E.symm
  have hj := (invariantProjection_transpose C.θ (twistOnCharacters θ) E hE C.semisimple).2
  have hb : (invariantProjection (twistOnCharacters θ)).range.index ≠ 0 := by
    have hjp := (quotientDeterminant C.θ C.semisimple).2.2.2
    intro hz
    rw [hz, Nat.cast_zero] at hj
    exact hjp.ne' (by exact_mod_cast hj)
  have hpos := mul_ne_zero hb (show Nat.card (CentralComponents (centralQuotient U)) ≠ 0 from hC.ne')
  rw [P.order_eq] at hpos
  have hf := right_ne_zero_of_mul (left_ne_zero_of_mul hpos)
  have hc := m.ratio_eq_restriction M hs hm p H P.injective hf
  have hd : N.index = Nat.card R.DegreeOneCokernel := N.index_eq hi p R
  exact coefficient_indices P hj hc hd

end Comparison

end Langlands.Stabilization.TwistedElliptic
