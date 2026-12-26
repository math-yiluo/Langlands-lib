import Langlands.Stabilization.TwistedElliptic.SplitPeriods
import Langlands.Stabilization.TwistedElliptic.FixedRestriction

/-! # The kernel of character restriction and components of the overlap -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic CentralDifference
  Representation

universe u v w

set_option autoImplicit false

attribute [local instance] connectedComponent_normal

namespace SplitPeriods

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {σ : X ≃ₗ[ℤ] X} {r : Coinvariants (twistPowers σ) →+ Y} {D : EndoscopicDatum L a}
  {E : Type v} [AddCommGroup E] {P : TorusPeriods r D E}
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : SplitPeriods P V)

private theorem coinvariant_zero (x : X) :
    Coinvariants.mk (twistPowers σ) x = 0 ↔ ∃ y, σ y - y = x := by
  rw [Coinvariants.mk_eq_zero, twistPowers_ker]
  rfl

private theorem exp_period (x : X) : B.exponential (B.period x) = 0 := by
  change B.period x ∈ (P.exp.comp B.q).ker
  rw [← B.periods]
  exact ⟨x, rfl⟩

private theorem exists_solution
    (hi : Function.Injective (r.comp (invariantProjection σ)))
    (hn : (invariantProjection σ).range.index ≠ 0) (x : X)
    (hx : r (Coinvariants.mk (twistPowers σ) x) = 0) :
    ∃ v, B.d v = B.period x := by
  let n := (invariantProjection σ).range.index
  obtain ⟨y, hy⟩ := (invariantProjection σ).range.nsmul_index_mem
    (Coinvariants.mk (twistPowers σ) x)
  have hy0 : y = 0 := by
    apply hi
    rw [map_zero, AddMonoidHom.comp_apply, hy, map_nsmul, hx, smul_zero]
  have he : Coinvariants.mk (twistPowers σ) (n • x) = 0 := by
    rw [map_nsmul, ← hy, hy0, map_zero]
  obtain ⟨z, hz⟩ := (coinvariant_zero _).mp he
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(n : ℝ)⁻¹ • B.period z, ?_⟩
  rw [map_smul, B.on_periods, hz, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn']

variable {F : Type} [Field F] [NumberField F] (A : GlobalData F D)
  (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include A hL hT

private theorem log_period (t : overlap D) :
    ∃ v x, (B.exponential v).toMul = t.val ∧ B.d v = B.period x ∧
      r (Coinvariants.mk (twistPowers σ) x) = 0 := by
  obtain ⟨v, hv⟩ := B.exp_range _ t.property.1
  have he := (B.exp_mem_overlap_iff A hL hT v).mp (hv.symm ▸ t.property)
  have hm : B.d v ∈ B.period.range := by
    rw [B.periods, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, he, map_zero]
  obtain ⟨x, hx⟩ := hm
  refine ⟨v, x, hv, hx.symm, P.faithful ?_⟩
  rw [← B.on_chars, hx, he, map_zero]

private theorem class_zero_iff {t : overlap D} {v : V} {x : X}
    (hv : (B.exponential v).toMul = t.val) (hx : B.d v = B.period x) :
    t ∈ Subgroup.connectedComponentOfOne (overlap D) ↔
      Coinvariants.mk (twistPowers σ) x = 0 := by
  rw [B.exp_overlap_component A hL hT, coinvariant_zero]
  constructor
  · rintro ⟨w, hw, h⟩
    have he : B.exponential v = B.exponential w := congrArg Additive.ofMul (hv.trans h.symm)
    have hm : v - w ∈ B.period.range := by
      rw [B.periods, AddMonoidHom.mem_ker]
      change B.exponential (v - w) = 0
      rw [map_sub, he, sub_self]
    obtain ⟨y, hy⟩ := hm
    refine ⟨y, B.faithful ?_⟩
    rw [← B.on_periods, hy, map_sub, hx, hw, sub_zero]
  · rintro ⟨y, rfl⟩
    refine ⟨v - B.period y, ?_, ?_⟩
    · rw [map_sub, hx, B.on_periods, sub_self]
    · rw [map_sub, B.exp_period, sub_zero, hv]

private theorem representative (c : CentralComponents (overlap D)) :
    ∃ (t : overlap D) (v : V) (x : X), Additive.ofMul (QuotientGroup.mk t) = c ∧
      (B.exponential v).toMul = t.val ∧ B.d v = B.period x ∧
      r (Coinvariants.mk (twistPowers σ) x) = 0 := by
  obtain ⟨t, he⟩ := QuotientGroup.mk'_surjective
    (Subgroup.connectedComponentOfOne (overlap D)) c.toMul
  obtain ⟨v, x, hv, hx, h⟩ := B.log_period A hL hT t
  exact ⟨t, v, x, congrArg Additive.ofMul he, hv, hx, h⟩

private theorem class_eq_iff {t t' : overlap D} {v v' : V} {x x' : X}
    (hv : (B.exponential v).toMul = t.val) (hx : B.d v = B.period x)
    (hv' : (B.exponential v').toMul = t'.val) (hx' : B.d v' = B.period x') :
    (QuotientGroup.mk t : overlap D ⧸ Subgroup.connectedComponentOfOne (overlap D)) =
      QuotientGroup.mk t' ↔
    Coinvariants.mk (twistPowers σ) x = Coinvariants.mk (twistPowers σ) x' := by
  have hs : (B.exponential (v - v')).toMul = (t * t'⁻¹).val := by
    rw [map_sub]
    exact congrArg₂ (fun a b => a * b⁻¹) hv hv'
  have hd : B.d (v - v') = B.period (x - x') := by rw [map_sub, hx, hx', map_sub]
  rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff, B.class_zero_iff A hL hT hs hd, map_sub, sub_eq_zero]

/-- Send a connected component to the class of the difference of a logarithm. -/
def componentPeriod (A : GlobalData F D) (hL : L.toMatrixLGroup.IsReductiveModel)
    (hT : HasDiagonalCartan D.dual) (c : CentralComponents (overlap D)) : r.ker :=
  let h := (B.representative A hL hT c).choose_spec.choose_spec
  ⟨Coinvariants.mk (twistPowers σ) h.choose, h.choose_spec.2.2.2⟩

theorem componentPeriod_eq {t : overlap D} {v : V} {x : X}
    (hv : (B.exponential v).toMul = t.val) (hx : B.d v = B.period x) :
    (B.componentPeriod A hL hT (Additive.ofMul (QuotientGroup.mk t))).val =
      Coinvariants.mk (twistPowers σ) x := by
  let h := (B.representative A hL hT
    (Additive.ofMul (QuotientGroup.mk t))).choose_spec.choose_spec.choose_spec
  exact (B.class_eq_iff A hL hT h.2.1 h.2.2.1 hv hx).mp (congrArg Additive.toMul h.1)

theorem componentPeriod_injective : Function.Injective (B.componentPeriod A hL hT) := by
  intro c c' he
  obtain ⟨t, v, x, rfl, hv, hx, _⟩ := B.representative A hL hT c
  obtain ⟨t', v', x', rfl, hv', hx', _⟩ := B.representative A hL hT c'
  have h := congrArg Subtype.val he
  rw [B.componentPeriod_eq A hL hT hv hx, B.componentPeriod_eq A hL hT hv' hx'] at h
  exact congrArg Additive.ofMul ((B.class_eq_iff A hL hT hv hx hv' hx').mpr h)

theorem componentPeriod_surjective (hi : Function.Injective (r.comp (invariantProjection σ)))
    (hn : (invariantProjection σ).range.index ≠ 0) :
    Function.Surjective (B.componentPeriod A hL hT) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ y
  obtain ⟨v, hv⟩ := B.exists_solution hi hn x hy
  have ht : (B.exponential v).toMul ∈ overlap D := by
    rw [B.exp_mem_overlap_iff A hL hT, hv, B.on_chars, AddMonoidHom.mem_ker.mp hy, map_zero]
  let t : overlap D := ⟨_, ht⟩
  exact ⟨Additive.ofMul (QuotientGroup.mk t),
    Subtype.ext (B.componentPeriod_eq A hL hT (t := t) rfl hv)⟩

/-- The bijection in the direction used by the coefficient indices. -/
def overlapEquiv (A : GlobalData F D) (hL : L.toMatrixLGroup.IsReductiveModel)
    (hT : HasDiagonalCartan D.dual) (hi : Function.Injective (r.comp (invariantProjection σ)))
    (hn : (invariantProjection σ).range.index ≠ 0) :
    r.ker ≃ CentralComponents (overlap D) :=
  (Equiv.ofBijective (B.componentPeriod A hL hT)
    ⟨B.componentPeriod_injective A hL hT, B.componentPeriod_surjective A hL hT hi hn⟩).symm

end SplitPeriods

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Global Centralizer

section

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G}
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {E : Type v} [AddCommGroup E] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem free_part (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
    Module.Free ℤ (X ⧸ Submodule.torsion ℤ X) ∧
    Module.Finite ℤ (X ⧸ Submodule.torsion ℤ X) := ⟨inferInstance, inferInstance⟩

/-- The full component diagram, given period coordinates and the order
comparison from degree-one duality. -/
def restrictionIndicesOfPeriods (A : GlobalData F D)
    (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)
    (e : rationalCharacters G ≃ₗ[ℤ] Module.Dual ℤ A.G.splitLattice)
    (he : ∀ χ x, e (characterRestrict θ.hom χ) x = e χ (A.θ x))
    (hs : SplitCentreStatement.{0}) (hm : SplitMeasureStatement.{0})
    (M : EllipticMeasures hG θ) (hr : SplitRegular θ)
    (p : EllipticPoint hG θ) (R : Kappa.Resolution p)
    (P : TorusPeriods (restrictCoinvariants hG θ p.val) D E) (B : SplitPeriods P V)
    (hd : (projection D).range ≃ R.DegreeOneCokernel) :
    RestrictionIndices p R D (CentralComponents (fixedG L)) := by
  have hi := Centralizer.invariant_restriction_injective hs hm M hr p
  have hh := @free_part (Coinvariants A.G.ρ) _ (Coinvariants.instFinite A.G.ρ)
  let _ : Module.Free ℤ A.G.splitLattice := hh.1
  let _ : Module.Finite ℤ A.G.splitLattice := hh.2
  have hn : (invariantProjection (twistOnCharacters θ)).range.index ≠ 0 := by
    have hj := (invariantProjection_transpose A.θ (twistOnCharacters θ) e he A.semisimple).2
    intro hz
    rw [hz, Nat.cast_zero] at hj
    exact (quotientDeterminant A.θ A.semisimple).2.2.2.ne' (by exact_mod_cast hj)
  exact ⟨hi, P.boundary A hL hT, P.boundary_injective A hL hT,
    projection D, P.exactness A hL hT, hd, B.overlapEquiv A hL hT hi hn⟩

end

end Langlands.Stabilization.TwistedElliptic
