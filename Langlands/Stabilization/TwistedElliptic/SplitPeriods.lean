import Langlands.Stabilization.TwistedElliptic.PeriodBoundary
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Logarithms of the central overlap -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic CentralDifference
  Representation

universe u v w

set_option autoImplicit false

attribute [local instance] connectedComponent_normal

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If membership in a subgroup is detected locally on logarithms by a
linear kernel, that kernel exponentiates onto the identity component. -/
theorem exp_kernel_component {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S O : Subgroup G} (hOS : O ≤ S)
    (p : V →+ Additive G) (hp : ∀ x, (p x).toMul ∈ S)
    (hc : Continuous (fun x => (p x).toMul))
    (ho : IsOpenMap (fun x => (⟨(p x).toMul, hp x⟩ : S)))
    (d : V →L[ℝ] V) (hk : ∀ x, d x = 0 → (p x).toMul ∈ O)
    (hl : ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, (p x).toMul ∈ O → d x = 0)
    (t : O) :
    t ∈ Subgroup.connectedComponentOfOne O ↔
      ∃ x : V, d x = 0 ∧ (p x).toMul = t.val := by
  let H : Subgroup O := {
    carrier := {z | ∃ x : V, d x = 0 ∧ (p x).toMul = z.val}
    one_mem' := ⟨0, map_zero d, congrArg Additive.toMul (map_zero p)⟩
    mul_mem' := by
      rintro a b ⟨x, hx, he⟩ ⟨y, hy, hf⟩
      refine ⟨x + y, by rw [map_add, hx, hy, add_zero], ?_⟩
      rw [map_add]
      exact congrArg₂ (· * ·) he hf
    inv_mem' := by
      rintro a ⟨x, hx, he⟩
      refine ⟨-x, by rw [map_neg, hx, neg_zero], ?_⟩
      rw [map_neg]
      exact congrArg Inv.inv he }
  obtain ⟨U, hU, h0, hu⟩ := hl
  let f := fun x => (⟨(p x).toMul, hp x⟩ : S)
  let i := Subgroup.inclusion hOS
  have hi : Continuous i := continuous_subtype_val.subtype_mk (fun z => hOS z.property)
  have he : IsOpen (H : Set O) := by
    apply H.isOpen_of_mem_nhds (g := (1 : O))
    refine Filter.mem_of_superset ((ho U hU).preimage hi |>.mem_nhds ?_) ?_
    · exact ⟨0, h0, Subtype.ext (congrArg Additive.toMul (map_zero p))⟩
    · rintro z ⟨x, hx, hxz⟩
      have e : (p x).toMul = z.val := congrArg Subtype.val hxz
      exact ⟨x, hu x hx (e.symm ▸ z.property), e⟩
  constructor
  · intro ht
    have hcl : IsClopen (H : Set O) := ⟨H.isClosed_of_isOpen he, he⟩
    exact hcl.connectedComponent_subset H.one_mem ht
  · rintro ⟨x, hx, hx'⟩
    let g := fun y : d.ker => (⟨(p y.val).toMul, hk y.val y.property⟩ : O)
    have hg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
    have h1 : g 0 = 1 := Subtype.ext (congrArg Additive.toMul (map_zero p))
    have h := hg.mapsTo_connectedComponent 0
      (show (⟨x, hx⟩ : d.ker) ∈ connectedComponent (0 : d.ker) by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ _)
    rw [h1, show g ⟨x, hx⟩ = t from Subtype.ext hx'] at h
    exact h

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {σ : X ≃ₗ[ℤ] X} {r : Coinvariants (twistPowers σ) →+ Y} {D : EndoscopicDatum L a}
  {E : Type v} [AddCommGroup E] {P : TorusPeriods r D E}

/-- A logarithm model of the fixed ambient centre in the period coordinates.
The full periods are the invariant-under-Galois ambient characters. -/
structure SplitPeriods (P : TorusPeriods r D E) (V : Type w)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  q : V →+ E
  image : q.range = P.split
  continuous : Continuous (fun x => (P.exp (q x)).toMul)
  openMap : IsOpenMap (fun x => (⟨(P.exp (q x)).toMul, (P.exp_split _).mpr
    ⟨q x, image ▸ (show q x ∈ q.range from ⟨x, rfl⟩), rfl⟩⟩ : neutral (fixedG L)))
  period : X →+ V
  faithful : Function.Injective period
  periods : period.range = (P.exp.comp q).ker
  discrete : ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, x ∈ period.range → x = 0
  on_chars : ∀ x, q (period x) = P.chars (r (Coinvariants.mk (twistPowers σ) x))
  d : V →L[ℝ] V
  on_periods : ∀ x, d (period x) = period (σ x - x)
  on_lifts : ∀ (v : V) (z : Additive (centralLifts D)),
    z.toMul.val = (P.exp (q v)).toMul → P.lifts z = q (d v)

namespace SplitPeriods

variable (B : SplitPeriods P V)

def exponential : V →+ Additive (ComplexGL L.n) := P.exp.comp B.q

theorem exp_mem (x : V) : (B.exponential x).toMul ∈ neutral (fixedG L) := by
  apply (P.exp_split _).mpr
  refine ⟨B.q x, ?_, rfl⟩
  rw [← B.image]
  exact ⟨x, rfl⟩

theorem exp_range (z : ComplexGL L.n) (hz : z ∈ neutral (fixedG L)) :
    ∃ x, (B.exponential x).toMul = z := by
  obtain ⟨e, he, h⟩ := (P.exp_split z).mp hz
  rw [← B.image] at he
  obtain ⟨x, rfl⟩ := he
  exact ⟨x, h⟩

variable {F : Type} [Field F] [NumberField F] (A : GlobalData F D)
  (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include A hL hT

theorem exp_mem_overlap_iff (x : V) :
    (B.exponential x).toMul ∈ overlap D ↔ B.q (B.d x) = 0 := by
  have hn := B.exp_mem x
  have hc : (B.exponential x).toMul ∈ centralLifts D := by
    obtain ⟨z, _, he⟩ := hn
    rw [← he]
    exact fixed_le_lifts A hL hT z.property
  let z := Additive.ofMul (⟨_, hc⟩ : centralLifts D)
  rw [← B.on_lifts x z rfl, P.lifts_zero]
  refine ⟨fun h => h.2.1, fun h => ⟨hn, h, Subgroup.mem_centralizer_iff.mpr ?_⟩⟩
  exact fun y hy => Subgroup.mem_centralizer_iff.mp hc.1.2 y (D.dual_le hy)

theorem exp_overlap_component (t : overlap D) :
    t ∈ Subgroup.connectedComponentOfOne (overlap D) ↔
      ∃ x, B.d x = 0 ∧ (B.exponential x).toMul = t.val := by
  apply exp_kernel_component (show overlap D ≤ neutral (fixedG L) from inf_le_left)
    B.exponential B.exp_mem B.continuous B.openMap B.d
  · intro x hx
    rw [B.exp_mem_overlap_iff A hL hT, hx, map_zero]
  · obtain ⟨U, hu, h0, he⟩ := B.discrete
    refine ⟨B.d ⁻¹' U, hu.preimage B.d.continuous, by simpa using h0, ?_⟩
    intro x hx h
    apply he _ hx
    rw [B.periods, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      (B.exp_mem_overlap_iff A hL hT x).mp h, map_zero]

end SplitPeriods

end Langlands.Stabilization.TwistedElliptic
