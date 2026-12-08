import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Borel sections with range contained in a compact set -/

noncomputable section

universe u v w

open Function MeasureTheory Set

set_option autoImplicit false

namespace Langlands.Topology

/-- Select among finitely many measurable maps on measurable domains,
using one of the maps defined at each point covered by the domains. -/
theorem exists_measurable_patch_choice {I : Type u} {X : Type v} {Y : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    (g : ∀ i, U i → Y) (hg : ∀ i, Measurable (g i)) (s : Finset I) :
    ∃ r : X → Y, Measurable r ∧ ∀ x : X, (∃ i ∈ s, x ∈ U i) →
      ∃ i ∈ s, ∃ hx : x ∈ U i, r x = g i ⟨x, hx⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.choice inferInstance, measurable_const, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, hchoose⟩ := ih
    let r' (x : X) := if hx : x ∈ U i then g i ⟨x, hx⟩ else r x
    refine ⟨r', Measurable.dite (hg i) (hr.comp measurable_subtype_coe) (hU i), ?_⟩
    intro x hx
    by_cases hxi : x ∈ U i
    · exact ⟨i, Finset.mem_insert_self _ _, hxi, dite_eq_left hxi⟩
    · obtain ⟨j, hj, hjx⟩ := hx
      have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (by
        rintro rfl
        exact hxi hjx)
      obtain ⟨k, hk, hxk, heq⟩ := hchoose x ⟨j, hjs, hjx⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hxk, (dite_eq_right hxi).trans heq⟩

/-- A surjective local homeomorphism from a locally compact space onto a
compact Hausdorff space admits a Borel section with range in a compact set. -/
def CompactBorelSectionStatement : Prop :=
  ∀ (X : Type u) (Y : Type v)
    [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (p : X → Y), IsLocalHomeomorph p → Surjective p →
    ∃ (r : Y → X) (K : Set X),
      Measurable r ∧ IsCompact K ∧ RightInverse r p ∧ ∀ y, r y ∈ K

theorem compactBorelSection : CompactBorelSectionStatement.{u, v} := by
  classical
  intro X Y _ _ _ _ _ _ _ _ _ _ p hp hsurj
  have hpContinuous := hp.continuous
  have hpOpen := hp.isOpenMap
  choose e he hpe using hp
  choose K hKc hKi hKs using fun x : X => exists_compact_subset (e x).open_source (he x)
  let U (x : X) : Set Y := p '' K x
  have hU (x : X) : MeasurableSet (U x) := ((hKc x).image hpContinuous).isClosed.measurableSet
  have hUt (x : X) : U x ⊆ (e x).target := by
    rintro y ⟨z, hz, rfl⟩
    rw [congrFun (hpe x) z]
    exact (e x).map_source (hKs x hz)
  let g (x : X) (q : U x) : X := (e x).symm q.val
  have hg (x : X) : Measurable (g x) := by
    apply Continuous.measurable
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact ((e x).continuousAt_symm (hUt x q.property)).comp continuous_subtype_val.continuousAt
  have hCov : univ ⊆ ⋃ x : X, p '' interior (K x) := by
    intro q _
    obtain ⟨x, rfl⟩ := hsurj q
    exact mem_iUnion.mpr ⟨x, x, hKi x, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => p '' interior (K x))
    (fun _ => hpOpen _ isOpen_interior) hCov
  obtain ⟨r, hr, hchoose⟩ := exists_measurable_patch_choice U hU g hg s
  have hrRep (q : Y) : ∃ i ∈ s, r q ∈ K i ∧ p (r q) = q := by
    obtain ⟨i, hi, x, hx, hpq⟩ := mem_iUnion₂.mp (hs (mem_univ q))
    obtain ⟨j, hj, hqj, hrq⟩ := hchoose q ⟨i, hi, x, interior_subset hx, hpq⟩
    obtain ⟨y, hy, rfl⟩ := hqj
    change r (p y) = (e j).symm (p y) at hrq
    have hry : r (p y) = y := by
      rw [hrq, congrFun (hpe j) y]
      exact (e j).left_inv (hKs j hy)
    exact ⟨j, hj, hry.symm ▸ hy, congrArg p hry⟩
  refine ⟨r, ⋃ i ∈ s, K i, hr, s.finite_toSet.isCompact_biUnion (fun i _ => hKc i),
    fun q => (hrRep q).choose_spec.2.2, fun q => ?_⟩
  obtain ⟨i, hi, hri, _⟩ := hrRep q
  exact mem_iUnion₂.mpr ⟨i, hi, hri⟩

end Langlands.Topology
