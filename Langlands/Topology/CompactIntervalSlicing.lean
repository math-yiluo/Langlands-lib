import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! # Gluing along a compact interval

An interval property that holds on small subintervals and glues at
shared endpoints holds on the whole compact interval. A compact fiber
of a continuous real-valued map can be enlarged to a small slab in
any open neighborhood of that fiber.
-/

open Set

namespace Langlands.Topology

/-- Local validity and gluing across a common endpoint imply an interval property. -/
theorem interval_of_local_and_adjacent {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hlocal : ∀ t ∈ Icc a b, ∃ u v, u < t ∧ t < v ∧
      ∀ l r, a ≤ l → l ≤ r → r ≤ b → u ≤ l → r ≤ v → P l r)
    (hglue : ∀ l t r, a ≤ l → l ≤ t → t ≤ r → r ≤ b → P l t → P t r → P l r) :
    P a b := by
  let T := {t ∈ Icc a b | P a t}
  have haT : a ∈ T := by
    obtain ⟨_, _, hlu, hur, hloc⟩ := hlocal a ⟨le_rfl, hab⟩
    exact ⟨⟨le_rfl, hab⟩, hloc a a le_rfl le_rfl hab hlu.le hur.le⟩
  have hTne : T.Nonempty := ⟨a, haT⟩
  have hTb : BddAbove T := ⟨b, fun _ ht => ht.1.2⟩
  let t := sSup T
  have htb : t ≤ b := csSup_le hTne fun _ hx => hx.1.2
  obtain ⟨u, v, hu, hv, hlocr⟩ := hlocal t ⟨le_csSup hTb haT, htb⟩
  obtain ⟨l, hlT, hul⟩ := exists_lt_of_lt_csSup hTne hu
  let r := min b v
  have htr : t ≤ r := le_min htb hv.le
  have hlr : l ≤ r := (le_csSup hTb hlT).trans htr
  have hrT : r ∈ T := ⟨⟨hlT.1.1.trans hlr, min_le_left _ _⟩,
    hglue a l r le_rfl hlT.1.1 hlr (min_le_left _ _) hlT.2
      (hlocr l r hlT.1.1 hlr (min_le_left _ _) hul.le (min_le_right _ _))⟩
  have hbt : b ≤ t := by
    by_contra! h
    exact (not_lt_of_ge (le_csSup hTb hrT)) (lt_min h hv)
  have hbr : b = r := (min_eq_left (hbt.trans hv.le)).symm
  exact (hbr ▸ (show P a r from hrT.2))

/-- If an open set contains one fiber of a continuous real-valued map on a compact set,
then it contains the part of the compact set over a closed interval around that fiber. -/
theorem exists_interval_slice_subset {X : Type*} [TopologicalSpace X]
    {K O : Set X} (hK : IsCompact K) (hO : IsOpen O) {f : X → ℝ} (hf : Continuous f)
    {t : ℝ} (h : K ∩ f ⁻¹' {t} ⊆ O) :
    ∃ a b, a < t ∧ t < b ∧ K ∩ f ⁻¹' Icc a b ⊆ O := by
  let T := f '' (K \ O)
  have hT : IsClosed T := ((hK.diff hO).image hf).isClosed
  have ht : t ∈ Tᶜ := by
    rintro ⟨x, ⟨hx, hxO⟩, hxt⟩
    exact hxO (h ⟨hx, mem_singleton_iff.mpr hxt⟩)
  obtain ⟨a, b, _, hn, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hT.isOpen_compl.mem_nhds ht)
  obtain ⟨hat, htb⟩ := Icc_mem_nhds_iff.mp hn
  refine ⟨a, b, hat, htb, fun x hx => ?_⟩
  by_contra hxO
  exact (hsub hx.2) ⟨x, ⟨hx.1, hxO⟩, rfl⟩

end Langlands.Topology
