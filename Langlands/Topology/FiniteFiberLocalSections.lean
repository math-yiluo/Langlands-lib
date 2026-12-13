import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Local sections of maps with finite fibres -/

open Set Filter Topology

namespace Langlands

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  {f : X → Y}

/-- Local sections through a finite fibre enumerate all nearby fibres of the same
cardinality if each section is continuous at the base point. -/
theorem eventually_fiberEquiv_of_local_sections {y : Y} [Finite (f ⁻¹' {y})]
    (s : (f ⁻¹' {y}) → Y → X)
    (hs : ∀ i, s i y = i.val ∧ ContinuousAt (s i) y ∧
      ∀ᶠ z in 𝓝 y, f (s i z) = z)
    (hcard : ∀ᶠ z in 𝓝 y, Finite (f ⁻¹' {z}) ∧ Nat.card (f ⁻¹' {z}) = Nat.card (f ⁻¹' {y})) :
    ∀ᶠ z in 𝓝 y, ∃ e : (f ⁻¹' {y}) ≃ (f ⁻¹' {z}), ∀ i, (e i).val = s i z := by
  have hfinite : (f ⁻¹' {y}).Finite := Set.toFinite _
  obtain ⟨U, hU, hsep⟩ := hfinite.t2_separation
  have hmem : ∀ᶠ z in 𝓝 y, ∀ i : f ⁻¹' {y}, s i z ∈ U i.val := by
    refine Filter.eventually_all.mpr fun i => (hs i).2.1.eventually_mem ?_
    exact (hU i.val).2.mem_nhds (by rw [(hs i).1]; exact (hU i.val).1)
  have hright : ∀ᶠ z in 𝓝 y, ∀ i, f (s i z) = z :=
    Filter.eventually_all.mpr fun i => (hs i).2.2
  filter_upwards [hcard, hmem, hright] with z ⟨hfin, hcardz⟩ hz hsright
  have := hfin
  let k : (f ⁻¹' {y}) → (f ⁻¹' {z}) := fun i => ⟨s i z, hsright i⟩
  have hk : Function.Injective k := by
    intro i j hij
    by_contra hne
    have hd := hsep i.property j.property (fun e => hne (Subtype.ext e))
    have he : s i z = s j z := congrArg Subtype.val hij
    exact Set.disjoint_left.mp hd (hz i) (he ▸ hz j)
  exact ⟨Equiv.ofBijective k (hk.bijective_of_nat_card_le hcardz.le), fun _ => rfl⟩

variable {V : Set Y} {n : ℕ}

/-- The image of a closed set is relatively closed on an open set where the
fibres have constant finite cardinality and admit local sections through each point. -/
theorem isClosed_subtype_preimage_image_of_local_sections (hV : IsOpen V)
    (hcard : ∀ y ∈ V, Finite (f ⁻¹' {y}) ∧ Nat.card (f ⁻¹' {y}) = n)
    (hs : ∀ x, f x ∈ V → ∃ s : Y → X, s (f x) = x ∧ ContinuousAt s (f x) ∧
      ∀ᶠ z in 𝓝 (f x), f (s z) = z)
    {C : Set X} (hC : IsClosed C) :
    IsClosed (Subtype.val ⁻¹' (f '' C) : Set V) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have := (hcard y.val y.property).1
  have hsections : ∀ i : f ⁻¹' {y.val}, ∃ s : Y → X,
      s y.val = i.val ∧ ContinuousAt s y.val ∧ ∀ᶠ z in 𝓝 y.val, f (s z) = z := by
    intro i
    have hi : f i.val = y.val := i.property
    simpa only [hi] using hs i.val (show f i.val ∈ V from hi.symm ▸ y.property)
  choose s hsec using hsections
  have hnear : ∀ᶠ z in 𝓝 y.val, Finite (f ⁻¹' {z}) ∧
      Nat.card (f ⁻¹' {z}) = Nat.card (f ⁻¹' {y.val}) := by
    filter_upwards [hV.mem_nhds y.property] with z hz
    exact ⟨(hcard z hz).1, (hcard z hz).2.trans (hcard y.val y.property).2.symm⟩
  have hav : ∀ᶠ z in 𝓝 y.val, ∀ i, s i z ∈ Cᶜ := by
    refine Filter.eventually_all.mpr fun i => (hsec i).2.1.eventually_mem ?_
    have hi : i.val ∈ Cᶜ := fun h => hy ⟨i.val, h, i.property⟩
    exact hC.isOpen_compl.mem_nhds (by rw [(hsec i).1]; exact hi)
  have hnot : ∀ᶠ z in 𝓝 y.val, z ∈ (f '' C)ᶜ := by
    filter_upwards [eventually_fiberEquiv_of_local_sections s hsec hnear, hav] with z ⟨e, he⟩ hz
    rintro ⟨x, hxc, hxz⟩
    obtain ⟨i, hi⟩ := e.surjective (⟨x, hxz⟩ : f ⁻¹' {z})
    have hix : s i z = x := (he i).symm.trans (congrArg Subtype.val hi)
    exact hz i (hix ▸ hxc)
  exact continuous_subtype_val.continuousAt.eventually_mem hnot

/-- A continuous map restricted over an open set with constant finite fibres
and local sections through every point of those fibres is proper. -/
theorem isProperMap_restrictPreimage_of_local_sections (hf : Continuous f) (hV : IsOpen V)
    (hcard : ∀ y ∈ V, Finite (f ⁻¹' {y}) ∧ Nat.card (f ⁻¹' {y}) = n)
    (hs : ∀ x, f x ∈ V → ∃ s : Y → X, s (f x) = x ∧ ContinuousAt s (f x) ∧
      ∀ᶠ z in 𝓝 (f x), f (s z) = z) :
    IsProperMap (V.restrictPreimage f) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf.subtype_map (fun _ hx => hx), ?_, ?_⟩
  · intro S hS
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.mp hS
    have he : V.restrictPreimage f '' (Subtype.val ⁻¹' C) =
        (Subtype.val ⁻¹' (f '' C) : Set V) := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x.val, hx, congrArg Subtype.val hxy⟩,
        fun ⟨x, hx, hxy⟩ =>
          ⟨⟨x, show f x ∈ V from hxy.symm ▸ y.property⟩, hx, Subtype.ext hxy⟩⟩
    rw [he]
    exact isClosed_subtype_preimage_image_of_local_sections hV hcard hs hC
  · intro y
    apply Set.Finite.isCompact
    have hfin : (f ⁻¹' {y.val} : Set X).Finite := (hcard y.val y.property).1
    exact (hfin.preimage Subtype.val_injective.injOn).subset
      (fun _ hx => congrArg Subtype.val hx)

end Langlands
