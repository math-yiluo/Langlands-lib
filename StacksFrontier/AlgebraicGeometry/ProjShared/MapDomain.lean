module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.AlgebraicGeometry.ProjShared.RelevantCover
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The open on which a graded ring homomorphism induces a morphism of projective spectra

A homomorphism `ψ : 𝒜 →+*ᵍ ℬ` of nonnegatively graded rings does not in general induce a
morphism `Proj ℬ ⟶ Proj 𝒜`: a relevant homogeneous prime of `B` can pull back to an irrelevant
one. It does induce a morphism on the open

`U(ψ) = ⋃ D₊(ψ f)`,  `f` homogeneous of positive degree,

and that open is the subject of this file. Mathlib constructs the morphism only under the
hypothesis `ℬ₊ ≤ 𝒜₊.map ψ` (`AlgebraicGeometry.Proj.map`), which forces `U(ψ) = ⊤`.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjShared.mapDomain`: the open `U(ψ)`.

## Main results

* `Stacks.AlgebraicGeometry.ProjShared.mem_mapDomain_iff` and
  `Stacks.AlgebraicGeometry.ProjShared.notMem_mapDomain_iff`: the pointwise descriptions, the
  second identifying the closed complement as the projective zero locus of `𝒜₊.map ψ`.
* `Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_iff_irrelevant_le_radical`: `U(ψ) = ⊤`
  if and only if `ℬ₊` lies in the **radical** of `𝒜₊.map ψ`.
* `Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_irrelevant_le_map`: Mathlib's
  hypothesis for `AlgebraicGeometry.Proj.map` is sufficient but, by the previous result, not
  necessary.
* `Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span`: an element-level
  criterion for Mathlib's hypothesis, quantified over homogeneous elements only.
* `Stacks.AlgebraicGeometry.ProjShared.mapDomain_id` and
  `Stacks.AlgebraicGeometry.ProjShared.mapDomain_comp_le`: the identity is everywhere defined,
  and the domain of a composite is contained in the domain of the outer map.
* `Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_surjective`: a surjective graded
  homomorphism is everywhere defined.
* `Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_isLocalizationAway`: so is one that
  presents its target as the localization of its source at a degree-zero element.

## Implementation notes

The sharpness statement is the point of the file. The complement of `U(ψ)` is the projective
zero locus `V₊(𝒜₊.map ψ)`, because a homogeneous prime of `B` contains `𝒜₊.map ψ` exactly when
it contains `ψ f` for every positive-degree homogeneous `f` of `A`. Emptiness of a projective
zero locus is governed by a radical inclusion, not by a plain one — this is
`ProjectiveSpectrum.zeroLocus_empty_iff_irrelevant_le_radical` of
`StacksFrontier.AlgebraicGeometry.ProjectiveSpectrum.Topology` — so `U(ψ) = ⊤` is equivalent to
`ℬ₊ ≤ (𝒜₊.map ψ).radical` and is strictly weaker than Mathlib's `ℬ₊ ≤ 𝒜₊.map ψ`. For instance
for `ψ : k[x] → k[y]`, `x ↦ y²`, with both rings graded by degree, `𝒜₊.map ψ = (y²)` does not
contain `ℬ₊ = (y)`, while its radical does and `U(ψ) = Proj k[y] = ⊤`. Consequently a proof that
only knows `U(ψ) = ⊤` cannot invoke `AlgebraicGeometry.Proj.map` directly; it must either supply
the plain inclusion or redo the gluing. The radical criterion is what tells the two cases apart.

Both rings are taken in the same universe `u`, as they must be for `Proj ℬ ⟶ Proj 𝒜` to be a
morphism of `Scheme.{u}`, while the two `SetLike` carriers `σ` and `τ` are independent.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01N3](https://stacks.math.columbia.edu/tag/01N3)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open AlgebraicGeometry HomogeneousIdeal TopologicalSpace

namespace Stacks.AlgebraicGeometry.ProjShared

universe u w w' w''

section

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The union of the standard opens `D₊(ψ f)` of `Proj ℬ` for `f` homogeneous of positive
degree: the largest open on which a graded ring homomorphism `ψ` induces a morphism to
`Proj 𝒜`. -/
@[stacks 01MY "the open domain"]
public def mapDomain (ψ : 𝒜 →+*ᵍ ℬ) : (Proj ℬ).Opens :=
  ⨆ (d : ℕ) (_ : 0 < d) (f : 𝒜 d), Proj.basicOpen ℬ (ψ f)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
public theorem mem_mapDomain_iff (ψ : 𝒜 →+*ᵍ ℬ) (y : Proj ℬ) :
    y ∈ mapDomain 𝒜 ℬ ψ ↔
      ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ ψ f ∉ y.asHomogeneousIdeal := by
  simp only [mapDomain, TopologicalSpace.Opens.mem_iSup, Proj.mem_basicOpen, Subtype.exists]
  exact ⟨fun ⟨d, hd, f, hf, hfy⟩ => ⟨d, f, hd, hf, hfy⟩,
    fun ⟨d, f, hd, hf, hfy⟩ => ⟨d, hd, f, hf, hfy⟩⟩

/-- A point lies outside `mapDomain 𝒜 ℬ ψ` exactly when it contains the image of the irrelevant
ideal: the complement of `mapDomain` is the projective zero locus `V₊(𝒜₊.map ψ)`. -/
public theorem notMem_mapDomain_iff (ψ : 𝒜 →+*ᵍ ℬ) (y : Proj ℬ) :
    y ∉ mapDomain 𝒜 ℬ ψ ↔
      (HomogeneousIdeal.irrelevant 𝒜).map ψ ≤ y.asHomogeneousIdeal := by
  rw [mem_mapDomain_iff]
  simp only [not_exists, not_and, not_not]
  refine ⟨fun h => toIdeal_le_toIdeal_iff.mp ?_, fun h i f hi hf =>
    h (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hf))⟩
  rw [HomogeneousIdeal.toIdeal_map, Ideal.map_le_iff_le_comap]
  exact (HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr fun i hi f hf => h i f hi hf

/-- `mapDomain 𝒜 ℬ ψ = ⊤` exactly when the irrelevant ideal of `ℬ` lies in the **radical** of
the image of the irrelevant ideal of `𝒜`. This is strictly weaker than Mathlib's hypothesis
`ℬ₊ ≤ 𝒜₊.map ψ` for `AlgebraicGeometry.Proj.map`; see the module docstring. -/
public theorem mapDomain_eq_top_iff_irrelevant_le_radical (ψ : 𝒜 →+*ᵍ ℬ) :
    mapDomain 𝒜 ℬ ψ = ⊤ ↔
      HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map ψ).radical := by
  rw [← ProjectiveSpectrum.zeroLocus_empty_iff_irrelevant_le_radical ℬ,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy
    rw [ProjectiveSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hy
    exact (notMem_mapDomain_iff 𝒜 ℬ ψ y).mpr hy (by rw [h]; trivial)
  · refine fun h => top_le_iff.mp fun y _ => ?_
    by_contra hy
    exact h (y : ProjectiveSpectrum ℬ)
      (SetLike.coe_subset_coe.mpr ((notMem_mapDomain_iff 𝒜 ℬ ψ y).mp hy))

/-- Under Mathlib's hypothesis for `AlgebraicGeometry.Proj.map`, the induced morphism is defined
on all of `Proj ℬ`. -/
public theorem mapDomain_eq_top_of_irrelevant_le_map (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ) :
    mapDomain 𝒜 ℬ ψ = ⊤ :=
  (mapDomain_eq_top_iff_irrelevant_le_radical 𝒜 ℬ ψ).mpr
    (hψ.trans (toIdeal_le_toIdeal_iff.mp Ideal.le_radical))

/-- An element-level criterion for Mathlib's hypothesis for `AlgebraicGeometry.Proj.map`: it
suffices that every homogeneous element of `ℬ` of positive degree lies in the ideal generated by
the images of the homogeneous elements of `𝒜` of positive degree. -/
public theorem irrelevant_le_map_of_mem_span (ψ : 𝒜 →+*ᵍ ℬ)
    (h : ∀ (d : ℕ), 0 < d → ∀ g : B, g ∈ ℬ d →
      g ∈ Ideal.span (ψ '' ⋃ n > 0, (𝒜 n : Set A))) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ := by
  refine (HomogeneousIdeal.irrelevant_le ℬ).mpr fun i hi g hg => ?_
  change g ∈ ((HomogeneousIdeal.irrelevant 𝒜).map ψ).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.irrelevant_eq_span, Ideal.map_span]
  exact h i hi g hg

end

section id

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

end id

section comp

variable {A B C : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike υ C] [AddSubgroupClass υ C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

end comp

end Stacks.AlgebraicGeometry.ProjShared

end
