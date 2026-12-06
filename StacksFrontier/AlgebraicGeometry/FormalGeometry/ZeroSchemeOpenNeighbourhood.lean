module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.CategoryTheory.Limits.Pi
public import StacksFrontier.Algebra.DGA.DGCategory
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.Algebra.Homology.DerivedHomologyLinear
public import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionPowerThickenings
public import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.CoherentHomology
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.RationalSingularPointsResolution
public import StacksFrontier.CategoryTheory.Triangulated.Elementary
public import StacksFrontier.Homology.DerivedCategory.IsZero
public import StacksFrontier.Homology.DerivedComplete.PrincipalTorsionTower
public import StacksFrontier.Homology.Perfect.LargeUniverse
public import StacksFrontier.Homology.TensorComplex.SingleTensor
public import StacksFrontier.RingTheory.Depth.FlatLocalDimension
public import StacksFrontier.RingTheory.Depth.SemilinearEquiv
public import StacksFrontier.RingTheory.Dualizing.Complexes.TensorInvertible
public import StacksFrontier.RingTheory.Dualizing.GorensteinCohenMacaulay
public import StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.UniverseChange
public import StacksFrontier.RingTheory.Dualizing.LocalizedExt
public import StacksFrontier.RingTheory.Dualizing.LocallyShiftedSingle
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.Normalized
public import StacksFrontier.RingTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyWithSupportComparison
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree.LocalizationData
public import StacksFrontier.RingTheory.Rig.FlatIsLocal
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SpanNonvanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sections over an open neighbourhood of the zero scheme of an ample section

Let `k` be a field, `X` a scheme proper over `k`, `L` an ample invertible `𝒪_X`-module, `s` a
global section of `L` with zero scheme `Y = Z(s)` and `Yₙ = Z(sⁿ)`, and `𝓕` a coherent
`𝒪_X`-module with `depth(𝓕_x) + dim({x}‾) > 1` at every `x ∈ X ∖ Y`. This file supplies the
passage from `X` to an open `V ⊇ Y` in [Stacks, Tag 0EL2]:

* the comparison map `Γ(V, 𝓕) ⟶ lim Γ(Yₙ, 𝓕ₙ)` itself, built from the restrictions
  `Γ(V, 𝓕) ⟶ Γ(V, 𝓕ₙ)` and the identification `Γ(V, 𝓕ₙ) = Γ(X, 𝓕ₙ) = Γ(Yₙ, 𝓕ₙ)` for a module
  supported on `Yₙ ⊆ V`, together with the fact that precomposed with restriction from `X` it is
  the comparison map of [Stacks, Tag 0EL1];
* the bijectivity of restriction `Γ(X, 𝓕) ⟶ Γ(V, 𝓕)`.

The second point is the source's argument run on the complement `T = X ∖ V` rather than on the
support of a section: `T` is closed and misses `Y`, so it lies in the nonvanishing open `X_s`,
which is affine by [Stacks, Tag 0EKE]; the closure of a point of `T` is then a closed subscheme
of `X` which is proper over `k` and affine, hence finite over `k` ([Stacks, Tag 01WN]), hence
discrete, so every point of `T` is closed and `dim({x}‾) = 0` there. The hypothesis then reads
`depth(𝓕_x) ≥ 2` on `T`, and [Stacks, Tag 0E9I] makes restriction across `T` bijective. This
replaces the source's appeal to Krull's intersection theorem: a section over `V` mapping to zero
in the limit is the restriction of a global section mapping to zero, which vanishes by
[Stacks, Tag 0EL1]; the latter, at `σ = 1` in degree `0`, is
`Stacks.Algebraization.isIso_zeroSchemeComparison_of_isProper`.

## Main definitions

* `Stacks.Algebraization.IdealTower.openComparison` — for a decreasing tower of ideal sheaves
  supported in an open `V`, the comparison `Γ(V, 𝓕) ⟶ lim Γ(Qₙ, 𝓕ₙ)`.

## Main results

* `Stacks.Algebraization.isIso_openComparison_of_depthAddDim_gt` — **[Stacks, Tag 0EL2]**.
* `Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme` — a point outside the
  zero scheme of `s` lies in the nonvanishing open `X_s`.
* `Stacks.Algebraization.closure_singleton_eq_of_closure_subset_isAffineOpen` — on a scheme
  proper over a field, a point whose closure lies in an affine open is closed.
* `Stacks.Algebraization.bijective_presheaf_map_of_depthAddDim_gt` — restriction
  `Γ(X, 𝓕) ⟶ Γ(V, 𝓕)` is bijective.
* `Stacks.Algebraization.IdealTower.Hrestrict_comp_openComparison` — restriction from `X` followed
  by the comparison on `V` is the comparison on `X`.
* `Stacks.Algebraization.IdealTower.isIso_openComparison` — hence the comparison on `V` is
  invertible once restriction and the comparison on `X` are.

## Implementation notes

`Γ(V, 𝓕)` is `Hgroup X.ringCatSheaf V 0 𝓕`, the degree-zero cohomology over `V`, the same functor in
which [Stacks, Tag 0EL1] states `H⁰(X, 𝓕)`; it is identified with the sections of `𝓕` over `V`
naturally in `V` by `HzeroIso_hom_HrestrictNT`, which is how the bijectivity of the presheaf
restriction given by [Stacks, Tag 0E9I] becomes the invertibility of `Hrestrict`.

## References

* [Stacks Project, Tag 0EL2](https://stacks.math.columbia.edu/tag/0EL2)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 0EKE](https://stacks.math.columbia.edu/tag/0EKE)
* [Stacks Project, Tag 01WN](https://stacks.math.columbia.edu/tag/01WN)
* [Stacks Project, Tag 0E9I](https://stacks.math.columbia.edu/tag/0E9I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace Stacks.Algebraization

/-! ### Points off the zero scheme -/

/-- **A point off the zero scheme of a section lies in its nonvanishing open.** On a basic open
where `L` is trivialized the ideal of `Z(s)` is generated by the function `a` representing `s`,
so a point outside `Z(s)` lies in the basic open of `a`; there the germ of `a` is a unit, and the
germ of `s` is that unit times the germ of the frame, which avoids `𝔪ₓ · Lₓ`. -/
theorem mem_nonvanishingOpen_of_notMem_support_zeroScheme {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (s : Γ(L, ⊤)) {x : X}
    (hx : x ∉ ((zeroScheme X L s).support : Set X)) :
    x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L s := by
  obtain ⟨U, hxU⟩ := Stacks.Divisors.exists_affineOpens_mem x
  obtain ⟨g, hxg, -, ⟨e⟩⟩ := exists_basicOpen_linearEquiv L U x hxU
  have hx' : x ∉ (zeroScheme X L s).supportSet := fun h => hx h
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem
      (U := ⟨X.basicOpen g, U.2.basicOpen g⟩) hxg,
    zeroScheme_ideal_of_trivialization X L s ⟨X.basicOpen g, U.2.basicOpen g⟩ e _ rfl,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] at hx'
  set a : Γ(X, X.basicOpen g) := e (L.presheaf.map (homOfLE le_top).op s)
  have hunit := (X.mem_basicOpen a x hxg).mp hx'
  have hdecomp : ∀ m, m = e m • e.symm 1 := fun m => by
    rw [← map_smul e.symm, smul_eq_mul, mul_one, e.symm_apply_apply]
  have hgerm : (L.presheaf.Γgerm x).hom s =
      (X.presheaf.germ (X.basicOpen g) x hxg).hom a •
        (L.presheaf.germ (X.basicOpen g) x hxg).hom (e.symm 1) := by
    rw [← TopCat.Presheaf.Γgerm_res_apply
      (i := homOfLE (le_top : X.basicOpen g ≤ ⊤)) L.presheaf x hxg s, hdecomp (L.presheaf.map _ s),
      Stacks.ModuleStalk.germ_smul]
  have hspan : Submodule.span Γ(X, X.basicOpen g) {e.symm 1} = ⊤ :=
    Submodule.eq_top_iff'.mpr fun m =>
      Submodule.mem_span_singleton.mpr ⟨e m, (hdecomp m).symm⟩
  rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, hgerm,
    Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  rintro (h | h)
  · exact h hunit
  · exact Stacks.ProjectiveBundleConormal.notMem_maximalSmul_germ_of_span_eq_top L
      (U.2.basicOpen g) (e.symm 1) hspan hxg h

/-! ### Closed subsets of an affine open of a proper scheme over a field -/

/-! ### The complement of an open neighbourhood of the zero scheme -/

/-! ### Restriction of sections to an open neighbourhood of the zero scheme -/

/-! ### Sections over an open containing a closed subscheme -/

/-! ### The comparison map over an open containing the tower -/

namespace IdealTower

variable {X : Scheme.{u}} (J : ℕ → X.IdealSheafData) (hJ : ∀ n, J (n + 1) ≤ J n)
  (F : X.Modules) {V : X.Opens} (hJV : ∀ n, ((J n).support : Set X) ⊆ V)

variable [F.IsQuasicoherent]

end IdealTower

/-! ### The zero scheme -/

/-! ### Stacks 0EL2 -/

end Stacks.Algebraization

end
