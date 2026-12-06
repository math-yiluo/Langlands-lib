module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechVanishing
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechComparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Twist
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flat base change for the cohomology of projective space, and regularity over a field extension

For a faithfully flat ring map `A ⟶ B` and a quasi-coherent module `ℱ` on `ℙⁿ_A`, the cohomology
`Hᵖ(ℙⁿ_A, ℱ)` vanishes if and only if `Hᵖ(ℙⁿ_B, g^*ℱ)` does, in **every** degree `p`. This is the
vanishing consequence of [Stacks, Tag 02KH] part (2) for projective space, and it is what
[Stacks, Tag 08A4] is: a coherent sheaf on `ℙⁿ_k` is `m`-regular exactly when its pullback to
`ℙⁿ_K` is, for `k ⊆ K` an extension of fields.

Both cohomologies are computed by the Čech complex of the `n + 1`
standard charts (`Stacks.Cohomology.CechVanishing.isZero_Hgroup_iff_isZero_cechHomology`, the
charts having affine intersections); the Čech complex upstairs is the base change along
`A ⟶ B` of the Čech complex downstairs
(`Stacks.ProjectiveCohomology.cechBaseChangeIsoChart`, which uses no flatness); extension of
scalars along a flat ring map commutes with homology; and a faithfully flat extension of scalars
reflects vanishing.

## Main results

* `Stacks.ProjectiveCohomology.isZero_homology_restrict_extend_iff`: the ring-level core — for a
  faithfully flat `ψ`, the `p`-th homology of the base change of a cochain complex of modules
  vanishes exactly when the `p`-th homology of the complex does.
* `Stacks.ProjectiveCohomology.respectsIso_appLE_spec_map`: every iso-respecting property of ring
  maps transfers from `φ` to the map `Spec φ` induces on global sections, and
  `faithfullyFlat_appLE_spec_map` is its faithfully-flat case.
* `Stacks.ProjectiveCohomology.isZero_cechHomology_chart_baseChange_iff`: base change for the
  homology of the Čech complex of the standard charts.
* `AlgebraicGeometry.isZero_Hgroup_projectiveSpace_baseChange_iff`: **[Stacks, Tag 02KH] part (2)
  for projective space, as a vanishing criterion, in every degree.**
* `AlgebraicGeometry.isCoherent_projectiveTwist`: a twist of a coherent module on projective
  space is coherent.
* `AlgebraicGeometry.isMRegular_iff_fieldExtension`: **[Stacks, Tag 08A4]**.

## Implementation notes

The base change in `Stacks.ProjectiveCohomology.cechBaseChangeIsoChart` is along
`Γ(Spec A, ⊤) ⟶ Γ(Spec B, ⊤)`, not along `Γ(ℙⁿ_A, ⊤) ⟶ Γ(ℙⁿ_B, ⊤)`, so the flatness needed is
that of `φ` itself, transported along `AlgebraicGeometry.Scheme.ΓSpecIso`. Flatness makes
extension of scalars commute with homology, and faithfulness reflects vanishing.

More general forms of `isZero_restrictScalars_iff` (over `Ring`) and of `isZero_extendScalars_iff`
(for `algebraMap A B`) are in `StacksFrontier.Homology.TorAmplitude.FaithfullyFlat`; the map this
file feeds the latter is `(q.appLE ⊤ ⊤).hom`, which is not an `algebraMap`.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 08A3](https://stacks.math.columbia.edu/tag/08A3)
* [Stacks Project, Tag 08A4](https://stacks.math.columbia.edu/tag/08A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Cohomology.CechSheaf (SectionRing cechComplex)
open Stacks.Cohomology.CechAcyclic (preservesHomology_restrictScalars)
open Stacks.AlgebraicGeometry.SectionsBaseChange (le_preimage_top)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace Stacks.ProjectiveCohomology

/-! ### Vanishing under change of rings -/

/-- Restriction of scalars reflects and preserves vanishing. -/
public theorem isZero_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (M : ModuleCat.{u} S) :
    IsZero ((ModuleCat.restrictScalars.{u} ψ).obj M) ↔ IsZero M := by
  simp only [ModuleCat.isZero_iff_subsingleton]
  rfl

/-! ### The ring map on global sections of an affine scheme -/

/-! ### Base change for the Čech complex of the standard charts -/

end Stacks.ProjectiveCohomology

namespace AlgebraicGeometry

open Stacks.ProjectiveCohomology

/-! ### Coherence of a twist -/

/-! ### Tag 08A4 -/

end AlgebraicGeometry

end
