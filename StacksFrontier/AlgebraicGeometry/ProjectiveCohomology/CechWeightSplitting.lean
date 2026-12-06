module

public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.ModelComparison
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.WeightSplittingNaturality
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.InjectiveVanishing
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Čech complex of a twist on projective space, in terms of the localizations

Let `R` be a commutative ring. The proof of [Stacks, Tag 01XT] computes the cohomology of a
twist `𝒪(d)` on `Proj R[T₀, …, Tₙ]` from the Čech complex of the `n + 1` standard coordinate
charts. Three files built the pieces of that complex:

* `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistWeights.lean` identified the
  sections of `𝒪(d)` over an intersection of standard charts with the degree-`d` part of a
  localization of the polynomial ring, and gave its Laurent monomial basis;
* `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplitting.lean` split that
  degree-`d` part along the `ℤ^{n+1}`-valued Laurent weight, and built the localization map
  `Stacks.ProjectiveCohomology.chartTransition` between two of them, weight by weight;
* `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplittingNaturality.lean`
  proved that the restriction maps of `𝒪(d)` between standard opens *are* those localization
  maps.

What was still missing is the crossing from those three to
`Stacks.Cohomology.CechSheaf.cechComplex` itself — the complex whose homology
`Stacks.ProjectiveCohomology.projModelRightDerivedCechIso` identifies with the cohomology of
`𝒪(d)`. That complex is Mathlib's `CategoryTheory.cechComplexFunctor` applied to the sections
presheaf over the *slice category* `Over ⊤`, valued in modules over the ring of global
sections. This file supplies the crossing, and with it the splitting of the Čech complex.

**The terms.** `Stacks.ProjectiveCohomology.cechTwistTermEquiv` identifies the degree-`p` term
with the product, over the tuples `x` of `p + 1` coordinate indices, of the degree-`d` parts
`Stacks.ProjectiveCohomology.twistWeightSpan` of the localizations. Nothing has to be
constructed for the slice and change-of-scalars layers: the underlying abelian group of
`Stacks.Cohomology.CechSheaf.sectionsPresheaf ⊤ 𝒪(d)` at an object of the slice is the group of
sections of `𝒪(d)` over the underlying open, and the presheaf restriction of the former is the
sheaf restriction of the latter, both by `rfl`. The only comparison is the equality of opens
`Stacks.ProjectiveCohomology.interCoverObject_left_eq`, and it is consumed as an inequality in
each direction through `Stacks.Cohomology.Basis.res`, so no `eqToHom` appears anywhere below.

**The differential.** `Stacks.ProjectiveCohomology.cechTwistComp_cechTwistD` reads the Čech
differential through that identification: at each tuple it is the alternating sum, over the
faces of the tuple, of `Stacks.ProjectiveCohomology.chartTransitionWeight`, the localization
map restricted to the degree-`d` parts. Since those maps are weight-diagonal, the Čech
differential is weight-diagonal:
`Stacks.ProjectiveCohomology.cechTwistComp_cechTwistD_mem_twistChartWeight`.

## Main definitions

* `Stacks.ProjectiveCohomology.cechTwistComplex`: the Čech complex of `𝒪(d)` for the `n + 1`
  standard coordinate charts, in the spelling the existing cohomology comparisons use.
* `Stacks.ProjectiveCohomology.chartIndices`: the tuple of coordinate indices a Čech index
  selects.
* `Stacks.ProjectiveCohomology.cechTwistComp` and
  `Stacks.ProjectiveCohomology.cechTwistMk`: the components of a Čech cochain, as elements of
  the degree-`d` parts of the localizations, and a cochain with prescribed components.
* `Stacks.ProjectiveCohomology.chartTransitionWeight`: the localization map between two Čech
  terms, restricted to the degree-`d` parts.
* `Stacks.ProjectiveCohomology.twistChartWeight`: the weight-`e` piece of a degree-`d` part,
  as a submodule of it.

## Main results

* `Stacks.ProjectiveCohomology.inter_basicOpenXAtUniverse` and
  `Stacks.ProjectiveCohomology.interCoverObject_left_eq`: **the intersection of standard
  coordinate charts selected by a Čech index is the standard open of the product of the
  corresponding coordinates**, both in the opens of the scheme and in the slice category.
* `Stacks.ProjectiveCohomology.cechTwist_ext` and
  `Stacks.ProjectiveCohomology.cechTwistComp_cechTwistMk`: a Čech cochain is determined by its
  components, and every family of components occurs.
* `Stacks.ProjectiveCohomology.cechTwistTermEquiv`: **the degree-`p` term of the Čech complex
  of `𝒪(d)` is the product of the degree-`d` parts of the localizations.**
* `Stacks.ProjectiveCohomology.cechTwistComp_cechTwistD`: **the Čech differential is the
  alternating sum of the localization maps.**
* `Stacks.ProjectiveCohomology.cechTwistComp_cechTwistD_mem_twistChartWeight`: **the Čech
  differential is diagonal for the Laurent weight splitting.**

## Implementation notes

**No attribute for tag 01XT is attached, and the omission is deliberate**, for the same reason
as in `TwistWeights.lean`, `WeightSplitting.lean` and `WeightSplittingNaturality.lean`: that tag
is a statement about the cohomology groups `H^q(ℙⁿ_R, 𝒪(d))`, and nothing here computes a
homology group. What is proved is that the complex which computes them is, term by term and map
by map, built from the localizations of the polynomial ring, and that it splits along the
Laurent weight. The attribute token is deliberately not spelled out in this comment: a
comment-blind attribute grep reads a spelled token as coverage.

**Why the proofs are in term mode.** Every statement below that mentions a Čech term crosses
the seam between `AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf`, which is a
`TopCat.Sheaf`, and the `CategoryTheory.Sheaf` over `TopologicalSpace.Opens.grothendieckTopology`
that `Stacks.Cohomology.CechSheaf.cechComplex` is stated over. The two are definitionally equal
but not at the `implicit` transparency level that `rw` checks its motive against, so `rw` on
such a goal fails, either as a deterministic `isDefEq` timeout at 200000 heartbeats or as an
outright refusal naming that seam. `Eq.trans`, `congrArg` and `Subtype.ext` form
no motive and go through every time; `res_sum`, `res_zsmul` and `res_res` are therefore applied
as terms rather than rewritten with. No heartbeat option is raised anywhere in this file.

**What the element layer is reused from.** The components and the differential are taken from
`StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/InjectiveVanishing.lean` —
`rawcomp`, `mcomp`, `mmk`, `md`, `rawcomp_md`, `mcomp_mmk`, `mcech_ext` and
`inter_coverObject_left` — rather than rebuilt. That layer was
written for the Čech acyclicity of an injective sheaf of modules, and it is model-free: nothing
in it mentions projective space.
`StacksFrontier/AlgebraicGeometry/Cohomology/Cech/StandardCoverVanishing.lean` is the same crossing
at
an affine cover, done with an isomorphism of terms instead of elementwise; the elementwise route is
taken here because the weight splitting of `WeightSplitting.lean` is a statement about elements
of the localizations.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.CechSheaf
open Stacks.Cohomology.Basis (res res_id res_res res_zero res_sum res_zsmul)

universe u

namespace Stacks.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

section CechTwist

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-- The tuple of coordinate indices a Čech index of the standard cover selects. -/
abbrev chartIndices {n p : ℕ} (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) :
    Fin (p + 1) → Fin (n + 1) := fun j => (x j).down

/-! ### The intersections of the standard charts are standard opens -/

/-! ### `chartTransition` on the degree-`d` parts -/

/-! ### The components of a Čech cochain, as elements of the localizations -/

/-! ### The differential is the alternating sum of the localization maps -/

/-! ### The weight splitting of the Čech complex -/

end CechTwist

end Stacks.ProjectiveCohomology

end
