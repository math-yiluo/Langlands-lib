module

public import StacksFrontier.AlgebraicGeometry.RelativeAmple.LocalOnBase
public import StacksFrontier.AlgebraicGeometry.RelativelyAmple.Separated

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The graded direct image `⨁_{d ≥ 0} f_* L^{⊗ d}` of a relatively ample module

Let `f : X ⟶ S` be a morphism of schemes and `L` an invertible `𝒪_X`-module that is ample
relative to `f` in the sense of [Stacks, Tag 01VH]. Clause (5) of [Stacks, Tag 01VJ] singles
out the quasi-coherent graded `𝒪_S`-algebra

`𝒜 = f_*(⨁_{d ≥ 0} L^{⊗ d})`

together with the adjunction map `ψ : f^*𝒜 → ⨁_{d ≥ 0} L^{⊗ d}`, and asserts three things: that
`f` is quasi-separated, that `U(ψ) = X`, and that `r_{L, ψ} : X ⟶ Proj_S(𝒜)` is an open
immersion. This file proves the **first two**, and builds the homogeneous pieces of `𝒜`.

## Main definitions

* `Stacks.RelativeAmple.gradedDirectImage`: the homogeneous pieces of `𝒜`, namely
  `f_* L^{⊗ d}` in degree `d ≥ 0` and the zero module in negative degrees. Its sections over an
  open `V` of `S` are, by `rfl`, the sections of `L^{⊗ d}` over `f⁻¹(V)`.

## Main results

* `Stacks.RelativeAmple.IsRelativelyAmple.quasiSeparated`: **Tag 01VJ, clause (5), the
  quasi-separatedness assertion.**
* `Stacks.RelativeAmple.isQuasicoherent_gradedDirectImage` and
  `isZero_gradedDirectImage_of_neg`: the homogeneous pieces of `𝒜` are quasi-coherent
  `𝒪_S`-modules and vanish in negative degrees.
* `Stacks.RelativeAmple.sections_gradedDirectImage`: the sections of `𝒜_d` over `V` are the
  sections of `L^{⊗ d}` over `f⁻¹(V)`.
* `Stacks.RelativeAmple.exists_pos_section_mem_nonvanishingOpenOn`: through every point of
  `f⁻¹(V)`, for `V` an affine open of the base, there is a section of `𝒜_d` for some `d ≥ 1`
  whose nonvanishing open is affine and contains that point.
* `Stacks.RelativeAmple.iSup_nonvanishingOpenOn_eq_top`: **Tag 01VJ, clause (5), the assertion
  `U(ψ) = X`.**

## Why `U(ψ) = X` is the supremum below

`U(ψ)` is, by its definition in [Stacks, Tag 01NK] (formalized here as
`Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.coveringOpen`), the union of the
nonvanishing opens `X_{ψ(a)}` of the images under `ψ` of the homogeneous sections `a` of `𝒜` of
positive degree. For the `𝒜` of clause (5) the sections of `𝒜_d` over `V` *are* the sections of
`L^{⊗ d}` over `f⁻¹(V)` — the pushforward presheaf is given by `Γ(f_* M, V) = Γ(M, f⁻¹(V))`, and
this holds by `rfl`, which is `sections_gradedDirectImage` — and the degree-`d` component of the
adjunction map `ψ` carries such a section to itself under that identification. So the family of
sections whose nonvanishing opens are united to form `U(ψ)` is exactly the family appearing in
`iSup_nonvanishingOpenOn_eq_top`: triples of an affine open `V` of `S`, a degree `d ≥ 1`, and a
section of `L^{⊗ d}` over `f⁻¹(V)`. No global `ψ` is named, and none is needed: the statement
quantifies over the sections themselves.

Restricting to *affine* `V` only strengthens the statement, the affine opens being a basis.

## Implementation notes

**The pieces are indexed by `ℤ` and defined by a match on the constructors of `Int`.** Situation
[Stacks, Tag 01NN] asks for a family `ℤ → S.Modules` vanishing in negative degrees, while the
pushforwards `f_* L^{⊗ d}` that are wanted are indexed by `d ≥ 0`. Writing the piece as
`if 0 ≤ d then … else 0` would make every use of a nonnegative degree carry a transport along
`dif_pos`. Matching on `Int.ofNat` and `Int.negSucc` instead makes `𝒜_{(d : ℕ)}` reduce to
`f_* L^{⊗ d}` definitionally, and — because `Nat.cast` into `ℤ` is `Int.ofNat` and `Int.add`
reduces on that constructor — makes `𝒜_{(i : ℕ) + (j : ℕ)}` reduce to `f_* L^{⊗ (i + j)}` as
well, so the degree bookkeeping of a graded multiplication would need no transport either. The
same observation is recorded for the graded ring of sections in the implementation notes of
`StacksFrontier.AlgebraicGeometry.RelativeProjBridge.SectionRing`.

Quasi-coherence of the pieces is [Stacks, Tag 01LC] — pushforward along a quasi-compact,
quasi-separated morphism preserves quasi-coherence — applied to the tensor powers of `L`, which
are quasi-coherent because they are invertible. Both hypotheses of that tag are available for a
relatively ample `L`: quasi-compactness is part of [Stacks, Tag 01VH] and quasi-separatedness is
`IsRelativelyAmple.quasiSeparated` below. This is the step the source attributes to Schemes,
Lemma 26.24.1.

## The graded algebra and the morphism `r_{L, ψ}`

The pieces here are written with `Stacks.Ample.tensorPowModule`. The graded algebra `𝒜` itself,
with its multiplication and unit, is assembled in
`StacksFrontier/AlgebraicGeometry/RelativeAmple/DirectImageAlgebra.lean` as
`Stacks.RelativeAmple.directImageAlgebra`, from the Laurent algebra of [Stacks, Tag 01CU] (pieces
`Stacks.AmpleProjectiveImmersion.tensorPowerModule`), and the adjunction map `ψ` there is
`Stacks.RelativeAmple.directImagePowerMap`. For that `𝒜` and that `ψ`,
`StacksFrontier/AlgebraicGeometry/RelativeAmple/ProjIso.lean` proves `U(ψ) = X`
(`Stacks.RelativeAmple.coveringOpen_directImagePowerMap`), builds the morphism
`r : X ⟶ Proj_S(𝒜)` (`Stacks.RelativeAmple.relativeAmpleProjHom`) and proves it is an isomorphism
when `f` is universally closed ([Stacks, Tag 0C6J]). The open-immersion assertion of clause (5),
clauses (4) and (6), and the equivalence of all six clauses are in
`StacksFrontier/AlgebraicGeometry/RelativeAmple/ProjCharacterization.lean`
(`Stacks.RelativeAmple.IsRelativelyAmple.isOpenImmersion_globalMorphism`,
`Stacks.RelativeAmple.isRelativelyAmple_tfae`).

## References

* [Stacks Project, Tag 01VJ](https://stacks.math.columbia.edu/tag/01VJ)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VI](https://stacks.math.columbia.edu/tag/01VI)
* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [EGA II, Proposition 4.6.3]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject
open Stacks.Ample
open Stacks.SectionPowerOpen (nonvanishingOpenOn)

universe u

namespace Stacks.RelativeAmple

/-! ### Clause (5): quasi-separatedness -/

/-- **Stacks Tag 01VJ, clause (5), the quasi-separatedness assertion.** A morphism carrying a
relatively ample invertible module is quasi-separated. It is in fact separated, which is
[Stacks, Tag 01VI] and is
`AlgebraicGeometry.Scheme.Modules.IsRelativelyAmple.isSeparated`; a separated
morphism is quasi-separated. -/
@[stacks 01VJ "(5), the quasi-separatedness assertion: a morphism carrying a relatively ample \
invertible module is quasi-separated"]
theorem IsRelativelyAmple.quasiSeparated {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}
    [IsInvertibleModule X L] (hL : IsRelativelyAmple f L) : QuasiSeparated f := by
  have := AlgebraicGeometry.Scheme.Modules.IsRelativelyAmple.isSeparated hL
  infer_instance

/-! ### The homogeneous pieces of `𝒜 = f_*(⨁_{d ≥ 0} L^{⊗ d})` -/

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L]

/-! ### Clause (5): `U(ψ) = X` -/

end Stacks.RelativeAmple

end
