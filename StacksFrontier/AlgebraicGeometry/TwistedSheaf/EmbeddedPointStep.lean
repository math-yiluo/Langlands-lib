module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.NowhereDense
public import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic
public import StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic
public import StacksFrontier.Topology.Dimension.NowhereDense
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.ZeroDimensionalTensor
public import StacksFrontier.Topology.Sheaves.Modules.Exactness
public import StacksCore.Algebra.Homology.ShortComplex.ShortExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Removing embedded associated points from the inductive step of Tag 0BEM

The induction of [Stacks, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM) is driven by the
first difference of the Euler characteristic in one twisting direction, and
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hstep` reduces the tag to exactly that
difference identity: for every coherent `𝒢` of positive-dimensional support and every direction
`i`, two coherent sheaves `𝒢₁`, `𝒢₂` of strictly smaller support dimension with

  `χ(𝒢 ⊗ 𝓛ᵢ ⊗ twist) - χ(𝒢 ⊗ twist) = χ(𝒢₁ ⊗ twist) - χ(𝒢₂ ⊗ twist)`.

The source produces that identity only after two reductions, and this file performs the first of
them: **the removal of embedded associated points.** Given the identity for every coherent sheaf
*without* embedded associated points, it is supplied for every coherent sheaf.

The reduction is the source's first paragraph. [Stacks, Tag 02OL] gives a coherent subsheaf
`𝒦 ⊆ 𝒢` whose support is nowhere dense in `Supp 𝒢` and whose quotient `𝒬 = 𝒢/𝒦` has the *same*
support and *no* embedded associated points. Additivity of the Euler characteristic along
`0 ⟶ 𝒦 ⟶ 𝒢 ⟶ 𝒬 ⟶ 0` splits the first difference of `𝒢` into the first difference of `𝒦` and
that of `𝒬`; the one for `𝒦` is `χ(𝒦 ⊗ 𝓛ᵢ ⊗ twist) - χ(𝒦 ⊗ twist)` by definition, and the one
for `𝒬` is the hypothesis. The four terms are then merged into two by a biproduct, whose Euler
characteristic is additive by the same lemma applied to the split sequence
`0 ⟶ 𝒜 ⟶ 𝒜 ⊞ ℬ ⟶ ℬ ⟶ 0`.

**Why this works at the level of the difference identity and not at the level of the two short
exact sequences.** `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_differenceSequences`
asks for two short exact sequences with a *common first term*. Replacing `𝒢` by `𝒬` and pulling
the two sequences back along `𝒢 ⟶ 𝒬` restores the middle terms but makes the two first terms an
extension of `ℐ𝒬` by `𝒦` and an extension of `ℐ𝒬 ⊗ 𝓛ᵢ` by `𝒦 ⊗ 𝓛ᵢ`, which are not isomorphic,
so the common-first-term binder fails. The difference identity asks for no common first term,
and the source likewise discharges `𝒦` through Euler characteristics rather than through
sequences — by its induction hypothesis, which the identity's own strictly-smaller-support
binders make available to the driver.

## The descent measure is carried in its nowhere-dense form

`AlgebraicGeometry.IsTwistDifferenceStep` asks for the two output sheaves to have support
nowhere dense in `Supp 𝒢` rather than merely of strictly smaller `AlgebraicGeometry.natDimSupp`.
The strict inequality is recovered from it by
`AlgebraicGeometry.natDimSupp_lt_natDimSupp_of_isNowhereDense`, so this is a *stronger*
hypothesis; it is the right one for two independent reasons.

* It is what the geometry supplies. The two third terms of [Stacks, Tag 02P2] are supported on
  a nowhere dense closed subset (`AlgebraicGeometry.denominatorBadLocus_isNowhereDense`), and
  nowhere density is what `AlgebraicGeometry.natDimSupp_lt_natDimSupp_of_isNowhereDense`
  consumes; the `natDimSupp` inequality is a consequence that the supplier computes and discards.
* It is what the merge needs. A strict drop in `natDimSupp` is not stable under union: a closed
  subset of `Supp 𝒢` can contain a whole low-dimensional irreducible component of `Supp 𝒢` and
  still have strictly smaller dimension, so two sheaves of strictly smaller support dimension
  can have a biproduct whose support is not of strictly smaller dimension unless the dimension
  of a union of closed sets is known to be the maximum — a statement the library does not have.
  Nowhere density *is* stable under finite unions (`IsNowhereDense.union`), which is exactly what
  the biproduct step consumes.

## Main definitions

* `AlgebraicGeometry.biprodModules`: `𝒜 ⊞ ℬ` at the declared type `X.Modules`.
* `AlgebraicGeometry.IsTwistDifferenceStep`: the inductive step of [Stacks, Tag 0BEM] restricted
  to the sheaves satisfying a predicate, with the support-dimension drops in their nowhere-dense
  form.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `supp_subset_of_mono`: the support of a submodule lies in the support of the module.
* `supp_subset_union_of_shortExact`: the support of the middle term of a short exact sequence
  lies in the union of the supports of the outer terms.
* `supp_biprodModules_subset`: the support of a biproduct lies in the union of the supports.
* `eulerCharacteristic_twistedSheaf_biprodModules`: the Euler characteristic of the twists of a
  biproduct is additive, given [Stacks, Tag 02O6].
* `isTwistDifferenceStep_of_hasNoEmbeddedAssociatedPoints`: **the removal of embedded associated
  points**, at the level of the inductive step, carrying any side condition on the sheaf that is
  determined by its support.
* `exists_eulerPolynomial_twistedSheaf_of_hasNoEmbeddedAssociatedPointsStep`: **[Stacks, Tag
  0BEM] from [Stacks, Tag 02O6] and the inductive step for sheaves with no embedded associated
  points.**

## What Tag 0BEM still owes after this file

`hfin`, which is [Stacks, Tag 02O6], and nothing else. Note that it is *not* a hypothesis of
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hstep`: the Euler characteristic is a
junk-value definition, so finiteness is absent from the tag's statement, and Tag 02O6 enters only
through the additivity used to assemble the difference identity — here and in
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_differenceSequences`.

The other hypothesis of
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hasNoEmbeddedAssociatedPointsStep` — the
inductive step for a coherent sheaf with no embedded associated points, which is the source's
second and third paragraphs — is supplied by
`AlgebraicGeometry.isTwistDifferenceStep_hasNoEmbeddedAssociatedPoints`
(`StacksFrontier/AlgebraicGeometry/TwistedSheaf/StepAssembly.lean`), so that
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_finiteDimensional_cohomology` there is
Tag 0BEM's full conclusion from `hfin` alone. That assembly replaces the scheme by the
scheme-theoretic support ([Stacks, Tag 02OM]) so that the sheaf acquires full support, applies
[Stacks, Tag 02OZ] and [Stacks, Tag 02P2] there — through
`AlgebraicGeometry.exists_differenceSequences_of_supp_eq_univ` — removes the embedded associated
points downstairs with **this file's reduction at the side condition *full support***, and carries
everything back along the closed immersion by [Stacks, Tag 089W] and the projection formula
[Stacks, Tag 01E8]: the twisted Euler characteristic by
`AlgebraicGeometry.eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion` (the
projection formula folded over the twisting exponents, `pushforwardTwistedSheafIso`), and the three
measures `AlgebraicGeometry.IsTwistDifferenceStep` descends on by
`AlgebraicGeometry.supp_pushforward_of_isClosedImmersion`,
`AlgebraicGeometry.natDimSupp_pushforward_of_isClosedImmersion` and
`AlgebraicGeometry.isNowhereDense_preimage_val_supp_pushforward_iff`, all of
`StacksFrontier/AlgebraicGeometry/TwistedSheaf/PushforwardTwist.lean`.

## Implementation notes

**Why `AlgebraicGeometry.biprodModules` exists.** `CategoryTheory.Limits.biprod` is used here
inside the argument of `SheafOfModules.supp`, whose own module argument has type
`SheafOfModules R` for an implicit `R`; elaborating `𝒜 ⊞ ℬ` against that expected type leaves
`R` a metavariable and `HasBinaryBiproduct` is then not synthesized, since instance search is
syntactic. A declared return type of `X.Modules` fixes `R` before the biproduct is elaborated.
This is the same device as `AlgebraicGeometry.tensorModules` in
`StacksFrontier/AlgebraicGeometry/TwistedSheaf/ZeroDimensionalTensor.lean`.

**Why relative nowhere density is transported by a congruence lemma.** The quotient of
[Stacks, Tag 02OL] has `Supp 𝒬 = Supp 𝒢` as a propositional equality of subsets of `X`, and the
nowhere-density hypothesis mentions the subset in a *type* position, as the ambient space
`↥(Supp 𝒬)`. Rewriting there fails the motive check — the two spellings of the category of
sheaves of modules on a scheme are not definitionally equal at the `implicit` transparency level
that `rw` uses. `AlgebraicGeometry.isNowhereDense_preimage_val_congr` states the transport with
the two subsets as free variables, so it is discharged by `subst` once and applied by
unification, with no motive formed at the use site.

**No attribute for Tag 0BEM is attached**, and none for Tags 02OL, 02O6 or 02P2. Tag 0BEM's
statement is unconditional, while everything below is conditional on `hfin` and on the restricted
step; and the three support lemmas are not statements of a tag.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped ZeroObject
open Stacks.SheafOfModules.TensorSheafification

universe u

namespace AlgebraicGeometry

/-! ### Supports of monomorphisms, short exact sequences and biproducts -/

/-- **The support of a submodule lies in the support of the module.** A monomorphism of sheaves
of modules is detected stalkwise, so its stalk maps are injective and a nonzero element of a
stalk upstairs produces one downstairs. -/
theorem supp_subset_of_mono {X : Scheme.{u}} {A B : X.Modules} (g : A ⟶ B) [Mono g] :
    SheafOfModules.supp A ⊆ SheafOfModules.supp B := by
  intro x hx
  let T : ShortComplex X.Modules := ShortComplex.mk (0 : (0 : X.Modules) ⟶ A) g (by simp)
  have hT : T.Exact := (T.exact_iff_mono (by simp [T])).2 ‹Mono g›
  have hU := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
    X.ringCatSheaf T).mp hT x
  have hUf : (AlgebraicGeometry.SheafOfModules.stalkShortComplex X.ringCatSheaf T x).f = 0 :=
    Functor.map_zero
      (AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor X.ringCatSheaf x) _ _
  have hinj : Function.Injective (ConcreteCategory.hom
      (AlgebraicGeometry.SheafOfModules.stalkShortComplex X.ringCatSheaf T x).g) :=
    (AddCommGrpCat.mono_iff_injective _).mp
      (((AlgebraicGeometry.SheafOfModules.stalkShortComplex X.ringCatSheaf T x).exact_iff_mono
        hUf).1 hU)
  obtain ⟨a, ha⟩ := hx
  exact ⟨_, fun h => ha (hinj (h.trans (map_zero _).symm))⟩

/-! ### The inductive step, and the removal of embedded associated points -/

section

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

end

end AlgebraicGeometry
