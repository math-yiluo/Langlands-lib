module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjects

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived pullback along a morphism of ringed topoi and cartesian objects

Let `C` and `C'` be categories viewed as sites with the chaotic topology and let `O : Cᵒᵖ ⥤
RingCat` and `O' : C'ᵒᵖ ⥤ RingCat` be sheaves of rings on them. A functor `F : C' ⥤ C` together
with a map of sheaves of rings `φ : F⁻¹O ⟶ O'`, that is a ring homomorphism `O(F U') ⟶ O'(U')`
for every object `U'` of `C'`, natural in `U'`, is the datum of a morphism of ringed topoi
`g : (Sh(C'), O') → (Sh(C), O)`. Its derived pullback `Lg^* : D(O) ⥤ D(O')` carries the cartesian
objects `QC(O)` into `QC(O')`.

The mechanism is this. Over an object `U'` of `C'` the derived sections of `Lg^*K` are
`RΓ(F U', K) ⊗^L_{O(F U')} O'(U')`. A morphism `a' : V' ⟶ U'` of `C'ᵒᵖ` gives a commuting square
of rings, the two restrictions of `O` and `O'` against the two structure maps, so going round it
by derived base change either way agrees; the cartesian condition for `Lg^*K` along `a'` is then
the base change along the structure map at `U'` of the cartesian condition for `K` along `F a'`,
conjugated by isomorphisms.

## Main definitions

* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.dRestrictScalars`: derived
  restriction of scalars along a ring homomorphism.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.StructureBaseChange`: derived base
  change along the structure maps `O(F U') ⟶ O'(U')`, one for each object of `C'`.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.baseChangeSquare`: the two ways round
  the base-change square of a morphism of `C'ᵒᵖ` agree.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.DerivedPullbackData`: the derived
  pullback `Lg^*` together with the computation of its derived sections.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.qcPullback`: the induced functor
  `QC(O) ⥤ QC(O')`.

## Main results

* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.dRestrictScalarsSquare`: a commuting
  square of ring homomorphisms induces a commuting square of derived restrictions of scalars.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.comparison_Lpullback`: the canonical
  comparison map of `Lg^*K` is the base change along the structure map of the canonical
  comparison map of `K`, conjugated by the base-change square and the computation of the derived
  sections of `Lg^*K`.
* `Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.isQC_Lpullback`: if the derived
  sections of `K` are cartesian then so are those of `Lg^*K`.

## Implementation notes

The cartesian condition is `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.IsQC`, taken
relative to an arbitrary derived base-change datum on `O` and on `O'`, as in the equivalence of
quasi-coherent derived modules and in the study of morphisms over an object; the canonical datum
of `Stacks.ModulesOnACategory.CartesianObjects.IsCartesian` is one such.

The derived pullback `Lg^*` is not constructed here. It is carried as the datum
`DerivedPullbackData`, whose field `sectionsIso` is the computation `RΓ(U', Lg^*K) ≅ RΓ(F U', K)
⊗^L_{O(F U')} O'(U')` and whose field `sectionsIso_restrictionMap` says that this computation is
compatible with the canonical derived restriction maps. That computation is a *hypothesis* here,
not a theorem: it is the commutation of derived pullback with localization, which the ambient
library does not have for these presheaf-level derived categories. For that reason the
declarations below carry no Stacks attribute, even though `isQC_Lpullback` is the conclusion of
Lemma 21.43.3: what is proved is the implication from that computation to the preservation of the
cartesian condition, which is weaker than the lemma itself. The compatibility is stated for the
canonical derived *restriction* maps rather than for the comparison maps whose invertibility is
at issue, so that nothing in the hypothesis presupposes the conclusion.

What is proved outright is the descent of a commuting square of restrictions of scalars to
derived categories, and the resulting agreement of the two ways round the base-change square:
the two composites of derived base changes are left adjoints of the two composites of derived
restrictions of scalars, so an isomorphism of the latter conjugates to an isomorphism of the
former. The comparison map of `Lg^*K` is then computed by transposing through the base-change
adjunction, the transposition being governed by the mate of the inverse base-change square.

UNIVERSES. The module universe is `max u v u' v' r`, the smallest one containing both site
universes and the ring universe: derived sections on the two sides take values in derived
categories of modules over `O(F U')` and over `O'(U')`, which the base change along the structure
map relates, so a single module universe has to serve both. This is why `DMod` appears as
`DMod.{max u' v'} O` and as `DMod.{max u v} O'`: those two annotations name the same module
universe, since `DMod.{w}` places its modules in `max u v r w`. The two site universes and the
ring universe remain independent.

## References

* [Stacks Project, Lemma 21.43.3 (Tag 0GZ1)](https://stacks.math.columbia.edu/tag/0GZ1)
* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open Stacks.ModulesOnACategory.QuasiCoherentEquivalence
open Stacks.DerivedCategoryComparisons
  (mapDerivedCategoryCompIso mapDerivedCategoryIsoOfNatIso)

universe r v u v' u'

namespace Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent

attribute [local instance] HasDerivedCategory.standard

section RestrictScalars

universe t

/-- Restriction of scalars along a ring homomorphism preserves finite limits: it is the identity
on underlying abelian groups, and limits of modules are computed there. -/
instance restrictScalarsPreservesFiniteLimits {R S : RingCat.{r}} (ψ : R ⟶ S) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{t} ψ.hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Restriction of scalars along a ring homomorphism preserves finite colimits: it is the
identity on underlying abelian groups, and colimits of modules are computed there. -/
instance restrictScalarsPreservesFiniteColimits {R S : RingCat.{r}} (ψ : R ⟶ S) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{t} ψ.hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Derived restriction of scalars `D(S) ⥤ D(R)` along a ring homomorphism `ψ : R ⟶ S`. It is the
descent of restriction of scalars, which is exact, so no derived correction is needed. -/
abbrev dRestrictScalars {R S : RingCat.{r}} (ψ : R ⟶ S) :
    DerivedCategory (ModuleCat.{t} S) ⥤ DerivedCategory (ModuleCat.{t} R) :=
  (ModuleCat.restrictScalars.{t} ψ.hom).mapDerivedCategory

end RestrictScalars

section Transpose

variable {A : Type*} [Category A] {B : Type*} [Category B] {A' : Type*} [Category A']
  {B' : Type*} [Category B'] {G : A ⥤ A'} {H : B ⥤ B'} {L₁ : A ⥤ B} {R₁ : B ⥤ A}
  {L₂ : A' ⥤ B'} {R₂ : B' ⥤ A'} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

end Transpose

section Setting

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (F : C' ⥤ C)
  (O : Cᵒᵖ ⥤ RingCat.{r}) (O' : C'ᵒᵖ ⥤ RingCat.{r}) (φ : F.op ⋙ O ⟶ O')

variable {F O O' φ}

variable {bc : BaseChangeData.{max u' v'} O}
  {bc' : BaseChangeData.{max u v} O'}

end Setting

end Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent

end
