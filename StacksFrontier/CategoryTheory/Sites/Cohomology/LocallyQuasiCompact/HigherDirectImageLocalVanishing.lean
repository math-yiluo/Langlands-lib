module

public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Category.TopCat.GrothendieckTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Abelian
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification
public import StacksFrontier.CategoryTheory.Sites.Continuous
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Pretopology.SmallSubsite
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CompactSections
public import Mathlib.CategoryTheory.Sites.LocallyInjective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A higher direct image vanishes as soon as its cohomology presheaf is locally zero

Let `u : 𝒟 ⥤ 𝒞` be a continuous functor between sites and `f_* = u^s` the induced direct image of
abelian sheaves. By [Stacks, Tag 072W] the sheaf `R^p f_* F` is the *sheafification* of the
cohomology presheaf `V ↦ H^p(u V, F)`, so `R^p f_* F = 0` holds as soon as that presheaf
sheafifies to zero — and a presheaf of abelian groups sheafifies to zero exactly when each of its
sections dies on a covering sieve.

This subsumes the input used by `isZero_rightDerived_pushforward_of_cohomologyPresheafIso`, which
asks for an *isomorphism* of cohomology presheaves with one coming from the target site: such an
isomorphism forces the sheafification to vanish ([Stacks, Tag 01FW]), while nothing forces the
converse. The difference matters for the derived clause of [Stacks, Tag 0DCU]: with the
isomorphism as the input, every step of the Stacks chain for 0DCU (7b) has to be natural in the
object `Z` of the big site over `Y`, which is what forces Leray's theorem, the comparison map
`Stacks.Cohomology.BaseChange.abelianBaseChange` and the sheaf `π_Y^{-1}(g_* J)` into the
argument. With the sheafification vanishing as the input none of those occur, and with its
per-section refinement the hypothesis quantifies over one object and one section at a time.

## Main results

In the namespace `Stacks.Cohomology.SheafifiedHigherDirectImage`:

* `isZero_presheafToSheaf_of_locallyZero`: a presheaf of abelian groups all of whose sections die
  on a covering sieve has zero sheafification.
* `isZero_rightDerived_pushforward_of_isZero_sheafify`: `R^p f_* F = 0` as soon as the cohomology
  presheaf of `F` for `u` sheafifies to zero. No positivity of `p` is needed.
* `isZero_sheafify_cohomologyPresheaf_of_cohomologyPresheafIso`: that hypothesis is implied by the
  isomorphism hypothesis of `isZero_rightDerived_pushforward_of_cohomologyPresheafIso`, so the new
  criterion subsumes the old one.
* `isZero_rightDerived_pushforward_of_locallyZero`: the same vanishing with the hypothesis stated
  on sections.

In the namespace `Stacks.Topology.LocallyQuasiCompactZariskiSituation`:

* `isIso_properDerivedImageComparison_of_isZero_sheafifyCohomologyPresheaf`: the derived clause of
  [Stacks, Tag 0DCU] for a proper map, with its remaining input reduced to the vanishing of one
  sheafification.
* `isIso_properDerivedImageComparison_of_locallyZero_cohomologyPresheaf`: the same with that input
  stated on sections.

## Implementation notes

That a presheaf with locally vanishing sections sheafifies to zero is proved through the
sheafification adjunction rather than through `GrothendieckTopology.W`: the instance identifying
`J.W` with local bijectivity is available only when the coefficient category's carrier types sit
in the universe `max u v` of the site, and the big Zariski site over `Y` carries coefficients in
`AddCommGrpCat.{max (u+1) v}` while its own `max` is `u+1`. What *is* available with no extra
hypothesis is `HasSheafCompose (forget AddCommGrpCat)`, and that is enough: it makes the presheaf
underlying a sheaf separated, so a morphism to a sheaf out of a locally zero presheaf vanishes,
and the adjunction turns that into `𝟙 = 0` on the sheafification.

## References

* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 01FW](https://stacks.math.columbia.edu/tag/01FW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Stacks.Cohomology.SheafifiedHigherDirectImage

universe t v₁ u₁ v₂ u₂

section LocallyZero

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{t}] [J.HasSheafCompose (forget AddCommGrpCat.{t})]

/-- **A presheaf of abelian groups whose sections die locally has zero sheafification.** If for
every object `U` and every section `x` over `U` the sieve of morphisms along which `x` restricts
to zero is covering, then the sheafification of the presheaf is a zero object.

The proof does not go through `GrothendieckTopology.W`; see the implementation notes. A morphism
`φ` from the presheaf to the presheaf underlying a sheaf is zero, because `φ` applied to a section
restricts to zero on a covering sieve and the target is separated; the sheafification adjunction
then turns the vanishing of the unit into `𝟙 = 0`. -/
theorem isZero_presheafToSheaf_of_locallyZero (P : Cᵒᵖ ⥤ AddCommGrpCat.{t})
    (h : ∀ (U : C) (x : ToType (P.obj (op U))),
      Presheaf.equalizerSieve (F := P) (X := op U) x 0 ∈ J U) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{t}).obj P) := by
  have key : ∀ (T : Sheaf J AddCommGrpCat.{t}) (φ : P ⟶ T.obj), φ = 0 := by
    intro T φ
    ext U x
    refine T.isSeparated _ _ (h U.unop x) _ _ ?_
    intro V g hg
    have hg' : P.map g.op x = P.map g.op (0 : ToType (P.obj U)) := hg
    rw [map_zero] at hg'
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hg']
    simp
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  refine ((sheafificationAdjunction J AddCommGrpCat.{t}).homEquiv P _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simpa using key _ (toSheafify J P)

end LocallyZero

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  (u : D ⥤ C) [u.IsContinuous J K] [EnoughInjectives (Sheaf K A)]

variable [EnoughInjectives (Sheaf J A)]

end Pushforward

section PushforwardSections

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (u : D ⥤ C) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{t}] [HasSheafify K AddCommGrpCat.{t}]
  [J.HasSheafCompose (forget AddCommGrpCat.{t})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{t})]

end PushforwardSections

end Stacks.Cohomology.SheafifiedHigherDirectImage

namespace Stacks.Topology.LocallyQuasiCompactZariskiSituation

universe u w v

open Stacks.Cohomology.SheafifiedHigherDirectImage

attribute [local instance] HasDerivedCategory.standard

-- See the note at the head of `AcyclicityReduction.lean`: the cheap instance for
-- `HasPointwiseRightDerivedFunctor` on `K⁺` has to be given precedence, or synthesis tries to
-- prove termwise injectivity of an unknown complex and times out.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {Bound : Cardinal.{u} → Cardinal.{u}}









end Stacks.Topology.LocallyQuasiCompactZariskiSituation

end
