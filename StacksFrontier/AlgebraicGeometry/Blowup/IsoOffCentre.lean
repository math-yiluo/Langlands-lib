module

public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
public import StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Subsemiring
public import Mathlib.Topology.Sheaves.Flasque
public import StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientRestriction
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.AlgebraicGeometry.Properties.PrincipalOpens.Sections
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjects
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto
public import StacksFrontier.Topology.Sheaves.Modules.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A blowup is an isomorphism away from its centre

The blowup of a scheme `X` in a quasi-coherent ideal sheaf `I` restricts to an isomorphism over
the open complement of the support of `I`. This is Stacks tag 02OS part (1), and it is what makes
the blowup a modification: it changes `X` only along the closed subscheme cut out by `I`.

## Main results

* `AlgebraicGeometry.isIso_blowUpToBase_restrict_compl_support`: the blowup morphism
  `AlgebraicGeometry.blowUpToBase I` restricted to `I.support.compl` is an isomorphism. It is an
  instance, so the hypothesis `[IsIso (blowUpToBase I ∣_ I.support.compl)]` carried by several
  statements about blowups is now discharged automatically.

## Implementation notes

The statement is local on the base, since being an isomorphism is Zariski-local at the target,
so it suffices to treat an affine open `V` of `X` disjoint from the support of `I`. On such a `V`
the ideal is the unit ideal (`AlgebraicGeometry.ideal_eq_top_of_le_compl_support` of
`StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/Basic.lean`, which reads
the condition off `Scheme.IdealSheafData.mem_support_iff_of_mem` and feeds it to
`AlgebraicGeometry.IsAffineOpen.self_le_iSup_basicOpen_iff`), and the part of the blowup lying
over `V` is the canonical affine chart of the relative `Proj`,
`Stacks.RelativeProj.Situation.relativeProjChart_isPullback`. So everything reduces to the chart:
the projective spectrum of the graded ring `⨁ₙ (I.ideal V)ⁿ` of local sections of the Rees
algebra, mapping to `V`.

Where `I.ideal V = ⊤` that graded ring is `Γ(X, V)[T]` with `T` of degree one, which is the
graded ring tag 0G5W attaches to the *whole* spectrum of `Γ(X, V)`
(`AlgebraicGeometry.openProjGrading ⊤`). The comparison is built degreewise — each piece is a
copy of `Γ(X, V)` carried by a single monomial — and assembled by
`AlgebraicGeometry.directSumRingEquiv`, which turns a multiplicative family of additive
isomorphisms of homogeneous pieces into a ring isomorphism of the direct sums. Tag 0G5W's
`AlgebraicGeometry.projOpenIso` then identifies the resulting `Proj` with the open subscheme,
here the whole of `Spec Γ(X, V)`, and `AlgebraicGeometry.Proj.map_toSpecZero` is what makes that
identification a morphism over the base.

Two spelling choices are worth recording. The graded-ring structure of tag 0G5W is a `def`
depending on the open, so it is declared a local instance here rather than carried in every
statement. And the canonical map from the structure sheaf multiplies the unit section by a
function, an operation whose scalar must be spelled in the `Scheme.ringCatSheaf` language, so
the two lemmas about it take their argument there and ascribe it to `Γ(X, V)` on the other side.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0G5W](https://stacks.math.columbia.edu/tag/0G5W)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DirectSum

universe u

/-! ### A graded ring isomorphism from degreewise additive isomorphisms -/

section DirectSumBridge

variable {ι : Type*} [DecidableEq ι] [AddCommMonoid ι]
variable {D E : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (E i)]
variable [DirectSum.GCommRing D] [DirectSum.GCommRing E]

end DirectSumBridge

/-! ### `Proj` of a graded ring only depends on its graded isomorphism class -/

section ProjIso

variable {R S σ τ : Type u} [CommRing R] [CommRing S]
variable [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
variable {𝒟 : ℕ → σ} {ℰ : ℕ → τ} [GradedRing 𝒟] [GradedRing ℰ]

end ProjIso

/-! ### One-variable polynomials -/

section OneVar

variable {A : Type u} [CommRing A]

end OneVar

/-! ### The blowup chart over an affine open where the centre is trivial -/

section ReesChart

open Stacks.RelativeProj

variable {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.affineOpens)
  (hI : I.ideal V = ⊤)

include hI

end ReesChart

/-! ### Globalising over the complement of the centre -/

/-- **Stacks Project, Tag 02OS.** A blowup is an isomorphism away from its centre: the blowup
morphism of `X` in a quasi-coherent ideal sheaf `I` restricts to an isomorphism over the open
complement of the support of `I`.

This is `AlgebraicGeometry.isIso_blowUp_restrict_compl_support` of
`StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Basic.lean`, which states and proves
it with the complement written out; the tag is registered there.  The instance is kept so that
`IsIso (blowUpToBase I ∣_ I.support.compl)` is found by synthesis at the `.compl` spelling. -/
public instance isIso_blowUpToBase_restrict_compl_support {X : Scheme.{u}}
    (I : X.IdealSheafData) : IsIso (blowUpToBase I ∣_ I.support.compl) :=
  isIso_blowUp_restrict_compl_support I

end AlgebraicGeometry

end
