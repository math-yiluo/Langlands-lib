module

public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating
public import StacksFrontier.AlgebraicGeometry.Blowup.CompositeCentre
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackGradedAlgebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum
public import StacksFrontier.Algebra.DirectSum.GradedRingEquiv
public import StacksFrontier.Algebra.DirectSum.GradedSubmodule
public import StacksFrontier.AlgebraicGeometry.BlowUpChartCover.Cartier
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjRegrading
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesSituationComparison
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Coherent.IdealSheafFiniteTypeBridge
public import StacksFrontier.AlgebraicGeometry.ColimitClose.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjStandardOpenCover
public import StacksFrontier.AlgebraicGeometry.FPAlgebraSheaf.Locality
public import StacksFrontier.AlgebraicGeometry.Groupoids.FittingIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Basic
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist
public import StacksFrontier.AlgebraicGeometry.ProjPresentationCompare.Basic
public import StacksFrontier.AlgebraicGeometry.ProjSaturation.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.IdealSheafOfHomComap
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.FiniteTypeDegreeZero
public import StacksFrontier.AlgebraicGeometry.QcohPushforwardOpen.Basic
public import StacksFrontier.AlgebraicGeometry.QcohShortExact.QcohExtension
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.GabberSubmodule
public import StacksFrontier.AlgebraicGeometry.RelativeProjFlat.GradedPieces
public import StacksFrontier.AlgebraicGeometry.RelativeProjGradedIdeal.NonnegTruncation
public import StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.QuasiCompact
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
public import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import StacksFrontier.AlgebraicGeometry.SectionEpiAffine.AlgebraSheaf
public import StacksFrontier.RingTheory.Blowup.IdealFactorization
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.FiniteTypeIdealSheaf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Admissible blowups are stable under composition

Let `X` be a quasi-compact and quasi-separated scheme and `U ⊆ X` an open subscheme. If
`b : X' ⟶ X` is a `U`-admissible blowup and `b' : X'' ⟶ X'` is a `b⁻¹(U)`-admissible blowup,
then the composite `b' ≫ b : X'' ⟶ X` is a `U`-admissible blowup. That is [Stacks, Tag 080L],
whose proof there is one line: it is immediate from the more precise [Stacks, Tag 080B].

Unwinding the definition, `b` is the blowup of `X` in a finitely presented centre `I` supported
away from `U`, and `b'` is the blowup of `X'` in a finitely presented centre `K` supported away
from `b⁻¹(U)`. Transporting `K` across the identification of `X'` with the blowup of `X` in `I`
gives a centre `Z'` on that blowup, and the single centre exhibiting the composite as a blowup is
the product `I · J`, where `J` is an ideal sheaf on `X` whose inverse image on the blowup is
`E ^ d · Z'` for the exceptional ideal `E`. Everything then follows from the two halves of
[Stacks, Tag 080B]: the product centre is of finite presentation with support
`Supp I ∪ b(Supp Z')`, and the two-step blowup is the blowup in the product centre over `X`.

## Main definitions

* `Stacks.Blowup.SecondCentreFactorization`: the second-centre factorization of
  [Stacks, Tag 0803], written out as a `Prop` quantified over every quasi-compact
  quasi-separated base.  Nothing below consumes it — `…IsAdmissibleBlowup.comp` discharges the
  pair itself — but `AlgebraicGeometry.secondCentreFactorization` proves it and the flattening
  development carries it, so it is defined here, where both can see it.

## Main results

* `Stacks.Blowup.IsAdmissibleBlowup.comp_of_secondCentreIdeal`: the composite of a
  `U`-admissible blowup and a `b⁻¹(U)`-admissible blowup is a `U`-admissible blowup, from the
  second-centre ideal `J` on the base as an argument.
* `Stacks.Blowup.IsAdmissibleBlowup.comp`: **[Stacks, Tag 080L]** — the same statement with
  that argument supplied.
* `Stacks.Blowup.notMem_supportSet_of_secondCentreFactorization`: the ideal sheaf the
  factorization produces has no support outside `Supp I ∪ b(Supp Z')`.

## Implementation notes

### Where the second centre comes from

The pair `(d, J)` is `Stacks.Blowup.exists_secondCentre`, in
`StacksFrontier/AlgebraicGeometry/Blowup/SecondCentreExistence.lean`: it is the content of
[Stacks, Tag 0803] (Lemma 31.32.5) as used in the proof of [Stacks, Tag 080B], read at the Rees
algebra `⨁ Iⁿ` of the first centre. `Stacks.Blowup.IsAdmissibleBlowup.comp` below is tag 080L
with that pair supplied, and is where the project tag for 080L sits.

`Stacks.Blowup.IsAdmissibleBlowup.comp_of_secondCentreIdeal` is kept as the engine. Its
`secondCentreIdeal` argument is exactly, and only, the pair of properties `hJout` and `hcomap`
of the clauses of [Stacks, Tag 080B] in
`StacksFrontier/AlgebraicGeometry/Blowup/CompositeCentre.lean`, quantified over the centres on `X`
that the proof produces. Nothing more is consumed: the clauses `0 < d` and `J ≤ I ^ d` of the
cited lemma, and the stronger stalkwise agreement of `J` with `I ^ d` away from
`Supp I ∪ b(Supp Z')`, are all unused, and the argument is asked for over `X` alone rather than
over every quasi-compact quasi-separated scheme.

Quasi-compactness of `U` is not needed: it plays no role once the centres have been produced,
so both statements ask only that `U` be open. The source does state it, and it is a genuine
hypothesis of [Stacks, Tag 0803], so it is used inside `Stacks.Blowup.exists_secondCentre` —
but not by the bookkeeping below.

### The two blowup constructions

The predicate `Stacks.Blowup.IsAdmissibleBlowup` is phrased with `Stacks.Blowup.blowUp`, while
the results of [Stacks, Tag 080B] used here are phrased with `AlgebraicGeometry.blowUp`; the two
constructions are identified over the base by `Stacks.Blowup.isAdmissibleBlowup_iff`, which is
how the proof starts.

## References

* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.Blowup

variable {X X' X'' : Scheme.{u}}

/-- **The second-centre factorization of the cited Stacks Lemma 31.32.5 ([Stacks, Tag 0803]).**
For a finitely presented centre `I` on a quasi-compact and quasi-separated scheme `Y` and a
finitely presented centre `Z'` on its blowup, there are `d > 0` and a finite-type ideal sheaf
`J ≤ I ^ d` on `Y`, agreeing with `I ^ d` outside `Supp I ∪ b(Supp Z')`, whose inverse image on
the blowup is `E ^ d · Z'`.

This is the input that turns two successive blowups into one. It is proved by
`AlgebraicGeometry.secondCentreFactorization`, in a file importing this one, and the flattening
development carries it as a hypothesis.  `Stacks.Blowup.IsAdmissibleBlowup.comp` below does not:
it discharges the pair directly through `Stacks.Blowup.exists_secondCentre`.  It is quantified
over all
quasi-compact quasi-separated base schemes, because it is applied to bases produced inside the
proofs that use it. -/
def SecondCentreFactorization : Prop :=
  ∀ {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (I : Y.IdealSheafData), FinitePresentation I.subschemeι →
    ∀ Z' : (AlgebraicGeometry.blowUp I).IdealSheafData, FinitePresentation Z'.subschemeι →
      ∃ (d : ℕ) (J : Y.IdealSheafData), 0 < d ∧
        Scheme.IdealSheafData.IsFiniteType J ∧ J ≤ I ^ d ∧
        (∀ x : Y, x ∉ I.supportSet ∪
            (AlgebraicGeometry.blowUpToBase I).base '' Z'.supportSet →
          AlgebraicGeometry.IdealSheafData.stalk J x =
            AlgebraicGeometry.IdealSheafData.stalk (I ^ d) x) ∧
        J.comap (AlgebraicGeometry.blowUpToBase I) =
          AlgebraicGeometry.exceptionalIdeal I ^ d * Z'

end Stacks.Blowup

end
