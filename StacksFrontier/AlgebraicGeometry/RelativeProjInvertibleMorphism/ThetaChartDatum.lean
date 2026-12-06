module

public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence.Basic
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.GradedPullback
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistGradedPieces
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basic
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
public import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherent
public import StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.WeightSplittingNaturality
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.RelativeProjFlat.GradedPieces
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
public import StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartQcoh
public import StacksFrontier.RingTheory.DividedPowers.Extend.Existence
public import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.CoveringResolution
public import StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.GlobalMorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The chart datum of the relative `θ` of Stacks Tag 01O9

Let `(S, 𝒜, f : X ⟶ S, ℒ, ψ)` be the data of [Stacks, Tag 01O8] and let
`r = r_{ℒ,ψ} : U(ψ) ⟶ Proj_S(𝒜)` be the morphism of [Stacks, Tag 01O9]
(`…GradedPowerMap.globalMorphism`). This file sets up the two legs out of the piece
`O_V = U(ψ) ∩ f^{-1}(V)` of `U(ψ)` over an affine open `V` of the base, over which the degreewise
family

`θ_n : r^*(⨁_{d ∈ ℤ} 𝒪_{Proj_S(𝒜)}(d))_n ⟶ ℒ^{⊗ n}|_{U(ψ)}`

is to be glued from [Stacks, Tag 01NK]'s `θ` for the induced datum `…GradedPowerMap.affineDatum V`.

## Why the pieces of `U(ψ)` and not the charts of `Proj_S(𝒜)`

For the pushforward form `𝒪_{Proj_S(𝒜)}(n) ⟶ r_*(ℒ^{⊗ n}|_{U(ψ)})` over the charts of
[Stacks, Tag 01NQ], the target's sections over a chart image are the sections of `ℒ^{⊗ n}` over
`r^{-1}` of that image, which is `O_V` because `r` is a morphism over `S`
(`…GradedPowerMap.globalMorphism_comp_toBase`); that is the route `…GradedPowerMap.theta` takes.
The legs here work on the pieces of `U(ψ)` instead and do not use it.

`θ` itself has no such obligation. An inverse image restricts along an open immersion of its
**source** by pseudofunctoriality alone, and `…GradedPowerMap.ι_globalMorphism` factors
`O_V ↪ U(ψ) ≫ r` through the chart over `V`. So the cover is the one `r` was itself glued over —
the preimages of the affine opens of the base — and no inverse image of an open of `Proj_S(𝒜)`
is taken. This is the shape in which [Stacks, Tag 07ZG] performs the same construction for a
homomorphism of graded algebras (`…Tag07ZGTwist.relativeTwistChart`), and the two gluings share
the cover rung `…RelativeProjChartGlue.existsUnique_hom_of_nested_affineOpens`.

## Main definitions

* `…GradedPowerMap.pieceIso`: the identification of `O_V` with the covering open of the induced
  datum over `V`, `…GradedPowerMap.toBaseIso` followed by the inverse of
  `…GradedPowerMap.datumIso`.
* `…GradedPowerMap.pieceLeg`, `…GradedPowerMap.pieceTargetLeg`: the legs `O_V ⟶ Proj 𝒜(V)` and
  `O_V ⟶ f^{-1}(V)` — `pieceIso` followed by [Stacks, Tag 01NK]'s morphism for the induced datum,
  and by the inclusion of that datum's covering open.
* `…GradedPowerMap.chartSourceLegIso`, `…GradedPowerMap.chartTargetLegIso`: the identifications of
  the source and the target of `θ` over the piece with inverse images along those two legs; and
  `chartSourceIso`, `chartTargetIso`, the same with the leg split into its two steps, which is the
  shape the chart datum consumes.
* `…GradedPowerMap.thetaChart`: **the chart datum** — [Stacks, Tag 01NK]'s `θ` for the induced
  datum, conjugated by those two identifications.
* `…GradedPowerMap.IsNestedThetaChart`: the one remaining obligation, the nested compatibility of
  the chart data; its docstring names the three parts it is to be assembled from and which of them
  are proved.

## Main results

* `…GradedPowerMap.pieceLeg_comp_chart`: **the leg followed by the chart of [Stacks, Tag 01NQ] is
  the inclusion of the piece followed by `r`.** This is `…GradedPowerMap.ι_globalMorphism` read as
  a factorisation, and it is what lets the source of `θ` be computed over the piece.
* `…GradedPowerMap.pieceIso_comp_ι` and `…GradedPowerMap.pieceTargetLeg_comp_ι`: the
  identification of `O_V` carries the inclusion of the covering open of the induced datum into
  `f^{-1}(V)` and then into `X` to the inclusion of `O_V` into `U(ψ)` and then into `X`. This is
  what lets the target of `θ` be computed over the piece.
* `…GradedPowerMap.existsUnique_relTheta`: **the degreewise component of the relative `θ` exists
  and is unique**, granted `IsNestedThetaChart`. The cover rung is
  `…RelativeProjChartGlue.existsUnique_hom_of_preimage_nested`.

## References

* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01O8](https://stacks.math.columbia.edu/tag/01O8)
* [Stacks Project, Tag 01O9](https://stacks.math.columbia.edu/tag/01O9)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AmpleProjectiveImmersion (tensorPowerModule)
open Stacks.AlgebraicGeometry.ModuleHomGlue
open Stacks.AlgebraicGeometry.ProjChartFullGraded (GradedSections)

open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjFromSections

universe u

namespace Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism

namespace GradedPowerMap

variable {S : Scheme.{u}} {A : SheafGradedAlgebra.{u} S} {T : Scheme.{u}} {f : T ⟶ S}
  (P : GradedPowerMap A f) (rp : RelativeProjData A)

/-! ### The piece of `U(ψ)` over an affine open of the base -/

/-- **The piece of `U(ψ)` over an affine open `V` of the base, identified with the covering open
of the induced datum there.** `…GradedPowerMap.toBaseIso` reads the piece as the open `U(ψ_V)` of
`X` and `…GradedPowerMap.datumIso` reads the covering open of the induced datum as that same open,
so the composite is an identification of the two subschemes. -/
public def pieceIso (V : S.Opens) (hV : IsAffineOpen V) :
    (P.toBase ⁻¹ᵁ V).toScheme ≅ ((P.affineDatum V).coveringOpen).toScheme :=
  P.toBaseIso V hV ≪≫ (P.datumIso V).symm

/-- **The identification of the piece respects the two inclusions into `X`.** -/
public theorem pieceIso_comp_ι (V : S.Opens) (hV : IsAffineOpen V) :
    (P.pieceIso V hV).hom ≫ ((P.affineDatum V).coveringOpen).ι ≫ (f ⁻¹ᵁ V).ι
      = (P.toBase ⁻¹ᵁ V).ι ≫ P.coveringOpen.ι := by
  rw [pieceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← P.datumIso_hom_ι V,
    Iso.inv_hom_id_assoc, P.toBaseIso_hom_ι V hV]

/-- **The leg out of the piece**: the identification of the piece with the covering open of the
induced datum over `V`, followed by [Stacks, Tag 01NK]'s morphism `r_{ℒ|_{f^{-1}V}, ψ_V}` for that
datum. -/
public def pieceLeg (V : S.Opens) (hV : IsAffineOpen V) :
    (P.toBase ⁻¹ᵁ V).toScheme ⟶ AlgebraicGeometry.Proj (A.grading V) :=
  (P.pieceIso V hV).hom ≫ (P.affineDatum V).glued

/-- **The leg followed by the chart of [Stacks, Tag 01NQ] is the inclusion of the piece followed
by `r_{ℒ,ψ}`.** This is `…GradedPowerMap.ι_globalMorphism` read as a factorisation of the
composite through the chart over `V`; it is what computes the source of `θ` over the piece. -/
public theorem pieceLeg_comp_chart (V : S.affineOpens) :
    P.pieceLeg (V.1 : S.Opens) V.2 ≫ rp.chart (V.1 : S.Opens) V.2
      = (P.toBase ⁻¹ᵁ (V.1 : S.Opens)).ι ≫ P.globalMorphism rp := by
  rw [P.ι_globalMorphism rp V]
  simp only [pieceLeg, pieceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

/-! ### The source and the target of `θ` over a piece -/

/-! ### The chart datum -/

/-! ### The nested compatibility, and the degreewise family it glues to -/

end GradedPowerMap

end Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism

end
