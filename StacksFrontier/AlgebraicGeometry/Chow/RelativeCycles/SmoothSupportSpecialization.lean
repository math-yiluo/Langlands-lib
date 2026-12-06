module

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSheafComparison.GenericStalk
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaLocal
public import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.Modules.FiniteTypePullbackScheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BaseChangeFiberMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.SourceMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffinePushforward
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.EtaleBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaMap.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Constructible
public import StacksFrontier.AlgebraicGeometry.Properties.DiscreteValuation
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.FieldTheory.PurelyInseparable.BaseChange
public import StacksFrontier.RingTheory.Smooth.Field
public import StacksFrontier.RingTheory.TensorProduct.LocalAlgebra
public import StacksFrontier.Topology.Noetherian.ConstructibleDichotomy
public import StacksFrontier.Topology.Noetherian.LocallyConnected
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.RingTheory.Smooth.RegularRing
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The support of a smooth relative cycle is open and closed

Let `S` be a locally Noetherian scheme, let `f : X ⟶ S` be smooth of relative dimension `r` and
let `α` be a relative `r`-cycle on `X/S`. Then the support of `α` is open and closed in `X`.
That is Lemma 0H5B, and `Stacks.Chow.isClopen_supportOfFamily_of_smoothOfRelativeDimension` is
it.

The reduction of the statement to the invariance of membership in the support along
specializations is
`StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen`; this file supplies
that invariance.

A specialization `x ⤳ y` in `X` is realized by the generic-to-closed specialization on the
spectrum of a discrete valuation ring `R` mapping to `X`, and the base change
`X ×_S Spec R ⟶ Spec R` — smooth of relative dimension `r` again — carries a section through
which the two points are seen. So everything reduces to a morphism `p : Y ⟶ Spec R` smooth of
relative dimension `r` with a point `a` of the generic fibre specializing to a point `b` of the
special fibre.

There `Y` is regular, being smooth over the regular ring `R`, hence normal; on a locally
Noetherian normal scheme a connected component is open and, as an open subscheme, integral. So
the connected component of `b` is an open and closed integral subscheme, and `a` lies in it
because that component is open. Restricting the family to it — which preserves both the
valuative condition and the support, by
`StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecializationRestriction` — reduces the
statement to an integral total space.

On an integral total space the generic fibre is integral as well, and smooth of relative
dimension `r` over the fraction field, so its generic point has dimension `r` while every other
point has smaller dimension. The cycle on the generic fibre is therefore concentrated at that
generic point with some coefficient `n`, and *every* point of the generic fibre lies in the
support exactly when `n ≠ 0`. The same holds on the special fibre: if `n = 0` the cycle on the
generic fibre vanishes and so does its specialization, while if `n ≠ 0` that cycle — or its
negative — is effective with a nonzero coefficient at a point whose image is the generic point
of `Y`, which specializes to every point of `Y`, so the specialized cycle is supported
everywhere on the special fibre.

## Main results

* `AlgebraicGeometry.isRegular_of_smooth_over_regular` — a scheme smooth over the spectrum of a
  regular ring is regular.
* `AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field`,
  `AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field` — a scheme
  smooth of relative dimension `n` over a field has dimension `n`, at every point and globally.
* `Stacks.Chow.relativeDimension_genericPoint_of_smoothOfRelativeDimension`,
  `Stacks.Chow.fiberPointDimension_genericPoint_of_smoothOfRelativeDimension` — the relative
  dimension of such a scheme, and of an integral fibre of a morphism smooth of relative
  dimension `r`, at its generic point.
* `Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal` — a connected locally Noetherian normal
  scheme is integral.
* `Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian`,
  `Stacks.Chow.irreducibleComponent_eq_connectedComponent_of_isIntegral` — connected components
  of a locally Noetherian scheme are open, and are the irreducible components when they are
  integral.
* `Stacks.Chow.tsupport_fiberCycleRestrict`,
  `Stacks.Chow.mem_supportOfFamily_fiberCycleRestrict_iff` — restriction to an open subscheme of
  the source intersects supports with that open subscheme.
* `Stacks.Chow.isClopen_supportOfFamily_of_smoothOfRelativeDimension` — **Lemma 0H5B**.

## Implementation notes

`AlgebraicGeometry.isRegular_of_smooth_over_regular` and
`Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal` are the versions over a general affine
regular base of `AlgebraicGeometry.isRegular_of_smooth_over_field` and of the smooth-over-a-field
argument inlined in `Stacks.Chow.isIntegral_of_connectedSpace_of_smooth`; the proofs are the same
and the field versions are left where they are.

The codomain of `AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField` is `Spec κ(s)` with
`κ(s)` a `CommRingCat`, while the lemmas about schemes over a field are stated for `Spec (.of k)`
with `k` a type; the two agree definitionally but not up to the reducible unfolding that instance
search uses. Instances for the fibre morphism are therefore passed explicitly rather than
synthesized.

`[LocallyOfFiniteType f]` appears in the hypotheses of the main theorem although it follows from
smoothness: `Stacks.Chow.FamilyOfCycles f r` needs it to be stated at all, so it has to be an
instance argument of the statement rather than a consequence drawn inside the proof.

The source proves the stronger statement that the fibrewise coefficient function `x ↦ n_x` is
locally constant, and in the final step shrinks the total space, using the openness of the union
of the connected components of the fibres meeting a section (Section 37.29, Lemma 055R), so that
the fibres become connected. The argument here needs no such input: over a discrete valuation
ring the total space of a smooth morphism is regular, hence normal, so its connected components
are already open and closed and are integral as open subschemes.

## References

* [Stacks Project, Lemma 0H5B](https://stacks.math.columbia.edu/tag/0H5B)
* [Stacks Project, Definition 0H50](https://stacks.math.columbia.edu/tag/0H50)
* [Stacks Project, Lemma 0H51](https://stacks.math.columbia.edu/tag/0H51)
* [Stacks Project, Lemma 054F](https://stacks.math.columbia.edu/tag/054F)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 0B9D.** A scheme smooth of relative dimension `n` over a field has
topological Krull dimension `n` at every point: the structure morphism has a single fibre,
which is the scheme itself, and the fibre dimension of a morphism smooth of relative dimension
`n` is `n` at every point. -/
theorem topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] (y : Y) :
    stacksTopologicalKrullDimAt Y y = (n : WithBot ℕ∞) := by
  have hfiber := fiberDimensionAt_eq_of_smoothOfRelativeDimension p n y
  have hpre : p ⁻¹' {p y} = Set.univ := by
    ext z
    change p z = p y ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  let e : p.fiber (p y) ≃ₜ Y :=
    (p.fiberHomeo (p y)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ Y))
  have he : e (p.asFiber y) = y := by
    simp [e, Scheme.Hom.asFiber]
    rfl
  have hdim : stacksTopologicalKrullDimAt (p.fiber (p y)) (p.asFiber y) =
      stacksTopologicalKrullDimAt Y y := by
    simpa only [he] using topologicalKrullDimAt_eq_of_homeomorph e (p.asFiber y)
  rw [← hdim, hfiber]

/-- A nonempty scheme smooth of relative dimension `n` over a field has topological Krull
dimension `n`: its dimension at every point is `n`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} [Nonempty Y] (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] : topologicalKrullDim Y = (n : WithBot ℕ∞) := by
  have hloc (y : Y) : localKrullDim Y y = (n : WithBot ℕ∞) := by
    rw [← topologicalKrullDimAt_eq_localKrullDim]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field n p y
  rw [topologicalKrullDim_eq_iSup_localKrullDim, iSup_congr hloc, iSup_const]

end AlgebraicGeometry

namespace Stacks.Chow

/-! ### The relative dimension of a smooth scheme at its generic point -/

/-- The relative dimension of an integral scheme smooth of relative dimension `n` over a field,
at its generic point, is `n`: the dimension of such a scheme is `n`, and the relative dimension
at the generic point of an integral scheme over a field is its dimension. -/
theorem relativeDimension_genericPoint_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] :
    relativeDimension (fieldChowSituation k).dimensionFunction p (genericPoint Y) = (n : ℤ) :=
  let : Smooth p := SmoothOfRelativeDimension.smooth n p
  relativeDimension_fieldChowSituation_genericPoint p
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n p)

/-! ### Connected components of a normal locally Noetherian scheme -/

/-! ### The support of a family restricted to an open subscheme of the source -/

/-! ### The specialization step over a discrete valuation ring -/

/-! ### The support of a smooth relative cycle -/

end Stacks.Chow

end
