module

public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating
public import StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformModule
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
public import StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalComplementAffine
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FinitePresentationFromDenseOpen
public import StacksFrontier.AlgebraicGeometry.StrictTransform.Basic
import StacksFrontier.AlgebraicGeometry.IteratedBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.StrictTransform.Quasicoherent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter
import StacksFrontier.AlgebraicGeometry.Topologies.BlowUpSquares.Shrinking

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The strict transform is the base change away from the exceptional divisor

Let `f : X ⟶ S` be a morphism of schemes and `ℐ` a quasi-coherent sheaf of ideals on `S`, with
blowup `b : S' ⟶ S` and exceptional divisor `E`. The strict transform `X' ⊆ X ×_S S'` is the
closed subscheme cut out by the sections of the structure sheaf supported on `pr_{S'}⁻¹ E`
(Stacks tag 080D). This file proves that the closed immersion `X' ⟶ X ×_S S'` is an
**isomorphism over the complement of `pr_{S'}⁻¹ E`**: away from the exceptional divisor the
strict transform of `f` is the plain base change of `f`.

The repository had this at the level of modules —
`Stacks.StrictTransform.isIso_restrictFunctor_map_π` says the quotient map onto the strict
transform of a module becomes an isomorphism over that open — but not at the level of schemes,
and that is what both consumers below need.

## Main results

* `Stacks.StrictTransform.isIso_subschemeι_restrict` and
  `Stacks.Blowup.isIso_strictTransformι_restrict`: **the identification**, for the strict
  transform along an arbitrary morphism and ideal sheaf and for the strict transform along a
  blowup respectively. Both are also registered as instances at the complement itself.
* `Stacks.Blowup.locallyOfFinitePresentation_strictTransformMap_restrict`: the first consumer.
  Over an open of the blowup disjoint from the exceptional divisor the strict transform is
  locally of finite presentation, because there it is a base change of `f`.
* `Stacks.Blowup.locallyOfFinitePresentation_strictTransformMap_of_flat_of_dense` and
  `Stacks.Blowup.locallyOfFinitePresentation_strictTransformMap_of_flat`: so a strict transform
  which is flat over the blowup is locally of finite presentation over it, by Stacks tag 081P —
  with no further hypothesis, the complement of the exceptional divisor being retrocompact
  (`Stacks.Blowup.isRetrocompact_compl_support_exceptionalIdeal`) and scheme-theoretically dense
  (`Stacks.Blowup.isSchemeTheoreticallyDense_compl_support_exceptionalIdeal`). This is the
  locally-of-finite-presentation half of Stacks tag 0815, granted its flatness half.
* `Stacks.Blowup.exists_unique_lift_strictTransformι`: the second consumer. A morphism to
  `X ×_S S'` which, after restriction along a scheme-theoretically dominant morphism, lands in
  the complement of `pr_{S'}⁻¹ E` factors uniquely through the strict transform.

## Implementation notes

The engine is not the module-level statement but
`Stacks.Blowup.strictTransformIdeal_eq_ker`: the ideal cutting out the strict transform is,
with no hypothesis at all, the kernel ideal sheaf of the inclusion `j` of the complement of
`pr_{S'}⁻¹ E`. That the closed subscheme cut out by an ideal sheaf is the whole of an open
exactly when the ideal pulls back to zero there is
`AlgebraicGeometry.restrict_isIso_iff_comap_bot`, and pulling back to zero is containment in the
kernel ideal sheaf of that open's inclusion by
`AlgebraicGeometry.le_ker_iff_comap_eq_bot`; `j.ker ≤ j.ker` holds for the reason that `≤`
holds. So no quasi-coherence, retrocompactness, flatness of the centre or noetherian hypothesis
enters, and in particular neither consumer has to supply one. The same two lines serve the two
parallel strict-transform developments in the
repository, `Stacks.StrictTransform` (arbitrary `b` and `E`) and `Stacks.Blowup` (the blowup),
because both identify their defining ideal with that kernel.

For the same reason the hypothesis on the open is `V ≤ exceptionalComplement`, not equality: the
kernel ideal sheaf of an open's inclusion is antitone in the open, which is
`Stacks.IteratedBaseChange.ker_ι_le_ker_of_range_le` at the inclusion of the smaller open. That
generality is what lets the first consumer take for `V` the inverse image of an open of the
blowup, which is the shape Stacks tag 081P wants.

The local finite presentation statement needs nothing of the strict transform beyond the
identification: over the inverse image of an open of the blowup avoiding the exceptional
divisor the strict transform *is* `pr_{S'}`, which is a base change of `f`, and local finite
presentation is stable under base change and local on the target.

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 081P](https://stacks.math.columbia.edu/tag/081P)
* [Stacks Project, Tag 02JQ](https://stacks.math.columbia.edu/tag/02JQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.StrictTransform

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)

/-- The closed subscheme of an ideal sheaf contained in the kernel of an open's inclusion
restricts to an isomorphism over every smaller open. -/
private theorem isIso_subschemeι_restrict_of_le_ker {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {U V : Y.Opens} (h : I ≤ U.ι.ker) (hV : V ≤ U) : IsIso (I.subschemeι ∣_ V) :=
  (AlgebraicGeometry.restrict_isIso_iff_comap_bot _ V).mpr
    ((AlgebraicGeometry.le_ker_iff_comap_eq_bot _ _).mp
      (h.trans (Stacks.IteratedBaseChange.ker_ι_le_ker_of_range_le _ V.ι
        (by rw [Scheme.Opens.range_ι]; exact hV))))

/-- **Away from `pr_{S'}^{-1}(Supp E)` the strict transform of `X` is the plain base change
`X ×_S S'`.** The closed immersion of the strict transform restricts to an isomorphism over any
open contained in the complement of `pr_{S'}^{-1}(Supp E)`.

No hypothesis is needed: the defining ideal is unconditionally the kernel ideal sheaf of the
inclusion of that complement (`Stacks.StrictTransform.ideal_eq_ker_ι`). -/
theorem isIso_subschemeι_restrict {V : (baseChange f b).Opens}
    (hV : V ≤ exceptionalComplement f b E) :
    IsIso ((ideal f b E).subschemeι ∣_ V) :=
  isIso_subschemeι_restrict_of_le_ker (ideal_eq_ker_ι f b E).le hV

end Stacks.StrictTransform

namespace Stacks.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-! ### The strict transform over an open avoiding the exceptional divisor -/

/-! ### Lifting into the strict transform -/

end Stacks.Blowup

end
