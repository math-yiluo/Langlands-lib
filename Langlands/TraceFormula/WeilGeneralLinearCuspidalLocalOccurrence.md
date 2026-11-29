# The local tensor of a cuspidal realization occurs in the cuspidal `L²` summand

Module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence`, namespace
`Langlands.TraceFormula`. It contains one public theorem and private auxiliary declarations:

- `weilCuspidalLocalTensorOccurrence`.

## Setting

All notation is that of `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`
(see its Markdown). `L/K` is a finite extension of number fields, `W = Res_{L/K} GL_{r+1}`,
`S` the group-scheme cuspidal `L²` space of `W` with the right action `πc` of `W(𝔸_K)`, built
from the group data `hPD, hG, T, i, hi, I, e, hc`. `R : CuspidalOperatorRealization L r` is a
cuspidal operator realization over `L`, `Ψ : R.Space →ₗ[ℂ] S` a linear map with
`IsWeilFormClass K L r T i (Ψ f) (R.realization.toContinuous f)` for all `f` (hypothesis `hΨ`),
and `P` the closure of the range of `Ψ` (hypothesis `hP`). For a finite place `v` of `K`,
`D : CuspidalSpectralPresentation.{u, uV} R` is a spectral presentation of `R`, and the space
`⨂_{w | v} (D.localComponent w.1).Space` carries the instances of the statement.

## Statement

`weilCuspidalLocalTensorOccurrence`: let `τ` be a representation of `W(K_v)` on
`⨂_{w | v} (D.localComponent w.1).Space` with

`hτ : τ = tensorPullbackRepresentation (r + 1) h π ∘ localPointsEquiv K L (r + 1) (.inr v)`,

where `h w` is the `w`-component of `finiteTensorMap v` and `π w = (D.localComponent w.1)`'s
representation. Then there is a linear map `j : ⨂_{w | v} (D.localComponent w.1).Space → S`
with `j ≠ 0`, `j` injective, range of `j` contained in `P`, and
`j (τ y x) = πc (ofPlace K W (.inr v) y) (j x)` for all `y ∈ W(K_v)` and all `x`.

The action `τ` is an explicit argument with the defining equation `hτ`, so a caller can supply
it in the form in which it appears in its own context; the proof substitutes `hτ`. No trace
factorization is used, and no hypothesis of irreducibility or admissibility of the local
components.

## Proof

1. **`Ψ` is injective** (private `weilFormL2_injective`). If `Ψ x = Ψ y`, the continuous
   representatives on the quotient given by `hΨ` agree almost everywhere for the quotient Haar
   measure, which is positive on nonempty open sets (`haarQuotientMeasure_isOpenPosMeasure`), so
   they agree everywhere (`Measure.eq_of_ae_eq`). Their pullbacks to `W(𝔸_K)` therefore agree,
   and since `weilGeneralLinearAdelicMap` is surjective
   (`weilGeneralLinearAdelicMap_surjective`) the two continuous functions on `GL_{r+1}(𝔸_L)`
   agree. The realization's maps to continuous functions are injective, so `x = y`.
2. **`Ψ` intertwines finite translations** (private `weilFormL2_finiteTranslate`). If a finite
   adele `d` of `GL_{r+1}(𝔸_L)` satisfies `AdelicGL.ofFinite d = Φ a` for some `a ∈ W(𝔸_K)`,
   then `Ψ (R.realization.finiteRepresentation d x) = πc a (Ψ x)`. The continuous representative
   of the translated form is the right translate by `a` of that of `x`, because `Φ` is
   multiplicative and the realization's finite action is right translation
   (`toContinuous_finiteRepresentation`, `ContinuousRationalFunctions.evaluate_rightAction`).
   Right invariance of the quotient Haar measure (`haarQuotientMeasureRightInvariant`) carries
   the almost-everywhere equalities to the translated classes
   (`coeFn_quotientL2RightTranslate`).
3. **The local insertion upstairs.** For `y ∈ W(K_v)`, the private `upperLocalInsertion y` is the
   finite part of `Φ (ofPlace K W (.inr v) y)`. By
   `weilGeneralLinearAdelicMap_ofPlace_ofFinite` its image under `AdelicGL.ofFinite` is
   `Φ (ofPlace K W (.inr v) y)`, so step 2 applies to it. By
   `weilGeneralLinearAdelicMap_ofPlace_finite_of_ne` its local projection is `1` at every finite
   place of `L` not above `v` (private `upperLocalInsertion_support`), and by
   `weilGeneralLinearAdelicMap_finite` its component at `w | v` is the `w`-component of
   `finiteTensorMap v` applied to `localPointsEquiv K L (r + 1) (.inr v) y`. So `τ y` is the
   tensor product of the local operators of `upperLocalInsertion y` at the places above `v`
   (private `upperTensorAction_eq_finiteAction`).
4. **Occurrence in the realization.** `cuspidalFiniteTensorOccurrence` (module
   `Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence`), applied over `L` with
   the inclusion of the places above `v`, gives an injective linear map
   `⨂_{w | v} (D.localComponent w.1).Space → R.Space` intertwining these tensor products of
   local operators with the finite adelic action. By step 3 it intertwines `τ y` with the action
   of `upperLocalInsertion y` (private `restrictOccurrence`, `upperTensor_occurs`).
5. **Nonvanishing.** Every `D.localComponent w.1` is nonzero (`D.localComponent_ne_bot`), so a
   pure tensor of nonzero vectors is nonzero (`CuspidalSupport.exists_tprod_ne_zero`) and the
   tensor product is nontrivial (private `upperTensor_nontrivial`).
6. **Conclusion** (private `composeOccurrence`). `j` is `Ψ` composed with the map of step 4. It
   is injective by steps 1 and 4, nonzero because its source is nontrivial, has range in `P`
   because the range of `Ψ` is contained in its closure `P`, and is equivariant by steps 2–4.

Several declarations carry finite `maxHeartbeats` and `maxRecDepth` options, and
`upperTensor_nontrivial` carries `synthInstance.maxHeartbeats 400000`, which the instance
search for the local component carriers needs.

## Provenance

Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle* (2011), work with the already grouped local representation at a place `v` of the base
field: a representation of `G(E_v)`, where `E_v = ∏_{w | v} E_w` by II.6.1, printed p. 118
(see II.6.4, printed p. 120, and the Proposition of II.6.5, printed pp. 121–122). The
identification of that group factor with the tensor of the specified components
`D.localComponent w.1`, `w | v`, is not taken from the source: it is the Lean construction of
this module and of the module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof`.
The embedding of a finite tensor of local factors into the global representation uses a finite
stage of the restricted tensor product, which Flath, *Decomposition of representations into
tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), §2, printed pp. 180–181, defines
using finite stages and nonzero reference vectors; in the Library this is
`cuspidalFiniteTensorOccurrence`, built from `RestrictedTensor.reassemble` and a nonzero vector
in the complementary restricted tensor. This module carries out step 3 of "Why the statement is
true" in the Markdown of `WeilGeneralLinearCuspidalLocalTensorTraceStatement` up to the
occurrence in `P`; the comparison of continuous representatives in a quotient `L²` space is
specific to the Library's model.

## Dependencies

- `Langlands.TraceFormula.WeilGeneralLinearAdelicLocalCoordinates`: `weilGeneralLinearAdelicMap`
  and its coordinate theorems.
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence`:
  `cuspidalFiniteTensorOccurrence`.
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`:
  `tensorPullbackRepresentation`, `weilLocalTensorTraceLocalSpaceAddCommGroup`.
- Reached through the imports: `IsWeilFormClass` (module
  `Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationStatement`) and the
  quotient `L²` lemmas `haarQuotientMeasure_isOpenPosMeasure`,
  `haarQuotientMeasureRightInvariant` and `coeFn_quotientL2RightTranslate` (module
  `Langlands.Automorphic.GroupSchemeQuotientL2`).
- `Langlands.Automorphic.DeterminantMultipleSpectrum`: `toContinuous_finiteRepresentation`.
- `Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof`:
  `CuspidalSupport.exists_tprod_ne_zero`.
