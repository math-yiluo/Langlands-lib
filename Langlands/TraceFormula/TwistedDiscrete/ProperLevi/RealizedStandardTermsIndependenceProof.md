# Independence of the realized proper Levi traces

`realizedStandardTermsIndependence` derives the [change of parabolic
statement](RealizedStandardTermsIndependence.md) from
[`realizedStandardTerms`](RealizedStandardTermsProof.md) and the four
operator results used below. Only the first assembly needs a trace-class hypothesis.
Finiteness of the indexing families enters at the last step.

## Existence for both geometries

Apply `realizedStandardTerms` to each of `C` and `J.geometry`. For either
geometry this gives the actions, transfers at every adelic point and fixed
unitary return operators. To fill the `standard` field of `RealizationData`,
specialize the final assertion to the zero measure, the identity point and
empty selections. The assembled `intertwiningOp` is the same return operator
for every such specialization, so its agreement at zero applies without any
restriction on the later tests or selection.

## Comparison for arbitrary realizations

Take any two realizations and fix a regular class with representative
$u=d\theta$. Write $P,P'$ for the two parabolics and $Q=u.P$, $Q'=u.P'$
for their transports. Denote the return operators by $I,I'$ and the
transfers for the common point $a\theta$ by $T,T'$. Apply `standardAtZero`
to `J.compatibleP` and `J.compatibleQ` to choose the unitaries
$A=M_{P'\mid P}(0)$ and $B=M_{Q'\mid Q}(0)$.

* `transferSquare` uses the two transport diagrams, the character conditions
  and the realization of both transfers to give $T'A=BT$.
* The two transports also supply compatibility from $Q$ to $P$ and from
  $Q'$ to $P'$. The cocycle clause of `standardAtZeroIndependence` applied
  to the four standard maps gives $I'B=AI$.
* `standardAtZeroAction` gives intertwining by $A$ of the two source actions
  twisted by the same character $\xi$.

Thus $I'T'A=I'BT=AIT$. Intertwining identifies the selected spaces for
common spectral parameters and carries the integrated test action to its
counterpart. For each integrable test, `weightedTrace_independent_selected`
uses these identities to transfer trace class and equate the traces of the
compressions. The selected span in `ProperTerms.compression` is definitionally
the selected subspace used there, as in `selectedSpan_selectedParts`.

Finally `Change.leviData` replaces only `LeviDatum.UP`. The rational Levi
subgroup, its Weyl order and the action defining `classDet` stay fixed.
Consequently the regular classes, representatives and `LeviDatum.coefficient`
are definitionally unchanged. Multiplying the trace equality by that common
coefficient and applying `Finset.sum_congr` proves equality of the finite
[remainders](Remainder.md).
