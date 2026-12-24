# Comparison on the outside fixed subspace

Arthur, *A Stable Trace Formula I*, §3, p. 48, compares the global and
normalized weights for the extension $f\times u^V$. The spherical factor
is used on the subspace fixed by the outside compact group. This module
shows how such a comparison suffices for the weighted traces and the
unrestricted series on central translates of the lift.

For a section family $A$, `reweight` replaces its bounded weights by a
family $W$ only on labels which have both the specified central character
and a nonzero outside fixed vector. `AgreeOnFixed` requires equality of
the two weights on outside fixed vectors for almost every parameter, for
each such label. The section models, measures and integrated actions are
unchanged.

`trace_reweight` uses `SectionFamily.fixed` to see that the integrated
action on the lift has image in the subspace of agreement. The compositions
with the weights are therefore equal as operators. The other labels use
the original weight throughout. `absolute_reweight` transfers summability
of the integrals of the absolute values on the unrestricted support by
almost everywhere equality. For each central translate, the contribution
of a label acquires the same inverse central character for either weight.
Consequently `series_reweight` identifies the two unrestricted series on
all such translates, term by term.

`splitWeights` sums the pieces formed from normalized local operators and
outside ratios over the intermediate Levis. `reweight_split` records the
resulting operator identity for the modified family in the form used by
`SectionFamily.comparison`. To transfer the original expansion to this
family one still needs `AgreeOnFixed` for that sum. This is the substantive
splitting identity on the fixed subspace.
