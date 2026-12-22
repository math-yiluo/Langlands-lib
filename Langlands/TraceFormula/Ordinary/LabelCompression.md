# Comparing the ordinary and adelic label compressions

For a normalized label $s$, level $L$ and finite place set $V$,
`Ordinary.labelClasses hG L V s` is the set of norm-one unitary classes
$\pi$ satisfying `π.HasLabel hG L V s`.

The main action on the canonical quotient agrees with the inflation of
its norm-one restriction by `mainTerm.action_projection` and the trivial
character computation `ordinaryDatum.action`. In the proper term of a
realization `R : AtZero C`, `AtZero.action_projection` uses
`normOneInduced_projection` for the action on the source space and
removes the trivial character twist. For both actions,
`TraceTerm.selectedSpan_of_projection` of `Ordinary.LabelInflation` then
identifies the closed submodule selected by the adelic label with the
closed sum selected by `labelClasses` on the norm-one group. These are
`mainTerm.labelSpace` and `AtZero.labelSpace`.

Take an integrable adelic test satisfying `FourierRegular` for the
ordinary slice, and a continuous compactly supported test on the norm-one
group agreeing with it almost everywhere for `ordinaryDatum.fibreHaar`.
`mainTerm.labelCompression` and `AtZero.labelCompression` identify the
corresponding Fourier slice compressions and the ordinary `TraceTerm`
compressions with that Haar measure. The proof combines the submodule
identifications with `mainTerm.sliceMain_eq` and `AtZero.sliceProper_eq`.

`SameCompression` expresses equality of the submodules in a common
ambient Hilbert space together with heterogeneous equality of the
endomorphisms. After identifying the submodules, this is ordinary equality
of the compressed operators. Consequently the defined traces agree and
trace class is equivalent on the two sides by `SameCompression.trace`
and `SameCompression.traceClass`. These results transfer a trace-class
bound when one is available.
