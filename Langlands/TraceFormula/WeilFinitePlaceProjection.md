# Place coordinates of the adelic Weil comparison

For a finite place \(v\) of \(K\) and \(w\) of \(L\) above \(v\), the canonical
completed tensor homomorphism has a coordinate \(K_v\otimes_K L\to L_w\).
Applying it entrywise gives `finiteTensorMatrixComponent`.

`finiteComponent_cyclicWeilAdelicMap` applies the localization equality
`GeneralLinearWeilAdelicLocalizationStatement` and then takes this component.
The entrywise equality follows from `finiteTensorEvaluation` by applying it
to the inverse image of each upper adelic entry under the adele tensor
equivalence.

For insertion at a lower finite place, `atPlace_ofPlace_of_ne` gives the
identity at every other lower place. The finite projection theorem passes
this identity to every upper finite place above another lower place.
`infinite_cyclicWeilAdelicMap_ofPlace` uses `infiniteTensorEvaluation` to
pass the identity at each lower infinite place to the upper archimedean
matrix entries.

These identities use the localization comparison for the
restricted product of actual adelic points, as in Getz and Hahn,
*An Introduction to Automorphic Representations* (2024), §2.3,
Proposition 2.3.1.
