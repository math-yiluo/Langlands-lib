# The full centralizer comparison for adelic norm pairs

`normOneCentralizerEquiv_continuous` upgrades the assumed norm-one
centralizer isomorphism `e` to a topological group isomorphism. The
adelic matrix comparison gives an explicit continuous inverse by
conjugation by the rational matrix `y` after coefficient extension.
The inverse is an open map by the group open mapping theorem, using
sigma-compactness of its domain and the locally compact Hausdorff
codomain.

`fullNormCentralizerEquiv` combines `e` with the identity on the
positive factor in the full centralizer decompositions.
`fullNormCentralizerEquiv_atPlace` identifies each local component with
the local norm-centralizer isomorphism. It localizes the conjugation
identity for `e` and uses compatibility and centrality of the positive
embeddings. `map_fullNormCentralizerEquiv` then transports the product
of a positive Haar measure and the twisted norm-one measure to the
ordinary product measure scaled by the ratio of the positive measures.
This extends the local conjugation and associated-measure convention of
Henniart–Lemaire, I.2.5, to the Library's full adelic groups.
[Fixed direct factor](FullFactorTwistedOrbital.md)
[Local matching](GeneralLinearBaseChangeLocalMatching.md)
