# Spherical constant terms in finite-place product coordinates

`cyclicInductionProductSphericalExpansion` starts with a product chart for the completed tensor algebra \(K_v \otimes_K L\), with blocks over one chosen completion above \(v\). The normalized constant term of a spherical function on the ambient group over that completion is a finite sum of products of spherical tests on the actual upper completions. The same sum of products of character values computes the ambient spherical character whenever its spectrum has the product Euler polynomial of the block spectra.

The proof identifies each canonical completion projection with a chart projection followed by a field equivalence. Surjectivity onto the full product implies that the labels form a bijection. Pullback along the equivalences transports the block spherical functions and preserves their Satake parameters. Applying `blockSatakeConcatenation` and reindexing its products gives both identities.

This is the completion-coordinate form of the parabolic constant-term calculation used at unramified places in Henniart–Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*, §§7.8 and 8.10.
