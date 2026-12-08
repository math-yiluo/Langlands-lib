# Matched squares at infinite places of number fields

`cyclicInductionInfiniteSplitSquare` specializes the split archimedean descent square to an infinite place of a number field extension. It assumes a cyclic algebra splitting that intertwines the generator with the cyclic shift, a trivial infinity component of the Hecke character, a trivial lower weight, and the sign eigenvector used in the transfer factor. For arbitrary Borel Haar measures it produces weighted matched smooth compactly supported tests. The upper test is a positive scalar times an average of correlations. The kernel slice at the distinguished parameter is real and nonnegative, positive at the identity, and supported inside the prescribed identity neighborhood in the sense that it vanishes outside that neighborhood.

The proof uses the real or complex completion isomorphism to identify the local absolute value with the absolute real norm. It then applies `cyclicInductionSplitSquareTests` with the corresponding parabolic Haar data. The upper smoothness proof transports Levi smoothness through completed Weil coordinates. The parameter space is the product of two compact unitary groups with the product Haar measure.

`infiniteWeilProductCoordinates` groups the infinite adelic upper factors by the infinite places below them. Its inverse selects the group indexed by the restriction of each upper place, then takes the component of that upper place. The continuous multiplicative equivalence has `infiniteLocalGL` as its component maps.

The local construction applies the normalized split descent from Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.7. The small kernel slices and the grouping by places prepare the archimedean trace products used in §§8.9–8.10.
