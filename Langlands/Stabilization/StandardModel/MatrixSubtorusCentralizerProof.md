# Centralizers of charted tori in connected matrix groups

`matrixSubtorusCentralizer` proves `MatrixSubtorusCentralizerStatement` using its hypothesis `MatrixSchemeStatement`. The argument transports two structural facts about group schemes to the matrix realization used for the regular averages.

For a connected reductive matrix group $H$ and a charted torus $T\le H$, take the representation $\rho$ and the split torus inclusion $i$ of the realization hypothesis. Suppose the image functor of a morphism $j$ is the centralizer functor of $i$. Then `MatrixCentralizer.image` identifies the matrix image of the restriction of $\rho$ along $j$ with $H\cap Z_{\mathrm{GL}_n}(T)$. Indeed `torusCentralizer_carrier_base` computes the centralizer on complex points. Every matrix in the intersection lifts to an ambient point by the range condition, and the pointwise centralizer equivalence places that lift in the image of $j$. The same equivalence gives the forward inclusion.

`fieldCentralizerRepresentability` supplies a closed representative $j$ because the split torus is affine. Its source is connected reductive by `splitTorusCentralizerReductive`. For a representation of such a group, `MatrixCentralizer.connected` uses `DualModelConstruction.isConnected_range_rationalMatrix` to obtain connectedness in the classical topology. Consequently the full matrix centralizer equals its identity component.

When $T$ is maximal, the realization hypothesis makes $i$ a maximal torus. `maximalTorusCentralizer` now allows $i$ itself in place of $j$. The point isomorphism and chart identify its matrix image with $T$, giving the claimed equality.
