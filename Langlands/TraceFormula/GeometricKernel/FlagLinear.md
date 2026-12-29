# Linear flag heights on the relative character space

For a strongly regular point, let \(C\) be the centralizer inside the
ambient norm-one group. Let \(\ell:C\to E\) be the relative logarithm
with positive section \(\sigma\) from `CentralizerSection`. For each flag
\(q\) of type \(I\) incident with the point, `flagLinear` gives a
continuous real-linear map
\[
 \lambda_{I,q}: E \longrightarrow \operatorname{Relative}(I)
\]
by evaluating `flagHeight` at \(\sigma(v)\). Continuity and additivity
follow by composition, and `AddMonoidHom.toRealLinearMap` supplies real
linearity.

For \(a\in C\), the ratio \(\sigma(\ell(a))a^{-1}\) belongs to the
common kernel of the flag heights. Multiplicativity of the height into
the additive group therefore gives
\(\lambda_{I,q}(\ell(a))=\operatorname{flagHeight}_{I,q}(a)\).
Applying this to a second section proves independence of the section.

For every real \(B\), `parameterRegion` imposes the upper bound \(B\)
on every coordinate of every \(\lambda_{I,q}\). This set is compact.
Indeed it equals the image under \(\ell\) of a compact set of
representatives from `FlagRegion`, since the logarithm vanishes on
rational points. At \(B=0\) the region consists of the origin by the
intrinsic kernel description of `CompactPart`.

Finally `parameterDensity_affine` writes the character times the flag
weight in `CentralizerHaar` as the character times an alternating sum
of strict cone indicators. Each cone argument has linear part
\(\lambda_{I,q}(v)\) and constant part given by the projection of the
translated Iwasawa height minus the truncation parameter. The identity
is pointwise and retains the sums over incident flags inside the density.
