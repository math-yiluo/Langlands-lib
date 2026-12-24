# Outside coefficients on ambient families

For the split torus of SL₂, `SplitDual.AmbientFamily V` is the image of
the unitary Hecke characters unramified outside $V$ under the map to
ambient Frobenius classes. Its elements are families of classes with a
proof of liftability. Equality is pointwise equality of classes.
`value_range` describes this image using the Satake family realizing the
away Hecke character of the adelic line, by `realizes_iff` from
`OutsideSplitRealization`. Restriction forgets the places added to $V$.

This gives a rank-one version of the outside factor of Arthur, *A stable
trace formula I. General expansions*, §3, (3.7)–(3.10), with the imaginary
twist included in the classes. `outside` evaluates the coefficient at
zero on a chosen lift. `outside_ofCharacter` identifies the result with
the same evaluation on any unitary lift, using the paired factors from
`OutsideSplitAmbient` and `Satake.r_paired_zero`. The value on the Levi
itself is one. `outside_twist` recovers the original coefficient at every
parameter by translating the character. `outside_estimate` transports the
real analyticity and polynomially weighted integrability estimate along
each such family of twists.

`correction S` evaluates the finite coefficient on the chosen lift.
For $S$ disjoint from $V$, `correction_eq` allows any Hecke character
unramified outside $V$ whose ambient classes agree on $S$. Indeed, the
scales are all $1/2$ and the paired factors agree there, so
`finiteCoefficient_paired_zero` applies. In particular `correction_congr`
shows that two families agreeing on $S$ have the same correction on every
Levi quotient.

For $V\subseteq T$, `outside_change` expresses the value on a Levi quotient
as the splitting convolution of the outside coefficient of the restricted
family with the correction for $T\setminus V$. Apply `SplitDual.change`
to the chosen character at zero, project zero to each quotient and use
`outside_ofCharacter` on the restriction. The formula uses only the
ambient family. No assertion of liftability for arbitrary ambient
Frobenius data is required.
