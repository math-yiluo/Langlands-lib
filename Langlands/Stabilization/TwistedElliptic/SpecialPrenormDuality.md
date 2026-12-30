# Quasi-semisimplicity at the identity

For an automorphism $\phi$ of a connected reductive geometric model,
`involution_square` upgrades the pointwise involution equation to an
equality of scheme automorphisms. The model is smooth over the algebraic
closure, so it is reduced and its rational points are dense.

`quasiSemisimple_duality` invokes `twistedStableBorelPair` with exponent
two and inner element $1$. Every representation sends this element to the
identity, a semisimple operator, and $\phi$ fixes it. The Borel subgroup
and maximal torus supplied by that theorem have invariant ranges because
precomposition with an isomorphism preserves the range. Transport along
the geometric chart now gives `IsQuasiSemisimple` at $1$ for the rational
twist. For the unitary forms the pointwise hypothesis follows from
`duality_twice`.
