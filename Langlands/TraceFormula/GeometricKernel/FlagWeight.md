# A signed sum over rational flags

The rational diagonal can be organized by fixing the rational twisted
element first. For a standard twisted parabolic with underlying parabolic
\(P\), `Adelic.flagEntry` tests whether the flag represented by \(t\) is
incident with \(d\), meaning
\(t d \theta(t)^{-1} \in P(F)\). This is independent of left translation
of \(t\) by \(P(F)\) because the twist preserves the parabolic.

`flagWeight` sums the twisted dual chamber cutoff at \(t x\) over these
flags and then takes the alternating sum with the exponents of the
modified diagonal. This is a rational coset weight for use before any
integration over a centralizer. The definition uses the actual cutoff
and includes no discriminant or volume factor.

To compute the weight by `familyDiagonal`, fix \(x\) and use the kernel
`flagFamily` evaluating incidence at \(y x^{-1}\) in its first variable
\(y\). This kernel has the required rational parabolic invariance.
Changing \(x\) to \(a x\) for rational \(a\) thus gives the weight for
\(a^{-1}d\theta(a)\) at \(x\), by reindexing the left cosets.

`measurable_flagWeight` follows from measurability of the dual cutoff and
countability of the coset spaces. On a compact set of arguments only
finitely many flags have nonzero cutoff. Counting those flags gives a
bound uniform in the element, since both the cutoff and incidence take
values zero and one.
