# Central tests admitting compact lifts

`Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralLiftDensityStatement`
relates the projection in `Ordinary.CentralLift` to the test spaces of
`Ordinary.CentralTest` and `Ordinary.Nonarchimedean`. It is an auxiliary result
for comparing traces computed on compact lifts with continuous functionals
on central Schwartz tests.

Let \(G\) be a locally compact Hausdorff group with its Borel measurable
space, \(Z\) a closed subgroup, and \(dz\) a regular Haar measure on \(Z\)
which is also right invariant. For a homomorphism \(\zeta:Z\to S^1\), set
\[
 P_\zeta F(x)=\int_Z F(zx)\zeta(z)\,dz .
\]
Every continuous \(f:G\to\mathbb C\) satisfying
\(f(zx)=\zeta(z)^{-1}f(x)\) with topological support contained in \(ZK\)
for some compact \(K\) has the form \(P_\zeta F\) for \(F\in C_c(G,\mathbb C)\).
This assertion uses neither centrality of \(Z\) nor total disconnectedness.

For the density assertion, assume also that \(G\) is totally disconnected,
\(Z\) is normal and central, and \(\omega\) is a smooth unitary character
of \(Z\). Take continuous left \(Z\)-invariant weights \(\Xi>0\) and
\(\sigma\geq0\). Assume \(\sigma\) is bi-invariant under a compact open
subgroup and every real sublevel set of \(\sigma\) is contained in \(ZC\)
for some compact \(C\). In `CentralSchwartz Ξ σ Z ω.toMonoidHom` the
subset of tests of the form \(P_\omega F\), with \(F\) continuous and
compactly supported on \(G\), is dense.

The two assertions come from compact normalization of the fiber integral
on \(Z\backslash G\) and `NonarchimedeanHecke.denseRange_toCentralSchwartz`.
Density gives uniqueness of continuous extensions from the projected tests.
Existence of a continuous trace extension requires additional estimates.
