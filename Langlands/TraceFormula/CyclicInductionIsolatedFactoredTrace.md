# The trace of the selecting tensor on the isolated restriction class

`CyclicInductionIsolatedFactoredTraceStatement` gives nonvanishing of the
ordinary trace of a selecting tensor that admits a simple trace expansion.
The groups are \(\mathrm{GL}_m\) over \(L\) and \(\mathrm{GL}_{md}\) over
\(K\) for a cyclic degree-\(d\) extension \(L/K\).
Its surviving rational orbits have one lower restriction characteristic
polynomial, with a chosen rational lower representative \(q_0\) regular
elliptic at a finite place of \(K\), and one geometric term is nonzero.
A comparison upper tensor
agrees with it in all retained factors except possibly one finite factor
and agrees there above the chosen lower class. The comparison upper tensor
matches the lower tensor everywhere, with regular support at one finite
place and with the integral unit matching off the chosen level. The
weight is the determinant character of a Hecke character with norm
kernel. For the supplied split centres and Haar data, the factors
on the localizations of a regular rational restriction have product one,
and the infinite factors are invariant under multiplication by square
scalars.

Choose a rational norm-one representative of the lower characteristic
polynomial and fix compatible measures there. `cyclicInductionRegularTermAtLevel`
uses the local factors and their Haar measures to identify every comparison
term above this regular class with a single scalar times the weighted lower
term. The equality of averaged upper tests on
these orbits passes this comparison to the selecting tensor. Its simple
trace expansion thus sums equal nonzero terms over the contributing
representatives, so its trace is nonzero.

This applies the geometric matching and trace formula of Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), §7.7 and §§8.4–8.7, to the isolated class of the
selecting test.
