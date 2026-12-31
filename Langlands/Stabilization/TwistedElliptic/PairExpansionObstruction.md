# A support obstruction to the elliptic pair expansion

`PairExpansionObstructionStatement` is an internal counterexample statement
for `PairExpansionStatement` in `PairExpansion`, the Library formulation
of the elliptic pair expansion associated with Labesse V.3.2. It concerns
the precise special points, trace and terms used there.

The example is over $\mathbb Q$. It gives a connected reductive group, an
automorphism $\theta$ with `SplitRegular θ`, a quasi-split chart and a twisted
inner form. The identity is quasi-semisimple and elliptic. The character is
trivial. The data include elliptic measures $M$, a system $\Gamma$ of rational
elliptic representatives and a test $f$. Stable measures exist and so does a
system of representatives of the admissible pairs for this character.

The real part of $M.\mathrm{ellipticTrace}(\Gamma,1,f)$ is strictly positive.
Every individual admissible pair term vanishes after averaging $f$ with
**any** measure on the positive twisted centre. For every representative
system the series with averaging measure $M.dz$ is summable. For every
choice of stable measures its sum multiplied by the prescribed coefficient
differs from the trace.

The final conjunct is $\neg\,\texttt{PairExpansionStatement.\{0\}}$.
The existence of stable measures matters because the equality in that
statement is universally quantified over such measures. This formulation
tests the pair expansion directly, independently of further stabilization.
