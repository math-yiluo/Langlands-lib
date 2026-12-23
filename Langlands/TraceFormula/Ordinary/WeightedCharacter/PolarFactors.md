# Opposite factors from a common pole clearing

The comparison with canonical normalization uses opposite meromorphic
factors related by conjugation on the imaginary axis. See Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), §2, pp. 5–8, especially Lemma 2.1 and the proof of Proposition
2.3. For the context of normalized intertwining operators see also
Arthur, *Intertwining operators and residues I. Weighted characters*
(1989), §2, Theorem 2.1, pp. 28–29.

`PolarFactorsStatement` is a derived scalar criterion. The source of
its hypotheses is the common clearing in
`Langlands.Plancherel.DynamicCommonLeviPairPoleData.exists_pairPoleData`.
There the inverse round-trip scalar has a presentation \(n/d\), the
pole product \(q\) satisfies \(q^2\mid n\), the denominator \(d\) is
nonzero on unitary characters, and
\[
   |q|^2 |d| \le C |n|.
\]
For a rank-one specialization write \(n=q^2m\), \(\sigma=m/d\) and
\(\mu=n/d\). The scalar criterion assumes directly the resulting
analytic conditions and nonnegativity on the imaginary axis. It
does not assert that every restriction is generically nonzero.

Precisely, let \(q,\sigma\) be complex analytic at all \(it\), and
suppose \(\mu=q^2\sigma\) as germs there. Suppose \(q(ix)\ne 0\)
on punctured intervals about each \(t\), \(\mu(it)\) is real and
nonnegative, and \(|q(it)|^2\le C|\mu(it)|\) for all \(t\).
Then there are functions \(u,v\) analytic and nonzero on the imaginary
axis with \(|u(it)|^2=|v(it)|^2=|\sigma(it)|\). The functions
\[
   r=1/(qu), \qquad s=1/(qv)
\]
form an `IsOppositePair` and satisfy \(\mu=(rs)^{-1}\) near each
point of the axis. `polarFactor` uses the field convention for
inversion at zero. At every \(t\) with \(q(it)\ne 0\), translating
the real coordinate by \(t\) gives `RegularFactors` for this pair
and \(\mu\).

The result constructs auxiliary local meromorphic normalizing factors.
It makes no assertion of a rational normalization on a full complex torus.
