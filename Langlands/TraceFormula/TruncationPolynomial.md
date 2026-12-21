# Recovering the truncation polynomial

Arthur, *The trace formula in invariant form* (1981), §2, pp. 16–19,
especially Proposition 2.3, continues geometric and spectral distributions
from sufficiently regular parameters to the point of Lemma 1.1.
Labesse and Waldspurger, *La formule des traces tordue d’après le Friday
Morning Seminar* (2012), in the section “Le polynôme asymptotique”, bound
the degree by the relative dimension for the twisted minimal Levi.
This module gives an elementary interpolation argument for that operation
on a real parameter space. Existence of the polynomial for a particular
kernel requires a separate theorem.

For a finite family of linear forms with a common positive direction,
`Chamber.Deep c x` means that every form takes value at least \(c\) on
\(x\). In particular, the empty family imposes no condition.
`Chamber.Continues d J p` requires a complex polynomial function \(p\)
of degree at most \(d\) and a real threshold above which \(J=p\).
The polynomial space is `Global.polynomialFunctions`, the complex span
of products of at most \(d\) real linear forms.

`extrapolate_eq` computes \(p(x)\) from \(p(x+h),\dots,p(x+(d+1)h)\).
For degree zero the first sample suffices. Otherwise the differences
of consecutive samples are samples of \(p(\cdot+h)-p\), whose degree
bound drops by one by `Global.polynomialDifference_mem`. Recursion
recovers the difference at \(x\), which is subtracted from the first
sample. `Chamber.exists_step` takes \(h\) to be a sufficiently large
nonnegative multiple of the positive direction. Every sample then lies
above the required threshold.

`Continues.unique` uses the larger of two thresholds so both polynomials
give the same samples. `Chamber.polynomial` selects this unique continuation
when it exists and defaults to zero otherwise. `Continues.polynomial_eq`
identifies the selection with any witness. Eventual equality, addition,
scalar multiplication and finite sums preserve the continuation relation.
Finally `Continues.translate` uses the same samples at \(x\) and \(x+z\)
when every form kills \(z\) and \(J\) is invariant under translation by
\(z\). This gives independence of representatives for the evaluation
point under the indicated invariance hypothesis.
