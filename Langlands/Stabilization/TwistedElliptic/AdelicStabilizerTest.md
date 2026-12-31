# Testing a stabilizer over an extension of a completion

Fix a representative $x$ of an invariant geometric adelic coset, a
place $p$ of $F$, and a field $E$ containing both $F_p$ and $\bar F$
over $F$. Let $z$ be the evaluation of $x$ in $H(E)$ obtained by
projecting the adelic factor to $F_p$ and multiplying the two factors
in $E$. The subgroup `geometricStab` consists of those $g$ with
$zgz^{-1}$ in the image of $A(E)$ in $H(E)$.

The coset condition says that $x(\sigma x)^{-1}$ lies in the wide
image of $A$ for every $\sigma$ in the absolute Galois group of $F$.
Its evaluation therefore lies in the image of $A(E)$. Conjugation by
this element shows that replacing $x$ by $\sigma x$ gives the same
membership test. An automorphism of $E$ over $F_p$ acts on the evaluated
representative through its restriction to $\bar F$, by
[InnerLocalTest](InnerLocalTest.md). Applying it to a witness in $A(E)$
proves `geometricStab_stable`.

The placewise group `stabAt` of
[AdelicStabilizerSlice](AdelicStabilizerSlice.md) tests membership over
$\bar F\otimes_F F_p$. For the closed immersion of $A$ into $H$,
[InnerLocalEvaluation](InnerLocalEvaluation.md) detects this membership
by all Galois conjugates of the evaluation into $E$. They fix the
component from $F_p$ and evaluate the corresponding conjugates of the
representative. All the tests agree by the coset condition, giving
`mem_stabAt_iff_geometric`.
