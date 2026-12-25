# Proof of the twisted comparison

`twistedBalance` proves `TwistedBalanceStatement`.

Fix a compatible family $Y$ and choose a common source $f$ for its
symmetric representatives. The representatives of $Y$ match $f$, so
`Specializes.full` gives a `HasSum` over the whole index: the terms are
$\iota_e S_e$, and the sum is the source form at $f$. Here $S_e$ is
`stable` evaluated on the representative of $Y$ at $e$.

For the predicted contributions, `TwistedSigmaStatement` identifies the
two weights `iWeight` and `eWeight` on the twisted fibre of the
`Expansion`. The component `Single` of `FibreComparisonStatement` applies
with both constant values equal to `Expansion.value f`, by
`regular_value` and `elliptic_value`. It gives an endoscopic term minus a
spectral term equal to the common weight times $0$. Thus the two grouped
terms agree. By `spectral_eq` and `endoscopic_eq`, the source form at $f$
equals the finite sum of the weighted predictions over the support of $Y$.

Outside the support of $Y$ its representative vanishes. Both branches of
`predicted` there evaluate a linear map at zero: the given form $M_e$, or
the stable contribution. Hence `hasSum_sum_of_ne_finset_zero` turns the
finite sum into a second `HasSum` over the whole index with the same
value. Subtracting the two `HasSum` statements and distributing $\iota_e$
gives `stable_sum`.

For `simple`, unfold `difference`, `traced`, `remainder` and `predicted`
at a simple datum and factor out $\iota_e$. The result is definitionally
$\iota_e$ times the spectral remainder minus the stable remainder recorded
in `distributions`. For `other`, the trace is zero by definition off the
simple data. There `predicted` is the stable contribution itself, so the
remainder is $\iota_e \cdot 0$.

For `total`, the support hypothesis on `difference` gives, by
`hasSum_sum_of_ne_finset_zero`, a `HasSum` over the whole index with the
finite sum over $U$ as value. Adding `stable_sum` termwise recovers the
weighted trace, since it equals `difference` plus `remainder`. The value
is unchanged because `stable_sum` has sum zero. No assumption is made that
the traces themselves vanish off $U$.
