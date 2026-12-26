# Cancellation and translation in the elliptic sum

`endoscopicRegrouping` implements the two changes of orbit in Arthur §4.4, pp. 194–196, and Mok §5.6, pp. 125–128. Use the group notation of `EndoscopicRegrouping`.

`orders` expands $|O|$ using $U$ and $|Z|$ using the kernel and range of the centre map. Multiplying the range order by its index gives $|A|$. The stabilizer identities reduce both sides to $[O:U]|C||K|$.

`split` first sums the constant summand over $O/U$. The order calculation and $|I|=[I:V]|V|$ turn this into a sum over $I/V$ with common factor $1/(\kappa |I|)$. Both indices are nonzero since the quotients are inhabited. The remaining summand `reduced` contains $\sigma(H^0)/|K|$ and the inverse order of $T$.

`translate` compares the centralizers by cancelling $z$ from the commuting equation for an element of the identity component. In `atClass` the resulting equality transports the geometric quotient data. The central quotient law then replaces $\sigma(H^0)/|K|$ by the connected constant of the centralizer, and the two occurrences of $m$ in the sign cancel. The test value retains the original argument $zs$.

`sumClasses` transports the dependent sum along the given equivalence, expands it by component and passes from a sum over a subtype to the finite sum defining `endoscopic`. Collecting the common factor from `split` and summing over the lifts gives the result.
