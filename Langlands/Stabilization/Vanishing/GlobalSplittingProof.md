# Proof of global stable splitting and rearrangement

`globalSplitting` proves [`GlobalSplittingStatement`](GlobalSplitting.md)
for every family `B` of stable forms and every `StableSplitting B`. Its
three conjuncts are `StableSplitting.active`, `StableSplitting.expand` and
the finite enlargement constructed at the end. The proof uses
[`iteratedSplitting`](IteratedSplittingProof.md),
[`relevantTuples`](RelevantTuplesProof.md) and
[`orbitClosure`](OrbitClosureProof.md).

## Support of the coefficients

`StableSplitting.active` is the support assertion of `iteratedSplitting`,
applied in the supplied coordinates `coordinates` of the final tuple.

## The expansion at each ambient parameter

On a product test at a relevant marked point, apply the numerical
recursion of `iteratedSplitting` to the partial values. Use `start` at the
root, `split` for the recursion and `finish` and `descent` for the last
level. At irrelevant points both the original summand and every modified
constant term are zero by definition. This proves
`StableSplitting.onProducts`.

`StableSplitting.expand` takes the difference between the summand and the
computed finite combination of transferred terms. It belongs to the
specified submodule `continuous` of the dual by `top_mem`, `term_mem` and
closure under finite linear combinations. It vanishes on products by the
calculation above. The determining property `determines` then gives the
equality as linear forms, so it holds at every test.

## Simultaneous enlargement and cancellation

For each tuple with nonzero coefficient, apply `relevantTuples` to get the
finite group of (9.3), its shift on representatives, and vanishing on any
finite set closed under that shift. Apply `orbitClosure` to all these
groups together with the injection of marked parameters into the quotient
torus. This yields a single finite set $U$ containing the elliptic support
and closed under all the shifts. The preceding vanishing applies to $U$
for each tuple's chosen distribution, which proves `StableSplitting.Cancels`
for every supported tuple. Finally use the exchange of sums from
`orbitClosure`. The original summand vanishes outside elliptic support by
definition, and the private lemma `restrict_sum` discards the tuples with
zero coefficient from the expansion. No support assumption is used for an
individual split term in the ambient parameter.
