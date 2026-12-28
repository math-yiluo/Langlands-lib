# Testing a character on a section and on kernel bars

Let $\pi\colon W\to G$ be a group homomorphism with a set-theoretic
section $s$. Assume that $\ker\pi$ acts trivially on the target
cocharacter lattice of $f\colon S\to T$. For a character of the total
cycles trivial on `productRelation`, `TorusDual.eq_one_of_section`
gives two sufficient tests for triviality.

* Test all single bars $[k,x]$ with $k\in\ker\pi$. Each is a cycle.
* Test all cycles whose bar labels are lifted from $G$ using $s$, with
  arbitrary vertex subject to the cycle condition.

`WeilChain.relabel` maps the labels of bars by a function and leaves
vertices unchanged. `sectionCycles` is the kernel of the differential
after relabeling by $s$, and `liftSection` maps this kernel to cycles on
$W$. In particular the second test retains the relation between the
vertex and the bar differential. The section need not preserve products.

## Proof

Extend the character algebraically to all chains by divisibility of
$\mathbf C^\times$. Put $k=w\,s(\pi(w))^{-1}$. By the product relation
the value on $[w,x]$ is the product of the values on $[k,x]$ and
$[s(\pi(w)),x^k]$. The first test removes the first factor and $x^k=x$.
The same replacement of $w$ by $s(\pi(w))$ preserves the differential.
Both equalities extend to all chains since bars and vertices generate.
Thus each cycle projects to a section cycle whose lift has unchanged
character value. Apply the second test to this lift.

## Arithmetic specialization

`TorusClass.AtLevel.pairing_transfer_iff` uses the restriction of the
Weil projection to the Galois group of a finite splitting level. Its
kernel acts trivially by `finite_action`. The ratio of a continuous
dual class evaluated by `pairing` to an adelic character pulled back by
`transfer` kills the product relations by `mem_range_pairing_iff` and
`transfer_productRelation`. Agreement on the two families is therefore
equivalent to equality on all cycles. This criterion leaves the two
families of character identities to be established for the given data.
