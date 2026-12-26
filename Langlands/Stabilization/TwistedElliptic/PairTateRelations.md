# Descending the Tate map for a pair of tori

Let \(f:S\to T\) be a homomorphism over a number field, with both
schemes split tori after extension to a finite Galois level \(E/F\).
Write \(M,N\) for their cocharacter lattices there, \(G\) for the
Galois group and \(\nu\) for its norm. The subgroup `admissible` is

\[
  P=\{(s,x)\in M^G\times N : f_*s=\nu x\}.
\]

`relations` consists of the pairs in \(P\) of the form
\((\nu u,x)\) with \([x]=[f_*u]\) in \(N_G\). Thus `latticeQuotient`
accounts both for norm pairs and for the ambiguity in choosing a
representative in the target coinvariants. Its group law is written
multiplicatively in Lean.

For an arithmetic fundamental cocycle, `compare` maps this quotient
to the adelic cohomology group `(pair f).H0`. It assumes `IsTorus`
for the target over the base field. This construction is derived from
the shifted pair in Labesse, *Stable twisted trace formula, elliptic
terms*, IV.1, p. 511, using the single-torus isomorphism of Kottwitz,
*Stable trace formula, elliptic singular terms* (1986), (2.1.1),
pp. 373–374. The quotient and descent proof are internal to this
construction.

## Proof

Both cochains in `PairTateCocycle.total` depend additively on their
cocharacters by bilinearity of the tensor product and additivity of
evaluation. This gives `totalClass` even for an arbitrary two-cocycle.
For an arithmetic fundamental cocycle and \(s=0\), `total_zero_left`
identifies the class with the edge of the torus Tate class of
\([x]\). It chooses idèle lifts and compares the cochains by
`levelDuality_witness` and `evalTensor_normZeroCochain`. In particular
\([x]=0\) gives the identity. For a general relation subtract
\((\nu u,f_*u)\), whose class is trivial by `total_norm`. The remainder
has source zero and target zero in coinvariants. The resulting
`total_relation` supplies the kernel inclusion for the quotient lift.
No injectivity, surjectivity or change of level is asserted here.
