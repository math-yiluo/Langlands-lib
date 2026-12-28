# The connected recurrence for the constants

Arthur, *Unipotent automorphic representations. Global motivation*,
§8, pp. 55–56, defines the constants by equation (8.2) on a connected
group with finite centre. `SigmaRecursion.value` implements this step
for a fixed choice of the two systems of representatives at each such
reductive group. `choices` obtains them from `SigmaEnumerations`.

For a connected group \(H\) and the chosen elliptic transversal \(R\),
let \(d\) count those \(s\in R\) whose centralizer in \(H\) is all of
\(H\). Each contributes \(\sigma(H)\) with component denominator one.
The identity is semisimple and elliptic since \(Z(H)\) is finite. Its
conjugacy class is a singleton, so \(1\in R\) and \(d>0\). `decompose`
splits the sum according to this centralizer test. We solve for the
unknown constant by

\[
  \sigma(H)=\frac{1}{d}
   \left(i(H)-\sum_{\substack{s\in R\\H_s\ne H}}
           |\pi_0(H_s)|^{-1}\sigma(H_s^\circ)\right).
\]

For termination we use the dimension of the complex linear span of
the matrices of the group. All matrices in the span of \(H_s^\circ\)
commute with \(s\), since the commutation equation is linear. Equality
of spans would force every element of \(H\) to commute with \(s\),
contrary to \(H_s\ne H\). Thus each recursive argument has strictly
smaller span dimension.

On all groups outside the stated domain the definition gives zero.
`supported` proves the support property and `comparison` verifies the
equation for the chosen systems. Given `SigmaUniquenessStatement`,
`forced` shows that any supported family satisfying the full
single-component comparison equals this recursive family. It applies
that comparison to the component of the identity in \(H\).

`sigma_of_laws` records what remains to obtain `SigmaStatement`.
Besides uniqueness, enumeration and central quotient realizations, it
takes the quotient law and the single-component and union comparisons
for the constructed family as hypotheses. The connected recurrence
alone does not prove independence of the choices.
