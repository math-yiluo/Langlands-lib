# Levi operations on the weighted value

This module specializes the descent and alternate splitting identities of
J. Arthur, *An introduction to the trace formula* (2005), §17, Lemmas
17.5 and 17.6, pp. 99–101, to the value at zero of a smooth chamber
family germ. The inputs in `Langlands.LinearAlgebra.GMFamiliesStatement`
are the smooth extension of Lemma 17.1 and the two identities away from
finite unions of hyperplanes. Here all Levi spaces come from the same
root set and real inner product. The inner product fixes the Euclidean
measures in the chamber denominators and in the determinants.

Write \(a=\mathfrak a_M\), \(z=\mathfrak a_G\), and regard a real
functional \(\Lambda\) as the parameter \(i\Lambda\).
`weight R a c` takes the limit at zero of
\(\sum_P c_P(\Lambda)/\theta_P(\Lambda)\) through parameters where
every denominator is nonzero. Its use presupposes existence of the
limit. For a face \(Q\), `faceWeight R a c Q` is the same construction
in the roots of the Levi component of \(Q\), with the chamber indexed
by \(S\) evaluating \(c_{Q\cup S}\). The positive roots representing
the face are part of the input.

`LeviWeightsStatement` assumes `IsRootSet R`, `IsLeviSpace R a`
and `IsFamilyGerm R a c` as in `RootCorrection`. It asserts existence
and uniqueness of the first limit and existence of the indicated face
limits. When \(a=z\) the value is \(c_\varnothing(0)\).

For a second such germ \(d\), the limit for the chamberwise product is

\[
 \sum_{L_1,L_2} d_M^G(L_1,L_2)
       c_M^{Q_1}(0)d_M^{Q_2}(0).
\]

The section `splittingSection` uses \(2\xi=\xi_1-\xi_2\) with
\(\xi_i\in\mathfrak a_{L_i}\cap z^\perp\) and a regular displacement
\(\xi\in a\cap z^\perp\). The coefficient measures addition of
\(a\cap\mathfrak a_{L_i}^\perp\) into \(a\cap z^\perp\) and vanishes
unless the two summands are complementary. Both factors on the left
use a common parameter before passage to the limit.
The indices \(c^{Q_1}\) and \(d^{Q_2}\) follow Arthur, *The invariant
trace formula. I. Local theory* (1988), Corollary 7.4, p. 358.
As explained in `GMFamiliesStatement`, the 2005 text prints \(c\)
twice in the first identity of Lemma 17.6 and repeats \(Q_1\) in (17.14).

For a Levi space \(b=\mathfrak a_N\subseteq a\), the limit for the
induced family on \(b\) is

\[
 \sum_L d_M^G(N,L)c_M^{Q_L}(0).
\]

Here `descentSection` uses the intersection of
\(\xi+(b\cap z^\perp)\) with \(\mathfrak a_L\cap z^\perp\) for a
generic offset \(\xi\in a\cap b^\perp\). The coefficient uses the
same measure convention for the pair \(N,L\). These statements
concern the chamber sums. To interpret the factors as characters one
must also identify the relevant trace germs and their face restrictions.
