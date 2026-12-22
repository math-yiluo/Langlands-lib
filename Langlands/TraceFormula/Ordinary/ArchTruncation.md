# Compact approximation in the archimedean Schwartz topology

Consider the local models of `Archimedean` for a continuous open
surjection \(\pi:G\to Q\) of real reductive groups with central kernel
\(Z\), with Iwasawa coordinates on \(Q\) and a circle-valued character
\(\zeta\) of \(Z\). `Arch.exists_truncation` constructs a sequence of
complex-linear maps \(T_n\) from the Schwartz tests to the smooth tests
compactly supported modulo \(Z\). For every Schwartz test \(f\), the
images of \(T_n f\) under `archCompactInclusion` tend to \(f\) in the
Schwartz topology. In particular `Arch.denseRange_archCompactInclusion`
proves density without a compact-type restriction.

The compact approximation argument extends the ambient bump method of
`RealReductive.SchwartzCompactApproximation` to Arthur's central-character
spaces (*A stable trace formula I*, §1, pp. 13–14). For the analogous
compact approximation assertion see Knapp, *Representation Theory of
Semisimple Groups*, p. 450, Proposition 12.16(a).

Choose the errors \(e_n\) of `Arch.Cutoff.exists_error` and use
`Arch.truncate` to set \(T_n f=(1-e_n)f\). The cutoff is invariant under
the kernel, which preserves the central law, and has compact support
modulo that kernel. The error \(e_n f\) vanishes wherever
\(\sigma(\pi g)\leq n\). Outside this region the weights satisfy
\[
 \Xi(\pi g)^{-1}(1+\sigma(\pi g))^s
 \leq (1+n)^{-1}\Xi(\pi g)^{-1}(1+\sigma(\pi g))^{s+1}.
\]
Thus the seminorm with no derivatives is bounded by the supremum bound
on \(e_n\) times the seminorm of \(f\) at exponent \(s+1\), divided by
\(1+n\).

`Arch.left_pointwise` and `Arch.right_pointwise` prove the product rules
along the two exponential curves. Inducting from the last letter of each
word, first for left derivatives alone and then for the mixed case, gives
the same decay rate with a constant depending on the words, exponent
and test. A derivative falling on the error leaves it in the same family
with the same scales. A derivative falling on the test uses the bound
for an extended word. `Arch.Cutoff.tendsto_error` therefore gives
convergence in every defining seminorm, and `archSchwartz_withSeminorms`
converts this to convergence of the truncations.
