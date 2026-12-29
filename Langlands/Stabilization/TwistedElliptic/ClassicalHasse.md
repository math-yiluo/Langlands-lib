# Hasse kernels and orders for three families

Let \(F\) be a number field. `hasseRetractEmbedding` associates to
\(G\xrightarrow{i}H\xrightarrow{p}G\), with \(pi=1_G\), an embedding
of the Hasse kernel of \(G\) into that of \(H\). On cocycles, applying
the two maps in sequence recovers the original values. Thus the Hasse
principle passes to retracts, in particular to isomorphic groups.

The following kernels are trivial.

* `hasse_of_simplyConnected` treats simply connected semisimple groups.
* `hasse_of_adjoint` treats adjoint semisimple groups.
* `hasse_specialOrthogonal` treats the norm-one isometry group of a
  nondegenerate quadratic form of positive dimension. The version
  `hasse_of_specialOrthogonal` allows an isomorphism with that model.

The proofs apply [the finite Galois criterion](HasseLevel.md).
For the first two families the finite-cover inputs are the reductions
`numberFieldSimplyConnectedGaloisHasseKernel_of_absolute` and
`numberFieldAdjointGaloisHasseKernel_of_center` with the absolute
simply connected theorem and the absolute adjoint centre theorem used in
[the number-field Hasse principle](../../GroupScheme/Rational/NumberFieldHassePrincipleProof.md).
For the third family, affineness and local finite type of the scalar
norm-one model imply smoothness by `affineCartierSmooth`. The input on
each finite Galois cover is
[`numberFieldSpecialOrthogonalGaloisHasseKernel`](../../GroupScheme/Rational/NumberFieldSpecialOrthogonalHasse.md).

For connected reductive \(G\), [the cyclic order comparison](HasseOrder.md)
now gives `HasShaOrder` in the adjoint and special orthogonal cases
when the action on \(\pi_1(G)\) has cyclic image. The kernel results
themselves require no cyclicity.

For simply connected \(G\), `shaOrder_of_simplyConnected` needs no
action hypothesis. The derived cover projects isomorphically to \(G\)
by `isIso_derivedProjection`, so the preimage of the chosen torus maps
isomorphically to that torus. The general cocharacter quotient lemma
`SL2.ComparisonProof.subsingleton_atChoice` therefore gives
\(\pi_1(G)=0\). The action image is trivial, hence cyclic.
