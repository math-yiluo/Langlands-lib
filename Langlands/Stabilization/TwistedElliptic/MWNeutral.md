# Neutral centralizers under geometric transport

This module supplies the centralizer transport used by `MW.Frame.Geometry` in the proof of Mœglin–Waldspurger, vol. 2, VII.1.1. The argument extends the rational point method of `Descent.GaloisInvariantClosedSubgroup.rationalConjugate_mem_identityComponent_range` to two different subgroups and an additional geometric automorphism.

For `neutral_map`, take the Galois translate of the source identity component inclusion and postcompose it by the group isomorphism. The translated source is reduced and connected. If its rational points land in the target closed subgroup, density over the algebraically closed field gives a factorization through that subgroup. The lemma `connected_map` uses connectedness to factor through its identity component. The Galois comparison for points recovers the desired statement on geometric coefficients.

The full centralizer equation is $q\theta(x)=xq$. It holds in particular on the identity component, which proves `fixed`. Coefficient conjugation commutes with the twist. Applying `neutral_map` in both directions gives `galois`. If $nq\theta(n)^{-1}=zr$ with $z$ central, the full equation for $x$ at $q$ is equivalent to the equation for $nxn^{-1}$ at $r$. Applying the same argument with trivial Galois action in both directions proves `conjugation`.
