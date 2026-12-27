# Central unitary translation of Frobenius classes

The parameter $c_\lambda$ in Arthur, *A stable trace formula I. General
expansions*, §3, p. 42, involves unramified twists of the outside family.
This module derives the action of a given collection of unitary central
elements on the matrix classes in `HeckeClass`.

Let $z$ lie in `twistFixed` at one place and satisfy $z^*=z^{-1}$ in
the matrix realization. To see that $z$ is semisimple, pass to the
Euclidean space with its standard Hermitian product. The operator has
its adjoint as left inverse. Its restriction to any invariant subspace
is injective and hence surjective, so the orthogonal complement is also
invariant by the adjoint identity. This gives `semisimple_unitary`.

For a semisimple lift $x$ over Frobenius, `twistLift` uses $xz$. The
fixed centre commutes with $x$, so the product remains semisimple. It
also commutes with every conjugating element in the dual group, hence
`twistClass` is well defined. If $x$ is dual-conjugate to its inverse
conjugate transpose, the same conjugating element works for $xz$.
Applying this argument place by place proves `unitary_twistFamily`.
Restriction just forgets places and commutes with the construction.
The central elements are inputs. Their realization by a global character
is a separate matter.
