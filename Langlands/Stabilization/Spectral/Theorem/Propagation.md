# Propagation to proper parabolic components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, pp. 1241–1242, applies the argument of X.3.4, pp. 1161–1163,
to remove a restriction at one finite place. On the kernel of elliptic
restriction the orbital expansion has only proper Levi terms. Their
continuous spectral parameters allow separation from discrete evaluations.

`ProperSlice` describes the local Fourier inputs on a subspace \(U\) of
one invariant test space, with all other tensor factors fixed. The test
\(g(y)\) represents the tensor with variable factor \(y\). The lifts for
\(y\in U\) have a common bound on compact types. Each irreducible adelic
character on these lifts is given by a finite linear combination of values
of a transform \(\varphi_y\) on a parameter space \(X\). A finite family
of orbital forms detects the local restriction, in the sense that their
common kernel on \(U\) consists of allowed tests. Each form has a Fourier
density against Haar measure on a connected locally compact parameter
group mapping to \(X\).

The multiplier conditions are those of `Ordinary.Spectral.vanishes_on_slice`.
A finite group acts on \(X\), and the translated coordinate characters and
their inverses belong to the multiplier algebra. On the parameter group each
translate is a scalar of modulus one times a nontrivial continuous unitary
character. The image of the transform is closed under invariant multipliers.
These conditions on functions and measures apply also to the twisted case
when its local Fourier presentation satisfies them.

`ProperCover` requires the desired classes at each new place to lie in the
sum of such subspaces for each choice of the other factors. In X.8.1 the
allowed tests are in the joint kernel of the exceptional orbital forms,
and the desired classes have zero elliptic component. `PropagationStatement`
passes from the first `Sharp.RestrictedAt` comparison to the second at a
large level and fixed infinitesimal character. The local Fourier expansions,
compact type bounds for the lifts and spanning by proper components are
hypotheses here. The statement uses the individual character expansions
without assuming a finite expansion for the entire trace difference.
