# Duality of Lagrangian quotients

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.4, p. 79 between Fact A.4.2 and Definition A.4.3, use the map \(g_{M,L}:\bar L\to\bar M^*\) with the sign \(g_{M,L}(x)(y)=\eta(x,y)\). They use this identification again for the measure ratio in (A.8.1) on p. 91.

Let \(L,M\) be subspaces equal to their respective orthogonals. `Witt.lagQuot L M` presents \(\bar L=L/(L\cap M)\) by taking the preimage of \(M\) under the inclusion of \(L\). `Witt.lagPair` descends the restriction of \(\eta\) to the two quotients by isotropy of each subspace. If the form is alternating, either kernel is zero by self-orthogonality of the opposite subspace. In finite dimension this gives a perfect pairing, hence the linear equivalence `Witt.lagDual`. These algebraic results work over any field.

Now take a finite field, a nontrivial additive character and finite discrete spaces. A perfect bilinear pairing \(B\) gives a perfect bicharacter \(\psi\circ B\). Indeed, any nonzero functional takes every value by scaling, so triviality of the induced character forces the functional to be zero. The whole finite group serves as the compact set in the annihilator conditions of `IsPerfectBicharacter`.

`lagPair_dual_mass` applies `finite_dual_mass` to the pairing \((y,x)\mapsto\psi(\eta(x,y))\) on \(\bar M\times\bar L\). The quotients have equal size by the cardinalities of the two Lagrangians and their common intersection. A Haar measure \(\mu\) on \(\bar M\) of point mass \(d\) therefore induces dual mass \(1/(|\bar M|d)\) on \(\bar L\).

In characteristic different from two, `measuredFourier_dual` uses this dual measure and an arbitrary Haar measure \(\nu\) on \(\bar L\) in the square root in (A.8.1). Assuming the two flag decompositions of point masses, it identifies the resulting integral against \(\mu\) with `measuredFourier`. This follows from `measuredFourier_integral` and the description of finite invariant measures by their point masses.
