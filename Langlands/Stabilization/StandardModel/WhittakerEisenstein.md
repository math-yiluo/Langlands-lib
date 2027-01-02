# Whittaker normalization of the Eisenstein diagram in general position

In Arthur, *The Endoscopic Classification of Representations* (2013), §4.2, pp. 177–179, the proof of Lemma 4.2.3 first treats a variable inducing exponent $\lambda$ in general position. `WhittakerEisensteinStatement` is the argument for (4.2.9) at one such exponent, conditional on the representation theory and unfolding below. It allows any automorphism $\tau$ of $\mathrm{GL}_{r+1}(\mathbb A_F)$ satisfying `Preserves` for the chosen additive character. This means that $W_{f\circ\tau}(1)=W_f(1)$ for every left rationally invariant $f$, with the automorphic coefficient `whittaker`. For Arthur's pinned twist this follows from `WhittakerTwistStatement` when the character is trivial on $F$.

Write $V$ for the common compact picture of the two spaces of $K$-finite sections. In the application, $E$ and $D$ are Eisenstein series at $\lambda$ and $\lambda^\vee=(-\lambda_n,\dots,-\lambda_1)$ and $I$ is the induced twisting isomorphism. `Regular` specifies the following inputs.

* The Hecke tests $a\in H$ index linear operators on $V$ for induction and twisted dual induction. The latter have no proper nonzero common invariant subspace. The map $I$ intertwines them. Only the indexed operators are used, so no algebra structure on $H$ is required.
* Every $Ev$ is left rationally invariant. The constant term comparison on p. 178 supplies $Ev\circ\tau\in\operatorname{im}D$. Pullback of $E$ and the map $D$ intertwine the respective operators with the same transformations on functions.
* The induced functionals $\Omega,\Omega^\vee$ are linear, $\Omega\ne0$, and $\Omega^\vee I=\Omega$. Unfolding on p. 179 gives $W_{Ev}(1)=\Omega(v)$ and $W_{Dw}(1)=\Omega^\vee(w)$.

Here the Eisenstein theory, including the image inclusion, irreducibility and unfolding, is input from global automorphic theory. The normalization of the induced isomorphism is input from the classification theory of intertwining operators. Neither residues nor comparison of packets enter this statement. The conclusion identifies the two maps exactly, including the scalar,
$$
 (Ev)\circ\tau=D(Iv)\qquad(v\in V).
$$
