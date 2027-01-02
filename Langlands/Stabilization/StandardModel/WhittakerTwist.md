# The pinned twist preserves the global Whittaker functional on the general linear group

Arthur, *The Endoscopic Classification of Representations* (2013), §4.2, p. 179, changes variables in the automorphic Whittaker integral in the proof of Lemma 4.2.3. `WhittakerTwistStatement` gives the change of variables for a left rationally invariant function, with a variable right argument. Evaluation at the identity gives the step used for the Eisenstein series in (4.2.9).

Let $F$ be a number field, $N=r+1$, and let $\psi$ be a complex additive character of $\mathbb A_F$ trivial on $F$. Write $U$ for the upper unitriangular subgroup of $\mathrm{GL}_N$ and $\chi(u)=\psi(\sum_{i=1}^{N-1}u_{i,i+1})$. Let $w$ be the order-reversing permutation matrix and $d$ the diagonal with last entry $1$ and successive ratios $-1$. In `WhittakerTwist` the map `theta` is
$$
\theta(g)=d w\,{}^t g^{-1} w^{-1}d^{-1}.
$$
The continuous automorphism `onN` of $U(\mathbb A_F)$ agrees with this map under inclusion and preserves $\chi$. For every function $f$ on $\mathrm{GL}_N(\mathbb A_F)$ invariant on the left by $\mathrm{GL}_N(F)$ and every $g$,
$$
 W_{f\circ\theta}(g)=W_f(\theta(g)).
$$
Here $W$ is the Library's `whittaker` coefficient on $U(F)\backslash U(\mathbb A_F)$. The equality uses the total integral convention and makes no assertion of integrability or nonvanishing. Even a trivial $\psi$ is allowed for this identity.
