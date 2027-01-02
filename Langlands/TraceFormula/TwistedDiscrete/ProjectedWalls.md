# The simultaneous selector for projected bases

`ProjectedWallSelectorStatement` states the finite hyperplane arrangement step of the twisted operator formula. Let $H=\mathfrak a_M$, let $\pi:H\to A=\mathfrak a_L$ be the Levi projection and use $S=\mathfrak a_G$ and $t=\theta_L$. Write $q:H\to V=A/(S+(t-1)A)$ for the composite projection and $m=\dim V$. The statement works for arbitrary linear $\pi,t$ and a subspace $S$ in finite dimensions. The identification with the quotient of fixed spaces uses the additional hypotheses of [`TwistedCoroots.fixedEquiv`](TwistedCoroots.md).

The finite family $v_a$ consists of ordinary positive coroots for the base parabolic $P$, one representative for each wall hyperplane. `Chambers v pos P` requires the ordinary parabolics to parametrize exactly the regular sign patterns on these normals without duplication. It requires $P$ to have all signs positive. The arrangement uses distinct lines **before** projection. Distinct labels with proportional images in $V$ remain distinct. `Tuples` uses `TwistedCoroots.orderedBases` on $\pi\circ v$. The covolume is the absolute determinant of the projected basis relative to a specified unit-volume basis. Positive rescaling of a normal rescales its corresponding determinant, a convention that matters together with the normalization of the directional derivative.

## General position

For a tuple $\beta$, a map $\sigma$ of the slots into themselves and ordinary displacements $\mu_i\in H^*$, `vertex` is the unique $y\in V^*$ satisfying
$$y(qv_{\beta_i})=\mu_{\sigma(i)}(v_{\beta_i}).$$
`GeneralPosition` excludes the zeros of all the linear forms $y(qv_a)-\mu_j(v_a)$ which do not vanish identically in $\mu$. This finite test implements the circuit convention of Finis and Lapid. Indeed, expanding $qv_a$ in the basis and retaining its nonzero coefficients gives a minimal relation with the extra normal, including the singleton case $qv_a=0$. A nonconstant assignment of slots to this relation gives a nonzero form because the partial sum for any used slot is already nonzero after projection. A constant assignment gives a nonzero form exactly when the relation has nonzero sum in $H$. Conversely, in a spanning projected arrangement, remove one member of any minimal relation and extend the rest to a basis. The resulting test gives its condition up to a nonzero scalar. Repetition of a normal in different copies is allowed. These arguments use real coefficients. In rational coroot coordinates one can clear denominators.

## Wall orientation

The statement asks for a generic $\mu$ and, for **every** such $\mu$, a unique `X` satisfying `Selects`. For the actual selection $\sigma$ is the identity. At the translated point $q^*y-\mu_i$ only the $\beta_i$ wall may vanish. The other signs determine the common open face, and the two chambers have positive and negative signs at $\beta_i$ in that order. Thus each pair comes from the same intersection for its tuple and the same $\mu$ serves all tuples. In degree zero there are no incidences to test and all choices have empty lists of pairs. No spanning assumption is needed for the selection implication itself. Nonemptiness of the tuple set follows separately from `TwistedCoroots.orderedBases_nonempty` under its spanning hypothesis.

This module states the selection assertion. The realization of the chamber signs by rational parabolics and the operator expansion are separate issues.

## Sources

* Müller and Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, Remark 7.1 and §8, pp. 11–13, for the projected bases, volume and translated faces.
* Finis, Lapid and Müller, [§2.3, pp. 179–180](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p05-p.pdf#page=7), `finis-lapid-muller-2011-spectral-absolute`, SHA-256 `86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`, for the two general-position tests and Theorem 2.
* Finis and Lapid, [§8, pp. 220–221, especially Remark 8.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p06-p.pdf#page=24), `finis-lapid-2011-combinatorial-setup`, SHA-256 `0c2f19ff6f9c471cadcfb9840d5561a3c53b217b9612fd766bbcc47c583f249f`, for the relative arrangement and minimal dependencies. The translation parameter there has the opposite sign.
