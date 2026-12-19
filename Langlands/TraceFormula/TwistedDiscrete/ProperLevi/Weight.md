# Weights of the proper Levi terms

Sources:

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, X.5.1, printed p. 1205
  (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
- J.-P. Labesse and J.-L. Waldspurger, *La formule des traces tordue d'après le Friday
  Morning Seminar*, CRM Monograph Series 31, AMS, 2013 (arXiv:1204.2888;
  `labesse-waldspurger-2012-friday-morning-seminar`, SHA-256
  `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`),
  chapter *Formules explicites*, section *Développement spectral fin*, the
  proposition labelled `spectrediscret` in the arXiv source and the renormalization
  after it.

## The coefficient and the printed discrepancy

Labesse and Waldspurger write the discrete part as a sum over the semistandard Levi
subgroups $M\in\mathcal L(M_0)$ with weights $|W^M|/|W^G|$ and then, grouping
conjugate Levi subgroups, as
$$J_{\mathrm{disc}}=\sum_{M\in\mathcal L/W}\frac1{|W^G(M)|}
\sum_{\tilde s\in W^{\tilde G}(M)_{\mathrm{reg}}}
|\det(\tilde s-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}\,
\operatorname{tr}\bigl(M_{S|\tilde sS}(0)\,\rho_{S,\mathrm{disc}}(\tilde s,f,\omega)\bigr),$$
where $W^G(M)=\operatorname{Norm}_{G(F)}(M)/M(F)$. The normalized distribution is
$j(\tilde G)^{-1}J$ with $j(\tilde G)=|\det(\theta-1\mid\mathfrak a_G/\mathfrak a_{\tilde G})|$.

Mœglin and Waldspurger print the factor $w(M)$ on p. 1205 where the orbit count
gives $w(M)^{-1}=|W^G(M)|^{-1}$. The coefficient of a regular class used in the Library is
$$c(M,u)=w(M)^{-1}\,|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}.$$
The diagonal torus of $GL_2$ below has $c=1/4$, where the printed factor gives $1$.
The determinant on $\mathfrak a_M/\mathfrak a_G$ and the central factor
$j(\tilde G)$ are kept apart: `quotientDet_mul` splits the determinant on
$\mathfrak a_M/\mathfrak a_{\tilde G}$ into the two.

## Definitions

- `quotientDet W e he`: for a finite-dimensional real vector space $V$, a subspace
  $W$ and an endomorphism $e$ preserving it (`he : W ≤ W.comap e`), the determinant
  $\det(e\mid V/W)$ of the induced map `W.mapQ W e he`.

## Results

### Determinants on quotients

- `le_comap_of_sub_smul_mem`: if $e(v)-cv\in W$ for all $v$, then $e$ preserves $W$.
- `quotientDet_eq_pow`: under the same hypothesis,
  $\det(e\mid V/W)=c^{\dim V/W}$.
- `map_mkQ_le_comap`: the image $W/Z$ of $W$ in $V/Z$ is preserved by the map
  induced by $e$.
- `quotientDet_mul` (**multiplicativity**): for $Z\le W\le V$ preserved by $e$,
  $\det(e\mid V/Z)=\det(e\mid W/Z)\cdot\det(e\mid V/W)$. For
  $V=\mathfrak a_M\supseteq W=\mathfrak a_G\supseteq Z=\mathfrak a_{\tilde G}$ and
  $e=u-1$ the first factor is $\det(\theta-1\mid\mathfrak a_G/\mathfrak a_{\tilde G})$,
  since $u$ acts on $\mathfrak a_G$ as $\theta$.
- `quotientDet_ne_zero_iff`: $\det(e\mid V/Z)\neq0$ if and only if both factors are
  nonzero. With the previous item: $u$ has no nonzero fixed vector on
  $\mathfrak a_M/\mathfrak a_{\tilde G}$ (the regularity of Mœglin–Waldspurger) if and
  only if $\det(u-1\mid\mathfrak a_M/\mathfrak a_G)\neq0$ and $j(\tilde G)\neq0$.
- `quotientDet_ne_zero_iff_ker`: $\det(e\mid V/W)\neq0$ if and only if the induced map
  on $V/W$ is injective.

### Orbit counting

- `sum_semistandard_weight`: let a finite group $W$ act on a finite set $L$, let
  $W^M\le\operatorname{Stab}_W(M)$ be subgroups whose orders are constant on orbits,
  and let $J:L\to\mathbb C$ be constant on orbits. Then
  $$\sum_{M\in L}\frac{|W^M|}{|W|}J(M)=\sum_{\text{orbits}}
  \frac{J(M)}{[\operatorname{Stab}_W(M):W^M]},$$
  with $M$ the chosen representative `o.out` of each orbit. For $L=\mathcal L(M_0)$,
  $W=W^G$ and $W^M$ the Weyl group of $M$, the quotient
  $\operatorname{Stab}_W(M)/W^M$ is $W^G(M)$, and the identity turns the
  semistandard weights into $1/|W^G(M)|$.

  Proof: the orbit of $M$ has $|W|/|\operatorname{Stab}_W(M)|$ elements, all with
  the same summand, so it contributes
  $|W^M|/|\operatorname{Stab}_W(M)|\cdot J(M)$; Lagrange's theorem gives
  $|\operatorname{Stab}_W(M)|=[\operatorname{Stab}_W(M):W^M]\,|W^M|$.

### The diagonal torus of $GL_2$

Here $\mathfrak a_T=\mathbb R^2$ (`Fin 2 → ℝ`), $\mathfrak a_G$ is the diagonal line
`diagonalLine` $=\mathbb R(1,1)$, the reflection $s$ of $W^G(T)=S_2$ is
`swapCoordinates`, and the twist $\theta(g)={}^tg^{-1}$ acts on $\mathfrak a_T$ by
$-1$ (`twistTranspose`).

- `mem_diagonalLine`, `finrank_quotient_diagonalLine`: $\dim\mathfrak a_T/\mathfrak a_G=1$.
- `swap_sub_one_sub_smul_mem`, `quotientDet_swap_sub_one`:
  $\det(s-1\mid\mathfrak a_T/\mathfrak a_G)=-2$, so $s$ is regular.
- `quotientDet_one_sub_one`: $\det(1-1\mid\mathfrak a_T/\mathfrak a_G)=0$, so the
  identity is not regular.
- `weylOrder_diagonal`: $[S_2:1]=2$, the order $w(T)=|W^G(T)|$, with $W^T=1$ and
  stabilizer all of $S_2$.
- `coefficient_diagonal`: $w(T)^{-1}|\det(s-1\mid\mathfrak a_T/\mathfrak a_G)|^{-1}=1/4$.
  The printed $w(T)$ in place of $w(T)^{-1}$ would give $2\cdot\frac12=1$. The
  value $1/4$ agrees with the classical computation: in the semistandard sum the
  torus has weight $|W^T|/|W^G|=1/2$, the regular element $s$ contributes
  $|\det(s-1)|^{-1}=1/2$, and the torus is its own conjugacy class.
- `quotientDet_twist_sub_one`: for twisted $GL_2$, $u=\theta$ has
  $\det(\theta-1\mid\mathfrak a_T/\mathfrak a_G)=-2$ and is regular.
- `quotientDet_swap_twist_sub_one`: $u=s\theta$ has determinant $0$ and is not regular
  ($s\theta$ fixes $(1,-1)$).
- `centralFactor_twist`: $\theta=-1$ on $\mathfrak a_G$, so
  $\mathfrak a_{\tilde G}=0$ and $j(\tilde G)=|\det(\theta-1\mid\mathfrak a_G)|=2$.
