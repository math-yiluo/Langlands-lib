# A compact parameter set for translation equations

Fix a connected reductive group over a number field, a maximal split torus
and a generic cocharacter. Use a choice `g` of `LocalFinitenessGroupDatum`
for these data. Its elements $a_\alpha$ and $z_i$ below denote the images
in the adelic group of the maximal-parabolic steps and central steps.
Fix a closed matrix embedding of positive size, the smooth dimension,
the differential commutator identity and a compact open finite adelic
level $L$.

`BoundedTranslationSystem` requires representatives $f_j$ of the given
family $e_j$ in a common uniform-growth space at level $L$ and exponent
$R$. The representative identity is almost everywhere on the norm-one
quotient after canonical pullback. The equations on the full group are

* $\sum_{l<k}w_{jl}\,\delta(h_l) f_j=f_j$, where $\delta$ is right
  convolution, for one fixed list of adelic test functions $h_l$,
* $\prod_{l<b}(T_{a_\alpha}-u_{j\alpha l}) C_{U_\alpha} f_j=0$ for
  each simple root $\alpha$, where $T_a f(x)=f(ax)$ and the constant
  term uses the unipotent radical in `g`,
* $f_j(z_i x)=f_j(x)$ for each central step and all $x$.

The two lengths $k,b$ are fixed and a common real number $B$ bounds the
absolute values of all $w_{jl}$ and $u_{j\alpha l}$. Roots may repeat.

## Passage to a family of finite type

`BoundedTranslationSystem.finiteType` applies the Library theorem
`uniformGrowthLocalFiniteness` to one system with parameters the entries
of $w$ and $u$, listed in a finite coordinate space. The eigenvalue in
the convolution equation is identically one. The monic translation
polynomials have degree $b$ with holomorphic coefficients by the finite
product rule `differentiable_coeff_finset_prod`. The central polynomial
$X-1$ has nonzero constant term. Thus the system is admissible on the
whole coordinate space, including points where roots coincide.

All parameters lie in the image of the closed ball of radius $\max(0,B)$
in the sup norm, mapped into the open set consisting of the whole space.
This image is compact. Around each point local finiteness gives a growth
threshold $R_0$. The inclusion into the growth space of exponent
$\max(R,R_0)$ preserves the underlying functions and all three equations,
so the solution sets supply `HasFiniteTypeRepresentatives`.

## Finiteness criterion

Assume in addition the hypotheses on truncation in
`finite_of_finiteTypeRepresentatives`, including relative reflection data,
bijective minimal restriction, a maximal compact giving all standard Iwasawa
decompositions and compatible with the positive torus of every Siegel
algebraic setup, a norm-one atlas and a strictly positive direction.
For an orthonormal family with `VaryingConstantTerms` along that direction,
`finite_of_boundedTranslationSystem` now gives finiteness of the index type.
The bounds on polynomial orbits in `VaryingConstantTerms` are a separate
hypothesis from the equations above.
