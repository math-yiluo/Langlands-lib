# Real analytic normalization for common Levi parabolics

Consider a connected reductive group over a nonarchimedean local field,
two cocharacter parabolics with a common Levi, and a compact open subgroup
that gives an Iwasawa decomposition for each. Fix a smooth complex
representation of the Levi with `LeviNormalization`, including irreducibility
and square integrability modulo the prescribed split center, and an
invariant positive form. Write $J,J'$ for the `ContinuedPair` operators
in the two directions, transported to the normed compact pictures.

`CommonUnitaryStatement` gives a single product $Q$ of unitary basis pole
factors and regular functions $m,d$ on the unramified torus. For either
order of composition the rational function $Q^2m/d$ is the inverse of
the extracted rational scalar. This holds for every test vector $v$ and
linear form $\ell$ on the corresponding compact picture with $\ell(v)=1$.
The equality is in the rational function field.

On the unitary torus the conclusion is `TorusNormalization`.

* Both $m$ and $d$ are nowhere zero, and $Q^2m/d$ is nonnegative real.
  The common regular parameters where $Q\ne0$ are dense.
* Each of $QJ,QJ'$ has an extension to the entire unitary torus with
  polynomial operator numerator and a regular denominator free of unitary
  zeros. Each extension agrees with the corresponding product wherever
  that original operator is regular.
* Write $A,B$ for these extensions and $s=m/d$. With
  $u=(s\overline{s})^{1/4}$ given by the principal power, $uA$ and
  $(s/u)B$ are inverse complex linear isometries continuous on each fixed
  vector. The two families on each fixed vector and the phase $s/u^2$ are
  real analytic after pullback from a real normed space at any point where
  every character evaluation is real analytic.

This is an extension of the compact normalization in `StandardUnitary`
to pairs whose radicals may intersect. The common scalar and common
clearing results supply the input for the normalization of the two
cleared operators. The choice of $Q$ is existential.
