# Abelianization and character evaluation on adelic cosets

Labesse (2004), IV.1 and V.2, pp. 509 and 524, uses the map from
$H^0(\mathbb A_F,I\backslash G)$ to its abelianized companion before
evaluating an endoscopic character. Here $I$ is the stable centralizer of
a quasi-semisimple rational point. The following cochain description uses
the connected enlargement of IV.2, p. 513, and the differential of
`CoeffComplex`. It also works when $I$ is disconnected.

## Two defects in the covers

For a torus resolution `R`, choose `P : AdelicPair R`. Let $x$ represent
the pullback of the adelic coset in the connected model, as expressed by
`P.Presents`. Denote the maps from the simply connected covers into the
enlarged ambient group by $\pi_G,\pi_I$ and the lift between covers by
$\ell$. `Factors` writes
$$
x=\pi_G(X)t,\qquad x\sigma(x)^{-1}=\pi_I(k_\sigma)s_\sigma
$$
with $t$ in the enlarged maximal torus, $s_\sigma$ in its intersection
with the enlarged stabilizer and both cochains locally constant.
`Defects` asks for $d$ in $S_{\rm sc}$ and $w$ in $T_{\rm sc}$ satisfying
$$
k_\sigma\operatorname{Ad}(s_\sigma)(\sigma k_\tau)d_{\sigma,\tau}
  =k_{\sigma\tau},\qquad
X=\ell(k_\sigma)\operatorname{Ad}(s_\sigma)(\sigma X) w_\sigma.
$$
The conjugations use lifts fppf locally modulo the respective centralizers,
as in `LiftedConjugation`. Comparing the expressions for $X$ after two
Galois elements accounts for the sign $\partial w=f(d)$, where $f$ is
the map of covering tori. Projecting the second equation to the ambient
group gives $\pi_G(w_\sigma)=s_\sigma\sigma(t)t^{-1}$. Passage to the
quotient $V$ kills $s_\sigma$. Thus the triple used by `Represents` is
$(d,w,v_1(t))$ with $v_1$ the enlarged torus quotient. The coefficients
are geometric adeles throughout. `HasAb` requires such a computation,
including the total cocycle condition, with the specified class.

## Ambient map and characters

`HasAmbientAb` uses $g=\pi_G(X)t$ in the original group after scalar
extension, $X=\sigma(X)w_\sigma$ and the class of $(1,w,t)$ in the padded
ambient complex. `AdelicCoset.IsTranslate` describes right translation of
all local representatives by $g$.

`AdelicAbelianizationStatement` asserts existence of factorizations for
invariant representatives and existence of a class from each factorization,
with all solutions of the defect equations giving cocycles. It requires a
unique abelianized class for each adelic coset across all computations,
a continuous homomorphism with the ambient graph, and existence, uniqueness
and compatibility of the right translation with the ambient map.

For $\kappa\in\mathfrak K(I,G;F)$, `evaluate` projects an adelic class in the
three-term model to cohomology with adelic-class coefficients and applies
$\kappa$. `bracket` uses `ambientToClasses` instead. The module proves by
definition that restricting `evaluate` along `fromAmbient` gives `bracket`.
`Matches` tests equality of this restriction with $\omega$ on the graph
of ambient abelianization of $G(\mathbb A_F)$.
