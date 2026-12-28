# Well-definedness of adelic abelianization

`adelicAbelianization` proves `AdelicAbelianizationStatement` for the stable
centralizer of a quasi-semisimple rational point. Fix a torus resolution
$R$. By `adelicEnlargement` there is a connected enlargement $P$ for this
resolution. We use $P$ to compare all computations of the class of an
adelic coset.

## Computing a class

In **any** connected enlargement, let $x$ be an invariant representative.
`wideCentralProductCoverTorus` and maximality of the stabilizer torus give
`nonempty_factors`. In the notation of `AdelicAbelianization` the resulting
factorization has the form
$$
x=\pi_G(X)t,\qquad x\sigma(x)^{-1}=\pi_I(k_\sigma)s_\sigma .
$$
For every such factorization, `exists_represents` gives solutions of the
two defect equations and a class represented by $(d,w,v_1(t))$. The
preimage description of the covering torus supplies the toral lifts.
`triple_mem_cycles` shows that **every** solution gives a cycle. These
arguments use `liftedConjugation`, the fact that the relevant toral
conjugations fix the covering tori, and compatibility with the map
between the covers.

## Independence of the representative and enlargement

`adelicComparison` identifies adelic cosets with the fixed geometric
cosets in $P$. Thus a coset has an invariant representative, and two
representatives differ by left multiplication by a point of the enlarged
stabilizer. `existsUnique_cosetClass` combines uniqueness for a single
representative with invariance under the covering group and torus factors
of this left multiplier. This gives a unique class in $P$.

To compare a computation in another enlargement $Q$, take its point $x$
and form `Q.comparisonCoset P x`. Its sections are points in $P$ aligned
with $x$, meaning that locally they have the same original group part
modulo the respective auxiliary central tori. This is a coset under the
closed auxiliary torus of $P$. By `GeomAdelicCoset.nonempty_of_isTorus`
it has a geometric adelic point $y$. Alignment makes $y$ a representative
of the same adelic coset. `Factors.transfer` keeps $X$ and $k$ and
adjusts the torus factors. The original defects still work and the triple
is unchanged, so `transfer_represents` gives the same class in $P$.
This proves `AdelicPair.cosetClass_of_hasAb`. Uniqueness in $P$ now gives
uniqueness for the full relation `HasAb`, and the computation in $P$
itself witnesses existence.

## Ambient group and right translation

`exists_continuousAmbientHom` realizes `HasAmbientAb` as the graph of a
continuous homomorphism. It uses `wideCoverTorus` for the decomposition
over the geometric adeles. On the product of the adelic covering group
and the adelic maximal torus the homomorphism factors through the continuous
torus map, since the covering group maps to the trivial class.
`adelicCoverTorusProductNhds` supplies the identity neighborhood in the
image of multiplication needed for the continuity argument.

`AdelicCoset.existsUnique_isTranslate` constructs the right translate
by $g$ by testing membership after right multiplication by $g^{-1}$ on
every base change. This also determines it uniquely. For an ambient triple
$(1,w',s)$ representing the class $a$ of $g$, `rightTranslate_triple`
identifies the translated triple with the product of the original one and
the image of $(1,w',s)$ in the homogeneous-space complex. Passing to
classes gives `TorusResolution.hasAb_translate`, taking $z$ to
$z\cdot R.\mathrm{fromAmbient}.\mathrm{onH0}(a)$.
