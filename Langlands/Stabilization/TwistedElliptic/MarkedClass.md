# The cohomology class of a geometric marking

The equivalence of marked matrix data in Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §§2.1, 7.1–7.2, involves both a
twisted element and an extension of the Weil group. This module derives a
single obstruction class from those two comparisons. The application is
to the comparison with character transport in Labesse, *Stable twisted
trace formula: elliptic terms*, Definition IV.3.1 and Lemma IV.3.2.

## The quotient

Given a homomorphism $p$ from $W$ to the absolute Galois group and a
morphism $f:R\to S$, `TorusDual.cycles` is the subgroup of pairs
$(a,b)$ in $(W\to\widehat S)\times\widehat R$ satisfying

$$
a(vw)=a(v)\,{}^v a(w),\qquad \widehat f(a(w))=b^{-1}\,{}^w b
$$

with each cocharacter coordinate of $a$ continuous. Here the dual points
are complex characters of the cocharacter lattice and the action factors
through $p$. Multiplication and inversion preserve these equations by
commutativity. `boundaries` pulls the image of the homomorphism
$t\mapsto(w\mapsto t^{-1}\,{}^w t,\widehat f(t))$ back to this subgroup.
This definition makes sense without a continuity hypothesis on $p$.
For a number field, continuous $p$ and $S$ a torus, `boundary_mem` proves
that every such boundary is continuous by local constancy of the lattice
action. `H1` is the quotient by these boundaries and `classOf_eq_one`
identifies the kernel of its quotient map.

## Independence of the choices

Use the target torus resolution, with $r:T_{\mathrm{sc}}\to T$,
$v:T\to V$ and $i:V\to T$ satisfying $iv=1-\theta$. For
$f=vr$, `MatrixPairing.obstruction` takes the class of
$(\widehat i(u),\widehat r(d)^{-1})$ from `MarkedCompatibility`.
`MarkedContinuity` gives its continuity when $W$ is a Baire topological
group. This construction uses the target ambient marking, an alignment in
the ambient dual group and representatives of the two differences.

At a fixed geometric marking, `aligns_iff_full` writes the second
alignment as the first multiplied on the left by the full target torus
point $z$. With the same Weil lifts, the two differences become

$$
d'=z d\,\widehat\theta(z)^{-1},\qquad
u'(w)=z u(w)({}^w z)^{-1}.
$$

Injectivity of the torus embedding determines $d'$. For any further
choice of Weil lifts, `restrict_unique` gives the same $\widehat i(u')$.
Since $\widehat v\widehat i(z)=z\,\widehat\theta(z)^{-1}$,
`relativePair_change` identifies the new pair with the old pair multiplied
by the boundary of $\widehat i(z)^{-1}$. This proves `obstruction_eq`.

For `markedClass`, both ambient markings are required, their models
agree on the full target torus, and the two projections to the Galois
group coincide. A geometric transport supplies a lift, hence an alignment
and representatives. `markedClass_eq` evaluates the resulting common
class with any such choices. `sectionMatch_iff_markedClass` applies the
total boundary criterion to identify section matching with triviality of
this class. Assuming functoriality of the transports,
`characterComparison_iff_markedClass` reduces character comparison to
detecting this triviality by equality of the transported adelic characters.
The arithmetic detection assertion itself is outside this result.
