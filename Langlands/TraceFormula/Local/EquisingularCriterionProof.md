# Connected centralizers and the semisimple part

`Langlands.TraceFormula.Local.equisingularCriterion` proves
`EquisingularCriterionStatement`, the equivalence in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2(1), printed p. 185
(`moeglin-waldspurger-2016-twisted-stabilization-1`).
For the twisted Jordan decomposition \(\gamma=u\eta\), the connected
centralizer of \(\gamma\) lies in the Levi \(M\) if and only if the connected
centralizer of \(\eta\) lies in \(M\). We work over the given nonarchimedean
local field \(F\) of characteristic zero with the supplied rational Jordan
decomposition `J` and centralizer models.

For \(t=\gamma,\eta\), let \(G_t\) and \(M_t\) denote the algebraic identity
components of the twisted centralizers in \(G\) and \(M\). The full centralizer
in \(M\) is the intersection of the full centralizer in \(G\) with \(M\).
Thus if \(G_t\) factors through \(M\), it lands in the Levi centralizer and,
by connectedness, in \(M_t\). The reverse inclusion \(M_t\subseteq G_t\)
always holds. This explains why the two equalities in the source are
expressed by the factorizations `D.EquisingularAt C` and
`D.Equisingular J.ambient`.

## From group schemes to fixed vectors

Write \(i:M\to G\) for the Levi embedding of the base parabolic. For each
of the two centralizer models, `fixedTangent` identifies the image of the Lie
algebra of its identity component with the fixed vectors of the differential
of the twisted conjugation automorphism. Factoring the inclusion through
\(i\) implies containment of this tangent image in \(d i(\mathfrak m)\).
Conversely, pull back the closed subgroup \(M\) to the connected centralizer.
The pullback is smooth by Cartier's theorem in characteristic zero. Tangent
containment makes its tangent space the entire tangent space of the
connected centralizer. The smooth closed subgroup with this property equals
the whole connected group, giving a factorization through \(i\). This is the
argument in `range_le` and `contains_iff`.

## A grading preserved by both actions

Let \(A\) be the differential at the identity of conjugation by \(\eta\),
and \(U=\operatorname{Ad}(i(u))\), writing \(u\) also for the image of `J.u`
in \(M(F)\). Since `J.levi` represents the fixed subgroup in \(M\), the
image of `J.u` is fixed by twisted conjugation by the semisimple part.
The compatibility of the Levi chart with twisted conjugation then gives
\(AU=UA\), and the differential for \(\gamma\) is \(UA\).
In `nilpotent_adjoint` we restrict the finite-dimensional
adjoint matrix representation of \(G\) to \(M\). The unipotence hypothesis
on \(u\) applied to this representation gives nilpotence of \(N=U-1\) by
transport through the Lie algebra coordinate isomorphism.

`LeviCoordinates.exists_invariantCocharacter` supplies a central
cocharacter of \(M\) fixed by the Levi twist and defining the given
parabolic. Its composite \(\chi\) with \(i\) has centralizer \(M\) by
`LeviCoordinates.leviRepresents`. Thus \(d i(\mathfrak m)\) is the weight
zero space. In characteristic zero this is the kernel of
\(W=\operatorname{ad}(d\chi(1))\) by `Lie.mem_weightSpace_powerHom_iff`.
The weight spaces span \(\mathfrak g\) and each is an eigenspace for \(W\).
The image of \(W\) therefore lies in the sum of the nonzero eigenspaces,
which meets its kernel trivially. In particular \(W^2 x=0\) implies
\(Wx=0\). The two conjugations fix \(\chi\), so their differentials
commute with \(W\) by functoriality of the Lie bracket.

## Comparing the two fixed spaces

The criterion now reads
\[
 \ker(1-UA)\subseteq\ker W \quad\Longleftrightarrow\quad
 \ker(1-A)\subseteq\ker W.
\]
The lemma `compare_fixed` uses induction on an exponent \(n\) for which
\(N^n x=0\).
When \(n=0\) the vector is zero. For the induction steps, \(Nx\) is killed
by \(N^{n-1}\) and inherits either fixed point condition from \(x\).

* Assume every \(UA\)-fixed vector belongs to \(\ker W\). For \(Ax=x\),
  induction gives \(WNx=0\), so \(Wx\) is fixed by both \(U\) and \(A\).
  Hence \(W^2x=0\) and therefore \(Wx=0\).
* If \(UAx=x\), induction shows that \(A(Nx)=Nx\). But
  \(A(Nx)=x-Ax\), so \((1-A)^2x=0\). Semisimplicity of \(\eta\) and
  finite geometric outer order of the twist give \((1-A)x=0\) by
  `TwistedSemisimple.ker_displacement`. Thus if \(W\) kills every
  \(A\)-fixed vector, it kills \(x\) as well.

Finally, `compare_centralizers` transfers the equivalence back to the
identity components by `contains_iff`. The theorem `equisingularCriterion`
applies this to the base parabolic using `J.jordan`, `J.unipotent` and
the fixed point condition from `J.levi`.
