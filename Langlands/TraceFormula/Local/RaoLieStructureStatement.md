# A rational invariant form and nilpotent triples

Let \(G\) be an affine connected reductive group over a field \(F\) of
characteristic zero. Write \(\mathfrak g\) for its rational Lie algebra
`RationalLie.Space G`, realized on the dual-number kernel.
`RaoLieStructureStatement` asserts two facts.

* There is a nondegenerate symmetric bilinear form on \(\mathfrak g\)
  invariant under the Lie algebra and under conjugation by every element
  of \(G(F)\).
* Suppose the differential of every matrix representation of \(G\) sends
  \(X\in\mathfrak g\) to a nilpotent matrix. Then either \(X=0\) or there
  are \(H,Y\in\mathfrak g\) forming an \(\mathfrak{sl}_2\)-triple with
  \(X\), with \([X,Y]=H,\ [H,X]=2X,\ [H,Y]=-2Y\).

These are internal algebraic inputs for applying
`EquisingularJRaoStatement` to the unipotent factor of the element in
the equisingular integral of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186. The form is
obtained by extending the Killing form on the derived algebra with a
pairing on the center. The triple comes from
`Langlands.Algebra.jacobsonMorozov` on the derived algebra after excluding
a central component by reductivity. The representation hypothesis is
important since the adjoint differential alone vanishes on the center.
The statement leaves the realization of \(H\) by a cocharacter and the
exponential relation between \(X\) and the unipotent point as separate
questions.
