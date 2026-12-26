# Local weighted orbital integrals at equisingular points

The module `Langlands.TraceFormula.Local.EquisingularJ` extends the weighted
orbital integral `Langlands.TraceFormula.Local.ParabolicHeights.semisimpleJ`
from semisimple equisingular points to arbitrary equisingular points
\(\gamma=u\eta\) of a twisted Levi space over a nonarchimedean local field.
This is the first case of the definition in Mœglin–Waldspurger II.1.2.

## Centralizers and unipotence

`PointCentralizer θ p` is a smooth affine group scheme \(Z\) with a morphism
\(i:Z\to G\) that represents the subgroup of points fixed by the twisted
adjoint action `adjointAt θ p`. This is the full twisted centralizer
\(Z_G(\gamma)\) of the twisted point \(\gamma=p\theta\). Unlike
`SemisimpleModel`, it carries no semisimplicity hypothesis on \(p\).
`PointCentralizer.ofSemisimple` forgets the semisimplicity of a
`SemisimpleModel`.

`IsUnipotentRational u` says that \(\rho(u)-1\) is nilpotent for every finite
dimensional algebraic matrix representation \(\rho\) of \(G\). It is the
condition `Langlands.TraceFormula.GeometricKernel.IsUnipotentSection`, stated
for a field in an arbitrary universe. `isUnipotentRational_one` proves it for
the identity.

## Jordan decompositions

`ParabolicHeights.Jordan D p` records a Jordan decomposition \(p=us\) of a
rational point \(p\in M(F)\) in the left chart of the twisted Levi, so that
the twisted point \(p\tau\) equals \(u\eta\) with semisimple part
\(\eta=s\tau\). Its fields are:

- the semisimple part \(s\), with a `SemisimpleModel τ s` of its full twisted
  centralizer in \(M\) and a `SemisimpleModel θ (D.point s)` of the full
  twisted centralizer of its image \(\gamma_{ss}\) in the ambient space;
- a morphism `j` from the neutral Levi centralizer \(M_\eta\) to the neutral
  ambient centralizer \(G_\eta\), compatible with the inclusions in \(G\);
- a rational point \(u\) of \(M_\eta\) whose image in \(M(F)\) is unipotent,
  and the equation \(p=us\).

The decomposition is data: the module neither constructs it nor proves its
uniqueness. `Jordan.ofSemisimple` is the decomposition of a semisimple point
with \(u=1\).

## Equisingularity

For a model \(C\) of the full twisted centralizer of the ambient point
\(\gamma=j(p)\), `EquisingularAt C` asks that the neutral component
\(C^\circ\to G\) factor through the Levi \(M\to G\) of the distinguished
parabolic. This is the inclusion \(G_\gamma\subset M\), equivalently
\(M_\gamma=G_\gamma\), at the scheme level. For a semisimple model it is the
predicate `ParabolicHeights.Equisingular`. Mœglin–Waldspurger II.1.2(1)
show that \(M_\gamma=G_\gamma\) is equivalent to \(M_\eta=G_\eta\) for the
semisimple part \(\eta\); this module does not state that equivalence.

## The integral

`height_levi_mul` proves that left translation by \(i(m)\), \(m\in M(F)\),
adds \(\operatorname{project}(H_M(m))\) to every projected height. The
function `centralizerWeight` is the hull volume
\[
 v(g)=\operatorname{vol}_V\operatorname{conv}\{-H_P(g)\mid P\in I\}
\]
of `Endoscopy.Weighted.arthurWeight`, descended to the left quotient by
\(H=C^\circ(F)\). The descent writes each \(h\in H\) as \(i(m_h)\) through the
factorization of `EquisingularAt` and applies `height_levi_mul` and
`arthurWeight_add_const`. `centralizerDensity` multiplies it by the
character-weighted restriction `weightedOrbit`, which is zero when
\(\omega\) is nontrivial on \(H\).

`equisingularJ` takes a Jordan decomposition `J`, a centralizer model \(C\)
with `EquisingularAt C`, an `OrbitMeasure` for \(H\) and the supplied Haar
measure \(dg\), a character \(\omega\) and a `SchwartzBruhat` test \(f\). It
is
\[
 D^{\widetilde G}(\gamma)^{1/2}
 \int_{G_\gamma(F)\backslash G(F)} \omega(g)\,
 f(g^{-1}\gamma\theta(g))\,v(g)\,d\dot g ,
\qquad
 D^{\widetilde G}(\gamma)=D^{\widetilde G}(\gamma_{ss}),
\]
where the discriminant is `sqrtDiscriminant θ (D.point J.s)` at the semisimple
part. Only the semisimple part \(s\) of `J` enters the value.

`semisimpleJ_eq_equisingularJ` proves that for a semisimple point, a
semisimple model \(S\) with `Equisingular` and any Jordan decomposition whose
semisimple part is \(p\), `semisimpleJ` equals `equisingularJ` with the model
`PointCentralizer.ofSemisimple S`. The proof unfolds the definitions.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, chapter II, §1.2, printed pp. 185–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`), define the
equisingular elements by II.1.2(1) and give the integral
\[
 J^{\widetilde G}_{\widetilde M}(\gamma,\omega,f)=D^{\widetilde G}(\gamma)^{1/2}
 \int_{M_\gamma(F)\backslash G(F)}\omega(g)f(g^{-1}\gamma g)
 v^{\widetilde G}_{\widetilde M}(g)\,dg ,
\]
set to zero when \(\omega\) is nontrivial on \(M_\gamma(F)\). Chapter I,
§2.4, printed p. 34, defines
\(D^{\widetilde G}(\gamma)=|\det(1-\operatorname{ad}\gamma_{ss})
|_{\mathfrak g/\mathfrak g_{\gamma_{ss}}}|_F\) through the semisimple part,
which `sqrtDiscriminant` evaluates at \(\gamma_{ss}\).

As for `semisimpleJ`, the weight is a projected hull. It is Arthur's
weight \(v^{\widetilde G}_{\widetilde M}(g)\) only when the family is the
whole set of parabolic spaces of the Levi with the natural projection and
the Euclidean volume; `Endoscopy.Weighted.weightHull` compares the hull with
the exponential family at zero for a positive orthogonal set. The Bochner
integral is total in Lean; convergence, linearity and the dependence on
measures are separate statements.
