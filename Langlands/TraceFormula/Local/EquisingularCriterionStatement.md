# The equisingularity criterion

`Langlands.TraceFormula.Local.EquisingularCriterionStatement` is the
equivalence II.1.2(1) of Mœglin–Waldspurger for the twisted Levi spaces of
`ParabolicHeights`.

## Setting

Take a nonarchimedean local field \(F\) of characteristic zero, connected
reductive groups \(G\) and \(M\) over \(F\) (`IsConnectedReductive`), twists
\(\theta\) of \(G\) and \(\tau\) of \(M\), and parabolic height data `D`
(`ParabolicHeights θ τ I V`) for the twisted Levi space \(\tilde M\) of
\(\tilde G\). Let \(\gamma\) be the image `D.point p` of a rational point
\(p\) of the Levi space.

- `J : D.Jordan p` is a Jordan decomposition \(p=us\) (module
  `EquisingularJ`). Its semisimple part \(\eta\) is the image of \(s\), and
  `J.ambient` is a semisimple model of the twisted centralizer of \(\eta\)
  in \(G\).
- `C : PointCentralizer θ (D.point p)` is a model of the full twisted
  centralizer of \(\gamma\) in \(G\).

`D.EquisingularAt C` says that the identity component \(G_\gamma\) of the
centralizer factors through the Levi embedding of \(M\), that is
\(G_\gamma\subseteq M\). `D.Equisingular J.ambient` (module `Equisingular`)
says the same for the identity component \(G_\eta\) of the centralizer of the
semisimple part.

## Statement

\[
 G_\gamma\subseteq M\iff G_\eta\subseteq M .
\]

Since the twisted centralizers in \(M\) are the intersections with \(M\) of
those in \(G\), these inclusions are the equalities \(M_\gamma=G_\gamma\) and
\(M_\eta=G_\eta\) of the source. A point that satisfies them is called
\(\tilde G\)-equisingular.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, chapter II, §1.2, assertion (1) and its proof, printed
p. 185 (`moeglin-waldspurger-2016-twisted-stabilization-1`). Their proof
writes \(\gamma=u\eta\) with \(u\) unipotent in \(M_\eta\), so that
\(G_\gamma=(G_\eta)_u\) and \(M_\gamma=(M_\eta)_u\).

- If \(G_\eta\subseteq M\), then \(G_\gamma\subseteq G_\eta\subseteq M\).
- Conversely, put \(H=G_\eta\) and \(L=M_\eta\), a Levi subgroup of \(H\).
  If \(L\neq H\), the unipotent radical \(U_Q\) of a parabolic subgroup
  \(Q\in\mathcal P(L)\) is nontrivial. The unipotent automorphism
  \(\mathrm{ad}\,u\) has nontrivial fixed points in it. These fixed points lie
  in \(H_u=G_\gamma\) and not in \(L\), so \(G_\gamma\not\subseteq M\).

The source works with connected reductive groups. The statement therefore
assumes `IsConnectedReductive` for both \(G\) and \(M\), and characteristic
zero, where the Jordan decomposition is that of the source.

This file states the equivalence and does not prove it.
