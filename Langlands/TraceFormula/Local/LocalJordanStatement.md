# Rational Jordan data for the local integral

`Langlands.TraceFormula.Local.LocalJordanStatement` supplies the decomposition
$\gamma=u\eta$ used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2, pp. 185–186. It applies to every rational point
$p$ of the twisted Levi in the coordinates of `ParabolicHeights` over a
characteristic-zero nonarchimedean local field $F$ in `Type`. The height
space and the finite index type can be in arbitrary universes.

In the left chart, $\eta$ has coordinate `J.s`. It is semisimple in the
Levi and its image is semisimple in the ambient twisted space. The data
contain models of the two semisimple centralizers, a compatible morphism
between their identity components, and a rational point of the Levi identity
component whose image $z$ satisfies $p=z\,\mathtt{J.s}$. For every algebraic
matrix representation of the Levi the image of $z$ differs from the identity
by a nilpotent matrix. The uniqueness assertion concerns `J.s` alone. It
also determines $z=p\,\mathtt{J.s}^{-1}$ in the Levi, without identifying
different models of the centralizers.

This is a consequence of rational twisted Jordan decomposition
(`GeometricKernel.semisimplePart`) and compatibility of semisimplicity with
the twisted Levi chart ([`LeviPerturbation.ambientSemisimple`](../../Endoscopy/SimultaneousTransfer/LeviAmbientSemisimple.md)). The extra
identity-component condition follows by placing the unipotent point in a
connected unipotent subgroup of the semisimple centralizer. No equisingularity
or regularity condition on $p$ enters this statement.
