# Transferring the defects of related special cosets

`SpecialFactorTransferStatement` is an internal sufficient condition for compatibility of the class map on special cosets. It uses the transfer formulas of `ToralFactorTransfer` with special factorizations on both sides. It is modeled on the coefficient comparison in `RationalFactorTransferStatement`.

Fix an identification $y$ of the points of two special data, an alignment for $g\mapsto y^{-1}gy$, a correction and a cochain transport $\varphi$ induced by them. Assume descent for both special spaces. For every pair of cosets related by $y$, the statement asks for representatives of those cosets, factorizations, and solutions $(d,w)$ and $(d',w')$ of their respective stable and ambient defect equations.

Write $t$ for the class of the source ambient toral factor and $s_\sigma$ for the class of the stable toral factor mapped into the enlarged source torus. The map $r$ here is the source covering torus map followed by inclusion in the enlarged torus, and $v$ is the quotient map of that enlargement. The statement requires an extension $K$ of the first correction to classes of the enlarged torus. For the source and target triples $x,x'$ the predicate `K.Matches` requires

$$
 x_C=v(t),\qquad s_\sigma\,\sigma(t)=r(x_B(\sigma))\,t,
$$
$$
 x'_A(\sigma,\tau)=\varphi.a(x_A(\sigma,\tau))\,K.Z_\sigma(s_\tau),
$$
$$
 x'_B(\sigma)=\varphi.b(x_B(\sigma))\,f'(K.Z_\sigma(t))\,\varphi.V_\sigma(v(t)),
 \qquad x'_C=\varphi.c(v(t)),
$$

where $f'$ is the target differential from degree $-2$ to degree $-1$. These are identities with adelic-class coefficients. The condition allows the representatives, defect solutions and extension to be chosen together.

`SpecialRelatedReductionStatement` asserts that `SpecialSpaceStatement` and this transfer condition imply `SpecialRelatedStatement`. Its purpose is to separate the geometry of comparing the two enlargements from passage to the classes assigned by descent.
