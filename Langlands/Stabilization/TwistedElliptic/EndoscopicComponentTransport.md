# Transport of rational components

This module proves the two transport assertions about `EllipticEndoscopy.Components` in `EndoscopicIndexStatement`. They allow the cardinality of the rational component set to be used on stable classes and compared across isomorphic groups in Labesse, *Stable twisted trace formula* (2004), IV.3.5–6, pp. 519–520. The geometric inputs `mem_stableGroup_conj` and `mem_stableGroup_iso` come from `StableGroupTransport`.

## Rational components

`ComponentCount.classesEquiv` transports the classes $\{I y : P(y)\}$ along a group isomorphism $f$ with $f(I)=I'$ and $P'(f(y))\iff P(y)$. It uses `Quotient.congr` on the right cosets.

`EllipticEndoscopy.components_iso` gives a bijection from `A.Components p` to `B.Components (onPoints e.hom p)` for an isomorphism $e$ over $F$. The map is $y\mapsto e(y)$, which is the geometric isomorphism `geomIso` of the base change of $e$. It commutes with the Galois action (`GaloisH1.onPoints_smul`) and carries $I_p$ to $I_{e(p)}$.

`EllipticEndoscopy.components_stable` gives a bijection from `A.Components p` to `A.Components q` when `A.Stable p q`, that is $q=x^{-1}px$ with $a_\sigma=x\sigma(x)^{-1}\in I_p$ for all $\sigma$. The map is $y\mapsto x^{-1}yx$. It carries $I_p$ to $I_q$ and centralizers of $p$ to centralizers of $q$. For $y$ centralizing $p$ the rationality conditions correspond through the identity
$$x^{-1}yx\,\sigma(x^{-1}yx)^{-1}=x^{-1}\bigl((y a_\sigma y^{-1})\,(y\sigma(y)^{-1})\,a_\sigma^{-1}\bigr)x .$$
Here $y a_\sigma y^{-1}\in I_p$, because conjugation by $y$ preserves $I_p$ (`mem_stableGroup_conj` with $y p y^{-1}=p$).

## Inclusion of Weyl groups

Given `EndoscopicWeylStatement`, `AdmissibleTriple.centralAt_le` proves the inclusion in IV.3.5. Every element of `centralAt` is represented by an element of the stable centralizer acting on the marked torus. This is in particular a representative in the endoscopic group, so the Weyl group realization criterion puts the action in `innerAt`.
