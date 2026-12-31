# Two annihilators of the toral obstruction

Let \(q\) be the point of special data for a twisted inner form \(D\) over
a number field \(F\). Write \(i:B\to G^*(\bar F)\) for the inclusion on
geometric points of an endoscopic torus \(Y\) and \(\theta_B\) for its
twist. Suppose
\[
 r=d^{-1}q\theta^*(d)\in i(B),\qquad
 i(u_\sigma)=d^{-1}\sigma(d)\quad(\sigma\in\operatorname{Gal}(\bar F/F)).
\]
Write \(H=i^{-1}(I_r)\vee i^{-1}(Z(J_r))\).

`ToralObstructionOrderStatement` asserts that the set of values of \(u\)
is finite. Write \(n\) for its cardinality. There is \(b\in B\) with
\(u_\sigma^n\,\sigma(b)b^{-1}=1\) for all \(\sigma\).
For any natural number \(m\) such that \(\theta_B^m\) fixes every value
of \(u\), there is \(a\in B\) with
\[
 u_\sigma^m\,\sigma(a)a^{-1}\in H\qquad\text{for all }\sigma.
\]
If \(m\) and \(n\) are coprime, some \(t\in B\) makes \(d\,i(t)\)
identify \(q\) with its twisted conjugate in the sense of `D.Identifies`.

The internal order bounds arise from two products. The cocycle identity
makes the affine Galois action permute the values of \(u\). Separately,
the descent equation for \(q\) relates \(u\) and \(\theta_B u\) modulo
the centre of \(J_r\), so the product over a twist period is useful.
The conclusion is a sufficient condition for the translation required
in `ToralIdentificationCriterionStatement`. No common period coprime
to \(n\) is presumed to exist.
