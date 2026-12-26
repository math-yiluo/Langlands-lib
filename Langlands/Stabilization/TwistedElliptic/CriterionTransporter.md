# The transporter of a global prenorm

Let \(F\) be a number field, \(\bar F\) its algebraic closure,
\(B=\bar F\otimes_F\mathbb A_F\) and \(\Gamma=\operatorname{Gal}(\bar F/F)\).
Write \(G^*\) for the group of the quasi-split chart, \(\theta^*\) for its
twist, \(j:G^*\to H_1\) and \(i_1:I_1\to H_1\) for the maps of an
`Enlargement`, and \(\psi\), \(u_\sigma\) for the chart isomorphism and the
inner cochain of a twisted inner form `D`. This module shows that a
global special prenorm gives a transporter in the sense of
`Enlargement.IsTransporter`. This is the first step of the implication
"global prenorm \(\Rightarrow 1\in\mathrm{obs}\)" in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2,
pp. 513–515.

## Points

`wideMap_comp`, `wideMap_diagonal`, `action_wideMap` and
`action_diagonal_smul` say that maps of group schemes on \(B\)-points are
functorial, commute with the diagonal inclusion of \(\bar F\)-points and
with the Galois action on coefficients, and that this action on diagonal
points is the action on \(\bar F\)-points. They hold by unfolding.
`Enlargement.wideMap_twist_j` is `onGroup`, \(j\circ\theta^*=\theta_1\circ j\),
on \(B\)-points.

`Enlargement.exists_widePoint_of_mem_I` says that for \(c\in I_q(\bar F)\)
(`L.I q`), the point \(j(\operatorname{diag}c)\) is \(i_1(c')\) for some
\(c'\in I_1(B)\). By definition \(c\) is the image of an \(\bar F\)-point of
the stable centralizer. The model condition `M.geometric` writes it as
\(i(r')\) with \(r'\in I(\bar F)\), and `baseChangeCoeffEquiv_map` turns this
into an equation of geometric points. The diagonal point of \(r'\) maps into
the range of \(i\), and `restrict` places its image under \(j\) in the
range of \(i_1\).

## Special pairs

For an \(L\)-pair \(A=(q,a)\), `LPair.exists_centre_factor` writes
\(a_\sigma=b_\sigma c_\sigma\) with \(b_\sigma\) in the centre \(Z_{J_q}\) of
\(J_q\) (`L.centerJ q`) and \(c_\sigma\in I_q\), both locally constant in
\(\sigma\). The hypotheses are that \(A\) is special, that \(I_q\le J_q\),
and that every element of \(J_q\) centralizing \(I_q\) lies in \(Z_{J_q}\).
For \(\sigma\in\Gamma\), specialness gives \(c\in I_q\) with
\(a_\sigma t a_\sigma^{-1}=ctc^{-1}\) for all \(t\in I_q\). Then
\(a_\sigma c^{-1}\) lies in \(J_q\) and centralizes \(I_q\). The element
\(c\) is chosen as a function of the value \(a_\sigma\). Thus
\(c_\sigma\) and \(b_\sigma=a_\sigma c_\sigma^{-1}\) are composites of the
locally constant \(a\), hence locally constant.

## The transporter

`Enlargement.isTransporter_of_prenorm` takes \(\delta,y\in G(\mathbb A_F)\)
and \(p\in G(F)\) with \(y^{-1}\delta\,\theta(y)=p\). It also takes a special
pair \(A\) with point \(q\) that is a prenorm of \(p\), and the two facts
on \(I_q\le J_q\) above. It supplies a geometric point \(x_0\) with
cochain in \(Z(J_q)I_q\) for which `prenormTransporter D x₀ y` is a transporter.
Let \(x_0\in G^*(\bar F)\) be a transporter of the prenorm, so
\(x_0\varphi(p)\theta^*(x_0)^{-1}=q\) and
\(x_0u_\sigma\sigma(x_0)^{-1}=a_\sigma\). Put
\[
x=j\bigl(\operatorname{diag}(x_0)\,\psi(\operatorname{ext}y)^{-1}\bigr).
\]

The first condition is
\(x\,j(\varphi(\delta))\,\theta_1(x)^{-1}=j(\operatorname{diag}q)\).
By `phiAdelic_conj` and `phiAdelic_adelicPoint`,
\(\varphi(\delta)=\psi(\operatorname{ext}y)\operatorname{diag}(\varphi(p))
\theta^*(\psi(\operatorname{ext}y))^{-1}\). With `wideMap_twist_j` and
`wideMap_diagonal` the left side becomes
\(j\operatorname{diag}\bigl(x_0\varphi(p)\theta^*(x_0)^{-1}\bigr)\). The
definition of `translate` and `InnerFormTransport.geomAut_apply` identify
this with \(j(\operatorname{diag}q)\).

For the second condition, `psiAdelic_action_extend` from
`CriterionGalois` gives
\(\sigma(\psi(\operatorname{ext}y))=\operatorname{diag}(u_\sigma)^{-1}
\psi(\operatorname{ext}y)\operatorname{diag}(u_\sigma)\). The discrepancy
\(x\,j(\operatorname{diag}u_\sigma)\,\sigma(x)^{-1}\) is therefore
\(j\operatorname{diag}(x_0u_\sigma\sigma(x_0)^{-1})=j\operatorname{diag}(a_\sigma)\).
Write \(a_\sigma=b_\sigma c_\sigma\) by `LPair.exists_centre_factor`. Then
`exists_widePoint_of_mem_I` gives \(j\operatorname{diag}(c_\sigma)=i_1(c'_\sigma)\).
Choosing \(c'\) as a function of the value \(c_\sigma\) keeps it locally
constant. Hence
\(x\,j(\operatorname{diag}u_\sigma)\,\sigma(x)^{-1}
=j\operatorname{diag}(b_\sigma)\,i_1(c'_\sigma)\), as `IsTransporter`
requires.

## Recovering the geometric equation

`Enlargement.diagonal_of_prenormTransporter` starts with any \(x_0,y\)
for which this product is a transporter. Its first condition is an equality
between two images under \(j\), since \(j\) intertwines the twists.
The closed immersion \(j\) is a monomorphism, so we can cancel it on
geometric adelic points. Regrouping and applying `phiAdelic_conj` gives
\[
\operatorname{diag}(x_0)\,\varphi(y^{-1}\delta\theta(y))\,
\theta^*(\operatorname{diag}(x_0))^{-1}=\operatorname{diag}(q).
\]
