# The twisted coefficients of the critical cases

`Langlands.Stabilization.StandardModel.CriticalCoefficientsStatement`
computes rational coefficients on `Coefficient.GlobalData F D` for an
elliptic endoscopic datum `D`. It separates the arithmetic of the
coefficients from the identification of the centre, outer stabilizer,
component group and Weyl action for a particular parameter.

## The twisted datum

`ClassicalGLTwist L` specifies either a split general linear dual with
trivial action on the given lifts or two general linear factors exchanged
outside an index-two subgroup. The twist is inverse transpose with the
standard conjugation (`UnitaryExtension.theta`), also switching the two
factors in the quadratic case. These are exactly the coordinate hypotheses
of the first two cases of `Global.KappaOrdersStatement`.

`SimpleTwist A` requires this ambient description, containment of the
fixed endoscopic dual centre in the ambient fixed centre, cyclic images
of the two Galois actions on the character modules of the centres, and
finiteness of `D.Out`. These are hypotheses on the datum. The statement
also takes the two results `Coefficient.KerOneStatement` on localization
kernels and `Global.KappaOrdersStatement` on fixed centres as hypotheses.
The cyclic case suffices here. No assertion for general abelian actions
is needed.

In James Arthur, *The Endoscopic Classification of Representations*
(2013), §3.2, pp. 133–137, (3.2.2), (3.2.4), (3.2.6), the order of the
barred fixed centre is the index after dividing by the intersection with
the ambient fixed centre. The containment makes this order one. The
other factors are $|\pi_0(\kappa_{\widetilde G})|=2$ and the cohomological
ratio $k=1$. The asserted specialization of `Coefficient.arthurCoefficient`
is therefore

$$
\widetilde\iota(N,G)=\frac{1}{2|O|},\qquad O=\widetilde{\mathrm{Out}}_N(G).
$$

## Combining the factors

For an untwisted classical group with trivial $\kappa_G$ and a parameter
in its image, Arthur §4.3, p. 189, (4.3.5) gives $C_\psi=m_\psi/|S|$,
where $S=\mathcal S_\psi$ is the component group after the central
quotient. Write $H$ for the stabilizer of a lift in $O$. The orbit
multiplicity is $m_\psi=[O:H]$ as in the remark after Lemma 5.2.1,
§5.2, p. 266. `classicalConstant H S` uses this expression. The statement
computes

$$
\widetilde\iota(N,G)C_\psi=\frac{1}{2|H||S|}.
$$

The algebraic identity allows any subgroup $H$ and type $S$ with Lean's
`Nat.card` convention. Positivity after multiplication by `torusWeight`
is asserted for finite nonempty $S$ and the all-negative action. In the
doubled case of Lemma 5.2.2, pp. 267–268, (5.2.12)–(5.2.14), the
specializations use the trivial stabilizer and the following component
models from `MokComponents`, which also give the required orders on the
classical side.

| Component model | Weyl factor | Product with $\widetilde\iota C_\psi$ |
| --- | ---: | ---: |
| `Case1 1 1`, one doubled orthogonal block | $1/2$ | $1/8$ |
| `Case2 1`, connected rank-one companion | $-1/4$ | $-1/8$ |

The signs refer to a common order of the two linear forms. Moving the
companion term across the equality gives the positive coefficient in
(5.2.12).

For trivial $O$ the statement also gives $\widetilde\iota=1/2$ and the
product with `unitaryWeight` on `Case1 q r`. It vanishes off `ell1 q r`
and equals $1/2^{q+r-t+1}$ on that set, where $t=0$ for $q=r$ and $t=1$
for $q<r$. See Chung Pang Mok, *Endoscopic classification of representations
of quasi-split unitary groups* (arXiv:1206.0882v5), §6.2, pp. 160–163,
(6.2.1)–(6.2.3), (6.2.6)–(6.2.8), (6.2.10)–(6.2.14). The proof on p. 163
uses weight $1/2$ for each of the two groups in (6.2.3). The printed
(6.2.10) omits these weights on the two traces. The computation here
follows the proof and the normalization of `MokSummed.GlobalFamilies`.
