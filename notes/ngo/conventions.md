# Conventions for Ngô's Lie algebra comparisons

The [source map](lie-fundamental-lemma.md) follows [Ngô 2010](https://doi.org/10.1007/s10240-010-0026-7). Here $k$ is finite of cardinality $q$ and characteristic $p$, and $\ell\ne p$. Use $\overline{\mathbf Q}_\ell$ for the cohomology. When comparing complex and cohomological characters, fix a coefficient identification and transport values consistently. Rational point counts and rational factors use the same rational embedding on both sides.

## Characteristic and lattices

* In §1.1 (p. 8), $h-1$ is the maximal height of a root for the chosen positive system. For a nonempty reducible system take the maximum over the simple factors. For a torus the set of roots is empty, so the bound needs a separate empty-system convention or proof. The standing positive-characteristic hypothesis is $p>2h$, repeated on p. 56. It implies $p\nmid |W|$ by the factorization recalled on p. 8. The discussion after 1.11.1 about change of characteristic does not establish the full proof with only this latter hypothesis.
* In 1.12.5–7 require the bound for **each** group. In addition, in the common rational lattice space write $L_i$ for the images of the two integral lattices and $L=L_1\cap L_2$. Both $[L_1:L]$ and $[L_2:L]$ must be prime to $p$. This condition controls reduction of the rational identification. It is independent of the argument bounding the Weyl group order.
* [PairedRootData](../../Langlands/Endoscopy/Nonstandard/PairedRootData.md) uses `Isogeny.pull` on characters from 2 to 1 and `push` on cocharacters from 1 to 2. Use `CommonAction` for simultaneous based actions and compare `Isogeny.LatticeCompatible` with the two indices. Check any extra conditions on the outer image, centre and fundamental group separately, including those in `CommonAction.GoodAt`. For instance, §6.1 on p. 104 invokes a prime-to-$p$ condition on the order of $W\rtimes\Theta$ in the assertion about automorphisms. The Weyl bound alone says nothing about an arbitrary outer image on a central torus.

## Local parameters and Haar measures

Use $\mathcal O_v=k_v[[\epsilon_v]]$, $F_v=k_v((\epsilon_v))$, $q_v=|k_v|$ and $v(\epsilon_v)=1$ in the equal-characteristic model of §8.6. For a closed point over $k$ this gives $q_v=q^{\deg v}$. A general equal-characteristic local field formulation needs transport to such coordinates. The form of $G$ over the disc is quasi-split and comes from the pinned outer action. In §§1.8–11 the pointed datum consists of $\kappa\in\widehat T$ and a lift of the outer monodromy into the indicated component group $\pi_0(\kappa)$.

Normalize $dg_v$ by $\operatorname{vol}(G(\mathcal O_v))=1$, and use the analogous normalization on $H$. For $a$ regular semisimple over $F_v$ choose **any** Haar measure $dt_v$ on $J_a(F_v)$. Use the canonical identification with each stabilizer $I_\gamma$ and the left quotient of §1.7 (p. 16),

$$
O_\gamma(f,dt_v)=\int_{I_\gamma(F_v)\backslash G(F_v)} f(\mathrm{Ad}(g)^{-1}\gamma)\,dg_v/dt_v.
$$

The base point is $\gamma_0=\epsilon(a)$ from the Kostant section. Sum over rational conjugacy classes in the stable class with weight $\langle\operatorname{inv}(\gamma_0,\gamma),\kappa\rangle$. Weight one gives the stable orbital integral. Use the indicator of $\mathfrak g(\mathcal O_v)$ in $\mathfrak g(F_v)$ and likewise for the other group. Transport $dt_v$ across 1.9.2 for ordinary endoscopy. For a nonstandard pair use the Lie algebra identification of the generic tori with compatible Haar measures as on p. 25. A torus isogeny need not give a bijection on local points. Clearing denominators in a rational lattice map requires control of the multiplier at $p$.

## Discriminant and degree

Write $D_G$ for the discriminant divisor from the product of **all** root forms. The complementary product for $R_H^G$ uses one root per opposite pair outside $\Phi_H$. In 1.10.2 the two sign characters on $W_H$ agree by restriction of the reflection representation, so the complementary product is invariant. Changing representatives changes at most its sign, and the divisor descends under twisting. The divisor equality in 1.10.3 gives

$$
\nu^*D_G=D_H+2R_H^G,\qquad d_G=d_H+2r_v,\qquad r_v=\deg_v(a_H^*R_H^G).
$$

Here $d_G,d_H$ are the corresponding local discriminant orders. Set $\Delta_G=q_v^{-d_G/2}$ and similarly for $H$ using the positive square root. Then $\Delta_H/\Delta_G=q_v^{r_v}$. Thus 1.11.1 is equivalent to $\Delta_G O^\kappa=\Delta_H SO$ as in 1.11.3. For a nonintegral $a_H$ in the generically $G$-regular semisimple locus, 1.11.2 uses finiteness of $\nu$ to deduce nonintegrality on the other side and both unit integrals vanish.

## Pointed base and cohomological indices

In chapter 4, $X/k$ is a smooth proper geometrically connected curve of genus $g$, with twisting bundle $D=(D')^{\otimes 2}$ and the usual range $\deg D>2g$ (p. 56). Keep the square root for the global Kostant construction. The base parametrizes sections of $\mathfrak c_D$ on $X$, and the cameral cover is the pullback of $\mathfrak t_D\to\mathfrak c_D$. Work over the generically regular semisimple locus, imposing regular semisimplicity at the marking and a cameral lift there for the pointed cover. Anisotropy means finiteness of the geometric component group of $P_a$. The good open used in support arguments is a further restriction.

For a pointed endoscopic image write $r=(|\Phi|-|\Phi_H|)\deg(D)/2$. For corresponding sections the degree identity on p. 158 gives $r=\sum_v\deg(v)r_v$. In 6.4.1–2 transfer the left grading shift $[2r]\,(r)$ to the right as $[-2r]\,(-r)$. With the $G$ degree fixed at $i$, use stable degree $i-2r$ on $H$. This is a grading on perverse cohomology. Over $\bar k$ sum over geometric pointed data with the fixed character. Over $k$ compare the pullback for an arithmetic datum after semisimplification. Descent must account for the permutation of the geometric summands. In 8.8.2 both stable pieces have the same degree. For the paired Picard comparison use isogenies on neutral components, in view of [Halleck-Dubé](https://arxiv.org/abs/2611.26750v1), 17.10–11, concerning Ngô 4.18.1 (p. 89).

## Mass and trace

Take geometric Frobenius $\sigma$ in the compactly supported trace formula, so $\overline{\mathbf Q}_\ell(-r)$ contributes $q^r$ and over $k'/k$ it contributes $q^{r[k':k]}$. For the group action in 8.1.3–4 the objects satisfy $p\sigma(m)=m$ and $h$ carries $(m,p)$ to $(hm,hp\sigma(h)^{-1})$. Track inversion when translating from $\mathrm{Frob}(m)=g m$ as in [Laumon–Ngô](https://doi.org/10.4007/annals.2008.168.477), Appendix A.3. For the same point action one has $g=p^{-1}$. In a stack replace equality by the descent arrow and keep its automorphisms.

Sum $\kappa(\mathrm{cl}(x))/|\mathrm{Aut}(x)|$ over isomorphism classes in the quotient. In 8.1.6 the alternating trace on the $\kappa$-part equals this mass **times** $|P^0(k)|$. For the local model $J'_a$ of 8.2.5 with connected special fiber and the induced character, write $m_G^\kappa$ for the weighted mass of $[M_v(a)/P_v(J'_a)]$. Then

$$
m_G^\kappa=\operatorname{vol}(J'_a(\mathcal O_v),dt_v)\,O_a^\kappa.
$$

With the common model and compatible measures the same volume multiplies $SO_{a_H}$ to give $m_H^1$. Hence $m_G^\kappa=q_v^{r_v}m_H^1$ is the required direction, as in 8.5.7 (p. 158) and §8.7 (p. 164). The intervening displays on p. 163 have $M_{H,v}$ on the weighted side, inconsistent with 8.2.5 and the final orbital identity there. The global trace in 8.4.4 includes the neutral Picard factor $|(P'_a)^0(k)|$ times the product of local masses outside the regular semisimple open. Cancel only after identifying this common factor and proving nonvanishing of all auxiliary factors.
