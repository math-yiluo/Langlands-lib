# Functional equations and the adjacent ratio

Let $z$ be a complex spectral parameter and $E_Q$ the finite-dimensional block attached to $Q$. The first index of $M_{Q|R}$ denotes the target. `IntertwiningGerms.RegularAt` asks for analyticity at $z$ in a basis chart, $M_{Q|Q}(z)=1$, and the composition law as a germ at $z$. For each adjacent pair $Q,R$ with $Q$ positive at $a$ it also requires an analytic one-variable germ $\Phi_{a,Q,R}$ at $z(v_a)$ with
$$M_{Q|R}(z+\Lambda)=\Phi_{a,Q,R}((z+\Lambda)(v_a))$$
near zero shift. These conditions apply at every regular point where those functional equations hold, including a purely imaginary point when regularity there is known. The definition does not assert existence or regularity of global intertwiners.

`IntertwiningGermsStatement` asserts [compatibility](CompatibleFan.md) for the family and ratio
$$ F_Q(\Lambda)=M_{P|Q}(z)M_{Q|P}(z+\Lambda),\qquad
 B_{a,Q,R}(s)=M_{P|Q}(z)\Phi_{a,Q,R}(z(v_a)+s)M_{R|P}(z). $$
The composition law at $z$ is part of the conclusion. It identifies $M_{P|Q}(z)$ with the inverse of $M_{Q|P}(z)$. In the product $B_{a,Q,R}(\Lambda(v_a))F_R(\Lambda)$, the two unshifted operators between the adjacent factor and the shifted operator cancel. Composition at the shifted parameter then produces $F_Q(\Lambda)$.

The remaining conclusions specify the derivative. Writing $\delta=\Phi'_{a,Q,R}(z(v_a))$, the derivative of $B_{a,Q,R}$ at zero is $M_{P|Q}(z)\delta M_{R|P}(z)$. For every direction $\omega$ with $\omega(v_a)=1$, the derivative at zero of $s\mapsto M_{Q|R}(z+s\omega)$ is $\delta$. Both derivatives are complex. In particular the normalization does not require a canonical choice of direction. These assertions concern a single adjacent pair before the [ordered product](OrderedIntertwiners.md) is formed.

The source is Müller and Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §§7–8, pp. 11–13, together with Finis, Lapid and Müller, [§§2.3–2.4, pp. 179–181](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p05-p.pdf#page=7), `finis-lapid-muller-2011-spectral-absolute`, SHA-256 `86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`. The germ formulation isolates the analytic input used to pass to the compatible family on a finite block.
