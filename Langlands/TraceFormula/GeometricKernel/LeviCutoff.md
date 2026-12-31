# The finite sum of rational Levi cutoffs

Let $s$ be regular and $o$ a rational twisted $M_I$-class in its
rational twisted $G$-class. For $p$ in the truncation space and $x$
adelic, `leviCutoff` is one if some $u\in G(F)$ satisfies
$$
 u s\theta(u)^{-1}\in o,\qquad \widehat\tau_I(H(ux)-p)=1,
$$
and zero otherwise. `leviCutoff_eq` proves that **any** transporter
into $o$ gives the same answer. Indeed `mem_flagLeviClass_iff`
places all such elements in one left Levi coset. Invariance of the
cutoff under left translation by $P_I(F)$ then applies.

`regularLeviSum` sums this integer over the finite set of such classes
for each standard twisted parabolic type $I$, with sign
$(-1)^{\mathrm{exponent}(I)}$. The reindexing of `flagWeight_eq_levi_sum`
by `flagLeviClassEquiv` proves `flagWeight_eq_regularLeviSum`. The
triangle inequality gives `norm_flagWeight_le_leviCard`, bounding the
norm by the sum of the class counts over all types, independently of
both $p$ and $x$.

This is a rational class formulation of the alternating cutoff in the
regular case of the weighted orbital calculation of Labesse and
Waldspurger, *La formule des traces tordue d'après le Friday Morning
Seminar* (arXiv:1204.2888, section on quasi-semisimple classes).
The argument here uses the rational flag bijection and does not require
a Weyl parametrization of the classes.
