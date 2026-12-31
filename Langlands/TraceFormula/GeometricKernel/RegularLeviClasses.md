# Rational twisted Levi classes of a regular element

For a standard type $I$ stable under the based action, let $M$ be its
Levi. `regularLeviClasses` takes the rational twisted $G$-class of a
regular $s$, intersects it with $M(F)$, and takes the set of twisted
$M(F)$-classes of the resulting elements. Rational subgroups are
realized inside the adelic group. Under the transport and pair
preservation assumptions, `flagLeviClassEquiv` identifies this set
with the incident rational flags of type $I$, and
`finite_regularLeviClasses` proves its finiteness.

For an incident flag $q$ with Levi lift $t_q$, `flagLeviClass` is the
class of $t_q s\theta(t_q)^{-1}$. The proof first shows
$t_q G^{s\theta}(F)t_q^{-1}\subset M(F)$. Indeed the regular
centralizer is commutative and contains $t_q^{-1}\chi(2)t_q$ for a
fixed cocharacter defining $M$. Commutation with $\chi(2)$ detects
rational Levi membership by `mem_dynamicCentralizer_iff_commute_two`.

Consequently $u s\theta(u)^{-1}$ belongs to `flagLeviClass` at $q$
exactly when $u t_q^{-1}\in M(F)$. For the forward implication a
twisted conjugator $m\in M(F)$ makes $t_q^{-1}m u$ centralize the
original twisted element. In the reverse direction take $m=t_q u^{-1}$.
Now `existsUnique_flag_of_leviTransporter` gives a unique flag for
each point of the intersection. The elementary identity that any
member of a twisted class defines the same class gives the bijection.
