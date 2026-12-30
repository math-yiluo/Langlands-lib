# Levi transporters and incident flags

For a regular rational point $s$ and a standard type $I$ stable under the
based action, `leviTransporters` is the set of rational elements $u$ with
$u s\theta(u)^{-1}\in M_I(F)$. The group of rational points is realized
by its image in the adeles. Under the transport and pair preservation
assumptions, `existsUnique_flag_of_leviTransporter` gives each such $u$
a unique incident flag $q$ with $u\in M_I(F)t_q$, where $t_q$ is the
representative `flagLift`. This describes the left Levi cosets in the
transporter set by the finite flag set of `FiniteFlags`.

The key calculation is `mem_levi_of_twisted_mem`. If a rational
parabolic element $x=nm$ carries a member of the regular class in the
Levi back into the Levi, first conjugate by $m$ in the twisted sense.
This gives another Levi element in the regular class because the twist
preserves the Levi. Both $n$ and $1$ now carry that element into the
Levi. The uniqueness in `existsUnique_regularLeviConjugator` forces
$n=1$. Applying this calculation to $v u^{-1}$ proves that two
transporters give equal parabolic cosets exactly when they give equal
Levi cosets. The parabolic coset of any transporter is incident by
stability of the parabolic, and `flagLift_spec` supplies its Levi lift.
