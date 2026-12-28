# The full regular centralizer in a flag Levi

Let $s$ be a strongly regular point for $\theta$. Suppose a section $t$
over a test scheme $U$ carries $s$ to $e=t s\theta(t)^{-1}$ in the
centralizer of a cocharacter $\chi$ fixed by $\theta$.
`regularCentralizer_mem_dynamic` proves that for every section $x$ over
$U$ of the full twisted centralizer of $s$, the element $t x t^{-1}$
centralizes $\chi$.

This follows from the representing property and commutativity in
`Endoscopy.SimultaneousTransfer.RegularModel`. After arbitrary pullback to
$V\to U$, take a value $c$ of $\chi$ over $V$. The identities
$ec=ce$ and $\theta(c)=c$ imply that $t^{-1}ct$ is fixed by the twisted
adjoint action of $s$. Thus $x$ commutes with $t^{-1}ct$ over $V$.
Conjugating back proves commutation with $c$ in the functorial criterion
`mem_torusCentralizer`. The argument uses no connectedness of the stabilizer.

For a standard twisted parabolic, `BasedAction.exists_fixed_dynamic_of_index`
provides exactly such a cocharacter defining its Levi. Applying the result
over the spectrum of the adeles gives `regularCentralizer_mem_levi` for
any adelic transporter into the standard Levi. For an incident rational
flag `flagLift_spec` supplies the transporter. Conjugation by this lift
defines `flagLeviHom`, a continuous injective homomorphism from the full
adelic twisted centralizer into the adelic Levi subgroup of the ambient
group. Its source has no norm-one restriction.
