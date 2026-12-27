# Hermitian adjunction throughout the common regular unitary locus

Let $P$ and $Q$ be cocharacter parabolics with the same Levi $M$ in a
connected reductive group over a nonarchimedean local field. Use a compact
open subgroup $K$ giving both Iwasawa decompositions. Take an irreducible
smooth complex representation $A$ of $M$ with `LeviNormalization`, in
particular square integrability modulo the specified split center. Equip
$A$ with any invariant positive Hermitian form and use the integrated
forms on the two compact pictures with Haar probability measure on $K$.

`CommonRegularStatement` applies to two continued standard operators
$T=J_{Q|P}(z)$ and $S=J_{P|Q}(z)$ for $A$ at any unitary unramified twist
$z$ in both of their regular regions. It asserts that
$$
 \langle w,Tv\rangle_Q=\langle Sw,v\rangle_P.
$$
If $ST=s\,1$, then $s$ is a strictly positive real number and
$$
 \langle Tv,Tv'\rangle_Q=s\langle v,v'\rangle_P.
$$
This second assertion is conditional on the scalar equation. Neither
assertion requires irreducibility of the induced representations at $z$.

The derivation uses the dense open sets of irreducible unitary inductions
in `DynamicDenseRegularUnitaryTwists`. Scalar tests of rational compact
operators vary continuously wherever their denominators are nonzero.
This extends adjunction from irreducible parameters to the common regular
unitary locus. Nonvanishing of the forward operator then gives strict
positivity in the scalar case.
