# Finiteness of the degree-one kernel for three tori

For every number field $F$ and complex $D=[A\xrightarrow f B\to C]$ of
tori in degrees $-2,-1,0$, `threeToriKernelFiniteness` proves that
`D.KerOne` is finite. This is the degree-one case for three tori of
J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*
(2001), Lemme 2.5, p. 415, in the cochain presentation of `ThreeToriKernel`.

## Separating the last term

By `ThreeTori.cokernelEquivKerOne`, it suffices to prove finiteness of

$$
K=H^0(D_{\rm classes})/\operatorname{im} H^0(D_{\rm adelic}).
$$

The surjection `obstruction` takes a class-valued cycle to its image in
$K$. A Galois-fixed class $m$ for $C$ gives the cycle $(1,1,m)$. Its
image in $K$ vanishes if $m$ has a Galois-fixed adelic representative,
since that representative gives an adelic cycle by the same formula.
Hence the image $J$ of `lastMap` is finite by `KernelFixed`.

Write `reduced` for the projection of cycles to $K/J$. A cycle maps to
the identity there if its first two components agree with the projections
of those of an adelic cycle. Indeed, dividing by the projected cycle
leaves only the last component, which is fixed by the last cycle equation.

## Comparing two cycles

Use a common splitting level $E/F$ for the first two cochains as in
`KernelFamily`. Choose a representative $a$ of the global fundamental
class there. Write the two cochains in the form of `KernelTensor` with
parameters $s,x$ satisfying $Nx=f_*s$. Assign to the cycle the image of
$x$ in the finite group

$$
B_0=\left((X_B)_\Gamma/\operatorname{im} X_A\right)_{\rm tors},
$$

where $X_T$ is the geometric cocharacter lattice and $\Gamma$ is the
absolute Galois group. Membership follows from `coord_torsion`.

If the assigned values agree, `coord_kernel` and `KernelTensor.compare`
express the difference of the two cochain pairs as the sum of the first
two components of a total boundary and a pair $(a\otimes s',0)$, with
$s'$ invariant and $f_*s'=0$. After evaluation, `ThreeTori.lift_boundary`
lifts the boundary to an adelic cycle, and `lift_source` gives another
adelic cycle lifting the indicated pair. Their product has the required
first two components. This proves `compare_models`, equality in $K/J$.

## Bounding the whole quotient

If $K/J$ were infinite, select $|B_0|+1$ distinct elements and choose a
cycle above each. By `common_level` one field works for this finite family.
Make all the parameter choices there. The comparison forces the resulting
map of the indexing set into $B_0$ to be injective, which is impossible.
This argument needs no compatibility of the choices for different families.
Thus $J$ is finite and has finite index, so $K$ is finite as required.
