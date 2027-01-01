# Counting the kernel by duality with the character quotient

`torusClassTwoKernel` proves `TorusClassTwoKernelStatement`. For the morphism
$k:S\to T$, write $R=k^*X(T)$ in the rational character group $X(S)$.

By `torusClassTwoDuality` an element $a$ of the second cohomology of the
geometric adelic classes of $S$ corresponds to a homomorphism $e_S(a)$
from $X(S)$ to $\mathbb Q/\mathbb Z$. Naturality gives

$$
e_T(k_*a)(\chi)=e_S(a)(k^*\chi).
$$

If $k_*a$ is trivial, the right side vanishes for every $\chi$. Conversely,
vanishing on $R$ implies that $e_T(k_*a)$ is the zero homomorphism, so
injectivity of $e_T$ gives triviality of $k_*a$.

`ClassTwo.card_annihilator` restricts the duality equivalence to the subgroup
specified by this vanishing condition. `ClassTwo.annihilatorEquiv` then
descends the homomorphisms to $X(S)/R$. Its inverse pulls back along the
quotient map, and the inverse laws follow by evaluating on representatives.
Positivity of the index makes this quotient finite. Applying
`ProfiniteCohomology.card_addMonoidHom_rationalModIntegers` from
`Langlands.Cohomology.Profinite.TorsionDual` gives its order as the order
of its dual. This uses finiteness only for the quotient and allows an
infinite rational character group.
