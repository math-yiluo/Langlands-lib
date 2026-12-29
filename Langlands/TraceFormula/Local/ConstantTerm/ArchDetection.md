# Detection by the common regular locus

`ArchLevi.detect` shows that a continuous compactly supported Levi test
whose orbital integrals vanish at the strongly regular points with
strongly regular image has vanishing orbital integrals at **every**
strongly regular Levi point. The proof needs no continuity of a family
of orbital measures.

## Continuity with a fixed measure

Fix a strongly regular $p$ in the Levi. Write $H$ for its full rational
stabilizer, $\pi$ for its orbit map on $H\backslash M(F)$, and $\nu_p$
for the chosen quotient measure. Let $w$ be the weighted orbit function
of the constant function one. It descends continuously from the
character when the character is trivial on $H$, and is zero otherwise.
For the given test $f$, `continuous_orbital_translate` proves continuity
at the identity of

$$
 A(z)=\int_{H\backslash M(F)} w(x) f(z\pi(x))\,d\nu_p(x).
$$

The integrand is jointly continuous. For $z$ in a compact neighborhood
$K$ of one, it vanishes outside $\pi^{-1}(K^{-1}\operatorname{supp} f)$,
where the support is closed. This set is compact by properness of the
orbit map from [ArchimedeanOrbitalProof](../../../Endoscopy/Transfer/ArchimedeanOrbitalProof.md).
This gives a uniform compact bound for integration.

## Choosing the translate

If $A(1)$ were nonzero, it would remain nonzero in some neighborhood of
one. Take the central cocharacter $\psi$ of
[ArchLevi.generic](ArchPerturbation.md). The group of parameters is
uncountable since $F$ contains the reals. By `chooseParameter` from
[StableSeparation](../../../Endoscopy/SimultaneousTransfer/StableSeparation.md),
the inverse image under $\psi$ of the chosen neighborhood cannot lie in
the finite exceptional set. Indeed, countably many translates of that
inverse image cover the domain by second countability of the image.

Choose such a parameter and put $a=\psi(t)$ and $p'=ap$. Centrality gives
$\operatorname{conj}_g(p')=a\operatorname{conj}_g(p)$ for all $g$, hence
the full stabilizers coincide. The values of $f$ on the orbit of $p'$
therefore agree with those of the translated test on the orbit of $p$.
The two choices of subgroup Haar measure can differ. For the fixed group
Haar measure the quotient measures are proportional, so
[`orbital_eq_zero_of_eq`](../../../Endoscopy/SimultaneousTransfer/LeviSeparationReduction.md)
transfers vanishing at $p'$ to $A(a)=0$. This contradicts the choice of $a$.
