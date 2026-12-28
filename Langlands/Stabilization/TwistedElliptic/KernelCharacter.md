# The idèle-class character of a kernel bar

Fix a system of Weil maps and a finite Galois layer $E$ in a Galois
extension of a number field. Write $U_E$ for the subgroup of the
absolute Weil group fixing $E$. The homomorphism
$r\colon U_E\to C_E$ of `AbsoluteTopology` is continuous, open and onto.

## Descent from the field subgroup

`WeilTower.descend` factors any continuous complex character $\xi$ of
$U_E$ through $r$. The image in the absolute group of $\ker\xi$ is
closed since $U_E$ is closed. It contains $[U_E,U_E]$ by commutativity
of the target, so it contains the closure of this commutator subgroup.
`level_kernel` identifies the closure with the kernel of projection to
the relative Weil group. By `inclusion_fieldClass`, every element of
$\ker r$ therefore belongs to $\ker\xi$. The homomorphism factors by
surjectivity, and continuity descends along the quotient map.
`descend_apply` and `descend_unique` give the formula and uniqueness.

## Application to continuous dual classes

Now take the algebraic closure and a torus map $f\colon R\to T$ with
$T$ split by $E$. For a geometric cocharacter $x$ of $T$ and $w\in U_E$,
the bar $[w,x]$ is a cycle because $w$ fixes $x$. Evaluation of the
pairing of `MarkedChains` on these bars gives `TorusDual.fieldCharacter`.
For any representative $(a,b)$ of a dual class $u$, `pairing_fieldBar`
computes this as $a(w)(x)$. The cocycle equation becomes multiplicativity
on $U_E$, and continuity follows from coordinate continuity of $a$.

`TorusDual.ideleCharacter` descends this character to $C_E$. It depends
only on the dual class, and `ideleCharacter_apply` gives

$$
\operatorname{ideleCharacter}(u,x)(r(w))=a(w)(x).
$$

By surjectivity of $r$, comparison with any function on $C_E$ is
equivalent to comparison with its pullback on all these bars. This is
`ideleCharacter_ext`, which applies to the kernel part of `WeilTests`.
