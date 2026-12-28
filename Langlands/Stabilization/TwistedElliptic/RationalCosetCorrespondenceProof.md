# The rational coset correspondence

`rationalCosetCorrespondence` proves `RationalCosetCorrespondenceStatement`
from `SpecialSpaceInputs`. This is the comparison at a rational prenorm
in Labesse, *Stable twisted trace formula, elliptic terms* (2004), §V.3,
pp. 525–526, in the connected enlargement of §IV.2. The proof first
isolates the use of `SpecialCentreStatement` and then applies `specialCentre`.

Let \(B=\overline F\otimes_F\mathbb A_F\), let \(W\) be the constant point
in the enlargement attached to \(w\), and write \(K=i(I_1^*(B))\).
For the discrepancy \(\Delta_\sigma\) of `AdelicPrenorm`, the key
condition on \(x\) is
\[
 \Delta_\sigma(W)^{-1}\Delta_\sigma(x)\in K
 \qquad\text{for every }\sigma .
\]

`admissible_base` factors the translated special cochain into a central
factor in \(J_q\) and a stable factor in \(I_q\). The latter fixes \(q\)
and commutes with the former. Thus the central factor alone gives descent
of \(q\), while the stable factor maps into \(K\). This proves admissibility
of \(W\). The displayed condition then gives admissibility of \(x\) with
the same central cochain (`admissible_of_ratio`).

Conversely, if \(x\) and \(W\) are admissible, their central cochains
give the same twisted conjugate of \(q\) at each \(\sigma\). Their ratio
is in \(Z(J_q)\) and fixes \(q\). By `specialCentre` it belongs to \(I_q\).
Its image lies in \(K\), so multiplying it with the two stable remainders
in the appropriate order proves the displayed condition (`ratio_mem`).

The four assertions now follow from the scheme quotient comparison.

1. Represent an adelic coset by its quotient value. After scalar extension,
   `match_of_value` and `presentation_lift` give a corresponding point
   \(x\) in the enlargement. `discrepancy_mem` from the endpoint comparison
   gives the displayed condition, hence admissibility.
2. By `corresponds_iff_mk`, the points corresponding to that coset are
   exactly the elements of \(Kx\).
3. For admissible \(x\), `match_of_point` gives a matching quotient value
   over \(B\). By `ratio_mem` and `fixed_of_match` it is Galois invariant.
   `exists_adelicPoint_of_fixed` descends it to the adeles, and the
   resulting adelic coset corresponds to \(x\) by `match_iff`.
4. `coset_unique` gives uniqueness of that coset by descent of equality
   of quotient values.
