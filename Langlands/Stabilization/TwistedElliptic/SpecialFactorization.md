# Choosing common cochains in the transporter equations

The construction of the obstruction in J.-P. Labesse, *Stable twisted
trace formula: elliptic terms* (2004), IV.2, pp. 513–514, uses a central
part of the discrepancy and a lift of the inner twist. For the comparison
of two transporters in V.3.1 we need to make these choices simultaneously.
`Enlargement.exists_aligned_factorizations` is an internal lemma for the
model `Enlargement.Factorization` in `ObstructionClass`.

Fix a special point $q$ and transporters $x,y$ in the same enlargement.
The lemma assumes `SpecialCentreStatement`, the descent property
`P.Descent D`, and `TransporterClassStatement`. It produces factorizations
with the same `U`, `z` and `b`. The endpoints are arbitrary.

* Descent gives admissibility of both transporters. Each thus has a central
  cochain in $Z_J$ giving the descent of $q$. For two such cochains $b,b'$,
  the descent equations say that their twisted conjugations of $q$ agree
  at each Galois element. The factors commute by centrality in $J$. With
  the right action convention, $b^{-1}b'=b'b^{-1}$ therefore fixes $q$.
  The last clause of `SpecialCentreStatement`, as in the proof of III.4.4,
  places this ratio in $I_q$ (`descent_ratio_mem`). Its diagonal image is
  in the enlarged stable group by `exists_widePoint_of_mem_I`. Multiplying
  by this image replaces $b'$ by $b$ in the discrepancy condition.
* `discrepancy_locallyConstant` uses the original transporter witnesses to
  prove local constancy. Thus removing the prescribed locally constant
  central cochain still gives a locally constant function with values in
  the stable image. Use `enlargementAdelicFactorization` to choose a pair
  of stable factors for each value, extending the choice by units outside
  the image. Composing with this choice keeps both factors locally constant.
  The same factorization theorem gives ambient factors for the point itself.
* Take the lift `U,z` of the inner twist from one factorization supplied by
  `TransporterClassStatement`. `exists_factorization_with` lets us reuse it
  for both points together with the prescribed $b$. This proves the claimed
  simultaneous choice independently of any equality of cohomology classes.
