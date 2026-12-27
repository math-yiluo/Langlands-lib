# Plane powers as tensor factors of standard blocks

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 214–216, passes from the two standard legs to the factors of (4.6.2)
by decomposing the plane powers in (4.6.3). Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §5.8, pp. 141–142,
uses the same step for (5.8.9). `ArthurSlotsStatement` expresses this step
for one rectangle, two opposite rectangles, and a square. It uses
`ArthurStandardStatement` with `ArthurPowerStatement` and
`ArthurTensorStatement` as explicit hypotheses.

Write $V_d$ for the degree-$d$ plane power and $M_{IJ}$ for the complex
matrices with row set $I$ and column set $J$. For finite $I,J$ and
$0\le j\le\min(m,n)$ let $d_j=(m-j)+(n-j)$. The product of the spaces
$M_{IJ}\otimes V_{d_j}$ over $j$ is a finite direct sum. `slot` inserts a
pure tensor in one summand. `Rectangle` gives an isomorphism to matrices
on the two enlarged index sets $I\times\{0,\ldots,m\}$ and
$J\times\{0,\ldots,n\}$, with the following action. Sending $X$ to
$AXB^t$ and acting by $g\in\mathrm{SL}_2(\mathbb C)$ on the plane factor
corresponds to the two Kronecker matrices with legs $(A,g)$ and $(B,g)$.
The formula allows arbitrary coefficient matrices $A,B$.

`Opposite` uses the same coordinates to identify the two opposite blocks
with the product over $j$ of $(M_{IJ}\times M_{JI})\otimes V_{d_j}$.
The second rectangle uses transpose both before and after the change of
coordinates. In particular the two blocks use one ordering of the plane
powers, even for unequal degrees.

For identical legs, `Square` gives two additional conclusions.

* Inserting the signed interchange $\eta$ times transpose between the two
  full legs corresponds on summand $j$ to $\eta(-1)^j$ times transpose
  of the coefficient matrix. This is the literal flip convention of
  `ArthurStandard`. The factor depending only on the dimension of the input
  plane power discussed by Mok on p. 142 does not by itself describe the
  flip on each summand. For $m=1$ the two signs are opposite.
* The transpose eigenspace of eigenvalue $\eta$ is the product of
  $M_{II}^{\eta(-1)^j}\otimes V_{d_j}$, where the superscript specifies the
  transpose eigenvalue. The isomorphism agrees with the full one on pure
  tensors under the inclusions. This yields the two alternating choices of
  coefficient space in Arthur's symmetric and exterior square cases.

The signed identities allow all complex $\eta$. The statement gives
coordinates and pure tensor identities for individual blocks. It does not
assert the decomposition of an entire adjoint representation.
