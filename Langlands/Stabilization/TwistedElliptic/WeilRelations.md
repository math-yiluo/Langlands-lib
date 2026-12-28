# Two relations killed by transfer

For a torus map $f\colon S\to T$, write $x^w=p(w)^{-1}x$ on cocharacters.
In the notation of `MarkedChains`, write $[w,x]$ for a bar and $[y]$ for
a vertex. Use additive notation for chains. `TorusDual.productRelation`
and `TorusDual.pushRelation` are the two families

$$
[wv,x]-[w,x]-[v,x^w],\qquad
[w,f_*y]+[y-y^w].
$$

The first comes from composing two group elements, the second from
applying the lattice map to a bar. They are cycles since
$(x^w)^v=x^{wv}$ and $(f_*y)^w=f_*(y^w)$. Evaluating a character of the
chains on these expressions gives exactly the two algebraic equations
for a total cocycle in the dual torus complex.

## Computation on the elliptic resolution

Take the finite splitting level, relative idèle cocycle, and compatible
homomorphisms of `WeilCycles`. No surjectivity hypothesis is needed.
For $f$ the composite $T_{\rm sc}\to T\to V$ on an elliptic resolution,
`TorusClass.AtLevel.transfer_productRelation` and `transfer_pushRelation`
give trivial classes for both families.

* `barAt_mul` rewrites the extension multiplication formula of
  `WeilTransfer` on the geometric cocharacter lattice. The first relation
  has trivial vertex, so its Tate cochain is trivial. The multiplication
  formula makes its final coordinate trivial too.
* `barValue_map` moves the lattice map through each tensor summand by
  Galois equivariance, then applies naturality of `evalTensor`. This gives
  `barAt_push` on the geometric lattices. For the second relation put
  $b=B_S(w,y)$, the value of its source bar. Naturality makes the last
  coordinate $f(b)$. The defect formula `barValue_action` gives
  $P(y-y^w)(\sigma)=\sigma(b)/b$ for the Tate cochain. Thus the entire
  representative is the boundary of $(1,b)$ in the coefficient complex.

The computations show inclusion of these relations in the kernel.
They do not require a presentation of the entire kernel.
