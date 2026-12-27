# Surjectivity of transfer on an elliptic torus resolution

`TorusClass.AtLevel.transfer_surjective` concerns a finite Galois level
$E/F$ splitting both $T_{\rm sc}$ and $V$ in an elliptic resolution. Take
a relative idèle cocycle $c$ representing the arithmetic fundamental class.
Suppose that $p\colon W\to\operatorname{Gal}(\bar F/F)$ is a homomorphism
and that $q$ maps $W$ onto the extension defined by $c$, with Galois
projection equal to the restriction of $p$ to $E$. Then the homomorphism
`transfer` of `WeilCycles` onto the degree-zero class group of the resolution
is surjective. This is a statement about groups. It makes no assertion
about the topology of the transfer map or the existence of $q$.

## Lifting fixed elements

For a map $f\colon S\to T$, `barImage` is the subgroup of the adelic
quotient of $T$ obtained by evaluating total cycles with vertex $1$.
Write $G=\operatorname{Gal}(E/F)$ and $D=X_*(T)$ over $E$.
The differential of a bar with label $w$ and weight $x$ reads
$g^{-1}x-x$ in the finite lattice, where $g$ is the image of $w$ in $G$.
Its evaluation is the image under `evalTensor` of the bar tensor from
`WeilTransfer`.

* `norm_mem_barImage` uses tensor induction. For $u\otimes x$ lift the
  element of the extension given by the idèle class $u$. The differential
  vanishes and normalization of $c$ makes the bar tensor the norm of
  $u\otimes x$. Addition of tensors corresponds to multiplication of values.
* `sum_mem_barImage` lifts the section elements $(0,g)$ for all $g$. If
  $\sum_g(g^{-1}y_g-y_g)=0$, the product of the bars with weights $y_g$
  is a cycle with trivial vertex. Its value is the evaluation of the sum
  of the corresponding bar tensors.

For `fixed_mem_barImage`, lift the fixed element to $C_E\otimes D$ by
`exists_evalTensor_eq`. Equivariance and injectivity of `evalTensor`
give invariance of the lift under $G$. The arithmetic Tate class and
freeness and finiteness of the lattice allow `Augmentation.invariant_transfer`
from `WeilAugmentation` to express this tensor as a norm minus a sum of
the preceding kind. The subgroup is closed under division.

## Passing to the resolution

Surjectivity of $q$ gives surjectivity of $p$ at level $E$ by lifting
the section elements. Thus `transfer_surjective_iff` from `WeilVertex`
reduces the proof to the fixed elements in the final coefficient group.
Apply `fixed_mem_barImage` with $f$ the composite $T_{\rm sc}\to T\to V$.
Since the vertex is trivial, its Tate cochain is trivial as well. The
transferred representative therefore equals the fixed-edge representative
in every coordinate, which proves the claim after passage to classes.
