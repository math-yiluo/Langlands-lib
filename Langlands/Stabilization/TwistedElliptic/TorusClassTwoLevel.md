# The cohomology class of an invariant cocharacter

Fix a finite Galois splitting field \(L/F\) inside \(\bar F\).
The representation `ClassTwo.V` is \(C_L\otimes X_*(T_L)\), where
\(C_L\) is the idele class group. The map `ev` evaluates this tensor
in the geometric adelic classes of \(T\). Its equivariance and
injectivity follow from `tensorValue_rho` and `tensorValue_injective`.

Choose a representative \(a_L\) of the normalized global fundamental
class. For invariant \(x\), the tensor
\(a_L(g,h)\otimes x\) is a cocycle by invariance and the cocycle
identity for \(a_L\). Restriction of the arguments from the absolute
Galois group to the finite quotient and evaluation of the values
give the locally constant `cycle`. Passing to classes gives the
additive map `point`. The comparison `class_eq` turns a finite tensor
primitive for a difference into equality of the two adelic classes.

The construction uses the degree-two tensor argument of `PairTateTwo`
with the number field in an arbitrary universe.
`point_of_norm` uses `KottwitzFinite.differential` to exhibit a
primitive for a norm parameter. In the other direction
`norm_of_primitive` uses injectivity of evaluation and surjectivity of
Galois restriction to verify a finite coboundary identity, then applies
`KottwitzFinite.norm_of_boundary`. Finally `point_of_tensor` uses
`TorusClass.tensor_surj` for the fundamental Tate class to express any
class with a finite tensor cocycle lift by an invariant cocharacter.
