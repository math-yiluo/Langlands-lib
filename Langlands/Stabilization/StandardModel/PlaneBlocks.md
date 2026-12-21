# Determinants and rotations on the orthogonal lines and planes

Arthur, *The Endoscopic Classification of Representations*, §1.4,
p. 35, (1.4.8), describes the centralizer on same-type summands by
orthogonal multiplicity groups with a determinant condition weighted by
the dimensions of the simple summands. Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, §3.4, p. 74,
(3.4.14)–(3.4.16), uses the full product of these orthogonal factors
when every summand has the required type, and reads off the central
relation from the odd multiplicities. The following is a coordinate
calculation for the case of lines and planes in these descriptions.

For a sign datum `D` let $J$ consist of the indices of multiplicity two.
The matrix `multiplicityMatrix D z a i` is defined for $z\in(\mathbf C^\times)^J$
and $a\in D.\mathrm{raw}$. On an isotropic basis of a plane it is

$$
\begin{pmatrix}z_i&0\\0&z_i^{-1}\end{pmatrix}
\begin{pmatrix}0&1\\1&0\end{pmatrix}^{a_i}.
$$

On a line it is $\operatorname{diag}((-1)^{a_i},1)$, using a fixed
auxiliary second coordinate. The `raw` condition imposes the dimension
parity constraint when `D.special` is true. `minusMatrix` is $-I$ on
the original multiplicity space and fixes the auxiliary coordinate.

`PlaneBlocks D ψ` assumes the following description of the actual
unbarred centralizer of the parameter representative.

* Every index is good and has multiplicity one or two.
* The multiplicity matrices give homomorphisms that together embed the
  group topologically in the product of matrix spaces. Their joint range
  is exactly the tuples described above.
* The ambient negative identity is detected by `minusMatrix` at all
  indices, and the fixed dual centre inside the centralizer consists
  only of elements equal to one or minus one.

`PlaneBlocksStatement` derives finiteness of this centre, a surjective
`Determinants` map whose kernel is the identity component, and `Rotations`
identifying that kernel with the image of a continuous injective torus
homomorphism. The determinant of each block reads the corresponding
sign. The rotation with coordinates $z$ has the displayed matrices with
$a=0$, and conjugation inverts precisely the coordinates with bit one.
The statement includes the scalar relation and existence of the negative
identity when the vector of multiplicities modulo two is admissible. It
assumes the block description and makes no assertion of its existence
for an arbitrary parameter.
