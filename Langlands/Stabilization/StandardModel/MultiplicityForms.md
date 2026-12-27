# The forms on the simple multiplicity factors

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 213–215, especially (4.6.2), and Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §5.8, pp. 140–142,
especially (5.8.9), use an involution on adjoint summands which realizes
duality. `MultiplicityFormsStatement` derives the multiplicity part of
this involution for the shapes of tensors in `StandardBlocks`. Its
inputs are `DualSplittingStatement`, `MultiplicitySplittingStatement`,
`MultiplicityDualityStatement` and `TensorDualityStatement`.

Take finite-dimensional complex matrix representations $A,B,C,D$ of one
group. The action on a rectangle is $X\mapsto A_g X B_g^t$. Each pair of
representations acting on a rectangle must have joint image closed under
conjugate transpose. `Dual A C P` means that $P$ is invertible and
$A_g^t P C_g=P$ for every $g$. In the formulas below write
$$b_{P,Q}(X,Y)=\operatorname{tr}(X^t P Y Q^t).$$

`Matched` asserts invariance on the full ambient spaces and internal
decompositions on the indicated subspace for the two actions, indexed by
one finite set, with perfect pairings at corresponding indices. `Internal`
asserts invariance and a symmetry factor on the ambient space and gives
an involution on a simple decomposition of the indicated subspace with
perfect pairings between partners. Invariance here is simultaneous
invariance under the given group, so the partners carry contragredient
representations.

* For the two rectangles with actions $(A,B)$ and $(C,D)$, duality of
  $A,C$ via $P$ and $B,D$ via $Q$ gives `Matched` with $b_{P,Q}$. For a
  single rectangle whose legs are separately self-dual with
  $P^t=\epsilon P$ and $Q^t=\delta Q$, one gets `Internal` with symmetry
  factor $\epsilon\delta$.
* For $\eta^2=1$, the subspace $X^t=\eta X$ has `Matched` for the
  actions $(A,A)$ and $(C,C)$ with $b_{P,P}$. In the self-dual case
  with $P^t=\epsilon P$ and $\epsilon^2=1$ it has `Internal` with
  symmetry factor $1$, including for the alternating subspace.
* If $A$ and $B$ have the same dimension in common coordinates and
  are dual via $P$, their rectangle has `Internal` with the symmetric
  pairing $b_{P,P^t}(X,Y^t)$. Here duality exchanges the legs.

These conclusions apply in the supplied coordinates. Verifying joint
closure and the leg pairings for a given centralizer is separate.
