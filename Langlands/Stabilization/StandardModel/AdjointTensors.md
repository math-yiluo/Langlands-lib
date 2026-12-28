# Refinement of adjoint blocks into three tensor factors

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 215–216, Lemma 4.6.1, (4.6.2)–(4.6.3), and Corollary 4.6.2, and
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv v5, §5.8, pp. 141–142, Lemma 5.8.1, (5.8.9), decompose
the adjoint action into $\lambda_\kappa\otimes\sigma_\kappa\otimes
\nu_\kappa$. `AdjointTensorsStatement` gives the refinement step from
coordinates with unsplit multiplicity spaces. The coefficient labels and
the block coordinates are inputs. Identifying the standard parameter
representations and verifying the initial coordinates for each dual group
are separate from this step.

## Data and normalization

For a `ParameterImage` $\psi$ with source $P\times\mathrm{SL}_2$, write
$G=\psi.\mathrm{centralizer}$. The adjoint action in the statement is
conjugation by $s\psi(t,g)$ for $s\in G$, $t\in P$, $g\in\mathrm{SL}_2$.
`Parametrizes` requires an injective complex linear map with image exactly
the curve tangent space of the dual group.

The finite family of blocks has an involution $r$. A cell $C_i$ has
matrix space $S_i$ with two multiplicity legs $a,b$. Their slot actions
are continuous, with the `Ready` splitting and pairing properties from
`MultiplicityBlocksStatement`. The cells satisfy `Fixed` at the fixed
indices and `Matched` at the other indices as in `MultiplicityFamily`.
A `Label` $B_i$ gives a finite-dimensional complex representation $\sigma_i$
of $P$ on $V_i$ and a Clebsch–Gordan slot $0\le j\le\min(m,n)$ with
power $q=(m-j)+(n-j)$. The corresponding plane representation is
$\operatorname{Sym}^q(\mathbb C^2)$ in the `ArthurPower` coordinates.

In the input parametrization the $i$-th block is
$S_i\otimes(V_i\otimes\operatorname{Sym}^q)$. On pure tensors `BlockAction`
requires the three actions
$$
 X\longmapsto A_a(s)X A_b(s)^t,\qquad \sigma_i(t),\qquad \nu_q(g).
$$
`Paired` requires equal powers and a perfect invariant complex bilinear
pairing of the parameter representations at $i,r(i)$. For $r(i)=i$,
`Polarized` also requires an invariant perfect form of symmetry $\epsilon$
with $s(a)s(b)\epsilon(-1)^q=1$, using the leg signs of `MultiplicityBlocks`.
This sign condition is used for symmetry at fixed summands.

## Conclusion

Assuming the stated multiplicity, pairing and plane results, split each
$S_i$ into simple matrix models indexed by $K_i$. The new parametrization
has the same tangent image. `Refines` identifies a pure tensor in $(i,k)$
by the inclusion of its multiplicity vector into $S_i$, with both other
factors unchanged. `TensorAction` gives the tensor action on every vector
of each summand. The centralizer representations are simple and continuous,
the plane representations are simple, and $m=n$ implies odd dimension
$q+1$. This covers diagonal labels whenever their input degrees agree.
No simplicity is required of $\sigma_i$.

The involution on the sum of the $K_i$ lies over $r$. `Duality` gives
invariant perfect pairings of the full tensor summands with their partners,
and invariant perfect symmetric forms on the summands fixed by this
involution. In particular the two partner representations are dual.
