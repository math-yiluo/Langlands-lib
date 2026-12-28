# Simple centralizer factors in the plane slots

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 215–216, Lemma 4.6.1, (4.6.2), and Corollary 4.6.2, and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, §5.8, pp. 141–142, Lemma 5.8.1, (5.8.9), separate the centralizer,
parameter and $\mathrm{SL}_2$ factors of the adjoint action.
`SimpleBlocksStatement` gives a blockwise step in this separation. It
assumes `SimpleModelsStatement`, `TriplePairingStatement`,
`ArthurPairingStatement`, `ArthurPowerStatement` and `ArthurTensorStatement`.
The hypotheses `Matched` and `Internal` of `MultiplicityForms` already
provide decompositions into paired simple subspaces. Identifying the blocks
that occur and the standard parameter representations in them is a separate
question.

Let $A,B$ be finite matrix representations of a group $G$ and let $S$ be a
space of matrices with the action $X\mapsto A_g X B_g^t$. A `Split` retains
a direct decomposition of $S$ into simple subspaces $U_k$, with an
intertwining coordinate model $e_k:V_k\to U_k$ as in `SimpleModels`.
For input plane degrees $m,n$, let $j$ run through `ArthurStandard.Slots` and
put $d_j=m+n-2j$. Write $W_d$ for `ArthurPower.Space d`. For arbitrary
complex spaces $R_j$, `Coordinates` gives a linear equivalence

$$
\prod_j\prod_k V_k\otimes (R_j\otimes W_{d_j})
\longrightarrow \prod_j S\otimes (R_j\otimes W_{d_j}).
$$

A pure tensor supported at $(j,k)$ is sent to the tensor supported at $j$
with first entry $e_k x$ viewed in $S$. This allows the parameter space to
vary with $j$, as in the splitting of a signed square. Each plane
representation is simple. If $m=n$, every $d_j+1$ is odd, including when
the equal degrees come from distinct dual legs.

* For `Matched`, the actions of $(A,B)$ and $(C,D)$ have splits with the
  same finite index set. At each index `DualBlock` gives an invariant
  perfect pairing of the coordinate models induced by the given matrix
  form $b$. For any perfect pairing of finite-dimensional parameter
  spaces and any $d$, the three factors carry the perfect product pairing
  of `TriplePairing`. It is preserved under simultaneous action of $G$,
  paired parameter operators and the same element of $\mathrm{SL}_2$.
* For `Internal`, one split carries an involution of the index set with
  `DualBlock` between partners. At a fixed index, `FixedBlock` gives the
  symmetry $\varepsilon$ of $b$ on the coordinate model. If the parameter
  pairing has symmetry $\delta$, the product pairing has symmetry
  $\varepsilon\delta(-1)^d$.
