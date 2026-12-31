# Splitting covers and packets of semistandard discrete-series induction

Fix a connected reductive group over a nonarchimedean local field, a maximal
split torus, a generic cocharacter and a special vertex compact open subgroup
$K$ giving the minimal Iwasawa decomposition. Use the chosen split component
of each semistandard Levi, the quotient Haar measure normalized by the image
of the compact trace, the compact pictures at $K$ and the modular
normalization `rationalSemistandardModularNormalization`.

`WeylSplittingStatement` includes existence of Weyl comparison data. For
any such data and any parabolic with a discrete-series unitary twist orbit,
choose compact lifts of the relative Weyl classes simultaneously for all
representatives $A$ in that orbit. The normalized induction is nonzero and
admissible, and $A$ is unitarizable. Its stabilizer $W$ has the group law
induced by normalizer multiplication. For every positive invariant form on
$A$ there is a projective isometric action $U$ of $W$ on the induction.
The operators are self-intertwining equivalences. Their coefficient tensor
actions implement the actual Fourier comparisons followed by transport
back to $A$.

`HasSplittingBasis` describes the further conclusions for this action.
Write $R$ for the quotient by the subgroup acting by scalars. There are
sections $t$ of $W\to R$ preserving the identity. For each such section the
operators $U(t(r))$ are linearly independent. Their multiplier in the
convention

$$U(t(rs))=\eta(r,s)U(t(r))U(t(s))$$

admits a finite central splitting cover. For every such cover $p:E\to R$
in the universe of $W$, with splitting function $\xi$, the operators

$$D(e)=\xi(e)^{-1}U(t(p(e)))$$

form a representation satisfying `SmoothBasis`. They extend isometrically
to the Hilbert completion and there satisfy `IntertwiningBasis`. In
particular these two actions span the respective commutants, with the
identity outside the span of operators over nonidentity cosets. The kernel
acts through the inverse of $\chi=\xi|_{\ker p}$. The Hilbert action
admits a `Packet` indexed by irreducible classes of $E$ with kernel
character $\chi$. The resulting unitary classes are pairwise distinct
and inherit every subgroup character acting by scalars on the completed
induction.

This internal application combines `WeylCommutantStatement` and
`WeylStabilizerDimensionStatement` with `WeylBasisStatement`,
`SmoothBasisStatement` and `PacketStatement`. The sections are set-theoretic.
The assertion does not require a subgroup complement to the scalar subgroup.
