# The positive root of the exceptional block

`RankOneBlock.base` is the maximal torus with its positive system
for Arthur, *The Endoscopic Classification of Representations*, §4.1,
p. 167, (4.1.5), and §4.5, pp. 207–209, (4.5.11)–(4.5.13), and
Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135,
(5.7.12)–(5.7.15). The calculation here derives the root for the two
lattices of `RankOneBlock` from the polynomial tangent definition
`IsRoot`. Maximality is `torus_maximal` in `RankOneNormalizer`.

**Uniqueness.** The four coordinate derivatives detect any nonzero
tangent vector. If all four vanished, differentiate the reconstruction
equation $P_{ij}(A,D,B,C)=A^m x_{ij}$ at the identity. On the left the
derivative is zero by polynomial substitution. On the right $A=1$ and
$dA=0$, so every entry of the tangent vector is zero. Now conjugation
by $\operatorname{diag}(t,t^{-1})$ preserves $A,D$ and scales $B,C$ by
$t^2,t^{-2}$ respectively. On a root vector at least one derivative is
nonzero. The corresponding factor must equal $(t^e)^{\alpha}$ by
`slope_conjugate`. Setting $t=2$ and using strict monotonicity of
integer powers of $2$ shows that the only possible positive exponent
is $3-e$.

**Existence.** On the upper unipotent line with upper entry $z$, the
readouts are $1,1,z,0$. The reconstruction equations give a polynomial
path in the image. Its degree-one coefficient `raising` is tangent and
nonzero because the third readout has derivative one. Taking first
coefficients in the conjugation identity for this line gives weight
$t^2$. Every torus coordinate is $t^e$ for some $t$, and
$(t^e)^{3-e}=t^2$ for $e=1,2$. Thus $3-e$ is a root. In rank one the
vector $1$ avoids every nonzero root hyperplane and selects precisely
this singleton as the positive system.
