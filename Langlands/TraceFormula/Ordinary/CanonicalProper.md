# A proper branch model on outside fixed sections

The splitting and local terms in Arthur, *A stable trace formula I*, §3,
pp. 48–49, and the full twist integral on p. 39 motivate a realization of
the compressed global action by a local product extension. The result
concerns the weight from the normalized chamber operators of a given
factorization. Identifying this realization with a separately specified
local spectral family remains an additional step.

## Compression of the chambers

Let $i$ be a Hilbert space isometry into the space of a chamber operator
family $T$ on $a$. For a Levi subspace $U$ of $a$, `Operators.corner`
uses the fine parabolic chosen in `inducedFamily`, extends the parameter
from $U$ to $a$, and compresses the corresponding operator by $i^*$ and
$i$. Its matrix entries are exactly the induced scalar families on the
embedded vectors. For matrix entries satisfying the family condition, the
weighted limit formula on $U$ therefore gives the compression of the
induced weight.

If each embedded vector remains in the range under all fine chamber
operators near zero, continuity of parameter extension gives the same
property on $U$. Since $ii^*$ is the identity on the range, the compressed
unweighted operators intertwine with the chosen fine operators on that
neighborhood. Together the limit and intertwining properties give
`modelsWeight_corner`.

## Action on the fixed space

Apply this to the inclusion of the outside fixed sections at a selected
spectral label and a relative twist. `canonicalProper` uses the family and
preservation hypotheses above for the normalized operators. It also assumes
closedness of the adelic height domain, compatible quotient measures and a
splitting height section. The weighted action is `fixedOp` with the induced
local weight and the ambient cutoff. `fixedOp_action` represents its action
by the cutoff times the integrated local action, whose matrix entries are
central quotient integrals. The split extension from `FullAction` then
supplies the full representation and its two restrictions. `fixed_integrated`
uses `integral_kernel` to express each matrix entry by the iterated integral
of the bump extension, as required by `ProperModel`.
