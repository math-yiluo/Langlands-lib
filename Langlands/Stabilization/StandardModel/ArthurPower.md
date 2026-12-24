# The symmetric powers of the Arthur plane

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 215–216, (4.6.2)–(4.6.4), uses the irreducible representations of
$\mathrm{SL}_2(\mathbb C)$ and their parity. Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, arXiv v5, §5.8,
pp. 141–142, (5.8.9), uses the same factors. `ArthurPowerStatement`
gives the symmetric power facts for the concrete `GlobalGL.arthurHom`
of `Langlands.Endoscopy.Parameter.BlockRealization`.

For a nonnegative degree $m$, the representation `rep m` has dimension
$m+1$. Write $v_m(p,q)$ for `power m p q`, the coefficient vector of
$(p+qX)^m$ in increasing degree. The assertions are as follows.

* The vectors $v_m(1,t)$ for $t\in\mathbb C$ span the whole space.
* The matrix at $b\in\mathrm{SL}_2(\mathbb C)$ takes $v_m(p,q)$ to the
  pure power of the column $b(p,q)^t$.
* `SimpleFactor (rep m)` holds, so the only invariant complex subspaces
  are zero and the whole space.
* The central element $-I$ acts by $(-1)^m I$. Its action is trivial
  exactly in odd dimension.

These facts concern each symmetric power individually. The decomposition
of tensor products is a further step in the application to the adjoint action.
