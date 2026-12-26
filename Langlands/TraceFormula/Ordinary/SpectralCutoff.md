# Compactness from finite spectral windows

Let $V_s$ be pairwise orthogonal complex subspaces of a Hilbert space $E$,
indexed by $s\in\mathbb C$. `blockWindow V L` is their algebraic sum over
$|s|\le L$. Suppose these windows are finite-dimensional for $L\ge 1$.
Consider bounded linear maps $T,B$ from a complex normed space into $E$.
Assume that $Ty$ belongs to the closed span of the blocks for every $y$ and
that, for every $v\in V_s$,
$$
  \langle v,By\rangle=s\langle v,Ty\rangle.
$$
Then `compact_of_finite_blockWindows` proves that $T$ is compact. The
motivation is the elliptic test identity for smooth eigenrows, where $T$
is an integrated test and $B$ is obtained by differentiating the test.
The result requires no growth bound on the window dimensions.

The basic estimate `norm_le_of_block_contraction` compares two vectors
$x,z$ satisfying $\langle v,x\rangle=a_s\langle v,z\rangle$ with
$|a_s|\le 1$ for $v\in V_s$. For a finite sum of such vectors $v_s$,
replace $v_s$ by $\overline{a_s}v_s$. Orthogonality bounds the norm of the
new sum by that of the old sum. Cauchy–Schwarz and passage to the closure
bound $|\langle v,x\rangle|$ by $\|v\|\|z\|$ throughout the closed span.
Taking $v=x$ in this span gives $\|x\|\le\|z\|$.

For the orthogonal projection $P_L$ onto the window, apply this comparison
to $L(Ty-P_LTy)$ and $By$. The multiplier is zero in the window and $L/s$
outside it. Thus `blockWindow_error` gives
$L\|Ty-P_LTy\|\le\|By\|$ for $L>0$. Given $\varepsilon>0$, the choice
$L=\max(1,2\|B\|/\varepsilon)$ bounds the operator norm error by
$\varepsilon/2$. Each approximant factors through a finite-dimensional
space, and the compact operators are norm closed.
