# Proof of the finite range criterion

Write $U(f)$ for the integrated operator and $\pi$ for the group action.
For each $x$ and $k$, left invariance gives

$$
 \pi(k)U(f)x=\int f(k^{-1}y)\pi(y)x\,dy.
$$

The integrand is integrable by translating $y\mapsto f(y)\pi(y)x$ and
applying the bounded map $\pi(k)$. Moving a finite linear combination
under the integral shows that every linear relation between left
translates of $f$ holds on the corresponding translates of $U(f)x$.
This is membership in `SelectedTrace.translateSpace`.

Let $b$ be the Hecke bound. Invariance of $f$ by its finite level puts
$U(f)x$ in the fixed space $V$. The latter is closed as an intersection
of equalizers of continuous maps. The infinite adelic action on $V$ is
jointly continuous by restriction. Extend a continuous linear functional
$\ell$ on $V$ to the full space by composing with orthogonal projection.
The translation relations and `SelectedTrace.translateSpace_profile`
then put

$$
 k\longmapsto\ell(\pi(k)U(f)x)
$$

in the coefficient space of $b$ for every $\ell$. Only the two left
conditions on the bound enter the proof.

Apply `SelectedTrace.profile_intertwiners` to the restricted action and
this coefficient space. It gives a single continuous finite-dimensional
matrix representation and a vector $w$ in its space such that every
output above is $T(w)$ for some intertwiner into $V$. The space of
intertwiners is finite dimensional by admissibility at this level.
The range of evaluation at $w$ followed by inclusion in the original
space therefore gives the required common subspace.
