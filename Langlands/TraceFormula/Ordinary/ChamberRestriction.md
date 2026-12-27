# Restricting chamber operators to the outside fixed space

Arthur, *A Stable Trace Formula I*, §3, pp. 48–49, separates the
normalized intertwining operators at the selected places from the
outside factors in (3.14). The following criterion for comparing the
resulting weights is derived from the chamber sum construction. It
requires an identification at the level of unweighted operators.

## A weak limit on the smaller parameter space

Let $R$ be a root set, $a$ a Levi space and $U$ in `leviSpaces R a`.
Let $T$ be operators on a complex Hilbert space $H$ indexed by fine
chambers for $a$ and real dual parameters. Assume each matrix coefficient
is a smooth family with the wall identities (`IsFamily`). Let $i$ be a
linear isometry of a complex inner product space $V$ into $H$.

`ModelsWeight R U T i A` asks for operators $J$ on $V$ indexed by the
coarser chambers and parameters on $U$, satisfying two conditions.

* The chamber sums `cM` of the matrix coefficients of $J$ tend off the
  walls to the corresponding coefficients of $A$ at zero.
* For each $y$ and all parameters $\Lambda$ sufficiently near zero,
  each coarser chamber $Q$ admits a fine extension $Q'\supseteq Q$ with
  $T_{Q'}(\operatorname{extendParam}(\Lambda))iy=iJ_Q(\Lambda)y$.
  The parameter extends by orthogonal projection onto $U$.

When $V$ is complete and the coefficients of $J$ are themselves smooth
families with the wall identities, `modelsWeight_of_family` obtains the
first condition for the self-induced operator from `self_limit`.

`ModelsWeight.inner` proves

$$
 \langle iz, T.\mathrm{induced}(R,U)iy\rangle=\langle z,Ay\rangle.
$$

The left side is the limit of the chamber sum of the induced scalar
family by `inner_induced` and `induced_limit`. Independence of the
fine extension allows the one supplied by the second condition, term
by term. The isometry then identifies the finite sums near zero.
Uniqueness of the limit gives the formula.

## Intermediate Levi

For $M\le K\le N$, `fixed_weight` takes the roots of the subsystem for
$N$, $a=\mathfrak a_M$, $U=\mathfrak a_K$, and $i$ from a fixed space
model of the selected sections. The two subsystem calculations and the
reverse inclusion of the parameter spaces give the required Levi space
membership. Applying the preceding identity to `normalized` gives the
matrix coefficients of `localWeights` on the embedded space under the
stated family and local weight hypotheses.
