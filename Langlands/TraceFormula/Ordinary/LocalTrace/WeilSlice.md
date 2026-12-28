# A quotient measure from a set of unit fiber mass

Let $G$ be a measurable group with jointly measurable multiplication and
measurable inversion. Let $M$ be a subgroup with its induced measurable
space and measurable translations. Let $\mu$ on $G$ and $\nu$ on $M$ be
σ-finite measures, respectively right invariant and left invariant. Suppose
$B\subset G$ is measurable and
\[
  \nu\{t\in M\mid y t^{-1}\in B\}=1 \quad(y\in G).
\]
For the projection $p:G\to G/M$, `sliceMeasure` is $p_*(\mu|_B)$.
`integral_sliceMeasure` proves that for any $\mu$-integrable complex $\varphi$,
\[
  \int_G\varphi\,d\mu=
  \int_{G/M}\int_M\varphi(s(q)t)\,d\nu(t)\,d(p_*(\mu|_B))(q),
\]
where $s(q)$ is the chosen coset representative. This gives a construction
for the convention of `SLTwo.IsWeilQuotient`. The hypotheses concern whole
fibers, so a set $B$ can contain many representatives of a single coset.

The proof of `map_mul_slice` pushes $(\mu|_B)\times\nu$ forward by
$(x,t)\mapsto xt$. For a measurable set $A$, right invariance turns the
condition $x\in B,xt\in A$ into $yt^{-1}\in B,y\in A$. Tonelli and the
unit fiber mass hypothesis give $\mu(A)$.

For a measurable version of $\varphi$, Fubini now gives the repeated
integral. Left invariance of $\nu$ makes the inner integral independent of
the representative. Its pullback to $G$ is measurable, and hence it is
measurable on the quotient. To return to the original function, take a
measurable $\mu$-null set covering the exceptional set. The $\nu$-mass of its
fiber is likewise measurable on the quotient and independent of the
representative. By `map_mul_slice` and Fubini this mass vanishes almost
everywhere. The two versions therefore give the same inner integral on
almost every coset. This argument requires no measurable section.
