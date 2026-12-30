# Parameters of geometric L-pairs

`mwAssociation` proves `MWAssociationStatement`. For a fixed frame and twisted
inner form over a number field, each geometric L-pair has an associated positive
parameter. For any such choices the parameters are Weyl conjugate exactly when
the L-pairs are equivalent.

The parameter and the chamber convention come from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1–2, pp. 749–756.
The construction adapts the comparison in VII.1.2 to the geometric pairs and
equivalence of Labesse, *Stable twisted trace formula: elliptic terms*, III.3.2 and III.3.5,
pp. 501–502. The proof needs the pair's descent equation and central defect
without any assumption that the pair is a prenorm of a rational point.

## Transport in the framed torus

Write $n\cdot q=nq\theta(n)^{-1}$ for left twisted transport. This is
`(geomChart L.twist).conj n⁻¹ q` in Lean. Write $H_q$ for the points of the
connected centralizer, $I_q$ for Labesse's stable centralizer, and $[q]$ for
the coinvariant of a point of the framed torus.

Given $x\cdot q=r$ with both points in the torus, `correct` produces a
normalizer lift $n$ preserving the induced chambers with $nx^{-1}\in H_r$.
First `AmbientTori.carries_conjugate` aligns the tori by a correction in
$I_r$. By `StableGroupTransport.stable_points_product` this correction splits
as a fixed central element times an element of $H_r$. Removing the central
factor leaves the Weyl action unchanged. Now the chamber adjustment in
`Frame.Geometry` uses a normalizer in $H_r$. For any normalizer lift taking
$q$ to $r$, its Weyl element takes $[q]$ to $[r]$ by `on_coord`. Indeed, the
lift differs from a twist-fixed lift by a torus element, which changes the
result of twisted transport by a torus coboundary.

Two further consequences are useful. A normalizer lift in $I_r$ induces an
element of the local Weyl group, by the same central factor removal. Also, a
torus element fixing $r$ belongs to $I_r$ (`torus_stable`). For the latter,
apply the preserved-pair lemma `fixed_mem_of_pair` of `EllipticResolutionProof`
to the stable subgroup. It contains the fixed center, and every fixed
cocharacter factors through the neutral component of the fixed group because
its source is a split torus.

## Constructing the positive parameter

Conjugate a preserved Borel pair of $X$ to the framed pair, putting
$q=x\cdot X.\mathrm{point}$ in the framed torus. Take $\mu=[q]$ and set
$f_\sigma=x a_\sigma\sigma(x)^{-1}$. The descent equation gives
$f_\sigma\cdot\sigma(q)=z_\sigma q$. The central translate has the same
connected centralizer as $q$. The preceding correction yields lifts $n_\sigma$
with $d_\sigma=n_\sigma f_\sigma^{-1}\in H_q$. Their Weyl elements
$\omega_\sigma$ satisfy the required equation on $\mu$ by `on_coord`. They
align the chambers at $\sigma(q)$ and $q$, giving positivity by
`Raw.positive_iff`. Rationality of the framed Borel gives the `Based`
condition for these particular lifts.

The lifts need no continuity assumption. Both $f_\sigma$ and $\sigma(q)$ are
locally constant. Where they agree for two indices, the quotient of the lifts
belongs to $H_q$. Uniqueness of the chamber-preserving element in a local
Weyl coset (`Aligned.unique`) gives equality of the Weyl elements.

The defect $\delta=f_\sigma\sigma(f_\tau)f_{\sigma\tau}^{-1}$ is central
by the L-pair defect equation. In `weyl_cocycle` the identity

$$
n_\sigma\sigma(n_\tau)n_{\sigma\tau}^{-1}\delta^{-1}
=\bigl(n_\sigma\sigma(d_\tau)n_\sigma^{-1}\bigr)d_\sigma d_{\sigma\tau}^{-1}
$$

puts the left side in $H_q$. Its Weyl action is the discrepancy in the
cocycle law since the central factor acts trivially. Both composites align
the chambers, so uniqueness gives the cocycle law.

## Comparing two choices

Use coordinates $x,y$ for $X,Y$ with points $q,r$, cochains $f,g$ and
associated lifts $n_\sigma,m_\sigma$. In `equivalent_iff` the Labesse
transporter $s$ becomes $t=ys^{-1}x^{-1}$, with $t\cdot q=r$. Inverting
and transporting the discrepancy gives the condition

$$
D=t f_\sigma (g_\sigma\sigma(t))^{-1}\in I_r
$$

for every $\sigma$. A corrected transporter $k$ with $e=kt^{-1}\in H_r$
gives the equivalent test $k n_\sigma(m_\sigma\sigma(k))^{-1}\in I_r$.
Indeed, writing $d=n_\sigma f_\sigma^{-1}$ and $d'=m_\sigma g_\sigma^{-1}$,
`corrected_iff` factors the new discrepancy as

$$
(kdk^{-1})e D(d')^{-1}(m_\sigma\sigma(e^{-1})m_\sigma^{-1}).
$$

All factors outside $D$ belong to $H_r$, which lies in $I_r$.

For equivalent pairs choose $k$ by `correct`. The discrepancy induces a local
Weyl element. The two composites align the same chambers, so `Aligned.unique`
gives the intertwining of the parameter actions. The coordinates match by
`on_coord`.

Conversely, lift a conjugating Weyl element to $k$ taking $q$ to $r$ by
`Frame.lift`. Intertwining makes the discrepancy act trivially on the
coinvariant torus, hence it lies in the framed torus by faithfulness. Both
composites carry $\sigma(q)$ to $z_\sigma r$, so the discrepancy fixes $r$.
Thus `torus_stable` puts it in $I_r$. Apply the equivalent test with $t=k$
and undo the change of coordinates.
