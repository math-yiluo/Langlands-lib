# Quotient points and local cosets

The [adelic comparison](AdelicComparisonReduction.md) uses a single
scheme $Q$ to describe both the original homogeneous space and its
connected enlargement. For a homomorphism $i:I\to G$, `Presentation i r`
requires that $r:G\to Q$ admit fppf local lifts of every point and that,
on every test scheme $U$,

$$
r(x)=r(y)\quad\Longleftrightarrow\quad xy^{-1}\in i(I(U)).
$$

## The common scheme

For an `AdelicPair` with enlarged stabilizer $a:A\to H$,
`exists_presentation` applies `smoothSubgroupQuotientExistence` to this
smooth closed subgroup. Precomposing the quotient map by inversion on
$H$ gives $q:H\to Q$ with the displayed fibre convention. Pulling back
the smooth surjection gives a cover on which to lift a point, and
inverting the lift gives a lift for $q$.

`restrict_presentation` proves that $r=q\circ j$, with $j:G\to H$,
presents the quotient for $i$. The restriction property of the pair gives
the fibre criterion. To lift a point, first lift it locally to $H$ and
then pull back the fppf multiplication map $Z\times G\to H$. The resulting
lift has the form $z(t)j(g)$. The image of $Z$ lies in $a(A)$, so $j(g)$
has the same image under $q$. The two covers compose to give a local
lift $g$ for $r$.

## Sections as fibres

Write $D=\mathbb A_F$ and $B=\bar F\otimes_F D$. For `AdelicCoset i`
data $c$ and $d\in Q(D)$, `HasValue r c d` means that for every
$u:U\to\operatorname{Spec}D$ a point $x\in G(U)$ belongs to the sections
of $c$ over $u$ exactly when $r(x)=d\circ u$.

* `Presentation.exists_value` takes a local section $y$ over a cover
  $v$. Two pullbacks of $y$ over the same base map are sections of the
  same coset. Their images under $r$ agree by the fibre criterion.
  Thus [`over_desc`](GeomAdelicDescent.md) descends $r(y)$ to $d$.
  Pulling $v$ back along any $u$ reduces the section test to comparison
  with $y$. Equality descends by cancellation of the cover, and membership
  descends by the descent axiom of $c$.
* `Presentation.exists_coset` starts with $d$ and takes the fibres of
  $r$ as the sections. Local lifting supplies a section on a cover,
  the fibre criterion gives the coset axiom, and equality can again
  be checked after the cover.
* `Presentation.exists_representative` uses the same construction over
  $B$. For a connected reductive closed subgroup,
  [`GeomAdelicTorsorStatement`](GeomAdelicTorsor.md) then supplies a
  global representative of the fibre.

Finally `presents_iff_value` translates the representative condition
`P.Presents c x` for $x\in H(B)$ into $d\circ\pi=q(x)$, where $\pi$ is
scalar extension. In the forward direction, pull a local section of $c$
back to a cover of $\operatorname{Spec}B$, use the condition there and
cancel that cover. Conversely, pull the equality back to any geometric
test scheme and apply `HasValue` and the fibre criterion for $q$.
