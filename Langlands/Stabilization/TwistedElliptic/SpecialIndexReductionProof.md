# Component transport for the special index

`specialIndexReduction` proves the [reduction](SpecialIndexReduction.md)
of the four claims of [`SpecialIndexStatement`](SpecialIndex.md). Finiteness
and both component bijections hold without any transport hypothesis. The
comparison on relative class groups uses `InnerCorrectionStatement`,
`TorusResolution.InducedTransportStatement` and `InnerHomotopyStatement`.

Throughout, `X : SpecialData D` sits at the twisted point $q$,
$I_q$ is `L.I q`, and $y\cdot q$ denotes twisted conjugation
`(geomChart L.twist).conj y q`, which is $y^{-1}\,q\,\theta(y)$ in
coordinates (`conj_eq`).

## Group theory

`classes_equiv` is the common form of the comparisons in claims 3 and 4.
Let $I\subset U$ and $I'\subset V$ be subgroups, $T$ a set with an
injection into $I\backslash U$, $P'$ a predicate on $V$ and $f:U\to V$ a map
with
$$f(x')f(x)^{-1}\in I'\iff x'x^{-1}\in I .$$
If every element of $T$ has a representative $x$ with $P'(f(x))$, and every
$y$ with $P'(y)$ equals $f(x)$ for a representative $x$ of some element of
$T$, then $T$ is in bijection with the cosets $I'y$ having a
representative with $P'$ (`ComponentCount.Classes I' P'`), compatibly with
$I x\mapsto I'f(x)$.

## Elementary facts on $I_q$

- The private lemma `mem_I` in [PrenormTransport](PrenormTransport.md)
  and `conj_eq_iff` restate membership in $I_q$ and in the
  stabilizer of $q$ through the rational points of the closure over $\bar F$.
- `conj_of_mem_I` uses the inclusion in `stableCentralizer` to show that
  elements of $I_q$ fix $q$.
- `normalizes` deduces from `PrenormTransport.I_conj` that each element
  fixing $q$ normalizes $I_q$.
- For two special pairs over $q$ with cochains $a$ and $b$,
  `LPair.cochain_ratio_mem_I_of_special` from
  [`SpecialPrenormReduction`](SpecialPrenormReduction.md) applied to
  [`specialCentre`](SpecialCentreProof.md) gives
  $b_\sigma a_\sigma^{-1}\in I_q$ for every $\sigma$. This is the cochain
  comparison in Labesse, *Stable twisted trace formula, elliptic terms*
  (2004), Lemma III.4.4, p. 504.

## Finiteness

`components_finite` sends a component to the coset of a chosen
representative in $I_q\backslash\mathrm{Stab}(q)$, computed in the rational
points over $\bar F$. The map is injective, and the target is finite by the
last conjunct of `stableCentralizer`, which gives $0<\iota$
(`finite_index`).

## Transport by $I_q$

For $t\in I_q$, `identifies_of_mem` shows `D.Identifies q q t` with the
special pair $A$ carried by `X.special` used twice. Here $t$ fixes $q$, and
$\sigma(t)^{-1}\in I_q$ by `StableModel.smul_mem` with `X.model`. Since $A$ is
special, conjugation by $a_\sigma$ agrees on $I_q$ with conjugation by some
$c\in I_q$, so
$$t\,a_\sigma\,\sigma(t)^{-1}a_\sigma^{-1}=t\,c\,\sigma(t)^{-1}c^{-1}\in I_q .$$

The proof of [`transports_of_mem`](StableSelfTransport.md) uses this
identification to compare every corrected alignment with the one whose
four torus maps are identities. This is where the three transport
hypotheses enter.

## Conjugation of fixed components

`compares` applies `classes_equiv` to $x\mapsto y^{-1}xy$ for a given
identification $y$ from $q$ to $r$. The coset condition follows from
`PrenormTransport.I_conj`. For a self-identification $x$ of $q$, compose
$y^{-1}$, $x$, and $y$ in that order to get a self-identification of $r$.
Conversely, $x'$ at $r$ gives $y x' y^{-1}$ at $q$. These composites use
`TwistedInnerForm.Identifies.symm` and `TwistedInnerForm.Identifies.trans`.
The latter takes the cochain ratio lemma to reconcile the two choices of
special pair at the intermediate point.

## Testing a fixed component with one special pair

Fix a special pair $A$ at $q$ with cochain $a$. By `identifies_self_iff`,
an element $z$ fixing $q$ satisfies `D.Identifies q q z` exactly when
$z\,a_\sigma\,\sigma(z)^{-1}a_\sigma^{-1}\in I_q$ for every $\sigma$.
Given witnesses $A_1,B_1$ with cochains $a^{(1)},b^{(1)}$,
$$z\,a_\sigma\,\sigma(z)^{-1}a_\sigma^{-1}
 =z\bigl(b^{(1)}_\sigma a_\sigma^{-1}\bigr)^{-1}z^{-1}\cdot
  z\,b^{(1)}_\sigma\,\sigma(z)^{-1}\bigl(a^{(1)}_\sigma\bigr)^{-1}\cdot
  a^{(1)}_\sigma a_\sigma^{-1},$$
where the middle factor lies in $I_q$ by assumption and the outer ones by
the cochain ratio lemma and `normalizes`. For the converse both witnesses
can be taken equal to $A$.

## Comparison with the rational centralizer

Let $p$ be a rational point, $\psi$ the group isomorphism of `D`, and $w$ a
special prenorm witness. Thus `D.translate w (geometricPoint p) = q` and the
translated cochain $w\,u_\sigma\,\sigma(w)^{-1}$ is the cochain of a special
pair $A$ at $q$. Write $f(x)=\mathrm{Int}(w)\psi(x)=w\,\psi(x)\,w^{-1}$.

- `stable_iff_I` shows that $f$ carries the geometric stable centralizer
  of $p\theta$ onto $I_q$, by `PrenormTransport.I_phi` and
  `PrenormTransport.I_conj`.
- `full_iff_conj` shows that $f$ carries the full geometric centralizer onto
  the stabilizer of $q$, by `StableIndexCount.mem_geomFull_iff`,
  `PrenormTransport.phi_endpoint` and `PrenormTransport.phi_injective`.
- `defect_eq` uses `TwistedInnerForm.group_descent` and the given translated
  cochain to obtain
  $$f(x)\,a_\sigma\,\sigma(f(x))^{-1}a_\sigma^{-1}=f(x\,\sigma(x)^{-1}).$$

`compares_rational` applies `classes_equiv` to $\mathrm{Int}(w)\psi$ with
the fixed components of `StableIndex` as $T$. A fixed component has a
representative in the full centralizer whose boundary lies in the stable
centralizer, so its image satisfies the criterion of `identifies_self_iff`.
Conversely, for $y$ with `D.Identifies q q y`, the preimage
$x=\psi^{-1}(w^{-1}yw)$ lies in the full centralizer and its boundary lies
in the stable centralizer by `defect_eq`. Its coset is then fixed by
`StableIndexCount.transporter_of_rel`.

## Assembly

`specialIndexReduction` combines `components_finite`, `transports_of_mem`
with `identifies_of_mem`, `compares` and `compares_rational`. The result is
the implication `SpecialIndexReductionStatement`.
