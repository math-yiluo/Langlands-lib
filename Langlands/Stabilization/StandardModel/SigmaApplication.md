# Coefficients on the barred parameter centralizer

This module specializes the comparison to a matrix `ParameterImage` with
parameter $\psi$ in an ordinary dual group. The source formulas are in
Arthur, *The Endoscopic Classification of Representations*, §1.4 p. 32,
§4.1 pp. 168–169 (4.1.10)–(4.1.11), §4.3 p. 191 (4.3.9), §4.4 p. 198
(4.4.11), and §4.5 p. 200, following (4.5.2)–(4.5.3). For Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
arXiv v5, see §5.1 pp. 101–103 (5.1.7)–(5.1.9), (5.1.13), §5.5 p. 121
(5.5.21), §5.6 p. 129 (5.6.30), and the comparison in §5.7 p. 130.
Arthur's twisted general linear bitorsor on p. 183 is a different case.

## From the parameter to its components

Write $H=S_\psi=C_{\widehat G}(\operatorname{im}\psi)$ and
$Z=Z(\widehat G)^\Gamma$. The latter is `Coefficient.fixedG L.untwisted`.
The projection of the parameter to the Weil group makes $Z$ commute with
its image, and $Z$ commutes with the dual group. Thus $Z$ is central in
$H$. When $H$ is algebraic, so is $Z$. Indeed, within $H$ it is cut out by
commutation with the matrix coordinates of every element of the L-group.
The proof tests these equations entry by entry as polynomials in a variable
matrix. These arguments give `fixed_le`, `scalars_central` and
`fixed_algebraic` in the `ParameterImage` namespace.

For $H$ reductive, `ParameterImage.barred` applies `CentralQuotientRealizations`
to this subgroup. For **any** resulting presentation $B$ with quotient
$q:H\to K$, `projection_kernel` identifies $\ker q$ with `ψ.scalars`.
Consequently `ParameterImage.barredEquiv` transports `Barred.componentEquiv`
to the component group defined from the parameter,

$$
  \mathcal S_\psi=H/(H^0 Z)\simeq K/K^0,\qquad [g]\longmapsto [q(g)].
$$

`barredEquiv_proj` verifies this formula, including for the distinguished
parameter element. `Barred.component x` uses a representative of $x$ in $K$.
`mem_component_iff` proves that its elements in $K$ are precisely the points
mapping to $x$, using the quotient criterion $y/g\in K^0$. The set is stable
under left translation by $K^0$ by `component_union`.

## The two coefficients

Given `h : SigmaStatement`, `h.constants` denotes the unique family whose
laws `constants_spec` extracts. `Barred.sigmaPsi` evaluates such a family
on $K^0$. The enumeration assertion of `h` provides a Weyl set and an
elliptic transversal over the same component. Using the notation of
`SigmaStatement` and `SigmaData`, `Barred.iPsi` and `Barred.ePsi` are

$$
 i_\psi(x)=\frac1{|W^0_\psi|}\sum_{w\in W_{\psi,\mathrm{reg}}(x)}
   \frac{\operatorname{sgn}^0_\psi(w)}{|\det(w-1)|},\qquad
 e_\psi(x)=\sum_{s\in E_{\psi,\mathrm{ell}}(x)}
   \frac{\sigma(K_s^0)}{|\pi_0(K_s)|}.
$$

The full Weyl set of a single component has size $|W^0_\psi|$. The Weyl
coefficient stays rational until it is compared with the real elliptic sum.
`SigmaApplicationStatement` derives the equality from `SigmaStatement`
for every component indexed by `ψ.Components`. It also requires every
other Weyl enumeration to give the same elliptic value and every other
elliptic transversal to give the same Weyl value. This module states this
implication without proving it. It does not assume the spectral or endoscopic
expansion or the multiplicity formula.
