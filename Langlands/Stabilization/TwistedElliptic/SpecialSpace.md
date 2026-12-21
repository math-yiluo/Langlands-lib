# Adelic transporters to a special point

Labesse, *Stable twisted trace formula*, §V.3, pp. 525–526, defines
\(A(\mathbb A_F,\delta^*,L)\) before introducing the orbital integral for
\(\delta^*\). The point can be special without coming from a rational
point of \(L\). Accordingly the space in `Enlargement.Space` can be empty.

Use the connected central enlargement \(I_1^*\subset G_1^*\) of §IV.2,
pp. 513–514. It absorbs the extra central torus in the stabilizer and
permits the use of geometric adelic representatives even for disconnected
\(I^*\). The space consists of left cosets whose representatives satisfy
\[
  x u_\sigma \sigma(x)^{-1} \in b_\sigma I_1^*(\overline{\mathbb A}_F),
  \qquad
  \sigma(\delta^*)=z_\sigma b_\sigma^{-1}\delta^* b_\sigma .
\]
Here \(b\) is a locally constant cochain in the geometric centre of
\(J_{\delta^*}\). The second equation fixes which central cochains are
allowed in the first. The second factor in the first equation is allowed
to vary over the geometric adeles.

`SpecialSpaceStatement` asks for descent and a rational comparison.

* `Descent` says that admissibility is a coset condition, that every
  transporter of `AdelicPrenorm` satisfies it, and that each coset gives
  a unique pair \((\delta_x,[x])\). The first coordinate is computed by
  twisted conjugation and the second by the factorization of
  `ObstructionClass` in \(H^0_{\rm ab}(\mathbb A_F/F,I^*\backslash G^*)\).
  Each representative gives the indicated endpoint and realizes the
  indicated class. Keeping this class before projection to the cokernel
  permits evaluation by arbitrary endoscopic characters.
* Suppose a geometric \(w\) carries a rational quasi-semisimple point
  \(\delta\) to the special point and induces a special pair. Its diagonal
  adelic coset should have endpoint \(\delta\) and trivial class.
  `RationalComparison` asks that \(y\mapsto w\psi(y)\) identify
  \(H^0(\mathbb A_F,I_\delta\backslash G)\) with the special space,
  preserving endpoints. `Corresponds` tests this formula on every
  scheme over the geometric adeles. In particular it does not require a
  lift of an original adelic coset to a point of \(G\).

Two consequences of `Descent` are proved here. In `obs_iff`, a witness
for membership in `Obs` gives an admissible representative and hence a
coset. Uniqueness identifies its chosen image with the given pair.
Conversely a representative of the chosen image supplies the witness.
In `locallyEverywhere_iff` the same passage with only the first coordinate
identifies the locus of local prenorms everywhere with the endpoint image
when the point is special.
