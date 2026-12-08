# Tate's isogeny theorem over finite fields

## Integral homomorphisms over a field

Let \(k\) be a field and let \(A\) and \(B\) be abelian schemes over
\(\operatorname{Spec} k\). `Langlands.AbelianScheme.HomFiniteFreeFieldStatement`
asserts that the actual group \(\operatorname{Hom}_k(A,B)\) is a finite free
\(\mathbb Z\)-module. `Langlands.AbelianScheme.HomTateInjectiveStatement`
asserts that, for a prime \(\ell\) invertible in \(k\), the map

\[
  \mathbb Z_\ell \otimes_{\mathbb Z} \operatorname{Hom}_k(A,B)
  \longrightarrow
  \operatorname{Hom}_{\mathbb Z_\ell}(T_\ell A,T_\ell B),
  \qquad a\otimes f\longmapsto a T_\ell(f)
\]

is injective and has torsion-free cokernel over \(\mathbb Z_\ell\).
Here the Tate modules are `Tate.PrimeAdic.IntegralAt` at the geometric
point \(\operatorname{Spec}\overline{k}\to\operatorname{Spec}k\) given by
`AlgebraicClosure k`. The target consists of all linear maps. The statements
allow every field \(k\) in the same universe as the schemes. Mumford's
§19, Theorem 3, pp. 176–178, gives finite freeness and injectivity over an
algebraically closed field, under the convention of §4, p. 39. The
divisibility argument over \(k\) below follows Tate's §1, Lemma 1, p. 135,
and yields saturation. [Mumford, *Abelian
Varieties*](https://wstein.org/edu/Fall2003/252/references/mumford-abvar/Mumford-Abelian_Varieties.pdf),
[Tate, *Endomorphisms of abelian varieties over finite
fields*](https://doi.org/10.1007/BF01404549).

Multiplication by every positive integer is a faithfully flat isogeny,
so precomposition with it proves torsion-freeness of the integral Hom group.
For local finite generation in each finite-dimensional rational Hom
subspace, the mixed Euler coefficient of an ample target bundle pulled
back by \(f\) provides a positive quadratic function on nonzero \(f\) with
bounded denominators. The available inputs are
`mixedLineBundleEulerCoefficient_pullback_pos_of_ne_zero` and
`fg_comap_homToHom0_of_homMixedEuler_pos`. This gives the local lattice used
in Step I of Mumford's proof, using the theorem of the cube on the Hom group
itself.

For \(n\) invertible in \(k\), the multiplication kernel is finite étale.
Its geometric points detect vanishing on the whole kernel by
`Tate.kernel_comp_eq_one_of_levelMap_eq_zero`. The quotient property of
\([n]\) then identifies the kernel of torsion restriction with
\(n\operatorname{Hom}_k(A,B)\), over \(k\). The finiteness of the resulting
Hom quotient at any one invertible prime bounds the ranks of all local
lattices. Indeed each such lattice is saturated and injects modulo that
prime into the Hom quotient. At the specified \(\ell\), reduction of the
Tate comparison on level \(\ell\) is injective modulo \(\ell\), since the
projection of \(T_\ell A\) onto \(A[\ell](\overline{k})\) is surjective.
Finite freeness on the source and separation for the \(\ell\)-adic
filtration give injectivity, and the same reduction proves saturation since
\(\mathbb Z_\ell\) is a discrete valuation ring.

## Compatibility of the two models

For a `WeilConjectures` abelian variety, the commutative group object
`Langlands.AbelianVariety.commGroupScheme` underlies an `AbelianScheme`.
The package supplies geometric connectedness via the identity section,
properness, and connectedness. The two Hom groups use the same morphisms
of commutative group objects and the same addition.

Both Tate modules have coordinates \(A[\ell^n](\overline{k})\).
The package describes each coordinate as an element of
\(A(\overline{k})\) killed by \(\ell^n\). The Library describes it as a
torsion level of the commutative group scheme. Identifying the coordinates
preserves multiplication by \(\ell\) and the \( \mathbb Z/\ell^n\) scalar
action, and thus gives a \(\mathbb Z_\ell\)-linear equivalence of limits.
On the coordinates a homomorphism acts by postcomposition and a field
automorphism by precomposition with the induced automorphism of
\(\operatorname{Spec}\overline{k}\). The latter is the natural
automorphism of the finite étale fibre functor induced by the field
automorphism. These descriptions give the functorial and Galois comparisons
and show that `tateModuleMap f.overHom` belongs to `tateModuleHomGal`.

## Rational comparison over a finite field

1. **Characteristic polynomial and degree.** Over an algebraic closure,
   apply `endomorphismDegreeLinePolynomial` to \(n\,1-f\). The \(\ell\)-adic
   valuation of the geometric degree is the valuation of the determinant
   on \(V_\ell\). In positive characteristic the finite scheme kernel can
   have nontrivial local lengths. Its geometric order and its degree have
   the same prime-to-characteristic part. The
   `isogenyKernelCardTateDeterminant` comparison handles the geometric
   order. With the degree valuation and the vanishing of the determinant
   for a non-isogeny, `Langlands.Algebra.DegreeDeterminant.DegreeData.det_eq`
   gives equality with the determinant. The degree polynomial on the line
   is therefore the characteristic polynomial at every \(\ell\).
   Integrality of \(f\) in the finite integral endomorphism algebra implies
   integrality of the roots of this rational polynomial, hence integer
   coefficients. This is the conclusion of Mumford §19, Theorem 4,
   pp. 180–182, using the Library's algebraic determinant comparison in
   place of the reduced norm argument.
2. **Semisimplicity.** Poincaré complete reducibility decomposes \(A\), up
   to \(k\)-isogeny, into powers of pairwise nonisogenous simple abelian
   varieties. The endomorphism rings of these simple factors become
   division algebras after rationalization, so
   \(E=\mathbb Q\otimes_{\mathbb Z}\operatorname{End}_k(A)\) is semisimple.
   The isogeny-category argument uses the section up to isogeny
   `surjectiveHomQuasiSection`. Frobenius is natural over \(k\), so its
   algebra \(\mathbb Q[\pi]\) lies in the centre of \(E\). It is a finite
   reduced \(\mathbb Q\)-algebra and therefore a product of number
   fields. These steps correspond to Mumford §19, Theorem 1 and
   Corollary 3 to Theorem 3, and Tate pp. 136 and 138.
3. **Finite-field finiteness.** A dimension-zero abelian variety is a
   finite étale geometrically connected group with a rational identity
   point, hence the trivial group. In positive dimension, count pairs with
   polarization degree \(d^2\) by using
   `PolarizedFiniteLevel.largeLevelRepresentability` at a sufficiently
   large level prime to the characteristic and \(d\). This moduli theorem
   has positive dimension as a hypothesis and its `LevelBase` uses
   `Scheme.{0}`.

   For an arbitrary universe, choose an isomorphic finite ground field
   in universe zero. A finite-type scheme over the finite field has a
   finite affine cover by spectra of finitely presented algebras. Present
   those algebras over the small ground field, and describe each overlap
   by finitely many principal affine opens and its gluing maps. Transport
   morphisms by refining finite affine covers and transporting their local
   ring maps. The gluing equalities and composition are preserved. This
   gives small models, with inverse transport by viewing the small
   schemes in the original universe, and identifies the morphisms and
   isomorphisms of the models with those over the original field. Apply
   this to the group maps and to the polarization into the dual. The
   dual represents the same degree-zero Picard functor on the transported
   charts. The definition of polarization via an ample line bundle over
   the algebraic closure is preserved by transporting the line bundle and
   its gluing, and degree is preserved on the finite kernel.

   A common finite extension splits the torsion of every pair at the
   chosen level because Frobenius acts by permutations of a set of fixed
   cardinality. The extension also contains the roots of unity needed
   for full level structures. The quasi-projective moduli scheme has
   finitely many points over that extension. The image of a fixed level
   structure under each polarized descent isomorphism determines that
   isomorphism by full-level rigidity, so the possible descent data form
   a finite set. This gives Tate's polarization-degree count on p. 136
   and in particular \(\operatorname{Hyp}(k,A,d,\ell)\), which counts
   sources of \(\ell\)-power isogenies to \(A\). C. P. Ramanujam,
   *The theorem of Tate*, Appendix I to Mumford's *Abelian Varieties*,
   2nd ed. (1974), Lemma 1, printed p. 243 (PDF p. 254), gives the
   version with an ample line bundle over the finite ground field and
   fixed Euler characteristic.
4. **Tate's Proposition 1.** For a Galois-stable maximal isotropic
   \(W\subset V_\ell(A)\), realize
   \(X_n=(T_\ell A\cap W)+\ell^n T_\ell A\) by isogenies \(B_n\to A\)
   using finite étale quotients. The pullback polarization divides by
   \(\ell^n\) because its integral Weil form on \(X_n\) is divisible by
   \(\ell^n\). Isotropy supplies the divisibility, and maximality gives
   the index that makes the new polarization degree \(d^2\).
   Polarization division can be checked geometrically and the divided
   homomorphism descends by the uniqueness of division. Finiteness of
   the isomorphism classes gives an infinite set \(I\) with all \(B_i\)
   isomorphic to \(B_m\) for \(m=\min I\). For \(k\)-isomorphisms
   \(v_i:B_m\to B_i\), the normalizations \(f_i v_i f_m^{-1}\) in \(E\)
   send the fixed lattice \(X_m\) onto \(X_i\subseteq X_m\).
   Their images have a convergent subsequence in the compact
   \(\operatorname{End}_{\mathbb Z_\ell}(X_m)\). Write
   \(E_\ell=\operatorname{im}(\mathbb Q_\ell\otimes_{\mathbb Q}E
   \to\operatorname{End}_{\mathbb Q_\ell}(V_\ell A))\).
   This finite-dimensional \(\mathbb Q_\ell\)-subspace is closed, so it
   contains the limit \(u\). Compactness of \(X_m\) and the decreasing
   images give \(u(X_m)=\bigcap_{i\in I}X_i=T_\ell A\cap W\). Thus
   \(u(V_\ell A)=W\). See Tate pp. 136–137.
5. **Tate's Proposition 2.** When the algebra generated by Galois on
   \(V_\ell(A)\) is a product of copies of \(\mathbb Q_\ell\), use the
   stable isotropic subspaces of Proposition 1 and descending induction
   to show that the commutant of \(E_\ell\) preserves each stable line.
   It acts by scalars on each eigenspace
   and is exactly the algebra generated by Galois. The double commutant
   theorem gives rational surjectivity. Over a finite field the
   arithmetic Frobenius topologically generates Galois and acts as the
   scheme Frobenius on the geometric torsion points. The resulting
   Galois algebra is \(\mathbb Q_\ell\otimes\mathbb Q[\pi]\), which
   splits for primes splitting completely in a common splitting field.
   See Tate pp. 137–138.
6. **Independence of \(\ell\) and integral assembly.** For semisimple
   Frobenius operators with characteristic polynomials \(P_A,P_B\),
   the dimension of their space of intertwiners is
   \(\sum_Q \deg(Q)a_Q b_Q\), where \(a_Q,b_Q\) are the multiplicities of
   the common irreducible factors \(Q\). The sum is unchanged on passing
   from rational factors to local factors. The rational equivalence at
   a split prime therefore gives the equivalence at every admissible
   prime by finite-dimensionality and injectivity. For the passage from
   endomorphisms to Hom, take the \(A\)-to-\(B\) block for \(A\times B\).
   Finally, rational surjectivity and integral saturation imply integral
   surjectivity. The linear equivalence induced by the canonical
   integral comparison has the required value on \(1\otimes f\) in
   `Langlands.AbelianVariety.TateTheoremStatement`. See Tate §1,
   Lemmas 1–3, and pp. 138–139.

## Sources

- J. Tate, *Endomorphisms of abelian varieties over finite fields*,
  Invent. Math. 2 (1966), §§1–2, printed pp. 134–139 (PDF pp. 1–6).
  Retained source `tate-1966-endomorphisms-abelian-varieties`, SHA-256
  `47f284526522fb48840e1a1383b9bfc0bfc3f6aded39db6119a34a6e02214b87`.
  [Published article](https://doi.org/10.1007/BF01404549)
- D. Mumford, *Abelian Varieties*, 2nd ed. (1974), §19, Theorems 3 and
  4, printed pp. 176–178 and 180–182 (PDF pp. 187–189 and 191–193).
  Retained source `mumford-1974-abelian-varieties-2nd-ed`, SHA-256
  `5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`.
- C. P. Ramanujam, *The theorem of Tate*, Appendix I to Mumford,
  *Abelian Varieties*, 2nd ed. (1974), Lemma 1, printed p. 243
  (PDF p. 254). Retained source `mumford-1974-abelian-varieties-2nd-ed`,
  SHA-256 `5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`.
