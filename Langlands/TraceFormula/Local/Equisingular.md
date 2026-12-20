# Local weighted orbital integrals at semisimple equisingular points

`Langlands.TraceFormula.Local.ParabolicHeights.semisimpleJ` evaluates the
geometric weighted orbital integral in a rational chart over a
nonarchimedean local field. The geometric weight comes from a family of
Iwasawa decompositions. It is separate from the character \(\omega\).

## Formula

Write \(G\) and \(M\) for the ambient group and Levi, and use automorphisms
\(\theta,\tau\) in their respective left charts. The embedding of the twisted
Levi sends \(p\in M(F)\) to \(\gamma=j(p)\in G(F)\). In group coordinates,
\(j(p)=i(p)z\) for the common Levi embedding \(i\) and origin \(z\).
`SemisimpleModel` supplies geometric semisimplicity and a smooth affine
model \(Z\) of the full centralizer of the twisted point. `Equisingular`
requires \(Z^\circ\to G\) to factor through the Levi. This expresses the
inclusion of the connected centralizer in \(M\) at the scheme level.

Set \(H=Z^\circ(F)\), viewed by its image in \(G(F)\). Use `OrbitMeasure`
for a Haar measure on \(H\) with right invariance and a measure \(d\dot g\)
on the left quotient compatible with that measure and the supplied \(dg\).
The test is a `SchwartzBruhat` function in the ambient chart.
For \(\omega\) nontrivial on \(H\), `weightedOrbit` gives zero. Otherwise the
formula is
\[
 D^{\widetilde G}(\gamma)^{1/2}
 \int_{H\backslash G(F)} \omega(g)\,
 f(g^{-1}\gamma\theta(g))\,v(g)\,d\dot g .
\]
`sqrtDiscriminant` uses the differential of the twisted adjoint action
\(\operatorname{Int}(\gamma)\theta\). It takes the positive square root of
the residue-normalized absolute value of the determinant of one minus this
action on the quotient by its fixed space. The formula has no division by
the index of \(H\) in the full rational centralizer.

## Heights and descent

`ParabolicHeights` takes a finite family of `LeviCoordinates` with a
distinguished member. All members have the same embeddings \(i,j\) and
compact open subgroup \(K\). Each supplies factorizations \(g=i(m)nk\).
For every such factorization the projected height must equal
\[
 H_P(g)=\operatorname{project}(H_M(m)),\qquad
 \langle\chi,H_M(m)\rangle=\log|\chi(m)|_F .
\]
The character convention follows from `Endoscopy.exp_localHeight`.
The relative real vector space \(V\) and its additive Haar measure are
explicit. `orbitWeight` uses `Endoscopy.Weighted.arthurWeight` to form
\[
 v(g)=\operatorname{vol}_V\operatorname{conv}\{-H_P(g)\mid P\in I\}.
\]
For \(h\in H\), the factorization through \(M\) writes \(h=i(m_h)\).
The same \(n,k\) then work for \(hg\) with Levi factor \(m_h m\). Hence
all vertices translate by \(-\operatorname{project}(H_M(m_h))\).
The proof in `orbitWeight` applies `arthurWeight_add_const` to descend the
volume to \(H\backslash G(F)\). `density` multiplies this function by the
character-weighted restriction.

## Source and specialization

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, chapter II, §§1.1–1.2, printed pp. 184–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`), give the character
convention, equisingularity criterion and integral. Their field has
characteristic zero, \(G\) is connected reductive, the twisted space has a
rational point, the action on the center has finite order, and \(\omega\)
is unitary. They use a special maximal compact in good position, a Haar
measure \(dg\), and the relative measure from an invariant positive form.

The definition isolates the semisimple case and uses a projected hull for
the weight. To recover the specified weight one must take the whole family
of parabolic spaces for the Levi, the natural projection to
\(\mathfrak a_{\widetilde M}^{\widetilde G}\), and the corresponding
Euclidean volume. For a root arrangement and positive orthogonal set
identified with those data, `Endoscopy.Weighted.weightHull` compares the
hull with the value of the exponential family at zero. The inputs here
permit other finite families and projections. They do not establish
exhaustiveness, positivity or the comparison for a particular group.

The evaluation also accepts arbitrary characters and compatible measures.
Its use in the source setting requires the source hypotheses and the chosen
normalizations above. The ordinary chart takes the identity twists and
the ordinary embedding, with trivial character in the untwisted formula.
The Bochner integral is total in Lean. Absolute convergence, linearity,
and the recursive passage to the invariant distribution of §1.6, printed
pp. 197–198, are separate matters.
