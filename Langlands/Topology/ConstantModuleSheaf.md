# The constant module sheaf on the ordinary topology

Throughout, \(T\) is a topological space (an object of `TopCat.{u}`), \(R\) is a
commutative ring in `Type u` and \(M\) is an \(R\)-module in `ModuleCat.{u} R`.

`locallyConstantModulePresheaf` sends an open set \(U\) to the \(R\)-module of
locally constant functions \(U \to M\), with restriction by composition with the
inclusion of opens. `locallyConstantModuleSheaf` is this presheaf with its sheaf
property. Local constancy is a local predicate, so the underlying type-valued
presheaf is a sheaf, and the forgetful functor from modules reflects limits.

The map from the constant presheaf with value \(M\) sends a module element to its
constant function. It is locally injective, since two module elements with equal
constant functions on an open containing a point are equal. It is locally
surjective, because a locally constant function agrees near any point with the
constant function at its value there. Its sheafification is therefore invertible;
in Lean this is checked on the points of the opens site through
`Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology`.
`constantModuleSheafIso` composes the sheafified map, from the constant sheaf to
the sheafification of the locally constant sheaf, with the sheafification counit
at `locallyConstantModuleSheaf`, which is invertible because that presheaf is
already a sheaf. This identifies Mathlib's `constantSheaf` for the ordinary
Grothendieck topology of \(T\), at \(M\), with `locallyConstantModuleSheaf`.

`bijective_locallyConstantModuleGerm` shows that on a preconnected open \(U\)
containing \(x\) the germ map at \(x\) of locally constant sections is bijective.
Two sections with equal germs agree at \(x\), hence on all of \(U\), as locally
constant functions on a preconnected space are constant. A germ is represented on
some open \(V\) by a locally constant function \(t\). With \(m = t(x)\), the
function \(t\) is constant on the open subset of \(V\) where it equals \(m\), so the
germ is that of the constant section \(m\) on \(U\). `bijective_constantModuleGerm` transfers this to the
constant sheaf by `constantModuleSheafIso` and naturality of germs.

`connectedConstantSectionsIso` identifies the global sections of the constant
sheaf on a connected space with \(M\): the constant-function map from \(M\) to
locally constant functions on the whole space is a linear bijection.

These are the constant-coefficient section computations behind the degree-zero
case of the comparison theorem, where the comparison counts the connected
components of \(X(\mathbb C)\) and of \(X\). See J. S. Milne, *Étale Cohomology*
(1980), III §3, the discussion of the case \(i = 0\) of Theorem 3.12 before
Lemma 3.14, printed p. 118 (PDF p. 132, `milne-1980-etale-cohomology`).
