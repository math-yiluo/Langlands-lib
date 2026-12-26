# Right translation of adelic cosets

Labesse (2004), IV.1, p. 509, lets $G(\mathbb A_F)$ act on the right on
$H^0(\mathbb A_F,I\backslash G)$. An adelic coset `c : AdelicCoset i` is
given by its sets of local representatives `c.sections U u`. Here `U` is a
test scheme over $F$ and `u : U ⟶ adelicSpec F`. The relation
`AdelicCoset.IsTranslate c g c'` of the module
`Langlands.Stabilization.TwistedElliptic.AdelicAbelianization` says that
$x$ represents `c` on `U` exactly when $x\cdot(u^*g)$ represents `c'` there.
This module builds the translate, shows that it is unique, and proves two
facts about how translation interacts with the connected model `AdelicPair`.

## The translate

`AdelicCoset.translate c g` has local representatives
$$
\{\,y : y\,(u^*g)^{-1}\in c(U,u)\,\}.
$$
Each axiom of `AdelicCoset` follows from the same axiom for `c`:

- *Local section.* Take the flat, surjective, locally finitely presented
  `u` on which `c` has a representative $x$. Then $x\,(u^*g)$ is a
  representative of the translate.
- *Pullback and descent.* Pulling back along `a : V ⟶ U` is a group
  homomorphism on points (`MonObj.comp_mul`, `GrpObj.comp_inv`), and
  $(a\circ u)^*g = a^*(u^*g)$ by associativity. So the condition defining the
  translate pulls back and descends exactly when the condition for `c` does.
- *Left coset.* If $x$ and $y$ are both representatives of the translate, then
  $y(u^*g)^{-1}\bigl(x(u^*g)^{-1}\bigr)^{-1}=yx^{-1}$. So the coset condition
  for `c` at $x(u^*g)^{-1}$ is the coset condition for the translate at $x$.

Each axiom is proved as a separate theorem (`translate_localSection`,
`translate_pull`, `translate_descend`, `translate_coset`) about the set
`translateSections c g U u`. When these proofs were written inline in the
structure instance, the kernel check of the definition hit a deterministic
timeout.

`isTranslate_translate` checks `IsTranslate c g (c.translate g)` by
cancelling $u^*g$. `eq_translate_of_isTranslate` shows that any `c'` with
`IsTranslate c g c'` equals `c.translate g`: the sets of local
representatives agree, and `AdelicCoset` is determined by them.
Together these give `existsUnique_isTranslate`, the existence and uniqueness
of the right translate. This is the fourth conjunct of
`TorusResolution.Abelianization`.

## Translation in the connected model

`extend_eq_comp` records that `extend G g` is the composite of
`AdelicPair.scalarExtension F`, the map
$\operatorname{Spec}(\bar F\otimes\mathbb A)\to\operatorname{Spec}\mathbb A$,
with `g`. `wideMap_apply` unfolds `wideMap f y` to `y ≫ f.hom.hom`.
`wideMap_action` says that applying a group scheme map commutes with the
Galois action on geometric adelic points; both sides are a composite of the
same three morphisms.

For `P : AdelicPair R`:

- `AdelicPair.presents_translate`: if $x$ presents `c` (`P.Presents c x`)
  and `c'` is the right translate of `c` by $g$, then
  $x\cdot j(g)$ presents `c'`. Here $j(g)$ is `wideMap P.j (extend G g)`. By
  uniqueness `c'` is `c.translate g`. For a point $u$ over the geometric adeles
  and $y\in G(U)$, both membership conditions reduce to
  $$
  j(y)\,j(u^*g)^{-1}\,x_u^{-1}\in A(U),
  $$
  because `P.j` is a group homomorphism and
  $u^*(x\,j(g)) = x_u\, j(u^*g)$.
- `AdelicPair.invariant_translate`: right translation by $j(g)$ preserves
  `P.Invariant`. The point `extend G g` is Galois-fixed (`action_extend`),
  so $j(g)$ is too (`wideMap_action`), and
  $x\,j(g)\,\bigl(\sigma(x)\,j(g)\bigr)^{-1} = x\,\sigma(x)^{-1}$.

## Reference

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst.
Math. Jussieu 3 (2004), 473–530.
