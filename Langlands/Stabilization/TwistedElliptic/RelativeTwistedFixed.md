# Full twisted centralizers of sections

`SpecialEndpoint.actionAt` extends the twisted adjoint of a field-valued point
to a section $p$ of a group $G$ over a test scheme $U$. It applies the pullback
of the twist $\theta$ and then inner conjugation by the corresponding section of
$G_U$. For affine $G$, `fixed` takes the closed representative of its fixed
subgroup. These constructions use the same equalizer as `Centralizer.full` and
allow comparison over bases such as the spectrum of the adeles.

If $yd=p\theta(y)$, conjugation by $y$ intertwines the actions for $d$ and $p$.
`fixed_conj` checks this by the multiplication law for inner automorphisms and
then compares the two representatives of the same subgroup functor.

For a map $a\colon V\to U$, `pull_action` checks the intertwining identity for
the comparison between iterated and direct pullback. Naturality gives the part
involving the twist. Projecting to $G$ identifies the pulled-back section with
$p\circ a$, which gives the inner part. `fixed_baseChange` uses compatibility
of the fixed-point functor with base change and uniqueness of representatives
to give the isomorphism of full groups.
