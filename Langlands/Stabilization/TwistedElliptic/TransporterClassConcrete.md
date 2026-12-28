# The geometric frame for the class of a transporter

The geometric calculation follows J.-P. Labesse, *Stable twisted trace formula:
elliptic terms*, J. Inst. Math. Jussieu 3 (2004), IV.2 pp. 513–514.

This module derives `TransporterClassStatement` (stated in `ObstructionClass`) from the
group-theoretic core `TransporterAlgebra.Frame.transporter_class` of
`TransporterClassAlgebra` and from the seven geometric statements of `TransporterInputs`.
Its last theorem, `transporterClassStatement_of_statements`, takes these seven statements
as hypotheses and concludes `TransporterClassStatement`. This module does not prove the
seven statements.

As in `ObstructionClass`, \(B=\bar F\otimes_F\mathbb A_F\), `base F` is
\(\operatorname{Spec}B\) as a scheme over \(F\), and `WidePoints` are \(B\)-points.

## Covers and descent

`Cover F` is a morphism \(p:U\to\operatorname{Spec}B\) over \(F\) that is flat,
surjective and locally of finite presentation. `Cover.cancel` shows that \(p\) is an
epimorphism, and `Cover.descend` shows that a morphism out of \(U\) that agrees on any two
points of \(U\) with the same image in \(\operatorname{Spec}B\) factors through \(p\).
Both use Mathlib's result that such a morphism is an effective epimorphism of schemes
(`Flat.epi_of_flat_of_surjective` and `EffectiveEpi.desc`). Covers are stable under
pullback (`Cover.pull`, `Cover.along`) and have common refinements (`Cover.inter`).

## Lifted conjugation

`LiftedConjugation π Z h a b` (from `ObstructionClass`) says that after some cover, `h`
is the image of a point `k` of the cover group `C` up to an element of `Z`, and
`b = k a k⁻¹` there. `lifted_iff` repackages a witness as a `Cover` with a lift
(`Witness`). Under `KernelCentral π Z`, that is, when a point of `C` whose image lies in
`Z` is central, the section `Lifted` establishes the following properties.

- `lifted_unique` shows that `h` and `a` determine `b` by comparing two witnesses
  on a common refinement, where the two lifts differ by a central point.
- `lifted_mul`, `lifted_comp` and `lifted_inner` treat products in `a`, composition
  in `h` and inner conjugation by `π e`. `lifted_neutral` treats factors in `Z`.
- `lifted_act` gives compatibility with the Galois action, which is pullback along
  the automorphism `rho σ` of \(\operatorname{Spec}B\) (`action_eq_rho`).
- `lifted_image` identifies the image of `b` in `H` with `h (π a) h⁻¹` when `Z`
  commutes with the image of `π`.
- If `h` lifts after a cover, `lifted_exists` gives a lifted conjugate of every
  `a` by descending `k a k⁻¹` along the cover with `Cover.descend`.

The section `Helpers` collects facts on `wideMap` (functoriality, Galois equivariance,
injectivity for closed subgroups, diagonal points) and on centres, centralizers and
normalizers of subgroup functors.

## The geometric inputs

The section `Concrete` first proves the facts that follow formally from the fields of
`Enlargement` and `TorusResolution`. Images of the stable cover and of the stable torus
lie in the expected subgroup functors (`stableCover_mem`, `stableTorus_mem`,
`stableTorus_eq`), central geometric points lie in the maximal torus `R.T`
(`central_mem_torus`, `torus_point`), geometric points of `CG` over central points lift
to `Tsc` (`geometric_lift`), the ambient preimage of the maximal torus is `Tsc`
(`ambient_preimage`), and `v` kills the stable torus (`v_stable`).

The structure `Inputs P` lists the fourteen geometric facts about an enlargement `P`
that the computation uses beyond these. They are the conjuncts of the seven statements
of `TransporterInputs`, with the fppf covers packaged as `Cover F`.

- `stable_kernel`, `ambient_kernel`, `ambient_centralizes` (centrality and
  centralizer conditions from `EnlargementCoverKernelStatement`).
- `stable_toral`, `ambient_toral` (toral points lift after a cover, from
  `EnlargementToralLiftStatement`).
- `stable_preimage` (from `EnlargementStablePreimageStatement`).
- `center_enlarged`, `centerJ_torus`, `centerJ_centralizes` (from
  `EnlargementCentreStatement`).
- `stable_lc`, `ambient_lc` (from `CoverGaloisContinuityStatement`).
- `geometric_factor` (from `GeometricCoverFactorizationStatement`).
- `ambient_factor`, `stable_factor` (from `EnlargementAdelicFactorizationStatement`).

From them, the lemmas in the namespace `Inputs` give the lifted conjugations by toral
points (`stable_exists`, `ambient_exists`), their triviality on the tori
(`stable_torus`, `ambient_torus`), the compatibility of the stable and ambient lifted
conjugations (`ambient_stable`) and the triviality of the ambient lifted conjugation by
points of \(Z_J\) on the image of the stable cover (`ambient_centerJ`).

## The concrete frame

`frame hin hq D` is the `TransporterAlgebra.Frame (Gal F)` whose groups are the
\(B\)-points of `P.H`, `R.CI`, `R.CG`, `P.S`, `P.T`, `R.Ssc`, `R.Tsc`, `R.V` and the
geometric points of the quasi-split group and of `R.CG`, with the Galois actions, the
maps `wideMap` of the structure maps, the lifted conjugations of `ObstructionClass` as
the relations `LS` and `LA`, the inner twisting cochain of `D`, and the coefficient
complex of adelic classes `R.tori.classes`. Every field is proved from the lemmas above,
from `Inputs P`, and, for the Galois action on \(Z_J\), from the special-point hypothesis
(`centerJ_act`).

## The conclusion

`toFact` reads a `Factorization` of `ObstructionClass` as a factorization in the frame,
and `stable_iff`, `ambient_iff`, `represents_iff` show that the two equations and the
represented classes agree. `factorization_nonempty` builds a factorization of a
transporter from `geometric_factor`, `ambient_factor` and `stable_factor`.
`transporter_class_of_inputs` then gives the conclusion of `TransporterClassStatement`
for every enlargement satisfying `Inputs P`, by applying
`TransporterAlgebra.Frame.transporter_class` to `frame hin hq D`.

`Inputs.of_statements` derives `Inputs P` from the seven statements of
`TransporterInputs`, and `transporterClassStatement_of_statements` combines it with
`transporter_class_of_inputs`.
