# The geometric root datum of an admissible torus

For an admissible torus `T : EndoscopicTorus L` this module passes to the algebraic
closure $\bar F$ and records the root datum of the maximal torus $T_{\bar F}$ of
$G_{\bar F}$.

* `QuasiSplitChart.reductiveClosure`, `geom_split`, `geom_maximal`: $G_{\bar F}$ is connected reductive
  (`connectedReductiveFieldExtensionStatement`), $T_{\bar F}$ is split
  (`Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure`) and
  $T_{\bar F} \to G_{\bar F}$ is a maximal torus (`maximalTorusBaseChange`).
* `twistGeom`: the base change of `T.twistT`. It acts on characters by
  $\chi \mapsto \theta^{-1\,*}\chi$ and on cocharacters by $y \mapsto \theta\circ y$.
  `tbar_twist` says that the inclusion of the torus intertwines it with the base
  change of `L.twist`; this is the field `restricts`.
* `exists_geomRootDatum`: there are a finite reduced root datum `P` with
  `IsRootDatumOf` for $T_{\bar F} \to G_{\bar F}$ (`rootDatumExistence`) and a permutation
  `σ` of its indices with `root (σ j) = θ^{-1 *} root j` and
  `coroot (σ j) = θ ∘ coroot j`. Moreover `GeometricRoot.pairs` is exactly the set of
  root–coroot pairs of `P`.

The proof of the last two points uses `rootDatumUniqueness`. Any datum in the definition
of `pairs` is a reindexing of `P`. The datum transported along the twist
(`IsRootDatumOf.torusTransport` with `tbar_twist`) is also a root datum of the same
torus, and the reindexing gives `σ`.
