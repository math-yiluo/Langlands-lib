# Existence of normalized volume after changing torus resolutions

`ResolutionVolumeStatement` fixes a geometric point \(q\) and an inner twist
\(D\). Suppose some stable model of the centralizer at \(q\), with a torus
resolution and a connected enlargement, carries a volume satisfying
`Enlargement.Volume.Tamagawa`. For any stable model at the same point and
any torus resolution of that model, there exists a connected enlargement
with such a volume. The assertion concerns existence. It makes no comparison
between measures for arbitrary prescribed enlargements.

This is an internal consequence of the constructions in `AdelicPrenorm`,
`CentralEnlargement`, `StableModelGenerationProof` and `SpecialMeasure`.
The two stable models have the same image after extension to the algebraic
closure and hence over the ground field. The central product construction
can therefore supply the enlarged tori for the second resolution inside
the original enlarged group, keeping its enlarged stable subgroup. The
definition of normalized volume uses those groups and their inclusions
independently of the auxiliary tori. In the application to
`EndoscopicRestrictionStatement` one needs a resolution aligned with a
specified endoscopic torus at a point already equipped with a volume.
