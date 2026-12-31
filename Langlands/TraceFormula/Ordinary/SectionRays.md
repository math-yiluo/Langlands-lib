# Ray estimates on height-twisted sections

For the local weighted operators in Arthur, *A stable trace formula I.
General expansions*, §3, pp. 47–49, this module reduces the estimates
needed for finite test blocks to estimates for individual normalized
chambers before taking the family limit.

Fix \(M\le K\le N\), a spherical inducing label, and a regular domain for
the parabolic factorization. `SectionRays` supplies a height model and a
generic ray in the parameter space for \(K\). For each pair of sections
at the trivial twist and each chamber for \(M\), a controlled scalar germ
must agree on the regular domain with the chamber entry on the two
height-twisted sections. The agreement is local at zero for each twist.
It need not hold on a common interval. Existence of these germs is an
analytic hypothesis of the reduction.

`RayControl.cut` keeps the radii and bounds, makes the holomorphic
extensions zero off a measurable set, and takes indicators of the
measurable representatives. This realizes the germs for the normalized
operators of `RegularDomain.restrict`. In `SectionRays.entries`, the
interval correspondence places the space for \(K\) in the Levi spaces
of the subsystem. The pointwise family condition and
`ChamberRay.controlled_operator` now give measurability and polynomial
growth of the induced weight entry.

`bounds` combines this conclusion with measurability of the group action
in the height model. Given these data for every interval and label,
compact models and finite profiles, `testBlocks` invokes the construction
of `PictureBounds.testBlocks` for each test.
