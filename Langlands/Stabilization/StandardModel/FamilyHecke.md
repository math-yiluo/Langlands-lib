# Supplementary vanishing for the discrete traces and the companion

`FamilyHeckeStatement` applies the supplementary comparison of Arthur,
*The Endoscopic Classification of Representations*, §3.5, pp. 163–164,
Corollary 3.5.3 and (3.5.12), and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv v5, §4.3, pp. 99–100,
Proposition 4.3.9 and (4.3.31), to two spectral sides on the same space
of compatible families.

## Sides and normalization

The ordinary side is `FamilyTraces.families ... |>.spectral` at a label
$(t_0,c_0)$ of a simple family $J$. Its pieces are the discrete compression
traces multiplied by the coefficients of the simple data. The finite
set of retained simple data must contain every nonempty fibre. This is
Arthur §5.2, pp. 264–267, (5.2.7) and (5.2.11), and Mok §6.2, pp. 161–163,
(6.2.2) and the proof of (6.2.10). As in `FamilyTraces`, the simple sum
keeps the coefficient used in Mok's proof on p. 163, omitted from the
display (6.2.10).

The doubled case uses `spectralWith` to add `FamilyCompanion.extra`.
At the companion coordinate its value on $f$ is
$\tfrac18(\operatorname{tr} I(f)-X_{x}^{\rm op}(f))$. The product
identifications in `ProbesAt` are for the ordinary induced trace and its
involution twist. They give weight $1/4$ on the negative eigenspace in
`FamilyCompanion.expansion`. See Arthur §5.2, pp. 267–268, (5.2.12), and
§5.4, p. 293, (5.4.11), and Mok §6.2, p. 163, (6.2.10), and §6.4,
pp. 184–185, (6.4.21)–(6.4.22).

## Hypotheses and conclusions

Assume the results in `FamilyHeckeLemmas`, admissibility and symmetric
transfer, counted spectral resolutions with the stated bounds, surjectivity
at the distinguished simple datum and ordinary inducing blocks for the
critical place. For each side, `FamilyTraces.ProbesAt` requires cofinal
rows for one choice of the representations realizing its characters.
This includes the placements at the distinguished place. For the added
piece also assume lifting at its coordinate, finite range on Hecke bounds,
the two product identities and a decomposition of the negative space.
The cofinal rows for the two sides can be chosen independently.

For **all** realizations of the indicated irreducible characters on that
side, `FamilyProbes` asserts surjectivity of the family projection, leading
orbit isolation and interpolation on finite selections of basis labels.
For every choice of relative characters it gives
`SpectralSide.SupplementaryVanishing`. Thus if the total on products is
a finite basis expansion with coefficients zero on the trivial classes,
all pieces and all its supplementary coefficients vanish. In the same
circumstances every individual weight of the discrete or enlarged expansion
vanishes. The relative characters affect neither the tests nor the basis
in this implication. No expansion identity for the local packet is needed
for this step. The result leaves the realization of the cofinal rows and
the inducing blocks as hypotheses.
