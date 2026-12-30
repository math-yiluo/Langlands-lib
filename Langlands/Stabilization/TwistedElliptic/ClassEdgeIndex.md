# Finite index of the class edge

`TorusResolution.finiteIndex_classEdge` proves that the image of the adelic
points of the degree-zero torus has finite index in the zeroth cohomology
of the adelic-class complex of a torus resolution. The proof adapts the
finite-level comparison of `ThreeToriKernelProof` to the quotient by this
edge image. The first differential of a resolution is finite, which makes
it possible to account for the first two coordinates by a boundary alone.

## The first differential

The resolution square identifies the composite of the lift between simply
connected covers and the ambient covering and derived inclusion with a finite
morphism. On the other side of the square the covering is finite and all
subsequent maps are closed immersions, including the inclusion of the identity
component. The map following the lift is finite, hence separated. It follows
that the lift itself is finite. Restricting to the compatible tori gives the
finite first differential by `isFinite_torusRestriction`. Finiteness survives
base change, so `cocharacterMapInt_injective_of_isFinite` gives injectivity on
cocharacters at every finite Galois level.

## Bounding images of finite families

Let `D` be the three tori and let `residue` send a cocycle to its class modulo
`D.classEdge.range`. Every total boundary has trivial residue. We estimate
images of sets of cocycles by `finite_image`. Suppose that in any finite family
one can assign labels in a fixed finite set `Y`, with ratios of residues of
members carrying the same label in a fixed finite set `M`. Choose one index
per occurring label. The label together with the ratio to that index determines
the residue. An infinite image would supply a family of `|Y × M| + 1` distinct
residues and thus an injection into `Y × M`, a contradiction. This allows the
cohomological bounds to use a splitting field that depends on the finite family.

## Fixed classes and comparison at a common level

Write a total cocycle as `(a,b,c)` in order of decreasing cochain degree.

For `a = b = 1`, the last entry `c` is fixed. The edge defined on fixed
classes kills those admitting a fixed geometric adelic representative
after passage to the quotient. Indeed, the last torus is affine, so
`exists_extend_of_fixed` descends such a representative to an adelic
point. The resulting edge class has trivial residue. Thus
`KernelLevel.finite_fixed_image` gives a finite image `M` for these
last-coordinate cocycles.

For an arbitrary finite family, `KernelLevel.common_level` supplies models
over one finite Galois splitting field. Choose a representative of its
fundamental class. `Model.exists_form` puts each pair of higher cochains
in the form used in `KernelTensor`. Its cocharacter of the middle torus
gives a label in `KernelLevel.Bound D`, the torsion in the geometric
coinvariants modulo the first differential. The norm relation gives
torsion by `coord_torsion`, and `finite_bound` gives finiteness of this
label set independently of the field.

For equal labels, `coord_kernel` and `KernelTensor.compare` express the
difference of the first two cochains as a boundary plus a fundamental
class evaluated on an invariant cocharacter in the kernel of the first
differential. Injectivity forces this cocharacter to vanish. Evaluating
the remaining cochains and pulling back along Galois restriction gives
a total boundary in the multiplicative model of `TotalZero`. Dividing
the ratio of the cocycles by that boundary leaves its residue unchanged
and its first two entries equal to one. The ratio of residues therefore
belongs to `M`.

Thus the whole image of `residue` is finite. Both quotient maps in its
definition are surjective, which gives the claimed finite index.
