# Density of the archimedean Hecke space

`archHeckeDensity` proves `ArchHeckeDensityStatement` of `ArchHecke`: for a
real reductive realization `R` of $G$, a subgroup $Z$ of the center and a
character $\zeta$ of $Z$ with values in the circle, `archHeckeInclusion R Z ζ`
has dense range in the tests `archCompact R Z ζ`, with their locally convex
inductive limit topology. The proof is `denseRange_archHeckeInclusion` in the
namespace `ArchHeckeDensity`. It uses neither the closedness of $Z$ nor the
continuity of $\zeta$.

Write $K$ for the maximal compact subgroup `R.maximalCompact`, $dk$ for its
normalized Haar measure `R.maximalCompactHaar`, and $\mathcal W$ for
`CompactRepresentativeWeights.finiteWeights`, the continuous functions on $K$
whose left translates span a finite-dimensional space.

## Averages of jointly smooth families

A family $F\colon G\to C^\infty(G)$ is jointly smooth (`IsJointFamily`) if
$(x,n)\mapsto F_n(x)$ is smooth on $G\times G$. For a continuous weight $a$ on
$K$ its average is

$$\mathrm{avg}_F(a)(g)=\int_K a(k)\,F_k(g)\,dk ,$$

which is smooth by `CompactManifoldVectorIntegral.contMDiff_weightedIntegral`
(`avg`). A left or right derivative of the members along the curve
$t\mapsto g\exp(tX)$ or $t\mapsto \exp(tX)g$ is again jointly smooth
(`isJointFamily_curve`, from `contMDiff_deriv_zero`), and it commutes with the
average by `CompactManifoldVectorIntegral.mfderiv_weightedIntegral_apply`
(`curveDeriv_avg`). Induction over the two lists of a mixed word gives
`mixed_avg` and `derivative_avg`: every mixed derivative of
$\mathrm{avg}_F(a)$ is the average of the mixed derivatives of the members.

`mem_closure_avg` shows that $F_1$ lies in the closure of
$\mathrm{avg}_F(\mathcal W)$ in `Arch.smoothTopology`. The smooth topology is
induced by the map $\varphi\mapsto(p\mapsto D_p\varphi)$ into the product over
all mixed words $p$ of compact-open topologies. Under this map the averages
become the averages `Arch.kernelAverage` of the continuous kernels
$(k,g)\mapsto D_pF_k(g)$ (`derivKernel`), and
`Arch.mem_closure_finite_kernelAverage` of `ArchWeightApproximation` places
their values at the identity in the closure of the averages with weights in
$\mathcal W$, for all words at once.

## Two-sided averages

For a smooth $\varphi$ the right translates $n\mapsto\varphi(\cdot\,n)$ and the
left translates $n\mapsto\varphi(n^{-1}\,\cdot)$ are jointly smooth families
(`smooth_right`, `smooth_left`, `jointFam`). Their averages are `rightAvg` and
`leftAvg`, and

$$\mathrm{twoSided}(\varphi,a,b)(x)=\int_K a(k)\int_K b(k')\,
\varphi(k^{-1}xk')\,dk'\,dk$$

is the left average of the right average (`twoSided_apply`). Applying
`mem_closure_avg` first to the right family of $\varphi$ and then to the left
family of each right average gives `mem_closure_twoSided`: $\varphi$ lies in the
smooth closure of the set of $\mathrm{twoSided}(\varphi,a,b)$ with
$a,b\in\mathcal W$.

The two-sided averages have the properties required of the Hecke space.

* `twoSidedBilin`: the average is complex bilinear in $(a,b)$, by linearity of
  the integral (`avg_add`, `avg_smul`, `leftAvg_add`, `leftAvg_smul`).
* `twoSided_translate`: by left invariance of $dk$,
  $\mathrm{twoSided}(\varphi,a,b)(k_1xk_2)
  =\mathrm{twoSided}(\varphi,\lambda(k_1^{-1})a,\lambda(k_2)b)(x)$ with
  $\lambda$ the left regular action `CompactRepresentativeWeights.leftRegular`.
* `twoSided_types`: hence all two-sided $K$-translates of
  $\mathrm{twoSided}(\varphi,a,b)$ lie in the image of the product of the two
  finite-dimensional orbit spans of $a$ and $b$ under the bilinear map. This
  image is finitely generated (`Submodule.FG.map₂`), which is the criterion of
  `archTypes_iff`.
* `twoSided_equivariant`: since $Z$ is central,
  $k^{-1}zxk'=z\,k^{-1}xk'$, so the law
  $\varphi(zx)=\zeta(z)^{-1}\varphi(x)$ passes to the average.
* `twoSided_support`: if $\varphi(x)\neq 0$ implies $xZ\in C$, then a nonzero
  value of the average at $x$ forces $x=k\,(k^{-1}xk')\,k'^{-1}$ with
  $\varphi(k^{-1}xk')\neq0$, so $xZ$ lies in $\bar K\,(C\,\bar K)$, where
  $\bar K$ is the image of $K$ in $G/Z$ ($Z$ is normal, being central).

## Passage to the inductive limit

Let $f$ be a test, with support modulo $Z$ in the compact set $C$. The set
$D=\bar K\,(C\,\bar K)$ is compact, and contains $C$ because $1\in\bar K$.
The function $f$ and all its two-sided averages lie in the piece
$N$ = `archCompactFunctions R Z ζ ⊓ supportedOver Z D`. The piece topology
`Arch.pieceTopology` on $N$ is induced from the smooth topology, so
`mem_closure_twoSided` gives $f$ in the closure, within $N$, of its averages
with weights in $\mathcal W$. The inclusion of $N$ into the tests is
continuous, since the coinduced topology of this piece is one term of the
supremum defining the final topology, which is finer than the test topology
(`TestModel.final_le`). Each average is in the range of
`archHeckeInclusion R Z ζ` by `twoSided_types` and the properties above, so
the continuous image of the closure lies in the closure of that range.
