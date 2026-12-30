# Descent to general linear factors for a trivial component group

Arthur, *The endoscopic classification of representations* (2013), §4.5, p. 206, deduces (4.5.1) from the corresponding identity on a proper Levi. On p. 208 the opposite group in the case $r=1$ of (4.5.11) has a torus centralizer when the determinant character on the orthogonal factor is nontrivial. Arthur applies the proper Levi argument in this case. For the complementary case, see §6.4, p. 331, the discussion after (6.4.2). The distinction matters because a single doubled block can give either a connected torus or a group with a reflection.

`SiteLeviSingleStatement` isolates the step after triviality of the component group has been proved. The number of inducing factors can be one. The result also applies to several factors, as in `SiteLeviStatement`.

Take a simple family and component forms $X$ for a parameter $\psi$ with `Subsingleton ψ.Components`. For each index take `SiteLevi.Factor` for its single general linear entry. This includes a unique isotypic part of multiplicity one, the discrete trace and its stability. Assume `SiteLevi.Descends` at the identity component. On each product of a local and an away test, it gives the operator and endoscopic expansions on the Levi, with the two sums of products matching in stable orbital values.

Assuming `HeckeMultiplicityStatement` and `FinitePlaceProductStatement`, every single-copy character in these data agrees with the corresponding lower discrete trace. On the full space of symmetric tests one has

$$ X.\mathrm{op}(x)=X.\mathrm{endo}(s_\psi x) $$

for every component $x$. The triviality of the component group, the lower spectral data and the matching descents are explicit hypotheses. In particular, this implication does not assert triviality for a plane with a reflection.
