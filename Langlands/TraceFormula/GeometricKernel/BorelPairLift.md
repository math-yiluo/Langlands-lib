# Lifting stable Borel pairs along homomorphisms with central kernel

This module proves `exists_stableBorelPair_lift`. Over an algebraically closed field `k`, let
`q : J ⟶ H` be a homomorphism of connected reductive groups that is flat, surjective and
locally of finite presentation, with central kernel (`IsCentral (kernelι q)`), and let
automorphisms `σ` of `J` and `τ` of `H` satisfy `σ ≫ q = q ≫ τ`. If `τ` preserves a Borel
pair `(a, b)` of `H` (`a ≫ τ = e ≫ a` and `b ≫ τ = d ≫ b` for automorphisms `e`, `d`), then
`σ` preserves a Borel pair of `J`: the preimage of `(a, b)` under `q`.

Classically, Borel subgroups and maximal tori of `J` correspond to those of `H` by taking
images and preimages under a central isogeny: a surjective homomorphism maps Borel subgroups
and maximal tori onto Borel subgroups and maximal tori (A. Borel, *Linear algebraic groups*,
2nd ed., GTM 126, §IV.11), and a central kernel lies in every Borel subgroup and every
maximal torus.

## Preimages (any base scheme)

- `range_comp_le_of_range_eq_comap`: if the range of `i : P ⟶ J` is the preimage under `q` of
  the range of `a : C ⟶ H`, and `a ≫ τ = f ≫ a`, then the range of `i ≫ σ` is contained in
  the range of `i`.
- `exists_iso_of_range_eq_comap`: if moreover `i` is a closed subgroup and `e : C ≅ C`
  satisfies `a ≫ τ = e ≫ a`, then `i ≫ σ = e' ≫ i` for an automorphism `e'` of `P`. Applied
  to `σ` and to `σ⁻¹`, the previous lemma gives equality of the ranges of `i ≫ σ` and `i`,
  and `IsClosedSubgroup.sourceIsoOfRangeEq` gives `e'`.
- `range_eq_comap_of_fppf`: if `i` and `a` are closed subgroups, `i ≫ q = p ≫ a` for a flat
  surjection `p` locally of finite presentation, and the kernel of `q` lies in the range of
  `i`, then the range of `i` is the preimage of the range of `a`
  (`SubgroupFunctor.IsFppfImage.comap_eq_of_kernel_le`).

## Preimages of Borel subgroups and maximal tori (algebraically closed field)

- `exists_borel_range_eq_comap`: every Borel subgroup `a` of `H` is the image of a Borel
  subgroup `i` of `J` whose range is the preimage of the range of `a`.
  `CentralIsogenyBorelPreimage.exists_isBorelSubgroup_center_le` gives a Borel subgroup `i₁`
  of `J` containing the centre, hence the kernel. Its image under `q`
  (`HomImage.exists_image`) is a Borel subgroup of `H`
  (`CentralIsogenyBorelPreimage.isBorelSubgroup_image`). `borelConjugacy` conjugates it onto
  `a` by a rational point `x` of `H`. Its lift `g` (`rationalPointLift`) conjugates `i₁` to
  `i₀ = i₁ ≫ Int(g)`, a Borel subgroup (`IsBorelSubgroup.comp_iso`) with
  `i₀ ≫ q = p₀ ≫ a` (`innerIso_hom_comp`) that still contains the central kernel
  (`IsCentral.comp_innerIso_hom`). `range_eq_comap_of_fppf` concludes.
- `exists_torus_range_eq_comap`: the same for maximal tori. Take a maximal torus `j₁` of `J`
  (`maximalTorusExistence`). Its image is commutative and a torus, because `j₁` is a split
  torus (`IsTorus.isSplitTorus_of_finiteGaloisSplitting`) and the image map is schematically
  dominant. It is a maximal torus of `H` by `IsMaximalTorus.image_of_centralFppfHom`.
  `maximalTorusConjugacy` and a lifted rational point conjugate `j₁` to a maximal torus `j₀`
  with `j₀ ≫ q = p₀ ≫ b`. The central kernel lies in the centralizer of `j₀`, which is `j₀`
  (`center_le_torusCentralizer`, `maximalTorusCentralizer`). `range_eq_comap_of_fppf`
  concludes.

## The proof of `exists_stableBorelPair_lift`

Let `(a, b)` be the `τ`-stable Borel pair with `b = f ≫ a`. Take the preimages `i` of `a` and
`j` of `b` from `exists_borel_range_eq_comap` and `exists_torus_range_eq_comap`. The range of
`j` lies in the range of `i`, because the range of `b` lies in that of `a`, so
`IsRepresentedBy.factorHom` factors `j` through `i` and `(i, j)` is a Borel pair.
`exists_iso_of_range_eq_comap` gives the automorphisms `e'` of the Borel subgroup and `d'` of
the torus with `i ≫ σ = e' ≫ i` and `j ≫ σ = d' ≫ j`.
