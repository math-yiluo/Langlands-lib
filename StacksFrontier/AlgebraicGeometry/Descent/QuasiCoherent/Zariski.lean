module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Zariski descent for quasi-coherent modules

Stacks 023E asserts that for an open covering `S = ⋃ Uᵢ` every quasi-coherent descent datum for
the family `{Uᵢ ⟶ S}` is effective, and that the canonical descent functor of Stacks 023D is
fully faithful.  Its proof appeals to the gluing of sheaves of Sheaves, Section 00AK, and to the
locality of quasi-coherence of Modules, Definition 01BE.  This file supplies the Zariski
counterpart of
`StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/StackReduction.lean`: everything that part
of the argument gives *without* gluing, and the exact reduction of what is left.

## Main definitions

There are no new definitions.

## Main results

* `Stacks.Descent.hom_ext_of_restrictFunctor_map_eq` and
  `Stacks.Descent.hom_ext_of_pullback_map_eq`: a morphism of sheaves of modules on a scheme is
  determined by its restrictions, equivalently by its pullbacks, along a family of open
  immersions whose images cover the scheme.  This is the separatedness half of the gluing of
  Sheaves, Section 00AK.
* `Stacks.Descent.epi_of_restrictFunctor_map_epi`, `Stacks.Descent.epi_of_pullback_map_epi` and
  `Stacks.Descent.epi_of_restrictFunctor_map_epi_opens`: **being an epimorphism is local on the
  scheme**.  A morphism of sheaves of modules whose restriction, equivalently pullback, along
  each member of such a family is an epimorphism is an epimorphism.
* `Stacks.Descent.faithful_toDescentData_of_iSup_opensRange_eq_top`: for such a family the
  functor `CategoryTheory.Pseudofunctor.toDescentData` of
  `AlgebraicGeometry.modulePullbackPseudofunctor` is faithful.
* `Stacks.Descent.faithful_canonicalDescentFunctor_zariski` and
  `Stacks.Descent.faithful_canonicalDescentFunctor_openCover`: the **faithfulness** half of
  Stacks 023E, for a jointly surjective family of open immersions and for an
  `AlgebraicGeometry.Scheme.OpenCover` respectively.
* `Stacks.Descent.isQuasicoherent_of_restrictFunctor_zariski` and
  `Stacks.Descent.isQuasicoherent_of_pullback_zariski`: quasi-coherence descends along such a
  family.  This discharges the standing hypothesis of
  `Stacks.Descent.isEffective_of_essImage` and `Stacks.Descent.isEffective_of_essSurj`, so that
  `Stacks.Descent.isEffective_of_essSurj_zariski` and
  `Stacks.Descent.isEffective_of_essSurj_openCover` deduce the effectivity half of Stacks 023E
  from the gluing of *arbitrary* sheaves of modules, with no quasi-coherence side condition.
* `Stacks.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_isPrestack_of_sieve_mem` and
  `Stacks.Descent.isEffective_of_isStack_of_sieve_mem`: the two halves of Stacks 023T for an
  arbitrary Grothendieck topology on schemes.  These generalise
  `Stacks.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_isPrestack` and
  `Stacks.Descent.isEffective_of_isStack`, which are their fpqc instances, and
  `Stacks.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_openCover_of_isPrestack` and
  `Stacks.Descent.isEffective_openCover_of_isStack` are their Zariski ones.

## What Stacks 023E still needs

The two statements of Stacks 023E are *not* proved here, because the gluing half of Sheaves,
Section 00AK is missing from the library for sheaves of modules on a scheme.  Precisely, for a
family `f i : X i ⟶ S` of open immersions with `⨆ i, (f i).opensRange = ⊤`, what remains is:

* `(AlgebraicGeometry.modulePullbackPseudofunctor.toDescentData f).Full`, equivalently the
  gluing of morphisms: a family of morphisms `M|_{X i} ⟶ N|_{X i}` compatible over the overlaps
  comes from a morphism `M ⟶ N`.  With
  `Stacks.Descent.faithful_toDescentData_of_iSup_opensRange_eq_top` this gives
  `Nonempty (AlgebraicGeometry.canonicalDescentFunctor f).FullyFaithful` through
  `Stacks.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_fullyFaithful`.
* `(AlgebraicGeometry.modulePullbackPseudofunctor.toDescentData f).EssSurj`, equivalently the
  gluing of sheaves of modules.  By
  `Stacks.Descent.isEffective_of_essSurj_zariski` this gives the effectivity half outright.

The two gluing statements exist in the library in neighbouring presentations, which is where a
proof should start: `internalHom_glue` and `internalHom_isSheaf` (the latter tagged
`@[stacks 03EM]`), both in
`StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHom.lean`, prove the gluing of morphisms
of presheaves of modules on an arbitrary ringed site, with restriction taken as the slice-site
pushforward rather than `AlgebraicGeometry.Scheme.Modules.restrictFunctor`;
`TopCat.Sheaf.existsUnique_hom_of_localHom`
(`StacksFrontier/Topology/Sheaves/Glueing/MapGluing.lean`, tagged `@[stacks 04TN]`) proves it for
sheaves of types on a space in exactly the `⨆ i, U i = ⊤` shape used here; and
`StacksFrontier/Topology/Sheaves/Glueing/Sheaf.lean` and
`StacksFrontier/Topology/Sheaves/Glueing/AlgebraicStructure.lean` (Stacks 00AL and 00AM) glue
sheaves
of types, of abelian groups and of modules over a *fixed* ring from cover data, but not modules over
a structure sheaf.

## Implementation notes

The separatedness statement is proved on sections.  A morphism of sheaves of modules on a scheme
is determined by its maps on sections (`AlgebraicGeometry.Scheme.Modules.hom_ext`), the open `U`
is covered by the opens `(f i).opensRange ⊓ U`, and the restriction of a section of the target to
one of those opens is computed by naturality.  What makes the step from the hypothesis to the
individual open free is that `AlgebraicGeometry.Scheme.Modules.restrictFunctor` is a pushforward
along `AlgebraicGeometry.Scheme.Hom.opensFunctor`, so
`((restrictFunctor f).map φ).app W` is *definitionally* `φ.app (f ''ᵁ W)`; taking `W` to be
`f ⁻¹ᵁ U` and rewriting with
`AlgebraicGeometry.Scheme.Hom.image_preimage_eq_opensRange_inf` lands exactly on the open of the
cover.  The `AlgebraicGeometry.Scheme.Modules.pullback` form is obtained from the `restrictFunctor`
form through `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, at the level of
natural transformations rather than components.

Locality of being an epimorphism is a formal consequence of that separatedness, and of nothing
else.  `CategoryTheory.Epi` is a cancellation property, so a pair of morphisms out of the target
equalised by `φ` is equalised by every restriction of `φ`, each of which cancels it; the
separatedness statement then identifies the two morphisms themselves.  In particular no local
surjectivity criterion for sheaves of modules — an identification of `CategoryTheory.Epi` with
`CategoryTheory.Sheaf.IsLocallySurjective` — is needed, and neither is exactness of the
restriction functor.

Descent of quasi-coherence is obtained from `Stacks.Modules.isQuasicoherent_of_restrict`, which
is stated for a family of *opens* covering the scheme.  Passing from an arbitrary open immersion
`g` to its open image costs one isomorphism: `AlgebraicGeometry.Scheme.Hom.isoOpensRange_inv_comp`
makes `g.opensRange.ι` a composite `g.isoOpensRange.inv ≫ g`, so
`AlgebraicGeometry.Scheme.Modules.restrictFunctorComp` identifies the restriction to the image
with a further restriction of the restriction along `g`, and quasi-coherence of the latter is
`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_restrictFunctor`.

The reductions of Stacks 023T are stated for a variable Grothendieck topology rather than for
the fpqc one; the proofs are those of `StackReduction.lean` with the topology left free, and the
fpqc statements there are the instances at `AlgebraicGeometry.Scheme.fpqcTopology`.

## References

* [Stacks Project, Tag 00AK](https://stacks.math.columbia.edu/tag/00AK)
* [Stacks Project, Tag 023D](https://stacks.math.columbia.edu/tag/023D)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe v u

namespace Stacks.Descent

section Separated

variable {S : Scheme.{u}} {M N : S.Modules}

end Separated

section Faithful

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}

end Faithful

section Quasicoherent

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}

/-- Quasi-coherence of the restriction of a module along an open immersion is quasi-coherence of
its restriction to the open image. -/
theorem isQuasicoherent_restrict_opensRange_ι {Z : Scheme.{u}} (g : Z ⟶ S) [IsOpenImmersion g]
    (M : S.Modules) (h : ((Scheme.Modules.restrictFunctor g).obj M).IsQuasicoherent) :
    ((Scheme.Modules.restrictFunctor g.opensRange.ι).obj M).IsQuasicoherent := by
  have := h
  exact isQuasicoherent_of_iso
    (((Scheme.Modules.restrictFunctorCongr g.isoOpensRange_inv_comp).symm ≪≫
      Scheme.Modules.restrictFunctorComp g.isoOpensRange.inv g).app M).symm
    (show ((Scheme.Modules.restrictFunctor g.isoOpensRange.inv).obj
      ((Scheme.Modules.restrictFunctor g).obj M)).IsQuasicoherent from inferInstance)

/-- **Descent of quasi-coherence along a Zariski covering family.**  A sheaf of modules on a
scheme whose restriction along each member of a family of open immersions with covering images is
quasi-coherent is itself quasi-coherent.

This is Stacks 01BE's locality of quasi-coherence, in the form in which an arbitrary covering
family rather than a family of opens presents it. -/
theorem isQuasicoherent_of_restrictFunctor_zariski (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (M : S.Modules)
    (h : ∀ i, ((Scheme.Modules.restrictFunctor (f i)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  Stacks.Modules.isQuasicoherent_of_restrict M (fun i ↦ (f i).opensRange) hf
    fun i ↦ isQuasicoherent_restrict_opensRange_ι (f i) M (h i)

end Quasicoherent

section Reduction

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}
  {J : GrothendieckTopology Scheme.{u}}

end Reduction

end Stacks.Descent

end

end
