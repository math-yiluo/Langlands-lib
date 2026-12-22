# Images of stable Borel pairs and inner iterates of a twist

This module proves that a point lies in a maximal torus when conjugation by it is a power
of an automorphism that fixes a Borel pair. The setting is a central fppf surjection
$q : J \to H$ of connected reductive groups over an algebraically closed field $K$. The
automorphisms are $\sigma$ of $J$ and $\tau$ of $H$ with $q \circ \sigma = \tau \circ q$,
and $\sigma$ preserves a Borel pair $T \subseteq B$ of $J$. If the $m$-th power of $\tau$
is conjugation by a rational point $w$ of $H$, then $w$ lies in a maximal torus of $H$.

The argument is the classical one. The image of a Borel pair under a surjection of
connected groups is a Borel pair (A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126,
Prop. 11.14), and a point whose conjugation preserves a Borel pair $(B, T)$ of a connected
reductive group normalizes both $B$ and $T$. It therefore lies in
$N_B(T) = T$ by the normalizer theorem $N_G(B) = B$ (ibid., Thm. 11.16) together with
$N_B(T) = Z_B(T) = T$ in a connected solvable subgroup of a reductive group.

## Main theorem

`exists_maximalTorus_of_iterate_eq_innerIso` takes:

- a field `K : Type u` with `[IsAlgClosed K]`, group schemes `J H` over `Spec K` with
  `IsConnectedReductive J` and `IsConnectedReductive H`;
- a homomorphism `q : J ⟶ H` whose underlying morphism of schemes is flat, surjective and
  locally of finite presentation, with `IsCentral (kernelι q)`;
- automorphisms `σ : J ≅ J` and `τ : H ≅ H` with `σ.hom ≫ q = q ≫ τ.hom`;
- a Borel pair `i : B ⟶ J`, `j : T.toGrp ⟶ J` (`IsBorelPair i j`, with `T` a commutative
  group scheme) together with automorphisms `e : B ≅ B` and `d : T.toGrp ≅ T.toGrp` such
  that `i ≫ σ.hom = e.hom ≫ i` and `j ≫ σ.hom = d.hom ≫ j`, so that `σ` maps `B` and `T`
  onto themselves;
- `m : ℕ` and a rational point `w : rationalPoints H` with
  `(fun e : H ≅ H => e ≪≫ τ)^[m] (Iso.refl _) = H.innerIso w`, i.e. the `m`-fold composite
  of `τ` is conjugation by `w`.

It concludes that there are a commutative group scheme `D` over `Spec K` and a homomorphism
`b : D.toGrp ⟶ H` with `IsMaximalTorus b`, and a rational point `t : rationalPoints D.toGrp`
with `w = t ≫ b.hom.hom`. So `w` is the image of a rational point of the maximal torus `D`.
The theorem does not assume `0 < m`. For `m = 0` the hypothesis says that conjugation by `w`
is the identity of `H`, and the same proof applies.

## Proof

1. `stableBorelPair_image` maps the `σ`-stable Borel pair of `J` to a `τ`-stable Borel pair
   `a : C ⟶ H`, `b : D.toGrp ⟶ H` of `H`. It factors `i ≫ q` and `j ≫ q` through their
   smooth connected closed images given by
   [`HomImage.exists_image`](../../GroupScheme/HomImage.md). The maps onto the images are
   fppf and schematically dominant, because the images are smooth over a field and hence
   reduced.
   - [`CentralIsogenyBorelPreimage.isBorelSubgroup_image`](../../GroupScheme/CentralIsogeny/BorelPreimage.md)
     makes `C` a Borel subgroup of `H`.
   - `T` is split over the algebraically closed field, so
     `IsSplitTorus.of_schematicallyDominant_hom` makes `D` a split torus. Then
     [`IsMaximalTorus.image_of_centralFppfHom`](../../GroupScheme/Torus/CentralSurjectionMaximalImage.md)
     makes it maximal.
   - The map from `T` to `H` factors through `C`. As `C` is closed and `T → D` is
     schematically dominant, `closedImageFactors` factors the inclusion of `D` through `C`.
   - `stableClosedImage` gives the automorphisms of `C` and of `D` induced by `τ`. It writes
     the image factorization as `j ∘ p`, with `e` the automorphism of the source induced by
     `σ`. Then `τ ∘ j ∘ p` and `j ∘ p ∘ e` are two factorizations through a schematically
     dominant map followed by a closed immersion, and
     [`SchematicImage.isoOfDominantFactorizations_hom_comp`](../../GroupScheme/SchematicImageComparison.md)
     compares them.
2. `iterate_preserves_borelPair` shows by induction on `n` that every iterate
   `(fun e : H ≅ H => e ≪≫ τ)^[n] (Iso.refl _)` preserves a pair of subgroups that `τ`
   preserves. The automorphisms of the subgroups are the corresponding composites. This
   lemma holds over any base scheme and for any two homomorphisms into `H`.
3. Rewriting the `m`-th iterate as `H.innerIso w`, conjugation by `w` preserves the Borel
   pair `(C, D)`.
   [`mem_torus_of_preserves_borelPair`](../../Endoscopy/SimultaneousTransfer/AuxiliaryProjectionTorus.md)
   then writes `w` as the image of a rational point of `D`. The Borel pair supplies
   `IsMaximalTorus b`.

The helper results `stableClosedImage` and `closedImageFactors` hold over an arbitrary base
scheme. `stableBorelPair_image` is the image statement by itself, for use without the
hypothesis on `τ^m`.
