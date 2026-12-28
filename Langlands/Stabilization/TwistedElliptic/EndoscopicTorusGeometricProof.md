# Proof of the geometric conditions on an endoscopic torus model

`endoscopicTorusGeometric` proves `EndoscopicTorusGeometricStatement`: every
endoscopic torus model `Y : EndoscopicTorus L` over a field $F$ satisfies
`Y.Geometric`. The theorem `EndoscopicTorus.geometric` assembles seven lemmas, one for
each conjunct. Geometric points are morphisms from the spectrum of
`AlgebraicClosure F` over $F$, and maps on geometric points are composition.

- `incl_injective`. The inclusion `Y.R.t` of the maximal torus is a closed subgroup
  (`Y.R.maxT`), so its underlying morphism of schemes is a closed immersion, hence a
  monomorphism in the category of schemes over $F$. `StableIndexCount.onPoints_injective`
  turns this into injectivity on geometric points.
- `mem_incl_range_of_central`. The group of a quasi-split chart is connected reductive,
  so `maximalTorusCentralizer` identifies the image of `Y.R.t` with its own centralizer.
  A central point centralizes every point of the torus, so the centre lies in the image
  of `Y.R.t`; a central geometric point is therefore the image of a geometric point of
  the torus.
- `incl_twist`. Both sides are compositions with morphisms of schemes; the field
  `restricts` (`twistT ≫ t = t ≫ θ*`) and associativity give the equality.
- `geometricExact`. A torus is affine (`RelativeTorus.IsTorus.isAffineHom`), so the
  quotient morphism `Y.R.v` between the affine schemes of $T$ and $V$ is quasi-compact.
  The field `Y.R.quotient` says that it is surjective and locally of finite
  presentation, and that its kernel is the subgroup `Y.R.S` pulled back along `Y.R.t`.
  `exists_affinePoint_lift` lifts every point of $V$ with coefficients in an
  algebraically closed field $K$ to $T$, which is the surjectivity; the kernel condition
  follows from `mem_range_kernelι_iff` and `SubgroupFunctor.mem_comap`.
- `conorm_surjective`. The same lifting argument applies to the coinvariant quotient
  `Y.norm`, which is an fppf quotient between tori by the field `Y.quotient`, with
  $K$ = `AlgebraicClosure F`.
- `conorm_eq_one_iff`. By `Y.quotient` the kernel of `Y.norm` is the image of
  `Y.image`; `mem_range_kernelι_iff` and `SubgroupFunctor.mem_range` translate this into
  the statement on geometric points.
- `image_v_onPoints`. This is the field `difference` evaluated on geometric points, after
  writing `Y.twist` as composition with `twistT` (`InnerFormTransport.geomAut_apply`).
