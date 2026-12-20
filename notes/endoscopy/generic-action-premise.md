# The generic-action premise of AGIKMS Theorem D.2.1

Source: Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix D.2 (the assumptions before Theorem D.2.1), §1.8 (Theorem 1.8.1) and
§6.3 (the lemma computing `⟨ũ, π̃_M⟩ π̃_M(w_u)`).

## The premise

Let `P = MN` be a proper parabolic subgroup, `φ_M` a tempered parameter of
`M`, and `π_{M,𝔴}` the unique `𝔴_M`-generic member of its packet. By
Rodier's heredity, `I_P(π_{M,𝔴})` has a unique `𝔴`-generic constituent `π_𝔴`.
The operator `⟨u, π̃_{M,𝔴}⟩ R_P(w_u, π̃_{M,𝔴}, φ_M)` preserves `π_𝔴` and acts
on it by a scalar. Theorem D.2.1 assumes that this scalar is `1`. The paper
derives this for classical groups from Theorem 1.8.1(1) and the lemma of §6.3.

In the Library the premise is the predicate
`Langlands.Endoscopy.Tempered.FixesGeneric`, which is a hypothesis of
`Langlands.Endoscopy.Tempered.GenericCoefficientStatement`.

## Reduction to Whittaker functionals

The following statement modules break the premise into Whittaker-functional
inputs.

1. `Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerStatement`. A family
   of self-intertwiners `T b` gives `FixesGeneric T D U χ` if two conditions
   hold wherever the `(U, χ)`-functionals of `R b` are nonzero. They must form
   a line, and `T b` must preserve a nonzero one. Irreducibility of the
   summands is the only other input. The module
   `Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerProof` proves it as
   the theorem `fixesGenericOfWhittaker`.
2. `Langlands.Endoscopy.Tempered.SelfMapFixesGenericStatement`. This case is
   the paired operators `w.selfMap (π b) (R b) (A b)` on `P.ind (π b)`. Three
   hypotheses together give `FixesGeneric`: the functionals form a line;
   Theorem 1.8.1(1), as `Ωw ∘ R b = Ω` for some nonzero `Ω`; and the
   compatibility `Ω ∘ P.map (A b) = Ωw` of the paired extension `A b` with the
   functionals. The module
   `Langlands.Endoscopy.Tempered.SelfMapFixesGenericProof` proves it as the
   theorem `selfMapFixesGeneric`.
3. The compatibility in 2 compares two Jacquet functionals, each continued to
   zero along its own line of twists. The relevant statements are:
   - `Langlands.Endoscopy.GenericIntertwining.JacquetNaturalityStatement`, for
     a Levi equivalence constant along the line;
   - `Langlands.Endoscopy.GenericIntertwining.JacquetComparisonStatement`, a
     criterion by one flat test section on which both Jacquet integrals have the
     same nonzero value;
   - `Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonStatement`.
     This replaces the test section by the geometry of the open cell
     `P · w⁻¹ · U_w` and needs only `ω ∘ e = ω'` and `ω' ≠ 0` for the Levi
     functionals.

   The modules `JacquetNaturalityProof`, `JacquetComparisonProof` and
   `OpenCellComparisonProof` in `Langlands.Endoscopy.GenericIntertwining`
   prove these three statements as the theorems `jacquetNaturality`,
   `jacquetComparison` and `openCellComparison`. The proof of
   `openCellComparison` uses a compact open subgroup `N₀` of `U_w` that lies in
   both compact open subgroups and on which `χ` is trivial. It builds the
   section of the induced representation that is supported on `P · w⁻¹ · N₀`
   and takes a value `v` with `ω'(v) ≠ 0` at `w⁻¹`. It continues this section
   flatly along both lines. Along each line the Jacquet integral is then the
   constant `μ(N₀) · ω'(v)`, and the theorem `jacquetComparison` concludes.

## Inputs left as hypotheses

These statements keep the following inputs explicit.

- **Multiplicity one for the induced representation.** By definition,
  `Parabolic.ind π` is
  `Induction.normalizedSmoothInduced D.P D.half (π.comp D.split.projection)`.
  This is the induced representation of
  `Langlands.Whittaker.BruhatHeredityStatement` with `q = D.split.projection`
  and `δ = D.half`. Under the hypotheses of that statement, there is a linear
  equivalence `functionals Uₘ χₘ π ≃ₗ[ℂ] functionals U χ (D.ind π)`. Those
  hypotheses are: `P` and `U` closed, `P \ G` compact, every compact subset
  of `U` in a compact subgroup, `ker χ` open, the Bruhat geometry `HeredityGeometry` with the
  Levi character `χₘ`, and a smooth inflation of `π`. So the finrank-one
  hypothesis of 1 and 2 follows from uniqueness of Whittaker models for the
  Levi, a product of general linear groups and a smaller classical group,
  together with `HeredityGeometry` for the classical group. The module
  `Langlands.Representation.Whittaker.BruhatHeredityProof` proves the heredity
  as the theorem `Langlands.Whittaker.bruhatHeredity`.
- **Theorem 1.8.1(1).** This is the equation
  `Langlands.Endoscopy.GenericIntertwining.Lift.WhittakerEquation` in the
  module `Langlands.Endoscopy.GenericIntertwining.Equations`.
- **The paired extension.** The operator `A b` is
  `⟨ũ, π̃_M⟩ π̃_M(w_u)` from the extension of `π_{M,𝔴}` to `M ⋊ ⟨w_u⟩`.
  The lemma of §6.3 identifies it in two cases: as `⟨s₀, π₀⟩ π_M(w̃_u)` when
  `u = s₀`, and as `𝒜_{w_u} ⊗ id_{π₀}` when `u = u₁`. The input needed
  here is that `A b` preserves the Levi Whittaker functional `ω`.
- **Open-cell geometry of the classical group.** These are the hypotheses of
  `OpenCellComparisonStatement`, for the standard parabolic `P` of an
  isotropic flag and the maximal unipotent subgroup `U` with its generic
  character `χ`:
  - `P` and `U_w` are closed;
  - `(p, n) ↦ p · w⁻¹ · n` is an open embedding of `P × U_w` into `G`;
  - the representative `w` lies in the compact open subgroups used for the
    continuation;
  - the kernel of `χ` on `U_w` is open;
  - the inflation of the inducing representation to `P` is smooth.
  The module `Langlands.Endoscopy.GenericIntertwining.BlockModels` gives the
  block parabolics `BlockModels.standard` of `GL_N` as instances of
  `GenericIntertwining.Parabolic`. For the classical groups below, over a
  p-adic field, `G` is a matrix subgroup of `GeneralLinear` with the subspace
  topology. In place of the smoothness of the inflation, the statements give
  the continuity of the Levi projection `P → M`, from which the smoothness
  follows for a smooth inducing representation.
  - *Split `Sp_{2n}` and `SO_{2n+1}`.* The module
    `Langlands.Endoscopy.Classical.SplitBCJacquetCell` defines the data
    `standardParabolic F c`, `jacquetCell F c` and the compact open subgroup
    `integralModel F b n`. The module
    `Langlands.Endoscopy.Classical.SplitBCOpenCellStatement` states the
    hypotheses above for these data as
    `Langlands.Endoscopy.SplitBC.OpenCellHypothesesStatement`, and the module
    `Langlands.Endoscopy.Classical.SplitBCOpenCellProof` proves it as
    `Langlands.Endoscopy.SplitBC.openCellHypothesesStatement`. The statement
    `Langlands.Endoscopy.SplitBC.LeviHypothesesStatement` of the module
    `Langlands.Endoscopy.Classical.SplitBCLeviStatement` identifies `P` with
    the stabilizer of the isotropic flag and `M` with the product
    `GL_{k₁} × … × GL_{k_t} × G₀`; the module
    `Langlands.Endoscopy.Classical.SplitBCLeviProof` proves it as
    `Langlands.Endoscopy.SplitBC.leviHypothesesStatement`.
  - *Quasi-split `SO_{2m+2}`*, with a split or nonsplit binary plane of
    discriminant `d`. The module
    `Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell` defines the data
    `standardParabolic F s`, `jacquetCell F s` and the compact open subgroup
    `integralModel F s` on the matrix model
    `EvenOrthogonal.MatrixModel.points m d`. The module
    `Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement` states the
    hypotheses above for these data as
    `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.OpenCellHypothesesStatement`,
    and the module
    `Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof` proves it as
    `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.openCellHypothesesStatement`.
    The statement
    `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.LeviHypothesesStatement` of
    the module `Langlands.Endoscopy.Classical.EvenOrthogonalLeviStatement`
    gives an isomorphism from the group `EvenOrthogonal.special m d` onto the
    matrix model carrying `s.connectedP` onto `P` and `s.connectedM` onto `M`.
    It identifies `M` with `s.cuts.Blocks F × special (m - s.cuts.last) d`
    when `s` has no wing or `s.cuts.last = m`, and with `c.finish.Blocks F`
    for the flag `⟨c, some r⟩` with a wing `r`, `r ^ 2 = d`. The module
    `Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof` proves it as
    `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.leviHypothesesStatement`.
  - *Groups not covered.* These modules do not realize the quasi-split
    unitary groups `U_N`. For the Siegel parabolic of a hyperbolic hermitian
    space, the module `Langlands.Group.Unitary.Hyperbolic` defines
    `siegelParabolic` and `weylElement`, and the module
    `Langlands.Group.Unitary.BigCell` proves
    `UnitaryGroup.isInBigCell_iff_det_ne_zero`. The statements above concern
    the connected group `SO_{2m+2}`, not the disconnected group `O_{2m+2}` of
    AGIKMS D.2.2. For the latter, the module
    `Langlands.Endoscopy.Classical.EvenOrthogonalParabolic` defines the
    parabolic `s.parabolic`, the Levi `s.levi` and the group
    `EvenOrthogonal.pairNormalizer m d`, the group `T` of AGIKMS §1.2.
