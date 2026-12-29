# Geometric alignment of tori in twisted centralizers

`EllipticCharacters.align` supplies the geometric conjugation used in comparing
rational characters in `SplitMeasureInputs`. Let $G$ be connected reductive
over a field $F$ of characteristic zero. Suppose $p\theta$ and $q\theta$ are
quasi-semisimple. Given a maximal $F$-torus $S$ in the identity component of
the full centralizer of $q\theta$, the theorem gives $x\in G(\bar F)$ and a
homomorphism $v:S_{\bar F}\to (I_p)_{\bar F}$, where $I_p$ is the stable
centralizer. Its composite into $G_{\bar F}$ is conjugation by $x$ on the
original inclusion. This step uses neither ellipticity nor a finite-order
hypothesis on the automorphism.

Write $a=\operatorname{Int}(q)\theta$ and $b=\operatorname{Int}(p)\theta$
over $\bar F$. Choose preserved Borel pairs $(B,T)$ for $a$ and $(B',T')$
for $b$.

* In `move_to_torus`, `QuasiSemisimpleFixed.exists_fixed_cocharacter` gives
  an $a$-fixed cocharacter $z$ whose centralizer is $T$. It factors through
  the identity component of the fixed group since its source is a split
  torus. The theorem `exists_homConjugate_of_isMaximalTorus` conjugates $z$
  into the given maximal torus inside that component. The inverse
  conjugation moves the given torus to a torus containing $z$. This torus
  centralizes $z$, so it lies in $T$, and $a$ still fixes it pointwise.
* In `intertwine`, let $u$ conjugate $(B,T)$ to $(B',T')$. For
  $d=pq^{-1}$ one has $b=\operatorname{Int}(d)a$. Put $y=d\,a(u)$, so
  $b\operatorname{Int}(u)=\operatorname{Int}(y)a$. By `transport_range`,
  $y$ carries the same pair to the same target. Thus $u^{-1}y$ normalizes
  $T$ and preserves $B$. The freeness clause of `weylBorelSimplyTransitive`
  shows that it centralizes $T$. As $a$ preserves $T$, conjugation by $u$
  intertwines $a$ and $b$ on $T$.
* `conjugate_fixed` composes these conjugations. The resulting torus is
  fixed pointwise by $b$. In `factor_fixed`, the fixed subgroup is
  represented by the base change of the full centralizer, by
  `OrbitalSign.full_represents_baseChange`. The torus map factors through
  its identity component. The comparison `IdentityComponent.baseChangeIso`
  and `Centralizer.neutral_le_stable` give the desired map into the base
  change of $I_p$.

For the initial maximal torus, `maximalTorusBaseChange` and the same
identity component comparison justify working with the geometric full
centralizer. All containment and factorization arguments use group-scheme
morphisms, so the conclusion is an equality of homomorphisms on every
test scheme over $\bar F$.
