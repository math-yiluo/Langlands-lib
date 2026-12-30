# Correcting the chamber by the local Weyl group

`MW.Local.geometry` supplies the geometric facts for Mœglin–Waldspurger, vol. 2, VII.1.1, (3)–(4), for every frame. The neutral-group transport and fixed-point equations are proved in `MWNeutral`.

Write $H_q$ for the connected centralizer of $q\theta$ and $(B,T)$ for the preserved ambient pair. Since $q\in T$, the pair is preserved by $q\theta$. The theorem `direction` applies `fixedNeutralReductive` and finds a regular cocharacter defining $B$ which lifts to $H_q$. Its parabolic in $H_q$ is the intersection with $B$ by functoriality for closed inclusions. It is a Borel by `DynamicBorel.restrict_borel`.

A normalizer of $T$ in $H_q$ acts on $T$ by an automorphism commuting with the twist. Indeed $q\theta(n)=nq$ and $q$ centralizes all of $T$. The automorphism therefore preserves the kernel of the conorm in both directions and acts on the quotient. This gives `carries`.

For `adjust`, take a normalizer $u$ identifying $H_q$ with $H_r$. Its transport of the direction at $q$ lands in $H_r$ by the closed-subgroup test on algebraically closed points. Inside $H_r$, compare this direction with the one defining $B$ at $r$. The inverse of the normalizer from `DynamicBorel.compareBorels` corrects $u$ on the left. Pullback of the dynamic parabolics along the inclusion of $H_r$ verifies the Borel test for the corrected lift.

For `rigid`, an element of $H_q$ preserving this test normalizes the induced Borel. By `borelNormalizer` it belongs to that Borel and hence to $B$. An ambient torus normalizer in $B$ centralizes $T$ by `WeylBorel.normalizer_in_borel_centralizes`. The centralizer is $T$ itself, so the action on the quotient is trivial.
