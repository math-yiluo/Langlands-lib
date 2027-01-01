# Outer automorphisms in the character count

Let $D$ be an endoscopic datum with dual group $H$. Let $S$ be the marked torus, $T=Z_{\widehat G}(S)$ the full ambient torus. Assume $Z_H(S)=S$ and the adjustment and inner action properties of `CartanAt`. Write $O=D.\mathrm{Out}$ for the image on outer automorphisms, as in `Endoscopy.Data.Basic` and Kottwitz–Shelstad (1999), §2.1. In particular an element of the kernel of $\mathrm{Aut}(D)\to O$ acts on $H$ like an element of $H$. It need not itself be in $H$.

`autCosets` consists of ambient cosets $xT$ represented by automorphisms of $D$ normalizing $S$. The equivalence `autCosetsEquiv` identifies this set with
$$
 O\times N_H(S)/S.
$$
This is a bijection of sets depending on representatives. It gives no splitting as groups.

* Choose $x_q$ representing each $q\in O$ and normalizing $S$. The adjustment by an element of $H$ leaves the class in $O$ unchanged. Send $(q,yS)$ to $x_q yT$.
* If two images agree, the quotient of their representatives centralizes $S$. It acts by an inner automorphism of $H$ by `CartanAt.inner`, so the two outer classes agree. Cancelling $x_q$ then recovers $yS$ because $H\cap T=S$.
* For an automorphism $b$ normalizing $S$ with class $q$, write $x_q^{-1}b$ as an element acting on $H$ like some $y\in H$. This $y$ normalizes $S$ and differs from $x_q^{-1}b$ by an element centralizing $S$. Thus $bT=x_qyT$.

For the translated datum of a local character $\psi$, `characterDatum_structure` and `cartanAt` supply the hypotheses. The result `card_transporterCosets_outer` combines the bijection with `CharacterCount` to give
$$
 |R_\psi| = |F_\psi|\, |D_\psi.\mathrm{Out}|\, |N_{H_\psi}(S)/S|.
$$
Here $R_\psi$ is the set of realized transporter cosets and $F_\psi$ the fibre of the unmarked datum among the characters in this family. The count uses only these cosets and requires no assumption that every ambient Weyl element is realized.
