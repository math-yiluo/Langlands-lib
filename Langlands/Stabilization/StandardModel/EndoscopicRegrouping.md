# From datum and parameter pairs to elliptic classes

`EndoscopicRegroupingStatement` gives the finite regrouping in Arthur, *The endoscopic classification of representations* (2013), §4.4, pp. 191–198, especially (4.4.3)–(4.4.8), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §5.6, pp. 123–129, (5.6.4)–(5.6.31). It takes the orbit descriptions, central quotient maps, individual signs and matching test values as hypotheses. It uses the central quotient law `SigmaQuotient` from the theory of the connected constants.

## The groups in one orbit

The ambient lifts form a finite set $L$. After choosing a lift, let $Y$ index the full centralizer orbits of elliptic elements. For each $y\in Y$, `Orbit` supplies the following data, in the notation of the calculation on Arthur pp. 194–196.

* $O$ (`Out`) is the outer automorphism group of the endoscopic datum and $U$ (`outer`) the stabilizer of the parameter. The classes of pairs over this orbit are indexed by $O/U$.
* $C$ is the component group of the full centralizer $S^+_{\psi,s}$. Its subgroup $A$ comes from the intersection with the endoscopic dual group in the barred realization. Its subgroup $T$ comes from $S_{\psi,s}$, the centralizer of $s$ in the ambient identity component.
* $I$ is the ambient component group and $V$ (`stab`) the stabilizer of a connected conjugacy class in the orbit. The two stabilizer orders are $|U|=[C:A]$ and $|V|=[C:T]$.
* The homomorphism $j:Z\to A$ (`centre`) comes from the fixed centre of the endoscopic dual group in the barred realization. Write $K=\ker j$. The endoscopic parameter centralizer $H$ has component order $[A:j(Z)]$.

These hypotheses imply the first conclusion

$$
 |O|\,|Z|\,|\pi_0(H)|=[O:U]\,|V|\,|T|\,|K|.
$$

`lifted` sums over $L$, $Y$ and the separate cosets of $U$ in $O$. After transporting the summands to representatives the term is

$$
 \frac{\sigma(H^0)\,\varepsilon_y\,a_y}
      {\kappa\,|Z|\,|O|\,|\pi_0(H)|}.
$$

In the application, $\kappa=|\kappa_G|$. This expression uses the lower stable formula for nonsimple terms. For the full expansion, the simple terms inserted in this expression are the expected contributions subtracted in the stable remainder. Using them in this sum does not require their equality to the stable distributions at the ambient degree.

## Splitting and translating

`Classes` identifies the disjoint union of $I/V$ over $y$ with pairs $(x,s)$ for $s\in R_x$. In the application $R_x$ represents elliptic classes in component $x$ after translation. The assertion works for any such finite indexing, so it applies to the restricted sum using its translated representatives and to the full sum after restoration of the simple terms.

The representative before translation is $zs$, with component $mx$. Here $z$ commutes with the identity component and $m^2=1$. For $D=\mathrm{Cent}(zs,G^0)$, `QuotientAt` identifies $|\pi_0(D)|=|T|$ and supplies a central quotient $D^0\to H^0$ with kernel of order $|K|$. Consequently $\sigma(D^0)=\sigma(H^0)/|K|$. The sign hypothesis in `Matches` is the relation of Arthur Lemma 4.4.1 or Mok Lemma 5.6.1. It evaluates $\varepsilon_y$ at $m(mx)$, hence at $x$. The value $a_y$ is identified with $b(mx,zs)$.

The second conclusion is the expression

$$
 \frac{|L|}{\kappa |I|}\sum_x \mathrm{sign}(x)
 \sum_{s\in R_x}\frac{\sigma(\mathrm{Cent}(s,G^0)^0)}
 {|\pi_0(\mathrm{Cent}(s,G^0))|}\,b(mx,zs).
$$

Its inner sum is `FibreComparison.endoscopic`. It retains the test value of each class separately. The constancy on fibres needed to replace these values by component forms is a separate input to `FibreComparison`.
