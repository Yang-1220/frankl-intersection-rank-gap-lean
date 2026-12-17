# Sparse, genuinely nonmodular equality-rank examples for the intersection-gap theorem

Private companion to `Frankl-Intersection-Rank-Gap-Theorem.md` SHA `58b29e854e18a67ca8732ad58f9daafc6778287f8201e443e67ce515ed97d350`. No changes to the original theorem or public claim. This is an example distinguishing its scope from both modular lattice arguments and density-based stable transfer. “Equality-rank” here means \(r(F)=k(F)\), not equality in an occurrence bound.

For each \(k\ge4\), take a genuine ground set V of size \(k+2=n\), write \(V=X\sqcup\{p,q\}\) with \(|X|=k\), and set
\[
 F=\{\varnothing,X\}\ \cup\ \{V-\{v\}:v\in V\}\ \cup\ \{V\}.
\]
There are exactly \(n+3\) distinct old rows. They are truly UC: the coatom–coatom and other join possibilities stay at the same coatom when comparable, or become V; joining the unique actual k-row causes no other outcome. Every point has its own genuine original coatom absence so there are no occurrence twins. The true minimum nonempty rank is k. All ranks strictly above k are actually present; any k-set other than X is missing but is the intersection of the two true coatoms omitting the two points outside it. Hence the genuine maximal missing finite-intersection rank is \(r(F)=k(F)=k\).

The finite inclusion lattice of old rows is **not modular**, with join as true union and meet the largest old row in the intersection (which exists by finite UC and true empty). Fix \(x\in X\), take \(A=X\subset Z=X+p=V-\{q\}\), and \(Y=V-\{x\}\). The actual set intersection \(Y\cap Z=(X-\{x\})+p\) is a missing k-row and contains no genuine nonempty original subset, so \(Y\wedge Z=\varnothing\). But \(A\vee Y=V\), thus
\[
 A\vee(Y\wedge Z)=A\qquad\hbox{and}\qquad(A\vee Y)\wedge Z=Z\ne A.
\]
This violates the modular identity in the original lattice, not merely set-intersection closure.

The overall density is \((n+3)/2^n\to0\). Moreover no genuinely generated subsystem on its own nonempty support can have density above one quarter. If that true subsystem support C has size <k, there is no nonempty original row inside it, impossible for nonempty support. At |C|=k, \(F\cap2^C\) has at most two rows. At \(|C|=k+1\) it has at most three. At \(|C|=k+2\) it has \(n+3\) rows. All these size ratios are strictly below 1/4 for k≥4 (for k=4 the largest is at most 9/64). Actual generated subsystems on their own support can only have fewer rows than these true restrictions. Thus neither a direct modular lattice result nor an existing quarter-density-on-a-subsystem hypothesis applies to this displayed infinite family; the intersection-rank theorem does apply. This example does not claim that no other known theorem can handle it.
