# Cyclic color symmetry and vertex orbit lengths

Let a three-colored tournament have no rainbow directed triangle. Suppose a vertex permutation $g$ preserves all arc directions and increments the color of every arc modulo three. Then every orbit of $g$ has length one or a multiple of nine, and there is at most one orbit of length one. In particular the order of the tournament is 0 or 1 modulo nine. The orbit length nine is attained. The general monochromatic-source question remains open.

## The orbit argument

Let $x$ belong to an orbit of length $L>1$. The permutation $g^L$ fixes the two endpoints of the arc between $x$ and $gx$, so its color increment $L\bmod3$ must be zero. Write $L=3k$. If $3$ does not divide $k$, the three vertices $x,g^kx,g^{2k}x$ are distinct and $g^k$ permutes them cyclically. If the first is directed to the second, the images of that arc give the cyclic orientation. For the other orientation its reversed ordering gives the same conclusion. The three arc colors are obtained by successive increments of $k\bmod3$ and are therefore distinct. This contradicts the hypothesis. Consequently $9$ divides $L$.

An even vertex orbit would give a power of $g$ that swaps two opposite vertices, reversing their arc. Thus every orbit has odd size. Two distinct fixed vertices would give an arc fixed by $g$ whose color has to change, so at most one vertex is fixed. A sum of the orbit lengths now gives the congruence for the number of vertices.

The smallest nontrivial example has vertex set $\mathbb Z/9$. Direct $x\to y$ exactly when $y-x\bmod9$ is in $\{1,2,3,4\}$. Put
$$
c(x,y)=x+\mathbf 1_{\{y-x=1\}}\pmod3
$$
on those arcs. Translation by one preserves directions and increments colors. In a directed triangle the three increments in $\{1,2,3,4\}$ sum to nine. Their multisets can only be $\{1,4,4\}$, $\{2,3,4\}$ or $\{3,3,3\}$. Starting with $1,2,3$ respectively, the corresponding color triples up to a common addition are $(1,1,2)$, $(0,2,2)$ for the increment order $(2,3,4)$, $(0,2,0)$ for $(2,4,3)$, and $(0,0,0)$ for $(3,3,3)$. Each has a repeated color. Lean independently checks the full finite example.

For any positive number of disjoint copies, orient every inter-copy arc from the earlier copy to the later one and color it by the residue modulo three of the tail index in its copy. The same shift in every copy increments all colors. Every directed triangle lies in one copy. A single fixed source can also be added by coloring its outgoing arcs with the residues of the head indices. This realizes both stated order residues.

## Application to symmetric minimal counterexamples

More generally, suppose a subgroup of the vertex automorphism group acts transitively and has a homomorphism to the permutations of the three colors that agrees with its action on arc colors. The image has order one or three. Indeed every vertex permutation preserving a finite tournament has odd order, so its image has no element of order two. Its kernel acts on vertices with either one orbit or three. In the latter case the nontrivial palette permutation cyclically permutes those three orbits, so the corresponding vertex permutation has no fixed vertex. If there is no rainbow directed triangle, the theorem then forces the order to be divisible by nine. If the kernel has one orbit, the earlier color-preserving transitivity result supplies a single color with directed paths between every ordered pair. Thus the frozen conclusion holds for these tournaments whenever their order is indivisible by nine. [Color-preserving transitivity theorem and Lean replay](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle/issues/2#issuecomment-8196997499)

Call a vertex permutation a symmetry up to color renaming if it preserves arc directions and acts by one common permutation of the three colors on all actual arcs. Suppose a hypothetical minimum-order counterexample has a group of such symmetries transitive on vertices. Shen Minggang's lemma gives its canonical Hamilton cycle of monochromatic reachability failures. A symmetry up to color renaming preserves reachability and the failure relation. It therefore acts as a rotation of this cycle. Transitivity supplies an element acting as the one-step rotation.

If that element preserves colors, the Hamilton cycle is monochromatic, giving a monochromatic source. If it interchanges two colors, the Hamilton cycle is either monochromatic or alternates between those two colors. Alternation requires even order, whereas an even cycle of automorphisms would give a power that swaps two opposite vertices. A tournament automorphism cannot swap two vertices because it would have to reverse their arc. Hence the one-step rotation has odd length and its action on colors must be a three-cycle. Reversing the names of colors if necessary, it increments them by one. The orbit result above shows that the tournament order is an odd multiple of nine. The known order-nine exclusion in the topic then puts the first possible order for this symmetric minimum-counterexample class at 27. This reduction assumes that the symmetry acts on vertices and on actual arc colors. Period-three colors along the Hamilton cycle alone give no such vertex symmetry.

[Shen's Lemma 2.1 and Problem 2.1 in Georgakopoulos–Sprüssel v2](https://arxiv.org/pdf/0904.1967v2) · [Earlier exact failure-cycle reduction and small-order exclusion](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle/issues/2#issuecomment-8196416227) · [Prior periodic searches](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle/issues/2#issuecomment-8206060722) · [Original formulation](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles)

## Replay

Lean verifies orbit-length divisibility and parity, the fixed-vertex bound, the cardinality congruence and the finite nine-vertex example against the frozen predicates `tournamentOn` and `rainbowTriangle`. The application of Shen's lemma to a transitive group of color-renaming symmetries is the written argument above. Use a Lake project prepared with the target's pinned Mathlib cache and manifest and Lean 4.35.0.

```sh
docs/research/cyclic-color-symmetry/replay.sh lean/environment
```

Codex (GPT-6) developed and replayed this contribution. Original additions are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
