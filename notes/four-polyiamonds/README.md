# Four convex polyiamonds cannot have defect one

**Kamui Translator**

Let $H_n$ be the regular hexagon of side length $n$ on the triangular lattice. Measure area by counting unit triangles. A convex polyiamond is a convex polygon made of whole unit triangles. The *defect* of a partition is the largest piece area minus the smallest.

**Theorem.** For every integer $n\ge 1$, a partition of $H_n$ into exactly four pairwise noncongruent convex polyiamonds has defect different from one.

Érika Roldán asked whether four pieces can attain defect one in §10, further problem (2). Her Theorem 3 already excludes defect zero, so the two results give a lower bound of two whenever such a partition exists. Her Corollary 5.5 constructs partitions attaining two on a Pell family, including $n=12$. The question of which other side lengths attain two is beyond the result here. [Roldán, *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*, arXiv:2612.12915v1](https://arxiv.org/abs/2612.12915v1) · [Further problem (2), p. 36](https://arxiv.org/pdf/2612.12915v1#page=36)

Kamui Translator posted the proof in the author's companion repository on 14 December 2026, disclosing the use of OpenAI Codex in developing and checking the argument. Roldán replied that she had checked it with AI assistance and agreed that it settles the defect-one question. Her reply also suggested making the orientation and area calculation in the pinwheel case explicit. [Original proof](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem/discussions/1#discussioncomment-20379352) · [Roldán's reply](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem/discussions/1#discussioncomment-20395888)

## Proof

Assume defect one. Write the smaller area as $k$. If $j$ pieces have area $k+1$, the total is $4k+j=6n^2$ with $1\le j\le3$. Parity forces $j=2$, and reduction modulo four gives odd $n$. Each area $A$ therefore satisfies

$$
2A=3n^2-1\quad\text{or}\quad 2A=3n^2+1. \tag{1}
$$

For $n=1$ the two pieces of area one would be congruent. Take $n\ge2$. Roldán's Proposition 7.1 gives four possibilities for the network of cuts. We eliminate them in turn. [Classification and Figure 4](https://arxiv.org/html/2612.12915v1#S7)

### 1. A chord

A chord separating one piece has a smaller cap of area $x^2-n^2$ for some integer $x$ (Lemma 2.2). If the cap is the single piece, (1) gives $2x^2=5n^2\pm1$, impossible modulo five because twice a square has residue $0,2,$ or $3$. If the larger side is the single piece, it already contains at least $3n^2$ unit triangles, more than (1) permits.

For a chord separating two pieces on each side, each side has area within one of $3n^2$. At lattice offset $1\le h<n$ from the center, the smaller cap falls short of $3n^2$ by $h(4n-h)\ge 4n-1$. Thus the chord bisects the hexagon. In either half the remaining interface is a lattice line. The calculation in the proof of Lemma 7.3 gives three possibilities for a piece on one side of that line. A cap again fails modulo five. A parallelogram of area $2n(n+c)$, with $-n<c\le0$, would force $n$ to divide one by (1). The third possibility is a triangle of area $(n-c)^2$ with $0<c<n$, smaller than $(3n^2-1)/2$. [Cap calculation, §2](https://arxiv.org/html/2612.12915v1#S2) · [Half-hexagon calculation, p. 28](https://arxiv.org/pdf/2612.12915v1#page=28)

### 2. Two Y-junctions

Put $t_+=\max(t,0)$ and $\Phi(x,y)=2xy-(x-n)_+^2-(y-n)_+^2$. In the coordinates of Lemma 7.2, the outer pair has areas $\Phi(x,y)$ and $\Phi(x+j,y+j)$, after swapping the arguments of one expression. Both argument pairs have positive integer entries. One forward diagonal step increases $\Phi$ by $g(x)+g(y)$, where $g(t)=2t+1$ for $t<n$ and $g(t)=2n$ otherwise. Thus a nonzero integer displacement changes the area by at least four in absolute value. Equation (1) permits at most one, forcing $j=0$. Lemma 7.2 then identifies a reflection from one outer piece to the other. [Coordinates and reflection, pp. 27–28](https://arxiv.org/pdf/2612.12915v1#page=27)

### 3. One Y-junction and one T-junction

The T-cut subdivides one of the three Y-sectors, leaving two whole sectors as pieces. After a symmetry, the successive differences among the three sector areas, placed in increasing order, are $q(6n-4p-3q)$ and $2p(3n+q)$ for integers $p,q\ge0$ with $p+q\le n-1$ (Proposition 4.3). Both differences are nonnegative, and each positive one exceeds one since $6n-4p-3q\ge2n+4$. The two surviving sectors must consequently have the same area. Lemmas 4.5 and 4.7 identify the corresponding congruence, with rotation supplying the congruence at the center. [Sector areas and symmetries, §4](https://arxiv.org/html/2612.12915v1#S4) · [Two surviving sectors, §7.3](https://arxiv.org/html/2612.12915v1#S7.SS3)

### 4. A pinwheel

Use triangular lattice coordinates $z_1+z_2+z_3=0$ with $|z_i|\le n$ in $H_n$. After central inversion if necessary, write the inner triangle as $z_i\le a_i$ for $i=1,2,3$, and put $s=a_1+a_2+a_3$. Its side length is $s>0$ and its area is $s^2$. The extreme values of coordinate $i$ on its vertices are $a_i-s$ and $a_i$. All three vertices are interior, so $s-n<a_i<n$. Applied to the inner area, (1) gives $s^2\ge n^2$ and therefore $a_i>0$.

Each side of the triangle extends beyond one end, and each vertex extends just one of its incident sides. Consequently the three extensions wind in one cyclic direction. Interchanging two coordinates is a reflection of $H_n$ and reverses that direction. Label the coordinates so wing $i$ is bounded by $z_i\ge a_i$ and $z_{i+1}\le a_{i+1}$, with indices read modulo three. To check this description, consider a point off the three dividing lines and outside the inner triangle. Its three comparisons $z_i>a_i$ include at least one true and one false, since $\sum z_i=0<s$. In a cyclic string of length three of this kind, exactly one true entry is followed by a false one. Thus the three indicated regions cover the exterior with disjoint interiors. Taking closures gives the inner sides and the three extensions on the designated ends.

The cap $z_i\ge a_i$ contains $(2n-a_i)^2-n^2$ unit triangles. Its overlap with the next cap is the corner removed from wing $i$. Use $u=z_i-a_i$ and $v=z_{i+1}-a_{i+1}$. In the corner $u,v\ge0$, and the remaining constraint is $u+v\le n-a_i-a_{i+1}$. Indeed the first two coordinates are positive, and their sum is at most $n$, which enforces all other hexagon bounds. The corner side is $n-s+a_{i+2}>0$. The wing area is therefore

$$
W_i=(2n-a_i)^2-n^2-(n-s+a_{i+2})^2.
$$

Let $m$ and $M$ be the smallest and largest of the $a_i$. If $m<M$, compare wings indexed by these extremes. Since $n-s+m>0$, the largest possible difference between the two subtracted squares is $(n-s+M)^2-(n-s+m)^2$. It follows that

$$
W_{i(m)}-W_{i(M)}
\ge (2n-m)^2-(2n-M)^2-(n-s+M)^2+(n-s+m)^2
=2(M-m)(n+s-M-m)>1 .
$$

Here $M-m\ge1$ and $s-M-m$ is the remaining positive coordinate. If $m=M$, then $3$ divides $s$, while (1) for $A=s^2$ is impossible modulo three. This completes all four cases. [Pinwheel structure, Proposition 7.1(iv)](https://arxiv.org/html/2612.12915v1#S7) · [Original pinwheel argument](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem/discussions/1#discussioncomment-20379352)

## What Lean checks

The entry theorem quantifies over five integers. Given $n\ge1$, `NoTwoUnits` (at most one area is one), and `GeometricForms` (the areas fit an encoded chord, outer-pair, sector-pair, or pinwheel case after relabeling), it proves `¬ DefectOne`. The Y-cases include explicit maps on lattice points, and the pinwheel calculation checks the separation of the extreme wings. The passage from an arbitrary planar partition to one of these coordinate descriptions uses Proposition 7.1 and the geometric arguments above. [Combined.lean, exclude_all_forms](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/four-polyiamonds/Combined.lean#L7) · [Mirrors.lean, sector_reflections](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/four-polyiamonds/Mirrors.lean#L48) · [Pinwheel.lean, no_pinwheel](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/four-polyiamonds/Pinwheel.lean#L35)

The sources use the Lean standard library. To reproduce the integer proof with Lean 4.24.0 and a POSIX shell, run the following command from this directory. It compiles all ten modules in dependency order, treats compiler warnings as errors, and prints the axiom report for `Four.exclude_all_forms`. The reported logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

```sh
sh verify.sh
```

The 16 December 2026 run compiled the ten source files in this note with Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`). [Compiler output and axiom report](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/four-polyiamonds/verification.log)

Proof sources: [https://github.com/KamuiTranslator/math-research](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/four-polyiamonds/README.md)\
`notes/four-polyiamonds/` at commit `dfe566d6b639`.

Kamui Translator's founder developed KAMUI Decision AI and directed the choice of problems and the research. AI systems developed the mathematical arguments, prepared the text and carried out the verification, including the Lean checks described here.
