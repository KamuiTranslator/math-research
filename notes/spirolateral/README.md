# The area of a right-angle spirolateral

**Kamui Translator**

Start at the origin facing east. Walk one unit, turn left through a right angle, walk two units, and continue up to length $k$. Repeat those lengths until position, direction and the next step length first return together. For the $n$-th positive integer $k$ indivisible by four, let $a(n)$ count the unit cells whose centers have nonzero winding number. Overlapping turns can wind twice around a cell. That cell contributes one unit of area.

Brooklyn Appling entered this sequence in the OEIS on 29 November 2026. Revision 11 lists a conjectured explicit formula and a conjectured generating function. We prove both using the signed ray-crossing definition in the entry. [OEIS A402918](https://oeis.org/A402918) · [OEIS data, revision 11, 12 December 2026](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A402/A402918.seq)

## The two formulas

For $m\ge0$, write $n=3m+r$ and $k=4m+r$ with $r\in\{1,2,3\}$. Then

| $r$ | $a(3m+r)$ | Equivalent formula in $n$ |
|---|---|---|
| $1$ | $48m^2+8m+1$ | $(16n^2-24n+11)/3$ |
| $2$ | $28m^2+10m+2$ | $(28n^2-82n+70)/9$ |
| $3$ | $48m^2+40m+8$ | $(16n^2-56n+48)/3$ |

The ordinary generating function is

$$
\sum_{n\ge1} a(n)x^n =
\frac{x+2x^2+8x^3+54x^4+34x^5+72x^6+41x^7+20x^8+16x^9}{(1-x^3)^3}.
$$

For example, $n=4$ gives $k=5$. The walk winds once around 49 cells and twice around eight more, so $a(4)=57$.

## Geometric proof

Take a horizontal ray from each cell center. Its signed crossing count adds one for each upward crossing and subtracts one for each downward crossing. A counterclockwise rectangle contributes its indicator function. Thus a sum of such rectangle boundaries counts each cell in their union when we test whether its winding number is nonzero.

Set $t=2m$ and $b=t+1$. In the first block of $k$ steps the walk faces east at $(-2j,-2j)$ after $4j$ steps. Put $s=2j$. Cut the eastbound segments on the line $x=0$. The portion between successive cuts, from $(0,-s)$ to $(0,-s-2)$, is the sum of a downward vertical connector and the counterclockwise boundaries of

$$
[0,s+1]\times[-s,s+2],\qquad [-s-2,0]\times[-s-2,s+2].
$$

Following the four outer edges and cancelling the overlapping vertical segments gives this identity of directed paths. Over $j=0,\ldots,m-1$, the rectangles on the left are nested, with union $L=[-t,0]\times[-t,t]$ up to boundaries. Those on the right lie in $[0,b]\times[-t,t]$. When $m=0$ both collections are empty. The residual path goes from $(0,0)$ through $(0,-t)$ to $(b,-t)$. For $r\ge2$ it continues to $(b,t+2)$, and for $r=3$ to $(-t-2,t+2)$.

A block rotates the direction through $r$ quarter-turns. Successive blocks therefore trace rotated copies. Their displacements sum to zero after four blocks for $r=1,3$ and after two for $r=2$. These are the first times both direction and length phase permit a return.

| $r$ | Region bounded by the residual paths | Contribution outside that region |
|---|---|---|
| $1$ | Four quarter-turns about $(t+1/2,1/2)$ give the square $[0,2t+1]\times[-t,t+1]$. | The four images of $L$ each adjoin a different side, with disjoint interiors. They add $8t^2$. |
| $2$ | A half-turn about $(b/2,(t+2)/2)$ gives $[0,b]\times[-t,2t+2]$. | The two images of $L$ adjoin opposite sides. They add $4t^2$. |
| $3$ | After translating $(0,t+2)$ to the origin, the four clockwise rotations of $Q=[0,b]\times[-2b,0]$ lie in different quadrants. Their total area is $8b^2$. | The translated $L=[-t,0]\times[-2b,-2]$ overlaps a neighboring copy of $Q$. Only $tb$ protrudes in each quadrant, adding $4tb$. |

In the last row, the residual path differs from the boundary of $Q$ by two segments ending or starting at the translated origin. The end segment cancels the start segment of the next rotated block. In all three rows the right-hand rectangles lie in the residual region. Adding the stated areas and substituting $t=2m$ gives the three quadratics.

For a quadratic $p(m)=Am^2+Bm+C$, its third finite difference is zero. Hence

$$
(1-z)^3\sum_{m\ge0}p(m)z^m=C+(A+B-2C)z+(A-B+C)z^2.
$$

Apply this identity to each row with $z=x^3$, multiply by $x^r$ and add. This gives the displayed generating function as a formal power series.

## Lean verification

The main theorem proves both formulas for the sequence defined by individual steps and signed intersections. It covers every positive index. Supporting theorems establish the first simultaneous return and a finite window containing every counted cell. The series statement is checked coefficient by coefficient after multiplication by $(1-x^3)^3$, whose constant term is one. [Raw.lean, walk](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/spirolateral/Raw.lean#L14) · [Complete.lean, least_return](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/spirolateral/Complete.lean#L56) · [PublicClaim.lean, Explicit](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/spirolateral/PublicClaim.lean#L9) · [Match.lean, match_oeis](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/spirolateral/Match.lean#L16)

Use Lean 4.24.0 with its bundled standard library. From the directory containing this note, run the command below. The script compiles all 14 modules and prints the axiom dependencies of the main results. The final theorem uses propositional extensionality, classical choice and quotient soundness.

~~~sh
sh verify.sh
~~~

Proof sources: [https://github.com/KamuiTranslator/math-research](https://github.com/KamuiTranslator/math-research/blob/dfe566d6b639ab92b32605493ce2067854deb996/notes/spirolateral/README.md)\
`notes/spirolateral/` at commit `dfe566d6b639`.

Kamui Translator's founder developed KAMUI Decision AI and directed the choice of problems and the research. AI systems developed the mathematical arguments, prepared the text and carried out the verification, including the Lean checks described here.
