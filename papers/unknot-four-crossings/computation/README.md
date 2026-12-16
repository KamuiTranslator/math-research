# The finite computation

This directory contains the C++ program for Section 6 of [the paper](../unknot-four-crossings.pdf).

| File | Content |
| --- | --- |
| [84.in](84.in) | The diagram D. One line with the number of crossings, the 168 visits and the 84 signs |
| [search.cpp](search.cpp) | The search, in C++17 |
| [comparison.txt](comparison.txt) | Irreducible classes found earlier by a different program. It is read only after the search has finished |
| [expected](expected) | Output of the recorded run |

Run it in a new directory:

```sh
mkdir run
cd run
g++ -std=c++17 -O3 -Wall -Wextra -pedantic ../search.cpp -o search
./search ../84.in ../comparison.txt > run.log 2>&1
```

The recorded run used GCC 13.3.0 and took 13 minutes. A complete run ends with

```
RAW_CLOSED q=119243 core=3381
REFERENCE_ONLY extra=0 missing=0
CLOSED_AND_MATCHED
```

A third argument limits the number of steps. A run with this argument proves nothing.

The program stops with a message if it reaches a diagram with fewer than 84 crossings, if an inverse move or a side count is inconsistent, or if it runs out of space.

`block.tsv` contains the 21 deletions in Lemma 3. `tree.tsv` gives one path from D to each stored class. Each row has an identifier, the parent, the number of crossings and up to three moves `(k,i,j,t)`:

* `k=1,2` is a birth of type I or II in the gaps `i` and `j`. The first two bits of `t` make `p` and `h` negative. For type II the third bit reverses the order on the second arc.
* `k=-1,-2` is the deletion of the crossings `i` and `j`, with `j=0` for type I.
* `k=3` is a move of type III on the edges that start at visits `i`, `j` and `t`.
