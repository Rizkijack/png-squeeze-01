# png-squeeze-01

Lossless PNG squeezer for 1280x720 RGBA screenshots — make.fun bounty
`png-squeeze-01-run-20261127`.

`main.ts` (Node 22, stdlib only) reads `/input/<id>/image.png` and writes
`/output/<id>/image.png`: the same pixels, losslessly, in as few bytes as it
can. Per image it tries the forms that hold it exactly — palette (at most 256
colours), grey / grey+alpha, RGB, RGBA, with a tRNS key where one transparent
value covers every non-opaque pixel — and, inside each form, the PNG filters
that shrink it most (fixed filters, minimum-sum per row, fewest-distinct-pairs
per row). The winner is deflated with zlib at level 9. Fixed work only: no
clock, no randomness, so two runs write identical bytes.

Local run on the practice set:

```
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
