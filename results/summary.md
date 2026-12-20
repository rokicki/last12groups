# Results

Let $f(n)$ be the largest order of a finite group with a presentation of total relator length $n$.
One presentation in class 2 leaves $f(12)$ open. The bound below is attained by three rows known to be finite.

| n | presentations | finite | infinite | unresolved | lower bound for f(n) | attained by |
|---|---|---|---|---|---|---|
| 12 | 53700 | 33031 | 20668 | 1 | 30020760 | `aaa,abaBABaBB, aaa,ababAbbaB, aaa,ababbAbaB` |

A large quotient of an open case gives a lower bound on the order of that group if finite. It cannot be counted as a finite census verdict.

[Full classification](class12.txt) | [Five classes](five.tsv) | [Census conventions](../doc/census.md) | [Lengths 1 through 11](https://github.com/rokicki/last11group/blob/main/results/summary.md)

## How infiniteness was proved

| proof | presentations |
|---|---|
| infinite abelianisation | 10205 |
| Curvature proofs for [class 1](../hard/proof/infinite1.md) and [class 5](../hard/proof/infinite5.md), also [checked in Lean](../lean/README.md) | 5 |
| derived subgroup has infinite abelianisation | 10099 |
| Gilbert-Howie family | 4 |
| Lean proofs for classes 12 and 21 | 2 |
| subgroup of index 3 with infinite abelianisation | 10 |
| subgroup of index 4 with infinite abelianisation | 10 |
| subgroup of index 5 with infinite abelianisation | 5 |
| subgroup of index 6 with infinite abelianisation | 235 |
| subgroup of index 7 with infinite abelianisation | 19 |
| subgroup of index 8 with infinite abelianisation | 6 |
| subgroup of index 9 with infinite abelianisation | 13 |
| subgroup of index 10 with infinite abelianisation | 13 |
| subgroup of index 11 with infinite abelianisation | 1 |
| subgroup of index 12 with infinite abelianisation | 4 |
| derived subgroup of a subgroup of index 4 with infinite abelianisation | 3 |
| derived subgroup of a subgroup of index 6 with infinite abelianisation | 2 |
| derived subgroup of a subgroup of index 8 with infinite abelianisation | 2 |
| derived subgroup of a subgroup of index 12 with infinite abelianisation | 1 |
| derived subgroup of a subgroup of index 14 with infinite abelianisation | 12 |
| derived subgroup of a subgroup of index 21 with infinite abelianisation | 1 |
| small cancellation | 6 |
| weight test | 10 |

## Finite presentations by group order and identifier

The table uses the first census representative for each order and GAP small-group identifier. Where no identifier is given, rows of the same order and recorded structure share a line. Such rows may represent different groups. The last column counts census presentations.

| relators | length | order | id | structure | rows |
|---|---|---|---|---|---|
| `aa,aaa,aaaaaaa` | 12 | 1 | 1,1 | 1 | 2714 |
| `aa,aaaa,aaaaaa` | 12 | 2 | 2,1 | C2 | 5753 |
| `aaa,aaaaaaaaa` | 12 | 3 | 3,1 | C3 | 1976 |
| `aaaa,aaaaaaaa` | 12 | 4 | 4,1 | C4 | 2899 |
| `aa,bb,aaaa,abab` | 12 | 4 | 4,2 | C2 x C2 | 189 |
| `aa,aaa,aabbbbb` | 12 | 5 | 5,1 | C5 | 1029 |
| `aa,bb,aaababab` | 12 | 6 | 6,1 | S3 | 1097 |
| `aa,aaa,abbbbbb` | 12 | 6 | 6,2 | C6 | 3322 |
| `aab,abAB,aaaBB` | 12 | 7 | 7,1 | C7 | 671 |
| `aa,abbbb,aBBBB` | 12 | 8 | 8,1 | C8 | 1639 |
| `aa,abaB,aabbbb` | 12 | 8 | 8,2 | C4 x C2 | 46 |
| `aa,bb,abababab` | 12 | 8 | 8,3 | D8 | 54 |
| `aaaa,aabb,abaB` | 12 | 8 | 8,4 | Q8 | 154 |
| `aaa,abAB,aabbb` | 12 | 9 | 9,1 | C9 | 768 |
| `aaa,bbb,aababb` | 12 | 9 | 9,2 | C3 x C3 | 4 |
| `aa,abababaBaB` | 12 | 10 | 10,1 | D10 | 231 |
| `aa,aaaa,abbbbb` | 12 | 10 | 10,2 | C10 | 1400 |
| `aab,aaaaaaaBB` | 12 | 11 | 11,1 | C11 | 336 |
| `aaa,bbbb,aabAB` | 12 | 12 | 12,1 | C3 : C4 | 150 |
| `aaaaaaaaaaaa` | 12 | 12 | 12,2 | C12 | 976 |
| `aa,bbb,ababaBB` | 12 | 12 | 12,3 | A4 | 11 |
| `aa,abab,bbbbbb` | 12 | 12 | 12,4 | D12 | 9 |
| `aa,abaB,bbbbbb` | 12 | 12 | 12,5 | C6 x C2 | 6 |
| `aab,aaaaaBBBB` | 12 | 13 | 13,1 | C13 | 214 |
| `aa,bbc,abbbacc` | 12 | 14 | 14,1 | D14 | 38 |
| `aa,aaabbbbbbb` | 12 | 14 | 14,2 | C14 | 524 |
| `aaa,abAB,bbbbb` | 12 | 15 | 15,1 | C15 | 238 |
| `aab,aaBBBBBBB` | 12 | 16 | 16,1 | C16 | 311 |
| `aaaa,abAB,bbbb` | 12 | 16 | 16,2 | C4 x C4 | 1 |
| `aaaa,abaB,bbbb` | 12 | 16 | 16,4 | C4 : C4 | 1 |
| `aa,aaaa,ababbb` | 12 | 16 | 16,6 | C8 : C2 | 554 |
| `aa,aaaa,abaBBB` | 12 | 16 | 16,8 | QD16 | 678 |
| `aabb,abababaB` | 12 | 16 | 16,9 | Q16 | 63 |
| `aab,aBBBBBBBB` | 12 | 17 | 17,1 | C17 | 63 |
| `aa,bbc,abCCacc` | 12 | 18 | 18,1 | D18 | 6 |
| `aa,abbbbbbbbb` | 12 | 18 | 18,2 | C18 | 256 |
| `aaa,abAbbbaBB` | 12 | 18 | 18,3 | C3 x S3 | 9 |
| `aaaab,aaaBBBB` | 12 | 19 | 19,1 | C19 | 35 |
| `abc,aBC,aaaacB` | 12 | 20 | 20,1 | C5 : C4 | 7 |
| `aaaa,aaabbbbb` | 12 | 20 | 20,2 | C20 | 104 |
| `aaaa,aaabaaBB` | 12 | 20 | 20,3 | C5 : C4 | 485 |
| `aaa,bbb,ababAB` | 12 | 21 | 21,1 | C7 : C3 | 175 |
| `aaa,aabbbbbbb` | 12 | 21 | 21,2 | C21 | 43 |
| `aaab,aBBBBBBB` | 12 | 22 | 22,2 | C22 | 39 |
| `aaaab,abbbbbb` | 12 | 23 | 23,1 | C23 | 5 |
| `aabb,aaababaB` | 12 | 24 | 24,1 | C3 : C8 | 64 |
| `aabb,aaaaabaB` | 12 | 24 | 24,11 | C3 x Q8 | 37 |
| `aa,bbbb,ababab` | 12 | 24 | 24,12 | S4 | 7 |
| `aa,bb,ccc,abcaC` | 12 | 24 | 24,13 | C2 x A4 | 2 |
| `aaa,abbbbbbbb` | 12 | 24 | 24,2 | C24 | 50 |
| `aaa,bbb,abaBAB` | 12 | 24 | 24,3 | SL(2,3) | 199 |
| `abaB,aaaaaabb` | 12 | 24 | 24,4 | C3 : Q8 | 8 |
| `aaaaa,aabbbbb` | 12 | 25 | 25,1 | C25 | 8 |
| `aaaaab,aBBBBB` | 12 | 26 | 26,2 | C26 | 9 |
| `aaa,bbc,abCCCC` | 12 | 27 | 27,1 | C27 | 13 |
| `aaa,aaaaababb` | 12 | 27 | 27,4 | C9 : C3 | 100 |
| `aaaa,abbbbbbb` | 12 | 28 | 28,2 | C28 | 9 |
| `aa,aaabababbb` | 12 | 30 | 30,1 | C5 x S3 | 215 |
| `aa,ababababaB` | 12 | 30 | 30,2 | C3 x D10 | 107 |
| `aaaaa,abbbbbb` | 12 | 30 | 30,4 | C30 | 11 |
| `aa,abbbb,bcccc` | 12 | 32 | 32,1 | C32 | 3 |
| `aabb,ababaBaB` | 12 | 32 | 32,15 | C4 . D8 = C4 . (C4 x C2) | 47 |
| `aa,abbbabbbbb` | 12 | 32 | 32,17 | C16 : C2 | 56 |
| `aa,abbbaBBBBB` | 12 | 32 | 32,19 | QD32 | 18 |
| `aaa,abbb,bcccc` | 12 | 36 | 36,2 | C36 | 3 |
| `aaa,aaaababbb` | 12 | 36 | 36,6 | C3 x (C3 : C4) | 47 |
| `aaa,aabAbbABB` | 12 | 39 | 39,1 | C13 : C3 | 16 |
| `aab,bcbC,aBBcc` | 12 | 40 | 40,1 | C5 : C8 | 4 |
| `aaabab,aBaBBB` | 12 | 40 | 40,11 | C5 x Q8 | 2 |
| `aaabAb,aabaBB` | 12 | 40 | 40,3 | C5 : C8 | 5 |
| `aa,abbabbbaBB` | 12 | 42 | 42,1 | C7 : C6 | 53 |
| `aaa,ababABBBB` | 12 | 42 | 42,2 | C2 x (C7 : C3) | 4 |
| `aa,ababbbabbb` | 12 | 42 | 42,3 | C7 x S3 | 61 |
| `aa,bbc,abbaBcc` | 12 | 42 | 42,4 | C3 x D14 | 18 |
| `aabb,aaaBaBaB` | 12 | 48 | 48,1 | C3 : C16 | 6 |
| `aa,bcbC,abbbcc` | 12 | 48 | 48,10 | (C3 : C8) : C2 | 6 |
| `aa,abaBabaBBB` | 12 | 48 | 48,17 | (C3 x Q8) : C2 | 26 |
| `aa,aaababbbbb` | 12 | 48 | 48,26 | C3 x QD16 | 105 |
| `aabb,abaBaBaB` | 12 | 48 | 48,27 | C3 x Q16 | 10 |
| `aabAb,aaabbbb` | 12 | 48 | 48,28 | C2 . S4 = SL(2,3) . C2 | 10 |
| `aa,aaababaBBB` | 12 | 48 | 48,29 | GL(2,3) | 113 |
| `aabAb,aaBBABB` | 12 | 48 | 48,32 | C2 x SL(2,3) | 4 |
| `aa,aaabaBBaBB` | 12 | 48 | 48,33 | ((C4 x C2) : C2) : C3 | 172 |
| `aa,aaabaBBBBB` | 12 | 48 | 48,5 | C24 : C2 | 69 |
| `aa,abaBc,abbCC` | 12 | 52 | 52,3 | C13 : C4 | 16 |
| `aaabbb,aaBaBB` | 12 | 54 | 54,11 | C2 x (C9 : C3) | 2 |
| `aa,aaababbbaB` | 12 | 54 | 54,6 | C9 : C6 | 231 |
| `aaaaa,aaabaBB` | 12 | 55 | 55,1 | C11 : C5 | 20 |
| `aaa,aabbAABBB` | 12 | 57 | 57,1 | C19 : C3 | 21 |
| `aaa,abab,bbbbb` | 12 | 60 | 60,5 | A5 | 1 |
| `aaaa,aaabaabb` | 12 | 60 | 60,6 | C3 x (C5 : C4) | 206 |
| `aaaa,aaababaB` | 12 | 60 | 60,7 | C15 : C4 | 75 |
| `aaabAb,abaBBB` | 12 | 64 | 64,11 | (C2 x C2) . ((C4 x C2) : C2) = (C4 x C2) . (C4 x C2) | 1 |
| `aaabaB,abAbbb` | 12 | 64 | 64,28 | C16 : C4 | 3 |
| `aaaa,aaabAbbb` | 12 | 64 | 64,45 | C8 . D8 = C4 . (C8 x C2) | 17 |
| `aaabAB,abbAbb` | 12 | 64 | 64,46 | C16 : C4 | 2 |
| `aa,abbbc,bbCCC` | 12 | 66 | 66,1 | C11 x S3 | 2 |
| `aa,abc,bbbbbCC` | 12 | 70 | 70,1 | C7 x D10 | 21 |
| `aa,bbc,abaBBcc` | 12 | 70 | 70,2 | C5 x D14 | 14 |
| `aaa,bbcc,abbbC` | 12 | 72 | 72,12 | C3 x (C3 : C8) | 2 |
| `aaa,bbcc,abcbC` | 12 | 72 | 72,26 | C3 x (C3 : Q8) | 6 |
| `aaabb,aabAbAb` | 12 | 72 | 72,3 | Q8 : C9 | 10 |
| `abab,aaabABaB` | 12 | 72 | 72,39 | (C3 x C3) : C8 | 50 |
| `aaa,aaaabABBB` | 12 | 78 | 78,2 | C2 x (C13 : C3) | 42 |
| `aa,bbbc,abCCaC` | 12 | 80 | 80,26 | C5 x QD16 | 9 |
| `aaaabb,aBaBBB` | 12 | 80 | 80,27 | C5 x Q16 | 1 |
| `aa,ababbabbaB` | 12 | 80 | 80,29 | (C5 : C8) : C2 | 51 |
| `aa,bbbc,abCCac` | 12 | 80 | 80,5 | C40 : C2 | 4 |
| `aaa,abaBBABBB` | 12 | 84 | 84,1 | C7 : C12 | 1 |
| `aaa,aaaabAbbb` | 12 | 84 | 84,2 | C4 x (C7 : C3) | 72 |
| `aa,bbc,abCCCac` | 12 | 90 | 90,1 | C5 x D18 | 4 |
| `aa,bbc,abCCCaC` | 12 | 90 | 90,2 | C9 x D10 | 6 |
| `aa,abaBc,bbccc` | 12 | 96 | 96,35 | C3 : QD32 | 2 |
| `aa,ababbbbbbb` | 12 | 96 | 96,5 | C3 : (C16 : C2) | 15 |
| `aa,abaBBBBBBB` | 12 | 96 | 96,62 | C3 x QD32 | 10 |
| `aaaa,aaababAB` | 12 | 96 | 96,67 | SL(2,3) : C4 | 80 |
| `abab,aaaabaBB` | 12 | 96 | 96,74 | ((C8 x C2) : C2) : C3 | 31 |
| `aab,aBB,acaccc` | 12 | 100 | 100,6 | C5 x (C5 : C4) | 2 |
| `aaa,aababbabb` | 12 | 105 | 105,1 | C5 x (C7 : C3) | 40 |
| `aa,abaBBaBBBB` | 12 | 110 | 110,1 | C11 : C10 | 26 |
| `aaaaa,aabaBBB` | 12 | 110 | 110,2 | C2 x (C11 : C5) | 3 |
| `aaa,abbbABBBB` | 12 | 111 | 111,1 | C37 : C3 | 3 |
| `aa,ababbabbbb` | 12 | 112 | 112,41 | C2 x ((C2 x C2 x C2) : C7) | 42 |
| `aaa,aabaabbbb` | 12 | 120 | 120,15 | C5 x SL(2,3) | 37 |
| `aabAb,abbbbaB` | 12 | 120 | 120,5 | SL(2,5) | 1 |
| `aabaab,aaBaBB` | 12 | 126 | 126,1 | C7 : C18 | 13 |
| `aa,bbc,abacccc` | 12 | 126 | 126,3 | C7 x D18 | 4 |
| `aa,bbc,abaCCCC` | 12 | 126 | 126,4 | C9 x D14 | 4 |
| `aaa,aababaBAb` | 12 | 126 | 126,8 | (C7 : C3) x S3 | 37 |
| `aa,abababbbaB` | 12 | 128 | 128,87 | (C16 : C4) : C2 | 19 |
| `abab,aaaabABB` | 12 | 136 | 136,12 | C17 : C8 | 36 |
| `aaa,aaaabaBBB` | 12 | 144 | 144,121 | C3 x (C2 . S4 = SL(2,3) . C2) | 46 |
| `aaabbb,aaBaaB` | 12 | 144 | 144,36 | ((C4 x C2) : C2) : C9 | 10 |
| `aaaaaa,ababbb` | 12 | 144 | 144,75 | C3 x ((C3 : C8) : C2) | 4 |
| `aaaaa,aabaBAb` | 12 | 155 | 155,1 | C31 : C5 | 14 |
| `aaaa,aabaBBBB` | 12 | 156 | 156,7 | C13 : C12 | 8 |
| `aa,bbbc,abaccc` | 12 | 160 | 160,5 | C5 : (C16 : C2) | 2 |
| `aa,bbbc,abaCCC` | 12 | 160 | 160,62 | C5 x QD32 | 2 |
| `abab,aaBaBaBB` | 12 | 160 | 160,65 | C5 : (C16 : C2) | 17 |
| `aa,abbcc,abcbC` | 12 | 160 | 160,70 | C5 : (C4 . D8 = C4 . (C4 x C2)) | 7 |
| `aa,abbcc,aBcBC` | 12 | 160 | 160,71 | C5 : (C4 . D8 = C4 . (C4 x C2)) | 2 |
| `aaaaa,aaababb` | 12 | 165 | 165,1 | C3 x (C11 : C5) | 25 |
| `aaa,abbabbbbb` | 12 | 168 | 168,22 | C7 x SL(2,3) | 7 |
| `aaa,aabAbbaBB` | 12 | 168 | 168,43 | (C2 x C2 x C2) : (C7 : C3) | 15 |
| `aaa,aabaBBaBB` | 12 | 171 | 171,3 | C19 : C9 | 12 |
| `aaa,aabAABBBB` | 12 | 189 | 189,5 | C7 : (C9 : C3) | 12 |
| `aa,abcbC,bbbcc` | 12 | 192 | 192,187 | C8 . S4 = SL(2,3) . C8 | 4 |
| `aaa,aabAAbbbb` | 12 | 195 | 195,1 | C5 x (C13 : C3) | 16 |
| `aab,aBBB,acbCC` | 12 | 203 | 203,1 | C29 : C7 | 1 |
| `aabAb,aaaBBBB` | 12 | 240 | 240,102 | C5 x (C2 . S4 = SL(2,3) . C2) | 2 |
| `aa,abaBBBaBBB` | 12 | 240 | 240,103 | C5 x GL(2,3) | 15 |
| `aa,abcb,acaCbC` | 12 | 240 | 240,108 | C5 : (((C4 x C2) : C2) : C3) | 5 |
| `aa,abbabbaBBB` | 12 | 240 | 240,93 | SL(2,5) : C2 | 19 |
| `aa,abb,bccBccc` | 12 | 260 | 260,5 | C5 x (C13 : C4) | 2 |
| `aa,abb,bccBCCC` | 12 | 260 | 260,6 | C5 : (C13 : C4) | 2 |
| `abab,aaaaBaBB` | 12 | 272 | 272,50 | C17 : C16 | 32 |
| `aaa,abbbAbbbb` | 12 | 273 | 273,2 | C7 x (C13 : C3) | 5 |
| `abab,aaaBaBBB` | 12 | 288 | 288,862 | (C3 x C3) : (C16 : C2) | 3 |
| `aaaa,aaababbb` | 12 | 320 | 320,184 | C5 : (C16 : C4) | 20 |
| `aaaa,aaabaBBB` | 12 | 320 | 320,186 | C5 : (C16 : C4) | 12 |
| `aa,abb,acaCbCC` | 12 | 328 | 328,12 | C41 : C8 | 4 |
| `aa,ababbbbbaB` | 12 | 330 | 330,3 | C3 : (C11 : C10) | 4 |
| `aaa,aabaBaBBB` | 12 | 333 | ? | C37 : C9 | 8 |
| `aa,abababbbbb` | 12 | 336 | 336,116 | C7 x GL(2,3) | 9 |
| `aa,abaBc,bbbcc` | 12 | 336 | 336,131 | C7 : (((C4 x C2) : C2) : C3) | 2 |
| `aaa,aabaabbAB` | 12 | 336 | 336,210 | C2 x ((C2 x C2 x C2) : (C7 : C3)) | 85 |
| `aaa,abAbbabbb` | 12 | 342 | 342,7 | C19 : C18 | 41 |
| `aaa,ababAbbbb` | 12 | 342 | 342,8 | C2 x (C19 : C9) | 1 |
| `aaa,abbABBBBB` | 12 | 351 | 351,4 | C13 : (C9 : C3) | 3 |
| `aaa,aabbaaBBB` | 12 | 360 | 360,51 | C3 x SL(2,5) | 20 |
| `aaa,aabaBBBBB` | 12 | 372 | 372,2 | C4 x (C31 : C3) | 3 |
| `aaaaaa,ababAB` | 12 | 378 | 378,13 | C7 : (C9 : C6) | 10 |
| `aaa,aababbbbb` | 12 | 378 | 378,24 | C2 x (C7 : (C9 : C3)) | 3 |
| `aaa,ababbabbb` | 12 | 378 | 378,8 | C7 : (C2 x (C9 : C3)) | 28 |
| `aaa,abbAbbbbb` | 12 | 399 | 399,2 | C7 x (C19 : C3) | 3 |
| `aaa,aabAbbbbb` | 12 | 432 | 432,240 | C9 x (C2 . S4 = SL(2,3) . C2) | 6 |
| `aaa,abbc,acccb` | 12 | 465 | 465,1 | C31 : C15 | 1 |
| `abab,aaaaabbb` | 12 | 480 | 480,221 | C8 . A5 = SL(2,5) . C4 | 17 |
| `aaaa,abababbb` | 12 | 480 | 480,257 | C5 x (SL(2,3) : C4) | 7 |
| `aa,abcb,acBccc` | 12 | 486 | 486,31 | (C27 : C9) : C2 | 2 |
| `aaaa,aabbabbb` | 12 | 500 | 500,18 | (C25 : C5) : C4 | 7 |
| `aaaaa,aabaaBB` | 12 | 600 | 600,54 | C5 x SL(2,5) | 17 |
| `aaa,abABBBBBB` | 12 | 645 | 645,1 | C5 x (C43 : C3) | 3 |
| `aaa,abAbbbbbb` | 12 | 651 | 651,2 | C7 x (C31 : C3) | 3 |
| `aaa,aababbbaB` | 12 | 657 | 657,3 | C73 : C9 | 6 |
| `aaa,ababbAbbb` | 12 | 666 | 666,8 | C2 x (C37 : C9) | 1 |
| `aa,abb,bcBccBC` | 12 | 680 | 680,38 | C5 : (C17 : C8) | 2 |
| `aaaa,aababbbb` | 12 | 820 | 820,7 | C41 : C20 | 4 |
| `aabAB,bbbbbbb` | 12 | 889 | 889,1 | C127 : C7 | 3 |
| `aaa,abbc,aCbCC` | 12 | 903 | 903,1 | C43 : C21 | 2 |
| `aabaB,bbbbbbb` | 12 | 903 | 903,2 | C3 x (C43 : C7) | 4 |
| `aaa,aabababbb` | 12 | 960 | 960,5748 | ((C2 x C2) . (C2 x C2 x C2 x C2)) : C15 | 6 |
| `aa,abbbc,aBBCC` | 12 | 960 | 960,641 | C16 . A5 = SL(2,5) . C8 | 2 |
| `aa,abb,bcBCCCC` | 12 | 1020 | 1020,15 | C3 x (C5 : (C17 : C4)) | 2 |
| `aa,abb,bcBcccc` | 12 | 1020 | 1020,16 | C5 x (C3 : (C17 : C4)) | 2 |
| `aaa,abAbbAbbb` | 12 | 1026 | 1026,50 | (C19 : C9) x S3 | 3 |
| `aaa,abcb,acBcc` | 12 | 1029 | 1029,14 | (C49 : C7) : C3 | 2 |
| `aaaaa,abbABBB` | 12 | 1055 | 1055,1 | C211 : C5 | 1 |
| `aaa,aabaaBBBB` | 12 | 1080 | 1080,63 | C9 x SL(2,5) | 21 |
| `aaaaa,aababbb` | 12 | 1100 | 1100,26 | (C11 : C5) x (C5 : C4) | 4 |
| `aab,aBB,acACCC` | 12 | 1210 | 1210,2 | C2 x (C121 : C5) | 1 |
| `aab,aBB,acAccc` | 12 | 1220 | 1220,2 | C4 x (C61 : C5) | 1 |
| `aaaaa,abbAbbb` | 12 | 1375 | 1375,11 | C11 : (C25 : C5) | 1 |
| `aa,abbc,aBCCCC` | 12 | 1680 | 1680,408 | C7 x (SL(2,5) : C2) | 2 |
| `abab,aaaaaBBB` | 12 | 1920 | ? | C32 . A5 = SL(2,5) . C16 | 1 |
| `aa,abbbb,bcBCC` | 12 | 2040 | ? | C3 : (C5 : (C17 : C8)) | 2 |
| `aa,abbbb,bcBcc` | 12 | 2040 | ? | C3 x (C5 : (C17 : C8)) | 3 |
| `aaaa,abABBBBB` | 12 | 2496 | ? | C3 : (C13 : (C16 : C4)) | 1 |
| `aaaa,abAbbbbb` | 12 | 2496 | ? | C3 x (C13 : (C16 : C4)) | 1 |
| `aaa,ababbbbbb` | 12 | 2520 | ? | C21 x SL(2,5) | 3 |
| `aaa,ababABBaB` | 12 | 2520 | ? | SL(2,5) x (C7 : C3) | 3 |
| `aaa,aababABBB` | 12 | 2880 | ? | SL(2,5) x SL(2,3) | 5 |
| `aaaaa,ababbbb` | 12 | 3000 | ? | C25 x SL(2,5) | 1 |
| `aaa,abAbbbbAB` | 12 | 3276 | ? | C7 : (C13 : (C3 x (C3 : C4))) | 1 |
| `aaaaa,abAbbAB` | 12 | 3410 | ? | C11 : (C2 x (C31 : C5)) | 1 |
| `aaaaaa,abABBB` | 12 | 4368 | ? | C7 : ((C13 : C3) x QD16) | 3 |
| `aaaaaa,abAbbb` | 12 | 4368 | ? | C7 : (C13 : (C3 x (C8 : C2))) | 3 |
| `aaa,abbc,aCCbC` | 12 | 4536 | ? | C7 x ((((C3 x C3) : C3) : Q8) : C3) | 1 |
| `aaa,abbb,bcBCC` | 12 | 4599 | ? | C7 : (C73 : C9) | 1 |
| `aaa,abbb,bcBcc` | 12 | 4617 | ? | C19 : (C27 : C9) | 1 |
| `aaaaa,abABBBB` | 12 | 5115 | ? | C3 x (C11 : (C31 : C5)) | 1 |
| `aaaaa,abAbbbb` | 12 | 5125 | ? | C41 : (C25 : C5) | 1 |
| `aaa,abABBaBBB` | 12 | 6144 | ? | ((C2 x C2) . ((C2 x C2 x C2) . ((C4 x C4) : C4) = (C4 x C4 x C2) . (C4 x C2 x C2)) = (C8 x C8 x C2) . (C4 x C2 x C2)) : C3 | 2 |
| `aaaa,abAbbbAB` | 12 | 7020 | ? | C5 : (C13 : ((C9 : C3) : C4)) | 1 |
| `aa,abbb,acbCCC` | 12 | 9072 | ? | C7 : (C3 x (((C3 x C3) : C3) : QD16)) | 6 |
| `aaa,aabAbbbAB` | 12 | 10584 | ? | (C7 x C7) : (Q8 : (C9 : C3)) | 8 |
| `aaa,ababAbABB` | 12 | 19656 | ? | C13 : (PSL(2,8) : C3) | 2 |
| `aaa,bbcc,abABc` | 12 | 43008 | ? | ((C2 x C2) . ((C2 x C2 x C2) . ((C2 x (C4 : C4)) : C2) = (C4 x C4 x C4) . (C2 x C2 x C2)) = (C8 x C8 x C4) . (C2 x C2 x C2)) : (C7 : C3) | 1 |
| `aaa,bbcc,abAbC` | 12 | 55296 | ? | ((C2 x C2) . ((C2 x C2 x C2) . ((C2 x (C4 : C4)) : C2) = (C4 x C4 x C4) . (C2 x C2 x C2)) = (C8 x C8 x C4) . (C2 x C2 x C2)) : (C9 : C3) | 1 |
| `aaa,abAbabbAB` | 12 | 59049 | ? | ((C9 x C3) . ((C9 x C9) : C9) = ((C9 x C9) : C9) . (C9 x C3)) : C3 | 1 |
| `aaa,ababbAbAB` | 12 | 59049 | ? | (C3 . ((C3 x C3) . ((C3 x C3 x C3) . (C3 x C3 x C3)) = (C9 x C9 x C3) . (C3 x C3 x C3)) = (C3 x (C27 : C9)) . (C3 x C3 x C3)) : C3 | 2 |
| `aaa,aababbbAB` | 12 | 86184 | ? | (C19 x PSL(2,8)) : C9 | 7 |
| `aaa,ababAbbAB` | 12 | 884736 | ? | ? | 3 |
| `aa,abb,bcbccbC` | 12 | 2361960 | ? | ? | 5 |
| `aaaa,ababAbbb` | 12 | 11616000 | ? | ? | 1 |
| `aa,abbb,acbccc` | 12 | 24530688 | ? | ? | 2 |
| `aaa,ababAbbaB` | 12 | 30020760 | ? | ? | 3 |
