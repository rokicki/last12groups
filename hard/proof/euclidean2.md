# A shorter closing relation for class 2

The [index-four subgroup](class2.md) has a second two-generator presentation. It is useful for trying new normal forms and searching for consequences of the long relator. Its order remains unknown. The [independent checker](check2closing.py) uses only the Python standard library.

## The starting word

In $N$ write $p=a_0$, $q=a_1$, $T=pqp$, and $a_{i+1}=a_i^{-1}T a_i^{-1}$. Recall the relations
$$p^3=q^3=(pq)^6=(pqpq^{-1})^6=1,\qquad W=a_4Tp^{-1}T^{-1}=1.$$

For this paragraph use `a,b` for $p,q$ and capitals for inverses. The reduced cyclic word $W$ in $C_3*C_3$ has length 34. In the following rotation the space marks a cut.

~~~text
BabaBabaBabaB ABABabaBabABABabaBABA
~~~

Replace the prefix by `ABAbABAbABA`. The old prefix times the inverse of the new one is a cyclic conjugate of the fourth relator or its inverse. Reduction and cyclic permutation give the word of length 30

~~~text
ABABabaBABaBAbABAbABaBABabaBab
~~~

## A Euclidean triangle group

Return to $p,q$. Put $y=pq$, $d=y^3$, $r=dy=y^4$ and $u=dp^{-1}$. Then $y=dr$, $q=p^{-1}dr=d(ur)d$. Also
$$pqpq^{-1}=d q^{-1}p^{-1}q=y^{-1}u y.$$
Thus the first four relations give exactly
$$p^3=d^2=u^6=r^3=[d,r]=(ur)^3=1,\qquad u=dp^{-1}.$$
Conversely these imply $(dr)^3=d$ and $(dr)^6=1$, recovering $d$ and $r$ from $p,q$.

Before imposing $(ur)^3$ we have the amalgam of $E=\langle d,u\mid d^2,u^6,(du)^3\rangle$ and $C_6=\langle d,r\rangle$ over $\langle d\rangle$. The calculations in $E$ can be checked by affine maps. With $\zeta=e^{\pi i/3}$ encode $z\mapsto i+j\zeta+\zeta^k z$ by $(i,j,k)$. Take
$$p=(0,0,2),\qquad d=(1,0,3),\qquad u=(1,0,1).$$

To see faithfulness, set $s=d u^{-3}$ and $s_i=u^i s u^{-i}$. The square of $d=s u^3$ gives $s_{i+3}=s_i^{-1}$. The cube of $du=s u^4$ gives $s_i s_{i+1}^{-1}s_{i+2}=1$. Two consecutive identities give $s_2=s_1s_0^{-1}=s_0^{-1}s_1$. Hence $s_0,s_1$ commute and all the $s_i$ belong to their subgroup. Each word has the form $s_0^m s_1^n u^k$ with $0\le k<6$. In the affine model $s_0,s_1$ are independent translations by $(1,-2)$ and $(2,-1)$, while $u$ has rotation of order six. Only the trivial normal form can act as the identity. This proves that every equality of the Euclidean coordinates used below is valid in the abstract presentation.

## Five substitutions

Here `P,R,U` are inverses of `p,r,u` and `d` is self-inverse. Read each cyclic word as pairs $r^{\pm1}h$ with $h\in E$. An intermediate $d$ can slide across an $r^{\pm1}$. Replace $r$ by $U R U R U$ or $R$ by $u r u r u$ using $(ur)^3$. A twist puts a $d$ on both sides of the replacement. It is valid because $d$ commutes with the replaced letter.

| Pair to replace in the preceding row, counting from 1 | Twist | Result up to cyclic permutation and inversion | Pairs |
|---|---|---|---:|
| Initial $W$ after $q=p^{-1}dr$ | | `rpdprdpRdprdPrpdrpdprdpRdprdpRdpd` | 10 |
| 4 | No | `rpdprdpRdPRdpdpdrpdprdpRdprdpRdpd` | 9 |
| 7 | Yes | `rpdprdpRdPRdpdpdrpdpRPdRdpRdpd` | 8 |
| 7 | Yes | `rpdprPdPRdPdPdrpdrPdRPdP` | 6 |
| 5 | Yes | `rpdprPdPRdPdPdrPdRpdrdPdP` | 6 |
| 4 | Yes | `rpdprPdPRdPRpdrdprPdP` | 6 |

The checker starts from the recurrence for $a_4$. For each comparison it multiplies consecutive Euclidean factors, moves a separating $1$ or $d$ past the next $r$ and combines powers of $r$. It tries both orientations and all rotations of the resulting pairs, allowing $h_i\mapsto d^{e_i}h_i d^{e_{i+1}}$ with cyclic binary indices. Each match witnesses an allowed sequence of moves. No uniqueness assumption about the reduced words in the quotient by $(ur)^3$ is needed.

## Eliminating two letters

Write $A=(pd)^2=u^{-2}$ and $Z=r^{-1}ur^{-1}$. The last line is equivalent to
$$r A r A^{-1} Z p Z^{-1} A^{-1}=1.$$
Since $A^3=1$, it says
$$ZpZ^{-1}=A r^{-1} A^{-1} r^{-1} A=(A r^{-1} A)^2.$$
Define $p=Z^{-1}(A r^{-1} A)^2 Z$ and $d=u p$ as words in $u,r$. We now have
$$N\cong\langle u,r\mid u^6,\ r^3,\ (ur)^3,\ (r^{-1}u^2)^6,\ d^2,\ [d,r]\rangle.$$
Indeed $A^{-1}(A r^{-1}A)A=r^{-1}u^2$, accounting for $p^3$. In reverse one recovers $q=d(ur)d$ and all the preceding relations. The shortened form and the original one describe the same group.
