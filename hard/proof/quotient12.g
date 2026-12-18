# GAP check of letter conventions and larger class 12 finite quotients.
# Run from the workspace root with gap -q -T -r -b -A hard/proof/quotient12.g
Read("hard/perm/perm_12p2.g");;
u := a;; v := b;;
A := u;; B := v^-1*u^-1*v^-3;; C := v;;
if A^3 <> () or A*B^2 <> () or A*C*B*C^3 <> () then
  Error("wrong census relations");
fi;
Print("Witness orders in the supplied image ",Order(C*B^2)," ",Order(C*B^3),"\n");
Q := Group(B,C);;
if Size(Q) <> 12096 or Order(C) <> 72 or C^9*B <> B*C^9 then
  Error("unexpected image or central subgroup");
fi;
F := FreeGroup("b","c");; x := F.1;; y := F.2;;
G := F/[x^6, y^3*x^-2*y*x];;
hom := GroupHomomorphismByImages(G,Q,[G.1,G.2],[B,C]);;
if hom = fail then Error("invalid map"); fi;
for j in [1,2,4,8] do
  K := PreImage(hom,Subgroup(Q,[C^(9*j)]));;
  Print("index ",Index(G,K),"  abelian invariants ",AbelianInvariants(K),"\n");
  H := Range(IsomorphismFpGroup(K));;
  logs := [];;
  for k in [1..4] do
    epi := EpimorphismPGroup(H,3,k);;
    Add(logs,Length(Factors(Size(Image(epi)))));
    if k > 1 and logs[k] = logs[k-1] then break; fi;
  od;
  Print("log_3 orders through first repeat ",logs,"\n");
  if (j=1 and logs<>[7,21,21]) or (j>1 and logs<>[16,37,58,58]) then
    Error("unexpected p-quotient orders");
  fi;
od;
Print("LCM with the reported orders 600 and 1752 is ",Lcm(12096*3^58,600,1752),"\n");
QUIT;
