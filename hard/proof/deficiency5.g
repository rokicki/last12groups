# Run with GAP 4.13.0 and ANUPQ. See class5.md for the argument.
if LoadPackage("anupq") <> true then Error("ANUPQ is needed"); fi;
F:=FreeGroup(11);;
Xs:=Concatenation([One(F)],GeneratorsOfGroup(F));;
letter:=i->Xs[1+i mod 12];;
rels:=List([0..11],i->letter(i)*letter(i+3)*letter(i+6)/letter(i+10));;
D:=F/rels;;
K:=DerivedSubgroup(D);;
if AbelianInvariants(D)<>[13] or Index(D,K)<>13 then Error("D ab");fi;
H:=Image(IsomorphismFpGroup(K));;
if AbelianInvariants(H)<>ListWithIdenticalEntries(6,3) then Error("K ab");fi;
Print("D ab = C13, K ab = C3^6\n");
for j in [1..7] do
  pgroup:=Image(EpimorphismPGroup(H,3,j));;
  if Size(pgroup)<>3^([6,12,28,46,70,79,79][j]) then Error("tower");fi;
  Print("Class ",j,"  log3 order ",Length(Factors(Size(pgroup))),"\n");
od;
P:=Pq(H: Prime:=3,ClassBound:=7,Workspace:=20000000);;
U:=PqPCover(H: Prime:=3,ClassBound:=7,Workspace:=20000000);;
if Size(P)<>3^79 or Size(U)<>3^100 then Error("orders");fi;
if AbelianInvariants(U)<>ListWithIdenticalEntries(6,9) then Error("U ab");fi;
# Check the homomorphism and its kernel independently of the cover designation.
u:=Pcgs(U){[1..6]};; p:=Pcgs(P){[1..6]};;
if Size(Group(u))<>Size(U) then Error("generators");fi;
phi:=GroupHomomorphismByImages(U,P,u,p);;
if phi=fail or Size(Image(phi))<>Size(P) then Error("no surjection");fi;
W:=Kernel(phi);;
if AbelianInvariants(W)<>ListWithIdenticalEntries(21,3) or
   not IsCentral(U,W) or Size(W)<>3^21 then Error("kernel");fi;
Print("PASS  U of order 3^100 with U ab = C9^6 maps onto P of order 3^79\n",
      "      The kernel is central elementary abelian of rank 21.\n");
QUIT;
