F:=FreeGroup("t","x");; t:=F.1;;x:=F.2;;
R:=[t^6,x^3*t^2/x*t];; G:=F/R;;
t:=G.1;;x:=G.2;;
g:= x*t^-1/x*t^-2*x*t^2/x*t^2/x;;
ListH:=LowIndexSubgroupsFpGroup(G,13);;
h:=FactorCosetAction(G,First(ListH,H->Index(G,H)=13));;
K:=DerivedSubgroup(G);; N:=Intersection(K,Kernel(h));;
iso:=IsomorphismFpGroup(N);; M:=Image(iso);;
ep:=EpimorphismPGroup(M,3,1);; P:=Image(ep);;
L:=MaximalSubgroupClassReps(P);; Print(Length(L),"\n");
for j in [1,17,253,64] do
  S:=PreImage(iso,PreImage(ep,L[j]));;
  hom:=FactorCosetAction(G,S);;
  Q:=Image(hom);; Print(j, "  ",Index(G,S)," ", Size(Q),"\n");
  if Size(Q)=156*3^6 then break;fi;
od;
s:=Image(hom,g^-1);; u:=Image(hom,x);;
Print("Orders ",Order(s)," ",Order(u)," ",Order(u/s^3)," ",Order(u/s^3*s^6),"\n");
Read("rels.g");;
D:=DerivedSubgroup(Q);;
first:=0;; non:=0;; valid:=0;;best:=0;;
for y in D do
 if Order(y) mod 13 <> 0 then continue;fi;
 if y<>Minimum(List([0..11],j->y^(s^j))) then continue;fi;
 first:=first+1;
 Y:=List([0..11],j->s^j*y/s^j);
 Ys:=Concatenation(List(Reversed(Y),Inverse),Y);
 if Size(Group(s,y))<Size(Q) then continue;fi;
 non:=non+1;
 for z in cands do
  if Product(List(z,k->Ys[k+13]))=() then
    Print("pass ",Order(y)," ",z,"\n");valid:=valid+1;
  fi;
 od;
od;
Print(first," ",non," ",valid,"\n");
QUIT;
