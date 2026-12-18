F:=FreeGroup(11);; Xs:=Concatenation([One(F)],GeneratorsOfGroup(F));;
f:=i->Xs[1+i mod 12];;
R:=List([0..11],i->f(i)*f(i+3)*f(i+6)/f(i+10));;
for i in [12,11] do
 G:=F/R{[1..i]};;
 Print(i," ",AbelianInvariants(G)," ");K:=DerivedSubgroup(G);;Print(AbelianInvariants(K),"\n");
 if AbelianInvariants(K)=[3,3,3,3,3,3] then
   H:=Image(IsomorphismFpGroup(K));;
   for k in [2..6] do
     ep:=EpimorphismPGroup(H,3,k);; d:=Length(Factors(Size(Image(ep))));;Print(" ",d);if d<>[6,12,28,46,70,79][k] then break; fi;
   od;Print("\n");
 fi;
od;QUIT;
