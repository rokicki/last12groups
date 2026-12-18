f:=FreeGroup("t","b");;t:=f.1;;b:=f.2;;
for r in [[t^6,b^3/t/b^2/t^2],[(t/b)^3,b^3/t/b^2/t^2]] do
 G:=f/r;;D:=DerivedSubgroup(G);;
 Print(AbelianInvariants(G)," ",AbelianInvariants(D),"\n");
 J:=Image(IsomorphismFpGroup(D));; H:=Image(IsomorphismSimplifiedFpGroup(J));;
 Print(Length(GeneratorsOfGroup(H))," ",List(RelatorsOfFpGroup(H),Length)," ",RelatorsOfFpGroup(H),"\n");
 K:=DerivedSubgroup(H);;
 Print("next ",AbelianInvariants(K),"\n");
od;
QUIT;
