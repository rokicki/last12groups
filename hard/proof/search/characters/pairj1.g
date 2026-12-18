F:=FreeGroup("t","b");;t:=F.1;;b:=F.2;;
G:=F/[t^6,b^3/t/b^2/t^2];;D:=DerivedSubgroup(G);;
i:=IsomorphismFpGroup(D);;j:=IsomorphismSimplifiedFpGroup(Image(i));;H:=Image(j);;
Print("H ",GeneratorsOfGroup(H)," ",RelatorsOfFpGroup(H),"\n");
Print("to G ",List(GeneratorsOfGroup(H),h->PreImagesRepresentative(i,PreImagesRepresentative(j,h))),"\n");
Print("to H ",List([0..5],k->Image(j,Image(i,G.1^-k*G.2^2*G.1^k))),"\n");
QUIT;
