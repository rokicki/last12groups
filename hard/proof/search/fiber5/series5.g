F:=FreeGroup("a","b","c","d","e");; g:=GeneratorsOfGroup(F);;
f:=GroupHomomorphismByImages(F,F,g,[g[2],g[3],g[4],g[5],g[3]^-1*g[1]^-1*g[2]*g[5]]);;
q:=GroupHomomorphismByImages(F,F,g,[g[1]*g[4]*g[5]^-1*g[2]^-1,g[1],g[2],g[3],g[4]]);;
if f*q<>IdentityMapping(F) or q*f<>IdentityMapping(F) then Error("not inverse"); fi;
Y:=function(i)
 if i<0 then return Image(q^(-i),g[1]);else return Image(f^i,g[1]);fi;
end;;
zy:=i->Product([0..5],j->Y(i+2*j));;
Rel5:=List([-10..-5],i->zy(i)/zy(i+1));;
D:=F/Rel5;;
Print("D ab=",AbelianInvariants(D),"\n");
K:=DerivedSubgroup(D);;
Print("index ",Index(D,K)," K ab=",AbelianInvariants(K),"\n");
M:=Image(IsomorphismFpGroup(K));;
Print("raw ",Length(GeneratorsOfGroup(M))," ",List(RelatorsOfFpGroup(M),Length),"\n");
H:=Image(IsomorphismSimplifiedFpGroup(M));;
Print("simpl ",Length(GeneratorsOfGroup(H))," ",List(RelatorsOfFpGroup(H),Length),"\n");

e:=EpimorphismPGroup(H,3,7);; p:=Image(e);;
for n in PCentralSeries(p,3) do
 Print("log |M| ",LogInt(Size(n),3)," abelian ",Collected(AbelianInvariants(n)),"\n");
od;
QUIT;
