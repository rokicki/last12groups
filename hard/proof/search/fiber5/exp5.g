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
if Index(D,K)<>13 or AbelianInvariants(D)<>[13] or
    AbelianInvariants(K)<>ListWithIdenticalEntries(6,3) then Error("abelianizations");fi;
if Length(GeneratorsOfGroup(H))<>6 or Length(RelatorsOfFpGroup(H))<>30 then
  Error("Different simplification. Use the saved k5data.py after comparing GAP versions.");
fi;
p:=EpimorphismPGroup(H,3,2);; P:=Image(p);;
pc:=Pcgs(P);; z:=Center(P);;
if Size(P)<>3^12 or Exponent(P)<>3 or Size(z)<>3^6 or DerivedSubgroup(P)<>z or
   List(GeneratorsOfGroup(H),x->Image(p,x))<>pc{[1..6]} or Group(pc{[7..12]})<>z then
  Error("second quotient or coordinates");
fi;
Print("Class two order 3^12, exponent three, derived group equals center of rank six\n");
for j in [6,7] do
 e:=EpimorphismPGroup(H,3,j);; U:=Image(e);;
 if Size(U)<>3^79 then Error("3-tower");fi;
od;
series:=PCentralSeries(U,3);;
if List(series,x->LogInt(Size(x),3))<>[79,73,67,51,33,9,0] or
   AbelianInvariants(series[3])<>ListWithIdenticalEntries(60,3) then Error("3-part");fi;
Print("PASS  Third term of lower exponent-3 series has abelianization 3^60\n");
out:=OutputTextFile("k5new.py",false);;
SetPrintFormattingStatus(out,false);
PrintTo(out,"rels=",List(RelatorsOfFpGroup(H),LetterRepAssocWord),"\ncomm=",List(Combinations([1..6],2),p->ExponentsOfPcElement(pc,Comm(pc[p[1]],pc[p[2]])){[7..12]}),"\n");
CloseStream(out);
QUIT;
