# Export simplified presentations of small normal subgroups.
Ex:=function(name,H)
 local K,Q,ii,gen,L,I,f;
 if IsFpGroup(H) then K:=H;else K:=Image(IsomorphismFpGroup(H));fi;
 Q:=Image(IsomorphismSimplifiedFpGroup(K));
 gen:=Length(GeneratorsOfGroup(Q));
 L:=RelatorsOfFpGroup(Q);
 Print(name," ",gen," lengths ",List(L,Length),"\n");
 f:=OutputTextFile(Concatenation("char",name,".txt"),false);SetPrintFormattingStatus(f,false);
 PrintTo(f,gen,"\n");
 for ii in L do PrintTo(f,JoinStringsWithSeparator(List(LetterRepAssocWord(ii),String)," "),"\n");od;
 CloseStream(f);
end;;
F:=FreeGroup("x","y");; x:=F.1;;y:=F.2;;
for code in [1,2,5,12,21] do
 if code=1 then R:=[x^3,x*y*x*y^3*x/y^2];fi;
 if code=2 then R:=[x^3,x*y*x*y^4*x/y];fi;
 if code=5 then R:=[x^6,y^3*x^2/y*x];fi;
 if code=12 then R:=[x^6,y^3/x^2*y*x];fi;
 if code=21 then R:=[x^4,x*y*x*y/x/y^3];fi;
 G:=F/R;;A:=NaturalHomomorphismByNormalSubgroup(G,DerivedSubgroup(G));;
 Q:=Image(A);;
 for i in AllSubgroups(Q) do
  Ex(Concatenation(String(code),"_",String(Index(Q,i))),PreImage(A,i));
 od;
od;

G:=F/[x^6,y^3/x/y^2/x^2];;
Ex("1_j",DerivedSubgroup(G));
F:=FreeGroup("x","y","z");;x:=F.1;;y:=F.2;;z:=F.3;;
G:=F/[x^3/y/z*y/z,y^3/z/x*z/x,z^3/x/y*x/y];;
Ex("1_eg",G);
QUIT;
