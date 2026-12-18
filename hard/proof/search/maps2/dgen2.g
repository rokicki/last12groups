F:=FreeGroup("x","y","z");; x:=F.1;;y:=F.2;;z:=F.3;;
R:=[x*y^4/z,y*z^4/x,z*x^4/y];;
w:=x*y/x/y;;c:=i->x^i*w/x^i;;
for kj in [1,2] do
 if kj=1 then gens:=List([One(F),x,x^-1,z^-1,y/x,x/z],g->g*w/g);
 else gens:=List([0..6],c);fi;
 for ji in [2] do
  if ji=1 then rr:=ShallowCopy(R);else rr:=Concatenation(R,[w^2,c(0)*c(1)*c(2)*c(3)/(z^-1*w*z)]);fi;
  G:=F/rr;;U:=Subgroup(G,List(gens,g->MappedWord(g,[x,y,z],GeneratorsOfGroup(G))));;
  Print(kj," ",ji," index ",Index(G,U),"\n");
  T:=PresentationSubgroupMtc(G,U,"g");;Print("MTC ");TzPrintStatus(T);
  TzOptions(T).protected:=Length(gens);;TzOptions(T).lengthLimit:=5000000;;
  TzGoGo(T);;TzPrintStatus(T);
  H:=FpGroupPresentation(T);;L:=RelatorsOfFpGroup(H);;
  Print(Collected(List(L,Length)){[1..Minimum(14,Length(Set(List(L,Length))))]},"\n");
  f:=OutputTextFile(Concatenation("dgen2_",String(kj),String(ji),".txt"),false);; SetPrintFormattingStatus(f,false);
  for r in L do PrintTo(f,JoinStringsWithSeparator(List(LetterRepAssocWord(r),String)," "),"\n");od;CloseStream(f);
 od;
od;
QUIT;
