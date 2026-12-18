# Export faithful right Cayley walks of the targets, checking size and inverse permutations.
ExportDTarget:=function(name,S)
 local g,h,T,E,F,I,n,j,k,gen,ix,U,f,s,t,m,w;
 E:=Elements(S);
 n:=Size(S);gen:=GeneratorsOfGroup(S);
 if n>=65536 then Error("target too large");fi;
 if not IsSimpleGroup(S) then Error("simple target required");fi;
 if E[1]<>One(S) then Error("identity must index first");fi;
 f:=OutputTextFile(Concatenation(name,".grp"),false);SetPrintFormattingStatus(f,false);
 PrintTo(f,n," ",Length(gen),"\n");
 for g in gen do
  s:=List(E,x->PositionSorted(E,x*g));
  if Set(s)<>[1..n] or not ForAll([1..n],j->E[s[j]]=E[j]*g) then Error("right walk");fi;
  PrintTo(f,JoinStringsWithSeparator(List(s,j->String(j-1))," "),"\n");
 od;
 CloseStream(f);
 Print(name," ",n," ",Number(E,x->x^2=One(S))," incl identity\n");
end;;
for n in [5,6,7,8] do ExportDTarget(Concatenation("a",String(n)),AlternatingGroup(n));od;
for q in [7,8,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47] do
 ExportDTarget(Concatenation("l",String(q)),PSL(2,q));
od;
for q in [3,4] do ExportDTarget(Concatenation("p",String(q)),PSL(3,q));od;
QUIT;
