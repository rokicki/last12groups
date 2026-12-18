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
for XT in AllSmallNonabelianSimpleGroups([1..65535]) do
 if Size(XT) in [6048,7920,25920,29120,58800,62400] then
  ExportDTarget(Concatenation("s",String(Size(XT))),XT);
 fi;
od;
QUIT;
