F:=FreeGroup("b","c");;b:=F.1;;c:=F.2;;
sets:=[[F/[b^6,c^3/b^2*c*b],[0,1,2,3,4,5]],[F/[b^4,b*c*b*c/b/c^3],[0,1,2,3]]];;
for s0 in sets do
 T:=s0[1];;u:=T.1;;v:=T.2;;
 for j in s0[2] do
  Print("series ",s0[2]," j=",j," ");;
  for m in [1..6] do
   tab:=CosetTableFromGensAndRels(GeneratorsOfGroup(F),RelatorsOfFpGroup(T),[b,(c*b^j)^m]:max:=100000,silent:=true);;
   if tab=fail then Print("- ");else Print(Length(tab[1])," ");fi;
  od;
  Print("\n");
 od;
od;
QUIT;
