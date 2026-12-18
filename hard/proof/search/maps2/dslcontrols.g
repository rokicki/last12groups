F:=FreeGroup("x","y","z");; x:=F.1;;y:=F.2;;z:=F.3;;

w:=x*y/x/y;;c:=i->x^i*w/x^i;;
EmitTable:=function(name,g,R,kk)
 local D,f,i,r,h,out;
 D:=NEWTC_CosetEnumerator([x,y,z],R,g,true,false);
 Print("name ",name," n ",D.n," secondary ",D.secount," aug ",Maximum(List(D.A,a->Maximum(List(D.aug[a+D.offset],Length)))),"\n");
 if D.n<>kk*(kk^2+3) then Error("unexpected index");fi;
 f:=OutputTextFile(Concatenation("dsl2_",name,".txt"),false); SetPrintFormattingStatus(f,false);
 out:=function(v) PrintTo(f,JoinStringsWithSeparator(List(v,String)," "),"\n");end;
 out([Length(g),D.secount]);
 for i in [Length(g)+1..D.secount] do out(D.secondary[i]);od;
 for i in [1..Length(g)] do out(Concatenation(NEWTC_Rewrite(D,1,D.subgword[i]),[-i]));od;
 for i in [1..D.n] do
  for r in D.rels do out(NEWTC_Rewrite(D,i,r));od;
 od;
 CloseStream(f);
end;;

for kk in [2,3,4] do
 R:=[x*y^kk/z,y*z^kk/x,z*x^kk/y];
 EmitTable(Concatenation("k",String(kk)),List([0..7],c),R,kk);
od;
QUIT;
