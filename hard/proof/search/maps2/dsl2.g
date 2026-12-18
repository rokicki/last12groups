F:=FreeGroup("x","y","z");; x:=F.1;;y:=F.2;;z:=F.3;;
R:=[x*y^4/z,y*z^4/x,z*x^4/y];;
w:=x*y/x/y;;c:=i->x^i*w/x^i;;
EmitTable:=function(name,g)
 local D,f,i,r,h,out;
 D:=NEWTC_CosetEnumerator([x,y,z],R,g,true,false);
 Print("name ",name," n ",D.n," secondary ",D.secount," aug ",Maximum(List(D.A,a->Maximum(List(D.aug[a+D.offset],Length)))),"\n");
 if D.n<>76 then Error("expected index 76");fi;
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
for k in [10,9,8,7] do EmitTable(String(k),List([0..k-1],c));od;
EmitTable("6",List([One(F),x,x^-1,z^-1,y/x,x/z],g->g*w/g));;
QUIT;
