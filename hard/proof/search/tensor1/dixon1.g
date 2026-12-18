Read("setup1.g");;
start:=Runtime();;
SetInfoLevel(InfoWarning,0);
for i in [2..Length(ch)] do
 Print("start ",i," ");;
 d:=IrreducibleRepresentationsDixon(Bs,ch[i]);;
 if d=fail then Print("fail\n");continue;fi;
 mm:=List(gs,x->Image(d,x));;
 Print(" deg ",ch[i][1]," time ",Runtime()-start," cond ",Conductor(Flat(mm)),"\n");
 out:=OutputTextFile(Concatenation("dx1_",String(i),".g"),false);;
 SetPrintFormattingStatus(out,false);
 PrintTo(out,"mat:=",mm,";;\n");CloseStream(out);
od;
QUIT;
