Read("setup1.g");;
ZB:=Center(Bs);;
f:=NaturalHomomorphismByNormalSubgroup(Bs,ZB);;
LA:=ConjugacyClassesSubgroups(Image(f));;
els:=AsSSortedList(Bs);; pos:=x->PositionSorted(els,x)-1;;
if els[1]<>One(Bs) then Error("identity first");fi;
classno:=List(els,g->-1);;
for i in [1..Length(ch)] do
 for e in ConjugacyClasses(T)[i] do classno[pos(e)+1]:=i-1;od;
od;
if -1 in classno then Error("classes");fi;
poly:=function(v)
 local q,r;
 q:=Conductor(v);
 if 168 mod q<>0 then Error("conductor ",q);fi;
 r:=CoeffsCyc(v,q);
 return List(Filtered([1..q],j->r[j]<>0),j->[(j-1)*(168/q),r[j]]);
end;;
succ:=List(gs,r->List(els,x->pos(x*r)));;
out:=OutputTextFile("perfect1.py",false);;SetPrintFormattingStatus(out,false);
PrintTo(out,"succ=",succ,"\nclassno=",classno,"\nchars=",List(ch,c->List(c,poly)),"\n");
search:=function()
 local todo,a1,aS,at,aa,yy,i,lin,j,x,li,k;
 todo:=[1..Length(ch)];
 PrintTo(out,"lines={\n");
 for a1 in LA do
  aS:=PreImage(f,Representative(a1));
  if Size(aS)<=216 then
   at:=CharacterTable(aS);
   aa:=Filtered(Irr(at),s->s[1]=1 and 168 mod Conductor(s)=0);
   for i in ShallowCopy(todo) do
    yy:=RestrictedClassFunction(ch[i],at);
    lin:=First(aa,s->ScalarProduct(yy,s)=1);
    if lin<>fail then
     li:=[];
     for j in [1..Length(lin)] do
      for x in ConjugacyClasses(at)[j] do
       Add(li,[pos(x),poly(ComplexConjugate(lin[j]))]);
      od;
     od;
     PrintTo(out,i-1,":",li,",\n");
     Print(i," rank one on ",Size(aS),"\n");
     RemoveSet(todo,i);
    fi;
   od;
  fi;
 od;
 PrintTo(out,"}\ntensors={\n");
 for i in todo do
  k:=fail;
  for j in [1..i-1] do
   if not j in todo and IsInt(ch[i][1]/ch[j][1]) then
    k:=First(Difference([1..j],todo),l->ch[j]*ch[l]=ch[i]);
    if k<>fail then PrintTo(out,i-1,":[",j-1,",",k-1,"],\n");break;fi;
   fi;
  od;
  if k=fail then Error("no rank-one or tensor construction for ",i);fi;
  Print(i," as tensor ",j," ",k,"\n");
 od;
 PrintTo(out,"}\n");
end;;
search();;
galB:=List(Filtered([1..168],t->Gcd(t,168)=1),t->List(ch,chi->Position(List(ch,ValuesOfClassFunction), List(chi,z->GaloisCyc(z,t)))-1));;
PrintTo(out,"gal=",galB,"\n");
CloseStream(out);;
Print("PASS perfect factor\n");
QUIT;
