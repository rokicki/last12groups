Read("pass5.g");;
F:=FreeGroup("s","y");;s:=F.1;;y:=F.2;;
S:=PermList(List([0..12],k->1+((k*9) mod 13)))*(14,15,16,17);;
Y:=(1,2,3,4,5,6,7,8,9,10,11,12,13);;
Q:=Group(S,Y);;Print(Size(Q)," ",S*Y/S=Y^3,"\n");
ff:=function(i) if i<0 then return s^(-1-i)*y^-1*s^(i+1);fi;return s^i*y*s^-i;end;;
for w in cands do
 R:=Product(List(w,ff));;G:=F/[s^12,R];;
 f:=GroupHomomorphismByImages(G,Q,[G.1,G.2],[S,Y]);;
 if f=fail then Print("wrong relation\n");continue;fi;
 K:=Kernel(f);;ab:=AbelianInvariants(K);;
 Print(w," ",ab);
 if ab=[3,3,3,3,3,3] then
   H:=Image(IsomorphismFpGroup(K));;
   for k in [2..4] do
     ep:=EpimorphismPGroup(H,3,k);; d:=Length(Factors(Size(Image(ep))));;Print(" ",d);if d<>[6,12,28,46][k] then break; fi;
   od;
 fi;Print("\n");
od;
QUIT;
