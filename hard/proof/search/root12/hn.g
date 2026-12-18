F:=FreeGroup("t","y");;t:=F.1;;y:=F.2;;
S:=PermList(List([0..12],k->1+((k*3) mod 13)))*(14,15);;
Y:=(1,2,3,4,5,6,7,8,9,10,11,12,13);;
Q:=Group(S,Y);;Print(Size(Q)," ",S*Y/S=Y^9,"\n");
ff:=function(i) if i<0 then return t^(-1-i)*y^-1*t^(i+1);fi;return t^i*y*t^-i;end;;
hits:=[];;
test:=function(w,verbose)
local R,G,f,K,ab,H,k,ep,d;
 R:=Product(List(w,ff));;G:=F/[t^6,R];;
 f:=GroupHomomorphismByImages(G,Q,[G.1,G.2],[S,Y]);;
 if f=fail then Error("wrong relation");fi;
 K:=Kernel(f);;ab:=AbelianInvariants(K);;
 if verbose then Print(w, " ", ab, "\n");fi;
 if ab=[3,3,3,3,3,3] then
   Print(w," ",ab);Add(hits,w);
   H:=Image(IsomorphismFpGroup(K));;
   for k in [2..5] do
     ep:=EpimorphismPGroup(H,3,k);; d:=Length(Factors(Size(Image(ep))));;Print(" ",d);if d<>[6,12,28,46,70][k] then break; fi;
   od;Print("\n");
 fi;
end;;
