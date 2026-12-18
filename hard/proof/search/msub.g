F:=FreeGroup("x","y","z");;x:=F.1;;y:=F.2;;z:=F.3;;
for k in [2,3,4] do
 rels:=[x*y^k/z,y*z^k/x,z*x^k/y];;
 G:=F/rels;;u:=G.2^k;;v:=G.1^k;;M:=Group(u,v);;SetParent(M,G);;
 Print(k," ",Index(G,M)," ",AbelianInvariants(M),"\n");
od;QUIT;
