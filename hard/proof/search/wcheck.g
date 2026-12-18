for k in [2,3] do
F:=FreeGroup("x","y","z");;x:=F.1;;y:=F.2;;z:=F.3;;
G:=F/[x*y^k/z,y*z^k/x,z*x^k/y];;
phi:=IsomorphismPermGroup(G);;P:=Image(phi);;
x:=Image(phi,G.1);;y:=Image(phi,G.2);;z:=Image(phi,G.3);;
w:=x*y/x/y;;
u:=x^k*y^k*z^k;;
Print(k," ", Size(P)," ",u=w," ",u=w^z," ",u=w^(x*z)," ", Order(w),"\n");
od;QUIT;
