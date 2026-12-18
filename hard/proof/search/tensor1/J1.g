Read("../../../class1_quotient/Q.g");
P:=Group(a,b);;
x:=b;;y:=a*b/a;;z:=a^-1*b*a;;
u:=x^2;;v:=y^2;;w:=z^2;;
Print("check ",[x*y^3=z^2,y*z^3=x^2,z*x^3=y^2,(x*y*z)^2=(),u^3=w/v*w*v,v^3=u/w*u*w,w^3=v/u*v*u,w/v^2*u/w^2*v/u^2=()],"\n");
Print("orders ",List([u,v,w,u/v,u*v,w*v*u,u^3/w,u^3/w^2],Order),"\n");
Print("index ",Index(P,Group(u,v,w)),"\n");
F:=FreeGroup("u","v","w");;u:=F.1;;v:=F.2;;w:=F.3;;
J:=F/[u^3/v/w*v/w,v^3/w/u*w/u,w^3/u/v*u/v,w/v^2*u/w^2*v/u^2];;
Print("ab ",AbelianInvariants(J),"\n");
Print("derived ab ",AbelianInvariants(DerivedSubgroup(J)),"\n");
if Index(P,Group(x^2,y^2,z^2))<>6 or AbelianInvariants(J)<>[19] or
   AbelianInvariants(DerivedSubgroup(J))<>[11,11,11] then Error("J");fi;
Print("PASS squares\n");
QUIT;
