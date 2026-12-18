Read("../../../class1_quotient/Q.g");;
P:=Group(a,b);;
if a^3<>() or a*b*a*b^3*a*b^-2<>() or Size(P)<>2294218080 then Error("quotient");fi;
Print("order ",Size(P)," generator orders ",List([a,b,a*b],Order),"\n");
inspect:=function(points,size)
 local proj,Q,D,S,i;
 proj:=ActionHomomorphism(P,points);
 Q:=Image(proj);
 if Size(Q)<>size or AbelianInvariants(Q)<>[2,3] then Error("factor");fi;
 D:=DerivedSubgroup(Q);
 Print("order ",Size(Q)," images ",List([a,b,a*b],x->Order(Image(proj,x)))," ab ",AbelianInvariants(Q),"\n");
 Print("order of derived ",Size(D)," ab ",AbelianInvariants(D)," center ",AbelianInvariants(Center(D))," next ",Size(DerivedSubgroup(D)),"\n");
 if size=90720 and (AbelianInvariants(D)<>[] or Size(Center(D))<>6) then Error("B");fi;
end;;
inspect([1..1254],151734);
inspect([1255..5892],90720);
Print("PASS quotient\n");
QUIT;
