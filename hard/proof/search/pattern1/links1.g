Read("../../../class1_quotient/Q.g");;
G:=Group(a,b);; t:=(a*b)^-1;; u:=b^2*t;; v:=a/b;;
for g in [t,u,v,t^3,u^3,t^2,u^2,a] do Print("order ",Order(g)," cycle ",CycleStructurePerm(g),"\n");od;
Print("u conj t? ",IsConjugate(G,t,u)," inv? ",IsConjugate(G,t^-1,u),"\n");
Print("u3 conj t3? ",IsConjugate(G,t^3,u^3),"\n");
for g in [t,u,t^3,u^3,a] do
 C:=Centralizer(G,g);;Print("cent ",Size(C)," ",StructureDescription(C),"\n");
od;QUIT;
