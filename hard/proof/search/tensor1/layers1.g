# Recheck the smaller kernel. This computation is separate from the determinants.
F:=FreeGroup("u","v","w");;u:=F.1;;v:=F.2;;w:=F.3;;
J:=F/[u^3/v/w*v/w,v^3/w/u*w/u,w^3/u/v*u/v,w/v^2*u/w^2*v/u^2];;
Read("setup1.g");;
onto:=GroupHomomorphismByImages(J,Bs,GeneratorsOfGroup(J),gs);;
if onto=fail or Size(Image(onto))<>15120 then Error("map");fi;
L:=Kernel(onto);;t:=Runtime();;
if Index(J,L)<>15120 or AbelianInvariants(L)<>[19] then Error("kernel");fi;
Print("PASS smaller kernel, abelianization C19, time ",Runtime()-t," ms\n");
QUIT;
