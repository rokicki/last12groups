for k in [2,3,4] do
F:=FreeGroup(k+1);;r:=GeneratorsOfGroup(F){[1..k]};;t:=F.(k+1);;
rels:=List(r,x->x^6);;
for i in [1..k-1] do Add(rels,t*r[i+1]*t*r[i]^2);od;
Add(rels,t^2*r[1]*r[k]^2);
for ext in [[],[(t*r[1])^3]] do
 G:=F/Concatenation(rels,ext);;
 Print(k," ",Length(ext)," ",AbelianInvariants(G)," ",AbelianInvariants(DerivedSubgroup(G)),"\n");
od;od;QUIT;
