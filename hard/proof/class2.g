# Run with gap -q -T -r -b -A hard/proof/class2.g
F := FreeGroup("x","y","z");; x := F.1;; y := F.2;; z := F.3;;
rels := [x*y^4/z,y*z^4/x,z*x^4/y];;
w := x*y/x/y;;
conjugators := [One(F),x,x^-1,z^-1,y/x,x/z];;
gens := List(conjugators,g -> g*w/g);;
G := F/rels;;
D := Subgroup(G,List(gens,g -> MappedWord(g,[x,y,z],GeneratorsOfGroup(G))));;
Print("Abelian invariants of F^4(3) ",AbelianInvariants(G),"\n");
Print("Six conjugates give index ",Index(G,D)," and invariants ",AbelianInvariants(D),"\n");
if Index(G,D) <> 76 or Product(AbelianInvariants(G)) <> 76 or
   AbelianInvariants(D) <> [] then Error("unexpected class 2 result"); fi;
if LoadPackage("ace") = true then
  check := ACEStats([x,y,z],rels,gens : hard, wo:=1000000, silent);;
  Print("ACE index ",check.index,", maximum ",check.maxcosets,"\n");
  if check.index <> 76 then Error("ACE discrepancy"); fi;
fi;
QUIT;
