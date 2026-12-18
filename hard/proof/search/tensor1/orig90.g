# abelian invariants of the kernel of the order-90720 quotient of class 1 (points 1255..5892 of Q.g)
Read("../../../class1_quotient/Q.g");
f:=FreeGroup("a","b");; G:=f/[f.1^3, f.1*f.2*f.1*f.2^3*f.1*f.2^-2];;
P:=Group(a,b);; act:=Action(P,[1255..5892]);; Print("group order ",Size(act),"\n");
h:=GroupHomomorphismByImages(G,act,GeneratorsOfGroup(G),GeneratorsOfGroup(act));;
K:=Kernel(h);; t:=Runtime();
Print("kernel index ",Index(G,K),"  abelian invariants ",AbelianInvariants(K),"  (",Runtime()-t," ms)\n");
# image of this kernel in the 151734 quotient
a1:=Action(P,[1..1254]);; N:=Kernel(ActionHomomorphism(P,[1255..5892]));;
im:=Action(N,[1..1254]);; Print("kernel of the 90720 map inside Q has order ",Size(N)," ; abelian invariants of that image ",AbelianInvariants(im)," derived length ",DerivedLength(im),"\n");
QUIT;
