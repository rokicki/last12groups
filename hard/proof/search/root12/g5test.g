F:=FreeGroup("t","x");; t:=F.1;;x:=F.2;;
R:=[t^6,x^3*t^2/x*t];; G:=F/R;;
t:=G.1;;x:=G.2;;
g:= x*t^-1/x*t^-2*x*t^2/x*t^2/x;;
ListH:=LowIndexSubgroupsFpGroup(G,13);;
h:=FactorCosetAction(G,First(ListH,H->Index(G,H)=13));;
K:=DerivedSubgroup(G);; N:=Intersection(K,Kernel(h));;
Print("K=",[Index(G,K),AbelianInvariants(K)]," N=",[Index(G,N),AbelianInvariants(N)],"\n");
Print("in order156 g^4/t^4 ",g^4/t^4 in N, " other ",g^2/t^5 in N, " comm ", Comm(t,g) in N," g4 order ",Order(Image(h,g^4)),"\n");
iso:=IsomorphismFpGroup(N);; M:=Image(iso);;
W:=[Comm(t,g),g^4/t^4,g^2/t^5,g^12,Comm(g,x^4),Comm(g,x)^13,x^4,Comm(t,x)^13];;
W:=Filtered(W,w->w in N);; for w in W do Print(w,"\n"); od;
imgs:=List(W,w->Image(iso,w));;
for i in [1..7] do
 ep:=EpimorphismPGroup(M,3,i);;Print(i," ",Size(Image(ep))," ",List(imgs,w->Order(Image(ep,w))),"\n");
od;
QUIT;
