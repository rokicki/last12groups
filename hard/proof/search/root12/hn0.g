Read("hn.g");;
Read("hcand5.g");;
for w in cands do test(w,true);od;
for w in [[-6, 0, 1, -1, 4, -3, 3], [-6, 0, 4, -1, 3, 1, -3], [-6, 3, -3, -2, 4, 1, 1]] do test(w,true);od;
QUIT;
