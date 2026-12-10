default(parisizemax,480000000);
recoverpoint(n,a,b,ep,pts)={
  my(U=a*(a+b),V=b*(a-b),H=a^2-2*a*b-b^2,K=H+4*b^2,G=4*a^2-H);
  my(A=n*U*K,B=n*V*G,E=ellinit([0,A+B,0,A*B,0]));
  my(tors=[[0],[0,0],[-A,0],[-B,0]],Q,u=0,v=0,r=0,raw,ints,den=1,pt);
  for(j=1,#pts,for(k=1,4,
    pt=elladd(E,pts[j],tors[k]); if(#pt==1,next);
    Q=pt[1];
    if(issquare(-Q/(U*V),&r) && issquare((Q+A)/(n*U*H),&v) && issquare(-(Q+B)/(n*V*H),&u),
      if(r==0,next);
      raw=[(u+v)/2,(u-v)/2,1,r/(2*n)]; den=denominator(raw);
      ints=apply(x->abs(x*den),raw); ints=ints/gcd(ints);
      if(ints[1]^4+ints[2]^4+ints[3]^4!=2*n^2*ints[4]^4,error("quartic verification failed"));
      print("POINT ",n," ",a," ",b," ",ints);return(1)
    )
  ));
  return(0)
}
map1187()={
  my(n=1187,Ep=ellinit([0,32*n,0,(18*n)^2,0]),E=ellinit([0,140*n,0,72*68*n^2,0]));
  my(raw=-3536*x^4+1316*x^3+1858*x^2+21492*x-3645,C=select(v->v[1]==raw,ell2cover(Ep)));
  if(#C!=1,error("quartic map not found"));
  my(vect=[112697,-52758,-90870,-55887],mons=List());
  for(i=1,4,for(j=i,4,listput(mons,vect[i]*vect[j])));
  my(mv=Vec(mons)~);
  if([-9,2,-10,4,-13,6,20,10,-10,-11]*mv!=0 || [186,-184,-124,-60,-130,48,-124,-332,-216,-246]*mv!=0,error("relative quadrics failed"));
  my(t=([-1959,1182,4290,-2436,3225,-5958,-8316,2628,414,1457]*mv)/([3876,-3944,7480,-816,476,-952,-1632,-5712,-136,-748]*mv));
  if(t!=1072544903/802153412,error("relative rational parameter failed"));
  my(sol=[t,11447646808990631189/80431262047905218]);
  if(sol[2]^2!=subst(raw,x,sol[1]),error("quartic square failed"));
  my(P=substvec(C[1][2],[x,y],sol),xp=P[1],yp=P[2],Q,T);
  if(!ellisoncurve(Ep,P)||xp==0,error("elliptic image failed"));
  Q=[-68*n+yp^2/xp^2,yp*((18*n)^2-xp^2)/xp^2];
  if(!ellisoncurve(E,Q),error("dual failed"));
  my(tors=[[0],[0,0],[-72*n,0],[-68*n,0]]);
  for(j=1,16,
    if(recoverpoint(n,3,1,E,[Q]),return(1));
    my(hit=0);for(k=1,4,if(ellisdivisible(E,elladd(E,Q,tors[k]),2,&T),Q=T;hit=1;break));
    if(!hit,error("target lift unavailable"))
  )
}
map1187();
quit;
