
const asrt=(b,m)=>{if(!b)throw Error(m)};function vec(n,m){return Array.from({length:m**n},(_,v)=>Array.from({length:n},()=>{let x=v%m;v=Math.floor(v/m);return x}))}
function choose(n,k){let a=[];function f(s,t){if(s.length===k){a.push(s);return}for(let i=t;i<=n-k+s.length;i++)f([...s,i],i+1)}f([],0);return a}
const sum=x=>x.reduce((a,b)=>a+b,0),sort=x=>[...x].sort((a,b)=>a-b);
function survival(a,q){return Math.max(...choose(a.length,q-1).map(E=>Math.min(...a.filter((_,i)=>!E.includes(i)))))}
function product(a,q){return Math.min(...choose(a.length,q).map(I=>sum(I.map(i=>a[i]))))}
let orderCases=0,powerStrict=0,powerCases=0,pairedCases=0,strictPaired=0,witness=null;
for(let n=1;n<=5;n++)for(let a of vec(n,4))for(let q=1;q<=n;q++){let v=survival(a,q),J=product(a,q),Jprev=q===1?0:product(a,q-1);asrt(v===sort(a)[q-1]&&v===J-Jprev,"survival quotient");orderCases++;let b=Math.ceil(J/q);asrt(b<=v,"power inclusion");powerCases++;if(b<v)powerStrict++}
for(let n=1;n<=3;n++)for(let m=1;m<=3;m++)for(let a of vec(n,3))for(let b of vec(m,3)){let c=sort(a.flatMap(x=>b.map(y=>x+y)));for(let q=1;q<=n*m;q++){let lhs=c[q-1],rhs=Infinity;for(let i=1;i<=n;i++)for(let j=1;j<=m;j++)if(i*j>=q)rhs=Math.min(rhs,sort(a)[i-1]+sort(b)[j-1]);asrt(lhs<=rhs,"paired inclusion");pairedCases++;if(lhs<rhs){strictPaired++;if(!witness)witness={a,b,q,lhs,rhs}}}}
let r={orderCases,powerCases,powerStrict,pairedCases,strictPaired,witness};let out=JSON.stringify(r,null,2);if(typeof console!=="undefined")console.log(out);out;
