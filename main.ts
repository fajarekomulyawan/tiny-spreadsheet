import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const M=Math,E=c=>({e:c}),e=v=>v!==null&&typeof v=='object',
[DIV,VAL,REF,NAM,NA,NUM,CIRC]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E),
NRE=/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?%?$/,MT=M.trunc;
function N(v){if(e(v))throw v;if(v===null)return 0;if(typeof v=='number')return v;if(typeof v=='boolean')return v?1:0;const s=v.trim();if(!NRE.test(s))throw VAL;return Number(s.replace(/%$/,''))/(s.endsWith('%')?100:1)}
function T(v){if(e(v))throw v;if(v===null)return'';if(typeof v=='string')return v;if(typeof v=='boolean')return v?'TRUE':'FALSE';return v===0?'0':String(Number(v.toPrecision(15)))}
function B(v){if(e(v))throw v;if(v===null)return false;if(typeof v=='boolean')return v;if(typeof v=='number')return v!==0;const s=v.toUpperCase();if(s=='TRUE')return true;if(s=='FALSE')return false;throw VAL}
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const DF=[0,'',false];
function C(a,b){if(a===null)a=b===null?0:DF[rk(b)];if(b===null)b=DF[rk(a)];const x=rk(a),y=rk(b);if(x!=y)return x-y;if(x==0)return a<b?-1:a>b?1:0;if(x==1){const p=a.toLowerCase(),q=b.toLowerCase();return p<q?-1:p>q?1:0}return a===b?0:a?1:-1}
const D0=Date.UTC(1899,11,30);
function P(s){const t=s.split(/(\d+(?:\.\d+)?|"(?:[^"]|"")*"|\$?[A-Z]\$?\d{1,3}(?::\$?[A-Z]\$?\d{1,3})?|[A-Za-z_][\w.]*|<>|<=|>=|\S)/).filter(x=>x.trim()),refs=new Set();
let i=0;const pk=()=>t[i];
function prim(){const x=t[i++];if(x=='('){const v=lv(0);i++;return v}
if(x[0]=='"')return[1,x.slice(1,-1).replace(/""/g,'"')];
if(x[0]>='0'&&x[0]<='9')return[0,Number(x)];
if(/^\$?[A-Z]\$?\d/.test(x)){const q=x.replace(/\$/g,'').split(':'),f=z=>[z.charCodeAt(0)-64,Number(z.slice(1))],a=f(q[0]);
if(q[1]){const b=f(q[1]),c1=Math.min(a[0],b[0]),r1=Math.min(a[1],b[1]),c2=Math.max(a[0],b[0]),r2=Math.max(a[1],b[1]);
for(let r=r1;r<=r2;r++)for(let c=c1;c<=c2;c++)refs.add(r*32+c);
return[4,c1,r1,c2,r2]}
refs.add(a[1]*32+a[0]);return[3,a[0],a[1]]}
const u=x.toUpperCase();
if(pk()=='('){i++;const a=[];if(pk()!=')'){a.push(lv(0));while(pk()==','){i++;a.push(lv(0))}}i++;return[6,u,a]}
return u=='TRUE'?[2,true]:u=='FALSE'?[2,false]:[6,'#',[]]}
function sgn(){const o=pk();let x;if(o=='-'){i++;x=[8,sgn()]}else if(o=='+'){i++;x=sgn()}else x=prim();
while(pk()=='%'){i++;x=[9,x]}return x}
const OPS=[['=','<>','<','>','<=','>='],['&'],['+','-'],['*','/'],['^']];
function lv(l){let x=l==4?sgn():lv(l+1);while(OPS[l].includes(pk())){const o=t[i++];x=[7,o,x,l==4?sgn():lv(l+1)]}return x}
return[lv(0),refs]}
const K=(c,r)=>r*32+c;
function load(tx){const cells=new Map(),fm=new Set(),as=new Map(),rf=new Map(),order=[];
for(const ln of tx.split('\n')){const t=ln.indexOf('\t');if(t<0)continue;const q=ln.slice(0,t),s=ln.slice(t+1),k=K(q.charCodeAt(0)-64,Number(q.slice(1)));
if(s[0]=='='){const[ast,refs]=P(s.slice(1));fm.add(k);as.set(k,ast);rf.set(k,refs);order.push(q)}
else if(s[0]=="'")cells.set(k,s.slice(1));
else cells.set(k,s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?Number(s):s)}
const eg=new Map(),cc=new Set();
for(const k of fm)eg.set(k,[...rf.get(k)].filter(x=>fm.has(x)));
for(const k of fm){const sn=new Set(),st=[...eg.get(k)];
while(st.length){const x=st.pop();if(x===k){cc.add(k);break}if(sn.has(x))continue;sn.add(x);st.push(...eg.get(x))}
cells.set(k,as.get(k))}
return{c:cells,f:fm,m:new Map(),x:cc,order}}
function V(h,k){if(h.x.has(k))return CIRC;if(!h.f.has(k))return h.c.get(k)??null;
if(!h.m.has(k)){let v;try{v=ev(h,h.c.get(k))}catch(x){v=x}h.m.set(k,v)}return h.m.get(k)}
function G(n){return n[0]==3?[1,1,n[2],n[1]]:[n[4]-n[2]+1,n[3]-n[1]+1,n[2],n[1]]}
function R(h,n){if(n[0]!=3&&n[0]!=4)return null;const[rows,cols,r0,c0]=G(n),o=[];
for(let r=0;r<rows;r++)for(let c=0;c<cols;c++)o.push(V(h,K(c0+c,r0+r)));return o}
function LK(list,v,ty){let last=-1;for(let i=0;i<list.length;i++){const c=list[i];if(c===null||e(c)||rk(c)!=rk(v))continue;const d=C(c,v);if(ty==0){if(d==0)return i}else if(ty==1){if(d>0)break;last=i}else{if(d<0)break;last=i}}return last}
function S(h,A,f,sk){for(const a of A){const cs=R(h,a);
if(cs){for(const v of cs){if(e(v)){if(sk)continue;throw v}f(v,1)}}
else{const v=ev(h,a);f(v,0)}}return null}
function ev(h,n){const g=n[0];
if(g<4)return g<3?n[1]:V(h,K(n[1],n[2]));if(g<6)return VAL;
if(g==9)return N(ev(h,n[1]))/100;
if(g==8)return -N(ev(h,n[1]))||0;
if(g==6)return call(h,n);
const op=n[1],l=ev(h,n[2]),r=ev(h,n[3]);
if(op=='&')return T(l)+T(r);
if(op.length>1||op=='='||op=='<'||op=='>'){const d=C(l,r);return op=='='?d==0:op=='<>'?d!=0:op=='<'?d<0:op=='>'?d>0:op=='<='?d<=0:d>=0}
const a=N(l),b=N(r);let v;
if(op=='+')v=a+b;else if(op=='-')v=a-b;else if(op=='*')v=a*b;else if(op=='/'){if(b==0)return DIV;v=a/b}
else{if(a==0)return b==0?NUM:b<0?DIV:0;v=M.pow(a,b);if(Number.isNaN(v))return NUM}
return Number.isFinite(v)?v:NUM}
function call(h,n){const nm=n[1],A=n[2];
if(!' SUM AVERAGE MIN MAX COUNT IF VLOOKUP INDEX MATCH CONCAT LEFT RIGHT LEN DATE YEAR MONTH DAY '.includes(' '+nm+' '))return NAM;
if(nm=='SUM'||nm=='AVERAGE'||nm=='MIN'||nm=='MAX'||nm=='COUNT'){if(!A.length)return VAL;const ns=[];let c=0;
S(h,A,(v,rf)=>{if(nm=='COUNT'){if(rf){if(typeof v=='number')c++}else if(v!==null&&(typeof v!='string'||NRE.test(v.trim())))c++}else if(rf){if(typeof v=='number')ns.push(v)}else ns.push(N(v))},nm=='COUNT');
if(nm=='COUNT')return c;
if(nm=='MIN'||nm=='MAX'){if(!ns.length)return 0;let z=ns[0];for(const x of ns)z=nm=='MIN'?M.min(z,x):M.max(z,x);return z}
let s=0;for(const x of ns)s+=x;if(!Number.isFinite(s))return NUM;return nm=='SUM'?s:ns.length?s/ns.length:DIV}
if(nm=='IF'){if(A.length<2||A.length>3)return VAL;const c=B(ev(h,A[0]));return c?ev(h,A[1]):A.length==3?ev(h,A[2]):false}
if(nm=='CONCAT'){if(!A.length)return VAL;let o='';S(h,A,v=>{o+=T(v)});return o}
if(nm=='VLOOKUP'||nm=='MATCH'){if(A.length<(nm=='MATCH'?2:3)||A.length>4)return VAL;const v=ev(h,A[0]);if(v===null)return NA;
const tb=A[1];if(tb[0]!=3&&tb[0]!=4)return VAL;const[rows,cols,r0,c0]=G(tb);
if(nm=='MATCH'){let ty=1;if(A.length==3)ty=M.sign(MT(N(ev(h,A[2]))));
if(rows>1&&cols>1)return NA;const p=LK(R(h,tb),v,ty);return p<0?NA:p+1}
const col=MT(N(ev(h,A[2])));let ap=true;
if(A.length==4)ap=B(ev(h,A[3]));
if(col<1)return VAL;if(col>cols)return REF;const p=LK(R(h,[4,c0,r0,c0,r0+rows-1]),v,ap?1:0);return p<0?NA:V(h,K(c0+col-1,r0+p))}
if(nm=='INDEX'){if(A.length<2||A.length>3)return VAL;const rg=A[0];if(rg[0]!=3&&rg[0]!=4)return VAL;
const[rows,cols,r0,c0]=G(rg);let row=MT(N(ev(h,A[1]))),col=1;
if(A.length==3)col=MT(N(ev(h,A[2])));else if(rows==1&&cols>1){col=row;row=1}
if(row<1||col<1)return VAL;if(row>rows||col>cols)return REF;return V(h,K(c0+col-1,r0+row-1))}
if(nm=='LEFT'||nm=='RIGHT'||nm=='LEN'){if(!A.length||A.length>2)return VAL;const t=T(ev(h,A[0]));
if(nm=='LEN')return t.length;let c=1;
if(A.length==2)c=MT(N(ev(h,A[1])));
if(c<0)return VAL;return nm=='LEFT'?t.slice(0,c):t.slice(M.max(0,t.length-c))}
if(nm=='DATE'){if(A.length!=3)return VAL;const q=[];
for(const a of A)q.push(MT(N(ev(h,a))));
if(q[0]<1900||q[0]>9999)return NUM;const s=(Date.UTC(q[0],q[1]-1,q[2])-D0)/864e5;
return s<61||s>2958465?NUM:s}
if(A.length!=1)return VAL;const s=M.floor(N(ev(h,A[0])));
if(s<61||s>2958465)return NUM;const p=new Date(D0+s*864e5);return nm=='YEAR'?p.getUTCFullYear():nm=='MONTH'?p.getUTCMonth()+1:p.getUTCDate()}
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
for(const id of readdirSync(I)){const tx=readFileSync(I+'/'+id+'/workbook.txt','utf8'),h=load(tx);let o='';
for(const rf of h.order){const w=V(h,K(rf.charCodeAt(0)-64,Number(rf.slice(1))));
o+=rf+'\t'+(w===null?'0':typeof w=='number'?String(w):typeof w=='string'?JSON.stringify(w):typeof w=='boolean'?(w?'TRUE':'FALSE'):w.e)+'\n'}
mkdirSync(O+'/'+id,{recursive:true});writeFileSync(O+'/'+id+'/values.txt',o)}
