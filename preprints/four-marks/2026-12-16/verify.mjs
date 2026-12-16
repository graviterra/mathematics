// Independent finite replay. Use node verify.mjs (no packages).
// All computations use integers smaller than the exact-number limit.
// Paths go up the left rail, then back down the right.
import assert from "node:assert/strict";

const diff = ([x,y],[u,v]) => [x-u,y-v];
const cross = ([x,y],[u,v]) => x*v-y*u;
function projectedPairs(pts) {
  const N=pts.length, pairs=[];
  for(let i=0;i<N;i++) for(let j=i+1;j<N;j++) {
    const a=pts[i], b=pts[(i+1)%N], c=pts[j], d=pts[(j+1)%N];
    const u=diff(b,a), v=diff(d,c), w=diff(c,a);
    const det=cross(u,v);
    const adjacent=j===i+1 || (i===0 && j===N-1);
    if(det===0) {
      if(cross(u,w)!==0) continue;
      // Collinear segments occur on the vertical right rail. Verify
      // that at most a shared endpoint overlaps on a nonconstant axis.
      const k=u[0]===0?1:0;
      const hi=Math.min(Math.max(a[k],b[k]),Math.max(c[k],d[k]));
      const lo=Math.max(Math.min(a[k],b[k]),Math.min(c[k],d[k]));
      assert(adjacent ? hi===lo : hi<lo);
      continue;
    }
    if(adjacent) continue;
    const r=cross(w,v)*Math.sign(det), s=cross(w,u)*Math.sign(det), den=Math.abs(det);
    if(0<=r && r<=den && 0<=s && s<=den) pairs.push([i,j,r,s,den]);
  }
  return pairs;
}
function census(n) {
  const m=2*n+1,N=2*m,pts=[[2,0]];
  for(let j=1;j<=n;j++) pts.push([-1,-j],[1,j]);
  pts.push([2,m]);
  for(let i=m-1;i>0;i--) pts.push([3,i]);
  const pairs=projectedPairs(pts);
  const heights=[0], signs=[], codes=new Set();
  let closed=0, minimum=N, turns=0;
  function visit(i,z) {
    if(Math.abs(z)>N-i) return;
    if(i<N) {
      for(const s of [1,-1]) {
        signs[i]=s;
        heights[i+1]=z+s;
        visit(i+1,z+s);
      }
      return;
    }
    closed++;
    const clear=!pairs.some(([a,b,r,s,den])=>
      den*(heights[a]-heights[b])+r*signs[a]-s*signs[b]===0);
    const c=signs[2];
    assert.equal(clear,signs.slice(2,m-2).every(s=>s===c));
    if(!clear) return;
    minimum=Math.min(minimum,new Set(heights).size);
    const slots=signs.slice(m-2).concat(signs.slice(0,2));
    const marks=slots.flatMap((s,k)=>s===c?[k+1]:[]);
    assert.equal(marks.length,4);
    const code=[c,...marks].join("/");
    assert(!codes.has(code));
    codes.add(code);
    const decoded=slots.map((_,k)=>marks.includes(k+1)?c:-c);
    assert.deepEqual(decoded.slice(-2).concat(Array(m-4).fill(c),decoded.slice(0,-2)),signs);
    for(let j=0;j<N;j++) {
      const k=(j+1)%N;
      if(signs[j]===signs[k]) continue;
      const alt=heights.slice();
      alt[k]-=2*signs[j];
      if(k===0) alt[N]=alt[0];
      const step=a=>alt[a+1]-alt[a];
      const legal=!pairs.some(([a,b,r,s,den])=>
        den*(alt[a]-alt[b])+r*step(a)-s*step(b)===0);
      const pos=(j+N-(m-2))%N;
      assert.equal(legal,pos<slots.length-1);
      if(legal) turns++;
    }
  }
  visit(0,0);
  const M=m+4;
  assert.equal(codes.size,2*M*(M-1)*(M-2)*(M-3)/24);
  assert.equal(minimum,2*n-2);
  assert.equal(turns/2,2*(M-1)*(M-2)*(M-3)*(M-4)/6);
  console.log({edges:N,closed,simple:codes.size,minimum,undirectedMoves:turns/2});
}
for(const n of [3,4,5]) census(n);

