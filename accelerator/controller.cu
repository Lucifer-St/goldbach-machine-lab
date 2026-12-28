// Pure boundary-controller model: entry1 returns only on an exact goal,
// test0 returns 0R(entry). Rerunning arithmetic is outside this family.
// 12 open instructions @ 5 bits each when rows=7.
typedef unsigned long long Key;
typedef unsigned int Word;
struct Item { Key m; Word slot,width; };
struct Test { Word w,h,s,end,cap; };
__device__ __forceinline__ int probe(Key m,Test a) {
 Word w=a.w,h=a.h,q=a.s,limit=a.cap;
 Word anchor=w,stamp=8*h+q,mark=1;
 for(Word i=0;;++i) {
  if(h>=32)return -2;
  Word r=(w>>h)&1;
  if(!q&&r)return (w==(a.end<<h)&&((w>>h)==a.end))?-1:-2;
  if(i==limit)return -2;
  Word j=q>=2?2*q-2+r:q;
  Word x=(q==1&&!r)?2:((m>>(5*j))&31);
  if(x==31)return j;
  if(!r&&q==(x>>2)&&((x&2)?!(w>>h):!(w&((1U<<h)-1))))return -2;
  w^=((r^x)&1)<<h;h+=((x&2)-1);q=x>>2;
  if(stamp==8*h+q&&w==anchor)return -2;
  if(i+1==mark){stamp=8*h+q;anchor=w;mark*=2;}
 }
}
__device__ __forceinline__ int check(Key m,const Test*tests,int n){
 int slot=-1;
 for(int j=0;j<n;j++){
  int r=probe(m,tests[j]);
  if(r==-2)return -2;
  if(r>=0&&slot<0)slot=r;
 }
 return slot;
}
extern "C" __global__ void verify(const Key *m,int *out,const Test *tests,int n,int cnt){
 int ix=blockIdx.x*blockDim.x+threadIdx.x;
 if(ix<cnt)for(int j=0;j<n;j++)out[ix*n+j]=probe(m[ix],tests[j]);
}
extern "C" __global__ void expand(const Item *src,Item *dest,Key *wins,
  const Test *tests,int n,int cnt,Word rows,Word masks,Word *tot,Word taken,Word maxwin){
 int ix=blockIdx.x*blockDim.x+threadIdx.x;
 int parent=ix>>5;
 if(parent>=cnt)return;
 Item a=src[parent];Word x=ix&31;
 bool valid=x<4*min(rows,a.width+1)&&((masks>>x)&1);
 Key m=a.m^((Key)(x^31)<<(5*a.slot));
 int slot=valid?check(m,tests,n):-2;
 if(slot==-1){Word j=atomicAdd(tot+1,1);if(j<maxwin)wins[j]=m;}
 Word bits=__ballot_sync(0xffffffffu,slot>=0),base=0;
 Word active=__ballot_sync(0xffffffffu,valid);
 if(x==0){
  if(bits)base=atomicAdd(tot,__popc(bits));
  atomicAdd(tot+2,__popc(active));
 }
 base=__shfl_sync(0xffffffffu,base,0);
 if(slot>=0){
  Item t={m,(Word)slot,max(a.width,1+(x>>2))};
  dest[taken+base+__popc(bits&((1u<<x)-1))]=t;
 }
}
