// Run with node tools/check-bin-rounds.cjs. No renderer or dependencies needed.
// Load only the data, geometry and round decoder from the actual game.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const read = name => fs.readFileSync(path.resolve(__dirname,'..',name),'utf8');
const host = read('index.html'), bin = read('bin.js');
function section(source, from, to) {
  const a=source.indexOf(from), b=source.indexOf(to,a);
  assert(a>=0 && b>a, 'Missing game section '+from);
  return source.slice(a,b);
}
const {round, count, cuts, key} = vm.runInNewContext([
  host.match(/const DIRS4 = .*?;/)[0],
  section(host,'function normCells(', 'function partition('),
  section(host,'function splitBySeam(', 'function solverUnit('),
  section(bin,'const BIN_ROUNDS_RAW', 'function rescueAnswer('),
  '({round:rescuePuzzle,count:binRoundLines().length,cuts:cutOptions,key:cellKey})'
].join('\n'),{PALETTE:Array(12)});

function verifyPlan(p) {
  const full = new Set([...p.defects,...p.outside]);
  assert.equal(full.size, p.defects.length+p.outside.length);
  let used=0, split=0;
  for (const b of p.bodies) {
    const plan=b.plan;
    let cells=b.cells, pos=plan.pos;
    if (b.isPart) {
      const s=b.src, option=cuts(s.cells,s.w,s.h).find(o=>o.axis===s.axis && o.k===s.k);
      assert.equal(key(option.parts[s.idx].cells),key(cells),'wrong source fragment');
      assert(!b.canCut);
    }
    if (plan.type==='decoy') continue;
    if (plan.type==='parts') pos=plan.keep[0];
    if (plan.type==='cut') {
      assert(b.canCut);
      split++;
      const o=cuts(cells,b.w,b.h).find(x=>x.k===plan.seam.k && x.axis===plan.seam.axis);
      const [idx]=Object.keys(plan.keep);
      pos=plan.keep[idx]; cells=o.parts[idx].cells;
    }
    used++;
    for (const [u,v] of cells) {
      const x=pos.x+u,y=pos.y+v,j=y*p.n+x;
      assert(x>=0 && x<p.n && y>=0 && y<p.n && !full.has(j),'invalid hint placement');
      full.add(j);
    }
  }
  assert.equal(used,p.K); assert(split<=p.cuts); assert.equal(full.size,p.n*p.n);
}

// Count completed boards, never placement order. Each chosen seam has to
// contribute at least one fragment. Two fragments still score one body.
// Stop at the second solution. A higher score also counts as a solution.
function solutions(p) {
  const size=p.n*p.n, dead=new Set([...p.defects,...p.outside]);
  const open=Array.from({length:size},(_,j)=>j).filter(j=>!dead.has(j));
  const area=shape=>shape.cells.length;
  const choices=p.bodies.map(b=>{
    const sets=[[b]];
    if (b.canCut) for(const cut of cuts(b.cells,b.w,b.h)) sets.push(cut.parts);
    return sets.map(group=>group.map(shape=>{
      const moves=[];
      for(let y=0;y<=p.n-shape.h;y++) for(let x=0;x<=p.n-shape.w;x++) {
        const cells=shape.cells.map(([a,b])=>(y+b)*p.n+x+a);
        if(cells.some(j=>dead.has(j))) continue;
        let low=0,high=0;
        for(const j of cells) {if(j<32) low|=1<<j; else high|=1<<(j-32);}
        moves.push({cells,low,high});
      }
      return {moves,area:area(shape)};
    }));
  });
  let found=0;
  const selection=Array(choices.length).fill(0);
  function test() {
    const at=Array.from({length:size},()=>[]);
    let needCut=0,slot=0;
    const sizes=[];
    for(let i=0;i<choices.length;i++) {
      const id=1<<i;
      if(selection[i]) needCut|=id;
      let min=Infinity;
      for(const piece of choices[i][selection[i]]) {
        if (!piece.moves.length) continue;
        min=Math.min(min,piece.area);
        const bit=1<<slot++;
        for(const move of piece.moves) {
          const row={id,bit,low:move.low,high:move.high,area:piece.area};
          for(const j of move.cells) at[j].push(row);
        }
      }
      if(isFinite(min)) sizes.push({min,id});
      else if(selection[i]) return;
    }
    assert(slot<=31 && choices.length<=31 && size<=64);
    sizes.sort((a,b)=>a.min-b.min);
    function visit(left,slots,owners,total,lo,hi) {
      if (!left) {
        if(total>=p.K && (owners&needCut)===needCut) found++;
        return;
      }
      let room=left, want=p.K-total;
      for (const s of sizes) {
        if(want<=0) break;
        if(!(owners&s.id)) {room-=s.min;want--;}
      }
      if(room<0 || want>0)return;
      let list, fewest=Infinity;
      for(const j of open) {
        if ((j<32 ? lo : hi)&(1<<(j&31))) continue;
        let count=0;
        for(const m of at[j]) if(!(m.bit&slots || m.low&lo || m.high&hi) && ++count>=fewest) break;
        if(!count) return;
        if(count<fewest) {fewest=count;list=at[j];}
        if(count===1) break;
      }
      for(const m of list) {
        if(m.bit&slots || m.low&lo || m.high&hi) continue;
        visit(left-m.area,slots|m.bit,owners|m.id,total+((owners&m.id)?0:1),lo|m.low,hi|m.high);
        if(found>1)return;
      }
    }
    visit(open.length,0,0,0,0,0);
  }
  function choose(start,left) {
    test();
    if (!left || found>1) return;
    for(let i=start;i<choices.length;i++) {
      for(let j=1;j<choices[i].length;j++) {
        selection[i]=j; choose(i+1,left-1);
        if(found>1) return;
      }
      selection[i]=0;
    }
  }
  choose(0,p.cuts);
  return found;
}
const failures=[], totals={};
const end=count+7*(count-4);
for(let t=1;t<=end;t++) {
  try {
    const p=round(t);
    assert.equal(p.T,t);
    verifyPlan(p);
    if(t<=count || process.argv.includes('--all')) assert.equal(solutions(p),1,'expected exactly one solution');
    if(t<=count) totals[p.cuts]=(totals[p.cuts]||0)+1;
  } catch(e) {failures.push([t,e.message]);}
}
if(failures.length) { console.error(failures);process.exitCode=1; }
else console.log('Unique layouts:',process.argv.includes('--all')?end:count,'Valid hints:',end,'Base rounds by cut count:',totals);
