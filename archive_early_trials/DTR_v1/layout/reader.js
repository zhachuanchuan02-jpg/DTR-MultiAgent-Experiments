// Plain JavaScript. All values in these curves are analytical model values, not measurements.
function chartSvg(series,names,colors,min,max,marks,mode){
 const u=i=>50+i*101,w=v=>139-120*(v-min)/(max-min);
 let o='<svg viewBox="0 0 650 174" role="img" aria-label="理论模型的成功概率，横轴为重置席数，纵轴为概率">';
 for(const x of marks)o+='<line x1="45" x2="460" y1="'+w(x)+'" y2="'+w(x)+'" stroke="#d8e2e1"/><text x="35" text-anchor="end" y="'+(w(x)+4)+'" fill="#496679" font-size="12">'+(100*x).toFixed(0)+'%</text>';
 for(let i=0;i<5;i++)o+='<text x="'+u(i)+'" y="159" font-size="12.3" fill="#476272" text-anchor="middle">'+i+' 席</text>';
 for(let t=0;t<series.length;t++){
  let a=series[t],l=t===series.length-1;
  o+='<polyline points="'+a.map((v,i)=>u(i)+','+w(v)).join(' ')+'" fill="none" stroke="'+colors[t]+'" stroke-width="'+(l?3.3:1.8)+'" '+(l?'':'stroke-dasharray="5 3"')+'/>';
  for(let i=0;i<5;i++)o+='<circle cx="'+u(i)+'" cy="'+w(a[i])+'" r="'+(l?4.3:3.25)+'" fill="'+(l?colors[t]:'white')+'" stroke="'+colors[t]+'" stroke-width="1.5"/>';
  let y=33+t*28;
  o+='<path d="M493 '+y+'h23" stroke="'+colors[t]+'" stroke-width="'+(l?3.4:1.8)+'" '+(l?'':'stroke-dasharray="5 3"')+'/><text x="524" y="'+(y+4)+'" font-size="13" fill="#214052">'+names[t]+'</text>';
 }
 const D=series.at(-1),best=Math.max(...D);
 o+='<text x="493" y="128" font-size="12.5" fill="#466172">所选曲线峰值</text><text x="493" y="151" font-weight="650" font-size="19" fill="#00665e">'+(best*100).toFixed(2)+'%</text></svg>';return o;
}
function redraw(){
 const f=document.getElementById('fraction'),s=document.getElementById('share');if(!f||!s)return;
 const t=Number(f.value)/100,l=Number(s.value)/100,a=[0,1,2,3,4].map(k=>1-Math.pow(.2,4-k)*Math.pow(.8,k)),b=[...a].reverse(),mix=a.map((x,i)=>x*t+b[i]*(1-t));
 const g=u=>[0,1,2,3,4].map(k=>(1-(1-u)*Math.pow(.5,4-k))*(1-Math.pow(.5,k)));
 document.getElementById('fractionValue').textContent=f.value+'%';
 document.getElementById('shareValue').textContent=s.value+'%';
 document.getElementById('curve').innerHTML=chartSvg([a,b,mix],['第一类','第二类','混合  '+f.value+'% / '+(100-f.value)+'%'],['#51749a','#bc613f','#00695e'],.56,1,[.6,.7,.8,.9,1]);
 document.getElementById('supplyCurve').innerHTML=chartSvg([g(1),g(.75),g(l)],['完全公开','可用率 75%','可用率 '+s.value+'%'],['#51749a','#bc613f','#00695e'],0,1,[0,.25,.5,.75,1]);
}
for(const s of document.querySelectorAll('input[type=range]'))s.addEventListener('input',redraw);
for(const b of document.querySelectorAll('[data-default]'))b.addEventListener('click',e=>{const x=document.getElementById(b.dataset.default);x.value=x.defaultValue;redraw()});
redraw();
function fit(){
 let metrics=[];
 for(const el of document.querySelectorAll('.article')){
  let page=el.closest('section'),r=el.parentElement, max=r.clientHeight-4;
  const set=(f,g=1,h=1.68)=>{page.style.setProperty('--fs',f+'px');page.style.setProperty('--g',g);page.style.setProperty('--lh',h)};
  const fitOne=(g,h)=>{let lo=11.9,hi=17.3;for(let n=0;n<9;n++){let m=(lo+hi)/2;set(m,g,h);if(el.offsetHeight>max)hi=m;else lo=m} set(lo,g,h);return lo};
  let size=fitOne(1,1.68);
  if(size<15.35)size=fitOne(.91,1.6);
  if(size<14.1)size=fitOne(.80,1.52);
  if(size<13.25)size=fitOne(.74,1.48);
  if(el.offsetHeight<max*.84){set(size,1.16,1.78);if(el.offsetHeight>max)set(size,1.04,1.68)}
  for(const m of el.querySelectorAll('.mathblock')){
   const k=m.querySelector('.katex-display');
   if(k&&k.scrollWidth>m.clientWidth-13){m.style.fontSize=Math.min(1,(m.clientWidth-17)/k.scrollWidth)+'em'}
  }
  const rect=r.getBoundingClientRect(),leaks=[...el.querySelectorAll('p,table,pre,svg,span.katex,li,td,th,a')].filter(x=>x.getBoundingClientRect().right>rect.right+1.75||x.getBoundingClientRect().left<rect.left-1.75).map(x=>x.textContent.trim().slice(0,42));
  metrics.push({id:el.dataset.code,size:+size.toFixed(2),height:el.offsetHeight,available:max,left:max-el.offsetHeight,over:el.scrollWidth-el.clientWidth,leaks:leaks.slice(0,4)});
 }
 return metrics
}
window.fitPages=fit;
window.addEventListener('beforeprint',()=>{for(let x of document.querySelectorAll('input'))x.value=x.defaultValue;redraw();fit()});
