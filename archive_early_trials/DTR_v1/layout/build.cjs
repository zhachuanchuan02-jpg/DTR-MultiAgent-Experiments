// Offline report builder. Dependencies specified in package.json.
const fs=require('fs'), path=require('path'), katex=require('katex'), md=require('markdown-it')({html:true,typographer:false,linkify:false});
const root=path.resolve(__dirname,'..'), src=path.join(root,'src'), out=path.join(root,'output');
const load=p=>fs.readFileSync(p,'utf8'), file=x=>path.join(src,x), id=k=>'s'+k.replace('.','-');
const sources=JSON.parse(load(file('order.json'))).map(n=>load(file(n+'.md')).trim());
fs.mkdirSync(out,{recursive:true});
fs.writeFileSync(path.join(out,'report.md'),sources.join('\n\n')+'\n');
const dist=path.dirname(require.resolve('katex'));
const fonts=load(path.join(dist,'katex.min.css')).replace(/src:url\(fonts\/([^)]*?\.woff2)\)[^;}]+/g,(_,name)=>'src:url(data:font/woff2;base64,'+fs.readFileSync(path.join(dist,'fonts',name)).toString('base64')+') format("woff2")');
if(fonts.includes('url(fonts/'))throw Error('unembedded fonts');
const style=fonts+'\n'+load(path.join(__dirname,'style.css'));
const partNames={1:'系统性文献综述',2:'创新性查重与选题裁决',3:'研究提案',4:'实验协议',5:'研究可行性与决策建议',A:'预注册草案',X:'研究概览'};
const plus={1:'LITERATURE REVIEW',2:'PRIOR ART',3:'PROPOSAL  1.0',4:'PROTOCOL  1.0',5:'FEASIBILITY',A:'PREREGISTRATION',X:'RESEARCH BRIEF'};
const plain=txt=>txt.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
function renderMd(s){
 const block=[];
 s=s.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+)\$/g,(_,a,b)=>{
  const display=a!==undefined, expr=(display?a:b).trim();
  const m=katex.renderToString(expr,{displayMode:display,throwOnError:true,strict:false,trust:false,output:'htmlAndMathml'});
  block.push(display?'<div class="mathblock">'+m+'</div>':m);
  return display?'\n\n<div>FORMULA'+(block.length-1)+'END</div>\n\n':'FORMULA'+(block.length-1)+'END'
 });
 return md.render(s).replace(/<div>FORMULA(\d+)END<\/div>|FORMULA(\d+)END/g,(_,i,j)=>block[Number(i??j)]);
}
const pad=j=>String(j).padStart(2,'0');
const sections=[];
for(const content of sources.slice(1)){
 for(const unit of content.split(/^## /gm).slice(1)){
  const nl=unit.indexOf('\n'), [code,...t]=unit.slice(0,nl).trim().split('　');
  const title=t.join('　');if(!title||sections.find(x=>x.code===code))throw Error(code);
  sections.push({code,title,body:unit.slice(nl).trim(),part:code[0],index:sections.length+4});
 }
}
const pageNumbers=Object.fromEntries(sections.map(x=>[x.code,x.index]));
function frame(part,page,content,anchor,extra=''){
 return '<section class="page '+extra+'" id="'+anchor+'"><header class="runhead"><a class="part" href="#contents"><span class="bar"></span>'+partNames[part]+'</a><span class="right">'+plus[part]+'</span></header><div class="region">'+content+'</div><footer class="foot"><a href="#contents">智能体团队与推理　 /　2026.12.14</a><span class="num">'+pad(page)+'　/　'+pad(sections.length+3)+'</span></footer></section>';
}
function art(){
 let svg='<svg viewBox="0 0 650 225" role="img" aria-label="四个席位的五种更替人数。深色为保留，白色环为清空私有记录。">';
 svg+='<path d="M1 1H649 M1 224H649" stroke="#bccdca" fill="none"/>';
 for(let k=0;k<=4;k++){
  let cx=65+130*k;
  for(let j=0;j<4;j++){
   let x=cx-21+(j%2)*42,y=48+Math.floor(j/2)*42,on=j>=4-k;
   svg+='<circle cx="'+x+'" cy="'+y+'" r="14.3" fill="'+(on?'#f6f9f7':'#174656')+'" stroke="'+(on?'#008478':'#174656')+'" stroke-width="'+(on?2.2:1)+'"/>';
   if(on)svg+='<circle cx="'+x+'" cy="'+y+'" r="3.25" fill="#008478"/>';
  }
  svg+='<text x="'+cx+'" y="146" font-size="20" text-anchor="middle" font-weight="600" fill="#193549">'+25*k+'%</text>';
  if(k<4)svg+='<path d="M'+(cx+65)+' 32v114" stroke="#dce5e4"/>';
 }
 return svg+'<circle cx="18" cy="190" r="6" fill="#174656"/><text x="33" y="195" fill="#3b5c64" font-size="14">保留私有记录</text><circle cx="161" cy="190" r="6" fill="white" stroke="#008478" stroke-width="1.8"/><circle cx="161" cy="190" r="1.4" fill="#008478"/><text x="176" y="195" font-size="14" fill="#3b5c64">清空私有记录</text><text x="645" y="195" text-anchor="end" font-size="14" fill="#3b5c64">4 个席位　·　16 个子集　·　5 个剂量</text></svg>'
}
function cover(){
 return '<section id="cover" class="page cover"><div class="coverTop"><span>多智能体系统　 /　研究报告</span><span class="ed">DTR　·　V1.0</span></div><div class="series">DYNAMIC TEAM RECONFIGURATION</div><h1>多智能体推理中的<br>私有记忆重置</h1><div class="strap">如何区分搜索多样化与通信效应</div><div class="en">How Many LLM Agents Should Reset Their Private Memory?<br>Separating Search Diversification from Communication Effects</div><div class="coverArt">'+art()+'</div><div class="coverbase"><div class="answer">REVISE</div><div class="headline">先验证部分重置是否改变其他成员的表现，<br>再判断团队需要重置多少份记录。</div></div><div class="coverlow"><span>文献综述　/　创新性查重　/　研究提案　/　实验协议　/　可行性</span><span>2026 年 12 月 14 日</span></div></section>'
}
function contents(){
 const items=[
 ['1.1','01','文献综述与先例核对','冻结交换、部分替换、组织学习与随机移民'],
 ['1.12','↳','AMS 原始记录复查','候选覆盖、选择顺位、由于复审而改变的结果'],
 ['1.17','↳','数学修复与相邻研究','六篇指定论文、搜索等价、补检的 Relic'],
 ['2.1','02','创新性查重','对照矩阵、八个问题、可以撤回的主张'],
 ['3.1','03','Research Proposal v1.0','条件概率、混合反例、双供给模型与六个命题'],
 ['4.1','04','Experimental Protocol v1.0','状态、冻结、前缀、控制、预算、指标和题库'],
 ['4.15','↳','推断与功效','双端交并检验、形状、配对推断和不一致率'],
 ['5.1','05','可行性与预审','三阶段成本、审稿风险、决策标准'],
 ['A.1','A','可单独阅读的预注册草案','正式提交前应锁定的内容']
 ];
 const body='<h2>阅读目录</h2><p class="note">点击条目跳转，页眉返回。23 题核查见第 '+pageNumbers['1.14']+' 页，无通信倒 U 反例见第 '+pageNumbers['3.4']+' 页。</p><div class="toclist">'+items.map(([q,i,t,d])=>'<a href="#'+id(q)+'"><span class="index">'+i+'</span><span class="t">'+t+'<span class="d">'+d+'</span></span><span class="num">'+pad(pageNumbers[q])+'</span></a>').join('')+'</div><div class="tocbox"><b>证据怎么读</b><div>“复算”指由公开记录再统计。“已证”仅在列明的数学假设内成立。协议中的调用次数、样本量和费率是规划值，本报告没有新增模型推理结果。</div></div>';
 return frame('X',3,body,'contents','toc');
}
const splitControl='<div class="tweak noprint"><label for="fraction">第一类题占比</label><input type="range" id="fraction" min="0" max="100" step="1" value="50"><output id="fractionValue" for="fraction">50%</output><button type="button" data-default="fraction">复位</button></div>';
const supplyControl='<div class="tweak noprint"><label for="share">公开知识可用率</label><input type="range" id="share" min="0" max="100" step="1" value="0"><output id="shareValue" for="share">0%</output><button type="button" data-default="share">复位</button></div>';
function chart(code){
 if(code==='3.4')return '<figure class="chart"><figcaption class="chartcap"><b>理论反例</b>　两类题各自单调，混合后的峰位取决于两类题的比例。</figcaption><div id="curve"></div>'+splitControl+'</figure>';
 if(code==='3.5')return '<figure class="chart"><figcaption class="chartcap"><b>理论预测</b>　固定 u = v = 1/2、η = 0，改变公共知识可用率。</figcaption><div id="supplyCurve"></div>'+supplyControl+'</figure>';
 return ''
}
function page(s){
 let body=renderMd(s.body);
 if(s.code==='1.14')body=body.replace(/<tr>([\s\S]*?)<\/tr>/g,(l,row)=>row.includes('缺口')||row.includes('未完')?'<tr class="flag">'+row+'</tr>':l);
 return frame(s.part,s.index,'<article class="article" data-code="'+s.code+'"><h2><span class="secno">'+s.code+'</span><span>'+s.title+'</span></h2>'+body+chart(s.code)+'</article>',id(s.code))
}
function nav(){
 return '<nav class="top noprint">'+[['#contents','目录'],['#s1-3','核心先例'],['#s1-12','AMS'],['#s2-1','查重'],['#s3-4','反例'],['#s4-1','协议'],['#s4-18','功效'],['#s5-3','费用'],['#sA-1','预注册']].map(([h,t])=>'<a href="'+h+'">'+t+'</a>').join('')+'<button class="web-extra" type="button" onclick="window.print()">打印</button></nav>'
}
const summary=frame('X',2,'<article class="article" data-code="X"><h2>研究判断与阅读要点</h2>'+renderMd(sources[0].replace(/^#.*\n/,''))+'</article>','summary');
const content=nav()+cover()+summary+contents()+sections.map(page).join('');
const all='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>多智能体推理中的私有记忆重置 · 研究报告 v1.0</title><style>'+style+'</style></head><body>'+content+'<script>'+load(path.join(__dirname,'reader.js'))+'</script></body></html>';
fs.writeFileSync(path.join(out,'report.html'),all);
console.log('assembled pages',sections.length+3,'bytes',Buffer.byteLength(all),'formulas',(content.match(/class="katex"/g)||[]).length);
