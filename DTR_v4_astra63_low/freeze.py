from curate import *
import subprocess

POOL=ROOT/'pool'

def lines(rows):return ''.join(canonical(row)+'\n' for row in rows)

def build():
    require(not DATA.exists(),'host already initialized')
    version=subprocess.check_output([str(ENV/'runlean'),'--version'],text=True).strip()
    require('version 4.33.1' in version,'toolchain')
    data,old,formal,snapshots=catalog()
    pin(RAW/'sources.json',snapshots)
    matrix=[line.split() for line in (ROOT/'selection.txt').read_text().splitlines()]
    require([row[0] for row in matrix]==list(DOM) and all(len(row)==36 for row in matrix),'selection')
    notes=dict(line.split(' ',1) for line in (ROOT/'notes.txt').read_text().splitlines())
    oldshape={row['id']:shape(row) for row in old}
    require(len(oldshape)==440,'archive identifiers')
    indices=[int(match[1]) for row in old if (match:=re.search(r'json\[(\d+)\]',row.get('source_key','')))]
    indices.extend(row['index'] for row in map(json.loads,(OLD/'hard_probe_astra63/audit/provenance_private.jsonl').read_text().splitlines()) if 'index' in row)
    excluded={field:{sha(formal[index][field]) for index in indices} for field in ('solution','refined_statement','theorem_names')}
    hashes={row['decl_sha'] for row in old};types={row.get('type_hash') for row in old}
    entries=[];records=[];public=[];meta={};seen={};stats=collections.Counter()
    review=['# 阶段 0 私有选题复核',version,'按 selection.txt 各行前五题锁定探针，列优先交错。仅匿名化、去注释和空白规整，无数学改写。声明带 sorry 仅检验可陈述性；十个单 tactic 失败不是无解证据。',
            'FormalMATH：逐题对照 refined_statement、量词、数域、边界与目标；分类题注明只取必要方向的情形，不将其称为完整分类证明。未机械证明真值或自然语言等价。剔除例：F4894 无限集 ncard、F2369 自然数除法、F4759 量词范围、F1353 值域缺失、F5146 阶乘语法不兼容。',
            '排重：原名/别名、声明 SHA-256、旧库可用类型哈希、旧 FormalMATH 原文/解答/别名精确匹配，再以去空白及短变量归一两种 SequenceMatcher 最大值比较。近似 ≥0.88 阻断，≥0.70 复核。已排除 T46/T125/T175/T206/T24 等异名同题。相似度不能证明无数学等价改述。']
    require(sum(2**right*last-2**last*right in {2**exp for exp in range(101)} for right in range(101) for last in range(101))==22,'count')
    for pos,(domain,keyname) in enumerate((row[0],row[col]) for col in range(1,36) for row in matrix):
        ident=f'V4P{pos+1:02}' if pos<20 else f'V4M{pos-19:03}'
        row=data[keyname];record=read(TEMP/(keyname+'.json'))
        require(accepted(row,record),keyname)
        type_hash=record['header']['type_hash']
        require(row['decl_sha'] not in hashes and type_hash not in types,'duplicate '+keyname)
        types.add(type_hash);hashes.add(row['decl_sha'])
        previous=near(row,oldshape);internal=near(row,seen)
        require(max(previous[0],internal[0])<.88,'near duplicate '+keyname)
        seen[keyname]=shape(row)
        target=dict(id=ident,domain=domain,type_hash=type_hash,**{field:row[field] for field in ('opens','binders','goal','args','decl_sha')})
        public.append(target);stats[domain,row['source']]+=1
        entries.append(dict(id=ident,key=keyname,old_nearest=previous,internal_nearest=internal,**row))
        records.append(dict(id=ident,decl_sha=row['decl_sha'],**record))
        fragments=[]
        if keyname.startswith('F'):
            item=formal[row['index']]
            for field in excluded:
                value=sha(item[field]);require(value not in excluded[field],'repeated '+field);excluded[field].add(value)
            compact=''.join(item['solution'].lower().split())
            fragments=[sha(compact[offset:offset+64]) for offset in range(0,len(compact)-63,16)]
            review.extend([f"## {ident} · {keyname} · {row['subset']} · {row['size']} 字符",item['refined_statement'],'```lean\n'+row['opens']+'\n'+declaration(row)+'\n```',notes[keyname[1:]]])
        if pos<20:meta[ident]=dict(source=row['source'],names=[row['name'],row.get('alias','')],fragments=fragments,row_sha=sha(target))
    require(set(notes)=={keyname[1:] for keyname in seen if keyname.startswith('F')},'review mismatch')
    require({row['source'] for row in entries}=={row['source'] for row in meta.values()},'coverage')
    review.append('## 近似复核：共同模板但方程或目标不同（详见私有映射）')
    for entry in entries:
        for group in ('old_nearest','internal_nearest'):
            score,other=entry[group]
            if score>=.70:review.append(f"{entry['key']} / {other} ({group}) {score:.4f}")
    summary=dict(version=version,worker_sha=fhash(ENV/'WorkerExact.lean'),runlean_sha=fhash(ENV/'runlean'),targets=len(public),tactic_failures=sum(len(record['checks']) for record in records),old_count=len(old),duplicate_hits=0,distribution={domain:dict(collections.Counter(row['source'] for row in entries if row['key'] in matrix[index][1:])) for index,domain in enumerate(DOM)})
    output=io.StringIO();manifest=csv.DictWriter(output,fieldnames=['id','domain','decl_sha','type_hash'],extrasaction='ignore',lineterminator='\n')
    manifest.writeheader();manifest.writerows(public)
    probe=POOL/'probe_20.jsonl';main=POOL/'main_pool_120.jsonl';table=POOL/'manifest.csv'
    for path,text in [(probe,lines(public[:20])),(main,lines(public[20:])),(table,output.getvalue()),(AUDIT/'provenance_private.jsonl',lines(entries)),(AUDIT/'stage0_private.jsonl',lines(records)),(AUDIT/'curation_review_private.md','\n\n'.join(review)+'\n')]:
        if path.exists():require(path.read_text()==text,'frozen output drift '+path.name)
        else:write(path,text)
    pin(AUDIT/'probe_lock.json',dict(probe_sha=fhash(probe),meta=meta,meta_sha=sha(meta)))
    pin(AUDIT/'stage0.json',summary)
    write(POOL/'SHA256SUMS',''.join(f'{fhash(path)}  {path.name}\n' for path in (probe,main,table)))
    print(summary)

if __name__=='__main__':build()
