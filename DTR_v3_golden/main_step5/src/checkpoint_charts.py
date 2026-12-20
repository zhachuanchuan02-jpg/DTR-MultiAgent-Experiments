"""Internal, watermarked plots. No upload or live ranking in progress reports."""
from checkpoint_audit import *
import charts as ch
import warnings
from matplotlib.text import Text
from matplotlib.transforms import Bbox
from PIL import Image
def run():
    check()
    d=read(OUT/'DualStatistics.json')
    require(d['status']=='INTERIM' and d['primary']==150 and d['repeats']==13 and d['differences']==0,'scope changed')
    ch.FIG=BASE/'figures'
    records=[];draw=ch.finish
    def audit(f,name):
        f.text(.944,.947,'内部核验    /    主块 150 题    /    重复完成 13 题，共 18 题    /    待补齐',ha='right',color=ch.off,fontsize=9.6,weight=600)
        with warnings.catch_warnings(record=True) as issues:
            warnings.simplefilter('always')
            f.canvas.draw();canvas=f.canvas.get_renderer();boxes=[];outside=[];overlap=[]
            for i,t in enumerate(f.findobj(Text)):
                if not t.get_visible() or not t.get_text().strip():continue
                q=t.get_window_extent(renderer=canvas)
                if q.width<2 or q.height<2:continue
                if min(q.x0,q.y0)<0 or q.x1>f.bbox.width or q.y1>f.bbox.height:outside.append(i)
                for key,w in boxes:
                    z=Bbox.intersection(w,q)
                    if z is not None and z.width>2 and z.height>2:overlap.append((key,i,round(z.width*z.height,1)))
                boxes.append((i,q))
            draw(f,name)
            missing=sum('Glyph' in str(z.message) and 'missing' in str(z.message) for z in issues)
            png=ch.FIG/(name+'.png');pdf=ch.FIG/(name+'.pdf')
            with Image.open(png) as img:width,height=img.size;img.verify()
            require(width>=2500 and height>=1600 and pdf.read_bytes().startswith(b'%PDF'),'figure format')
            item=dict(name=name,width=width,height=height,outside=outside,text_overlaps=overlap,missing_glyphs=missing,labels=len(boxes),png=fhash(png),pdf=fhash(pdf))
            print(name,len(boxes),'labels',missing,'missing glyphs',len(outside),'clipped',overlap[:10],'intersections')
            records.append(item)
    ch.finish=audit;t=d['main']
    ch.dose(t);ch.efficiency(t);ch.mechanisms(t,d['knowledge']);ch.stability(t)
    put(OUT/'PlotQA.json',dict(status='INTERIM',primary=150,repeat_complete=13,repeats_pending=5,source=fhash(OUT/'DualStatistics.json'),plots=records))
    require(all(not x['outside'] and not x['text_overlaps'] and not x['missing_glyphs'] for x in records),'review geometry')
if __name__=='__main__':run()
