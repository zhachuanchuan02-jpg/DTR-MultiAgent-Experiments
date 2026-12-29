"""Private interim graphic verification only. No final rendering to disk, no unblinding."""
from recovery_legacy import *
import charts as ch
import warnings,io
from matplotlib.text import Text
from matplotlib.transforms import Bbox
from PIL import Image
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'checkpoint only')
    d=read(ANA/'DualStatistics.json');require(d['status']=='INTERIM' and d['repeats']==13 and d['primary']==150,'old cohort')
    records=[]
    def inspect(f,name):
        f.text(.944,.947,'内部核验    /    主块 150 题    /    重复完成 13 题，共 18 题    /    待补齐',ha='right',color=ch.off,fontsize=9.6,weight=600)
        with warnings.catch_warnings(record=True) as warning:
            warnings.simplefilter('always')
            f.canvas.draw();renderer=f.canvas.get_renderer();areas=[];clipped=[];overlap=[]
            for j,t in enumerate(f.findobj(Text)):
                if not t.get_visible() or not t.get_text().strip():continue
                rect=t.get_window_extent(renderer=renderer)
                if rect.width<2 or rect.height<2:continue
                if min(rect.x0,rect.y0)<0 or rect.x1>f.bbox.width or rect.y1>f.bbox.height:clipped.append(j)
                for k,prior in areas:
                    clip=Bbox.intersection(prior,rect)
                    if clip is not None and clip.width>2 and clip.height>2:overlap.append((k,j))
                areas.append((j,rect))
            buf=io.BytesIO()
            f.savefig(buf,format='png',metadata={'Creator':'DTR v3 • offline audit'});ch.plt.close(f)
            glyphs=sum('Glyph' in str(t.message) and 'missing' in str(t.message) for t in warning)
        pdf=FIG/('interim_'+name+'.pdf');png=FIG/('interim_'+name+'.png')
        require(fhash(pdf)==H[f'checkpoint_22214/figures/{name}.pdf'] and pdf.read_bytes().startswith(b'%PDF'),'archived PDF')
        require(fhash(png)==H[f'checkpoint_22214/figures/{name}.png']==hashlib.sha256(buf.getvalue()).hexdigest(),'PNG rendering changed')
        with Image.open(png) as img:width,height=img.size;img.verify()
        require(width>=2500 and height>=1600 and not clipped and not overlap and not glyphs,'figure geometry')
        records.append(dict(name=name,width=width,height=height,outside=clipped,text_overlaps=overlap,missing_glyphs=glyphs,labels=len(areas),png=fhash(png),pdf=fhash(pdf)))
    ch.finish=inspect;t=d['main']
    ch.dose(t);ch.efficiency(t);ch.mechanisms(t,d['knowledge']);ch.stability(t)
    historical=dict(status='INTERIM',primary=150,repeat_complete=13,repeats_pending=5,source=fhash(ANA/'DualStatistics.json'),plots=records)
    write('analysis/PlotQA.json',canonical(historical)+'\n')
    put(OUT/'InterimFiguresChecked.json',dict(gate=False,coverage='prior interim only',primary=150,repeat=13,pinned_pdfs=4,
            reproduced_pngs=4,labels=sum(x['labels'] for x in records),misaligned=0,new_publication=False))
    print('Prior labeled interim figures only: matched',len(records))
if __name__=='__main__':run()
