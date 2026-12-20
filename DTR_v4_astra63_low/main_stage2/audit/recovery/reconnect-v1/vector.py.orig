"""Local CoreGraphics/CoreText vector PDF + raster PNG + editable UTF-8 SVG."""
from common import *
import ctypes as C
import html,struct,zlib

Ptr=C.c_void_p
Num=C.c_double
Int=C.c_long
class Rect(C.Structure):
    _fields_=[('x',Num),('y',Num),('width',Num),('height',Num)]

def framework(name):
    return C.CDLL('/System/Library/Frameworks/'+name+'.framework/'+name)

def bind(lib,name,ret,*types):
    x=getattr(lib,name)
    x.argtypes=list(types);x.restype=ret
    return x

def color(s):
    return tuple(int(s[i:i+2],16)/255 for i in (1,3,5))

class Quartz:
    def __init__(self):
        cg=framework('CoreGraphics');ct=framework('CoreText');cf=framework('CoreFoundation')
        self.release=bind(cf,'CFRelease',None,Ptr)
        self.string=bind(cf,'CFStringCreateWithCString',Ptr,Ptr,C.c_char_p,C.c_uint32)
        self.font=bind(ct,'CTFontCreateWithName',Ptr,Ptr,Num,Ptr)
        self.dict=bind(cf,'CFDictionaryCreate',Ptr,Ptr,Ptr,Ptr,Int,Ptr,Ptr)
        self.attr=bind(cf,'CFAttributedStringCreate',Ptr,Ptr,Ptr,Ptr)
        self.line=bind(ct,'CTLineCreateWithAttributedString',Ptr,Ptr)
        self.draw=bind(ct,'CTLineDraw',None,Ptr,Ptr)
        self.measure=bind(ct,'CTLineGetTypographicBounds',Num,Ptr,Ptr,Ptr,Ptr)
        self.key=(Ptr*2)(Ptr.in_dll(ct,'kCTFontAttributeName'),Ptr.in_dll(ct,'kCTForegroundColorFromContextAttributeName'))
        self.true=Ptr.in_dll(cf,'kCFBooleanTrue')
        self.data=bind(cf,'CFDataCreateMutable',Ptr,Ptr,Int)
        self.bytes=bind(cf,'CFDataGetBytePtr',Ptr,Ptr)
        self.length=bind(cf,'CFDataGetLength',Int,Ptr)
        self.consumer=bind(cg,'CGDataConsumerCreateWithCFData',Ptr,Ptr)
        self.context=bind(cg,'CGPDFContextCreate',Ptr,Ptr,C.POINTER(Rect),Ptr)
        self.space=bind(cg,'CGColorSpaceCreateDeviceRGB',Ptr)
        self.raster=bind(cg,'CGBitmapContextCreate',Ptr,Ptr,C.c_size_t,C.c_size_t,C.c_size_t,C.c_size_t,Ptr,C.c_uint32)
        for name,params in [('CGPDFContextBeginPage',[Ptr]),('CGPDFContextEndPage',[]),('CGPDFContextClose',[]),
            ('CGContextScaleCTM',[Num,Num]),('CGContextSetRGBFillColor',[Num]*4),('CGContextSetRGBStrokeColor',[Num]*4),
            ('CGContextFillRect',[Rect]),('CGContextSetLineWidth',[Num]),('CGContextSetLineDash',[Num,Ptr,C.c_size_t]),
            ('CGContextMoveToPoint',[Num,Num]),('CGContextAddLineToPoint',[Num,Num]),('CGContextStrokePath',[]),
            ('CGContextFillEllipseInRect',[Rect]),('CGContextSetTextPosition',[Num,Num]),
            ('CGContextRelease',[]),('CGDataConsumerRelease',[]),('CGColorSpaceRelease',[])]:
            setattr(self,name,bind(cg,name,None,Ptr,*params))
        self.fonts={}
    def letters(self,ctx,x,y,chars,size,anchor,bold,maxwidth):
        if not chars:return
        while True:
            tag=(size,bold)
            if tag not in self.fonts:
                name=self.string(None,b'STHeitiSC-Medium' if bold else b'STHeitiSC-Light',0x08000100)
                f=self.font(name,size,None)
                self.release(name)
                attrs=self.dict(None,self.key,(Ptr*2)(f,self.true),2,None,None)
                self.fonts[tag]=(f,attrs)
            text=self.string(None,chars.encode(),0x08000100)
            attr=self.attr(None,text,self.fonts[tag][1])
            line=self.line(attr)
            w=self.measure(line,None,None,None)
            if not maxwidth or w<=maxwidth or size<=9:break
            for a in (line,attr,text):self.release(a)
            size=max(9,int(size*maxwidth/w))
        x-=w*{'start':0,'middle':.5,'end':1}[anchor]
        self.CGContextSetTextPosition(ctx,x,y)
        self.draw(line,ctx)
        for a in (line,attr,text):self.release(a)
    def draw_all(self,ctx,scene):
        for kind,tint,args in scene.items:
            self.CGContextSetRGBFillColor(ctx,*color(tint),1)
            if kind=='rect':
                x,y,w,h=args
                self.CGContextFillRect(ctx,Rect(x,scene.h-y-h,w,h))
            elif kind=='dot':
                x,y,r=args
                self.CGContextFillEllipseInRect(ctx,Rect(x-r,scene.h-y-r,2*r,2*r))
            elif kind=='line':
                x,y,u,v,width,dash=args
                self.CGContextSetRGBStrokeColor(ctx,*color(tint),1)
                self.CGContextSetLineWidth(ctx,width)
                self.CGContextSetLineDash(ctx,0,(Num*2)(6,4) if dash else None,2 if dash else 0)
                self.CGContextMoveToPoint(ctx,x,scene.h-y)
                self.CGContextAddLineToPoint(ctx,u,scene.h-v)
                self.CGContextStrokePath(ctx)
            else:
                x,y,text,size,anchor,bold,limit=args
                self.letters(ctx,x,scene.h-y,text,size,anchor,bold,limit)
    def pdf(self,scene):
        data=self.data(None,0);consumer=self.consumer(data)
        ctx=self.context(consumer,C.byref(Rect(0,0,scene.w,scene.h)),None)
        require(ctx,'PDF context')
        self.CGPDFContextBeginPage(ctx,None)
        self.draw_all(ctx,scene)
        self.CGPDFContextEndPage(ctx)
        self.CGPDFContextClose(ctx)
        self.CGContextRelease(ctx);self.CGDataConsumerRelease(consumer)
        output=C.string_at(self.bytes(data),self.length(data))
        self.release(data)
        require(output.startswith(b'%PDF-'),'PDF serialization')
        return output
    def png(self,scene):
        w=scene.w;h=scene.h
        bitmap=C.create_string_buffer(w*h*4)
        rgb=self.space()
        ctx=self.raster(bitmap,w,h,8,w*4,rgb,1)
        require(ctx,'raster context')
        self.draw_all(ctx,scene)
        self.CGContextRelease(ctx);self.CGColorSpaceRelease(rgb)
        def chunk(kind,data):
            return struct.pack('>I',len(data))+kind+data+struct.pack('>I',zlib.crc32(kind+data))
        raw=bitmap.raw
        scan=b''.join(b'\0'+raw[y*w*4:(y+1)*w*4] for y in range(h))
        return (b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,6,0,0,0))+
                chunk(b'IDAT',zlib.compress(scan,7))+chunk(b'IEND',b''))

class Scene:
    def __init__(self,w=1400,h=920):
        self.w=w;self.h=h;self.items=[]
        self.rect(0,0,w,h,'#F5F7F9')
    def rect(self,x,y,w,h,color):
        require(w>=0 and h>=0,'negative rectangle')
        self.items.append(('rect',color,(x,y,w,h)))
    def dot(self,x,y,r,color):self.items.append(('dot',color,(x,y,r)))
    def line(self,x,y,u,v,color='#D4DDE6',width=1,dash=False):self.items.append(('line',color,(x,y,u,v,width,dash)))
    def text(self,x,y,txt,size=16,color='#172B41',anchor='start',bold=False,maxwidth=None):
        self.items.append(('text',color,(x,y,str(txt),size,anchor,bold,maxwidth)))
    def svg(self):
        lines=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" viewBox="0 0 {self.w} {self.h}">',
            '<g font-family="PingFang SC,STHeiti,Helvetica,sans-serif">']
        for typ,col,params in self.items:
            if typ=='rect':
                x,y,w,h=params
                lines.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{col}"/>')
            elif typ=='dot':
                x,y,r=params
                lines.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{col}"/>')
            elif typ=='line':
                x,y,u,v,width,dash=params
                style=' stroke-dasharray="6 4"' if dash else ''
                lines.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="{col}" stroke-width="{width}"{style}/>')
            else:
                x,y,txt,size,align,bold,limit=params
                if limit:size=min(size,limit/max(1,sum(1 if ord(ch)>255 else .6 for ch in txt)))
                lines.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="{align}" font-weight="{600 if bold else 400}">{html.escape(txt)}</text>')
        return '\n'.join(lines+['</g></svg>'])
