"""Build the vector diagram for the two residue classes of the prime."""
import os
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont

base=Path(__file__).resolve().parent
path=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"/"arial.ttf"
if not path.is_file(): path=Path("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf")
fonts.registerFont(TTFont("Text",str(path)))
pdf=canvas.Canvas(str(base/"levels.pdf"),pagesize=(450,125),invariant=1,pageCompression=1)
pdf.setTitle("Disjoint triples of levels for p = 13 and p = 11")
pdf.setAuthor("")
def label(x,y,t,pt=9,hue="#253B48",middle=False):
    pdf.setFont("Text",pt)
    pdf.setFillColor(color(hue))
    (pdf.drawCentredString if middle else pdf.drawString)(x,y,t)
palette=[("#F8E9D9","#873B17"),("#DBEDEB","#0A544F"),("#E1E9F7","#274D80"),("#E9E3F4","#5A3C80")]
for row,p in enumerate((13,11)):
    k,c=divmod(p,3)
    b=2*k+c+1
    indices={v:0 for v in [*range(k,k+c+2),b]}
    for i in range(1,k):
        for a in (i,b-i,p+1-i):
            assert a not in indices
            indices[a]=i
    assert sorted(indices)==list(range(1,p+1))
    y=79-row*54
    label(3,y+16,f"p = {p}",11)
    label(3,y+2,f"k = {k}, c = {c}",8)
    for a in range(1,p+1):
        x=64+(a-1)*29.2
        idx=indices[a]
        light,dark=palette[idx]
        pdf.setFillColor(color(light))
        pdf.roundRect(x,y-4,26.6,34,2.7,stroke=0,fill=1)
        label(x+13.3,y+14,str(a),10.5,dark,True)
        text="M" if idx==0 else chr(64+idx)
        label(x+13.3,y+1,text,8.5,dark,True)
        pdf.setStrokeColor(color(dark))
        pdf.setLineWidth(.75)
        pdf.line(x+4,y+11,x+22.6,y+11)
label(64,3,"A, B, C   triples in increasing order of i",8.3,"#435C68")
label(292,3,"M   remaining levels",8.3,"#873B17")
pdf.showPage()
pdf.save()
print("PASS. All 24 level positions occur once in the two illustrated partitions.")
