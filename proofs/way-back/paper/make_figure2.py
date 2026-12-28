import re
src=open('../python/nma52_checks.py').read().split('# C1/C2')[0]; exec(src)
def dots(ws,d,h,col):
    o=[]
    for w in ws:
        X,Y,_,_=run(w,'fold'); o.append(f'\\fill[{col}] ({X*h/2**d:.4f},{Y*h/2**d:.4f}) circle (0.018);')
    return '\n'.join(o)
def dia(x,y,r,h,st): return f'\\draw[{st}] ({(x+r)*h:.4f},{y*h:.4f})--({x*h:.4f},{(y+r)*h:.4f})--({(x-r)*h:.4f},{y*h:.4f})--({x*h:.4f},{(y-r)*h:.4f})--cycle;'
h=2.45; out=['\\begin{tikzpicture}']
out+=[dia(0,0,1,h,'line width=.6pt'),dots(words(5),5,h,'teal!70!black'),f'\\node at (0,{-h-.35}) {{\\small (a) all $4^5=1024$ centres}};']
out+=['\\begin{scope}[xshift=6.6cm]',dia(0,0,1,h,'line width=.6pt,fill=teal!6')]
for m,c in((1,'orange!75!red!75'),(2,'orange!55'),(3,'orange!22')):
    for p in words(m-1,True):
        w=p+(p[-1] if p else 'D'); X,Y,_,_=run(w,'fold'); out.append(dia(X/2**m,Y/2**m,1/2**m,h,f'fill={c},draw=brown!70!black,line width=.4pt'))
out+=[dots(words(5,True),5,h,'teal!70!black'),f'\\node at (0,{-h-.35}) {{\\small (b) $3^5=243$ legal centres, reserved tiles $m\\le3$}};','\\end{scope}\\end{tikzpicture}']
open('fig2.tex','w').write('\n'.join(out))
