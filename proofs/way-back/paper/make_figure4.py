"""Generates fig_modes.tex (Figure 4). Run from paper/ ; needs ../python/reference.py"""
import sys; sys.path.insert(0,'../python')
from reference import run, words
h=.82; o=['\\begin{tikzpicture}']
dia=lambda r,st: f'\\draw[{st}] ({r*h},0)--(0,{r*h})--({-r*h},0)--(0,{-r*h})--cycle;'
o+=[dia(3,'black,line width=.5pt,densely dotted'),dia(1.5,'orange!85!red,fill=orange!12,line width=.8pt'),dia(1,'teal!70!black,fill=teal!14,line width=.8pt')]
for mode,k,col in(('fold',1,'teal!75!black'),('open',3,'orange!75!red!90!black')):
    for d in range(1,6):
        for w in words(d,True):
            X,Y,_,_=run(w,mode); o.append(f'\\fill[{col}] ({k*X*h/2**d:.4f},{k*Y*h/2**d:.4f}) circle (.014);')
o+=[f'\\fill (0,0) circle(.035);',
 f'\\draw[->,>=stealth] (3.05,1.75)node[right]{{\\small legal open centres: $\\|z\\|_1\\ge\\frac32$}}--(1.72,1.0);',
 f'\\draw[->,>=stealth] (3.05,.55)node[right]{{\\small gap: no centre of either kind}}--(.62,.45);',
 f'\\draw[->,>=stealth] (3.05,-.75)node[right]{{\\small fold centres: $\\|z\\|_1<1$}}--(.42,-.18);',
 '\\end{tikzpicture}']
open('fig_modes.tex','w').write('\n'.join(o))
