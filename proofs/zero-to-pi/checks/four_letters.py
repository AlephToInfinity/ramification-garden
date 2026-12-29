"""Exact check for the four-letter wheel, K = 1/2. By ChatGPT, unchanged except for this line. Prints 7: every branch is settled by depth 7."""
# Python 3, integer arithmetic. HOME in each local frame has coordinates (x,y,z)/q.
def clear(c,s,b):
    assert c*c+s*s==b*b
    nodes=[(0,0,0,1,None)]
    for depth in range(1,16):
        new=[]
        for x,y,z,q,last in nodes:
            for u,v in [(1,0),(0,1),(-1,0),(0,-1)]:
                if (u,v)==last: continue
                # H Q^(-1) [2(target - door) - Q door]
                a=u*x+v*y-q
                r=q*b-2*(c*a+s*z)
                t=-2*b*(-v*x+u*y)
                X,Y,Z,B=u*r-v*t,v*r+u*t,2*(c*z-s*a),q*b
                if 25**2*(X*X+Y*Y+Z*Z) <= (B*(75+4*2**depth))**2:
                    new.append((X,Y,Z,B,(u,v)))
        if not new: return depth
        nodes=new
    raise ValueError("unresolved")
m=400
print(max(clear(sign*(m*m-j*j),2*m*j,m*m+j*j)
          for j in range(m+1) for sign in (-1,1)))
