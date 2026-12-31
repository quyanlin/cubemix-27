"""The 18 face moves, computed on the 48 moving stickers."""
# Label each of the 48 moving stickers by (position, normal axis). The sign
# of its normal is fixed by its position, so no orientation matrices are used.
def slots():
    for i in range(8):
        x=(-1)**(i%2); y=(-1)**((i>>1)%2); z=x*y*(-1)**(i//4)
        for a in ([0,2,1] if i>=4 else [0,1,2]):yield ((x,y,z),a)
    for a in range(3):
        b=(a+1)%3;c=(a+2)%3
        for i in range(4):
            v=[0]*3;v[b]=(-1)**(i%2);v[c]=(-1)**(i//2)
            for r in (b,c):yield (tuple(v),r)
def turns():
    labels=list(slots());assert len(set(labels))==48
    for f in range(6):
        a=f//2;b=(a+1)%3;c=(a+2)%3;sign=1-2*(f%2)
        def spin(sticker):
            p,r=sticker
            if p[a]!=sign:return sticker
            q=list(p);q[b],q[c]=sign*p[c],-sign*p[b]
            return tuple(q),a if r==a else b+c-r
        k=labels
        for _ in range(3):
            k=list(map(spin,k))
            yield bytes(list(map(labels.index,k))+list(range(48,256)))
        assert list(map(spin,k))==labels
TURN={65+i:v for i,v in enumerate(turns())}
ID=bytes(range(48))
