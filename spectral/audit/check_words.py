"""Produce and recheck the list-of-faces witnesses required by Rubik.Table.

The archive uses compact permutations. This adds explicit words for every
remainder, in a shared directed acyclic graph. Entry 0 is the empty word,
entries 1 through k are the k allowed quarter turns. A pair [i,j] denotes
concatenation, and [-1,j] the reversed inverse word. To expand inverses
into positive letters replace a negative letter f by three copies of f.
The reader verifies the output without a stabilizer chain.
"""
from pathlib import Path
import argparse
import gzip
from hashlib import sha256
import json
import check_actions as A
from check_actions import ONE, inv, mul, require, edge, flip_action, load

def inputs(moves,k):
    if k==3:
        base=tuple(i for i in range(12) if all(edge(g)[i]==i for g in moves[:9]))
        require(len(base)==2,"fixed pair")
        act=lambda g,x:tuple(edge(g)[i] for i in x)
        n,big=132,4
    else:
        require(k==4,"small generator set")
        base,act,n,big=0xf00,flip_action,2048,6
    return base,act,n,moves[:3*big:3]

class Words:
    def __init__(self,gens):
        self.nodes=[]
        self.ids={g:i for i,g in enumerate([ONE]+gens)}
        self.offset=len(self.ids)
        require(self.offset==1+len(gens),"distinct generators")
        # Record a witness for each derived permutation used in the construction.
        def record(p,row):
            if p not in self.ids:
                self.ids[p]=self.offset+len(self.nodes)
                self.nodes.append(row)
            return p
        try:
            A.mul=lambda g,h:record(mul(g,h),(self.ids[g],self.ids[h]))
            A.inv=lambda g:record(inv(g),(-1,self.ids[g]))
            self.chain=A.Chain(gens)
        finally:
            A.mul,A.inv=mul,inv
    def derive(self,g):
        if g in self.ids:
            return self.ids[g]
        factors=[]
        for i,base in enumerate(A.BASE):
            if g[base]!=base:
                u=self.chain.reps[i][g[base]]
                g=mul(inv(u),g)
                factors.append(u)
        require(g==ONE and len(factors),"failed factorization")
        val=ONE
        for f in factors:
            z=mul(val,f)
            if z not in self.ids:
                self.ids[z]=self.offset+len(self.nodes)
                self.nodes.append((self.ids[val],self.ids[f]))
            val=z
        return self.ids[val]
    def pack(self,targets):
        needed=set(targets)
        for i in range(len(self.nodes)-1,-1,-1):
            if i+self.offset in needed:
                needed.update(self.nodes[i])
        remap={j:j for j in range(-1,self.offset)}
        result=[]
        for i,(a,b) in enumerate(self.nodes,self.offset):
            if i in needed:
                remap[i]=self.offset+len(result)
                result.append([remap[a],remap[b]])
        return result,remap

def generate(moves,k):
    base,act,n,big=inputs(moves,k)
    W=Words(big[:k])
    index={base:0}
    order=[base]
    words=[[]]
    reps=[ONE]
    transitions=[]
    for i,x in enumerate(order):
        row=[]
        for f,g in enumerate(big):
            y=act(inv(g),x)
            a=mul(reps[i],g)
            if y not in index:
                index[y]=len(order)
                order.append(y)
                words.append(words[i]+[f])
                reps.append(a)
            j=index[y]
            h=mul(a,inv(reps[j]))
            row.append([j,W.derive(h)])
        transitions.append(row)
    require(len(order)==n,"representatives")
    nodes,remap=W.pack(t for row in transitions for _,t in row)
    for row in transitions:
        for x in row:
            x[1]=remap[x[1]]
    return dict(letters=k,nodes=nodes,reps=words,transitions=transitions)

def verify(moves,data,k):
    # No subgroup membership oracle here. Evaluate each instruction on
    # the 48 stickers, including a positive-letter interpretation of inverses.
    base,act,n,big=inputs(moves,k)
    require(data["letters"]==k,"alphabet")
    vals=[ONE]+big[:k]
    back=[ONE]+[mul(a,mul(a,a)) for a in big[:k]]
    length=[(0,0)]+[(1,3)]*k
    require(all(mul(x,y)==ONE for x,y in zip(vals,back)),"fourth powers")
    for a,b in data["nodes"]:
        require(0<=b<len(vals) and -1<=a<len(vals),"node order")
        if a<0:
            v,w=back[b],vals[b]
            ell=length[b][::-1]
        else:
            v,w=mul(vals[a],vals[b]),mul(back[b],back[a])
            ell=tuple(length[a][j]+length[b][j] for j in range(2))
        vals.append(v)
        back.append(w)
        length.append(ell)
    reps=[]
    for word in data["reps"]:
        p=ONE
        for letter in word:
            require(0<=letter<len(big),"representative alphabet")
            p=mul(p,big[letter])
        reps.append(p)
    require(reps[0]==ONE and len(reps)==n and len(data["transitions"])==n,"table")
    labels=[act(inv(p),base) for p in reps]
    require(len(set(labels))==n and labels[0]==base,"labels")
    longest=0
    for i,row in enumerate(data["transitions"]):
        require(len(row)==len(big),"degree")
        for f,(j,s) in enumerate(row):
            require(0<=j<n and 0<=s<len(vals),"indices")
            require(mul(reps[i],big[f])==mul(vals[s],reps[j]),"Table.law")
            require(act(inv(big[f]),labels[i])==labels[j],"pullback")
            longest=max(longest,length[s][0])
    print(n,"representatives,",n*len(big),"explicit tail words verified,",
          len(data["nodes"]),"shared instructions, longest expansion",longest,"quarter turns.")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("spectral",type=Path)
    group=ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--write",type=Path)
    group.add_argument("--read",type=Path)
    a=ap.parse_args()
    moves,_=load(a.spectral.resolve())
    path=a.write or a.read
    if a.write:
        data=[generate(moves,k) for k in (3,4)]
        blob=(json.dumps(data,separators=(",",":"))+"\n").encode()
        with path.open("xb") as f:
            f.write(gzip.compress(blob,mtime=0))
    raw=gzip.decompress(path.read_bytes())
    data=json.loads(raw)
    require(len(data)==2,"two tables")
    for obj,k in zip(data,(3,4)):
        verify(moves,obj,k)
    print("Word data SHA256 before compression",sha256(raw).hexdigest())

if __name__=="__main__":
    main()
