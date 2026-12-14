"""Emit the fixed Horner circuit used for both scalar and packed evaluation."""
from pathlib import Path
from cross_log_model import constants


def program():
    code = []
    def emit(op, *args):
        reg = len(code)+1
        code.append('.'+op+' '+' '.join(str(x) for x in args))
        return reg
    def binary(op, x, y):
        return emit(op,len(code)-x,len(code)-y)
    def scale(c,x):
        return emit('scale',c,len(code)-x)
    def mul(bits,x,y):
        return emit('mul',bits,len(code)-x,len(code)-y)
    def select(e, x, y):
        # x + ((y-x) & -e) in Z/(2^96).
        d=binary('sub',y,x)
        m=binary('sub',z,e)
        return binary('add',x,binary('band',d,m))
    x=0
    log2,rows=constants()
    z=e=emit('lit',0)
    for k in (16,8,4,2,1):
        f=binary('ge',emit('lit',(1<<(19-k))-1),x)
        x=select(f,x,scale(1<<k,x))
        e=binary('add',e,scale(k,f))
    j=emit('field',14,4,len(code)-x)
    h=emit('field',0,14,len(code)-x)
    coeff=[z]*4
    lower=emit('lit',1)
    for i,row in enumerate(rows):
        upper=binary('ge',j,emit('lit',i+1))
        match=binary('sub',lower,upper)
        coeff=[binary('add',old,scale(v,match)) for v,old in zip(row,coeff)]
        lower=upper
    def qprod(v):
        r=mul(14,v,h)
        return emit('field',18,32,len(code)-r)
    r2=binary('sub',coeff[2],qprod(coeff[3]))
    r1=binary('sub',coeff[1],qprod(r2))
    v=binary('add',coeff[0],qprod(r1))
    lhs=scale(log2,e)
    rhs=binary('add',v,emit('lit',2048))
    diff=binary('sub',lhs,rhs)
    clipped=select(binary('ge',lhs,rhs),z,diff)
    emit('field',12,24,len(code)-clipped)
    return code


if __name__=='__main__':
    dest=Path(__file__).resolve().parents[1]/'PN4/CrossCubic.lean'
    dest.write_bytes(('import PN4.CrossWordCode\nnamespace PN4.CrossLeaf.WordCode\n'+
        'def cubic : List Instr := [\n  '+',\n  '.join(program())+']\n'+
        'def weight (i : Nat) : Int := run scalar cubic [i]\n'+
        'def weightWord (p : Full.Ops) (ix : Nat) := run (packed p) cubic [ix]\n'+
        'def check (n : Nat) (m h : List Nat) (r : Nat) : Bool :=\n'+
        '  let dummy := List.replicate 30 0\n'+
        '  Full.runBatch (fun p ix _ => weightWord p ix) false ⟨n,m,h,r,dummy,dummy⟩\n'+
        'end PN4.CrossLeaf.WordCode\n').encode('utf-8'))
