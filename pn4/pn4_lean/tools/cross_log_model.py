"""Generate a 16-segment weight function for cross-box bit-packed evaluation.
External generation selects constants. An integer comparison is a preflight.
Each model value still needs a kernel calibration or a proven calibration transfer.
"""
from decimal import Decimal, localcontext
import argparse
import json
from pathlib import Path
from cert_prooftree import weight

Q, U, B = 2**32, 2**18, 2**20


def constants():
    with localcontext() as ctx:
        ctx.prec = 64
        rows = []
        for j in range(16):
            c = Decimal(33+2*j)/32
            d = 1/(32*c)
            # Translate the midpoint cubic to the nonnegative distance from the
            # left edge. Only unsigned short multiplies are needed in Horner form.
            rows.append(tuple(round(Q*k) for k in (c.ln()-d-d*d/2-d**3/3,
                (1+d+d*d)/c,(Decimal('0.5')+d)/(c*c),1/(3*c**3))))
        return round(Q*Decimal(2).ln()), rows


def model(i, log2, rows):
    e = i.bit_length()-1
    m = i << (18-e)
    j = (m-U) >> 14
    h = m & 16383
    a,b,c,d = rows[j]
    value = a + ((h*(b-((h*(c-((h*d)//U)))//U)))//U)
    return max(0, ((18-e)*log2-value-2048)//4096)


def lean_source(log2, rows):
    columns = ['#['+','.join(str(row[k]) for row in rows)+']' for k in range(4)]
    lines = ['import Std','namespace PN4.CrossLeaf.LogModel',
             '/-- A cubic polynomial around each dyadic interval midpoint. Coefficients have scale 2^32. -/']
    lines += [f'def c{k} : Array Int := {v}' for k,v in enumerate(columns)]
    lines += ['def lookup (i : Nat) : Int :=',
              '  let e := i.log2', '  let m := i <<< (18-e)', '  let j := (m - 262144) >>> 14',
              '  let h : Int := m%16384', '  let r₂ := c2[j]! - h*c3[j]! / 262144',
              '  let r₁ := c1[j]! - h*r₂ / 262144', '  let v := c0[j]! + h*r₁ / 262144',
              f'  max 0 (((18-(e : Int))*{log2}-v-2048)/4096)', '',
              'end PN4.CrossLeaf.LogModel', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('module',type=Path)
    p.add_argument('receipt',type=Path)
    a = p.parse_args()
    log2, rows = constants()
    counts = {}
    for i in range(1,U+1):
        v = model(i,log2,rows)
        diff = weight(i)-v
        if not 0 <= diff <= 1:
            raise ArithmeticError((i,v,diff))
        counts[diff] = counts.get(diff,0)+1
    a.module.write_bytes(lean_source(log2,rows).encode('utf-8'))
    result = dict(grid=U,original_minus_model=counts,units_per_bit=Q,
                  log2=log2,coefficients=rows,evidence='external preflight')
    a.receipt.write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(counts)
