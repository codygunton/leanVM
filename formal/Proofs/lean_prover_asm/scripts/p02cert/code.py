"""The witnesses for the code of a function: the leaf and the kind of each instruction, the table of the labels, the pieces. The kernel tests all of it."""
import re
from layout import key

PIECE=120; GROUP=2400   # directives in a piece (at most 1024 bytes) and in a theorem
MEM=re.compile(r'^(v\w+|mov\w*|add\w?|adc\w?|sub\w?|sbb\w?|cmp\w?|test\w?|and\w?|or\w?|xor\w?|push\w?|set\w+|cmov\w+|inc\w?|dec\w?|mul\w?|mulx\w?|imul\w?|xchg\w?|lea\w?|jmp\w?|call\w?|lock .*)$')

def operand(t):
    """The label of the operand, its form (`dispE`) and its number; or None."""
    m=re.search(r'(?<![\w$.@])("?)([A-Za-z_.][^\s,("+]*(?:\s[^\s,("+]*)?)\1((?:[+-]\d+)?)(\(%rip\)|\()',t)
    if not m: return None
    l,k,rip=m[2],int(m[3] or 0),m[4]!='('
    q=re.fullmatch(r'(.*?)([+-]\d+)',l)
    if q and not m[3]: l,k=q[1],int(q[2])
    return l,(4 if k<0 else 1 if k else 0) if rip else (3 if k else 2),abs(k)

def witness(s,raw,o,heads,adr):
    """For the section s of a function, at `o` in the file: a tag for each instruction, and the labels in the order of their first use."""
    ix={}; tags=[]; ren=lambda l:re.sub(r'^\.LBB\d+_',f'.L{s.short}_',l)
    def lab(l): l=ren(l); adr[l]; return ix.setdefault(l,len(ix))
    for k,x,n,a in s.dirs:
        if k!='I' and k!='J': continue
        b=raw[o+a-s.va:o+a-s.va+n].hex(); hd=next((b[:2*i] for i in range(1,5) if i<=n and b[:2*i] in heads),None)
        f=f'op{hd}_l' if hd else 'Leaf.any'   # without a leaf the whole decoder runs
        if k=='J' or '@TLSLD' in x: tags.append(('pair',x)); continue
        p=x.split(None,1); mn=p[0]; r=p[1] if len(p)>1 else ''
        if mn in('lock','rep','repne'): mn=x
        q=re.fullmatch(r'"?([^"\s(*%$]+)"?',r); j=re.fullmatch(r'j(\w+)',mn)
        if j and mn not in('jmp','jmpq') and q: tags.append(f'.c op{hd}_j {lab(q[1])}' if hd and heads[hd] and mn not in('jrcxz','jecxz') else f'.s {f}'); continue
        if re.match(r'(jmp|call)',mn) and q: tags.append(f'.b {f} {lab(q[1])}'); continue
        i=re.match(r'\$(\d+)\b',r)
        if i and 2**31<=int(i[1])<2**32 and re.search(r'%e|%r\d+d|\(',r): tags.append(f'.s {f}'); continue
        e=operand(r)
        if e: tags.append(f'.m {f} {lab(e[0])} {e[1]} {e[2]}' if MEM.match(mn) else f'.s {f}')
        elif re.search(r'\$"?[A-Za-z_.]',r): tags.append(f'.s {f}')
        else: tags.append(f'.p {f}')
    return tags,list(ix)
