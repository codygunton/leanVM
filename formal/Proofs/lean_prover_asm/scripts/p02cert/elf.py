"""The parts of the linked file that the certificate has as literals, as Bridge/Elf/Elf64.lean reads them."""
import struct
from layout import key, tree

def cstr(b,o): return b[o:b.index(b'\0',o)].decode()

class File:
    def __init__(s,raw):
        s.raw=raw; u=lambda f,o:struct.unpack_from('<'+f,raw,o)
        (s.type,s.machine),(s.entry,s.phoff,s.shoff)=u('HH',16),u('QQQ',24); (s.ehsize,s.phentsize,s.phnum,s.shentsize,s.shnum,s.shstrndx)=u('6H',52)
        s.ph=[dict(zip(('type','flags','off','va','pa','filesz','memsz','align'),u('IIQQQQQQ',s.phoff+s.phentsize*i))) for i in range(s.phnum)]
        sh=[dict(zip(('name','type','flags','addr','off','size','link','info','align','entsize'),u('IIQQQQIIQQ',s.shoff+s.shentsize*i))) for i in range(s.shnum)]
        def syms(t):
            for h in sh:
                if h['type']==t:
                    st=sh[h['link']]['off']; return [(cstr(raw,st+n),i,o,x,v,z) for n,i,o,x,v,z in (u('IBBHQQ',h['off']+24*k) for k in range(h['size']//24))]
            return []
        s.symtab,s.dynsym=syms(2),syms(11)
        # (offset, symbol, type, addend modulo 2^64)
        s.relas=[(o,i>>32,i&0xffffffff,a) for h in sh if h['type']==4 for o,i,a in (u('QQQ',h['off']+24*k) for k in range(h['size']//24))]
        s.leaves=[int.from_bytes(raw[i:i+1024],'little') for i in range(0,len(raw),1024)]
        s.segs=[(p['va'],p['va']+p['filesz'],p['off'],p['flags']&4!=0,p['flags']&2==0,p['flags']&1!=0) for p in s.ph if p['type']==1]
        r=[(p['va'],p['va']+p['memsz']) for p in s.ph if p['type']==0x6474e552]; s.relro=r[0] if len(r)==1 else None
        s.dyn=[(p['va'],p['va']+p['memsz']) for p in s.ph if p['type']==2]
        tls,=[p for p in s.ph if p['type']==7]; al=tls['align']; s.tls=(tls['memsz'],tls['memsz'] if al<=1 else (tls['memsz']+al-1)//al*al)
        s.syms=tree([(key(n)*65536+k,i+256*(x+65536*(z+2**64*v))) for k,(n,i,o,x,v,z) in enumerate(s.symtab)])
        s.imports=[(key(s.dynsym[y][0]),s.dynsym[y][3],o,a) for o,y,t,a in s.relas if t in(6,7)]
