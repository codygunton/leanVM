"""The known false premises: (what is changed, the change of a `change.Record`, the row, the premises that must fail, whether they hold on the record as it is)."""
import struct

KF = '_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f'; RC = '.Lanon.94652743c5a109e45c8ff487e7f2c5e1.142'
COPY = '_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new@824'; ENTRY = f'memcpy=<{COPY}'
FILL = '_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table4fill'; IN_TASK = '_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL'

def window(r):
    """The first window of a table's fill lies over the byte `IN_TASK` of the calling thread: the first text of P.05 allows it."""
    st = r.stop(FILL); t = st['threads'][0]; it = (int(t['fs_base'], 16) + next(int(x['off'], 16) for x in r.img['dtpoff'] if x['label'] == IN_TASK)) % 2**64
    r.write(st, int(t['gpr']['rdx'], 16), struct.pack('<Q', it & ~7))

def slot(r): st = r.stop(COPY); a = r.label('memcpy@GOTPCREL'); r.write(st, a, struct.pack('<Q', int.from_bytes(r.read(st, a, 8), 'little') + 16))

CASES = [
    ('a register: RDI points at the round constants', lambda r: r.register(KF, 'rdi', r.label(RC)), 'C2.01', ['KeccakFPre: ApartTables rdi 200'], True),
    ('a register: RSP is where nothing is mapped', lambda r: r.register(KF, 'rsp', 0x1000), 'C2.01', ['KeccakFPre: StackOk'], True),
    ('the direction flag is set', lambda r: r.flag(KF, 10), 'C2.01', ['KeccakFPre: df = false'], True),
    ('one bit of a byte of the code of keccak_f', lambda r: r.flip(KF, r.label(KF) + 0x100), 'C2.01', ['the code in memory'], True),
    ('one bit of a round constant', lambda r: r.flip(KF, r.label(RC) + 40), 'C2.01', ['KeccakFPre: TablesAt (round constants)'], True),
    ('the slot of memcpy is 16 higher', slot, 'C12.01:memcpy', ['SlotBound m "memcpy"'], True),
    ('source and destination overlap', lambda r: r.register(ENTRY, 'rsi', lambda v: int(r.stop(ENTRY)['threads'][0]['gpr']['rdi'], 16) + 8), 'C12.01:memcpy', ['MemcpyPre a', 'a is the state that the call gives'], True),
    ("a window of a table's fill over IN_TASK (the first text of P.05 allows it)", window, 'P.05:window', ['Entry.wsPw: windows, filled and IN_TASK are apart'], True),
    ('nothing: the C library of this host has a `std`', None, 'test:DfKept', ['DfKept'], False),
]
