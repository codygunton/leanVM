"""The known false premises: (what is changed, the change of a `change.Record`, the row, the premises that must fail, what they are on the record as it is: `True` holds, `False` FAILS, `None` not checked)."""
import struct

KF = '_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f'; RC = '.Lanon.94652743c5a109e45c8ff487e7f2c5e1.142'
COPY = '_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new@824'; ENTRY = f'memcpy=<{COPY}'
MALLOC = 'malloc=<_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new@909'
PAIRS = '_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run'
FILL = '_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table4fill'; IN_TASK = '_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL'

def window(r):
    """The first window of a table's fill lies over the byte `IN_TASK` of the calling thread: the first text of P.05 allows it."""
    st = r.stop(FILL); t = st['threads'][0]; it = (int(t['fs_base'], 16) + next(int(x['off'], 16) for x in r.img['dtpoff'] if x['label'] == IN_TASK)) % 2**64
    r.write(st, int(t['gpr']['rdx'], 16), struct.pack('<Q', it & ~7))

def block(r):
    """A live block of the heap lies over the GOT slot of `malloc`, below all others."""
    st = r.stop(MALLOC); f = f"{r.dir}/{st['heap']['live']}"; b = open(f, 'rb').read()
    open(f, 'wb').write(struct.pack('<2Q', r.label('malloc@GOTPCREL'), 8) + b); st['heap']['count'] += 1

def slot(r): st = r.stop(COPY); a = r.label('memcpy@GOTPCREL'); r.write(st, a, struct.pack('<Q', int.from_bytes(r.read(st, a, 8), 'little') + 16))

MLE = '_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8mle_eval=<_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear12mle_eval_par@28'; POOL = '_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL'
def pool_word(r, off, v): st = r.stop(MLE); r.write(st, int.from_bytes(r.read(st, r.label(POOL), 8), 'little') + off, struct.pack('<Q', v))

BAL = '_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf13prove_balance@0'
def bal_reg(r, x): return int(r.stop(BAL)['threads'][0]['gpr'][x], 16)
def bal_coord(r):
    """The first coordinate of the push side's first block, a constant (tag 0), gets the tag of a column (1)."""
    st = r.stop(BAL); r.flip(BAL, int.from_bytes(r.read(st, bal_reg(r, 'rsi') + 8, 8), 'little'))
def bal_cols(r): st = r.stop(BAL); r.write(st, bal_reg(r, 'rsp') + 24, struct.pack('<Q', 4))

CASES = [
    ('a register: RDI points at the round constants', lambda r: r.register(KF, 'rdi', r.label(RC)), 'C2.01', ['pre.KeccakFPre.ApartTables'], True),
    ('a register: RSP is where nothing is mapped', lambda r: r.register(KF, 'rsp', 0x1000), 'C2.01', ['pre.KeccakFPre.StackOk'], True),
    ('the direction flag is set', lambda r: r.flag(KF, 10), 'C2.01', ['pre.KeccakFPre.df'], True),
    ('one bit of a byte of the code of keccak_f', lambda r: r.flip(KF, r.label(KF) + 0x100), 'C2.01', ['+ the code in memory'], True),
    ('one bit of a round constant', lambda r: r.flip(KF, r.label(RC) + 40), 'C2.01', ['pre.KeccakFPre.TablesAt'], True),
    ('the slot of memcpy is 16 higher', slot, 'C12.01:memcpy', ['SlotBound'], True),
    ('source and destination overlap', lambda r: r.register(ENTRY, 'rsi', lambda v: int(r.stop(ENTRY)['threads'][0]['gpr']['rdi'], 16) + 8), 'C12.01:memcpy', ['c2:MemcpyPre', 'c2:step1'], True),
    ('a live block over a GOT slot', block, 'C12.02:malloc', ['c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack'], True),
    ('one bit of the code of a function with a thread-local pair, off the pair', lambda r: r.flip(r.r['stops'][0]['id'], r.label(PAIRS) + 1), 'host', ['code of the pinned functions'], True),
    ('the entry count of the pool is not closed', lambda r: pool_word(r, 256, 0), 'C1.05', ['pre.MleEvalPre.PoolReady'], True),
    ("a window of a table's fill over IN_TASK (the first text of P.05 allows it)", window, 'test:window', ['Entry.wsPw: windows, filled and IN_TASK are apart'], True),
    ('nothing: the C library of this host has a `std`', None, 'test:DfKept', ['DfKept'], False),
    ("prove_balance: a coordinate of a block changed", bal_coord, 'C8.06', ['BalanceInputs.inputsAt', 'BalanceInputs.stable'], True),
    ('prove_balance: four columns (stack argument 3)', bal_cols, 'C8.06', ['BalanceInputs.columns', 'BalanceInputs.built'], True),
    ('prove_balance: the pull blocks at the result', lambda r: r.register(BAL, 'rcx', bal_reg(r, 'rdi')), 'C8.06', ['BalanceInputs.regionsRo'], True),
]
