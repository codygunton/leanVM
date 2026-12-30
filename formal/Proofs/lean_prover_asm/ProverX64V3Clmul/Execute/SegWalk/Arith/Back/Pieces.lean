module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the pieces' contracts

`MUL`'s back-solve (`backRun false`, directives 4576 to 8895) splits at its observes, as the model
does (`written(c)`, then `written(a)`, `written(b)`, then `get(k)`, the zero test, `get(c)`, the
quotient, `put`). Each piece runs from its entry cuts under its precondition to the next piece's
entries, `reads`' entry (8895, `ReadsPre` at the machine `backRun` leaves), the zero error's
path, or a stop entry:

| piece | contract | from | to |
|---|---|---|---|
| (a) `written(c)` | `ObsCSpec` | 4567 (`BackPre`) | 8895 (`c` not written), 6275 / 6287 (`ObsAPre`) |
| (b, c) `written(a)`, `written(b)` | `ObsABSpec` | 6275 / 6287 | 8895 (`ha = hb`), 7713 (`KPre`) |
| (d) `get(k)`, `get(c)` | `GetSpec` | 7713 | 10497 (`ZeroPre`, `k`'s word zero), 8641 (`InvPre`) |
| (e) `c · k⁻¹` | `InvSpec` | 8641 | 8805 (`BPutPre`) |
| (f) `put(t, ·)` | `PutBSpec` | 8805 | 8895 |
| (g) the zero's error | `ZeroSpec` | 10497 | 9807 (`OpErrOut`, `BackSolveThroughZero`) |

The code's cuts, from the assembly (`.LBB520_N` at directive `i`):
- 6275: inside `.LBB520_1020` (6272), after `a`'s two tests against the first own range
  (`cmpl %r12d, %eax`, `cmpl %ecx, %r12d`): `a` in it, its page next (`shrl $16`);
- 6287 (`.LBB520_827`): `a` outside the first own range, its second range next;
- 7713 (`.LBB520_1265`): `ha ≠ hb`; DL `a`'s state code (`2` written), `k` chosen by `cmovel`;
- 8641 (`.LBB520_1432`): `k`'s word in R13 (lane 0), `144(%rsp)` (lane 1), R14 (lane 2); `c`'s word
  at `160(%rsp)` (lanes 0, 1) and `472(%rsp)` (lane 2);
- 8805: the quotient in `64(%rsp)` and `192(%rsp)` (lanes 0, 1) and R14 (lane 2), EBX the cell `t`
  it goes to (`cmovel`, 8643);
- 10497 (`.LBB520_1270`): `k`'s word zero, the fault's tag `4` next (`movl $4, 528(%rsp)`).

Every piece also has `OpPre c` and `ArithFrame c` (the handler's entry, as `BackSpec`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The states between the pieces -/

/-- **`back`'s state for `MUL`** at the machine `s`: `Mid`; the cells `aa` (`32(%rsp)`, R12D),
`ab` (`24(%rsp)`, EBP), below `MAX_CELLS`; `nbump` zero and the counts `3` below `2^32` (which no
observe changes, `observe_keeps`, `observe_fit`). -/
structure MulMid [Kraken.Labels] (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (m : MachineData) :
    Prop extends Mid c false ac s m where
  aaW : WordAt m.dmem (c.R + 32#64) 8 aa
  abW : WordAt m.dmem (c.R + 24#64) 8 ab
  r12 : ((reg m .r12).setWidth 32).toNat = aa
  rbp : ((reg m .rbp).setWidth 32).toNat = ab
  aaLt : aa < maxCells
  abLt : ab < maxCells
  nbump : s.seg.nbump = 0
  fit : CountsFit 3 s

/-- **At `written(a)`'s entries** (6275, 6287): `MulMid`, R10 the segment. -/
structure ObsAPre [Kraken.Labels] (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends MulMid c aa ab ac s m where
  r10 : reg m .r10 = c.sa

/-- The model after `written(a)`, `written(b)`. -/
def obsAB (s : SegMem GPow) (aa ab : Nat) : SegMem GPow := ((s.observe aa).2.observe ab).2

/-- `written(a)`. -/
def hasA (s : SegMem GPow) (aa : Nat) : Bool := (s.observe aa).1.state == .written

/-- `written(b)`, after `written(a)`. -/
def hasB (s : SegMem GPow) (aa ab : Nat) : Bool := ((s.observe aa).2.observe ab).1.state == .written

/-- **At `get(k)`'s entry** (7713, `ha ≠ hb`): `MulMid`, R10 the segment, `a`'s state code in DL
and at `64(%rsp)` (`2` iff `a` is written). -/
structure KPre [Kraken.Labels] (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (ha : Bool)
    (m : MachineData) : Prop extends MulMid c aa ab ac s m where
  r10 : reg m .r10 = c.sa
  code : ∃ b : Nat, WordAt m.dmem (c.R + 64#64) 1 b ∧ (reg m .rdx).toNat % 256 = b ∧
    (b = 2 ↔ ha = true)

/-- The cell `get(k)` reads: `a` if `a` is written, else `b`. -/
def cellK (ha : Bool) (aa ab : Nat) : Nat := if ha then aa else ab

/-- The cell `put` writes: `b` if `a` is written, else `a`. -/
def cellT (ha : Bool) (aa ab : Nat) : Nat := if ha then ab else aa

/-- **At the quotient's entry** (8641): `MulMid`; `k`'s word `vk` in R13, `144(%rsp)`, R14; `c`'s
word `vc` at `160(%rsp)`, `168(%rsp)`, `472(%rsp)`; `a`'s state code at `64(%rsp)`. -/
structure InvPre [Kraken.Labels] (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (ha : Bool)
    (vk vc : E) (m : MachineData) : Prop extends MulMid c aa ab ac s m where
  k0 : reg m .r13 = vk.c0.lane.toBitVec
  k1 : WordAt m.dmem (c.R + 144#64) 8 vk.c1.lane.toNat
  k2 : reg m .r14 = vk.c2.lane.toBitVec
  vcW : WordAt m.dmem (c.R + 160#64) 8 vc.c0.lane.toNat ∧
    WordAt m.dmem (c.R + 168#64) 8 vc.c1.lane.toNat ∧ WordAt m.dmem (c.R + 472#64) 8 vc.c2.lane.toNat
  code : ∃ b : Nat, WordAt m.dmem (c.R + 64#64) 1 b ∧ (b = 2 ↔ ha = true)

/-- **At `put`'s entry in `back`** (8805): `MulMid`; the quotient `v` at `64(%rsp)` and
`192(%rsp)` (lanes 0, 1) and in R14 (lane 2); RBX the cell `t` (zero-extended by `cmovel`). -/
structure BPutPre [Kraken.Labels] (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (t : Nat) (v : E)
    (m : MachineData) : Prop extends MulMid c aa ab ac s m where
  v64 : WordAt m.dmem (c.R + 64#64) 8 v.c0.lane.toNat ∧ WordAt m.dmem (c.R + 72#64) 8 v.c1.lane.toNat
  v192 : WordAt m.dmem (c.R + 192#64) 8 v.c0.lane.toNat ∧
    WordAt m.dmem (c.R + 200#64) 8 v.c1.lane.toNat
  v2 : reg m .r14 = v.c2.lane.toBitVec
  rbx : (reg m .rbx).toNat = t
  tLt : t < maxCells

/-- **At the zero's error path** (10497): `Mid` at the machine after `get(k)`. -/
structure ZeroPre [Kraken.Labels] (c : OpCtx) (ac : Nat) (s : SegMem GPow) (m : MachineData) :
    Prop extends Mid c false ac s m

/-! ## The pieces' contracts -/

/-- **(a) `written(c)`**: from `back`'s entry (4567) under `BackPre` for `MUL`: `reads`' entry
(8895) if `c` is not written, at the machine `observe` leaves; else `written(a)`'s entry, 6275 if
`a` is in the first own range, 6287 if not; or a stop entry. -/
def ObsCSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ aa ab ac m, OpPre c → ArithFrame c → aa < maxCells → ab < maxCells → ac < maxCells →
    BackPre c false aa ab ac m → CountsFit 3 c.s →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8895) ∧ (c.s.observe ac).1.state ≠ .written ∧
          ReadsPre c false aa ab ac (c.s.observe ac).2 st.data) ∨
        (((st.pc = Host.addrOf (k + 6275) ∧ inRange (c.s.observe ac).2.seg.own.1 aa) ∨
            (st.pc = Host.addrOf (k + 6287) ∧ ¬ inRange (c.s.observe ac).2.seg.own.1 aa)) ∧
          (c.s.observe ac).1.state = .written ∧ ObsAPre c aa ab ac (c.s.observe ac).2 st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 4567)⟩

/-- **(b, c) `written(a)`, `written(b)`**: from 6275 (`a` in the first own range) or 6287 (not)
under `ObsAPre`: `reads`' entry if both or neither are written, at the machine they leave;
`get(k)`'s entry (7713) if exactly one is; or a stop entry. -/
def ObsABSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ aa ab ac s m (e : Nat), OpPre c → ArithFrame c → SegMem.SameRanges c.s s → Room ρ s 2 1 → ObsAPre c aa ab ac s m →
    (e = 6275 ∧ inRange s.seg.own.1 aa ∨ e = 6287 ∧ ¬ inRange s.seg.own.1 aa) →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8895) ∧ hasA s aa = hasB s aa ab ∧
          ReadsPre c false aa ab ac (obsAB s aa ab) st.data) ∨
        (st.pc = Host.addrOf (k + 7713) ∧ hasA s aa ≠ hasB s aa ab ∧
          KPre c aa ab ac (obsAB s aa ab) (hasA s aa) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + e)⟩

/-- **(d) `get(k)`, the zero test, `get(c)`**: from 7713 under `KPre`: the zero's error path
(10497) if `k`'s word is zero, at the machine `get(k)` leaves; else the quotient's entry (8641)
with `k`'s and `c`'s words, at the machine `get(c)` leaves; or a stop entry. -/
def GetSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ aa ab ac s ha m, OpPre c → ArithFrame c → SegMem.SameRanges c.s s → Room ρ s 2 1 → KPre c aa ab ac s ha m →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 10497) ∧ (s.observe (cellK ha aa ab)).1.word = 0 ∧
          ZeroPre c ac (s.observe (cellK ha aa ab)).2 st.data) ∨
        (st.pc = Host.addrOf (k + 8641) ∧ (s.observe (cellK ha aa ab)).1.word ≠ 0 ∧
          InvPre c aa ab ac ((s.observe (cellK ha aa ab)).2.observe ac).2 ha
            (s.observe (cellK ha aa ab)).1.word ((s.observe (cellK ha aa ab)).2.observe ac).1.word
            st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7713)⟩

/-- **(e) the quotient** `c · k⁻¹` (`F64::inv` at 8727 and the inlined products): from 8641 under
`InvPre`: `put`'s entry (8805) with the quotient and the cell `t`, or a stop entry. -/
def InvSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ aa ab ac s ha vk vc m, OpPre c → ArithFrame c → SegMem.SameRanges c.s s → vk ≠ 0 → InvPre c aa ab ac s ha vk vc m →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8805) ∧
          BPutPre c aa ab ac s (cellT ha aa ab) (vc * vk⁻¹) st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 8641)⟩

/-- **(f) `put(t, v)`** (inlined: `ensure`, the slot, the store or the conflict, `Event::Put`,
`spread` at 9570): from 8805 under `BPutPre`: `reads`' entry (8895) at `s.put t v`, or a stop
entry. -/
def PutBSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ aa ab ac s t v m, OpPre c → ArithFrame c → SegMem.SameRanges c.s s → Room ρ s 1 1 → BPutPre c aa ab ac s t v m →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8895) ∧ ReadsPre c false aa ab ac (s.put t v) st.data) ∨
          ρ.Stp st)
      ⟨m, Host.addrOf (k + 8805)⟩

/-- **(g) the zero's error** (`ExecError::new` at 10504 with `BackSolveThroughZero`'s tag `4`):
from 10497 under `ZeroPre`: the back-solve's error exit (9807) with the fault, or a stop entry. -/
def ZeroSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ ac s m, OpPre c → ArithFrame c → SegMem.SameRanges c.s s → Room ρ s 1 1 → ZeroPre c ac s m →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 9807) ∧
          OpErrOut c (fw c) (faultTag .backSolveThroughZero) 9807 st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 10497)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
