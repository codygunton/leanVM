module

public import ProverX64V3Clmul.Execute.Links.Env
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmpty
public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# `link` (x86-64): the links' probe on the machine

`group_loop`: from a group of the probe (`grp`) for the key `c` in the table `t` (its control bytes
at RAX, the mask in RCX), RSI the position before the mask and RDX the stride, the machine reaches
the hit at `RawTable.probe`'s bucket, `bR` its end, or the miss where `probe` finds nothing. Memory,
RSP, R14 and the registers of `Lay.pk` are kept. The probe ends because a group of the sequence holds
an `EMPTY` byte. As `Mem::spread`'s (`WalkMem.Callee.Spread.Probe`), for any copy `L`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

open ProverAsm.Runtime (WordAt)

open ProverAsm.Model.Segments (RawTable foldHash h2)

open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none bitInv_start
  ctz_spec load0_eval wordAt_lt and_mask_mod)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

@[expose] public section

/-- **The probe's facts at `st`**, the frame at `F`, `self` at `a`: RSP, R14; RAX the control bytes,
RCX the mask, `kR` the key `c`, XMM0's bytes its `h2`, XMM1's all ones; the control bytes in memory,
each group off the frame and `self`; a full bucket's key in memory, off them; a group's full byte
names a full bucket. -/
structure ProbeAt (L : Lay) (F a ctrl : BitVec 64) (t : RawTable (List Nat)) (c : Nat)
    (st : MachineData) : Prop where
  base : Base F a L.sz st.dmem
  rsp : rspOf st = F + 8#64
  r14 : reg st .r14 = a
  rax : reg st .rax = ctrl
  rcx : reg st .rcx = BitVec.ofNat 64 t.mask
  key : (reg st L.kR).toNat % 2 ^ 32 = c
  h2 : H2At (st.zmms.get512 .mm0) (h2 (foldHash c)).toNat
  ones : H2At (st.zmms.get512 .mm1) 0xFF
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off F a L.sz st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  keyR : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 →
    Off F a L.sz st.dmem (linkBucket ctrl I) 32 ∧ WordAt st.dmem (linkBucket ctrl I) 4 (t.key I)
  fullOf : ∀ pos ≤ t.mask, ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 →
    (t.ctrl ((pos + j) &&& t.mask)).toNat < 0x80
  maskLt : t.mask < 2 ^ 64

end

public section

variable {L : Lay} {F a ctrl : BitVec 64} {t : RawTable (List Nat)} {c : Nat} {st0 st : MachineData}

/-! ## A group of `probe` -/

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}

end

end ProverX64V3Clmul.Execute.Links
