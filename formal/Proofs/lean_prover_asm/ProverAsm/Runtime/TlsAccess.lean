module

public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Bytes
public import Elf.X64.Sym.Lemmas
public import Bridge.ProverAsm.Statement.Runtime.Libc
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# The thread-local accesses on the assembly-level host

`tlsAccesses_of_call`: where the code calls `__tls_get_addr` through its procedure linkage table
entry (`PltJmp`) and `__tls_get_addr` meets its contract (`TlsGetAddrSpec`, the thread's block at
`tb`), every thread-local access of the program (`tlsPair`) meets `TlsAccessSpec`, with each
thread-local at `tb` plus its `@DTPOFF` operand (`TlsAccesses`). The access's `tls_index` has the
offset `0` (`TlsIndexAt`), so `__tls_get_addr` returns `tb`; its GOT slot holds it by the runtime's
precondition (`GotSlots`).

- `lea_step`: `leaq ld(%rip), %rdi` sets RDI to `ld`'s address;
- `call_step`: `callq l` pushes the return address (`pushRet`) and goes to `l`;
- `loadInt_storeInt_self`: the pushed word reads back;
- `RtPost.of_call`: the runtime's postcondition of a call, from the state after the push, holds
  from the state before it with 8 more bytes of stack.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Runtime

public section

/-- The 8 bytes of a word stored at `A` read back as the word. -/
theorem loadInt_storeInt_self (d : DataMem) (A x : BitVec 64) :
    Mem.loadInt (Mem.storeInt d A 8 x.toInt) A 8 = some (x.toNat : Int) := by
  rw [loadInt_of_get? _ A 8 (byteOf x) fun i hi ↦ ?_]
  · have h := ofBytes_byteOf x 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, Nat.mod_eq_of_lt x.isLt]
  · rw [get?_storeInt _ A _ 8 _ (by decide), BitVec.add_comm A, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide))]
    split
    · simpa using toBytes_setWidth x 8 i hi
    · exact absurd hi ‹_›

/-- A store of 8 bytes at `A` keeps every byte that was data memory. -/
theorem kept_storeInt (d : DataMem) (A : BitVec 64) (v : Int) : Kept d (Mem.storeInt d A 8 v) :=
  fun q hq ↦ by
    rw [get?_storeInt _ A q 8 v (by decide)]
    split
    · rename_i h
      rw [toBytes_getElem? 8 v _ h]
      rfl
    · exact hq

/-- A store of 8 bytes at `A` changes no byte outside them. -/
theorem sameOutside_storeInt (d : DataMem) (A : BitVec 64) (v : Int) :
    SameOutside d (Mem.storeInt d A 8 v) (InRange A 8) := fun q hq ↦ by
  rw [get?_storeInt _ A q 8 v (by decide)]
  split
  · exact absurd ‹_› hq
  · rfl

/-- **The runtime's postcondition across a call's push**: the call's, from the state `m1` after the
push of the return address (RSP 8 lower, memory changed only in the 8 bytes below the old RSP),
holds for the state `m` before it, with 8 more bytes of scratch stack. -/
theorem RtPost.of_call [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {G : BitVec 64 → Prop} {m m1 m' : MachineData} (h : RtPost rt S σ σ' G m1 m')
    (hsv : Saved m m1) (_hS : S + 8 ≤ (rspOf m).toNat) (hr : rspOf m1 = rspOf m - 8#64)
    (hw : SameOutside m.dmem m1.dmem (InRange (rspOf m - 8#64) 8)) :
    RtPost rt (S + 8) σ σ' G m m' := by
  obtain ⟨hs, hinv, hla, hso, hown, hgs⟩ := h
  have hnone : ∀ p, (m1.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hp ↦ by
    cases e : m.dmem.get? p with
    | none => rfl
    | some v =>
      have := hsv.2 p (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none] at hp
      rw [hp] at this
      exact absurd this (by decide)
  refine ⟨⟨fun r hr' ↦ (hs.1 r hr').trans (hsv.1 r hr'), fun p hp ↦ hs.2 _ (hsv.2 _ hp)⟩, hinv, hla,
    fun p hp ↦ ?_, fun p hp ↦ ?_, hgs⟩
  · have hpn : ¬ InRange (rspOf m - 8#64) 8 p := fun h ↦ hp (.inr (.inl (by
      unfold InRange at h
      unfold scratch InRange
      generalize rspOf m = r at *
      bv_omega)))
    have hm1 : m1.dmem.get? p = m.dmem.get? p := hw p hpn
    refine (hso p fun h ↦ ?_).trans hm1
    rcases h with h | h | h | h
    · exact hp (.inl h)
    · refine hp (.inr (.inl ?_))
      unfold scratch InRange at h ⊢
      rw [hr] at h
      generalize rspOf m = r at *
      bv_omega
    · exact hp (.inr (.inr (.inl h)))
    · exact hp (.inr (.inr (.inr (hnone p h))))
  · rcases hown p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (hnone p h1))
    · exact .inr (.inr h1)

/-- `a + (b - a)` is `b` in `Int64`. -/
theorem int64_add_sub_cancel (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The state after a call's push of the return address `ret`: RSP 8 lower, `ret` in the 8 bytes
there. -/
def pushRet (m : MachineData) (ret : Int64) : MachineData :=
  { m with
    regs := m.regs.set64 .rsp (rspOf m - 8#64)
    dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 ret.toBitVec.toInt }

theorem rspOf_pushRet (m : MachineData) (ret : Int64) : rspOf (pushRet m ret) = rspOf m - 8#64 :=
  show (m.regs.set64 .rsp (rspOf m - 8#64)).get64 .rsp = _ from get64_set64_self _ _ _

theorem retOf_pushRet (m : MachineData) (ret : Int64) : retOf (pushRet m ret) = ret := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  rw [rspOf_pushRet]
  exact loadInt_storeInt_self _ _ _

/-- A RIP-relative operand `b - .` at the next instruction's address `a` is `b`. -/
theorem rip_label (a b : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (a.toInt + 0 + (b - a).toInt)) = b.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, Int64.toBitVec_sub, BitVec.add_comm,
    BitVec.sub_add_cancel]

variable [Host]

/-- **`leaq ld(%rip), %rdi`**, a directive of the program at `k`: RDI becomes `ld`'s address. -/
theorem lea_step {k : Nat} {ld : Label} {p : Program}
    (hdp : (Kraken.Directive.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })) ::
        p).IsInfixAt Host.prog k) (m : MachineData) :
    Eventually (step1 Host.exe)
      (fun st ↦ st = ⟨{ m with regs := m.regs.set64 .rdi (Kraken.label! ld).toBitVec },
        Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hdp
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setReg, Reg64s.set, AddrExpr.interp, ConstExpr.interp!]
  exact congrArg (fun v ↦ (⟨{ m with regs := m.regs.set64 .rdi v }, Host.addrOf (k + 1)⟩ :
    MachineState)) (rip_label _ _)

/-- **`callq l`**, a directive of the program at `k`, the 8 bytes below RSP data memory: the
return address, the next directive's, pushed (`pushRet`), and the machine at `l`. -/
theorem call_step {k : Nat} {l : Label} {p : Program}
    (hdp : (Kraken.Directive.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label l) .after_current_instruction)))) :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe)
      (fun st ↦ st = ⟨pushRet m (Host.addrOf (k + 1)), Kraken.label! l⟩) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hdp
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    Kraken.Effects.All, ConstExpr.interp!]
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? m.dmem _ 8 hmap)
  have hb : Width.W64.bytesv = 8#64 := rfl
  simp only [hb]
  rw [show rspOf m = m.regs.get64 .rsp from rfl] at hy
  simp only [Width.bytes, hy, Kraken.Effects.All, int64_add_sub_cancel, Int64.ofBitVec_toBitVec]
  rfl

/-- **A thread-local access through `__tls_get_addr`'s procedure linkage table entry**: on the
assembly-level host, `__tls_get_addr`'s contract (the thread's block at `tb`) and its entry
(`PltJmp`) make every thread-local access meet `TlsAccessSpec`, with each thread-local at `tb`
plus its `@DTPOFF` operand: the access's `tls_index` has the offset `0`, and its slot holds
`__tls_get_addr` by the runtime's precondition. -/
theorem tlsAccesses_of_call {rt : Runtime} {S : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr") :
    TlsAccesses rt S (fun d ↦ tb + tlsOff d) := by
  intro k ld hk σ m hpre hdf hidx hoff
  have hinf : (tlsPair ld).IsInfixAt Host.prog k := hk ▸ List.take_prefix 2 _
  unfold tlsPair at hinf
  have hcall := hinf.cons.2
  obtain ⟨hS, -, hmap⟩ := hpre.1
  -- the 8 bytes below RSP: data memory, and the access's stack
  have hstk : ∀ i < 8, (m.dmem.get? (rspOf m - 8#64 + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have h := hmap (S + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S + i) =
        rspOf m - 8#64 + BitVec.ofNat 64 i by
      generalize rspOf m = x
      bv_omega] at h
  have hin : ∀ q, InRange (rspOf m - 8#64) 8 q → scratchRet m (S + 8) q := fun q hq ↦ by
    unfold InRange at hq
    unfold scratchRet InRange
    revert hS hq
    generalize rspOf m = x
    intro hS hq
    bv_omega
  refine (lea_step hinf m).bind fun st1 e1 ↦ ?_
  subst e1
  generalize hA : (Kraken.label! ld).toBitVec = A at hidx hoff ⊢
  have hr1 : rspOf { m with regs := m.regs.set64 .rdi A } = rspOf m :=
    show (m.regs.set64 .rdi A).get64 .rsp = m.regs.get64 .rsp from get64_set64_ne _ _ (by decide)
  refine (call_step hcall (by rw [hr1]; exact hstk)).bind fun st2 e2 ↦ ?_
  subst e2
  have hk2 : Kept m.dmem (pushRet { m with regs := m.regs.set64 .rdi A } (Host.addrOf (k + 1 + 1))).dmem :=
    kept_storeInt _ _ _
  have hw2 : SameOutside m.dmem (pushRet { m with regs := m.regs.set64 .rdi A } (Host.addrOf (k + 1 + 1))).dmem
      (InRange (rspOf m - 8#64) 8) := by
    rw [← hr1]
    exact sameOutside_storeInt _ _ _
  have hr2 : rspOf (pushRet { m with regs := m.regs.set64 .rdi A } (Host.addrOf (k + 1 + 1))) =
      rspOf m - 8#64 := by
    rw [rspOf_pushRet, hr1]
  generalize hm2 : pushRet { m with regs := m.regs.set64 .rdi A } (Host.addrOf (k + 1 + 1)) = m2
    at hk2 hw2 hr2 ⊢
  have hrdi : reg m2 .rdi = A := by
    rw [← hm2]
    show ((m.regs.set64 .rdi A).set64 .rsp _).get64 .rdi = A
    rw [get64_set64_ne _ _ (by decide), get64_set64_self]
  have hsv : Saved m m2 := ⟨fun q hq ↦ by
      rw [← hm2]
      show ((m.regs.set64 .rdi A).set64 .rsp _).get64 q = _
      rw [get64_set64_ne _ _ (fun h ↦ by subst h; exact absurd hq (by decide)),
        get64_set64_ne _ _ (fun h ↦ by subst h; exact absurd hq (by decide))], hk2⟩
  have hdf2 : m2.df = false := by rw [← hm2]; exact hdf
  have hret : retOf m2 = Host.addrOf (k + 2) := by rw [← hm2, retOf_pushRet]
  have hpre2 : RtPre rt S σ m2 := RtPre.of_push (j := 8) hpre hr2 hk2 hw2
  have hagree : ∀ i < 16,
      m2.dmem.get? (A + BitVec.ofNat 64 i) = m.dmem.get? (A + BitVec.ofNat 64 i) :=
    fun i hi ↦ hw2 _ fun h ↦ hoff i hi (hin _ h)
  have hword : wordOf m2.dmem (A + 8#64) 8 = 0 := by
    refine (WordAt.of_agree hidx.2.2 fun j hj ↦ ?_).2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hagree (8 + j) (by omega)
  refine (Spec.apply (s := ⟨m2, Kraken.label! "__tls_get_addr@PLT"⟩)
    (TlsGetAddrSpec.pltHole htls hplt σ) rfl
    ⟨hpre2, by rw [hrdi]; exact fun i hi ↦ hk2 _ (hidx.1 i hi), by rw [hrdi]; exact hidx.2.1,
      hdf2⟩).mono fun st ⟨hpc, hrsp, ⟨σ', hpost, hlive, hrax, hhole⟩, hdf'⟩ ↦ ?_
  refine ⟨hpc.trans hret, by rw [hrsp, hr2, BitVec.sub_add_cancel], hdf',
    ⟨σ', RtPost.of_call hpost hsv hS hr2 hw2, hlive⟩, fun q hq hn ↦ hhole q hq ?_, fun d ↦ ?_⟩
  · rw [hw2 q fun h ↦ ?_]
    · exact hn
    · have := hstk _ h
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at this
      exact absurd this (by decide)
  · rw [hrax, hrdi, hword]
    simp

end

end ProverAsm.Runtime
