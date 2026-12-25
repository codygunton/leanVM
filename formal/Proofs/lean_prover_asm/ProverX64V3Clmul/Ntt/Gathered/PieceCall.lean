module

public import ProverX64V3Clmul.Ntt.Gathered.Rows
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import Elf.X64.Sym.Walk

/-!
# `GatheredPass::run`'s closure: one piece copied by `memcpy`

`CallGeo`: the frame at RSP `F` with the callee's `Sc` bytes below the return address, among the bytes `Stk` a
loop leaves unstated, and the pieces' bytes. `piece_call`: from a call of `memcpy` on piece `n`, the machine
returns with the first `n + 1` pieces copied (`Copied.succ`), the callee-saved registers kept.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

/-- **A call's bytes**: the callee's `Sc` bytes of stack and the return address, below RSP `F`. -/
def CallStk (F : BitVec 64) (Sc : Nat) (p : BitVec 64) : Prop := InRange (F - 8#64 - BitVec.ofNat 64 Sc) (Sc + 8) p

/-- The bytes a loop's calls and its spills at the offsets `sl` above RSP use. -/
def StkB (F : BitVec 64) (Sc : Nat) (sl : List Nat) (p : BitVec 64) : Prop :=
  CallStk F Sc p ∨ ∃ o ∈ sl, InRange (F + BitVec.ofNat 64 o) 8 p

/-- **The pieces and the call's stack**: the stack data memory, among `Stk`; each of the `N` pieces of `P` bytes
data memory that does not wrap around, at both ends. -/
structure CallGeo (F : BitVec 64) (Sc : Nat) (d0 : DataMem) (dst src : Nat → BitVec 64) (P N : Nat)
    (Stk : BitVec 64 → Prop) : Prop where
  room : Sc + 8 ≤ F.toNat
  stk : ∀ p, CallStk F Sc p → Stk p
  mapped : ∀ p, CallStk F Sc p → (d0.get? p).isSome
  pos : 0 < P
  lt : P < 2 ^ 64
  dmap : ∀ q < N, Mapped d0 (dst q) P
  smap : ∀ q < N, Mapped d0 (src q) P
  dnw : ∀ q < N, NoWrap (dst q) P
  snw : ∀ q < N, NoWrap (src q) P

end

public section

section
variable {F : BitVec 64} {Sc : Nat} {d0 : DataMem} {dst src : Nat → BitVec 64} {P N : Nat}
  {Stk : BitVec 64 → Prop}

theorem CallGeo.nums (h : CallGeo F Sc d0 dst src P N Stk) : (F - 8#64).toNat = F.toNat - 8 ∧
    (F - 8#64 - BitVec.ofNat 64 Sc).toNat = F.toNat - 8 - Sc := by
  have h1 := h.room; have h2 := F.isLt
  have e : (F - 8#64).toNat = F.toNat - 8 := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨e, ?_⟩
  have hSc : Sc % 2 ^ 64 = Sc := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, hSc]
  omega

theorem CallGeo.stk_iff (h : CallGeo F Sc d0 dst src P N Stk) {p : BitVec 64} :
    CallStk F Sc p ↔ F.toNat - 8 - Sc ≤ p.toNat ∧ p.toNat < F.toNat := by
  have h1 := h.room; have h2 := F.isLt; have h3 := h.nums.2
  unfold CallStk
  rw [NativeRustcX64.Sym.inRange_iff (by omega)]
  omega

variable [Host] {k : Nat}

/-- **A piece copied by `memcpy`.** -/
theorem piece_call (hcpy : MemcpySpec Sc) (hA : Pieces dst src P N Stk) (hG : CallGeo F Sc d0 dst src P N Stk)
    {n : Nat} (hn : n < N) {st1 : MachineState} (hC : Copied d0 dst src P Stk n st1.data.dmem) {i : Nat}
    (hpc : st1.pc = Kraken.Labels.label! "memcpy") (hret : retOf st1.data = Host.addrOf (k + i))
    (hrdi : reg st1.data .rdi = dst n) (hrsi : reg st1.data .rsi = src n)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 P) (hrsp : rspOf st1.data = F - 8#64) (hdf : st1.data.df = false)
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → rspOf st2.data = F →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → st2.data.df = false →
      Copied d0 dst src P Stk (n + 1) st2.data.dmem → Kept st1.data.dmem st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange (dst n) P p ∨ CallStk F Sc p) →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 := by
  obtain ⟨e8, eS⟩ := hG.nums
  have hroom := hG.room; have hFlt := F.isLt; have hP := hG.pos
  have hcnt : (reg st1.data .rdx).toNat = P := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hG.lt]
  have hbyte : ∀ j < 8, CallStk F Sc (F - 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hG.stk_iff, toNat_add_ofNat _ _ (by omega), e8]; omega
  have hstk : StackOk st1.data Sc := by
    refine ⟨by rw [hrsp, e8]; omega, by rw [hrsp, e8]; omega, fun j hj ↦ hC.kept _ (hG.mapped _ ?_)⟩
    rw [hrsp]
    exact inRange_add' hj
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data Sc ∧ st1.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrsp, e8]; omega, fun j hj ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, hdf⟩
    · rw [hrsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hC.kept _ (hG.mapped _ (hbyte j (by omega)))
    · rw [hrdi, hcnt]; exact fun j hj ↦ hC.kept _ (hG.dmap n hn j hj)
    · rw [hrsi, hcnt]; exact fun j hj ↦ hC.kept _ (hG.smap n hn j hj)
    · rw [hrdi, hcnt]; exact hG.dnw n hn
    · rw [hrsi, hcnt]; exact hG.snw n hn
    · rw [hrdi, hrsi, hcnt]
      exact apart_of_ne hP hP fun a ha b hb e ↦ hA.src_dst n hn n hn b hb (e ▸ inRange_add' ha)
    · rw [hrdi, hcnt, hrsp]
      exact apart_of_ne hP (by decide) fun a ha b hb e ↦ hA.dst_stk n hn a ha (e ▸ hG.stk _ (hbyte b hb))
  refine call_leaf (env := Env.ofMachine st1.data []) (i := i) ⟨hpc, hret⟩ hcpy hpre fun st2 hpc2 hrsp2 hQ ↦ ?_
  obtain ⟨⟨⟨dd, ⟨-, hcopyd, hsamed, hsaved⟩, hscr⟩, hkept2⟩, hdf2⟩ := hQ
  rw [hrdi, hrsi, hcnt] at hcopyd
  rw [hrdi, hcnt] at hsamed
  have hscr' : SameOutside dd st2.data.dmem (CallStk F Sc) := fun p hp ↦ hscr p fun h ↦ hp (by
    unfold scratch at h
    rw [hrsp, NativeRustcX64.Sym.inRange_iff (by omega), eS] at h
    rw [hG.stk_iff]; omega)
  have hall : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange (dst n) P p ∨ CallStk F Sc p) :=
    fun p hp ↦ (hscr' p fun h ↦ hp (.inr h)).trans (hsamed p fun h ↦ hp (.inl h))
  refine cont st2 hpc2 (hrsp2.trans (by rw [hrsp, BitVec.sub_add_cancel])) (fun r hr ↦ hsaved.1 r hr) hdf2
    (hC.succ hA hn (fun j hj ↦ ?_) (fun p hp ↦ hall p fun h ↦ hp (h.imp_right (hG.stk p))) hkept2) hkept2 hall
  have hl : j < (NativeRustcX64.bytesOf st1.data.dmem (src n) P).length := by
    simpa [NativeRustcX64.bytesOf] using hj
  rw [hscr' _ fun h ↦ hA.dst_stk n hn j hj (hG.stk _ h), hcopyd j hl]
  have hm := hC.kept _ (hG.smap n hn j hj)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hv, Option.getD_some]

end

end

end ProverX64V3Clmul.Ntt.Gathered
