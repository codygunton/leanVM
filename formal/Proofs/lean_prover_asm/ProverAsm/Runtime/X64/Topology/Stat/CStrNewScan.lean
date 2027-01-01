module

public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `CString::new`: the search for a zero byte

`scan`: from directive `24`, the bytes' address in R13 and their number in R14, the code reaches `70`, no zero byte, or
`80` or `82`, one found, with memory and the other registers as they were. Which it is does not matter to the contract.

`At` is where the search is, `μ` a bound on what is left.

## The walks

They read the caller's bytes only (`roS`). The cuts: `33`, up to an address that is a multiple of `8`; `39`, the
constants; `44`, 16 bytes at a time, the first ones without a comparison; `57`, the rest, and `64`, byte by byte.
-/

namespace ProverAsm.Runtime.Topo.Stat.CStrNew

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.CStringNew (code jumpTargets)

@[expose] public section

/-- The byte at `r13 + x`. -/
def byteS : SState := roS [1] [] [] [((.bin .add .W64 (.reg .r13) (.reg .rcx)), 0, 0)] []

/-- The constant, aligned. -/
def constS : SState := roS [16] [(cstrNewPool, 0)] [((.bin .and .W64 (.ptr 0 0) (.lit 15)), 1)] [] []

/-- 16 bytes, the constant in `xmm0`. -/
def vecS : SState := roS [16] [] [] [((.bin .add .W64 (.reg .r13) (.reg .rax)), 0, 0)] [.mm0]

end

set_option Elab.async false

sym_walk w24 := run code jumpTargets [33, 39] 24 (roS [] [] [] [] [])
sym_walk w33 := run code jumpTargets [33, 39, 82] 33 byteS
sym_walk w39 := run code jumpTargets [44] 39 constS
sym_walk w44 := run code jumpTargets [44, 57] 44 vecS
sym_walk w57 := run code jumpTargets [64, 70] 57 (roS [] [] [] [] [])
sym_walk w64 := run code jumpTargets [64, 70, 80] 64 byteS

@[expose] public section

/-- The constant's address. -/
abbrev poolA [Kraken.Labels] : BitVec 64 := (Kraken.label! cstrNewPool).toBitVec

/-- The registers the search changes. -/
def scanCl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r13]

/-- **What the search starts from**: `n` bytes at `p`, readable, and the constant. -/
structure Ctx [Kraken.Labels] (p : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  hn : (reg m .r14).toNat = n
  rd : Rd m.dmem p n
  cs : Rd m.dmem poolA 16
  al : poolA.toNat % 16 = 0
  h23 : 23 ≤ n

/-- Where the search is. -/
def At [Host] (k : Nat) (p : BitVec 64) (n μ : Nat) (st : MachineState) : Prop :=
  (∃ e, (reg st.data .rax).toNat = e ∧ (reg st.data .r13) = p ∧
    ((∃ i, i < e ∧ e ≤ 7 ∧ (reg st.data .rcx).toNat = i ∧ st.pc = Host.addrOf (k + 33) ∧ μ = 16 * n + 32 - i) ∨
      (e ≤ 7 ∧ st.pc = Host.addrOf (k + 39) ∧ μ = 16 * n + 20) ∨
      (e + 16 ≤ n ∧ (reg st.data .rdx).toNat = n - 16 ∧ st.pc = Host.addrOf (k + 44) ∧ μ = 16 * (n - e) + 4) ∨
      (e ≤ n ∧ st.pc = Host.addrOf (k + 57) ∧ μ = 16 * (n - e) + 3))) ∨
    ∃ e i, e + i < n ∧ (reg st.data .rcx).toNat = i ∧ (reg st.data .r13).toNat = p.toNat + e ∧
      (reg st.data .rdx).toNat = n - e ∧ st.pc = Host.addrOf (k + 64) ∧ μ = 16 * (n - e - i) + 2

/-- Where it ends. -/
def Done [Host] (k : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 70) ∨ st.pc = Host.addrOf (k + 80) ∨ st.pc = Host.addrOf (k + 82)

/-- After a step: only the search's registers changed, and it is done or further. -/
def Nx [Host] (k : Nat) (p : BitVec 64) (n μ : Nat) (st st' : MachineState) : Prop :=
  Kp scanCl st.data st'.data ∧ (Done k st' ∨ ∃ μ' < μ, At k p n μ' st')

end

public section

theorem Ctx.kp [Kraken.Labels] {p : BitVec 64} {n : Nat} {m m' : MachineData} (h : Ctx p n m) (hk : Kp scanCl m m') :
    Ctx p n m' :=
  ⟨by rw [hk.regs .r14 rfl]; exact h.hn, by rw [hk.mem]; exact h.rd, by rw [hk.mem]; exact h.cs, h.al, h.h23⟩

theorem Ctx.lt [Kraken.Labels] {p : BitVec 64} {n : Nat} {m : MachineData} (h : Ctx p n m) :
    n < 2 ^ 64 ∧ p.toNat + n ≤ 2 ^ 64 := ⟨h.hn ▸ (reg m .r14).isLt, h.rd.2⟩

section
variable [Host] {k n : Nat} {p : BitVec 64} {st : MachineState}

/-- **The start.** -/
theorem start (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h13 : reg st.data .r13 = p)
    (hpc : st.pc = Host.addrOf (k + 24)) : Eventually (step1 Host.exe) (Nx k p n (16 * n + 33) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have h23 := h.h23
  refine ro_walk hp w24 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩
  · -- up to a multiple of `8`
    have e3 := hr .rax (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.reg .r13) (.lit 7))
      (.lit 18446744073709551608)) (.reg .r13)) rfl
    have e4 := hr .rcx (.lit 0) rfl
    have e5 : reg st'.data .r13 = p := (hr .r13 (.reg .r13) rfl).trans h13
    evals at e3 e4 hc
    rw [h13] at e3 hc
    have x3 : (reg st'.data .rax).toNat ≤ 7 := by rw [e3]; exact up8 (by omega) (by decide)
    have x4 : 0 < (reg st'.data .rax).toNat := by rw [e3]; exact sub_pos hc
    exact .done _ ⟨hk, .inr ⟨16 * n + 32 - 0, by omega, .inl ⟨_, rfl, e5,
      .inl ⟨0, x4, x3, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩⟩⟩
  · -- 16 bytes at a time at once
    have e3 := hr .rax (.lit 0) rfl
    have e5 : reg st'.data .r13 = p := (hr .r13 (.reg .r13) rfl).trans h13
    evals at e3
    exact .done _ ⟨hk, .inr ⟨16 * n + 20, by omega, .inl ⟨0, by rw [e3]; exact nlit (by omega), e5,
      .inr (.inl ⟨by omega, hs, rfl⟩)⟩⟩⟩

theorem step33 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e i : Nat} (he : (reg st.data .rax).toNat = e)
    (h13 : reg st.data .r13 = p) (hi : i < e) (he7 : e ≤ 7) (h3 : (reg st.data .rcx).toNat = i)
    (hpc : st.pc = Host.addrOf (k + 33)) : Eventually (step1 Host.exe) (Nx k p n (16 * n + 32 - i) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have h23 := h.h23
  refine ro_walk hp w33 (by decide +kernel) scanCl (by decide +kernel) hpc [(reg st.data .r13 + reg st.data .rcx, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := i) (by rw [h13, nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr (.inr hs))⟩, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      trivial⟩ <;>
    have x3 : (reg st'.data .rax).toNat = e := (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans he <;>
    have e5 : reg st'.data .r13 = p := (hr .r13 (.reg .r13) rfl).trans h13
  · have e4 := hr .rcx (.bin .add .W64 (.reg .rcx) (.lit 1)) rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), he, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * n + 32 - (i + 1), by omega, .inl ⟨e, x3, e5,
      .inl ⟨i + 1, by omega, he7, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * n + 20, by omega, .inl ⟨e, x3, e5, .inr (.inl ⟨he7, hs, rfl⟩)⟩⟩⟩

theorem step39 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e : Nat} (he : (reg st.data .rax).toNat = e)
    (h13 : reg st.data .r13 = p) (he7 : e ≤ 7) (hpc : st.pc = Host.addrOf (k + 39)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * n + 20) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have h23 := h.h23
  refine ro_walk hp w39 (by decide +kernel) scanCl (by decide +kernel) hpc [(poolA, 16)] ⟨rfl, trivial⟩ rfl
    ⟨h.cs, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨fun st' hr hc hs hk ↦ ?_, trivial⟩
  · -- the constant's alignment
    have h15 : ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval (roE st.data [(poolA, 16)])) =
        poolA &&& BitVec.ofNat 64 15 := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show (poolA + BitVec.ofInt 64 0) &&& _ = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    show ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval _).toNat < 1
    rw [h15, BitVec.toNat_and, nlit (by omega), show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := h.al
    omega
  · have e4 := hr .rdx (.bin .add .W64 (.reg .r14) (.lit 18446744073709551600)) rfl
    have hn := h.hn
    evals at e4
    exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 4, by omega, .inl ⟨e,
      (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans he, (hr .r13 (.reg .r13) rfl).trans h13,
      .inr (.inr (.inl ⟨by omega, by rw [e4, nneg16 (by omega), hn], hs, rfl⟩))⟩⟩⟩

theorem step44 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e : Nat} (he : (reg st.data .rax).toNat = e)
    (h13 : reg st.data .r13 = p) (hle : e + 16 ≤ n) (h3 : (reg st.data .rdx).toNat = n - 16)
    (hpc : st.pc = Host.addrOf (k + 44)) : Eventually (step1 Host.exe) (Nx k p n (16 * (n - e) + 4) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  refine ro_walk hp w44 (by decide +kernel) scanCl (by decide +kernel) hpc [(reg st.data .r13 + reg st.data .rax, 16)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e) (by rw [h13, nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have e5 : reg st'.data .r13 = p := (hr .r13 (.reg .r13) rfl).trans h13
  · exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 3, by omega, .inl ⟨e,
      (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans he, e5, .inr (.inr (.inr ⟨by omega, hs, rfl⟩))⟩⟩⟩
  all_goals
    have x0 : (BitVec.ofNat 64 16 + reg st.data .rax).toNat = e + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    have e3 := hr .rax (.bin .add .W64 (.lit 16) (.reg .rax)) rfl
    have c1 := hc.1
    evals at e3 c1
  · rw [x0, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - (e + 16)) + 4, by omega, .inl ⟨e + 16, by rw [e3]; exact x0, e5,
      .inr (.inr (.inl ⟨by omega, (congrArg BitVec.toNat (hr .rdx (.reg .rdx) rfl)).trans h3, hs, rfl⟩))⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n - (e + 16)) + 3, by omega, .inl ⟨e + 16, by rw [e3]; exact x0, e5,
      .inr (.inr (.inr ⟨by omega, hs, rfl⟩))⟩⟩⟩

theorem step57 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e : Nat} (he : (reg st.data .rax).toNat = e)
    (h13 : reg st.data .r13 = p) (hle : e ≤ n) (hpc : st.pc = Host.addrOf (k + 57)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * (n - e) + 3) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hn := h.hn
  refine ro_walk hp w57 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have e1 := hr .r13 (.bin .add .W64 (.reg .rax) (.reg .r13)) rfl
  have e2 := hr .rdx (.bin .sub .W64 (.reg .r14) (.reg .rax)) rfl
  have e3 := hr .rcx (.lit 0) rfl
  have c1 := hc.1
  evals at e1 e2 e3 c1
  rw [hn, he] at c1
  have hb := congrArg BitVec.toNat h13
  exact .done _ ⟨hk, .inr ⟨16 * (n - e - 0) + 2, by omega, .inr ⟨e, 0, by omega, by rw [e3]; exact nlit (by omega),
    by rw [e1, nadd (by omega)]; omega, by rw [e2, nsub (by omega)]; omega, hs, rfl⟩⟩⟩

theorem step64 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e i : Nat} (hi : e + i < n)
    (h3 : (reg st.data .rcx).toNat = i) (h4 : (reg st.data .r13).toNat = p.toNat + e)
    (h5 : (reg st.data .rdx).toNat = n - e) (hpc : st.pc = Host.addrOf (k + 64)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * (n - e - i) + 2) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  refine ro_walk hp w64 (by decide +kernel) scanCl (by decide +kernel) hpc [(reg st.data .r13 + reg st.data .rcx, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr (.inl hs))⟩, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩, trivial⟩
  have e4 := hr .rcx (.bin .add .W64 (.reg .rcx) (.lit 1)) rfl
  have c1 := hc.1
  evals at e4 c1
  rw [ninc (by omega), h5, h3] at c1
  exact .done _ ⟨hk, .inr ⟨16 * (n - e - (i + 1)) + 2, by omega, .inr ⟨e, i + 1, by omega,
    by rw [e4, ninc (by omega), h3], (congrArg BitVec.toNat (hr .r13 (.reg .r13) rfl)).trans h4,
    (congrArg BitVec.toNat (hr .rdx (.reg .rdx) rfl)).trans h5, hs, rfl⟩⟩⟩

/-- **One step of the search.** -/
theorem step (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {μ : Nat} (ha : At k p n μ st) :
    Eventually (step1 Host.exe) (Nx k p n μ st) st := by
  rcases ha with ⟨e, he, h13, ⟨i, hi, he7, h3, hpc, rfl⟩ | ⟨he7, hpc, rfl⟩ | ⟨hle, h3, hpc, rfl⟩ | ⟨hle, hpc, rfl⟩⟩ |
    ⟨e, i, hi, h3, h4, h5, hpc, rfl⟩
  · exact step33 hp h he h13 hi he7 h3 hpc
  · exact step39 hp h he h13 he7 hpc
  · exact step44 hp h he h13 hle h3 hpc
  · exact step57 hp h he h13 hle hpc
  · exact step64 hp h hi h3 h4 h5 hpc

/-- **The search ends**, with memory as it was. -/
theorem scan (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h13 : reg st.data .r13 = p)
    (hpc : st.pc = Host.addrOf (k + 24)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp scanCl st.data st'.data ∧ Done k st') st := by
  refine Eventually.bind (start hp h h13 hpc) fun s1 ⟨hk1, h1⟩ ↦ ?_
  rcases h1 with h1 | ⟨μ, -, h1⟩
  · exact .done _ ⟨hk1, h1⟩
  exact loop (fun μ s ↦ Kp scanCl st.data s.data ∧ At k p n μ s)
    (fun μ s hs ↦ (step hp (h.kp hs.1) hs.2).mono fun s' h' ↦
      h'.2.imp (fun hd ↦ ⟨hs.1.trans h'.1, hd⟩) fun ⟨μ', hμ, ha⟩ ↦ ⟨μ', hμ, hs.1.trans h'.1, ha⟩) ⟨hk1, h1⟩

#guard_axioms scan

end

end

end ProverAsm.Runtime.Topo.Stat.CStrNew
