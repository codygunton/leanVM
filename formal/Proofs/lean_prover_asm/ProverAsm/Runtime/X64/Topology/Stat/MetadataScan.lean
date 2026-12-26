module

public import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `metadata`: the search for a zero byte

`scan`: from directive `16`, the `n` bytes of the path and a zero byte at `p`, 592 bytes below RBP, the code reaches
`84`, the first zero byte is the last one, or `104`, with memory and the other registers as they were. Which it is does
not matter to the contract: the string that `84` hands on ends in the zero byte that the code stored.

## The walks

They read the frame's copy only (`roS`). The cuts: `21`, fewer than 15 bytes, byte by byte; `56`, up to an address that
is a multiple of `8`; `35`, the constants; `39`, 16 bytes at a time; `65`, the rest, and `72`, byte by byte.
-/

namespace ProverAsm.Runtime.Topo.Stat.Metadata

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.FsMetadata (code jumpTargets)

@[expose] public section

/-- The 16-byte constant. -/
def pool : Label := ".LCPI859_0"

/-- The copy's byte at `x`. -/
def atS (x : Reg64) : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rbp) (.reg x)) (.lit 18446744073709551024)

/-- A byte of the copy at `x`. -/
def byteS : SState := roS [1] [] [] [(atS .rdx, 0, 0)] []

/-- A byte of the rest. -/
def restS : SState := roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rdx)), 0, 0)] []

/-- The constant, aligned. -/
def constS : SState := roS [16] [(pool, 0)] [((.bin .and .W64 (.ptr 0 0) (.lit 15)), 1)] [] []

/-- 16 bytes, the constant in `xmm0`. The two loads are at different literals from RBP plus RCX, so that sum is the
alias. -/
def vecS : SState := roS [16] [] [] [((.bin .add .W64 (.reg .rbp) (.reg .rcx)), 0, 592)] [.mm0]

end

set_option Elab.async false

sym_walk w16 := run code jumpTargets [21, 35, 56] 16 (roS [] [] [] [] [])
sym_walk w21 := run code jumpTargets [21, 84, 104] 21 byteS
sym_walk w56 := run code jumpTargets [35, 56, 65, 84, 104] 56 byteS
sym_walk w35 := run code jumpTargets [39] 35 constS
sym_walk w39 := run code jumpTargets [39, 65] 39 vecS
sym_walk w65 := run code jumpTargets [72, 104] 65 (roS [] [] [] [] [])
sym_walk w72 := run code jumpTargets [72, 84, 104] 72 restS

@[expose] public section

/-- The constant's address. -/
abbrev poolA [Kraken.Labels] : BitVec 64 := (Kraken.label! pool).toBitVec

/-- The registers the search changes. -/
def scanCl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8]

/-- **What the search starts from**: the copy of `n` bytes and one more at `p`, and the constant. -/
structure Ctx [Kraken.Labels] (p : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  hbp : (reg m .rbp).toNat = p.toNat + 592
  h15 : reg m .r15 = p
  hn : (reg m .r14).toNat = n
  small : n < 384
  rd : Rd m.dmem p (n + 1)
  cs : Rd m.dmem poolA 16
  al : poolA.toNat % 16 = 0

/-- Where the search is. -/
def At [Host] (k : Nat) (p : BitVec 64) (n μ : Nat) (st : MachineState) : Prop :=
  ((reg st.data .rax).toNat = n + 1 ∧
    ((∃ i, i < n + 1 ∧ (reg st.data .rdx).toNat = i ∧ st.pc = Host.addrOf (k + 21) ∧ μ = n + 1 - i) ∨
      (15 ≤ n ∧ ∃ e, (reg st.data .rcx).toNat = e ∧
        ((∃ i, i < e ∧ e ≤ 7 ∧ (reg st.data .rdx).toNat = i ∧ st.pc = Host.addrOf (k + 56) ∧ μ = 16 * n + 60 - i) ∨
          (e + 15 ≤ n ∧ (reg st.data .rdx).toNat = n - 15 ∧ st.pc = Host.addrOf (k + 35) ∧
            μ = 16 * (n - e) + 30) ∨
          (e + 15 ≤ n ∧ (reg st.data .rdx).toNat = n - 15 ∧ st.pc = Host.addrOf (k + 39) ∧
            μ = 16 * (n - e) + 25) ∨
          (e ≤ n + 1 ∧ st.pc = Host.addrOf (k + 65) ∧ μ = 16 * (n + 1 - e) + 3))))) ∨
    ∃ e i, e + i < n + 1 ∧ (reg st.data .rdx).toNat = i ∧ (reg st.data .rcx).toNat = e ∧
      (reg st.data .rsi).toNat = p.toNat + e ∧ (reg st.data .rax).toNat = n + 1 - e ∧
      st.pc = Host.addrOf (k + 72) ∧ μ = 16 * (n + 1 - e - i) + 2

/-- Where it ends. -/
def Done [Host] (k : Nat) (st : MachineState) : Prop := st.pc = Host.addrOf (k + 84) ∨ st.pc = Host.addrOf (k + 104)

/-- After a step: only the search's registers changed, and it is done or further. -/
def Nx [Host] (k : Nat) (p : BitVec 64) (n μ : Nat) (st st' : MachineState) : Prop :=
  Kp scanCl st.data st'.data ∧ (Done k st' ∨ ∃ μ' < μ, At k p n μ' st')

end

public section

section
variable [Kraken.Labels] {p : BitVec 64} {n : Nat} {m m' : MachineData}

theorem Ctx.kp (h : Ctx p n m) (hk : Kp scanCl m m') : Ctx p n m' :=
  ⟨by rw [hk.regs .rbp rfl]; exact h.hbp, (hk.regs .r15 rfl).trans h.h15, by rw [hk.regs .r14 rfl]; exact h.hn,
    h.small, by rw [hk.mem]; exact h.rd, by rw [hk.mem]; exact h.cs, h.al⟩

theorem Ctx.lt (h : Ctx p n m) : p.toNat + 592 < 2 ^ 64 := h.hbp ▸ (reg m .rbp).isLt

/-- An address of the copy, as the code computes it from RBP. -/
theorem Ctx.adr (h : Ctx p n m) {x : BitVec 64} {i : Nat} (hx : x.toNat = i) (hi : i ≤ n) :
    (reg m .rbp + x + BitVec.ofNat 64 18446744073709551024).toNat = p.toNat + i := by
  have h1 := h.lt
  have h2 := h.rd.2
  have h3 := h.small
  have h4 := h.hbp
  have h5 : (reg m .rbp + x).toNat = p.toNat + 592 + i ∨ 2 ^ 64 ≤ p.toNat + 592 + i := by
    by_cases h6 : p.toNat + 592 + i < 2 ^ 64
    · exact .inl (by rw [nadd (by omega)]; omega)
    · exact .inr (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h4, hx]
  unfold NoWrap at h2
  omega

end

section
variable [Host] {k n : Nat} {p : BitVec 64} {st : MachineState}

omit [Host] in
/-- `592` is the displacement's opposite. -/
theorem add_592 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551024 + BitVec.ofInt 64 592 = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 18446744073709551024 + BitVec.ofInt 64 592 = 0#64 by decide,
    BitVec.add_zero]

/-- **The start.** -/
theorem start (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (hpc : st.pc = Host.addrOf (k + 16)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * n + 61) st) st := by
  have hlt := h.lt
  have hn := h.hn
  have hsm := h.small
  have h15 := h.h15
  refine ro_walk hp w16 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have e1 : (reg st'.data .rax).toNat = n + 1 := by
      (have e := hr .rax (.bin .add .W64 (.reg .r14) (.lit 1)) rfl
       evals at e
       rw [e, ninc (by omega), hn])
  · -- up to a multiple of `8`
    have e3 := hr .rcx (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.reg .rbp) (.lit 18446744073709551031))
      (.lit 18446744073709551608)) (.reg .r15)) rfl
    have e4 := hr .rdx (.lit 0) rfl
    evals at e3 e4 hc
    have e7 : reg st.data .rbp + BitVec.ofNat 64 18446744073709551031 = p + BitVec.ofNat 64 7 := by
      apply BitVec.eq_of_toNat_eq
      rw [nneg (N := 18446744073709551031) (j := 585) (by decide) (by decide) (by rw [h.hbp]; omega), h.hbp,
        nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]
      omega
    rw [e7, h15] at e3 hc
    rw [hn] at hc
    have x3 : (reg st'.data .rcx).toNat ≤ 7 := by rw [e3]; exact up8 (by omega) (by decide)
    have x4 : 0 < (reg st'.data .rcx).toNat := by rw [e3]; exact sub_pos hc.1
    have hbig : 15 ≤ n := by (try nums at hc); omega
    exact .done _ ⟨hk, .inr ⟨16 * n + 60 - 0, by omega, .inl ⟨e1, .inr ⟨hbig, _, rfl,
      .inl ⟨0, x4, x3, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩⟩⟩⟩
  · -- 16 bytes at a time at once
    have e3 := hr .rcx (.lit 0) rfl
    have e4 := hr .rdx (.bin .add .W64 (.reg .r14) (.lit 18446744073709551601)) rfl
    evals at e3 e4 hc
    rw [hn] at hc
    have hbig : 15 ≤ n := by (try nums at hc); omega
    exact .done _ ⟨hk, .inr ⟨16 * (n - 0) + 30, by omega, .inl ⟨e1, .inr ⟨hbig, 0, by rw [e3]; exact nlit (by omega),
      .inr (.inl ⟨by omega, by rw [e4, nneg (j := 15) (by decide) (by decide) (by omega), hn], hs, rfl⟩)⟩⟩⟩⟩
  · -- few bytes
    have e4 := hr .rdx (.lit 0) rfl
    evals at e4
    exact .done _ ⟨hk, .inr ⟨n + 1 - 0, by omega, .inl ⟨e1, .inl ⟨0, by omega, by rw [e4]; exact nlit (by omega), hs,
      rfl⟩⟩⟩⟩

theorem step21 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h1 : (reg st.data .rax).toNat = n + 1) {i : Nat}
    (hi : i < n + 1) (h3 : (reg st.data .rdx).toNat = i) (hpc : st.pc = Host.addrOf (k + 21)) :
    Eventually (step1 Host.exe) (Nx k p n (n + 1 - i) st) st := by
  have hsm := h.small
  refine ro_walk hp w21 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rbp + reg st.data .rdx + BitVec.ofNat 64 18446744073709551024, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := i) (h.adr h3 (by omega)) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by unfold atS; evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, trivial⟩
  have e4 := hr .rdx (.bin .add .W64 (.reg .rdx) (.lit 1)) rfl
  have c1 := hc.1
  evals at e4 c1
  rw [ninc (by omega), h1, h3] at c1
  exact .done _ ⟨hk, .inr ⟨n + 1 - (i + 1), by omega, .inl ⟨(congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans h1,
    .inl ⟨i + 1, by omega, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩⟩

theorem step56 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h1 : (reg st.data .rax).toNat = n + 1) (hbig : 15 ≤ n)
    {e i : Nat} (he : (reg st.data .rcx).toNat = e) (hi : i < e) (he7 : e ≤ 7) (h3 : (reg st.data .rdx).toNat = i)
    (hpc : st.pc = Host.addrOf (k + 56)) : Eventually (step1 Host.exe) (Nx k p n (16 * n + 60 - i) st) st := by
  have hsm := h.small
  have hn := h.hn
  refine ro_walk hp w56 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rbp + reg st.data .rdx + BitVec.ofNat 64 18446744073709551024, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := i) (h.adr h3 (by omega)) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by unfold atS; evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have x1 : (reg st'.data .rax).toNat = n + 1 := (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans h1 <;>
    have x3 : (reg st'.data .rcx).toNat = e := (congrArg BitVec.toNat (hr .rcx (.reg .rcx) rfl)).trans he
  · have e4 := hr .rdx (.bin .add .W64 (.reg .rdx) (.lit 1)) rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), he, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * n + 60 - (i + 1), by omega, .inl ⟨x1, .inr ⟨hbig, e, x3,
      .inl ⟨i + 1, by omega, he7, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩⟩⟩
  · have e4 := hr .rdx (.bin .add .W64 (.reg .r14) (.lit 18446744073709551601)) rfl
    have c1 := hc.1
    evals at e4 c1
    rw [nneg (j := 15) (by decide) (by decide) (by omega), he, hn] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 30, by omega, .inl ⟨x1, .inr ⟨hbig, e, x3, .inr (.inl ⟨by omega,
      by rw [e4, nneg (j := 15) (by decide) (by decide) (by omega), hn], hs, rfl⟩)⟩⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n + 1 - e) + 3, by omega, .inl ⟨x1, .inr ⟨hbig, e, x3,
      .inr (.inr (.inr ⟨by omega, hs, rfl⟩))⟩⟩⟩⟩

theorem step35 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h1 : (reg st.data .rax).toNat = n + 1) (hbig : 15 ≤ n)
    {e : Nat} (he : (reg st.data .rcx).toNat = e) (hle : e + 15 ≤ n) (h3 : (reg st.data .rdx).toNat = n - 15)
    (hpc : st.pc = Host.addrOf (k + 35)) : Eventually (step1 Host.exe) (Nx k p n (16 * (n - e) + 30) st) st := by
  refine ro_walk hp w35 (by decide +kernel) scanCl (by decide +kernel) hpc [(poolA, 16)] ⟨rfl, trivial⟩ rfl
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
  · exact .done _ ⟨hk, .inr ⟨16 * (n - e) + 25, by omega, .inl ⟨
      (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans h1, .inr ⟨hbig, e,
      (congrArg BitVec.toNat (hr .rcx (.reg .rcx) rfl)).trans he, .inr (.inr (.inl ⟨hle,
        (congrArg BitVec.toNat (hr .rdx (.reg .rdx) rfl)).trans h3, hs, rfl⟩))⟩⟩⟩⟩

theorem step39 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h1 : (reg st.data .rax).toNat = n + 1) (hbig : 15 ≤ n)
    {e : Nat} (he : (reg st.data .rcx).toNat = e) (hle : e + 15 ≤ n) (h3 : (reg st.data .rdx).toNat = n - 15)
    (hpc : st.pc = Host.addrOf (k + 39)) : Eventually (step1 Host.exe) (Nx k p n (16 * (n - e) + 25) st) st := by
  have hsm := h.small
  refine ro_walk hp w39 (by decide +kernel) scanCl (by decide +kernel) hpc
    [(reg st.data .rbp + reg st.data .rcx + BitVec.ofNat 64 18446744073709551024, 16)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e) (h.adr he (by omega)) (by omega), trivial⟩ trivial trivial
    ⟨by
      evals
      exact (add_592 _).symm, trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have x1 : (reg st'.data .rax).toNat = n + 1 := (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans h1
  · exact .done _ ⟨hk, .inr ⟨16 * (n + 1 - e) + 3, by omega, .inl ⟨x1, .inr ⟨hbig, e,
      (congrArg BitVec.toNat (hr .rcx (.reg .rcx) rfl)).trans he, .inr (.inr (.inr ⟨by omega, hs, rfl⟩))⟩⟩⟩⟩
  all_goals
    have x0 : (BitVec.ofNat 64 16 + reg st.data .rcx).toNat = e + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    have e3 := hr .rcx (.bin .add .W64 (.lit 16) (.reg .rcx)) rfl
    have c1 := hc.1
    evals at e3 c1
  · rw [x0, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - (e + 16)) + 25, by omega, .inl ⟨x1, .inr ⟨hbig, e + 16, by rw [e3]; exact x0,
      .inr (.inr (.inl ⟨by omega, (congrArg BitVec.toNat (hr .rdx (.reg .rdx) rfl)).trans h3, hs, rfl⟩))⟩⟩⟩⟩
  · exact .done _ ⟨hk, .inr ⟨16 * (n + 1 - (e + 16)) + 3, by omega, .inl ⟨x1, .inr ⟨hbig, e + 16,
      by rw [e3]; exact x0, .inr (.inr (.inr ⟨by omega, hs, rfl⟩))⟩⟩⟩⟩

theorem step65 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (h1 : (reg st.data .rax).toNat = n + 1) {e : Nat}
    (he : (reg st.data .rcx).toNat = e) (hle : e ≤ n + 1) (hpc : st.pc = Host.addrOf (k + 65)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * (n + 1 - e) + 3) st) st := by
  have hsm := h.small
  refine ro_walk hp w65 (by decide +kernel) scanCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have e1 := hr .rsi (.bin .add .W64 (.lit 18446744073709551024) (.bin .add .W64 (.reg .rcx) (.reg .rbp))) rfl
  have e2 := hr .rax (.bin .sub .W64 (.reg .rax) (.reg .rcx)) rfl
  have e3 := hr .rdx (.lit 0) rfl
  have c1 := hc.1
  evals at e1 e2 e3 c1
  rw [h1, he] at c1
  rw [BitVec.add_comm, BitVec.add_comm (reg st.data .rcx)] at e1
  exact .done _ ⟨hk, .inr ⟨16 * (n + 1 - e - 0) + 2, by omega, .inr ⟨e, 0, by omega,
    by rw [e3]; exact nlit (by omega), (congrArg BitVec.toNat (hr .rcx (.reg .rcx) rfl)).trans he,
    by rw [e1]; exact h.adr he (by omega), by rw [e2, nsub (by omega)]; omega, hs, rfl⟩⟩⟩

theorem step72 (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {e i : Nat} (hi : e + i < n + 1)
    (h3 : (reg st.data .rdx).toNat = i) (he : (reg st.data .rcx).toNat = e)
    (h4 : (reg st.data .rsi).toNat = p.toNat + e) (h5 : (reg st.data .rax).toNat = n + 1 - e)
    (hpc : st.pc = Host.addrOf (k + 72)) :
    Eventually (step1 Host.exe) (Nx k p n (16 * (n + 1 - e - i) + 2) st) st := by
  have hsm := h.small
  have hlt := h.lt
  refine ro_walk hp w72 (by decide +kernel) scanCl (by decide +kernel) hpc [(reg st.data .rsi + reg st.data .rdx, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := e + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inr hs)⟩, trivial⟩
  have e4 := hr .rdx (.bin .add .W64 (.reg .rdx) (.lit 1)) rfl
  have c1 := hc.1
  evals at e4 c1
  rw [ninc (by omega), h5, h3] at c1
  exact .done _ ⟨hk, .inr ⟨16 * (n + 1 - e - (i + 1)) + 2, by omega, .inr ⟨e, i + 1, by omega,
    by rw [e4, ninc (by omega), h3], (congrArg BitVec.toNat (hr .rcx (.reg .rcx) rfl)).trans he,
    (congrArg BitVec.toNat (hr .rsi (.reg .rsi) rfl)).trans h4,
    (congrArg BitVec.toNat (hr .rax (.reg .rax) rfl)).trans h5, hs, rfl⟩⟩⟩

/-- **One step of the search.** -/
theorem step (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) {μ : Nat} (ha : At k p n μ st) :
    Eventually (step1 Host.exe) (Nx k p n μ st) st := by
  rcases ha with ⟨h1, ⟨i, hi, h3, hpc, rfl⟩ | ⟨hbig, e, he, ⟨i, hi, he7, h3, hpc, rfl⟩ | ⟨hle, h3, hpc, rfl⟩ |
    ⟨hle, h3, hpc, rfl⟩ | ⟨hle, hpc, rfl⟩⟩⟩ | ⟨e, i, hi, h3, he, h4, h5, hpc, rfl⟩
  · exact step21 hp h h1 hi h3 hpc
  · exact step56 hp h h1 hbig he hi he7 h3 hpc
  · exact step35 hp h h1 hbig he hle h3 hpc
  · exact step39 hp h h1 hbig he hle h3 hpc
  · exact step65 hp h h1 he hle hpc
  · exact step72 hp h hi h3 he h4 h5 hpc

/-- **The search ends**, with memory as it was. -/
theorem scan (hp : NativeRustcX64.Placed code k) (h : Ctx p n st.data) (hpc : st.pc = Host.addrOf (k + 16)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp scanCl st.data st'.data ∧ Done k st') st := by
  refine Eventually.bind (start hp h hpc) fun s1 ⟨hk1, h1⟩ ↦ ?_
  rcases h1 with h1 | ⟨μ, -, h1⟩
  · exact .done _ ⟨hk1, h1⟩
  exact loop (fun μ s ↦ Kp scanCl st.data s.data ∧ At k p n μ s)
    (fun μ s hs ↦ (step hp (h.kp hs.1) hs.2).mono fun s' h' ↦
      h'.2.imp (fun hd ↦ ⟨hs.1.trans h'.1, hd⟩) fun ⟨μ', hμ, ha⟩ ↦ ⟨μ', hμ, hs.1.trans h'.1, ha⟩) ⟨hk1, h1⟩

#guard_axioms scan

end

end

end ProverAsm.Runtime.Topo.Stat.Metadata
