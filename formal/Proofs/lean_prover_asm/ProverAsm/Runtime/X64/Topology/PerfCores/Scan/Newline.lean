module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the search for a newline of `cpu.max` (x86-64)

The inlined `memchr` from directive `1881`: from the position `p ≤ n` in the slice of `n` bytes at `b`, to the next
byte `10` (directive `1956`) or to the slice's end (`1958`). It reads the slice only: byte by byte when fewer than
`16` bytes are left (`1890`), else up to an address that is a multiple of `8` (`1907`), then `16` bytes at a time
(`1917`), then the rest (`1939`). `search` is the whole loop.

The registers: the slice in `.r12`, `.r15`, the position in `.rax`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Newline

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wH := run code jumpTargets [1890, 1907, 1917, 1958, 1931] 1881 (roS [] [] [] [] [])
sym_walk wS := run code jumpTargets [1890, 1948, 1958] 1890
  (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])
sym_walk wA := run code jumpTargets [1907, 1948, 1917, 1931, 1958] 1907
  (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])
sym_walk wV := run code jumpTargets [1917, 1931] 1917
  (roS [16, 16, 16, 16] [(".LCPI584_4", 1), (".LCPI584_5", 2), (".LCPI584_2", 3)] []
  [((.bin .add .W64 (.reg .rcx) (.reg .rsi)), 0, 0)] [])
sym_walk wC := run code jumpTargets [1939, 1958] 1931 (roS [] [] [] [] [])
sym_walk wT := run code jumpTargets [1939, 1948, 1958] 1939
  (roS [1] [] [] [((.bin .add .W64 (.reg .rdx) (.reg .rdi)), 0, 0)] [])
sym_walk wF := run code jumpTargets [1881, 1958, 1956, 1229] 1948
  (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])

/-- The registers the loop changes. -/
def cl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]

/-- The constants of the comparison of `16` bytes. -/
def Consts [Kraken.Labels] (d : DataMem) : Prop :=
  Rd d (Kraken.label! ".LCPI584_4").toBitVec 16 ∧ Rd d (Kraken.label! ".LCPI584_5").toBitVec 16 ∧
    Rd d (Kraken.label! ".LCPI584_2").toBitVec 16

/-- **Where the search is**, `μ` a bound on what is left: at one of its cuts, from the slice of `n` bytes at `b`, the
position `p`, `p0` at the start. -/
def At [Host] (k b n p0 μ : Nat) (st : MachineState) : Prop :=
  ∃ p, p0 ≤ p ∧ (reg st.data .rax).toNat = p ∧
    ((p ≤ n ∧ st.pc = Host.addrOf (k + 1881) ∧ μ = 16 * (n - p) + 15) ∨
      (p < n ∧ (reg st.data .rcx).toNat = b + p ∧ (reg st.data .rdx).toNat = n - p ∧
        ((∃ i, i < n - p ∧ (reg st.data .rdi).toNat = i ∧ st.pc = Host.addrOf (k + 1890) ∧
            μ = 16 * (n - p - i) + 3) ∨
          (16 ≤ n - p ∧ ∃ e, (reg st.data .rsi).toNat = e ∧
            ((∃ i, i < e ∧ e ≤ 7 ∧ (reg st.data .rdi).toNat = i ∧ st.pc = Host.addrOf (k + 1907) ∧
                μ = 16 * (n - p - i) + 14) ∨
              (e + 16 ≤ n - p ∧ (reg st.data .rdi).toNat = n - p - 16 ∧ st.pc = Host.addrOf (k + 1917) ∧
                μ = 16 * (n - p - e) + 8) ∨
              (e ≤ n - p ∧ st.pc = Host.addrOf (k + 1931) ∧ μ = 16 * (n - p - e) + 6))))) ∨
      (p < n ∧ (reg st.data .rcx).toNat = b + p ∧ ∃ e i, e + i < n - p ∧ (reg st.data .rsi).toNat = e ∧
        (reg st.data .rdi).toNat = i ∧ (reg st.data .rdx).toNat = b + p + e ∧
        (reg st.data .r8).toNat = n - p - e ∧ st.pc = Host.addrOf (k + 1939) ∧ μ = 16 * (n - p - e - i) + 5) ∨
      (p < n ∧ (reg st.data .rcx).toNat = b + p ∧ ∃ i, i < n - p ∧ (reg st.data .rdi).toNat = i ∧
        st.pc = Host.addrOf (k + 1948) ∧ μ = 16 * (n - p - i) + 1))

/-- **Where the search ends**: at the slice's end, or at a byte `10`, its position in `.rax` and the next one in
`.rdx`. -/
def Done [Host] (k b n p0 : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1958) ∨
    (st.pc = Host.addrOf (k + 1956) ∧ ∃ i, p0 ≤ i ∧ i < n ∧ (reg st.data .rax).toNat = i ∧
      (reg st.data .rdx).toNat = i + 1 ∧ ∀ q : BitVec 64, q.toNat = b + i → st.data.dmem.get? q = some 10)

/-- **What the search starts from**: the slice of `n` bytes at `b`, readable, and the constants. -/
structure Ctx [Kraken.Labels] (b n : Nat) (m : MachineData) : Prop where
  hb : (reg m .r12).toNat = b
  hn : (reg m .r15).toNat = n
  rd : Rd m.dmem (reg m .r12) n
  cs : Consts m.dmem

/-- After a step: only the loop's registers changed, and the search is done or further. -/
def Nx [Host] (k b n p0 μ : Nat) (st st' : MachineState) : Prop :=
  Kp cl st.data st'.data ∧ (Done k b n p0 st' ∨ ∃ μ' < μ, At k b n p0 μ' st')

end

public section

theorem Ctx.kp [Kraken.Labels] {b n : Nat} {m m' : MachineData} (h : Ctx b n m) (hk : Kp cl m m') : Ctx b n m' := by
  have h1 := hk.regs .r12 rfl
  have h2 := hk.regs .r15 rfl
  exact ⟨by rw [h1]; exact h.hb, by rw [h2]; exact h.hn, by rw [h1, hk.mem]; exact h.rd, by rw [hk.mem]; exact h.cs⟩

theorem Ctx.lt [Kraken.Labels] {b n : Nat} {m : MachineData} (h : Ctx b n m) : n < 2 ^ 64 ∧ b + n ≤ 2 ^ 64 := by
  have h1 := h.rd.2
  unfold NoWrap at h1
  rw [h.hb] at h1
  exact ⟨h.hn ▸ (reg m .r15).isLt, h1⟩

section
variable [Host] {k b n p0 p : Nat} {st : MachineState}

theorem stepH (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hle : p ≤ n) (hpc : st.pc = Host.addrOf (k + 1881)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p) + 15) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  have e0 : (reg st.data .r15 - reg st.data .rax).toNat = n - p := by rw [nsub (by omega)]; omega
  refine ro_walk hp wH (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have hP' : (reg st'.data .rax).toNat = p := by
      rw [show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl]; exact hP
  · -- up to a multiple of `8`
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e3 := hr .rsi _ rfl
    have e4 := hr .rdi _ rfl
    evals at e1 e2 e3 e4 hc
    rw [e0] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have h16 : 16 ≤ n - p := by (try nums at c2 c3); omega
    have x0 : (reg st.data .r12 + reg st.data .rax).toNat = b + p := by rw [nadd (by omega)]; omega
    have x1 : (reg st'.data .rcx).toNat = b + p := by rw [e1]; exact x0
    have x3 : (reg st'.data .rsi).toNat ≤ 7 := by rw [e3]; exact up8 (by omega) (by decide)
    have x4 : 0 < (reg st'.data .rsi).toNat := by rw [e3]; exact sub_pos c1
    refine .done _ ⟨hk, .inr ⟨16 * (n - p - 0) + 14, by omega, p, h0, hP', .inr
      (.inl ⟨by omega, x1, by rw [e2]; exact e0,
      .inr ⟨h16, _, rfl, .inl ⟨0, x4, x3, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩⟩)⟩⟩
  · -- `16` bytes at once
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e3 := hr .rsi _ rfl
    have e4 := hr .rdi _ rfl
    evals at e1 e2 e3 e4 hc
    rw [e0] at hc
    obtain ⟨-, c2, c3⟩ := hc
    have h16 : 16 ≤ n - p := by (try nums at c2 c3); omega
    have x1 : (reg st'.data .rcx).toNat = b + p := by rw [e1, nadd (by omega)]; omega
    refine .done _ ⟨hk, .inr ⟨16 * (n - p - 0) + 8, by omega, p, h0, hP', .inr
      (.inl ⟨by omega, x1, by rw [e2]; exact e0,
      .inr ⟨h16, 0, by rw [e3]; exact nlit (by omega), .inr (.inl ⟨by omega, ?_, hs, rfl⟩)⟩⟩)⟩⟩
    rw [e4, nneg16 (by omega), e0]
  · -- byte by byte
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e4 := hr .rdi _ rfl
    have c1 := hc.1
    evals at e1 e2 e4 c1
    have x1 : (reg st'.data .rcx).toNat = b + p := by rw [e1, nadd (by omega)]; omega
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - 0) + 3, by omega, p, h0, hP', .inr (.inl ⟨by omega, x1, by rw [e2]; exact e0,
      .inl ⟨0, by omega, by rw [e4]; exact nlit (by omega), hs, rfl⟩⟩)⟩⟩

theorem stepS (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) (h2 : (reg st.data .rdx).toNat = n - p) {i : Nat}
    (hi : i < n - p) (h3 : (reg st.data .rdi).toNat = i) (hpc : st.pc = Host.addrOf (k + 1890)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - i) + 3) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walk hp wS (by decide +kernel) cl (by decide +kernel) hpc [(reg st.data .rcx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := p + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      trivial⟩ <;>
    have hP' : (reg st'.data .rax).toNat = p := by
      rw [show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl]; exact hP
  · exact .done _ ⟨hk, .inr ⟨16 * (n - p - i) + 1, by omega, p, h0, hP', .inr (.inr (.inr ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, i, hi,
      (congrArg BitVec.toNat (hr .rdi _ rfl)).trans h3, hs, rfl⟩))⟩⟩
  · have e4 := hr .rdi _ rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), h2, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - (i + 1)) + 3, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inl ⟨i + 1, by omega, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩)⟩⟩

theorem stepA (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) (h2 : (reg st.data .rdx).toNat = n - p)
    (h16 : 16 ≤ n - p) {e i : Nat} (he : (reg st.data .rsi).toNat = e) (hi : i < e) (he7 : e ≤ 7)
    (h3 : (reg st.data .rdi).toNat = i) (hpc : st.pc = Host.addrOf (k + 1907)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - i) + 14) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walk hp wA (by decide +kernel) cl (by decide +kernel) hpc [(reg st.data .rcx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := p + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      trivial⟩ <;>
    have hP' : (reg st'.data .rax).toNat = p := by
      rw [show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl]; exact hP
  · exact .done _ ⟨hk, .inr ⟨16 * (n - p - i) + 1, by omega, p, h0, hP', .inr (.inr (.inr ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, i, by omega,
      (congrArg BitVec.toNat (hr .rdi _ rfl)).trans h3, hs, rfl⟩))⟩⟩
  · have e4 := hr .rdi _ rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), he, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - (i + 1)) + 14, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e, (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he,
        .inl ⟨i + 1, by omega, he7, by rw [e4, ninc (by omega), h3], hs, rfl⟩⟩⟩)⟩⟩
  · have c2 := hc.2.1
    evals at c2
    rw [ninc (by omega), he, h3] at c2
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - e) + 6, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e, (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he, .inr (.inr ⟨by omega, hs, rfl⟩)⟩⟩)⟩⟩
  · have e4 := hr .rdi _ rfl
    have c2 := hc.2.1
    evals at e4 c2
    rw [ninc (by omega), he, h3] at c2
    refine .done _ ⟨hk, .inr ⟨16 * (n - p - e) + 8, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e, (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he,
        .inr (.inl ⟨?_, by rw [e4, nneg16 (by omega), h2], hs, rfl⟩)⟩⟩)⟩⟩
    have c1 := hc.1
    evals at c1
    rw [nneg16 (by omega), h2, he] at c1
    omega

theorem stepV (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) (h2 : (reg st.data .rdx).toNat = n - p)
    (h16 : 16 ≤ n - p) {e : Nat} (he : (reg st.data .rsi).toNat = e) (hle : e + 16 ≤ n - p)
    (h3 : (reg st.data .rdi).toNat = n - p - 16) (hpc : st.pc = Host.addrOf (k + 1917)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - e) + 8) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walk hp wV (by decide +kernel) cl (by decide +kernel) hpc
    [(reg st.data .rcx + reg st.data .rsi, 16), ((Kraken.label! ".LCPI584_4").toBitVec, 16),
      ((Kraken.label! ".LCPI584_5").toBitVec, 16), ((Kraken.label! ".LCPI584_2").toBitVec, 16)]
    ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl
    ⟨h.rd.at (o := p + e) (by rw [nadd (by omega)]; omega) (by omega), h.cs.1, h.cs.2.1, h.cs.2.2, trivial⟩
    ⟨rfl, rfl, rfl, trivial⟩ trivial ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, trivial⟩ <;>
    have hP' : (reg st'.data .rax).toNat = p := by
      rw [show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl]; exact hP
  · exact .done _ ⟨hk, .inr ⟨16 * (n - p - e) + 6, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e, (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he, .inr (.inr ⟨by omega, hs, rfl⟩)⟩⟩)⟩⟩
  · have e3 := hr .rsi _ rfl
    evals at e3
    have x3 : (reg st'.data .rsi).toNat = e + 16 := by
      rw [e3, nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - (e + 16)) + 6, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e + 16, x3, .inr (.inr ⟨by omega, hs, rfl⟩)⟩⟩)⟩⟩
  · have e3 := hr .rsi _ rfl
    have c1 := hc.1
    evals at e3 c1
    have x0 : (BitVec.ofNat 64 16 + reg st.data .rsi).toNat = e + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    rw [x0, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - (e + 16)) + 8, by omega, p, h0, hP', .inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h2,
      .inr ⟨h16, e + 16, by rw [e3]; exact x0,
        .inr (.inl ⟨by omega, (congrArg BitVec.toNat (hr .rdi _ rfl)).trans h3, hs, rfl⟩)⟩⟩)⟩⟩

theorem stepC (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) (h2 : (reg st.data .rdx).toNat = n - p)
    {e : Nat} (he : (reg st.data .rsi).toNat = e) (hle : e ≤ n - p) (hpc : st.pc = Host.addrOf (k + 1931)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - e) + 6) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  refine ro_walk hp wC (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have hP' : (reg st'.data .rax).toNat = p := (congrArg BitVec.toNat (hr .rax _ rfl)).trans hP
  have e1 := hr .rdx _ rfl
  have e2 := hr .r8 _ rfl
  have e3 := hr .rdi _ rfl
  have c1 := hc.1
  evals at e1 e2 e3 c1
  rw [h2, he] at c1
  have x2 : (reg st.data .r15 - reg st.data .rsi).toNat = n - e := by rw [nsub (by omega)]; omega
  exact .done _ ⟨hk, .inr ⟨16 * (n - p - e - 0) + 5, by omega, p, h0, hP', .inr (.inr (.inl ⟨hlt,
    (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, e, 0, by omega,
    (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he, by rw [e3]; exact nlit (by omega),
    by rw [e1, nadd (by omega)]; omega, by rw [e2, nsub (by omega)]; omega, hs, rfl⟩))⟩⟩

theorem stepT (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) {e i : Nat} (hi : e + i < n - p)
    (he : (reg st.data .rsi).toNat = e) (h3 : (reg st.data .rdi).toNat = i)
    (h4 : (reg st.data .rdx).toNat = b + p + e) (h5 : (reg st.data .r8).toNat = n - p - e)
    (hpc : st.pc = Host.addrOf (k + 1939)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - e - i) + 5) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  refine ro_walk hp wT (by decide +kernel) cl (by decide +kernel) hpc [(reg st.data .rdx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨h.rd.at (o := p + e + i) (by rw [nadd (by omega)]; omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ .done _ ⟨hk, .inl (.inl hs)⟩,
      trivial⟩ <;>
    have hP' : (reg st'.data .rax).toNat = p := by
      rw [show reg st'.data .rax = reg st.data .rax from hr .rax _ rfl]; exact hP
  · have e4 := hr .rdi _ rfl
    evals at e4
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - (e + i)) + 1, by omega, p, h0, hP', .inr (.inr (.inr ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, e + i, hi,
      by rw [e4, nadd (by omega)]; omega, hs, rfl⟩))⟩⟩
  · have e4 := hr .rdi _ rfl
    have c1 := hc.1
    evals at e4 c1
    rw [ninc (by omega), h5, h3] at c1
    exact .done _ ⟨hk, .inr ⟨16 * (n - p - e - (i + 1)) + 5, by omega, p, h0, hP', .inr (.inr (.inl ⟨hlt,
      (congrArg BitVec.toNat (hr .rcx _ rfl)).trans h1, e, i + 1, by omega,
      (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he, by rw [e4, ninc (by omega), h3],
      (congrArg BitVec.toNat (hr .rdx _ rfl)).trans h4, (congrArg BitVec.toNat (hr .r8 _ rfl)).trans h5,
      hs, rfl⟩))⟩⟩

theorem stepF (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (h0 : p0 ≤ p) (hP : (reg st.data .rax).toNat = p)
    (hlt : p < n) (h1 : (reg st.data .rcx).toNat = b + p) {i : Nat} (hi : i < n - p)
    (h3 : (reg st.data .rdi).toNat = i) (hpc : st.pc = Host.addrOf (k + 1948)) :
    Eventually (step1 Host.exe) (Nx k b n p0 (16 * (n - p - i) + 1) st) st := by
  obtain ⟨hn64, hw⟩ := h.lt
  have hb := h.hb
  have hn := h.hn
  have x1 : (reg st.data .rdi + reg st.data .rax).toNat = p + i := by rw [nadd (by omega)]; omega
  have x2 : (reg st.data .rax + reg st.data .rdi).toNat = p + i := by rw [nadd (by omega)]; omega
  have x3 : (reg st.data .rdi + reg st.data .rax + BitVec.ofNat 64 1).toNat = p + i + 1 := by
    rw [ninc (by omega), x1]
  have hA : (reg st.data .rcx + reg st.data .rdi).toNat = b + (p + i) := by rw [nadd (by omega)]; omega
  have hrd := h.rd.at (o := p + i) (k := 1) (hA.trans (by omega)) (by omega)
  refine ro_walk hp wF (by decide +kernel) cl (by decide +kernel) hpc [(reg st.data .rcx + reg st.data .rdi, 1)]
    ⟨rfl, trivial⟩ rfl ⟨hrd, trivial⟩ trivial trivial ⟨alias0 (by evals <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ ?_, trivial⟩
  · have c := hc.2.1
    evals at c
    exact absurd c (by omega)
  · have c := hc.2.1
    evals at c
    exact absurd c (by omega)
  · have c := hc.1
    evals at c
    exact absurd c (by omega)
  · have e1 := hr .rax _ rfl
    evals at e1
    exact .done _ ⟨hk, .inr ⟨16 * (n - (p + i + 1)) + 15, by omega, p + i + 1, by omega, by rw [e1]; exact x3,
      .inl ⟨by omega, hs, rfl⟩⟩⟩
  · have e1 := hr .rax _ rfl
    have e2 := hr .rdx _ rfl
    evals at e1 e2
    refine .done _ ⟨hk, .inl (.inr ⟨hs, p + i, by omega, by omega, by rw [e1]; first | exact x1 | exact x2,
      by rw [e2]; exact x3, fun q hq ↦ ?_⟩)⟩
    have hby := byte_found (r := 0) (hrd.1 0 (by omega)) hc.1
    rw [hk.mem, show q = reg st.data .rcx + reg st.data .rdi + BitVec.ofNat 64 0 from
      BitVec.eq_of_toNat_eq (by rw [BitVec.add_zero, hA, hq])]
    exact hby

/-- **One step of the search.** -/
theorem step (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) {μ : Nat} (ha : At k b n p0 μ st) :
    Eventually (step1 Host.exe) (Nx k b n p0 μ st) st := by
  obtain ⟨p, h0, hP, ⟨hle, hpc, rfl⟩ | ⟨hlt, h1, h2, ⟨i, hi, h3, hpc, rfl⟩ | ⟨h16, e, he,
    ⟨i, hi, he7, h3, hpc, rfl⟩ | ⟨hle, h3, hpc, rfl⟩ | ⟨hle, hpc, rfl⟩⟩⟩ |
    ⟨hlt, h1, e, i, hi, he, h3, h4, h5, hpc, rfl⟩ | ⟨hlt, h1, i, hi, h3, hpc, rfl⟩⟩ := ha
  · exact stepH hp h h0 hP hle hpc
  · exact stepS hp h h0 hP hlt h1 h2 hi h3 hpc
  · exact stepA hp h h0 hP hlt h1 h2 h16 he hi he7 h3 hpc
  · exact stepV hp h h0 hP hlt h1 h2 h16 he hle h3 hpc
  · exact stepC hp h h0 hP hlt h1 h2 he hle hpc
  · exact stepT hp h h0 hP hlt h1 hi he h3 h4 h5 hpc
  · exact stepF hp h h0 hP hlt h1 hi h3 hpc

/-- **The search**, from the position `p0`: it ends, at the slice's end or at a byte `10` from `p0` on, with memory as
it was. -/
theorem search (hp : NativeRustcX64.Placed code k) (h : Ctx b n st.data) (hP : (reg st.data .rax).toNat = p0) (hle : p0 ≤ n)
    (hpc : st.pc = Host.addrOf (k + 1881)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl st.data st'.data ∧ Done k b n p0 st') st :=
  loop (fun μ s ↦ Kp cl st.data s.data ∧ At k b n p0 μ s)
    (fun _ _ hs ↦ (step hp (h.kp hs.1) hs.2).mono fun _ h' ↦
      h'.2.imp (fun hd ↦ ⟨hs.1.trans h'.1, hd⟩) fun ⟨μ', hμ, ha⟩ ↦ ⟨μ', hμ, hs.1.trans h'.1, ha⟩)
    (n := 16 * (n - p0) + 15) ⟨Kp.refl _, p0, Nat.le_refl _, hP, .inl ⟨hle, hpc, rfl⟩⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores.Newline
