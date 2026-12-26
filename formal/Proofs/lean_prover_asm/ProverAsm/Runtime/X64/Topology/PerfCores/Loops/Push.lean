module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: a range of CPUs into the `Vec` (x86-64)

Directives `1222` to `1304` push `lo, lo + 1, …, hi` onto the `Vec<usize>` at RDI of length RSI, for which there is
room. The compiler unrolled the loop: `16` words a round (`push16_run`), `4` (`push4_run`), and one (`push1_run`). What
is written does not matter; `push_run` is the whole: the bytes written are the block's, and the length grows by `hi -
lo + 1`. -/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wPush1 := run code jumpTargets [1295, 1301] 1295
  (wrS 8 [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rsi) (.lit 8))), 0, 0)] [])

sym_walk wPush4 := run code jumpTargets [1283, 1289] 1283
  (wrS 32 [((.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 8))), 0, 0)] [.mm0, .mm1])

sym_walk wPush16 := run code jumpTargets [1254, 1266] 1254
  (wrS 128 [((.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r10) (.lit 8))), 0, 96)]
    [.mm0, .mm4, .mm5, .mm6, .mm7])

sym_walk wPushHead := run code jumpTargets [1293, 1273, 1239] 1222 (roS [] [] [] [] [])

sym_walk wPushPre16 := run code jumpTargets [1254] 1239
  (roS [624, 32] [(".LCPI584_12", 1)] [] [((.reg .rsp), 0, -144)] [])

sym_walk wPushMid := run code jumpTargets [1301, 1293, 1273] 1266 (roS [] [] [] [] [])

sym_walk wPushPre4 := run code jumpTargets [1283] 1273
  (roS [624, 32] [(".LCPI584_12", 1)] [] [((.reg .rsp), 0, -144)] [])

sym_walk wPushEnd4 := run code jumpTargets [1301, 1293] 1289 (roS [] [] [] [] [])

sym_walk wPushPre1 := run code jumpTargets [1295] 1293 (roS [] [] [] [] [])

sym_walk wPushLast := run code jumpTargets [1304] 1301
  (wrS 8 [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rsi) (.lit 8))), 0, 0)] [])

/-- The constant the vector loops start from. -/
def pushConst : Label := ".LCPI584_12"

/-- The registers it changes. -/
abbrev pushCl : List Reg64 := [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10]

end

public section

section
variable [Host] {k : Nat} {st : MachineState} {A : BitVec 64} {c : Nat}

/-- **One word a round**: from directive `1295`, `d` words, at `rsi` and on. -/
theorem push1_run (hp : NativeRustcX64.Placed code k) {s v d : Nat} (hrd : Rd st.data.dmem A (8 * c)) (hA : reg st.data .rdi = A)
    (hs : (reg st.data .rsi).toNat = s) (hv : (reg st.data .rcx).toNat = v)
    (he : (reg st.data .r13).toNat = v + d) (hd : 0 < d) (hc : s + d ≤ c) (hpc : st.pc = Host.addrOf (k + 1295)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wr pushCl (InRange A (8 * c)) st.data st'.data ∧
      st'.pc = Host.addrOf (k + 1301) ∧ (reg st'.data .rsi).toNat = s + d) st := by
  have hw := hrd.2
  unfold NoWrap at hw
  refine loop (fun μ t ↦ Wr pushCl (InRange A (8 * c)) st.data t.data ∧ ∃ i, i < d ∧ μ = d - i ∧
      (reg t.data .rsi).toNat = s + i ∧ (reg t.data .rcx).toNat = v + i ∧ t.pc = Host.addrOf (k + 1295)) ?_
    ⟨Wr.refl _, 0, hd, rfl, hs, hv, hpc⟩
  clear hs hv hpc
  rintro μ t ⟨hk, i, hi, rfl, hs, hv, hpc⟩
  have hA : reg t.data .rdi = A := by rw [hk.regs .rdi rfl]; exact hA
  have he : (reg t.data .r13).toNat = v + d := by rw [hk.regs .r13 rfl]; exact he
  have hr13 := (reg t.data .r13).isLt
  have ha : reg t.data .rdi + reg t.data .rsi * BitVec.ofNat 64 8 = A + BitVec.ofNat 64 (8 * (s + i)) := by
    rw [mul8, hs, hA]
  refine wr_walk hp wPush1 (by decide +kernel) pushCl (by decide +kernel) hpc
    (reg t.data .rdi + reg t.data .rsi * BitVec.ofNat 64 8)
    (by rw [ha]; exact (hrd.kept hk.kept).sub (by omega) (by omega)) ⟨alias0 (by evalw <;> rfl), trivial⟩
    ⟨fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, trivial⟩
  all_goals
    have hk2 : Wr pushCl (InRange A (8 * c)) st.data st'.data :=
      hk.trans (hk'.mono (fun p hp ↦ inRange_piece (by omega) (ha ▸ hp)) fun _ h ↦ h)
    have e1 := hr .rsi _ rfl
    have e2 := hr .rcx _ rfl
    have c1 := hc'.1
    evalw at e1 e2 c1
    have x1 : (reg st'.data .rsi).toNat = s + (i + 1) := by rw [e1, ninc (by omega), hs]; omega
    have x2 : (reg st'.data .rcx).toNat = v + (i + 1) := by rw [e2, ninc (by omega), hv]; omega
    rw [← e2, x2, he] at c1
  · exact .done _ (.inr ⟨d - (i + 1), by omega, hk2, i + 1, by omega, rfl, x1, x2, hs'⟩)
  · exact .done _ (.inl ⟨hk2, hs', by rw [x1]; omega⟩)

/-- **Four words a round**: from directive `1283`, the words `i` to `d` at `rcx = A + 8 * s`. -/
theorem push4_run (hp : NativeRustcX64.Placed code k) {s i d : Nat} (hrd : Rd st.data.dmem A (8 * c))
    (hA : reg st.data .rcx = A + BitVec.ofNat 64 (8 * s)) (hi : (reg st.data .rdx).toNat = i)
    (he : (reg st.data .r9).toNat = d) (h4 : i % 4 = 0) (hd4 : d % 4 = 0) (hd : i < d) (hc : s + d ≤ c)
    (hpc : st.pc = Host.addrOf (k + 1283)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wr [.rdx] (InRange A (8 * c)) st.data st'.data ∧
      st'.pc = Host.addrOf (k + 1289)) st := by
  have hw := hrd.2
  unfold NoWrap at hw
  refine loop (fun μ t ↦ Wr [.rdx] (InRange A (8 * c)) st.data t.data ∧ ∃ i, i % 4 = 0 ∧ i < d ∧ μ = d - i ∧
      (reg t.data .rdx).toNat = i ∧ t.pc = Host.addrOf (k + 1283)) ?_ ⟨Wr.refl _, i, h4, hd, rfl, hi, hpc⟩
  clear hi hpc h4 hd i
  rintro μ t ⟨hk, i, h4, hd, rfl, hi, hpc⟩
  have hA : reg t.data .rcx = A + BitVec.ofNat 64 (8 * s) := by rw [hk.regs .rcx rfl]; exact hA
  have he : (reg t.data .r9).toNat = d := by rw [hk.regs .r9 rfl]; exact he
  have hr9 := (reg t.data .r9).isLt
  have ha : reg t.data .rcx + reg t.data .rdx * BitVec.ofNat 64 8 = A + BitVec.ofNat 64 (8 * (s + i)) := by
    rw [mul8, hi, hA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  refine wr_walk hp wPush4 (by decide +kernel) [.rdx] (by decide +kernel) hpc
    (reg t.data .rcx + reg t.data .rdx * BitVec.ofNat 64 8)
    (by rw [ha]; exact (hrd.kept hk.kept).sub (by omega) (by omega)) ⟨alias0 (by evalw <;> rfl), trivial⟩
    ⟨fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, trivial⟩
  all_goals
    have hk2 : Wr [.rdx] (InRange A (8 * c)) st.data st'.data :=
      hk.trans (hk'.mono (fun p hp ↦ inRange_piece (by omega) (ha ▸ hp)) fun _ h ↦ h)
  · have e1 := hr .rdx _ rfl
    have c1 := hc'.1
    evalw at e1 c1
    have x1 : (reg st'.data .rdx).toNat = i + 4 := by
      rw [e1, nadd (by rw [nlit (by omega)]; omega), nlit (by omega), hi]; omega
    rw [← e1, x1, he] at c1
    exact .done _ (.inr ⟨d - (i + 4), by omega, hk2, i + 4, by omega, by omega, rfl, x1, hs'⟩)
  · exact .done _ (.inl ⟨hk2, hs'⟩)

omit [Host] in
/-- An address `96` bytes above a region. -/
theorem alias96 {x y b : BitVec 64} (h : x = y + BitVec.ofNat 64 96) (hb : b = y) : x = b + BitVec.ofInt 64 96 := by
  rw [h, hb]
  rfl

/-- **Sixteen words a round**: from directive `1254`, the words `0` to `d` at `r9 - 96 = A + 8 * s`. -/
theorem push16_run (hp : NativeRustcX64.Placed code k) {s d : Nat} (hrd : Rd st.data.dmem A (8 * c))
    (hA : reg st.data .r9 = A + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 96) (hi : (reg st.data .r10).toNat = 0)
    (he : (reg st.data .rdx).toNat = d) (hd16 : d % 16 = 0) (hd : 0 < d) (hc : s + d ≤ c)
    (hpc : st.pc = Host.addrOf (k + 1254)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wr [.r10] (InRange A (8 * c)) st.data st'.data ∧
      st'.pc = Host.addrOf (k + 1266)) st := by
  have hw := hrd.2
  unfold NoWrap at hw
  refine loop (fun μ t ↦ Wr [.r10] (InRange A (8 * c)) st.data t.data ∧ ∃ i, i % 16 = 0 ∧ i < d ∧ μ = d - i ∧
      (reg t.data .r10).toNat = i ∧ t.pc = Host.addrOf (k + 1254)) ?_ ⟨Wr.refl _, 0, rfl, hd, rfl, hi, hpc⟩
  clear hi hpc hd
  rintro μ t ⟨hk, i, h16, hd, rfl, hi, hpc⟩
  have hA : reg t.data .r9 = A + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 96 := by rw [hk.regs .r9 rfl]; exact hA
  have he : (reg t.data .rdx).toNat = d := by rw [hk.regs .rdx rfl]; exact he
  have hrdx := (reg t.data .rdx).isLt
  have ha : reg t.data .r9 + reg t.data .r10 * BitVec.ofNat 64 8 =
      A + BitVec.ofNat 64 (8 * (s + i)) + BitVec.ofNat 64 96 := by
    rw [mul8, hi, hA, add_swap3, BitVec.add_assoc A, ← BitVec.ofNat_add, Nat.mul_add]
  refine wr_walk hp wPush16 (by decide +kernel) [.r10] (by decide +kernel) hpc (A + BitVec.ofNat 64 (8 * (s + i)))
    ((hrd.kept hk.kept).sub (by omega) (by omega)) ⟨alias96 (by evalw; exact ha) rfl, trivial⟩
    ⟨fun st' hr hc' hs' hk' ↦ ?_, fun st' hr hc' hs' hk' ↦ ?_, trivial⟩
  all_goals
    have hk2 : Wr [.r10] (InRange A (8 * c)) st.data st'.data :=
      hk.trans (hk'.mono (fun p hp ↦ inRange_piece (by omega) hp) fun _ h ↦ h)
  · have e1 := hr .r10 _ rfl
    have c1 := hc'.1
    evalw at e1 c1
    have x1 : (reg st'.data .r10).toNat = i + 16 := by
      rw [e1, nadd (by rw [nlit (by omega)]; omega), nlit (by omega), hi]; omega
    rw [← e1, x1, he] at c1
    exact .done _ (.inr ⟨d - (i + 16), by omega, hk2, i + 16, by omega, by omega, rfl, x1, hs'⟩)
  · exact .done _ (.inl ⟨hk2, hs'⟩)

/-- What each piece of `push_run` keeps. -/
structure PushAt (m0 : MachineData) (A : BitVec 64) (c : Nat) (m : MachineData) : Prop where
  wr : Wr pushCl (InRange A (8 * c)) m0 m
  rd : Rd m.dmem A (8 * c)
  stk : Rd m.dmem (reg m .rsp + BitVec.ofNat 64 144) 624
  cst : Rd m.dmem (Kraken.label! pushConst).toBitVec 32

theorem PushAt.next {m0 m m' : MachineData} (h : PushAt m0 A c m) (hk : Wr pushCl (InRange A (8 * c)) m m') :
    PushAt m0 A c m' :=
  ⟨h.wr.trans hk, h.rd.kept hk.kept, by rw [hk.regs .rsp rfl]; exact h.stk.kept hk.kept, h.cst.kept hk.kept⟩

omit [Host] in
theorem alias144 {x y b : BitVec 64} (h : x = y) (hb : b = y + BitVec.ofNat 64 144) :
    x = b + BitVec.ofInt 64 (-144) := by
  rw [h, hb, BitVec.add_assoc, show BitVec.ofNat 64 144 + BitVec.ofInt 64 (-144) = 0#64 by decide, BitVec.add_zero]

/-- Where the pieces end: before the last word, its place in RSI. -/
abbrev PushEnd [Host] (k : Nat) (m0 : MachineData) (A : BitVec 64) (c s d : Nat) (st : MachineState) : Prop :=
  PushAt m0 A c st.data ∧ st.pc = Host.addrOf (k + 1301) ∧ (reg st.data .rsi).toNat = s + d

variable {m0 : MachineData} {s d v : Nat}

/-- The words left after the first `i`, one a round. -/
theorem push_rest1 (hp : NativeRustcX64.Placed code k) {i : Nat} (h : PushAt m0 A c st.data) (hA : reg m0 .rdi = A)
    (he : (reg m0 .r13).toNat = v + d) (hi : i < d) (hc : s + d ≤ c) (h1 : (reg st.data .r8).toNat = s + i)
    (h2 : (reg st.data .rcx).toNat = v + i) (hpc : st.pc = Host.addrOf (k + 1293)) :
    Eventually (step1 Host.exe) (PushEnd k m0 A c s d) st := by
  refine ro_walk hp wPushPre1 (by decide +kernel) pushCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun st' hr _ hs' hk' ↦ ?_, trivial⟩
  have h := h.next hk'.wr
  refine (push1_run hp (s := s + i) (v := v + i) (d := d - i) h.rd (by rw [h.wr.regs .rdi rfl]; exact hA)
    ((congrArg BitVec.toNat (hr .rsi _ rfl)).trans h1) ((congrArg BitVec.toNat (hr .rcx _ rfl)).trans h2)
    (by rw [h.wr.regs .r13 rfl, he]; omega) (by omega) (by omega) hs').mono fun st'' h'' ↦
      ⟨h.next h''.1, h''.2.1, by rw [h''.2.2]; omega⟩

/-- The words left after the first `i`, a multiple of `4`, four a round. -/
theorem push_rest4 (hp : NativeRustcX64.Placed code k) {i : Nat} (h : PushAt m0 A c st.data) (hA : reg m0 .rdi = A)
    (he : (reg m0 .r13).toNat = v + d) (hx : (reg m0 .rax).toNat = d) (hi : i + 4 ≤ d) (h4 : i % 4 = 0)
    (hc : s + d ≤ c) (h1 : (reg st.data .rdx).toNat = i) (h2 : (reg st.data .rsi).toNat = s)
    (h3 : (reg st.data .rbp).toNat = v) (hpc : st.pc = Host.addrOf (k + 1273)) :
    Eventually (step1 Host.exe) (PushEnd k m0 A c s d) st := by
  have hx : (reg st.data .rax).toNat = d := by rw [h.wr.regs .rax rfl]; exact hx
  have hA' : reg st.data .rdi = A := by rw [h.wr.regs .rdi rfl]; exact hA
  have hw := h.rd.2
  unfold NoWrap at hw
  have h13 := (reg m0 .r13).isLt
  refine ro_walk hp wPushPre4 (by decide +kernel) pushCl (by decide +kernel) hpc
    [(reg st.data .rsp + BitVec.ofNat 64 144, 624), ((Kraken.label! pushConst).toBitVec, 32)] ⟨rfl, rfl, trivial⟩ rfl
    ⟨h.stk, h.cst, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨alias144 rfl rfl, trivial⟩ ⟨fun st1 hr _ hs1 hk1 ↦ ?_, trivial⟩
  have e1 := hr .rcx _ rfl
  have e2 := hr .rsi _ rfl
  have e3 := hr .rbp _ rfl
  have e4 := hr .r9 _ rfl
  have e5 : reg st1.data .rdx = _ := hr .rdx _ rfl
  evals at e1 e2 e3 e4 e5
  have xm := and_high (reg st.data .rax) (j := 2) (N := 18446744073709551612) (by decide) (by decide)
  rw [hx] at xm
  rw [show (2 : Nat) ^ 2 = 4 from rfl] at xm
  have x4 : (reg st1.data .r9).toNat = d - d % 4 := by rw [e4]; exact xm
  have x2 : (reg st1.data .rsi).toNat = s + (d - d % 4) := by rw [e2, nadd (by omega), xm, h2]; omega
  have x3 : (reg st1.data .rbp).toNat = v + (d - d % 4) := by rw [e3, nadd (by omega), xm, h3]; omega
  have h := h.next hk1.wr
  refine Eventually.bind (push4_run hp (s := s) (i := i) (d := d - d % 4) h.rd
    (by rw [e1, mul8, hA', h2]) (by rw [e5]; exact h1) x4 h4 (by omega) (by omega) (by omega) hs1)
    fun st2 ⟨hk2, hs2⟩ ↦ ?_
  have y2 : (reg st2.data .rsi).toNat = s + (d - d % 4) := by rw [hk2.regs .rsi rfl]; exact x2
  have y3 : (reg st2.data .rbp).toNat = v + (d - d % 4) := by rw [hk2.regs .rbp rfl]; exact x3
  have y4 : (reg st2.data .r9).toNat = d - d % 4 := by rw [hk2.regs .r9 rfl]; exact x4
  have y5 : (reg st2.data .rax).toNat = d := by rw [hk2.regs .rax rfl, hk1.regs .rax rfl]; exact hx
  have h := h.next (hk2.widen (cl' := pushCl) (by decide +kernel))
  refine ro_walk hp wPushEnd4 (by decide +kernel) pushCl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial
    trivial ⟨fun st3 hr hc' hs3 hk3 ↦ ?_, fun st3 hr hc' hs3 hk3 ↦ ?_, trivial⟩
  · have c1 := hc'.1
    evals at c1
    rw [y4, y5] at c1
    refine .done _ ⟨h.next hk3.wr, hs3, ?_⟩
    rw [show reg st3.data .rsi = reg st2.data .rsi from hr .rsi _ rfl, y2]
    omega
  · have c1 := hc'.1
    evals at c1
    rw [y4, y5] at c1
    exact push_rest1 hp (h.next hk3.wr) hA he (i := d - d % 4) (by omega) hc
      ((congrArg BitVec.toNat (hr .r8 _ rfl)).trans y2) ((congrArg BitVec.toNat (hr .rcx _ rfl)).trans y3) hs3

/-- The last word, from directive `1301`. -/
theorem push_last (hp : NativeRustcX64.Placed code k) (hrd : Rd st.data.dmem A (8 * c)) (hA : reg st.data .rdi = A)
    (hs : (reg st.data .rsi).toNat = s) (hc : s < c) (hpc : st.pc = Host.addrOf (k + 1301)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wr pushCl (InRange A (8 * c)) st.data st'.data ∧
      st'.pc = Host.addrOf (k + 1304) ∧ (reg st'.data .rsi).toNat = s + 1) st := by
  have hw := hrd.2
  unfold NoWrap at hw
  have ha : reg st.data .rdi + reg st.data .rsi * BitVec.ofNat 64 8 = A + BitVec.ofNat 64 (8 * s) := by
    rw [mul8, hs, hA]
  refine wr_walk hp wPushLast (by decide +kernel) pushCl (by decide +kernel) hpc
    (reg st.data .rdi + reg st.data .rsi * BitVec.ofNat 64 8)
    (by rw [ha]; exact hrd.sub (by omega) (by omega)) ⟨alias0 (by evalw <;> rfl), trivial⟩
    ⟨fun st' hr _ hs' hk' ↦ ?_, trivial⟩
  have e1 := hr .rsi _ rfl
  evalw at e1
  exact .done _ ⟨hk'.mono (fun p hp ↦ inRange_piece (by omega) (ha ▸ hp)) fun _ h ↦ h, hs',
    by rw [e1, ninc (by omega), hs]⟩

/-- **A range of CPUs into the `Vec`**: from directive `1222`, `d + 1` words from `rsi` on, `d > 0` in RAX. -/
theorem push_run (hp : NativeRustcX64.Placed code k) (hrd : Rd st.data.dmem A (8 * c)) (hA : reg st.data .rdi = A)
    (hstk : Rd st.data.dmem (reg st.data .rsp + BitVec.ofNat 64 144) 624)
    (hcst : Rd st.data.dmem (Kraken.label! pushConst).toBitVec 32)
    (hs : (reg st.data .rsi).toNat = s) (hv : (reg st.data .rbp).toNat = v) (he : (reg st.data .r13).toNat = v + d)
    (hx : (reg st.data .rax).toNat = d) (hd : 0 < d) (hc : s + d < c) (hpc : st.pc = Host.addrOf (k + 1222)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wr pushCl (InRange A (8 * c)) st.data st'.data ∧
      st'.pc = Host.addrOf (k + 1304) ∧ (reg st'.data .rsi).toNat = s + d + 1) st := by
  have hw := hrd.2
  unfold NoWrap at hw
  have h13 := (reg st.data .r13).isLt
  have h0 : PushAt st.data A c st.data := ⟨Wr.refl _, hrd, hstk, hcst⟩
  have hrest : Eventually (step1 Host.exe) (PushEnd k st.data A c s d) st := by
    refine ro_walk hp wPushHead (by decide +kernel) pushCl (by decide +kernel) hpc [] trivial rfl trivial trivial
      trivial trivial ⟨fun st1 hr hc' hs1 hk1 ↦ ?_, fun st1 hr hc' hs1 hk1 ↦ ?_, fun st1 hr hc' hs1 hk1 ↦ ?_, trivial⟩
    · have c1 := hc'.1
      evals at c1
      rw [hx, nlit (by omega)] at c1
      have h := h0.next hk1.wr
      have hx1 : (reg st1.data .rax).toNat = d := by rw [hk1.regs .rax rfl]; exact hx
      have hs1' : (reg st1.data .rsi).toNat = s := (congrArg BitVec.toNat (hr .rsi _ rfl)).trans hs
      have hv1 : (reg st1.data .rbp).toNat = v := (congrArg BitVec.toNat (hr .rbp _ rfl)).trans hv
      have hA1 : reg st1.data .rdi = A := by rw [hk1.regs .rdi rfl]; exact hA
      refine ro_walk hp wPushPre16 (by decide +kernel) pushCl (by decide +kernel) hs1
        [(reg st1.data .rsp + BitVec.ofNat 64 144, 624), ((Kraken.label! pushConst).toBitVec, 32)]
        ⟨rfl, rfl, trivial⟩ rfl ⟨h.stk, h.cst, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨alias144 rfl rfl, trivial⟩
        ⟨fun st2 hr2 _ hs2 hk2 ↦ ?_, trivial⟩
      have e1 := hr2 .rcx _ rfl
      have e2 := hr2 .rdx _ rfl
      have e3 := hr2 .r8 _ rfl
      have e4 := hr2 .r9 _ rfl
      have e5 := hr2 .r10 _ rfl
      evals at e1 e2 e3 e4 e5
      have xm := and_high (reg st1.data .rax) (j := 4) (N := 18446744073709551600) (by decide) (by decide)
      rw [hx1] at xm
      rw [show (2 : Nat) ^ 4 = 16 from rfl] at xm
      have h := h.next hk2.wr
      refine Eventually.bind (push16_run hp (s := s) (d := d - d % 16) h.rd
        (by rw [e4, mul8, hA1, hs1', BitVec.add_comm]) (by rw [e5]; rfl) (by rw [e2]; exact xm) (by omega) (by omega)
        (by omega) hs2) fun st3 ⟨hk3, hs3⟩ ↦ ?_
      have y1 : (reg st3.data .rcx).toNat = v + (d - d % 16) := by
        rw [hk3.regs .rcx rfl, e1, nadd (by omega), xm, hv1]; omega
      have y2 : (reg st3.data .rdx).toNat = d - d % 16 := by rw [hk3.regs .rdx rfl, e2]; exact xm
      have y3 : (reg st3.data .r8).toNat = s + (d - d % 16) := by
        rw [hk3.regs .r8 rfl, e3, nadd (by omega), xm, hs1']
      have y4 : (reg st3.data .rax).toNat = d := by rw [hk3.regs .rax rfl, hk2.regs .rax rfl]; exact hx1
      have y5 : (reg st3.data .rsi).toNat = s := by
        rw [hk3.regs .rsi rfl, show reg st2.data .rsi = reg st1.data .rsi from hr2 .rsi _ rfl]; exact hs1'
      have y6 : (reg st3.data .rbp).toNat = v := by
        rw [hk3.regs .rbp rfl, show reg st2.data .rbp = reg st1.data .rbp from hr2 .rbp _ rfl]; exact hv1
      have h := h.next (hk3.widen (cl' := pushCl) (by decide +kernel))
      refine ro_walk hp wPushMid (by decide +kernel) pushCl (by decide +kernel) hs3 [] trivial rfl trivial trivial
        trivial trivial
        ⟨fun st4 hr4 hc4 hs4 hk4 ↦ ?_, fun st4 hr4 hc4 hs4 hk4 ↦ ?_, fun st4 hr4 hc4 hs4 hk4 ↦ ?_, trivial⟩
      · have c1 := hc4.2.1
        evals at c1
        rw [y2, y4] at c1
        exact push_rest1 hp (h.next hk4.wr) hA he (i := d - d % 16) (by omega) (by omega)
          ((congrArg BitVec.toNat (hr4 .r8 _ rfl)).trans y3) ((congrArg BitVec.toNat (hr4 .rcx _ rfl)).trans y1) hs4
      · have c2 := hc4.1
        have h12 : ¬ (reg st3.data .rax).toNat &&& 12 = 0 := fun h0 ↦ by
          have h8 : (reg st3.data .rax &&& BitVec.ofNat 64 12) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, nlit (by decide), h0]
            rfl
          refine Bool.eq_false_iff.mp c2 ?_
          simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, roE_regs, beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          have h9 := congrArg BitVec.toNat h8
          simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat] at h9 ⊢
          have h10 : (reg st3.data .rax).toNat % 2 ^ 8 &&& 12 = (reg st3.data .rax).toNat &&& 12 := by
            rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
            rfl
          have h11 : 12 % 2 ^ 64 % 2 ^ 8 = 12 := by decide
          rw [h11, h10, h0]
        have h13 := and12 _ h12
        rw [y4] at h13
        exact push_rest4 hp (h.next hk4.wr) hA he hx (i := d - d % 16) (by omega) (by omega) (by omega)
          ((congrArg BitVec.toNat (hr4 .rdx _ rfl)).trans y2) ((congrArg BitVec.toNat (hr4 .rsi _ rfl)).trans y5)
          ((congrArg BitVec.toNat (hr4 .rbp _ rfl)).trans y6) hs4
      · have c1 := hc4.1
        evals at c1
        rw [y2, y4] at c1
        refine .done _ ⟨h.next hk4.wr, hs4, ?_⟩
        rw [show reg st4.data .rsi = reg st3.data .r8 from hr4 .rsi _ rfl, y3]
        omega
    · have c1 := hc'.2.1
      evals at c1
      rw [hx, nlit (by omega)] at c1
      exact push_rest4 hp (h0.next hk1.wr) hA he hx (i := 0) (by omega) rfl (by omega)
        (congrArg BitVec.toNat (hr .rdx _ rfl)) ((congrArg BitVec.toNat (hr .rsi _ rfl)).trans hs)
        ((congrArg BitVec.toNat (hr .rbp _ rfl)).trans hv) hs1
    · exact push_rest1 hp (h0.next hk1.wr) hA he (i := 0) hd (by omega)
        ((congrArg BitVec.toNat (hr .r8 _ rfl)).trans hs) ((congrArg BitVec.toNat (hr .rcx _ rfl)).trans hv) hs1
  exact Eventually.bind hrest fun st1 ⟨h1, hs1, hi1⟩ ↦
    (push_last hp h1.rd (by rw [h1.wr.regs .rdi rfl]; exact hA) hi1 hc hs1).mono fun st' ⟨g1, g2, g3⟩ ↦
      ⟨h1.wr.trans g1, g2, g3⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
