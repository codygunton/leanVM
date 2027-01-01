module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.DigitsMax
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.Lines
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.Numbers
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.State
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.Newline
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.Space
public import ProverAsm.Runtime.X64.Topology.Str.Contract
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v2` in `perf_cores`: the text of `cpu.max`

`parse_run`: from directive `1872`, with the file's text in the frame's `Vec`, to `1866` with the next parent due, or to
`2351` where the text has no line or no space. Two numbers are read from the first line: the quota, before the first
space (`first_run2`), and the period, up to the second one (`second_run`). Nothing is said of their values but that no
division is by `0` (`div_end`); a number may be any text. `LS` is the state once the first space is found.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **After the text**: the next parent, or no more. -/
def ParseEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (l : JL) (C P E D Q N : BitVec 64) (e : Nat) (st : MachineState) : Prop :=
  ((st.pc = Host.addrOf (k + 1866) ∨ st.pc = Host.addrOf (k + 2351)) ∧
    FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) ∨ TopoOut rt st

/-- **The first space is found**: it is at `i` of the first `n` bytes of the text at R12, and RBX and RBP add up to it.
-/
structure LS [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (l : JL) (C P E D Q N : BitVec 64) (e i n : Nat) (m : MachineData) : Prop where
  fb : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e m
  r12 : reg m .r12 = Q
  r15 : reg m .r15 = BitVec.ofNat 64 n
  sum : reg m .rbx + reg m .rbp = BitVec.ofNat 64 i
  lt : i < n
  le : n ≤ N.toNat

/-- The byte `1` if the first byte in `r` is a `+`. -/
def plusS (r : Reg64) : Sym := .bin .merge .W8 (.lit 0) (.ite (.cmp .eq .W8 (.reg r) (.lit 43)) (.lit 1) (.lit 0))

/-- The offsets of the words kept while the quota is stored at `16`. -/
def wk2 : List Nat := [48, 56, 64, 104, 112, 120]

end

set_option Elab.async false

sym_walk w1872 := run code jumpTargets [1881] 1872 frameS
sym_walk w1956 := run code jumpTargets [1962] 1956 frameS
sym_walk w1958 := run code jumpTargets [1962, 2351] 1958 frameS
sym_walk w1962 := run code jumpTargets [1965, 1979] 1962
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r12) (.reg .rax), 1, 0)])
sym_walk w1965 := run code jumpTargets [1968, 1973] 1965 frameS
sym_walk w1968 := run code jumpTargets [1975] 1968
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r12) (.reg .r15), 1, 0)])
sym_walk w1973 := run code jumpTargets [1975] 1973 frameS
sym_walk w1975 := run code jumpTargets [1979] 1975 frameS
sym_walk w1979 := run code jumpTargets [1986] 1979 frameS
sym_walk w2061 := run code jumpTargets [2069, 2108] 2061 frameS
sym_walk w2069 := run code jumpTargets [2078, 2085, 2106] 2069 frameS
sym_walk w2085 := run code jumpTargets [] 2085 frameS
sym_walk w2089 := run code jumpTargets [2091, 2106] 2089 frameS
sym_walk w2091 := run code jumpTargets [2065, 2097] 2091 frameS
sym_walk w2097 := run code jumpTargets [2069, 2106] 2097
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r12) (.reg .rdx), 1, 0)])
sym_walk w2106 := run code jumpTargets [2108] 2106 frameS
sym_walk w2108 := run code jumpTargets [2115, 2121, 2129] 2108 frameS
sym_walk w2115 := run code jumpTargets [2131, 2212] 2115 (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.reg .r12, 1, 0)])
sym_walk w2121 := run code jumpTargets [2218, 2293] 2121 frameS
sym_walk w2129 := run code jumpTargets [2131] 2129 (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.reg .r12, 1, 0)])
sym_walk w2131 := run code jumpTargets [2149, 2169, 2209] 2131 frameS
sym_walk w2161 := run code jumpTargets [2218, 2293] 2161 frameS
sym_walk w2169 := run code jumpTargets [2175] 2169 frameS
sym_walk w2209 := run code jumpTargets [2212] 2209 frameS
sym_walk w2212 := run code jumpTargets [2218, 2293] 2212 frameS
sym_walk w2218 := run code jumpTargets [2221, 2227] 2218 frameS
sym_walk w2221 := run code jumpTargets [2229, 2293] 2221
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r12) (.reg .rcx), 1, 0)])
sym_walk w2227 := run code jumpTargets [2229] 2227
  (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r12) (.reg .rcx), 1, 0)])
sym_walk w2229 := run code jumpTargets [2246, 2270, 2293] 2229 frameS
sym_walk w2257 := run code jumpTargets [2268, 2307, 2293] 2257 frameS
sym_walk w2269 := run code jumpTargets [1866] 2269 frameS
sym_walk w2270 := run code jumpTargets [2276] 2270 frameS
sym_walk w2293 := run code jumpTargets [1866] 2293 frameS
sym_walk w2307 := run code jumpTargets [2310] 2307 frameS
sym_walk w2311 := run code jumpTargets [1866] 2311 frameS
sym_walk w2317 := run code jumpTargets [2218, 2293] 2317 frameS

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 m m' : MachineData}
  {l : JL} {C P E D Q N : BitVec 64} {e i n : Nat}

omit [Kraken.Labels] in
theorem JL.wk2 (l : JL) : ∀ q ∈ l.ws, q.1 ∈ PerfCores.wk2 := fun q hq ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [PerfCores.wk2]

/-- A sum with a negative number. -/
theorem lit_sub {env : Env} {a : Sym} {v j : Nat} (h : v + j = 2 ^ 64) :
    (Sym.bin .add .W64 (.lit v) a).eval env = a.eval env - BitVec.ofNat 64 j := by
  rw [add64]
  generalize a.eval env = x
  show BitVec.ofNat 64 v + x = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The same sum, the number last. -/
theorem sub_lit {env : Env} {a : Sym} {v j : Nat} (h : v + j = 2 ^ 64) :
    (Sym.bin .add .W64 a (.lit v)).eval env = a.eval env - BitVec.ofNat 64 j :=
  (add64.trans ((BitVec.add_comm _ _).trans add64.symm)).trans (lit_sub h)

theorem neg64 {env : Env} {a : Sym} : (Sym.un .neg .W64 a).eval env = -a.eval env := by
  simp only [Sym.eval, UnOp.apply, low_W64, ext_W64]

omit [Kraken.Labels] in
theorem ofNat_sub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  have h1 := BitVec.ofNat_add (n := 64) (a - b) b
  rw [Nat.sub_add_cancel h] at h1
  rw [h1, BitVec.add_sub_cancel]

/-- A byte of the text is one of the function's. -/
theorem FB.text {ws : List (Nat × BitVec 64)} (h : FB rt S σ0 tb R m0 l ws 8 C P E D Q N e m) {o : Nat}
    (ho : o < N.toNat) : InBlks (pL C P D Q l.B) (Q + BitVec.ofNat 64 o) := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  have hle := h.pv.le2
  obtain ⟨b, h1, h2⟩ := hC.in_buf (P := Q) (c := D.toNat) (i := o) mem_line (by omega)
  exact ⟨b, mem_line _ h1, h2⟩

/-- A part of the text is readable. -/
theorem FB.rd {ws : List (Nat × BitVec 64)} (h : FB rt S σ0 tb R m0 l ws 8 C P E D Q N e m) {o n : Nat}
    (ho : o + n ≤ N.toNat) : Rd m.dmem (Q + BitVec.ofNat 64 o) n := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  have hle := h.pv.le2
  exact hC.bufRd mem_line (by omega)

theorem LS.n64 (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) : n < 2 ^ 64 := Nat.lt_of_le_of_lt h.le N.isLt

theorem LS.n15 (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) : (reg m .r15).toNat = n := by rw [h.r15, nlit h.n64]

/-- The sum of RBX, RBP and `1`, as the code computes it. -/
theorem LS.next (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) {ret : BitVec 64} :
    (Sym.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .rbp)) (.lit 1)).eval (cenv m0 [] [] m ret) =
      BitVec.ofNat 64 (i + 1) := by
  rw [add64, add64, cenv_reg, cenv_reg, h.sum, BitVec.ofNat_add]
  rfl

/-- The bytes after the space: their number, as the code computes it. -/
theorem LS.left (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) {ret : BitVec 64} :
    (Sym.bin .sub .W64 (.reg .r15) (.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .rbp)) (.lit 1))).eval
      (cenv m0 [] [] m ret) = BitVec.ofNat 64 (n - (i + 1)) := by
  rw [sub64, h.next, cenv_reg, h.r15, ofNat_sub h.lt]

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {l : JL}
  {C P E D Q N : BitVec 64} {e i n : Nat} {m m' : MachineData} {st : MachineState}

/-- The state through a stretch that only reads. -/
theorem FB.kp {ws : List (Nat × BitVec 64)} {cl : List Reg64} (h : FB rt S σ0 tb R m0 l ws 8 C P E D Q N e m)
    (hk : Kp cl m m') (hr : cl.contains .rsp = false) : FB rt S σ0 tb R m0 l ws 8 C P E D Q N e m' :=
  h.move (h.pv.kp hk hr) fun _ _ ↦ by rw [hk.mem]

/-- The state through a loop. -/
theorem LS.kp {cl : List Reg64} (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) (hk : Kp cl m m')
    (hr : (cl.contains .rsp || cl.contains .r12 || cl.contains .r15 || cl.contains .rbx || cl.contains .rbp) = false) :
    LS rt S σ0 tb R m0 l C P E D Q N e i n m' := by
  simp only [Bool.or_eq_false_iff] at hr
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := hr
  exact ⟨h.fb.kp hk r1, (hk.regs _ r2).trans h.r12, (hk.regs _ r3).trans h.r15,
    by rw [hk.regs _ r4, hk.regs _ r5]; exact h.sum, h.lt, h.le⟩

/-- The state after a walk that writes no kept word. -/
theorem LS.walk {lim : List (Nat × Nat × Nat)} {env : Env} {lf : Leaf} {st1 : MachineState}
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data)
    (h1 : PLf rt S σ0 tb R m0 l.B l.ws C P E D Q N [] lim env k st.data lf st1) (henv : ∀ r, env.regs r = reg st.data r)
    (hv : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st1.data)
    (hr : keepsAll [.r12, .r15, .rbx, .rbp] lf.S = true) : LS rt S σ0 tb R m0 l C P E D Q N e i n st1.data := by
  have r : ∀ r ∈ [Reg64.r12, .r15, .rbx, .rbp], reg st1.data r = reg st.data r := fun r hx ↦
    (h1.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hr r hx))).trans (henv r)
  exact ⟨h.fb.move hv (h1.same0.sub mem_path), (r _ (by simp)).trans h.r12, (r _ (by simp)).trans h.r15,
    by rw [r .rbx (by simp), r .rbp (by simp)]; exact h.sum, h.lt, h.le⟩

/-- **To the next parent.** -/
theorem e2293_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (hpc : st.pc = Host.addrOf (k + 2293)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st :=
  h.pv.go0 hp w2293 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun _ h1 ↦ .done _ (.inl ⟨.inl h1.pc, h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)⟩), trivial⟩

/-- **The quotient**, if the period is not `0`. -/
theorem e2257_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (hpc : st.pc = Host.addrOf (k + 2257)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hne : ∀ {ret : BitVec 64} {a x : Sym}, (SBool.not (.cmp .eq .W8 (.bin .or .W8 a (.bin .merge .W8 x (.ite (.cmp
      .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)) (.lit 1) (.lit 0)))) (.lit 0))).eval
        (cenv m0 [] [] st.data ret) = false → reg st.data .rcx ≠ 0 := fun {ret a x} h1 h2 ↦ by
    have e1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
        (cenv m0 [] [] st.data ret) = true := by
      rw [eq64, and64]
      exact decide_eq_true h2
    have h3 := not_false h1
    rw [or_flag (by rw [Sym.eval, e1]; rfl)] at h3
    exact absurd h3 (by decide)
  refine h.pv.go0 hp w2257 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ e2293_run hp he hS (h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)) h1.pc, fun st1 h1 ↦ ?_,
      fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hF := h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
    have e2 := hne h1.hc.2.1
    have ecx : reg st1.data .rcx = reg st.data .rcx := h1.hm.rg .rcx _ rfl
  · -- The two numbers have 32 bits.
    have e3 := high_zero h1.hc.1
    refine hF.pv.go0 hp w2307 he hS h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hF2 := hF.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)
    refine Eventually.bind (div_run hp (.inl rfl) (r := .rcx) (by decide +kernel) (h2.hm.rg .rdx _ rfl)
      (by rw [show reg st2.data .rcx = reg st.data .rcx from (h2.hm.rg .rcx _ rfl).trans ecx]; exact low32_ne e3.2 e2)
      h2.pc) fun st3 ⟨g1, g2⟩ ↦ ?_
    have hF3 := hF2.kp g2 rfl
    exact hF3.pv.go0 hp w2311 he hS g1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun _ h4 ↦ .done _ (.inl ⟨.inl h4.pc, hF3.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path)⟩), trivial⟩
  · refine Eventually.bind (div_run hp (.inr rfl) (r := .rcx) (by decide +kernel) (h1.hm.rg .rdx _ rfl)
      (by rw [low_W64, ecx]; exact e2) h1.pc) fun st3 ⟨g1, g2⟩ ↦ ?_
    have hF3 := hF.kp g2 rfl
    exact hF3.pv.go0 hp w2269 he hS g1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun _ h4 ↦ .done _ (.inl ⟨.inl h4.pc, hF3.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path)⟩), trivial⟩

/-- **The period's digits**, after its first byte was looked at. -/
theorem e2229_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (h10 : reg st.data .r10 = BitVec.ofNat 64 i)
    (hax : reg st.data .rax = BitVec.ofNat 64 (n - (i + 1))) (hlt : i + 1 < n) (hpc : st.pc = Host.addrOf (k + 2229)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hn := h.n64
  have hle := h.le
  obtain ⟨b, hb1, hb⟩ := setb (c := .cmp .eq .W8 (.reg .rdx) (.lit 43))
    (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec)
  have hb : (plusS .rdx).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 b := hb
  have em : (Sym.bin .sub .W64 (.reg .rax) (plusS .rdx)).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 (n - (i + 1) - b) := by rw [sub64, cenv_reg, hax, hb,
        ofNat_sub (show b ≤ n - (i + 1) by omega)]
  have h12 := h.r12
  have h15 := h.r15
  have hsum := h.sum
  -- Where the digits end.
  have eL : reg st.data .r15 + -BitVec.ofNat 64 b - BitVec.ofNat 64 1 =
      BitVec.ofNat 64 i + BitVec.ofNat 64 (n - (i + 1) - b) := by
    rw [h15, ofNat_sub (by omega), ofNat_sub (by omega), BitVec.ofNat_add]
    bv_omega
  have eA : Q + BitVec.ofNat 64 b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = Q + BitVec.ofNat 64 (b + 1 + i) := by
    rw [addr_add, addr_add, Nat.add_assoc]
  refine h.fb.pv.go0 hp w2229 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- More than sixteen.
    have hF := h.fb.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
    have edx : reg st1.data .rdx = -BitVec.ofNat 64 b :=
      (show reg st1.data .rdx = (Sym.un .neg .W64 (plusS .rdx)).eval _ from h1.hm.rg .rdx _ rfl).trans
        (by rw [neg64, hb])
    have ecx : reg st1.data .rcx = BitVec.ofNat 64 b := (h1.hm.rg .rcx _ rfl).trans hb
    refine hF.pv.go0 hp w2270 he hS h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hF2 := hF.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)
    have e8 : reg st2.data .r8 = Q + BitVec.ofNat 64 b + BitVec.ofNat 64 1 := (h2.hm.rg .r8 _ rfl).trans (by
      rw [add64, add64, cenv_reg, cenv_reg, ecx, show reg st1.data .r12 = Q from (h1.hm.rg .r12 _ rfl).trans h12]
      rfl)
    have e10 : reg st2.data .r10 = BitVec.ofNat 64 i :=
      (h2.hm.rg .r10 _ rfl).trans ((h1.hm.rg .r10 _ rfl).trans h10)
    have edi : reg st2.data .rdi = BitVec.ofNat 64 i + BitVec.ofNat 64 (n - (i + 1) - b) :=
      (h2.hm.rg .rdi _ rfl).trans (by
        rw [sub64, add64, cenv_reg, cenv_reg, edx, show reg st1.data .r15 = reg st.data .r15 from h1.hm.rg .r15 _ rfl]
        exact eL)
    refine Eventually.bind (perLong_run hp (A := Q + BitVec.ofNat 64 (b + 1 + i)) (C0 := BitVec.ofNat 64 i)
      (n := n - (i + 1) - b) (i0 := 0) (by omega) (hF2.rd (by omega)) (Nat.zero_le _)
      (by rw [e8, e10, eA, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (by rw [e10]; exact
      (BitVec.add_zero _).symm)
      edi h2.pc) fun st3 ⟨hk, h3⟩ ↦ ?_
    exact h3.elim (fun h3 ↦ e2257_run hp he hS (hF2.kp hk rfl) h3.1) fun h3 ↦ e2293_run hp he hS (hF2.kp hk rfl) h3
  · exact e2293_run hp he hS (h.fb.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)) h1.pc
  · have h0 : n - (i + 1) - b ≠ 0 := fun h0 ↦ ne64 h1.hc.1 (by
      refine (show _ = (Sym.bin .sub .W64 (.reg .rax) (plusS .rdx)).eval _ from rfl).trans (em.trans ?_)
      rw [h0]
      rfl)
    have hF := h.fb.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
    have eax : reg st1.data .rax = Q + BitVec.ofNat 64 b + BitVec.ofNat 64 1 :=
      (show reg st1.data .rax = (Sym.bin .add .W64 (.bin .add .W64 (.reg .r12) (plusS .rdx)) (.lit 1)).eval _ from
        h1.hm.rg .rax _ rfl).trans (by rw [add64, add64, cenv_reg, h12, hb]; rfl)
    have ebx : reg st1.data .rbx = BitVec.ofNat 64 i := (h1.hm.rg .rbx _ rfl).trans (by
      rw [add64, cenv_reg, cenv_reg, BitVec.add_comm]
      exact hsum)
    have edx : reg st1.data .rdx = BitVec.ofNat 64 i + BitVec.ofNat 64 (n - (i + 1) - b) :=
      (show reg st1.data .rdx = (Sym.bin .sub .W64 (.bin .add .W64 (.reg .r15) (.un .neg .W64 (plusS .rdx)))
        (.lit 1)).eval _ from h1.hm.rg .rdx _ rfl).trans (by
          rw [sub64, add64, neg64, hb, cenv_reg]
          exact eL)
    refine Eventually.bind (perShort_run hp (A := Q + BitVec.ofNat 64 (b + 1 + i)) (C0 := BitVec.ofNat 64 i)
      (n := n - (i + 1) - b) (i0 := 0) (by omega) (hF.rd (by omega)) (by omega)
      (by rw [eax, ebx, eA, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (by rw [ebx]; exact
      (BitVec.add_zero _).symm)
      edx h1.pc) fun st3 ⟨hk, h3⟩ ↦ ?_
    exact h3.elim (fun h3 ↦ e2257_run hp he hS (hF.kp hk rfl) h3.1) fun h3 ↦ e2293_run hp he hS (hF.kp hk rfl) h3

/-- **The period**, from directive `2218`: there are bytes after the space. -/
theorem e2218_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (h10 : reg st.data .r10 = BitVec.ofNat 64 i)
    (hax : reg st.data .rax = BitVec.ofNat 64 (n - (i + 1))) (hcx : reg st.data .rcx = BitVec.ofNat 64 (i + 1))
    (hlt : i + 1 < n) (hpc : st.pc = Host.addrOf (k + 2218)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hle := h.le
  refine h.fb.pv.go0 hp w2218 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hL := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)
    have e10 := (h1.hm.rg .r10 _ rfl).trans h10
    have eax := (h1.hm.rg .rax _ rfl).trans hax
    have ecx := (h1.hm.rg .rcx _ rfl).trans hcx
    have hal : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.bin .add .W64 (.reg .r12) (.reg .rcx)).eval
        (cenv m0 [] Rs st1.data ret) = Q + BitVec.ofNat 64 (i + 1) := fun {_ _} ↦ by
      rw [add64, cenv_reg, cenv_reg, hL.r12, ecx]
  · refine hL.fb.pv.goR hp w2227 he hS h1.pc 0 (by decide +kernel) (hL.fb.text (o := i + 1) (by omega))
      (fun _ ↦ alias0 hal) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st2 h2 ↦ ?_, trivial⟩
    exact e2229_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
      e10) ((h2.hm.rg .rax _ rfl).trans eax) hlt h2.pc
  · refine hL.fb.pv.goR hp w2221 he hS h1.pc 0 (by decide +kernel) (hL.fb.text (o := i + 1) (by omega))
      (fun _ ↦ alias0 hal) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_,
        fun st2 h2 ↦ ?_, trivial⟩
    · exact e2293_run hp he hS (hL.fb.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)) h2.pc
    · exact e2293_run hp he hS (hL.fb.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)) h2.pc
    · exact e2229_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
        e10) ((h2.hm.rg .rax _ rfl).trans eax) hlt h2.pc

/-- Bytes after the space, or none. -/
theorem LS.more {m : MachineData} (h : LS rt S σ0 tb R m0 l C P E D Q N e i n m) {ret : BitVec 64}
    (h1 : (SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .rbp)) (.lit 1))).eval
      (cenv m0 [] [] m ret) = false) : i + 1 < n := by
  have h2 := of_decide_eq_false (eq64.symm.trans h1)
  rw [h.next, cenv_reg, h.r15] at h2
  exact Nat.lt_of_le_of_ne h.lt fun h3 ↦ h2 (by rw [h3])

/-- **After a quota that is no number.** -/
theorem e2212_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (h10 : reg st.data .r10 = BitVec.ofNat 64 i)
    (hpc : st.pc = Host.addrOf (k + 2212)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st :=
  h.fb.pv.go0 hp w2212 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ e2293_run hp he hS (h.fb.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)) h1.pc,
      fun st1 h1 ↦ e2218_run hp he hS (h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide))
        ((h1.hm.rg .r10 _ rfl).trans h10) ((h1.hm.rg .rax _ rfl).trans h.left) ((h1.hm.rg .rcx _ rfl).trans
        h.next)
        (h.more h1.hc.1) h1.pc, trivial⟩

/-- **The quota's digits**, its first byte in RAX. -/
theorem e2131_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (h10 : reg st.data .r10 = BitVec.ofNat 64 i) (h0 : 0 < i)
    (hpc : st.pc = Host.addrOf (k + 2131)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hn := h.n64
  have hle := h.le
  have hlt := h.lt
  obtain ⟨b, hb1, hb⟩ := setb (c := .cmp .eq .W8 (.reg .rax) (.lit 43))
    (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec)
  have hb : (plusS .rax).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 b := hb
  have hsum := h.sum
  -- The digits' number, and what the code compares the counter with.
  have eL : BitVec.ofNat 64 (i - b) + -(reg st.data .rbp + (reg st.data .rbx + -BitVec.ofNat 64 b)) = 0#64 := by
    rw [ofNat_sub (by omega), ← hsum]
    bv_omega
  refine h.fb.pv.go0 hp w2131 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hL := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)
    have e10 := (h1.hm.rg .r10 _ rfl).trans h10
    have ecx : reg st1.data .rcx = Q + BitVec.ofNat 64 b :=
      (show reg st1.data .rcx = (Sym.bin .add .W64 (.reg .r12) (plusS .rax)).eval _ from h1.hm.rg .rcx _ rfl).trans
        (by rw [add64, cenv_reg, h.r12, hb])
  · -- More than sixteen.
    have edi : reg st1.data .rdi = -BitVec.ofNat 64 b :=
      (show reg st1.data .rdi = (Sym.un .neg .W64 (plusS .rax)).eval _ from h1.hm.rg .rdi _ rfl).trans
        (by rw [neg64, hb])
    refine hL.fb.pv.go0 hp w2169 he hS h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hL2 := hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)
    have e8 : reg st2.data .r8 = 0#64 := h2.hm.rg .r8 _ rfl
    have edi2 : reg st2.data .rdi = -(reg st.data .rbp + (reg st.data .rbx + -BitVec.ofNat 64 b)) :=
      (h2.hm.rg .rdi _ rfl).trans (by
        rw [neg64, add64, add64, cenv_reg, cenv_reg, cenv_reg, edi, show reg st1.data .rbp = _ from h1.hm.rg .rbp _
            rfl,
          show reg st1.data .rbx = _ from h1.hm.rg .rbx _ rfl]
        rfl)
    refine Eventually.bind (limLong_run hp (A := Q + BitVec.ofNat 64 b) (C0 := 0#64) (n := i - b) (i0 := 0) (by omega)
      (hL2.fb.rd (by omega)) (Nat.zero_le _) (by
        rw [show reg st2.data .rcx = _ from (h2.hm.rg .rcx _ rfl).trans ecx, e8]) e8
      (by rw [BitVec.zero_add, edi2]; exact eL) h2.pc) fun st3 ⟨hk, h3⟩ ↦ ?_
    have hL3 := hL2.kp hk rfl
    have e103 : reg st3.data .r10 = BitVec.ofNat 64 i := (hk.regs .r10 rfl).trans ((h2.hm.rg .r10 _ rfl).trans e10)
    rcases h3 with ⟨h3, -⟩ | h3
    · exact hL3.fb.pv.go0' l.wk2 hp w2317 he hS h3 0 (by decide +kernel) [(0, 16, 24)] (by decide +kernel) rfl
        (by decide +kernel) ⟨fun st4 h4 ↦ e2218_run hp he hS (hL3.walk h4 (fun _ ↦ rfl) (h4.pv rfl 8 rfl) (by decide))
          ((h4.hm.rg .r10 _ rfl).trans e103) ((h4.hm.rg .rax _ rfl).trans hL3.left)
          ((h4.hm.rg .rcx _ rfl).trans hL3.next) (hL3.more (not_true h4.hc.1)) h4.pc,
          fun st4 h4 ↦ e2293_run hp he hS (hL3.fb.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path)) h4.pc, trivial⟩
    · exact e2212_run hp he hS hL3 e103 h3
  · -- A sign only.
    exact hL.fb.pv.go0' l.wk2 hp w2209 he hS h1.pc 0 (by decide +kernel) [(0, 16, 24)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st2 h2 ↦ e2212_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide))
        ((h2.hm.rg .r10 _ rfl).trans e10) h2.pc, trivial⟩
  · have h2 : i - b ≠ 0 := fun h2 ↦ ne64 h1.hc.1 (by
      refine (show _ = (Sym.bin .sub .W64 (.reg .r10) (plusS .rax)).eval _ from rfl).trans ?_
      rw [sub64, cenv_reg, h10, hb, ← ofNat_sub (by omega), h2]
      rfl)
    have eax : reg st1.data .rax = 0#64 := h1.hm.rg .rax _ rfl
    have edi : reg st1.data .rdi = -(reg st.data .rbp + (reg st.data .rbx + -BitVec.ofNat 64 b)) :=
      (show reg st1.data .rdi = (Sym.un .neg .W64 (.bin .add .W64 (.reg .rbp) (.bin .add .W64 (.reg .rbx) (.un .neg .W64
        (plusS .rax))))).eval _ from h1.hm.rg .rdi _ rfl).trans (by
          rw [neg64, add64, add64, neg64, hb, cenv_reg, cenv_reg])
    refine Eventually.bind (limShort_run hp (A := Q + BitVec.ofNat 64 b) (C0 := 0#64) (n := i - b) (i0 := 0) (by omega)
      (hL.fb.rd (by omega)) (by omega) (by rw [ecx, eax]) eax (by rw [BitVec.zero_add, edi]; exact eL) h1.pc)
      fun st3 ⟨hk, h3⟩ ↦ ?_
    have hL3 := hL.kp hk rfl
    have e103 : reg st3.data .r10 = BitVec.ofNat 64 i := (hk.regs .r10 rfl).trans e10
    rcases h3 with ⟨h3, -⟩ | h3
    · exact hL3.fb.pv.go0' l.wk2 hp w2161 he hS h3 0 (by decide +kernel) [(0, 16, 24)] (by decide +kernel) rfl
        (by decide +kernel) ⟨fun st4 h4 ↦ e2218_run hp he hS (hL3.walk h4 (fun _ ↦ rfl) (h4.pv rfl 8 rfl) (by decide))
          ((h4.hm.rg .r10 _ rfl).trans e103) ((h4.hm.rg .rax _ rfl).trans hL3.left)
          ((h4.hm.rg .rcx _ rfl).trans hL3.next) (hL3.more (not_true h4.hc.1)) h4.pc,
          fun st4 h4 ↦ e2293_run hp he hS (hL3.fb.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path)) h4.pc, trivial⟩
    · exact e2212_run hp he hS hL3 e103 h3

/-- **The quota**, from directive `2108`, its length in RAX. -/
theorem e2108_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (hax : reg st.data .rax = BitVec.ofNat 64 i)
    (hpc : st.pc = Host.addrOf (k + 2108)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hle := h.le
  have hlt := h.lt
  have hn := h.n64
  refine h.fb.pv.go0 hp w2108 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hL := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)
    have hal : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.reg .r12).eval (cenv m0 [] Rs st1.data ret) =
        Q + BitVec.ofNat 64 0 := fun {_ _} ↦ by
      rw [cenv_reg, hL.r12]
      exact (BitVec.add_zero _).symm
  · have eax := (h1.hm.rg .rax _ rfl).trans hax
    exact hL.fb.pv.go0 hp w2121 he hS h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st4 h4 ↦ e2218_run hp he hS (hL.walk h4 (fun _ ↦ rfl) (h4.pv rfl 8 rfl) (by decide))
        ((h4.hm.rg .r10 _ rfl).trans eax) ((h4.hm.rg .rax _ rfl).trans hL.left)
        ((h4.hm.rg .rcx _ rfl).trans hL.next) (hL.more (not_true h4.hc.1)) h4.pc,
        fun st4 h4 ↦ e2293_run hp he hS (hL.fb.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path)) h4.pc, trivial⟩
  all_goals
    have h0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ ne64 h1.hc.2.1 (by rw [cenv_reg, hax, h0]; rfl)
    have e10 := (h1.hm.rg .r10 _ rfl).trans hax
  · refine hL.fb.pv.goR hp w2129 he hS h1.pc 0 (by decide +kernel) (hL.fb.text (o := 0) (by omega))
      (fun _ ↦ alias0 hal) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st2 h2 ↦ ?_, trivial⟩
    exact e2131_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
      e10) h0 h2.pc
  · refine hL.fb.pv.goR hp w2115 he hS h1.pc 0 (by decide +kernel) (hL.fb.text (o := 0) (by omega))
      (fun _ ↦ alias0 hal) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_,
        fun st2 h2 ↦ ?_, trivial⟩
    · exact e2212_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
        e10) h2.pc
    · exact e2212_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
        e10) h2.pc
    · exact e2131_run hp he hS (hL.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)) ((h2.hm.rg .r10 _ rfl).trans
        e10) h0 h2.pc

/-- The quota, from directive `2106`. -/
theorem e2106_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : LS rt S σ0 tb R m0 l C P E D Q N e i n st.data) (hpc : st.pc = Host.addrOf (k + 2106)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st :=
  h.fb.pv.go0 hp w2106 he hS hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ e2108_run hp he hS (h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide))
      ((h1.hm.rg .rax _ rfl).trans (by rw [add64, cenv_reg, cenv_reg]; exact h.sum)) h1.pc, trivial⟩

/-- **The second space**, from the position `s` in R14, which is after the first. -/
theorem e2069_run (hp : NativeRustcX64.Placed code k) (hmc : MemchrSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    ∀ (w s : Nat) (st : MachineState), LS rt S σ0 tb R m0 l C P E D Q N e i n st.data → i < s → s + w = n →
      reg st.data .r14 = BitVec.ofNat 64 s → st.pc = Host.addrOf (k + 2069) →
      Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
  intro s st h his hw h14 hpc
  have hS1 : fsz ≤ S := by omega
  have hn := h.n64
  have hle := h.le
  -- A space at `s + j`.
  have found : ∀ (st1 : MachineState) (j : Nat), LS rt S σ0 tb R m0 l C P E D Q N e i n st1.data → j < w →
      reg st1.data .r14 = BitVec.ofNat 64 s → reg st1.data .rdx = BitVec.ofNat 64 j →
      st1.pc = Host.addrOf (k + 2091) →
      Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st1 := by
    intro st1 j h1 hj e14 edx hs
    have e1 : ∀ {ret : BitVec 64}, (Sym.bin .add .W64 (.reg .r14) (.reg .rdx)).eval (cenv m0 [] [] st1.data ret) =
        BitVec.ofNat 64 (s + j) := fun {_} ↦ by rw [add64, cenv_reg, cenv_reg, e14, edx, BitVec.ofNat_add]
    refine h1.fb.pv.go0 hp w2091 he hS1 hs 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, trivial⟩
    · have h3 := le64 (not_true h2.hc.1)
      rw [e1, cenv_reg, h1.n15, nlit (by omega)] at h3
      omega
    have h3 := h1.walk h2 (fun _ ↦ rfl) (h2.pv rfl 8 rfl) (by decide)
    have edx2 : reg st2.data .rdx = BitVec.ofNat 64 (s + j) := (h2.hm.rg .rdx _ rfl).trans e1
    have eax2 : reg st2.data .rax = BitVec.ofNat 64 (s + j + 1) := (h2.hm.rg .rax _ rfl).trans (by
      rw [add64, add64, cenv_reg, cenv_reg, e14, edx, BitVec.ofNat_add (s + j), BitVec.ofNat_add s,
        BitVec.add_comm (BitVec.ofNat 64 j)]
      rfl)
    have nax2 : (reg st2.data .rax).toNat = s + j + 1 := by rw [eax2, nlit (by omega)]
    refine h3.fb.pv.goR hp w2097 he hS1 h2.pc 0 (by decide +kernel) (h3.fb.text (o := s + j) (by omega))
      (fun _ ↦ alias0 (by rw [add64, cenv_reg, cenv_reg, h3.r12, edx2])) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h4 ↦ ?_, fun st3 h4 ↦ ?_, fun st3 h4 ↦ ?_, trivial⟩
    · have h5 := gt64 h4.hc.1
      rw [cenv_reg, cenv_reg, h3.n15, nax2] at h5
      omega
    · exact ih (w - (j + 1)) (by omega) (s + j + 1) st3 (h3.walk h4 (fun _ ↦ rfl) (h4.pv rfl 8 rfl) (by decide))
        (by omega) (by omega) ((h4.hm.rg .r14 _ rfl).trans eax2) h4.pc
    · -- It ends the line.
      have e15 : reg st3.data .r15 = BitVec.ofNat 64 (s + j) :=
        (h4.hm.rg .r15 _ rfl).trans ((HashSet.ite_true (not_false h4.hc.1)).trans edx2)
      refine e2106_run hp he hS1 (i := i) (n := s + j) ⟨h3.fb.move (h4.pv rfl 8 rfl) (h4.same0.sub mem_path),
        (h4.hm.rg .r12 _ rfl).trans h3.r12, e15, ?_, by omega, by omega⟩ h4.pc
      rw [show reg st3.data .rbx = _ from h4.hm.rg .rbx _ rfl, show reg st3.data .rbp = _ from h4.hm.rg .rbp _ rfl]
      exact h3.sum
  have ew : ∀ {ret : BitVec 64}, (Sym.bin .sub .W64 (.reg .r15) (.reg .r14)).eval (cenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 w := fun {_} ↦ by
    rw [sub64, cenv_reg, cenv_reg, h.r15, h14, ← ofNat_sub (by omega), show n - s = w by omega]
  refine h.fb.pv.go0 hp w2069 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have h2 := h.walk h1 (fun _ ↦ rfl) (h1.pv rfl 8 rfl) (by decide)
    have e14 := (h1.hm.rg .r14 _ rfl).trans h14
    have eax : reg st1.data .rax = BitVec.ofNat 64 w := (h1.hm.rg .rax _ rfl).trans ew
    have esi : reg st1.data .rsi = Q + BitVec.ofNat 64 s := (h1.hm.rg .rsi _ rfl).trans (by
      rw [add64, cenv_reg, cenv_reg, h.r12, h14])
  · -- Sixteen bytes or more: `memchr`.
    have h16 := gt64 h1.hc.1
    rw [ew, nlit (by omega)] at h16
    have h16 : 15 < w := h16
    refine h2.fb.pv.go0 hp w2085 he hS1 h1.pc 2089 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st2 h3 ↦ ?_, trivial⟩
    have hv := h3.pv rfl 0 rfl
    obtain ⟨σ, hC⟩ := hv.cr
    have hle2 := hv.le2
    have esi2 : reg st2.data .rsi = Q + BitVec.ofNat 64 s := (h3.hm.rg .rsi _ rfl).trans esi
    have ndx : (reg st2.data .rdx).toNat = w := by
      rw [show reg st2.data .rdx = reg st1.data .rax from h3.hm.rg .rdx _ rfl, eax, nlit (by omega)]
    have hr : ((Kraken.label! memchrPool).toBitVec, 16) ∈ topoImageReads :=
      topoReads_lab (by simp [topoImageCallees, memchrPool])
    have hpool : SwarPool σ S' st2.data memchrPool := by
      have hv := he.img.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (memchrPool, 0x0101010101010100, 0x0101010101010100)
        (by simp [topoVectors, memchrPool])
      refine ⟨⟨hC.imgC he hS hr, he.img.2.2.2.2.1 _ (by simp [topoAligned16, memchrPool])⟩, ?_, ?_⟩
      · have := he.img_word hC.body hr (o := 0) (n := 8) (v := 72340172838076672) (by simp only; omega)
          (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv.1)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      · exact he.img_word hC.body hr (o := 8) (n := 8) (v := 72340172838076672) (by simp only; omega) hv.2
    refine Eventually.bind (stop_apply (hmc σ) h3.pc.1 ⟨hC.callOk he hS (tk := []) (.refl _),
      by rw [esi2, ndx]; exact (hC.bufC he hS mem_line (by omega)).1, by rw [ndx]; exact h16, hpool⟩) fun st3 h4 ↦ ?_
    rcases h4 with ⟨g1, g2, ef, g3⟩ | h4
    swap
    · exact .done _ (.inr h4)
    obtain ⟨hC3, hk⟩ := hC.callF he hS ef g2 (.refl _) [] (fun _ h ↦ h.elim) (fun _ h ↦ h)
      (pcOk_in (in24 l.wk) (by decide +kernel))
    have r : ∀ r, calleeSaved r = true → r ≠ .rsp → reg st3.data r = reg st2.data r := fun r hr _ ↦ ef.post.1.1 r hr
    have h5 : LS rt S σ0 tb R m0 l C P E D Q N e i n st3.data := by
      refine ⟨(h2.fb.move hv (h3.same0.sub mem_path)).move ⟨⟨σ, hC3⟩, hv.le, hv.le2, l.wk⟩ (hk.sub mem_path),
        (r .r12 rfl (by decide)).trans ((h3.hm.rg .r12 _ rfl).trans h2.r12),
        (r .r15 rfl (by decide)).trans ((h3.hm.rg .r15 _ rfl).trans h2.r15), ?_, h2.lt, h2.le⟩
      rw [r .rbx rfl (by decide), r .rbp rfl (by decide), show reg st2.data .rbx = _ from h3.hm.rg .rbx _ rfl,
        show reg st2.data .rbp = _ from h3.hm.rg .rbp _ rfl]
      exact h2.sum
    have e143 := (r .r14 rfl (by decide)).trans ((h3.hm.rg .r14 _ rfl).trans e14)
    refine h5.fb.pv.go0 hp w2089 he hS1 (g1.trans h3.pc.2) 0 (by decide +kernel) [] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st4 h6 ↦ e2106_run hp he hS1 (h5.walk h6 (fun _ ↦ rfl) (h6.pv rfl 8 rfl) (by decide))
        h6.pc, fun st4 h6 ↦ ?_, trivial⟩
    rcases g3 with ⟨g3, -⟩ | ⟨g3, g4, -⟩
    · have h7 := h6.hc.1
      simp only [SBool.eval, Sym.eval] at h7
      rw [show (cenv m0 [] [] st3.data (Host.addrOf (k + 0)).toBitVec).regs .rax = 0#64 from g3] at h7
      exact absurd h7 (by decide)
    · exact found st4 (reg st3.data .rdx).toNat (h5.walk h6 (fun _ ↦ rfl) (h6.pv rfl 8 rfl) (by decide))
        (by rw [ndx] at g4; exact g4) ((h6.hm.rg .r14 _ rfl).trans e143)
        ((h6.hm.rg .rdx _ rfl).trans (ofNat_self _).symm) h6.pc
  · exact e2106_run hp he hS1 h2 h1.pc
  · -- At most fifteen.
    have h0 : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ of_decide_eq_false (eq64.symm.trans h1.hc.1) (by
      rw [cenv_reg, cenv_reg, h.r15, h14, show n = s by omega])
    have edx : reg st1.data .rdx = 0#64 := h1.hm.rg .rdx _ rfl
    refine Eventually.bind (splitSp_run hp (A := Q + BitVec.ofNat 64 s) (C0 := 0#64) (n := w) (i0 := 0) (by omega)
      (h2.fb.rd (by omega)) h0 (by rw [esi, edx]) edx (by rw [eax, BitVec.zero_add]) h1.pc) fun st2 ⟨hk, h3⟩ ↦ ?_
    have h4 := h2.kp hk rfl
    rcases h3 with ⟨h3, -⟩ | ⟨h3, j, hj, h5⟩
    · exact e2106_run hp he hS1 h4 h3
    · exact found st2 j h4 hj ((hk.regs .r14 rfl).trans e14) (by rw [h5, BitVec.zero_add]) h3

/-- **The first line's fields**: `n` bytes of the text, from directive `1979`. -/
theorem e1979_run (hp : NativeRustcX64.Placed code k) (hmc : MemchrSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (h12 : reg st.data .r12 = Q)
    (h15 : (reg st.data .r15).toNat = n) (hn : n ≤ N.toNat) (hpc : st.pc = Host.addrOf (k + 1979)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hS1 : fsz ≤ S := by omega
  refine h.pv.go0 hp w1979 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hF := h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
  obtain ⟨σ, hC⟩ := hF.pv.cr
  have e12 : reg st1.data .r12 = Q := (h1.hm.rg .r12 _ rfl).trans h12
  have n15 : (reg st1.data .r15).toNat = n := (congrArg BitVec.toNat (h1.hm.rg .r15 _ rfl)).trans h15
  have hrd := hF.rd (o := 0) (n := n) (by omega)
  rw [BitVec.add_zero] at hrd
  refine Eventually.bind (Space.search hp (b := Q.toNat) (n := n) (p0 := 0) ⟨by rw [e12], n15, by rw [e12]; exact hrd,
    he.own_rd hC.body.kept (by simp [topoImageOwn]), he.own_rd hC.body.kept (by simp [topoImageOwn]),
    he.own_rd hC.body.kept (by simp [topoImageOwn])⟩ (congrArg BitVec.toNat (h1.hm.rg .rbp _ rfl))
    (Nat.zero_le _) h1.pc) fun st2 ⟨hk, h2⟩ ↦ ?_
  have hF2 := hF.kp hk rfl
  rcases h2 with h2 | ⟨h2, i, -, hi, eax, ecx, hsum, -⟩
  · exact .done _ (.inl ⟨.inr h2, hF2⟩)
  have eax : reg st2.data .rax = BitVec.ofNat 64 i := by rw [← eax, ofNat_self]
  have ecx : reg st2.data .rcx = BitVec.ofNat 64 (i + 1) := by rw [← ecx, ofNat_self]
  have hL : LS rt S σ0 tb R m0 l C P E D Q N e i n st2.data := ⟨hF2, (hk.regs .r12 rfl).trans e12,
    (hk.regs .r15 rfl).trans (by rw [← n15, ofNat_self]), hsum.trans eax, hi, hn⟩
  have hn64 := hL.n64
  refine hL.fb.pv.go0 hp w2061 he hS1 h2 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · have h4 := gt64 h3.hc.1
    rw [cenv_reg, cenv_reg, hL.n15, ecx, nlit (by omega)] at h4
    omega
  · exact e2069_run hp hmc he hS (n - (i + 1)) (i + 1) st3 (hL.walk h3 (fun _ ↦ rfl) (h3.pv rfl 8 rfl) (by decide))
      (Nat.lt_succ_self _) (by omega) ((h3.hm.rg .r14 _ rfl).trans ecx) h3.pc

/-- **The line's end**: `n` bytes with the line feed, if there is one, the last one's position in RAX. A carriage return
before the line feed goes with it. -/
theorem e1962_run (hp : NativeRustcX64.Placed code k) (hmc : MemchrSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (h12 : reg st.data .r12 = Q)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 n) (hax : reg st.data .rax = BitVec.ofNat 64 (n - 1)) (h0 : 0 < n)
    (hn : n ≤ N.toNat) (hpc : st.pc = Host.addrOf (k + 1962)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hS1 : fsz ≤ S := by omega
  have hN := N.isLt
  -- From directive `1975`: RCX is `0`, or the text's address if two bytes go.
  have join : ∀ st1 : MachineState, FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st1.data → reg st1.data .r12 = Q →
      reg st1.data .rax = BitVec.ofNat 64 (n - 1) →
      (reg st1.data .rcx = 0#64 ∨ (reg st1.data .rcx = Q ∧ 2 ≤ n ∧ reg st1.data .r15 = BitVec.ofNat 64 (n - 2))) →
      st1.pc = Host.addrOf (k + 1975) →
      Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st1 := by
    intro st1 h1 e12 eax hcx hs
    refine h1.pv.go0 hp w1975 he hS1 hs 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st2 h2 ↦ ?_, trivial⟩
    have hF := h1.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)
    have v12 : reg st2.data .r12 = (Sym.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)))
      (.reg .rcx) (.reg .r12)).eval (cenv m0 [] [] st1.data (Host.addrOf (k + 0)).toBitVec) := h2.hm.rg .r12 _ rfl
    have v15 : reg st2.data .r15 = (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0))
      (.reg .rax) (.reg .r15)).eval (cenv m0 [] [] st1.data (Host.addrOf (k + 0)).toBitVec) := h2.hm.rg .r15 _ rfl
    by_cases hz : reg st1.data .rcx = 0
    · have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
          (cenv m0 [] [] st1.data (Host.addrOf (k + 0)).toBitVec) = true := by
        rw [eq64, and64]
        exact decide_eq_true hz
      rw [HashSet.ite_false (by rw [SBool.eval, hc]; rfl)] at v12
      rw [HashSet.ite_true hc] at v15
      exact e1979_run hp hmc he hS hF (v12.trans e12) (n := n - 1) (by rw [v15, cenv_reg, eax, nlit (by omega)])
        (by omega) h2.pc
    · have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
          (cenv m0 [] [] st1.data (Host.addrOf (k + 0)).toBitVec) = false := by
        rw [eq64, and64]
        exact decide_eq_false hz
      obtain ⟨f1, f2, f3⟩ := hcx.resolve_left hz
      rw [HashSet.ite_true (by rw [SBool.eval, hc]; rfl)] at v12
      rw [HashSet.ite_false hc] at v15
      exact e1979_run hp hmc he hS hF (v12.trans f1) (n := n - 2) (by rw [v15, cenv_reg, f3, nlit (by omega)])
        (by omega) h2.pc
  refine h.pv.goR hp w1962 he hS1 hpc 0 (by decide +kernel) (h.text (o := n - 1) (by omega))
    (fun _ ↦ alias0 (by rw [add64, cenv_reg, cenv_reg, h12, hax])) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hF := h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
    have e12 := (h1.hm.rg .r12 _ rfl).trans h12
    have e15 := (h1.hm.rg .r15 _ rfl).trans h15
    have eax := (h1.hm.rg .rax _ rfl).trans hax
  · exact e1979_run hp hmc he hS hF e12 (n := n) (by rw [show reg st1.data .r15 = _ from e15, nlit (by omega)]) hn h1.pc
  refine hF.pv.go0 hp w1965 he hS1 h1.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, trivial⟩
  all_goals
    have hF2 := hF.move (h2.pv rfl 8 rfl) (h2.same0.sub mem_path)
    have e122 := (h2.hm.rg .r12 _ rfl).trans e12
    have eax2 := (h2.hm.rg .rax _ rfl).trans eax
  · refine hF2.pv.go0 hp w1973 he hS1 h2.pc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact join st3 (hF2.move (h3.pv rfl 8 rfl) (h3.same0.sub mem_path)) ((h3.hm.rg .r12 _ rfl).trans e122)
      ((h3.hm.rg .rax _ rfl).trans eax2) (.inl (h3.hm.rg .rcx _ rfl)) h3.pc
  · have h2n : 2 ≤ n := by
      refine Nat.lt_of_le_of_ne h0 fun h4 ↦ ne64 h2.hc.1 ?_
      rw [cenv_reg, eax, ← h4]
      rfl
    have e152 : reg st2.data .r15 = BitVec.ofNat 64 (n - 2) := (h2.hm.rg .r15 _ rfl).trans (by
      rw [lit_sub (j := 2) (by decide), cenv_reg, e15, ofNat_sub h2n])
    refine hF2.pv.goR hp w1968 he hS1 h2.pc 0 (by decide +kernel) (hF2.text (o := n - 2) (by omega))
      (fun _ ↦ alias0 (by rw [add64, cenv_reg, cenv_reg, e122, e152])) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    refine join st3 (hF2.move (h3.pv rfl 8 rfl) (h3.same0.sub mem_path)) ((h3.hm.rg .r12 _ rfl).trans e122)
      ((h3.hm.rg .rax _ rfl).trans eax2) ?_ h3.pc
    have v : reg st3.data .rcx = _ := h3.hm.rg .rcx _ rfl
    rw [v, Sym.eval]
    split
    · exact .inl rfl
    · exact .inr ⟨e122, h2n, (h3.hm.rg .r15 _ rfl).trans e152⟩

/-- **The text is parsed**, from directive `1872`. -/
theorem parse_run (hp : NativeRustcX64.Placed code k) (hmc : MemchrSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (hpc : st.pc = Host.addrOf (k + 1872)) :
    Eventually (step1 Host.exe) (ParseEnd rt S k σ0 tb R m0 l C P E D Q N e) st := by
  have hS1 : fsz ≤ S := by omega
  have hN := N.isLt
  refine h.pv.go0 hp w1872 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hF := h.move (h1.pv rfl 8 rfl) (h1.same0.sub mem_path)
  obtain ⟨σ, hC⟩ := hF.pv.cr
  have e12 : reg st1.data .r12 = Q := (h1.hm.rg .r12 _ rfl).trans (h.pv.ld (by simp))
  have e15 : reg st1.data .r15 = N := (h1.hm.rg .r15 _ rfl).trans (h.pv.ld (by simp))
  have hrd := hF.rd (o := 0) (n := N.toNat) (by omega)
  rw [BitVec.add_zero] at hrd
  refine Eventually.bind (Newline.search hp (b := Q.toNat) (n := N.toNat) (p0 := 0) ⟨by rw [e12], by rw [e15],
    by rw [e12]; exact hrd, he.own_rd hC.body.kept (by simp [topoImageOwn]),
    he.own_rd hC.body.kept (by simp [topoImageOwn]), he.own_rd hC.body.kept (by simp [topoImageOwn])⟩
    (congrArg BitVec.toNat (h1.hm.rg .rax _ rfl)) (Nat.zero_le _) h1.pc) fun st2 ⟨hk, h2⟩ ↦ ?_
  have hF2 := hF.kp hk rfl
  have e122 := (hk.regs .r12 rfl).trans e12
  have e152 := (hk.regs .r15 rfl).trans e15
  rcases h2 with h2 | ⟨h2, i, -, hi, eax, edx, -⟩
  · refine hF2.pv.go0 hp w1958 he hS1 h2 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ .done _ (.inl ⟨.inr h3.pc, hF2.move (h3.pv rfl 8 rfl) (h3.same0.sub mem_path)⟩), fun st3 h3 ↦ ?_,
        trivial⟩
    have h0 : 0 < N.toNat := Nat.pos_of_ne_zero fun h0 ↦ ne64 h3.hc.1 (by
      rw [cenv_reg, e152]
      exact BitVec.eq_of_toNat_eq h0)
    refine e1962_run hp hmc he hS (hF2.move (h3.pv rfl 8 rfl) (h3.same0.sub mem_path)) ((h3.hm.rg .r12 _ rfl).trans
        e122)
      (n := N.toNat) ((h3.hm.rg .r15 _ rfl).trans (by rw [ofNat_self]; exact e152)) ((h3.hm.rg .rax _ rfl).trans ?_)
      h0
      (Nat.le_refl _) h3.pc
    rw [sub_lit (j := 1) (by decide), cenv_reg, e152, ofNat_sub h0, ofNat_self]
  · refine hF2.pv.go0 hp w1956 he hS1 h2 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact e1962_run hp hmc he hS (hF2.move (h3.pv rfl 8 rfl) (h3.same0.sub mem_path)) ((h3.hm.rg .r12 _ rfl).trans
      e122) (n := i + 1) ((h3.hm.rg .r15 _ rfl).trans (by rw [cenv_reg, ← edx, ofNat_self]))
      ((h3.hm.rg .rax _ rfl).trans (by rw [cenv_reg, Nat.add_sub_cancel, ← eax, ofNat_self])) (Nat.succ_pos _)
          hi h3.pc

end

end

end ProverAsm.Runtime.Topo.PerfCores
