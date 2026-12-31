module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the state in the lines of `/proc/self/cgroup` (x86-64)

Directives `144` to `474` fold the file's lines into one cgroup: its path, and whether it is of version 2. A cgroup is a
capacity `c`, a block at `q` and a length; `c` is `-1` if there is none yet (`cgB`).

- `Fs`: the state in a line. `Rest`: the text after the line, in RBX and R15, is shorter than `N`; that is only so if
  the
  line ended in a newline (RBP), and without one no other line follows.
- `Next`: what a line reaches: the fold's end, or a shorter text at `144`, `146` or `152`.
- The exits: `e466_run`, `e471_run`, `e474_run`, `e1413_run`, `e434_run`, `e436_run`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Cgroup

@[expose] public section

/-- The capacity that says that there is no cgroup. -/
abbrev noCg : BitVec 64 := 18446744073709551615#64

/-- The cgroup's block. -/
def cgB (c q : BitVec 64) : List Blk := if c = noCg then [] else bufBlk q c.toNat

/-- The frame's words in the fold: the buffer, the cgroup's address and length. -/
abbrev base (cap p q len : BitVec 64) : List (Nat × BitVec 64) := [(112, cap), (120, p), (104, q), (16, len)]

/-- The line ended in a newline. -/
def Nl (m : MachineData) : Prop := (reg m .rbp).setWidth 8 = 10#8

/-- **The text after the line**: a part of the buffer, shorter than `N` if the line ended in a newline. -/
def Rest (cap p : BitVec 64) (N : Nat) (m : MachineData) : Prop :=
  ∃ o, reg m .rbx = p + BitVec.ofNat 64 o ∧ o + (reg m .r15).toNat ≤ cap.toNat ∧ (Nl m → (reg m .r15).toNat < N)

/-- **The state in a line**, `xs` more words of the frame. -/
structure Fs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (N : Nat) (xs : List (Nat × BitVec 64)) (cap p c q len : BitVec 64) (m : MachineData) : Prop where
  cr : ∃ σ, Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat ++ cgB c q) (xs ++ base cap p q len) m
  le : c ≠ noCg → len.toNat ≤ c.toNat
  rest : Rest cap p N m

/-- **The start of a line** with `n` bytes left. -/
def Line [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (n : Nat) (st : MachineState) : Prop :=
  (reg st.data .r15).toNat = n ∧ ∃ cap p c q len,
    (st.pc = Host.addrOf (k + 144) ∧ reg st.data .r13 = c ∧ Fs rt S σ0 tb R m0 (n + 1) [] cap p c q len st.data) ∨
    (st.pc = Host.addrOf (k + 146) ∧ reg st.data .r8 = c ∧ Fs rt S σ0 tb R m0 (n + 1) [] cap p c q len st.data) ∨
    (st.pc = Host.addrOf (k + 152) ∧ reg st.data .r8 = c ∧ 0 < n ∧
      Fs rt S σ0 tb R m0 (n + 1) [(48, c)] cap p c q len st.data)

/-- **What a line reaches**: the fold's end, or a shorter text. -/
def Next [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (N : Nat) (st : MachineState) : Prop :=
  FoldEnd rt S k σ0 tb R m0 st ∨ ∃ n < N, Line rt S k σ0 tb R m0 n st

end

set_option Elab.async false

sym_walk w434 := run code jumpTargets [144, 524] 434 frameS
sym_walk w436 := run code jumpTargets [144, 476, 524, 1422] 436 frameS
sym_walk w466 := run code jumpTargets [476, 524, 1422] 466 frameS
sym_walk w471 := run code jumpTargets [476, 1422] 471 frameS
sym_walk w474 := run code jumpTargets [476, 1422] 474 frameS
sym_walk w1413 := run code jumpTargets [476, 1422] 1413 frameS

public section

/-! ## Values -/

theorem nl_of [Kraken.Labels] {env : Env} (h : (SBool.cmp .eq .W8 (.reg .rbp) (.lit 10)).eval env = true) :
    (env.regs .rbp).setWidth 8 = 10#8 := by
  simp only [SBool.eval, CmpOp.apply, beq_iff_eq] at h
  exact h

theorem eqv [Kraken.Labels] {env : Env} {a b : Sym} (h : (SBool.cmp .eq .W64 a b).eval env = true) :
    a.eval env = b.eval env := of_decide_eq_true (eq64.symm.trans h)

theorem nev [Kraken.Labels] {env : Env} {a b : Sym} (h : (SBool.cmp .eq .W64 a b).eval env = false) :
    a.eval env ≠ b.eval env := of_decide_eq_false (eq64.symm.trans h)

theorem pos_of_ne {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ h (BitVec.eq_of_toNat_eq h0)

/-- What is left after the first `j` bytes and one more. -/
theorem sub_next {a : BitVec 64} {m j : Nat} (h : a.toNat = m) (hj : j < m) :
    (a - (BitVec.ofNat 64 j + BitVec.ofNat 64 1)).toNat = m - (j + 1) := by
  have := a.isLt
  rw [← BitVec.ofNat_add, nsub (by rw [nlit (by omega)]; omega), nlit (by omega), h]

/-! ## The text after the line -/

section
variable {cap p : BitVec 64} {N : Nat} {m m1 : MachineData}

theorem Rest.eq (h : Rest cap p N m) (h1 : reg m1 .rbx = reg m .rbx) (h2 : reg m1 .rbp = reg m .rbp)
    (h3 : reg m1 .r15 = reg m .r15) : Rest cap p N m1 := by
  obtain ⟨o, a, b, c⟩ := h
  exact ⟨o, h1.trans a, by rw [h3]; exact b, by unfold Nl at *; rw [h2, h3]; exact c⟩

/-- Through a call. -/
theorem Rest.sav (h : Rest cap p N m) (hs : ∀ r, calleeSaved r = true → reg m1 r = reg m r) : Rest cap p N m1 :=
  h.eq (hs .rbx rfl) (hs .rbp rfl) (hs .r15 rfl)

theorem Rest.kp {cl : List Reg64} (h : Rest cap p N m) (hk : Kp cl m m1)
    (hc : cl.contains .rbx = false ∧ cl.contains .rbp = false ∧ cl.contains .r15 = false) : Rest cap p N m1 :=
  h.eq (hk.regs _ hc.1) (hk.regs _ hc.2.1) (hk.regs _ hc.2.2)

/-- Through a walk that leaves the three registers. -/
theorem Rest.leaf [Kraken.Labels] {m0 : MachineData} {Ws Rs : List Blk} {ret : BitVec 64} {S1 : SState}
    (h : Rest cap p N m) (hm : Match (cenv m0 Ws Rs m ret) S1 m1) (hk : keepsAll [.rbx, .rbp, .r15] S1 = true) :
    Rest cap p N m1 := by
  have g : ∀ r ∈ [Reg64.rbx, .rbp, .r15], reg m1 r = reg m r := fun r hr ↦
    hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hk r hr))
  exact h.eq (g _ (by simp)) (g _ (by simp)) (g _ (by simp))

/-- The text from here on. -/
theorem Rest.now (h : Rest cap p N m) : Rest cap p ((reg m .r15).toNat + 1) m :=
  let ⟨o, a, b, _⟩ := h
  ⟨o, a, b, fun _ ↦ Nat.lt_succ_self _⟩

theorem Rest.lt (h : Rest cap p N m) (hn : Nl m) : (reg m .r15).toNat < N :=
  let ⟨_, _, _, c⟩ := h
  c hn

end

section
variable [Kraken.Labels] {rt : Runtime} {S N : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
    {m0 m m1 : MachineData}
  {xs ys ex : List (Nat × BitVec 64)} {cap p c q len : BitVec 64}

omit [Kraken.Labels] in
theorem buf_mem : ∀ b ∈ bufBlk p cap.toNat, b ∈ bufBlk p cap.toNat ++ cgB c q := fun _ h ↦ List.mem_append_left _ h

theorem Fs.now (h : Fs rt S σ0 tb R m0 N xs cap p c q len m) :
    Fs rt S σ0 tb R m0 ((reg m .r15).toNat + 1) xs cap p c q len m := ⟨h.cr, h.le, h.rest.now⟩

/-- Fewer words. -/
theorem Fs.sub (h : Fs rt S σ0 tb R m0 N xs cap p c q len m) (hs : ∀ x ∈ ys, x ∈ xs) :
    Fs rt S σ0 tb R m0 N ys cap p c q len m :=
  let ⟨σ, hC⟩ := h.cr
  ⟨⟨σ, hC.withFr (hC.fr.sub fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (hs x h))
    fun h ↦ List.mem_append_right _ h)⟩, h.le, h.rest⟩

/-- After a stretch that only reads. -/
theorem Fs.kp {cl : List Reg64} (h : Fs rt S σ0 tb R m0 N xs cap p c q len m) (hk : Kp cl m m1)
    (hc : cl.contains .rsp = false ∧ cl.contains .rbx = false ∧ cl.contains .rbp = false ∧ cl.contains .r15 = false) :
    Fs rt S σ0 tb R m0 N xs cap p c q len m1 :=
  let ⟨σ, hC⟩ := h.cr
  ⟨⟨σ, hC.kp hk hc.1⟩, h.le, h.rest.kp hk hc.2⟩

/-- **The state without a cgroup.** -/
theorem Fs.none (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat ++ L) (xs ++ base cap p q len) m)
    (hr : Rest cap p N m) : Fs rt S σ0 tb R m0 N xs cap p noCg q len m :=
  ⟨⟨σ, by rw [cgB, ite_eq_left rfl, List.append_nil]; exact hC.leak List.perm_append_comm⟩, fun h ↦ absurd rfl h, hr⟩

omit [Kraken.Labels] in
theorem base_miss {lim : List (Nat × Nat × Nat)} (h : missOk ([112, 120, 104, 16] ++ pu.map (·.2) ++ [fsz]) lim = true)
    :
    missOk (kept (base cap p q len)) lim = true := miss_of [112, 120, 104, 16] rfl h

omit [Kraken.Labels] in
theorem base_ok : keptOk (base cap p q len) = true := keptOk_of [112, 120, 104, 16] rfl (by decide +kernel)

end

/-! ## The exits -/

section
variable [Host] {rt : Runtime} {S k N N' : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {xs ex : List (Nat × BitVec 64)} {cap p c q len : BitVec 64} {st : MachineState}

/-- **A cgroup found.** -/
theorem found (hpc : st.pc = Host.addrOf (k + 476) ∨ st.pc = Host.addrOf (k + 1422)) (hc : c ≠ noCg)
    (hle : len.toNat ≤ c.toNat) (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat ++ cgB c q) ex st.data)
    (hsub : ∀ x ∈ (48, c) :: base cap p q len, x ∈ ex) : FoldEnd rt S k σ0 tb R m0 st := by
  rw [cgB, ite_eq_right hc] at hC
  have h1 := hC.withFr (ex' := [(112, cap), (120, p), (48, c), (104, q), (16, len)]) (hC.fr.sub fun x hx ↦ hsub x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h <;> simp [h]))
  exact .inl (hpc.elim (fun h ↦ ⟨476, .inl rfl, cap, p, c, q, len, ⟨h, σ, h1⟩, hle⟩)
    fun h ↦ ⟨1422, .inr rfl, cap, p, c, q, len, ⟨h, σ, h1⟩, hle⟩)

/-- **No cgroup.** -/
theorem notFound (hpc : st.pc = Host.addrOf (k + 524)) (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat ++ L) ex
    st.data)
    (hsub : ∀ x ∈ [(112, cap), (120, p)], x ∈ ex) : FoldEnd rt S k σ0 tb R m0 st :=
  .inr (.inl ⟨cap, p, hpc, σ, (hC.leak List.perm_append_comm).withFr (hC.fr.sub hsub)⟩)

omit [Host] in
theorem two_sub : ∀ x ∈ [(112, cap), (120, p)], x ∈ xs ++ base cap p q len := fun _ hx ↦
  List.mem_append_right _ (List.mem_append_left [(104, q), (16, len)] hx)

theorem next144 (hF : Fs rt S σ0 tb R m0 N [] cap p c q len st.data) (hn : Nl st.data) (h13 : reg st.data .r13 = c)
    (hpc : st.pc = Host.addrOf (k + 144)) : Next rt S k σ0 tb R m0 N st :=
  .inr ⟨_, hF.rest.lt hn, rfl, cap, p, c, q, len, .inl ⟨hpc, h13, hF.now⟩⟩

theorem next146 (hF : Fs rt S σ0 tb R m0 N [] cap p c q len st.data) (hn : Nl st.data) (h8 : reg st.data .r8 = c)
    (hpc : st.pc = Host.addrOf (k + 146)) : Next rt S k σ0 tb R m0 N st :=
  .inr ⟨_, hF.rest.lt hn, rfl, cap, p, c, q, len, .inr (.inl ⟨hpc, h8, hF.now⟩)⟩

theorem next152 (hF : Fs rt S σ0 tb R m0 N [(48, c)] cap p c q len st.data) (hn : Nl st.data)
    (h8 : reg st.data .r8 = c) (h15 : reg st.data .r15 ≠ 0) (hpc : st.pc = Host.addrOf (k + 152)) :
    Next rt S k σ0 tb R m0 N st :=
  .inr ⟨_, hF.rest.lt hn, rfl, cap, p, c, q, len, .inr (.inr ⟨hpc, h8, pos_of_ne h15, hF.now⟩)⟩

/-- From `466`: no line is left, the cgroup's capacity is in R8. -/
theorem e466_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N' xs cap p c q len st.data) (h8 : reg st.data .r8 = c)
    (hpc : st.pc = Host.addrOf (k + 466)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, -⟩ := hF
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w466 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 48, 56)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ .done _ (.inl (notFound h.pc (h.cr 8 rfl) (two_sub (xs := [])))), fun st1 h ↦ ?_, fun st1 h ↦ ?_,
      trivial⟩
  · have hc : c ≠ noCg := h8 ▸ nev h.hc.2.1
    exact .done _ (.inl (found (.inr h.pc) hc (hle hc) ((h.cr 8 rfl).addW (o := 48) (x := c)
      (h.word (by decide) (v := .reg .r8) (by decide +kernel) h8)) fun _ h ↦ h))
  · have hc : c ≠ noCg := h8 ▸ nev h.hc.2.1
    exact .done _ (.inl (found (.inl h.pc) hc (hle hc) ((h.cr 8 rfl).addW (o := 48) (x := c)
      (h.word (by decide) (v := .reg .r8) (by decide +kernel) h8)) fun _ h ↦ h))

/-- From `471`: a cgroup, its capacity in R13. -/
theorem e471_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N' xs cap p c q len st.data) (h13 : reg st.data .r13 = c) (hc : c ≠ noCg)
    (hpc : st.pc = Host.addrOf (k + 471)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, -⟩ := hF
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w471 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 48, 56)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · exact .done _ (.inl (found (.inr h.pc) hc (hle hc) ((h.cr 8 rfl).addW (o := 48) (x := c)
      (h.word (by decide) (v := .reg .r13) (by decide +kernel) h13)) fun _ h ↦ h))
  · exact .done _ (.inl (found (.inl h.pc) hc (hle hc) ((h.cr 8 rfl).addW (o := 48) (x := c)
      (h.word (by decide) (v := .reg .r13) (by decide +kernel) h13)) fun _ h ↦ h))

/-- From `474`: a cgroup, its capacity in the frame. -/
theorem e474_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N' [(48, c)] cap p c q len st.data) (hc : c ≠ noCg)
    (hpc : st.pc = Host.addrOf (k + 474)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, -⟩ := hF
  exact Cr.step0 (j := 0) (ex' := (48, c) :: base cap p q len) hp w474 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
    (miss_of [48, 112, 120, 104, 16] rfl (by decide +kernel))
    ⟨fun st1 h ↦ .done _ (.inl (found (.inr h.pc) hc (hle hc) (h.cr 8 rfl) fun _ h ↦ h)),
      fun st1 h ↦ .done _ (.inl (found (.inl h.pc) hc (hle hc) (h.cr 8 rfl) fun _ h ↦ h)), trivial⟩

/-- From `1413`: a cgroup, its capacity in R8, after a line without a newline. -/
theorem e1413_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N' xs cap p c q len st.data) (h8 : reg st.data .r8 = c) (hc : c ≠ noCg)
    (hpc : st.pc = Host.addrOf (k + 1413)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, -⟩ := hF
  have hq : (Sym.load 0 104 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = q :=
    hC.fr.load (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  refine Cr.step0 (j := 0) (ex' := [(112, cap), (120, p), (16, len)]) hp w1413 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [(0, 48, 56), (0, 104, 112)] (by decide +kernel) rfl
    (fun x hx ↦ List.mem_append_right _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h])) (miss_of [112, 120, 16] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  all_goals
    have hC1 := ((h.cr 8 rfl).addW (o := 104) (x := q) (h.word (by decide) (v := .load 0 104 8) (by decide +kernel)
      hq)).addW (o := 48) (x := c) (h.word (by decide) (v := .reg .r8) (by decide +kernel) h8)
    refine .done _ (.inl (found (by first | exact .inl h.pc | exact .inr h.pc) hc (hle hc) hC1 fun x hx ↦ ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h <;> simp [h]

/-- From `434`: no cgroup, the next line. -/
theorem e434_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N xs cap p noCg q len st.data) (hpc : st.pc = Host.addrOf (k + 434)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, hr⟩ := hF
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w434 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ .done _ (.inl (notFound h.pc (h.cr 8 rfl) (two_sub (xs := [])))), trivial⟩
  have hn : Nl st1.data := by
    unfold Nl
    rw [show reg st1.data .rbp = reg st.data .rbp from h.hm.regs .rbp _ rfl]
    exact nl_of h.hc.1
  exact .done _ (next144 ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩ hn (h.hm.regs .r13 _ rfl) h.pc)

/-- From `436`: the line's cgroup, its capacity in R13; the next line. -/
theorem e436_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hF : Fs rt S σ0 tb R m0 N xs cap p c q len st.data) (h13 : reg st.data .r13 = c)
    (hpc : st.pc = Host.addrOf (k + 436)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  obtain ⟨⟨σ, hC⟩, hle, hr⟩ := hF
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w436 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 48, 56)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ .done _ (.inl (notFound h.pc (h.cr 8 rfl) (two_sub (xs := [])))), fun st1 h ↦ ?_,
      fun st1 h ↦ ?_, trivial⟩
  · have hn : Nl st1.data := by
      unfold Nl
      rw [show reg st1.data .rbp = reg st.data .rbp from h.hm.regs .rbp _ rfl]
      exact nl_of h.hc.1
    exact .done _ (next144 ⟨⟨σ, h.cr 8 rfl⟩, hle, hr.leaf h.hm (by decide +kernel)⟩ hn
      ((h.hm.regs .r13 _ rfl).trans h13) h.pc)
  all_goals
    have hc : c ≠ noCg := h13 ▸ nev h.hc.2.1
    exact .done _ (.inl (found (by first | exact .inl h.pc | exact .inr h.pc) hc (hle hc) ((h.cr 8 rfl).addW (o := 48)
      (x := c) (h.word (by decide) (v := .reg .r13) (by decide +kernel) h13)) fun _ h ↦ h))

end

end

end Cgroup

end ProverAsm.Runtime.Topo.PerfCores
