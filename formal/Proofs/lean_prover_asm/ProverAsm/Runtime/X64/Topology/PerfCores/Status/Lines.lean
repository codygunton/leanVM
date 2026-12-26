module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.StatusNl
public import ProverAsm.Runtime.X64.Topology.PerfCores.Status.Calls
public import ProverAsm.Runtime.X64.Topology.PerfCores.Status.Text
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the line of the process status with the allowed CPUs

Directives `684` to `833`: the text of `n` bytes at `B` is read line by line, each without its `\n` or `\r\n`, until one
starts with `Cpus_allowed_list:`. `lines_run`: from `684` to `834` with such a line, or to `1395` without. What
follows the key is a text by itself, which `trim_matches` needs: a line starts and ends next to an ASCII byte, and the
key's last byte is one.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Status

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The status' address and capacity and the count, in the frame. -/
abbrev stW (B cnt cap : BitVec 64) : List (Nat × BitVec 64) := [(56, B), (64, cnt), (104, cap)]

/-- `Cpus_allowed_list:`. -/
def keyLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.31"

/-- **The state with the status**: a text of `n` bytes in the block at `B`. -/
structure Ln [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  cr : ∃ σ, Cr rt S σ0 tb R m0 8 σ (bufBlk B cap.toNat) (stW B cnt cap) m
  le : n ≤ cap.toNat
  txt : StrAt m.dmem B n
  rbp : (reg m .rbp).toNat = n

/-- **At a line's start** `p`. -/
structure Top [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (n p : Nat) (m : MachineData) : Prop where
  ln : Ln rt S σ0 tb R m0 B cnt cap n m
  hp : p ≤ n
  edge : Edge m.dmem B n p
  rsi : reg m .rsi = B
  rax : (reg m .rax).toNat = p
  rbx : (reg m .rbx).toNat = p

/-- **In the line** from `p` to `q`: the next starts at `q`, unless R14 says that this is the last. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (n p q : Nat) (m : MachineData) : Prop where
  ln : Ln rt S σ0 tb R m0 B cnt cap n m
  hp : p < q
  hq : q ≤ n
  ep : Edge m.dmem B n p
  eq : Edge m.dmem B n q
  nx : (reg m .r14).toNat % 2 ^ 8 = 0 → (reg m .rbx).toNat = q ∧ (reg m .r15).toNat = q

/-- **The line without its end**: `c` bytes at `p`. -/
structure Cut [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (n p q c : Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ0 tb R m0 B cnt cap n p q m
  r13 : reg m .r13 = B + BitVec.ofNat 64 p
  r12 : (reg m .r12).toNat = c
  hc : p + c ≤ q
  ec : Edge m.dmem B n (p + c)

/-- **No line with the key**: `1395`. -/
def NoKey [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1395) ∧ (∃ σ, Cr rt S σ0 tb R m0 8 σ (bufBlk B cap.toNat) (stW B cnt cap) st.data) ∧
    reg st.data .rsi = B

/-- **The key's line**: `834`, a line of `c` bytes at R13, `18` of them the key's. -/
def Found [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 834) ∧ (∃ σ, Cr rt S σ0 tb R m0 8 σ (bufBlk B cap.toNat) (stW B cnt cap) st.data) ∧
    ∃ p c, reg st.data .r13 = B + BitVec.ofNat 64 p ∧ (reg st.data .r12).toNat = c ∧ 18 ≤ c ∧ p + c ≤ cap.toNat ∧
      StrAt st.data.dmem (B + BitVec.ofNat 64 (p + 18)) (c - 18)

end

set_option Elab.async false

sym_walk w684 := run code jumpTargets [698, 793] 684 (roS [] [] [] [] [])
sym_walk w793 := run code jumpTargets [800, 1395] 793 (roS [] [] [] [] [])
sym_walk w800 := run code jumpTargets [805, 820] 800 (roS [] [] [] [] [])
sym_walk w805 := run code jumpTargets [810, 820] 805
  (roS [1] [] [] [(.bin .add .W64 (.reg .r13) (.reg .rax), 0, 0)] [])
sym_walk w810 := run code jumpTargets [820] 810
  (roS [1] [] [] [(.bin .add .W64 (.reg .r13) (.reg .r12), 0, 0)] [])
sym_walk w820 := run code jumpTargets [680, 1395] 820 (slotS "bcmp")
sym_walk w829 := run code jumpTargets [680, 834] 829
  (wst [840, 16, 16] [1, 2] [(.rsp, .ptr 0 8)] [(".LCPI584_5", 1), (".LCPI584_4", 2)] [] []
    [alignFact 1 16, alignFact 2 16])
sym_walk w680 := run code jumpTargets [684, 1395] 680 (roS [] [] [] [] [])

public section

/-! ## Values -/

/-- A test of a register's low part with itself. -/
theorem test_zero [Kraken.Labels] {env : Env} {w : Width} {a : Sym} :
    (SBool.cmp .eq w (.bin .and w a a) (.lit 0)).eval env = true ↔ (a.eval env).toNat % 2 ^ w.bits = 0 := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, beq_iff_eq, BitVec.and_self]
  rw [← BitVec.toNat_inj, toNat_low, toNat_low, toNat_ext, toNat_low, Nat.mod_mod,
    show (BitVec.ofNat 64 0).toNat = 0 from rfl, Nat.zero_mod]

/-- `movb $1`. -/
theorem merge_one (x : BitVec 64) : (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 2 ^ 8 = 1 := by
  have h1 : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = low .W8 (BitVec.ofNat 64 1) :=
    setWidth_replaceLow x _
  have h2 := congrArg BitVec.toNat h1
  rw [toNat_low, toNat_low] at h2
  exact h2

theorem st_miss {B cnt cap : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h : missOk ([56, 64, 104] ++ pu.map (·.2) ++ [fsz]) lim = true) : missOk (kept (stW B cnt cap)) lim = true := h

theorem st_keep {B cnt cap : BitVec 64} : keptOk (stW B cnt cap) = true := by
  show (([56, 64, 104] : List Nat) ++ pu.map (fun q : Reg64 × Nat ↦ q.2) ++ [fsz]).all
    (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
  decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk}
  {m0 m m1 : MachineData} {B cnt cap : BitVec 64} {n p q c : Nat} {cl : List Reg64}

theorem Ln.kp (h : Ln rt S σ0 tb R m0 B cnt cap n m) (hk : Kp cl m m1) (h1 : cl.contains .rsp = false)
    (h2 : cl.contains .rbp = false) : Ln rt S σ0 tb R m0 B cnt cap n m1 :=
  ⟨h.cr.imp fun _ hC ↦ hC.kp hk h1, h.le, by rw [hk.mem]; exact h.txt, by rw [hk.regs .rbp h2]; exact h.rbp⟩

omit [Kraken.Labels] in
/-- The text's block, if it has a byte. -/
theorem buf_mem {B : BitVec 64} {c : Nat} (h : 0 < c) : (B, c) ∈ bufBlk B c := by
  rw [show bufBlk B c = [(B, c)] from ite_eq_right (by omega)]
  exact List.mem_singleton_self _

theorem Ln.rd (h : Ln rt S σ0 tb R m0 B cnt cap n m) : Rd m.dmem B n := by
  obtain ⟨σ, hC⟩ := h.cr
  have hle := h.le
  by_cases h0 : n = 0
  · subst h0
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt B.isLt⟩
  · exact (hC.blkRd (buf_mem (by omega))).take hle

/-- The text is the same if the block is. -/
theorem Ln.same (h : Ln rt S σ0 tb R m0 B cnt cap n m) {m2 : MachineData} (hs : Same (bufBlk B cap.toNat) m1 m2) :
    Agr B n m1.dmem m2.dmem := fun i hi ↦ by
  have hle := h.le
  exact hs _ (buf_mem (by omega)) _ (Nat.lt_of_lt_of_le (inRange_at h.rd.2 hi) hle)

theorem Mid.kp (h : Mid rt S σ0 tb R m0 B cnt cap n p q m) (hk : Kp cl m m1)
    (hc : ([.rsp, .rbp, .r14, .rbx, .r15].all fun r ↦ !cl.contains r) = true) :
    Mid rt S σ0 tb R m0 B cnt cap n p q m1 := by
  have hc : ∀ r ∈ [Reg64.rsp, .rbp, .r14, .rbx, .r15], cl.contains r = false := fun r hr ↦
    Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hc r hr)
  refine ⟨h.ln.kp hk (hc _ (by simp)) (hc _ (by simp)), h.hp, h.hq, by rw [hk.mem]; exact h.ep,
    by rw [hk.mem]; exact h.eq, ?_⟩
  rw [hk.regs .r14 (hc _ (by simp)), hk.regs .rbx (hc _ (by simp)), hk.regs .r15 (hc _ (by simp))]
  exact h.nx

/-- The line at a state with the same text and registers. -/
theorem Cut.agr {σ : RtState} (h : Cut rt S σ0 tb R m0 B cnt cap n p q c m)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk B cap.toNat) (stW B cnt cap) m1) (ha : Agr B n m.dmem m1.dmem)
    (hr : ∀ r ∈ [Reg64.rbp, .r14, .rbx, .r15, .r12, .r13], reg m1 r = reg m r) :
    Cut rt S σ0 tb R m0 B cnt cap n p q c m1 := by
  obtain ⟨⟨hL, h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h
  refine ⟨⟨⟨⟨_, hC⟩, hL.le, strAt_agr hL.txt ha, ?_⟩, h1, h2, h3.agr (by omega) ha, h4.agr h2 ha, ?_⟩, ?_, ?_, h8,
    h9.agr (by omega) ha⟩
  · rw [hr .rbp (by simp)]
    exact hL.rbp
  · rw [hr .r14 (by simp), hr .rbx (by simp), hr .r15 (by simp)]
    exact h5
  · rw [hr .r13 (by simp)]
    exact h6
  · rw [hr .r12 (by simp)]
    exact h7

/-- **The key's last byte**, `:`. -/
theorem key_end (he : Ent rt S σ0 tb m0) {σ : RtState} {L : List Blk}
    (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) :
    m.dmem.get? ((Kraken.label! keyLabel).toBitVec + BitVec.ofNat 64 17) = some 58 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := he.img
  have h1 := hs (keyLabel, [67, 112, 117, 115, 95, 97, 108, 108, 111, 119, 101, 100, 95, 108, 105, 115, 116, 58])
    (by decide +kernel) 17 (by decide)
  have hr : ((Kraken.label! keyLabel).toBitVec, 18) ∈ topoImageReads := own_img (by decide +kernel)
  have hin := he.img_still hr (inRange_at (he.img.1 _ hr).2.1 (i := 17) (show 17 < 18 by decide))
  exact (hB.get_eq hin.1 hin.2).trans h1

omit [Kraken.Labels] in
/-- The same bytes at an offset. -/
theorem bytes_at {d : DataMem} {a b : BitVec 64} {k i : Nat}
    (h : NativeRustcX64.bytesOf d a k = NativeRustcX64.bytesOf d b k)
    (hi : i < k) (hb : (d.get? (b + BitVec.ofNat 64 i)).isSome) {x : UInt8}
    (ha : d.get? (a + BitVec.ofNat 64 i) = some x) : d.get? (b + BitVec.ofNat 64 i) = some x := by
  have h1 := congrArg (·[i]?) h
  simp only [NativeRustcX64.bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, ha, Option.getD_some,
    Option.some.injEq] at h1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  rw [hy, Option.getD_some] at h1
  rw [hy, h1]

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {B cnt cap : BitVec 64} {n p q c : Nat} {st : MachineState}

/-- **The line's end**, from its start. -/
theorem at684 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (h : Top rt S σ0 tb R m0 B cnt cap n p st.data) (hpc : st.pc = Host.addrOf (k + 684)) :
    Eventually (step1 Host.exe) (fun st' ↦ NoKey rt S k σ0 tb R m0 B cnt cap st' ∨
      (st'.pc = Host.addrOf (k + 800) ∧ ∃ q, Mid rt S σ0 tb R m0 B cnt cap n p q st'.data ∧ reg st'.data .rsi = B ∧
        (reg st'.data .rax).toNat = p ∧ (reg st'.data .r12).toNat = q)) st := by
  have hle := h.hp
  refine ro_walk hp w684 (by decide +kernel) [.r10, .r15] (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · have hL := h.ln.kp hk rfl rfl
    obtain ⟨σ, hC⟩ := hL.cr
    have hsp : reg s1.data .rsp = HashSet.fr fsz m0 + BitVec.ofNat 64 8 := hC.fr.rsp
    have hctx : StatusNl.Ctx B n s1.data :=
      ⟨hL.rd, hL.rbp, he.own_rd hC.body.kept (l := ".LCPI584_2") (n := 16) (by decide +kernel),
        by rw [hsp, addr_add]; exact hC.frameRd he hS (o := 56) (n := 8) (by decide),
        by rw [hsp, addr_add]; exact hC.fr.saved (56, B) (List.mem_append_left _ List.mem_cons_self)⟩
    have r1 : reg s1.data .rsi = B := (hk.regs .rsi rfl).trans h.rsi
    have r2 : (reg s1.data .rbx).toNat = p := (congrArg BitVec.toNat (hk.regs .rbx rfl)).trans h.rbx
    have r3 : (reg s1.data .rax).toNat = p := (congrArg BitVec.toNat (hk.regs .rax rfl)).trans h.rax
    have ed : Edge s1.data.dmem B n p := by rw [hk.mem]; exact h.edge
    refine Eventually.bind (StatusNl.search hp hctx r1 r2 hle hs) fun s2 ⟨hk2, h2⟩ ↦ ?_
    have hL2 := hL.kp hk2 rfl rfl
    have r4 : (reg s2.data .rax).toNat = p := (congrArg BitVec.toNat (hk2.regs .rax rfl)).trans r3
    have ed2 : Edge s2.data.dmem B n p := by rw [hk2.mem]; exact ed
    rcases h2 with ⟨g1, g2, -, q, g4, g5, g6, g7, g8, g9⟩ | ⟨g1, g2, g3⟩
    · exact .done _ (.inr ⟨g1, q, ⟨hL2, g4, g5, ed2, .inr (.inr (.inr ⟨by omega, 10, g9, by decide⟩)),
        fun _ ↦ ⟨g6, g8⟩⟩, g2, r4, g7⟩)
    · refine ro_walk hp w793 (by decide +kernel) [.rbx, .r12, .r14, .r15] (by decide +kernel) g1 [] trivial rfl trivial
        trivial trivial trivial ⟨fun s3 hr3 hc3 hs3 hk3 ↦ ?_, fun s3 hr3 hc3 hs3 hk3 ↦ ?_, trivial⟩
      · exact .done _ (.inl ⟨hs3, (hL2.kp hk3 rfl rfl).cr, (hk3.regs .rsi rfl).trans g2⟩)
      · have c1 := hc3.1
        evals at c1
        rw [hL2.rbp, r4] at c1
        have e14 : reg s3.data .r14 = _ := hr3 .r14 _ rfl
        refine .done _ (.inr ⟨hs3, n, ⟨hL2.kp hk3 rfl rfl, by omega, Nat.le_refl _, by rw [hk3.mem]; exact ed2,
          .inr (.inl rfl), fun h0 ↦ ?_⟩, (hk3.regs .rsi rfl).trans g2,
          (congrArg BitVec.toNat (hk3.regs .rax rfl)).trans r4, (congrArg BitVec.toNat (hr3 .r12 _ rfl)).trans hL2.rbp⟩)
        rw [e14] at h0
        exact absurd ((merge_one _).symm.trans h0) (by decide)
  · have c1 := hc.1
    evals at c1
    rw [h.ln.rbp, h.rbx] at c1
    omega

/-- **The line's end cut off**, from `800`. -/
theorem at800 (hp : NativeRustcX64.Placed code k) (h : Mid rt S σ0 tb R m0 B cnt cap n p q st.data) (hsi : reg st.data .rsi = B)
    (hax : (reg st.data .rax).toNat = p) (h12 : (reg st.data .r12).toNat = q)
    (hpc : st.pc = Host.addrOf (k + 800)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 820) ∧ reg st'.data .rsi = B ∧
      ∃ c, Cut rt S σ0 tb R m0 B cnt cap n p q c st'.data) st := by
  have hpq := h.hp
  have hqn := h.hq
  have hw := h.ln.rd.2
  unfold NoWrap at hw
  have hB := (reg st.data .r12).isLt
  refine ro_walk hp w800 (by decide +kernel) [.rax, .r12, .r13] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · have c1 := hc.1
    evals at c1
    omega
  have h1 := h.kp hk (by decide +kernel)
  have e12 := hr .r12 _ rfl
  have e13 := hr .r13 _ rfl
  have eax := hr .rax _ rfl
  evals at e12 e13 eax
  have x12 : (reg st.data .r12 - reg st.data .rax).toNat = q - p := by rw [nsub (by omega), h12, hax]
  rw [hsi, word_eq hax, BitVec.zero_add] at e13
  have xax : (reg s1.data .rax).toNat = q - p - 1 := by
    rw [eax, nneg (j := 1) (by decide) (by decide) (by rw [x12]; omega), x12]
  have hsi1 : reg s1.data .rsi = B := (hk.regs .rsi rfl).trans hsi
  have a1 : reg s1.data .r13 + reg s1.data .rax = B + BitVec.ofNat 64 (q - 1) := by
    rw [e13, word_eq xax, BitVec.zero_add, addr_add, show p + (q - p - 1) = q - 1 by omega]
  have hrd : Rd s1.data.dmem (reg s1.data .r13 + reg s1.data .rax) 1 := by
    rw [a1]
    exact h1.ln.rd.sub (by omega) (by omega)
  have y12 : (reg s1.data .r12).toNat = q - p := by rw [e12, x12]
  -- The last byte of the line, where it is a line feed.
  have ten : (SBool.not (.cmp .eq .W8 (.load 0 0 1) (.lit 10))).eval
      (roE s1.data [(reg s1.data .r13 + reg s1.data .rax, 1)]) = false →
      s1.data.dmem.get? (B + BitVec.ofNat 64 (q - 1)) = some 10 := fun hc ↦ by
    have hby : s1.data.dmem.get? (reg s1.data .r13 + reg s1.data .rax + BitVec.ofNat 64 0) = some 10 :=
      byte_found (env := roE s1.data [(reg s1.data .r13 + reg s1.data .rax, 1)]) (r := 0) (hrd.1 0 (by omega)) hc
    rwa [a1, addr_add, Nat.add_zero] at hby
  have ed1 : s1.data.dmem.get? (B + BitVec.ofNat 64 (q - 1)) = some 10 → Edge s1.data.dmem B n (p + (q - p - 1)) :=
    fun h ↦ .inr (.inr (.inl ⟨10, by rw [show p + (q - p - 1) = q - 1 by omega]; exact h, by decide⟩))
  refine ro_walk hp w805 (by decide +kernel) [.rcx, .r12] (by decide +kernel) hs
    [(reg s1.data .r13 + reg s1.data .rax, 1)] ⟨rfl, trivial⟩ rfl ⟨hrd, trivial⟩ trivial trivial
    ⟨alias0 (by evalb; rfl), trivial⟩
    ⟨fun s2 hr2 hc2 hs2 hk2 ↦ ?_, fun s2 hr2 hc2 hs2 hk2 ↦ ?_, fun s2 hr2 hc2 hs2 hk2 ↦ ?_, trivial⟩
  all_goals
    have h2 := h1.kp hk2 (by decide +kernel)
    have hsi2 : reg s2.data .rsi = B := (hk2.regs .rsi rfl).trans hsi1
    have g13 : reg s2.data .r13 = B + BitVec.ofNat 64 p := (hk2.regs .r13 rfl).trans e13
  · exact .done _ ⟨hs2, hsi2, q - p, h2, g13, (congrArg BitVec.toNat (hr2 .r12 _ rfl)).trans y12, by omega,
      by rw [show p + (q - p) = q by omega]; exact h2.eq⟩
  · exact .done _ ⟨hs2, hsi2, q - p - 1, h2, g13, (congrArg BitVec.toNat (hr2 .r12 _ rfl)).trans xax, by omega,
      by rw [hk2.mem]; exact ed1 (ten hc2.2.1)⟩
  -- At least two bytes, the last a line feed.
  have hten := ten hc2.2.1
  have hne : (reg s1.data .rax).toNat ≠ 0 := fun h0 ↦ ne64 hc2.1 (BitVec.eq_of_toNat_eq h0)
  have f12 := hr2 .r12 _ rfl
  evals at f12
  rw [BitVec.add_comm] at f12
  have z12 : (reg s2.data .r12).toNat = q - p - 2 := by
    rw [f12, nneg (j := 2) (by decide) (by decide) (by rw [y12]; omega), y12]
  have zax : (reg s2.data .rax).toNat = q - p - 1 := (congrArg BitVec.toNat (hr2 .rax _ rfl)).trans xax
  have a2 : reg s2.data .r13 + reg s2.data .r12 = B + BitVec.ofNat 64 (q - 2) := by
    rw [g13, word_eq z12, BitVec.zero_add, addr_add, show p + (q - p - 2) = q - 2 by omega]
  have hrd2 : Rd s2.data.dmem (reg s2.data .r13 + reg s2.data .r12) 1 := by
    rw [a2]
    exact h2.ln.rd.sub (by omega) (by omega)
  refine ro_walk hp w810 (by decide +kernel) [.rcx, .r12, .r13] (by decide +kernel) hs2
    [(reg s2.data .r13 + reg s2.data .r12, 1)] ⟨rfl, trivial⟩ rfl ⟨hrd2, trivial⟩ trivial trivial
    ⟨alias0 (by evalb; rfl), trivial⟩ ⟨fun s3 hr3 _ hs3 hk3 ↦ ?_, trivial⟩
  have h3 := h2.kp hk3 (by decide +kernel)
  have hsi3 : reg s3.data .rsi = B := (hk3.regs .rsi rfl).trans hsi2
  have i12 := hr3 .r12 _ rfl
  have i13 := hr3 .r13 _ rfl
  generalize hE : roE s2.data [(reg s2.data .r13 + reg s2.data .r12, 1)] = E at i12 i13
  have hreg : ∀ r, (Sym.reg r).eval E = reg s2.data r := fun r ↦ by rw [← hE]; rfl
  cases hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.ite (.cmp .eq .W8 (.load 0 0 1) (.lit 13)) (.reg .r13) (.lit 0))
      (.ite (.cmp .eq .W8 (.load 0 0 1) (.lit 13)) (.reg .r13) (.lit 0))) (.lit 0)).eval E
  · -- `\r\n`
    have hz1 := ne64 hz
    have hby : (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 13)).eval E = true := by
      cases hb : (SBool.cmp .eq .W8 (.load 0 0 1) (.lit 13)).eval E
      · exact absurd (HashSet.ite_false hb) hz1
      · rfl
    have k13 : reg s3.data .r13 = reg s2.data .r13 :=
      (i13.trans (HashSet.ite_true (by rw [SBool.eval, hz]; rfl))).trans ((HashSet.ite_true hby).trans (hreg .r13))
    have k12 : reg s3.data .r12 = reg s2.data .r12 := (i12.trans (HashSet.ite_false hz)).trans (hreg .r12)
    refine .done _ ⟨hs3, hsi3, q - p - 2, h3, k13.trans g13, by rw [k12, z12], by omega,
      .inr (.inr (.inl ⟨13, ?_, by decide⟩))⟩
    have h13 : s2.data.dmem.get? (reg s2.data .r13 + reg s2.data .r12 + BitVec.ofNat 64 0) = some 13 :=
      byte_found (env := roE s2.data [(reg s2.data .r13 + reg s2.data .r12, 1)]) (r := 0) (hrd2.1 0 (by omega))
        (by rw [hE, SBool.eval, hby]; rfl)
    rw [a2, addr_add, Nat.add_zero] at h13
    rw [hk3.mem, show p + (q - p - 2) = q - 2 by omega]
    exact h13
  · have k13 : reg s3.data .r13 = reg s2.data .r13 :=
      (i13.trans (HashSet.ite_false (by rw [SBool.eval, hz]; rfl))).trans (hreg .r13)
    have k12 : reg s3.data .r12 = reg s2.data .rax := (i12.trans (HashSet.ite_true hz)).trans (hreg .rax)
    exact .done _ ⟨hs3, hsi3, q - p - 1, h3, k13.trans g13, by rw [k12, zax], by omega,
      by rw [hk3.mem, hk2.mem]; exact ed1 hten⟩

/-- **The next line**, from `680`. -/
theorem at680 (hp : NativeRustcX64.Placed code k) (h : Mid rt S σ0 tb R m0 B cnt cap n p q st.data) (hsi : reg st.data .rsi = B)
    (hpc : st.pc = Host.addrOf (k + 680)) :
    Eventually (step1 Host.exe) (fun st' ↦ NoKey rt S k σ0 tb R m0 B cnt cap st' ∨
      (st'.pc = Host.addrOf (k + 684) ∧ Top rt S σ0 tb R m0 B cnt cap n q st'.data)) st := by
  refine ro_walk hp w680 (by decide +kernel) [.rax] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hs, (h.ln.kp hk rfl rfl).cr, (hk.regs .rsi rfl).trans hsi⟩)
  · obtain ⟨g1, g2⟩ := h.nx (test_zero.mp (not_false hc.1))
    exact .done _ (.inr ⟨hs, h.ln.kp hk rfl rfl, h.hq, by rw [hk.mem]; exact h.eq, (hk.regs .rsi rfl).trans hsi,
      (congrArg BitVec.toNat (hr .rax _ rfl)).trans g2, (congrArg BitVec.toNat (hr .rbx _ rfl)).trans g1⟩)

/-- What a line's run reaches: an end, or a later line. -/
def LineEnd (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B cnt cap : BitVec 64) (n p : Nat) (st : MachineState) : Prop :=
  (NoKey rt S k σ0 tb R m0 B cnt cap st ∨ Found rt S k σ0 tb R m0 B cnt cap st) ∨
    ∃ q > p, st.pc = Host.addrOf (k + 684) ∧ Top rt S σ0 tb R m0 B cnt cap n q st.data

theorem next_line (hp : NativeRustcX64.Placed code k) (h : Mid rt S σ0 tb R m0 B cnt cap n p q st.data) (hsi : reg st.data .rsi = B)
    (hpc : st.pc = Host.addrOf (k + 680)) :
    Eventually (step1 Host.exe) (LineEnd rt S k σ0 tb R m0 B cnt cap n p) st :=
  (at680 hp h hsi hpc).mono fun _ h1 ↦ h1.elim (fun h1 ↦ .inl (.inl h1)) fun h1 ↦ .inr ⟨q, h.hp, h1⟩

/-- **The key's comparison**, from `820`. -/
theorem at820 (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hb : BcmpSpec S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Cut rt S σ0 tb R m0 B cnt cap n p q c st.data) (hsi : reg st.data .rsi = B)
    (hpc : st.pc = Host.addrOf (k + 820)) :
    Eventually (step1 Host.exe) (LineEnd rt S k σ0 tb R m0 B cnt cap n p) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "bcmp" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨σ, hC⟩ := h.mid.ln.cr
  have hqn := h.mid.hq
  have hcq := h.hc
  have hnc := h.mid.ln.le
  have hcap := cap.isLt
  refine Cr.step (j := 829) (ex' := stW B cnt cap) hp w820 he hS1 hC [] [(gotAddr "bcmp", 8)] hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel)) (fun _ h ↦ nomatch h)
    ⟨fun s1 h1 ↦ ?_, fun s1 h1 ↦ ?_, fun s1 h1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · exact .done _ (.inl (.inl ⟨h1.pc, ⟨σ, h1.cr 8 rfl⟩, (h1.hm.regs .rsi _ rfl).trans hsi⟩))
  · have ha : Agr B n st.data.dmem s1.data.dmem := fun i hi ↦ h1.keeps he hC (buf_mem (by omega)) i (by omega)
    have h2 := h.agr (h1.cr 8 rfl) ha fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h1.hm.regs .rbp _ rfl, h1.hm.regs .r14 _ rfl, h1.hm.regs .rbx _ rfl, h1.hm.regs .r15 _ rfl,
        h1.hm.regs .r12 _ rfl, h1.hm.regs .r13 _ rfl]
    exact next_line hp h2.mid ((h1.hm.regs .rsi _ rfl).trans hsi) h1.pc
  -- `bcmp`
  have hc18 : 18 ≤ c := by
    have h2 := le64 h1.hc.1
    rwa [show ((Sym.reg .r12).eval _ : BitVec 64) = reg st.data .r12 from rfl, h.r12] at h2
  have hC1 := h1.cr 0 rfl
  have ha : Agr B n st.data.dmem s1.data.dmem := fun i hi ↦ h1.keeps he hC (buf_mem (by omega)) i (by omega)
  have hkey : ((Kraken.label! keyLabel).toBitVec, 18) ∈ topoImageReads := own_img (by decide +kernel)
  have rdk : Rd s1.data.dmem (Kraken.label! keyLabel).toBitVec 18 := he.own_rd hC1.body.kept (by decide +kernel)
  have rdb : Rd s1.data.dmem (B + BitVec.ofNat 64 p) 18 :=
    (hC1.blkRd (buf_mem (by omega))).sub (by omega) (by omega)
  refine Eventually.bind (hC1.bcmp (n := 18) hdf hb he hS h1.pc (h1.hm.regs .rdi _ rfl)
    ((h1.hm.regs .rsi _ rfl).trans h.r13) (congrArg BitVec.toNat (h1.hm.regs .rdx _ rfl)) rdk rdb st_keep)
    fun s2 ⟨⟨g1, σ2, hC2⟩, g2, g3, g4⟩ ↦ ?_
  have ha2 : Agr B n s1.data.dmem s2.data.dmem := h.mid.ln.same g3
  have h2 := h.agr hC2 (fun i hi ↦ (ha2 i hi).trans (ha i hi)) fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(g2 .rbp rfl).trans (h1.hm.regs .rbp _ rfl), (g2 .r14 rfl).trans (h1.hm.regs .r14 _ rfl),
      (g2 .rbx rfl).trans (h1.hm.regs .rbx _ rfl), (g2 .r15 rfl).trans (h1.hm.regs .r15 _ rfl),
      (g2 .r12 rfl).trans (h1.hm.regs .r12 _ rfl), (g2 .r13 rfl).trans (h1.hm.regs .r13 _ rfl)]
  have mem5 : (".LCPI584_5", 16) ∈ topoImageOwn := by decide +kernel
  have mem4 : (".LCPI584_4", 16) ∈ topoImageOwn := by decide +kernel
  have hal := he.img.2.2.2.2.1
  have es : (Sym.load 0 56 8).eval (cenv m0 [] [((Kraken.label! ".LCPI584_5").toBitVec, 16),
      ((Kraken.label! ".LCPI584_4").toBitVec, 16)] s2.data (Host.addrOf (k + 0)).toBitVec) = B :=
    hC2.fr.load (List.mem_append_left _ List.mem_cons_self)
  refine Cr.step (j := 0) (ex' := stW B cnt cap) hp w829 he hS1 hC2 []
    [((Kraken.label! ".LCPI584_5").toBitVec, 16), ((Kraken.label! ".LCPI584_4").toBitVec, 16)] g1 (by decide +kernel)
    rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_cons, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact he.img_win hC2.body.kept (own_img mem5) (Nat.succ_pos 15)
      · exact he.img_win hC2.body.kept (own_img mem4) (Nat.succ_pos 15)) .nil
    (fun _ h ↦ nomatch h) ⟨hC2.fr.rsp, trivial⟩ ⟨Env.base_eq (n := 16) rfl, Env.base_eq (n := 16) rfl, trivial⟩
    (fun _ h ↦ nomatch h) trivial
    ⟨aligned_bound (k := 4) (by decide) (by rw [Env.base_eq (n := 16) rfl]; exact hal _ (by decide +kernel)),
      aligned_bound (k := 4) (by decide) (by rw [Env.base_eq (n := 16) rfl]; exact hal _ (by decide +kernel)), trivial⟩
    [] (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel)) (fun _ h ↦ nomatch h)
    ⟨fun s3 h3 ↦ ?_, fun s3 h3 ↦ ?_, trivial⟩
  all_goals
    have ha3 : Agr B n s2.data.dmem s3.data.dmem := fun i hi ↦ h3.keeps he hC2 (buf_mem (by omega)) i (by omega)
    have h4 := h2.agr (h3.cr 8 rfl) ha3 fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h3.hm.regs .rbp _ rfl, h3.hm.regs .r14 _ rfl, h3.hm.regs .rbx _ rfl, h3.hm.regs .r15 _ rfl,
        h3.hm.regs .r12 _ rfl, h3.hm.regs .r13 _ rfl]
    have r1 : reg s3.data .rsi = B := (h3.hm.regs .rsi _ rfl).trans es
  · exact next_line hp h4.mid r1 h3.pc
  · -- The line starts with the key.
    have hz : (reg s2.data .rax).toNat % 2 ^ 32 = 0 := test_zero.mp (not_false h3.hc.1)
    have hby := bytes_at (i := 17) (g4.mp (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth]; exact hz)))
      (show 17 < 18 by decide)
      (rdb.1 17 (by decide)) (key_end he hC1.body)
    rw [addr_add] at hby
    have ed : Edge s1.data.dmem B n (p + 18) := .inr (.inr (.inr ⟨by omega, 58, hby, by decide⟩))
    have ed3 := (ed.agr (by omega) ha2).agr (by omega) ha3
    refine .done _ (.inl (.inr ⟨h3.pc, h4.mid.ln.cr, p, c, h4.r13, h4.r12, hc18, by omega, ?_⟩))
    have h5 := strAt_cut h4.mid.ln.txt (i := p + 18) (j := p + c) (by omega) (by omega) ed3 h4.ec
    rwa [show p + c - (p + 18) = c - 18 by omega] at h5

/-- **The lines of the status**, from `684`. -/
theorem lines_run (hp : NativeRustcX64.Placed code k) (hdf : DfKept) (hb : BcmpSpec S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Top rt S σ0 tb R m0 B cnt cap n p st.data) (hpc : st.pc = Host.addrOf (k + 684)) :
    Eventually (step1 Host.exe) (fun st' ↦ NoKey rt S k σ0 tb R m0 B cnt cap st' ∨
      Found rt S k σ0 tb R m0 B cnt cap st') st := by
  refine loop (fun μ s ↦ ∃ p, μ = n - p ∧ s.pc = Host.addrOf (k + 684) ∧ Top rt S σ0 tb R m0 B cnt cap n p s.data) ?_
    ⟨p, rfl, hpc, h⟩
  rintro μ s ⟨p, rfl, hpc, h⟩
  have fin : ∀ {s' : MachineState}, LineEnd rt S k σ0 tb R m0 B cnt cap n p s' →
      (NoKey rt S k σ0 tb R m0 B cnt cap s' ∨ Found rt S k σ0 tb R m0 B cnt cap s') ∨ ∃ μ' < n - p,
        ∃ p, μ' = n - p ∧ s'.pc = Host.addrOf (k + 684) ∧ Top rt S σ0 tb R m0 B cnt cap n p s'.data := fun h1 ↦
    h1.imp id fun ⟨q, hq, g1, g2⟩ ↦ ⟨n - q, by have := g2.hp; omega, q, rfl, g1, g2⟩
  refine Eventually.bind (at684 hp he (by omega) h hpc) fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨g1, q, g2, g3, g4, g5⟩
  · exact .done _ (.inl (.inl h1))
  refine Eventually.bind (at800 hp g2 g3 g4 g5 g1) fun s2 ⟨g6, g7, c, g8⟩ ↦ ?_
  exact (at820 hp hdf hb he hS g8 g7 g6).mono fun _ h2 ↦ fin h2

end

end

end ProverAsm.Runtime.Topo.PerfCores.Status
