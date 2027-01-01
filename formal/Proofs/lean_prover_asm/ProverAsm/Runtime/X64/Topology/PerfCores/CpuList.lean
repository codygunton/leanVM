module

public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.Numbers
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.Push
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.Comma
public import ProverAsm.Runtime.X64.Topology.PerfCores.Scan.Dash
public import ProverAsm.Runtime.X64.Topology.PerfCores.State
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the CPU list

Directives `871` to `1321`: the list `a-b,c,…` of the process status, a text of `n` bytes at `A`, parsed into the
`Vec<usize>` at the frame's slot `64`. `list_run`: from the start of a part to `2374` with all parts read, to `1333` for
a part that is not a range, or to a stop. Every part takes at least the byte of its `,`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The frame's words from the list on: the status' address and capacity, the count, the empty set and its keys. -/
def listW (sp cnt sc c0 c1 c2 c3 k0 k1 : BitVec 64) : List (Nat × BitVec 64) :=
  [(56, sp), (64, cnt), (104, sc), (328, c0), (336, c1), (344, c2), (352, c3), (360, k0), (368, k1)]

/-- The words `ws` are `listW`'s. -/
def IsListW (ws : List (Nat × BitVec 64)) : Prop :=
  ∃ sp cnt sc c0 c1 c2 c3 k0 k1, ws = listW sp cnt sc c0 c1 c2 c3 k0 k1

/-- The offsets of a frame's kept words, `ks` those besides `listW`'s. -/
abbrev listK (ks : List Nat) : List Nat := ks ++ [56, 64, 104, 328, 336, 344, 352, 360, 368] ++ pu.map (·.2) ++ [fsz]

/-- **The state in the CPU list**: the `Vec`'s capacity `cap`, its address `q` and a length that fits; the live blocks
`Lx` besides its block; the text of `n` bytes at `A`, in one of them. -/
structure Lst [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ws : List (Nat × BitVec 64)) (Lx : List Blk) (A : BitVec 64) (n : Nat) (cap q : BitVec 64)
    (xs : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  cr : ∃ σ, Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx) (xs ++ ((72, cap) :: (80, q) :: ws)) m
  r15 : (reg m .r15).toNat = n
  rdi : reg m .rdi = q
  rsi : (reg m .rsi).toNat ≤ cap.toNat
  txt : Rd m.dmem A n
  inB : ∀ i < n, InBlks Lx (A + BitVec.ofNat 64 i)

/-- **At the start of a part**, at the position `p`. -/
def AtPart [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ws : List (Nat × BitVec 64)) (Lx : List Blk) (A : BitVec 64) (n p : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 871) ∧ p ≤ n ∧ (reg st.data .rcx).toNat = p ∧ (reg st.data .r12).toNat = p ∧
    reg st.data .rax = A ∧ ∃ cap q, Lst rt S σ0 tb R m0 ws Lx A n cap q [(88, reg st.data .rsi)] st.data

/-- **The list's end**: `2374` with the `Vec`'s length in RSI and its slot, `1333` with its address in RDI, or a stop.
-/
def ListEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ws : List (Nat × BitVec 64)) (Lx : List Blk) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 2374) ∧ ∃ σ cap q, Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx)
      ((88, reg st.data .rsi) :: (72, cap) :: (80, q) :: ws) st.data ∧ (reg st.data .rsi).toNat ≤ cap.toNat) ∨
    (st.pc = Host.addrOf (k + 1333) ∧ ∃ σ cap q, Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx)
      ((72, cap) :: (80, q) :: ws) st.data ∧ reg st.data .rdi = q) ∨ TopoOut rt st

/-- What one part's run reaches: the list's end, or a later part. -/
def PartEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ws : List (Nat × BitVec 64)) (Lx : List Blk) (A : BitVec 64) (n p : Nat) (st : MachineState) : Prop :=
  ListEnd rt S k σ0 tb R m0 ws Lx st ∨ ∃ p' > p, AtPart rt S k σ0 tb R m0 ws Lx A n p' st

/-- **The slots `8` and `40` in a part**: the flag says that this part is the last, or the next position is further. -/
def Nxt (f pos : BitVec 64) (p n : Nat) (m : MachineData) : Prop :=
  byteOf f 0 = 0 → p < pos.toNat ∧ pos.toNat ≤ n ∧ (reg m .r12).toNat = pos.toNat

end

set_option Elab.async false

sym_walk w871 := run code jumpTargets [881, 874] 871 (roS [] [] [] [] [])
sym_walk w960 := run code jumpTargets [980] 960 frameS
sym_walk w964 := run code jumpTargets [980] 964 frameS
sym_walk w1061 := run code jumpTargets [1067] 1061 (roS [] [] [] [] [])
sym_walk w1064 := run code jumpTargets [1067] 1064 (roS [] [] [] [] [])
sym_walk w1209 := run code jumpTargets [1222, 1301, 1304, 2691] 1209 frameS
sym_walk w1315 := run code jumpTargets [1222, 1301] 1315 frameS
sym_walk w1304 := run code jumpTargets [871, 2374] 1304 frameS
sym_walk w2691 := run code jumpTargets [] 2691 frameS


public section

/-- **A byte test** on a byte of memory. -/
theorem byte_zero [Kraken.Labels] {env : Env} {r o : Nat} {x : UInt8}
    (hx : env.mem0.get? (env.base r + BitVec.ofNat 64 o) = some x) :
    (SBool.cmp .eq .W8 (.load r o 1) (.lit 0)).eval env = true ↔ x = 0 := by
  have h3 : byteOf (env.load r o 1) 0 = x := by
    rw [byteOf_load (by decide) (by decide), Nat.add_zero, hx]
    rfl
  have h4 : (SBool.cmp .eq .W8 (.load r o 1) (.lit 0)).eval env = true ↔
      low .W8 (env.load r o 1) = low .W8 (BitVec.ofNat 64 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_iff_eq]
  rw [h4, ← h3]
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
    apply UInt8.toNat_inj.mp
    rw [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
    show _ = 0
    omega
  · intro h
    have h2 := congrArg UInt8.toNat h
    rw [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat'] at h2
    have h2 : (env.load r o 1).toNat % 2 ^ 8 = 0 := h2
    apply BitVec.eq_of_toNat_eq
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- **The panic of `perf_cores`** (a range of `2 ^ 64` CPUs) is a stop. -/
theorem e2691_run [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
    {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st : MachineState} (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hw : BigCpuRange st.data) (hpc : st.pc = Host.addrOf (k + 2691)) :
    Eventually (step1 Host.exe) (TopoOut rt) st :=
  Cr.step0 (j := 2697) (ex' := []) hp w2691 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
    ⟨fun st' h ↦ .done _ (.of_call .cpuRange hp h.pc (by
      have h1 : reg st'.data .r13 = reg st.data .r13 := h.hm.regs .r13 (.reg .r13) rfl
      have h2 : reg st'.data .rbp = reg st.data .rbp := h.hm.regs .rbp (.reg .rbp) rfl
      show 2 ^ 56 ≤ _
      rw [h1, h2]
      exact hw)), trivial⟩

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem gt64 (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = true) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [SBool.eval, SBool.eval, SBool.eval, ult64, eq64] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have h1 : (a.eval env).toNat ≠ (b.eval env).toNat := fun h' ↦ h.2 (BitVec.eq_of_toNat_eq h')
  omega

theorem ule64 (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = true) :
    (a.eval env).toNat ≤ (b.eval env).toNat := by
  rw [SBool.eval, ult64, eq64] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact Nat.le_of_eq (congrArg BitVec.toNat h)

theorem ugt64 (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = false) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [SBool.eval, ult64, eq64] at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  have h1 : (a.eval env).toNat ≠ (b.eval env).toNat := fun h' ↦ h.2 (BitVec.eq_of_toNat_eq h')
  omega

end

/-- The byte `1` in a register's low byte, stored as four bytes. -/
theorem flag_byte (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) 0 = 1 := by
  have h1 : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = low .W8 (BitVec.ofNat 64 1) :=
    setWidth_replaceLow x _
  generalize BinOp.apply .merge .W8 x (BitVec.ofNat 64 1) = y at h1 ⊢
  have h2 := congrArg BitVec.toNat h1
  rw [toNat_low, toNat_low, show (BitVec.ofNat 64 1).toNat = 1 from rfl] at h2
  apply UInt8.toNat_inj.mp
  rw [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  simp only [UnOp.apply]
  rw [toNat_ext, toNat_low]
  simp only [Width.bits] at h2 ⊢
  show _ = 1
  omega

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R Lx : List Blk} {m0 : MachineData}
  {ws xs ys : List (Nat × BitVec 64)} {A cap q f pos : BitVec 64} {n p : Nat} {st : MachineState}

omit [Host] in
theorem IsListW.kept_eq (h : IsListW ws) {ks : List Nat} (hy : ys.map (·.1) = ks) : kept (ys ++ ws) = listK ks := by
  obtain ⟨sp, cnt, sc, c0, c1, c2, c3, k0, k1, rfl⟩ := h
  rw [kept, List.map_append, hy]
  rfl

omit [Host] in
/-- The frame's kept words with those of the `Vec`. -/
theorem IsListW.keptV (h : IsListW ws) {ks : List Nat} (hx : xs.map (·.1) = ks) :
    kept (xs ++ ((72, cap) :: (80, q) :: ws)) = listK (ks ++ [72, 80]) := by
  rw [show xs ++ ((72, cap) :: (80, q) :: ws) = (xs ++ [(72, cap), (80, q)]) ++ ws by
    rw [List.append_assoc]; rfl]
  exact h.kept_eq (by rw [List.map_append, hx]; rfl)

/-- The state after a stretch that only reads. -/
theorem Lst.kp {cl : List Reg64} {m1 : MachineData} (h : Lst rt S σ0 tb R m0 ws Lx A n cap q xs st.data)
    (hk : Kp cl st.data m1) (h1 : cl.contains .rsp = false) (h2 : cl.contains .r15 = false)
    (h3 : cl.contains .rdi = false) (h4 : cl.contains .rsi = false) : Lst rt S σ0 tb R m0 ws Lx A n cap q xs m1 :=
  ⟨let ⟨σ, hC⟩ := h.cr; ⟨σ, hC.kp hk h1⟩, by rw [hk.regs .r15 h2]; exact h.r15, by rw [hk.regs .rdi h3]; exact h.rdi,
    by rw [hk.regs .rsi h4]; exact h.rsi, by rw [hk.mem]; exact h.txt, h.inB⟩

omit [Host] in
theorem Nxt.eq {m m1 : MachineData} (h : Nxt f pos p n m) (hr : reg m1 .r12 = reg m .r12) : Nxt f pos p n m1 :=
  fun h0 ↦ by rw [hr]; exact h h0

/-- **The part's end**, from directive `1304`: the `Vec`'s length is stored; the next part, or the list's end. -/
theorem e1304_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hw : IsListW ws)
    (hL : Lst rt S σ0 tb R m0 ws Lx A n cap q [(16, f), (48, pos)] st.data) (hN : Nxt f pos p n st.data)
    (hb : reg st.data .rbx = A) (hpc : st.pc = Host.addrOf (k + 1304)) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  obtain ⟨σ, hC⟩ := hL.cr
  have hfb : (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).mem0.get?
      ((cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).base 0 + BitVec.ofNat 64 16) = some (byteOf f 0) := by
    have h1 := WordAt.bytes (hC.fr.saved (16, f) (List.mem_append_left _ (by simp))) 0 (by decide)
    exact h1
  have hpos : (Sym.load 0 48 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = pos :=
    hC.fr.load (List.mem_append_left _ (by simp))
  have hword : ∀ {S1 : SState} {m1 : MachineData}, Match (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) S1 m1 →
      (∀ i < 8, findWrite 0 (88 + i) S1.mem = some (.reg .rsi, i)) → S1.reg .rsi = some (.reg .rsi) →
      Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx) ((72, cap) :: (80, q) :: ws) m1 →
      Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx) ((88, reg m1 .rsi) :: (72, cap) :: (80, q) :: ws) m1 :=
    fun {S1 m1} hm h1 h2 h3 ↦ h3.withFr (h3.fr.add (by
      rw [show reg m1 .rsi = reg st.data .rsi from hm.regs .rsi _ h2]
      exact word_written hm (r := 0) (o := 88) (n := 8) (b := fr fsz m0) (sz := 840) rfl (by decide) (v := .reg .rsi) h1
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))))
  refine Cr.step0 (j := 0) (ex' := (72, cap) :: (80, q) :: ws) hp w1304 he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [(0, 88, 96)] (by decide +kernel) rfl
    (fun _ h ↦ List.mem_append_right _ h) (by
      show missOk (kept ([(72, cap), (80, q)] ++ ws)) _ = true
      rw [hw.kept_eq (ks := [72, 80]) rfl]; decide +kernel)
    ⟨fun s1 h ↦ ?_, fun s1 h ↦ ?_, trivial⟩
  · obtain ⟨g1, g2, g3⟩ := hN ((byte_zero hfb).mp h.hc.1)
    refine .done _ (.inr ⟨pos.toNat, g1, h.pc, g2, congrArg BitVec.toNat ((h.hm.regs .rcx _ rfl).trans hpos),
      (congrArg BitVec.toNat (h.hm.regs .r12 _ rfl)).trans g3, (h.hm.regs .rax _ rfl).trans hb, cap, q,
      ⟨⟨σ, hword h.hm (by decide +kernel) rfl (h.cr 8 rfl)⟩, (congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans
        hL.r15,
        (h.hm.regs .rdi _ rfl).trans hL.rdi,
        Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (h.hm.regs .rsi _ rfl))) hL.rsi, ?_, hL.inB⟩⟩)
    exact hL.txt.kept (h.hm.kept_ro (wenv_wf he.stk hS (hC.body.stack he.pre no_blk) (fun _ h ↦ nomatch h) .nil fun _ h ↦ nomatch h))
  · exact .done _ (.inl (.inl ⟨h.pc, σ, cap, q, hword h.hm (by decide +kernel) rfl (h.cr 8 rfl),
      Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (h.hm.regs .rsi _ rfl))) hL.rsi⟩))

/-- **The range into the `Vec`**, from its first word: there is room. -/
theorem push_part (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hw : IsListW ws)
    (hL : Lst rt S σ0 tb R m0 ws Lx A n cap q [(16, f), (48, pos)] st.data) (hN : Nxt f pos p n st.data)
    (hb : reg st.data .rbx = A) {d : Nat} (hd : (reg st.data .r13).toNat = (reg st.data .rbp).toNat + d)
    (hroom : (reg st.data .rsi).toNat + d < cap.toNat)
    (hpc : (st.pc = Host.addrOf (k + 1222) ∧ 0 < d ∧ (reg st.data .rax).toNat = d) ∨
      (st.pc = Host.addrOf (k + 1301) ∧ d = 0)) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  obtain ⟨σ, hC⟩ := hL.cr
  have hm : (q, 8 * cap.toNat) ∈ wordsBlk q cap.toNat ++ Lx := by
    rw [show wordsBlk q cap.toNat = [(q, 8 * cap.toNat)] from ite_eq_right (by omega)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hrd := hC.blkRd hm
  have hcst := he.own_rd hC.body.kept (l := ".LCPI584_12") (n := 32) (by simp [topoImageOwn])
  have hstk : Rd st.data.dmem (reg st.data .rsp + BitVec.ofNat 64 144) 624 := by
    rw [show reg st.data .rsp = fr fsz m0 + BitVec.ofNat 64 8 from hC.fr.rsp, addr_add]
    exact hC.frameRd he hS (by decide)
  have key : ∀ s1 : MachineState, Wr pushCl (InRange q (8 * cap.toNat)) st.data s1.data →
      s1.pc = Host.addrOf (k + 1304) → (reg s1.data .rsi).toNat ≤ cap.toNat →
      Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) s1 := fun s1 hk hs h1 ↦
    e1304_run hp he hS hw ⟨⟨σ, hC.wr he hS hk hm rfl (by
      rw [hw.keptV (xs := [(16, f), (48, pos)]) (ks := [16, 48]) rfl]; decide +kernel)⟩,
      by rw [hk.regs .r15 rfl]; exact hL.r15, by rw [hk.regs .rdi rfl]; exact hL.rdi, h1, hL.txt.kept hk.kept, hL.inB⟩
      (hN.eq (hk.regs .r12 rfl)) (by rw [hk.regs .rbx rfl]; exact hb) hs
  rcases hpc with ⟨hpc, h0, hx⟩ | ⟨hpc, rfl⟩
  · exact Eventually.bind (push_run hp hrd hL.rdi hstk hcst rfl rfl hd hx h0 hroom hpc) fun s1 ⟨hk, hs, h1⟩ ↦
      key s1 hk hs (by omega)
  · exact Eventually.bind (push_last hp hrd hL.rdi rfl (by omega) hpc) fun s1 ⟨hk, hs, h1⟩ ↦ key s1 hk hs (by omega)

/-- After the `Vec` has grown, from directive `1315`. -/
theorem e1315_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hw : IsListW ws) {σ : RtState}
    {len : BitVec 64} (hC : Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx)
      ([(88, len), (16, f), (48, pos)] ++ ((72, cap) :: (80, q) :: ws)) st.data)
    (h15 : (reg st.data .r15).toNat = n) (ht : Rd st.data.dmem A n) (hin : ∀ i < n, InBlks Lx (A + BitVec.ofNat 64 i)) (hN : Nxt f pos p n st.data)
    (hb : reg st.data .rbx = A) (hge : (reg st.data .rbp).toNat ≤ (reg st.data .r13).toNat)
    (hroom : len.toNat + ((reg st.data .r13).toNat - (reg st.data .rbp).toNat) < cap.toNat)
    (hpc : st.pc = Host.addrOf (k + 1315)) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  have hq : (Sym.load 0 80 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = q :=
    hC.fr.load (List.mem_append_left _ (by simp))
  have hl : (Sym.load 0 88 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = len :=
    hC.fr.load (List.mem_append_left _ (by simp))
  have hsub : (Sym.bin .sub .W64 (.reg .r13) (.reg .rbp)).eval
      (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = reg st.data .r13 - reg st.data .rbp := sub64
  refine Cr.step0 (j := 0) (ex' := [(16, f), (48, pos)] ++ ((72, cap) :: (80, q) :: ws)) hp w1315 he hS hC hpc
    (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ h)
    (by rw [hw.keptV (xs := [(16, f), (48, pos)]) (ks := [16, 48]) rfl]; decide +kernel)
    ⟨fun s1 h ↦ ?_, fun s1 h ↦ ?_, trivial⟩
  all_goals
    have e13 : reg s1.data .r13 = reg st.data .r13 := h.hm.regs .r13 _ rfl
    have ebp : reg s1.data .rbp = reg st.data .rbp := h.hm.regs .rbp _ rfl
    have esi : reg s1.data .rsi = len := (h.hm.regs .rsi _ rfl).trans hl
    have hL1 : Lst rt S σ0 tb R m0 ws Lx A n cap q [(16, f), (48, pos)] s1.data :=
      ⟨⟨σ, h.cr 8 rfl⟩, (congrArg BitVec.toNat (h.hm.regs .r15 _ rfl)).trans h15, (h.hm.regs .rdi _ rfl).trans hq,
        by rw [esi]; omega, ht.kept (h.hm.kept_ro
          (wenv_wf he.stk hS (hC.body.stack he.pre no_blk) (fun _ h ↦ nomatch h) .nil fun _ h ↦ nomatch h)), hin⟩
    refine push_part hp he hS hw hL1 (hN.eq (h.hm.regs .r12 _ rfl)) ((h.hm.regs .rbx _ rfl).trans hb)
      (d := (reg st.data .r13).toNat - (reg st.data .rbp).toNat) (by rw [e13, ebp]; omega) (by rw [esi]; exact hroom) ?_
  · have h1 : (reg st.data .rbp).toNat < (reg st.data .r13).toNat := gt64 h.hc.1
    exact .inl ⟨h.pc, by omega, by rw [show reg s1.data .rax = _ from h.hm.regs .rax _ rfl, hsub, nsub hge]⟩
  · have h1 : (reg st.data .r13).toNat ≤ (reg st.data .rbp).toNat := le_max h.hc.1
    exact .inr ⟨h.pc, by omega⟩

/-- **Room in the `Vec`**, from directive `1209`: the range is empty, or it fits, or the `Vec` grows. -/
theorem e1209_run (hp : NativeRustcX64.Placed code k) (hre : ReserveUsizeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hw : IsListW ws)
    (hL : Lst rt S σ0 tb R m0 ws Lx A n cap q [(88, reg st.data .rsi), (16, f), (48, pos)] st.data)
    (hN : Nxt f pos p n st.data) (hb : reg st.data .rbx = A) (hpc : st.pc = Host.addrOf (k + 1209)) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  obtain ⟨σ, hC⟩ := hL.cr
  have h13 := (reg st.data .r13).isLt
  have hsi := hL.rsi
  have hcap : (Sym.load 0 72 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec) = cap :=
    hC.fr.load (List.mem_append_left _ (by simp))
  have hsub : (Sym.bin .sub .W64 (.reg .r13) (.reg .rbp)).eval
      (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec) = reg st.data .r13 - reg st.data .rbp := sub64
  have hroomE : ((Sym.bin .sub .W64 (.load 0 72 8) (.reg .rsi)).eval
      (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec)).toNat = cap.toNat - (reg st.data .rsi).toNat := by
    rw [sub64, hcap]
    exact nsub hsi
  have hcount : (reg st.data .rbp).toNat ≤ (reg st.data .r13).toNat →
      (Sym.bin .add .W64 (.bin .sub .W64 (.reg .r13) (.reg .rbp)) (.lit 1)).eval
        (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec) ≠ 0 →
      ((Sym.bin .add .W64 (.bin .sub .W64 (.reg .r13) (.reg .rbp)) (.lit 1)).eval
        (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec)).toNat =
          (reg st.data .r13).toNat - (reg st.data .rbp).toNat + 1 := fun hge h0 ↦ by
    have h1 : (Sym.bin .add .W64 (.bin .sub .W64 (.reg .r13) (.reg .rbp)) (.lit 1)).eval
        (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec) =
          reg st.data .r13 - reg st.data .rbp + BitVec.ofNat 64 1 := by rw [add64, hsub]; rfl
    rw [h1] at h0 ⊢
    have h2 := nsub hge
    refine (ninc ?_).trans (by rw [h2])
    refine Nat.lt_of_le_of_ne (BitVec.isLt _) fun h3 ↦ h0 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_add, nlit (by decide), h3]
    decide
  have hkept := hw.keptV (cap := cap) (q := q) (xs := [(88, reg st.data .rsi), (16, f), (48, pos)]) (ks := [88, 16, 48])
    rfl
  have hkeep : ∀ {m1 : MachineData}, Kept st.data.dmem m1.dmem →
    (∀ r ∈ [Reg64.rdi, .rsi, .r15], reg m1 r = reg st.data r) →
      (∃ σ, Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ Lx)
        ([(88, reg st.data .rsi), (16, f), (48, pos)] ++ ((72, cap) :: (80, q) :: ws)) m1) →
      Lst rt S σ0 tb R m0 ws Lx A n cap q [(16, f), (48, pos)] m1 := fun hk hr ⟨σ, h⟩ ↦
    ⟨⟨σ, h.withFr (h.fr.sub fun _ h ↦ List.mem_cons_of_mem _ h)⟩, by rw [hr .r15 (by simp)]; exact hL.r15,
      by rw [hr .rdi (by simp)]; exact hL.rdi, by rw [hr .rsi (by simp)]; exact hL.rsi, hL.txt.kept hk, hL.inB⟩
  have hwf := wenv_wf (Ws := []) (Rs := []) (ret := (Host.addrOf (k + 1315)).toBitVec) he.stk hS1 (hC.body.stack he.pre no_blk)
    (fun _ h ↦ nomatch h) .nil fun _ h ↦ nomatch h
  refine Cr.step0 (j := 1315) (ex' := [(88, reg st.data .rsi), (16, f), (48, pos)] ++ ((72, cap) :: (80, q) :: ws)) hp
    w1209 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial [(0, 0, 8)] (by decide +kernel) rfl
    (fun _ h ↦ h) (by rw [hkept]; decide +kernel)
    ⟨fun s1 h ↦ ?_, fun s1 h ↦ ?_, fun s1 h ↦ ?_, fun s1 h ↦ ?_, fun s1 h ↦ ?_, trivial⟩
  · refine e1304_run hp he hS1 hw (hkeep (h.hm.kept_ro hwf) (fun r hr ↦ ?_) ⟨σ, h.cr 8 rfl⟩)
      (hN.eq (h.hm.regs .r12 _ rfl)) ((h.hm.regs .rbx _ rfl).trans hb) h.pc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> first
        | exact h.hm.regs .rdi (.reg .rdi) rfl
        | exact h.hm.regs .rsi (.reg .rsi) rfl
        | exact h.hm.regs .r15 (.reg .r15) rfl
  · -- The number of the range's CPUs is `2 ^ 64`.
    have h1 := congrArg BitVec.toNat (of_decide_eq_true (eq64.symm.trans h.hc.1))
    rw [add64, hsub, BitVec.toNat_add, BitVec.toNat_sub] at h1
    have h2 : (reg st.data .rbp).toNat ≤ (reg st.data .r13).toNat := le64 h.hc.2.1
    have h3 := (reg st.data .rbp).isLt
    have h4 : ((Sym.lit 1).eval (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec)).toNat = 1 := rfl
    have h5 : ((Sym.lit 0).eval (cenv m0 [] [] st.data (Host.addrOf (k + 1315)).toBitVec)).toNat = 0 := rfl
    refine (e2691_run hp he hS1 (h.cr 8 rfl) ?_ h.pc).mono fun _ h ↦ .inl (.inr (.inr h))
    have e1 : reg s1.data .r13 = reg st.data .r13 := h.hm.regs .r13 (.reg .r13) rfl
    have e2 : reg s1.data .rbp = reg st.data .rbp := h.hm.regs .rbp (.reg .rbp) rfl
    show 2 ^ 56 ≤ _
    rw [e1, e2]
    omega
  · -- The `Vec` grows.
    have hge : (reg st.data .rbp).toNat ≤ (reg st.data .r13).toNat := le64 h.hc.2.2.1
    have hdx := (congrArg BitVec.toNat (h.hm.regs .rdx _ rfl)).trans
      (hcount hge (of_decide_eq_false (eq64.symm.trans h.hc.2.1)))
    have hC1 := h.cr 0 rfl
    have hdi : reg s1.data .rdi = fr fsz m0 + BitVec.ofNat 64 72 := h.hm.regs .rdi _ rfl
    have esi : reg s1.data .rsi = reg st.data .rsi := h.hm.regs .rsi _ rfl
    have hoff : ∀ i < 16, ¬ InBlks (wordsBlk q cap.toNat) (fr fsz m0 + BitVec.ofNat 64 72 + BitVec.ofNat 64 i) :=
      fun i hi ⟨b, hb, hq⟩ ↦ by
        rw [addr_add] at hq
        exact zone_off_stack he.pre no_blk (frame_scr he.stk hS1 (by omega))
          (hC1.body.zone _ ⟨b, List.mem_append_left _ hb, hq⟩)
    have h80 : fr fsz m0 + BitVec.ofNat 64 72 + 8#64 = fr fsz m0 + BitVec.ofNat 64 80 := addr_add _ 72 8
    refine Eventually.bind (stop_apply (hre σ q cap.toNat) h.pc.1 ⟨hC1.callOk he hS (List.Perm.refl _),
      by rw [hdi]; exact hC1.outOk he hS (by decide) (by decide), by rw [hdi]; exact hoff,
      by rw [hdi]; exact hC1.fr.saved (72, cap) (List.mem_append_left _ (by simp)),
      by rw [hdi, h80]; exact hC1.fr.saved (80, q) (List.mem_append_left _ (by simp)), by rw [esi]; exact hsi, by
        rw [hdx, show reg s1.data .r13 = reg st.data .r13 from h.hm.regs .r13 (.reg .r13) rfl,
          show reg s1.data .rbp = reg st.data .rbp from h.hm.regs .rbp (.reg .rbp) rfl]⟩) fun s2 h2 ↦ ?_
    rcases h2.symm with h2 | ⟨g1, g2, σ', q', cap', ef, w1, w2, w3, w4, w5⟩
    · exact .done _ (.inl (.inr (.inr h2)))
    rw [hdi] at ef w1 w2
    rw [h80] at w2
    rw [esi, hdx] at w3
    have hcs : ∀ r, calleeSaved r = true → reg s2.data r = reg s1.data r := ef.post.1.1
    have hks : (kept ([(88, reg st.data .rsi), (16, f), (48, pos)] ++ ws)).all
        (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz) && (decide (o + 8 ≤ 72) || decide (88 ≤ o))) = true := by
      rw [hw.kept_eq (ks := [88, 16, 48]) rfl]; decide +kernel
    have hC2 := hC1.call he hS ef g2 (L' := Lx) (List.Perm.refl _) (fun p hp' ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_off hp'
        have h1 := he.stk.1
        refine .inl (he.scr_ok ((scratch_iff h1).mpr ?_))
        rw [addr_add, fr_off he.stk hS1 (by omega)]
        omega) (ex' := [(88, reg st.data .rsi), (16, f), (48, pos)] ++ ws) (fun x hx ↦ by
        rw [List.mem_append] at hx ⊢
        exact hx.imp id fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      (List.all_eq_true.mpr fun o ho ↦ by
        have := List.all_eq_true.mp hks o ho
        simp only [Bool.and_eq_true] at this ⊢
        exact this.1) fun o ho i hi ↦ by
        have := List.all_eq_true.mp hks o ho
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
        exact frame_miss he.stk hS1 (by decide) (by decide) (by omega) (by omega)
    have hcap' : cap' < 2 ^ 64 := by rw [← w1.2]; exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    have ecap : (BitVec.ofNat 64 cap').toNat = cap' := nlit hcap'
    have hC3 : Cr rt S σ0 tb R m0 8 σ' (wordsBlk q' (BitVec.ofNat 64 cap').toNat ++ Lx)
        ([(88, reg st.data .rsi), (16, f), (48, pos)] ++ ((72, BitVec.ofNat 64 cap') :: (80, q') :: ws)) s2.data := by
      refine ⟨by rw [ecap]; exact hC2.body, ((hC2.fr.add w2).add (o := 72) (x := BitVec.ofNat 64 cap')
        (by rw [ecap]; exact w1)).sub fun x hx ↦ ?_, hC2.rnd⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx ⊢
      rcases hx with h | h | h | h | h | h <;> simp only [h, eq_self, true_or, or_true]
    have htx : Rd s2.data.dmem A n := ⟨fun i hi ↦ by
      obtain ⟨b, hb, hq⟩ := hL.inB i hi
      rw [hC1.call_keeps he hS ef (L' := Lx) (List.Perm.refl _) hb hq fun hin ↦ by
        obtain ⟨o, ho, h2⟩ := inRange_off hin
        rw [addr_add] at h2
        exact zone_off_stack he.pre no_blk (frame_scr he.stk hS1 (by omega))
          (hC1.body.zone _ ⟨b, List.mem_append_right _ hb, h2 ▸ hq⟩)]
      exact h.hm.kept_ro hwf _ (hL.txt.1 i hi), hL.txt.2⟩
    refine e1315_run hp he hS1 hw hC3 ?_ htx hL.inB
      (hN.eq ((hcs .r12 rfl).trans (h.hm.regs .r12 _ rfl))) ((hcs .rbx rfl).trans ((h.hm.regs .rbx _ rfl).trans hb))
      ?_ ?_ (g1.trans h.pc.2)
    · rw [hcs .r15 rfl, show reg s1.data .r15 = reg st.data .r15 from h.hm.regs .r15 _ rfl]
      exact hL.r15
    all_goals
      rw [hcs .r13 rfl, hcs .rbp rfl, show reg s1.data .r13 = reg st.data .r13 from h.hm.regs .r13 _ rfl,
        show reg s1.data .rbp = reg st.data .rbp from h.hm.regs .rbp _ rfl]
    · exact hge
    · rw [ecap]
      omega
  all_goals
    have hge : (reg st.data .rbp).toNat ≤ (reg st.data .r13).toNat := le64 h.hc.2.2.2.1
    have hct := hcount hge (of_decide_eq_false (eq64.symm.trans h.hc.2.2.1))
    have hfit := le_max h.hc.2.1
    rw [hct, hroomE] at hfit
    have e13 : reg s1.data .r13 = reg st.data .r13 := h.hm.regs .r13 _ rfl
    have ebp : reg s1.data .rbp = reg st.data .rbp := h.hm.regs .rbp _ rfl
    have esi : reg s1.data .rsi = reg st.data .rsi := h.hm.regs .rsi _ rfl
    refine push_part hp he hS1 hw (hkeep (h.hm.kept_ro hwf) (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> first
          | exact h.hm.regs .rdi (.reg .rdi) rfl
          | exact h.hm.regs .rsi (.reg .rsi) rfl
          | exact h.hm.regs .r15 (.reg .r15) rfl) ⟨σ, h.cr 8 rfl⟩)
      (hN.eq (h.hm.regs .r12 _ rfl)) ((h.hm.regs .rbx _ rfl).trans hb)
      (d := (reg st.data .r13).toNat - (reg st.data .rbp).toNat) (by rw [e13, ebp]; omega) (by rw [esi]; omega) ?_
  · have h1 : (reg st.data .r13).toNat ≤ (reg st.data .rbp).toNat := ule64 h.hc.1
    exact .inr ⟨h.pc, by omega⟩
  · have h1 : (reg st.data .rbp).toNat < (reg st.data .r13).toNat := ugt64 h.hc.1
    exact .inl ⟨h.pc, by omega, by rw [show reg s1.data .rax = _ from h.hm.regs .rax _ rfl, hsub, nsub hge]⟩

/-- **The two numbers of a part**, from directive `980`: the part's `e` bytes at RCX. -/
theorem e980_run (hp : NativeRustcX64.Placed code k) (hre : ReserveUsizeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hw : IsListW ws)
    (hL : Lst rt S σ0 tb R m0 ws Lx A n cap q [(88, reg st.data .rsi), (16, f), (48, pos)] st.data)
    (hN : Nxt f pos p n st.data) (ha : reg st.data .rax = A) {e : Nat} (hrd : Rd st.data.dmem (reg st.data .rcx) e)
    (h8 : (reg st.data .r8).toNat = e) (h13 : (reg st.data .r13).toNat = 0) (hpc : st.pc = Host.addrOf (k + 980)) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  obtain ⟨σ, hC⟩ := hL.cr
  have herr : ∀ s1 : MachineState, s1.pc = Host.addrOf (k + 1333) →
      Lst rt S σ0 tb R m0 ws Lx A n cap q [(88, reg st.data .rsi), (16, f), (48, pos)] s1.data →
      Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) s1 := fun s1 hs h ↦
    let ⟨σ, hC⟩ := h.cr
    .done _ (.inl (.inr (.inl ⟨hs, σ, cap, q, hC.withFr (hC.fr.sub fun _ h ↦ List.mem_append_right _ h), h.rdi⟩)))
  -- From the first number on.
  have nums : ∀ s1 : MachineState, s1.pc = Host.addrOf (k + 1067) →
      Lst rt S σ0 tb R m0 ws Lx A n cap q [(88, reg st.data .rsi), (16, f), (48, pos)] s1.data →
      reg s1.data .rsi = reg st.data .rsi → reg s1.data .r12 = reg st.data .r12 → reg s1.data .rax = A →
      Rd s1.data.dmem (reg s1.data .rcx) (reg s1.data .r10).toNat →
      Rd s1.data.dmem (reg s1.data .r9) (reg s1.data .r8).toNat →
      Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) s1 := by
    intro s1 hs h1 h2 h3 h4 h5 h6
    refine Eventually.bind (first_run hp h5 rfl hs) fun s2 ⟨hk2, g⟩ ↦ ?_
    have hL2 := h1.kp hk2 rfl rfl rfl rfl
    rcases g with g | ⟨g, gb⟩
    · exact herr s2 g hL2
    refine Eventually.bind (last_run hp (n := (reg s2.data .r8).toNat)
      (by rw [hk2.mem, hk2.regs .r9 rfl, hk2.regs .r8 rfl]; exact h6) rfl g) fun s3 ⟨hk3, g'⟩ ↦ ?_
    have hL3 := hL2.kp hk3 rfl rfl rfl rfl
    rcases g' with g' | g'
    · exact herr s3 g' hL3
    have e3 : reg s3.data .rsi = reg st.data .rsi := (hk3.regs .rsi rfl).trans ((hk2.regs .rsi rfl).trans h2)
    exact e1209_run hp hre he hS hw (by rw [e3]; exact hL3)
      (hN.eq ((hk3.regs .r12 rfl).trans ((hk2.regs .r12 rfl).trans h3)))
      ((hk3.regs .rbx rfl).trans (gb.trans h4)) g'
  refine Eventually.bind (Dash.search hp (b := (reg st.data .rcx).toNat) (n := e) (p0 := 0)
    ⟨rfl, h8, hrd, he.own_rd hC.body.kept (by simp [topoImageOwn]), he.own_rd hC.body.kept (by simp [topoImageOwn]),
      he.own_rd hC.body.kept (by simp [topoImageOwn])⟩ h13 (Nat.zero_le _) hpc) fun s1 ⟨hk1, g⟩ ↦ ?_
  have hL1 := hL.kp hk1 rfl rfl rfl rfl
  have e8 : (reg s1.data .r8).toNat = e := by rw [hk1.regs .r8 rfl]; exact h8
  have hrd1 : Rd s1.data.dmem (reg s1.data .rcx) e := by rw [hk1.mem, hk1.regs .rcx rfl]; exact hrd
  rcases g with g | ⟨g, i, -, hi, e10, e9, -⟩
  · refine ro_walk hp w1064 (by decide +kernel) [.r8, .r9, .r10] (by decide +kernel) g [] trivial rfl trivial trivial
      trivial trivial ⟨fun s2 hr _ hs2 hk2 ↦ nums s2 hs2 (hL1.kp hk2 rfl rfl rfl rfl)
        ((hk2.regs .rsi rfl).trans (hk1.regs .rsi rfl)) ((hk2.regs .r12 rfl).trans (hk1.regs .r12 rfl))
        ((hk2.regs .rax rfl).trans ((hk1.regs .rax rfl).trans ha)) ?_ ?_, trivial⟩
    · rw [show reg s2.data .r10 = reg s1.data .r8 from hr .r10 _ rfl, e8, hk2.mem, hk2.regs .rcx rfl]
      exact hrd1
    · rw [show reg s2.data .r8 = reg s1.data .r8 from hr .r8 _ rfl, e8, hk2.mem,
        show reg s2.data .r9 = reg s1.data .rcx from hr .r9 _ rfl]
      exact hrd1
  · have hlt := (reg s1.data .r8).isLt
    refine ro_walk hp w1061 (by decide +kernel) [.r8, .r9, .r10] (by decide +kernel) g [] trivial rfl trivial trivial
      trivial trivial ⟨fun s2 hr _ hs2 hk2 ↦ nums s2 hs2 (hL1.kp hk2 rfl rfl rfl rfl)
        ((hk2.regs .rsi rfl).trans (hk1.regs .rsi rfl)) ((hk2.regs .r12 rfl).trans (hk1.regs .r12 rfl))
        ((hk2.regs .rax rfl).trans ((hk1.regs .rax rfl).trans ha)) ?_ ?_, trivial⟩
    · rw [show reg s2.data .r10 = reg s1.data .r10 from hr .r10 _ rfl, e10, hk2.mem, hk2.regs .rcx rfl]
      exact hrd1.take (by omega)
    · have f8 := hr .r8 _ rfl
      have f9 := hr .r9 _ rfl
      evals at f8 f9
      rw [f8, f9, hk2.mem, nsub (by omega), e8, e9, word_eq e9, BitVec.zero_add]
      exact hrd1.sub (by omega) (by omega)

/-- **One part**, from directive `871`. -/
theorem part_run (hp : NativeRustcX64.Placed code k) (hre : ReserveUsizeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hw : IsListW ws) (h : AtPart rt S k σ0 tb R m0 ws Lx A n p st) :
    Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨hpc, hpn, hcx, h12, hax, cap, q, hL⟩ := h
  have h15 := (reg st.data .r15).isLt
  refine ro_walk hp w871 (by decide +kernel) [] (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 _ _ hs hk ↦ ?_, fun s1 _ hc _ _ ↦ absurd
      (show (reg st.data .r15).toNat < (reg st.data .r12).toNat from lt64 (not_false hc.1))
      (by rw [hL.r15, h12]; omega), trivial⟩
  have hL1 := hL.kp hk rfl rfl rfl rfl
  obtain ⟨σ1, hC1⟩ := hL1.cr
  have a1 : reg s1.data .rax = A := (hk.regs .rax rfl).trans hax
  refine Eventually.bind (Comma.search hp (b := A.toNat) (n := n) (p0 := p)
    ⟨by rw [a1], hL1.r15, by rw [a1]; exact hL1.txt,
    he.own_rd hC1.body.kept (by simp [topoImageOwn]), he.own_rd hC1.body.kept (by simp [topoImageOwn]),
    he.own_rd hC1.body.kept (by simp [topoImageOwn])⟩ (by rw [hk.regs .r12 rfl]; exact h12) hpn hs) fun s2 ⟨hk2, g⟩ ↦ ?_
  have hL2 := hL1.kp hk2 rfl rfl rfl rfl
  obtain ⟨σ2, hC2⟩ := hL2.cr
  have a2 : reg s2.data .rax = A := (hk2.regs .rax rfl).trans a1
  have ecx : (reg s2.data .rcx).toNat = p := by rw [hk2.regs .rcx rfl, hk.regs .rcx rfl]; exact hcx
  have esi : reg s2.data .rsi = reg st.data .rsi := (hk2.regs .rsi rfl).trans (hk.regs .rsi rfl)
  have hwf := wenv_wf (Ws := []) (Rs := []) (ret := (Host.addrOf (k + 0)).toBitVec) he.stk hS1 (hC2.body.stack he.pre no_blk)
    (fun _ h ↦ nomatch h) .nil fun _ h ↦ nomatch h
  have hkept := hw.keptV (cap := cap) (q := q) (xs := [(88, reg st.data .rsi)]) (ks := [88]) rfl
  have hacx : reg s2.data .rax + reg s2.data .rcx = A + BitVec.ofNat 64 p := by
    rw [a2, word_eq ecx, BitVec.zero_add]
  have h15' := hL2.r15
  -- The state at `980`, from what the walk wrote.
  have go : ∀ (s3 : MachineState) (pos : BitVec 64) (e : Nat), s3.pc = Host.addrOf (k + 980) →
      Kept s2.data.dmem s3.data.dmem →
      Cr rt S σ0 tb R m0 8 σ2 (wordsBlk q cap.toNat ++ Lx) ([(88, reg st.data .rsi)] ++ ((72, cap) :: (80, q) :: ws))
        s3.data →
      WordAt s3.data.dmem (fr fsz m0 + BitVec.ofNat 64 48) 8 pos.toNat →
      (s3.data.dmem.get? (fr fsz m0 + BitVec.ofNat 64 16) = some 1 ∨
        (p < pos.toNat ∧ pos.toNat ≤ n ∧ (reg s3.data .r12).toNat = pos.toNat)) →
      reg s3.data .rsi = reg s2.data .rsi → reg s3.data .rdi = reg s2.data .rdi → reg s3.data .r15 = reg s2.data .r15 →
      reg s3.data .rax = reg s2.data .rax → reg s3.data .rcx = A + BitVec.ofNat 64 p → p + e ≤ n →
      (reg s3.data .r8).toNat = e → reg s3.data .r13 = 0#64 →
      Eventually (step1 Host.exe) (PartEnd rt S k σ0 tb R m0 ws Lx A n p) s3 := by
    intro s3 pos e hs hkd hC3 hw48 hfl r1 r2 r3 r4 r5 r6 r7 r8
    obtain ⟨f, hf⟩ := hC3.anyWord he hS1 (o := 16) (by decide)
    have txt := hL2.txt.kept hkd
    have e1 : reg s3.data .rsi = reg st.data .rsi := r1.trans esi
    refine e980_run hp hre he hS hw (f := f) (pos := pos)
      ⟨⟨σ2, hC3.withFr (((hC3.fr.add hw48).add hf).sub fun x hx ↦ ?_)⟩,
      by rw [r3]; exact h15', r2.trans hL2.rdi, by rw [r1]; exact hL2.rsi, txt, hL2.inB⟩ (fun h0 ↦ ?_) (r4.trans a2) (e := e)
      (by rw [r5]; exact txt.sub (by omega) (by omega)) r7 (by rw [r8]; rfl) hs
    · rw [e1] at hx
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx ⊢
      rcases hx with h | h | h | h | h | h <;> simp only [h, eq_self, true_or, or_true]
    · rcases hfl with hfl | hfl
      · have h1 : s3.data.dmem.get? (fr fsz m0 + BitVec.ofNat 64 16) = some (byteOf f 0) :=
          WordAt.bytes hf 0 (by decide)
        rw [hfl, h0] at h1
        exact absurd h1 (by decide)
      · exact hfl
  rcases g with g | ⟨g, i, h1, h2, e8, e9, -⟩
  · refine Cr.step0 (j := 0) (ex' := [(88, reg st.data .rsi)] ++ ((72, cap) :: (80, q) :: ws)) hp w964 he hS1 hC2 g
      (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩ trivial [(0, 16, 20), (0, 48, 56)] (by decide +kernel) rfl
      (fun _ h ↦ h) (by rw [hkept]; decide +kernel) ⟨fun s3 h ↦ ?_, trivial⟩
    have hb := h.hm.bytesAt_write (r := 0) (o := 16) (n := 4) (b := fr fsz m0) (sz := 840) rfl (by decide)
      (v := .un .trunc .W32 (.bin .merge .W8 (.reg .rdx) (.lit 1))) (by decide +kernel) 0 (by simp)
    rw [BitVec.add_zero] at hb
    refine go s3 (reg s2.data .rcx) (n - p) h.pc (h.hm.kept_ro hwf) (h.cr 8 rfl)
      (word_written h.hm (r := 0) (o := 48) (n := 8) (b := fr fsz m0) (sz := 840) rfl (by decide) (v := .reg .rcx)
        (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (.inl (hb.trans (congrArg some (flag_byte _)))) (h.hm.regs .rsi _ rfl) (h.hm.regs .rdi _ rfl)
      (h.hm.regs .r15 _ rfl) (h.hm.regs .rax _ rfl) ((h.hm.regs .rcx _ rfl).trans (add64.trans hacx)) (by omega) ?_
      (h.hm.regs .r13 _ rfl)
    rw [show reg s3.data .r8 = reg s2.data .r15 - reg s2.data .rcx from (h.hm.regs .r8 _ rfl).trans sub64,
      nsub (by omega), h15', ecx]
  · have hlt := (reg s2.data .r9).isLt
    refine Cr.step0 (j := 0) (ex' := [(88, reg st.data .rsi)] ++ ((72, cap) :: (80, q) :: ws)) hp w960 he hS1 hC2 g
      (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩ trivial [(0, 16, 20), (0, 48, 56)] (by decide +kernel) rfl
      (fun _ h ↦ h) (by rw [hkept]; decide +kernel) ⟨fun s3 h ↦ ?_, trivial⟩
    refine go s3 (reg s2.data .r9) (i - p) h.pc (h.hm.kept_ro hwf) (h.cr 8 rfl)
      (word_written h.hm (r := 0) (o := 48) (n := 8) (b := fr fsz m0) (sz := 840) rfl (by decide) (v := .reg .r9)
        (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
      (.inr ⟨by omega, by omega, congrArg BitVec.toNat (h.hm.regs .r12 _ rfl)⟩) (h.hm.regs .rsi _ rfl)
      (h.hm.regs .rdi _ rfl) (h.hm.regs .r15 _ rfl) (h.hm.regs .rax _ rfl)
      ((h.hm.regs .rcx _ rfl).trans (add64.trans hacx)) (by omega) ?_ (h.hm.regs .r13 _ rfl)
    rw [show reg s3.data .r8 = reg s2.data .r8 - reg s2.data .rcx from (h.hm.regs .r8 _ rfl).trans sub64,
      nsub (by omega), e8, ecx]

/-- **The CPU list**: every part, to `2374` with the `Vec` filled, to `1333` for a part that is no range, or to a stop.
-/
theorem list_run (hp : NativeRustcX64.Placed code k) (hre : ReserveUsizeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hw : IsListW ws) (h : AtPart rt S k σ0 tb R m0 ws Lx A n p st) :
    Eventually (step1 Host.exe) (ListEnd rt S k σ0 tb R m0 ws Lx) st := by
  refine loop (fun μ s ↦ ∃ p, μ = n - p ∧ p ≤ n ∧ AtPart rt S k σ0 tb R m0 ws Lx A n p s) ?_ ⟨p, rfl, h.2.1, h⟩
  rintro μ s ⟨p, rfl, hpn, h⟩
  exact (part_run hp hre he hS hw h).mono fun s1 h1 ↦ h1.imp id fun ⟨p', hp', h'⟩ ↦
    ⟨n - p', by have := h'.2.1; omega, p', rfl, h'.2.1, h'⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
