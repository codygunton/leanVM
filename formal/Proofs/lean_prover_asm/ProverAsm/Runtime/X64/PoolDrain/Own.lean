module

public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Hrk.Kit
public import ProverAsm.Runtime.X64.Reserve
import all Kraken.X64.Semantics

/-!
# What `drain`'s own instructions read and write

The pinned `parallel::drain` runs a dispatch's claims. This module walks its own instructions, and nothing else: not the
claims, not the functions it calls, and it says nothing of what a dispatch computes (`DrainSpecMachine`, which stays a
hypothesis).

- `drain_own`: without a panic they read the frame, the job's three words, `TOPOLOGY`, the counter and the vtable's
  `call` slot, and write the frame and the counter.
- `drain_panic`: from the landing pads, where the unwinder brings the thread after a claim's panic, they read the frame,
  the panic words (`Pool` 544 to 568), `GLOBAL_PANIC_COUNT` and `syscall`'s slot, and write the frame and the panic
  words.

So they write no byte of a worker's entry, of the pool's array, of its address and length (`Pool` 576 to 592), of the
generation, `entry` or `exited`.

## The form

Other threads run at the same time. So the run is cut before each access of a word that they may change, and each
segment, from one cut to the next, has one such access at most. A cut speaks of registers, of mapped memory and of the
vtable's slot, never of the value of a shared word (`At.others`). A segment is a run whose every step reads and writes
only the given bytes (`step1Acc`). `Place` holds what the walks need: the ranges do not wrap around, and the ranges that
are written are apart from the others.

Not in here: that the unwinder reaches the landing pads only after a panic, and with these registers; the functions that
`drain` calls after a panic (`catch_unwind::cleanup`, `lock_contended`, `is_zero_slow_path`) and the last wake.
-/

namespace ProverAsm.Runtime.Drain

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.Hrk (wfRo_split)
open ProverX64V3Clmul.Pool.ParallelDrain (code jumpTargets)

@[expose] public section

/-- A range of bytes: its address and its size. -/
abbrev Rng := BitVec 64 × Nat

/-- `q` is a byte of one of the ranges. -/
def In (l : List Rng) (q : BitVec 64) : Prop := ∃ r ∈ l, InRange r.1 r.2 q

/-- The frame at `f`: 80 bytes below the entry's RSP, and the return address. -/
abbrev frR (f : BitVec 64) : Rng := (f, 88)
/-- The counter of the pool at `p`. -/
abbrev cntR (p : BitVec 64) : Rng := (p + 128#64, 8)
/-- The job's three words. -/
abbrev jobR (p : BitVec 64) : Rng := (p + 512#64, 24)
/-- The panic words: the mutex, its poison flag, the payload. -/
abbrev panR (p : BitVec 64) : Rng := (p + 544#64, 24)
/-- `TOPOLOGY`. -/
abbrev topoR [Kraken.Labels] : Rng := (addrOf topologyLabel, 20)
/-- `GLOBAL_PANIC_COUNT`. -/
abbrev gpcR [Kraken.Labels] : Rng := (addrOf globalPanicCountLabel, 8)
/-- `syscall`'s slot. -/
abbrev sysR [Kraken.Labels] : Rng := (gotAddr "syscall", 8)

/-- What the instructions read and write without a panic, `sl` the vtable's `call` slot. -/
abbrev rdM [Kraken.Labels] (p f sl : BitVec 64) : List Rng := [frR f, cntR p, jobR p, topoR, (sl, 8)]
@[inherit_doc rdM]
abbrev wrM (p f : BitVec 64) : List Rng := [frR f, cntR p]

/-- What they read and write after a panic. -/
abbrev rdP [Kraken.Labels] (p f : BitVec 64) : List Rng := [frR f, panR p, gpcR, sysR]
@[inherit_doc rdP]
abbrev wrP (p f : BitVec 64) : List Rng := [frR f, panR p]

/-- **The ranges in place**: none wraps around, and those that are written are apart from the others. -/
structure Place [Kraken.Labels] (p f sl : BitVec 64) : Prop where
  wrap : ∀ r ∈ rdM p f sl ++ rdP p f, NoWrap r.1 r.2
  frame : ∀ r ∈ [cntR p, jobR p, topoR, (sl, 8), panR p, gpcR, sysR], Apart f 88 r.1 r.2
  cnt : Apart (p + 128#64) 8 sl 8
  pan : ∀ r ∈ [gpcR, sysR], Apart (p + 544#64) 24 r.1 r.2

/-- The ranges `l` are data memory in `d`. -/
def MapR (l : List Rng) (d : DataMem) : Prop := ∀ r ∈ l, Mapped d r.1 r.2

/-! ## The walks' states -/

/-- A walk's environment from `m`: the ranges `Ws`, which it may write, then `Rs`. -/
def envD (Ws Rs : List Rng) (vars : Nat → BitVec 64) (ret : BitVec 64) (m : MachineData) : Env :=
  { Env.ofMachine m (Ws ++ Rs) vars ret with roRegions := List.range' Ws.length Rs.length }

/-- The entry: the frame, the job's words, `TOPOLOGY`, complete. -/
def sE : SState :=
  { init [88, 24, 20] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 (-512))] [(topologyLabel, 2)] with
    known := [⟨2, 16, 4, .lit 0⟩], roRegions := [1, 2] }

/-- Before the first claim: the frame, the counter, the vtable's slot, which holds `var 0`. -/
def sA : SState :=
  { init [88, 8, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-128))] [] [] [(.bin .add .W64 (.reg .r13) (.lit 40), 2, 0)] with
    known := [⟨2, 0, 8, .var 0⟩], roRegions := [2] }

/-- After it: the frame, the counter. -/
def sB : SState := { init [88, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-128))] with roRegions := [] }

/-- After a panic: the frame, the panic words, `GLOBAL_PANIC_COUNT`, `syscall`'s slot; `r14` more registers. -/
def sP (r14 : List (Reg64 × Sym)) : SState :=
  { init [88, 24, 8, 8] ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-544))] ++ r14)
      [(globalPanicCountLabel, 2), (gotLabel "syscall", 3)] with roRegions := [2, 3] }

/-- The leaf's writes are in the first `n` regions, within their sizes. -/
def wrOk (n : Nat) (S : SState) : Bool :=
  S.mem.all fun w ↦ decide (w.r < n) && (S.regions[w.r]?).any fun z ↦ decide (w.off + w.n ≤ z)

end

set_option Elab.async false

sym_walk wE := run code jumpTargets [20] 0 sE
sym_walk w20 := run code jumpTargets [34, 39] 20 sA
sym_walk w35 := run code jumpTargets [48] 35 sA
sym_walk w40 := run code jumpTargets [48] 40 sA
sym_walk w48 := run code jumpTargets [57] 48 sA
sym_walk w57 := run code jumpTargets [70, 76] 57 sB
sym_walk w71 := run code jumpTargets [85] 71 sB
sym_walk w77 := run code jumpTargets [85] 77 sB
sym_walk w85 := run code jumpTargets [93] 85 sB
sym_walk w93 := run code jumpTargets [70, 76] 93 sB

sym_walk p117 := run code jumpTargets [] 117 (sP [])
sym_walk p119 := run code jumpTargets [] 119 (sP [])
sym_walk p121 := run code jumpTargets [] 121 (sP [])
sym_walk p125 := run code jumpTargets [131] 125 (sP [])
sym_walk p131 := run code jumpTargets [132] 131 (sP [(.r14, .ptr 1 0)])
sym_walk p132 := run code jumpTargets [138] 132 (sP [(.r14, .ptr 1 0)])
sym_walk p138 := run code jumpTargets [142] 138 (sP [(.r14, .ptr 1 0)])
sym_walk p142 := run code jumpTargets [150, 155] 142 (sP [(.r14, .ptr 1 0)])
sym_walk p150 := run code jumpTargets [155] 150 (sP [(.r14, .ptr 1 0)])
sym_walk p155 := run code jumpTargets [] 155 (sP [(.r14, .ptr 1 0)])
sym_walk p174 := run code jumpTargets [138] 174 (sP [(.r14, .ptr 1 0)])
sym_walk p180 := run code jumpTargets [142] 180 (sP [(.r14, .ptr 1 0)])
sym_walk p197 := run code jumpTargets [155] 197 (sP [(.r14, .ptr 1 0)])

theorem code34 : code[34]? = some (divDir .W64 .r12) := by decide +kernel
theorem code39 : code[39]? = some (divDir .W32 .r12) := by decide +kernel
theorem code70 : code[70]? = some (divDir .W64 .r12) := by decide +kernel
theorem code76 : code[76]? = some (divDir .W32 .r12) := by decide +kernel

public section

/-! ## Values -/

section
variable [Kraken.Labels] {E : Env} {a b : Sym}

theorem eqv : (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  show ((a.eval E).setWidth 64 == (b.eval E).setWidth 64) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-- A value that the code tested against `0`. -/
theorem nz (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = false) : a.eval E ≠ 0#64 := fun h0 ↦ by
  rw [eqv] at h
  refine of_decide_eq_false h ?_
  show (((a.eval E).setWidth 64 &&& (a.eval E).setWidth 64).setWidth 64) = 0#64
  rw [BitVec.and_self, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact h0

/-- A value below `2 ^ 32`, as the code tests two at once. -/
theorem lo32 (h : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)) (.lit 0)).eval E = true) :
    (b.eval E).toNat < 2 ^ 32 := by
  rw [eqv] at h
  have h : ((((a.eval E).setWidth 64 ||| (b.eval E).setWidth 64).setWidth 64).setWidth 64 >>>
      shiftCount .W64 (BitVec.ofNat 64 32)).setWidth 64 = 0#64 := of_decide_eq_true h
  simp only [BitVec.setWidth_eq, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide] at h
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_or] at h
  have h1 : (0#64).toNat = 0 := rfl
  have h2 : (b.eval E).toNat ≤ (a.eval E).toNat ||| (b.eval E).toNat := Nat.right_le_or
  omega

end

theorem ofN (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mem2 {α : Type} {a b c : α} : a ∈ [b, c] ↔ a = b ∨ a = c := by simp

/-- An address of the pool, as the walks know it. -/
theorem back_at (p : BitVec 64) {n : BitVec 64} {o : Int} (h : n + BitVec.ofInt 64 o = 0#64) :
    p + n + BitVec.ofInt 64 o = p := by
  rw [BitVec.add_assoc, h, BitVec.add_zero]

theorem In.mono {l l' : List Rng} (h : ∀ r ∈ l, r ∈ l') {q : BitVec 64} (hq : In l q) : In l' q :=
  let ⟨r, hr, hi⟩ := hq
  ⟨r, h r hr, hi⟩

/-! ## A segment's walk -/

section
variable [Host] {k : Nat} {Ws Rs rd wr : List Rng} {vars : Nat → BitVec 64} {ret : BitVec 64} {m : MachineData}

omit [Host] in
/-- The environment is well formed. -/
theorem envD_wf (hm : MapR (Ws ++ Rs) m.dmem) (hn : ∀ r ∈ Ws ++ Rs, NoWrap r.1 r.2)
    (hw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) :
    (envD Ws Rs vars ret m).WFRo :=
  wfRo_split Ws Rs rfl rfl (fun r h ↦ ⟨hm r h, hn r h⟩) hw hr

/-- **A segment of plain instructions**: every step within `rd` and `wr`; at each leaf memory changed only in `Ws`. -/
theorem seg (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {cuts : List Nat}
    (hw : run code jumpTargets cuts i S = some lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hwf : (envD Ws Rs vars ret st.data).WFRo) (hn : ∀ r ∈ Ws, NoWrap r.1 r.2) (hrd : ∀ r ∈ Ws ++ Rs, r ∈ rd)
    (hwr : ∀ r ∈ Ws, r ∈ wr) (hret : AllOf (fun lf ↦ lf.stop.RetOk (envD Ws Rs vars ret st.data) k) lv)
    (hm : Match (envD Ws Rs vars ret st.data) S st.data) (n : Nat)
    (hok : (lv.all fun lf ↦ wrOk n lf.S) = true) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (envD Ws Rs vars ret st.data) k st' → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (In wr) → R st') lv)
    (hlen : n = Ws.length := by rfl) : Eventually (step1Acc (In rd) (In wr) Host.exe) R st := by
  subst hlen
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := hpc
  subst hpc
  refine (run_reachesAcc hp hw hwf (fun _ h ↦ mem_of_allOf hret h) hm (fun r b n h j hj ↦ ?_) fun r b n h hr j hj ↦
    ?_).monoR fun st' ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st' h (h.1.kept_ro hwf) fun q hq ↦
      h.1.sameOutside_ro hwf q fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hq ?_
  · exact ⟨(b, n), hrd _ (List.mem_of_getElem? h), Cfg.inRange_base_add hj⟩
  · refine ⟨(b, n), hwr _ ?_, Cfg.inRange_base_add hj⟩
    have h : (Ws ++ Rs)[r]? = some (b, n) := h
    by_cases hlt : r < Ws.length
    · rw [List.getElem?_append_left hlt] at h
      exact List.mem_of_getElem? h
    · refine absurd (List.mem_range'_1.mpr ⟨by omega, ?_⟩) hr
      obtain ⟨h', -⟩ := List.getElem?_eq_some_iff.mp h
      rwa [List.length_append] at h'
  · have h3 := List.all_eq_true.mp (List.all_eq_true.mp hok lf hlf) w hw'
    rw [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h3
    obtain ⟨h4, z, hz, h5⟩ := h3
    have h5 := of_decide_eq_true h5
    obtain ⟨b', hb'⟩ := h.1.regions _ _ hz
    obtain ⟨rfl, rfl⟩ : b' = b ∧ z = sz := by simpa using hb'.symm.trans hb
    have hb : (Ws ++ Rs)[w.r]? = some (b', z) := hb
    rw [List.getElem?_append_left h4] at hb
    have hmem := List.mem_of_getElem? hb
    have := hn _ hmem
    refine ⟨_, hwr _ hmem, (inRange_iff this).mpr ?_⟩
    dsimp only
    omega

/-- **A walk's state holds** at `m`. -/
theorem st_ok {sizes : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)}
    {aliases : List (Sym × Nat × Int)} {known : List Write} {ro : List Nat} (hro : ro = List.range' Ws.length Rs.length)
    (hz : RegionsOk sizes (Ws ++ Rs)) (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (envD Ws Rs vars ret m)) regs)
    (hl : AllOf (fun q ↦ (envD Ws Rs vars ret m).base q.2 = (Kraken.Labels.label! q.1).toBitVec) labs)
    (ha : AllOf (fun q ↦ q.1.eval (envD Ws Rs vars ret m) =
      (envD Ws Rs vars ret m).base q.2.1 + BitVec.ofInt 64 q.2.2) aliases)
    (hk : AllOf (fun w ↦ ∃ (b : BitVec 64) (x : BitVec 64), (envD Ws Rs vars ret m).base w.r = b ∧
      w.v.eval (envD Ws Rs vars ret m) = x ∧ WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat) known) :
    Match (envD Ws Rs vars ret m) { init sizes regs labs [] aliases with known := known, roRegions := ro } m := by
  subst hro
  exact { match_ofMachine_ro (m := m) (vars := vars) (ret := ret) (ro := List.range' Ws.length Rs.length)
      (bounds := []) hz hr hl trivial ha with
    known := fun w hw i hi ↦ by
      obtain ⟨b, x, h1, h2, h3⟩ := mem_of_allOf hk hw
      show m.dmem.get? ((envD Ws Rs vars ret m).base w.r + _) = some (byteOf (w.v.eval _) i)
      rw [h1, h2]
      exact h3.bytes i hi }

/-- **A division**: one step, that touches no memory and changes RAX and RDX only. -/
theorem div_at (hp : NativeRustcX64.Placed code k) {i : Nat} {w : Width} {r : Reg64} (hw : w = .W32 ∨ w = .W64)
    (hc : code[i]? = some (divDir w r)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hdx : reg st.data .rdx = 0#64) (hr : low w (reg st.data r) ≠ 0) :
    Eventually (step1Acc (In rd) (In wr) Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (i + 1)) ∧
      (∀ x, x ≠ .rax → x ≠ .rdx → reg st'.data x = reg st.data x) ∧ st'.data.dmem = st.data.dmem) st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := hpc
  subst hpc
  let v : Nat → BitVec 64 := fun j ↦ if j = 0 then udivW w (reg d .rax) (reg d r) else umodW w (reg d .rax) (reg d r)
  have hm : Match (Env.ofMachine d [] v 0) (init []) d :=
    match_ofMachine trivial (known := []) trivial (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  have h0 : low w (d.regs.get64 .rdx) = 0 := by
    rw [show d.regs.get64 .rdx = 0#64 from hdx]
    rcases hw with rfl | rfl <;> rfl
  refine (step_divAcc hw (Cfg.placed_infix hp hc) hm h0 hr (i := 0) (j := 1) rfl rfl).monoR fun st' ⟨h1, h2⟩ ↦
    ⟨h1, fun x hx hx' ↦ h2.regs x (.reg x) ?_, Std.ExtHashMap.ext_getElem? fun a ↦ ?_⟩
  · cases x <;> first | rfl | exact absurd rfl hx | exact absurd rfl hx'
  · rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact h2.outside a fun r b n h ↦ nomatch h

end

/-! ## The run without a panic -/

section
variable [Host] {k : Nat} {p f sl e : BitVec 64} {st0 st st' : MachineState}

/-- The cuts, one before each access of the counter. -/
@[expose] def cutsM : List Nat := [20, 48, 57, 85, 93]

/-- **At the cut `i`**: RSP in the frame at `f`, the pool in RBX, the divisor not `0` once it is computed; up to the
first claim the vtable in R13, its `call` slot `sl` holding the job's entry `e`; from then on the entry in R13. -/
structure At (k : Nat) (p f sl e : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : reg st.data .rsp = f + 8#64
  rbx : reg st.data .rbx = p
  div : i ≠ 20 → reg st.data .r12 ≠ 0#64
  slot : i ≤ 48 → reg st.data .r13 + 40#64 = sl ∧ WordAt st.data.dmem sl 8 e.toNat
  entry : 48 < i → reg st.data .r13 = e
  map : MapR (rdM p f sl) st.data.dmem

/-- **At `drain`'s entry**: the pool in RDI, RSP 80 bytes above the frame, the job's vtable `sl - 40`, `TOPOLOGY`
complete. -/
structure Start (k : Nat) (p f sl e : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : reg st.data .rsp = f + 80#64
  rdi : reg st.data .rdi = p
  vt : WordAt st.data.dmem (p + 520#64) 8 (sl - 40#64).toNat
  slot : WordAt st.data.dmem sl 8 e.toNat
  topo : WordAt st.data.dmem (addrOf topologyLabel + 16#64) 4 0
  map : MapR (rdM p f sl) st.data.dmem

/-- **A call of a claim**: at the job's entry `e`, to return to a cut. -/
structure Claim (k : Nat) (p f sl e : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Int64.ofBitVec e
  rsp : rspOf st.data = f
  ret : retOf st.data = Host.addrOf (k + 57) ∨ retOf st.data = Host.addrOf (k + 93)
  rbx : reg st.data .rbx = p
  div : reg st.data .r12 ≠ 0#64
  entry : reg st.data .r13 = e
  map : MapR (rdM p f sl) st.data.dmem

/-- **`drain`'s return** from the segment that began at `st0`: to the return address that its frame held. -/
def Back (f : BitVec 64) (st0 st : MachineState) : Prop :=
  st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf st0.data.dmem (f + 80#64) 8)) ∧ rspOf st.data = f + 88#64

/-- Where a segment that began at `st0` ends: at a cut, at a call of a claim, returned, or at a stop. -/
def NextM (k : Nat) (p f sl e : BitVec 64) (st0 st : MachineState) : Prop :=
  SameOutside st0.data.dmem st.data.dmem (In (wrM p f)) ∧
    ((∃ i ∈ cutsM, At k p f sl e i st) ∨ Claim k p f sl e st ∨ Back f st0 st ∨ AtStop st)

omit [Host] in
theorem MapR.kept {l : List Rng} {d d' : DataMem} (h : MapR l d) (hk : Kept d d') : MapR l d' :=
  fun r hr i hi ↦ hk _ (h r hr i hi)

/-- **The other threads may run at a cut**: whatever they change, but for the vtable's slot, it is still a cut. -/
theorem At.others {i : Nat} (h : At k p f sl e i st) (hs : st' = ⟨{ st.data with dmem := st'.data.dmem }, st.pc⟩)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hsl : ∀ j < 8, st'.data.dmem.get? (sl + BitVec.ofNat 64 j) = st.data.dmem.get? (sl + BitVec.ofNat 64 j)) :
    At k p f sl e i st' := by
  have hr : ∀ r, reg st'.data r = reg st.data r := fun r ↦ by rw [hs]
  exact ⟨by rw [hs]; exact h.pc, by rw [hr]; exact h.rsp, by rw [hr]; exact h.rbx, by rw [hr]; exact h.div,
    fun hi ↦ ⟨by rw [hr]; exact (h.slot hi).1, (h.slot hi).2.of_agree hsl⟩, by rw [hr]; exact h.entry, h.map.kept hk⟩

/-- **A claim's return**, the callee-saved registers and the mapped memory kept: a cut. -/
theorem Claim.back (h : Claim k p f sl e st) (hpc : st'.pc = retOf st.data)
    (hsp : rspOf st'.data = rspOf st.data + 8#64) (hs : Saved st.data st'.data) : ∃ i ∈ cutsM, At k p f sl e i st' := by
  have mk : ∀ i, retOf st.data = Host.addrOf (k + i) → 48 < i → At k p f sl e i st' := fun i hi hlt ↦
    ⟨hpc.trans hi, hsp.trans (by rw [h.rsp]), (hs.1 .rbx rfl).trans h.rbx,
      fun _ ↦ by rw [show reg st'.data .r12 = _ from hs.1 .r12 rfl]; exact h.div, fun hle ↦ absurd hle (by omega),
      fun _ ↦ (hs.1 .r13 rfl).trans h.entry, h.map.kept hs.2⟩
  exact h.ret.elim (fun h' ↦ ⟨57, by decide, mk 57 h' (by decide)⟩) fun h' ↦ ⟨93, by decide, mk 93 h' (by decide)⟩

/-! ### The walks' environments -/

omit [Host] in
theorem sub_A [Kraken.Labels] : ∀ r ∈ [frR f, cntR p] ++ [(sl, 8)], r ∈ rdM p f sl := by simp

omit [Host] in
theorem sub_B [Kraken.Labels] : ∀ r ∈ [frR f, cntR p] ++ ([] : List Rng), r ∈ rdM p f sl := by simp

theorem mem_rd {l : List Rng} {d : DataMem} (h : MapR (rdM p f sl) d) (hl : ∀ r ∈ l, r ∈ rdM p f sl) : MapR l d :=
  fun r hr ↦ h r (hl r hr)

theorem wf_A (hP : Place p f sl) (h : MapR (rdM p f sl) st.data.dmem) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (envD [frR f, cntR p] [(sl, 8)] vars ret st.data).WFRo :=
  envD_wf (mem_rd h sub_A) (fun r hr ↦ hP.wrap r (List.mem_append_left _ (sub_A r hr)))
    (List.pairwise_pair.mpr (hP.frame (cntR p) (by simp)))
    fun w hw r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rcases mem2.mp hw with rfl | rfl
      · exact hP.frame (sl, 8) (by simp)
      · exact hP.cnt

theorem wf_B (hP : Place p f sl) (h : MapR (rdM p f sl) st.data.dmem) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (envD [frR f, cntR p] [] vars ret st.data).WFRo :=
  envD_wf (mem_rd h sub_B) (fun r hr ↦ hP.wrap r (List.mem_append_left _ (sub_B r hr)))
    (List.pairwise_pair.mpr (hP.frame (cntR p) (by simp))) fun _ _ _ hr ↦ nomatch hr

theorem wrapM (hP : Place p f sl) : ∀ r ∈ [frR f, cntR p], NoWrap r.1 r.2 :=
  fun r hr ↦ hP.wrap r (List.mem_append_left _ (sub_B r (List.mem_append_left _ hr)))

/-- The state up to the first claim. -/
theorem okA {i : Nat} (h : At k p f sl e i st) (hi : i ≤ 48) {ret : BitVec 64} :
    Match (envD [frR f, cntR p] [(sl, 8)] (fun _ ↦ e) ret st.data) sA st.data := by
  obtain ⟨h1, h2⟩ := h.slot hi
  refine st_ok (sizes := [88, 8, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-128))]) (labs := [])
    (aliases := [(.bin .add .W64 (.reg .r13) (.lit 40), 2, 0)]) (known := [⟨2, 0, 8, .var 0⟩]) (ro := [2]) rfl
    ⟨rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (back_at p (by decide)).symm, trivial⟩ trivial ⟨?_, trivial⟩
    ⟨⟨sl, e, rfl, rfl, ?_⟩, trivial⟩
  · show ((reg st.data .r13).setWidth 64 + (BitVec.ofNat 64 40).setWidth 64).setWidth 64 = sl + BitVec.ofInt 64 0
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    exact h1
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h2

/-- The state after it. -/
theorem okB (h1 : reg st.data .rsp = f + 8#64) (h2 : reg st.data .rbx = p) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    Match (envD [frR f, cntR p] [] vars ret st.data) sB st.data :=
  st_ok (sizes := [88, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-128))]) (labs := []) (aliases := [])
    (known := []) (ro := []) rfl ⟨rfl, rfl, trivial⟩ ⟨h1, h2.trans (back_at p (by decide)).symm, trivial⟩ trivial
    trivial trivial

/-- The return address, as a walk loads it. -/
theorem back_pc {E : Env} (hb : E.base 0 = f) (hm : E.mem0 = st0.data.dmem) (hM : Mapped st0.data.dmem f 88)
    (h : st.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval E)) (hsp : rspOf st.data = f + 88#64) : Back f st0 st := by
  refine ⟨h.trans (congrArg Int64.ofBitVec ?_), hsp⟩
  refine ProverAsm.Runtime.X64.Reserve.load_wordAt (env := E) (r := 0) (o := 80) ?_
  rw [hb, hm]
  refine ⟨fun i hi ↦ ?_, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hM _ (by omega)

/-! ### The segments -/

/-- **A division, then the counter's next `lock xadd`**. -/
theorem from_div {i j : Nat} (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) (hij : (i = 34 ∨ i = 39) ∧ j = 48 ∨
      (i = 70 ∨ i = 76) ∧ j = 85) (hs : SameOutside st0.data.dmem st.data.dmem (In (wrM p f)))
    (h : At k p f sl e j { st with pc := Host.addrOf (k + j) }) (hpc : st.pc = Host.addrOf (k + i))
    (hdx : reg st.data .rdx = 0#64) (h32 : i = 39 ∨ i = 76 → (reg st.data .r12).toNat < 2 ^ 32) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st0) st := by
  have h12 : reg st.data .r12 ≠ 0#64 := h.div (by omega)
  have n64 : low .W64 (reg st.data .r12) ≠ 0 := by
    show (reg st.data .r12).setWidth 64 ≠ 0#64
    rwa [BitVec.setWidth_eq]
  have n32 : (reg st.data .r12).toNat < 2 ^ 32 → low .W32 (reg st.data .r12) ≠ 0 := fun hlt h0 ↦ h12 (by
    have h0 : (reg st.data .r12).setWidth 32 = 0#32 := h0
    have h0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] at h0
    exact BitVec.eq_of_toNat_eq h0)
  have after : ∀ {st1 : MachineState}, (∀ x, x ≠ .rax → x ≠ .rdx → reg st1.data x = reg st.data x) →
      st1.data.dmem = st.data.dmem → At k p f sl e j { st1 with pc := Host.addrOf (k + j) } := fun {st1} hr hd ↦
    ⟨rfl, (hr .rsp nofun nofun).trans h.rsp, (hr .rbx nofun nofun).trans h.rbx,
      fun _ ↦ by rw [show reg _ .r12 = _ from hr .r12 nofun nofun]; exact h12,
      fun hj ↦ ⟨by rw [show reg _ .r13 = _ from hr .r13 nofun nofun]; exact (h.slot hj).1,
        by show WordAt st1.data.dmem sl 8 _; rw [hd]; exact (h.slot hj).2⟩,
      fun hj ↦ (hr .r13 nofun nofun).trans (h.entry hj), by
        show MapR _ st1.data.dmem
        rw [hd]
        exact h.map⟩
  have toA : ∀ {st1 : MachineState} {i' : Nat} {lf : Leaf}, j = 48 → st1.pc = Host.addrOf (k + i') →
      (∀ x, x ≠ .rax → x ≠ .rdx → reg st1.data x = reg st.data x) → st1.data.dmem = st.data.dmem →
      run code jumpTargets [48] i' sA = some [lf] → lf.stop = .at 48 → lf.S.mem = [] →
      lf.S.reg .rsp = some (.ptr 0 8) → lf.S.reg .rbx = some (.ptr 1 (-128)) → lf.S.reg .r12 = some (.reg .r12) →
      lf.S.reg .r13 = some (.reg .r13) →
      Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st0) st1 := by
    rintro st1 i' lf rfl hpc1 hr hd hw h1 h2 h3 h4 h5 h6
    have hA := after hr hd
    refine seg (vars := fun _ ↦ e) (ret := 0) hp hw hpc1 (wf_A hP hA.map) (wrapM hP) sub_A (fun _ h ↦ h)
      ⟨by show Stop.RetOk _ _ lf.stop; rw [h1]; trivial, trivial⟩ (okA hA (Nat.le_refl _)) 2 (by
        rw [List.all_cons, List.all_nil, Bool.and_true]
        unfold wrOk
        rw [h2]
        rfl) ⟨fun st2 hh hk _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc2⟩ := hh
    rw [h1] at hpc2
    have hd2 : st2.data.dmem = st1.data.dmem := hm.dmem_eq_ro (wf_A hP hA.map) h2
    refine ⟨fun q hq ↦ (by rw [hd2, hd]; exact hs q hq), .inl ⟨48, by decide, hpc2, hm.regs _ _ h3,
      (hm.regs _ _ h4).trans (back_at p (by decide)), fun _ ↦ ?_, fun _ ↦ ⟨?_, ?_⟩, fun h ↦ absurd h (by decide),
      hA.map.kept hk⟩⟩
    · rw [show reg st2.data .r12 = _ from hm.regs _ _ h5]
      exact hA.div (by decide)
    · rw [show reg st2.data .r13 = _ from hm.regs _ _ h6]
      exact (hA.slot (Nat.le_refl _)).1
    · rw [hd2]
      exact (hA.slot (Nat.le_refl _)).2
  have toB : ∀ {st1 : MachineState} {i' : Nat} {lf : Leaf}, j = 85 → st1.pc = Host.addrOf (k + i') →
      (∀ x, x ≠ .rax → x ≠ .rdx → reg st1.data x = reg st.data x) → st1.data.dmem = st.data.dmem →
      run code jumpTargets [85] i' sB = some [lf] → lf.stop = .at 85 → wrOk 2 lf.S = true →
      lf.S.reg .rsp = some (.ptr 0 8) → lf.S.reg .rbx = some (.ptr 1 (-128)) → lf.S.reg .r12 = some (.reg .r12) →
      lf.S.reg .r13 = some (.reg .r13) →
      Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st0) st1 := by
    rintro st1 i' lf rfl hpc1 hr hd hw h1 h2 h3 h4 h5 h6
    have hA := after hr hd
    refine seg (vars := fun _ ↦ 0) (ret := 0) hp hw hpc1 (wf_B hP hA.map) (wrapM hP) sub_B (fun _ h ↦ h)
      ⟨by show Stop.RetOk _ _ lf.stop; rw [h1]; trivial, trivial⟩ (okB hA.rsp hA.rbx) 2 (by
        rw [List.all_cons, List.all_nil, Bool.and_true]
        exact h2) ⟨fun st2 hh hk hs2 ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc2⟩ := hh
    rw [h1] at hpc2
    refine ⟨fun q hq ↦ (hs2 q hq).trans (by rw [hd]; exact hs q hq), .inl ⟨85, by decide, hpc2, hm.regs _ _ h3,
      (hm.regs _ _ h4).trans (back_at p (by decide)), fun _ ↦ ?_, fun h ↦ absurd h (by decide),
      fun _ ↦ (hm.regs _ _ h6).trans (hA.entry (by decide)), hA.map.kept hk⟩⟩
    rw [show reg st2.data .r12 = _ from hm.regs _ _ h5]
    exact hA.div (by decide)
  rcases hij with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · exact Eventually.bindR (div_at hp (.inr rfl) code34 hpc hdx n64) fun _ ⟨h1, h2, h3⟩ ↦
      toA rfl h1 h2 h3 w35 rfl rfl rfl rfl rfl rfl
  · exact Eventually.bindR (div_at hp (.inl rfl) code39 hpc hdx (n32 (h32 (.inl rfl)))) fun _ ⟨h1, h2, h3⟩ ↦
      toA rfl h1 h2 h3 w40 rfl rfl rfl rfl rfl rfl
  · exact Eventually.bindR (div_at hp (.inr rfl) code70 hpc hdx n64) fun _ ⟨h1, h2, h3⟩ ↦
      toB rfl h1 h2 h3 w71 rfl (by decide +kernel) rfl rfl rfl rfl
  · exact Eventually.bindR (div_at hp (.inl rfl) code76 hpc hdx (n32 (h32 (.inr rfl)))) fun _ ⟨h1, h2, h3⟩ ↦
      toB rfl h1 h2 h3 w77 rfl (by decide +kernel) rfl rfl rfl rfl

/-- A `ret` leaf. -/
theorem ret_at {Ws Rs : List Rng} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (envD (frR f :: Ws) Rs vars ret st0.data) S st.data) (hr : S.reg .rsp = some (.ptr 0 88))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (envD (frR f :: Ws) Rs vars ret st0.data)))
    (hM : Mapped st0.data.dmem f 88) : Back f st0 st :=
  back_pc rfl rfl hM hpc (hm.regs _ _ hr)

/-- The vtable's slot is not written. -/
theorem slot_same (hP : Place p f sl) {d d' : DataMem} (hs : SameOutside d d' (In (wrM p f))) {v : Nat}
    (h : WordAt d sl 8 v) : WordAt d' sl 8 v := by
  have hsl : NoWrap sl 8 := hP.wrap (sl, 8) (by simp)
  refine h.of_agree fun i hi ↦ hs _ fun ⟨r, hr, hin⟩ ↦ ?_
  have h1 := toNat_add_ofNat sl i (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hsl)
  rcases mem2.mp hr with rfl | rfl
  · have h2 := (inRange_iff (hP.wrap (frR f) (by simp))).mp hin
    have h3 : Apart f 88 sl 8 := hP.frame (sl, 8) (by simp)
    unfold Apart at h3
    simp only at h2
    omega
  · have h2 := (inRange_iff (hP.wrap (cntR p) (by simp))).mp hin
    have h3 := hP.cnt
    unfold Apart at h3
    simp only at h2
    omega

/-- **The entry**: the six pushes, the job, `TOPOLOGY`. -/
theorem from_start (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) (h : Start k p f sl e st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  have hsub : ∀ r ∈ [frR f] ++ [jobR p, topoR], r ∈ rdM p f sl := by simp
  have hwf : (envD [frR f] [jobR p, topoR] (fun _ ↦ 0) (Host.addrOf (k + 110)).toBitVec st.data).WFRo :=
    envD_wf (mem_rd h.map hsub) (fun r hr ↦ hP.wrap r (List.mem_append_left _ (hsub r hr)))
      (List.pairwise_singleton _ _) fun w hw r hr ↦ by
        obtain rfl := List.mem_singleton.mp hw
        refine hP.frame r ?_
        rcases mem2.mp hr with rfl | rfl <;> simp
  have hm0 : Match (envD [frR f] [jobR p, topoR] (fun _ ↦ 0) (Host.addrOf (k + 110)).toBitVec st.data) sE st.data :=
    st_ok (sizes := [88, 24, 20]) (regs := [(.rsp, .ptr 0 80), (.rdi, .ptr 1 (-512))]) (labs := [(topologyLabel, 2)])
      (aliases := []) (known := [⟨2, 16, 4, .lit 0⟩]) (ro := [1, 2]) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨h.rsp, h.rdi.trans (back_at p (by decide)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨⟨_, 0#64, rfl, rfl, h.topo⟩, trivial⟩
  refine seg hp wE h.pc hwf (fun r hr ↦ hP.wrap r (List.mem_append_left _ (hsub r (List.mem_append_left _ hr)))) hsub
    (by simp) ⟨rfl, trivial, trivial⟩ hm0 1 (by decide +kernel) ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩
  · exact ⟨hs, .inr (.inr (.inr ⟨_, by simp [stopEntries], hh.2.2.1⟩))⟩
  · obtain ⟨hm, -, hpc⟩ := hh
    have h13 : reg st'.data .r13 = sl - 40#64 := by
      rw [show reg st'.data .r13 = _ from hm.regs .r13 (.load 1 8 8) rfl]
      refine (ProverAsm.Runtime.X64.Reserve.load_wordAt (v := (sl - 40#64).toNat) ?_).trans (ofN _)
      show WordAt st.data.dmem (p + 512#64 + BitVec.ofNat 64 8) 8 _
      rw [BitVec.add_assoc]
      exact h.vt
    exact ⟨hs, .inl ⟨20, by decide, hpc, hm.regs .rsp (.ptr 0 8) rfl,
      (hm.regs .rbx (.ptr 1 (-512)) rfl).trans (back_at p (by decide)), fun h ↦ absurd rfl h,
      fun _ ↦ ⟨by rw [h13, BitVec.sub_add_cancel], slot_same hP hs h.slot⟩, fun h ↦ absurd h (by decide),
      h.map.kept hk⟩⟩

/-- **The first load of the counter**: nothing left to do, or a division, or the panic of a divisor `0`. -/
theorem from20 (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) (h : At k p f sl e 20 st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  have hwf := wf_A hP h.map (vars := fun _ ↦ e) (ret := (Host.addrOf (k + 116)).toBitVec)
  have mk : ∀ {st' : MachineState} {S : SState}, Match (envD [frR f, cntR p] [(sl, 8)] (fun _ ↦ e)
      (Host.addrOf (k + 116)).toBitVec st.data) S st'.data → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (In (wrM p f)) → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rbx = some (.ptr 1 (-128)) → S.reg .r13 = some (.reg .r13) → reg st'.data .r12 ≠ 0#64 →
      At k p f sl e 48 { st' with pc := Host.addrOf (k + 48) } := fun hm hk hs h1 h2 h3 h4 ↦
    ⟨rfl, hm.regs _ _ h1, (hm.regs _ _ h2).trans (back_at p (by decide)), fun _ ↦ h4,
      fun _ ↦ ⟨by rw [show reg _ .r13 = _ from hm.regs _ _ h3]; exact (h.slot (by decide)).1,
        slot_same hP hs (h.slot (by decide)).2⟩, fun h ↦ absurd h (by decide), h.map.kept hk⟩
  refine Eventually.bindR (P := fun st' ↦ NextM k p f sl e st st' ∨ (∃ i, (i = 34 ∨ i = 39) ∧
      SameOutside st.data.dmem st'.data.dmem (In (wrM p f)) ∧
      At k p f sl e 48 { st' with pc := Host.addrOf (k + 48) } ∧ st'.pc = Host.addrOf (k + i) ∧
      reg st'.data .rdx = 0#64 ∧ (i = 39 → (reg st'.data .r12).toNat < 2 ^ 32)))
    (seg hp w20 h.pc hwf (wrapM hP) sub_A (fun _ h ↦ h) ⟨trivial, rfl, trivial, trivial, trivial⟩
      (okA h (by decide)) 2 (by decide +kernel)
      ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩)
    fun st' hn ↦ ?_
  · exact .inl ⟨hs, .inr (.inr (.inl (ret_at hh.1 rfl hh.2.2 (h.map (frR f) (by simp)))))⟩
  · exact .inl ⟨hs, .inr (.inr (.inr ⟨_, by simp [stopEntries], hh.2.2.1⟩))⟩
  · obtain ⟨hm, hc, hpc⟩ := hh
    have h12 := hm.regs .r12 _ rfl
    exact .inr ⟨39, .inr rfl, hs, mk hm hk hs rfl rfl rfl fun h0 ↦ nz hc.2.1 (h12.symm.trans h0), hpc,
      hm.regs .rdx (.lit 0) rfl, fun _ ↦ by rw [show reg st'.data .r12 = _ from h12]; exact lo32 hc.1⟩
  · obtain ⟨hm, hc, hpc⟩ := hh
    have h12 := hm.regs .r12 _ rfl
    exact .inr ⟨34, .inl rfl, hs, mk hm hk hs rfl rfl rfl fun h0 ↦ nz hc.2.1 (h12.symm.trans h0), hpc,
      hm.regs .rdx (.lit 0) rfl, fun h ↦ absurd h (by decide)⟩
  · rcases hn with hn | ⟨i, hi, hs, hA, hpc, hdx, h32⟩
    · exact .done _ hn
    · exact from_div hp hP (.inl ⟨hi, rfl⟩) hs hA hpc hdx fun hi' ↦ h32 (by omega)

/-- **The first claim's range**: the `lock xadd`, then the call through the vtable's slot. -/
theorem from48 (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) (h : At k p f sl e 48 st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  refine seg hp w48 h.pc (wf_A hP h.map (vars := fun _ ↦ e) (ret := (Host.addrOf (k + 57)).toBitVec)) (wrapM hP) sub_A
    (fun _ h ↦ h) ⟨trivial, rfl, trivial⟩ (okA h (by decide)) 2 (by decide +kernel)
    ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩
  · exact ⟨hs, .inr (.inr (.inl (ret_at hh.1 rfl hh.2.2 (h.map (frR f) (by simp)))))⟩
  · obtain ⟨hm, -, hpc, hret⟩ := hh
    exact ⟨hs, .inr (.inl ⟨hpc, (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _),
      .inl hret, (hm.regs .rbx (.ptr 1 (-128)) rfl).trans (back_at p (by decide)), by
        rw [show reg st'.data .r12 = _ from hm.regs .r12 (.reg .r12) rfl]
        exact h.div (by decide), hm.regs .r13 (.var 0) rfl, h.map.kept hk⟩)⟩

/-- A cut of the loop, from a leaf that keeps its registers. -/
theorem At.loop {i j : Nat} (h : At k p f sl e i st) (hi : 48 < i) (hj : 48 < j) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (envD [frR f, cntR p] [] vars ret st.data) S st'.data)
    (hk : Kept st.data.dmem st'.data.dmem) (h1 : S.reg .rsp = some (.ptr 0 8)) (h2 : S.reg .rbx = some (.ptr 1 (-128)))
    (h3 : S.reg .r12 = some (.reg .r12)) (h4 : S.reg .r13 = some (.reg .r13)) :
    At k p f sl e j { st' with pc := Host.addrOf (k + j) } :=
  ⟨rfl, hm.regs _ _ h1, (hm.regs _ _ h2).trans (back_at p (by decide)),
    fun _ ↦ by rw [show reg _ .r12 = _ from hm.regs _ _ h3]; exact h.div (by omega), fun h ↦ absurd h (by omega),
    fun _ ↦ (hm.regs _ _ h4).trans (h.entry hi), h.map.kept hk⟩

/-- **After a claim, the counter loaded again**: done, or a division. -/
theorem from57 (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) {i : Nat} (hi : i = 57 ∨ i = 93)
    (h : At k p f sl e i st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  have hlt : 48 < i := by omega
  have key : Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (fun st' ↦ NextM k p f sl e st st' ∨
      ∃ j, (j = 70 ∨ j = 76) ∧ SameOutside st.data.dmem st'.data.dmem (In (wrM p f)) ∧
        At k p f sl e 85 { st' with pc := Host.addrOf (k + 85) } ∧ st'.pc = Host.addrOf (k + j) ∧
        reg st'.data .rdx = 0#64 ∧ (j = 76 → (reg st'.data .r12).toNat < 2 ^ 32)) st := by
    have hb : ∀ st' : MachineState, SameOutside st.data.dmem st'.data.dmem (In (wrM p f)) → Back f st st' →
        NextM k p f sl e st st' := fun _ hs h ↦ ⟨hs, .inr (.inr (.inl h))⟩
    rcases hi with rfl | rfl
    · refine seg hp w57 h.pc (wf_B hP h.map (vars := fun _ ↦ 0) (ret := 0)) (wrapM hP) sub_B (fun _ h ↦ h)
        ⟨trivial, trivial, trivial, trivial⟩ (okB h.rsp h.rbx) 2 (by decide +kernel)
        ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩
      · exact .inl (hb _ hs (ret_at hh.1 rfl hh.2.2 (h.map (frR f) (by simp))))
      · exact .inr ⟨76, .inr rfl, hs, h.loop hlt (by decide) hh.1 hk rfl rfl rfl rfl, hh.2.2,
          hh.1.regs .rdx (.lit 0) rfl, fun _ ↦ by
            rw [show reg st'.data .r12 = _ from hh.1.regs .r12 (.reg .r12) rfl]
            exact lo32 hh.2.1.1⟩
      · exact .inr ⟨70, .inl rfl, hs, h.loop hlt (by decide) hh.1 hk rfl rfl rfl rfl, hh.2.2,
          hh.1.regs .rdx (.lit 0) rfl, fun h ↦ absurd h (by decide)⟩
    · refine seg hp w93 h.pc (wf_B hP h.map (vars := fun _ ↦ 0) (ret := 0)) (wrapM hP) sub_B (fun _ h ↦ h)
        ⟨trivial, trivial, trivial, trivial⟩ (okB h.rsp h.rbx) 2 (by decide +kernel)
        ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩
      · exact .inr ⟨76, .inr rfl, hs, h.loop hlt (by decide) hh.1 hk rfl rfl rfl rfl, hh.2.2,
          hh.1.regs .rdx (.lit 0) rfl, fun _ ↦ by
            rw [show reg st'.data .r12 = _ from hh.1.regs .r12 (.reg .r12) rfl]
            exact lo32 hh.2.1.1⟩
      · exact .inr ⟨70, .inl rfl, hs, h.loop hlt (by decide) hh.1 hk rfl rfl rfl rfl, hh.2.2,
          hh.1.regs .rdx (.lit 0) rfl, fun h ↦ absurd h (by decide)⟩
      · exact .inl (hb _ hs (ret_at hh.1 rfl hh.2.2 (h.map (frR f) (by simp))))
  refine Eventually.bindR key fun st' hn ↦ ?_
  rcases hn with hn | ⟨j, hj, hs, hA, hpc, hdx, h32⟩
  · exact .done _ hn
  · exact from_div hp hP (.inr ⟨hj, rfl⟩) hs hA hpc hdx fun hj' ↦ h32 (by omega)

/-- **The next claim's range tested**, after its `lock xadd`: done, or the call. -/
theorem from85 (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) (h : At k p f sl e 85 st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  refine seg hp w85 h.pc (wf_B hP h.map (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 93)).toBitVec)) (wrapM hP) sub_B
    (fun _ h ↦ h) ⟨trivial, rfl, trivial⟩ (okB h.rsp h.rbx) 2 (by decide +kernel)
    ⟨fun st' hh hk hs ↦ ?_, fun st' hh hk hs ↦ ?_, trivial⟩
  · exact ⟨hs, .inr (.inr (.inl (ret_at hh.1 rfl hh.2.2 (h.map (frR f) (by simp)))))⟩
  · obtain ⟨hm, -, hpc, hret⟩ := hh
    have h13 := h.entry (by decide)
    exact ⟨hs, .inr (.inl ⟨hpc.trans (congrArg Int64.ofBitVec h13), (hm.regs .rsp (.ptr 0 0) rfl).trans
      (BitVec.add_zero _), .inr hret, (hm.regs .rbx (.ptr 1 (-128)) rfl).trans (back_at p (by decide)), by
        rw [show reg st'.data .r12 = _ from hm.regs .r12 (.reg .r12) rfl]
        exact h.div (by decide), (hm.regs .r13 (.reg .r13) rfl).trans h13, h.map.kept hk⟩)⟩

/-- **`drain`'S OWN INSTRUCTIONS WITHOUT A PANIC**: from its entry and from every cut, whatever the counter holds, the
run comes to a cut, to a call of the job's entry, to its return, or to a stop entry. Every step on the way reads only
the frame, the counter, the job's words, `TOPOLOGY` and the vtable's slot, and writes only the frame and the counter.
A claim that returns comes back to a cut (`Claim.back`), and the other threads may run at every cut (`At.others`). -/
theorem drain_own (hp : NativeRustcX64.Placed code k) (hP : Place p f sl)
    (h : Start k p f sl e st ∨ ∃ i ∈ cutsM, At k p f sl e i st) :
    Eventually (step1Acc (In (rdM p f sl)) (In (wrM p f)) Host.exe) (NextM k p f sl e st) st := by
  rcases h with h | ⟨i, hi, h⟩
  · exact from_start hp hP h
  simp only [cutsM, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact from20 hp hP h
  · exact from48 hp hP h
  · exact from57 hp hP (.inl rfl) h
  · exact from85 hp hP h
  · exact from57 hp hP (.inr rfl) h

/-! ## After a panic -/

/-- The functions that the code calls, each with the directive it returns to. -/
@[expose] def callsP : List (Label × Nat) :=
  [("_RNvNvNtCs8ZKwes1zzDd_3std9panicking12catch_unwind7cleanup", 125),
    ("_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended", 174),
    ("_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_path", 180),
    ("_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_path", 197)]

/-- The landing pads, the calls' returns and the cuts, one before each access of a shared word. -/
@[expose] def cutsP : List Nat := [117, 119, 121, 125, 131, 132, 138, 142, 150, 155, 174, 180, 197]

/-- **At the cut `i` after a panic**: RSP in the frame at `f`, the pool in RBX, from the mutex on its address in R14. -/
structure AtP (k : Nat) (p f : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : reg st.data .rsp = f + 8#64
  rbx : reg st.data .rbx = p
  r14 : 125 < i → reg st.data .r14 = p + 544#64
  map : MapR (rdP p f) st.data.dmem

/-- **A call of one of `callsP`.** -/
structure CallP (k : Nat) (p f : BitVec 64) (l : Label) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! l
  ret : retOf st.data = Host.addrOf (k + i)
  rsp : rspOf st.data = f
  rbx : reg st.data .rbx = p
  r14 : 125 < i → reg st.data .r14 = p + 544#64
  map : MapR (rdP p f) st.data.dmem

/-- Where a segment after a panic ends: at a cut, at a call, returned, at the jump to `syscall` that wakes a waiter of
the mutex, the frame gone, or at a stop. -/
def NextP (k : Nat) (p f : BitVec 64) (st0 st : MachineState) : Prop :=
  SameOutside st0.data.dmem st.data.dmem (In (wrP p f)) ∧
    ((∃ i ∈ cutsP, AtP k p f i st) ∨ (∃ q ∈ callsP, CallP k p f q.1 q.2 st) ∨ Back f st0 st ∨
      (st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf st0.data.dmem (gotAddr "syscall") 8)) ∧
        rspOf st.data = f + 80#64) ∨ AtStop st)

/-- The other threads may run at a cut. -/
theorem AtP.others {i : Nat} (h : AtP k p f i st) (hs : st' = ⟨{ st.data with dmem := st'.data.dmem }, st.pc⟩)
    (hk : Kept st.data.dmem st'.data.dmem) : AtP k p f i st' := by
  have hr : ∀ r, reg st'.data r = reg st.data r := fun r ↦ by rw [hs]
  exact ⟨by rw [hs]; exact h.pc, by rw [hr]; exact h.rsp, by rw [hr]; exact h.rbx, by rw [hr]; exact h.r14,
    h.map.kept hk⟩

/-- A call's return is a cut. -/
theorem CallP.back {q : Label × Nat} (hq : q ∈ callsP) (h : CallP k p f q.1 q.2 st) (hpc : st'.pc = retOf st.data)
    (hsp : rspOf st'.data = rspOf st.data + 8#64) (hs : Saved st.data st'.data) : ∃ i ∈ cutsP, AtP k p f i st' :=
  ⟨q.2, by
      simp only [callsP, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide,
    hpc.trans h.ret, hsp.trans (by rw [h.rsp]), (hs.1 .rbx rfl).trans h.rbx,
    fun hi ↦ (hs.1 .r14 rfl).trans (h.r14 hi), h.map.kept hs.2⟩

theorem sub_P : ∀ r ∈ [frR f, panR p] ++ [gpcR, sysR], r ∈ rdP p f := by simp

theorem wrapP (hP : Place p f sl) : ∀ r ∈ [frR f, panR p] ++ [gpcR, sysR], NoWrap r.1 r.2 :=
  fun r hr ↦ hP.wrap r (List.mem_append_right _ (sub_P r hr))

theorem wf_P (hP : Place p f sl) (h : MapR (rdP p f) st.data.dmem) {ret : BitVec 64} :
    (envD [frR f, panR p] [gpcR, sysR] (fun _ ↦ 0) ret st.data).WFRo :=
  envD_wf (fun r hr ↦ h r (sub_P r hr)) (wrapP hP) (List.pairwise_pair.mpr (hP.frame (panR p) (by simp)))
    fun w hw r hr ↦ by
      rcases mem2.mp hw with rfl | rfl
      · refine hP.frame r ?_
        rcases mem2.mp hr with rfl | rfl <;> simp
      · exact hP.pan r hr

/-- **A segment after a panic**, from the state with or without R14. -/
theorem segP (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) {i : Nat} (h : AtP k p f i st)
    {r14 : List (Reg64 × Sym)}
    (hr : r14 = [] ∨ r14 = [(.r14, .ptr 1 0)] ∧ 125 < i) {lv : List Leaf} {cuts : List Nat}
    (hw : run code jumpTargets cuts i (sP r14) = some lv) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envD [frR f, panR p] [gpcR, sysR] (fun _ ↦ 0) ret st.data) k) lv)
    (hok : (lv.all fun lf ↦ wrOk 2 lf.S) = true)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (envD [frR f, panR p] [gpcR, sysR] (fun _ ↦ 0) ret st.data) k st' →
      MapR (rdP p f) st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (In (wrP p f)) → NextP k p f st st') lv) :
    Eventually (step1Acc (In (rdP p f)) (In (wrP p f)) Host.exe) (NextP k p f st) st := by
  refine seg hp hw h.pc (wf_P hP h.map) (fun r hr ↦ wrapP hP r (List.mem_append_left _ hr)) sub_P (fun _ h ↦ h) hret ?_
    2 hok (allOf_imp (fun _ hc st' hh hk hs ↦ hc st' hh (h.map.kept hk) hs) cont)
  refine st_ok (sizes := [88, 24, 8, 8]) (labs := [(globalPanicCountLabel, 2), (gotLabel "syscall", 3)]) (aliases := [])
    (known := []) (ro := [2, 3]) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ?_ ⟨rfl, rfl, trivial⟩ trivial trivial
  have hb := h.rbx.trans (back_at p (n := 544#64) (o := -544) (by decide)).symm
  rcases hr with rfl | ⟨rfl, hi⟩
  · exact ⟨h.rsp, hb, trivial⟩
  · exact ⟨h.rsp, hb, (h.r14 hi).trans (BitVec.add_zero _).symm, trivial⟩
where
  /-- A weaker claim of each leaf. -/
  allOf_imp {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) : ∀ {l : List α}, AllOf P l → AllOf Q l
    | [], _ => trivial
    | _ :: _, h => ⟨hPQ _ h.1, allOf_imp hPQ h.2⟩

section
variable {ret : BitVec 64} {S : SState}
  (hm : Match (envD [frR f, panR p] [gpcR, sysR] (fun _ ↦ 0) ret st.data) S st'.data)
  (hM : MapR (rdP p f) st'.data.dmem) (hs : SameOutside st.data.dmem st'.data.dmem (In (wrP p f)))
include hm hM hs

/-- A leaf at a cut. -/
theorem to_at {j : Nat} (hj : j ∈ cutsP) (hpc : st'.pc = Host.addrOf (k + j)) (h1 : S.reg .rsp = some (.ptr 0 8))
    (h2 : S.reg .rbx = some (.ptr 1 (-544))) (h3 : S.reg .r14 = some (.ptr 1 0)) : NextP k p f st st' :=
  ⟨hs, .inl ⟨j, hj, hpc, hm.regs _ _ h1, (hm.regs _ _ h2).trans (back_at p (by decide)),
    fun _ ↦ (hm.regs _ _ h3).trans (BitVec.add_zero _), hM⟩⟩

/-- A leaf at a call. -/
theorem to_call {q : Label × Nat} (hq : q ∈ callsP) (hpc : st'.pc = Kraken.label! q.1)
    (hret : retOf st'.data = Host.addrOf (k + q.2)) (h1 : S.reg .rsp = some (.ptr 0 0))
    (h2 : S.reg .rbx = some (.ptr 1 (-544))) (h3 : 125 < q.2 → S.reg .r14 = some (.ptr 1 0)) : NextP k p f st st' :=
  ⟨hs, .inr (.inl ⟨q, hq, hpc, hret, (hm.regs _ _ h1).trans (BitVec.add_zero _),
    (hm.regs _ _ h2).trans (back_at p (by decide)), fun h ↦ (hm.regs _ _ (h3 h)).trans (BitVec.add_zero _), hM⟩)⟩

end

/-- **`drain`'S OWN INSTRUCTIONS AFTER A PANIC**: from each landing pad and from every cut, whatever the shared words
hold, every step reads only the frame, the panic words, `GLOBAL_PANIC_COUNT` and `syscall`'s slot, and writes only the
frame and the panic words, up to the next cut, a call of `callsP`, the return, the wake or a stop. -/
theorem drain_panic (hp : NativeRustcX64.Placed code k) (hP : Place p f sl) {i : Nat} (hi : i ∈ cutsP)
    (h : AtP k p f i st) :
    Eventually (step1Acc (In (rdP p f)) (In (wrP p f)) Host.exe) (NextP k p f st) st := by
  have hfr : Mapped st.data.dmem f 88 := h.map (frR f) (by simp)
  have r14 : ∀ {j : Nat}, 125 < j → ([(Reg64.r14, Sym.ptr 1 0)] : List (Reg64 × Sym)) = [] ∨
      ([(Reg64.r14, Sym.ptr 1 0)] : List (Reg64 × Sym)) = [(.r14, .ptr 1 0)] ∧ 125 < j := fun h ↦ .inr ⟨rfl, h⟩
  simp only [cutsP, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact segP hp hP h (.inl rfl) p117 (ret := (Host.addrOf (k + 125)).toBitVec) ⟨rfl, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[0]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun h ↦ absurd h (by decide)), trivial⟩
  · exact segP hp hP h (.inl rfl) p119 (ret := (Host.addrOf (k + 125)).toBitVec) ⟨rfl, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[0]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun h ↦ absurd h (by decide)), trivial⟩
  · exact segP hp hP h (.inl rfl) p121 (ret := (Host.addrOf (k + 125)).toBitVec) ⟨rfl, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[0]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun h ↦ absurd h (by decide)), trivial⟩
  · exact segP hp hP h (.inl rfl) p125 (ret := 0) ⟨trivial, trivial, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p131 (ret := (Host.addrOf (k + 174)).toBitVec) ⟨rfl, trivial, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[1]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun _ ↦ rfl), fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p132 (ret := (Host.addrOf (k + 180)).toBitVec) ⟨rfl, trivial, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[2]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun _ ↦ rfl), fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p138 (ret := (Host.addrOf (k + 193)).toBitVec) ⟨rfl, trivial, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ ⟨hs, .inr (.inr (.inr (.inr ⟨_, by simp [stopEntries], hh.2.2.1⟩)))⟩,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p142 (ret := 0) ⟨trivial, trivial, trivial, trivial, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p150 (ret := (Host.addrOf (k + 197)).toBitVec) ⟨rfl, trivial, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[3]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl
        (fun _ ↦ rfl), fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩
  · refine segP hp hP h (r14 (by decide)) p155 (ret := 0) ⟨trivial, trivial, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ ⟨hs, .inr (.inr (.inl (ret_at hh.1 rfl hh.2.2 hfr)))⟩,
        fun st' hh hM hs ↦ ⟨hs, .inr (.inr (.inr (.inl ⟨hh.2.2.trans (congrArg Int64.ofBitVec ?_),
          hh.1.regs .rsp (.ptr 0 80) rfl⟩)))⟩, trivial⟩
    refine ProverAsm.Runtime.X64.Reserve.load_wordAt (r := 3) (o := 0) ?_
    show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ⟨h.map sysR (by simp), rfl⟩
  · exact segP hp hP h (r14 (by decide)) p174 (ret := (Host.addrOf (k + 180)).toBitVec) ⟨trivial, rfl, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_call hh.1 hM hs (q := callsP[2]) (by simp) hh.2.2.1 hh.2.2.2 rfl rfl (fun _ ↦ rfl),
        trivial⟩
  · exact segP hp hP h (r14 (by decide)) p180 (ret := (Host.addrOf (k + 193)).toBitVec) ⟨trivial, rfl, trivial⟩
      (by decide +kernel) ⟨fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ ⟨hs, .inr (.inr (.inr (.inr ⟨_, by simp [stopEntries], hh.2.2.1⟩)))⟩, trivial⟩
  · exact segP hp hP h (r14 (by decide)) p197 (ret := 0) ⟨trivial, trivial, trivial⟩ (by decide +kernel)
      ⟨fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl,
        fun st' hh hM hs ↦ to_at hh.1 hM hs (by decide) hh.2.2 rfl rfl rfl, trivial⟩

#guard_axioms drain_own
#guard_axioms drain_panic

end

end

end ProverAsm.Runtime.Drain
