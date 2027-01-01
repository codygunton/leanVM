module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores` stops on a host whose files cannot be opened

`TOPOLOGY`'s setup counts the cores with `perf_cores`. Its first calls are `malloc(128)` and `File::open_c` of
`/proc/self/cgroup`, which calls `open64`. On a host where `open64` stops for this path (`OpenStops`) and
`sched_getaffinity` stops (`StopsAt`), every run of the pinned `perf_cores` stops:

- `malloc` fails: `handle_error`, a stop entry;
- the path has no zero byte before its end: `open_c`, then `open64`, whose path has a byte at `12` that is not `0`;
- the path has one (the setup's contract does not give the path's bytes): `free`, then `sched_getaffinity`.

**This is for a witness only.** It shows that contracts can hold together with a cold start that stops. It shows no cold
start that returns, and it says nothing of a real process, whose `open64` and `sched_getaffinity` return.
-/

namespace ProverAsm.Runtime.LibcWitness.TopoStop

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Topo.HashSet ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt stackOk_mapped scratch_iff scratchRet_iff)

@[expose] public section

/-- `perf_cores`' code, and `File::open_c`'s. -/
abbrev codeP : List Directive := ProverX64V3Clmul.Pool.TopologyPerfCores.code
abbrev codeO : List Directive := ProverX64V3Clmul.Runtime.FileOpenC.code

/-- **The function at `l` stops** from every state. -/
def StopsAt [Host] (l : Label) : Prop := ∀ m, Eventually (step1 Host.exe) AtStop ⟨m, Kraken.label! l⟩

/-- **`open64` stops** for a path whose byte `12` is not `0`. The path `/dev/urandom` ends there, so a host can still
open that file, as the random keys need. -/
def OpenStops [Host] : Prop := ∀ m b, m.dmem.get? (reg m .rdi + 12#64) = some b → b ≠ 0 →
  Eventually (step1 Host.exe) AtStop ⟨m, Kraken.label! "open64"⟩

/-- The path `/proc/self/cgroup`. -/
def pathL : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.478"

/-- The message of a path with a zero byte in it. -/
def nulL : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.74"

def openCL : Label := ProverX64V3Clmul.Runtime.FileOpenC.entryLabel

/-- The bytes that `perf_cores` writes: its stack. -/
def W (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p

/-- **`perf_cores`' entry**: a call of the runtime's, the path and two GOT slots the caller's, the message aligned. -/
structure CorePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  pre : CallPre rt S σ m
  path : CallerBytes σ S m (Kraken.label! pathL).toBitVec 17
  nul : (Kraken.label! nulL).toBitVec.toNat % 4 = 0
  aff : CallerBytes σ S m (gotAddr "sched_getaffinity") 8
  affB : SlotBound m "sched_getaffinity"
  opn : CallerBytes σ S m (gotAddr "open64") 8
  opnB : SlotBound m "open64"

/-- **Between two walks**: RSP `d` above the frame's base, the frame's words `ex`, the live blocks `L`. -/
structure St [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat)
    (ex : List (Nat × BitVec 64)) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 [] (W S m0) σ0.live m0 σ L m
  fr : Fr 832 d ex [] [] m0 m

/-- The test of `malloc`'s result. -/
def nullC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The message's tag. -/
def tagS : Sym := .bin .and .W32 (.un .trunc .W32 (.label nulL)) (.lit 3)

/-- The test of the message's tag. -/
def tagC : SBool := .cmp .eq .W64 (.bin .and .W64 tagS tagS) (.lit 0)

/-- The bytes `8` to `15` of the path. -/
def pathS : Sym := .load 1 8 8

/-- The test of the path's byte `12`, and the test of the word that holds it for a zero byte. -/
def byteC : SBool := .cmp .eq .W8 (.un (.bytes 4 1) .W64 pathS) (.lit 0)
def swarC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.lit 9259542123273814144)
  (.bin .or .W64 (.bin .sub .W64 (.lit 72340172838076672) pathS) pathS)) (.lit 9259542123273814144))

/-- The `n` bytes at `o` of the frame hold `v`. -/
def wrote (S1 : SState) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite 0 (o + i) S1.mem = some (v, i))

/-- **The leaves from `malloc`'s return**: `malloc` failed; a zero byte in the path; the call of `open_c`. -/
def okLeaf (lf : Leaf) : Bool :=
  match lf.stop with
  | .at 2729 => decide (lf.S.reg .rsp = some (.ptr 0 8))
  | .at 86 => decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide ((nullC, false) ∈ lf.conds) &&
      wrote lf.S 112 8 (.lit 128) && wrote lf.S 120 8 (.reg .rax)
  | .call l 82 => decide (l = openCL) && decide (lf.S.reg .rsp = some (.ptr 0 0)) &&
      wrote lf.S 24 8 (.lit 1881195675648) && wrote lf.S 32 8 (.lit 1) && decide (lf.S.reg .rdx = some (.ptr 0 24)) &&
      wrote lf.S 336 8 pathS && decide (lf.S.reg .rsi = some (.ptr 0 328)) &&
      (decide ((byteC, false) ∈ lf.conds) || decide ((swarC, false) ∈ lf.conds))
  | _ => false

/-- **The leaves after a zero byte**: the call of `free` for the buffer; no boxed message. -/
def freeLeaf (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l 531 => decide (l = "free") && decide (lf.S.reg .rsp = some (.ptr 0 0)) &&
      decide (lf.S.reg .rdi = some (.load 0 120 8))
  | .stuck _ => decide ((tagC, false) ∈ lf.conds)
  | _ => false

end

set_option Elab.async false

sym_walk w0 := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 0
  (wst [840, 8] [1] [(.rsp, .ptr 0 832)] [(gotLabel "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk w10 := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [86, 2729] 10
  (wst [840, 17] [1] [(.rsp, .ptr 0 8)] [(pathL, 1)] [] [] [(.bin .and .W64 (.ptr 0 328) (.lit 15), 1)])
sym_walk w2729 := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 2729
  (wst [840] [] [(.rsp, .ptr 0 8)])
sym_walk w86 := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 86
  (wst [840, 8] [1] [(.rsp, .ptr 0 8)] [(gotLabel "free", 1)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 112, 8, .lit 128⟩])
sym_walk w531 := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 531
  (wst [840, 8] [1] [(.rsp, .ptr 0 8)] [(gotLabel "sched_getaffinity", 1)] [⟨1, 0, 8, .label "sched_getaffinity"⟩])
sym_walk wO := run codeO ProverX64V3Clmul.Runtime.FileOpenC.jumpTargets [] 0
  (wst [88, 16, 8] [1, 2] [(.rsp, .ptr 0 80), (.rdx, .ptr 1 0)] [(gotLabel "open64", 2)]
    [⟨1, 0, 8, .lit 1881195675648⟩, ⟨1, 8, 8, .lit 1⟩, ⟨2, 0, 8, .label "open64"⟩])

public section

/-! ## Values -/

section Values
variable [Kraken.Labels] {env : Env} {S1 : SState} {o n : Nat} {v : Sym}

omit [Kraken.Labels] in
theorem wrote_iff (h : wrote S1 o n v = true) : ∀ i < n, findWrite 0 (o + i) S1.mem = some (v, i) := fun i hi ↦
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

/-- **A constant message is not boxed**: its address is a multiple of `4`. -/
theorem tag_zero (h4 : (Kraken.label! nulL).toBitVec.toNat % 4 = 0) : tagC.eval env = true := by
  cases h : tagC.eval env with
  | true => rfl
  | false =>
    refine absurd ?_ (ne64 h)
    apply BitVec.eq_of_toNat_eq
    have h3 : ((BitVec.ofNat 64 3).toNat) % 2 ^ Width.bits .W32 = 2 ^ 2 - 1 := by decide
    simp only [tagS, Sym.eval, BinOp.apply, UnOp.apply]
    rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ext, toNat_low, h3,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    have h5 : (Kraken.Labels.label! nulL).toBitVec.toNat % 4 = 0 := h4
    show _ = 0
    omega

omit [Kraken.Labels] in
/-- **The word's test finds a zero byte `4`**: with it, bit `39` of the sum is `0`. -/
theorem swar_ne {x : BitVec 64} (h1 : x.toNat / 2 ^ 32 % 2 ^ 8 = 0)
    (h : BitVec.ofNat 64 9259542123273814144 &&& ((BitVec.ofNat 64 72340172838076672 - x) ||| x) =
      BitVec.ofNat 64 9259542123273814144) : False := by
  have h2 := congrArg (BitVec.getLsbD · 39) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at h2
  rw [show (BitVec.ofNat 64 9259542123273814144).getLsbD 39 = true by decide +kernel, Bool.true_and,
    Bool.or_eq_true] at h2
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h2
  have h3 := x.isLt
  rcases h2 with h2 | h2
  · rw [BitVec.toNat_sub, show (BitVec.ofNat 64 72340172838076672).toNat = 72340172838076672 by decide +kernel] at h2
    omega
  · omega

/-- **Byte `12` of the path is not `0`** where the code found no zero byte. -/
theorem byte12 (h : byteC.eval env = false ∨ swarC.eval env = false) : byteOf (pathS.eval env) 4 ≠ 0 := fun h0 ↦ by
  have h1 : (pathS.eval env).toNat / 2 ^ 32 % 2 ^ 8 = 0 := by
    have h2 := congrArg UInt8.toNat h0
    rwa [byteOf, UInt8.toNat_ofNat'] at h2
  rcases h with h | h
  · refine absurd h ?_
    rw [show byteC.eval env = (low .W8 (BitVec.ofNat 64 ((pathS.eval env).toNat / 2 ^ 32 % 2 ^ 8)) ==
      low .W8 (BitVec.ofNat 64 0)) from rfl, h1]
    decide
  · have h2 := of_decide_eq_true (eq64.symm.trans (HashSet.not_false h))
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h2
    exact swar_ne h1 h2

/-- The path's copy in the frame is aligned to `16`. -/
theorem al16 {S : Nat} {m0 : MachineData} (h0 : StackOk m0 S) (hS : 832 ≤ S) (h8 : (rspOf m0).toNat % 16 = 8)
    (hb : env.base 0 = fr 832 m0) : ((Sym.bin .and .W64 (.ptr 0 328) (.lit 15)).eval env).toNat < 1 := by
  have h2 := h0.1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hb, show BitVec.ofInt 64 328 = BitVec.ofNat 64 328 from rfl, BitVec.toNat_and, fr_off h0 hS (by decide),
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Values

/-! ## `File::open_c` -/

section Run
variable [Host] {rt : Runtime} {S Sc k k' d i j : Nat} {σ0 σ : RtState} {m0 m : MachineData} {L : List Blk}
  {ex : List (Nat × BitVec 64)}

omit [Host] in
/-- The bytes of a word at a range's start. -/
theorem bytes0 {dm : DataMem} {a x : BitVec 64} (h : WordAt dm a 8 x.toNat) :
    ∀ i < 8, dm.get? (a + BitVec.ofNat 64 (0 + i)) = some (byteOf x i) :=
  WordAt.bytes (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])

/-- RSP at the entry, as a walk names it. -/
theorem rsp_top {F : Nat} {i : Int} (hi : i = F) {Ws Rs : List Blk} {ret : BitVec 64} :
    m.regs.get64 .rsp = (Sym.ptr 0 i).eval (wenv F m Ws Rs m ret) := by
  subst hi
  exact (BitVec.sub_add_cancel (rspOf m) (BitVec.ofNat 64 F)).symm.trans (eval_ptr (sz := F + 8) rfl F).symm

/-- A region's base, as a walk names it. -/
theorem ptr0 {env : Env} {r sz : Nat} {b : BitVec 64} (h : env.regions[r]? = some (b, sz)) :
    b = (Sym.ptr r 0).eval env := (BitVec.add_zero b).symm.trans (eval_ptr h 0).symm

/-- **`File::open_c` for reading stops**, where `open64` does for the path at RSI. -/
theorem openC_stops (hp : NativeRustcX64.Placed codeO k) (ho : OpenStops) (h0 : StackOk m 80)
    (hx : ReadOk 80 m (reg m .rdx) 16) (h1 : WordAt m.dmem (reg m .rdx) 8 (BitVec.ofNat 64 1881195675648).toNat)
    (h2 : WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 1).toNat)
    (hs : ReadOk 80 m (reg m .rsi) 18) {b : UInt8} (h12 : m.dmem.get? (reg m .rsi + 12#64) = some b) (hb0 : b ≠ 0)
    (hg : ReadOk 80 m (gotAddr "open64") 8)
    (hb : SlotBound m "open64") : Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + 0)⟩ := by
  have hk : StackAt 80 m m := fun _ hp ↦ stackOk_mapped h0 hp
  refine wstep (F := 80) (m0 := m) (Ws := []) (Rs := [(reg m .rdx, 16), (gotAddr "open64", 8)]) (j := 95) hp wO
    ?_ rfl ?_ rfl ?_ ?_ ?_ (fun w hw ↦ ?_) trivial trivial [(0, 0, 88)] ?_ fun lf hlf st hl _ hsm ↦ ?_
  · refine wenv_wf h0 (Nat.le_refl _) hk (fun r hr ↦ ?_) .nil fun _ hw ↦ nomatch hw
    rw [List.nil_append] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hx.win (fun _ h ↦ h) (by decide)
    · exact hg.win (fun _ h ↦ h) (by decide)
  · decide +kernel
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, ptr0 (b := reg m .rdx) (sz := 16) rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact bytes0 h1
    · exact WordAt.bytes h2
    · exact bytes0 hb
  · decide +kernel
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, -, hpc, -⟩ := hl
    have hdi : reg st.data .rdi = reg m .rsi := hm.regs .rdi (.reg .rsi) rfl
    have hby : st.data.dmem.get? (reg st.data .rdi + 12#64) = some b := by
      rw [hdi, ← h12]
      refine hsm _ fun hq ↦ hs.2.2 12 (by decide) ?_
      rcases inLim (Ws := []) (b := 88) (by decide) hq with hq | ⟨_, hw, -⟩
      · rw [fr_toNat h0 (Nat.le_refl _)] at hq
        rw [scratchRet_iff h0.1 h0.2.1]
        exact ⟨hq.1, Nat.lt_of_lt_of_le hq.2 (by have := h0.1; omega)⟩
      · exact nomatch hw
    obtain ⟨dm, pc⟩ := st
    simp only at hpc
    subst hpc
    exact ho dm b hby hb0

/-! ## `perf_cores` -/

theorem CorePre.wrOk (hc : CorePre rt S σ0 m0) : WrOk σ0 [] m0 (W S m0) := by
  have h : ∀ i < 0, ¬ InBlks [] ((0#64 : BitVec 64) + BitVec.ofNat 64 i) := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  have hn : ∀ {p : BitVec 64}, ¬ InRange 0#64 0 p := fun hp ↦ absurd hp (Nat.not_lt_zero _)
  have hw := WrOk.of (rt := rt) (S := S) (n := 0) (a := 0#64)
    ⟨hc.pre, ⟨_, .refl _⟩, fun _ hp ↦ absurd hp not_inBlks_nil⟩
    ⟨⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; decide, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
      fun _ _ _ _ hp ↦ hn hp⟩ h
  exact ⟨fun p hp ↦ hw.1 p (.inl hp), fun l hl i hi hp ↦ hw.2 l hl i hi (.inl hp)⟩

omit [Host] in
/-- The stack below the return address is the function's. -/
theorem scr_ret (h0 : StackOk m0 S) {p : BitVec 64} (hp : scratch m0 S p) : scratchRet m0 S p := by
  rw [scratch_iff h0.1] at hp
  rw [scratchRet_iff h0.1 h0.2.1]
  omega

omit [Host] in
theorem no_blk (p : BitVec 64) : InBlks [] p → ¬ scratchRet m0 S p := fun h ↦ absurd h not_inBlks_nil

/-- **A walk of `perf_cores`** from `st`: at each leaf, the state between two walks again. -/
theorem St.walk (h : St rt S σ0 m0 d ex σ L m) (hc : CorePre rt S σ0 m0) (hS : 832 ≤ S)
    (hp : NativeRustcX64.Placed codeP k) {cuts : List Nat} {Rs : List Blk} {sizes ro : List Nat}
    {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write} {bd : List (Sym × Nat)} {lv : List Leaf}
    (hw : run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets cuts i (wst sizes ro regs labs kn [] bd) =
      some lv)
    {st : MachineState} (hd : st.data = m) (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hro : ro = List.range' 1 Rs.length) (hsz : RegionsOk sizes ((HashSet.fr 832 m0, 832 + 8) :: ([] ++ Rs)))
    (hR : ∀ r ∈ Rs, Win S m0 m r)
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, m.dmem.get? ((wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec)) i))
    (hb : AllOf (fun p ↦ (p.1.eval (wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) {b : Nat}
    (hlo : limOk b [] lim = true) (hab : aboveOk b 832 ex [] = true)
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (wenv 832 m0 [] Rs m (Host.addrOf (k + j)).toBitVec) k st' →
      (∀ d' : Nat, lf.S.reg .rsp = some (.ptr 0 (d' : Int)) → St rt S σ0 m0 d' ex σ L st'.data) →
        Eventually (step1 Host.exe) AtStop st') : Eventually (step1 Host.exe) AtStop st := by
  subst hd
  have h0 := hc.pre.1.1
  have hb8 : b ≤ 832 := by
    simp only [aboveOk, Bool.and_eq_true, decide_eq_true_eq] at hab
    exact hab.2
  refine wstep (F := 832) (m0 := m0) (Ws := []) (Rs := Rs) (j := j) hp hw
    (wenv_wf h0 hS (h.body.stack hc.pre.1 no_blk) hR .nil fun _ hw ↦ nomatch hw) hpc hj hro hsz hr hl hk trivial hb lim
    hlim fun lf hlf st' hh hkp hsm ↦ cont lf hlf st' hh fun d' hd' ↦ ⟨?_, ?_⟩
  · exact h.body.leaf (Ws := []) hc.wrOk h0 hS (fun _ hw ↦ nomatch hw) hkp hsm hlo hb8 (fun _ hp ↦ hp)
      fun _ hw ↦ nomatch hw
  · exact h.fr.next (Ws := []) h0 hS (fun _ hw ↦ nomatch hw) hh.1 hsm hlo hab hd' rfl

/-- A slot that is the caller's keeps its function. -/
theorem St.slot (h : St rt S σ0 m0 d ex σ L m) {l : Label} (h0 : StackOk m0 S) (hc : CallerBytes σ0 S m0 (gotAddr l) 8)
    (hb : SlotBound m0 l) : Win S m0 m (gotAddr l, 8) ∧
      ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) := by
  have hn : ∀ i < 8, ¬ InBlks [] (gotAddr l + BitVec.ofNat 64 i) := fun _ _ ↦ not_inBlks_nil
  refine ⟨caller_win h.body hc hn (by decide), bytes0 (h.body.word hb (not_zone hc hn) fun i hi hp ↦ ?_)⟩
  exact (hc.2.2 i hi).2 (scr_ret h0 hp)

/-- A run from a state at a function that stops. -/
theorem stop_at {l : Label} {st : MachineState} (h : StopsAt l) (hpc : st.pc = Kraken.label! l) :
    Eventually (step1 Host.exe) AtStop st := by
  obtain ⟨dm, pc⟩ := st
  simp only at hpc
  subst hpc
  exact h dm

/-- **From the entry to the call of `malloc`** for 128 bytes. -/
theorem to_malloc (hp : NativeRustcX64.Placed codeP k) (hc : CorePre rt S σ0 m0) (hS1 : 832 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (k + 10) ∧
      reg st.data .rdi = 128#64 ∧ St rt S σ0 m0 0 [] σ0 [] st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h0 := hc.pre.1.1
  have mm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hB0 : Body rt σ0 [] (W S m0) σ0.live m0 σ0 [] m0 := .start hc.pre.1 (.refl _)
  have hst0 : StackAt S m0 m0 := fun _ hp ↦ stackOk_mapped h0 hp
  have wm := slot_win hc.pre.1 hB0.at_ mm
  refine wstep (F := 832) (m0 := m0) (Ws := []) (Rs := [(gotAddr "malloc", 8)]) (j := 10) hp w0
    ?_ rfl ?_ rfl ?_ ?_ ?_ (fun w hw ↦ ?_) trivial trivial [(0, 0, 832)] ?_ fun lf hlf st1 hl hk1 hs1 ↦ ?_
  · exact wenv_wf h0 hS1 hst0 (fun r hr ↦ by rw [List.nil_append, List.mem_singleton] at hr; exact hr ▸ wm) .nil
      fun _ hw ↦ nomatch hw
  · decide +kernel
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hB0.at_ mm
  · decide +kernel
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  have hF1 : Fr 832 0 [] [] [] m0 st1.data := .start (Ws := []) h0 hS1 (fun _ hw ↦ nomatch hw) hc.pre.2.1 hm1 hs1
    (by decide) rfl rfl rfl
  have hB1 : Body rt σ0 [] (W S m0) σ0.live m0 σ0 [] st1.data := hB0.leaf (Ws := []) (b := 832) hc.wrOk h0 hS1
    (fun _ hw ↦ nomatch hw) hk1 hs1 (by decide) (by decide) (fun _ hp ↦ hp) fun _ hw ↦ nomatch hw
  exact .done _ ⟨hpc1, hret1, hm1.regs .rdi (.lit 128) rfl, hB1, hF1⟩

/-- **After `free`**, directive `531`: the affinity's mask, and a stop. -/
theorem aff_stops (hp : NativeRustcX64.Placed codeP k) (ha : StopsAt "sched_getaffinity") (hc : CorePre rt S σ0 m0)
    (hS1 : 832 ≤ S) {st : MachineState} (h : St rt S σ0 m0 8 [] σ L st.data) (hpc : st.pc = Host.addrOf (k + 531)) :
    Eventually (step1 Host.exe) AtStop st := by
  have sl := h.slot hc.pre.1.1 hc.aff hc.affB
  refine h.walk hc hS1 hp w531 (Rs := [(gotAddr "sched_getaffinity", 8)]) (j := 544) rfl hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.mem_singleton] at hr; exact hr ▸ sl.1)
    ⟨h.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact sl.2) trivial
    [(0, 0, 832)] (by decide +kernel) (b := 832) (by decide) (by decide) fun lf hlf st1 hl _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  exact stop_at ha hl.2.2.1

/-- **A path with a zero byte**, directive `86`: the buffer is freed, and the count goes on without the file. -/
theorem zero_stops (hp : NativeRustcX64.Placed codeP k) (hf : FreeSpec rt Sc) (ha : StopsAt "sched_getaffinity")
    (hc : CorePre rt S σ0 m0) (hS : 832 + 80 + Sc ≤ S) {st : MachineState} {p : BitVec 64} (hne : p ≠ 0)
    (h : St rt S σ0 m0 8 [(120, p)] σ [(p, 128)] st.data)
    (wc : WordAt st.data.dmem (fr 832 m0 + BitVec.ofNat 64 112) 8 (BitVec.ofNat 64 128).toNat)
    (hpc : st.pc = Host.addrOf (k + 86)) : Eventually (step1 Host.exe) AtStop st := by
  have hS1 : 832 ≤ S := by omega
  have mf : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  refine h.walk hc hS1 hp w86 (Rs := [(gotAddr "free", 8)]) (j := 531) rfl hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.mem_singleton] at hr
      exact hr ▸ slot_win hc.pre.1 h.body.at_ mf)
    ⟨h.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial [(0, 0, 8)] (by decide +kernel) (b := 8) (by decide)
    rfl fun lf hlf st1 hl hn1 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact slot_known h.body.at_ mf
    · exact WordAt.bytes wc
  have hok1 := List.all_eq_true.mp (show List.all _ freeLeaf = true by decide +kernel) lf hlf
  obtain ⟨hm1, hc1, hpc1⟩ := hl
  unfold freeLeaf at hok1
  split at hok1
  · rename_i l e4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
    obtain ⟨⟨rfl, hsp1⟩, hdi1⟩ := hok1
    rw [e4] at hpc1
    have s1 := hn1 0 hsp1
    have edi : reg st1.data .rdi = p :=
      (hm1.regs .rdi _ hdi1).trans (h.fr.load (List.mem_append_left _ (List.mem_singleton_self _)))
    have hmem : (p, 128) ∈ [(p, 128)] := List.mem_singleton_self _
    have hbl := s1.body.blk (S' := Sc) hc.pre.1 no_blk s1.fr.rsp0 (by omega) hmem
    refine Eventually.bind (Spec.apply (hf σ 128) hpc1.1 ⟨⟨s1.body.rtPre hc.pre.1 no_blk s1.fr.rsp0 (by omega),
      .inr ?_⟩, (by call_rule s1.fr.df)⟩) fun st2 ⟨hpc2, hrs2, hfp, hdf2⟩ ↦ ?_
    · rw [edi]
      exact ⟨s1.body.mem_live hmem, hbl.1, hbl.2.1, fun i hi ↦ (hbl.2.2 i hi).2⟩
    obtain ⟨σ2, e2⟩ := Eff.of_free hfp (by rw [edi]; exact hne) hdf2
    rw [edi] at e2
    have hn2 := eff_next (S' := Sc) (b := 8) (L' := []) s1.body s1.fr hc.pre.1 no_blk (by omega) (fun _ hp ↦ hp)
      (by decide) rfl rfl e2 hrs2 (.refl _) (fun _ hp ↦ hp.elim) fun _ _ _ hp ↦ hp
    have s2 : St rt S σ0 m0 8 [] σ2 _ st2.data := ⟨hn2.1, hn2.2.sub fun _ h ↦ nomatch h⟩
    have sl := s2.slot hc.pre.1.1 hc.aff hc.affB
    exact aff_stops hp ha hc hS1 s2 (hpc2.trans hpc1.2)
  · have h1 := mem_of_allOf hc1 (of_decide_eq_true hok1)
    exact absurd ((tag_zero hc.nul).symm.trans h1) (by decide)
  · exact absurd hok1 (by decide)

/-- **The call of `open_c`**, for a path whose byte `12` is not `0`. -/
theorem file_stops (hp' : NativeRustcX64.Placed codeO k') (ho : OpenStops) (hc : CorePre rt S σ0 m0)
    (hS : 832 + 80 + Sc ≤ S) {st : MachineState} {env : Env} {S1 : SState} {v : Sym} (hm3 : Match env S1 st.data)
    (he : env.regions[0]? = some (fr 832 m0, 840)) (h : St rt S σ0 m0 0 ex σ L st.data)
    (hpc : st.pc = Kraken.label! openCL)
    (w24 : wrote S1 24 8 (.lit 1881195675648) = true) (w32 : wrote S1 32 8 (.lit 1) = true)
    (hdx : S1.reg .rdx = some (.ptr 0 24)) (w336 : wrote S1 336 8 v = true) (hsi : S1.reg .rsi = some (.ptr 0 328))
    (hb : byteOf (v.eval env) 4 ≠ 0) : Eventually (step1 Host.exe) AtStop st := by
  have h0 := hc.pre.1.1
  have edx : reg st.data .rdx = fr 832 m0 + BitVec.ofNat 64 24 :=
    (hm3.regs .rdx _ hdx).trans (eval_ptr he 24)
  have esi : reg st.data .rsi = fr 832 m0 + BitVec.ofNat 64 328 :=
    (hm3.regs .rsi _ hsi).trans (eval_ptr he 328)
  have wp := word_written hm3 (r := 0) (o := 336) (b := fr 832 m0) he (by decide) (wrote_iff w336)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have wo := word_written hm3 (r := 0) (o := 24) (b := fr 832 m0) he (by decide) (wrote_iff w24)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have wx := word_written hm3 (r := 0) (o := 32) (b := fr 832 m0) he (by decide) (wrote_iff w32)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hst := h.body.stack hc.pre.1 no_blk
  have hn : ∀ i < 8, ¬ InBlks [] (gotAddr "open64" + BitVec.ofNat 64 i) := fun _ _ ↦ not_inBlks_nil
  have hg := h.body.callerBytes (S' := 80) hc.pre.1 h.fr.rsp0 (by omega) hc.opn hn
  obtain ⟨dm, pc⟩ := st
  have hp3 : pc = Host.addrOf (k' + 0) := hpc.trans (hp'.label (j := 0) rfl)
  subst hp3
  refine openC_stops hp' ho (stackOk_down h0 hst h.fr.rsp0 (by omega)) ?_ ?_ ?_ ?_ ?_ hb
    ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).2⟩ (h.body.word hc.opnB (not_zone hc.opn hn) fun i hi hp ↦
      (hc.opn.2.2 i hi).2 (scr_ret h0 hp))
  · rw [edx]
    exact frame_read h0 hst h.fr.rsp0 (by omega) (by decide) (by decide) (by decide)
  · rw [edx]
    exact wo
  · rw [edx, addr_add]
    exact wx
  · rw [esi]
    exact frame_read h0 hst h.fr.rsp0 (by omega) (by decide) (by decide) (by decide)
  · rw [esi, show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, addr_add]
    exact WordAt.bytes wp 4 (by decide)

/-- **`perf_cores` stops**, with 912 bytes of stack besides the allocator's `Sc`. -/
theorem perfCores_stops (hp : NativeRustcX64.Placed codeP k) (hp' : NativeRustcX64.Placed codeO k')
    (hm : MallocSpec rt Sc) (hf : FreeSpec rt Sc) (ho : OpenStops) (ha : StopsAt "sched_getaffinity")
    (hc : CorePre rt S σ0 m0) (hS : 832 + 80 + Sc ≤ S) :
    Eventually (step1 Host.exe) AtStop ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS1 : 832 ≤ S := by omega
  have h0 := hc.pre.1.1
  refine Eventually.bind (to_malloc hp hc hS1) fun st1 ⟨hpc1, hret1, hdi, hB1, hF1⟩ ↦ ?_
  refine Eventually.bind (Spec.apply (hm σ0) hpc1 ⟨hB1.rtPre hc.pre.1 no_blk hF1.rsp0 (by omega), by rw [hdi]; decide,
    (by call_rule hF1.df)⟩) fun st2 ⟨hpc2, hrs2, ⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  rw [hdi] at hal
  have e1 := Eff.of_allocated hal hdf2
  have hn1 := eff_next (S' := Sc) (b := 8) (L' := []) hB1 hF1 hc.pre.1 no_blk (by omega) (fun _ hp ↦ hp) (by decide)
    (by decide) rfl e1 hrs2 (.refl _) (fun _ hp ↦ hp.elim) fun _ _ _ hp ↦ hp
  rw [List.append_nil] at hn1
  have s2 : St rt S σ0 m0 8 [] σ1 _ st2.data := ⟨hn1.1, hn1.2⟩
  -- the path
  refine s2.walk hc hS1 hp w10 (Rs := [((Kraken.label! pathL).toBitVec, 17)]) (j := 82) rfl (hpc2.trans hret1)
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.mem_singleton] at hr
      exact hr ▸ caller_win s2.body hc.path (fun _ _ ↦ not_inBlks_nil) (by decide))
    ⟨s2.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ hw ↦ nomatch hw)
    ⟨al16 h0 hS1 hc.pre.2.2 (Env.base_eq (n := 840) rfl), trivial⟩
    [(0, 0, 8), (0, 24, 40), (0, 112, 136), (0, 328, 346)] (by decide +kernel) (b := 832) (by decide) (by decide)
    fun lf hlf st3 hl hn ↦ ?_
  have hok := List.all_eq_true.mp (show List.all _ okLeaf = true by decide +kernel) lf hlf
  obtain ⟨hm3, hc3, hpc3⟩ := hl
  unfold okLeaf at hok
  split at hok
  · -- `malloc` failed
    rename_i e
    rw [e] at hpc3
    have s3 := hn 8 (of_decide_eq_true hok)
    refine s3.walk hc hS1 hp w2729 (Rs := []) (j := 2733) rfl hpc3 (by decide +kernel) rfl ⟨rfl, trivial⟩
      (fun _ hr ↦ nomatch hr) ⟨s3.fr.rsp, trivial⟩ trivial (fun _ hw ↦ nomatch hw) trivial [(0, 0, 8)]
      (by decide +kernel) (b := 832) (by decide) (by decide) fun lf hlf st4 hl _ ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact .done _ ⟨_, by simp [stopEntries], hl.2.2.1⟩
  · -- a zero byte in the path
    rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hsp, hcn⟩, hcap⟩, hptr⟩ := hok
    rw [e] at hpc3
    have hne : reg st2.data .rax ≠ 0 := ne64 (mem_of_allOf hc3 hcn)
    have s3 := hn 8 hsp
    rw [ite_eq_right hne] at s3
    have wc := word_written hm3 (r := 0) (o := 112) (b := fr 832 m0) (sz := 840) rfl (by decide) (wrote_iff hcap)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have wp := word_written hm3 (r := 0) (o := 120) (b := fr 832 m0) (sz := 840) rfl (by decide) (wrote_iff hptr)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have s3 : St rt S σ0 m0 8 [(120, reg st2.data .rax)] σ1 [(reg st2.data .rax, 128)] st3.data :=
      ⟨s3.body, s3.fr.add wp⟩
    exact zero_stops hp hf ha hc hS hne s3 wc hpc3
  · -- the file
    rename_i l e
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hsp⟩, w24⟩, w32⟩, hdx⟩, w336⟩, hsi⟩, h12⟩ := hok
    rw [e] at hpc3
    exact file_stops hp' ho hc hS hm3 rfl (hn 0 hsp) hpc3.1 w24 w32 hdx w336 hsi
      (byte12 (h12.imp (mem_of_allOf hc3 ·) (mem_of_allOf hc3 ·)))
  · exact absurd hok (by decide)

end Run

end

#guard_axioms perfCores_stops

end ProverAsm.Runtime.LibcWitness.TopoStop
