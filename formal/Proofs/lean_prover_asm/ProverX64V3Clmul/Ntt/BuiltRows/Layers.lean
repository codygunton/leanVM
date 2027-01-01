module

public import ProverX64V3Clmul.Ntt.BuiltRows.Resize
public import ProverX64V3Clmul.Ntt.BuiltRows.Head
public import ProverX64V3Clmul.Ntt.Deep.IpLayers
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the source and `run_layers`

- `enter_layers`: from the source to the call of `run_layers`. `.stage` takes the sub-block's words with a wrapping
  index, so its code divides by the source's length; `.built` takes the task's words.
- `layers_run`: `run_layers` on the task's sub-block, in the worker's lines. At its return the live rows are there.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf layersWide runLayersTables_pos nttEvals_pos)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLivePre)
open ProverAsm.Model.Ntt LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **The call of `run_layers` for task `i`**: the buffer is the worker's lines, with the words `xs`. -/
def layArgs (x : BrArgs) (i : Nat) (p : BitVec 64) (xs : List K) : RunLayersArgs :=
  ⟨x.dim, p, xs, some (x.srcAt i, x.ys i), x.lanes, x.deep, x.deep, (x.part i).blk,
    some ((x.part i).lp, (x.part i).live)⟩

/-- The frame's words while the lines `line` are borrowed for the rows: their address too. -/
def laidW (x : BrArgs) (m0 : MachineData) (i : Nat) (cell p : BitVec 64) : List (Nat × BitVec 64) :=
  (x.v.n 48 104, p) :: bodyW x m0 i cell

/-- **At `run_layers`' entry**, from the source in the memory `d`. -/
structure Laid [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat) (p : BitVec 64)
    (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = Kraken.label! runLayersLabel
  ret : retOf s.data = Host.addrOf (k + x.v.n 202 182)
  rsp : rspOf s.data = lowB m0
  df : s.data.df = false
  kept : Kept d s.data.dmem
  same : SameOutside d s.data.dmem (InRange (lowB m0) 216)
  frame : Frame (laidW x m0 i (cellOf D c) p) m0 s.data.dmem
  r14 : reg s.data .r14 = (x.part i).dst
  rdi : reg s.data .rdi = x.ntt
  rsi : reg s.data .rsi = p
  rdx : reg s.data .rdx = BitVec.ofNat 64 x.words
  rcx : reg s.data .rcx = x.srcAt i
  r8 : reg s.data .r8 = BitVec.ofNat 64 x.words
  r9 : reg s.data .r9 = BitVec.ofNat 64 x.dim
  a1 : stackArg s.data 1 = x.lanes
  a2 : stackArg s.data 2 = x.deep
  a3 : stackArg s.data 3 = x.deep
  a4 : stackArg s.data 4 = (x.part i).blk
  a5 : stackArg s.data 5 = (x.part i).lp.toNat
  a6 : stackArg s.data 6 = (x.part i).live.length

/-- **At the return of `run_layers`**: the lines `line` hold the live rows. -/
structure Rowed [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + x.v.n 202 182)
  rsp : rspOf st.data = lowB m0 + 8#64
  df : st.data.df = false
  frame : Frame (laidW x m0 i (cellOf D c) line.1) m0 st.data.dmem
  scr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len
  enough : x.words ≤ 8 * len
  r14 : reg st.data .r14 = (x.part i).dst
  rows : ∀ r ∈ (x.part i).live, ∀ l < x.lanes,
    BytesAt st.data.dmem (off line.1 (8 * (r * x.lanes + l))) (x.row i r l).toBytes

/-- The regions of the walk from the source, and its environment. -/
def srcRs (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(lowB m0, 216), (x.b, 40), (x.s, 16), (x.vec, 24), (x.aSub, 8), (x.aDim, 8), (x.aDeep, 8), (x.aNum, 8),
    (cellOf D c, scratchCellBytes)]
/-- The results of the wrap's division. -/
def wrapV (x : BrArgs) (i j : Nat) : BitVec 64 :=
  if j = 0 then BitVec.ofNat 64 ((x.part i).blk * x.words / x.srcLen)
  else BitVec.ofNat 64 ((x.part i).blk * x.words % x.srcLen)
def srcE [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat) (d : MachineData) : Env :=
  wenv d (srcRs D x c m0) [1, 2, 3, 4, 5, 6, 7, 8] (wrapV x i) (Host.addrOf (k + x.v.n 202 182)).toBitVec

end

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

omit [Host] in
/-- **The call leaves the deep layers of the task's rows.** -/
theorem layersWide_row (hS : x.Shape) (p : BitVec 64) (xs : List K) {r l : Nat} (hr : r < 2 ^ x.lb) :
    layersWide x.dim (layArgs x i p xs) r l = x.row i r l := by
  have e := runLayersSub_view x.dim x.dim x.deep x.deep (x.part i).blk 0 (fun _ => 0) id (fun _ => Nat.one_pos)
    (by omega)
    (Nat.le_refl _) hS.deep (lanesOf x.lanes xs) (some (lanesOf x.lanes (x.ys i)))
    (fun q l => lanesOf x.lanes (x.ys i) (q - (x.part i).blk * 2 ^ x.lb) l) (fun q _ l => by
      simp only [view, BrArgs.lb, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id, Option.getD_some,
        Nat.add_sub_cancel_left]) r hr l
  refine Eq.trans e ?_
  simp only [view, BrArgs.row, BrArgs.lb, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id]

/-! ## The source -/

omit [Host] in
theorem laidW_at {cell p : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ laidW x m0 i cell p) :
    8 ≤ w.1 ∧ w.1 + 8 ≤ 160 := by
  rcases List.mem_cons.mp hw with rfl | hw
  · simp only
    generalize x.v = v
    cases v <;> decide
  · exact bodyW_at hw

theorem srcRs_mem {p : BitVec 64 × Nat} (hp : p ∈ srcRs D x c m0) :
    p = (lowB m0, 216) ∨ p = (cellOf D c, scratchCellBytes) ∨ p ∈ x.rs ∧ 0 < p.2 := by
  simp only [srcRs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  iterate 7 exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inl rfl)

theorem Cx.low_room (C : Cx D x k ka kf kr N0 c m0 γ d) : 208 ≤ D.S :=
  Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay

theorem Cx.low_reg (C : Cx D x k ka kf kr N0 c m0 γ d) : Mapped d (lowB m0) 216 ∧ NoWrap (lowB m0) 216 := by
  have h0 := C.pre.stack
  have hN := C.low_room
  refine ⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩
  have h1 := h0.1
  have h2 := h0.2.1
  show (lowB m0).toNat + 216 ≤ 2 ^ 64
  rw [low_toNat h0 hN]
  omega

theorem Cx.srcE_wf (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) : (srcE k D x c m0 i st.data).WFRo := by
  have h0 := C.pre.stack
  have hN := C.low_room
  refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
  · rcases srcRs_mem (D := D) (x := x) (c := c) (m0 := m0) hp with rfl | rfl | hp
    · exact C.low_reg
    · exact ⟨C.cell_map, C.cell_nw⟩
    · exact (C.region hp.1).1
  · simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rcases srcRs_mem (D := D) (x := x) (c := c) (m0 := m0) (List.mem_cons_of_mem _ hp) with rfl | rfl | hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      exact absurd hp (by simp [scratchCellBytes])
    · exact apart_of (by decide) (show 0 < scratchCellBytes by decide) fun q h1 h2 => C.cell_stk h2 (low_in h0 hN h1)
    · exact apart_of (by decide) hp'.2 fun q h1 h2 => (C.region hp'.1).2 q h2 (low_in h0 hN h1)

/-- **The words that the source loads.** -/
structure SrcLoads (D : Disp) (x : BrArgs) (c : Claim) (i : Nat) (p : BitVec 64) (env : Env) : Prop where
  s : env.load 1 0 8 = x.s
  ntt : env.load 1 8 8 = x.ntt
  aDim : env.load 1 16 8 = x.aDim
  aNum : env.load 1 24 8 = x.aNum
  aDeep : env.load 1 32 8 = x.aDeep
  vec : env.load 2 0 8 = x.vec
  aSub : env.load 2 8 8 = x.aSub
  src : env.load 3 8 8 = x.src
  srcLen : env.load 3 16 8 = BitVec.ofNat 64 x.srcLen
  sub : env.load 4 0 8 = BitVec.ofNat 64 x.words
  dim : env.load 5 0 8 = BitVec.ofNat 64 x.dim
  deep : env.load 6 0 8 = BitVec.ofNat 64 x.deep
  num : env.load 7 0 8 = BitVec.ofNat 64 x.lanes
  line : env.load 8 16 8 = p
  words : env.load 0 72 8 = BitVec.ofNat 64 x.words
  lp : env.load 0 104 8 = (x.part i).lp
  live : env.load 0 (x.v.n 88 96) 8 = BitVec.ofNat 64 (x.part i).live.length
  blk : env.load 0 (x.v.n 152 128) 8 = BitVec.ofNat 64 (x.part i).blk
  task : env.load 0 (x.v.n 128 88) 8 = BitVec.ofNat 64 i

theorem Cx.src_loads (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem)
    (Z : Sized k x m0 i (cellOf D c) line len st) : SrcLoads D x c i line.1 (srcE k D x c m0 i st.data) := by
  have W := C.at_.words
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 i (cellOf D c) →
      (srcE k D x c m0 i st.data).load 0 (48 + o) 8 = v := fun h => Frame.loadLow Z.frame rfl h
  have flv : ∀ {a b : Nat} {v : BitVec 64}, (x.v.n a b, v) ∈ bodyW x m0 i (cellOf D c) →
      (srcE k D x c m0 i st.data).load 0 (x.v.n (48 + a) (48 + b)) 8 = v := fun {a b v} h => by
    rw [show x.v.n (48 + a) (48 + b) = 48 + x.v.n a b by cases x.v <;> rfl]
    exact fl h
  exact
    { s := load_addr (C.word (a := x.b) (r := 40) (env_rs (by simp)) W.b0 (by decide))
      ntt := load_addr (C.word (a := x.b) (r := 40) (env_rs (by simp)) W.b8 (by decide))
      aDim := load_addr (C.word (a := x.b) (r := 40) (env_rs (by simp)) W.b16 (by decide))
      aNum := load_addr (C.word (a := x.b) (r := 40) (env_rs (by simp)) W.b24 (by decide))
      aDeep := load_addr (C.word (a := x.b) (r := 40) (env_rs (by simp)) W.b32 (by decide))
      vec := load_addr (C.word (a := x.s) (r := 16) (env_rs (by simp)) W.s0 (by decide))
      aSub := load_addr (C.word (a := x.s) (r := 16) (env_rs (by simp)) W.s8 (by decide))
      src := load_addr (C.word (a := x.vec) (r := 24) (env_rs (by simp)) W.vec8 (by decide))
      srcLen := ProverX64V3Clmul.Trace.eval_load (C.word (a := x.vec) (r := 24) (env_rs (by simp)) W.vec16 (by decide))
      sub := ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aSub) (r := 8) (env_rs (by simp)) W.sub (by decide))
      dim := ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aDim) (r := 8) (env_rs (by simp)) W.dim (by decide))
      deep := ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aDeep) (r := 8) (env_rs (by simp)) W.deep (by decide))
      num := ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aNum) (r := 8) (env_rs (by simp)) W.num (by decide))
      line := load_addr Z.scr.2.2.1
      words := fl (o := 24) (by simp [bodyW, capW])
      lp := fl (o := 56) (by simp [bodyW, capW])
      live := flv (a := 40) (b := 48) (by simp [bodyW, capW])
      blk := flv (a := 104) (b := 80) (by simp [bodyW, blkW])
      task := flv (a := 80) (b := 40) (by simp [bodyW]) }

theorem Cx.src_match (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem)
    (Z : Sized k x m0 i (cellOf D c) line len st) : Match (srcE k D x c m0 i st.data) sG st.data := by
  have L := C.src_loads Z
  have z := fun a : BitVec 64 => ofInt_zero a
  exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨Z.rsp.trans (low_fr m0 8).symm, Z.task.r12.trans (z _), Z.r15.trans (z _), trivial⟩ trivial trivial
    ⟨L.s.trans (z _), L.vec.trans (z _), L.aSub.trans (z _), L.aDim.trans (z _), L.aDeep.trans (z _),
      L.aNum.trans (z _), trivial⟩

/-- **A leaf at the call of `run_layers`**, whose source is `a` words from the start. -/
theorem Cx.laid (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (Z : Sized k x m0 i (cellOf D c) line len st)
    (hi : i < c.stop) {S : SState} {s : MachineState} (hm : Match (srcE k D x c m0 i st.data) S s.data) {a : Sym}
    (ha : a.eval (srcE k D x c m0 i st.data) = BitVec.ofNat 64 (x.at_ i)) (ok : slotsOk 216 0 (layWs x.v) S = true)
    (hrs : regsOk (layRs a) S = true) (hpc : s.pc = Kraken.label! runLayersLabel)
    (hret : retOf s.data = Host.addrOf (k + x.v.n 202 182)) : Laid k D x c m0 i line.1 st.data.dmem s := by
  have L := C.src_loads Z
  have hsh := C.at_.shape
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have P := C.at_.words.part i hc
  have hwf := C.srcE_wf (i := i)
  obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm hwf rfl ok
  have hsp : rspOf s.data = lowB m0 := (regs_get hm hrs (r := .rsp) (v := .ptr 0 0) (by simp [layRs])).trans
    (ofInt_zero _).symm
  have h63 := hsh.dim
  have hdp := hsh.deep
  have hw61 := Shape.words_le hsh
  have hlan : x.lanes ≤ x.words := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hblk : (x.part i).blk < 2 ^ 64 := Nat.lt_of_lt_of_le T.blkLt (Nat.pow_le_pow_right (by decide) (by omega))
  have arg : ∀ {j : Nat} {w : Sym} {v : Nat}, (8 * j, w) ∈ layWs x.v → 8 * j + 8 ≤ 216 →
      w.eval (srcE k D x c m0 i st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → stackArg s.data j = v :=
    fun {j w v} h1 h2 h3 h4 => by
      have e := (u3 _ h1 h2).2
      rw [h3, toNat_ofNat_lt h4] at e
      show wordOf s.data.dmem (rspOf s.data + BitVec.ofNat 64 (8 * j)) 8 = v
      rw [hsp]
      exact e
  -- the frame's words but the scratch's address
  have keep : ∀ o, 8 ≤ o → o < 168 → ¬ (x.v.n 48 104 ≤ o ∧ o < x.v.n 48 104 + 8) →
      s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h8 ho hne => by
    have e := u4 (48 + o) (by omega) (by omega) fun w hw => by
      generalize x.v = v at hw hne
      cases v <;> simp only [layWs, Arm.n, List.mem_cons, List.not_mem_nil, or_false] at hw hne <;>
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rwa [low_fr] at e
  have hlow := toNat_ofNat_lt (n := x.srcLen) (by have := hsh.srcLen; omega)
  refine ⟨hpc, hret, hsp, hm.df.trans Z.df, u1, u2, ⟨fun w hw => ?_, fun j hj => ?_⟩,
    (regs_get hm hrs (r := .r14) (v := .reg .r14) (by simp [layRs])).trans Z.task.r14,
    (regs_get hm hrs (r := .rdi) (v := .load 1 8 8) (by simp [layRs])).trans L.ntt,
    (regs_get hm hrs (r := .rsi) (v := .load 8 16 8) (by simp [layRs])).trans L.line,
    (regs_get hm hrs (r := .rdx) (v := .load 0 72 8) (by simp [layRs])).trans L.words,
    (regs_get hm hrs (r := .rcx) (v := .bin .add .W64 (.load 3 8 8) (.bin .shl .W64 a (.lit 3)))
      (by simp [layRs])).trans ?_,
    (regs_get hm hrs (r := .r8) (v := .load 4 0 8) (by simp [layRs])).trans L.sub,
    (regs_get hm hrs (r := .r9) (v := .load 5 0 8) (by simp [layRs])).trans L.dim,
    arg (j := 1) (w := .load 7 0 8) (by simp [layWs]) (by decide) L.num (by omega),
    arg (j := 2) (w := .load 6 0 8) (by simp [layWs]) (by decide) L.deep (by omega),
    arg (j := 3) (w := .load 6 0 8) (by simp [layWs]) (by decide) L.deep (by omega),
    arg (j := 4) (w := .load 0 (x.v.n 152 128) 8) (by simp [layWs]) (by decide) L.blk hblk,
    arg (j := 5) (w := .load 0 104 8) (by simp [layWs]) (by decide)
      (L.lp.trans (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm) (x.part i).lp.isLt,
    arg (j := 6) (w := .load 0 (x.v.n 88 96) 8) (by simp [layWs]) (by decide) L.live P.liveLen.1⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · have h := u3 (x.v.n 96 152, .load 8 16 8) (by simp [layWs]) (by generalize x.v = v; cases v <;> decide)
      rw [show (Sym.load 8 16 8).eval (srcE k D x c m0 i st.data) = line.1 from L.line] at h
      simp only at h
      rwa [show x.v.n 96 152 = 48 + x.v.n 48 104 by cases x.v <;> rfl, low_fr] at h
    · refine (Z.frame.words w hw).of_agree fun j hj => ?_
      have hat := bodyW_at hw
      have hne : w.1 + 8 ≤ x.v.n 48 104 ∨ x.v.n 48 104 + 8 ≤ w.1 := by
        simp only [bodyW, blkW, capW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
        clear hat keep arg u4 u3 L ok
        generalize x.v = v at hw
        cases v <;> simp only [Arm.n] at hw ⊢ <;>
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> simp
      rw [fr_add]
      exact keep _ (by omega) (by omega) (by omega)
  · have h := keep (160 + j) (by omega) (by omega) (by
      have : x.v.n 48 104 ≤ 104 := by cases x.v <;> decide
      omega)
    rw [← fr_add, fr_top] at h
    exact h.trans (Z.frame.ret j hj)
  · show BinOp.apply .add .W64 ((srcE k D x c m0 i st.data).load 3 8 8)
      ((Sym.bin .shl .W64 a (.lit 3)).eval (srcE k D x c m0 i st.data)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, L.src, ProverX64V3Clmul.Ntt.Transpose.shl3_eval ha]
    rfl

/-! ## The tests on the source -/

/-- The tests on a source's start `n` where a sub-block fits. -/
theorem fits_eval {env : Env} {a : Sym} {n : Nat} (hl : env.load 3 16 8 = BitVec.ofNat 64 x.srcLen)
    (hs : env.load 4 0 8 = BitVec.ofNat 64 x.words) (ha : a.eval env = BitVec.ofNat 64 n) (hn : n + x.words ≤ x.srcLen)
    (h61 : x.srcLen ≤ 2 ^ 61) : (cFitI a).eval env = true ∧ (cPastI a).eval env = false := by
  have hr : (restI a).eval env = BitVec.ofNat 64 (x.srcLen - n) := by
    show BinOp.apply .sub .W64 (env.load 3 16 8) (a.eval env) = _
    rw [hl, ha, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega)]
  have e1 := toNat_ofNat_lt (n := x.words) (by omega)
  have e2 := toNat_ofNat_lt (n := x.srcLen - n) (by omega)
  have h : (low .W64 (env.load 4 0 8)).ult (low .W64 ((restI a).eval env)) = decide (x.words < x.srcLen - n) := by
    rw [low_W64, low_W64, hs, hr]
    show decide ((BitVec.ofNat 64 x.words).toNat < (BitVec.ofNat 64 (x.srcLen - n)).toNat) = _
    rw [e1, e2]
  have h' : (low .W64 (env.load 4 0 8) == low .W64 ((restI a).eval env)) = decide (x.words = x.srcLen - n) := by
    rw [low_W64, low_W64, hs, hr, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [e1, e2] at this
  constructor
  · show ((low .W64 (env.load 4 0 8)).ult (low .W64 ((restI a).eval env)) ||
      (low .W64 (env.load 4 0 8) == low .W64 ((restI a).eval env))) = true
    rw [h, h', Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    omega
  · show ((!(low .W64 (env.load 4 0 8)).ult (low .W64 ((restI a).eval env))) &&
      !(low .W64 (env.load 4 0 8) == low .W64 ((restI a).eval env))) = false
    rw [h, h', ← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_false_iff_not]
    omega

/-- The scratch is not shorter than the sub-block. -/
theorem short_eval (hS : x.Shape) (Z : Sized k x m0 i (cellOf D c) line len st) :
    (cShortI x.v).eval (srcE k D x c m0 i st.data) = false := by
  have h1 := Z.scr.2.2.2.1.2
  have h2 : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
  have h3 := Shape.words_pos hS
  have h4 := Shape.words_le hS
  have h5 := Z.enough
  show ((!(low .W64 (reg st.data x.v.wr)).ult (low .W64 (reg st.data .rbp))) &&
    !(low .W64 (reg st.data x.v.wr) == low .W64 (reg st.data .rbp))) = false
  rw [low_W64, low_W64, Z.wr, Z.rbp, ← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  rintro ⟨h6, h7⟩
  have h6 : decide ((BitVec.ofNat 64 x.words).toNat < (BitVec.ofNat 64 (8 * len)).toNat) = false := h6
  have h6 := of_decide_eq_false h6
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at h6
  rw [show x.words = 8 * len by omega, beq_self_eq_true] at h7
  cases h7

/-- The accesses of the walks from the source. -/
theorem Cx.src_rd (C : Cx D x k ka kf kr N0 c m0 γ d) :
    ∀ p ∈ srcRs D x c m0, ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
  rcases srcRs_mem hp with rfl | rfl | hp
  · exact rd_wr (jWr_stk (low_in C.pre.stack C.low_room hq))
  · exact rd_wr (jWr_cell hq)
  · exact rd_region hp.1 hq

theorem Cx.src_wr (C : Cx D x k ka kf kr N0 c m0 γ d) : ∀ (r : Nat) (p : BitVec 64 × Nat),
    (srcRs D x c m0)[r]? = some p → r ∉ [1, 2, 3, 4, 5, 6, 7, 8] → ∀ q, InRange p.1 p.2 q → Wr0 D c m0 γ q :=
  fun r p hp hr q hq => by
  have h9 := (List.getElem?_eq_some_iff.mp hp).1
  simp only [srcRs, List.length_cons, List.length_nil] at h9
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain rfl : r = 0 := by omega
  cases hp
  exact jWr_stk (low_in C.pre.stack C.low_room hq)

omit [Host] in
/-- The start of `.stage`'s source does not wrap in 64 bits. -/
theorem blk_words (hS : x.Shape) (hc : i < x.cnt) : (x.part i).blk * x.words < 2 ^ 61 := by
  have hb := (hS.task i hc).blkLt
  have hw := Shape.words_pos hS
  refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb hw) ?_
  have e : 2 ^ x.deep * x.words = x.lanes * 2 ^ x.dim := by
    unfold BrArgs.words BrArgs.lb
    rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_cancel' hS.deep]
  rw [e]
  exact hS.fits

/-- **From the source to `run_layers`' entry.** -/
theorem enter_layers (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (Z : Sized k x m0 i (cellOf D c) line len st)
    (hi : i < c.stop) : Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe)
      (Laid k D x c m0 i line.1 st.data.dmem) st := by
  have hsh := C.at_.shape
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have L := C.src_loads Z
  have hwf := C.srcE_wf (i := i)
  have hm := C.src_match Z
  have h61 := hsh.srcLen
  have hwp := Shape.words_pos hsh
  have hsrc := T.src
  have hshort := short_eval hsh Z
  have hcode := C.at_.code
  have hpc := Z.pc
  have hRd := C.src_rd
  have hWr := C.src_wr
  have hlaid := fun {S : SState} {s : MachineState} (hm : Match (srcE k D x c m0 i st.data) S s.data) {a : Sym} =>
    C.laid Z hi hm (a := a)
  have hlen : (BitVec.ofNat 64 x.srcLen).toNat = x.srcLen := toNat_ofNat_lt (by omega)
  have hwrap := blk_words hsh hc
  have hva : ∀ v, x.v = v → (atI v).eval (srcE k D x c m0 i st.data) =
      BitVec.ofNat 64 (v.n ((x.part i).blk * x.words) (i * x.words)) := by
    rintro v rfl
    have L' := L
    show BinOp.apply .mul .W64 ((srcE k D x c m0 i st.data).load 4 0 8)
      ((srcE k D x c m0 i st.data).load 0 (x.v.n 152 88) 8) = _
    have h1 := L.blk
    have h2 := L.task
    generalize x.v = v at h1 h2 ⊢
    cases v
    · rw [L.sub, show (srcE k D x c m0 i st.data).load 0 (Arm.stage.n 152 88) 8 = _ from h1,
        ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
      rfl
    · rw [L.sub, show (srcE k D x c m0 i st.data).load 0 (Arm.built.n 152 88) 8 = _ from h2,
        ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
      rfl
  have hat : ∀ v, x.v = v → x.at_ i = v.n ((x.part i).blk * x.words % x.srcLen) (i * x.words) := by
    rintro v rfl
    rfl
  generalize hv : x.v = v at hshort hcode hpc hlaid
  have hva := hva v hv
  have hat := hat v hv
  cases v
  · -- a part of the stage's words, with a wrapping index
    change x.at_ i = (x.part i).blk * x.words % x.srcLen at hat
    change (atI .stage).eval _ = BitVec.ofNat 64 ((x.part i).blk * x.words) at hva
    obtain ⟨S0, S1, S2, hw, ⟨a1, a2, a3⟩, ⟨N0', N1, hn, n1, n2⟩, O0, O1, ho, o1, o2⟩ := wG_stage
    have h0 : 0 < x.srcLen := by omega
    have hA : (BitVec.ofNat 64 ((x.part i).blk * x.words)).toNat = (x.part i).blk * x.words := toNat_ofNat_lt (by omega)
    have hmod : (x.part i).blk * x.words % x.srcLen < x.srcLen := Nat.mod_lt _ h0
    refine go hcode hw hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hshort.symm.trans h1) (by decide)
    · -- the source is not empty
      rintro s ⟨-, ⟨h1, -⟩, -⟩
      exfalso
      have h1 : (low .W64 (BinOp.apply .and .W64 ((srcE k D x c m0 i st.data).load 3 16 8)
        ((srcE k D x c m0 i st.data).load 3 16 8)) == low .W64 (BitVec.ofNat 64 0)) = true := h1
      rw [L.srcLen] at h1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
      have := congrArg BitVec.toNat h1
      rw [hlen, BitVec.toNat_ofNat] at this
      omega
    · -- the 32-bit division
      rintro ⟨m1, pc1⟩ ⟨hm1, ⟨hs, -⟩, hpc1⟩
      change pc1 = _ at hpc1
      subst hpc1
      have hs : (low .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((atI .stage).eval (srcE k D x c m0 i st.data))
        ((srcE k D x c m0 i st.data).load 3 16 8)) (BitVec.ofNat 64 32)) == low .W64 (BitVec.ofNat 64 0)) = true := hs
      have h32 : (x.part i).blk * x.words < 2 ^ 32 ∧ x.srcLen < 2 ^ 32 := by
        rw [hva, L.srcLen] at hs
        have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
        simp only [BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
        have := congrArg BitVec.toNat hs
        change ((BitVec.ofNat 64 ((x.part i).blk * x.words) ||| BitVec.ofNat 64 x.srcLen) >>> 32).toNat =
          (0#64).toNat at this
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, hA, hlen, Nat.shiftRight_eq_div_pow] at this
        have h1 : (x.part i).blk * x.words ≤ (x.part i).blk * x.words ||| x.srcLen := Nat.left_le_or
        have h2 : x.srcLen ≤ (x.part i).blk * x.words ||| x.srcLen := by rw [Nat.or_comm]; exact Nat.left_le_or
        simp at this
        omega
      have hbp : m1.regs.get64 .rbp = BitVec.ofNat 64 x.srcLen := (hm1.regs _ _ a2).trans L.srcLen
      have hax : m1.regs.get64 .rax = BitVec.ofNat 64 ((x.part i).blk * x.words) := (hm1.regs _ _ a1).trans hva
      have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
        rw [toNat_low, BitVec.toNat_ofNat]
        simp only [Width.bits]
        omega
      refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
        (NativeRustcX64.Sym.Cfg.placed_infix hcode code_178) hm1
        (by rw [hm1.regs _ _ a3]; rfl) (by
          rw [hbp]
          intro h
          have := congrArg BitVec.toNat h
          rw [hlow _ h32.2] at this
          exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp h0))
        (by
          show BitVec.ofNat 64 ((x.part i).blk * x.words / x.srcLen) = _
          rw [udivW, hax, hbp, hlow _ h32.1, hlow _ h32.2])
        (by
          show BitVec.ofNat 64 ((x.part i).blk * x.words % x.srcLen) = _
          rw [umodW, hax, hbp, hlow _ h32.1, hlow _ h32.2])) fun st2 ⟨hpc2, hm2⟩ => ?_
      have hv1 : (Sym.un .trunc .W32 (.var 1)).eval (srcE k D x c m0 i st.data) = BitVec.ofNat 64 (x.at_ i) := by
        show UnOp.apply .trunc .W32 (BitVec.ofNat 64 ((x.part i).blk * x.words % x.srcLen)) = _
        rw [hat]
        simp only [UnOp.apply]
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ext, hlow _ (by omega), toNat_ofNat_lt (by omega)]
      refine go hcode ho hwf ⟨trivial, ?_, trivial⟩ hRd hWr hpc2 hm2 ⟨?_, ?_, trivial⟩
      · show (Host.addrOf (k + x.v.n 202 182)).toBitVec = _
        rw [hv]
        rfl
      · rintro s ⟨-, ⟨h1, -⟩, -⟩
        exact absurd ((fits_eval (a := .un .trunc .W32 (.var 1)) L.srcLen L.sub hv1 hsrc h61).2.symm.trans h1)
          (by decide)
      · rintro s ⟨hm', -, hpc'⟩
        exact .done _ (hlaid hm' hv1 o1 o2 hpc'.1 hpc'.2)
    · -- the 64-bit division
      rintro ⟨m1, pc1⟩ ⟨hm1, -, hpc1⟩
      change pc1 = _ at hpc1
      subst hpc1
      have hbp : m1.regs.get64 .rbp = BitVec.ofNat 64 x.srcLen := (hm1.regs _ _ a2).trans L.srcLen
      have hax : m1.regs.get64 .rax = BitVec.ofNat 64 ((x.part i).blk * x.words) := (hm1.regs _ _ a1).trans hva
      refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
        (NativeRustcX64.Sym.Cfg.placed_infix hcode code_169) hm1
        (by rw [hm1.regs _ _ a3]; rfl) (by
          rw [hbp, low_W64]
          intro h
          have := congrArg BitVec.toNat h
          rw [hlen] at this
          exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp h0))
        (by
          show BitVec.ofNat 64 ((x.part i).blk * x.words / x.srcLen) = _
          rw [udivW, hax, hbp, low_W64, low_W64, hA, hlen])
        (by
          show BitVec.ofNat 64 ((x.part i).blk * x.words % x.srcLen) = _
          rw [umodW, hax, hbp, low_W64, low_W64, hA, hlen])) fun st2 ⟨hpc2, hm2⟩ => ?_
      have hv1 : (Sym.var 1).eval (srcE k D x c m0 i st.data) = BitVec.ofNat 64 (x.at_ i) := by
        rw [hat]
        rfl
      refine go hcode hn hwf ⟨?_, trivial, trivial⟩ hRd hWr hpc2 hm2 ⟨?_, ?_, trivial⟩
      · show (Host.addrOf (k + x.v.n 202 182)).toBitVec = _
        rw [hv]
        rfl
      · rintro s ⟨hm', -, hpc'⟩
        exact .done _ (hlaid hm' hv1 n1 n2 hpc'.1 hpc'.2)
      · rintro s ⟨-, ⟨h1, -⟩, -⟩
        exact absurd ((fits_eval (a := .var 1) L.srcLen L.sub hv1 hsrc h61).1.symm.trans h1) (by decide)
  · -- a part of the rows built
    change x.at_ i = i * x.words at hat
    change (atI .built).eval _ = BitVec.ofNat 64 (i * x.words) at hva
    rw [← hat] at hva
    obtain ⟨S0, S1, S2, S3, hw, o1, o2⟩ := wG_built
    refine go hcode hw hwf ⟨trivial, trivial, trivial, ?_, trivial⟩ hRd hWr hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
    · show (Host.addrOf (k + x.v.n 202 182)).toBitVec = _
      rw [hv]
      rfl
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hshort.symm.trans h1) (by decide)
    · -- the source starts in its words
      rintro s ⟨-, ⟨h1, -⟩, -⟩
      exfalso
      have h1 : (low .W64 ((srcE k D x c m0 i st.data).load 3 16 8)).ult
        (low .W64 ((atI .built).eval (srcE k D x c m0 i st.data))) = true := h1
      rw [low_W64, low_W64, hva, L.srcLen] at h1
      have h1 := of_decide_eq_true (show decide (_ < _) = true from h1)
      rw [hlen, toNat_ofNat_lt (by omega)] at h1
      omega
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd ((fits_eval (a := atI .built) L.srcLen L.sub hva hsrc h61).2.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (hlaid hm' hva o1 o2 hpc'.1 hpc'.2)

/-! ## `run_layers` -/

/-- **A byte that the claims share.** -/
theorem Cx.shared (C : Cx D x k ka kf kr N0 c m0 γ d) (hq : x.R q) : (d.get? q).isSome ∧
    ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧ d.get? q = D.mem.get? q := by
  obtain ⟨h1, h2, h3, -⟩ := C.at_.use hq
  exact ⟨(C.solid _ h2 h3).1, fun h => h1 (C.loc h), fun h => h3 (C.hands _ h), C.words q hq⟩

/-- **`run_layers` on a task**: from the source to its return. -/
theorem layers_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (Z : Sized k x m0 i (cellOf D c) line len st) (hi : i < c.stop) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => D.stop s ∨
      (Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        Rowed k D x c m0 i line len s)) st := by
  have h0 := C.pre.stack
  have hlay := C.at_.roomLay
  have hN : 208 ≤ D.S := C.low_room
  have hsh := C.at_.shape
  have hdim := hsh.dim
  have hds := hsh.deep
  have hfit := Shape.words_le hsh
  have hcp := Shape.words_pos hsh
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have P := C.at_.words.part i hc
  have hsrcR : (x.srcAt i, 8 * x.words) ∈ x.rs := part_rs hc (.inr (by simp [BrArgs.taskRs]))
  have hlpR : ((x.part i).lp, 8 * (x.part i).live.length) ∈ x.rs := part_rs hc (.inr (by simp [BrArgs.taskRs]))
  refine (toRun (enter_layers C Z hi)).bindR fun s1
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ => ?_
  have hsame1 : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := a6.mono fun q hq => low_in h0 hN hq
  have C1 := C.move a5 (hsame1.mono fun q hq => jWr_stk hq)
  have hscr1 : ScratchF s1.data.dmem (cellOf D c) line (2 ^ 64 - 1) len :=
    scratchF_congr Z.scr (fun q hq => hsame1 q (C.cell_stk hq)) fun a ha => a5 _ (Z.scr.2.2.2.2.2.2.2.1 a ha)
  have hllen : len ≤ line.2 := Z.scr.2.2.2.1.2
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
  have hlmap : Mapped s1.data.dmem line.1 (64 * line.2) := hscr1.2.2.2.2.2.2.2.1
  have hen := Z.enough
  -- the task's words are in the worker's lines
  have hl : ∀ q, InRange line.1 (8 * x.words) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have : (q - line.1).toNat < 8 * x.words := hq
    show (q - line.1).toNat < 64 * line.2
    omega)
  obtain ⟨xs, hxl, hxs⟩ := words_at (d := s1.data.dmem) (a := line.1) (n := x.words) (fun j hj => hlmap j (by omega))
    (by unfold NoWrap; omega)
  have hyl : (x.ys i).length = x.words := T.ys
  have hys : KsAt s1.data.dmem (x.srcAt i) (x.ys i) :=
    ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree P.src fun j hj => C1.region_eq hsrcR j (by rwa [hyl] at hj)
  -- the callee's stack
  have hroom : D.rt.budget + N0 + 208 ≤ D.S := hlay
  have hcs : ∀ q, scratchRet s1.data (D.rt.budget + N0) q → scratchRet m0 D.S q := fun q hq =>
    callee_stk h0.1 h0.2.1 a3 hroom hq
  have hst : StackOk s1.data (D.rt.budget + N0) := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e := low_toNat h0 hN
    refine ⟨by rw [a3, e]; omega, by rw [a3, e]; omega, fun j hj => C1.stk_map (hcs _ ?_)⟩
    exact ProverAsm.Runtime.inRange_ofLt hj
  -- a region that the claims share
  have shared : ∀ {b : BitVec 64} {n : Nat}, 0 < n → NoWrap b n → (∀ q, InRange b n q → x.R q) →
      OffStack s1.data (D.rt.budget + N0) b n ∧ Apart b n line.1 (8 * xs.length) := fun {b n} hn hw hR =>
    ⟨⟨hw, apart_of hn (by omega) fun q h1 h2 => (C1.shared (hR q h1)).2.1 (hcs q h2)⟩,
      apart_of hn (by omega) fun q h1 h2 => (C1.shared (hR q h1)).2.2.1 (hl q (by rwa [hxl] at h2))⟩
  have reg_rs : ∀ {r : BitVec 64 × Nat}, r ∈ x.rs → ∀ q, InRange r.1 r.2 q → x.R q := fun hr q hq => .inl ⟨_, hr, hq⟩
  have ntt_rs : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.dim, r ∈ x.rs := fun r hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have tab_rs : ∀ t ∈ runLayersTables, (addrOf t.1, t.2.length) ∈ x.rs := fun t ht =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C1.ghost.1.2.2.1 _ hgm
  have hgr : ∀ q, InRange (gotAddr "memcpy") 8 q → x.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hargm : ∀ q, InRange (off (rspOf s1.data) 8) 48 q → scratchRet m0 D.S q := fun q hq => by
    have hj : (q - off (rspOf s1.data) 8).toNat < 48 := hq
    have e := BarFix.at_off (off (rspOf s1.data) 8) q
    generalize (q - off (rspOf s1.data) 8).toNat = j at hj e
    rw [← e, a3, off, ProverAsm.Runtime.add_ofNat_add]
    exact low_stk h0 hN (by omega)
  -- where the table is not empty
  have hb0 : 0 < 8 * (layArgs x i line.1 xs).buf.length := by
    show 0 < 8 * xs.length
    omega
  have hbq : ∀ q, InRange (layArgs x i line.1 xs).bufPtr (8 * (layArgs x i line.1 xs).buf.length) q →
      InWords (γ.tok c.worker) q := fun q hq => hl q (by
    have hq : InRange line.1 (8 * xs.length) q := hq
    rwa [hxl] at hq)
  have hnwl : NoWrap line.1 (8 * x.words) := by
    unfold NoWrap
    omega
  have hcall : ∀ (hpos : 0 < x.dim), RunLayersLivePre (D.rt.budget + N0) x.dim x.ev x.tb
      (layArgs x i line.1 xs) s1.data := fun hpos => by
    refine ⟨a4, ?_, hst, fun t ht => ?_, fun t ht => ?_, ⟨g1, g2⟩, fun q hq => ⟨fun h => (C1.shared (hgr q hq)).2.1
        (hcs q h), fun h => (C1.shared (hgr q hq)).2.2.1 (hbq q h)⟩, ?_, fun r hr => ?_, b2, ?_, hxs,
      ⟨?_, apart_of hb0 (by omega) fun q h1 h2 => C1.tok_stk (hbq q h1) (hcs q h2)⟩, ?_,
      hsh.pos, ⟨b4, T.srcNe, ?_, hyl.trans hxl.symm, hys, ?_, ?_⟩, ?_, ⟨b7, b8, b9, b10⟩,
      ⟨b11, T.lpNe, b12, fun j hj => ?_, T.sorted, T.row, ?_, ?_⟩,
      fun j hj => C1.stk_map (hargm _ (ProverAsm.Runtime.inRange_ofLt hj)), ⟨?_, apart_of (by decide) hb0
        fun q h1 h2 => C1.tok_stk (hbq q h2) (hargm q h1)⟩,
      ⟨Nat.le_refl _, hds, Nat.le_refl _, hdim, T.blkLt⟩⟩
    · have e := low_toNat h0 hN
      have h16 := C.pre.align
      have h1 := h0.1
      rw [a3, e]
      omega
    · have hr := tab_rs t ht
      have h1 := (C1.region hr).1
      have g := shared (runLayersTables_pos t ht) h1.2 (reg_rs hr)
      exact ⟨⟨fun j hj => (C1.shared (reg_rs hr _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.2.trans
        (C.at_.words.tabs t ht j hj), C.at_.aligned t ht⟩, h1.1, h1.2,
        g.1.2⟩
    · have hr := tab_rs t ht
      exact apart_of hb0 (runLayersTables_pos t ht) fun q h1 h2 => (C1.shared (reg_rs hr q h2)).2.2.1 (hbq q h1)
    · rw [b1]
      exact nttAt_agree C.at_.words.table fun r hr j hj =>
        (C1.shared (reg_rs (ntt_rs r hr) _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.2
    · rw [b1] at hr
      have hp : 0 < r.2 := by
        simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact (by decide : 0 < nttBytes)
        · exact Nat.mul_pos (by decide) (nttEvals_pos hpos)
        · exact Nat.mul_pos (by decide) hpos
      exact shared hp (C.at_.nw r (ntt_rs r hr)) (reg_rs (ntt_rs r hr))
    · show (reg s1.data .rdx).toNat = xs.length
      rw [b3, toNat_ofNat_lt (by omega), hxl]
    · show line.1.toNat + 8 * xs.length ≤ 2 ^ 64
      rw [hxl]
      omega
    · show xs.length = 2 ^ (x.dim - x.deep) * x.lanes
      rw [hxl, Nat.mul_comm]
      rfl
    · show (reg s1.data .r8).toNat = (x.ys i).length
      rw [b5, toNat_ofNat_lt (by omega), hyl]
    · rw [hyl]
      exact (shared (by omega) (C.at_.nw _ hsrcR) (reg_rs hsrcR)).1
    · rw [hyl]
      exact (shared (by omega) (C.at_.nw _ hsrcR) (reg_rs hsrcR)).2
    · show (reg s1.data .r9).toNat = x.dim
      rw [b6, toNat_ofNat_lt (by omega)]
    · refine C1.usize (P.live j hj) hlpR (show 8 * j + 8 ≤ 8 * (x.part i).live.length by omega)
    · exact (shared (by have := T.some; omega) (C.at_.nw _ hlpR) (reg_rs hlpR)).1
    · exact (shared (by have := T.some; omega) (C.at_.nw _ hlpR) (reg_rs hlpR)).2
    · have e := low_toNat h0 hN
      have h1 := h0.1
      have h2 := h0.2.1
      show (rspOf s1.data).toNat + 56 ≤ 2 ^ 64
      rw [a3, e]
      omega
  -- the call's entry has `RunLayersPre`'s clauses on the GOT slot: the task's source holds no byte of a GOT slot
  have _hG : ProverX64V3Clmul.Ntt.GatheredRun.LayersGot (D.rt.budget + N0) (layArgs x i line.1 xs) s1.data :=
    (hcall hsh.dimPos).layersGot fun s hs q hq hq' => by
      have hs' : some (x.srcAt i, x.ys i) = some s := hs
      obtain rfl := Option.some.inj hs'
      have hq'' : InRange (x.srcAt i) (8 * (x.ys i).length) q := hq'
      rw [hyl] at hq''
      exact C.at_.rsGot q ⟨_, hsrcR, hq''⟩ "memcpy" hgm (q - gotAddr "memcpy").toNat hq
        (by rw [BarFix.at_off]; exact BarFix.self q)
  have R := C.at_.layers x.dim x.ev x.tb (layArgs x i line.1 xs) D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s1.data
    (hcall hsh.dimPos) (fun q hq => ?_) fun q hq => ?_
  · have es : (⟨s1.data, Kraken.label! runLayersLabel⟩ : MachineState) = s1 := by
      show _ = (⟨s1.data, s1.pc⟩ : MachineState)
      rw [a1]
    rw [es] at R
    refine Eventually.monoR R fun s hs => ?_
    obtain ⟨p1, p2, Q⟩ := hs
    have hsame2 : SameOutside s1.data.dmem s.data.dmem fun q =>
        InRange line.1 (8 * xs.length) q ∨ scratch s1.data (D.rt.budget + N0) q := Q.same
    have hw : ∀ q, InRange line.1 (8 * xs.length) q ∨ scratch s1.data (D.rt.budget + N0) q → Wr0 D c m0 γ q :=
      fun q hq => hq.elim (fun hq => jWr_tok (hl q (by rwa [hxl] at hq))) fun hq => jWr_stk (hcs q (BarFix.toRet hq))
    have hk2 : Kept s1.data.dmem s.data.dmem := Q.saved.2
    have hreg : ∀ g, calleeSaved g = true → reg s.data g = reg s1.data g := Q.saved.1
    refine .inr ⟨fun q hq => hk2 q (a5 q hq), fun q hq => (hsame2 q fun h => hq (hw q h)).trans
        (hsame1 q fun h => hq (jWr_stk h)), p1.trans a2, by rw [p2, a3], Q.df,
      Frame.keep a7 (fun _ hw => laidW_at hw) fun o _ ho => hsame2 _ fun h => ?_,
      scratchF_congr hscr1 (fun q hq => hsame2 q fun h => ?_) fun a ha => hk2 _ (hlmap a ha), hen,
      (hreg _ rfl).trans a8, fun r hr l hl => ?_⟩
    · exact h.elim (fun h => C1.tok_stk (hl _ (by rwa [hxl] at h)) (C1.fr_stk ho))
        (fr_above h0 a3 (by decide) hroom ho)
    · exact h.elim (fun h => C1.tok_cell (hl _ (by rwa [hxl] at h)) hq) fun h => C1.cell_stk hq (hcs q (BarFix.toRet h))
    · -- the rows
      have h := Q.rows r hr l hl
      rwa [layersWide_row hsh line.1 xs (T.row r hr)] at h
  · -- what it reads
    rcases hq with (⟨r, hr, hq⟩ | ⟨p, hp, hq⟩ | hq | hq | hq | hq) | ⟨p, hp, hq⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rw [b1] at hr
        exact .inl (reg_rs (ntt_rs r hr) q hq)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact .inl (reg_rs (tab_rs u hu) q hq)
    · have hp : some (x.srcAt i, x.ys i) = some p := hp
      cases hp
      exact .inl (reg_rs hsrcR q (by rwa [hyl] at hq))
    · exact .inl (hgr q hq)
    · exact rd_wr (jWr_tok (hl q (by
        have hq : InRange line.1 (8 * xs.length) q := hq
        rwa [hxl] at hq)))
    · exact rd_wr (jWr_stk (hcs q hq))
    · exact rd_wr (jWr_stk (hargm q hq))
    · have hp : some ((x.part i).lp, (x.part i).live) = some p := hp
      cases hp
      exact .inl (reg_rs hlpR q hq)
  · -- what it writes
    rcases hq with hq | hq
    · have hq : InRange line.1 (8 * xs.length) q := hq
      exact jWr_tok (hl q (by rwa [hxl] at hq))
    · exact jWr_stk (hcs q (BarFix.toRet hq))

end

end

#guard_axioms enter_layers
#guard_axioms layers_run

end ProverX64V3Clmul.Ntt.BuiltRows
