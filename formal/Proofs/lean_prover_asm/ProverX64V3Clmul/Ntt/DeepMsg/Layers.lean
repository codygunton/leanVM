module

public import ProverX64V3Clmul.Ntt.DeepMsg.Copy
public import ProverX64V3Clmul.Ntt.Deep.IpRows
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the calls of `run_layers` and of the sink

- `repWords`: the rows of a task before its layers, the message's replicas end to end. `copies_rows`: they are the lines after the copy. `one_rep`: for a task of one replica they are the message.
- `layersWide_msg`: the call of `run_layers` leaves the deep layers of these rows (`deepRows`), the block for the sink.
- `layers_run`: from the source ready (196) to the return of `run_layers` (214), with the block in the lines (`Rowed`).
- `sink_run`: from there to the sink's entry (`Sunk`).
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun regsOk scratchF_congr lines_words apart_of RunLayersWidePre LayersRd runLayersTables_pos nttEvals_pos getD_at lane_byte lanesOf lanes_ofFn layersWide layers_lane)
open ProverX64V3Clmul.Ntt.HandOver (ksAt_of_agree)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 regs_get slots_leaf load_addr ofInt_zero toNat_ofNat_lt dn_toNat dn_stk words_at nttAt_agree low_byte length_deepRows deepRows_eq callee_stk)

set_option Elab.async false

@[expose] public section

/-- The RSP at `run_layers`' entry: 48 bytes below the closure's frame. -/
def lowB (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 288

/-- The rows of task `i` before its layers: the message's replicas, end to end. -/
def repWords (x : MsgArgs) (i : Nat) : List K :=
  List.ofFn (n := 2 ^ x.lt * x.p.numNtts) fun j =>
    replicas x.msg x.p.numNtts x.lm (i * 2 ^ x.lt + j.val / x.p.numNtts) (j.val % x.p.numNtts)

/-- Task `i`'s rows after the deep layers: the block that the sink is handed. -/
def msgBlk (x : MsgArgs) (i : Nat) : List K := deepRows x.p x.lt i (replicas x.msg x.p.numNtts x.lm)

/-- **The call of `run_layers` for task `i`**: the buffer is the worker's lines, with the words `xs`; the source is the message, or none. -/
def msgArgs (x : MsgArgs) (i : Nat) (p : BitVec 64) (xs : List K) (src : Option (BitVec 64 × List K)) :
    RunLayersArgs :=
  ⟨x.p.logD, p, xs, src, x.p.numNtts, x.p.deepStart, x.p.logD - x.lt, i, none⟩

/-- **At the return of `run_layers`** (214): the lines `line` hold the task's rows. -/
structure Rowed [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 214)
  rsp : rspOf st.data = lowB m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  regs : Regs x (reg st.data)
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem
  rows : KsAt st.data.dmem line.1 (msgBlk x i)

/-- **At the sink's entry**: its arguments, the frame and the borrowed scratch. -/
structure Sunk [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = x.s.entry
  ret : retOf st.data = Host.addrOf (k + 227)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  regs : Regs x (reg st.data)
  loop : Loop x m0 (cellOf D c) tk line st.data.dmem
  rows : KsAt st.data.dmem line.1 (msgBlk x i)
  rdi : reg st.data .rdi = x.s.data
  rsi : reg st.data .rsi = BitVec.ofNat 64 (i * 2 ^ x.lt)
  rdx : reg st.data .rdx = line.1
  rcx : reg st.data .rcx = BitVec.ofNat 64 x.chunk

end

public section

/-! ## The rows of a task -/

section
variable {x : MsgArgs} {d : DataMem} {i : Nat}

theorem length_repWords : (repWords x i).length = x.chunk := by
  unfold repWords
  rw [List.length_ofFn, MsgArgs.chunk, Nat.mul_comm]

/-- Row `r` of a task is a row of the message. -/
theorem MsgArgs.Shape.row (h : x.Shape) (i r l : Nat) :
    replicas x.msg x.p.numNtts x.lm (i * 2 ^ x.lt + r) l = x.msg.getD (r % 2 ^ x.lm * x.p.numNtts + l) 0 := by
  unfold replicas
  rw [show 2 ^ x.lt = 2 ^ x.lm * 2 ^ (x.lt - x.lm) by rw [← Nat.pow_add, Nat.add_sub_cancel' h.reps], ← Nat.mul_assoc,
    Nat.mul_comm i, Nat.mul_assoc, Nat.mul_add_mod]

/-- **The replicas in the lines are the task's rows.** -/
theorem copies_rows (h : x.Shape) {p : BitVec 64} (hp : p.toNat + 8 * x.chunk ≤ 2 ^ 64) (hc : Copies x p x.reps d) :
    KsAt d p (repWords x i) := by
  have hce : x.chunk = 2 ^ x.lt * x.p.numNtts := Nat.mul_comm _ _
  refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => replicas x.msg x.p.numNtts x.lm (i * 2 ^ x.lt + r) l)
    (by unfold NoWrap; rw [← hce]; exact hp) fun r hr l hl t ht => ?_
  have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at ht
  have hm : 0 < 2 ^ x.lm := Nat.two_pow_pos _
  have hq : r / 2 ^ x.lm < x.reps := by
    rw [Nat.div_lt_iff_lt_mul hm, MsgArgs.reps, ← Nat.pow_add, Nat.sub_add_cancel h.reps]
    exact hr
  have hw : r % 2 ^ x.lm * x.p.numNtts + l < x.msg.length := by
    rw [h.len]
    have h1 : (r % 2 ^ x.lm + 1) * x.p.numNtts ≤ 2 ^ x.lm * x.p.numNtts :=
      Nat.mul_le_mul_right _ (Nat.mod_lt _ hm)
    rw [Nat.succ_mul] at h1
    omega
  have hb := (hc _ hq).2 (8 * (r % 2 ^ x.lm * x.p.numNtts + l) + t) (by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]
    omega)
  have ea : off p (8 * (r * x.p.numNtts + l)) + BitVec.ofNat 64 t =
      p + BitVec.ofNat 64 (8 * (r / 2 ^ x.lm * x.msg.length)) +
        BitVec.ofNat 64 (8 * (r % 2 ^ x.lm * x.p.numNtts + l) + t) := by
    rw [off, ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
    refine congrArg (fun n => p + BitVec.ofNat 64 n) ?_
    have h1 : r * x.p.numNtts = r / 2 ^ x.lm * x.msg.length + r % 2 ^ x.lm * x.p.numNtts := by
      rw [h.len, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']
    omega
  rw [ea, hb]
  have e := ProverX64V3Clmul.Ntt.HandOver.getElem?_flatMap_toBytes x.msg _ t hw ht8
  rw [List.getElem?_eq_getElem (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]; omega)] at e
  simp only [h.row]
  rw [e]
  exact List.getElem?_eq_getElem _

/-- **A task of one replica has the message's words.** -/
theorem one_rep (h : x.Shape) (hl : x.lm = x.lt) : repWords x i = x.msg := by
  have hce : x.msg.length = 2 ^ x.lt * x.p.numNtts := by rw [h.len, hl]
  refine List.ext_getElem (by rw [length_repWords, hce, MsgArgs.chunk, Nat.mul_comm]) fun j h1 h2 => ?_
  have hj : j / x.p.numNtts < 2 ^ x.lm := by
    rw [Nat.div_lt_iff_lt_mul h.pos, ← h.len]
    exact h2
  simp only [repWords, List.getElem_ofFn]
  rw [h.row, Nat.mod_eq_of_lt hj, Nat.div_add_mod', getD_at _ _ h2]

/-- **The call leaves the deep layers of the task's rows**, whichever way the rows come. -/
theorem layersWide_msg (h : x.Shape) {p : BitVec 64} {xs : List K} {src : Option (BitVec 64 × List K)}
    (hs : (src.map fun s => s.2).getD xs = repWords x i) {r l : Nat} (hr : r < 2 ^ x.lt) (hl : l < x.p.numNtts) :
    layersWide x.p.logD (msgArgs x i p xs src) r l =
      layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart (x.p.logD - x.p.deepStart)
        (replicas x.msg x.p.numNtts x.lm) (i * 2 ^ x.lt + r) l := by
  -- the rows, 0 past the lanes
  let G : Buf := fun p l => if l < x.p.numNtts then replicas x.msg x.p.numNtts x.lm p l else 0
  have e := deep_block x.p x.lt h.sub h.le h.deep (lanesOf x.p.numNtts xs)
    (src.map fun s => lanesOf x.p.numNtts s.2) i G (fun r hr l => by
      have e1 : (src.map fun s => lanesOf x.p.numNtts s.2).getD (lanesOf x.p.numNtts xs) =
          lanesOf x.p.numNtts (repWords x i) := by
        rw [← hs]
        cases src <;> rfl
      rw [e1]
      show lanesOf x.p.numNtts (repWords x i) r l = if l < x.p.numNtts then _ else 0
      by_cases hl : l < x.p.numNtts
      · rw [ite_eq_left hl]
        exact lanes_ofFn (R := 2 ^ x.lt) (fun r l => replicas x.msg x.p.numNtts x.lm (i * 2 ^ x.lt + r) l) hr hl
      · rw [ite_eq_right hl]
        exact ite_eq_right hl) r hr l
  exact Eq.trans e (layers_lane _ _ _ _ G _ (fun _ => ite_eq_left hl) _)

end

/-! ## The stack at `run_layers`' entry -/

section
variable {m0 m : MachineData} {N : Nat}

/-- The frame starts 48 bytes above it. -/
theorem low_fr (m0 : MachineData) (o : Nat) : lowB m0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
  fr_dn m0 (j := 288) (by decide) (by decide) o

theorem low_stk (h0 : StackOk m0 N) (hN : 288 ≤ N) {o : Nat} (ho : o < 296) :
    scratchRet m0 N (lowB m0 + BitVec.ofNat 64 o) := dn_stk h0 hN ho

theorem low_toNat (h0 : StackOk m0 N) (hN : 288 ≤ N) : (lowB m0).toNat = (rspOf m0).toNat - 288 := dn_toNat h0 hN

theorem low_in (h0 : StackOk m0 N) (hN : 288 ≤ N) {q : BitVec 64} (hq : InRange (lowB m0) 296 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (lowB m0) q]
  exact low_stk h0 hN hq

/-- A word of the frame, as a walk at `run_layers`' call loads it. -/
theorem Frame.loadLow [Kraken.Labels] {env : Env} {ws : List (Nat × BitVec 64)} (h : Frame ws m0 env.mem0)
    (hb : env.base 0 = lowB m0) {o : Nat} {v : BitVec 64} (hw : (o, v) ∈ ws) : env.load 0 (48 + o) 8 = v := by
  have e : WordAt env.mem0 (fr m0 o) 8 v.toNat := h.words (o, v) hw
  have ea : env.base 0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
    (congrArg (fun a => a + BitVec.ofNat 64 (48 + o)) hb).trans (low_fr m0 o)
  rw [← ea] at e
  exact load_addr (r := 0) (o := 48 + o) e

end

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {st : MachineState} {i : Nat} {line : BitVec 64 × Nat}
  {tk : List (BitVec 64 × Nat)} {q : BitVec 64}

/-- **A byte that the claims share**, for a claim in a state. -/
theorem Cx.shared (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hq : x.R q) : (d.get? q).isSome ∧
    ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧ d.get? q = D.mem.get? q := by
  obtain ⟨h1, h2, h3, -⟩ := C.at_.use hq
  exact ⟨(C.solid _ h2 h3).1, fun h => h1 (C.loc h), fun h => h3 (C.glob.hands C.co h), C.glob.words q hq⟩

/-! ## `run_layers` -/

/-- **From 196 to `run_layers`' entry**: its arguments. -/
theorem enter_layers (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hi : i < c.stop)
    (Z : AtSrc k D x c m0 i tk line st) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Kraken.label! runLayersLabel ∧
      retOf s.data = Host.addrOf (k + 214) ∧ rspOf s.data = lowB m0 ∧ s.data.df = false ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange (lowB m0) 296) ∧
      Loop x m0 (cellOf D c) tk line s.data.dmem ∧ Regs x (reg s.data) ∧ reg s.data .rbx = BitVec.ofNat 64 i ∧
      reg s.data .rdi = x.ntt ∧ reg s.data .rsi = line.1 ∧ reg s.data .rdx = BitVec.ofNat 64 x.chunk ∧
      reg s.data .rcx = reg st.data .rcx ∧ reg s.data .r8 = BitVec.ofNat 64 x.chunk ∧
      reg s.data .r9 = BitVec.ofNat 64 x.p.logD ∧ stackArg s.data 1 = x.p.numNtts ∧
      stackArg s.data 2 = x.p.deepStart ∧ stackArg s.data 3 = x.p.logD - x.lt ∧ stackArg s.data 4 = i ∧
      stackArg s.data 5 = 0) st := by
  have h0 := C.pre.stack
  have hN : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay
  have hsh := C.at_.shape
  have W := C.at_.words
  have hsub : i < 2 ^ (x.p.logD - x.lt) := C.task_lt hi
  have hdim := hsh.dim
  have hds := hsh.deep
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(lowB m0, 296), (x.a6, 8), (x.a9, 8), (x.a8, 8), (x.a7, 8)] [1, 2, 3, 4]
    (fun _ => 0) (Host.addrOf (k + 214)).toBitVec := ⟨_, rfl⟩
  have mem : ∀ p ∈ [(x.a6, 8), (x.a9, 8), (x.a8, 8), (x.a7, 8)], p ∈ x.rs ∧ 0 < p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [MsgArgs.rs]
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩
        have h1 := h0.1
        have h2 := h0.2.1
        show (lowB m0).toNat + 296 ≤ 2 ^ 64
        rw [low_toNat h0 hN]
        omega
      · exact (C.region (mem p hp).1).1
    · simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · exact apart_of (by decide) (mem p hp).2 fun q h1 h2 => (C.region (mem p hp).1).2 q h2 (low_in h0 hN h1)
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (lowB m0, 296) := by rw [hE]; rfl
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 → E.load 0 (48 + o) 8 = v := fun h =>
    Frame.loadLow (by rw [hE0]; exact Z.loop.frame) (by rw [hE]; rfl) h
  have l6 : E.load 0 192 8 = x.a6 := fl (o := 144) (by simp [bodyW, headW, proW])
  have l9 : E.load 0 168 8 = x.a9 := fl (o := 120) (by simp [bodyW, headW, proW])
  have l8 : E.load 0 176 8 = x.a8 := fl (o := 128) (by simp [bodyW, headW, proW])
  have l7 : E.load 0 184 8 = x.a7 := fl (o := 136) (by simp [bodyW, headW, proW])
  have ln : E.load 0 200 8 = x.ntt := fl (o := 152) (by simp [bodyW, headW, proW])
  have lp : E.load 0 72 8 = line.1 := fl (o := 24) (by simp [bodyW])
  have v1 : E.load 1 0 8 = BitVec.ofNat 64 x.p.logD := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a6) (r := 8) (by simp [MsgArgs.rs]) W.logD (by decide))
  have v2 : E.load 2 0 8 = BitVec.ofNat 64 (x.p.logD - x.lt) := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a9) (r := 8) (by simp [MsgArgs.rs]) W.outer (by decide))
  have v3 : E.load 3 0 8 = BitVec.ofNat 64 x.p.deepStart := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a8) (r := 8) (by simp [MsgArgs.rs]) W.deep (by decide))
  have v4 : E.load 4 0 8 = BitVec.ofNat 64 x.p.numNtts := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a7) (r := 8) (by simp [MsgArgs.rs]) W.ntts (by decide))
  have hm : Match E sG st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨Z.rsp.trans (low_fr m0 8).symm, trivial⟩ trivial
      trivial ⟨l6.trans (ofInt_zero _), l9.trans (ofInt_zero _), l8.trans (ofInt_zero _), l7.trans (ofInt_zero _), trivial⟩
  obtain ⟨ok, hrs⟩ := wG_ok
  have hc := hsh.chunk_le
  have arg : ∀ {j : Nat} {w : Sym} {v : Nat} {s : MachineState}, Match E wG.S0 s.data → rspOf s.data = lowB m0 →
      (8 * j, w) ∈ argS → 8 * j + 8 ≤ 296 → w.eval E = BitVec.ofNat 64 v → v < 2 ^ 64 → stackArg s.data j = v :=
    fun {j w v s} hm' hsp h1 h2 h3 h4 => by
      obtain ⟨-, -, u3, -⟩ := slots_leaf hm' hwf hb0 ok
      have e := (u3 _ h1 h2).2
      rw [h3, toNat_ofNat_lt h4] at e
      show wordOf s.data.dmem (rspOf s.data + BitVec.ofNat 64 (8 * j)) 8 = v
      rw [hsp]
      exact e
  have hp0 : (Sym.ptr 0 0).eval E = lowB m0 := by rw [hE]; exact (ofInt_zero _).symm
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hn61 : x.p.numNtts ≤ x.chunk := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h63 : 2 ^ (x.p.logD - x.lt) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have fin : ∀ s : MachineState, Match E wG.S0 s.data → s.pc = Kraken.label! runLayersLabel →
      retOf s.data = Host.addrOf (k + 214) → (s.pc = Kraken.label! runLayersLabel ∧
      retOf s.data = Host.addrOf (k + 214) ∧ rspOf s.data = lowB m0 ∧ s.data.df = false ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange (lowB m0) 296) ∧
      Loop x m0 (cellOf D c) tk line s.data.dmem ∧ Regs x (reg s.data) ∧ reg s.data .rbx = BitVec.ofNat 64 i ∧
      reg s.data .rdi = x.ntt ∧ reg s.data .rsi = line.1 ∧ reg s.data .rdx = BitVec.ofNat 64 x.chunk ∧
      reg s.data .rcx = reg st.data .rcx ∧ reg s.data .r8 = BitVec.ofNat 64 x.chunk ∧
      reg s.data .r9 = BitVec.ofNat 64 x.p.logD ∧ stackArg s.data 1 = x.p.numNtts ∧
      stackArg s.data 2 = x.p.deepStart ∧ stackArg s.data 3 = x.p.logD - x.lt ∧ stackArg s.data 4 = i ∧
      stackArg s.data 5 = 0) := fun s hm' hpc1 hpc2 => by
    obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm' hwf hb0 ok
    rw [hE0] at u1 u2 u4
    have hsp : rspOf s.data = lowB m0 := (regs_get hm' hrs List.mem_cons_self).trans hp0
    have hfr : ∀ o, 8 ≤ o → o < 248 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h8 ho => by
      have e := u4 (48 + o) (by omega) (by omega) fun w hw => by
        simp only [argS, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      rwa [low_fr] at e
    obtain ⟨len, s1, s2⟩ := Z.loop.scr
    exact ⟨hpc1, hpc2, hsp, hm'.df.trans (hdE.trans Z.df), u1, u2,
      ⟨Z.loop.frame.move (fun _ hw => bodyW_at hw) fun o h1 h2 => hfr o (by omega) h2,
        (hfr 15 (by decide) (by decide)).trans Z.loop.flag, ⟨len, scratchF_congr s1 (fun q hq => u2 q fun h =>
          C.cell_stk hq (low_in h0 hN h)) fun a ha => u1 _ (s1.2.2.2.2.2.2.2.1 a ha), s2⟩, Z.loop.tok⟩,
      ⟨(regs_get hm' hrs (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hr _).trans Z.regs.rbp),
        (regs_get hm' hrs (r := .r13) (v := .reg .r13) (by simp)).trans ((hr _).trans Z.regs.r13)⟩,
      (regs_get hm' hrs (r := .rbx) (v := .reg .rbx) (by simp)).trans ((hr _).trans Z.rbx),
      (regs_get hm' hrs (r := .rdi) (v := .load 0 200 8) (by simp)).trans ln,
      (regs_get hm' hrs (r := .rsi) (v := .load 0 72 8) (by simp)).trans lp,
      (regs_get hm' hrs (r := .rdx) (v := .reg .rbp) (by simp)).trans ((hr _).trans Z.regs.rbp),
      (regs_get hm' hrs (r := .rcx) (v := .reg .rcx) (by simp)).trans (hr _),
      (regs_get hm' hrs (r := .r8) (v := .reg .r15) (by simp)).trans ((hr _).trans Z.r15),
      (regs_get hm' hrs (r := .r9) (v := .load 1 0 8) (by simp)).trans v1,
      arg (j := 1) (w := .load 4 0 8) hm' hsp (by simp [argS]) (by decide) v4 (by omega),
      arg (j := 2) (w := .load 3 0 8) hm' hsp (by simp [argS]) (by decide) v3 (by omega),
      arg (j := 3) (w := .load 2 0 8) hm' hsp (by simp [argS]) (by decide) v2 (by omega),
      arg (j := 4) (w := .reg .rbx) hm' hsp (by simp [argS]) (by decide) ((hr _).trans Z.rbx) (by omega),
      arg (j := 5) (w := .lit 0) hm' hsp (by simp [argS]) (by decide) rfl (by decide)⟩
  subst hE
  refine go C.at_.code wG hwf ⟨rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_) Z.pc hm ⟨?_, trivial⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (low_in h0 hN hq))
    · exact rd_region (mem p hp).1 hq
  · have hr5 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at hr5
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (low_in h0 hN hq)
  · rintro s ⟨hm', -, hpc⟩
    exact .done _ (fin s hm' hpc.1 hpc.2)

/-- **`run_layers` on a task**: from 196 to its return. -/
theorem layers_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hi : i < c.stop) (Z : AtSrc k D x c m0 i tk line st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s =>
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        Rowed k D x c m0 i tk line s) st := by
  have h0 := C.pre.stack
  have hlay := C.at_.roomLay
  have hN : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) hlay
  have hsh := C.at_.shape
  have hdim := hsh.dim
  have hds := hsh.deep
  have hle := hsh.le
  have hfit := hsh.chunk_le
  have hcp := hsh.chunk_pos
  have hce : x.chunk = 2 ^ x.lt * x.p.numNtts := Nat.mul_comm _ _
  refine (toRun (enter_layers C hi Z)).bindR fun s1
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ => ?_
  have hsame1 : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := a6.mono fun q hq => low_in h0 hN hq
  have C1 := C.move a5 (hsame1.mono fun q hq => jWr_stk hq)
  obtain ⟨f1, hlnw, hlmap⟩ := a7.fit
  -- the task's words are in the worker's lines
  have hl : ∀ q, InRange line.1 (8 * x.chunk) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have : (q - line.1).toNat < 8 * x.chunk := hq
    show (q - line.1).toNat < 64 * line.2
    omega)
  have hmr : (x.mp, 8 * x.msg.length) ∈ x.rs := by simp [MsgArgs.rs]
  -- the buffer's words, and the source
  obtain ⟨xs, src, hxl, hxs, hval, hsrc⟩ : ∃ (xs : List K) (src : Option (BitVec 64 × List K)), xs.length = x.chunk ∧
      KsAt s1.data.dmem line.1 xs ∧ (src.map fun s => s.2).getD xs = repWords x i ∧
      ((src = none ∧ reg s1.data .rcx = 0) ∨
        (src = some (x.mp, x.msg) ∧ reg s1.data .rcx = x.mp ∧ x.msg.length = x.chunk)) := by
    rcases Z.src with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨xs, hxl, hxs⟩ := words_at (d := s1.data.dmem) (a := line.1) (n := x.chunk)
        (fun j hj => hlmap j (by omega)) (by unfold NoWrap; omega)
      refine ⟨xs, some (x.mp, x.msg), hxl, hxs, (one_rep hsh h1).symm, .inr ⟨rfl, b4.trans h2, ?_⟩⟩
      rw [← one_rep (i := i) hsh h1, length_repWords]
    · refine ⟨repWords x i, none, length_repWords, ?_, rfl, .inl ⟨rfl, b4.trans h1⟩⟩
      refine ksAt_of_agree (copies_rows hsh (by omega) h2) fun j hj => hsame1 _ fun h => C.tok_stk (hl _ ?_) h
      rw [length_repWords] at hj
      exact ProverAsm.Runtime.inRange_ofLt hj
  -- the callee's stack
  have hroom : D.rt.budget + N0 + 288 ≤ D.S := hlay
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
  have ntt_rs : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, r ∈ x.rs := fun r hr =>
    List.mem_append_right _ (List.mem_append_left _ hr)
  have tab_rs : ∀ t ∈ runLayersTables, (addrOf t.1, t.2.length) ∈ x.rs := fun t ht =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C1.ghost.1.2.2.1 _ hgm
  have hgr : ∀ q, InRange (gotAddr "memcpy") 8 q → x.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hargm : ∀ q, InRange (off (rspOf s1.data) 8) 48 q → scratchRet m0 D.S q := fun q hq => by
    have hj : (q - off (rspOf s1.data) 8).toNat < 48 := hq
    have e := BarFix.at_off (off (rspOf s1.data) 8) q
    generalize (q - off (rspOf s1.data) 8).toNat = j at hj e
    rw [← e, a3, off, ProverAsm.Runtime.add_ofNat_add]
    exact low_stk h0 hN (by omega)
  have hb0 : 0 < 8 * (msgArgs x i line.1 xs src).buf.length := by
    show 0 < 8 * xs.length
    omega
  have hbq : ∀ q, InRange (msgArgs x i line.1 xs src).bufPtr (8 * (msgArgs x i line.1 xs src).buf.length) q →
      InWords (γ.tok c.worker) q := fun q hq => hl q (by
    have hq : InRange line.1 (8 * xs.length) q := hq
    rwa [hxl] at hq)
  have hnwl : NoWrap line.1 (8 * x.chunk) := by
    unfold NoWrap
    omega
  have hcall : RunLayersWidePre (D.rt.budget + N0) x.p.logD x.ev x.tb (msgArgs x i line.1 xs src) s1.data := by
    refine ⟨a4, ?_, hst, fun t ht => ?_, fun t ht => ?_, ⟨g1, g2⟩, fun q hq => ⟨fun h => (C1.shared (hgr q hq)).2.1
        (hcs q h), fun h => (C1.shared (hgr q hq)).2.2.1 (hbq q h)⟩, ?_, fun r hr => ?_, b2, ?_, hxs,
      ⟨?_, apart_of hb0 (by omega) fun q h1 h2 => C1.tok_stk (hbq q h1) (hcs q h2)⟩, ?_,
      hsh.pos, ?_, ?_, ⟨b7, b8, b9, b10, b11⟩, rfl,
      fun j hj => C1.stk_map (hargm _ (ProverAsm.Runtime.inRange_ofLt hj)), ⟨?_, apart_of (by decide) hb0
        fun q h1 h2 => C1.tok_stk (hbq q h2) (hargm q h1)⟩,
      ⟨?_, hds, Nat.le_refl _, hdim, C.task_lt hi⟩⟩
    · have e := low_toNat h0 hN
      have h16 := C.pre.align
      have h1 := h0.1
      rw [a3, e]
      omega
    · have hr := tab_rs t ht
      have h1 := (C1.region hr).1
      have g := shared (runLayersTables_pos t ht) h1.2 (reg_rs hr)
      exact ⟨⟨fun j hj => (C1.shared (reg_rs hr _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.2.trans
        (C.at_.words.tabs t ht j hj), C.at_.aligned t ht⟩, h1.1, h1.2, g.1.2⟩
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
        · exact Nat.mul_pos (by decide) (nttEvals_pos hsh.dimPos)
        · exact Nat.mul_pos (by decide) hsh.dimPos
      exact shared hp (C.at_.nw r (ntt_rs r hr)) (reg_rs (ntt_rs r hr))
    · show (reg s1.data .rdx).toNat = xs.length
      rw [b3, toNat_ofNat_lt (by omega), hxl]
    · show line.1.toNat + 8 * xs.length ≤ 2 ^ 64
      rw [hxl]
      omega
    · show xs.length = 2 ^ (x.p.logD - (x.p.logD - x.lt)) * x.p.numNtts
      rw [hxl, Nat.sub_sub_self hle, hce]
    · rcases hsrc with ⟨rfl, h⟩ | ⟨rfl, h, hml⟩
      · exact h
      · have g := shared (b := x.mp) (n := 8 * x.msg.length) (by omega) (C1.region hmr).1.2 (reg_rs hmr)
        exact ⟨h, C.at_.msgNe, by rw [b5, toNat_ofNat_lt (by omega), hml], hml.trans hxl.symm, C1.msg_at, g.1, g.2⟩
    · show (reg s1.data .r9).toNat = x.p.logD
      rw [b6, toNat_ofNat_lt (by omega)]
    · have e := low_toNat h0 hN
      have h1 := h0.1
      have h2 := h0.2.1
      show (rspOf s1.data).toNat + 56 ≤ 2 ^ 64
      rw [a3, e]
      omega
    · show x.p.logD - x.lt ≤ x.p.deepStart
      have := hsh.sub
      omega
  have R := C.at_.layers x.p.logD x.ev x.tb (msgArgs x i line.1 xs src) D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s1.data
    hcall (fun q hq => ?_) fun q hq => ?_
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
    have hfr : ∀ o, o < 248 → s.data.dmem.get? (fr m0 o) = s1.data.dmem.get? (fr m0 o) := fun o ho =>
      hsame2 _ fun h => h.elim (fun h => C1.tok_stk (hl _ (by rwa [hxl] at h)) (C1.fr_stk ho))
        (fr_above h0 a3 (by decide) hroom ho)
    obtain ⟨len, s1', s2'⟩ := a7.scr
    refine ⟨fun q hq => hk2 q (a5 q hq), fun q hq => (hsame2 q fun h => hq (hw q h)).trans
        (hsame1 q fun h => hq (jWr_stk h)), p1.trans a2, by rw [p2, a3], Q.df, (hreg _ rfl).trans a9,
      ⟨(hreg _ rfl).trans a8.rbp, (hreg _ rfl).trans a8.r13⟩,
      ⟨a7.frame.move (fun _ hw => bodyW_at hw) fun o _ ho => hfr o ho, (hfr 15 (by decide)).trans a7.flag,
        ⟨len, scratchF_congr s1' (fun q hq => hsame2 q fun h => ?_) fun a ha => hk2 _ (hlmap a ha), s2'⟩, a7.tok⟩, ?_⟩
    · exact h.elim (fun h => C1.tok_cell (hl _ (by rwa [hxl] at h)) hq) fun h => C1.cell_stk hq (hcs q (BarFix.toRet h))
    · -- the rows
      unfold msgBlk
      rw [deepRows_eq]
      refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => layers
        (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart (x.p.logD - x.p.deepStart)
        (replicas x.msg x.p.numNtts x.lm) (i * 2 ^ x.lt + r) l) (by
        rw [← hce]
        exact hnwl) fun r hr l hl => ?_
      have h := Q.rows r (by
        show r < 2 ^ (x.p.logD - (x.p.logD - x.lt))
        rwa [Nat.sub_sub_self hle]) l hl
      rw [layersWide_msg hsh hval hr hl] at h
      exact h
  · -- what it reads
    rcases hq with ⟨r, hr, hq⟩ | ⟨p, hp, hq⟩ | hq | hq | hq | hq
    · rcases List.mem_append.mp hr with hr | hr
      · rw [b1] at hr
        exact .inl (reg_rs (ntt_rs r hr) q hq)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact .inl (reg_rs (tab_rs u hu) q hq)
    · rcases hsrc with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
      · exact absurd hp (by simp [msgArgs])
      · have hp : some (x.mp, x.msg) = some p := hp
        cases hp
        exact rd_region hmr hq
    · exact .inl (hgr q hq)
    · exact rd_wr (jWr_tok (hbq q hq))
    · exact rd_wr (jWr_stk (hcs q hq))
    · exact rd_wr (jWr_stk (hargm q hq))
  · -- what it writes
    rcases hq with hq | hq
    · exact jWr_tok (hbq q hq)
    · exact jWr_stk (hcs q (BarFix.toRet hq))

/-! ## The sink -/

/-- **From `run_layers`' return to the sink's entry.** -/
theorem sink_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (Z : Rowed k D x c m0 i tk line st)
    (hlt : γ.tok c.worker = lineTok line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ Sunk k D x c m0 i tk line s) st := by
  have h0 := C.pre.stack
  have hN : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay
  have hsh := C.at_.shape
  have W := C.at_.words
  have hvt : (x.s.vtable + BitVec.ofNat 64 vtableCall, 8) ∈ x.rs := by simp [MsgArgs.rs]
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(lowB m0, 296), (x.a10, 16), (x.a11, 8),
    (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)] [1, 2, 3] (fun _ => 0) (Host.addrOf (k + 227)).toBitVec := ⟨_, rfl⟩
  have mem : ∀ p ∈ [(x.a10, 16), (x.a11, 8), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)], p ∈ x.rs ∧ 0 < p.2 :=
    fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [MsgArgs.rs]
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩
        have h1 := h0.1
        have h2 := h0.2.1
        show (lowB m0).toNat + 296 ≤ 2 ^ 64
        rw [low_toNat h0 hN]
        omega
      · exact (C.region (mem p hp).1).1
    · simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · exact apart_of (by decide) (mem p hp).2 fun q h1 h2 => (C.region (mem p hp).1).2 q h2 (low_in h0 hN h1)
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (lowB m0, 296) := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 → E.load 0 (48 + o) 8 = v := fun h =>
    Frame.loadLow (by rw [hE0]; exact Z.loop.frame) (by rw [hE]; rfl) h
  have l8 : E.load 0 128 8 = x.a10 := fl (o := 80) (by simp [bodyW, headW, proW])
  have l9 : E.load 0 160 8 = x.a11 := fl (o := 112) (by simp [bodyW, headW, proW])
  have lp : E.load 0 72 8 = line.1 := fl (o := 24) (by simp [bodyW])
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have v1 : E.load 1 0 8 = x.s.data := by
    rw [hE]
    exact load_addr (C.word0 (a := x.a10) (r := 16) (by simp [MsgArgs.rs]) W.sink (by decide))
  have v2 : E.load 1 8 8 = x.s.vtable := by
    rw [hE]
    exact load_addr (C.word (a := x.a10) (r := 16) (by simp [MsgArgs.rs]) W.vtable (by decide))
  have hlt63 : x.lt ≤ 63 := Nat.le_trans hsh.le hsh.dim
  have v3 : E.load 2 0 1 = BitVec.ofNat 64 x.lt := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load
      (low_byte (C.word0 (a := x.a11) (r := 8) (by simp [MsgArgs.rs]) W.logTask (by decide)) (by omega))
  have v4 : E.load 3 0 8 = x.s.entry.toBitVec := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact W.slot.1.of_agree fun j hj => C.glob.region hvt j hj
  have hm : Match E sI st.data := by
    subst hE
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨Z.rsp, trivial⟩ trivial trivial
      ⟨l8.trans (ofInt_zero _), l9.trans (ofInt_zero _), v2.trans ?_, trivial⟩
    show x.s.vtable = x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨ok, hrs⟩ := wI_ok
  have hq : ∀ p ∈ [(lowB m0, 296), (x.a10, 16), (x.a11, 8), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)],
      ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (low_in h0 hN hq))
    · exact .inl (.inl ⟨p, (mem p hp).1, hq⟩)
  subst hE
  refine go C.at_.code wI_run hwf ⟨trivial, rfl, trivial⟩ hq (fun r p hp hr q hq => ?_) Z.pc hm ⟨?_, ?_, trivial⟩
  · have hr4 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at hr4
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (low_in h0 hN hq)
  · -- there is a sink
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exfalso
    have h1 : (low .W64 (BinOp.apply .and .W64 (Env.load _ 1 0 8) (Env.load _ 1 0 8)) ==
      low .W64 (BitVec.ofNat 64 0)) = true := h1
    rw [v1] at h1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact C.at_.dataNe h1
  · rintro s ⟨hm', -, hpc⟩
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' hwf hb0 ok
    have hs2 : SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 8) := fun q hq => by
      by_cases hin : InRange (lowB m0) 296 q
      · have hj : (q - lowB m0).toNat < 296 := hin
        have e := BarFix.at_off (lowB m0) q
        generalize (q - lowB m0).toNat = j at hj e
        subst e
        refine u4 j hj (fun hw => hq ?_) fun w hw => absurd hw List.not_mem_nil
        rw [show j = 48 + (j - 48) by omega, low_fr, ← Nat.zero_add (j - 48), ← fr_add]
        exact ProverAsm.Runtime.inRange_ofLt (by omega)
      · exact u2 q hin
    have hstk : ∀ q, InRange (fr m0 0) 8 q → scratchRet m0 D.S q := fun q hq => C.frame_stk (by
      have : (q - fr m0 0).toNat < 8 := hq
      show (q - fr m0 0).toNat < 248
      omega)
    have hk : Kept st.data.dmem s.data.dmem := u1
    have hrows : ∀ a, InRange line.1 (64 * line.2) a → s.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      hs2 a fun h => C.tok_stk (lines_words hlt ha) (hstk a h)
    obtain ⟨f1, -, -⟩ := Z.loop.fit
    obtain ⟨len, s1, s2⟩ := Z.loop.scr
    have hfr : ∀ o, 8 ≤ o → o < 248 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h8 ho =>
      hs2 _ fun h => by
        have h : (fr m0 o - fr m0 0).toNat < 8 := h
        rw [← Nat.zero_add o, ← fr_add, toNat_add_ofNat_sub _ (by omega)] at h
        omega
    refine .done _ ⟨hk, hs2.mono fun q hq => jWr_stk (hstk q hq), ?_, hpc.2, ?_, hm'.df.trans Z.df,
      (regs_get hm' hrs (r := .rbx) (v := .reg .rbx) (by simp)).trans Z.rbx,
      ⟨(regs_get hm' hrs (r := .rbp) (v := .reg .rbp) (by simp)).trans Z.regs.rbp,
        (regs_get hm' hrs (r := .r13) (v := .reg .r13) (by simp)).trans Z.regs.r13⟩,
      ⟨Z.loop.frame.move (fun _ hw => bodyW_at hw) fun o h1 h2 => hfr o (by omega) h2,
        (hfr 15 (by decide) (by decide)).trans Z.loop.flag, ⟨len, scratchF_congr s1 (fun q hq => hs2 q fun h =>
          C.cell_stk hq (hstk q h)) fun a ha => hk _ (s1.2.2.2.2.2.2.2.1 a ha), s2⟩, Z.loop.tok⟩,
      ksAt_of_agree Z.rows fun j hj => hrows _ ?_,
      (regs_get hm' hrs (r := .rdi) (v := .load 1 0 8) (by simp)).trans v1, ?_,
      (regs_get hm' hrs (r := .rdx) (v := .load 0 72 8) (by simp)).trans lp,
      (regs_get hm' hrs (r := .rcx) (v := .reg .rbp) (by simp)).trans Z.regs.rbp⟩
    · refine Eq.trans hpc.1 ?_
      show Int64.ofBitVec (Env.load _ 3 0 8) = _
      rw [v4]
      exact Int64.ofBitVec_toBitVec _
    · exact (regs_get hm' hrs List.mem_cons_self).trans (low_fr m0 0)
    · rw [msgBlk, length_deepRows, show 2 ^ x.lt * x.p.numNtts = x.chunk from Nat.mul_comm _ _] at hj
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    · refine (regs_get hm' hrs (r := .rsi) (v := .bin .shl .W64 (.reg .rbx)
        (.un (.zext .W8) .W32 (.load 2 0 1))) (by simp)).trans ?_
      show BinOp.apply .shl .W64 (reg st.data .rbx) ((Sym.un (.zext .W8) .W32 (.load 2 0 1)).eval _) = _
      rw [ProverX64V3Clmul.Ntt.HandOver.eval_zext8' v3 (by omega), Z.rbx,
        ProverX64V3Clmul.Ntt.HandOver.shl_ofNat _ hlt63]

end

end

#guard_axioms layers_run
#guard_axioms sink_run

end ProverX64V3Clmul.Ntt.DeepMsg
