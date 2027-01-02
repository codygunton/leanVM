module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls2
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit

/-!
# A walk in the body of `prove_layer`, with the run (x86-64)

- `To`: what is asked of a leaf: where it stops, RSP, registers, words, the ranges that are written in the frame and in the run's blocks, conditions; `To.ok` is its check;
- `LRun.go`: a walk whose leaves are all at some `To` takes the run there, and `Went` says what holds then.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **What a leaf is asked for.** `words`: eight bytes each, by region and offset. `fr`: the written ranges of the frame. `hp`: the written regions past the frame, with their ranges. `more`: any other check of the leaf's state. -/
structure To where
  stop : Stop
  rsp : Nat := 16
  regs : List (Reg64 × Sym) := []
  words : List (Nat × Nat × Sym) := []
  fr : List (Nat × Nat) := []
  hp : List (Nat × List (Nat × Nat)) := []
  conds : List (SBool × Bool) := []
  more : SState → Bool := fun _ ↦ true

/-- The size of region `r`. -/
def szOf (S : SState) (r : Nat) : Nat := S.regions[r]?.getD 0

/-- The leaf is at `T`. -/
def To.ok (T : To) (lf : Leaf) : Bool :=
  decide (lf.stop = T.stop) && writesIn (0 :: T.hp.map (·.1)) lf.S && decide (lf.S.reg .rsp = some (.ptr 0 (T.rsp : Int))) &&
    T.regs.all (fun p ↦ decide (lf.S.reg p.1 = some p.2)) && T.words.all (fun w ↦ decide (w.2.1 + 8 ≤ szOf lf.S w.1) && wroteAt w.1 w.2.1 8 w.2.2 lf.S.mem) &&
    keepsBy 0 74480 ((0, 16) :: T.fr) lf.S.mem && T.hp.all (fun x ↦ (lf.S.regions[x.1]?).isSome && keepsBy x.1 (szOf lf.S x.1) x.2 lf.S.mem) && T.conds.all (fun c ↦ decide (c ∈ lf.conds)) &&
    decide (lf.S.reg .rbp = some (.reg .rbp)) && T.more lf.S

/-- A leaf at a cut that has a condition of `dead`. -/
def deadLf (dead : List (SBool × Bool)) (lf : Leaf) : Bool := match lf.stop with
  | .at _ => dead.any fun p ↦ decide (p ∈ lf.conds)
  | _ => false

/-- The bytes of the written regions past the frame. -/
def To.Heap [Kraken.Labels] (T : To) (env : Env) (q : BitVec 64) : Prop := ∃ x ∈ T.hp, ∃ b n, env.regions[x.1]? = some (b, n) ∧ InRange b n q

/-- **What holds at `T`** after a walk from `st`. -/
structure Went [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (env : Env) (T : To) (st st' : MachineState) :
    Prop where
  stop : T.stop.Ok env k st'
  regs : ∀ p ∈ T.regs, reg st'.data p.1 = p.2.eval env
  words : ∀ w ∈ T.words, WordAt st'.data.dmem (env.base w.1 + BitVec.ofNat 64 w.2.1) 8 (w.2.2.eval env).toNat
  conds : ∀ p ∈ T.conds, p.1.eval env = p.2
  lst : LSt c.dc T.rsp (KeepBut c σc st.data.dmem (fun _ ↦ False) (T.Heap env)) ((0, 16) :: T.fr) st.data σc st'.data
  run : LRun c lines bl sp' pf' pv σc st'.data
  heap : ∀ x ∈ T.hp, ∀ b n, env.regions[x.1]? = some (b, n) → ∀ j < n, OffR x.2 j → st'.data.dmem.get? (b + BitVec.ofNat 64 j) = st.data.dmem.get? (b + BitVec.ofNat 64 j)
  raw : ∃ S, Match env S st'.data ∧ T.more S = true
  reach : Reaches st st'
  rbp : reg st'.data .rbp = env.regs .rbp

/-- **A refused allocation on a run from `s`**: one of the code, of a function that it calls, or of a job's claim. It composes along the run, as `s` may be any state. At a run from the entry it is the row's end
(`Refused.row`). -/
def Refused [Host] (k : Nat) (s st : MachineState) : Prop :=
  StageStop (ProverAsm.Contract.Prove.Cut.stageOf Rows.layerCode k 0 Rows.layerCode.length) s st ∨ ∃ calls, Rows.layerJobAllocs calls ∧ ClaimNull calls st

end

public section

variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState}

/-- **With the run**, in any environment on the state's memory with the frame first: from leaves that the run comes to, each at one of `Ts`, or dead: at a cut, with a condition of `dead`, none of which holds. -/
theorem LRun.goH (he : LEntry c) {st : MachineState} (h : LRun c lines bl sp' pf' pv σc st.data)
    {r0 : Nat} (hr : rspOf st.data = c.l + BitVec.ofNat 64 r0) (hdf : st.data.df = false)
    {env : Env} (e0 : env.mem0 = st.data.dmem) (e1 : env.df = st.data.df) (e2 : env.regions[0]? = some (c.l, 74480)) (hwf : env.WFRo)
    {dead : List (SBool × Bool)} (hd : ∀ p ∈ dead, p.1.eval env ≠ p.2) {Ts : List To} {lv : List Leaf} (hl : ∀ lf ∈ lv, deadLf dead lf = true ∨ ∃ T ∈ Ts, T.ok lf = true)
    (hev : Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st) (hB : ∀ T ∈ Ts, ∀ q, T.Heap env q → Ours c bl q)
    {R : MachineState → Prop} (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp' pf' pv σc env T st st' → Eventually (step1 Host.exe) R st') (e3 : env.regs .rbp = reg st.data .rbp := by rfl) :
    Eventually (step1 Host.exe) R st := by
  have L0 := h.lst he hr hdf
  refine (eventually_reaches hev).bind fun st' ⟨⟨lf, hlf, hm, hcs, hst⟩, hre⟩ ↦ ?_
  rcases hl lf hlf with hx | ⟨T, hT, ho⟩
  · unfold deadLf at hx
    split at hx
    · obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp hx
      exact absurd (mem_of_allOf hcs (of_decide_eq_true hc)) (hd p hp)
    · cases hx
  simp only [To.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩, h9⟩ := ho
  have hk : Kept st.data.dmem st'.data.dmem := e0 ▸ hm.kept_ro hwf
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange c.l 74480 q ∨ T.Heap env q := fun q hq ↦
    e0 ▸ get?_of_unwritten hm hwf h2 fun r hr b sz hb hin ↦ hq <| by
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [e2] at hb
        cases hb
        exact .inl hin
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact .inr ⟨x, hx, b, sz, hb, hin⟩
  have hO : ∀ q, T.Heap env q → Ours c bl q := hB T hT
  have hrun : LRun c lines bl sp' pf' pv σc st'.data := h.write he hk hs fun q hq ↦ hq.elim (fun hq ↦ .inl (he.stk_scratch (he.frameOk.1.frame_stk hq))) fun hq ↦ .inr (hO q hq)
  have hrg : ∀ {r o : Nat}, o + 8 ≤ szOf lf.S r → ∃ b n, env.regions[r]? = some (b, n) ∧ o + 8 ≤ n := fun {r o} ho ↦ by
    unfold szOf at ho
    cases hr : lf.S.regions[r]? with
    | none => rw [hr] at ho; simp at ho
    | some n =>
      obtain ⟨b, hb⟩ := hm.regions r n hr
      exact ⟨b, n, hb, by rw [hr] at ho; exact ho⟩
  refine cont T hT st' ⟨h1 ▸ hst, fun p hp ↦ hm.regs p.1 p.2 (h4 p hp), fun w hw ↦ ?_, fun p hp ↦ mem_of_allOf hcs (h8 p hp), ?_, hrun, fun x hx b n hb j hj hoff ↦ ?_, ⟨_, hm, h9⟩, hre, hm.regs .rbp _ h10⟩
  · obtain ⟨ha, hb⟩ := h5 w hw
    obtain ⟨b, n, hbn, hle⟩ := hrg ha
    rw [Env.base_eq hbn]
    exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hbn hle (wroteAt_get hb))
  · refine (L0.sub (X' := KeepBut c σc st.data.dmem (fun _ ↦ False) (T.Heap env)) fun q hq ↦ hq.1).writesD (D := T.Heap env)
      (fun ab hab ↦ List.mem_singleton.mp hab ▸ List.mem_cons_self ..) ((hm.regs .rsp _ h3).trans ?_) (hm.df.trans (e1.trans hdf)) ((hm.regs .rbp _ h10).trans e3) hk hs (fun q hq ↦ ?_) fun j hj ho ↦ ?_
    · show Env.base _ 0 + BitVec.ofInt 64 (T.rsp : Int) = _
      rw [Env.base_eq e2, BitVec.ofInt_natCast]
      rfl
    · have hq' : ¬Born σc st.data.dmem q ∧ ¬scratchRet c.m0 c.N q := (hO q hq).elim (fun hq ↦ ⟨h.fix_off he (.inr (.inr (out_rs hq))), (he.rsOff q (out_rs hq)).1⟩)
        fun ⟨b, hb, hq⟩ ↦ ⟨h.live_off (h.blocks b hb).1 hq, (h.block_off he hb hq).1⟩
      refine ⟨fun hX ↦ hX.2.2 hq, fun hs ↦ hq'.2 (he.stk_ret hs), fun ho ↦ hq'.1 (.inl ho), fun l hl i hi hin ↦ ?_, ?_⟩
      · obtain ⟨-, g2, -, g4⟩ := h.got_off he hl hi
        have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
        rw [e] at g2 g4
        exact (hO q hq).elim (fun hq ↦ g2 (out_rs hq)) fun ⟨b, hb, hq⟩ ↦ g4 b (h.blocks b hb).1 hq
      · refine Classical.byContradiction fun hn ↦ hq'.1 (.inr ?_)
        cases hq' : st.data.dmem.get? q <;> simp_all
    · have := hm.mem 0 c.l 74480 e2 j hj
      unfold memByte at this
      rw [keepsBy_none h6 hj ho, e0] at this
      exact this
  · have hsz : szOf lf.S x.1 = n := by
      unfold szOf
      obtain ⟨n', hr⟩ := Option.isSome_iff_exists.mp (h7 x hx).1
      obtain ⟨b', hb'⟩ := hm.regions _ n' hr
      rw [hb] at hb'
      cases hb'
      rw [hr]
      rfl
    have := hm.mem x.1 b n hb j hj
    unfold memByte at this
    rw [keepsBy_none (hsz ▸ (h7 x hx).2) hj hoff, e0] at this
    exact this

/-- **A walk with the run**, in any environment on the state's memory with the frame first: every leaf is at one of `Ts`, or dead: at a cut, with a condition of `dead`, none of which holds. -/
theorem LRun.goD {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) {st : MachineState} (h : LRun c lines bl sp' pf' pv σc st.data)
    {r0 : Nat} (hr : rspOf st.data = c.l + BitVec.ofNat 64 r0) (hdf : st.data.df = false) {i : Nat} (hpc : st.pc = Host.addrOf (k + i))
    {env : Env} (e0 : env.mem0 = st.data.dmem) (e1 : env.df = st.data.df) (e2 : env.regions[0]? = some (c.l, 74480)) (hwf : env.WFRo) {S0 : SState} (hm0 : Match env S0 st.data)
    {dead : List (SBool × Bool)} (hd : ∀ p ∈ dead, p.1.eval env ≠ p.2) {Ts : List To} (hw : ∃ lv, run code jt cuts i S0 = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true)
    (hret : ∀ T ∈ Ts, T.stop.RetOk env k) (hB : ∀ T ∈ Ts, ∀ q, T.Heap env q → Ours c bl q)
    {R : MachineState → Prop} (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp' pf' pv σc env T st st' → Eventually (step1 Host.exe) R st') (e3 : env.regs .rbp = reg st.data .rbp := by rfl) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hw, hall⟩ := hw
  have hl : ∀ lf ∈ lv, deadLf dead lf = true ∨ ∃ T ∈ Ts, T.ok lf = true := fun lf hlf ↦ (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall lf hlf)).imp_right List.any_eq_true.mp
  have hev : Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st := by
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ .done _ ⟨lf, hlf, h'⟩
    rcases hl lf hlf with hx | ⟨T, hT, ho⟩
    · unfold deadLf at hx
      split at hx
      · next h0 => rw [h0]; trivial
      · cases hx
    simp only [To.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    rw [ho.1.1.1.1.1.1.1.1.1]
    exact hret T hT
  exact h.goH he hr hdf e0 e1 e2 hwf hd hl hev hB cont e3

/-- **A walk with the run**, in any environment on the state's memory with the frame first: every leaf is at one of `Ts`. -/
theorem LRun.goE {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) {st : MachineState} (h : LRun c lines bl sp' pf' pv σc st.data)
    {r0 : Nat} (hr : rspOf st.data = c.l + BitVec.ofNat 64 r0) (hdf : st.data.df = false) {i : Nat} (hpc : st.pc = Host.addrOf (k + i))
    {env : Env} (e0 : env.mem0 = st.data.dmem) (e1 : env.df = st.data.df) (e2 : env.regions[0]? = some (c.l, 74480)) (hwf : env.WFRo) {S0 : SState} (hm0 : Match env S0 st.data)
    {Ts : List To} (hw : ∃ lv, run code jt cuts i S0 = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true)
    (hret : ∀ T ∈ Ts, T.stop.RetOk env k) (hB : ∀ T ∈ Ts, ∀ q, T.Heap env q → Ours c bl q)
    {R : MachineState → Prop} (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp' pf' pv σc env T st st' → Eventually (step1 Host.exe) R st') (e3 : env.regs .rbp = reg st.data .rbp := by rfl) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, h1, h2⟩ := hw
  exact h.goD hp he hr hdf hpc e0 e1 e2 hwf hm0 (dead := []) (fun _ h ↦ absurd h List.not_mem_nil) ⟨lv, h1, List.all_eq_true.mpr fun lf hlf ↦ Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mp h2 lf hlf))⟩ hret hB cont e3

/-- `LRun.goE` in the environment `LEnv`. -/
theorem LRun.go {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) {st : MachineState} (h : LRun c lines bl sp' pf' pv σc st.data)
    {r0 : Nat} (hr : rspOf st.data = c.l + BitVec.ofNat 64 r0) (hdf : st.data.df = false) {i : Nat} (hpc : st.pc = Host.addrOf (k + i))
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hwf : (LEnv st.data c.dc rs ro ret).WFRo) {S0 : SState} (hm0 : Match (LEnv st.data c.dc rs ro ret) S0 st.data)
    {Ts : List To} (hw : ∃ lv, run code jt cuts i S0 = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true)
    (hret : ∀ T ∈ Ts, T.stop.RetOk (LEnv st.data c.dc rs ro ret) k) (hB : ∀ T ∈ Ts, ∀ q, T.Heap (LEnv st.data c.dc rs ro ret) q → Ours c bl q)
    {R : MachineState → Prop} (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp' pf' pv σc (LEnv st.data c.dc rs ro ret) T st st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := h.goE hp he hr hdf hpc rfl rfl rfl hwf hm0 hw hret hB cont

/-! ## The refused allocations -/

theorem reach_refused {s0 s st' : MachineState} (h : Reaches s0 s) (h' : Refused k s st') : Refused k s0 st' := by
  refine h'.imp_left fun h' ↦ ?_
  cases h' with
  | lib m a b =>
    obtain ⟨c, r, ⟨h1, h2, h3⟩, h4⟩ := b
    exact .lib m a ⟨c, r, ⟨h.trans h1, h2, h3⟩, h4⟩
  | sub m a b e => exact .sub m (h.trans a) b e
  | claim m a b r n => exact .claim m (h.trans a) b r n
  | record m a b r n => exact .record m (h.trans a) b r n

/-- A stop of a stage without dispatches is one of the stage with any. -/
theorem _root_.ProverAsm.Runtime.StageStop.withDisps {G : Stage} {s0 st : MachineState} (h : StageStop G s0 st) (hG : G.disps = []) (D : List ClaimSite) : StageStop { G with disps := D } s0 st := by
  cases h with
  | lib m a b => exact .lib m a b
  | sub m a b e => exact .sub m a b e
  | claim m => exact absurd (hG ▸ m) List.not_mem_nil
  | record m a b r n => exact .record m a b r n

/-- **On a run from the entry it is the end of the rows**, with the jobs' code at its places. -/
theorem Refused.row {s0 st : MachineState} {ks : List Nat} (hj : List.Forall₂ (fun F k ↦ Placed F k) Rows.layerJobCodes ks) (h0 : s0.pc = Kraken.label! ProverX64V3Clmul.KeccakGkr.Prove.proveLayerSym) (hr : Reaches s0 st)
    (h : Refused k s0 st) : Rows.LayerRefused k s0 st := by
  rcases h with h | ⟨calls, hc, h⟩
  · exact ⟨_, ⟨ks, hj, rfl⟩, h.withDisps rfl _⟩
  · exact ⟨calls, hc, .claim (List.mem_singleton_self _) (.refl _) h0 hr h⟩

/-- **One piece after the other**, each with the refused allocations as its other end. -/
theorem bindR {A B : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) (fun st ↦ A st ∨ Refused k s st) s)
    (h' : ∀ st, A st → Reaches s st → Eventually (step1 Host.exe) (fun st' ↦ B st' ∨ Refused k st st') st) : Eventually (step1 Host.exe) (fun st ↦ B st ∨ Refused k s st) s :=
  (eventually_reaches h).bind fun st ⟨h1, h2⟩ ↦ h1.elim (fun h1 ↦ (h' st h1 h2).mono fun _ h ↦ h.imp_right (reach_refused h2)) fun h ↦ .done _ (.inr h)

section
open ProverAsm.Contract.Prove.Cut (allocOf allocsOf sitesOf stageOf RefusedExit)

theorem mem_libs {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi : (i, some l) ∈ callsIn F 0 F.length) (hl : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (stageOf F k 0 F.length).libs :=
  List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), hi, rfl⟩, by show (allocOf.lookup l).map _ = _; rw [hl]; rfl⟩

theorem mem_subs {F : List Directive} {i : Nat} {l : Label} (hi : (i, some l) ∈ callsIn F 0 F.length) (hl : l ∉ stopEntries ∧ '@' ∉ l.toList) :
    SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort ∈ (stageOf F k 0 F.length).subs :=
  List.mem_map.mpr ⟨l, List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hi, rfl⟩, by simpa using hl⟩), rfl⟩

/-- **A refused allocation of the stage's own**: the call that returns to `e` came to its return `r` with a refusal, and the code went on to its exit. -/
theorem stop_lib {G : Stage} {f : Label} {e : Int64} {fails : BitVec 64 → Prop} (hm : (⟨f, e, fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ G.libs)
    {s c r st : MachineState} (h1 : Reaches s c) (h2 : c.pc = Kraken.label! f) (h3 : retOf c.data = e) (h4 : Reaches c r) (h5 : r.pc = retOf c.data)
    (h6 : rspOf r.data = rspOf c.data + 8#64) (h7 : fails (reg r.data .rax)) (h8 : Reaches r st) (h9 : RefusedExit st) : StageStop G s st :=
  .lib hm h9 ⟨c, r, ⟨h1, h2, h3⟩, h4, h5.trans h3, h6, h7, trivial, h8⟩

/-- **A refused allocation of a function that the code calls.** -/
theorem stop_sub {G : Stage} {l : Label} (hm : SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort ∈ G.subs)
    {s c st : MachineState} (h1 : Reaches s c) (h2 : c.pc = Kraken.label! l) (h3 : Reaches c st) (h4 : ProverX64V3Clmul.Runtime.AllocAbort st) : StageStop G s st :=
  .sub hm h1 h2 ⟨h3, h4⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.go
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.stop_lib
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.stop_sub
