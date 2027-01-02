module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Facts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.At
import ProverAsm.Heavy

/-!
# The position rounds of `prove_layer`: what the run has at each place of a round (x86-64)

`RS E v x g d`: the run's invariant with its blocks (the tables, the challenges, and those that the rounds do not touch), the tables and the challenges in memory, the ghosts that the rounds keep.

- `RS.next`: a place later, the tables and the challenges untouched;
- `Rx.Run.same_frame`, `Rx.Run.same_call`: a leaf, a callee leaves the blocks' bytes as they were.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks inRange_of_lt eq_add_of_inRange)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (rbpSlots)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.RowsSums (inG limb)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

variable [Kraken.Labels] {c : LCall} {x : Rx} {d d' : MachineData}

/-- A write to the frame leaves the run's blocks. -/
theorem Rx.Run.same_frame (he : LEntry c) (h : x.Run c d) (hs : SameOutside d.dmem d'.dmem (InRange c.l 74480)) {b : Region} (hb : b ∈ x.bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    d'.dmem.get? q = d.dmem.get? q := hs q fun hf ↦ (h.block_off he hb hq).1 (frame_ret he hf)

/-- The saved registers stay across a write to the frame and to the run's own bytes. -/
theorem Rx.Run.saved (he : LEntry c) (h : x.Run c d) (hv : Saved (rbpSlots c.m0) c.m0 d.dmem) {D : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem fun q ↦ InRange c.l 74480 q ∨ D q)
    (hD : ∀ q, D q → Ours c x.bl q) : Saved (rbpSlots c.m0) c.m0 d'.dmem := fun p hp ↦ by
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  refine words_of fun i hi ↦ ?_
  have hin : InRange c.base 48 (p.2 + BitVec.ofNat 64 i) := by
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
    show (_ - (_ - BitVec.ofNat 64 48)).toNat < 48
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> bv_omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
  have hsc : scratchRet c.m0 c.N (p.2 + BitVec.ofNat 64 i) := scratch_ret ((ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr (by omega))
  rw [hs _ fun hq ↦ ?_]
  · exact known_of (hv p hp) hi
  rcases hq with hq | hq
  · have := (he.stk_iff).mp (he.frameOk.1.frame_stk hq)
    have := he.l_ok.2.2.1
    omega
  · exact ours_stk he h (hD _ hq) hsc

theorem Rx.Run.block_ret (he : LEntry c) (h : x.Run c d) {b : Region} (hb : b ∈ x.bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬scratchRet c.m0 c.N q := (h.block_off he hb hq).1

/-- **The bytes of a block are bytes that a callee keeps.** -/
theorem Rx.Run.keepB (he : LEntry c) (h : x.Run c d) {b : Region} (hb : b ∈ x.bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Keep c x.σ d.dmem q := by
  have hl := (h.blocks b hb).1
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  exact ⟨(h.frame.2.2.1.2.2 b hl).1 i hi, fun ho ↦ h.live_off hl hq (.inl ho), fun hs ↦ (h.block_off he hb hq).1 (he.stk_ret hs)⟩

/-- … also where it takes the proof's block and writes the transcript. -/
theorem Rx.Run.keepP (he : LEntry c) (h : x.Run c d) {b : Region} (hb : b ∈ x.bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    KeepBut c x.σ d.dmem (InRegions (x.pv.block 1)) (InRange c.ps psSize) q :=
  have hp := (h.block_off he hb hq).2.1
  ⟨h.keepB he hb hq, fun ⟨b', hb', hq'⟩ ↦ hp (.inr ⟨b', List.mem_append_left _ (List.mem_append_left _ hb'), hq'⟩), fun hq' ↦ hp (.inl hq')⟩

end

namespace Round

@[expose] public section

/-- **What the rounds keep**: the other blocks `K` as in the memory `d0`, the ghosts `gS`, and `κ`. -/
structure RK where
  K : List Region
  d0 : DataMem
  gS : Nat → BitVec 64
  κ : E

/-- **The model's state in a round**: its number, the challenges, the tables, the transcript. -/
structure RV where
  n : Nat
  cs : List E
  t : Array LocalEntry
  sp : Sponge
  pf : List UInt8

/-- The ghosts that the rounds keep. -/
def stab (j : Nat) : Prop := j < 18 ∨ (20 ≤ j ∧ j < 54 ∧ j ≠ 39 ∧ j ≠ 42) ∨ (124 ≤ j ∧ j < 127)

/-- What the kept ghosts are. -/
structure GS (c : LCall) (E : RK) : Prop where
  ps : E.gS 24 = c.ps
  chal : E.gS 40 = 11#64
  kap : inG E.gS 8 = toF E.κ

/-- The tables' block at the ghosts `g`. -/
def tabB (g : Nat → BitVec 64) : Region := (g 54, 96 * (g 39).toNat)

/-- **At a place of a round.** -/
structure RS [Kraken.Labels] (c : LCall) (E : RK) (v : RV) (x : Rx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : x.Run c d
  df : d.df = false
  saved : Saved (rbpSlots c.m0) c.m0 d.dmem
  sp : x.sp = v.sp
  pf : x.pf = v.pf
  low : ∀ j, stab j → g j = E.gS j
  rnd : g 58 = BitVec.ofNat 64 v.n
  cap : v.t.size ≤ (g 39).toNat ∧ 0 < (g 39).toNat ∧ (g 39).toNat ≤ 4000
  bl : x.bl = tabB g :: (g 41, 264) :: E.K
  tab : TabAt d.dmem (g 54) v.t
  num : g 42 = BitVec.ofNat 64 v.cs.length ∧ v.cs.length ≤ 11
  chal : ∀ i < v.cs.length, ElemAt d.dmem (g 41 + BitVec.ofNat 64 (24 * i)) (v.cs.getD i 0)
  kept : ∀ b ∈ E.K, ∀ q, InRange b.1 b.2 q → d.dmem.get? q = E.d0.get? q

/-- **At the template `A` of a round**, with the facts `Q` of its own. -/
def RAt [Host] (k : Nat) (c : LCall) (E : RK) (v : RV) (A : Cut2) (Q : (Nat → BitVec 64) → Prop) (st : MachineState) : Prop :=
  ∃ x g, TAt k c A (fun g d ↦ RS c E v x g d ∧ Q g) g st

end

public section

variable [Kraken.Labels] {c : LCall} {E : RK} {v v' : RV} {x x' : Rx} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **A place later in the round**, no block changed. -/
theorem RS.next (h : RS c E v x g d) (hr : x'.Run c d') (hbl : x'.bl = x.bl) (hdf : d'.df = false) (hsv : Saved (rbpSlots c.m0) c.m0 d'.dmem) (hsp : x'.sp = v'.sp) (hpf : x'.pf = v'.pf) (hv : v'.n = v.n ∧ v'.cs = v.cs ∧ v'.t = v.t)
    (hs : ∀ b ∈ x.bl, ∀ q, InRange b.1 b.2 q → d'.dmem.get? q = d.dmem.get? q) (hg : ∀ j, (stab j ∨ j = 39 ∨ j = 42 ∨ j = 54 ∨ j = 58) → g' j = g j) : RS c E v' x' g' d' := by
  have g39 := hg 39 (by simp)
  have g41 := hg 41 (.inl (by unfold stab; decide))
  have g42 := hg 42 (by simp)
  have g54 := hg 54 (by simp)
  have g58 := hg 58 (by simp)
  have m0 : tabB g ∈ x.bl := by rw [h.bl]; exact List.mem_cons_self ..
  have m1 : (g 41, 264) ∈ x.bl := by rw [h.bl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨e1, e2, e3⟩ := hv
  refine ⟨hr, hdf, hsv, hsp, hpf, fun j hj ↦ (hg j (.inl hj)).trans (h.low j hj), by rw [g58, e1]; exact h.rnd, by rw [g39, e3]; exact h.cap, by rw [hbl, h.bl]; unfold tabB; rw [g39, g41, g54],
    ?_, by rw [g42, e2]; exact h.num, fun i hi ↦ ?_, fun b hb q hq ↦ (hs b (by rw [h.bl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) q hq).trans (h.kept b hb q hq)⟩
  · rw [g54, e3]
    exact h.tab.congr fun i hi ↦ hs _ m0 _ (inRange_of_lt _ (show i < 96 * (g 39).toNat from by have := h.cap.1; omega))
  · rw [e2] at hi ⊢
    rw [g41]
    refine ElemAt.congr (h.chal i hi) fun j hj ↦ hs _ m1 _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (show 24 * i + j < 264 from by have := h.num.2; omega)

/-- **Other ghosts at the same place**, the rounds' kept ones the same. -/
theorem RS.ghost (h : RS c E v x g d) (hg : ∀ j, (stab j ∨ j = 39 ∨ j = 42 ∨ j = 54 ∨ j = 58) → g' j = g j) : RS c E v x g' d :=
  h.next h.run rfl h.df h.saved h.sp h.pf ⟨rfl, rfl, rfl⟩ (fun _ _ _ _ ↦ rfl) hg

theorem RS.tabMem (h : RS c E v x g d) : tabB g ∈ x.bl := by rw [h.bl]; exact List.mem_cons_self ..

theorem RS.chalMem (h : RS c E v x g d) : (g 41, 264) ∈ x.bl := by rw [h.bl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

end

public section

variable [Host] {k : Nat} {c : LCall} {E : RK} {v v' : RV} {x x' : Rx} {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2} {S : SState} {P : (Nat → BitVec 64) → MachineData → Prop} {σ2 : RtState}

/-- The ghosts that `σ` and the results `res` leave, but `ex`. -/
@[expose] def lowOk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (ex : List Nat) : Bool :=
  (List.range 130).all fun j ↦ ex.contains j || (decide (sv σ j = .var j) && (res.find? fun q ↦ q.2 == j).isNone)

theorem gOf_low {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {ex : List Nat} (h : lowOk σ res ex = true) {j : Nat} {d d' : MachineData} (hj : j < 130) (hx : j ∉ ex) :
    gOf σ (A.envAt k g d) j = g j ∧ gC σ res [] (A.envAt k g d) d' j = g j := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, hx, false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  have e : gOf σ (A.envAt k g d) j = g j := by
    unfold gOf
    rw [this.1]
    rfl
  refine ⟨e, ?_⟩
  unfold gC
  rw [this.2]
  exact e

omit [Host] in
/-- The kept ghosts are below `130`. -/
theorem stab_lt {j : Nat} (h : stab j ∨ j = 39 ∨ j = 42 ∨ j = 54 ∨ j = 58) : j < 130 ∧ j ≠ 19 ∧ j ≠ 55 ∧ j ≠ 56 ∧ j ≠ 57 ∧ (j < 59 ∨ 124 ≤ j ∧ j < 127) := by
  unfold stab at h
  omega

/-- **The state after a step that changes only the frame.** -/
theorem RS.frame (he : LEntry c) (h : RS c E v x g st.data) (hk : Kept st.data.dmem st'.data.dmem) (hs : SameOutside st.data.dmem st'.data.dmem (InRange c.l 74480)) (hdf : st'.data.df = false) :
    RS c E v x g st'.data :=
  h.next (h.run.write he hk hs fun _ hq ↦ .inl (he.stk_scratch (he.frameOk.1.frame_stk hq))) rfl hdf (h.run.saved he h.saved (D := fun _ ↦ False) (hs.mono fun _ h ↦ .inl h) fun _ h ↦ h.elim) h.sp h.pf
    ⟨rfl, rfl, rfl⟩ (fun _ hb _ hq ↦ h.run.same_frame he hs hb hq) fun _ _ ↦ rfl

/-- **The state after a leaf that writes only the frame.** -/
theorem RS.leaf (he : LEntry c) (hA : TAt k c A P g st) (h : RS c E v x g st.data) (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (h0 : fr0 A = true)
    (hl : lim.all (fun q ↦ decide (q.1 = 0) && decide (q.2.2 ≤ 74480)) = true) (hw : writesWithin S lim = true) :
    RS c E v x g st'.data ∧ SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 74480 := fun q hq ↦ by simpa using List.all_eq_true.mp hl q hq
  obtain ⟨hR, hS, -, hdf⟩ := hA.leaf he h.run hm h0 (lim := lim) (List.all_eq_true.mpr fun q hq ↦ by simp [hl' q hq]) hw fun q ⟨w, hw, _⟩ ↦ by
    have := List.mem_filter.mp hw
    simp [(hl' w this.1).1] at this
  have hF : SameOutside st.data.dmem st'.data.dmem (InRange c.l 74480) := hS.mono fun q ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (A.regions g)[w.1]? = some (b, sz) := hb
    rw [(hl' w hw).1, reg0 hA.fixed h0] at hb
    cases hb
    have := (hl' w hw).2
    unfold InRange
    bv_omega
  exact ⟨h.next hR rfl (hdf.trans h.df) (h.run.saved he h.saved (D := fun _ ↦ False) (hF.mono fun _ h ↦ .inl h) fun _ h ↦ h.elim) h.sp h.pf ⟨rfl, rfl, rfl⟩
    (fun _ hb _ hq ↦ h.run.same_frame he hF hb hq) fun _ _ ↦ rfl, hS⟩

/-- A word of the frame that the leaf did not write. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.word (hA : TAt k c A P g st) (h0 : fr0 A = true) {lim : List (Nat × Nat × Nat)} (hs : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim)) {o : Nat} {w : Sym}
    (hw : (⟨0, o, 8, w⟩ : Write) ∈ A.words) (ho : o + 8 ≤ 74480) (hl : lim.all (fun q ↦ decide (q.1 = 0) && (decide (o + 8 ≤ q.2.1) || decide (q.2.2 ≤ o))) = true) :
    WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 (w.eval (A.envAt k g st.data)).toNat := words_of fun i hi ↦ by
  have hk := hA.m.known _ hw i hi
  rw [show (A.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed h0)] at hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine (hs _ fun ⟨q, hq, b, sz, hb, q1, q2⟩ ↦ ?_).trans hk
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
  have hb : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [this.1, reg0 hA.fixed h0] at hb
  cases hb
  bv_omega

/-- **The ghost of a word of the frame is the word.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.ghost (hA : TAt k c A P g st) (h0 : fr0 A = true) {o j : Nat} (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ A.words) {w : BitVec 64}
    (h : WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 w.toNat) : g j = w := by
  refine word_ghost (fun i hi ↦ ?_) h
  have := hA.m.known _ hw i hi
  rw [show (A.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed h0)] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem gC_nil (A : Cut2) (g : Nat → BitVec 64) (d d' : MachineData) : gC [] [] [] (A.envAt k g d) d' = g := funext fun _ ↦ rfl

/-- A ghost address of the frame, as a leaf leaves it in a register. -/
theorem TAt.ptr0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {S1 : SState} {st' : MachineState} (hA : TAt k c A P g st) (h0 : fr0 A = true)
    (hm : Match (A.envAt k g st.data) S1 st'.data) {r : Reg64} {o : Nat} (hs : S1.reg r = some (.ptr 0 (.ofNat o))) : reg st'.data r = c.l + BitVec.ofNat 64 o := by
  refine (hm.regs r _ hs).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [show (A.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed h0), BitVec.ofInt_natCast]

omit [Host] in
/-- An element from its three words. -/
theorem elem_words {d : DataMem} {p : BitVec 64} {y : LeanVM.Parameters.E} {w : Nat → BitVec 64} (hw : ∀ i < 3, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (w i).toNat) (hy : ∀ i < 3, w i = limb (toF y) i) :
    ElemAt d p y := elemAt_iff.mpr fun i hi o ho ↦ by
  have := known_of (hw i hi) ho
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hy i hi] at this
  exact this

/-- **A word that a leaf wrote.** -/
theorem TAt.wrote (hm : Match (A.envAt k g st.data) S st'.data) {r o n : Nat} {b : BitVec 64} {w : Sym} (hb : (A.regions g)[r]? = some (b, n)) (ho : o + 8 ≤ n)
    (hw : ProverX64V3Clmul.Runtime.wroteAt r o 8 w S.mem = true) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (w.eval (A.envAt k g st.data)).toNat :=
  ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))

/-- RSP at a callee's entry. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.rsp8 (hA : TAt k c A P g st) (h0 : fr0 A = true) (hm : Match (A.envAt k g st.data) S st'.data) (hs : S.reg .rsp = some (.ptr 0 8)) : rspOf st'.data = c.l + 8#64 := by
  refine (hm.regs .rsp _ hs).trans ?_
  show (A.envAt k g st.data).base 0 + 8#64 = _
  rw [show (A.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed h0)]

/-- **The state after a callee** that took `G` and wrote `D`, none of them in a block of the run. -/
theorem RS.call (he : LEntry c) (h : RS c E v x g st.data) (hR : x'.Run c st'.data) (hbl : x'.bl = x.bl) (hsp : x'.sp = v'.sp) (hpf : x'.pf = v'.pf) (hv : v'.n = v.n ∧ v'.cs = v.cs ∧ v'.t = v.t)
    {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} (L : LSt c.dc 16 (KeepBut c x.σ st.data.dmem G D) dr st.data σ2 st'.data)
    (hG : ∀ q, G q ∨ D q → ¬scratchRet c.m0 c.N q) (hk : ∀ b ∈ x.bl, ∀ q, InRange b.1 b.2 q → KeepBut c x.σ st.data.dmem G D q) : RS c E v' x' g st'.data :=
  h.next hR hbl L.df (saved_keep he h.run h.saved L hG) hsp hpf hv (fun b hb q hq ↦ (L.keep q (hk b hb q hq)).1) fun _ _ ↦ rfl

end

end Round

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows
