module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.KeepsBy
public import ProverAsm.Bus.X64.BodyKit.Transcript
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# `open` takes the waiting challenge (x86-64)

Before each draw the code sets the tag of the transcript's waiting challenge to `0` and looks at the tag that was there. If a challenge waits, the draw is that challenge, which the code copies. Else it calls `duplex`.

- `takenSp`: the sponge with no challenge waiting; `tagOf`: the tag;
- `ORun.clear`: the run after the write of the tag;
- `AtL.tag`: the two instructions, at a place;
- `ORun.ps_reg`, `ORun.ps_tag`, `ORun.ps_ground`: the transcript's record as a region of a walk, its tag and the challenge that waits;
- `sampled_some`, `sampled_taken`: what the draw is, by either way.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr FsAt)
open ProverAsm.Statement.Transcript (sampled)
open NativeProver.Transcript (stateBytes_ground sampled_ground)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open ProverX64V3Clmul.KeccakGkr.ProveLayer (keepsBy keepsBy_none keepR keepR_get)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The sponge with no challenge waiting. -/
def takenSp (s : Sponge) : Sponge := { s with ground := none }

/-- The tag of the waiting challenge. -/
def tagOf (s : Sponge) : Nat := if s.ground.isSome then 1 else 0

/-- The registers but RSP and RAX. -/
def noRax : List Reg64 := [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The leaf of the tag's two instructions, at `j`. `R0` has the transcript's address. -/
def okTag (R0 : Reg64) (j : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at j) && writesIn [1] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR (noRax.filter (· ≠ R0)) lf.S && decide (lf.S.reg R0 = some (.ptr 1 0)) &&
    decide (lf.S.reg .rax = some (.var 0)) && wroteAt 1 0 8 (.lit 0) lf.S.mem && keepsBy 1 288 [(0, 8)] lf.S.mem

end

public section

theorem taken_ground (s : Sponge) : (takenSp s).ground = none := rfl

theorem sampled_some {s : Sponge} {x : E} (h : s.ground = some x) : sampled s = (x, takenSp s) := sampled_ground h

theorem taken_none {s : Sponge} (h : s.ground = none) : takenSp s = s := by cases s; cases h; rfl

/-- **The state after a write of its tag `0`**, its other bytes kept. -/
theorem fsAt_clear {d d' : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (h0 : WordAt d' a 8 0) (hk : ∀ i, 8 ≤ i → i < 240 → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    FsAt d' a (takenSp s) := by
  have hz : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    rw [ProverX64V3Clmul.Hints.get?_of_wordAt h0 hi]
    interval_cases i <;> rfl
  cases hg : s.ground with
  | none => rw [taken_none hg]; exact ProverAsm.Transcript.X64Tier.FsAt.retag h hg hz hk
  | some x =>
    obtain ⟨B, hB, hat⟩ := h
    have hl := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    obtain ⟨-, -, h3⟩ := stateBytes_ground hB hg
    rw [sampled_some hg] at h3
    have hw : LeanVM.Protocol.KeccakHash.wordBytes (0 : UInt64) = List.replicate 8 0 := by decide
    rw [hw] at h3
    refine ⟨_, h3, fun i hi ↦ ?_⟩
    have hi' : i < 240 := by simp only [List.length_append, List.length_replicate, List.length_drop, hl] at hi; omega
    by_cases h8 : i < 8
    · rw [hz i h8, List.getElem_append_left (by simpa using h8), List.getElem_replicate]
    · rw [hk i (by omega) hi', hat i (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_drop]
      congr 2
      omega

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- **The run after the write of the tag.** -/
theorem ORun.clear (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (InRange c.ps 8)) (h0 : WordAt d'.dmem c.ps 8 0) :
    ORun c lines bl (takenSp sp') pf' pv σc d' := by
  have hn := he.psNoWrap
  have hP := h.ps
  have hdj := (List.pairwise_cons.mp hP.2.2.2.2.2.2.2).1
  have tail : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 288 → ∀ q, InRange (c.ps + BitVec.ofNat 64 o) n q → ¬InRange c.ps 8 q := fun {o n} h8 hle q hq hin ↦ by
    unfold InRange at hq hin
    unfold NoWrap at hn
    have : psSize = 288 := rfl
    bv_omega
  have blk : ∀ b ∈ (hT c pv).blocks, ∀ q, InRange b.1 b.2 q → ¬InRange c.ps 8 q := fun b hb q hq hin ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj b hb) hn (hP.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb)) hq (Nat.lt_of_lt_of_le hin (show 8 ≤ psSize by decide))
  have inp : ∀ b ∈ pv.block 1, b ∈ (hT c pv).blocks := fun b hb ↦ by unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_left _ hb
  have ino : ∀ b ∈ ProverAsm.Bus.X64.BodyKit.openBlocks c.h, b ∈ (hT c pv).blocks := fun b hb ↦ by unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb
  refine h.writePs he hk hs (fun p hp ↦ .inr (.inr (.inl (Nat.lt_of_lt_of_le hp (by decide))))) ?_
  refine ProverAsm.Bus.X64.BodyKit.ps_put (h := hT c pv) hP (fsAt_clear hP.1 h0 fun i h1 h2 ↦ hs _ (tail (n := 1) h1 (by omega) _ (by unfold InRange; simp)))
    (ProverAsm.Transcript.X64Tier.BytesVecAt.keep_rt hP.2.1 hs (fun i hi ↦ tail (o := 240) (n := 24) (by decide) (by decide) _ (inRange_of_lt _ hi)) fun b hb i hi ↦ blk b (inp b hb) _ (inRange_of_lt _ hi))
    (fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live hP b (ino b hb)) ?_ hP.2.2.2.2.2.2
  rintro q (hq | ⟨b, hb, hq⟩)
  · exact hs q (tail (by decide) (by decide) q hq)
  · exact hs q (blk b (ino b hb) q hq)

/-- The transcript's record as a region of a walk. -/
theorem ORun.ps_reg (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) : Reg1 c.dc d (c.ps, 288) :=
  ⟨by show 0 < 288; decide, fun i hi ↦ by
      have hin : InRange c.ps psSize (c.ps + BitVec.ofNat 64 i) := inRange_of_lt _ hi
      have := h.fix_off he (.inr (.inl (.inl hin)))
      refine Classical.byContradiction fun hn ↦ this (.inr ?_)
      cases hq' : d.dmem.get? (c.ps + BitVec.ofNat 64 i) <;> simp_all,
    he.psNoWrap, fun q hq hin ↦ (he.psOff q (.inl hq)).1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

/-- The tag, as a word. -/
theorem ORun.ps_tag (h : ORun c lines bl sp' pf' pv σc d) : WordAt d.dmem c.ps 8 (tagOf sp') := by
  cases hg : sp'.ground with
  | none =>
    rw [show tagOf sp' = 0 by simp [tagOf, hg]]
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [ProverAsm.Transcript.X64Tier.FsAt.tag_zero h.ps.1 hg i hi]
    interval_cases i <;> rfl
  | some x =>
    rw [show tagOf sp' = 1 by simp [tagOf, hg]]
    obtain ⟨B, hB, hat⟩ := h.ps.1
    have hl := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    have h1 := (stateBytes_ground hB hg).1
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [hat i (by omega)]
    have e := congrArg (fun L ↦ L[i]?) h1
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_eq_getElem (show i < B.length by omega)] at e
    rw [e]
    interval_cases i <;> rfl

/-- The challenge that waits. -/
theorem ORun.ps_ground (h : ORun c lines bl sp' pf' pv σc d) {x : E} (hg : sp'.ground = some x) : BytesAt d.dmem (c.ps + 8#64) x.toBytes := by
  obtain ⟨B, hB, hat⟩ := h.ps.1
  have hl := ProverAsm.Transcript.X64Tier.stateBytes_length hB
  have h1 := (stateBytes_ground hB hg).2.1
  rw [sampled_some hg] at h1
  intro i hi
  have hi' : i < 24 := hi
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, hat (8 + i) (by omega)]
  have e := congrArg (fun L ↦ L[i]?) h1
  simp only [List.getElem?_take, hi', ite_true, List.getElem?_drop, List.getElem?_eq_getElem (show 8 + i < B.length by omega), List.getElem?_eq_getElem hi] at e
  exact e

end

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i j : Nat} {st : MachineState}

/-- **The code takes the tag**: RAX has it, and it is `0` in memory. `R0` has the transcript's address. -/
theorem AtL.tag {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) {R0 : Reg64} (hR0 : R0 ∈ noRax) (hb : reg st.data R0 = c.ps)
    (hw : ∃ lv, run code jt cuts i (vS [288] [] [(.rsp, .ptr 0 16), (R0, .ptr 1 0)] [⟨1, 0, 8, .var 0⟩]) = some lv ∧ lv.all (okTag R0 j) = true)
    {R : MachineState → Prop} (cont : ∀ st', AtL k c lines bl (takenSp sp') pf' pv σc j st' → reg st'.data .rax = BitVec.ofNat 64 (tagOf sp') → (∀ r ∈ noRax, reg st'.data r = reg st.data r) →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) (InRange c.ps 8)) [(0, 16)] st.data σc st'.data → Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have L := H.run.lst he H.rsp H.df
  have htag : tagOf sp' < 2 ^ 64 := by unfold tagOf; split <;> decide
  let env := VEnv st.data c.dc [(c.ps, 288)] [] (fun _ ↦ BitVec.ofNat 64 (tagOf sp')) 0
  have e1 : env.regions[1]? = some (c.ps, 288) := rfl
  have hwf : env.WFRo := L.wfV (fun e he' ↦ by rw [List.mem_singleton.mp he']; exact H.run.ps_reg he) fun i j a b hi hj hne _ ↦ by
    have hi' := (List.getElem?_eq_some_iff.mp hi).1
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_singleton] at hi' hj'
    omega
  have hm : Match env (vS [288] [] [(.rsp, .ptr 0 16), (R0, .ptr 1 0)] [⟨1, 0, 8, .var 0⟩]) st.data := by
    refine vS_match ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact H.rsp
      · exact hb.trans (BitVec.add_zero _).symm
    · rw [List.mem_singleton.mp hw]
      show WordAt st.data.dmem (c.ps + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (tagOf sp')).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact H.run.ps_tag
  obtain ⟨lv, hw, hall⟩ := hw
  have hev : Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st := by
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) H.pc hm fun lf hlf st' h' ↦ .done _ ⟨lf, hlf, h'⟩
    have := List.all_eq_true.mp hall lf hlf
    simp only [okTag, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1]; trivial
  refine (eventually_reaches hev).bind fun st' ⟨⟨lf, hlf, hm1, _, hpc1⟩, hre⟩ ↦ ?_
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okTag, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hl
  rw [h1] at hpc1
  have hk : Kept st.data.dmem st'.data.dmem := hm1.kept_ro hwf
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.ps 8) := fun q hq ↦ by
    by_cases hq' : InRange c.ps 288 q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'
      have hj8 : ¬j < 8 := fun h ↦ hq (inRange_of_lt _ h)
      have := hm1.mem 1 c.ps 288 e1 j hj
      unfold memByte at this
      rw [keepsBy_none h8 hj (by simp only [List.mem_singleton, forall_eq]; omega)] at this
      exact this
    · exact get?_of_unwritten hm1 hwf h2 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton.mp hr, e1] at hb
        cases hb
        exact hq' hin
  have h0 : WordAt st'.data.dmem c.ps 8 0 := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write e1 (by decide) (wroteAt_get h7))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hin : ∀ q, InRange c.ps 8 q → InRange c.ps psSize q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hrun := H.run.clear he hk hs h0
  have hps : ∀ q, InRange c.ps 8 q → ¬Born σc st.data.dmem q ∧ ¬scratchRet c.m0 c.N q := fun q hq ↦ ⟨H.run.fix_off he (.inr (.inl (.inl (hin q hq)))), (he.psOff q (.inl (hin q hq))).1⟩
  have L1 : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) (InRange c.ps 8)) [(0, 16)] st.data σc st'.data := by
    refine (L.sub (X' := KeepBut c σc st.data.dmem (fun _ ↦ False) (InRange c.ps 8)) fun q hq ↦ hq.1).writesD (D := InRange c.ps 8) (fun _ h ↦ h) ((hm1.regs .rsp _ h3).trans rfl) (hm1.df.trans H.df) hk
      (fun q hq ↦ hs q fun h ↦ hq (.inr h)) (fun q hq ↦ ⟨fun hX ↦ hX.2.2 hq, fun hs ↦ (hps q hq).2 (he.stk_ret hs), fun ho ↦ (hps q hq).1 (.inl ho), fun l hl i hi hin' ↦ ?_, ?_⟩) fun j hj _ ↦
        hs _ fun h ↦ (hps _ h).2 (he.stk_ret (he.frameOk.1.frame_stk (inRange_of_lt _ hj)))
    · obtain ⟨-, -, g3, -⟩ := H.run.got_off he hl hi
      have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin'; bv_omega
      rw [e] at g3
      exact g3 (hin q hq)
    · refine Classical.byContradiction fun hn ↦ (hps q hq).1 (.inr ?_)
      cases hq' : st.data.dmem.get? q <;> simp_all
  refine cont st' ⟨⟨L1.rsp, L1.df, saved_keep he H.run H.saved L1 fun q hq ↦ (hps q (hq.resolve_left id)).2, hrun⟩, hpc1⟩ (hm1.regs .rax _ h6) (fun r hr ↦ ?_) L1 hre
  by_cases hrb : r = R0
  · subst hrb
    exact (hm1.regs r _ h5).trans ((BitVec.add_zero _).trans hb.symm)
  · exact keepR_get h4 hm1 (m := st.data) (fun _ ↦ rfl) r (List.mem_filter.mpr ⟨hr, by simpa using hrb⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtL.tag
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.ps_ground
