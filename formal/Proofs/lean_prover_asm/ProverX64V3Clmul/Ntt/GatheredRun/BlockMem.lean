module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockEnv
public import ProverX64V3Clmul.Ntt.GatheredRun.BlockRows
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: what its loop may change

- `Soft`: the bytes that one part of the loop changes: a set `U`, the stack below the frame, and slots of the frame.
- `Words`: words of the frame, by offset. `Words.soft`: they survive a change that is off their offsets.
- `InLoop.soft`: `InLoop` survives a change off the loop's words, where `U` is in the claim's rows or in the lines.
- `Here`: `InLoop`, with what changed since the loop's head: bytes of the claim's footprint only.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- **The bytes that a part of the loop changes**: `U`, the stack below the frame's offset 8, the slots `os`. -/
def Soft (m0 : MachineData) (N : Nat) (U : BitVec 64 → Prop) (os : List Nat) (q : BitVec 64) : Prop :=
  U q ∨ InRange (rspOf m0 - BitVec.ofNat 64 N) (N - 504) q ∨ ∃ o ∈ os, InRange (fr m0 o) 8 q

/-- The word at `w` is a word of the frame, off the slots `os`. -/
def offOk (os : List Nat) (w : Nat) : Bool :=
  decide (8 ≤ w) && decide (w + 8 ≤ 520) && os.all fun o => decide (o + 8 ≤ w) || decide (w + 8 ≤ o)

/-- The offsets of `loopWords`. -/
def loopOffs : List Nat :=
  [56, 72, 80, 104, 376, 392, 416, 424, 432, 440, 32, 152, 168, 64, 200, 216, 224, 464, 472, 480, 488, 496, 504]

/-- The slots `os` are off the loop's words, the stream byte and the return address. -/
def freeOk (os : List Nat) : Bool :=
  loopOffs.all (offOk os) && os.all fun o => decide (24 ≤ o) && decide (o + 8 ≤ 512)

/-- **Words of the frame**, by offset. -/
def Words (m0 : MachineData) (ws : List (Nat × BitVec 64)) (d : DataMem) : Prop :=
  ∀ w ∈ ws, WordAt d (fr m0 w.1) 8 w.2.toNat

/-- **In the claim's loop, at `d`**, from the memory `d0` at the loop's head. -/
structure Here [Kraken.Labels] (D : Disp) (y : GJob) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 d : DataMem) : Prop where
  loop : InLoop D y c m0 γ line len d
  kept : Kept d0 d
  same : SameOutside d0 d (jWr D True y.W c m0 γ)

end

public section

section
variable {m0 : MachineData} {N : Nat} {U : BitVec 64 → Prop} {os : List Nat} {d d' : DataMem}

/-- The frame from offset 8 on is above the stack that a callee uses. -/
theorem fr_low (h0 : StackOk m0 N) (hN : 512 ≤ N) {o : Nat} (h8 : 8 ≤ o) (ho : o < 520) :
    ¬ InRange (rspOf m0 - BitVec.ofNat 64 N) (N - 504) (fr m0 o) := by
  have e := fr_toNat h0 hN ho
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  intro hx
  have h3 := inRange_to e0 hx (by omega)
  omega

/-- A slot of the frame, by offsets. -/
theorem fr_slot (h0 : StackOk m0 N) (hN : 512 ≤ N) {o w : Nat} (hw : w + 8 ≤ 520) (ho : o < 520)
    (h : InRange (fr m0 w) 8 (fr m0 o)) : w ≤ o ∧ o < w + 8 := by
  have e := fr_toNat h0 hN ho
  have e' := fr_toNat h0 hN (o := w) (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e']; omega), e, e'] at h
  omega

/-- A soft byte is in `U` or on the claim's stack. -/
theorem Soft.stk (h0 : StackOk m0 N) (hN : 512 ≤ N) (hos : ∀ o ∈ os, o + 8 ≤ 520) {q : BitVec 64}
    (h : Soft m0 N U os q) : U q ∨ scratchRet m0 N q := by
  rcases h with h | h | ⟨o, ho, h⟩
  · exact .inl h
  · have hlt : (q - (rspOf m0 - BitVec.ofNat 64 N)).toNat < N - 504 := h
    exact .inr (show (q - (rspOf m0 - BitVec.ofNat 64 N)).toNat < N + 8 by omega)
  · have hlt : (q - fr m0 o).toNat < 8 := h
    have h8 := hos o ho
    rw [← BarFix.at_off (fr m0 o) q, fr_add]
    exact .inr (fr_stk h0 hN (by omega))

/-- **A byte of the frame off the slots** survives. -/
theorem soft_byte (h0 : StackOk m0 N) (hN : 512 ≤ N) (hs : SameOutside d d' (Soft m0 N U os))
    (hU : ∀ q, U q → ¬ scratchRet m0 N q) (hos : ∀ o ∈ os, o + 8 ≤ 520) {o : Nat} (h8 : 8 ≤ o) (ho : o < 520)
    (ha : ∀ w ∈ os, ¬ (w ≤ o ∧ o < w + 8)) : d'.get? (fr m0 o) = d.get? (fr m0 o) :=
  hs _ fun h => by
    rcases h with h | h | ⟨w, hw, h⟩
    · exact hU _ h (fr_stk h0 hN ho)
    · exact fr_low h0 hN h8 ho h
    · exact ha w hw (fr_slot h0 hN (hos w hw) ho h)

/-- **A word of the frame off the slots** survives. -/
theorem soft_word (h0 : StackOk m0 N) (hN : 512 ≤ N) (hs : SameOutside d d' (Soft m0 N U os))
    (hU : ∀ q, U q → ¬ scratchRet m0 N q) (hos : ∀ o ∈ os, o + 8 ≤ 520) {o v : Nat} (ho : offOk os o = true)
    (hw : WordAt d (fr m0 o) 8 v) : WordAt d' (fr m0 o) 8 v := by
  simp only [offOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at ho
  obtain ⟨⟨h1, h2⟩, h3⟩ := ho
  refine hw.of_agree fun i hi => ?_
  rw [fr_add]
  refine soft_byte h0 hN hs hU hos (by omega) (by omega) fun w hw' => ?_
  have := h3 w hw'
  omega

/-- **The words off the slots** survive. -/
theorem Words.soft {ws : List (Nat × BitVec 64)} (h : Words m0 ws d) (h0 : StackOk m0 N) (hN : 512 ≤ N)
    (hs : SameOutside d d' (Soft m0 N U os)) (hU : ∀ q, U q → ¬ scratchRet m0 N q) (hos : ∀ o ∈ os, o + 8 ≤ 520)
    (ho : (ws.map Prod.fst).all (offOk os) = true) : Words m0 ws d' := fun w hw =>
  soft_word h0 hN hs hU hos (List.all_eq_true.mp ho w.1 (List.mem_map_of_mem (f := Prod.fst) hw)) (h w hw)

/-- Two lists of words. -/
theorem Words.append {ws ws' : List (Nat × BitVec 64)} (h : Words m0 ws d) (h' : Words m0 ws' d) :
    Words m0 (ws ++ ws') d := fun w hw => (List.mem_append.mp hw).elim (h w) (h' w)

/-- A part of the words. -/
theorem Words.sub {ws ws' : List (Nat × BitVec 64)} (h : Words m0 ws d) (hs : ∀ w ∈ ws', w ∈ ws) :
    Words m0 ws' d := fun w hw => h w (hs w hw)

/-- A word, as a number. -/
theorem Words.nat {ws : List (Nat × BitVec 64)} (h : Words m0 ws d) {o v : Nat} (hw : (o, BitVec.ofNat 64 v) ∈ ws)
    (hv : v < 2 ^ 64) : WordAt d (fr m0 o) 8 v := by
  have e : WordAt d (fr m0 o) 8 (BitVec.ofNat 64 v).toNat := h (o, BitVec.ofNat 64 v) hw
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at e

end

theorem loopOffs_eq (y : GJob) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) :
    (loopWords y m0 cell line).map Prod.fst = loopOffs := rfl

section
variable [Host] {D : Disp} {y : GJob} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {len : Nat}
  {U : BitVec 64 → Prop} {os : List Nat} {d0 d d' : DataMem}

/-- The claim's stack has the frame. -/
theorem InLoop.stack (hG : GrowOk D y) (L : InLoop D y c m0 γ line len d) : StackOk m0 D.S ∧ 512 ≤ D.S := by
  have := hG.room
  exact ⟨L.pre.2.2.2.1, by omega⟩

/-- The claim's rows and the worker's lines are off its stack. -/
theorem InLoop.off (h : Site D y) (hco : ClaimOf D.T D.job.tasks c) (L : InLoop D y c m0 γ line len d) {q : BitVec 64}
    (hq : y.W c q ∨ InWords (γ.tok c.worker) q) : ¬ scratchRet m0 D.S q := fun hs => by
  have hl := LocalJob.scratch_local L.stk hco hs
  rcases hq with hq | hq
  · exact (h.use (.inr hq)).1 hl
  · exact h.ok.loc_src hl (src_iff.2 (L.rt q hq))

omit [Host] in
/-- The slots `os`, in the frame. -/
theorem free_le (hf : freeOk os = true) : ∀ o ∈ os, 24 ≤ o ∧ o + 8 ≤ 512 := fun o ho => by
  simp only [freeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  exact hf.2 o ho

/-- A soft byte is in the claim's footprint. -/
theorem InLoop.soft_wr (hG : GrowOk D y) (L : InLoop D y c m0 γ line len d)
    (hU : ∀ q, U q → y.W c q ∨ InWords (γ.tok c.worker) q) (hf : freeOk os = true) {q : BitVec 64}
    (hq : Soft m0 D.S U os q) : jWr D True y.W c m0 γ q := by
  obtain ⟨h0, hN⟩ := L.stack hG
  rcases hq.stk h0 hN (fun o ho => Nat.le_trans (free_le hf o ho).2 (by decide)) with hq | hq
  · rcases hU q hq with hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  · exact .inr (.inl hq)

/-- **`InLoop` survives a soft change** off the loop's words. -/
theorem InLoop.soft (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c)
    (L : InLoop D y c m0 γ line len d) (hU : ∀ q, U q → y.W c q ∨ InWords (γ.tok c.worker) q)
    (hf : freeOk os = true) (hk : Kept d d') (hs : SameOutside d d' (Soft m0 D.S U os)) :
    InLoop D y c m0 γ line len d' := by
  obtain ⟨h0, hN⟩ := L.stack hG
  have hos : ∀ o ∈ os, o + 8 ≤ 520 := fun o ho => Nat.le_trans (free_le hf o ho).2 (by decide)
  have hUs : ∀ q, U q → ¬ scratchRet m0 D.S q := fun q hq => L.off h hco (hU q hq)
  have hcase : ∀ q, Soft m0 D.S U os q → (y.W c q ∨ InWords (γ.tok c.worker) q) ∨ scratchRet m0 D.S q := fun q hq =>
    (hq.stk h0 hN hos).imp_left (hU q)
  -- the bytes that every claim reads
  have hR : ∀ q, y.R q → d'.get? q = d.get? q := fun q hq => hs q fun h' => by
    rcases hcase q h' with (h' | h') | h'
    · exact (h.winOff q h'.win).1 hq
    · exact (h.use (c := c) (.inl hq)).2.2.1 (L.rt q h')
    · exact (h.use (c := c) (.inl hq)).1 (LocalJob.scratch_local L.stk hco h')
  have hcell : ∀ q, InRange (cellOf D c) scratchCellBytes q → d'.get? q = d.get? q := fun q hq => hs q fun h' => by
    rcases hcase q h' with (h' | h') | h'
    · exact (h.use (.inr h')).2.2.2.2 _ hco.2.2 hq
    · exact h.ok.cell_src hco.2.2 hq (src_iff.2 (L.rt q h'))
    · exact h.ok.cell_loc hco.2.2 hq (LocalJob.scratch_local L.stk hco h')
  have hfree : ∀ o ∈ loopOffs, offOk os o = true := by
    simp only [freeOk, Bool.and_eq_true] at hf
    exact List.all_eq_true.mp hf.1
  have hbyte : ∀ o, 8 ≤ o → o < 520 → (o < 24 ∨ 512 ≤ o) → d'.get? (fr m0 o) = d.get? (fr m0 o) :=
    fun o h1 h2 h3 => soft_byte h0 hN hs hUs hos h1 h2 fun w hw => by
      have := free_le hf w hw
      omega
  refine ⟨L.pre, L.stk, fun q hq => (hR q hq).trans (L.read q hq), fun q hq => ⟨hk q (L.foot q hq).1, (L.foot q hq).2⟩,
    L.tok, L.rt, ⟨L.got.1.of_agree fun i hi => hR _ (.inr ⟨"memcpy", by decide, ProverAsm.Runtime.inRange_ofLt hi⟩),
      L.got.2⟩, L.enough, ⟨fun w hw => ?_, ?_, fun j hj => ?_⟩, ?_,
    L.inv.agree (fun q hq => hR q (.inl hq)) fun i hi => ?_, L.nonnull⟩
  · refine soft_word h0 hN hs hUs hos (hfree w.1 ?_) (L.loop.words w hw)
    rw [← loopOffs_eq y m0 (cellOf D c) line]
    exact List.mem_map_of_mem (f := Prod.fst) hw
  · exact (hbyte 23 (by decide) (by decide) (.inl (by decide))).trans L.loop.strm
  · have e := hbyte (512 + j) (by omega) (by omega) (.inr (by omega))
    rw [← fr_add, fr_top] at e
    exact e.trans (L.loop.ret j hj)
  · exact scratchF_congr L.scr hcell fun i hi => hk _ (L.scr.2.2.2.2.2.2.2.1 i hi)
  · exact hk _ (L.inv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi)

/-- **One part more of the loop.** -/
theorem Here.soft (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c)
    (H : Here D y c m0 γ line len d0 d) (hU : ∀ q, U q → y.W c q ∨ InWords (γ.tok c.worker) q)
    (hf : freeOk os = true) (hk : Kept d d') (hs : SameOutside d d' (Soft m0 D.S U os)) :
    Here D y c m0 γ line len d0 d' :=
  ⟨H.loop.soft h hG hco hU hf hk hs, fun q hq => hk q (H.kept q hq), fun q hq =>
    (hs q fun h' => hq (H.loop.soft_wr hG hU hf h')).trans (H.same q hq)⟩

/-- What a write-back changes beside the lines is soft: the callee's stack and the copy's slots. -/
theorem copy_soft (hG : GrowOk D y) (L : InLoop D y c m0 γ line len d) {q : BitVec 64}
    (hq : CopyMem (fr m0 0) D.rt.budget q) : Soft m0 D.S (fun _ => False) [24, 40, 48, 96, 120, 128, 136] q := by
  obtain ⟨h0, hN⟩ := L.stack hG
  have hroom := hG.room
  rcases hq with hq | ⟨o, ho, hq⟩
  · refine .inr (.inl ?_)
    have ez := fr0_toNat h0 hN
    have h1 := h0.1
    have hbud : D.rt.budget ≤ (fr m0 0).toNat ∧ D.rt.budget + 512 ≤ D.S ∧
        D.rt.budget + 8 + 504 ≤ D.rt.budget + 512 := by omega
    exact callee_low h0 ez hbud.2.1 (below_toNat hbud.1) hbud.2.2 hq
  · rw [fr_base] at hq
    exact .inr (.inr ⟨o, ho, hq⟩)

end

end

#guard_axioms InLoop.soft

end ProverX64V3Clmul.Ntt.GatheredRun
