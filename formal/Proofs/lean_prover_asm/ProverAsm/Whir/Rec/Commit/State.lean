module

public import ProverAsm.Whir.Rec.Commit.RoWalk
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Commit.Small
import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Heavy

/-!
# A level's next commitment: what a state on the way keeps

`Mid`: a state between the cut at directive 2456, memory `m1`, and the call of `grind`. The blocks `own1` held at the cut are still held, with their bytes; the frame is the same outside the ranges `L`.

- `Mid.leaf`: a walk. `Mid.quiet`: a call that only used its stack. `Mid.call`: a call into the runtime that frees none of `own1`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.TranscriptTier (LiveSwap)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The frame's bytes that the kit speaks of: the frame, the return address and one argument. -/
abbrev frN : Nat := recFrame + 8 + 8

/-- **A state on the way**, RSP `f` below the entry's: `own1` are the blocks held at the cut with memory `d1`, `own` those held now. -/
structure MidBase [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (d1 : DataMem) (own1 : List (BitVec 64 × Nat)) (f : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m
  frame : FrSame m0 recFrame frN L d1 m.dmem
  same : OwnSame own1 d1 m.dmem
  sub : ∀ b ∈ own1, b ∈ own

/-- **A state on the way at which the `ProverState`'s bytes are those of the cut.** -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (d1 : DataMem) (own1 : List (BitVec 64 × Nat)) (f : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (m : MachineData) : Prop extends MidBase rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m where
  state : ∀ q, InRange ps proverStateBytes q → m.dmem.get? q = d1.get? q

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 own own' old new : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L L' : List (Nat × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64}
  {st st' : MachineState} {ro : List (BitVec 64 × Nat)} {f : Nat} {m m' : MachineData} {G Gr : BitVec 64 → Prop}

local notation "Mid'" => Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
include H hAr

omit hAr in
/-- The `ProverState` is off the stack. -/
theorem ps_stk {q : BitVec 64} (hq : InRange ps proverStateBytes q) : ¬ scratchRet m0 S q := fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩

/-- **A walk.** -/
theorem Mid.leaf (h : Mid' recFrame σ' lines' own L st.data) (hS : recFrame + 8 ≤ S) (hA : Reads A recFrame 8 S m0 st.data.dmem g ro) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {f' o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hlim : frameLim recFrame lim = true) :
    Mid' f' σ' lines' own (L ++ frOf lim) st'.data := by
  obtain ⟨h1, h2, h3⟩ := ro_leaf H hAr hA h.kept (by decide) hS hl hsp ho hw hlim
  exact ⟨⟨h1, h.frame.trans h2, h.same.trans fun b hb q hq ↦ h3 q (h.kept.own_stk H (h.sub b hb) hq), h.sub⟩, fun q hq ↦ (h3 q (ps_stk H hq)).trans (h.state q hq)⟩

/-- **A call into the runtime**, entered with its return address pushed, that frees none of the cut's blocks. `L'`: the ranges of the frame that it is given. -/
theorem Mid.call (h : Mid' (recFrame + 8) σ' lines' own L m) (hSr : Sr + (recFrame + 8) ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false)
    (hlive : LiveSwap σ' σ'' old new) (hold : ∀ b ∈ old, b ∈ own ∨ b.2 = 0) (hold1 : ∀ b ∈ own1, b ∉ old)
    (hG : ∀ q, G q → (∃ o < frN, q = slot m0 recFrame o ∧ ∃ r ∈ L', r.1 ≤ o ∧ o < r.2 ∧ r.2 + 48 ≤ recFrame) ∨ InRegions old q) (hGo : ∀ q, G q → σ''.own q → InRegions old q) (hGr : ∀ q, Gr q → InRegions old q)
    (hnew : ∀ b ∈ new, b ∈ own ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q) (how : ∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) (hn : own'.Nodup)
    (hsub : ∀ b ∈ own1, b ∈ own') : Mid' recFrame σ'' lines' own' (L ++ L') m' := by
  have hr := H.rsp
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ recFrame + 8 := by decide
  have oldown : ∀ q, InRegions old q → InRegions own q := fun q ⟨b, hb, hq⟩ ↦ (hold b hb).elim (fun h ↦ ⟨b, h, hq⟩) fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _)
  have hmine : ∀ q, G q → Mine S ps own m0 q := fun q hq ↦ by
    rcases hG q hq with ⟨o, ho, rfl, r, -, h1, h2, h3⟩ | hq
    · have e := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho
      exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
    · exact .inr (.inr (oldown q hq))
  have hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 recFrame := by
    rw [hsp, h.kept.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  refine ⟨⟨h.kept.rtCall H h48 hSr hp hrsp hdf hlive hold hmine hGo hGr hnew how hn, h.frame.trans (frSame_rt H hAr h.kept hSr hp fun o ho hg ↦ ?_), h.same.trans ?_, hsub⟩, fun q hq ↦
    (ps_same_rt H h.kept (by decide) hSr hp (fun q hq hg ↦ ?_) _ (List.mem_singleton_self _) q hq).trans (h.state q hq)⟩
  · rcases hG _ hg with ⟨o', ho', he, r, hr', h1, h2, -⟩ | hq
    · have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho
      have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho'
      rw [he, e2] at e1
      obtain rfl : o = o' := by omega
      exact ⟨r, hr', h1, h2⟩
    · obtain ⟨b, hb, hin⟩ := oldown _ hq
      exact absurd hin fun hin ↦ by
        have hs := slot_cases H hAr (F := recFrame) (by omega) ho
        exact (h.kept.own_src hb hin).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩
  · refine ownSame_rt H h.kept h48 hSr hp h.sub fun b hb q hq hg ↦ ?_
    rcases hG q hg with ⟨o, ho, rfl, -⟩ | ⟨b', hb', hq'⟩
    · have hs := slot_cases H hAr (F := recFrame) (by omega) ho
      exact (h.kept.own_src (h.sub b hb) hq).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩
    · have hb2 : b' ∈ own := (hold b' hb').resolve_right fun h0 ↦ by rw [h0] at hq'; exact absurd hq' (Nat.not_lt_zero _)
      obtain rfl := live_eq h.kept.la (h.kept.own.live b (h.sub b hb)) (h.kept.own.live b' hb2) hq hq'
      exact hold1 b hb hb'
  · rcases hG q hg with ⟨o, ho, rfl, -⟩ | hq'
    · exact (slot_cases H hAr (F := recFrame) (by omega) ho).1.2.2 ⟨_, List.mem_cons_self, hq⟩
    · obtain ⟨b, hb, hin⟩ := oldown q hq'
      exact h.kept.own_ps H hb hin hq

/-- **A call that only used its stack.** -/
theorem Mid.quiet (h : Mid' (recFrame + 8) σ' lines' own L m) {n : Nat} (hn : n + (recFrame + 8) ≤ S) (hq : Quiet n m st') : Mid' recFrame σ' lines' own L st'.data := by
  have hr := H.rsp
  have h48 : 48 ≤ recFrame := by decide
  have hS : recFrame + 8 ≤ S := by omega
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 recFrame := by
    rw [hq.rsp, h.kept.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  refine ⟨⟨h.kept.walk H (by omega) hrsp hq.df hq.kept hq.same fun q hx ↦ h.kept.callee_mine H (by decide) hn hx, ?_, h.same.trans fun b hb q hx ↦ hq.same q fun hs ↦ ?_, h.sub⟩, fun q hx ↦
    (hq.same q fun hs ↦ ps_stk H hx (H.stkR.mpr (by have := (h.kept.callee_stk H hn).mp hs; omega))).trans (h.state q hx)⟩
  · have := h.frame.trans (L' := []) fun o ho _ ↦ hq.same _ (slot_scratch H hAr h.kept hn ho)
    rwa [List.append_nil] at this
  · have := (h.kept.callee_stk H hn).mp hs
    exact h.kept.own_stk H (h.sub b hb) hx (H.stkR.mpr (by omega))

end

end

end ProverAsm.Whir.Rec.Commit
