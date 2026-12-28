module

public import ProverX64V3Clmul.Execute.ExecOnce.CallObjs
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.Fmt0
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): clauses of `SegRunPre` at 1229 from the runtime and the frame

- `CallBlks`: the blocks of the walk's objects: `F` of the function's, `L` the caller's lanes' (at most one);
- `EntryLive`: what the entry gives of its live blocks: off the function's stack and the caller's `Vec<Lanes>`;
- a theorem for each clause, with its name: `rt_call`, `align_call`, `res_call`, `objsMapped_call`, `live_call`,
  `pos_call`, `disj_call`, `wGot_call`, `stackLive_call`, `planHead_call`;
- `wOwn_call`: the first two parts of `wOk`, and that what the run writes is in no other live block.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region BlocksLive InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr walkResBytes runBytes)
open ProverX64V3Clmul.Execute.WalkMem (memBytes WalkW walkFrame)

@[expose] public section

/-- **The blocks of the walk's objects**: `F` are among the function's blocks `B`, `L` are live blocks of the entry. -/
structure CallBlks (c : Call) (B F L : List Region) : Prop where
  sub : ∀ X ∈ F, X ∈ B
  ndF : F.Nodup
  lan : ∀ X ∈ L, X ∈ c.σ.live
  ndL : L.Nodup

/-- **The entry's live blocks** are off the function's stack and off the caller's `Vec<Lanes>`. -/
structure EntryLive (c : Call) : Prop where
  stack : StackOffLive c.σ (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8)
  vec : ∀ b ∈ c.σ.live, Apart b.1 b.2 c.vec 24

/-- The four objects that the run writes. -/
def callObjs (d : MachineData) : List Region :=
  [(reg d .rdi, walkResBytes), (reg d .rdx, memBytes), (reg d .rcx, runBytes), (reg d .r8, 24)]

end

public section

variable [Host] {c : Call} {d0 d : MachineData} {σ' : RtState} {B F L : List Region}

omit [Host] in
/-- A range off the stack is off the frame, as numbers: `r` the entry's RSP, `t` the stack's base, `b` the frame's. -/
private theorem nat_frame {x n r s f t b : Nat} (h : x + n ≤ t ∨ t + (s + f + 8) ≤ x) (ht : t = r - (s + f))
    (hb : b = r - f) (hr : s + f ≤ r) : x + n ≤ b ∨ b + (f + 8) ≤ x := by
  omega

omit [Host] in
private theorem nat_stack {r s f t : Nat} (ht : t = r - (s + f)) (hr : s + f ≤ r) (h8 : r + 8 ≤ 2 ^ 64) :
    t + (s + f + 8) ≤ 2 ^ 64 := by
  omega

omit [Host] in
private theorem nat_frame_noWrap {r s f b : Nat} (h1 : s + f ≤ r) (h2 : r + 8 ≤ 2 ^ 64) (h4 : b = r - f) :
    b + (f + 8) ≤ 2 ^ 64 := by
  omega

omit [Host] in
private theorem nat_noWrap {t s f : Nat} (h : t + (s + f + 8) ≤ 2 ^ 64) : t + (s + 8) ≤ 2 ^ 64 := by
  omega

/-- A block of the objects is live, data memory, not empty, and does not wrap around. -/
private theorem blk_live (hrt : c.fr.RtNow σ' B d) (hb : CallBlks c B F L) {X : Region} (hX : X ∈ F ++ L) :
    X ∈ σ'.live ∧ Mapped d.dmem X.1 X.2 ∧ NoWrap X.1 X.2 ∧ 0 < X.2 := by
  have h : X ∈ σ'.live := (hrt.live X).mpr ((List.mem_append.mp hX).imp (hb.sub X) (hb.lan X))
  have hm := hrt.at'.2.1.2.2 X h
  exact ⟨h, hm.1, hm.2.1, hm.2.2.2.2.1⟩

/-- **Every live block is off the function's stack.** -/
theorem live_stack (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) {X : Region} (hX : X ∈ σ'.live) :
    Apart X.1 X.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
  rcases (hrt.live X).mp hX with h | h
  · exact Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (rtNow_pos hrt h) fun i hi hs ↦
      he.ok.not_scratchRet_of_heapish (hrt.heapish h i hi) hs)
  · exact hE.stack X h

/-- Every live block is off the frame. -/
theorem live_frame (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) {X : Region} (hX : X ∈ σ'.live) :
    Apart X.1 X.2 c.fr.base (frameSize + 8) := by
  have h := live_stack he hE hrt hX
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  exact nat_frame h h3 h4 h1

/-- Every live block is off the caller's `Vec<Lanes>`. -/
theorem live_vec (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) {X : Region} (hX : X ∈ σ'.live) :
    Apart X.1 X.2 c.vec 24 := by
  rcases (hrt.live X).mp hX with h | h
  · exact Fr.apart_of_heapish (rtNow_pos hrt h) (by decide) (hrt.heapish h) (he.ok.clean_of_area he.vec)
  · exact hE.vec X h

/-- The windows of the objects in the frame. -/
private theorem objs_win (hd : SegIn c d0 d) {X : Region} (hX : X ∈ callObjs d) :
    (∃ o n, 8 ≤ o ∧ 0 < n ∧ o + n ≤ frameSize + 8 ∧ X = (c.fr.base + BitVec.ofNat 64 o, n)) ∨ X = (c.vec, 24) := by
  unfold callObjs at hX
  rw [hd.rdi, hd.rdx, hd.rcx, hd.r8] at hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact .inl ⟨216, 104, by decide, by decide, by decide, rfl⟩
  · exact .inl ⟨1496, 768, by decide, by decide, by decide, rfl⟩
  · exact .inl ⟨808, 288, by decide, by decide, by decide, rfl⟩
  · exact .inr rfl

/-- An object of the run: data memory that does not wrap, off the GOT slots, off every live block; none of its bytes the
runtime's or of the call's stack. -/
private theorem objs_safe (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) {X : Region}
    (hX : X ∈ callObjs d) : NoWrap X.1 X.2 ∧ Mapped d.dmem X.1 X.2 ∧ GotApart X.1 X.2 ∧
      (∀ a, InRange X.1 X.2 a → ¬ σ'.own a ∧ ¬ scratchRet d c.S a) ∧ ∀ b ∈ σ'.live, Apart b.1 b.2 X.1 X.2 := by
  rcases objs_win hd hX with ⟨o, n, h1, h2, h3, rfl⟩ | rfl
  · obtain ⟨a1, a2, a3, a4⟩ := win_safe he hrt hd.rsp hd.keeps h1 h2 h3
    refine ⟨a1, a2, a3, a4, fun b hb ↦ ?_⟩
    have h := live_frame he hE hrt hb
    have hF : frameSize = 2896 := rfl
    have ho := frame_off he (o := o) (by omega)
    unfold Apart at h ⊢
    dsimp only
    rw [ho]
    omega
  · have hcl := he.ok.clean_of_area he.vec
    refine ⟨he.vec.2.1, he.vec.mapped hd.keeps, he.vecGot, fun a ha ↦ ?_, fun b hb ↦ live_vec he hE hrt hb⟩
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr ha
    exact ⟨Fr.not_own_clean hrt.own hcl hi, ((readOk_area he hd.rsp hd.keeps he.vec (Nat.le_refl _)).2.2 i hi).2.1⟩

/-! ## The clauses -/

theorem rt_call (he : Entry c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) {S : Nat} (hS : S + segRunFrame = c.S) :
    RtPre c.rt (S + segRunFrame) σ' d := by
  rw [hS]
  exact he.ok.rtPre_call hrt hd.rsp hd.keeps

theorem align_call (he : Entry c) (hd : SegIn c d0 d) : (rspOf d).toNat % 16 = 8 := by
  obtain ⟨h1, -, h4, -⟩ := stack_facts he
  have hF : frameSize = 2896 := rfl
  have := he.align
  rw [hd.rsp, h4]
  omega

theorem res_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) :
    Mapped d.dmem (reg d .rdi) walkResBytes :=
  (objs_safe he hE hrt hd (X := (reg d .rdi, walkResBytes)) List.mem_cons_self).2.1

theorem objsMapped_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) :
    Mapped d.dmem (reg d .rdx) memBytes ∧ Mapped d.dmem (reg d .rcx) runBytes ∧ Mapped d.dmem (reg d .r8) 24 :=
  ⟨(objs_safe he hE hrt hd (X := (reg d .rdx, memBytes)) (by simp [callObjs])).2.1,
    (objs_safe he hE hrt hd (X := (reg d .rcx, runBytes)) (by simp [callObjs])).2.1,
    (objs_safe he hE hrt hd (X := (reg d .r8, 24)) (by simp [callObjs])).2.1⟩

theorem live_call (hrt : c.fr.RtNow σ' B d) (hb : CallBlks c B F L) : BlocksLive σ' d.dmem (F ++ L) := fun _ hX ↦
  let h := blk_live hrt hb hX
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem pos_call (hrt : c.fr.RtNow σ' B d) (hb : CallBlks c B F L) : ∀ b ∈ F ++ L, 0 < b.2 := fun _ hX ↦
  (blk_live hrt hb hX).2.2.2

/-- The objects' blocks are distinct: a block of the function's is no live block of the entry. -/
private theorem blks_nodup (he : Entry c) (hrt : c.fr.RtNow σ' B d) (hb : CallBlks c B F L) : (F ++ L).Nodup := by
  refine List.nodup_append.mpr ⟨hb.ndF, hb.ndL, fun X hX Y hY e ↦ ?_⟩
  subst e
  have hpos := rtNow_pos hrt (hb.sub X hX)
  have hlv := hb.lan X hY
  have hla := he.ok.2.2.1
  rcases hrt.heapish (hb.sub X hX) 0 hpos with h | h
  · exact hla.1 X hlv 0 hpos h
  · have hm := (hla.2.2 X hlv).1 0 hpos
    have h' : c.m0.dmem.get? (X.1 + BitVec.ofNat 64 0) = none := Option.isNone_iff_eq_none.mp h
    rw [h'] at hm
    cases hm

theorem disj_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) : ProverAsm.Statement.TranscriptTier.Disjoint (callObjs d ++ (F ++ L)) := by
  refine ⟨fun X hX ↦ ?_, List.pairwise_append.mpr ⟨?_, ?_, fun X hX Y hY ↦ ?_⟩⟩
  · exact (List.mem_append.mp hX).elim (fun h ↦ (objs_safe he hE hrt hd h).1) fun h ↦ (blk_live hrt hb h).2.2.1
  · have hv := he.ok.area_frame he.vec
    have hF : frameSize = 2896 := rfl
    have hv' : Apart c.fr.base (frameSize + 8) c.vec 24 := hv
    have o1 := frame_off he (o := 216) (by decide)
    have o2 := frame_off he (o := 1496) (by decide)
    have o3 := frame_off he (o := 808) (by decide)
    unfold callObjs
    rw [hd.rdi, hd.rdx, hd.rcx, hd.r8]
    have e1 : c.fr.base + 216#64 = c.fr.base + BitVec.ofNat 64 216 := rfl
    have w1 : walkResBytes = 104 := rfl
    have w2 : memBytes = 768 := rfl
    have w3 : runBytes = 288 := rfl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_imp_iff, implies_true, List.Pairwise.nil, and_true]
    unfold Apart at hv' ⊢
    rw [e1, o1, o2, o3, w1, w2, w3]
    omega
  · refine (blks_nodup he hrt hb).pairwise_of_forall_ne fun X hX Y hY hne ↦ ?_
    exact ProverAsm.Runtime.pairwise_of_mem (fun x y h ↦ by unfold Apart at h ⊢; omega) hrt.at'.2.1.2.1
      (blk_live hrt hb hX).1 (blk_live hrt hb hY).1 hne
  · exact Apart.symm' ((objs_safe he hE hrt hd hX).2.2.2.2 Y (blk_live hrt hb hY).1)

/-- **What the run writes** is none of the runtime's, off the call's stack, and in no live block but its own. -/
theorem wOwn_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) : ∀ p, WalkW d (F ++ L) p → ¬ σ'.own p ∧ ¬ scratchRet d c.S p ∧
      ∀ b ∈ σ'.live, b ∉ F ++ L → ¬ InRange b.1 b.2 p := by
  rintro p ⟨X, hX, hin⟩
  rcases List.mem_append.mp hX with h | h
  · obtain ⟨h1, -, -, h4, h5⟩ := objs_safe he hE hrt hd h
    refine ⟨(h4 p hin).1, (h4 p hin).2, fun b hbl _ hq ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact Apart.not_inRange (Apart.symm' (h5 b hbl)) h1 (hrt.at'.2.1.2.2 b hbl).2.1 hi hq
  · obtain ⟨h1, -, h3, -⟩ := blk_live hrt hb h
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    refine ⟨hrt.at'.2.1.1 X h1 i hi, fun hs ↦ ?_, fun b hbl hnb hq ↦ ?_⟩
    · have hst := live_stack he hE hrt h1
      have hsub := he.ok.scratch_sub hd.rsp hs
      obtain ⟨g1, g2, g3, -⟩ := he.ok.rsp_toNat
      have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := nat_stack g3 g1 g2
      exact Apart.not_inRange hst h3 hnw hi hsub
    · have hne : X ≠ b := fun e ↦ hnb (e ▸ h)
      exact Apart.not_inRange (ProverAsm.Runtime.pairwise_of_mem (fun x y h ↦ by unfold Apart at h ⊢; omega)
        hrt.at'.2.1.2.1 h1 hbl hne) h3 (hrt.at'.2.1.2.2 b hbl).2.1 hi hq

theorem wGot_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW d (F ++ L) (gotAddr l + BitVec.ofNat 64 i) := by
  rintro l hl i hi ⟨X, hX, hin⟩
  rcases List.mem_append.mp hX with h | h
  · exact (objs_safe he hE hrt hd h).2.2.1 l hl i hi hin
  · exact hrt.at'.2.2.2.1 X (blk_live hrt hb h).1 l hl i hi hin

theorem stackLive_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) {S : Nat}
    (hS : S + segRunFrame = c.S) :
    StackOffLive σ' (rspOf d - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) := fun X hX ↦ by
  have h := live_stack he hE hrt hX
  have hsb : rspOf d - BitVec.ofNat 64 (S + segRunFrame) = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := by
    rw [hS, hd.rsp]
    exact he.ok.base_sub
  rw [hsb, hS]
  unfold Apart at h ⊢
  omega

theorem planHead_call (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) : ∀ p, InRange (reg d .rsi) 8 p → ¬ σ'.own p ∧ ¬ InRegions (F ++ L) p ∧
      (d.dmem.get? p).isSome ∧ ¬ scratchRet d c.S p := by
  rw [hd.rsi]
  intro p hp
  obtain ⟨h1, h2, -, h4⟩ := win_safe he hrt hd.rsp hd.keeps (o := 600) (n := 8) (by decide) (by decide) (by decide)
  have hp' : InRange (c.fr.base + BitVec.ofNat 64 600) 8 p := hp
  refine ⟨(h4 p hp').1, fun ⟨X, hX, hin⟩ ↦ ?_, ?_, (h4 p hp').2⟩
  · obtain ⟨g1, -, g3, -⟩ := blk_live hrt hb hX
    have hap := live_frame he hE hrt g1
    have ho := frame_off he (o := 600) (by decide)
    have hap' : Apart X.1 X.2 (c.fr.base + BitVec.ofNat 64 600) 8 := by
      have hF : frameSize = 2896 := rfl
      unfold Apart at hap ⊢
      rw [ho]
      omega
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact Apart.not_inRange hap' g3 h1 hi hp'
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp'
    exact h2 i hi

/-- The call's stack does not wrap around. -/
theorem call_noWrap (he : Entry c) (hd : SegIn c d0 d) {n : Nat} (hn : n = c.S) :
    NoWrap (rspOf d - BitVec.ofNat 64 n) (n + 8) := by
  subst hn
  obtain ⟨h1, h2, h3, -⟩ := he.ok.rsp_toNat
  have hsb : rspOf d - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := by
    rw [hd.rsp]
    exact he.ok.base_sub
  rw [hsb]
  exact nat_noWrap (nat_stack h3 h1 h2)

/-! ## An area of the entry -/

/-- An area is off the call's stack. -/
theorem stack_area (he : Entry c) (hd : SegIn c d0 d) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) :
    Apart a n (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have h : Apart (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) a n := ha.2.2.1
  have hsb : rspOf d - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := by
    rw [hd.rsp]
    exact he.ok.base_sub
  rw [hsb]
  unfold Apart at h ⊢
  omega

/-- The frame does not wrap around. -/
theorem frame_noWrap (he : Entry c) : NoWrap c.fr.base (frameSize + 8) := by
  obtain ⟨h1, h2, -, h4⟩ := he.ok.rsp_toNat
  exact nat_frame_noWrap h1 h2 h4

/-- A byte of an area is none of the frame's. -/
theorem frame_area (he : Entry c) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) {p : BitVec 64}
    (hp : InRange a n p) : ¬ InRange c.fr.base (frameSize + 8) p := by
  obtain ⟨h1, -, h3, h4⟩ := he.ok.rsp_toNat
  have h : Apart a n c.fr.base (frameSize + 8) := nat_frame (Apart.symm' ha.2.2.1) h3 h4 h1
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
  exact Apart.not_inRange h ha.2.1 (frame_noWrap he) hi

/-- What the run writes: bytes of the frame, of the caller's `Vec<Lanes>`, or of the objects' blocks. -/
theorem walkW_cases (hd : SegIn c d0 d) {bl : List Region} {p : BitVec 64} (h : WalkW d bl p) :
    InRange c.fr.base (frameSize + 8) p ∨ InRange c.vec 24 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p := by
  obtain ⟨X, hX, hin⟩ := h
  rcases List.mem_append.mp hX with h | h
  · rcases objs_win hd h with ⟨o, n, -, -, h3, rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
      refine .inl ?_
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
    · exact .inr (.inl hin)
  · exact .inr (.inr ⟨X, h, hin⟩)

#guard_axioms disj_call
#guard_axioms wOwn_call
#guard_axioms planHead_call

end

end ProverX64V3Clmul.Execute.ExecOnce
