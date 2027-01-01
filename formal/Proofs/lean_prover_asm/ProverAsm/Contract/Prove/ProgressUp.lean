module

public import ProverAsm.Runtime.Mono
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Layout.X64.Build.Callees
public import Bridge.ProverAsm.Statement.RawVec
import ProverAsm.Heavy

/-!
# Three callees' contracts of the build at a larger stack budget (x86-64)

`contracts_up` has the C library's contracts. Here are the contracts of three functions of the prover that the build
calls: `__rust_alloc`, the growth of the `Vec` of pairs and `block_lanes_into`. The build's walk takes one budget for all of them,
and a caller can have each at its own.
-/

namespace ProverAsm.Contract.Prove.Progress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr stackRegion Moved Region)
open ProverAsm.Statement.RawVec ProverAsm.Contract.Layout
open ProverAsm.Layout.X64.Build (ReserveS BlockLanesS)

public section

section
variable {m : MachineData} {S S' n : Nat} {a : BitVec 64}

theorem stack_toNat (h : n ≤ (rspOf m).toNat) : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
  bv_omega

theorem apart_down (hs : StackOk m S') (hle : S ≤ S') (h : Apart a n (rspOf m - BitVec.ofNat 64 S') (S' + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
  have h1 := hs.1
  unfold Apart at h ⊢
  rw [stack_toNat h1] at h
  rw [stack_toNat (Nat.le_trans hle h1)]
  omega

/-- A byte of a region apart from the stack is not the stack's. -/
theorem not_scratchRet_of_apart (hs : StackOk m S)
    (h : Apart (rspOf m - BitVec.ofNat 64 S) (S + 8) a n) (hw : NoWrap a n) {q : BitVec 64} (hq : InRange a n q) :
    ¬ scratchRet m S q := by
  have e := stack_toNat hs.1
  have h2 := hs.2.1
  have h1 := hs.1
  unfold scratchRet
  unfold Apart at h
  unfold NoWrap at hw
  unfold InRange at hq ⊢
  generalize rspOf m - BitVec.ofNat 64 S = b at *
  generalize (rspOf m).toNat = r at *
  bv_omega

/-- A region with no byte of the stack is apart from it. -/
theorem apart_of_not_scratchRet (hs : StackOk m S) (hn : 0 < n)
    (h : ∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) :
    Apart (rspOf m - BitVec.ofNat 64 S) (S + 8) a n := by
  have e := stack_toNat hs.1
  have h2 := hs.2.1
  have h1 := hs.1
  unfold scratchRet InRange at h
  unfold Apart
  generalize rspOf m - BitVec.ofNat 64 S = b at *
  generalize (rspOf m).toNat = r at *
  rcases Nat.le_total b.toNat a.toNat with hb | hb
  · have := h 0 hn
    bv_omega
  · by_cases hi : b.toNat - a.toNat < n
    · have := h _ hi
      bv_omega
    · omega

end

section
variable [Kraken.Labels] {σ σ' : RtState} {m m' : MachineData} {S S' : Nat}

theorem regions_down {rs : List (BitVec 64 × Nat)} (hs : StackOk m S') (hle : S ≤ S') (h : Regions σ m S' rs) :
    Regions σ m S rs :=
  ⟨fun r hr ↦ let ⟨⟨nw, ap⟩, o, g⟩ := h.1 r hr; ⟨⟨nw, apart_down hs hle ap⟩, o, g⟩, h.2⟩

theorem tablesAt_down {ts : List (Label × List UInt8)} (hs : StackOk m S') (hle : S ≤ S') (h : TablesAt m S' ts) :
    TablesAt m S ts :=
  fun t ht ↦ let ⟨d, mp, nw, ap⟩ := h t ht; ⟨d, mp, nw, apart_down hs hle ap⟩

end

section
variable {m m' : MachineData} {S S' : Nat} {r : Region} {bs bs' : List Region}

theorem disjoint_down (hs : StackOk m S') (hle : S ≤ S')
    (h : TranscriptTier.Disjoint (r :: stackRegion m S' :: bs)) :
    TranscriptTier.Disjoint (r :: stackRegion m S :: bs) := by
  obtain ⟨nw, pw⟩ := h
  rw [List.pairwise_cons, List.pairwise_cons] at pw
  obtain ⟨p1, p2, p3⟩ := pw
  refine ⟨fun x hx ↦ ?_, List.pairwise_cons.2 ⟨fun x hx ↦ ?_, List.pairwise_cons.2 ⟨fun x hx ↦ ?_, p3⟩⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact nw _ List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · have h1 := hs.1
      have h2 := hs.2.1
      change (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64
      rw [stack_toNat (Nat.le_trans hle h1)]
      omega
    · exact nw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact apart_down hs hle (p1 _ List.mem_cons_self)
    · exact p1 _ (List.mem_cons_of_mem _ hx)
  · exact Or.symm (apart_down hs hle (Or.symm (p2 x hx)))

/-- The larger stack is apart from the blocks after a call that moved them. -/
theorem disjoint_up {σ σ' : RtState} (hs : StackOk m S') (h0 : TranscriptTier.Disjoint (r :: stackRegion m S' :: bs))
    (h : TranscriptTier.Disjoint (r :: stackRegion m S :: bs')) (hmv : ProverAsm.Statement.TranscriptTier.Moved S' σ σ' m m' bs bs')
    (hpos : ∀ b ∈ bs', 0 < b.2) : TranscriptTier.Disjoint (r :: stackRegion m S' :: bs') := by
  obtain ⟨nw0, pw0⟩ := h0
  obtain ⟨nw, pw⟩ := h
  rw [List.pairwise_cons, List.pairwise_cons] at pw pw0
  obtain ⟨p1, -, p3⟩ := pw
  refine ⟨fun x hx ↦ ?_, List.pairwise_cons.2 ⟨fun x hx ↦ ?_, List.pairwise_cons.2 ⟨fun x hx ↦ ?_, p3⟩⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact nw _ List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · exact nw0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact nw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact pw0.1 _ List.mem_cons_self
    · exact p1 _ (List.mem_cons_of_mem _ hx)
  · rcases hmv with rfl | hmv
    · exact pw0.2.1 x hx
    · exact apart_of_not_scratchRet hs (hpos x hx) fun i hi ↦ ((hmv x hx).2.2 i hi).2.2

end

theorem block_pos {h : VecHdr} {size : Nat} (hz : 0 < size) : ∀ b ∈ h.block size, 0 < b.2 := by
  intro b hb
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · rename_i hne
    obtain rfl := List.mem_singleton.1 hb
    exact Nat.mul_pos hz (Nat.pos_of_ne_zero fun h0 ↦ hne (BitVec.eq_of_toNat_eq (by simpa using h0)))

variable [Host] {rt : Runtime} {S S' : Nat}

/-- **`__rust_alloc`'s contract at a larger budget.** -/
theorem rustAllocSpec_up (h : RustAllocSpec rt S) (hle : S ≤ S') : RustAllocSpec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ ↦ ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', al⟩, d⟩ ↦ ⟨⟨σ', Allocated.up hm.1 hle al⟩, d⟩

/-- **The contract of the pairs' growth at a larger budget.** -/
theorem _root_.ProverAsm.Layout.X64.Build.ReserveS.up {Stp : MachineState → Prop} (h : ReserveS Stp rt S) (hle : S ≤ S') : ReserveS Stp rt S' := by
  rintro σ v m ⟨⟨df, a, rv, le, bl0, ar, dj0, r⟩, hfit⟩
  refine (h σ v m ⟨⟨df, RtPre.down hle a, rv, le, bl0, ar, disjoint_down a.1 hle dj0, r⟩, hfit⟩).mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', v', p, rv, hP, lt, al, bl, hb, lv, mv, no, dj, hk, df⟩ := hq
  have hmv : ProverAsm.Statement.TranscriptTier.Moved S' σ σ' m st.data (v.block 24) (v'.block 24) :=
    mv.imp id fun hh b hb ↦ Handed.up a (fun q ⟨c, hc, hq⟩ ↦
      not_scratchRet_of_apart a.1 ((List.pairwise_cons.1 (List.pairwise_cons.1 dj0.2).2).1 c hc) (bl0 c hc).2.2 hq)
      (hh b hb)
  exact ⟨σ', v', RtPostRel.up a.1 hle p, rv, hP, lt, al, bl, hb, lv, hmv, no,
    disjoint_up a.1 dj0 dj hmv (block_pos (by decide)), hk, df⟩

/-- **`block_lanes_into`'s contract at a larger budget.** -/
theorem _root_.ProverAsm.Layout.X64.Build.BlockLanesS.up {Stp : MachineState → Prop} (h : BlockLanesS Stp rt S) (hle : S ≤ S') : BlockLanesS Stp rt S' :=
  fun σ depth m hm ↦ by
    obtain ⟨a, b, c, d, e, f, g, i, j, k, l, r⟩ := id hm
    refine (h σ depth m ⟨RtPre.down hle a, b, c, d, e, f, g, i, j, regions_down a.1 hle k, tablesAt_down a.1 hle l, r⟩).mono fun _ hst ↦ hst.imp_left
      fun ⟨h1, h2, σ', ptr, cap, p, ng, hk, lv, df, v, u, fr, w⟩ ↦
        ⟨h1, h2, σ', ptr, cap, RtPost.up hm.1.1 hle p, ng, hk, lv, df, v, u, ⟨Handed.up hm.1 (fun _ h ↦ h.elim) fr.1, fr.2⟩, w⟩

end

#guard_axioms rustAllocSpec_up
#guard_axioms ProverAsm.Layout.X64.Build.ReserveS.up
#guard_axioms ProverAsm.Layout.X64.Build.BlockLanesS.up

end ProverAsm.Contract.Prove.Progress
