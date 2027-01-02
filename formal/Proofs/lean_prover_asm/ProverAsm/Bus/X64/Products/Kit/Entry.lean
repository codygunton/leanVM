module

public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The entry of `prove_products_with`, for the kit

- `written g m0`: the regions that the body writes and no call takes: the result, the three `Leaves`, the `ProverState` and the openings' blocks. `taken g`: the blocks that a call may take.
- `home_of`: `Home` from `ProductsCall`.
- `ro_of`: the read-only data of the function (`readOnly`): `IN_TASK`'s `tls_index`, the round constants, the constants.
- `BodyKept.start`: what a cut keeps after the first writes to the frame.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText

@[expose] public section

/-- **The regions that the body writes and that no call takes.** -/
def written (g : ProductsArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, productsBytes), (reg m0 .rsi, 3 * leavesBytes), (reg m0 .rdx, TranscriptTier.psSize)] ++ (g.ps.heap.openings.block TranscriptTier.vecSize ++ g.ps.heap.slots.flatMap (·.block 1))

/-- **The blocks that a call may take**: the leaves' and the proof's. -/
abbrev taken (g : ProductsArgs) : List (BitVec 64 × Nat) := g.taken ++ g.ps.proofBlock

/-- **The read-only data that the function and its callees read**: the `tls_index` of `IN_TASK`, the round constants, the constants. -/
def readOnly [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m : MachineData} {q : BitVec 64}

omit [Host] in
/-- The regions of the contract are these, in another order. -/
theorem written_perm : (written g m0 ++ taken g).Perm (g.regions m0) := by
  unfold written taken ProductsArgs.regions PsArgs.regions TranscriptTier.PsHeap.blocks PsArgs.proofBlock
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

omit [Host] in
theorem written_mem {r : BitVec 64 × Nat} : r ∈ written g m0 ++ taken g ↔ r ∈ g.regions m0 := written_perm.mem_iff

omit [Host] in
theorem written_iff : InRegions (written g m0 ++ taken g) q ↔ InRegions (g.regions m0) q := exists_congr fun _ ↦ and_congr_left fun _ ↦ written_mem

variable (hC : ProductsCall rt S σ T pool wp tb cell sc g m0)
include hC

/-- The regions, the `IN_TASK` byte, its `tls_index` and the round constants. -/
theorem call_regions : Regions σ m0 S (g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) := by
  have h := hC.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rwa [hC.tbs] at h

theorem apart_written : (written g m0 ++ taken g).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have h := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp (call_regions hC).2).1).1).1
  exact (written_perm.pairwise_iff fun h ↦ by unfold Apart at *; omega).mpr h

/-- **The entry**, for each step of the body. -/
theorem home_of (hS : 3184 ≤ S) : Home rt S σ T pool wp tb cell sc (taken g) (written g m0) (g.regions m0) m0 := by
  have hP := apart_written hC
  have hR := call_regions hC
  obtain ⟨hpre, htb, -, -, -, -, -⟩ := hC
  have hlm := leaves_mapped hpre
  obtain ⟨-, h16, hrt, hready, hres, hlv, hlt, -, ⟨hps, -, -⟩, ⟨-, htr⟩, -, -, -, -, hscr, hoffs, ⟨-, hw1, hw2, hshared, hro, hstart⟩, -, -, ht0, -⟩ := hpre
  rw [htb] at hscr hshared hro ht0
  have sub : ∀ {r}, r ∈ written g m0 ++ taken g → r ∈ g.regions m0 := written_mem.mp
  have hps' := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hps
  have hpl := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps
  have hcr : ∀ q, InRegions (sc.regions T ++ (written g m0 ++ taken g)) q → InRegions (sc.regions T ++ (g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata)) q := fun q ⟨r, hr, hin⟩ ↦ ⟨r, by
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (sub hr))))), hin⟩
  have hti : (tb + addrOf inTaskDtpoffLabel, 1) ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := by
    simp only [List.mem_append, List.mem_singleton, true_or, or_true]
  have hsub : ∀ r ∈ g.regions m0, r ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by simp [InRange]
  obtain ⟨hto, htw, -⟩ := hR.1 _ hti
  have htm : (m0.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome := by
    have := ht0.1 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hto' : ¬ σ.own (tb + addrOf inTaskDtpoffLabel) := by
    have := htw 0 Nat.one_pos
    rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hlt' : 2 ≤ T → ¬ LateMem σ T sc.tbs (tb + addrOf inTaskDtpoffLabel) := fun hT ↦ by
    rw [← htb]
    exact (hready.2.2.2.1 hT).1
  have hoff : ¬ InRegions (sc.regions T ++ (written g m0 ++ taken g)) (tb + addrOf inTaskDtpoffLabel) := fun ⟨r, hr, hin⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact hscr _ ⟨r, hr, hin⟩ ⟨_, hti, hself⟩
    · have h1 := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hR.2).1).1).2.2 r (sub hr) _ (List.mem_singleton_self _)
      exact not_both_of_apart h1 (hR.1 r (hsub r (sub hr))).1.1 hto.1 hin hself
  exact {
    rt := hrt
    room := hS
    align := h16
    ready := hready
    live := fun b hb ↦ (List.mem_append.mp hb).elim (hlt b) fun hb ↦ hpl b (List.mem_append_left _ (List.mem_append_left _ hb))
    written := fun q ↦ written_iff
    rwMap := fun r hr ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hres
        · exact hlm
        · exact hps' _ List.mem_cons_self
      · refine hps' r (List.mem_cons_of_mem _ ?_)
        unfold TranscriptTier.PsHeap.blocks
        rw [List.append_assoc]
        exact List.mem_append_right _ hr
    regs := fun r hr ↦ hR.1 r (hsub r (sub hr))
    apart := fun r hr b hb ↦ (List.pairwise_append.mp hP).2.2 r hr b hb
    scr := fun q hq ⟨r, hr, hin⟩ ↦ hscr q hq ⟨r, hsub r (sub hr), hin⟩
    scrStack := fun q ⟨r, hr, hin⟩ ↦ Fragment.not_scratchRet_of_offStack hrt.1 (hoffs r hr) hin
    shared := fun q hq ↦ ⟨(hshared q hq).1, (hshared q hq).2.1, fun h ↦ (hshared q hq).2.2.2 (hcr q h)⟩
    got := fun q hq ↦ (hshared q hq).2.2.1
    wraps := ⟨hw1, hw2⟩
    threadRo := fun hT q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hq
      refine ⟨h1, h2, h3, fun ⟨r, hr, hin⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ h4 ⟨r, hr, hin⟩) fun hr ↦ ?_⟩
      have hr' := sub hr
      have hn := (hR.1 r (hsub r hr')).1.1
      have h7 := h5 r (List.mem_append_left _ (hsub r hr')) hin
      rcases List.mem_append.mp h7 with h7 | h7
      · have h8 := hR.2
        rw [List.append_assoc] at h8
        have h9 := (List.pairwise_append.mp h8).2.2 r (List.mem_append_left _ hr') r h7
        exact not_both_of_apart h9 hn hn hin hin
      · exact htr q ⟨r, h7, hin⟩ ⟨r, hr', hin⟩
    start := hstart
    task0 := ht0
    taskMap := htm
    taskOwn := hto'
    taskOff := ⟨Fragment.not_scratchRet_of_offStack hrt.1 hto hself, hoff⟩
    taskPool := ⟨fun h ↦ (hshared _ (.inl (.inl h))).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ hti), hself⟩, hlt'⟩ }

/-- **The read-only data at the entry.** `hK`: the constants are none of the scratches' bytes and not `IN_TASK`. -/
theorem ro_of (hK : ScratchPre T sc (tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]) ∧ ¬ InRegions (tableRegions productsRodata) (tb + addrOf inTaskDtpoffLabel)) :
    RoAt S σ T pool wp tb cell sc (taken g) (written g m0) m0 readOnly := by
  have hR := call_regions hC
  have htb := hC.tbs
  obtain ⟨-, -, hrt, -, -, -, -, -, -, ⟨hT, htr⟩, -, -, hsafe, -, hscr, -, ⟨-, -, -, hshared, -, -⟩, -, -, -⟩ := hC.pre
  rw [htb] at hscr hshared
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by simp [InRange]
  have late : ∀ q, InRegions readOnly q → 2 ≤ T → ¬ LateMem σ T sc.tbs q := fun q ⟨r, hr, hin⟩ hT hx ↦ by
    have hw : WorkerMem σ wp T sc.tbs m0.dmem q := hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩
    refine (hshared q (.inr hw)).2.2.2 ⟨r, List.mem_append_right _ ?_, hin⟩
    unfold readOnly at hr
    simp only [List.mem_append] at hr ⊢
    exact hr.elim (fun hr ↦ .inl (hr.elim (fun hr ↦ .inl (.inr hr)) .inr)) .inr
  have sub : ∀ {r}, r ∈ written g m0 ++ taken g → r ∈ g.regions m0 := written_mem.mp
  have hfix : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)], r ∈ g.regions m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := fun r hr ↦ by
    rw [List.append_assoc]
    exact List.mem_append_right _ hr
  have hsf : ∀ r ∈ readOnly, Mapped m0.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T m0.dmem (r.1 + BitVec.ofNat 64 i) := fun r hr ↦ by
    refine hsafe r ?_
    unfold readOnly at hr
    unfold busShared
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  refine ⟨fun r hr ↦ (hsf r hr).1, fun r hr ↦ ?_, fun q hq ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hR.1 r (hfix r hr)).1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (hT t ht).2.2
  · have hl := late q hq
    obtain ⟨r, hr, hin⟩ := hq
    obtain ⟨h1, h2⟩ := (hsf r hr).2 _ hin
    rw [eq_add_off] at h1 h2
    refine ⟨h1, ?_, ⟨h2, hl⟩, ?_⟩
    · rintro ⟨r', hr', hin'⟩
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact hscr q ⟨r', hr', hin'⟩ ⟨r, hfix r hr, hin⟩
        · have hp := hR.2
          rw [List.append_assoc, List.append_assoc] at hp
          have h3 := (List.pairwise_append.mp hp).2.2 r' (sub hr') r (List.mem_append_right _ hr)
          exact not_both_of_apart h3 (hR.1 r' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (sub hr'))))).1.1 (hR.1 r (hfix r hr)).1.1 hin' hin
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact hK.1 q ⟨r', hr', hin'⟩ ⟨r, List.mem_append_left _ hr, hin⟩
        · exact htr q ⟨r, hr, hin⟩ ⟨r', sub hr', hin'⟩
    · rintro rfl
      rcases List.mem_append.mp hr with hr | hr
      · have hp := hR.2
        rw [List.append_assoc] at hp
        have h3 := (List.pairwise_append.mp hp).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) r hr
        exact not_both_of_apart h3 (hR.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))).1.1 (hR.1 r (hfix r hr)).1.1 hself hin
      · exact hK.2 ⟨r, hr, hin⟩

omit hC in
/-- **What a cut keeps after the first writes**: these are on the stack below the return address, with the registers to restore in their places. The held blocks are the caller's. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.start {blocks rw W : List (BitVec 64 × Nat)} {f : Nat} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    (hb : blocks.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hsp : rspOf m = rspOf m0 - BitVec.ofNat 64 f) (hdf : m.df = false) (hsv : Saved (rbpSlots m0) m0 m.dmem) (hk : Kept m0.dmem m.dmem)
    (hs : SameOutside m0.dmem m.dmem (scratch m0 S)) : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ sc.lines blocks m := by
  have h1 := H.rsp
  have up : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q hq ↦ stk_ret H hq
  have pool' : ∀ q, PoolReads pool wp T cell sc.tbs sc.off m0.dmem q → ¬ scratch m0 S q := fun q hq hx ↦ (H.poolByte (hq.elim .inl fun h ↦ .inr (.inr h))).1 (up q hx)
  have hid : ∀ q, IdMem T sc.tbs q → ¬ scratch m0 S q := fun q ⟨i, _, hi, hin⟩ hx ↦ (H.poolByte (.inr (.inl (.inl ⟨i, hi, .inr hin⟩)))).1 (up q hx)
  have hrt : ProverAsm.Runtime.RtAt rt σ m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ hk hs (fun q hq ↦ H.rt.2.2.2.1 q (up q hq))
    fun l hl i hi hq ↦ H.rt.2.2.2.2.2 l hl i hi (up _ hq)
  have offl : ∀ b ∈ blocks, b ∉ sc.blocks T := fun b hb hl ↦ by
    have hp := (H.rt.2.2.1.2.2 b (H.live b hb)).2.2.2.2.1
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hl
    have hq := inRange_self (a := b.1) hp
    exact H.scr b.1 (line_region (List.mem_range.mp hi) (he ▸ hq)) ⟨b, List.mem_append_right _ hb, hq⟩
  refine {
    rsp := hsp
    df := hdf
    saved := hsv
    ret := ?_
    run := (DispatchRt.of_agree hrt H.ready ⟨rfl, rfl⟩ (fun q _ hq ↦ hk q hq) (fun q hq _ ↦ hs q (pool' q hq)) rfl (fun q hq ↦ .inl hq) fun q hq ↦ hs q (hid q hq)).freed_mono fun _ h ↦ absurd h List.not_mem_nil
    inTask := H.task0.of_agree fun i hi ↦ hs _ fun hx ↦ ?_
    hole := HoleKept.of_sameOutside hs fun q hq ↦ (H.stk_rt (up q hq)).1
    mem := fun q hq ↦ hs q fun hx ↦ hq (.inl (.inl hx))
    kept := fun q _ hq ↦ hk q hq
    old := fun b hb _ ↦ .inl hb
    offLines := offl
    own := ⟨H.live, hb, fun b hb ↦ (H.regs b (List.mem_append_right _ hb)).1⟩ }
  · unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ hs _ fun hx ↦ by
      have := H.stk.mp hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega]
  · obtain rfl : i = 0 := by omega
    exact H.taskOff.1 (up _ (by simpa using hx))

end

end

#guard_axioms home_of
#guard_axioms ro_of
#guard_axioms BodyKept.start

end ProverAsm.Bus.X64.Products.Kit

