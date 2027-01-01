module

public import ProverAsm.Whir.X64.PcsOpen.ToOpen
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Transcript.X64Tier.Draw

/-!
# `pcs::open`: the regions of the opening's arguments

`openArgs`: the arguments of the opening. Their regions are the caller's (`oldRs`), the `WhirConfig` in the frame with the read-only array of query counts, and the new blocks (`newRs`). `Ctx.regions`: they are regions for the
opening: pairwise apart, off its stack, none of the runtime's.

Two facts are premises. `Low`: no byte below the address 8 is data memory. The code gives a claim with an empty point the dangling pointer 8, and the opening's precondition asks that the region of no bytes there is apart
from each other region. And the point of the ring claim is not empty, as its pointer, too, would be any address.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- No byte below the address 8 is data memory: the first page is not mapped. -/
def Low (d : DataMem) : Prop := ∀ q : BitVec 64, q.toNat < 8 → (d.get? q).isNone

/-- The levels that `derive_config` gives. -/
def openLevels (a : PcsOpenArgs) : List Whir.Level := List.zipWith (fun (g : Nat × Nat) q ↦ ⟨g.1, g.2, q⟩) (Whir.ladderShape a.μ a.ρ) (slotOf a).2

/-- **The opening's arguments**, `ps` the copied claims with the out-of-domain one. -/
def openArgs [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (ps : List (BitVec 64 × StackPoint)) : OpenArgs where
  ps := a.ps
  sponge := a.sponge
  proof := a.proof
  openings := a.openings
  psBufs := a.psBufs
  μ := a.μ
  ρ := a.ρ
  levels := openLevels a
  stackVec := a.stackVec
  stackBuf := a.stackBuf
  stack := a.stack
  data := a.committed
  dataBufs := a.dataBufs
  config := arg m0 104
  configBufs := ⟨g 40, g 41, a.queryArray.1⟩
  claims := g 45
  claimPtrs := ps.map (·.1)
  rest := a.all
  ring := a.ring
  ringBufs := a.ringBufs
  layout := a.layout
  point := a.point
  slices := a.slices
  owned := a.owned

/-- The caller's regions among them, and the blocks. -/
def oldRs (a : PcsOpenArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.committed, proverDataBytes), (a.stackVec, 24), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++ a.owned ++ a.psBufs.blocks

/-- The configuration and the array of the query counts. -/
def fixRs [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) : List (BitVec 64 × Nat) := [(arg m0 104, whirConfigBytes), a.queryArray]

/-- The points, each with its bytes. -/
def ptRs (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × Nat) := ps.map fun p ↦ (p.1, 24 * p.2.lowPoint.length)

/-- The new regions: the claims, their points, and the configuration's rates and folds. -/
def newRs (a : PcsOpenArgs) (g : Nat → BitVec 64) (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × Nat) :=
  (g 45, 56 * (a.rest.length + 1)) :: (ptRs ps ++ [(g 40, 8 * (Whir.ladderShape a.μ a.ρ).length), (g 41, 8 * (Whir.ladderShape a.μ a.ρ).length)])

section
variable [Kraken.Labels] {a : PcsOpenArgs} {m0 : MachineData} {g : Nat → BitVec 64} {ps : List (BitVec 64 × StackPoint)}

omit [Kraken.Labels] in
theorem zip_points : ∀ {ps : List (BitVec 64 × StackPoint)} {cs : List ClaimDesc}, ps.map (·.2) = cs.map (pointOf a.μ) →
    (List.zip (ps.map (·.1)) cs).map (fun pc ↦ (pc.1, 24 * (pointOf a.μ pc.2).lowPoint.length)) = ptRs ps
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, c :: cs, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    simp only [List.map_cons, List.zip_cons_cons, ptRs]
    rw [← h1]
    exact congrArg (_ :: ·) (zip_points h2)

omit [Kraken.Labels] in
theorem levels_length (h : (Whir.ladderShape a.μ a.ρ).length = (slotOf a).2.length) : (openLevels a).length = (Whir.ladderShape a.μ a.ρ).length := by rw [openLevels, List.length_zipWith, h, Nat.min_self]

/-- **The opening's regions are these three lists**, in another order. -/
theorem open_perm (hps : ps.map (·.2) = a.all.map (pointOf a.μ)) (hsl : (Whir.ladderShape a.μ a.ρ).length = (slotOf a).2.length) :
    ((openArgs a m0 g ps).regions ++ (openArgs a m0 g ps).owned ++ (openArgs a m0 g ps).psBufs.blocks).Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps)) := by
  have e1 : (openArgs a m0 g ps).regions = [(a.ps, proverStateBytes), (a.stackVec, 24), (a.committed, proverDataBytes), (arg m0 104, whirConfigBytes), (g 45, 56 * (a.rest.length + 1)), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
      (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++ [(g 40, 8 * (Whir.ladderShape a.μ a.ρ).length), (g 41, 8 * (Whir.ladderShape a.μ a.ρ).length), a.queryArray] ++ ptRs ps := by
    unfold OpenArgs.regions ConfigBufs.regions
    simp only [openArgs]
    rw [zip_points hps, levels_length hsl, show a.all.length = a.rest.length + 1 by simp [PcsOpenArgs.all], show (a.queryArray.1, 8 * (Whir.ladderShape a.μ a.ρ).length) = a.queryArray by rw [hsl]; rfl]
  rw [e1]
  refine List.perm_iff_count.mpr fun x => ?_
  simp only [openArgs, oldRs, fixRs, newRs, List.count_append, List.count_cons, List.count_nil]
  omega

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}

omit [Kraken.Labels] in
theorem word_mapped {d : DataMem} {x : BitVec 64} {n : Nat} (h : UsizeAt d x n) : Mapped d x 8 := fun i hi => by
  have h' := h.2 i (by rw [NativeRustc.length_wordBytes]; exact hi)
  rw [show d.get? (x + BitVec.ofNat 64 i) = _ from h']; rfl

omit [Kraken.Labels] in
theorem mapped_append {d : DataMem} {x : BitVec 64} {n m : Nat} (h1 : Mapped d x n) (h2 : Mapped d (off x n) m) : Mapped d x (n + m) := fun i hi => by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

omit [Kraken.Labels] in
theorem bytes_mapped {d : DataMem} {x : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d x bs) (hn : bs.length = n) : Mapped d x n := fun i hi => by
  rw [show d.get? (x + BitVec.ofNat 64 i) = _ from h i (by omega)]; rfl

omit [Kraken.Labels] in
theorem vec_mapped {d : DataMem} {x p : BitVec 64} {n : Nat} (h : VecAt d x p n) : Mapped d x 24 := by
  obtain ⟨_, h0, h8, h16, -⟩ := h
  exact mapped_append (n := 16) (m := 8) (mapped_append (n := 8) (m := 8) (word_mapped h0) (word_mapped h8)) (word_mapped h16)

/-- **Each byte of the caller's regions that go on to the opening is data memory.** -/
theorem old_mapped (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) : ∀ r ∈ oldRs a, Mapped m0.dmem r.1 r.2 := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, h14, -, hcom, -, -, -, hsv, -, -, -, -, -, -, -, -, hring, -, -, -, -, -, ho, -, -, hpb, -⟩ := h
  have live : ∀ b ∈ σ0.live, Mapped m0.dmem b.1 b.2 := fun b hb => (h1.2.2.1.2.2 b hb).1
  obtain ⟨⟨bytes, hsb, hst⟩, hp, p1, p2, p3, -⟩ := h14
  obtain ⟨r1, r2, ⟨r3, r4⟩, r5, r6⟩ := hring
  intro r hr
  simp only [oldRs, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr | hr
  · have hv : Mapped m0.dmem (off a.ps 240) 24 := by
      obtain ⟨h0, h8, h16, -⟩ := hp
      exact mapped_append (n := 16) (m := 8) (mapped_append (n := 8) (m := 8) (word_mapped h0) (word_mapped h8)) (word_mapped h16)
    exact mapped_append (n := 280) (m := 8) (mapped_append (n := 272) (m := 8) (mapped_append (n := 264) (m := 8) (mapped_append (n := 240) (m := 24) (bytes_mapped hst (ProverAsm.Transcript.X64Tier.stateBytes_length hsb)) hv) (word_mapped p1)) (word_mapped p2)) (word_mapped p3)
  · exact fun i hi => hcom.1 i (Nat.lt_of_lt_of_le hi (show proverDataBytes ≤ committedBytes by decide))
  · exact vec_mapped hsv.1
  · exact mapped_append (n := 24) (m := 8) (vec_mapped r1) (word_mapped r2)
  · exact mapped_append (n := 24) (m := 24) (vec_mapped r3) (vec_mapped r5)
  · exact bytes_mapped r4.2 (es_length _)
  · exact bytes_mapped r6.2 (es_length _)
  · exact live _ (ho _ hr)
  · exact live _ (hpb _ hr)

/-! ## The regions as the opening asks for them -/

theorem pcs_regions (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) : Regions σ0 m0 S (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks) := (entryOf h).regs

omit [Kraken.Labels] in
/-- Each of these regions is the start of one of the caller's. -/
theorem old_caller : ∀ r ∈ oldRs a, ∃ r0 ∈ callerRs a, r.1 = r0.1 ∧ r.2 ≤ r0.2 := by
  intro r hr
  unfold callerRs PcsOpenArgs.regions
  simp only [oldRs, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr | hr
  · exact ⟨_, by simp, rfl, le_rfl⟩
  · exact ⟨(a.committed, committedBytes), by simp, rfl, show proverDataBytes ≤ committedBytes by decide⟩
  · exact ⟨(a.stackVec, 24), by simp, rfl, le_rfl⟩
  · exact ⟨(a.ring, ringOpenBytes), by simp, rfl, le_rfl⟩
  · exact ⟨(a.ringBufs.claims, ringClaimBytes), by simp, rfl, le_rfl⟩
  · exact ⟨(a.ringBufs.point, 24 * a.point.length), by simp, rfl, le_rfl⟩
  · exact ⟨(a.ringBufs.slices, 24 * a.slices.length), by simp, rfl, le_rfl⟩
  · exact ⟨r, by simp [hr], rfl, le_rfl⟩
  · exact ⟨r, by simp [hr], rfl, le_rfl⟩

omit [Kraken.Labels] in
theorem caller_mem {r : BitVec 64 × Nat} (h : r ∈ callerRs a) : r ∈ a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks := by
  simp only [callerRs, List.mem_append] at h ⊢; tauto

/-- A caller's region is apart from the old point's block. -/
theorem caller_apart (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) {r : BitVec 64 × Nat} (hr : r ∈ callerRs a) : Apart r.1 r.2 (a.oodBlock m0.dmem).1 (a.oodBlock m0.dmem).2 := by
  have h2 := (pcs_regions h).2
  rw [List.append_assoc, List.pairwise_append] at h2
  rcases List.mem_append.mp hr with hr | hr
  · exact h2.2.2 r hr _ (by simp)
  · exact flip ((List.pairwise_cons.mp h2.2.1).1 r hr)

omit [Kraken.Labels] in
theorem off_range {r : BitVec 64 × Nat} {b : BitVec 64} {n : Nat} (hw : NoWrap r.1 r.2) (hw' : NoWrap b n) (h : Apart r.1 r.2 b n) {i : Nat} (hi : i < r.2) : ¬ InRange b n (r.1 + BitVec.ofNat 64 i) :=
  fun h' => not_both_of_apart h hw hw' (inRange_lt hi) h'

theorem stack_wrap (hE : Entry rt S σ0 a m0) : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  have := stk hE
  unfold NoWrap
  rw [rsp_sub hE le_rfl]; omega

/-- **The bytes of the caller's regions stay.** -/
theorem old_still (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) {r : BitVec 64 × Nat} (hr : r ∈ oldRs a) {i : Nat} (hi : i < r.2) : Still S σ0 a m0 (r.1 + BitVec.ofNat 64 i) := by
  have hE := entryOf h
  obtain ⟨r0, h0, e1, h2⟩ := old_caller r hr
  obtain ⟨o1, o2, -⟩ := (pcs_regions h).1 r0 (caller_mem h0)
  have hn := ((pcs_regions h).1 (a.oodBlock m0.dmem) old_mem).1.1
  refine ⟨old_mapped h r hr i hi, ?_, ?_, ?_⟩ <;> rw [e1]
  · exact o2 i (by omega)
  · exact off_range o1.1 hn (caller_apart h h0) (by omega)
  · exact off_range o1.1 (stack_wrap hE) o1.2 (by omega)

/-- **A region that the run only reads**: it has a byte, is data memory and none of the runtime's, off the stack and apart from the caller's regions. -/
structure RoReg (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (t : BitVec 64 × Nat) : Prop where
  pos : 0 < t.2
  mapped : Mapped m0.dmem t.1 t.2
  own : ∀ i < t.2, ¬ σ0.own (t.1 + BitVec.ofNat 64 i)
  stack : OffStack m0 S t.1 t.2
  apart : ∀ r ∈ a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks, Apart t.1 t.2 r.1 r.2

theorem RoReg.still (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) {i : Nat} (hi : i < t.2) : Still S σ0 a m0 (t.1 + BitVec.ofNat 64 i) :=
  ⟨ht.mapped i hi, ht.own i hi, off_range ht.stack.1 ((pcs_regions h).1 (a.oodBlock m0.dmem) old_mem).1.1 (ht.apart _ old_mem) hi, off_range ht.stack.1 (stack_wrap (entryOf h)) ht.stack.2 hi⟩

omit [Kraken.Labels] in
theorem RoReg.apart_old {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) {r : BitVec 64 × Nat} (hr : r ∈ oldRs a) : Apart t.1 t.2 r.1 r.2 := by
  obtain ⟨r0, h0, e1, h2⟩ := old_caller r hr
  have := ht.apart r0 (caller_mem h0)
  unfold Apart at this ⊢
  rw [e1]; omega

/-- A new region: the start of a new block, or the region of no bytes at 8. -/
def NewReg (new : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := (0 < r.2 ∧ ∃ x ∈ new, r.1 = x.1 ∧ r.2 ≤ x.2) ∨ r = (8, 0)

/-- **A region of bytes that stay is apart from a new region**, if it starts not below 8. -/
theorem Ctx.still_apart (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hlow : Low m0.dmem) {t r : BitVec 64 × Nat} (ht0 : 0 < t.2) (ht : ∀ i < t.2, Still S σ0 a m0 (t.1 + BitVec.ofNat 64 i)) (hr : NewReg new r) : Apart t.1 t.2 r.1 r.2 := by
  rcases hr with ⟨h0, x, hx, e1, h2⟩ | rfl
  · exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Still S σ0 a m0) ht0 h0 ht fun i hi hs => C.not_new hs ⟨x, hx, by rw [e1]; exact inRange_lt (by omega)⟩
  · have h8 : ¬ t.1.toNat < 8 := fun h => by
      have h1 := (ht 0 ht0).mapped
      rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp (hlow _ h)] at h1; cases h1
    exact .inr (by show 8 + 0 ≤ _; omega)

theorem Ctx.stack_new (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hlow : Low m0.dmem) {r : BitVec 64 × Nat} (hr : NewReg new r) : OffStack m0 S r.1 r.2 := by
  have hE := entryOf C.entry.pre
  have hs := stk hE
  have e := rsp_sub hE (n := S) le_rfl
  rcases hr with ⟨h0, x, hx, e1, h2⟩ | rfl
  · have hw := (C.heap.rtAt.2.1.2.2 x (C.heap.mem_live hx)).2.1
    refine ⟨by unfold NoWrap at hw ⊢; rw [e1]; omega, flip (ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by omega) h0 (fun i hi => inRange_lt hi) fun i hi hq => ?_)⟩
    exact C.heap.st_off (stOk hE fun _ h => List.mem_singleton.mp h) hx (by rw [e1]; exact inRange_lt (by omega)) hq
  · refine ⟨by unfold NoWrap; decide, .inl ?_⟩
    have h8 : ¬ (rspOf m0 - BitVec.ofNat 64 S).toNat < 8 := fun h => by
      have h1 := hE.rtPre.1.2.2 0 (by omega)
      rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp (hlow _ h)] at h1; cases h1
    show 8 + 0 ≤ _; omega

/-- **Regions off the entry's stack are off the opening's.** -/
theorem off_open (hE : Entry rt S σ0 a m0) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) {b : BitVec 64} {n : Nat} (h : OffStack m0 S b n) : OffStack d (S - 352) b n := by
  have hs := stk hE
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have e1 := rsp_sub hE (n := S) le_rfl
  have e2 := rsp_sub hE hS
  have e3 : (rspOf m0 - BitVec.ofNat 64 352 - BitVec.ofNat 64 (S - 352)).toNat = (rspOf m0).toNat - S := by rw [sub_nat (by rw [e2]; omega), e2]; omega
  unfold Apart at h2 ⊢
  rw [hrsp, e3]
  rw [e1] at h2
  omega

theorem scratch_open (hE : Entry rt S σ0 a m0) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) {q : BitVec 64} (h : scratchRet d (S - 352) q) : scratchRet m0 S q := by
  have hs := stk hE
  have e1 := rsp_sub hE hS
  have e3 : (rspOf m0 - BitVec.ofNat 64 352 - BitVec.ofNat 64 (S - 352)).toNat = (rspOf m0).toNat - S := by rw [sub_nat (by rw [e1]; omega), e1]; omega
  unfold scratchRet at h
  rw [hrsp, inRange_iff (by rw [e3]; omega), e3] at h
  exact (scr_iff hE).mpr (by omega)

/-- The configuration is on the entry's stack, above the opening's. -/
theorem conf_scr (hE : Entry rt S σ0 a m0) (hS : 352 ≤ S) {q : BitVec 64} (h : InRange (arg m0 104) whirConfigBytes q) : scratchRet m0 S q := by
  have hs := stk hE
  have e1 := rsp_sub hE hS
  have e2 : (arg m0 104).toNat = (rspOf m0).toNat - 352 + 104 := by rw [arg, off, toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  rw [inRange_iff (by rw [e2]; show _ + 64 ≤ _; omega), e2] at h
  have h2 : q.toNat < (rspOf m0).toNat - 352 + 104 + 64 := h.2
  exact (scr_iff hE).mpr (by omega)

/-- **The opening's regions are regions for the opening**, `RS` any order of the three lists. -/
theorem Ctx.regions (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hlow : Low m0.dmem) (hpt : 0 < a.point.length) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) {g : Nat → BitVec 64} {ps : List (BitVec 64 × StackPoint)}
    (hq : RoReg S σ0 a m0 a.queryArray) (hqg : GotApart a.queryArray.1 a.queryArray.2) (hnew : ∀ r ∈ newRs a g ps, NewReg new r) (hpw : (newRs a g ps).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    {RS : List (BitVec 64 × Nat)} (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps))) : Regions σ d (S - 352) RS := by
  have h := C.entry.pre
  have hE := entryOf h
  have hs := stk hE
  have e1 := rsp_sub hE hS
  have econf : (arg m0 104).toNat = (rspOf m0).toNat - 352 + 104 := by rw [arg, off, toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  -- the runtime has none of a region's bytes that stay
  have own : ∀ {r : BitVec 64 × Nat}, (∀ i < r.2, Still S σ0 a m0 (r.1 + BitVec.ofNat 64 i)) → ∀ i < r.2, ¬ σ.own (off r.1 i) := fun hr i hi => C.not_own (hr i hi)
  have olds : ∀ r ∈ oldRs a, 0 < r.2 := fun r hr => by
    have hlive : ∀ b ∈ σ0.live, 0 < b.2 := fun b hb => (h.1.2.2.1.2.2 b hb).2.2.2.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsl, -, -, ho, -, -, hpb, -⟩ := id h
    simp only [oldRs, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr | hr
    · exact (by decide : 0 < proverStateBytes)
    · exact (by decide : 0 < proverDataBytes)
    · exact (by decide : 0 < 24)
    · exact (by decide : 0 < ringOpenBytes)
    · exact (by decide : 0 < ringClaimBytes)
    · exact Nat.mul_pos (by decide) hpt
    · show 0 < 24 * a.slices.length; omega
    · exact hlive _ (ho _ hr)
    · exact hlive _ (hpb _ hr)
  have unary : ∀ r ∈ oldRs a ++ (fixRs a m0 ++ newRs a g ps), OffStack d (S - 352) r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r0, h0, e, h2⟩ := old_caller r hr
      obtain ⟨o1, -, o3⟩ := (pcs_regions h).1 r0 (caller_mem h0)
      refine ⟨off_open hE hS hrsp ⟨?_, ?_⟩, own fun i hi => old_still h hr hi, fun l hl i hi hin => o3 l hl i hi ?_⟩
      · have := o1.1; unfold NoWrap at this ⊢; rw [e]; omega
      · have := o1.2; unfold Apart at this ⊢; rw [e]; omega
      · unfold InRange at hin ⊢; rw [← e]; omega
    rcases List.mem_append.mp hr with hr | hr
    · simp only [fixRs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨⟨by unfold NoWrap; rw [econf]; show _ + 64 ≤ _; omega, .inr ?_⟩, fun i hi ho => ?_, fun l hl i hi hin => h.1.2.2.2.2.2 l hl i hi (conf_scr hE hS hin)⟩
        · have e3 : (rspOf m0 - BitVec.ofNat 64 352 - BitVec.ofNat 64 (S - 352)).toNat = (rspOf m0).toNat - S := by rw [sub_nat (by rw [e1]; omega), e1]; omega
          rw [hrsp, e3, econf]; omega
        · have hst := conf_scr hE hS (inRange_lt (a := arg m0 104) (n := whirConfigBytes) hi)
          exact (stOk hE (fun _ h => List.mem_singleton.mp h) _ hst).1 (C.heap.own _ ho)
      · exact ⟨off_open hE hS hrsp hq.stack, own fun i hi => hq.still h hi, hqg⟩
    · have hst := C.stack_new hlow (hnew r hr)
      refine ⟨off_open hE hS hrsp hst, ?_⟩
      rcases hnew r hr with ⟨h0, x, hx, e, h2⟩ | rfl
      · have hlive := C.heap.mem_live hx
        refine ⟨fun i hi => by rw [off, e]; exact C.heap.rtAt.2.1.1 x hlive i (by omega), fun l hl i hi hin => C.heap.rtAt.2.2.2.1 x hlive l hl i hi ?_⟩
        unfold InRange at hin ⊢; rw [← e]; omega
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ hin => absurd hin (Nat.not_lt_zero _)⟩
  refine ⟨fun r hr => unary r (hp.mem_iff.mp hr), (hp.pairwise_iff fun {x y} h => flip h).mpr ?_⟩
  have sep : ∀ r ∈ oldRs a, ∀ x ∈ newRs a g ps, Apart r.1 r.2 x.1 x.2 := fun r hr x hx => C.still_apart hlow (olds r hr) (fun i hi => old_still h hr hi) (hnew x hx)
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨?_, ⟨?_, hpw, fun r hr x hx => ?_⟩, fun r hr x hx => ?_⟩
  · -- the caller's regions among themselves
    have h2 := (pcs_regions h).2
    have h3 : ((a.ps, proverStateBytes) :: (a.committed, committedBytes) :: ([(a.stackVec, 24), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++ a.owned ++ a.psBufs.blocks)).Pairwise
        fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
      refine h2.sublist ?_
      rw [List.append_assoc (a.regions ++ a.owned)]
      refine List.Sublist.append (l₁ := [(a.ps, proverStateBytes), (a.committed, committedBytes), (a.stackVec, 24), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++ a.owned)
        (List.Sublist.append ?_ (List.Sublist.refl _)) (List.sublist_cons_self _ _)
      exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))))).trans (List.sublist_append_left _ _)
    obtain ⟨p1, h4⟩ := List.pairwise_cons.mp h3
    obtain ⟨p2, h5⟩ := List.pairwise_cons.mp h4
    have hle : proverDataBytes ≤ committedBytes := by decide
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => ?_, h5⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · have := p1 (a.committed, committedBytes) List.mem_cons_self
        unfold Apart at this ⊢; simp only at this ⊢; omega
      · exact p1 x (List.mem_cons_of_mem _ hx)
    · have := p2 x hx
      unfold Apart at this ⊢; simp only at this ⊢; omega
  · refine List.pairwise_pair.mpr (flip ?_)
    exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Still S σ0 a m0) hq.pos (show 0 < whirConfigBytes by decide) (fun i hi => hq.still h hi) fun i hi hst => hst.stack (conf_scr hE hS (inRange_lt hi))
  · simp only [fixRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hst := C.stack_new hlow (hnew x hx)
      rcases hnew x hx with ⟨h0, -⟩ | rfl
      · exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := scratchRet m0 S) (show 0 < whirConfigBytes by decide) h0 (fun i hi => conf_scr hE hS (inRange_lt hi)) fun i hi hq => off_range hst.1 (stack_wrap hE) hst.2 hi hq
      · have := hst.2
        unfold Apart at this
        rw [rsp_sub hE le_rfl] at this
        exact .inr (by rw [econf]; show 8 + 0 ≤ _; have h8 : (8 : BitVec 64).toNat = 8 := rfl; simp only [h8] at this; omega)
    · exact C.still_apart hlow hq.pos (fun i hi => hq.still h hi) (hnew x hx)
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [fixRs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Still S σ0 a m0) (olds r hr) (show 0 < whirConfigBytes by decide) (fun i hi => old_still h hr hi) fun i hi hst => hst.stack (conf_scr hE hS (inRange_lt hi))
      · exact flip (hq.apart_old hr)
    · exact sep r hr x hx

end
end
end ProverAsm.Whir.X64.PcsOpen
