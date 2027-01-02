module

public import ProverAsm.Whir.Open.Calls.Disp
public import ProverAsm.Whir.Open.Blocks.Site
public import ProverAsm.Whir.Open.Entry
public import ProverX64V3Clmul.Whir.EqualBlocks.Contract
import ProverX64V3Clmul.Whir.EqualBlocks.Run
import ProverX64V3Clmul.Whir.Chunks.Contract
import ProverAsm.Runtime.Fragment
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# The job of `equal_blocks` at its dispatch in the opening (x86-64)

- `siteRo`: what `disp_step` asks of the read-only data and of `IN_TASK`, from the opening's entry.
- `blocksAt`: where the closure finds its data: a chain of pointers in the frame, the stack's buffer, the tags' buffer.
- `body_job`: the job is one of the body's, as `disp_step` takes it. `tags_done`: after the claims each block has its tag.
-/

namespace ProverAsm.Whir.Open.Blocks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.EqualBlocks
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The closure's data**, for the frame entered at `m0`, the stack's buffer `blk` and the tags' buffer `out`. -/
def blocksAt (m0 : MachineData) (blk out : BitVec 64) : EqualBlocksAt := ⟨ofr m0 264, ofr m0 384, ofr m0 432, ofr m0 368, out, blk⟩

/-- The job's bytes but for the GOT slot. -/
def Mine (A : EqualBlocksAt) (stack : Array K) (p : BitVec 64) : Prop :=
  InRange A.data 8 p ∨ InRange A.e 16 p ∨ InRange A.bp 8 p ∨ InRange A.sl 16 p ∨ InRange A.blk (8 * stack.size) p ∨ A.Out stack p

/-- The job's invariant where the GOT slot holds `bcmp`. -/
def InvG [Kraken.Labels] (A : EqualBlocksAt) (stack : Array K) (d : DataMem) : Prop :=
  WordAt d (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat → A.Inv stack d

/-- **The chain of pointers and the two buffers** in the memory `d`. -/
structure Chain (m0 : MachineData) (blk out : BitVec 64) (stack : Array K) (d : DataMem) : Prop where
  data : WordAt d (ofr m0 264) 8 (ofr m0 384).toNat
  bp : WordAt d (ofr m0 384) 8 (ofr m0 432).toNat
  sl : WordAt d (ofr m0 392) 8 (ofr m0 368).toNat
  out : WordAt d (ofr m0 432) 8 out.toNat
  first : WordAt d (ofr m0 368) 8 blk.toNat
  len : WordAt d (ofr m0 376) 8 (blocks stack)
  ks : KsAt d blk stack.toList

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData}

/-- **The read-only data of the site and `IN_TASK`**, from the entry. -/
theorem siteRo (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (hg : NoWrap (addrOf globalPanicCountLabel) 8) :
    SiteRo S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 site.vt (Kraken.label! equalBlocksLabel) := by
  have hm : (equalBlocksVtableLabel, equalBlocksLabel) ∈ openVtables := by simp [openVtables, equalBlocksLabel]
  have hv := hE.2.2.2.2.2.1 _ hm
  refine ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub fun r hr ↦ ?_, hv, hg⟩
  rw [List.mem_singleton.mp hr]
  unfold openReadOnly openRo vtableRegions dispatchVtables
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_map.mpr ⟨(equalBlocksVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))), rfl⟩, rfl⟩

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocksL : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {stack : Array K} {blk out : BitVec 64} {s : MachineData} {ke : Nat}

theorem mine_bytes {A : EqualBlocksAt} {p : BitVec 64} (h : A.Bytes stack p) : Mine A stack p ∨ InRange (gotAddr "bcmp") 8 p := by
  rcases h with (h | h | h | h | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr h
  · exact .inl (.inr (.inr (.inr (.inr (.inr h)))))

theorem bcmp_sym : "bcmp" ∈ runtimeSyms := by simp [runtimeSyms]

/-- **The trampoline's contract**, with the GOT slot taken from what each claim sees of it. -/
theorem run_mine (hp : Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code ke) (hS : frame + rt.budget ≤ Sd) (A : EqualBlocksAt) (vt : BitVec 64) :
    ClaimRunIn rt Sd T (A.job stack vt (Kraken.label! equalBlocksLabel)) cell (InvG A stack) (Mine A stack) (A.eff stack) (A.W stack) (fun _ ↦ A.Reads stack) fun _ ↦ False :=
  fun c hc m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hg ↦ equalBlocks_run ke hp rt Sd T vt cell A stack (fun _ ↦ False) hS c hc m
    ⟨h1, h2, h3, h4, h5, fun p hs hb ↦ (mine_bytes hb).elim (h6 p hs) fun hq ↦ hg.2 p hs _ bcmp_sym _ hq (by rw [BarFix.at_off]; exact BarFix.self p), h7, h8 (hg.1 _ bcmp_sym).1, h9, h10⟩ hg

variable (H : Home rt S σ T pool wp tb cell sc blocksL ps m0) (h : CallKept rt S σ T pool wp tb cell sc openFrame blocksL ps m0 σ' lines' own m1)
include H h

theorem ofr_nat (hS : openFrame ≤ S) {o : Nat} (ho : o ≤ openFrame) : (ofr m0 o).toNat = (rspOf m0).toNat - openFrame + o := by
  have h1 := H.rsp
  unfold ofr
  rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]

/-- **The job of `equal_blocks` is one of the body's.** `hb`, `ho`: the two buffers are in held blocks. -/
theorem body_job (hp : Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code ke) (hS : openFrame + 48 ≤ S) (hgt : GotApart (itAt tb) 1) (hB : frame + rt.budget ≤ Sd) (L : Lead m0 openFrame tb m1 s) (hC : Chain m0 blk out stack s.dmem)
    (hrbp : (reg s .rbp).toNat = blocks stack) {nb : Nat} (hb : (blk, nb) ∈ own) (hnb : 8 * stack.size ≤ nb) (ho : (out, blocks stack) ∈ own) (hne : (blk, nb) ≠ (out, blocks stack)) :
    BodyJob site rt T cell m0 openFrame Sd own ((blocksAt m0 blk out).job stack (addrOf site.vt) (Kraken.label! equalBlocksLabel)) (Mine (blocksAt m0 blk out) stack) (fun _ ↦ (blocksAt m0 blk out).Reads stack)
      ((blocksAt m0 blk out).W stack) ((blocksAt m0 blk out).eff stack) (InvG (blocksAt m0 blk out) stack) ((blocksAt m0 blk out).Out stack) s := by
  have h1 := H.rsp
  have o1 := own_live h hb
  have o2 := own_live h ho
  have oN := fun {o} (ho : o ≤ openFrame) ↦ ofr_nat (o := o) H h (by omega) ho
  have n1 := oN (o := 264) (by decide)
  have n2 := oN (o := 384) (by decide)
  have n3 := oN (o := 432) (by decide)
  have n4 := oN (o := 368) (by decide)
  have hF : openFrame = 18056 := rfl
  have hfits : out.toNat + blocks stack < 2 ^ 64 := o2.2.2.2.2.2
  have hnwb : NoWrap blk (8 * stack.size) := by have := o1.2.1; unfold NoWrap at *; simp only at this; omega
  have outOwn : ∀ {q}, (blocksAt m0 blk out).Out stack q → InRange (out, blocks stack).1 (out, blocks stack).2 q := fun hq ↦ hq
  have blkOwn : ∀ {q}, InRange blk (8 * stack.size) q → InRange (blk, nb).1 (blk, nb).2 q := fun hq ↦ Nat.lt_of_lt_of_le hq hnb
  -- A byte of the chain is in the frame, off the words that the publication writes.
  have chain : ∀ {q}, InRange (ofr m0 264) 8 q ∨ InRange (ofr m0 384) 16 q ∨ InRange (ofr m0 432) 8 q ∨ InRange (ofr m0 368) 16 q →
      FrLow m0 openFrame q ∧ (rspOf m0).toNat - openFrame + 264 ≤ q.toNat := fun {q} hq ↦ by
    unfold FrLow
    rcases hq with hq | hq | hq | hq
    · rw [inRange_iff (by rw [n1]; omega), n1] at hq; omega
    · rw [inRange_iff (by rw [n2]; omega), n2] at hq; omega
    · rw [inRange_iff (by rw [n3]; omega), n3] at hq; omega
    · rw [inRange_iff (by rw [n4]; omega), n4] at hq; omega
  have fst : ∀ {q}, FrLow m0 openFrame q → scratchRet m0 S q := fun hq ↦ by unfold FrLow at hq; exact H.stkR.mpr (by omega)
  have hgot : ∀ {q}, FrLow m0 openFrame q ∨ q = itAt tb → ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := fun hq l hl i hi e ↦ by
    rcases hq with hq | rfl
    · exact (h.mine H (by omega) (hq.mine (own := own) (ps := ps) H (by omega) (by omega))).2.2.1 l hl i hi e
    · exact hgt l hl i hi (by rw [← e]; exact inRange_self (by decide))
  have mapP : ∀ p, (blocksAt m0 blk out).Out stack p → ¬ (blocksAt m0 blk out).Reads stack p := fun p hp hr ↦ by
    have nf : ¬ scratchRet m0 S p := h.own_stk H ho (outOwn hp)
    rcases hr with hr | hr | hr | hr | hr | hr
    · exact nf (fst (chain (.inl hr)).1)
    · exact nf (fst (chain (.inr (.inl hr))).1)
    · exact nf (fst (chain (.inr (.inr (.inl hr)))).1)
    · exact nf (fst (chain (.inr (.inr (.inr hr)))).1)
    · exact hne (own_eq h hb ho (blkOwn hr) (outOwn hp))
    · have := (got_at h).2.1 _ (h.own.live _ ho) _ bcmp_sym _ hr
      rw [BarFix.at_off] at this
      exact this hp
  have gnw : NoWrap (gotAddr "bcmp") 8 := ((got_at h).1 _ bcmp_sym).2.1
  have smap : ∀ q, (blocksAt m0 blk out).Out stack q → (s.dmem.get? q).isSome := fun q hq ↦ L.kept q (mapped_in o2.1 (outOwn hq))
  -- No word that the publication writes is so high.
  have pub : ∀ {q}, (rspOf m0).toNat - openFrame + 264 ≤ q.toNat → ¬ FrW site (rspOf m0 - BitVec.ofNat 64 openFrame) q := fun {q} hq ⟨x, hx, hin⟩ ↦ by
    have hx' : x = (64, 4) ∨ x = (88, 8) := by simpa [site] using hx
    have e : (rspOf m0 - BitVec.ofNat 64 openFrame + BitVec.ofNat 64 x.1).toNat = (rspOf m0).toNat - openFrame + x.1 := oN (o := x.1) (by rcases hx' with rfl | rfl <;> decide)
    rw [inRange_iff (by rw [e]; rcases hx' with rfl | rfl <;> simp only <;> omega), e] at hin
    rcases hx' with rfl | rfl <;> simp only at hin <;> omega
  have gs : WordAt s.dmem (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat := ((got_at h).1 _ bcmp_sym).1.of_agree fun i hi ↦ L.same _ fun hx ↦ (hgot hx) _ bcmp_sym i hi rfl
  have inv0 : InvG (blocksAt m0 blk out) stack s.dmem := fun hg ↦
    { data := hC.data, bp := hC.bp, sl := by have := hC.sl; rwa [show ofr m0 392 = ofr m0 384 + 8#64 from by unfold ofr; rw [BitVec.add_assoc]; rfl] at this
      out := hC.out, blk := hC.first, len := by have := hC.len; rwa [show ofr m0 376 = ofr m0 368 + 8#64 from by unfold ofr; rw [BitVec.add_assoc]; rfl] at this
      ks := hC.ks, got := hg
      noWrap := ⟨by show NoWrap (ofr m0 264) 8; unfold NoWrap; rw [n1]; omega, by show NoWrap (ofr m0 384) 16; unfold NoWrap; rw [n2]; omega, by show NoWrap (ofr m0 432) 8; unfold NoWrap; rw [n3]; omega,
        by show NoWrap (ofr m0 368) 16; unfold NoWrap; rw [n4]; omega, gnw⟩
      mapped := fun i hi ↦ L.kept _ (o2.1 i hi), fits := hfits, apart := mapP }
  refine
    { data := rfl
      vtable := rfl
      tasks := hrbp.symm
      small := ?_
      bytes := fun q hq ↦ ?_
      reads := fun c q hq ↦ ?_
      writes := fun c q hq ↦ ⟨.inr (.inr (.inr (.inr (.inr hq.out)))), hq.out⟩
      wr := fun q hq ↦ ⟨_, ho, hq⟩
      run := run_mine hp hB _ _
      conf := ?_
      apart := fun c c' _ _ ha q hw ↦ ?_
      inv := fun c d hag hmp hg ↦ ?_ }
  · show blocks stack < 2 ^ 62
    have := o1.2.2.2.1
    unfold blocks
    simp only at this
    omega
  · rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl ⟨(chain (.inl hq)).1, pub (chain (.inl hq)).2⟩
    · exact .inl ⟨(chain (.inr (.inl hq))).1, pub (chain (.inr (.inl hq))).2⟩
    · exact .inl ⟨(chain (.inr (.inr (.inl hq)))).1, pub (chain (.inr (.inr (.inl hq)))).2⟩
    · exact .inl ⟨(chain (.inr (.inr (.inr hq)))).1, pub (chain (.inr (.inr (.inr hq)))).2⟩
    · exact .inr ⟨_, hb, blkOwn hq⟩
    · exact .inr ⟨_, ho, outOwn hq⟩
  · exact (mine_bytes (.inl hq)).imp_right fun hq ↦ ⟨"bcmp", by simp, hq⟩
  · refine confined hfits fun i hi hq ↦ ?_
    have hp : PoolByte σ T pool wp cell sc m0 (cell + BitVec.ofNat 64 i) := .inl (.inr (.inr (.inr (.inl (inRange_lt' hi)))))
    rcases mine_bytes hq with hq | hq
    · rcases hq with hq | hq | hq | hq | hq | hq
      · exact (H.poolByte hp).1 (fst (chain (.inl hq)).1)
      · exact (H.poolByte hp).1 (fst (chain (.inr (.inl hq))).1)
      · exact (H.poolByte hp).1 (fst (chain (.inr (.inr (.inl hq)))).1)
      · exact (H.poolByte hp).1 (fst (chain (.inr (.inr (.inr hq)))).1)
      · exact h.own_pool H hb (blkOwn hq) hp
      · exact h.own_pool H ho (outOwn hq) hp
    · exact H.got _ (.inl (.inr (.inr (.inr (.inl (inRange_lt' hi)))))) _ bcmp_sym _ hq (by rw [BarFix.at_off]; exact BarFix.self _)
  · exact apart (inv0 gs) ha hw
  · refine Inv.of_agree (inv0 gs) (fun q hq ↦ ?_) fun q hq ↦ hmp q (.inr (.inr (.inr (.inr (.inr hq)))))
    rcases mine_bytes (.inl hq) with hm | hm
    · exact hag q (.inl ⟨hq, hm⟩)
    · have e1 := hg.byte hm
      have e2 := gs.byte hm
      rw [BarFix.at_off] at e1 e2
      exact e1.trans e2.symm

omit H h in
/-- **After the claims each block has its tag.** -/
theorem run_tags {A : EqualBlocksAt} (hf : A.out.toNat + blocks stack < 2 ^ 64) {q : BitVec 64} (hq : A.Out stack q) : ∀ (cs : List Claim) (a : Nat) (d : DataMem), Tiles T a (blocks stack) cs →
    (a ≤ (q - A.out).toNat ∨ d.get? q = some (bit stack (q - A.out).toNat)) → (runClaims (A.eff stack) cs d).get? q = some (bit stack (q - A.out).toNat)
  | [], a, d, ht, hx => hx.resolve_left fun h0 ↦ absurd (Nat.lt_of_lt_of_le hq (show blocks stack ≤ a from ht)) (Nat.not_lt.mpr h0)
  | c :: cs, a, d, ⟨h1, _, _, _, h5⟩, hx => by
    refine run_tags hf hq cs c.stop _ h5 ?_
    by_cases hw : A.W stack c q
    · exact .inr ((get?_eff hf c d q).1 hw)
    · refine hx.imp (fun h0 ↦ ?_) fun h0 ↦ ((get?_eff hf c d q).2 hw).trans h0
      refine Nat.not_lt.mp fun hlt ↦ hw ⟨h1 ▸ h0, lt_min hq hlt⟩

end

#guard_axioms body_job
#guard_axioms run_tags

end

end ProverAsm.Whir.Open.Blocks
