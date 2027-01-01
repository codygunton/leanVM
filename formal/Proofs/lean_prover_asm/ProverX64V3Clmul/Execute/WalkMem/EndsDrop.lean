module

public import ProverX64V3Clmul.Execute.WalkMem.Top
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverX64V3Clmul.Hints.Find.Call

/-!
# `walk::<Mem>`'s exits: freeing from the loop's frame (x86-64)

The exits' run is `Ends.Dropping` (`Execute/Ends/Drop.lean`, shared with `walk::<Segment>`) at
`walk::<Mem>`'s frame (`frameBytes` from `R - 8`), the callees' stack `c.S`, the exits' own writes
within `Ctx.ExitW`; `On.base` gives what it needs of the loop's state.

- `Ctx.ExitW`: what an exit writes itself (frame bytes below the saved registers, the result, the
  `Run`), and the lemmas that it misses the blocks and the saved registers;
- `ends_post`: the walk's end, `Ends.ends_post` at `walk::<Mem>`'s `Acc`;
- `Dropping.memFull`: the `Mem` stays along the exit's run.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes)
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks toNat_sub_of_le scratch_iff
  not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (wordAt_retOf mem_eraseAll_iff)

@[expose] public section

/-- The callees' stack below the loop's frame, with the calls' return slot. -/
abbrev Ctx.CS (c : Ctx) : BitVec 64 → Prop := Ends.CS c.R c.S

/-- **The exits' environment** at `m`: the frame, `free`'s GOT slot, then `ex`. -/
abbrev Ctx.denv [Kraken.Labels] (c : Ctx) (m : MachineData) (ex : List Region) (ret : BitVec 64) :
    Env :=
  Ends.denv frameBytes c.R m ex ret

/-- **An exit's symbolic state**, the words `ws` of the frame. -/
abbrev dropS (ws : List Write := []) : SState := Ends.exitS frameBytes ws

/-- **At a chunks' loop's head**: also a chunk's header at `R15 - 8`. -/
abbrev chunkS : SState := Ends.exitChunkS frameBytes .r15

/-- **What an exit writes itself**: frame bytes below the saved registers, the result, the `Run`. -/
def Ctx.ExitW (c : Ctx) (p : BitVec 64) : Prop :=
  (InRange c.frameReg.1 c.frameReg.2 p ∧ p.toNat < c.R.toNat + 2632) ∨
    InRange c.res walkResBytes p ∨ InRange c.ra runBytes p

/-- **The exit's run from its state `me`**, the blocks `d` given back, its own writes `X`. -/
abbrev Dropping [Kraken.Labels] (c : Ctx) (s : LS) (X : BitVec 64 → Prop) (me : MachineData)
    (d : List Region) (σ' : RtState) (m : MachineData) : Prop :=
  Ends.Dropping c.rt c.S c.R s.σ c.ExitW X me d σ' m

end

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData}

/-- **What the exits need of the loop's state.** -/
theorem On.base (h : On c s L me) : Ends.Base c.rt c.S frameBytes c.R s.σ s.blocks me where
  rsp := h.rsp
  al := h.align
  df := h.df
  rt := h.rt
  frameLe := by decide
  frameNoWrap := h.frame_noWrap
  frameMapped := h.held.mapped c.frameReg List.mem_cons_self
  frameOwn := fun p hp ↦ h.held.notOwned p ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self, hp⟩
  frameGot := h.held.got c.frameReg (List.mem_append_left _ List.mem_cons_self)
  live := h.held.live
  disj := List.Pairwise.sublist (List.sublist_append_right c.fixedRegs s.blocks) h.held.disj.2
  pos := h.held.pos
  own := fun b hb p hp ↦ h.held.notOwned p ⟨b, List.mem_append_right _ hb, hp⟩
  frame := fun b hb ↦ ProverX64V3Clmul.KeccakGkr.apart_symm
    ((List.pairwise_append.mp h.held.disj.2).2.2 c.frameReg List.mem_cons_self b hb)
  stack := fun b hb ↦ h.held.stack.1 b (List.mem_append_left _ hb)

omit [Host] in
/-- An exit's write is in a fixed region. -/
theorem Ctx.exitW_fixed {p : BitVec 64} (h : c.ExitW p) : InRegions c.fixedRegs p := by
  rcases h with ⟨h, -⟩ | h | h
  · exact ⟨c.frameReg, by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.res, walkResBytes), by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.ra, runBytes), by simp [Ctx.fixedRegs], h⟩

/-- **A range apart from the frame, the result and the `Run`** has no byte an exit writes. -/
theorem On.not_exitW (h : On c s L me) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (h0 : Apart b n c.frameReg.1 c.frameReg.2) (h1 : Apart b n c.res walkResBytes)
    (h3 : Apart b n c.ra runBytes) {p : BitVec 64} (hp : InRange b n p) : ¬ c.ExitW p := by
  rintro (⟨hf, -⟩ | hf | hf)
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := c.frameReg) (by simp [Ctx.fixedRegs]))
      h0 hp hf
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs])) h1 hp hf
  · exact not_inRange_of_apart' hnw (h.fixed_noWrap (r := (c.ra, runBytes))
      (by simp [Ctx.fixedRegs])) h3 hp hf

/-- A byte of a block of the loop's is none an exit writes. -/
theorem On.block_not_exitW (h : On c s L me) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ c.ExitW p := fun hx ↦
  let ⟨_, hr, hpr⟩ := c.exitW_fixed hx
  h.held.fixed_not_block hr hpr ⟨b, hb, hp⟩

/-- **A frame byte of the saved registers or the return address** is none an exit writes. -/
theorem On.high_not_exitW (h : On c s L me) {p : BitVec 64}
    (hp : InRange c.frameReg.1 c.frameReg.2 p) (hR : c.R.toNat + 2632 ≤ p.toNat) : ¬ c.ExitW p := by
  rintro (⟨-, hlt⟩ | hf | hf)
  · omega
  · exact not_inRange_of_apart' h.frame_noWrap (h.fixed_noWrap (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs])) (h.fixed_apart (i := 0) (j := 1) (by decide) rfl rfl) hp hf
  · exact not_inRange_of_apart' h.frame_noWrap (h.fixed_noWrap (r := (c.ra, runBytes))
      (by simp [Ctx.fixedRegs])) (h.fixed_apart (i := 0) (j := 3) (by decide) rfl rfl) hp hf

/-- `TABLE`'s new blocks are none of the loop's. -/
theorem On.tableNew_not_block (hon : On c s L me) {tb0 : Option GPowHdr} {b : Region}
    (hbt : b ∈ tableNew tb0 s.tb) (hb : b ∈ s.blocks) : False := by
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hbt
  have hap := (hon.held.offTable b (List.mem_append_right _ hb)).2 x hx b hbx
  have := hon.held.pos b hb
  unfold Apart at hap
  omega

end

/-! ## The walk's end -/

public section
variable [Host] {c : Ctx} {a : Start} {s : LS} {L : Nat} {eb : List Region} {me m : MachineData}
  {ds : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- **The return address's bytes** at the end are the entry's. -/
theorem ret_bytes (hon : On c s L me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem) {i : Nat}
    (hi : i < 8) :
    mf.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) = c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hN, hT, hmap⟩ := acc.start.2.2.1
  have hs : c.R + 2680#64 = rspOf c.m0 := by
    unfold Ctx.R
    exact BitVec.sub_add_cancel _ _
  have hw := D.slot hon.base hds (o := 2680) (by decide) hon.slots.2.2.2.2.2.2.2.2 fun j hj hx ↦ by
    obtain ⟨ht, hf⟩ := hon.base.slot_byte (o := 2680) (i := j) (by show 2680 + j + 8 < 2696; omega)
    exact hon.high_not_exitW hf (by rw [ht]; omega) (D.xw _ hx)
  rw [hs, ← hd] at hw
  have hm0 : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj ↦ by
    have := hmap (c.S + walkFrame + j) (by omega)
    rwa [show rspOf c.m0 - BitVec.ofNat 64 (c.S + walkFrame) + BitVec.ofNat 64 (c.S + walkFrame + j) =
      rspOf c.m0 + BitVec.ofNat 64 j by
        rw [BitVec.ofNat_add (c.S + walkFrame) j, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  rw [ProverX64V3Clmul.Hints.get?_of_wordAt hw hi,
    ProverX64V3Clmul.Hints.get?_of_wordAt (wordAt_retOf hm0) hi]

/-- **The walk's end**: the runtime's `RtPost` from the entry, what it owns, the live blocks (the
loop's but those given back `ds`, which are `bl'`; the error's; `TABLE`'s new ones), each handed
out or the start's (`Ends.ends_post`). -/
theorem ends_post (hon : On c s L me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem)
    (hsv : ∀ r, calleeSaved r = true → mf.regs.get64 r = c.m0.regs.get64 r)
    (heb : ∀ b ∈ eb, b ∉ s.blocks) {bl' : List Region} (hbl : ∀ b, b ∈ bl' ↔ b ∈ s.blocks ∧ b ∉ ds) :
    RtPostRel c.rt (c.S + walkFrame) a.σ0 σ' (fun p ↦ WalkW c.m0 a.bl0 p ∨ TableMem s.tb p)
      (InRegions a.bl0) c.m0 mf ∧
    (∀ p, σ'.own p → a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p) ∧
    LiveSwap a.σ0 σ' a.bl0 (bl' ++ eb ++ tableNew a.tb0 s.tb) ∧
    (∀ b ∈ bl' ++ eb ++ tableNew a.tb0 s.tb,
      b ∈ a.bl0 ∨ Handed (c.S + walkFrame) a.σ0 σ' (InRegions a.bl0) c.m0 mf b.1 b.2) := by
  obtain ⟨hN, hT, -⟩ := acc.start.2.2.1
  have hw : walkFrame = 2688 := rfl
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2680 :=
    toNat_sub_of_le (S := 2680) (by rw [hw] at hN; omega)
  have hsc : ∀ {p : BitVec 64}, scratch c.m0 (c.S + walkFrame) p ↔
      (rspOf c.m0).toNat - (c.S + walkFrame) ≤ p.toNat ∧ p.toNat < (rspOf c.m0).toNat :=
    scratch_iff hN
  refine Ends.ends_post acc.start.1 acc.start.2.1 acc.frame acc.live acc.src hon.rt.2.2.1.2.1 D
    (fun x hx ↦ by simp [heldBlocks, hds x hx]) (fun x hx ↦ hon.held.pos x (hds x hx))
    (fun p hx ↦ .inl (c.exitW_fixed (D.xw p hx)))
    (fun p ⟨x, hx, hp⟩ ↦ .inl ⟨x, List.mem_append_right _ hx, hp⟩) hd hsv
    (fun p hW hnsc hnG _ _ ↦ ?_) fun b ↦ ?_
  · -- memory the runs wrote, off the walk's stack and its gifts: the return address, kept
    have hcs : ∀ {q : BitVec 64}, c.CS q → scratch c.m0 (c.S + walkFrame) q := fun hq ↦ by
      have hq' := hon.base.cs_iff.mp hq
      rw [hsc]
      omega
    rcases hW with (⟨r, hr, hin⟩ | hT' | hC) | hC
    · simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hin := hon.base.frame_iff.mp hin
        rw [hR] at hin
        by_cases hlt : p.toNat < (rspOf c.m0).toNat
        · exact (hnsc (hsc.mpr ⟨by rw [hw]; omega, hlt⟩)).elim
        · have hin8 : InRange (rspOf c.m0) 8 p := by
            rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
            unfold frameBytes at hin
            rw [hw] at hin
            omega
          have e := ProverX64V3Clmul.Execute.SegWalk.base_off (rspOf c.m0) p
          rw [← e]
          exact ret_bytes hon acc D hds hd hin8
      all_goals exact (hnG (.inl ⟨_, by simp [Ctx.res, Ctx.ma, Ctx.ra, Ctx.la], hin⟩)).elim
    · exact (hnG (.inr hT')).elim
    · exact (hnsc (hcs hC)).elim
    · exact (hnsc (hcs hC)).elim
  · simp only [heldBlocks, List.mem_append]
    constructor
    · rintro ((hB | hE) | hT')
      · exact ⟨.inl (.inl ((hbl b).mp hB).1), ((hbl b).mp hB).2⟩
      · exact ⟨.inl (.inr hE), fun hd' ↦ heb b hE (hds b hd')⟩
      · exact ⟨.inr hT', fun hd' ↦ hon.tableNew_not_block hT' (hds b hd')⟩
    · rintro ⟨(hB | hE) | hT', hnd⟩
      · exact .inl (.inl ((hbl b).mpr ⟨hB, hnd⟩))
      · exact .inl (.inr hE)
      · exact .inr hT'

/-- **The blocks the walk returns are pairwise apart**: the loop's kept `bl'`, the error's `eb`
(none of the loop's or of `TABLE`'s new ones), `TABLE`'s new ones; each live at the end, none twice. -/
theorem ends_apart (hon : On c s L me) {tb0 : Option GPowHdr} {σ0 : RtState} {d : DataMem}
    (hla : LiveApart σ' d) {bl0 bl' : List Region}
    (hsw : LiveSwap σ0 σ' bl0 (bl' ++ eb ++ tableNew tb0 s.tb)) (hsub : bl'.Sublist s.blocks)
    (heb : ∀ b ∈ eb, b ∉ s.blocks) (hebn : eb.Nodup) (hne : ∀ b ∈ eb, b ∉ tableNew tb0 s.tb) :
    ProverAsm.Statement.TranscriptTier.Disjoint (bl' ++ eb ++ tableNew tb0 s.tb) := by
  have hnb : s.blocks.Nodup :=
    Ends.nodup_of_apart (List.pairwise_append.mp hon.held.disj.2).2.1 hon.held.pos
  have hnt : (tableNew tb0 s.tb).Nodup := by
    have ht := hon.held.table
    cases tb0 <;> cases htb : s.tb <;> simp only [tableNew, List.nodup_nil]
    rw [htb] at ht
    have hlt := ht.2.2.2.2.2.2.2.1
    exact Ends.nodup_of_apart (List.pairwise_cons.mp ht.2.2.2.2.2.2.2.2.1.2).2 fun b hb ↦
      (hon.rt.2.2.1.2.2 b (hlt b hb).1).2.2.2.2.1
  refine Ends.disjoint_of_live hla (fun b hb ↦ (hsw b).2 (.inr hb)) (List.nodup_append.2
    ⟨List.nodup_append.2 ⟨hnb.sublist hsub, hebn, fun x hx y hy e ↦ ?_⟩, hnt,
      fun x hx y hy e ↦ ?_⟩)
  · subst e
    exact heb x hy (hsub.subset hx)
  · subst e
    rcases List.mem_append.1 hx with hx | hx
    · exact hon.tableNew_not_block hy (hsub.subset hx)
    · exact hne x hx hy

/-- A byte of `TABLE`'s memory is in no region of the loop's. -/
theorem On.tableMem_not_region (hon : On c s L me) {p : BitVec 64} (ht : TableMem s.tb p)
    (hr : InRegions (s.regions c) p) : False := by
  obtain ⟨r, hr, hp⟩ := hr
  have hnw : NoWrap r.1 r.2 := hon.held.disj.1 r hr
  obtain ⟨hA, hB⟩ := hon.held.offTable r hr
  rcases ht with ht | ⟨x, hx, b, hb, hbp⟩
  · exact not_inRange_of_apart' hnw hon.held.table.2.1 hA hp ht
  · have htab := hon.held.table
    unfold Hints.DlogTableAt at htab
    rw [hx] at htab
    exact not_inRange_of_apart' hnw (htab.2.2.2.2.2.2.2.1 b hb).2.2 (hB x hx b hb) hp hbp

/-- **`TABLE` at the walk's end**: a state `tb` of `TABLE` at the entry is the start's; at the end
`TABLE` holds the loop's `s.tb` (the exit's run writes none of its memory), a step from `tb`, whose
new blocks are `tableNew tb s.tb`, none empty. -/
theorem table_post (hon : On c s L me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem) :
    ∀ tb, Hints.DlogTableAt a.σ0 c.m0.dmem tb → Hints.DlogTableAt σ' mf.dmem s.tb ∧
      Hints.TableStep tb s.tb ∧ tableNew a.tb0 s.tb = tableNew tb s.tb ∧
      ∀ hb, s.tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2 := by
  intro tb ht
  obtain rfl : a.tb0 = tb := Hints.dlog_unique acc.start.2.2.2 ht fun _ _ ↦ rfl
  have hT := Ends.Dropping.dlogTable D hon.rt.2.2.1 hon.held.table
    (fun p hp hc ↦ ProverX64V3Clmul.Hints.FindProof.tableMem_off_stack hon.rt.1 hon.held.table
      hon.tableOff.1 hon.tableOff.2 p hp (hon.base.cs_scratch hc))
    (fun p hp hx ↦ hon.tableMem_not_region hp
      (let ⟨r, hr, hq⟩ := c.exitW_fixed (D.xw p hx); ⟨r, List.mem_append_left _ hr, hq⟩))
    (fun p hp ⟨x, hx, hq⟩ ↦ hon.tableMem_not_region hp ⟨x, List.mem_append_right _ (hds x hx), hq⟩)
    fun x hx b hb hbd ↦ by
      have hap := (hon.held.offTable b (List.mem_append_right _ (hds b hbd))).2 x hx b hb
      have := hon.held.pos b (hds b hbd)
      unfold Apart at hap
      omega
  refine ⟨by rw [hd]; exact hT, acc.table, rfl, fun x hx b hb ↦ ?_⟩
  have htab := hon.held.table
  unfold Hints.DlogTableAt at htab
  rw [hx] at htab
  exact babyBlocksPos x htab.2.2.2.2.2.1.2.1 b hb

end

/-! ## The objects the exits keep -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me m : MachineData} {ds : List Region} {σ' : RtState}
  {X : BitVec 64 → Prop}

/-- **A byte of a fixed region but the frame** keeps its value along the exit's run. -/
theorem Dropping.fixed_eq (D : Dropping c s X me ds σ' m) (h : On c s L me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {r : Region} (hr : r ∈ c.fixedRegs.tail) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) (hX : ¬ X p) : m.dmem.get? p = me.dmem.get? p := by
  have hrf : r ∈ c.fixedRegs := List.mem_of_mem_tail hr
  have hrr : r ∈ s.regions c := List.mem_append_left _ hrf
  have hnw : NoWrap r.1 r.2 := h.held.disj.1 r hrr
  obtain ⟨hR1, -⟩ := h.base.R_bounds
  refine D.get_eq (h.held.notOwned p ⟨r, hrr, hp⟩) (fun hc ↦ ?_) hX (fun ⟨x, hx, hpx⟩ ↦ ?_) ?_
  · have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_of_le hR1]; omega
    exact not_inRange_of_apart' hnw hnw' (h.held.stack.1 r (List.mem_append_right _ hr)) hp hc
  · have hxb := hds x hx
    have hpw := (List.pairwise_append.mp h.held.disj.2).2.2 r hrf x hxb
    exact not_inRange_of_apart' hnw (h.held.disj.1 x (List.mem_append_right _ hxb)) hpw hp hpx
  · have := h.held.mapped r hrf _ hp
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this

omit [Host] in
/-- **The control bytes and the full buckets of an allocated links table** lie in its block. -/
theorem inTable {ctrl p : BitVec 64} {mask : Nat}
    (hnw : NoWrap (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (mask + 1)))
      (HashTable.ctrlOff 32 (mask + 1) + mask + 1 + 16))
    (hp : InRange ctrl (mask + 16) p ∨ ∃ i ≤ mask, InRange (SegRun.linkBucket ctrl i) 32 p) :
    InRange (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (mask + 1)))
      (HashTable.ctrlOff 32 (mask + 1) + mask + 1 + 16) p := by
  have hO : HashTable.ctrlOff 32 (mask + 1) = 32 * (mask + 1) := by
    unfold HashTable.ctrlOff; omega
  rw [hO] at hnw ⊢
  unfold NoWrap at hnw
  have hc := ctrl.isLt
  have hle : 32 * (mask + 1) ≤ ctrl.toNat := by
    by_contra hlt
    have e : (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = 2 ^ 64 - 32 * (mask + 1) + ctrl.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (mask + 1) < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hB : (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = ctrl.toNat - 32 * (mask + 1) :=
    toNat_sub_of_le hle
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, hB]
  rcases hp with hp | ⟨i, hi, hp⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    omega
  · have hle' : 32 * (i + 1) ≤ ctrl.toNat := le_trans (by omega) hle
    unfold SegRun.linkBucket at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_sub_of_le hle']; omega),
      toNat_sub_of_le hle'] at hp
    omega

/-- **The `Mem` stays** along the exit's run, none of its blocks given back. -/
theorem Dropping.memFull (D : Dropping c s X me ds σ' m) (h : On c s L me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) (hdm : ∀ x ∈ ds, x ∉ s.hm.blocks s.mem) :
    MemFullAt m.dmem c.ma s.hm s.mem := by
  have hM := h.held.mem
  have hblk : ∀ {p : BitVec 64}, InRegions (s.hm.blocks s.mem) p → m.dmem.get? p = me.dmem.get? p :=
    fun ⟨b, hb, hpb⟩ ↦ D.block_eq h.base hds (LS.mem_blocks.1 hb) (fun hb' ↦ hdm b hb' hb) hpb
      fun hx ↦ h.block_not_exitW (LS.mem_blocks.1 hb) hpb (D.xw _ hx)
  have htb : s.hm.t.mask ≠ 0 → ∀ {p : BitVec 64}, (InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨
      ∃ i ≤ s.hm.t.mask, InRange (SegRun.linkBucket s.hm.ctrl i) 32 p) →
      m.dmem.get? p = me.dmem.get? p := fun hm0 {p} hp ↦ by
    have hTB : (s.hm.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 32 (s.hm.t.mask + 1)),
        HashTable.ctrlOff 32 (s.hm.t.mask + 1) + s.hm.t.mask + 1 + 16) ∈ s.hm.blocks s.mem := by
      simp [MemHdrs.blocks, HashTable.block, hm0]
    have hnw := h.held.disj.1 _ (List.mem_append_right _ (LS.mem_blocks.1 hTB))
    exact hblk ⟨_, hTB, inTable hnw hp⟩
  -- The links table's header: its control pointer and mask.
  have hptr := hM.mem.links.hdr.ptr
  have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmask := hM.mem.links.hdr.mask
  rw [e] at hmask
  refine memFullAt_of_agree hM fun p hp ↦ ?_
  rcases hp with hp | hp | hp | ⟨i, hi, hfull, hp⟩
  · have hpm : InRange c.ma memBytes p := by
      rcases hp with hp | hp
      · exact inRange_mono (by unfold memBytes; omega) hp
      · exact ProverX64V3Clmul.Hints.inRange_sub (o := 760) (N := 4) (by unfold memBytes; omega) hp
    refine D.fixed_eq h hds (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs]) hpm fun hx ↦
      h.not_exitW (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs]))
        (h.fixed_apart (i := 2) (j := 0) (by decide) rfl rfl)
        (h.fixed_apart (i := 2) (j := 1) (by decide) rfl rfl)
        (h.fixed_apart (i := 2) (j := 3) (by decide) rfl rfl) hpm (D.xw p hx)
  · exact hblk hp
  · by_cases hm0 : s.hm.t.mask = 0
    · -- the static empty group
      rw [hm0] at hmask hp
      obtain ⟨hnw, hbt, hown, -, hap⟩ := h.held.empty.1 s.hm.ctrl hptr hmask
      obtain ⟨hR1, -⟩ := h.base.R_bounds
      have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
        unfold NoWrap; rw [toNat_sub_of_le hR1]; omega
      have hp' : InRange s.hm.ctrl 16 p := by simpa using hp
      have hfr : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → Apart s.hm.ctrl 16 r.1 r.2 :=
        fun hj ↦ hap _ (List.mem_append_left _ (List.mem_of_getElem? hj))
      refine D.get_eq (hown p ⟨_, List.mem_singleton_self _, hp'⟩) (fun hc ↦
        not_inRange_of_apart' hnw hnw' (h.held.stack.2.1 hm0) hp' hc)
        (fun hx ↦ h.not_exitW hnw (hfr (j := 0) rfl) (hfr (j := 1) rfl) (hfr (j := 3) rfl) hp'
          (D.xw p hx)) (fun ⟨x, hx, hpx⟩ ↦ ?_) ?_
      · have hxr : x ∈ s.regions c := List.mem_append_right _ (hds x hx)
        exact not_inRange_of_apart' hnw (h.held.disj.1 x hxr) (hap x hxr) hp' hpx
      · have := hbt (p - s.hm.ctrl).toNat hp'
        rw [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
        rw [this]; rfl
    · exact htb hm0 (.inl hp)
  · by_cases hm0 : s.hm.t.mask = 0
    · -- no full bucket in the empty table: its control byte is `EMPTY`
      exfalso
      have hmask0 := hmask
      rw [hm0] at hmask0
      obtain ⟨-, hbt, -⟩ := h.held.empty.1 s.hm.ctrl hptr hmask0
      have hi0 : i = 0 := by omega
      subst hi0
      have h1 := hM.mem.links.hdr.ctrlBytes 0 (by omega)
      have h2 := hbt 0 (by simp)
      rw [h1] at h2
      simp only [List.getElem_replicate, Option.some.injEq] at h2
      rw [h2] at hfull
      exact absurd hfull (by decide)
    · exact htb hm0 (.inr ⟨i, hi, hp⟩)

end

end ProverX64V3Clmul.Execute.WalkMem
