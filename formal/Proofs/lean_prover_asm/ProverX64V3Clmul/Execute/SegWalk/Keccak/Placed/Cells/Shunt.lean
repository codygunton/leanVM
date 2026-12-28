module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Rt
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Out

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: `next`'s precondition

- `PAt.T_reads`: no byte of the temporary blocks is one `ExecError::new` reads;
- `errReadsT`: what `ExecError::new` reads, in memory that agrees with the state's off the
  handler's writes (`c.W`) and the temporary blocks (`AtL.errReads` with `T`);
- `frame_outOk`: a frame range as a call's output (`OutOk`);
- `shunt_pre`: `ShuntNextPre` at a call of `next` with the iterator at `o(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute (ErrConstsAt errConstRegions errConsts)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.WalkMem.Callee (ShuntNextPre)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

theorem errConstRegions_pos' [Kraken.Labels] : ∀ r ∈ errConstRegions, 0 < r.2 :=
  ProverX64V3Clmul.Execute.errConstRegion_pos

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {d : MachineData}

/-- **No byte of `T` is one `ExecError::new` reads**: data memory at the entry, none of the
runtime's, the machine's or the read-off blocks'. -/
theorem T_reads (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d) {p : BitVec 64}
    (hT : InRegions T p) (hm : (c.m0.dmem.get? p).isSome) (hno : ¬ c.σ.own p)
    (hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n p)
    (hrb : ¬ InRegions ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes) p) : False := by
  rcases M.T_src hT with h | h | h | ⟨b, hb, hin⟩
  · exact hno h
  · exact not_isNone_of_isSome hm h
  · exact hseg (.inr (.inl h))
  · exact hrb ⟨b, List.mem_cons_of_mem _ hb, hin⟩

/-- **What `ExecError::new` reads** at `m'` (RSP `R - 8`), memory that agrees with the state's off
the handler's writes and `T`: the sites, their bytes off the stack and the runtime, the strings,
and the sites' bytes none of the handler's writes. -/
theorem errReadsT (H : OpPre c)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes))
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d) {m' : MachineData}
    (hrsp : rspOf m' = c.R - 8#64)
    (hd : ∀ p, ¬ c.W p → ¬ InRegions T p → m'.dmem.get? p = d.dmem.get? p) :
    SitesAt m'.dmem (BitVec.ofNat 64 c.prog) ∧ SitesOff σ1 m' c.S (BitVec.ofNat 64 c.prog) ∧
      ErrConstsAt σ1 m' c.S ∧
      ∀ q, sitesFoot m'.dmem (BitVec.ofNat 64 c.prog) q → ¬ c.W q ∧ sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog) q := by
  have HP := H.toHCore.toPieceCore
  have hs := M.step
  have hoff : ∀ p, ¬ InRegions ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes) p →
      ¬ InRange la 24 p ∧ ¬ InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p :=
    fun p hp ↦ ⟨fun h ↦ hp ⟨(la, 24), by simp, h⟩, fun ⟨b, hb, hin⟩ ↦ hp ⟨b, by
      rcases List.mem_append.1 hb with hb | hb <;> simp [hb], hin⟩⟩
  obtain ⟨P, hP, hPr⟩ := hR.sites
  have hPT : ∀ p, P p → ¬ InRegions T p := fun p hp hT ↦
    T_reads M hT (hP.mapped p hp) (hP.notOwned p hp) (hP.seg p hp) (hPr p hp)
  have hag : ∀ p, P p → m'.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦
    (hd p (hP.w p hp) (hPT p hp)).trans (hs.keeps (hP.mapped p hp) (hP.notOwned p hp)
      (hP.seg p hp) (hP.table p hp) (fun h ↦ h.elim (hP.w p hp) (hoff p (hPr p hp)).1)
      (hoff p (hPr p hp)).2)
  have hbyte : ∀ r ∈ errConstRegions, ∀ i < r.2,
      (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome →
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ1.own (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hm ↦ by
    obtain ⟨ho, hw, hseg, htb⟩ := (HP.errConsts.2 r hr).2.2 i hi
    have hx := hoff _ (hR.consts r hr i hi)
    have hnT : ¬ InRegions T (r.1 + BitVec.ofNat 64 i) := fun hT ↦
      T_reads M hT hm ho hseg (hR.consts r hr i hi)
    exact ⟨(hd _ hw hnT).trans (hs.keeps hm ho hseg htb
      (fun h ↦ h.elim hw hx.1) hx.2), hs.not_own hm ho hseg hx.2⟩
  have hmap : ∀ pr ∈ ProverX64V3Clmul.Execute.errConsts, ∀ i < pr.2.length,
      (c.m0.dmem.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome := fun pr hpr i hi ↦ by
    rw [HP.errConsts.1 pr hpr i hi]; rfl
  refine ⟨hP.sites _ hag, fun q hq ↦ ?_, ⟨fun pr hpr i hi ↦ ?_, fun r hr ↦ ?_⟩,
    fun q hq ↦ ⟨hP.w q (hP.foot m'.dmem hag q hq), sitesFoot_of_agree (fun q hq ↦ hag q (hP.foot _ (fun _ _ ↦ rfl) q hq)) hq⟩⟩
  · have hPq := hP.foot m'.dmem hag q hq
    exact ⟨hs.not_own (hP.mapped q hPq) (hP.notOwned q hPq) (hP.seg q hPq) (hoff q (hPr q hPq)).2,
      fun hsc ↦ hP.w q hPq (HP.w_of_scratch hrsp hsc)⟩
  · rw [(hbyte _ (List.mem_map_of_mem hpr) i hi (hmap pr hpr i hi)).1]
    exact HP.errConsts.1 pr hpr i hi
  · obtain ⟨hnw, hap, -⟩ := HP.errConsts.2 r hr
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
    exact ⟨hnw, by rw [hrsp]; exact hap, fun i hi ↦ (hbyte _ hr i hi (hmap pr hpr i hi)).2⟩

/-- **A frame range as a call's output** (at `st1`, RSP `R - 8`, data memory kept from the state):
mapped, not wrapping, none of the runtime's, apart from its GOT slots and the callee's stack. -/
theorem frame_outOk (H : OpPre c) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d)
    {st1 : MachineData} (hk1 : Kept d.dmem st1.dmem) (hr1 : rspOf st1 = c.R - 8#64) {x n : Nat}
    (hn : 0 < n) (hx : x + n ≤ 2800) :
    OutOk σ1 st1 c.S (c.R + BitVec.ofNat 64 x) n ∧
      (c.R + BitVec.ofNat 64 x).toNat = c.R.toNat + x ∧
      ∀ p, InRange (c.R + BitVec.ofNat 64 x) n p → InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have HF := H.toHFrame
  obtain ⟨hnw, he, hin⟩ := Arith.frame_range HF hn hx
  have hT := HF.on.rt.1.1
  rw [HF.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e2 : (rspOf st1 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hr1, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  refine ⟨⟨fun i hi ↦ hk1 _ (mapped_byte M.frame.mapped (hin _ (inRange_off0 hi))), hnw,
    fun p ⟨b, hb, hp⟩ ho ↦ ?_, fun l hl i hi hp ↦ M.frame.got l hl i hi (hin _ hp), ?_⟩, he, hin⟩
  · rw [List.mem_singleton.1 hb] at hp
    exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hin p hp⟩ ho
  · unfold Apart
    right
    rw [e2, he]
    omega

/-- **`next`'s precondition** at its call `st1` (RSP `R - 8`, memory changed since the state only
in the handler's own writes), the iterator at `o(%rsp)` (RDI) and the words it points to in
memory: the program at `128`, the pc at `136`, `base` at `1396`, the residual `Ok` at `528`. -/
theorem shunt_pre (H : OpPre c)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes))
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d) {st1 : MachineData}
    (hk1 : Kept d.dmem st1.dmem) (hso1 : SameOutside d.dmem st1.dmem (OwnW c T))
    (hr1 : rspOf st1 = c.R - 8#64)
    (SC : SegCallPre c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 st1)
    {o : Nat} (ho : 1856 ≤ o) (ho2 : o + 32 ≤ 2800) (hrdi : reg st1 .rdi = c.R + BitVec.ofNat 64 o)
    {base j n : Nat}
    (hw0 : WordAt st1.dmem (reg st1 .rdi) 8 (c.R + 128#64).toNat)
    (hw8 : WordAt st1.dmem (reg st1 .rdi + 8#64) 8 (c.R + 1396#64).toNat)
    (hwj : WordAt st1.dmem (reg st1 .rdi + 16#64) 4 j)
    (hwn : WordAt st1.dmem (reg st1 .rdi + 20#64) 4 n)
    (hw24 : WordAt st1.dmem (reg st1 .rdi + 24#64) 8 (c.R + 528#64).toNat)
    (hbase : WordAt st1.dmem (c.R + 1396#64) 4 base)
    (hres : WordAt st1.dmem (c.R + 528#64) 8 (2 ^ 64 - 1)) :
    ShuntNextPre c.rt c.S σ1 (c.R + 128#64) (c.R + 1396#64) (c.R + 528#64)
      (BitVec.ofNat 64 c.prog) c.pc base j n st1 := by
  have HF := H.toHFrame
  have HP := H.toHCore.toPieceCore
  have hT := HF.on.rt.1.1
  rw [HF.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hstk : (rspOf st1 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hr1, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  -- the frame's words the handler does not write, kept to the call
  have kw : ∀ {x n v : Nat}, 0 < n → x + n ≤ 2800 → (∀ w ∈ fwOffs, x + n ≤ w.1 ∨ w.1 + w.2 ≤ x) →
      WordAt c.m0.dmem (c.R + BitVec.ofNat 64 x) n v →
      WordAt st1.dmem (c.R + BitVec.ofNat 64 x) n v := fun hn hx hfw hw ↦
    (ErrKit.kept_word H M.toOpEnd hn hx hfw hw).of_agree fun i hi ↦
      hso1 _ (word_not_ownW H M hx hfw i hi)
  have hprog : WordAt st1.dmem (c.R + 128#64) 8 c.prog :=
    kw (x := 128) (by decide) (by decide) (by decide) HP.locals.progW
  have hpc : WordAt st1.dmem (c.R + 128#64 + 8#64) 4 c.pc := by
    rw [BitVec.add_assoc]
    exact kw (x := 136) (by decide) (by decide) (by decide) HP.locals.pcW
  have hprogLt : c.prog < 2 ^ 64 := by
    have := ProverX64V3Clmul.Trace.wordOf_lt' st1.dmem (c.R + 128#64) 8
    rw [hprog.2] at this; simpa using this
  have hprog' : WordAt st1.dmem (c.R + 128#64) 8 (BitVec.ofNat 64 c.prog).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprogLt]; exact hprog
  -- what `ExecError::new` reads
  have hrd := errReadsT H hR M hr1 (fun p hw hT ↦ hso1 p (fun h ↦ h.elim
    (fun h ↦ hw (.inr h.1)) hT))
  obtain ⟨-, hsoff, hconsts, hfoot⟩ := hrd
  have hsoffStack : SitesOffStack st1 c.S (BitVec.ofNat 64 c.prog) := by
    intro d' hd'
    refine (errReadsT (m' := { st1 with dmem := d' }) H hR M hr1 fun p hw hT ↦ ?_).1
    refine (hd' p fun hs ↦ hw ?_).trans (hso1 p (fun h ↦ h.elim (fun h ↦ hw (.inr h.1)) hT))
    exact HP.w_of_scratch hr1 hs
  obtain ⟨Os, es, ins⟩ := frame_outOk H M hk1 hr1 (x := o + 16) (n := 4) (by decide) (by omega)
  obtain ⟨Or, er, -⟩ := frame_outOk H M hk1 hr1 (x := 528) (n := errBytes) (by decide)
    (by decide)
  obtain ⟨Oi, ei, -⟩ := frame_outOk H M hk1 hr1 (x := o) (n := 32) (by decide) (by omega)
  obtain ⟨Oe, ee, -⟩ := frame_outOk H M hk1 hr1 (x := 128) (n := 12) (by decide) (by decide)
  obtain ⟨Ob, eb, -⟩ := frame_outOk H M hk1 hr1 (x := 1396) (n := 4) (by decide) (by decide)
  have hr16 : reg st1 .rdi + 16#64 = c.R + BitVec.ofNat 64 (o + 16) := by
    rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hE : errBytes = 104 := rfl
  unfold ShuntNextPre
  refine ⟨SC.rt, SC.df, SC.align, hw0, hw8, hwj, hwn, hw24, hprog', hpc, hbase, hres,
    by rw [hr16]; exact Os, Or, ?_, hsoffStack, hsoff, hconsts, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hr16]; unfold Apart; rw [es, er, hE]; omega
  · rw [hrdi]; exact Oi.2.1
  · rw [hrdi]; exact Oi.2.2.2.2
  · exact Oe.2.1
  · exact Oe.2.2.2.2
  · rw [hrdi]; unfold Apart; rw [ei, ee]; omega
  · exact Ob.2.1
  · exact Ob.2.2.2.2
  · rw [hrdi]; unfold Apart; rw [ei, eb]; omega
  · intro q hq hin
    rw [hr16] at hin
    exact (hfoot q hq).1 (.inr (ins q hin))
  · intro r hr
    rw [hr16]
    obtain ⟨hnwr, -, hby⟩ := HP.errConsts.2 r hr
    refine apart_of_bytes (x := r) (b := (c.R + BitVec.ofNat 64 (o + 16), 4)) hnwr Os.2.1
      (errConstRegions_pos' r hr) (show 0 < 4 by decide) fun p hp hq ↦ ?_
    obtain ⟨-, hw, -⟩ := hby (p - r.1).toNat hp
    rw [base_off] at hw
    exact hw (.inr (ins p hq))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
