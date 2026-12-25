module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Step

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: a runtime call's state

- `specOrStop_rsp`: a contract's return with RSP 8 above;
- `chg_rt`: what a call into the runtime changed, for `callRtM`;
- `St_call`: the placed write's state after a call into the runtime, its gift the handler's frame
  bytes or blocks of `T` it takes back;
- `inLim_frame`: a frame range as a cut's range.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {k : Nat} {q : PC}

/-- **A contract's return** with RSP 8 above. -/
theorem specOrStop_rsp {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrStop e P Q) :
    SpecOrStop e P (fun m m' ↦ Q m m' ∧ rspOf m' = rspOf m + 8#64) :=
  fun m hm ↦ (h m hm).mono fun _ h' ↦ h'.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, h2⟩) id

/-- A contract is one that may also stop. -/
theorem specOrStop_of' {e : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (h : NativeRustcX64.Spec e Pc Qc) : SpecOrStop e Pc Qc :=
  fun m hm ↦ (h m hm).mono fun _ h' ↦ .inl h'

/-- **A frame range as a cut's range**: `n` bytes at `R + x`, region `0` the frame from `R - 8`. -/
theorem inLim_frame (P : q.r.Loc) {env : Env} (h0 : env.regions[0]? = some (q.r.c.R - 8#64, 2808))
    {x n : Nat} (hx : x + n ≤ 2800) (hn : 0 < n) {a : BitVec 64}
    (ha : InRange (q.r.c.R + BitVec.ofNat 64 x) n a) :
    InLim env [(0, x + 8, x + 8 + n)] a := by
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  have e : (q.r.c.R + BitVec.ofNat 64 x).toNat = q.r.c.R.toNat + x :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have hnw : NoWrap (q.r.c.R + BitVec.ofNat 64 x) n := by unfold NoWrap; rw [e]; omega
  have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 ha
  rw [e] at this
  exact ⟨_, List.mem_singleton_self _, _, _, h0, by dsimp only; rw [e8]; omega,
    by dsimp only; rw [e8]; omega⟩

/-- **What a call into the runtime changed** (from `st1`, RSP `R - 8`, under `PAt` at `d` with the
runtime's bytes the piece's entry's outer memory or unmapped then): the gift `G`, inside the
cut's ranges `clim`, or the callees' outer memory or unmapped at the entry, in none of the cut's
regions from `3` on (`free`'s GOT slot, blocks of `T`). -/
theorem chg_rt {T : List Region} {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr} {d : MachineData}
    (M : PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T d)
    (hown : ∀ p, σ1.own p → q.r.O p ∨ Unm q.r.m p) (hk0 : Kept q.r.m.dmem d.dmem)
    {st1 : MachineData} (hk1 : Kept d.dmem st1.dmem) (hr1 : rspOf st1 = q.r.c.R - 8#64)
    {σ2 : RtState} {G : BitVec 64 → Prop} {m2 : MachineData}
    (hrt : RtPost q.r.c.rt q.r.c.S σ1 σ2 G st1 m2) {env : Env} {more : List Region}
    (hreg : env.regions = (q.r.c.R - 8#64, 2808) :: (q.r.c.sa, 272) :: (gotAddr "malloc", 8) ::
      (gotAddr "free", 8) :: more) (hmore : ∀ b ∈ more, b ∈ T)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim env clim a) :
    ∀ a, m2.dmem.get? a ≠ st1.dmem.get? a → InLim env clim a ∨ ((q.r.O a ∨ Unm q.r.m a) ∧
      ∀ j b n, 3 ≤ j → env.regions[j]? = some (b, n) → ∀ i < n, b + BitVec.ofNat 64 i ≠ a) := by
  intro a hne
  have hgs := M.on.rt.2.2.2.2.1
  obtain ⟨hfw, -, hfo⟩ := hgs.1 _ free_mem
  -- a byte of the cut's regions from `3` on: `free`'s GOT slot or a block of `T`
  have hreg3 : ∀ j b n, 3 ≤ j → env.regions[j]? = some (b, n) →
      (b = gotAddr "free" ∧ n = 8) ∨ (b, n) ∈ T := by
    intro j b n hj hb
    rw [hreg] at hb
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
    simp only [List.getElem?_cons_succ] at hb
    rcases j' with _ | j'
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨hb.1.symm, hb.2.symm⟩
    · simp only [List.getElem?_cons_succ] at hb
      exact .inr (hmore _ (List.mem_of_getElem? hb))
  have hTL : ∀ {b : Region}, b ∈ T → b ∈ (q.la, 24) :: hk'.block lanesBytes ++ T :=
    fun hb ↦ List.mem_append_right _ hb
  have hc : σ1.own a ∨ scratch st1 q.r.c.S a ∨ G a ∨ (st1.dmem.get? a).isNone := by
    by_contra hn
    exact hne (hrt.2.2.2.1 a hn)
  rcases hc with ho | hs | hg | hu
  · refine .inr ⟨hown a ho, fun j b n hj hb i hi he ↦ ?_⟩
    subst he
    rcases hreg3 j b n hj hb with ⟨rfl, rfl⟩ | hT
    · exact hfo i hi ho
    · exact M.L_not_own (hTL hT) (inRange_off0 (b := b) (n := n) hi) ho
  · have hs' : InRange (q.r.c.R - 8#64 - BitVec.ofNat 64 q.r.c.S) q.r.c.S a := by
      unfold scratch at hs; rwa [hr1] at hs
    refine .inr ⟨.inl (.inl (.inr (.inl hs'))), fun j b n hj hb i hi he ↦ ?_⟩
    subst he
    have hsr : scratchRet d (q.r.c.S + 8) (b + BitVec.ofNat 64 i) := scratch_ret M hr1 hs
    rcases hreg3 j b n hj hb with ⟨rfl, rfl⟩ | hT
    · refine M.on.rt.2.2.2.2.2 "free" free_mem i hi hsr
    · have hstk : NoWrap (rspOf d - BitVec.ofNat 64 (q.r.c.S + 8)) (q.r.c.S + 8 + 8) :=
        ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
      refine not_inRange_of_apart' (M.mapped _ (hTL hT)).2.1 hstk ?_
        (inRange_off0 (b := b) (n := n) hi) hsr
      rw [M.rsp, ← M.entry.1, stack_eq M.entry.1]
      exact M.off.stack _ (hTL hT)
  · exact .inl (hG a hg)
  · refine .inr ⟨.inr (isNone_of_kept hk0 (isNone_of_kept hk1 hu)),
      fun j b n hj hb i hi he ↦ ?_⟩
    subst he
    rcases hreg3 j b n hj hb with ⟨rfl, rfl⟩ | hT
    · exact not_isNone_of_isSome (hk1 _ (hfw.1 i hi)) hu
    · exact not_isNone_of_isSome (hk1 _ ((M.mapped _ (hTL hT)).1 i hi)) hu

/-- **The placed write's state after a call into the runtime** from `st1` (RSP `R - 8`, memory
changed since `d` in the handler's own writes): the callee's `RtPost` with a gift `G` of the
handler's frame bytes or blocks `old` of `T` it takes back (`LiveSwap`), the blocks `new` handed
out; the runtime's bytes after it the piece's entry's outer memory or unmapped then. -/
theorem St_call (H : OpPre q.r.c) {T : List Region} {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr} {d : MachineData}
    (M : PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T d)
    (hown : ∀ p, σ1.own p → q.r.O p ∨ Unm q.r.m p)
    (hTb : ∀ b ∈ T, ∀ p, InRange b.1 b.2 p → q.r.O p ∨ Unm q.r.m p) (hk0 : Kept q.r.m.dmem d.dmem)
    {st1 : MachineData} (hk1 : Kept d.dmem st1.dmem)
    (hso1 : SameOutside d.dmem st1.dmem (OwnW q.r.c T)) (hr1 : rspOf st1 = q.r.c.R - 8#64)
    (hr15 : reg st1 .r15 = reg d .r15)
    {σ2 : RtState} {G : BitVec 64 → Prop} {m2 : MachineData}
    (hrt : RtPost q.r.c.rt q.r.c.S σ1 σ2 G st1 m2) (hrsp2 : rspOf m2 = rspOf st1 + 8#64)
    (hdf : m2.df = false) {old new : List Region}
    (hG : ∀ p, G p → (InRange (frameReg q.r.c.R).1 (frameReg q.r.c.R).2 p ∧ fw q.r.c p ∧
      ¬ rowsArea q.r.c.R p) ∨ InRegions old p)
    (hGo : ∀ p, G p → σ2.own p → InRegions old p ∧ (q.r.O p ∨ Unm q.r.m p))
    (hold : ∀ b ∈ old, b ∈ T) (hls : LiveSwap σ1 σ2 old new)
    (hnew : ∀ b ∈ new, Handed q.r.c.S σ1 σ2 (fun _ ↦ False) st1 m2 b.1 b.2 ∧ 0 < b.2)
    (hnd : Disjoint new) (hhk : HoleKept st1 m2) :
    q.St (tempsAfter T old new) m2 := by
  have hrsp : rspOf m2 = q.r.c.R := by rw [hrsp2, hr1]; exact BitVec.sub_add_cancel _ _
  -- the segment's word at `R`: none of the handler's writes, the runtime's, the stack's or `G`'s
  have hseg : ∀ i < 8, m2.dmem.get? (q.r.c.R + BitVec.ofNat 64 i) =
      d.dmem.get? (q.r.c.R + BitVec.ofNat 64 i) := by
    intro i hi
    have hnw := word_not_ownW (o := 0) (n := 8) H M (by decide) (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hnw
    have hF := (Arith.frame_range H.toHFrame (o := i) (k := 1) (by decide) (by omega)).2.2 _
      (by
        have := inRange_off0 (b := q.r.c.R + BitVec.ofNat 64 i) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    have hm : (d.dmem.get? (q.r.c.R + BitVec.ofNat 64 i)).isSome := M.segW.1 i hi
    refine (hrt.2.2.2.1 _ ?_).trans (hso1 _ hnw)
    rintro (h | h | h | h)
    · exact M.frame.notOwned _ ⟨_, List.mem_singleton_self _, hF⟩ h
    · exact frame_scratch_false M hr1 hF h
    · rcases hG _ h with hfr | ho
      · exact hnw (.inl hfr)
      · obtain ⟨b, hb, hin⟩ := ho
        exact M.T_not_frame ⟨b, hold b hb, hin⟩ hF
    · exact not_isNone_of_isSome (hk1 _ hm) h
  have M2 := PAt.call M hk1 hso1 (fun _ h ↦ h) hr1 hrt hG
    (fun p hp hf ho ↦ by
      obtain ⟨⟨b, hb, hin⟩, -⟩ := hGo p hp ho
      exact M.T_not_frame ⟨b, hold b hb, hin⟩ hf)
    hold hls hnew hnd hrsp hdf
    ((hrt.1.1 .r15 (by decide)).trans hr15)
    (M.segW.of_agree fun i hi ↦ hseg i hi) hhk
  refine ⟨σ2, h1, tb1, hk', M2, fun p hp ↦ ?_, fun b hb p hpb ↦ ?_⟩
  · rcases hrt.2.2.2.2.1 p hp with h | h | h
    · exact hown p h
    · exact .inr (isNone_of_kept (hk0.trans hk1) h)
    · exact (hGo p h hp).2
  · rcases List.mem_append.1 hb with hb | hb
    · exact hTb b (List.mem_filter.1 hb).1 p hpb
    · obtain ⟨hd, -⟩ := hnew b hb
      have hbyte := (hd.2.2 (p - b.1).toNat hpb).1
      rw [base_off] at hbyte
      rcases hbyte with h | h | h
      · exact hown p h
      · exact .inr (isNone_of_kept (hk0.trans hk1) h)
      · exact h.elim

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
