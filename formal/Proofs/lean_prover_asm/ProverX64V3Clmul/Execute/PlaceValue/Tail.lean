module

public import ProverX64V3Clmul.Execute.PlaceValue.Facts
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.X64.CallRule
import Elf.X64.Sym.Cfg.RtPost
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `place_value` (x86-64): the tail call of `free`

- `tailD`: a tail call's leaf (`tailOk`) from a cut whose dirty ranges miss the return address;
- `frame_of`: the runtime's `Frame` from the entry, the result its only gift;
- `RtNow.free2`: the runtime after `free` of the second of two blocks;
- `tail_step`: the tail call of `free(copy)` returns to the caller with `PlaceValueSpec`'s
  postcondition.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)
open ProverX64V3Clmul.Execute.SegWalk (placedBytes LimbsAt)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.get_eq RtPre.of_frame
  scratch_iff scratchRet_iff free_call_off)
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt NotOwned LiveSwap InRegions)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverAsm.Model.Execute (placeValue)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

public section

/-! ## A tail call -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz' : Nat} {Out' : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState}

/-- **A tail call's leaf** (`tailOk`): RSP and the return address the entry's, the callee-saved
registers the caller's, memory as `A`'s frame and the leaf's writes allow. The return address is
none of `A`'s dirty ranges, of `H`, of `Out'` or of what was not data memory. -/
theorem tailD {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz' Out' H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hok : tailOk fsz' A.toCut S lim = true)
    (hd : ∀ i < 8, ¬InLim (A.envAt k g st.data) A.dirty (rspOf m0 + BitVec.ofNat 64 i))
    (hnw : fsz' ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hret : ∀ i < 8, ¬(H g (rspOf m0 + BitVec.ofNat 64 i) ∨ Out' (rspOf m0 + BitVec.ofNat 64 i) ∨
      Unm m0 (rspOf m0 + BitVec.ofNat 64 i))) :
    rspOf st'.data = rspOf m0 ∧ retOf st'.data = retOf m0 ∧
      (∀ q, calleeSaved q = true → st'.data.regs.get64 q = m0.regs.get64 q) ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out' q ∨ Unm m0 q) := by
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsp, h17⟩, hcs⟩, hlim⟩, hlo⟩ := hok
  have hb0 : ∀ b sz, (A.envAt k g st.data).regions[0]? = some (b, sz) → b = g 17 := by
    intro b sz hb
    change (A.regions g)[0]? = _ at hb
    rw [Cut.regions_get] at hb
    cases hq : A.rs[0]? with
    | none => rw [hq] at h17; cases h17
    | some q =>
      rw [hq] at h17 hb
      simp only [Option.map_some, Option.some.injEq] at h17 hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj hb
      rw [h17]
  have hbase : (A.envAt k g st.data).base 0 = g 17 := by
    cases hq : (A.envAt k g st.data).regions[0]? with
    | none =>
      change (A.regions g)[0]? = _ at hq
      rw [Cut.regions_get] at hq
      cases hq' : A.rs[0]? with
      | none => rw [hq'] at h17; cases h17
      | some _ => rw [hq'] at hq; cases hq
    | some q => rw [Env.base_eq hq]; exact hb0 q.1 q.2 hq
  have h17v : g 17 = rspOf m0 - BitVec.ofNat 64 fsz' := hA.fixed.base_eq
  have hrsp : rspOf st'.data = rspOf m0 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((fsz' : Nat) : Int) = _
    rw [hbase, BitVec.ofInt_natCast, h17v, BitVec.sub_add_cancel]
  have hsame : SameOutside m0.dmem st'.data.dmem
      (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out' q ∨ Unm m0 q) := by
    refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun q h ↦ ?_
    rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (inLim_append.mpr (.inr h))
  refine ⟨hrsp, ?_, fun q hq ↦ ?_, hsame⟩
  · rw [retOf_eq_word, retOf_eq_word, hrsp]
    unfold word
    rw [Sym.loadInt_congr fun i hi ↦ hsame _ fun h ↦ ?_]
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact hd i hi h
      · obtain ⟨p, hp, b, sz, hbp, h1, h2⟩ := h
        have hp' : p.1 = 0 ∧ p.2.2 ≤ fsz' := hlo p hp
        rw [hp'.1] at hbp
        have hb := hb0 b sz hbp
        have hbN : b.toNat = (rspOf m0).toNat - fsz' := by
          have hlt := (rspOf m0).isLt
          rw [hb, h17v, BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show fsz' < 2 ^ 64 by omega)]
          omega
        have hiN : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i :=
          Sym.toNat_add_ofNat _ _ (by omega)
        omega
    · exact hret i hi h
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q

end

/-! ## Frames -/

section
variable [Kraken.Labels] {c : Call}

/-- **The runtime after `free`** of the second of the function's two blocks. -/
theorem RtNow.free2 {σ' σ'' : RtState} {q1 q : BitVec 64 × Nat} {d1 d2 : MachineData} {S : Nat}
    (hrt : RtNow c σ' [q1, q] d1) (hk : KeptOff c.σ.own c.m0.dmem d1.dmem) (hne : q1 ≠ q)
    (hpost : RtPostFree c.rt S σ' σ'' (InRange q.1 q.2) d1 d2) (hlive : σ''.live = σ'.live.erase q)
    (hhk : HoleKept d1 d2) : RtNow c σ'' [q1] d2 := by
  have hl : σ''.live = [q1] ++ c.σ.live := by
    rw [hlive, hrt.live, List.cons_append, List.cons_append,
      List.erase_cons_tail (by simpa using hne), List.erase_cons_head, List.cons_append,
      List.nil_append]
  refine ⟨hpost.rtAt, fun p hp => ?_, hl, fun b hb => ?_,
    hrt.hole.trans hhk, hrt.threads.trans hpost.threads⟩
  · rcases hpost.2.2.2.2.1 p hp with h | h | h
    · exact hrt.own p h
    · exact heapish_of_none hk h
    · exact hrt.heapish_in (List.mem_cons_of_mem _ (List.mem_singleton_self _)) h
  · have hb' : b ∈ [q1, q] := by
      simp only [List.mem_singleton] at hb
      exact hb ▸ List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hrt.handed b hb'
    have hbl : b ∈ σ''.live := by rw [hl]; exact List.mem_append_left _ hb
    exact ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, hpost.2.2.1.1 b hbl i hi,
      (h3 i hi).2.2⟩⟩

variable (he : Entry c)
include he

/-- The result is off the function's stack and return address. -/
theorem out_gift {p : BitVec 64} (h : InRange c.out placedBytes p) : ¬scratchRet c.m0 c.T p := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨-, hnw, -, -, hap⟩ := he.out
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h3] at hap
  rw [inRange_iff hnw] at h
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3]
  omega

omit he in
/-- **The runtime's `Frame` from the entry**: to a state with the runtime at `σ'`, whose memory
changed only in `R` (the function's stack and the result), in heapish bytes, in outer memory or
where the entry had no data memory. -/
theorem frame_of {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → scratch c.m0 c.T a ∨ InRange c.out placedBytes a)
    (hs : SameOutside c.m0.dmem d.dmem (fun a => R a ∨ Heapish c a ∨ Out c a ∨ Unm c.m0 a)) :
    Frame c.rt c.σ σ' (scratch c.m0 c.T) (InRange c.out placedBytes) c.m0 d := by
  have hT : c.T = c.S + fsz := rfl
  refine ⟨fun p hp => hk p fun h => hp (.inl h), hrt.at'.1, hrt.at'.2.1, fun p hp => hs p fun h => hp ?_, fun p hp => ?_, hrt.at'.2.2,
    hrt.threads⟩
  · rcases h with h | h | h | h
    · rcases hR p h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        unfold InRange at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt.own p hp with h | h
    · exact .inl h
    · exact .inr (.inl h)

end

/-! ## The tail call -/

variable [Host] {k : Nat} {c : Call}

/-- **A tail call of `free`** on the run `E`, of a live block that is not frozen (`KeccakGkr.free_call_off`). -/
theorem free_call_E {E : RunCfg} (hE : E.Ok) {S n : Nat} (hb : E.rt.budget ≤ S) {σ : RtState} {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Kraken.label! "free") (hpre : RtPre E.rt S σ st.data) (hdf : st.data.df = false) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hfz : ∀ q, InRange (reg st.data .rdi) n q → ¬ E.Frozen st.data.dmem q) (hstk : E.OnStk S st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.df = false →
      Frame E.rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → HoleKept st.data st'.data → Eventually E.tr R st') : Eventually E.tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bindR ((hE.freeFn hb σ n).spec d ⟨⟨hpre, hlive, hoff, (by call_rule hdf), hfz⟩, hstk⟩) fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhk⟩
  · exact absurd h0 (hpre.2.2.1.2.2 _ hlive).2.2.1
  · exact cont st' σ' h1 h2 hpost.regs h4 (Frame.of_postRel hpost fun _ h ↦ h) hl hhk

/-- **The tail call of `free(copy)`**: the return to the caller with `PlaceValueSpec`'s
postcondition. -/
theorem tail_step (hE : c.E.Ok) (hbud : c.E.rt.budget ≤ c.S) (he : Entry c) (w : WalkSet c.cc.val) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz (Out c) noH (tailC c.cc.val) (Pt c) g st (rtRel c.σ.own)) : Goal c st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hok, hrdiT⟩ := w.ok
  have hrs : (tailC c.cc.val).rs =
      baseRs ++ [(30, 16 * nOf c.cc.val), (31, 16 * nOf c.cc.val)] := rfl
  have hlab : (tailC c.cc.val).labels = baseLabels := rfl
  have hP := hA.p
  have hn := nOf_le c.cc
  have hcl := c.cc.isLt
  have hk20 : keccakValueBytes = 20 := rfl
  obtain ⟨σ', hrt0⟩ := hP.rt
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hT : c.T = c.S + fsz := rfl
  have hF : fsz = 192 := rfl
  have hq31 : (g 31, c.blk) ∈ [(g 31, c.blk), (g 30, c.blk)] := List.mem_cons_self
  have hq30 : (g 30, c.blk) ∈ [(g 31, c.blk), (g 30, c.blk)] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hblk0 : 0 < c.blk := by simp only [Call.blk, Call.n]; omega
  set E := (tailC c.cc.val).envAt k g st.data with hV
  have h0 : E.regions[0]? = some (c.base, fsz + 8) := region0 hrs hA
  have h1 : E.regions[1]? = some (c.out, 56) := region1 hrs hA
  have h12 : E.regions[12]? = some (g 30, c.blk) := rfl
  have h13 : E.regions[13]? = some (g 31, c.blk) := rfl
  have hfnw := he.frame_clean.1
  unfold NoWrap at hfnw
  -- the return address is the frame's last 8 bytes
  have hra : ∀ i < 8, rspOf c.m0 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (fsz + i) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  -- the two blocks are apart
  have hap : Apart (g 31) c.blk (g 30) c.blk := by
    have hd := hrt0.at'.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hrt0.live] at hd
    simp only [List.cons_append, List.pairwise_cons] at hd
    exact hd.1 _ List.mem_cons_self
  have hne : (g 31, c.blk) ≠ (g 30, c.blk) := fun h => by
    rw [Prod.mk.injEq] at h
    rw [h.1] at hap
    unfold Apart at hap
    omega
  -- a byte of a dirty range: the frame below the return address, the result or a block
  have hdirty : ∀ a, InLim E (tailC c.cc.val).dirty a → scratch c.m0 c.T a ∨
      InRange c.out placedBytes a ∨ InRange (g 30) c.blk a ∨ InRange (g 31) c.blk a := by
    intro a ⟨q, hq, rest⟩
    simp only [tailC, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · obtain ⟨b, sz, hb, h1', h2'⟩ := rest
      change E.regions[0]? = _ at hb
      rw [h0] at hb
      cases hb
      refine .inl ((scratch_iff (by omega)).mpr ?_)
      dsimp only at h1' h2'
      omega
    · exact .inr (.inl (inRange_of_lim h1 (Nat.le_refl _) he.out_clean.1 rest))
    · exact .inr (.inr (.inl (inRange_of_lim h12 (Nat.le_refl _)
        (hrt0.handed _ hq30).2.1 rest)))
    · exact .inr (.inr (.inr (inRange_of_lim h13 (Nat.le_refl _)
        (hrt0.handed _ hq31).2.1 rest)))
  have hrd : ∀ i < 8, ¬InLim E (tailC c.cc.val).dirty (rspOf c.m0 + BitVec.ofNat 64 i) := by
    intro i hi h
    have hiN : (rspOf c.m0 + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases hdirty _ h with h | h | h | h
    · rw [scratch_iff (by omega), hiN] at h
      omega
    · have hap' := he.out_frame
      have hnw := he.out_clean.1
      unfold NoWrap at hnw
      unfold Apart at hap'
      rw [inRange_iff hnw, hiN] at h
      omega
    · rw [hra i hi] at h
      exact heapish_not_clean (hrt0.heapish_in hq30 h) he.frame_clean (i := fsz + i) (by omega) rfl
    · rw [hra i hi] at h
      exact heapish_not_clean (hrt0.heapish_in hq31 h) he.frame_clean (i := fsz + i) (by omega) rfl
  have hW : writesWithin w.sT lim0 = true := by
    have h := hok
    simp only [tailOk, Bool.and_eq_true] at h
    exact h.1.2
  have hin := cut_in hE he hrs hlab rfl hA hrt0 (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨rfl, hq30⟩
      · exact ⟨rfl, hq31⟩) (by simp [tailC, mk, dirtyAll])
  refine At2.walkE hE hp hA hin w.hT ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match E w.sT st'.data := hm
  have hpc : st'.pc = Kraken.label! "free" := hpc
  obtain ⟨hrsp, hret, hsav, hsame⟩ := tailD hA hm hok hrd ⟨by omega, r2⟩ fun i hi h => by
    rw [hra i hi] at h
    rcases h with h | h | h
    · exact h
    · exact he.frame_clean.2.2 _ (by omega) h
    · have := he.frame_clean.2.1 (fsz + i) (by omega)
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  have hso := hm.sameOutside_within hA.wf hW
  have hk1 : KeptOff c.σ.own c.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 : RtNow c σ' [(g 31, c.blk), (g 30, c.blk)] st'.data :=
    RtNow.leaf hA hrt0 hm hW (frame_writes he hrs hA hrt0)
  have hf1 : Frame c.rt c.σ σ' (scratch c.m0 c.T) (InRange c.out placedBytes) c.m0 st'.data := by
    refine frame_of hrt1 hk1 (R := fun a => scratch c.m0 c.T a ∨ InRange c.out placedBytes a)
      (fun a h => h) (hsame.mono fun a h => ?_)
    rcases h with h | h | h | h
    · rcases inLim_append.mp h with h | h
      · rcases hdirty a h with h | h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr (.inl (hrt0.heapish_in hq30 h))
        · exact .inr (.inl (hrt0.heapish_in hq31 h))
      · obtain ⟨q, hq, b, sz, hb, h1', h2'⟩ := h
        simp only [lim0, List.mem_singleton] at hq
        subst hq
        change E.regions[0]? = _ at hb
        rw [h0] at hb
        cases hb
        refine .inl (.inl ((scratch_iff (by omega)).mpr ?_))
        dsimp only at h1' h2'
        omega
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hpre : RtPre c.rt c.S σ' st'.data :=
    RtPre.of_frame he.rt hf1 hrsp (by omega) fun p h => out_gift he h
  have hrdi : reg st'.data .rdi = g 30 := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdiT]
    show E.base 12 + BitVec.ofInt 64 0 = g 30
    rw [Env.base_eq h12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hlive : (reg st'.data .rdi, c.blk) ∈ σ'.live := by
    rw [hrdi, hrt1.live]
    exact List.mem_append_left _ hq30
  have hin' : ∀ a, scratchRet st'.data c.S a → scratchRet c.m0 c.T a := fun a h => by
    rw [scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp] at h
    rw [scratchRet_iff (by omega) (by omega)]
    omega
  refine free_call_E hE hbud hpc hpre (hm.df.trans hP.df) hlive
    (fun i hi h => he.not_scratchRet_of_heapish (hrt1.heapish hq30 i hi) (hin' _ (by rw [← hrdi]; exact h)))
    (fun q hq => not_frozen he hf1.2.2.2.1 (hrt1.heapish_in hq30 (by rw [← hrdi]; exact hq)))
    (fun q hq => he.pin.stk q (hin' q hq))
    fun st2 σ'' hpc2 hrsp2 hsv2 hdf2 hf2 hl2 hhk => .done _ (.inl ⟨by rw [hpc2, hret],
      by rw [hrsp2, hrsp], ?_⟩)
  rw [hrdi] at hf2 hl2
  have hrt2 : RtNow c σ'' [(g 31, c.blk)] st2.data :=
    RtNow.free2 hrt1 hk1 hne ⟨⟨hsv2, hf2.1⟩, hf2.2⟩ hl2 hhk
  -- the bytes the post reads: the result and the result's block, kept from `st`
  have hkeep : ∀ a, (InRange c.out placedBytes a ∨ InRange (g 31) c.blk a) →
      st2.data.dmem.get? a = st.data.dmem.get? a := by
    intro a ha
    have hh31 : InRange (g 31) c.blk a → Heapish c a := fun h => hrt1.heapish_in hq31 h
    have hnf : ¬InLim E lim0 a := by
      rcases ha with h | h
      · intro hl
        have hin := inLim_frame hrs hA hl
        have hap' := he.out_frame
        have hnw := he.out_clean.1
        unfold NoWrap at hnw
        unfold Apart at hap'
        rw [inRange_iff hnw] at h
        rw [inRange_iff (by omega)] at hin
        omega
      · exact not_inLim_frame he hrs hA (hh31 h)
    have hmap : (st'.data.dmem.get? a).isSome := by
      rcases ha with h | h
      · exact (he.out_clean.mapped hk1).isSome_of_inRange h
      · exact (hrt1.handed _ hq31).1.isSome_of_inRange h
    rw [Frame.get_eq hf2 ?_ ?_ ?_ hmap, hso _ hnf]
    · rfl
    · rcases ha with h | h
      · have hnw := he.out_clean.1
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
        exact not_own_clean hrt1.own he.out_clean hi
      · exact (hrt1.safe_in hq31 h).1
    · intro hs
      have hs' : scratchRet c.m0 c.T a := by
        rw [scratch_iff (by rw [hrsp]; omega), hrsp] at hs
        unfold scratchRet
        rw [inRange_iff (by rw [r3]; omega), r3]
        omega
      rcases ha with h | h
      · exact out_gift he h hs'
      · exact he.not_scratchRet_of_heapish (hh31 h) hs'
    · intro hg
      rcases ha with h | h
      · have hnw := he.out_clean.1
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
        exact heapish_not_clean (hrt1.heapish_in hq30 hg) he.out_clean hi rfl
      · have hnw1 := (hrt1.handed _ hq31).2.1
        have hnw0 := (hrt1.handed _ hq30).2.1
        exact not_inRange_both hap hnw1 hnw0 h hg
  have word : ∀ {a : BitVec 64} {v : Nat},
      (∀ i < 8, InRange c.out SegWalk.placedBytes (a + BitVec.ofNat 64 i)) →
      WordAt st.data.dmem a 8 v → WordAt st2.data.dmem a 8 v := fun hin h =>
    ⟨fun i hi => by rw [hkeep _ (.inl (hin i hi))]; exact h.1 i hi, by
      rw [← h.2]
      unfold wordOf
      congr 1
      refine List.map_congr_left fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [hkeep _ (.inl (hin i hi))]⟩
  have outIn : ∀ o, o + 8 ≤ 56 → ∀ i < 8,
      InRange c.out SegWalk.placedBytes (c.out + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by
      rw [addr_add]
      exact inRange_of_lt _
        (show o + i < SegWalk.placedBytes by simp only [SegWalk.placedBytes]; omega)
  have outIn0 : ∀ i < 8, InRange c.out SegWalk.placedBytes (c.out + BitVec.ofNat 64 i) :=
    fun i hi => inRange_of_lt _
      (show i < SegWalk.placedBytes by simp only [SegWalk.placedBytes]; omega)
  have hle : 2 * c.cc.val + keccakValueBytes ≤ 16 * c.prior.length := by
    rw [he.len, hk20]; simp only [Call.n, nOf]; omega
  have hlen : (placeValue c.prior c.lanes c.cc).length = c.n := by
    rw [placeValue_eq, List.length_map, List.length_range, he.len]
  have hnn : (BitVec.ofNat 64 c.n).toNat = c.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Call.n]; omega)]
  have hcap0 : BitVec.ofNat 64 c.n ≠ 0 := fun h => by
    have : c.n = 0 := by rw [← hnn, h]; rfl
    simp only [Call.n] at this
    omega
  have hblock : (VecHdr.mk (BitVec.ofNat 64 c.n) (g 31)).block 16 = [(g 31, c.blk)] := by
    rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hcap0), hnn]
  refine ⟨hdf2, σ'', ⟨BitVec.ofNat 64 c.n, g 31⟩, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the runtime's post
    have nh : ∀ p, ¬ (c.σ.own p ∨ False) → (c.m0.dmem.get? p).isSome → ¬ Heapish c p := fun p hp hm h =>
      h.elim (fun h => hp (.inl h)) (KeccakGkr.not_isNone_of_isSome hm)
    refine ⟨⟨fun r hr => (hsv2 r hr).trans (hsav r hr), fun p hp hm => hf2.kept_at (hk1 p (fun h => hp (.inl h)) hm)
        (fun h => nh p hp hm (hrt1.own p h)) fun h => nh p hp hm (hrt1.heapish_in hq30 h)⟩,
      (KeccakGkr.Frame.shrink ((hf1.trans hf2).mono (fun p h => h.elim id fun h => ?_) fun _ h => h)
        fun p h => h.elim .inl fun h => (hrt1.heapish_in hq30 h).elim (fun h => .inr (.inl h))
          fun h => .inr (.inr h)).2⟩
    rw [scratch_iff (by rw [hrsp]; omega), hrsp] at h
    exact (scratch_iff (by omega)).mpr ⟨by omega, h.2⟩
  · -- none of the result is the runtime's
    intro p hp hown
    obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_singleton] at hr
    subst hr
    have hnw := he.out_clean.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hin
    obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
    exact not_own_clean hrt2.own he.out_clean hi hown
  · -- the `Vec`'s header
    rw [hlen]
    exact ⟨by rw [hnn]; exact word outIn0 hP.cap,
      word (outIn 8 (by decide)) hP.ptr, word (outIn 16 (by decide)) hP.len, Nat.le_of_eq hnn.symm⟩
  · -- the cells
    rw [placeValue_eq]
    refine limbsAt_of_bytes (spliced_length _ _ hle) fun i hi => ?_
    have hi' : i < c.blk := by simp only [Call.blk]; rw [← he.len]; exact hi
    rw [hkeep _ (.inr (inRange_of_lt _ hi')), hP.spl i hi']
  · -- the fills
    intro i hi
    exact word (outIn (24 + 8 * i) (by omega)) (hP.fills i hi)
  · -- the live blocks
    intro b
    rw [hblock, hrt2.live]
    simp only [List.mem_append, List.not_mem_nil, not_false_eq_true, and_true]
    exact Or.comm
  · -- the result's block, handed out
    rw [hblock]
    exact hrt2.handed
  · -- the hole
    exact hrt2.hole

end

end ProverX64V3Clmul.Execute.PlaceValue
