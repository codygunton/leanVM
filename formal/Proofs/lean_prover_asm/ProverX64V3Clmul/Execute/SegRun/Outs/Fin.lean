module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Call
import Elf.X64.Sym.Cfg.RtPost

/-!
# The outputs' drop (x86-64): the frame's writes and the ends

- `region0`, `frame_write`: a cut's frame, and a leaf's writes in it on the stack below the entry's
  RSP;
- `At2.tail`: a tail call's leaf (`tailOk`): RSP the entry's, the return address in place;
- `post_ret`, `post_free`: with every output dropped (`Inv c c.n`), the return, or the tail call
  of `free` on the buffer and its return, as `OutsDropPost` says.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region Disjoint BlocksLive LiveSwap
  VecHdrAt)
open ProverX64V3Clmul.Execute.SegRun

public section

variable {T : Type}

/-! ## The frame -/

section
variable [Host] {k : Nat} {c : Call T}

/-- Region 0 of a cut: the frame. -/
theorem region0 {B : Cut2} (hrs : B.rs.take 1 = [(17, frameSize + 8)])
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize Out H B P g st) :
    (B.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get]
  have : B.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (j := 1) (by decide), hrs]; rfl
  rw [this, Option.map_some, hA.fixed.base_eq]
  rfl

end

section
variable [Kraken.Labels] {c : Call T}

/-- A byte the frame's range of a leaf writes is on the stack below the entry's RSP. -/
theorem frame_write (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {a : BitVec 64}
    (ha : InLim env lim0 a) : scratch c.m0 (c.S + outsFrame) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + outsFrame ≤ (rspOf c.m0).toNat := r1
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + outsFrame) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - outsFrame := r4
  have hF : frameSize = 48 := rfl
  have hW : outsFrame = 48 := rfl
  simp only [hF] at h1 h2
  unfold scratch
  rw [inRange_iff (by rw [r3']; omega), r3']
  omega

end

/-! ## A tail call -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState}

/-- **A tail call's leaf** (`tailOk`): RSP and the return address the entry's, the callee-saved
registers the caller's, memory as `A`'s frame and the leaf's writes allow. The return address is
none of `H`, `Out` or what was not data memory, and the cut's dirty ranges are the frame's below
it. -/
theorem At2.tail (hA : At2 k m0 fsz Out H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hok : tailOk fsz A.toCut S lim = true)
    (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ fsz)
    (hnw : fsz ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hret : ∀ i < 8, ¬(H g (rspOf m0 + BitVec.ofNat 64 i) ∨ Out (rspOf m0 + BitVec.ofNat 64 i) ∨
      Unm m0 (rspOf m0 + BitVec.ofNat 64 i))) :
    rspOf st'.data = rspOf m0 ∧ retOf st'.data = retOf m0 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsp, h17⟩, hcs⟩, hlim⟩, hlo⟩ := hok
  have hk := hm.kept_ro hA.wf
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
  have h17v : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := hA.fixed.base_eq
  have hrsp : rspOf st'.data = rspOf m0 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((fsz : Nat) : Int) = _
    rw [hbase, BitVec.ofInt_natCast, h17v, BitVec.sub_add_cancel]
  have hsame : SameOutside m0.dmem st'.data.dmem
      (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
    refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun q h ↦ ?_
    rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (inLim_append.mpr (.inr h))
  refine ⟨hrsp, ?_, ⟨fun q hq ↦ ?_, hA.kept.trans hk⟩, hsame⟩
  · rw [retOf_eq_word, retOf_eq_word, hrsp]
    unfold word
    rw [Sym.loadInt_congr fun i hi ↦ hsame _ fun h ↦ ?_]
    rcases h with h | h
    · obtain ⟨p, hp, b, sz, hbp, h1, h2⟩ := h
      have hp' : p.1 = 0 ∧ p.2.2 ≤ fsz := by
        rcases List.mem_append.mp hp with hp | hp
        · exact hd p hp
        · exact hlo p hp
      rw [hp'.1] at hbp
      have hb := hb0 b sz hbp
      have hbN : b.toNat = (rspOf m0).toNat - fsz := by
        have hlt := (rspOf m0).isLt
        rw [hb, h17v, BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show fsz < 2 ^ 64 by omega)]
        omega
      have hiN : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i :=
        Sym.toNat_add_ofNat _ _ (by omega)
      omega
    · exact hret i hi h
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q
end

/-! ## The ends -/

section
variable [Kraken.Labels] {c : Call T}

/-- The buffer's block, of a capacity not `0`. -/
abbrev Call.blk (c : Call T) : Region := (c.h.ptr, outBytes * c.h.cap.toNat)

omit [Kraken.Labels] in
theorem Call.block_eq (c : Call T) (hcap : c.h.cap ≠ 0) : c.h.block outBytes = [c.blk] := by
  simp [VecHdr.block, show c.h.cap ≠ 0#64 from hcap]

omit [Kraken.Labels] in
theorem Call.all_cons (c : Call T) (hcap : c.h.cap ≠ 0) : c.all = c.blk :: outsBlocks c.bl c.n := by
  simp only [Call.all, outsAll, c.block_eq hcap, List.cons_append, List.nil_append]

omit [Kraken.Labels] in
theorem Call.all_nil (c : Call T) (hcap : c.h.cap = 0) : c.all = outsBlocks c.bl c.n := by
  simp [Call.all, outsAll, VecHdr.block, hcap]

/-- The buffer's block is none of the outputs'. -/
theorem Call.Entry.blk_not (he : c.Entry) (hcap : c.h.cap ≠ 0) :
    c.blk ∉ outsBlocks c.bl c.n := by
  intro hb
  have hd := he.disj.2
  have hall : outsAll c.h c.bl c.os.length = c.blk :: outsBlocks c.bl c.n := c.all_cons hcap
  rw [hall, List.pairwise_cons] at hd
  exact not_apart_self (he.pos c.blk (by rw [hall]; exact List.mem_cons_self ..))
    (hd.1 c.blk hb)

/-- **The return**, every output dropped and the buffer's capacity `0`. -/
theorem post_ret {σ' : RtState} {d : MachineData} (hI : Inv c c.n σ' d) (hsv : Saved c.m0 d) (hcap : c.h.cap = 0) :
    OutsDropPost c.rt c.S c.σ c.h c.bl c.n c.m0 d := by
  have hall : outsAll c.h c.bl c.n = outsBlocks c.bl c.n := c.all_nil hcap
  refine ⟨σ', ⟨hsv, hI.inv, hI.apart, hI.same.mono fun q h ↦ ?_, fun q hq ↦ ?_, hI.got, hI.threads⟩,
    by rw [hall]; exact hI.live, hI.df⟩
  · rw [hall]
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rw [hall]
    rcases hI.own q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end

section
variable [Host] {c : Call T}

/-- **The tail call of `free`** on the buffer, every output dropped: `free`'s return is the
drop's, as `OutsDropPost` says. -/
theorem post_free (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame)) {σ' : RtState}
    {d : MachineData} (hI : Inv c c.n σ' d) (hrsp : rspOf d = rspOf c.m0)
    (hret : retOf d = retOf c.m0) (hsv : Saved c.m0 d)
    (hrdi : reg d .rdi = c.h.ptr) (hcap : c.h.cap ≠ 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
      OutsDropPost c.rt c.S c.σ c.h c.bl c.n c.m0 st'.data) ⟨d, Kraken.label! "free"⟩ := by
  have hmem : c.blk ∈ c.all := by rw [c.all_cons hcap]; exact List.mem_cons_self ..
  obtain ⟨hl0, hmap0, hnw0⟩ := he.all_live hmem
  have hnot := he.blk_not hcap
  have hl' : c.blk ∈ σ'.live := (hI.live c.blk).mpr (.inl ⟨hl0, hnot⟩)
  have hscr : ∀ p, scratchRet d (c.S + outsFrame) p ↔ scratchRet c.m0 (c.S + outsFrame) p :=
    fun p ↦ by unfold scratchRet; rw [hrsp]
  have hstk : StackOk d (c.S + outsFrame) := by
    obtain ⟨h1, h2, h3⟩ := he.rt.1
    exact ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, by rw [hrsp]; exact mapped_kept hI.kept h3⟩
  have hPre : FreePre c.rt (c.S + outsFrame) σ' (outBytes * c.h.cap.toNat) d ∧ d.df = false :=
    ⟨⟨⟨hstk, hI.inv, hI.apart, fun p hp ↦ he.scratch_not_own le_rfl hI.own ((hscr p).mp hp),
        hI.got, fun l hl i hi h ↦ he.rt.2.2.2.2.2 l hl i hi ((hscr _).mp h)⟩,
      .inr ⟨by rw [hrdi]; exact hl', by rw [hrdi]; exact mapped_kept hI.kept hmap0,
        by rw [hrdi]; exact hnw0⟩⟩, hI.df⟩
  refine (hfree σ' (outBytes * c.h.cap.toNat) d hPre).mono fun st2 ⟨hpc2, hsp2, ⟨σ'', hfp⟩, hdf2⟩ ↦ ?_
  have hp0 : c.h.ptr ≠ 0 := (he.rt.2.2.1.2.2 c.blk hl0).2.2.1
  rcases hfp with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (by rw [← hrdi]; exact h0) hp0
  rw [hrdi] at hpost hlive
  refine ⟨hpc2.trans hret, by rw [hsp2, hrsp], σ'', ⟨⟨fun r hr ↦ (hpost.1.1 r hr).trans (hsv.1 r hr),
      hsv.2.trans hpost.1.2⟩, hpost.2.1, hpost.2.2.1, ?_, fun q hq ↦ ?_, hpost.got,
      hI.threads.trans hpost.threads⟩, ?_, hdf2⟩
  · refine (hI.same.trans hpost.2.2.2.1).mono fun q h ↦ ?_
    have sub : InRegions (outsBlocks c.bl c.n) q → InRegions (outsAll c.h c.bl c.n) q :=
      inRegions_mono fun b hb ↦ List.mem_append_right _ hb
    rcases h with (h | h | h | h) | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (sub h)))
    · exact .inr (.inr (.inr h))
    · rcases hI.own q h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (sub h)))
    · refine .inr (.inl ?_)
      unfold scratch at h ⊢
      rwa [hrsp] at h
    · exact .inr (.inr (.inl ⟨c.blk, hmem, h⟩))
    · exact .inr (.inr (.inr (unm_of_kept hI.kept h)))
  · have sub : InRegions (outsBlocks c.bl c.n) q → InRegions (outsAll c.h c.bl c.n) q :=
      inRegions_mono fun b hb ↦ List.mem_append_right _ hb
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · rcases hI.own q h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (sub h))
    · exact .inr (.inl (unm_of_kept hI.kept h))
    · exact .inr (.inr ⟨c.blk, hmem, h⟩)
  · intro b
    rw [hlive]
    have hall : outsAll c.h c.bl c.n = c.blk :: outsBlocks c.bl c.n := c.all_cons hcap
    rw [hall]
    by_cases hb : b = c.blk
    · subst hb
      simp only [List.mem_cons, true_or, not_true_eq_false, and_false, List.not_mem_nil,
        or_false, iff_false]
      exact not_mem_erase_of_pairwise hI.apart.2.1
        (not_apart_self (he.pos c.blk hmem))
    · rw [List.mem_erase_of_ne hb, hI.live b]
      simp only [List.mem_cons, hb, false_or, List.not_mem_nil, or_false]

end

end

end ProverX64V3Clmul.Execute.SegRun.Outs
