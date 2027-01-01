module

public import ProverAsm.Commit.X64.Rows.Later
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`: the record of the runtime over a stretch of the code after a dispatch

`AtSite.later`: the code after a dispatch frees blocks `fr` of the site's and allocates blocks `nb`. `Since` at the start
of the stretch gives `Since` at its end.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- **A stretch of the code**, from the memory `d` with the runtime at `σ` to `d'` and `σ'`: the blocks `fr` are freed,
and the new blocks are among `nb`. -/
structure Stretch [Kraken.Labels] (rt : Runtime) (S : Nat) (m0 : MachineData) (fr nb : List (BitVec 64 × Nat))
    (σ σ' : RtState) (d d' : DataMem) : Prop where
  rt : rt.Inv σ' d' ∧ LiveApart σ' d' ∧ GotSlots σ' d'
  thr : SameThreads σ σ'
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions fr q
  same : SameOutside d d' fun q => σ.own q ∨ scratch m0 S q ∨ (InRange (reg m0 .rdi) 24 q ∨ InRegions fr q) ∨
    (d.get? q).isNone
  kept : KeptOff (fun q => σ.own q ∨ InRegions fr q) d d'
  still : ∀ b ∈ σ.live, b ∉ fr → b ∈ σ'.live
  gone : ∀ b ∈ fr, b ∉ σ'.live
  fresh : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ nb ∧ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions fr q

end

public section

section
variable [Host] {rt : Runtime} {S N start n : Nat} {σ0 σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {L : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat} {bs bs' fr nb : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {d d' : DataMem}

/-- **A block of the site was not live at the entry**, or it has the place of a scratch's old line. -/
theorem AtSite.notOld (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) : b ∉ σ0.live ∨ b ∈ sc.blocks T := by
  by_cases hb0 : b ∈ σ0.live
  · refine .inr ?_
    have hla0 : LiveApart σ0 m0.dmem := h.pre.2.2.1.2.2.1
    have hbm := hla0.2.2 b hb0
    have h0 := hbm.2.2.2.2.1
    rcases h.new b hb 0 h0 with hr | hr | ⟨i, hi, hr⟩
    · exact absurd hr (hla0.1 b hb0 0 h0)
    · exact absurd hr (not_none_of_some (hbm.1 0 h0))
    · refine List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
      by_contra hne
      have hjl : lineBlock (sc.lines i) ∈ σ0.live := by
        refine (h.pre.2.2.2.1.1.2.2.2.1 i hi).2.1 ?_
        have hr : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 _ := hr
        unfold InRange lineBlock lineBytes at hr
        omega
      exact live_not_both hla0 hb0 hjl (fun he => hne he.symm) (inRange_lt h0) hr
  · exact .inl hb0

/-- **The record of the runtime after the stretch.** -/
theorem AtSite.later (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hsub : ∀ b ∈ fr, b ∈ L) (hR : Stretch rt S m0 fr nb σ σ' d d') (hbs : ∀ b ∈ bs, b ∉ fr → b ∈ bs')
    (hnb : ∀ b ∈ nb, b ∈ bs') :
    Since rt S σ0 T pool wp cell sc m0 σ' ls bs' (fun q => W q ∨ InRange (reg m0 .rdi) 24 q)
      { m0 with dmem := d' } := by
  have hs := h.since
  have hpre := h.pre
  have hmore := h.more
  have hC := h.ctx
  have hrt0 : RtAt rt σ0 m0.dmem := ⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1, hpre.2.2.1.2.2.2.2.1⟩
  have hfrRt : ∀ q, InRegions fr q → RtMem σ0 T sc.lines m0.dmem q := fun q ⟨b, hb, hq⟩ => by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    exact h.new b (hsub b hb) i hi
  have hnl : ∀ b ∈ fr, b ∉ σ0.live ∨ b ∈ sc.blocks T := fun b hb => h.notOld (hsub b hb)
  have hscr : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q h => by
    unfold scratch at h
    unfold scratchRet
    unfold InRange at *
    omega
  have hoRt : ∀ q, σ.own q → RtMem σ0 T sc.lines m0.dmem q := fun q hq => hs.rtMem (.inl hq)
  have hpost : RtPostRel rt S σ σ' (fun p => InRange (reg m0 .rdi) 24 p ∨ InRegions fr p) (InRegions fr)
      { m0 with dmem := d } { m0 with dmem := d' } :=
    ⟨⟨fun _ _ => rfl, hR.kept⟩, hR.rt.1, hR.rt.2.1, hR.same, fun q hq => (hR.own q hq).imp id (Or.imp id .inr), hR.rt.2.2,
      hR.thr⟩
  have hsafeB : ∀ q, Safe S σ0 T sc m0 q → ¬InRegions fr q := fun q hq hin => hq.rt (hfrRt q hin)
  have hD : DispatchRt rt σ σ' pool wp cell T { sc with lines := ls } fr ls
      { m0 with dmem := d } { m0 with dmem := d' } :=
    DispatchRt.of_rtPostRel_lines (sc := { sc with lines := ls }) hpost (fun _ h => h) hs.disp.2.2.1
      (fun q hq _ hbad => by
        have hsf := hs.reads_safe hpre hmore hq
        rcases hbad with h | h | h | h
        · exact hsf.rt (hoRt q h)
        · exact hsf.stack (hscr q h)
        · exact hsf.res h
        · exact hsafeB q hsf h)
      (fun q hq => by
        rcases hq with hq | ⟨i, hi, hq⟩
        · exact hsafeB q (hs.reads_safe hpre hmore (.inl (.inl hq)))
        · exact hsafeB q (tls_safe hpre hmore hi hq))
      (fun i h0 hi hf => by
        rw [hs.disp.2.2.2.2.2.2.2.2] at hf
        -- a worker's record is no memory of the runtime
        have hl := ((hpre.2.2.2.1.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
        have hbm := hrt0.2.1.2.2 _ hl
        have h1 := hbm.2.2.2.2.1
        have hin := inRange_lt (a := σ0.thr i) h1
        exact (shared_safe hpre (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hin⟩⟩)) (hbm.1 0 h1)).rt
          (h.new _ (hsub _ hf) 0 h1))
      (fun b hb _ hf => hR.still b hb hf)
      (fun i hi _ hb => hR.still _ hb fun hf => h.noline _ (hsub _ hf) i hi rfl)
      (fun b hb hn q hq => (hR.fresh b hb hn).2 q hq) hR.own
      -- a worker's `WORKER_ID` is a thread's byte, safe
      fun q ⟨_, _, hi, hx⟩ hbad => by
        have hsf := tls_safe hpre hmore hi (.inr (.inl hx))
        rcases hbad with h | h | h
        · exact hsf.stack (hscr q h)
        · exact hsf.res h
        · exact hsafeB q hsf h
  exact hs.step (W' := InRange (reg m0 .rdi) 24) (bs' := bs') hrt0 hpre.2.2.2.1 rfl hD
    (fun q hq hm => hR.kept q (fun h => hq (h.imp .inl id)) hm)
    (hR.same.mono fun q hq => by
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inl hq)
      · exact .inr (.inr hq)
      · exact .inr (.inl hq)
      · exact .inl (.inr (.inr (.inl hq))))
    hfrRt hnl fun b hb hor => by
      by_cases hb0 : b ∈ σ.live
      · rcases hs.new b hb0 hor with h | h
        · exact .inl (hbs b h fun hf => hR.gone b hf hb)
        · exact .inr h
      · exact .inl (hnb b (hR.fresh b hb hb0).1)

/-- **The site after the stretch**, with the blocks `L'` that are left. -/
theorem AtSite.next (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hsub : ∀ b ∈ fr, b ∈ L) (hR : Stretch rt S m0 fr nb σ σ' d d') (hbs : ∀ b ∈ bs, b ∉ fr → b ∈ bs')
    (hnb : ∀ b ∈ nb, b ∈ bs') {L' : List (BitVec 64 × Nat)}
    (hL : ∀ b ∈ L', (b ∈ L ∧ b ∉ fr) ∨ b ∈ σ'.live ∧ b ∉ σ.live) :
    AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L' σ' ls bs'
      (fun q => W q ∨ InRange (reg m0 .rdi) 24 q) d' where
  pre := h.pre
  more := h.more
  stack := h.stack
  ctx := h.ctx
  since := h.later hsub hR hbs hnb
  wr := fun q hq => hq.elim (h.wr q) .inl
  live := fun b hb => (hL b hb).elim (fun ⟨h1, h2⟩ => hR.still b (h.live b h1) h2) And.left
  new := fun b hb j hj => (hL b hb).elim (fun ⟨h1, _⟩ => h.new b h1 j hj) fun ⟨h1, h2⟩ => by
    -- a new block lies in what the runtime could change
    rcases (hR.fresh b h1 h2).2 _ (inRange_lt hj) with hq | hq | ⟨x, hx, hq⟩
    · exact h.since.rtMem (.inl hq)
    · exact h.since.rtMem (.inr (.inl hq))
    · exact (h.block (hsub x hx) hq).1
  noline := fun b hb i hi => (hL b hb).elim (fun ⟨h1, _⟩ => h.noline b h1 i hi) fun ⟨h1, h2⟩ he => by
    -- a line of a scratch was live before
    have hla := hR.rt.2.1
    have hpos := (hla.2.2 b h1).2.2.2.2.1
    refine h2 ?_
    rw [he] at hpos ⊢
    refine (h.since.disp.2.2.1.1.2.2.2.1 i hi).2.1 ?_
    unfold lineBlock lineBytes at hpos
    show 0 < (ls i).2
    omega

end

#guard_axioms AtSite.next

#guard_axioms AtSite.later

end

end ProverAsm.Commit.X64.Rows
