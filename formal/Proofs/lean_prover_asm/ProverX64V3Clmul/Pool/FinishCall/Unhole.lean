module

public import ProverX64V3Clmul.Pool.FinishCall.FinHole
import ProverAsm.Heavy

/-!
# `finish`'s end, at the call's own runtime (x86-64)

`finish_to_drops_hole` gives the facts at 4690 for the runtime `holeRt rt F.d`, which also owns the hole's bytes that are unmapped at `finish`'s entry. Here the same facts are for `rt` and `F` themselves:

- `FixOut.unhole`, `CntOut.unhole`, `Here.unhole`, `Left.unhole`: one by one; the runtime's states are the same without the hole's bytes;
- **`words_unhole`**: all of them, for one choice of these states.

Each of these facts says of an owned byte that it is the runtime's memory, and an unmapped byte is that too. So a byte of the hole needs no owner.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive CallG)
open ProverX64V3Clmul.Trace.Append.Body (Idle Foreign TabFin outBlk)

public section

section
variable [Kraken.Labels] {σ σ' : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {d d' d0 : DataMem} {p wp q : BitVec 64}

omit [Kraken.Labels] in
/-- The runtime's memory with the hole owned is the runtime's memory: a byte of the hole is unmapped. -/
private theorem rtMem_unhole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : RtMem (withHole σ d0) T lines d q) : RtMem σ T lines d q :=
  h.elim (fun h ↦ (own_withHole.mp h).elim .inl fun h ↦ .inr (.inl (hn q h))) .inr

omit [Kraken.Labels] in
private theorem loose_unhole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : Loose (withHole σ d0) T lines rs d q) : Loose σ T lines rs d q :=
  h.imp_left (rtMem_unhole hn)

private theorem callSince_unhole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : CallSince T p wp rs (withHole σ d0) lines d (withHole σ' d0) lines' d') :
    CallSince T p wp rs σ lines d σ' lines' d' where
  kept q hq hm := h.kept q (fun h ↦ hq (loose_unhole hn h)) hm
  own q hq := loose_unhole hn (h.own q (own_withHole.mpr (.inl hq)))
  lines w hw q hq := loose_unhole hn (h.lines w hw q hq)
  threads := h.threads
  workers := h.workers
  started := h.started
  ids := h.ids

private theorem rtReach_unhole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : RtReach T p wp (withHole σ d0) lines d (withHole σ' d0) lines' d') : RtReach T p wp σ lines d σ' lines' d' where
  kept q hq hm := h.kept q (fun h ↦ hq (rtMem_unhole hn h)) hm
  own q hq := rtMem_unhole hn (h.own q (own_withHole.mpr (.inl hq)))
  newLines i hi q hq := rtMem_unhole hn (h.newLines i hi q hq)
  newLive b hb hb' q hq := rtMem_unhole hn (h.newLive b hb hb' q hq)
  keep := h.keep
  threads := h.threads
  pool h2 := ⟨callSince_unhole hn (h.pool h2).1, (h.pool h2).2⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {F : FinG} {σ σ1 σ2 σ' σE : RtState} {l l1 l2 : Nat → BitVec 64 × Nat} {d d0 d1 dS m1 m2 : DataMem} {b pp q : BitVec 64} {m : MachineData}
  {hh : VecHdr} {D : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop}

private theorem fixG_unhole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (h : F.FixG (withHole σ d0) l d q) : F.FixG σ l d q := by
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact (own_withHole.mp h).elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h))))) fun h ↦ .inr (.inr (.inr (.inr (.inr (hn q h)))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- **The fixups' end without the hole.** `hrt`: the runtime there. -/
private theorem FinG.FixOut.unhole (h : (F.holed F.d).FixOut (holeRt rt F.d) (withHole σ1 F.d) l1 m1) (hrt : RtAt rt σ1 m1) : F.FixOut rt σ1 l1 m1 where
  reach := rtReach_unhole (fun _ h ↦ h.2) h.reach
  rt := hrt
  tls := tlsScratch_unhole h.tls
  frame := h.frame
  bytes q hq := h.bytes q fun h ↦ hq (fixG_unhole (F := F) (fun _ h ↦ h.2) h)

/-- **The count pass's end without the hole.** -/
private theorem FinG.CntOut.unhole (h : (F.holed F.d).CntOut (holeRt rt F.d) (withHole σ1 F.d) l1 m1 (withHole σ2 F.d) l2 m2 b) (hn : ∀ q, HoleFree F.d q → (m1.get? q).isNone) (hrt : RtAt rt σ2 m2) :
    F.CntOut rt σ1 l1 m1 σ2 l2 m2 b where
  reach := rtReach_unhole hn h.reach
  rt := hrt
  tls := tlsScratch_unhole h.tls
  frame := h.frame
  same q hq := h.same q fun h ↦ hq (h.imp_left (fixG_unhole (F := F) hn))
  counts := h.counts
  bufCap := h.bufCap
  buf := h.buf
  bufLive hL := ⟨(h.bufLive hL).1, fun i hi ↦ rtMem_unhole hn ((h.bufLive hL).2.1 i hi), (h.bufLive hL).2.2⟩

/-! ## The steps' `Vec` -/

section
variable {C : SCtx} {h1 : VecHdr} {len : Nat} {B : List UInt8} {c : Nat} {rows : BitVec 64}

omit [Kraken.Labels] in
private theorem born_unhole (hn : ∀ q, HoleFree d0 q → (C.d0.get? q).isNone) (h : ({ C with σ0 := withHole C.σ0 d0 } : SCtx).Born q) : C.Born q :=
  h.elim (fun h ↦ (own_withHole.mp h).elim .inl fun h ↦ .inr (.inl (hn q h))) .inr

private theorem sMem_unhole (hn : ∀ q, HoleFree d0 q → (C.d0.get? q).isNone) (h : SMem (holeRt rt d0) { C with σ0 := withHole C.σ0 d0 } len B (withHole σ d0) h1 d) (hrt : RtAt rt σ d) :
    SMem rt C len B σ h1 d where
  rt := hrt
  own q hq := born_unhole hn (h.own q (own_withHole.mpr (.inl hq)))
  live := h.live
  hdr := h.hdr
  blk := h.blk
  cap63 := h.cap63
  born q hq := born_unhole hn (h.born q hq)
  bytes := h.bytes
  blen := h.blen
  kept q hq hm := h.kept q (fun h ↦ hq (born_unhole hn h)) hm
  same q hq := h.same q fun h ↦ hq (h.imp_left (born_unhole hn))
  liveIn b hb := (h.liveIn b hb).imp_right fun h i hi ↦ born_unhole hn (h i hi)
  threads := h.threads

private theorem pMem_unhole (hn : ∀ q, HoleFree d0 q → (C.d0.get? q).isNone) (h : PMem (holeRt rt d0) { C with σ0 := withHole C.σ0 d0 } (withHole σ d0) h1 pp c d) (hrt : RtAt rt σ d) :
    PMem rt C σ h1 pp c d where
  sm := sMem_unhole hn h.sm hrt
  live := h.live
  nw := h.nw
  born i hi := born_unhole hn (h.born i hi)
  own i hi := not_own_of_withHole (h.own i hi)
  notSteps := h.notSteps
  ok := h.ok
  nw8 := h.nw8

end

/-- **The call of `RowSet::append` without the hole.** `hF`: what holds at `finish`'s entry. -/
private theorem FinG.Here.unhole (h : (F.holed F.d).Here (holeRt rt F.d) (withHole σ2 F.d) l2 m2 d1 dS (withHole σ' F.d) hh pp m) (hF : F.FinPre rt) (h2 : RtAt rt σ2 m2)
    (hn : ∀ q, HoleFree F.d q → (m2.get? q).isNone) (hS : RtAt rt σ' dS) : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m := by
  -- a byte of the hole is not `IN_TASK`'s, which is mapped, so it is unmapped after the clear too
  have hn1 : ∀ q, HoleFree F.d q → (d1.get? q).isNone := fun q hq ↦ by
    have hne : ¬ InRange F.it 1 q := fun hi ↦ by
      have e : q = F.it := by
        unfold InRange at hi
        bv_omega
      exact not_holeFree (fun _ h ↦ h.2) hF.pool.itM (e ▸ hq)
    rw [h.s1 q hne]
    exact hn q hq
  have hcm := h.cm
  exact {
    after := {
      pre := hF
      reach := rtReach_unhole (fun _ h ↦ h.2) h.after.reach
      rt := h2
      tls := tlsScratch_unhole h.after.tls
      frame := h.after.frame
      same := fun q hq hw ↦ h.after.same q (FinG.Still.hole hq) hw }
    k1 := h.k1
    s1 := h.s1
    z1 := h.z1
    cm := {
      rsp := hcm.rsp
      rdi := hcm.rdi
      rsi := hcm.rsi
      rdx := hcm.rdx
      rbx := hcm.rbx
      df := hcm.df
      sm := sMem_unhole (C := (F.C σ2 m2).at d1) hn1 hcm.sm hS
      parts := fun hL ↦ pMem_unhole (C := (F.C σ2 m2).at d1) hn1 (hcm.parts hL) hS
      none := hcm.none
      live := hcm.live
      kept := hcm.kept
      same := hcm.same } }

/-! ## After the call -/

section
variable {C : CallG} {tb : Tbl} {n : Nat} {hc : VecHdr} {cp : Nat → BitVec 64} {r : BitVec 64 × Nat}

private theorem foreign_hole (h : Foreign C m r) : Foreign ({ C with σ := withHole C.σ d0 } : CallG) m r := ⟨h.live, h.notSf, h.pool, h.line⟩

private theorem tabFin_unhole (hm : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) (hd : ∀ q, HoleFree d0 q → (d.get? q).isNone)
    (h : TabFin tb n { C with σ := withHole C.σ d0 } m (withHole σ d0) d hc cp) : TabFin tb n C m σ d hc cp where
  out := { h.out with }
  hdr q hq := ⟨not_own_of_withHole (h.hdr q hq).1, (h.hdr q hq).2⟩
  live := h.live
  other b hb := ⟨fun hf ↦ (h.other b hb).1 (foreign_hole hf), (h.other b hb).2⟩
  loose h2 b hb q hq := loose_unhole hm (h.loose h2 b hb q hq)
  lines h2 l hl := h.lines h2 l (tlsScratch_hole hl hd)

end

/-- **After the call and the drops, without the hole.** `hm`, `hd`: at the call and here the hole's bytes are unmapped. -/
private theorem FinG.Left.unhole (h : (F.holed F.d).Left (holeRt rt F.d) l2 m2 (withHole σ' F.d) pp m D W (withHole σE F.d) l d) (hrt : RtAt rt σE d)
    (hm : ∀ q, HoleFree F.d q → (m.dmem.get? q).isNone) (hd : ∀ q, HoleFree F.d q → (d.get? q).isNone) : F.Left rt l2 m2 σ' pp m D W σE l d where
  rt := hrt
  threads := h.threads
  stk q hq := ⟨(h.stk q hq).1, not_own_of_withHole (h.stk q hq).2.1, (h.stk q hq).2.2⟩
  idle q hq :=
    have hi := h.idle q ⟨hq.mapped, not_own_withHole hm hq.mapped hq.notOwn, hq.notLive, hq.notScr, hq.notHdr, hq.notIt, hq.notLate⟩
    ⟨hi.1, hi.2.1, not_own_of_withHole hi.2.2.1, hi.2.2.2⟩
  foreign b hb hD := h.foreign b (foreign_hole (C := F.callG m2 l2 σ' pp) hb) hD
  it := ⟨h.it.1, not_own_of_withHole h.it.2.1, h.it.2.2⟩
  fin := by
    obtain ⟨hc, cp, h1, h2⟩ := h.fin
    exact ⟨hc, cp, fun t ↦ tabFin_unhole (C := F.callG m2 l2 σ' pp) hm hd (h1 t), h2⟩
  lines h2 b hb := h.lines h2 b (foreign_hole (C := F.callG m2 l2 σ' pp) hb)
  pool h2 := {
    since := callSince_unhole (fun _ h ↦ h.2) (h.pool h2).since
    live := (h.pool h2).live
    idle := (h.pool h2).idle
    ro := (h.pool h2).ro
    tls := tlsScratch_unhole (h.pool h2).tls }

/-- **`finish`'s facts at 4690 for the call's own runtime**, from those of `finish_to_drops_hole`. `s1`, `s2`, `s3`: the runtime's states after the fixups, after the counts and at the call of
`RowSet::append`. -/
theorem words_unhole (hF : F.FinPre rt) (h1 : (F.holed F.d).FixOut (holeRt rt F.d) σ1 l1 m1) (h2 : (F.holed F.d).CntOut (holeRt rt F.d) σ1 l1 m1 σ2 l2 m2 b)
    (h3 : (F.holed F.d).LeftOff (holeRt rt F.d) l2 m2 σ' pp m D W (withHole σE F.d) l d) (hrt : RtAt rt σE d)
    (h4 : (F.holed F.d).Here (holeRt rt F.d) σ2 l2 m2 d1 dS σ' hh pp m) :
    ∃ s1 s2 s3 : RtState, F.FixOut rt s1 l1 m1 ∧ F.CntOut rt s1 l1 m1 s2 l2 m2 b ∧ F.Left rt l2 m2 s3 pp m D W σE l d ∧ F.Here rt s2 l2 m2 d1 dS s3 hh pp m := by
  obtain ⟨s1, rfl, r1, n1⟩ := rtAt_hole h1.rt
  obtain ⟨s2, rfl, r2, n2⟩ := rtAt_hole h2.rt
  have hm := (rtPre_hole h4.rtPre).elim fun _ h ↦ h.2.2
  have hd := (rtAt_hole h3.rt).elim fun _ h ↦ h.2.2
  obtain ⟨s3, rfl, r3, -⟩ := rtAt_hole h4.cm.sm.rt
  exact ⟨s1, s2, s3, h1.unhole r1, h2.unhole n1 r2, h3.toLeft.unhole hrt hm hd, h4.unhole hF r2 n2 r3⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.words_unhole
