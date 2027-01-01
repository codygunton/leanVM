module

public import ProverAsm.Whir.Open.Ring.Pre
public import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Mono
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# After the opening's ring switch (x86-64)

`ring_post`: what the ring switch leaves (`RingPostAt`, and a runtime that only took blocks) is the cut at directive 1627, `AtBatch`. To the opening the ring switch is one call into the runtime with a
stack below the frame: it writes the sponge and places of the frame (`Wrote`), and takes the block of its one state and the copy of the point.
-/

namespace ProverAsm.Whir.Open.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.X64.Ring (Grown RingPostAt)
open LeanVM.Parameters LeanVM.Protocol

set_option Elab.async false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {q : BitVec 64}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The ranges of the frame that the ring switch writes: its own slots and its two results. -/
def wrote : List (Nat × Nat) := [(24, 40), (56, 72), (96, 104), (152, 176), (192, 200), (640, 664), (9888, 10272), (10280, 11816), (232, 256), (5248, 9856)]

/-- **What the ring switch writes** of the opening's own memory: the sponge, and `wrote`. -/
def Wrote (a : OpenArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange a.ps ProverAsm.Statement.Transcript.stateSize q ∨ ∃ r ∈ wrote, InRange (ofr m0 r.1) (r.2 - r.1) q

section
variable (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16) (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S)
  (h : AtRing rt S σ T pool wp tb cell sc a m0 σ (a.owned ++ a.psBufs.blocks) m)
include H hS hSr h

omit [Kraken.Labels] H hS hSr h in
theorem wrote_ok : ∀ r ∈ wrote, 8 ≤ r.1 ∧ r.1 + (r.2 - r.1) ≤ 18008 := by decide

theorem wrote_mine (hq : Wrote a m0 q) : Mine S a.ps taken m0 q := by
  rcases hq with hq | ⟨r, hr, hq⟩
  · exact .inr (.inl (Nat.lt_of_lt_of_le hq (by decide)))
  · obtain ⟨h1, h2⟩ := wrote_ok r hr
    exact ((frame_mine H h hS hSr h1 h2).2 q hq).1

omit H hS hSr in
/-- **The ring switch as a call into the runtime**, but for the registers. -/
theorem ring_rt (hg : Grown σ m σ') (ho : ∀ q, σ'.own q → σ.own q ∨ Unm m q) (hinv : rt.Inv σ' m'.dmem) (hla : LiveApart σ' m'.dmem) (hgot : GotSlots σ' m'.dmem) (hko : KeptOff σ.own m.dmem m'.dmem)
    (hso : SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m Sr p ∨ (m.dmem.get? p).isNone ∨
      InRegions [(openRingLoc.ps m, ProverAsm.Statement.Transcript.stateSize), (openRingLoc.states m, 24), (openRingLoc.weights m, coordinateWeightsBytes)] p ∨ InRegions (openRingLoc.frame m) p)) :
    RtPostRel rt Sr σ σ' (Wrote a m0) (fun _ ↦ False) m { m' with regs := m.regs } := by
  obtain ⟨e1, -, e2, e3⟩ := ring_locs h
  refine ⟨⟨fun _ _ ↦ rfl, fun q hq ↦ hko q fun hx ↦ hq (.inl hx)⟩, hinv, hla, hso.mono fun q hq ↦ ?_, fun q hq ↦ (ho q hq).imp_right .inl, hgot, hg.1⟩
  rcases hq with hq | hq | hq | ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr hq))
  · rw [e1, e2, e3] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inr (.inr (.inl (.inl hq)))
    · exact .inr (.inr (.inl (.inr ⟨(232, 256), by decide, hq⟩)))
    · exact .inr (.inr (.inl (.inr ⟨(5248, 9856), by decide, hq⟩)))
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have key : ∀ s ∈ [(24, 16), (56, 16), (96, 8), (152, 24), (192, 8), (640, 24), (9888, 384), (10280, 1536)], ((s.1, s.1 + s.2) : Nat × Nat) ∈ wrote := by decide
    refine .inr (.inr (.inl (.inr ⟨_, key s hs, ?_⟩)))
    rw [frameAt_eq h] at hq
    show InRange (ofr m0 s.1) (s.1 + s.2 - s.1) q
    rw [Nat.add_sub_cancel_left]
    exact hq

/-- **What the opening keeps** after the ring switch, which took the blocks `new`. -/
theorem ring_kept (hg : Grown σ m σ') (ho : ∀ q, σ'.own q → σ.own q ∨ Unm m q) (hkl : KeepsLive σ σ') (hp : RtPostRel rt Sr σ σ' (Wrote a m0) (fun _ ↦ False) m { m' with regs := m.regs })
    (hsp : rspOf m' = rspOf m) (hdf : m'.df = false) {new : List (BitVec 64 × Nat)} (hnew : ∀ b ∈ new, b ∈ σ'.live ∧ b ∉ σ.live) (hnd : new.Nodup) :
    CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines (new ++ taken) m' := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have mine := fun q hq ↦ hk.mine H (by omega) (wrote_mine H hS hSr h (q := q) hq)
  have back : ∀ q, σ'.own q → RtMem σ T sc.lines m.dmem q := fun q hq ↦ (ho q hq).elim .inl fun hq ↦ .inr (.inl hq)
  have hk' := hk.rtCall H (by omega) hSr hp (f' := openFrame) hk.rsp hdf (old := []) (new := σ'.live.filter (· ∉ σ.live)) (own' := new ++ taken)
    (fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ wrote_mine H hS hSr h hq) (fun q hq hx ↦ absurd (back q hx) (mine q hq).2.1) (fun _ hx ↦ hx.elim)
    (fun b hb ↦ .inr fun q hq ↦ ?_) (fun b hb ↦ ?_) ?_
  · exact { hk' with rsp := hsp.trans hk.rsp }
  · by_cases hl : b ∈ σ.live
    · exact .inl ⟨hl, List.not_mem_nil⟩
    · exact .inr (List.mem_filter.mpr ⟨hb, by simpa using hl⟩)
  · exact hb.elim (fun hb ↦ hkl b hb.1) fun hb ↦ (List.mem_filter.mp hb).1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    have := (hg.2 b h1).resolve_left (by simpa using h2) _ hq
    rw [eq_add_off] at this
    exact this.imp_right .inl
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inr (List.mem_filter.mpr ⟨(hnew b hb).1, by simpa using (hnew b hb).2⟩)
    · exact .inl ⟨hb, List.not_mem_nil⟩
  · refine List.nodup_append.mpr ⟨hnd, own_nodup hk, fun b hb b' hb' e ↦ (hnew b hb).2 (e ▸ hk.own.live b' hb')⟩

include hAr

/-- **The frame** outside `wrote`, and the two stack arguments. -/
theorem ring_frame_same (hp : RtPostRel rt Sr σ σ' (Wrote a m0) (fun _ ↦ False) m { m' with regs := m.regs }) : FrSame m0 openFrame (openFrame + 24) wrote m.dmem m'.dmem := fun o ho hr ↦ by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have hst := slot_cases H hAr (F := openFrame) (by omega) ho
  have hn := H.slot_nat hAr.wrap (F := openFrame) (by omega) ho
  have h1 := H.rsp
  refine hk.still_keep_rt (m' := { m' with regs := m.regs }) hp hst.1 (fun hx ↦ ?_) fun hx ↦ ?_
  · have := (hk.callee_stk H hSr).mp hx
    omega
  · rcases hx with hx | ⟨r, hr', hx⟩
    · exact hst.1.2.2 ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hx (show 240 ≤ 288 by decide)⟩
    · obtain ⟨-, h2⟩ := wrote_ok r hr'
      have := ofr_byte H hS (by omega) hx
      have h3 := hr r hr'
      omega

/-- **The cut's premise part.** -/
theorem ring_base (hp : RtPostRel rt Sr σ σ' (Wrote a m0) (fun _ ↦ False) m { m' with regs := m.regs }) {own : List (BitVec 64 × Nat)}
    (hk' : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines own m') (hown : ∀ b ∈ a.owned, b ∈ own) : OpenBase rt S σ T pool wp tb cell sc a m0 σ' own m' := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have h1 := H.rsp
  have hfr := ring_frame_same H hAr hS hSr h hp
  refine ⟨hk', fun q hq ↦ ?_, fun w hw ↦ ?_, hown⟩
  · refine (hp.2.2.2.1 q fun hx ↦ ?_).trans (h.base.quiet q hq)
    rcases hx with hx | hx | hx | hx
    · exact hq (.inl hx)
    · have := (hk.callee_stk H hSr).mp hx
      exact hq (.inr (.inl (H.stk.mpr (by omega))))
    · rcases hx with hx | ⟨r, hr, hx⟩
      · exact hq (.inr (.inr (.inr hx)))
      · obtain ⟨-, h2⟩ := wrote_ok r hr
        have := ofr_byte H hS (by omega) hx
        exact hq (.inr (.inl (H.stk.mpr (by omega))))
    · rw [h.base.quiet q hq] at hx
      exact hq (.inr (.inr (.inl hx)))
  · have hc : ∀ w ∈ openKept a, clear wrote w.1 = true ∧ w.1 + 8 ≤ openFrame + 24 := fun w hw ↦ by
      simp only [openKept, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩
    exact hfr.word (hc w hw).1 (hc w hw).2 (h.base.words w hw)

omit hAr in
/-- **The transcript**: the sponge drew the sixteen challenges, the proof and the openings are as before. -/
theorem ring_transcript (hp : RtPostRel rt Sr σ σ' (Wrote a m0) (fun _ ↦ False) m { m' with regs := m.regs }) (hst : Statement.Transcript.X64.StateAt m'.dmem a.ps (ringDraw a).2) :
    ProverStateAt m'.dmem a.ps (ringDraw a).2 a.proof a.openings a.psBufs := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have hps := h.state
  have hb : ∀ b ∈ a.psBufs.blocks, b ∈ taken := fun b hb ↦ List.mem_append_right _ hb
  have hos : OwnSame taken m.dmem m'.dmem := ownSame_rt H hk (by omega) hSr hp (fun _ hb ↦ hb) fun b hb q hq hx ↦ by
    rcases hx with hx | ⟨r, hr, hx⟩
    · exact hk.own_ps H hb hq (Nat.lt_of_lt_of_le hx (by decide))
    · obtain ⟨-, h2⟩ := wrote_ok r hr
      have := ofr_byte H hS (by omega) hx
      have h1 := H.rsp
      exact hk.own_stk H hb hq (H.stkR.mpr (by omega))
  have hw : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have tail : ∀ {o n : Nat}, 240 ≤ o → o + n ≤ 288 → Eqs m.dmem m'.dmem (off a.ps o) n := fun {o n} h0 hn i hi ↦ by
    have e : (off a.ps o + BitVec.ofNat 64 i).toNat = a.ps.toNat + o + i := by
      rw [off, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    have hq : InRange a.ps proverStateBytes (off a.ps o + BitVec.ofNat 64 i) := (inRange_iff hw).mpr ⟨by omega, by rw [e]; show _ < _ + 288; omega⟩
    have hm := (hk.mine H (by omega) (.inr (.inl hq))).2.1
    have stk : ¬ scratchRet m0 S (off a.ps o + BitVec.ofNat 64 i) := fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩
    refine hp.2.2.2.1 _ fun hx ↦ ?_
    have h1 := H.rsp
    rcases hx with hx | hx | hx | hx
    · exact hm (.inl hx)
    · have := (hk.callee_stk H hSr).mp hx
      exact stk (H.stkR.mpr (by omega))
    · rcases hx with hx | ⟨r, hr, hx⟩
      · have hx : InRange a.ps 240 (off a.ps o + BitVec.ofNat 64 i) := hx
        have := (inRange_iff (by omega)).mp hx
        omega
      · obtain ⟨-, h2⟩ := wrote_ok r hr
        have := ofr_byte H hS (by omega) hx
        exact stk (H.stkR.mpr (by omega))
    · exact hm (.inr (.inl hx))
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hps
  have held : ∀ {q : BitVec 64} {cap n : Nat}, (q, cap) ∈ a.psBufs.proof :: (a.psBufs.openings.1, 24 * a.psBufs.openings.2) :: a.psBufs.each → n ≤ cap → Held taken q n := fun {q cap n} hm hn ↦ by
    by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr ⟨(q, cap), hb _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by show 0 < cap; omega)⟩), rfl, hn⟩
  have hv := Eqs.ofOwn hos (held (n := 24 * a.openings.length) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.mul_le_mul_left 24 h5))
  refine ⟨hst, (tail (by decide) (by decide)).vecBytes (Eqs.ofOwn hos (held List.mem_cons_self h1.2.2.2.1)) h1, (tail (by decide) (by decide)).usize h2,
    (tail (by decide) (by decide)).usize h3, (tail (by decide) (by decide)).usize h4, h5, h6, h7, h8, h9, h10, fun i hi hi' ↦ ?_⟩
  have hx := h11 i hi hi'
  exact (hv.sub (by show 24 * i + 24 ≤ 24 * a.openings.length; have : i < a.openings.length := hi; omega)).vecBytes (Eqs.ofOwn hos (held (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hx.2.2.2.1)) hx

omit [Kraken.Labels] H hAr hS hSr h in
theorem mem_batch {sb pt b : BitVec 64 × Nat} {ct : Nat} (hb : b ∈ a.owned) : b ∈ batchOwn a sb pt ct :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb))

/-- **Directive 1627**, from what the ring switch leaves. -/
theorem ring_post (hg : Grown σ m σ') (ho : ∀ q, σ'.own q → σ.own q ∨ Unm m q) (hp : RingPostAt rt Sr σ σ' openRingLoc a.sponge a.point a.slices m m') : ∃ sb pt cb ct, AtBatch rt S σ T pool wp tb cell sc a m0 σ' m' sb pt cb ct := by
  have hk := h.base.kept
  obtain ⟨e1, -, e2, e3⟩ := ring_locs h
  obtain ⟨sp, pp, cap, pcap, hap, hsp, -, hdf, hinv, hla, hgot, hkl, hko, hso, hst, hv, hcap, hfr, hve, hpc, hpf, hes, hew⟩ := hp
  have hrt := ring_rt h hg ho hinv hla hgot hko hso
  rw [e1] at hst
  rw [e2] at hv hcap
  rw [e3] at hew
  have h1c : 1 ≤ cap := by
    obtain ⟨c, u, -, -, hc, -⟩ := hv
    rwa [← usize_word hcap, usize_word u]
  have hpl : a.point.length ≤ pcap := by
    obtain ⟨⟨c, u, -, -, hc, -⟩, -⟩ := hve
    rwa [← usize_word hpc, usize_word u]
  by_cases h0 : pcap = 0
  · have hk' := ring_kept H hS hSr h hg ho hkl hrt hsp hdf (new := [(sp, proveStateBytes * cap)]) (fun b hb ↦ List.mem_singleton.mp hb ▸ hfr.2) (List.nodup_singleton _)
    have hk2 : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines (batchOwn a (sp, proveStateBytes * cap) (pp, 0) pcap) m' := by rw [h0]; exact hk'
    exact ⟨(sp, proveStateBytes * cap), (pp, 0), cap, pcap, ring_base H hAr hS hSr h hrt hk2 fun b hb ↦ mem_batch hb, ring_transcript H hS hSr h hrt hst, hew, ⟨hv, hcap, rfl⟩, ⟨hve, hpc, fun hx ↦ absurd h0 hx⟩, hes⟩
  · have hpf := hpf (Nat.pos_of_ne_zero h0)
    have hap := hap (Nat.pos_of_ne_zero h0)
    have hk' := ring_kept H hS hSr h hg ho hkl hrt hsp hdf (new := [(sp, proveStateBytes * cap), (pp, 24 * pcap)])
      (fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hfr.2
        · exact List.mem_singleton.mp hb ▸ hpf.2)
      (List.nodup_cons.mpr ⟨fun hx ↦ by
        have e := List.mem_singleton.mp hx
        have e1 : sp = pp := congrArg Prod.fst e
        have : 0 < proveStateBytes * cap := Nat.mul_pos (by decide) h1c
        rw [e1] at hap
        unfold Apart at hap
        omega, List.nodup_singleton _⟩)
    have hk2 : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines (batchOwn a (sp, proveStateBytes * cap) (pp, 24 * pcap) pcap) m' := by
      rw [batchOwn, ite_neg h0]
      exact hk'
    exact ⟨(sp, proveStateBytes * cap), (pp, 24 * pcap), cap, pcap, ring_base H hAr hS hSr h hrt hk2 fun b hb ↦ mem_batch hb, ring_transcript H hS hSr h hrt hst, hew, ⟨hv, hcap, rfl⟩, ⟨hve, hpc, fun _ ↦ rfl⟩, hes⟩

end

end

end ProverAsm.Whir.Open.Ring

#guard_axioms ProverAsm.Whir.Open.Ring.ring_post
