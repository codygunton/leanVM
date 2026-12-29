module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
import ProverAsm.Heavy

/-!
# What the call keeps of its entry, after a setup of the pool (x86-64)

A dispatch in a process with no pool sets the pool up, and the call goes on as `Ctx.rebase`. `EntryPre.rebase`: what the
later parts of the call take from the entry (`EntryPre`) holds of the rebased call too. So they run in both.

- `Static.rebase`: a byte static at the entry is static at the rebased call's;
- `EntryPre.live_off`: a byte that the call's facts name read-only is in no block that the setup makes;
- `EntryPre.held`: what `finish` takes from the entry (`EntryHeld`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (RoPlaced segRunFrame segRunImageRegions)

public section

variable [Host] {c : Ctx} {σ σ1 : RtState} {pn lv : List Region} {tb : Option GPowHdr} {W : BitVec 64 → Prop}
  {d d1 : DataMem} {q : BitVec 64}

/-- The rebased call's writes are among the call's. -/
theorem walkW_rebase (h : WalkMem.WalkW c.m0 (c.rebase σ1 pn).bl0 q) : WalkMem.WalkW c.m0 c.bl0 q := by
  obtain ⟨b, hb, hin⟩ := h
  exact ⟨b, (List.mem_append.1 hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (rebase_bl0 hb).1, hin⟩

/-- What the runtime has at the rebased call's entry, it had, or the byte is in a block of the caller's. -/
theorem own_rebase (h : (c.rebase σ1 pn).σ0.own q) : c.σ0.own q ∨ InRegions c.bl0 q :=
  h.imp_right fun ⟨b, hb, _, hin⟩ ↦ ⟨b, hb, hin⟩

/-- **A static byte** is static at the rebased call's entry. -/
theorem Static.rebase (h : Static c q) : Static (c.rebase σ1 pn) q := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  exact ⟨⟨fun ho ↦ (own_rebase ho).elim h1 fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_append_right _ hb, hin⟩, h2⟩, h3,
    fun hw ↦ h4 (walkW_rebase hw), h5⟩

/-- **A read-only byte is in no block that the setup makes**: it is data memory of the program's at each point of the call. -/
theorem Sofar.ro_new (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1) (hq : RoByte c q) {b : Region}
    (hb : b ∈ σ1.live ∧ b ∉ σ.live) : ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨⟨h1, h2, -, h4⟩, -, h5⟩ := so.image q hq
  have hn : ¬ (c.m0.dmem.get? q).isNone := fun hx ↦ by
    rw [Option.isNone_iff_eq_none.1 hx] at h2
    cases h2
  rcases H.new b hb.1 hb.2 q hin with ho | ho
  · rcases so.own q ho with hx | hx | ⟨x, hx, hq'⟩
    · exact h1 hx
    · exact hn hx
    · exact h4 ⟨x, List.mem_append_right _ hx, hq'⟩
  · exact hn (h5 ▸ ho)

/-- **What `finish` takes from the entry.** -/
theorem EntryPre.held (h : EntryPre c) : EntryHeld c where
  ro := h.segRo.1
  table := h.table.1
  live r hr q hq b hb hin := by
    have h' := (h.segRo.2 r hr).2.2.2 (q - r.1).toNat hq
    rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h'
    exact h'.2.2.2.2.2.2 b hb hin

/-- **What the call keeps of its entry holds of the call after a setup of the pool in it.** `so`: a point of the call; `H`: the setup from there;
`pn`: blocks that it made. -/
theorem EntryPre.rebase (h : EntryPre c) (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1)
    (hpn : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) : EntryPre (c.rebase σ1 pn) := by
  -- a constant's bytes are none the runtime's there
  have area : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions →
      ∀ i < n, ¬ (c.rebase σ1 pn).σ0.own (a + BitVec.ofNat 64 i) := fun hr i hi ↦
    (h.imageStat _ ⟨_, hr, inRange_off0 hi⟩).rebase.1.1
  have cA : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions →
      ProverX64V3Clmul.Hints.ConstArea c.σ0 c.m0 (c.S + segRunFrame) a n →
      ProverX64V3Clmul.Hints.ConstArea (c.rebase σ1 pn).σ0 c.m0 (c.S + segRunFrame) a n := fun hr hA ↦
    ⟨hA.1, hA.2.1, area hr⟩
  have mC : ∀ {r : Region}, r ∈ (ProverX64V3Clmul.Hints.lookupLabels.map fun l ↦ (addrOf l, 16)) ++
      [(addrOf Field.Inv.frobLabel, 6144), (addrOf ProverX64V3Clmul.Hints.vtableLabel + 32#64, 8),
        (ProverX64V3Clmul.Hints.errnoSlot, 8)] → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 rs →
      RoPlaced c.E c.S (c.rebase σ1 pn).σ0 (c.rebase σ1 pn).bl0 c.tb0 c.m0 rs := fun hrs hP r hr ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hP r hr
    refine ⟨h1, h2, h3, fun i hi ↦ ?_⟩
    obtain ⟨k1, -, k3, k4, k5, k6, k7⟩ := h4 i hi
    refine ⟨k1, area (hrs r hr) i hi, fun hw ↦ k3 (walkW_rebase hw), k4, k5, k6, fun b hb ↦ ?_⟩
    exact (List.mem_append.1 hb).elim (k7 b) fun hb ↦
      Sofar.ro_new so H (.inl ⟨r, hrs r hr, inRange_off0 hi⟩) (hpn b hb)
  obtain ⟨⟨c1, ⟨c2, ⟨c3, c4⟩, c5⟩, c6⟩, c7, c8, c9⟩ := h.consts
  exact {
    df := h.df
    align := h.align
    shared := h.shared
    planWF := h.planWF
    ins := h.ins
    readsGot := h.readsGot
    image := h.image
    imageStat := fun q hq ↦ (h.imageStat q hq).rebase
    readsStat := fun q hq ↦ (h.readsStat q hq).rebase
    disj := h.disj
    ro := fun r hr ↦ ⟨(h.ro r hr).1, (h.ro r hr).2.1, (h.ro r hr).2.2.1,
      area (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))⟩
    consts := ⟨⟨fun l hl ↦ ⟨(c1 l hl).1, (c1 l hl).2.1,
        cA (mC (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩))) (c1 l hl).2.2⟩,
      ⟨c2, ⟨c3, cA (mC (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) c4⟩, c5⟩,
      cA (mC (List.mem_append_right _ (.head _))) c6⟩, c7,
      cA (mC (List.mem_append_right _ (.tail _ (.head _)))) c8, c9⟩
    table := ⟨table_rebase h.table.1 h.tabOff, h.table.2⟩
    tabOff := fun q hq ⟨b, hb, hin⟩ ↦ h.tabOff q hq ⟨b, (rebase_bl0 hb).1, hin⟩
    errConsts := ⟨⟨h.errConsts.1.1, fun r hr ↦
        cA (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))) (h.errConsts.1.2 r hr)⟩, h.errConsts.2.1,
      fun q hq ↦ ⟨fun hw ↦ (h.errConsts.2.2 q hq).1 (walkW_rebase hw), (h.errConsts.2.2 q hq).2⟩⟩
    roReads := h.roReads
    noPrint := h.noPrint
    planHead := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := h.planHead q hq
      exact ⟨fun ho ↦ (own_rebase ho).elim h1 h2, fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, (rebase_bl0 hb).1, hin⟩, h3, h4⟩
    runRo := ⟨h.runRo.1, fun q hq ↦ (h.imageStat q (have ⟨r, hr, hin⟩ := hq; ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩)).rebase.1.1, fun q hq ↦
      ⟨fun hw ↦ (h.runRo.2.2 q hq).1 (walkW_rebase hw), (h.runRo.2.2 q hq).2⟩⟩
    segRo := ⟨h.segRo.1, placed (fun _ hr ↦ List.mem_append_right _ (List.mem_append_left _ hr)) h.segRo.2⟩
    segPools := ⟨h.segPools.1, placed (fun _ hr ↦ List.mem_append_right _ (List.mem_append_right _ hr)) h.segPools.2⟩
    hole := h.hole }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryPre.rebase
