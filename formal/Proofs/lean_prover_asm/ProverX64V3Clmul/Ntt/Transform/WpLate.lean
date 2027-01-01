module

public import ProverX64V3Clmul.Ntt.Transform.WpAt
public import ProverX64V3Clmul.Ntt.Transform.PoGather
import ProverAsm.Heavy

/-!
# `transform`: the runtime, the pool and memory between two gathered passes

`Call.LateP` is `Call.Late` without the output's tiles, which a pass writes over: the runtime at a state `σ`, the
workers' scratches with the lines `ls`, the pool between two dispatches, and memory against `transform`'s entry. No new
block is live but the workers' lines.

- `Call.LateP.stable`: the code's own writes keep it.
- `Call.FarOff`, `Call.LateP.same`: a byte that is off all that may differ is the entry's.
- `Call.LateP.poolSite`: a site's first directive has `PoolSite`, with the registers given.

**The premise** `Call.PassShared` is what `TransformPre` does not say: the words that a worker's start only reads are
none of the pool's, and the closure's jump table on the source's tag is in memory, off all that the call writes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime, the pool and memory between two passes.** -/
structure Call.LateP (c : Call) (it : BitVec 64) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  core : c.LateRt (c.LateW it) σ ls d
  words : 2 ≤ c.T → PoolWords c.pool c.wp c.T d
  new : NewLiveIn c.σ σ c.T c.sc.lines ls []

/-- After the transpose. -/
theorem Call.Late.lateP {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : c.Late it σ ls d) : c.LateP it σ ls d :=
  ⟨h.core.toLateRt, h.words, h.new⟩

/-- **A byte of the entry that is off all that may differ** between two passes. -/
structure Call.FarOff (c : Call) (it q : BitVec 64) : Prop where
  own : ¬ c.σ.own q
  stack : ¬ scratchRet c.m0 c.S q
  scr : ¬ InRegions (c.sc.regions c.T) q
  src : ¬ InRange (reg c.m0 .r8) 32 q
  inTask : q ≠ it
  window : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q
  pool : 2 ≤ c.T → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q
  late : 2 ≤ c.T → ¬ LateMem c.σ c.T c.sc.tbs q
  some : (c.m0.dmem.get? q).isSome

/-- A byte of the closure's jump table on the source's tag. -/
abbrev TagByte (q : BitVec 64) : Prop := InRange (addrOf srcTable) 16 q

/-- **What a pass whose source is in the window needs beyond `TransformPre`** (the module's docstring). -/
structure Call.PassShared (c : Call) (it : BitVec 64) : Prop where
  ro : 2 ≤ c.T → ∀ q, ThreadRo q → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q
  table : SrcTableAt c.m0.dmem
  own : ∀ q, TagByte q → ¬ c.σ.own q
  stack : ∀ q, TagByte q → ¬ scratchRet c.m0 c.S q
  got : ∀ q, TagByte q → GotApart q 1
  scr : ∀ q, TagByte q → ¬ InRegions (c.sc.regions c.T) q
  src : ∀ q, TagByte q → ¬ InRange (reg c.m0 .r8) 32 q
  inTask : ∀ q, TagByte q → q ≠ it
  pool : ∀ q, TagByte q → ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  window : ∀ q, TagByte q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q

end

end

public section

section
variable [Host] {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat} {d d' : DataMem}

omit [Host] in
/-- A byte that the pool's threads may write is one of the pool's bytes. -/
theorem late_poolBytes [Kraken.Labels] (hT : 2 ≤ c.T) {q : BitVec 64} (h : LateMem c.σ c.T c.sc.tbs q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  rcases h with h | ⟨i, -, hi, h⟩
  · exact .inr (.inr ⟨hT, h⟩)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)

/-- The jump table is mapped where it is in place. -/
theorem tag_mapped {d : DataMem} (h : SrcTableAt d) {q : BitVec 64} (hq : TagByte q) : (d.get? q).isSome := by
  obtain ⟨hn, h4⟩ := h
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hn hq
  obtain ⟨v, hv, -⟩ := h4 (i / 4) (by omega)
  have hm := hv.1 (i % 4) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (i / 4) + i % 4 = i by omega] at hm

/-- **Such a byte does not differ** between two passes. -/
theorem Call.FarOff.not_late {q : BitVec 64} (h : c.FarOff it q) (hp : Pre c) : ¬ c.LateW it q := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  rintro ((hx | hx | hx) | hx | hx | hx | hx | ⟨hT, hx⟩)
  · exact h.stack (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
  · exact h.src (Nat.lt_of_lt_of_le hx (by decide))
  · exact h.inTask (eq_one hx)
  · exact h.window hx
  · exact h.stack hx
  · exact not_gone h.own h.some h.scr hx
  · exact h.scr hx
  · have hA := ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool
    have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := hA.2
    rcases hx with hx | hx | ⟨i, h0, hi, hx⟩
    · exact h.pool hT ⟨hT, .inl hx⟩
    · exact h.late hT hx
    · have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
      rw [po_in (by decide) (by omega)] at hx
      refine h.pool hT ⟨hT, .inr (.inl ?_)⟩
      show InRange c.wp (24 * c.T) q
      rw [NativeRustcX64.Sym.inRange_iff hnw]
      omega

/-- **An input's byte off the window** does not differ. -/
theorem Pre.input_far (hp : Pre c) (hin : c.InlShared it) {ev tb : BitVec 64}
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64} (hq : InRegions (c.inRs ev tb) q)
    (hw : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : c.FarOff it q := by
  obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hI q hq
  have hP := (hp.input_pool hN hq).1
  exact ⟨h2, h1, h4, h5, h6, hw, fun _ hx => hP (.inl (.inl hx)), fun hT hx => hP (late_poolBytes hT hx), h7⟩

/-- A byte of `SCRATCH`'s `tls_index` does not differ. -/
theorem Call.ScratchTls.far (h : c.ScratchTls it) {q : BitVec 64} (hq : TlsByte q) : c.FarOff it q :=
  ⟨h.own q hq, h.stack q hq, h.scr q hq, h.src q hq, h.inTask q hq, h.window q hq,
    fun _ hx => h.pool q hq (.inl (.inl hx)), fun hT hx => h.pool q hq (late_poolBytes hT hx),
    BarFix.mapped h.index.1 hq⟩

/-- A byte of the jump table does not differ. -/
theorem Call.PassShared.far (h : c.PassShared it) {q : BitVec 64} (hq : TagByte q) : c.FarOff it q :=
  ⟨h.own q hq, h.stack q hq, h.scr q hq, h.src q hq, h.inTask q hq, h.window q hq,
    fun _ hx => h.pool q hq (.inl (.inl hx)), fun hT hx => h.pool q hq (late_poolBytes hT hx), tag_mapped h.table hq⟩

/-- A byte that a worker's start only reads does not differ. -/
theorem Call.PassShared.ro_far (h : c.PassShared it) (hp : Pre c) (hs : c.PubShared it) (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : ThreadRo q) : c.FarOff it q := by
  obtain ⟨-, rs, _, hsrc, hns, hSA⟩ := hp.sharedApart
  obtain ⟨h1, h2, -, h4, h5⟩ := hSA.2.2.2.2.1 hT q hq
  obtain ⟨p1, p2⟩ := h.ro hT q hq
  refine ⟨h2, h1, h4, fun hin => absurd (h5 _ hsrc hin) (hns _ hin), fun e => hs.itRo hT (e ▸ hq), fun hw => ?_,
    fun _ => p1, fun _ => p2, (hSA.2.2.2.2.2 hT).1 q (.inr hq)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, -⟩ := hp.pre
  exact (hp.input_pool hntt ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hw⟩).2 hT hw hq

/-! ## The record -/

/-- **The code's own writes keep the record.** -/
theorem Call.LateP.write (h : c.LateP it σ ls d) (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it)
    (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hk : Kept d d')
    (hw : SameOutside d d' (c.WD it)) : c.LateP it σ ls d' :=
  ⟨h.core.write hk hw (fun _ hq =>
    have hQ := (hp.wd_quiet hit hin hs hc hcp hq).1
    ⟨hQ.gone, hQ.got, hQ.scr, hQ.array, hQ.late⟩) fun _ hq => (hp.wd_quiet hit hin hs hc hcp hq).1.ids,
    fun hT => (h.words hT).keep fun q hq => hw q fun hx =>
      (hp.wd_quiet hit hin hs hc hcp hx).2 (.inl (.inl ⟨hT, .inl hq⟩)), h.new⟩

/-- **A byte off all that may differ is the entry's.** -/
theorem Call.LateP.same (h : c.LateP it σ ls d) (hp : Pre c) {q : BitVec 64} (hq : c.FarOff it q) :
    d.get? q = c.m0.dmem.get? q := h.core.mem q (hq.not_late hp)

omit [Host] in
/-- What a dispatch may release was loose at the entry. -/
theorem gone_loose [Kraken.Labels] {q : BitVec 64} (h : c.RtGone q) : Loose c.σ c.T c.sc.lines [] c.m0.dmem q := .inl h

/-- **What has changed since `transform`'s entry**, as a dispatch asks it. -/
theorem Call.LateP.since (h : c.LateP it σ ls d) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hT : 2 ≤ c.T) : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ ls d where
  kept := fun q hn hm => h.core.kept q (fun hx => hn (gone_loose hx)) hm
  own := fun q hq => gone_loose (h.core.own q hq)
  lines := fun w hw q hq => gone_loose (h.core.lines w hw q hq)
  threads := h.core.threads
  workers := by
    have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
    exact (h.words hT).2.2.2.1.2.trans (hPR.1.2.1 hT).words.2.2.2.1.2.symm
  started := fun _ hi hw => (h.core.woken hT).started
    (fun q hq => h.core.mem q (hp.fixed_off hsh hin (.inr (.inr ⟨hT, hq⟩)))) hi hw
  ids := fun _ => h.core.ids_tls hp

/-- **A site's first directive between two passes**, its registers and `IN_TASK`'s address given. -/
theorem Call.LateP.poolSite {X : PubSite} {m : MachineData} (h : c.LateP it σ ls m.dmem) (hX : X.Ok) (hp : Pre c)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hps : c.PassShared it) (hv : c.VtOff it X.vtl)
    (hwv : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q)
    (hT : 2 ≤ c.T) (hsp : rspOf m = c.fbase + 8#64) (hdf : m.df = false) (hn : (reg m X.nR).toNat = X.tasks c)
    (hi : ItAt X.iR c.fbase it m) (hr : X.regs0 c (reg m)) : PoolSite X c it ls σ m where
  rsp := hsp
  df := hdf
  tasks := hn
  itAt := hi
  regs := hr
  two := hT
  rt := h.core.rt
  live := h.core.live
  ready := h.core.ready hp h.words fun _ hq => hp.fixed_off hsh hin hq
  since := h.since hp hsh hin hT
  ro := fun _ hq => h.same hp (hps.ro_far hp hs hT hq)
  vt := fun q hq => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv hT q hq
    exact h.same hp ⟨h1, h2, h3, h4, h5, fun hw => hwv q hw hq, fun _ => h6, fun _ => h7,
      BarFix.mapped (hp.slotAt hX.vt).1.1 hq⟩
  stk := fun q hq => h.core.kept q (hp.stk_gone hs hq) (hp.stk_some hq)

end

end

#guard_axioms Call.FarOff.not_late
#guard_axioms Call.LateP.poolSite

end ProverX64V3Clmul.Ntt.Transform
