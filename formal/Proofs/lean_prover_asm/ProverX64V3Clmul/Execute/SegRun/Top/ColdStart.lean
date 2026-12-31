module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
public import ProverX64V3Clmul.Execute.SegRun.Top.RoOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryFresh
public import ProverX64V3Clmul.Execute.SegRun.Top.From
import ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryRebase
import ProverAsm.Heavy

/-!
# `segments::run`'s one context after the pool's setup (x86-64)

A dispatch in a process with no pool sets the pool up. The call goes on in the context `coldCtx`: it starts at the END of the setup, memory included, and its
environment writes only the pool's own bytes there (`SiteW`). So each fact of a call with a warm pool is one of this call too.

- `ColdStart`: the setup, from the point `σ`, `d` of the call `c` to `σ1`, `d1`, and the new context at its start;
- `ColdStart.of_setup`: from `cold_setup`'s conclusion;
- `ColdStart.roOff`, `ColdStart.reads`, `ColdStart.from`: what the later parts take from the entry, for the new context.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv segRunFrame segRunRoRegions segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Pool.FinishCall (inRange_first live_mapped)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The call's context from the end of the setup on**: runtime `σ1`, memory `d1`, the call's blocks `lv`, `TABLE` at `tb`, the pool at `P`. -/
abbrev coldCtx (c : Ctx) (P : PoolPlace) (σ1 : RtState) (l : Nat → BitVec 64 × Nat) (lv : List Region) (tb : Option GPowHdr) (d1 : DataMem) : Ctx :=
  c.fresh σ1 lv tb d1 (SiteW (site c P σ1 l d1))

/-- What the setup writes of the program's bytes. -/
abbrev SetupW (tls : BitVec 64) (T : Nat) (q : BitVec 64) : Prop := PoolWrites tls T q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q

/-- The program's bytes that belong to the pool once it is set up: the dispatcher's `IN_TASK`, `SCRATCH` and its line, and the statics of a thread's start. -/
def PoolTakes (tls : BitVec 64) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  InRange (tls + addrOf inTaskDtpoffLabel) 1 q ∨ StartStatic q ∨ InRange (tls + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
    InRange (lineBlock line).1 (lineBlock line).2 q

end

/-- **The setup of the pool in the call `c`**, from the runtime `σ` in memory `d` to `σ1` in `d1`: the pool is at `P`, and the call goes on in `coldCtx`. -/
structure ColdStart [Host] (I : Image) (c : Ctx) (P : PoolPlace) (σ σ1 : RtState) (off : Nat) (line : BitVec 64 × Nat) (lv : List Region)
    (tb : Option GPowHdr) (d d1 : DataMem) : Prop where
  before : Sofar c σ lv tb d
  cold : ColdSite I c σ (c.σ0.tls 0) off line d
  step : SetupStep c (SetupW (c.σ0.tls 0) c.threads) σ d σ1 d1
  /-- `execute_once`'s environment lets a dispatch write the setup's statics and what the pool then takes. -/
  writes : ∀ q, SetupW (c.σ0.tls 0) c.threads q ∨ PoolTakes (c.σ0.tls 0) line q → c.E.writes c.m0 q
  /-- The pool's own bytes were free before the setup, or are the program's that it takes. -/
  bytes : ∀ q, SiteW (site c P σ1 (coldLines line) d1) q → (σ.own q ∨ (d.get? q).isNone) ∨ PoolTakes (c.σ0.tls 0) line q
  /-- The new workers' thread-locals were free before the setup. -/
  words : ∀ i, 0 < i → i < c.threads → ∀ q, InRange (scratchCell (σ1.tls i) off) scratchCellBytes q ∨ ThreadWord σ1.tls i q → σ.own q ∨ (d.get? q).isNone
  main : σ1.tls 0 = c.σ0.tls 0
  tbs : P.tbs 0 = c.σ0.tls 0
  offEq : P.off = off
  /-- Std's statics and the random keys' after the setup. -/
  std : StdUsable (c.σ0.tls 0) d1
  random : RandomStatics d1
  /-- The frame's words after the setup. -/
  saved : Saved c d1
  start : Sofar (coldCtx c P σ1 (coldLines line) lv tb d1) σ1 lv tb d1
  pool : PoolSite (coldCtx c P σ1 (coldLines line) lv tb d1) P σ1 (coldLines line) tb lv d1
  /-- The new context's dispatches are at the pool's own offset and may write the pool's own bytes. -/
  held : PoolHeld (coldCtx c P σ1 (coldLines line) lv tb d1) P σ1 (coldLines line) d1
  /-- What the later parts take from the entry. -/
  entry : EntryPre (coldCtx c P σ1 (coldLines line) lv tb d1)
  /-- The same end seen from the call's own entry: the rebased call, for the blocks `pn` that the setup left live. -/
  back : (∃ W, c.E = topoEnv W) ∧ ∃ pn, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ DlogTableAt (c.rebase σ1 pn).σ0 c.m0.dmem c.tb0 ∧ Sofar (c.rebase σ1 pn) σ1 lv tb d1

end

public section

variable [Host] {I : Image} {c : Ctx} {P : PoolPlace} {σ σ1 : RtState} {p wp : BitVec 64} {off Sd : Nat} {line : BitVec 64 × Nat} {tb : Option GPowHdr}
  {lv : List Region} {d d1 : DataMem} {q : BitVec 64} {W : BitVec 64 → Prop}

omit [Host] in
/-- What the setup writes of the program's bytes is in its objects. -/
theorem setupW_obj [Kraken.Labels] {tls : BitVec 64} {T : Nat} (h : SetupW tls T q) : ∃ o ∈ setupObjs, InRange (o.at tls).1 (o.at tls).2 q := by
  rcases h with (h | ⟨-, h⟩) | h
  · exact ⟨_, pool_obj, h⟩
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tls) ▸ h)
    exact ⟨o, spawn_setup ho, hin⟩
  · exact ⟨_, inTask_obj, h⟩

/-- **The new context, from `cold_setup`'s conclusion** (`home` to `H`, `std`, `random`, `saved`). `hE`: the environment is `execute_once`'s; `hW`: it lets a dispatch
write the setup's statics and what the pool takes, none of them `TABLE`'s, `TOPOLOGY`'s or a read-only byte; `hsh`: the plan where the setup starts. -/
theorem ColdStart.of_setup (so : Sofar c σ lv tb d) (C : ColdSite I c σ (c.σ0.tls 0) off line d)
    (hs : (site c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ1 (coldLines line) d1).CtxStack)
    (H : SetupStep c (SetupW (c.σ0.tls 0) c.threads) σ d σ1 d1) (home : PoolHome c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ1 (coldLines line) d1)
    (main : σ1.tls 0 = c.σ0.tls 0) (std : StdUsable (c.σ0.tls 0) d1) (random : RandomStatics d1) (saved : Saved c d1)
    (fresh : ∀ q, PoolMem p wp c.threads d1 q ∨ LateOwn σ1 c.threads σ1.tls q → σ.own q ∨ (d.get? q).isNone)
    (src : ∀ q, PoolBytes σ1 c.threads p wp (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) σ1.tls d1 q ∨
      ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ1 off line).regions c.threads) q → ColdSrc σ d (c.σ0.tls 0) line q)
    (scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ1 off line).regions c.threads) q → ScrSrc σ d (c.σ0.tls 0) line q)
    (held : ColdHeld c σ (c.σ0.tls 0) line tb lv d) (hR : RoOff c) (hpre : EntryPre c) (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2)
    (hE : c.E = topoEnv W) (hoff : ScratchDtpoff off)
    (hsh : ∃ ph, c.K.Shared d (reg c.m0 .rsi) c.plan c.prog ph ∧ WordAt d (reg c.m0 .rdx + 728#64) 8 ph.program.toNat)
    (hW : ∀ q, SetupW (c.σ0.tls 0) c.threads q ∨ PoolTakes (c.σ0.tls 0) line q → W q)
    (hWoff : ∀ q, SetupW (c.σ0.tls 0) c.threads q → ¬ TableMem tb q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q) :
    ColdStart I c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ σ1 off line lv tb d d1 := by
  have hW1 : ∀ q, SetupW (c.σ0.tls 0) c.threads q ∨ PoolTakes (c.σ0.tls 0) line q → c.E.writes c.m0 q := fun q hq ↦ by
    rw [hE]
    exact hW q hq
  have hok : c.E.Ok σ1 (c.virt d1) c.threads := by
    rw [hE]
    exact ⟨home.ready.1.1, fun q hq ↦ (home.bytes q (.inl (static_poolBytes (.inl (.inl hq))))).2.1⟩
  have off1 : ∀ q, SetupW (c.σ0.tls 0) c.threads q → ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q := fun q hq ↦
    ⟨(hWoff q hq).1, by rw [hE]; exact (hWoff q hq).2, fun hr ↦ (hR q hr).2.1 (hW1 q (.inl hq))⟩
  have bytes : ∀ q, SiteW (site c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ1 (coldLines line) d1) q →
      (σ.own q ∨ (d.get? q).isNone) ∨ PoolTakes (c.σ0.tls 0) line q := fun q hq ↦ by
    rcases hq with hq | ⟨-, hq | hq⟩ | ⟨i, hi, hq⟩
    · exact .inr (.inl (by rw [← main]; exact hq))
    · exact .inl (fresh q (.inl hq))
    · exact (lateMem_iff.1 hq).imp (fun hq ↦ fresh q (.inr hq)) fun hq ↦ .inr (.inl hq)
    · exact (scr q (Pool.FinishCall.inScratch_regions (sc := setUpScratches σ1 off line) hi hq)).imp_right fun hq ↦ .inr (.inr hq)
  obtain ⟨pn, hpn, so1, S1, -⟩ := cold_next so hs H home main fresh src held
    hpre.table.1 (fun q hq ↦ hW1 q (.inl hq)) off1 hO hok
  have hstat : ∀ q, InRegions statRegions q → ¬ SiteW (site c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ1 (coldLines line) d1) q := fun q ⟨r, hr, hin⟩ hs ↦ by
    have hro : RoByte c q := .inl ⟨r, (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)) fun hr ↦
      List.mem_append_right _ hr, hin⟩
    exact ro_envW so hR hro ((bytes q hs).elim (fun h ↦ .inr (so.free_src h)) fun h ↦ .inl (hW1 q (.inr h)))
  have so2 : Sofar (coldCtx c (coldPlace σ1 (c.σ0.tls 0) p wp off Sd) σ1 (coldLines line) lv tb d1) σ1 lv tb d1 :=
    so1.toFresh hE (table_rebase hpre.table.1 hpre.tabOff) hstat
  -- a byte of the program's that is none of the setups' objects is as it was
  have same : ∀ {q}, (d.get? q).isSome → ¬ σ.own q → ¬ scratchRet c.m0 (c.S + segRunFrame) q →
      (∀ o ∈ setupObjs, ¬ InRange (o.at (c.σ0.tls 0)).1 (o.at (c.σ0.tls 0)).2 q) → d1.get? q = d.get? q := fun h1 h2 h3 h4 ↦
    H.same _ fun h ↦ h.elim h2 fun h ↦ h.elim (not_none h1) fun h ↦ h.elim (fun h ↦ h3 (scratchRet_of_scratch h)) fun h ↦
      have ⟨o, ho, hin⟩ := setupW_obj h
      h4 o ho hin
  have hsh1 : ∃ ph, c.K.Shared d1 (reg c.m0 .rsi) c.plan c.prog ph ∧ WordAt d1 (reg c.m0 .rdx + 728#64) 8 ph.program.toNat := by
    obtain ⟨ph, h1, h2⟩ := hsh
    refine ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 fun q hq ↦ ?_, h2.of_agree fun i hi ↦ ?_⟩
    · obtain ⟨m1, m2, m3⟩ := ro_mem so hR (.inr (.inl hq))
      exact same m1 m2 m3 (hR q (.inr (.inl hq))).2.2
    · obtain ⟨⟨m1, m2, -, m3, m4, -⟩, -⟩ := held.objs (reg c.m0 .rdx + 728#64 + BitVec.ofNat 64 i) (.inl ⟨(reg c.m0 .rdx, WalkMem.memBytes), by simp [objRegions, Ctx.ma], by
        rw [BitVec.add_assoc, show 728#64 = BitVec.ofNat 64 728 from rfl, ← BitVec.ofNat_add]
        exact inRange_ofLt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 728) (show 728 + 8 ≤ WalkMem.memBytes by decide))⟩)
      exact same m1 m2 m3 m4
  exact {
    before := so
    cold := C
    step := H
    writes := hW1
    bytes := bytes
    words := fun i h0 hi q hq ↦ by
      rcases hq with hq | hq | ⟨-, l, hl, hq⟩
      · have s := (home.ready.1.2.2.2.1 i hi).2.2.1 0 (Nat.lt_trans h0 hi) (Nat.ne_of_gt h0) q (.inl hq)
        rcases scr q ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩ with h | h | h
        · exact h
        · refine absurd (.inl ?_) s
          show InRange (scratchCell (σ1.tls 0) off) scratchCellBytes q
          rw [main, scratchCell_obj hoff]
          exact h
        · exact absurd (.inr h) s
      · exact fresh q (.inr (.inr ⟨i, h0, hi, hq⟩))
      · exact fresh q (.inr (.inl ⟨i, h0, hi, .inr ⟨l, hl, hq⟩⟩))
    main := main
    tbs := main
    offEq := rfl
    std := std
    random := random
    saved := saved
    start := so2
    pool := {
      ctx := S1.ctx
      ready := S1.ready
      image := S1.image
      objs := S1.objs
      ro := S1.ro
      blks := S1.blks
      table := S1.table }
    held := ⟨hoff, fun _ hq ↦ .inl hq⟩
    entry := (hpre.rebase so H hpn).fresh so1 hE hstat hsh1
    back := ⟨⟨W, hE⟩, pn, hpn, table_rebase hpre.table.1 hpre.tabOff, so1⟩ }

namespace ColdStart

variable {l : Nat → BitVec 64 × Nat}

/-- **The read-only bytes** are none that the pool uses. -/
theorem roOff (h : ColdStart I c P σ σ1 off line lv tb d d1) (hR : RoOff c) : RoOff (coldCtx c P σ1 (coldLines line) lv tb d1) := fun q hq ↦ by
  obtain ⟨h1, -, h3⟩ := hR q hq
  refine ⟨h1, fun hw ↦ ro_envW h.before hR hq ((h.bytes q hw).elim (fun h' ↦ .inr (h.before.free_src h')) fun h' ↦ .inl (h.writes q (.inr h'))), fun o ho ↦ ?_⟩
  show ¬ InRange (o.at (σ1.tls 0)).1 (o.at (σ1.tls 0)).2 q
  rw [h.main]
  exact h3 o ho

/-- **What the environment reads** is none that a dispatch may change. -/
theorem reads (h : ColdStart I c P σ σ1 off line lv tb d d1) (m : MachineData) (q : BitVec 64)
    (hq : (coldCtx c P σ1 (coldLines line) lv tb d1).E.reads m q) : ¬ EnvW (coldCtx c P σ1 (coldLines line) lv tb d1) q := by
  have hs : Statics q := .inl hq
  obtain ⟨h1, -, h3⟩ := h.start.reads q hq
  rintro (hw | hw | hw | ⟨b, hb, hin⟩)
  · exact quiet_siteW (h.pool.ctx.stat (.inl hs)) hw
  · exact h1 hw
  · exact not_none h3 hw
  · exact (h.start.fresh b hb).2.2.2 q hq hin

/-- **The new context is the same call, later.** `hla`, `hbl`: facts of the entry of `e`. -/
theorem later {e : Ctx} (h : ColdStart I c P σ σ1 off line lv tb d d1) (he : Later e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) :
    Later e (coldCtx c P σ1 (coldLines line) lv tb d1) :=
  he.fresh hla hbl h.before h.step (fun q hq ↦ h.writes q (.inl hq)) (fun q hq ↦ (h.bytes q hq).elim .inr fun hq ↦ .inl (h.writes q (.inr hq))) h.entry.table.1
    (h.main.trans (congrFun h.before.threads.1 0).symm) ((congrArg (wordOf d1 · 8) (BitVec.sub_add_cancel (rspOf c.m0) 2440#64)).symm.trans h.saved.2.2)

/-- **From the call's entry** to the new context's start. -/
theorem «from» {e : Ctx} (h : ColdStart I c P σ σ1 off line lv tb d d1) (he : From e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live)
    (hU : PoolUninit c.m0.dmem) : From e (coldCtx c P σ1 (coldLines line) lv tb d1) := by
  exact he.fresh hla hbl h.before h.step (fun q hq ↦ h.writes q (.inl hq)) (fun q hq ↦ (h.bytes q hq).elim .inr fun hq ↦ .inl (h.writes q (.inr hq))) h.entry.table.1
    (h.main.trans (congrFun h.before.threads.1 0).symm) hU
    ((congrArg (wordOf d1 · 8) (BitVec.sub_add_cancel (rspOf c.m0) 2440#64)).symm.trans h.saved.2.2)

end ColdStart

end

end ProverX64V3Clmul.Execute.SegRun.Top
