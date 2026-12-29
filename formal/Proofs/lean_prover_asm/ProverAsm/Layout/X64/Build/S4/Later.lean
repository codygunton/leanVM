module

public import ProverAsm.Layout.X64.Build.S4.Row
public import ProverAsm.Layout.X64.Build.Back.MemFacts
public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Back.BcRun
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Arith
public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Runtime.BarNet

/-!
# The tables' fills (S4): the runtime and the pool at a fill's call and after it

- `net_back`, `pool_back`: what the pool's code uses at a later point of the build, it could use at the start.
- `shared_later`: what the pool's code uses is apart from the runtime, the scratches and the callee's stack at a call
from the frame's base.
- `JobByte.usable`: a byte that a job may use is one that the caller may give to a fill.
- `disp_back`, `JobByte.disp`: what a call that dispatches may write besides its arguments.
- `fill_past`: `PastL` after a fill.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sf : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches}
    {a : BuildArgs}
  {m0 d1 d2 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {q : BitVec 64}

/-- **The pool's memory and what its threads write at a later point** are such bytes of the start. -/
theorem net_back (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ
    d1)
    (hq : BarFix.PoolNet σ T pool wp cell sc.tbs d1.dmem q) : BarFix.PoolNet σ0 T pool wp cell sc.tbs m0.dmem q := by
  rcases hq with hq | hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · rcases poolMem_thr (m := m0) hq.1 (P.since hq.1) hq with hx | ⟨i, h1, hi, hx⟩
    · exact .inl hx
    · exact .inr (.inr (.inr ⟨hq.1, .inl ⟨i, h1, hi, .inl hx⟩⟩))
  · exact .inr (.inl hq)
  · rcases (P.since hT).started i hi ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq
      exact .inr (.inr (.inl ⟨i, hi, .inl ⟨hT, h0, h1, hq⟩⟩))
    · rw [h2] at hq
      exact .inr (.inr (.inr ⟨hT, .inl ⟨i, h1, hi, .inl hq⟩⟩))
  · exact .inr (.inr (.inl ⟨i, hi, .inr hq⟩))
  · refine .inr (.inr (.inr ⟨hT, ?_⟩))
    unfold StartMem at hq ⊢
    rwa [P.threads.2] at hq

/-- **What the pool's code uses at a later point** it could use at the start. -/
theorem pool_back (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False)
    σ d1)
    (hq : PoolBytes σ T pool wp cell sc.tbs d1.dmem q) : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := by
  rcases hq with (hq | hq) | hq
  · exact (net_back P (.inl hq)).bytes
  · exact .inl (.inr hq)
  · exact (net_back P (.inr (.inr hq))).bytes

/-- **`SharedApart` at a call from the frame's base.** -/
theorem shared_later (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0) :
    SharedApart σ Sf pool wp T cell { sc with lines := l } [] d1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, hnt, hnp, hsh, hwi, -⟩ := h.frame.sharedApart
  have on : ∀ {q}, scratchRet d1 Sf q → scratchRet m0 S q := fun hx ↦ Fragment.callee_scratchRet h.rtPre.1 hSf hrsp hx
  have lf : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ LooseF σ0 T sc fr m0 q := fun hb hx ↦
    (pool_firm h hb (pool_isSome h hb)).1 (loose_mono P.sub hx)
  have reg : ∀ {q}, ¬ LooseF σ0 T sc fr m0 q → ¬ InRegions (sc.regions T) q →
      ¬ InRegions (Scratches.regions { sc with lines := l } T ++ []) q := by
    rintro q h1 h2 ⟨r, hr, hin⟩
    rw [List.append_nil] at hr
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h2 ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩, hin⟩
    · rw [List.mem_singleton.1 hr] at hin
      exact h1 (P.lines i (List.mem_range.1 hi) q hin)
  refine ⟨fun q hq ↦ ?_, hnt, hnp, fun q hq ↦ ?_, fun hT q hq ↦ ?_, fun hT ↦ ?_⟩
  · have hs := (P.rt.2.2.1.pre hq.1).statics q hq
    rintro (h' | h' | h' | h')
    · exact hs.1 (.inl h')
    · exact hs.1 (.inr (.inl h'))
    · exact hs.1 (.inr (.inr h'))
    · exact hs.2 h'
  · have hb := pool_back P hq
    have hx := pool_byte h hb
    exact ⟨fun hs ↦ hx.2.1 (on hs), fun ho ↦ lf hb (P.own q ho), (hsh q hb).2.2.1, reg (lf hb) hx.2.2.2.2.2.1⟩
  · obtain rfl := h.2.2.2.2.1.two hT
    have hr := ro_byte h hT hq
    obtain ⟨-, -, hg, h4, -⟩ := hwi hT q hq
    have hl : ¬ LooseF σ0 T sc fr m0 q := by
      rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩)
      · exact hr.1 h1
      · exact unm_none h1 hr.2.2.2.2
      · exact h4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
      · exact (h.entryOk (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self).ro hT q hq ⟨b, P.sub b hb,
          h1⟩
    refine ⟨fun hs ↦ hr.2.1 (on hs), fun ho ↦ hl (P.own q ho), hg, fun hx ↦
        reg hl h4 (by rw [List.append_nil]; exact hx),
      fun _ hx ↦ absurd hx List.not_mem_nil⟩
  · obtain rfl := h.2.2.2.2.1.two hT
    have E := h.entryOk (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
    have ed := entryM_dmem m0
    generalize entryM m0 = mE at E ed
    refine (since_facts hT E (by rw [ed]; exact P.since hT) P.liveT).start (fun q hq ↦ ?_) hT
    rw [ed]
    exact (P.statics h hS8 hT (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self (.inr (.inl hq))).1

/-- **A byte that a job may use** is one that the build may give to a fill, and none of the pool's or its statics. -/
theorem _root_.ProverAsm.Layout.X64.Build.Disp.JobByte.usable (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    {kind : ProverAsm.Model.Witness.Tables.TableKind} {fa : FillArgs} (hj : JobByte S σ0 T pool wp cell sc m0 l σ d1 q)
    :
    TableFill.Call.Usable ⟨rt, Sf, σ, T, pool, wp, cell, tb, { sc with lines := l }, kind, fa, d1, cold⟩ q ∧
      ¬ PoolBytes σ T pool wp cell sc.tbs d1.dmem q := by
  have hp : ¬ PoolBytes σ T pool wp cell sc.tbs d1.dmem q := fun hx ↦ hj.pool (pool_back P hx)
  refine ⟨⟨hj.mapped, fun hx ↦ hp hx.bytes, hj.off, fun hs ↦ hj.stack ?_⟩, hp⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e1 : (rspOf d1).toNat = (rspOf m0).toNat - 8 := by rw [hrsp]; exact Fragment.fragBase_toNat (m := m0) h.frame.1
  have e2 : (rspOf d1 - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 8 - Sf :=
      by rw [Fragment.sub_toNat (by omega), e1]
  have hs : InRange (rspOf d1 - BitVec.ofNat 64 Sf) (Sf + 8) q := hs
  rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hs
  omega

/-- **What a call that dispatches may write besides its arguments** it could write at the start, or it is of the
blocks
given back. -/
theorem disp_back (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    (hq : DispatchMem Sf σ pool wp T { sc with lines := l } d1 q) : DispatchMem S σ0 pool wp T sc m0 q ∨
    InRegions fr q := by
  have lo : LooseF σ0 T sc fr m0 q → DispatchMem S σ0 pool wp T sc m0 q ∨ InRegions fr q := by
    rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
    · exact .inl (.inr (.inl hx))
    · exact .inl (.inr (.inr (.inl hx)))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
    · exact .inr hx
  rcases hq with hx | hx | hx | (hx | ⟨hT, hx⟩) | ⟨i, hi, hx | hx⟩ | hx | hx
  · refine .inl (.inl ?_)
    have := (Fragment.callee_scratch h.rtPre.1 hSf hrsp hx).1
    unfold scratch
    exact Nat.lt_of_lt_of_le this (Nat.sub_le _ _)
  · exact lo (P.own q hx)
  · exact lo (P.none hx)
  · rcases poolMem_thr (m := m0) hx.1 (P.since hx.1) hx with hy | ⟨i, h1, hi, hy⟩
    · exact .inl (.inr (.inr (.inr (.inl (.inl hy)))))
    · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hx.1, .inl (.inl ⟨i, h1, hi, .inl hy⟩)⟩)))))
  · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, lateMem_same P.threads hx⟩)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))))
  · exact lo (P.lines i hi q hx)
  · exact lo (P.own q hx)
  · exact lo (P.none hx)

/-- **A byte of the cuts' regions** is none that such a call writes: the call's stack is below the frame. -/
theorem kept_disp (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    ¬ DispatchMem Sf σ pool wp T { sc with lines := l } d1 q := by
  have hS8 : 8 ≤ S := by omega
  intro hW
  by_cases hs : scratch m0 S q
  · have hoff := (keep_off h hS8 hk).2.2
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    have hs' : InRange (rspOf m0 - BitVec.ofNat 64 S) S q := hs
    have hoff' := hoff
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs' hoff'
    have hf : Fragment.InFrag m0 2888 q := h.frame.inFrag_iff.2 (by omega)
    have fi := P.inFrag h hS8 hf
    have np : ¬ PoolBytes σ T pool wp cell sc.tbs d1.dmem q := fun hb ↦ (pool_byte h (pool_back P hb)).2.2.1 hf
    rcases hW with hx | hx | hx | (hx | ⟨hT, hx⟩) | ⟨i, hi, hx | hx⟩ | hx | hx
    · exact hoff (Fragment.callee_scratch h.rtPre.1 hSf hrsp hx).1
    · exact fi.1 hx
    · exact unm_none hx fi.2.2
    · exact np (.inl (.inl hx))
    · exact np (lateMem_bytes hT hx)
    · exact (h.frame.byte hf).2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩
    · exact (frame_firm h hS8 (.inl hf)).2 (loose_mono P.sub (P.lines i hi q hx))
    · exact fi.1 hx
    · exact unm_none hx fi.2.2
  · rcases disp_back h hSf P hrsp hW with hy | ⟨b, hb, hy⟩
    · exact keep_dispatch h hS8 hk hs hy
    · exact keep_loose h hS8 hk (.inr ⟨b, P.sub b hb, hy⟩)

/-- **A byte that a job may use** is none that such a call writes. -/
theorem _root_.ProverAsm.Layout.X64.Build.Disp.JobByte.disp (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    (hj : JobByte S σ0 T pool wp cell sc m0 l σ d1 q) : ¬ DispatchMem Sf σ pool wp T { sc with lines := l } d1 q := by
  obtain ⟨hu, hp⟩ := hj.usable h hSf P hrsp (kind := .set) (fa := ⟨a.trace, #[], 0, a.mem, a.pages, 0, #[], #[], #[], 0,
      [], fun _ ↦ False⟩)
  rintro (hx | hx | hx | (hx | ⟨hT, hx⟩) | ⟨i, hi, hx⟩ | hx | hx)
  · exact hu.stack (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact hj.off.1 hx
  · exact TableFill.none_of_usable hu hx
  · exact hp (.inl (.inl hx))
  · exact hp (lateMem_bytes hT hx)
  · exact hj.off.2.2 i hi hx
  · exact hj.off.1 hx
  · exact TableFill.none_of_usable hu hx

/-- **`PastL` after a call of a fill's kind**, from what such a call says of its own entry `d1`: the runtime, the
pool,
the live blocks and the workers' lines are as there, and memory changed where code that dispatches may write, and in
the
bytes `W`: loose bytes, the frame, `IN_TASK`. The state may be one inside the call. -/
theorem later_past (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0) {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {W : BitVec 64 → Prop}
    (hrt : RtAt rt σ2 d2.dmem) (hready : PoolAtStart cold σ2 T pool wp cell { sc with lines := l2 } d2.dmem)
    (hown : ∀ q, σ2.own q → RtMem σ T l d1.dmem q) (hth : SameThreads σ σ2)
    (hkept : KeptOff (RtMem σ T l d1.dmem) d1.dmem d2.dmem) (hl : ∀ i < T, l2 i = l i)
    (hlive : ∀ b, b ∈ σ2.live ↔ b ∈ σ.live)
    (hhole : ∀ q, InHole q → (d1.dmem.get? q).isNone → (d2.dmem.get? q).isNone)
    (hL : 2 ≤ T → CallSince T pool wp [] σ l d1.dmem σ2 l2 d2.dmem)
    (hs : SameOutside d1.dmem d2.dmem fun q ↦ DispatchMem Sf σ pool wp T { sc with lines := l } d1 q ∨ W q)
    (hW : ∀ q, W q → LooseF σ0 T sc fr m0 q ∨ Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ2 d2 := by
  have rl : ∀ {q}, RtMem σ T l d1.dmem q → LooseF σ0 T sc fr m0 q := fun {q} hx ↦ by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact P.own q hx
    · exact P.none hx
    · exact P.lines i hi q hx
  have hsame : ∀ q, ¬ (DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRegions fr q ∨ False) →
      d2.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
    have nl : ¬ LooseF σ0 T sc fr m0 q := by
      rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
      · exact hq (.inl (.inr (.inl hx)))
      · exact hq (.inl (.inr (.inr (.inl hx))))
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
      · exact hq (.inr (.inr (.inr (.inl hx))))
    refine (hs q ?_).trans (P.same q hq)
    rintro (hx | hx)
    · exact (disp_back h hSf P hrsp hx).elim (fun hx ↦ hq (.inl hx)) fun hx ↦ nl (.inr hx)
    · exact (hW q hx).elim nl fun hx ↦ hq (.inr (hx.imp_right .inl))
  have weak : ∀ {q}, Loose σ T l [] d1.dmem q → Loose σ T l a.taken d1.dmem q := loose_mono fun _ hb ↦
      absurd hb List.not_mem_nil
  refine PastLAt.congr_lines (l := l2) h (.of_parts h P.sub P.tab hrt (fun b hb h1 h2 ↦
      (hlive b).2 (P.live b hb h1 h2)) (fun q hq ↦ rl (hown q hq))
    (fun i hi q hq ↦ P.lines i hi q (by rwa [hl i hi] at hq)) (fun b hb hn ↦ P.new b ((hlive b).1 hb) hn)
    ⟨hth.1.trans P.threads.1, hth.2.trans P.threads.2⟩ (fun q hh hu ↦ hhole q hh (P.hole q hh hu))
    (fun q hn hm ↦ hkept q (fun hx ↦ hn (rl hx)) (P.kept q hn hm)) (fun hT ↦ ?_) hready.tls (fun hT ↦
    PoolIdle.of_pre (hready.pre hT))
    (fun q hq hm ↦ hsame q ?_) hsame) (fun i hi ↦ (hl i hi).symm)
  · have L := hL hT
    exact (P.since hT).trans ⟨fun q hn hm ↦ L.kept q (fun hx ↦ hn (weak hx)) hm, fun q hq ↦ weak (L.own q hq),
        fun w hw q hq ↦ weak (L.lines w hw q hq),
      L.threads, L.workers, L.started⟩
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hy

/-- **`PastL` after a fill**, which writes windows of loose bytes and `filled` in the frame. -/
theorem fill_past (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    {kind : ProverAsm.Model.Witness.Tables.TableKind} {fa : FillArgs}
    (hR : ∀ q, InRegions fa.regions q ∨ InRange (off (reg d1 .rsi) 96) 8 q → LooseF σ0 T sc fr m0 q ∨ Fragment.InFrag m0
    2888 q)
    (hQ : TableFill.FillPost ⟨rt, Sf, σ, T, pool, wp, cell, tb, { sc with lines := l }, kind, fa, d1, cold⟩ d2) :
    ∃ σ2, PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ2 d2 ∧
        ∀ b, b ∈ σ2.live ↔ b ∈ σ.live := by
  obtain ⟨σ2, l2, ⟨⟨hrt, -, hready, -, -, -, hown, hth⟩, ⟨-, hkept⟩, -, hs⟩, hl, hlive, hhole, -, -, -, -, -, -, hL⟩ :=
      hQ
  refine ⟨σ2, later_past h hSf P hrsp hrt hready (fun q hq ↦ ?_) hth hkept hl hlive hhole hL
    (fun q hq ↦ hs q fun hx ↦ hq (hx.imp_left (·.1))) fun q hq ↦ (hR q hq).imp_right .inl, hlive⟩
  rcases hown q hq with hx | hx | ⟨r, hr, hx⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · rw [List.nil_append] at hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact .inr (.inr ⟨i, List.mem_range.1 hi, hx⟩)

end

end

#guard_axioms shared_later
#guard_axioms later_past
#guard_axioms fill_past

end ProverAsm.Layout.X64.Build.S4
