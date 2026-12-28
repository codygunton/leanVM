module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Ret
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Calls
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Walks

/-!
# `heap_base::<Segment>` (x86-64): the entry, quiet steps and the panics

- `Ctx.Pre.match_ent`: the entry's state (`entS`) describes the call's machine;
- `Ctx.Pre.entry_body`: a leaf after the pushes (`pushOk`) is a body state of the entry's machine;
- `Body.quiet`: a leaf of a body state writing only the frame below the pushes (`quietOk`), R12
  the segment, is a body state of the same machine;
- `Body0.panic`: a panic's block (`240`, `245`, `249`) reaches a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart')
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
theorem pushOk_iff {S : SState} : pushOk S = true ↔
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r12 = some (.ptr 1 0) ∧ S.reg .r14 = some (.ptr 2 0) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 80) ∧
    ∀ y ∈ [(8, Reg64.rbp), (16, .r15), (24, .r14), (32, .r13), (40, .r12), (48, .rbx)],
      ∀ i < 8, findWrite 0 (80 - y.1 + i) S.mem = some (.reg y.2, i) := by
  simp only [pushOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, and_assoc]

omit [Kraken.Labels] in
theorem quietOk_iff {S : SState} : quietOk S = true ↔
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.ptr 2 0) ∧
    ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by
  simp only [quietOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  tauto

omit [Kraken.Labels] in
/-- **The bytes a leaf writes in the frame**, its writes in region 0 from `lo` to `hi`. -/
theorem written_frame {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} {S : SState} {lo hi : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) {p : BitVec 64}
    (hp : Written (henv F sa out st rs ro (fun _ ↦ 0) rt0) S p) :
    F.toNat + lo ≤ p.toNat ∧ p.toNat < F.toNat + hi := by
  obtain ⟨w, hwm, b, sz, hbs, h1, h2⟩ := hp
  obtain ⟨hr, hlo, hhi⟩ := hw w hwm
  rw [hr] at hbs
  simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbs
  obtain ⟨rfl, rfl⟩ := hbs
  omega

namespace Ctx.Pre

variable (P : c.Pre)
include P

/-- **A byte of the call's stack is off the machine's footprint at the entry.** -/
theorem notFoot0 {p : BitVec 64} (hp : scratchRet c.m0 c.S p) :
    ¬ Foot c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb p := by
  have O := P.call.toSegOn
  have hnw := P.W0_noWrap
  rintro (⟨x, hx, hin⟩ | hT | ⟨e, he, hin⟩)
  · exact not_inRange_of_apart' hnw (O.held.disj.1 x hx) (apart_symm' (O.stack x hx)) hp hin
  · exact not_tableMem O.held.table hnw P.W0_off hp hT
  · exact not_inRange_of_apart' hnw (O.held.empty e he).1 (apart_symm' (O.emptyStack e he)) hp hin

/-- The frame's bytes are in the call's stack. -/
theorem frame_in {i : Nat} (hi : i < frameBytes) : scratchRet c.m0 c.S (c.F + BitVec.ofNat 64 i) := by
  have := P.T80'
  have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have hF := P.F_toNat
  unfold frameBytes at hi
  rw [P.scratchRet_iff, toNat_add_of_lt (by rw [hF]; omega), hF]
  omega

/-- **The frame, the segment and the result at the entry.** -/
theorem base0 : Base c.F c.sa c.out c.m0.dmem := by
  have O := P.call.toSegOn
  have hT := P.T80'
  have htop := P.top
  have hF := P.F_toNat
  have hW0 := P.W0_toNat
  have hS80 : c.S = c.T + 80 := rfl
  have hfw : ∀ {a : BitVec 64} {k : Nat}, Apart c.W0 (c.S + 8) a k → Apart c.F frameBytes a k :=
    fun h ↦ by unfold Apart at *; unfold frameBytes; rw [hW0] at h; rw [hF]; omega
  have hsS : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
    List.mem_cons_self
  obtain ⟨hmo, hnwo, -, -, hapo⟩ := P.outOk
  exact ⟨fun i hi ↦ (P.stack0 (P.frame_in hi)).1, by unfold NoWrap frameBytes; rw [hF]; omega,
    O.held.mapped _ List.mem_cons_self, O.held.disj.1 _ List.mem_cons_self, hmo, hnwo,
    hfw (apart_symm' (O.stack _ hsS)), hfw (apart_symm' hapo), apart_symm' (P.outSeg _ hsS)⟩

/-- **The entry's state describes the call's machine.** -/
theorem match_ent (rt0 : BitVec 64) :
    Match (henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) rt0) entS c.m0 ∧
      (henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) rt0).WFRo := by
  have hT := P.T80'
  have hF := P.F_toNat
  have htop := P.top
  refine ⟨match_ofMachine_ro (m := c.m0) (regions := [(c.F, frameBytes), (c.sa, 272), (c.out, 72)])
      (vars := fun _ ↦ 0) (ret := rt0) (ro := []) (sregions := [frameBytes, 272, 72])
      (known := [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]) (labels := [])
      (bounds := []) (aliases := []) (by simp [RegionsOk]) ⟨?_, henv_ptr henv_base1 rfl,
        henv_ptr henv_base2 rfl, trivial⟩ trivial trivial trivial,
    henv_wf P.base0 (fun _ h ↦ by cases h) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  show rspOf c.m0 = c.F + BitVec.ofInt 64 80
  rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of_lt (by rw [hF]; omega), hF]
  show c.R.toNat = c.R.toNat - 80 + 80
  omega

/-- **After the pushes**: a leaf of the entry's state of `pushOk`'s shape is a body state of the
call's machine. -/
theorem entry_body {S : SState} {st : MachineData}
    (hm : Match (henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) 0) S st)
    (hwf : (henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) 0).WFRo) (hok : pushOk S = true) :
    Body c c.σ c.h c.s c.tb st := by
  obtain ⟨hrsp, hr12, hr14, hw, hpush⟩ := pushOk_iff.1 hok
  have O := P.call.toSegOn
  have hT := P.T80'
  have htop := P.top
  have hF := P.F_toNat
  have hS80 : c.S = c.T + 80 := rfl
  set env := henv c.F c.sa c.out c.m0 [] [] (fun _ ↦ 0) 0 with henv_def
  have hb0 : env.base 0 = c.F := henv_base0
  -- The writes: the pushes, from 48 below the entry's RSP.
  have hW : ∀ p, Written env S p → c.R.toNat - 48 ≤ p.toNat ∧ p.toNat < c.R.toNat := fun p hp ↦ by
    have := written_frame (lo := 32) (hi := 80) hw hp
    omega
  have hX : ∀ p, Written env S p → scratchRet c.m0 c.S p := fun p hp ↦ by
    have := hW p hp; rw [P.scratchRet_iff]; omega
  have hk : Kept c.m0.dmem st.dmem := hm.kept_ro hwf
  have hsame : SameOutside c.m0.dmem st.dmem (Written env S) := hm.sameOutside_ro hwf
  have hstep : SegStep c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (Written env S)
      c.σ c.h c.s c.tb c.m0 st :=
    SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk hsame
      (fun _ hp ↦ .inr hp) (fun p hp ↦ (P.stack0 (hX p hp)).2.1)
      (fun l hl i hi hp ↦ P.call.rt.2.2.2.2.2 l hl i hi (hX _ hp))
      (O.held.agree hk fun p hp ↦ hsame p fun hx ↦ P.notFoot0 (hX p hx) hp) rfl
      fun p hp ↦ (P.stack0 (hX p hp)).1
  have hrsp' : rspOf st = c.R - 72#64 := by
    rw [show rspOf st = st.regs.get64 .rsp from rfl, hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [hb0, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_lt (by rw [hF]; omega), hF, P.sub_toNat (by decide)]
    omega
  have hdf : st.df = false := hm.df.trans O.df
  refine ⟨⟨hrsp', henv_reg_ptr hm henv_base2 hr14, hdf, fun y hy ↦ ?_, fun i hi ↦ ?_,
    hstep.mono fun p hp ↦ ?_, ?_, rfl⟩, henv_reg_ptr hm henv_base1 hr12⟩
  · -- A pushed register's slot.
    have hy80 : y.1 ≤ 80 ∧ 8 ≤ y.1 := by
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hwd := hm.wordAt_written (o := 80 - y.1) (n := 8) (show env.regions[0]? = some (c.F, 88)
      from rfl) (by omega) (hpush y hy) (BitVec.isLt _)
    rw [P.push_addr hy80.1] at hwd
    exact hwd
  · -- The return address: no write covers it.
    have e : c.R + BitVec.ofNat 64 i = c.F + BitVec.ofNat 64 (80 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by rw [hF]; omega), hF]
      omega
    rw [e]
    refine hsame _ fun hp ↦ ?_
    have := written_frame (lo := 32) (hi := 80) hw hp
    rw [toNat_add_of_lt (by rw [hF]; omega)] at this
    omega
  · have := hW p hp
    rw [P.scratch_iff]; omega
  · -- On the machine, 72 bytes lower.
    have O' : SegOn c.rt (c.T + 8 + 72) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := by
      rw [show c.T + 8 + 72 = c.S by omega]; exact O
    refine O'.descend (j := 72) (by rw [hrsp']) hdf hk fun p hp ↦ hsame p fun hx ↦ hp ?_
    have := hW p hx
    rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by
      unfold NoWrap; rw [P.sub_toNat (by decide)]; omega), P.sub_toNat (by decide)]
    omega

end Ctx.Pre

variable {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {st : MachineData}

/-- **A quiet step**: a leaf of a body state writing only the frame below the pushes, R12 the
segment, is a body state of the same machine. -/
theorem Body.quiet (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} {S : SState} {st' : MachineData}
    (hwf : (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S st') (hok : quietOk S = true)
    (hr12 : reg st' .r12 = c.sa) : Body c σ1 h1 s1 tb1 st' := by
  obtain ⟨hrsp, hr14, hw⟩ := quietOk_iff.1 hok
  have hT := P.T80'
  have htop := P.top
  have hF := P.F_toNat
  have hS80 : c.S = c.T + 80 := rfl
  have hW : ∀ p, Written (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S p → c.Low p :=
    fun p hp ↦ by
      have := written_frame (lo := 0) (hi := 32) (fun w hw' ↦ ⟨(hw w hw').1, Nat.zero_le _,
        (hw w hw').2⟩) hp
      refine ⟨?_, by omega⟩
      rw [P.scratch_iff]; omega
  have hs := B.write P (fun p hp ↦ by
      have := (hW p hp).1; rw [P.scratch_iff] at this; rw [P.scratchRet_iff]; omega)
    (hm.kept_ro hwf) (hm.sameOutside_ro hwf)
  have hrsp' : rspOf st' = c.R - 72#64 := by
    rw [show rspOf st' = st'.regs.get64 .rsp from rfl, hm.regs .rsp _ hrsp]
    show (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).base 0 + BitVec.ofInt 64 8 = _
    rw [henv_base0]
    exact (B.rspF P).symm.trans B.rsp
  exact ⟨B.next P hs hW hrsp' (henv_reg_ptr hm henv_base2 hr14) (hm.df.trans B.df) rfl, hr12⟩

end

public section
variable [Host] {k : Nat} {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData}

/-- **A panic's block** (`panicS`, one leaf: a call of a stop entry): from a body state at its
directive `i`, the machine reaches a stop entry. -/
theorem Body0.panic (hp : Placed code k) (P : c.Pre)
    (B : Body0 c σ1 h1 s1 tb1 st) {i i' : Nat} {cs : List (SBool × Bool)} {l : Label} {S : SState}
    (hw : run code (jumpTable code) cuts i panicS = some [⟨cs, S, .call l i'⟩])
    (hl : l ∈ stopEntries) {st0 : MachineState} (hst : st0.data = st)
    (hpc : st0.pc = Host.addrOf (k + i)) : Eventually (step1 Host.exe) (Goal c) st0 := by
  subst hst
  have hb := B.base P
  have hnw : NoWrap c.F 16 := by unfold NoWrap; have := hb.frameNw; unfold NoWrap frameBytes at this; omega
  set env : Env := { Env.ofMachine st0.data [(c.F, 16)] (fun _ ↦ 0)
    (Host.addrOf (k + i')).toBitVec with roRegions := [] } with henv_def
  have hwf : env.WFRo := by
    refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' _ hne h h' ↦ ?_⟩
    all_goals rcases r with _ | r <;> simp [env, Env.ofMachine] at h
    · obtain ⟨rfl, rfl⟩ := h; exact hnw
    · obtain ⟨rfl, rfl⟩ := h; exact fun j hj ↦ hb.frame j (by unfold frameBytes; omega)
    · rcases r' with _ | r' <;> simp [env, Env.ofMachine] at h'
      exact absurd rfl hne
  have hm : Match env panicS st0.data :=
    match_ofMachine_ro (m := st0.data) (regions := [(c.F, 16)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + i')).toBitVec) (ro := []) (sregions := [16])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [])
      (by simp [RegionsOk]) ⟨by
        show rspOf st0.data = c.F + BitVec.ofInt 64 8
        exact B.rspF P, trivial⟩ trivial trivial trivial
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st' ⟨_, _, hpc'⟩ ↦ ?_, trivial⟩
  exact .done _ (.inr ⟨l, hl, hpc'.1⟩)

/-- **The panics**: from a body state at `240`, `245` or `249`, a stop entry. -/
theorem Body0.panics (hp : Placed code k) (P : c.Pre)
    (B : Body0 c σ1 h1 s1 tb1 st) {st0 : MachineState} (hst : st0.data = st) {i : Nat}
    (hi : i = 240 ∨ i = 245 ∨ i = 249) (hpc : st0.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (Goal c) st0 := by
  rcases hi with rfl | rfl | rfl
  · exact B.panic hp P wP240 (by decide +kernel) hst hpc
  · exact B.panic hp P wP245 (by decide +kernel) hst hpc
  · exact B.panic hp P wP249 (by decide +kernel) hst hpc

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
