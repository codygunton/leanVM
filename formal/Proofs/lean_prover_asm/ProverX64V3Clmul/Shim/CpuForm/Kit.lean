module

public import ProverX64V3Clmul.Shim.ExecuteWithKit
public import ProverAsm.Contract.Prove.FormJoin
import ProverAsm.Heavy

/-!
# `cpu::prove` on the one form: its memory, and the state between its calls

For the walk of `cpu::prove` (`Shim/CpuForm/Entry.lean`), over any words for the thread pool that meet the form's laws
(`EnvVocab.Laws`, `EnvVocab.ImageKeeps`).

- `In`: the precondition's facts (`Form.CpuProvePre`), by name, and the laws;
- `Out`: the function's outer memory: the runtime's, the callees' stack, what a dispatch writes, `TABLE`'s; `Ent`: a
  byte of the function's own; `In.w0`: a byte that the function writes is `Clean`;
- `Now`: the state between the calls: `Leaves` from the entry, with the entry's registers. `Now.walk`: across the
  function's own writes; `exit_now`: at a return.
-/

namespace ProverX64V3Clmul.Shim.CpuForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.Form (EnvVocab Leaves Source Freed Clean source_outer)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (base objs frameRs W0 g0 base_toNat stack_ok
  scratchRet_of_out scratchRet_frame scratchRet_of_frame apart_frame apart_got memcpy_mem free_mem entry_regions okq
  inLim_w0 scratchRet_callee region0 region1)
open ProverX64V3Clmul.Shim.ExecuteWith (inRange_of callerObjs_byte)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)

set_option Elab.async false

@[expose] public section

/-! ## The function's memory -/

/-- The function's outer memory: the runtime's at the entry, the callees' stack below the frame, what a dispatch
writes, `TABLE`'s. -/
def Out [Kraken.Labels] (V : EnvVocab) (E : V.Env) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - CpuProve.frameSize) a ∨ V.Writes E m0.dmem a ∨ TableMem dt a

/-- **What the calls may release** to the operating system: the runtime's memory at the entry and the blocks that a call
which is given nothing may free, the scratches' lines. -/
abbrev Rel [Kraken.Labels] (V : EnvVocab) (E : V.Env) (σ0 : RtState) (a : BitVec 64) : Prop :=
  σ0.own a ∨ ∃ b, Freed V E [] b ∧ InRange b.1 b.2 a

/-- At a cut of the function (`At2`), its calls having released no byte outside `Rel`. -/
abbrev AtC [Host] (V : EnvVocab) (E : V.Env) (dt : Option GPowHdr) (σ0 : RtState) (S k : Nat) (m0 : MachineData)
    (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH c P g st (some (Rel V E σ0))

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent [Kraken.Labels] (V : EnvVocab) (E : V.Env) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out V E dt σ0 S m0 a

/-- **The precondition's facts**, by name (`Form.CpuProvePre`), with the laws of the pool's words. -/
structure In [Host] (V : EnvVocab) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ0 : RtState) (E : V.Env)
    (dt : Option GPowHdr) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m0 : MachineData) : Prop where
  laws : V.Laws
  imageKeeps : V.ImageKeeps
  rt : RtPre rt S σ0 m0
  df : m0.df = false
  prog : Form.ProgramIn V PR S σ0 E dt x program bl [(reg m0 .rdi, 296)] m0
  objsOk : CallerObjs σ0 m0 S (objs m0)
  disj : TranscriptTier.Disjoint (objs m0)
  got : GotApart (reg m0 .rdi) 296
  gotP : GotApart (reg m0 .rsi) 216
  reads : Form.Reads V S σ0 E dt PW program (objs m0) m0
  state : V.State E σ0 m0.dmem
  off : V.Off E S (objs m0 ++ bl) σ0 m0

/-- **The state between the function's calls**, in `d`: what they leave from the entry on (`Leaves`), the entry's
registers with `d`'s memory; the direction flag clear. -/
structure Now [Kraken.Labels] (V : EnvVocab) (rt : Runtime) (S : Nat) (E : V.Env) (dt : Option GPowHdr) (σ0 : RtState)
    (m0 : MachineData) (σ1 : RtState) (E1 : V.Env) (dt1 : Option GPowHdr) (hd : List HeapBlock) (d : MachineData) :
    Prop where
  leaves : Leaves V rt S σ0 σ1 E E1 dt dt1 (InRange (reg m0 .rdi) 296) [] hd m0 { m0 with dmem := d.dmem }
  df : d.df = false

section
variable [Host] {V : EnvVocab} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : V.Env} {dt : Option GPowHdr}
  {m0 : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

theorem In.of_pre {ρ : Nat} (hV : V.Laws) (hI : V.ImageKeeps)
    (h : Form.CpuProvePre V PR rt S σ0 E dt x PW program bl ρ m0) : In V PR rt S σ0 E dt x PW program bl m0 := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨hV, hI, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩

/-- **A byte of the function's stack or of its objects**: data memory, not the runtime's, none a dispatch reads or
writes, none of `TABLE`'s. -/
theorem In.mine (H : In V PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRegions (objs m0) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬V.Bytes E m0.dmem a ∧ ¬TableMem dt a := by
  have hb : ¬V.Bytes E m0.dmem a := fun hb ↦ by
    obtain ⟨-, h1, h2⟩ := H.off.1 a hb
    exact h.elim h1 fun ⟨r, hr, hp⟩ ↦ h2 ⟨r, List.mem_append_left _ hr, hp⟩
  have ht : ¬TableMem dt a := fun ht ↦ by
    obtain ⟨h1, h2, -⟩ := H.reads.tableOff a ht
    exact h.elim h1 h2
  have hm : (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
    rcases h with h | ⟨r, hr, hp⟩
    · obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
      unfold scratchRet at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
      exact stack_ok H.rt (by omega) (by omega)
    · obtain ⟨h1, h2, -⟩ := callerObjs_byte H.objsOk hr hp
      exact ⟨h1, h2⟩
  exact ⟨hm.1, hm.2, hb, ht⟩

/-- Such a byte is none that the runtime may come to own. -/
theorem In.not_src (H : In V PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRegions (objs m0) a) : ¬Source σ0 m0 (Freed V E []) a := fun hs ↦ by
  obtain ⟨h1, h2, h3, -⟩ := H.mine h
  rcases source_outer H.laws hs with hs | hs | hs
  · exact h2 hs
  · rw [Option.isNone_iff_eq_none.mp hs] at h1
    cases h1
  · exact h3 (.inr hs)

/-- `TABLE` is off the runtime's GOT slots. -/
theorem In.table_got (H : In V PR rt S σ0 E dt x PW program bl m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬TableMem dt (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hg, ht⟩ := H.reads.table
  rintro (h | ⟨g, rfl, b, hb, h⟩)
  · exact hg l hl i hi h
  · exact H.rt.2.2.2.2.1.2.1 b (ht.2.2.2.1 b hb).1 l hl i hi h

omit [Host] in
/-- A byte that is none of the slots' is off them. -/
theorem gotApart_one [Kraken.Labels] {a : BitVec 64}
    (h : ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) : GotApart a 1 := fun l hl i hi hp ↦ by
  obtain ⟨j, hj, e⟩ := InRange.offset hp
  obtain rfl : j = 0 := by omega
  exact h l hl i hi ((BitVec.add_zero a).symm.trans e)

/-- **What the function writes is clean**: its own, off the GOT slots; the result or the scratch stack. -/
theorem In.w0 (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {a : BitVec 64}
    (h : W0 m0 a) :
    Clean V E σ0 dt [] m0 a ∧ (InRange (reg m0 .rdi) 296 a ∨ scratch m0 S a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  have cl : ∀ {a}, scratchRet m0 S a ∨ InRegions (objs m0) a → GotApart a 1 → Clean V E σ0 dt [] m0 a :=
    fun h hg ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := H.mine h
      exact ⟨h1, h2, h3, h4, fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, hg⟩
  rcases h with h | h
  · rw [inRange_iff (by omega)] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (n := CpuProve.frameSize) h.1 h.2
    have hs := scratchRet_frame H.rt hS (i := i) (by omega)
    refine ⟨cl (.inl hs) (gotApart_one fun l hl j hj he ↦ hgoff l hl j hj (he ▸ hs)), .inr ?_⟩
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
    omega
  · exact ⟨cl (.inr ⟨_, List.mem_cons_self, h⟩) (gotApart_one fun l hl j hj he ↦ H.got l hl j hj (he ▸ h)), .inl h⟩

/-- What the runtime may take is outer memory, or was not data memory. -/
theorem In.src_out (H : In V PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64}
    (h : Source σ0 m0 (Freed V E []) a) : Out V E dt σ0 S m0 a ∨ Unm m0 a := by
  rcases source_outer H.laws h with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))

/-- A byte of outer memory, or not data memory, is not the function's. -/
theorem not_ent {a : BitVec 64} (h : Out V E dt σ0 S m0 a ∨ Unm m0 a) (he : Ent V E dt σ0 S m0 a) : False := by
  rcases h with h | h
  · exact he.2 h
  · have := he.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-! ## The regions of every cut -/

/-- A frame byte is the function's. -/
theorem ent_frame (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {i : Nat}
    (hi : i < CpuProve.frameSize + 8) : Ent V E dt σ0 S m0 (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inl (scratchRet_frame H.rt hS hi))
  refine ⟨h1, ?_⟩
  rintro (h | h | h | h)
  · exact h2 h
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb] at h
    omega
  · exact h3 (.inr h)
  · exact h4 h

/-- A byte of the function's objects is the function's. -/
theorem ent_obj (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {q : BitVec 64 × Nat}
    (hq : q ∈ objs m0) {i : Nat} (hi : i < q.2) : Ent V E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, ho⟩ := H.objsOk q hq
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inr ⟨q, hq, inRange_of hnw hi⟩)
  refine ⟨h1, ?_⟩
  rintro (h | h | h | h)
  · exact h2 h
  · exact (ho i hi).2 (scratchRet_of_out hS h)
  · exact h3 (.inr h)
  · exact h4 h

/-- A byte of a GOT slot is the function's. -/
theorem ent_got (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : Ent V E dt σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, hgs, hgoff⟩ := id H.rt
  refine ⟨(hgs.1 l hl).1.1 i hi, ?_⟩
  rintro (h | h | h | h)
  · exact (hgs.1 l hl).2.2 i hi h
  · exact hgoff l hl i hi (scratchRet_of_out hS h)
  · exact H.off.2 _ h l hl i hi (by
      unfold InRange
      rw [BitVec.sub_self]
      decide)
  · exact H.table_got hl hi h

/-- **The regions of every cut**: not wrapping, the function's, pairwise apart. -/
theorem frame_facts (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent V E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, ⟨hgs, -, hgpair⟩, hgoff⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwr, hor⟩ := H.objsOk _ (List.mem_cons_self ..)
  have hmf : Apart (gotAddr "memcpy") 8 (gotAddr "free") 8 :=
    Or.symm (List.pairwise_iff_forall_sublist.mp hgpair (by decide : ["free", "memcpy"].Sublist runtimeSyms))
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame H hS hi⟩,
      ⟨hnwr, fun i hi ↦ ent_obj H hS (q := (reg m0 .rdi, 296)) (List.mem_cons_self ..) hi⟩,
      ⟨(hgs _ memcpy_mem).2.1, fun i hi ↦ ent_got H hS memcpy_mem hi⟩,
      ⟨(hgs _ free_mem).2.1, fun i hi ↦ ent_got H hS free_mem hi⟩⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame H.rt hS (by decide) fun j hj ↦ (hor j hj).2,
        apart_frame H.rt hS (by decide) fun j hj ↦ hgoff _ memcpy_mem j hj,
        apart_frame H.rt hS (by decide) fun j hj ↦ hgoff _ free_mem j hj⟩,
      ⟨apart_got (by simp) hnwr H.got memcpy_mem (hgs _ memcpy_mem).2.1,
        apart_got (by simp) hnwr H.got free_mem (hgs _ free_mem).2.1⟩, hmf⟩

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : rs[r]? = some (b, n)) : NoWrap b n ∧ ∀ i < n, Ent V E dt σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts H hS).1 _ (List.mem_of_getElem? h)

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0' (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true) {a : BitVec 64}
    (h : InLim env L a) : W0 m0 a :=
  inLim_w0 he hL h ((frame_facts H hS).1 _ (List.mem_cons_self ..)).1
    ((frame_facts H hS).1 (reg m0 .rdi, 296) (by simp [frameRs])).1

/-- A range of the frame's bytes is a range of region `0`. -/
theorem inLim_frame (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} {o n : Nat} (hq : (0, o, o + n) ∈ L) {a : BitVec 64}
    (h : InRange (base m0 + BitVec.ofNat 64 o) n a) (hn : 0 < n)
    (hon : o + n ≤ CpuProve.frameSize + 8) : InLim env L a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, hq, base m0, CpuProve.frameSize + 8, region0 he, show (base m0).toNat + o ≤ a.toNat by omega,
    show a.toNat < (base m0).toNat + (o + n) by omega⟩

/-- A byte off the function's stack is kept by writes to the frame. -/
theorem keep_off (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {d d' : DataMem} {L : List (Nat × Nat × Nat)}
    (hso : SameOutside d d' (InLim env L)) (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ CpuProve.frameSize)) = true)
    {a : BitVec 64} (ha : ¬scratchRet m0 S a) : d'.get? a = d.get? a := by
  refine hso a fun h ↦ ha ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := CpuProve.frameSize) (by omega) (by omega)
  exact scratchRet_frame H.rt hS (by omega)

/-! ## The entry's cut -/

theorem entry_wf (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {k : Nat} :
    (CpuProve.entry.envAt k (g0 m0) m0).WFRo := by
  have he : (CpuProve.entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts H hS
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {k : Nat} :
    AtC V E dt σ0 S k m0 CpuProve.entry
      (fun _ d ↦ d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.toRel (At2.entry2 (rest := [(5, 296)]) (labs := gotLabs ["memcpy", "free"])
    (lw := gotWords 1 ["memcpy", "free"]) (ret := 23) (ro := gotRo 1 2) (entry_wf H hS)
    (entryGot_words (rest := [(5, 296)]) (syms := ["memcpy", "free"]) (ret := 23) (k := k)
      (fun l hl i hi ↦ (H.rt.gotAt (by decide : ["free", "memcpy"].Sublist runtimeSyms)
        (areas := []) (fun _ h ↦ by cases h)).1.byte
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; exact hl.symm) hi))
    (fun _ _ _ hr i hi ↦ (regions_ent H hS (entry_regions m0) hr).2 i hi |>.2) H.df)

/-! ## The state between the calls -/

variable {σ1 : RtState} {E1 : V.Env} {dt1 : Option GPowHdr} {hd : List HeapBlock} {d d' : MachineData}

/-- The state at the entry. -/
theorem In.now (H : In V PR rt S σ0 E dt x PW program bl m0) : Now V rt S E dt σ0 m0 σ0 E dt [] m0 :=
  ⟨Leaves.start H.laws H.rt H.df H.state (fun p hp ↦ (H.off.1 p hp).1) H.reads.table
    fun p hp ↦ (H.reads.tableOff p hp).2.2, H.df⟩

/-- A byte that was data memory at the entry and that the calls may not take is still data memory. -/
theorem Now.mapped (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) {a : BitVec 64} (hm : (m0.dmem.get? a).isSome)
    (h : ¬Source σ0 m0 (Freed V E []) a) : (d.dmem.get? a).isSome :=
  N.leaves.post.1.2 a (fun hx ↦ h (hx.imp_right .inr)) hm

/-- A byte of the function's stack or objects is. -/
theorem Now.mine_mapped (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    {a : BitVec 64} (h : scratchRet m0 S a ∨ InRegions (objs m0) a) : (d.dmem.get? a).isSome :=
  N.mapped (H.mine h).1 (H.not_src h)

/-- A byte that is not data memory now is one that the calls might take. -/
theorem Now.unm_src (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) {a : BitVec 64} (h : (d.dmem.get? a).isNone) :
    Source σ0 m0 (Freed V E []) a := by
  by_contra hs
  have hm : (m0.dmem.get? a).isSome :=
    Option.isSome_iff_ne_none.mpr fun hn ↦ hs (.inr (.inl (by rw [hn]; rfl)))
  have h1 := N.mapped hm hs
  rw [Option.isNone_iff_eq_none.mp h] at h1
  cases h1

/-- What the function keeps from its entry, in memory that keeps `d`'s bytes. -/
theorem Now.saved (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (hk : Kept d.dmem d'.dmem) :
    SavedOff (Rel V E σ0) m0 { m0 with dmem := d'.dmem } :=
  ⟨fun _ _ ↦ rfl, fun p h hp ↦ hk p (N.leaves.post.1.2 p h hp)⟩

/-- What a callee may take of what is given to it, the function might. -/
theorem Now.src_trans (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) {Gv : List HeapBlock} (hg : ∀ b ∈ Gv, b ∈ hd)
    {a : BitVec 64} (h : Source σ1 d (Freed V E1 Gv) a) : Source σ0 m0 (Freed V E []) a :=
  N.leaves.source_trans (Gv1 := Gv) (fun p hp ↦ by
    by_cases hs : Source σ0 m0 (Freed V E []) p
    · exact .inr hs
    · exact .inl (N.mapped hp hs)) (fun b hb ↦ .inl (hg b hb)) h

/-- **What a callee keeps**, for `CallEff`, its footprint `Out` and what was not data memory: it releases no byte (`R`)
but those that the function might take. -/
theorem In.kept_call (H : In V PR rt S σ0 E dt x PW program bl m0) {R : BitVec 64 → Prop} {d1 d2 : DataMem}
    (hk : KeptOff R d1 d2) (hR : ∀ p, R p → Source σ0 m0 (Freed V E []) p) :
    KeptRel ((some (Rel V E σ0)).map fun R a ↦ (Out V E dt σ0 S m0 a ∨ Unm m0 a) ∧ (R a ∨ Unm m0 a)) d1 d2 := by
  intro p hn hp
  refine hk p (fun hr ↦ hn ⟨H.src_out (hR p hr), ?_⟩) hp
  rcases hR p hr with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

/-- **The state across the function's own writes.** -/
theorem Now.walk (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    (hS : CpuProve.frameSize ≤ S) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d' :=
  ⟨Leaves.write H.laws N.leaves hso hk (N.saved hk) H.df fun _ hp ↦ H.w0 hS hp,
    hdf.trans N.df⟩

/-- `TABLE`'s bytes, built or not, are outer memory or were not data memory. -/
theorem Now.table_out (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    {p : BitVec 64} (h : TableMem dt1 p) : Out V E dt σ0 S m0 p ∨ Unm m0 p := by
  rcases h with h | ⟨g, rfl, b, hb, h⟩
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · cases dt with
    | none =>
      obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact H.src_out (N.leaves.tableSrc b hb i hi)
    | some g' =>
      have e : some g = some g' := N.leaves.step rfl
      exact .inl (.inr (.inr (.inr (.inr ⟨g, e.symm, b, hb, h⟩))))

/-- A byte of the function's stack or objects is none of the runtime's now. -/
theorem Now.not_own (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    {a : BitVec 64} (h : scratchRet m0 S a ∨ InRegions (objs m0) a) : ¬σ1.own a := fun ho ↦
  H.not_src h (N.leaves.own a ho)

/-- **A callee's runtime precondition**: entered at the frame's base. -/
theorem rtpre_callee (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (hrsp : rspOf d = base m0) : RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := id H.rt
  obtain ⟨-, hinv, hla, -, -, hgs⟩ := N.leaves.post
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨⟨by rw [hrsp, hb]; omega, by rw [hrsp, hb]; omega, fun i hi ↦ ?_⟩, hinv, hla,
    fun a ha ↦ N.not_own H (.inl (scratchRet_callee H.rt hS hrsp ha)), hgs,
    fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee H.rt hS hrsp h)⟩
  have : (d.dmem.get? (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - CpuProve.frameSize - Sc + i))).isSome :=
    N.mine_mapped H (.inl (by
      unfold scratchRet
      exact ProverAsm.Runtime.inRange_add (by omega)))
  have he : base m0 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - CpuProve.frameSize - Sc + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
      toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hrsp, he]
  exact this

/-- **A frame object of a callee**: `n` bytes from the frame's offset `o ≥ 8`. -/
theorem frame_obj (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (hrsp : rspOf d = base m0) {o n : Nat} (ho : 8 ≤ o) (hn : 0 < n)
    (hon : o + n ≤ CpuProve.frameSize + 8) :
    Mapped d.dmem (base m0 + BitVec.ofNat 64 o) n ∧ NoWrap (base m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬σ1.own (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬scratchRet d Sc (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  have hs : ∀ i < n, scratchRet m0 S (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [addr_add]; exact scratchRet_frame H.rt (by omega) (by omega)
  refine ⟨fun i hi ↦ N.mine_mapped H (.inl (hs i hi)),
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨N.not_own H (.inl (hs i hi)), fun h ↦ ?_⟩⟩
  unfold scratchRet at h
  rw [hrsp, addr_add, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
    toNat_add_ofNat _ _ (by omega), hb] at h
  omega

/-- **A caller's object of a callee.** -/
theorem caller_obj (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (hrsp : rspOf d = base m0) {q : BitVec 64 × Nat} (hq : q ∈ objs m0) :
    Mapped d.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬σ1.own (q.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet d Sc (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, ho⟩ := H.objsOk q hq
  exact ⟨fun i hi ↦ N.mine_mapped H (.inr ⟨q, hq, inRange_of hnw hi⟩), hnw,
    fun i hi ↦ ⟨N.not_own H (.inr ⟨q, hq, inRange_of hnw hi⟩),
      fun h ↦ (ho i hi).2 (scratchRet_callee H.rt hS hrsp h)⟩⟩

/-- A callee's scratch stack is the function's, below the frame. -/
theorem scratch_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + CpuProve.frameSize ≤ S) (hrsp : rspOf d = base m0)
    {a : BitVec 64} (ha : scratch d Sc a) :
    scratch m0 S a ∧ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - CpuProve.frameSize) a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha ⊢
  rw [hrsp, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A `ret` leaf**: the return, with what the calls and the function left from the entry on; the leaf wrote only the
function's writable bytes. -/
theorem exit_now (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : CpuProve.frameSize ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    {lim : List (Nat × Nat × Nat)} (hA : AtC V E dt σ0 S k m0 c P g st)
    (hreg : c.regions g = frameRs m0) (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk CpuProve.frameSize c.toCut S' (.var 16) lim = true) (hL : lim.all okq = true)
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      Leaves V rt S σ0 σ1 E E1 dt dt1 (InRange (reg m0 .rdi) 296) [] hd m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (W0 m0) := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := (hm.sameOutside_within hA.wf hwl).mono fun a h ↦ inLim_w0' H hS hreg hL h
  exact ⟨h1, h2, Leaves.write H.laws N.leaves hso (hm.kept_ro hA.wf) h3 (hm.df.trans N.df) fun _ hp ↦ H.w0 hS hp, hso⟩

end

#guard_axioms frame_facts
#guard_axioms Now.walk
#guard_axioms exit_now

end

end ProverX64V3Clmul.Shim.CpuForm
