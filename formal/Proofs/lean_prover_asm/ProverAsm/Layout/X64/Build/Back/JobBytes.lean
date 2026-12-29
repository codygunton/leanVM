module

public import ProverAsm.Layout.X64.Build.Back.EndFacts
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.D3.Site
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.Cfg.CallFast
public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Runtime.LibcWitness.Site

/-!
# The arguments' bytes that a job of the back part may use (x86-64)

`src_byte`: a byte of what the build reads and does not write (`srcL`) is as at the start, and a job may use it.
`JobByte.arg`: so is a byte of the
execution, of the program or of the trace's blocks. `JobByte.block`: a byte of a block of the build.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs}
  {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {q : BitVec 64}

/-- **A byte that the build reads and does not write**: it is as at the start, a job may use it, it is off the frame
and
`IN_TASK`; it was no byte of the runtime's. -/
structure SrcByte (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat)
    (σ : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  same : d.dmem.get? q = m0.dmem.get? q
  job : JobByte S σ0 T pool wp cell sc m0 l σ d q
  frame : ¬ InRange (rspOf m0) 2888 q
  task : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q
  own : ¬ (σ0.own q ∨ Unm m0 q)
  stack : ¬ scratchRet m0 S q

/-- What the build reads and does not write: the arguments, the blocks that it gives back at its end, the trace, the
constant tables. -/
@[expose] def srcL (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m0 ++ a.taken ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++ buildTabs

omit [Host] in
/-- A constant table is one of `buildRod`'s. -/
theorem tab_rod [Kraken.Labels] {r : BitVec 64 × Nat} (hr : r ∈ buildTabs) : r ∈ buildRod := by
  simp only [buildRod, buildTabs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  exact hr.imp_right .inr

/-- **A byte of what the build reads**, that it has not given back. -/
theorem src_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {r : BitVec 64 × Nat} (hr : r ∈ srcL a m0)
    (hq : InRange r.1 r.2 q) (hm : (m0.dmem.get? q).isSome) (hfr : ¬ InRegions fr q) : SrcByte S σ0 T pool wp cell tb sc
    m0 l σ d q := by
  have hr' : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
    (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) := by
    simp only [srcL, List.mem_append] at hr ⊢
    rcases hr with ((hr | hr) | hr) | hr
    · exact .inl (.inl (.inl (.inl hr)))
    · exact .inl (.inl (.inr hr))
    · exact .inl (.inr hr)
    · exact .inr (.inr (tab_rod hr))
  obtain ⟨o1, o2, o3, o4, o5⟩ := given_byte h hr' hq
  have he := h.entry hr'
  have hitm : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)]
      :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hitn : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := (h.entry (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hitm)))).1.1
  have hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun hin ↦ by
    have hpw := List.pairwise_append.1 h.front_pw
    have hp2 := List.pairwise_append.1 hpw.1
    simp only [srcL, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact Fragment.not_apart he.1.1 hitn hq hin ((List.pairwise_append.1 hp2.1).2.2 r hr _ (List.mem_singleton_self
        _))
    · exact Fragment.not_apart hitn he.1.1 hin hq (hp2.2.2 _ hitm r hr)
    · exact Fragment.not_apart hitn he.1.1 hin hq (hpw.2.2 _ (List.mem_append_left _ hitm) r hr)
    · exact Fragment.not_apart he.1.1 hitn hq hin (h.regions.2.2 r
        (List.mem_append_right _ (tab_rod hr)) _ (List.mem_append_left _ (List.mem_append_left _ hitm)))
  have hl : ¬ LooseF σ0 T sc fr m0 q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | h1)
    · exact o1 h1
    · exact unm_none h1 hm
    · exact o4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact hfr h1
  refine ⟨byte_same h hS8 P hm o1 o2 (fun hx ↦ o3 (late_bytes hx)) o4 o5 hit hfr,
      ⟨P.kept q hl hm, o3, P.offRt hl (gotApart_byte he.2.2 hq) o4,
    fun hx ↦ o2 ?_⟩, o5,
    hit, fun hx ↦ hx.elim o1 fun hx ↦ unm_none hx hm, o2⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
  omega

/-- A byte of the execution or of the trace is in no block that the build gives back. -/
theorem arg_nfr (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (f1 : ∀ b ∈ fr, b ∈ a.taken)
    {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56))
    (hq : InRange r.1 r.2 q) : ¬ InRegions fr q :=
  fun ⟨b, hb, hin⟩ ↦ by
    have hpw := List.pairwise_append.1 h.front_pw
    have hbm : b ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken :=
        List.mem_append_right _ (f1 b hb)
    have hnb := (h.entry (List.mem_append_left _ (List.mem_append_left _ hbm))).1.1
    have hr' : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
      (off (proveBuildLoc.exec m0) 56) :=
      (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
          fun hr ↦
        List.mem_append_right _ hr
    have hnr := (h.entry (List.mem_append_left _ hr')).1.1
    rcases List.mem_append.1 hr with hr | hr
    · exact Fragment.not_apart hnr hnb hq hin ((List.pairwise_append.1 hpw.1).2.2 r (List.mem_append_left _ hr) b
        (f1 b hb))
    · exact Fragment.not_apart hnb hnr hin hq (hpw.2.2 b hbm r hr)

/-- **A byte of an argument** is one that a job may use, off the frame; it was no byte of the runtime's. -/
theorem JobByte.arg (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56))
    (hq : InRange r.1 r.2 q)
    (hm : (m0.dmem.get? q).isSome) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ ¬ InRange (rspOf m0) 2888 q ∧ ¬ (σ0.own q ∨ Unm m0 q) := by
  have K := src_byte h hS8 P (r := r) ((List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hr)))
    fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)) hq hm (arg_nfr h f1 hr hq)
  exact ⟨K.job, K.frame, K.own⟩

/-- **A byte of a block of the build** is one that a job may use, off the frame. -/
theorem JobByte.block (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {x : BitVec 64 × Nat}
    (hl : x ∈ σ.live) (hn : ∀ i < T, x ≠ lineBlock (l i)) (hq : InRange x.1 x.2 q) (ho : σ0.own q ∨ Unm m0 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ ¬ InRange (rspOf m0) 2888 q := by
  have hlo := looseF_own (sc := sc) (T := T) (fr := fr) ho
  refine ⟨JobByte.fresh h P hl hn hq hlo, fun hx ↦ ?_⟩
  refine (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) ho)).1
      (h.frame.inFrag_iff.2 ?_)
  have := (frame_iff h).1 hx
  omega

end

end

end ProverAsm.Layout.X64.Build.Back
