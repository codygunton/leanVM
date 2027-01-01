module

public import ProverAsm.Contract.Prove.PublishToExecution
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
public import ProverX64V3Clmul.Shim.ExecuteWithSecond
public import ProverX64V3Clmul.Shim.CpuProveCalls
public import ProverAsm.Contract.Prove.TopoIf
import ProverX64V3Clmul.Execute.ExecOnce.TopoBase
import ProverAsm.Heavy

/-!
# The published run through the second call of `execute_once` (x86-64)

`publish_to_execution_blocks` takes the run from `cpu::prove`'s call to `prove_execution`'s entry, with `execute_once`'s contract as a premise, and names no state of `execute_once`. Here its calls are
cuts: the run comes to the first call; from *each return of this call* with its postcondition it goes on to `prove_execution`'s entry with the published run, or, after a first result `None`, to
the second call, and from each return of that call to `prove_execution`'s entry.

- `with_in`: at `cpu::prove`'s call of `execute_with`, `execute_with`'s precondition at the runtime itself (`In`), and from its postcondition what the walk of `cpu::prove` takes; `with_in_post`: the same for each result, an error too;
- `AtFirstOnce.own`: the first call has its precondition at the state `σ0` of the runtime and the shared memory `H0` of `cpu::prove`'s call, for each representation `PR` of the program;
- `to_second_once`: `cpu_prove_shared_mid` with these cuts; `to_second_once_back`: the same, and at `prove_execution`'s entry also that each return of it goes on to `cpu::prove`'s return; **`publish_through_second`**: the published run with them.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtWith with_called)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce OnceLeft once_called second_called)

public section

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc So kp kw : Nat} {x : Input} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {w c : MachineState}

/-- `cpu::prove`'s precondition at the runtime of its walk. -/
private theorem seg_pre {ρ : Nat} (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (_hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) :
    GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem ∧ CallerObjs (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 S [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] ∧
      CpuProvePreGot PR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S
        (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program bl ρ m0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := hpre
  obtain ⟨hbl, wbl, hw, hw'⟩ := hin
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  have hg := hv.2.2.2.2.1
  have hobj : CallerObjs (view σ0 H0 (outKept σ0 m0 H0)) m0 S [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] :=
    callerObjs_view h11 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).2
  have hobj' := callerObjs_seg hobj hu hO
  have hpre' : CpuProvePreGot PR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program bl ρ m0 :=
    ⟨rtPre_seg hv hu hZ, h2, h3, fun b hb ↦ mem_seg.mpr (mem_view.mpr ⟨h4 b hb, hbl b hb⟩), h5, h6,
      ⟨wbl, hw, fun b hb ↦ ⟨mem_seg.mpr (mem_view.mpr ⟨(hw' b hb).1, (hw' b hb).2.1⟩), fun i hi ↦ ((hw' b hb).2.2 i hi).1⟩⟩, h8, h9, h10, hobj', h12⟩
  exact ⟨hg, hobj', hpre'⟩

/-- The runtime's state and the shared memory at a call from the walk's runtime. -/
private theorem call_state {σ : RtState} {m : MachineData} (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h1 : RtPre (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) Sc σ m)
    (hK : CpuProve.FromEntry (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 σ m) :
    ∃ r H, RtPre rt Sc r m ∧ V.Sh.At r m.dmem H ∧ Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) r m.dmem ∧ (∀ p, HeldMem r H p ∨ outKept σ0 m0 H0 p → ¬ scratchRet m Sc p) ∧
      SegHeld Z (view σ0 H0 (outKept σ0 m0 H0)) m0 Sc (view r H (outKept σ0 m0 H0)) m ∧ RunSeg Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view r H (outKept σ0 m0 H0)) m := by
  obtain ⟨r1, -, hr1, hH1, hs1⟩ := rtPre_unseg hu hg0 h1 hK.1 hK.2
  obtain ⟨r, H, rfl, hr, hs, hx, hst⟩ := rtPre_unview hr1
  exact ⟨r, H, hr, hs, hx, hst, hH1, hs1⟩

/-- **At `cpu::prove`'s call of `execute_with`**, in the state `σ0` of the runtime and with the shared memory `H0` of `cpu::prove`'s call: `execute_with`'s precondition at the runtime itself, and
from its postcondition what the walk of `cpu::prove` takes. -/
theorem with_in_post (hw : AtWith kp m0 w) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hS : Sc + 1024 ≤ S) :
    ExecuteWith.In V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt Sc σ0 H0 x program bl w.data ∧
      (∀ {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} (st : MachineState), ExecuteWithSharedPost V C XR rt Sc σ0 H0 x program w.data st.data →
        CpuProve.ExecuteWithPostB (fun _ _ ↦ True) C XR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) Sc
          (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program w.data st.data) ∧
      ∀ {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} (st : MachineState),
        C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) → ExecuteWithSharedPost V C XR rt Sc σ0 H0 x program w.data st.data →
        CpuProve.ExecuteWithPostB ((fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) bl w.data st.data) C XR
          (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) Sc (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program w.data st.data := by
  obtain ⟨hg0, -, hpre'⟩ := seg_pre hpre hsh hin hu hl hZ hO
  -- the state at the call is the entry's: a runtime that keeps it, and names that hold the memory fixed, have the same call
  have hpin : CpuProvePreGot PR (rt.watch (· = σ0)) S σ0 x program bl (reg m0 .r9).toNat m0 := by
    obtain ⟨g1, g2⟩ := hpre
    exact ⟨rtPre_watch.2 ⟨g1, rfl⟩, g2⟩
  obtain ⟨-, -, hpin'⟩ := seg_pre (V := V.pin H0) hpin ⟨⟨hsh.1, rfl⟩, hsh.2⟩ hin hu hl hZ hO
  obtain ⟨C0, -⟩ := callees_one (Block := Unit)
    ⟨({ cells := fun _ ↦ ProverAsm.Model.Execute.Cell.unwritten, pages := 0, len := 0 } : ProverAsm.Model.Execute.Memory), 0, 0, [], (⟨⟨#[], #[], #[], #[], #[], #[]⟩, #[], 0⟩ : RunTrace)⟩ ⟨[]⟩
  have hP := AtWith.pre (Sc := Sc) C0 hw hS hpin' hρ
  obtain ⟨r, H, hrw, ⟨hs, hHe⟩, hx, hst, hH1, hs1⟩ := call_state (V := V.pin H0) hu hg0 hP.1.1 hP.2.1
  obtain ⟨hr, hre⟩ := rtPre_watch.1 hrw
  have hre : r = σ0 := hre
  have hHe : H = H0 := hHe
  subst hre hHe
  clear hP hpin' hpin hrw
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, ⟨wbl, h7, h7'⟩, h8, h9, h10, h11, h12, h13⟩, hK, hcall⟩ := AtWith.pre (Sc := Sc) C0 hw hS hpre' hρ
  have hn := call_not_src hpre.1 hS hcall hl
  generalize w.data = m at *
  have hr1 := rtPre_view hr hs hx hst
  obtain ⟨hc1, hL1⟩ := callerObjs_unseg h12
  have hobj : ∀ {o : HeapBlock}, o ∈ _ → ∀ {q}, InRange o.1 o.2 q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z (view r H (outKept r m0 H)) m0 q :=
    fun ho _ hx ↦ ⟨callerObjs_some hc1 ho hx, fun hq ↦ hL1.range ho _ hq hx⟩
  have sub : ∀ o ∈ [(reg m .rdi, 296), (reg m .r9, 24)], o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] := fun o ho ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    exact ho.imp id fun h ↦ .inr (.inr h)
  have h14 : SegCall Z (view r H (outKept r m0 H)) m0 Sc [(reg m .rdi, 296), (reg m .r9, 24)] (view r H (outKept r m0 H)) m := ⟨hs1, segCall_mine hr1 hH1 hL1 sub h13.1.got⟩
  have hrd : SegReads Z (view r H (outKept r m0 H)) m0 [(reg m .rsi, 216), (reg m .r8, 48)] := fun q ⟨o, ho, hq⟩ ↦ by
    refine (byte_cases Z (view r H (outKept r m0 H)) m0 q).imp_right fun h ↦ h.resolve_right fun h ↦ hL1.range (b := o) ?_ q h hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl <;> simp
  obtain ⟨hc, hL⟩ := callerObjs_unview hc1
  have hb : ∀ b ∈ bl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h4 b hb))
  have hw : ∀ b ∈ wbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h7' b hb).1)
  have hsh1 : SharedAt V Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m := ⟨hs, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩
  have hun := h14.unview hx
  refine ⟨⟨⟨hr, h2, h3, fun b h ↦ (hb b h).1, h5, h6, ⟨wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, h11, hc, h13⟩, hsh1,
    ⟨fun b h ↦ (hb b h).2, wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (hw b hb).2, (h7' b hb).2⟩⟩, hun, fun q hq ↦ (hrd q hq).imp_left heapByte_unview,
    fun q hq ↦ heapByte_unview (hs1.own q (.inr (.inl hq))).heap, hn⟩, ?_⟩
  -- what the call leaves, whatever its result
  have left : ∀ {σ' : RtState} {H' : BitVec 64 → Prop} {st : MachineState} {ebl kbl : List HeapBlock}, SharedStep V rt Sc r σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p) (V.frees r m.dmem H) m st.data →
      HandedOut r m (V.frees r m.dmem H) σ' H' (ebl ++ kbl) → ∃ σ2, RtPostW (segRt (sharedRt rt V.Sh (outKept r m0 H) (SrcByte r m0)) Z (view r H (outKept r m0 H)) m0) Sc (segSt Z (view r H (outKept r m0 H)) m0 (view r H (outKept r m0 H))) σ2
          (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p) m st.data ∧ st.data.df = false ∧ SlotsKept σ2 [(reg m .rdi, 296), (reg m .r9, 24)] ∧
        KeepsLive (segSt Z (view r H (outKept r m0 H)) m0 (view r H (outKept r m0 H))) σ2 ∧ Owned (segSt Z (view r H (outKept r m0 H)) m0 (view r H (outKept r m0 H))) m σ2 (ebl ++ kbl) := by
    intro σ' H' st ebl kbl hS ⟨e5, e6⟩
    have hS0 : SharedStep V rt Sc r σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p)
        (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r m.dmem H b) m st.data := by
      simpa only [List.not_mem_nil, false_or] using hS
    have nof : ∀ {G : HeapBlock → Prop} (b : HeapBlock), b ∈ ([] : List HeapBlock) → G b := fun _ hb ↦ absurd hb List.not_mem_nil
    have hpost := hS0.toPost hs (hS0.fixed hs nof hun.1 hx) nof
    have eF : ProverX64V3Clmul.KeccakGkr.InBlocks ([] : List HeapBlock) = fun _ ↦ False := funext fun p ↦ propext ⟨fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, False.elim⟩
    rw [eF] at hpost
    have hO : Owned (view r H (outKept r m0 H)) m (view σ' H' (outKept r m0 H)) (ebl ++ kbl) :=
      ⟨e5, fun b hb ↦ ⟨(e6 b hb).1, mem_view.mpr ⟨(e6 b hb).2.1, (e6 b hb).2.2.1⟩, fun i hi ↦ source_nil
        (source_view (F := []) hs (by simpa only [List.not_mem_nil, false_or] using (e6 b hb).2.2.2 i hi))⟩⟩
    refine ⟨segSt Z (view r H (outKept r m0 H)) m0 (view σ' H' (outKept r m0 H)),
      rtPostW_seg ⟨hpost, fun p hp ↦ source_nil (hS0.ownView hs hp)⟩ hH1 hs1 (fun q hx ↦ ?_) (hS0.newLive hs nof) hS.hole, hS.df,
      slotsKept_seg (hS0.slots hs hc1 nof sub) hc1 hL1 hH1 sub,
      fun b hb ↦ mem_seg.mpr (hS0.keepsView hs hr.2.2.1 (fun _ hc ↦ absurd hc List.not_mem_nil) (mem_seg.mp hb) List.not_mem_nil), owned_seg hO⟩
    rcases hx with hx | hx
    · exact hobj (o := (reg m .rdi, 296)) (by simp) hx
    · exact hobj (o := (reg m .r9, 24)) (by simp) hx
  refine ⟨fun {_ _ C XR} st ⟨σ', H', hS, ebl, kbl, e4, e5, e7⟩ ↦ ?_, fun {_ _ C XR e ks} st hC ⟨σ', H', hS, ebl, kbl, e4, e5, e7⟩ ↦ ?_⟩
  · obtain ⟨σ2, g1, g2, g3, g4, g5⟩ := left hS e5
    refine ⟨σ2, g1, g2, g3, g4, ebl, kbl, trivial, e4, g5, ?_⟩
    generalize C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = o at e7 ⊢
    obtain ⟨o | o, ks⟩ := o
    · exact e7
    · exact ⟨e7.1, e7.2.1⟩
  · obtain ⟨σ2, g1, g2, g3, g4, g5⟩ := left hS e5
    rw [hC] at e4 e7
    obtain ⟨e8, e9, e10⟩ := e7
    exact ⟨σ2, g1, g2, g3, g4, ebl, kbl, ⟨r, H, σ', H', hr, hsh1, hc, hb, hun.1, hS, e4, e5, e8, e9, e10⟩, by rw [hC]; exact e4, g5, by rw [hC]; exact ⟨e8, e9⟩⟩

/-- **`with_in_post` for a run of `execute_with` that gives an execution.** -/
theorem with_in (hw : AtWith kp m0 w) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hS : Sc + 1024 ≤ S) :
    ExecuteWith.In V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt Sc σ0 H0 x program bl w.data ∧
      ∀ {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} (st : MachineState),
        C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) → ExecuteWithSharedPost V C XR rt Sc σ0 H0 x program w.data st.data →
        CpuProve.ExecuteWithPostB ((fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) bl w.data st.data) C XR
          (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) Sc (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program w.data st.data :=
  let h := with_in_post hw hρ hpre hsh hin hu hl hZ hO hS
  ⟨h.1, h.2.2⟩

/-- **The first call of `execute_once` has its precondition at `cpu::prove`'s own state** `σ0`, `H0`, for each `PR` that `cpu::prove`'s precondition has. -/
theorem _root_.ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.own {ρ : Nat} (hc : AtFirstOnce kw w.data c) (hw : AtWith kp m0 w) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true c.data := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  exact hc.pre hSo (with_in hw hρ hpre hsh hin hu hl hZ hO hS).1

/-- **`to_second_once` with `cpu::prove`'s return**: at `prove_execution`'s entry `hpe` also gets that from *each* return of `prove_execution` there (`ExecutionSharedRet`) the run comes to `cpu::prove`'s return
(`CpuSharedRet`), with `TOPOLOGY` set, as at `execute_with`'s return. For `tp = true`, where `TOPOLOGY` is set at `cpu::prove`'s call, the calls of `execute_once` come with it set. -/
theorem to_second_once_back {tp : Bool} {ι : Type} {R : OnceRel Trace Block} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) (hrun : OnceRuns C R x program)
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program ρ σ0 H0 m0 st.data) u) →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith kp m0 w ∧ AtFirstOnce kw w.data c ∧
      ExecuteOncePre (V.topoIf tp) (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 → ∀ σ1 H1, OnceLeft (V.topoIf tp) R XR rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦ (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl c2 ∧
          (XR' i).execAt c2.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) c2)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre (V.topoIf tp) (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 → ExecuteOncePost (V.topoIf tp) R XR rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hg, hobj', hpre'⟩ := seg_pre hpre hsh hin hu hl hZ hO
  have h1 := hpre.1
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hp.label (j := 0) rfl]
  refine (with_called hp (show 1024 ≤ S by omega) hρ hpre').bind fun w hw ↦ ?_
  obtain ⟨hI, hback⟩ := with_in hw hρ hpre hsh hin hu hl hZ hO hS
  have hI' := (with_in (V := V.topoIf tp) hw hρ hpre ⟨ExecVocab.topoIf_entry hsh.1 hT, hsh.2⟩ hin hu hl hZ hO hS).1
  obtain ⟨w, pc⟩ := w
  obtain rfl : pc = Host.addrOf kw := hw.pc.trans (hpw.label (j := 0) rfl)
  have fin : ∀ st, ExecuteWith.Done (V.topoIf tp) C XR rt Sc σ0 H0 x program w st → (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) st := by
    rintro st ⟨d1, d2, d3⟩
    obtain ⟨i, ebl, kbl, e1, e2, e3⟩ := hw.rest_back (Ex := fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) hp hρ hpre' hC hX hLn (rt' := segRt (sharedRt rt V.topoed.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
      (fun hI ⟨_, _, _, _, hE⟩ ↦ inv_topoed hI hE.topo) (memcpyBy_run (tc := step1 Host.exe) hmc _ _ _ _ _ _) hS d1 d2 (hback st hC d3.base)
    clear hback hI hI'
    refine ⟨i, ebl, kbl, e1, e2, e3.bind fun q ⟨σ, m, hq, ⟨hm, hk, hc⟩, hafter⟩ ↦ ?_⟩
    subst hq
    obtain ⟨r, H, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := execution_unseg_back hu hg hm hk
    have after : ∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl (reg m0 .r9).toNat r H m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program (reg m0 .r9).toNat σ0 H0 m0 st.data) u := by
      refine fun u u1 u2 u3 ↦ (hafter u u1 u2 (hr7 C _ u3)).mono fun f ⟨a, b, s1, hr, d1, d2, bl', d3, d4⟩ ↦ ?_
      obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg_at hv hu hZ hr
      have d4 := owned_unseg hu d4 hs
      have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
      obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
      have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
        fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
      rw [ee, ee] at hc
      exact ⟨a, b, ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (h1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx',
        hr, d1, hd2, bl', d3, d4⟩⟩
    refine hpe i r H ebl kbl m hr1 hr2 hr3 hr4 hr5 ⟨hc.rsp, hc.rdi, hc.rdx, hc.rcx, hc.rsi, hc.r8, hc.r9, fun q hq ↦ ?_⟩ (fun c ⟨hcl, hcm⟩ ↦ ?_) after
    swap
    · have hc0 := mem_seg (Z := Z) (σ0 := view σ0 H0 (outKept σ0 m0 H0)) (m0 := m0).mpr (mem_view (K := outKept σ0 m0 H0).mpr ⟨hcl, hcm⟩)
      obtain ⟨k1, k2⟩ := hr6 c (hc.live c hc0)
      refine ⟨k1, k2, hc.fresh c hc0, fun q hq ↦ ?_⟩
      have hst : ¬ scratchRet m0 S q := fun h ↦ hl q h c hcl hq
      obtain ⟨j, hj, rfl⟩ := range_offset hq
      have hsome := (h1.2.2.1.2.2 c hcl).1 j hj
      refine ⟨fun h ↦ hst (CpuProve.scratchRet_callee h1 hS hc.rsp h), hc.same _ hsome ?_ hst⟩
      rintro ((h | h | h) | h | h)
      · exact h1.2.2.1.1 c hcl j hj h
      · exact free_off h1.2.2.1 hcl hcm hq h
      · exact hcm ⟨_, h.1, hq⟩
      · exact h.2.1 (.inr (.inr (.inl ⟨c, mem_view.mpr ⟨hcl, hcm⟩, hq⟩)))
      · exact isNone_absurd hsome (hu _ h)
    have key : ∀ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q → m.dmem.get? q = m0.dmem.get? q := fun o ho hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact hc.same _ ((hobj' o ho).1 i hi) ((hobj' o ho).2.2 i hi).1 ((hobj' o ho).2.2 i hi).2
    rcases hq with hq | hq
    · exact key (reg m0 .rsi, 216) (by simp) hq
    · exact key (reg m0 .r8, 48) (by simp) hq
  refine (once_called hpw (show 672 ≤ Sc by omega) hI').mono fun c hc ↦ ⟨_, hw, hc, hc.pre hSo hI', fun r1 k1 k2 σ1 H1 k3 ↦ ?_⟩
  obtain ⟨g, hA⟩ := hc.back_left hSo hI' k1 k2 k3
  rw [hc.slot]
  refine (second_called hpw hrun hSo hI' hA).mono fun c2 h ↦ h.imp (.imp_right (fin _)) (.imp_right fun h2 ↦ ?_)
  obtain ⟨_, -, g2, g3⟩ := h2.rest hpw hrun (show 672 ≤ Sc by omega) hI'
  exact ⟨h2.pc, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).mono fin⟩

/-- **`cpu_prove_shared_mid`, cut at the calls of `execute_once`.** The run from `cpu::prove`'s call comes to `execute_with`'s first call of `execute_once`, at `c`. From each return `r` of it with
its postcondition, for the runtime `σ1` and the heap `H1` that it left: directive 23 with `SharedReturn`; or, where the result is `None`, the second call
`c2` with its precondition for the same `σ1` and `H1`, and directive 23 from each return of it with its postcondition. -/
theorem to_second_once {ι : Type} {R : OnceRel Trace Block} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) (hrun : OnceRuns C R x program)
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith kp m0 w ∧ AtFirstOnce kw w.data c ∧
      ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 → ∀ σ1 H1, OnceLeft V R XR rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦ (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl c2 ∧
          (XR' i).execAt c2.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) c2)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 → ExecuteOncePost V R XR rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  to_second_once_back (tp := false) hp hpw hρ hpre hsh nofun hin hu hl hZ hO hC hrun hX hLn (fun i r H ebl kbl m h1 h2 h3 h4 h5 h6 h7 _ ↦ hpe i r H ebl kbl m h1 h2 h3 h4 h5 h6 h7) hmc hSo hS

end

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **From `cpu::prove`'s call through one or two calls of `execute_once` to `prove_execution`'s entry.** The premises are those of
`publish_to_execution_blocks`, with no contract of `execute_once`. `c`: the
first call. From each return `r` of it with its postcondition, for the runtime `σ1` and the heap `H1` that it left: `prove_execution`'s entry for the published run; or, where the result is `None`, the second call `c2` with its precondition for the same `σ1` and `H1`, and from
each return of `c2` with its postcondition `prove_execution`'s entry. `N`: the page counts that `execute_once`'s contract allows for the run. -/
theorem publish_through_second [CallShape] {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {k k' : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith k m0 w ∧ AtFirstOnce k' w.data c ∧
      ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (callRepr.only (· = program)) rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ∀ σ1 H1, OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun e ks) (pagedReprOf Block N) rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦
          (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ c2 ∧ TablesBuilt c2.data.dmem)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (callRepr.only (· = program)) rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 →
              ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun e ks) (pagedReprOf Block N) rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : CpuProvePreGot (callRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  have fin : ∀ {st : MachineState}, (∃ P ebl kbl, CpuProve.AtReturn k S m0
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (publishVocab tb off σ0 m0 m0.dmem) (pagedReprOf Block N) rt Sc (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
      (pageReprOf Block N P).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (fun st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) →
        ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
          AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) st) →
      Eventually (step1 Host.exe) (fun st ↦ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)) st := fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ by
    obtain ⟨-, hP, hnew⟩ := h.published_of (N := N) hS g1 g2
    exact g3.mono fun _ hx ↦ let ⟨C, hx⟩ := hx hnew; ⟨C, P, hP, hx⟩
  refine (to_second_once (Z := callMine S m0) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
      AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)
    hp hpw h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (hC0 program _ _) (hrun x program)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ .done _ fun hnew ↦ ?_) hmc hSo hS).mono fun c ⟨w, a1, a2, a3, rest⟩ ↦
      ⟨w, a1, a2, a3, fun r1 k1 k2 σ1 H1 k3 ↦ (rest r1 k1 k2 σ1 H1 k3).bind fun st hst ↦ ?_⟩
  · obtain ⟨C, hC, -⟩ := callees_one (withPages e P) ks
    obtain ⟨⟨f1, f2, f3, ⟨-, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨C, hC, ⟨rfl, σ1, H1, withPages e P, ks, ebl, kbl, hC _ _ _, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7⟩, g2.1.1.2.built hb⟩
    · rcases hq with hq | ⟨o, ho, hq⟩
      · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact .inr ⟨(reg m0 .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
        · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
        · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr ⟨(reg m0 .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
      · exact .inr ⟨(reg m0 .r8, 48), by simp, by rwa [g6.r8] at hq⟩
  · rcases hst with ⟨hr, hst⟩ | ⟨hr, g1, g2, g3⟩
    · exact (fin hst).mono fun _ h ↦ .inl ⟨hr, h⟩
    · exact .done _ (.inr ⟨hr, g1, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).bind fun _ h ↦ fin h⟩)

end

/-- A return with `TOPOLOGY` set is a return. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CpuSharedRet.topoed_le [Host] {Trace Block : Type} {V : ExecVocab} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {rt : Runtime} {S ρ : Nat} {Z H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {σ : RtState} {m m' : MachineData} (h : CpuSharedRet V.topoed C rt S Z x program ρ σ H m m') (b : Bool) : CpuSharedRet (V.topoIf b) C rt S Z x program ρ σ H m m' := by
  cases b with
  | true => exact h
  | false => exact h.weaken fun h ↦ ExecVocab.topoIf_base (b := true) h

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.own
#guard_axioms ProverAsm.Contract.Prove.EntryImage.to_second_once
#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_through_second
