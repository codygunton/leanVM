module

public import ProverX64V3Clmul.Shim.ProveExec.Layout
public import ProverAsm.Contract.Prove.ExecutionFreed

/-!
# The head of `cpu::prove_execution`, from the function's own precondition

`headPre_of` gives `HeadPre` from `ProveExecutionFreedPre`. What the precondition does not say is a hypothesis,
`HeadRepr XR`: what the representation `XR` of a run says of its bytes. `ExecRepr` keeps `execAt` abstract, so the words
that the code reads are a premise on the instance.

`prove_head`: with it, `cpu::prove_execution` reaches directive 69 on a run without unconstrained reads, and otherwise
returns with the function's whole postcondition, `ProveExecutionFreedPost`. The blocks freed are the lanes' buffer, the
memory's pages, their `Vec`'s buffer and the trace's blocks; the result owns the last block, the reads' buffer.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open ProverAsm.Layout.X64.Frag (FrontPlaced)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Model.Orch LeanVM LeanVM.Prover ProverAsm.Contract.Prove ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (RowsOk code1)

@[expose] public section

variable {Trace Block : Type}

/-- **What a representation says of the bytes that the head reads**: a run and lanes in memory hold a `RunMem`'s words,
its trace's rows are as the drop reads them, the number of unconstrained reads is the run's, and the blocks that they
own are the run's and the lanes', each once. -/
def HeadRepr (XR : ExecRepr Trace Block) : Prop :=
  ∀ d ea v e ks ebl kbl, XR.execAt d ea e ebl → XR.vecAt d v ks kbl → (ebl ++ kbl).Nodup →
    ∃ (a : RunMem) (B : BitVec 64 → Nat), a.At d ea v ∧ RowsOk B d (off ea 56) ∧
      a.urLen = e.unconstrainedReads.length ∧ (∀ b, b ∈ a.given B d ea ↔ b ∈ ebl ++ kbl) ∧ (a.given B d ea).Nodup

end

public section
variable {Trace Block : Type} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {σ : RtState}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
  {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {ρ : Nat} {m : MachineData}

/-- **`HeadPre` from the function's precondition.** -/
theorem headPre_of [Host] (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m) :
    ∃ (a : RunMem) (B : BitVec 64 → Nat), HeadPre rt S σ a B m ∧ a.urLen = e.unconstrainedReads.length ∧
      ∀ b, b ∈ a.given B m.dmem (reg m .rdx) ↔ b ∈ ebl ++ kbl := by
  obtain ⟨⟨hrt, hdf, -, hex, hv, hlive, hoff, -, -, -, -, hobj⟩, hO⟩ := h
  obtain ⟨a, B, hat, hrows, hlen, hin, hnd⟩ := hX _ _ _ _ _ _ _ hex hv hO.nodup
  have hmem : ∀ b ∈ a.given B m.dmem (reg m .rdx), b ∈ bl ++ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc]; exact List.mem_append_right _ ((hin b).mp hb)
  refine ⟨a, B, ⟨?_, hat, hrows⟩, hlen, hin⟩
  exact
    { ok := ⟨by decide, by decide⟩
      pre := hrt
      df := hdf
      obj := fun o ho ↦ by
        have hq : o ∈ [((reg m .rdi, 296) : Blk), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24),
            (reg m .r8, 48)] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
          rcases ho with rfl | rfl | rfl <;> simp
        obtain ⟨h1, h2, h3⟩ := hobj o hq
        exact ⟨h1, h2, h3, hO.got o ho⟩
      objsApart := hO.pair
      live := fun b hb ↦ hlive b (hmem b hb)
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨hoff b (hmem b hb) i hi, hO.blocks b ((hin b).mp hb) i hi⟩ }

/-- **The function's postcondition at an error exit**: from what every error exit leaves (`ErrPost`), the result's words
and the blocks `rbl` of the result. -/
theorem ErrPost.freed {C : Callees (EntryTypes Trace Block)} {a : RunMem} {B : BitVec 64 → Nat} {σ' : RtState}
    {m' : MachineData} [Host]
        (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hH : HeadPre rt S σ a B m) (hin : ∀ b, b ∈ a.given B m.dmem (reg m .rdx) ↔ b ∈ ebl ++ kbl)
    (hE : ErrPost rt (S + hF.P + 8) σ σ' (a.all B m.dmem (reg m .rdx)) m m') {rbl : List HeapBlock}
    (hres : ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem (reg m .rdi)) m'.dmem
      (proveExecBytes C x.prog x.input program e ks ρ) rbl) (hnd : rbl.Nodup)
    (hbl : ∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧ b ∈ ebl ++ kbl ∧ b ∉ a.all B m.dmem (reg m .rdx))
    (hall : e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ a.all B m.dmem (reg m .rdx) ∨ b ∈ rbl) :
    ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ m m' := by
  have hF : ∀ b ∈ a.all B m.dmem (reg m .rdx), b ∈ ebl ++ kbl := fun b hb ↦
    (hin b).mp ((all_sub a B m.dmem _).subset hb)
  have hobj := h.1.2.2.2.2.2.2.2.2.2.2.2
  have hG : ∀ p, InRange (reg m .rdi) 32 p ∨ InBlocks (a.all B m.dmem (reg m .rdx)) p →
      InRange (reg m .rdi) 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨
        ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p := fun p hp ↦ by
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact .inl (Nat.lt_of_lt_of_le (m := 32) hp (by decide))
    · exact .inr (.inr (.inr ⟨b, hF b hb, hp⟩))
  refine ⟨σ', _, ⟨hE.post.1, hE.post.2.1, hE.post.2.2.1,
    hE.post.2.2.2.1.mono fun p hp ↦ hp.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left (hG p),
    fun p hp ↦ (hE.post.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right (hG p), hE.post.2.2.2.2.2⟩, hF, fun p hp ↦ ?_,
    hE.df, fun q hq i hi ho ↦ ?_, fun b hb _ hf ↦ hE.keeps b hb hf, rbl, hres, hnd,
    fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1, .inl (hbl b hb).2.2⟩, hall⟩
  · exact (hE.own p hp).imp_right fun h ↦ h.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h⟩
  · have hq5 : q ∈ [((reg m .rdi, 296) : Blk), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24),
        (reg m .r8, 48)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> simp
    have hq3 : q ∈ [((reg m .rdx, 296) : Blk), (reg m .rcx, 24), (reg m .rdi, 296)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> simp
    obtain ⟨g1, g2, g3⟩ := hobj q hq5
    rcases hE.own _ ho with ho | ho | ⟨b, hb, ho⟩
    · exact (g3 i hi).1 ho
    · have := g1 i hi
      rw [Option.isNone_iff_eq_none.mp ho] at this
      cases this
    · rw [inRange_iff (h.1.1.2.2.1.2.2 b (hH.run.live b ((hin b).mpr (hF b hb)))).2.1] at ho
      obtain ⟨j, hj, hj'⟩ := Sym.Cfg.addr_of_range ho.1 ho.2
      exact h.2.blocks b (hF b hb) j hj q hq3 (hj' ▸ NativeRustcX64.inRange_lt hi)

/-- **The head of `cpu::prove_execution` on its own precondition**: directive 69 for a run without unconstrained reads,
or the return with the function's postcondition, the hole left alone. -/
theorem prove_head [Host] {k k2 Sf : Nat} (hp : FrontPlaced k) (hp2 : Placed code1.code k2)
    (hS : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (C : Callees (EntryTypes Trace Block)) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m) :
    Eventually (step1 Host.exe) (fun st ↦
      (e.unconstrainedReads = [] ∧ st.pc = Host.addrOf (k + 69) ∧ At69 m st.data) ∨
      (e.unconstrainedReads ≠ [] ∧ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ HoleKept m st.data ∧
        ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ m st.data)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨a, B, hH, hlen, hin⟩ := headPre_of hX h
  refine (head_spec hp hp2 hS hfree hH).mono fun st hst ↦ ?_
  rcases hst with ⟨hu, hpc, hA⟩ | ⟨hu, hpc, hrsp, σ', hE, h0, h1, h2, h3, hur⟩
  · exact .inl ⟨List.length_eq_zero_iff.mp (hlen.symm.trans hu), hpc, hA⟩
  have hne : e.unconstrainedReads ≠ [] := fun h0 ↦ hu (by rw [hlen, h0]; rfl)
  have hb : proveExecBytes C x.prog x.input program e ks ρ = .error (.unconstrainedReads e.unconstrainedReads) := by
    simp [proveExecBytes, proveExecution, hne]
  have hug : ∀ b ∈ a.ur, b ∈ a.given B m.dmem (reg m .rdx) := fun b hb ↦
    List.mem_append_left _ (List.mem_append_right _ hb)
  have hun : a.ur.Nodup :=
    hH.run.nodup.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hup : ∀ b ∈ a.ur, 0 < b.2 := fun b hb ↦ by
    unfold RunMem.ur at hb
    split at hb
    · cases hb
    · obtain rfl := List.mem_singleton.mp hb
      dsimp only
      omega
  refine .inr ⟨hne, hpc, hrsp, hE.hole, hE.freed h hH hin (rbl := a.ur) ?_ hun
    (fun b hb ↦ ⟨hup b hb, (hur b hb).1, (hin b).mp (hug b hb), (hur b hb).2⟩) fun _ b hb ↦ ?_⟩
  · rw [hb]
    refine ⟨h0, ?_⟩
    rw [h1, h2]
    unfold RunMem.ur vecBlock
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rcases List.mem_append.mp ((hin b).mpr hb) with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ hg))
      · exact .inr hg
    · exact .inl (List.mem_append_right _ hg)

end

#guard_axioms ErrPost.freed
#guard_axioms prove_head

end ProverX64V3Clmul.Shim.ProveExec
