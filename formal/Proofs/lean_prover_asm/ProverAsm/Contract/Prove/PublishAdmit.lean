module

public import ProverAsm.Contract.Prove.PublishLayout
import ProverAsm.Heavy

/-!
# The regions at the entry of `layout::build`

`ExecEntry.admit118`: at directive 118 what the build reads, drops and leaves alone is live, apart, and off the shared memory, the image and the future stack. With `pool_admit`
this is the physical part of the build's entry.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf EntryTypes)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverX64V3Clmul.Shim.ProveExec (hF At69)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- The blocks that the build's fragment frees or hands on. -/
def dropBlocks (a : BuildArgs) (m : MachineData) : List HeapBlock := a.taken ++ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56)

/-- The program's IV and the public input at `pub`. -/
def seedBytes (pub : BitVec 64) (m : MachineData) : List HeapBlock := [(Statement.Commit.off (proveBuildLoc.program m) 184, 32), (pub, 48)]

/-- The stack of the build's calls and the frame, with `S` bytes below RSP. -/
def buildStack (S : Nat) (m : MachineData) : HeapBlock := (rspOf m - BitVec.ofNat 64 S, S + 2888)

/-- All regions that no dispatch of the build may use. -/
def buildRegions [Kraken.Labels] (S : Nat) (pub : BitVec 64) (bl : List HeapBlock) (a : BuildArgs) (m : MachineData) : List HeapBlock :=
  [buildStack S m] ++ buildReads proveBuildLoc m ++ dropBlocks a m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ (bl ++ gPowBlocks m.dmem) ++ seedBytes pub m

end

public section

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl bs : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ σ1 σs : RtState} {H : BitVec 64 → Prop} {mx d m1 ms : MachineData}
  {w : DataMem} {a : BuildArgs}

omit [Host] in
/-- The buffer of the program's instructions is one of the program's blocks. -/
theorem prog_block [CallShape] {d : DataMem} {p : BitVec 64} (hprog : callRepr.programAt d p program bl) (hn : ∀ b ∈ bl, NoWrap b.1 b.2)
    (hpos : 0 < ProverAsm.Runtime.wordOf d (Statement.Commit.off p 16) 8) : ProverAsm.Contract.Layout.vecBlock d p 48 ∈ bl := by
  obtain ⟨⟨q, ⟨cp, hv0, -, hv2, hle, -⟩, -⟩, -⟩ := progAt_of_programAt hprog hn
  have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2
  have w2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv2).2
  have hc : fieldOf d p 0 = ProverAsm.Runtime.wordOf d p 8 := by
    show ProverAsm.Runtime.wordOf d (p + BitVec.ofNat 64 (8 * 0)) 8 = _
    rw [Nat.mul_zero, BitVec.add_zero]
  rw [hprog.2.2]
  unfold ProverAsm.Model.End.programBlocks
  simp only [List.append_assoc]
  refine List.mem_append_left _ ?_
  unfold ProverAsm.Model.End.vecBlock
  rw [hc, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact List.mem_singleton_self _

/-- **The regions at 118.** `hV`: the state of the shared memory there has the ready state. -/
theorem ExecEntry.admit118 [CallShape] {V : ExecVocab} (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d)
    (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) (hV : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ1 m1.dmem H)
    (F : CallerFacts rt noHold (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs) (B : ArgBytes mx d m1 bl (ebl ++ kbl) bs a) :
    (∀ b ∈ dropBlocks a m1 ++ layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++ (bl ++ gPowBlocks m1.dmem), b ∈ σ1.live) ∧
      RegionsApart (bl ++ gPowBlocks m1.dmem) (dropBlocks a m1) ∧
      RegionsApart [(rspOf m1, 2888)] (buildReads proveBuildLoc m1 ++ dropBlocks a m1) ∧
      Regions σ1 m1 (S + 8) (buildReads proveBuildLoc m1 ++ dropBlocks a m1) ∧
      ProverAsm.Contract.Layout.vecBlock m1.dmem (proveBuildLoc.program m1) 48 ∈ bl ++ gPowBlocks m1.dmem ∧
      (∀ q, InRegions (buildRegions (S + 8) (reg mx .r8) bl a m1) q →
        (¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q) ∨ InRegions (gPowBlocks m1.dmem) q) ∧
      StackOffLive σ1 (buildStack (S + 8) m1).1 (S + 8 + 8) ∧ RegionsApart (imageRegions proveImage tb) [buildStack (S + 8) m1] ∧
      (∀ r ∈ seedBytes (reg mx .r8) m1, NoWrap r.1 r.2) ∧ RegionsApart (seedBytes (reg mx .r8) m1) (proveImage.writable ++ proveImage.cells tb) ∧
      ∀ q, InRegions (seedBytes (reg mx .r8) m1) q → ¬ σ1.own q ∧ ¬ scratchRet m1 (S + 8) q ∧ ¬ InRange (rspOf m1) 2888 q ∧ ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨⟨⟨hrt, -, hprog, hex, hv, hlive, -, -, -, -, -, hobj⟩, hO⟩, -⟩ := (⟨E.pre, trivial⟩ : _ ∧ True)
  rw [List.append_assoc] at hlive
  obtain ⟨-, prog1, -, -⟩ := run_at118 F hprog hex hv
  obtain ⟨hmine, hpair⟩ := argRegions_apart F hO E.caller B prog1
  have hr : rspOf m1 = rspOf d := F.rsp
  obtain ⟨insB, hinsB, -, -, hinsI⟩ := instr_block F prog1
  have g1 : RtAt rt σ1 m1.dmem := F.rt1
  -- the stack of the build is the call's
  have hstk : ∀ {q}, InRange (buildStack (S + 8) m1).1 (S + 8 + 2888) q → scratchRet mx (S + hF.P + 8) q := fun hq ↦ E.stack118 hA hr hq
  have hlow := F.own.low
  have h0 := F.rtd.1.1
  have h1 := F.rtd.1.2.1
  have e1 : (rspOf m1).toNat = (rspOf d).toNat := by rw [hr]
  have e2 := Fragment.sub_toNat (x := rspOf m1) (n := S + 8) (by omega)
  have htop : (rspOf m1).toNat + 2888 ≤ 2 ^ 64 := by have := F.own.top; unfold NoWrap at this; omega
  have hframe : ∀ {q}, InRange (rspOf m1) 2888 q → scratchRet mx (S + hF.P + 8) q := fun {q} hq ↦ hstk (callStack_frame (by omega) htop hq)
  have hsr : ∀ {q}, scratchRet m1 (S + 8) q → scratchRet mx (S + hF.P + 8) q := fun hq ↦ hstk (Nat.lt_of_lt_of_le hq (by omega))
  -- the bytes off the shared memory and the image
  have clS : ∀ {q}, scratchRet mx (S + hF.P + 8) q → ¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q := fun {q} hq ↦
    ⟨fun hH ↦ (E.shared.2 q (.inl hH)).1 hq, E.image.stk q hq⟩
  have clO : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
      ¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q := fun o ho q hq ↦ ⟨fun hH ↦ (E.shared.2 q (.inl hH)).2 o ho hq, E.objs o ho q hq⟩
  have clB : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → ¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q := fun b hb q hq ↦
    have hl := E.live118 hA hok (F.old b hb).2.1 hq
    ⟨hl.2.2 fun _ ↦ E.apart b hb, hl.2.1⟩
  have clN : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q := fun b hb q hq ↦
    have hl := E.live118 hA hok (F.news b hb).1 hq
    ⟨hl.2.2 fun h ↦ absurd h (F.news b hb).2.1, hl.2.1⟩
  have hdrop : ∀ b ∈ dropBlocks a m1, b ∈ ebl ++ kbl := fun b hb ↦ B.perm.subset hb
  have hlay : layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) = bs := by
    rw [B.layout]
    exact ((F.layout.layout m1.dmem fun _ _ ↦ rfl).2).symm
  have hsub : ∀ {k n : Nat} {q}, k + n ≤ 216 → InRange (Statement.Commit.off (reg mx .rsi) k) n q → InRange (reg mx .rsi) 216 q := fun {k n q} hk hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have hP : proveBuildLoc.program m1 = reg mx .rsi := F.program
  have clR : ∀ q, InRegions (buildReads proveBuildLoc m1) q → ¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q := fun q ⟨r, hr', hq⟩ ↦ by
    unfold buildReads at hr'
    rw [F.lanes, F.program, F.exec] at hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact clO (reg mx .rdx, 296) (by simp) q hq
    · exact clO (reg mx .rcx, 24) (by simp) q hq
    · exact clO (reg mx .rsi, 216) (by simp) q (Nat.lt_of_lt_of_le hq (show 24 ≤ 216 by decide))
    · exact clB insB (List.mem_append_left _ hinsB) q (hinsI q hq)
  have hgp : ∀ b ∈ gPowBlocks m1.dmem, b ∈ σ1.live ∧ 0 < b.2 := fun b hb ↦ gPowBlocks_live (ready_facts hV).1 hb
  have hseed : ∀ q, InRegions (seedBytes (reg mx .r8) m1) q → InRange (reg mx .rsi) 216 q ∨ InRange (reg mx .r8) 48 q := fun q ⟨r, hr', hq⟩ ↦ by
    unfold seedBytes at hr'
    rw [hP] at hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact .inl (hsub (k := 184) (n := 32) (by decide) hq)
    · exact .inr hq
  have clI : ∀ q, InRange (reg mx .rsi) 216 q ∨ InRange (reg mx .r8) 48 q → (¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q) ∧
      (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mx (S + hF.P + 8) q := fun q hq ↦ by
    have key : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], InRange o.1 o.2 q →
        (¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q) ∧ (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mx (S + hF.P + 8) q := fun o ho hin ↦ by
      refine ⟨clO o ho q hin, ?_⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact ⟨(hobj o ho).1 i hi, (hobj o ho).2.2 i hi⟩
    exact hq.elim (key (reg mx .rsi, 216) (by simp)) (key (reg mx .r8, 48) (by simp))
  refine ⟨fun b hb ↦ ?_, fun q ⟨b, hb, hq⟩ ⟨b', hb', hq'⟩ ↦ ?_, fun q ⟨r, hr', hq⟩ ⟨r', hr'', hq'⟩ ↦ ?_, ⟨fun r hr' ↦ ?_, hpair⟩,
    List.mem_append_left _ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_, fun q hq ⟨r, hr', hx⟩ ↦ ?_, fun r hr' ↦ ?_, fun q hq hx ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hlay] at hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact (F.old b (List.mem_append_right _ (hdrop b hb))).2.1
      · exact (F.news b hb).1
    · rcases List.mem_append.1 hb with hb | hb
      · exact (F.old b (List.mem_append_left _ hb)).2.1
      · exact (hgp b hb).1
  · have hb2 := hdrop b' hb'
    have ho := F.old b' (List.mem_append_right _ hb2)
    rcases List.mem_append.1 hb with hb | hb
    · have := live_eq g1.2.1 (F.old b (List.mem_append_left _ hb)).2.1 ho.2.1 hq hq'
      exact E.caller.new b hb (this ▸ hb2)
    · have := live_eq g1.2.1 (hgp b hb).1 ho.2.1 hq hq'
      exact (clB b' (List.mem_append_right _ hb2) q hq').1 (tables_held hV (.inr ⟨b, hb, hq⟩))
  · obtain rfl := List.mem_singleton.1 hr'
    exact ((hmine r' hr'').2.2 q hq').stack (hframe hq)
  · obtain ⟨h2, h3, h4⟩ := hmine r hr'
    refine ⟨⟨h3, Fragment.apart_of_disjoint h2 (by omega) h3 (by unfold NoWrap; omega) fun q hq hx ↦ (h4 q hq).stack (hsr hx)⟩,
      fun i hi ↦ (h4 _ (inRange_offset hi)).own, fun l hl i hi hx ↦ (h4 _ hx).got l hl i hi (ProverAsm.Runtime.inRange_self (by decide))⟩
  · rw [hP]
    exact prog_block prog1 (fun b hb ↦ (F.old b (List.mem_append_left _ hb)).2.2.1) F.count
  · obtain ⟨r, hr', hq⟩ := hq
    unfold buildRegions at hr'
    rw [hlay] at hr'
    simp only [List.mem_append] at hr'
    rcases hr' with ((((hr' | hr') | hr') | hr') | hr' | hr') | hr'
    · obtain rfl := List.mem_singleton.1 hr'
      exact .inl (clS (hstk hq))
    · exact .inl (clR q ⟨r, hr', hq⟩)
    · exact .inl (clB r (List.mem_append_right _ (hdrop r hr')) q hq)
    · exact .inl (clN r hr' q hq)
    · exact .inl (clB r (List.mem_append_left _ hr') q hq)
    · exact .inr ⟨r, hr', hq⟩
    · exact .inl (clI q (hseed q ⟨r, hr', hq⟩)).1
  · obtain ⟨-, b1, -, -, b2, -⟩ := g1.2.1.2.2 b hb
    refine Fragment.apart_of_disjoint b2 (by omega) b1 ?_ fun q hq hx ↦ (E.live118 hA hok hb hq).1 (hsr hx)
    show NoWrap (rspOf m1 - BitVec.ofNat 64 (S + 8)) (S + 8 + 8)
    unfold NoWrap
    omega
  · obtain rfl := List.mem_singleton.1 hr'
    exact (clS (hstk hx)).2 hq
  · unfold seedBytes at hr'
    rw [hP] at hr'
    have n1 := (hobj (reg mx .rsi, 216) (by simp)).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · unfold NoWrap at n1 ⊢
      dsimp only at n1 ⊢
      rw [Statement.Commit.off, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
      omega
    · exact (hobj (reg mx .r8, 48) (by simp)).2.1
  · obtain ⟨r, hr', hx⟩ := hx
    refine (clI q (hseed q hq)).1.2 ⟨r, ?_, hx⟩
    unfold imageRegions
    rw [List.append_assoc]
    exact List.mem_append_right _ hr'
  · have hs := hseed q hq
    obtain ⟨-, c1, c2, c3⟩ := clI q hs
    refine ⟨((E.carry118 hA hok).1 q c1 c2 c3).2, fun hx ↦ c3 (hsr hx), fun hx ↦ c3 (hframe hx), fun b hb hx ↦ ?_⟩
    rcases (E.carry118 hA hok).2.1 b hb with h | h
    · exact E.input q hs b h hx
    · exact (h q hx).elim c2 (ProverAsm.Runtime.not_none_of_some c1)

end

end

#guard_axioms ExecEntry.admit118

end ProverAsm.Contract.Prove.EntryImage
