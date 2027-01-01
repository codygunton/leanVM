module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitSteps

/-!
# A full leaf's split: a step between two split cuts

`copy_step`: a walk from a split cut to a `memcpy` or `memmove` call within the leaf and the new
node (`MemcpySpec`, `MemmoveSpec`), to the split cut after it. `plain_step`: a walk to a split cut.
Each keeps the split's context (`SCtx`); the step's own facts (`Q` to `Q'`) from what the walk
wrote (`SameOutside` within its ranges, its known words) and what the call copied.

- `sctx_node`: the leaf's and the new node's blocks: mapped, not wrapping, the function's, off
  the call's stack.
- `CopyFacts`, `memcpy_pc`, `memmove_pc`: the call's precondition.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The nodes' blocks -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The leaf's and the new node's blocks**: mapped, not wrapping, each byte the runtime's at the
entry or not data memory then, off the call's stack. -/
theorem sctx_node (hr : r.Ok rt S) {cj w : Nat} {ns : List FNode} {n : FNode}
    {g : Nat → BitVec 64} {d : MachineData} (h : SCtx rt r cj w ns n g d) {x : HeapBlock}
    (hx : x ∈ sW g) :
    x.2 = 368 ∧ Mapped d.dmem x.1 368 ∧ NoWrap x.1 368 ∧ x.1.toNat + 368 < 2 ^ 64 ∧
      (∀ t < 368, r.σ0.own (x.1 + BitVec.ofNat 64 t) ∨ Unm r.m0 (x.1 + BitVec.ofNat 64 t)) ∧
      ∀ t < 368, ¬scratchRet r.m0 S (x.1 + BitVec.ofNat 64 t) := by
  have hx2 : x.2 = 368 := by
    simp only [sW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hW := sctx_W h x hx
  have hrt := h.1.1.2.2.2.2.2.2.2.2.2.2.2
  have hxn : x ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ [(g 81, 368)]) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ hW)
  obtain ⟨σ, hl, hmap, hnw, hlt, -, hown⟩ := nb_block hrt hxn
  have hrt0 := hrt
  obtain ⟨-, σ', -, -, -, -, ⟨-, how⟩, hnf, -⟩ := hrt0
  rw [hx2] at hmap hnw hlt hown
  exact ⟨hx2, hmap, hnw, hlt, hown, fun t ht => by
    have := live_off_stack hr.2 hnf (how x hxn).2.1 (i := t) (by rw [hx2]; exact ht)
    exact this⟩

/-- The leaf's and the new node's blocks are apart. -/
theorem sctx_apart {cj w : Nat} {ns : List FNode} {n : FNode}
    {g : Nat → BitVec 64} {d : MachineData} (h : SCtx rt r cj w ns n g d) :
    Apart (g 80) 368 (g 81) 368 := by
  have hne := sctx_ne h
  have hrt := h.1.1.2.2.2.2.2.2.2.2.2.2.2
  have hW := sctx_W h
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨-, how⟩, -, -⟩ := hrt
  have m1 := List.mem_cons_of_mem (g 31, 128 * r.prog.length) (List.mem_append_right
    (bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) (hW (g 80, 368) List.mem_cons_self))
  have m2 := List.mem_cons_of_mem (g 31, 128 * r.prog.length) (List.mem_append_right
    (bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) (hW (g 81, 368) (by simp)))
  exact ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (how _ m1).2.1 (how _ m2).2.1
    fun he => hne (congrArg Prod.fst he)

end

/-- The node base of region `rr` (`11` the leaf, else the new node). -/
def nbase (rr : Nat) (g : Nat → BitVec 64) : BitVec 64 := if rr = 11 then g 80 else g 81

theorem nbase_mem {rr : Nat} (h : rr = 11 ∨ rr = 12) (g : Nat → BitVec 64) :
    (nbase rr g, 368) ∈ sW g := by
  rcases h with rfl | rfl
  · exact List.mem_cons_self
  · simp [nbase]

theorem SCut.base_nb [Host] {A : Cut2} (hA : SCut A) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} {rr : Nat} (h : rr = 11 ∨ rr = 12) :
    (A.envAt k g d).regions[rr]? = some (nbase rr g, 368) := by
  rcases h with rfl | rfl
  · exact hA.r11
  · exact hA.r12

/-- A byte in a range of a node's block, a byte of the block. -/
theorem inRange_sub {b a : BitVec 64} {o N : Nat} (hlt : b.toNat + 368 < 2 ^ 64) (hoN : o + N ≤ 368)
    (h : InRange (b + BitVec.ofNat 64 o) N a) : ∃ t, o ≤ t ∧ t < o + N ∧ a = b + BitVec.ofNat 64 t := by
  have hnw : NoWrap (b + BitVec.ofNat 64 o) N := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hnw h
  exact ⟨o + t, by omega, by omega, Repr.addr_add _ _ _⟩

/-- A byte of a node's block `[lo, hi)` is in the range. -/
theorem inLim_node [Kraken.Labels] {env : Env} {rr lo hi : Nat} {b a : BitVec 64}
    (hb : env.regions[rr]? = some (b, 368)) (hlt : b.toNat + 368 < 2 ^ 64)
    (h : InLim env [(rr, lo, hi)] a) (hhi : hi ≤ 368) :
    ∃ t, lo ≤ t ∧ t < hi ∧ a = b + BitVec.ofNat 64 t := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  simp only at h1 h2
  obtain ⟨t, ht, rfl⟩ := addr_of_range (b := b) (a := a) (n := 368) (by omega) (by omega)
  have : (b + BitVec.ofNat 64 t).toNat = b.toNat + t := toNat_add_ofNat _ _ (by omega)
  exact ⟨t, by omega, by omega, rfl⟩

/-- **The ranges a split walk writes**: the frame (on the call's stack) or a node's bytes. -/
def LimOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A byte a split walk writes**: on the call's stack, or a node's byte within the ranges. -/
theorem lim_cases (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2} (hsA : SCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) {lim : List (Nat × Nat × Nat)} (hl : LimOk lim = true)
    {a : BitVec 64} (h : InLim (A.envAt r.k g st.data) lim a) :
    scratchRet r.m0 S a ∨ ∃ q ∈ lim, (q.1 = 11 ∨ q.1 = 12) ∧ q.2.2 ≤ 368 ∧
      InLim (A.envAt r.k g st.data) [q] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h0, hle⟩ | ⟨h1112, hle⟩
  · left
    refine Coll.lim0_scratch hr.2 hS hA hsA.r0 (d := st.data) ⟨(0, 0, fsz), List.mem_singleton_self _,
      b, sz, by rw [← h0]; exact hb, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega⟩
  · exact .inr ⟨q, hq, h1112, hle, q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩

end

/-! ## The call's precondition -/

/-- **A copy's facts at its call**: the stack, the calling rule and the library's data, the arguments, the two byte strings mapped and not
wrapping, the destination apart from the return address and, when `sep`, from the source. -/
def CopyFacts (rt : Runtime) (Sr : Nat) (d : MachineData) (dst src : BitVec 64) (N : Nat) (sep : Bool) : Prop :=
  StackOk d Sr ∧ StackOk d 0 ∧ DataRule rt (CopyMem Sr d) d ∧ reg d .rdi = dst ∧ reg d .rsi = src ∧
    (reg d .rdx).toNat = N ∧ Mapped d.dmem dst N ∧ Mapped d.dmem src N ∧ NoWrap dst N ∧
    NoWrap src N ∧ Apart dst N (rspOf d) 8 ∧ (sep = true → Apart dst N src N)

theorem memmove_pc {rt : Runtime} {Sr : Nat} {d : MachineData} {dst src : BitVec 64} {N : Nat} {sep : Bool}
    (h : CopyFacts rt Sr d dst src N sep) : MemmovePre Sr d ∧ DataRule rt (CopyMem Sr d) d := by
  obtain ⟨h1, -, hdf, hdi, hsi, hdx, hmd, hms, hnd, hns, hap, -⟩ := h
  refine ⟨?_, hdf⟩
  show StackOk d Sr ∧ Mapped d.dmem (reg d .rdi) (reg d .rdx).toNat ∧
    Mapped d.dmem (reg d .rsi) (reg d .rdx).toNat ∧ NoWrap (reg d .rdi) (reg d .rdx).toNat ∧
    NoWrap (reg d .rsi) (reg d .rdx).toNat ∧ Apart (reg d .rdi) (reg d .rdx).toNat (rspOf d) 8
  rw [hdi, hsi, hdx]
  exact ⟨h1, hmd, hms, hnd, hns, hap⟩

theorem memcpy_pc {rt : Runtime} {Sr : Nat} {d : MachineData} {dst src : BitVec 64} {N : Nat}
    (h : CopyFacts rt Sr d dst src N true) : MemcpyPre d ∧ StackOk d Sr ∧ DataRule rt (CopyMem Sr d) d := by
  obtain ⟨h1, h0, hdf, hdi, hsi, hdx, hmd, hms, hnd, hns, hap, hsep⟩ := h
  refine ⟨?_, h1, hdf⟩
  show StackOk d 0 ∧ Mapped d.dmem (reg d .rdi) (reg d .rdx).toNat ∧
    Mapped d.dmem (reg d .rsi) (reg d .rdx).toNat ∧ NoWrap (reg d .rdi) (reg d .rdx).toNat ∧
    NoWrap (reg d .rsi) (reg d .rdx).toNat ∧
    Apart (reg d .rdi) (reg d .rdx).toNat (reg d .rsi) (reg d .rdx).toNat ∧
    Apart (reg d .rdi) (reg d .rdx).toNat (rspOf d) 8
  rw [hdi, hsi, hdx]
  exact ⟨h0, hmd, hms, hnd, hns, hsep rfl, hap⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- A callee's stack, its RSP `fsz` below the entry's, `Sc + fsz ≤ S`. -/
theorem callee_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) : StackOk d Sc := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  have hs : scratchRet d Sc (rspOf d - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
    have h2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf d).toNat - Sc :=
      toNat_sub_ofNat (by omega)
    unfold scratchRet
    rw [inRange_iff (by rw [h2]; omega), h2, toNat_add_ofNat _ _ (by rw [h2]; omega), h2]
    omega
  exact hk.getRt (stack_ok hpre (scratch_call hpre hS hrsp hs)).2 (stack_ok hpre (scratch_call hpre hS hrsp hs)).1

/-- The callee's return address's bytes are on the function's stack. -/
theorem ret_scratch (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64}
    (h : InRange (rspOf d) 8 a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  rw [inRange_iff (show (rspOf d).toNat + 8 ≤ 2 ^ 64 by omega), h1] at h
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

end

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- The ghosts at a step keep the context's. -/
theorem gC_ctx [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : ∀ j ∈ ctxG, σ.lookup j = none)
    {env : Env} {d : MachineData} : ∀ j ∈ ctxG, gC σ [] [] env d j = env.vars j := by
  intro j hj
  simp only [gC, List.find?_nil, sv, hσ j hj, Option.getD_none]
  rfl

/-- The ghosts after a call with no results and no new ghosts: the cut's. -/
theorem gC_nil {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d d2 : MachineData} :
    gC [] [] [] (A.envAt k g d) d2 = g :=
  funext fun _ => rfl

/-- **A copy between split cuts**: the walk from `A` calls `memcpy` or `memmove` (`hspec`) on `N`
bytes from region `rS` at `oS` to region `rD` at `oD`, which returns to `B`. -/
theorem copy_step (hr : r.Ok rt S) (hS : fsz ≤ S) {Sr : Nat} (hSr : Sr + fsz ≤ S) {cj w : Nat}
    {A B : Cut2} (hsA : SCut A) (hsB : SCut B) (haB : B.aliases = []) (hbdB : B.bounds = [])
    {σ : List (Nat × Sym)} (hσ : ∀ j ∈ ctxG, σ.lookup j = none)
    {S0 : SState} {l : Label} (hw : run code jt ecuts A.i A.S = some [⟨[], S0, .call l B.i⟩])
    (hret : A.ret = B.i) {lim : List (Nat × Nat × Nat)} {rD oD rS oS N : Nat}
    (hok : callOk2 σ [] [] A B 13 S0 lim [(rD, oD, oD + N)] [] = true)
    (hww : writesWithin S0 lim = true) (hlim : LimOk lim = true)
    (cov : (A.dirty ++ lim ++ [(rD, oD, oD + N)]).all (fun q => covered σ [] A B q ||
      ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0)) (rdi0 : S0.reg .rdi = some (.ptr rD oD))
    (rsi0 : S0.reg .rsi = some (.ptr rS oS)) (rdx0 : S0.reg .rdx = some (.lit N))
    (hrD : rD = 11 ∨ rD = 12) (hrS : rS = 11 ∨ rS = 12) (hoD : oD + N ≤ 368) (hoS : oS + N ≤ 368)
    (hN : 0 < N) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc)
    (hQc : ∀ m m', Qc m m' → UpToScratch Sr MemmovePost m m' ∧ m'.df = false)
    {g : Nat → BitVec 64} {st : MachineState}
    (hPc : ∀ d, CopyFacts rt Sr d (nbase rD g + BitVec.ofNat 64 oD) (nbase rS g + BitVec.ofNat 64 oS) N
      (rD != rS) → Pc d)
    {Q Q' : FNode → (Nat → BitVec 64) → DataMem → Prop}
    (hQ : ∀ ns n (st1 : MachineState) (d2 : MachineData), SCtx rt r cj w ns n g st.data →
      Q n g st.data.dmem → Match (A.envAt r.k g st.data) S0 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data) lim) →
      SameOutside st1.data.dmem d2.dmem (fun a => InRange (nbase rD g + BitVec.ofNat 64 oD) N a ∨
        scratchRet r.m0 S a) →
      BytesAt d2.dmem (nbase rD g + BitVec.ofNat 64 oD)
        (NativeRustcX64.bytesOf st1.data.dmem (nbase rS g + BitVec.ofNat 64 oS) N) →
      Q' n (gC σ [] [] (A.envAt r.k g st.data) d2) d2.dmem)
    (hA : r.At S A (SP rt r cj w Q) g st) :
    Eventually (step1 Host.exe) (r.In S B (SP rt r cj w Q')) st := by
  obtain ⟨ns, n, hctx, hq⟩ := hA.p
  have hpre := hr.2
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine At2.walk hr.1 hA hw ⟨by rw [← hret]; rfl, trivial⟩ ⟨fun st1 hlf => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hlf
  have hwf := hA.wf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data) lim) :=
    hm.sameOutside_within hwf hww
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hrsp : rspOf st1.data = rspOf r.m0 - BitVec.ofNat 64 fsz := Err.rsp_call hA hsA.r0 hm rsp0
  -- the nodes' blocks at the cut
  have hD := sctx_node hr hctx (nbase_mem hrD g)
  have hSn := sctx_node hr hctx (nbase_mem hrS g)
  dsimp only at hD hSn
  have hbD : (A.envAt r.k g st.data).regions[rD]? = some (nbase rD g, 368) := hsA.base_nb hrD
  have hbS : (A.envAt r.k g st.data).regions[rS]? = some (nbase rS g, 368) := hsA.base_nb hrS
  -- a byte the walk writes: the stack, or a node's
  have hlimC : ∀ a, InLim (A.envAt r.k g st.data) lim a →
      scratchRet r.m0 S a ∨ InRange (g 80) 368 a ∨ InRange (g 81) 368 a := by
    intro a ha
    rcases lim_cases hr hS hsA hA hlim ha with h | ⟨q, -, h1112, hle, hin⟩
    · exact .inl h
    · right
      obtain ⟨q1, q2, q3⟩ := q
      simp only at h1112 hle
      have hbq := hsA.base_nb (k := r.k) (g := g) (d := st.data) h1112
      have hN := sctx_node hr hctx (nbase_mem h1112 g)
      dsimp only at hN
      obtain ⟨t, -, ht, rfl⟩ := inLim_node hbq hN.2.2.2.1 hin hle
      have hin' : InRange (nbase q1 g) 368 (nbase q1 g + BitVec.ofNat 64 t) :=
        Err.inRange_self hN.2.2.1 (by omega)
      rcases h1112 with rfl | rfl
      · exact .inl hin'
      · exact .inr hin'
  have hctx1 : SCtx rt r cj w ns n g st1.data :=
    SCtx.frame hr hctx hs1 hk1 hm.df hlimC (fun _ _ => rfl)
  have hk01 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hdf1 : st1.data.df = false := hctx1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  -- the arguments
  set dst := nbase rD g + BitVec.ofNat 64 oD with hdst
  set src := nbase rS g + BitVec.ofNat 64 oS with hsrc
  have hptr : ∀ {rr o : Nat}, (A.envAt r.k g st.data).regions[rr]? = some (nbase rr g, 368) →
      (Sym.ptr rr (o : Int)).eval (A.envAt r.k g st.data) = nbase rr g + BitVec.ofNat 64 o := by
    intro rr o hb
    show (A.envAt r.k g st.data).base rr + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq hb, BitVec.ofInt_natCast]
  have hrdi : reg st1.data .rdi = dst := (hm.regs .rdi _ rdi0).trans (hptr hbD)
  have hrsi : reg st1.data .rsi = src := (hm.regs .rsi _ rsi0).trans (hptr hbS)
  have hrdx : (reg st1.data .rdx).toNat = N := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
    show (BitVec.ofNat 64 N).toNat = N
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdN : dst.toNat = (nbase rD g).toNat + oD := toNat_add_ofNat _ _ (by omega)
  have hsN : src.toNat = (nbase rS g).toNat + oS := toNat_add_ofNat _ _ (by omega)
  have hdnw : NoWrap dst N := by unfold NoWrap; rw [hdN]; omega
  have hsnw : NoWrap src N := by unfold NoWrap; rw [hsN]; omega
  have hD1 := sctx_node hr hctx1 (nbase_mem hrD g)
  have hS1n := sctx_node hr hctx1 (nbase_mem hrS g)
  dsimp only at hD1 hS1n
  have hdst_off : ∀ t < N, ¬scratchRet r.m0 S (dst + BitVec.ofNat 64 t) := fun t ht => by
    rw [hdst, Repr.addr_add]; exact hD.2.2.2.2.2 (oD + t) (by omega)
  have hrule : DataRule rt (CopyMem Sr st1.data) st1.data := by
    have hxn := List.mem_cons_of_mem (g 31, 128 * r.prog.length)
      (List.mem_append_right (bytecodeBlocks st1.data.dmem (nBlk r.prog.length) (g 65).toNat cj) (sctx_W hctx1 _ (nbase_mem hrD g)))
    obtain ⟨-, σ', hrtA, -, -, -, ⟨-, how⟩, -⟩ := id hctx1.1.1.2.2.2.2.2.2.2.2.2.2.2
    refine .of_rt (by call_rule hdf1) (rtPre_call hpre hSr hrtA hk01 hrsp) fun q hq ho => ?_
    rw [hrdi, hrdx] at hq
    obtain ⟨t, ht, rfl⟩ : ∃ t < N, q = dst + BitVec.ofNat 64 t := ⟨_, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    rw [hdst, Repr.addr_add] at ho
    exact hrtA.2.1.1.1 _ (how _ hxn).2.1 (oD + t) (by show _ < 368; omega) ho
  have hcf : CopyFacts rt Sr st1.data dst src N (rD != rS) := by
    refine ⟨callee_stack hpre hSr hk01 hrsp, callee_stack hpre (by omega) hk01 hrsp, hrule, hrdi,
      hrsi, hrdx, fun t ht => ?_, fun t ht => ?_, hdnw, hsnw, ?_, fun hsep => ?_⟩
    · rw [hdst, Repr.addr_add]; exact hD1.2.1 (oD + t) (by omega)
    · rw [hsrc, Repr.addr_add]; exact hS1n.2.1 (oS + t) (by omega)
    · refine Coll.apart_of_bytes hdnw (by unfold NoWrap; rw [hrsp, toNat_sub_ofNat (by omega)]; omega)
        hN (by omega) fun t ht hin => hdst_off t ht (ret_scratch hpre hS hrsp hin)
    · have hne : rD ≠ rS := by simpa using hsep
      have hap := sctx_apart hctx
      have hap' : Apart (nbase rD g) 368 (nbase rS g) 368 := by
        rcases hrD with rfl | rfl <;> rcases hrS with rfl | rfl
        · exact absurd rfl hne
        · exact hap
        · exact ProverAsm.Bus.X64.BTree.apart_symm hap
        · exact absurd rfl hne
      have h1 := Coll.apart_sub hap' (o := oD) (n := N) hoD hD.2.2.2.1
      exact ProverAsm.Bus.X64.BTree.apart_symm (Coll.apart_sub (ProverAsm.Bus.X64.BTree.apart_symm h1)
        (o := oS) (n := N) hoS hSn.2.2.2.1)
  -- the call
  have hscr : ∀ a, scratch st1.data Sr a → scratchRet r.m0 S a ∧
      a.toNat < (rspOf r.m0).toNat - fsz := fun a h => Err.scratch_sub' hpre hSr hrsp h
  have hclim : ∀ a, InRange dst N a → InLim (A.envAt r.k g st.data) [(rD, oD, oD + N)] a := by
    intro a h
    rw [inRange_iff hdnw, hdN] at h
    exact ⟨_, List.mem_singleton_self _, _, _, hbD, by simp only; omega, by simp only; omega⟩
  refine Eventually.mono (At2.call hA hm hpc hspec (hPc _ hcf) rfl (σ := σ) (res := []) (resM := [])
    (p := 13) (lim := lim) (clim := [(rD, oD, oD + N)]) (cp := [])
    (Rc := fun a => scratch st1.data Sr a) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 hq2
  obtain ⟨⟨⟨dd, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hQc _ _ hq2
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a => scratch st1.data Sr a ∨ InRange dst N a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hby2 : BytesAt st2.data.dmem dst (NativeRustcX64.bytesOf st1.data.dmem src N) := by
    intro t ht
    have htN : t < N := by simpa [NativeRustcX64.bytesOf] using ht
    rw [hsd _ fun hs => hdst_off t htN (hscr _ hs).1]
    exact hby t ht
  have hfr' : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange dst N a ∨ scratchRet r.m0 S a) :=
    hfr.mono fun a h => h.elim (fun h => .inr (hscr a h).1) .inl
  have hg2 : ∀ j ∈ ctxG, gC σ [] [] (A.envAt r.k g st.data) st2.data j = g j :=
    gC_ctx hσ
  refine ⟨⟨hfr.mono fun a h => h.elim (fun h => .inr (.inl h)) (fun h => .inl (hclim a h)),
      fun a h => .inl (.inr ?_), fun r' b sz hr' t ht h => ?_, Kept.toRel hkept, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by rw [hsB.len]), (fun q hq => by rw [haB] at hq; cases hq),
    (fun q hq => by rw [hbdB] at hq; cases hq), fun a h => ?_, ns, n, ?_, ?_⟩
  · -- the callee's stack: below the frame
    obtain ⟨h1, h2⟩ := hscr a h
    unfold scratchRet at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · -- the cut's regions are off the callee's stack
    have hr13 : r' < 13 := by have := regions_lt (B := A.toCut) hr'; rwa [hsA.len] at this
    rcases Nat.lt_or_ge r' 11 with h11 | h11
    · exact (Err.base_byte hpre hS hA (by rw [hsA.rs]; rfl) hsA.labels h11 hr' ht).2.2.2 (hscr _ h)
    · have hrr : r' = 11 ∨ r' = 12 := by omega
      rw [hsA.base_nb hrr, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact (sctx_node hr hctx (nbase_mem hrr g)).2.2.2.2.2 t ht (hscr _ h).1
  · -- the frame
    rcases h with h | h
    · obtain ⟨q, hq, hrest⟩ := h
      have hcq := List.all_eq_true.mp cov q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcq
      rcases hcq with hcq | ⟨h1112, hle⟩
      · exact .inl (covered_all (gC_gok σ [] [] _ st2.data) (l := [q]) (by simp [exOf, hcq])
          ⟨q, List.mem_singleton_self _, hrest⟩)
      · obtain ⟨q1, q2, q3⟩ := q
        simp only at h1112 hle
        have hN := sctx_node hr hctx (nbase_mem h1112 g)
        dsimp only at hN
        obtain ⟨t, -, ht, rfl⟩ := inLim_node (hsA.base_nb h1112) hN.2.2.2.1
          ⟨_, List.mem_singleton_self _, hrest⟩ hle
        exact .inr (.inl (hN.2.2.2.2.1 t (by omega)))
    · exact .inr (.inl h)
  · -- the context after the call
    refine SCtx.frame hr hctx1 hfr hkept (by rw [hdf2, hdf1]) (fun a h => ?_) hg2
    rcases h with h | h
    · exact .inl (hscr a h).1
    · obtain ⟨t, -, ht, rfl⟩ := inRange_sub hD.2.2.2.1 hoD h
      have hin : InRange (nbase rD g) 368 (nbase rD g + BitVec.ofNat 64 t) :=
        Err.inRange_self hD.2.2.1 (by omega)
      rcases hrD with rfl | rfl
      · exact .inr (.inl hin)
      · exact .inr (.inr hin)
  · exact hQ ns n st1 st2.data hctx hq hm hs1 hfr' hby2

/-- **A walk between split cuts**, no call: `B` under `σ`. -/
theorem plain_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat}
    {A B : Cut2} (hsA : SCut A) (hsB : SCut B) (haB : B.aliases = []) (hbdB : B.bounds = [])
    {σ : List (Nat × Sym)} (hσ : ∀ j ∈ ctxG, σ.lookup j = none)
    {S0 : SState} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 13 S0 lim = true) (hww : writesWithin S0 lim = true)
    (hlim : LimOk lim = true)
    (cov : (A.dirty ++ lim).all (fun q => covered σ [] A B q ||
      ((q.1 == 11 || q.1 == 12) && decide (q.2.2 ≤ 368))) = true)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    {Q Q' : FNode → (Nat → BitVec 64) → DataMem → Prop}
    (hA : r.At S A (SP rt r cj w Q) g st) (hm : Match (A.envAt r.k g st.data) S0 st1.data)
    (hpc : st1.pc = Host.addrOf (r.k + B.i))
    (hQ : ∀ ns n, SCtx rt r cj w ns n g st.data → Q n g st.data.dmem →
      SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data) lim) →
      Q' n (gOf σ (A.envAt r.k g st.data)) st1.data.dmem) :
    r.In S B (SP rt r cj w Q') st1 := by
  obtain ⟨ns, n, hctx, hq⟩ := hA.p
  have hwf := hA.wf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data) lim) :=
    hm.sameOutside_within hwf hww
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hlimC : ∀ a, InLim (A.envAt r.k g st.data) lim a →
      scratchRet r.m0 S a ∨ InRange (g 80) 368 a ∨ InRange (g 81) 368 a := by
    intro a ha
    rcases lim_cases hr hS hsA hA hlim ha with h | ⟨q, -, h1112, hle, hin⟩
    · exact .inl h
    · right
      obtain ⟨q1, q2, q3⟩ := q
      simp only at h1112 hle
      have hbq := hsA.base_nb (k := r.k) (g := g) (d := st.data) h1112
      have hN := sctx_node hr hctx (nbase_mem h1112 g)
      dsimp only at hN
      obtain ⟨t, -, ht, rfl⟩ := inLim_node hbq hN.2.2.2.1 hin hle
      have hin' : InRange (nbase q1 g) 368 (nbase q1 g + BitVec.ofNat 64 t) :=
        Err.inRange_self hN.2.2.1 (by omega)
      rcases h1112 with rfl | rfl
      · exact .inl hin'
      · exact .inr hin'
  have hg : ∀ j ∈ ctxG, gOf σ (A.envAt r.k g st.data) j = g j := fun j hj =>
    Coll.gOf_none (hσ j hj)
  refine ⟨_, hA.next (B := B) hm hpc hok (fresh2_none (by rw [hsB.len]))
    (fun q hq => by rw [haB] at hq; cases hq) (fun q hq => by rw [hbdB] at hq; cases hq)
    (fun a h => ?_) ⟨ns, n, SCtx.frame hr hctx hs1 hk1 hm.df hlimC hg, hQ ns n hctx hq hs1⟩⟩
  rcases h with h | h
  · obtain ⟨q, hq, hrest⟩ := h
    have hcq := List.all_eq_true.mp cov q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcq
    rcases hcq with hcq | ⟨h1112, hle⟩
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (l := [q]) (by simp [hcq])
        ⟨q, List.mem_singleton_self _, hrest⟩)
    · obtain ⟨q1, q2, q3⟩ := q
      simp only at h1112 hle
      have hN := sctx_node hr hctx (nbase_mem h1112 g)
      dsimp only at hN
      obtain ⟨t, -, ht, rfl⟩ := inLim_node (hsA.base_nb h1112) hN.2.2.2.1
        ⟨_, List.mem_singleton_self _, hrest⟩ hle
      exact .inr (hN.2.2.2.2.1 t (by omega))
  · exact .inr h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
