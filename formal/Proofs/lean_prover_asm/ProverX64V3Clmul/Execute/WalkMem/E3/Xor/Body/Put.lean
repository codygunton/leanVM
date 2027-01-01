module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.Segments.MemInv
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the result's put

From the result's put (`5549`, `AtPut`), the handler's copy of the inlined `Machine::put` (`xPut`:
the lookup at `5549`, the store's cut `5585`, `Mem::conflict` at `6637`, `Mem::spread` at `6659`,
the error tail `E3/ErrExit`'s, `eShape`) reaches its continuations, `.LBB484_835` (`5587`, the
cell not linked) and `6669` (`Mem::spread`'s `Ok`, the `Mem` reloaded into RSI), with the `Mem`
`put` gives; or the error exit, or a stop (`xPutOk`, from `E2`'s `put_cellG`). The lookup sets
RBP, R12 and R13 (the cell, its page, its index, `rk`), which the bump at `5590` reads.

From either continuation, `used ≤ ac` is false (`put` covers `ac`, `lt_used_put`): the walks `pN`,
`pN2` go on to the bump (`5590`), never `Mem::grow` (`6671`). `putOk`: `PutOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

/-! ## `put` covers its cell -/

section
variable {T : Type}

public theorem store_used {x x' : Mem T} {c : Nat} {v : E} {b : Bool} (h : x.store c v = .ok (b, x')) :
    x.used ≤ x'.used ∧ c < x'.used := by
  rw [ProverAsm.Model.Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    simp only [ProverAsm.Model.Execute.Mem.used_setCell, ProverAsm.Model.Execute.Mem.used_ensure]
    omega

public theorem spreadTo_used {v : E} : ∀ {ps todo todo' : List Nat} {x x' : Mem T},
    Mem.spreadTo v ps (todo, x) = .ok (todo', x') → x.used ≤ x'.used
  | [], _, _, _, _, h => by cases h; exact le_refl _
  | p :: ps, todo, todo', x, x', h => by
    rw [ProverAsm.Model.Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b x1 hst
      exact (store_used hst).1.trans (spreadTo_used h)

public theorem spreadLoop_used {v : E} : ∀ (n : Nat) {todo : List Nat} {x x' : Mem T},
    Mem.spreadLoop v n todo x = .ok x' → x.used ≤ x'.used
  | 0, _, _, _, h => by cases h; exact le_refl _
  | n + 1, todo, x, x', h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [ProverAsm.Model.Execute.Mem.spreadLoop_nil] at h; cases h; exact le_refl _
    · rw [ProverAsm.Model.Execute.Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 x1 hst
        exact (spreadTo_used hst).trans (spreadLoop_used n h)

/-- `put` covers its cell first. -/
public theorem put_ensure (x : Mem T) (a : Nat) (v : E) : (x.ensure a).put a v = x.put a v := by
  unfold Mem.put Mem.store
  rw [ensure_ensure]

/-- **`put` covers its cell.** -/
public theorem lt_used_put {x x' : Mem T} {c : Nat} {v : E} (h : x.put c v = .ok x') : c < x'.used := by
  rw [ProverAsm.Model.Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b x1 hst
    have h1 := (store_used hst).2
    split at h
    · exact Nat.lt_of_lt_of_le h1 (spreadLoop_used _ h)
    · cases h; exact h1

end

/-! ## The continuations' walks -/

/-! ## The handler's copy of the put -/

/-- **The result's put** (`E2`'s `PutCode`): the cell `ac` at `128(%rsp)` and `112(%rsp)`, the
`Mem` loaded into RSI, the value at `1936(%rsp)` compared with `96(%rsp)`, `104(%rsp)` and RBX;
the error tail `E3/ErrExit`'s; RBP, R12, R13 the cell, its page and its index past the lookup.
(`Mem::grow` comes after the put, at `6671`: `iG` is never entered.) -/
@[expose] public def xPut : E2.PutCode where
  iG := 6671
  jG := 6676
  iL := 5549
  jP := 8090
  iA := 5585
  iC := 6637
  jC := 6643
  iCok := 6656
  iSt := 8094
  iE := 8113
  jS := 6665
  iN := 5587
  iN2 := 6669
  q := 1936
  r := .load 0 136 8
  mr := .rsi
  rr := .load 0 120 8
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .load 0 104 8
  e8 := .load 0 112 8
  e16 := .reg .rbx
  rs := [.rbx, .r14, .r15]
  rl := []
  rm := [.rsi]
  mrPre := false
  al := [104, 1944]
  eShape := true
  rk := [(.rbp, .load 0 136 8), (.r12, .bin .shr .W32 (.un .trunc .W32 (.load 0 136 8)) (.lit 16)),
    (.r13, .un (.zext .W16) .W32 (.load 0 136 8))]

set_option Elab.async false

sym_walk xpL := run code jt [5585, 6637] 5549 xPut.lookS
sym_walk xpC := run code jt [] 6637 E2.putS0
sym_walk xpCR := run code jt [6656, 8094] 6643 E2.putS0
sym_walk xpA := run code jt [5587] 5585 E2.putS0
sym_walk xpSR := run code jt [8113, 6669] 6665 E2.putS0

/-- **The put's walks meet `put_cellG`'s checks.** -/
public theorem xPut_walks : E2.PutLookWalksE xPut false where
  wf := by decide +kernel
  look := ⟨_, xpL, by decide +kernel⟩
  conf := ⟨_, xpC, by decide +kernel⟩
  confRet := ⟨_, xpCR, by decide +kernel⟩
  after := ⟨_, xpA, by decide +kernel⟩
  spreadRet := ⟨_, xpSR, by decide +kernel⟩
  eShape := rfl
  iSt := rfl
  iE := rfl

sym_walk pN := run code jt [5590, 6671] 5587 E4.Deref.s5262
sym_walk pN2 := run code jt [5590, 6671] 6669 E4.Deref.s5262

/-- **The continuations' walks** (`5587`, `6669`): `used ≤ ac` (RBP), `Mem::grow` (`6671`); else
on to the bump (`5590`). Nothing written, RSP `R`, RSI the `Mem`, the rest kept. -/
public theorem pN_leaf : ∀ S ∈ [pN.S0, pN2.S0], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], S.reg r = some (.reg r) := by
  decide +kernel

@[expose] public section

variable [Host]

/-- **Past the result's put** (`5587` or `6669`): `XRun`, the op, the run as at the entry, the
`Mem` `put` gives; RBP `ac`, R12 its page, R13 its index in the page; the reads' counts; R15 the
tag. -/
structure PutDone (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (x1 : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc x1
  put : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2.put (s0.r.fp + cc)
    (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)) = .ok s.mem
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + cc)
  r12 : reg m .r12 = BitVec.ofNat 64 ((s0.r.fp + cc) / 2 ^ 16)
  r13 : reg m .r13 = BitVec.ofNat 64 ((s0.r.fp + cc) % 2 ^ 16)
  cntA : WordAt m.dmem (c.slot 448) 8 (readA x1 (s0.r.fp + a)).2.1
  cntB : reg m .r14 = BitVec.ofNat 64 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1
  tag : TagR15 isXor m

/-- **The handler's inlined put**: from the result's put, its continuations `5587` or `6669` (RSI the
`Mem`, `PutDone`), the error exit, or a stop. -/
def XPutOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 x1 s m,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 → AtPut c s0 L m0 isXor a b cc x1 s m →
    Eventually (step1 Host.exe) (fun st' ↦
      ((st'.pc = Host.addrOf (k + 5587) ∨ st'.pc = Host.addrOf (k + 6669)) ∧
        reg st'.data .rsi = c.ma ∧ ∃ s', PutDone c s0 L m0 isXor a b cc x1 s' st'.data) ∨
      XErr c k s0 L m0 isXor a b cc st' ∨ FailStop (OpFails c s0 (arithOp isXor a b cc) ∧ c.Wide) st') ⟨m, Host.addrOf (k + 5549)⟩

variable {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **From a continuation to the bump**: a leaf of `pN` or `pN2` past `PutDone` at `5590` is
`AtBump`. -/
theorem PutDone.leaf (h0 : On c s0 L m0) {isXor : Bool} {a b cc : Nat} {x1 : Mem GPow} {s : LS}
    {m : MachineData} (h : PutDone c s0 L m0 isXor a b cc x1 s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hS : S ∈ [pN.S0, pN2.S0]) {st : MachineData} (hm : Match (c.env m ex ro ret) S st) :
    AtBump c s0 L m0 isXor a b cc x1 s st := by
  obtain ⟨hmem, hrsp, hregs⟩ := pN_leaf S hS
  have hd : st.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  have hk : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st r = reg m r :=
    fun r hr ↦ reg_kept hm (hregs r hr)
  exact ⟨h.run.same h0 hd (rsp_R hm hrsp) hm.df, h.op, h.same, h.solved, h.put,
    lt_used_put h.put, (hk .rbp (by simp)).trans h.rbp, (hk .r12 (by simp)).trans h.r12,
    (hk .r13 (by simp)).trans h.r13, by rw [hd]; exact h.cntA, (hk .r14 (by simp)).trans h.cntB,
    by unfold TagR15; rw [hk .r15 (by simp)]; exact h.tag⟩

/-- **The handler's inlined put** (`E2.put_cellG` of `xPut`), from the put's start as the loop's:
`PutSt` at `m` itself. -/
theorem xPutOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) : XPutOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS h0 h
  subst hrt hS
  have hon := h.run.on
  have hnw := hon.frame_noWrap
  have hPS : E2.PutSt c false s L m xPut.rs m s m :=
    ⟨hon, hon, Step.of_fixed hon (fun _ hp ↦ hp) (W := fun _ ↦ False) (fun _ _ ↦ rfl)
      (fun _ hp ↦ hp.elim), fun _ _ ↦ rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl⟩
  have hac32 : s0.r.fp + cc < 2 ^ 32 := by have := h.op.ltC; unfold maxCells at this; omega
  have hr : xPut.r.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s0.r.fp + cc) :=
    slot_load (o := 128) h.c128
  have hrr : xPut.rr.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s0.r.fp + cc) :=
    slot_load (o := 112) h.c112
  have hv : SegWalk.WordE m.dmem (c.slot xPut.q) (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)) := by
    refine ⟨h.w0, ?_, ?_⟩
    · show WordAt _ (c.slot 1936 + BitVec.ofNat 64 8) _ _
      rw [← c.slot_shift]; exact h.w1
    · show WordAt _ (c.slot 1936 + BitVec.ofNat 64 16) _ _
      rw [← c.slot_shift]; exact h.w2
  have hrunE : ∀ {f}, s.mem.put (s0.r.fp + cc) (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)) = .error f →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (arithOp isXor a b cc) = .error f := fun hf ↦ by
    rw [h.mem, put_ensure] at hf
    rw [runOp_arith, h.solved.1, finish_eq, hf]
    rfl
  refine (E2.put_cellG k hpl c hg hC hSp xPut false xPut_walks.toPutCore xPut_walks.tail s s L m m
    hPS (s0.r.fp + cc) (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)) h.op.ltC hr hrr
    (fun hp ↦ absurd hp (by decide)) hv hv (slot_load (o := 96) h.e0) (slot_load (o := 104) h.e8)
    h.e16 xPut.iL (.inl ⟨rfl, h.used⟩)).mono ?_
  rintro st (hstop | ⟨hpc, hkl, s', eb, f, hon', hst, herr, hfresh, hput, -, -⟩ |
    ⟨hpc, s', hPS', hput, hrm, hrk, -⟩)
  · exact .inr (.inr (hstop.imp (And.imp_left fun ⟨f, hf⟩ ↦ ⟨f, hrunE hf⟩)))
  · -- The put failing: the op's error exit.
    refine .inr (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (h.run.keeps p hp), hpc, s', eb, f, hon',
      Step.trans h0 hon h.run.step hst, herr, hfresh, hrunE hput⟩)
  · -- A continuation.
    rw [h.mem, put_ensure] at hput
    have hk : ∀ x ∈ xPut.rs, reg st.data x = reg m x := hPS'.regs
    have hrkv := fun x e (hx : (x, e) ∈ xPut.rk) ↦ hrk (x, e) hx
    refine .inl ⟨hpc, hrm .rsi (by simp [xPut]), s', ⟨h.run.next' h0 hPS'.on hPS'.step hPS'.keeps
      (hPS'.frame.wordAt hnw (o := 1264) (n := 8) (by decide) (by decide) h.run.count), h.op,
      ⟨hPS'.same.1.trans h.same.1, hPS'.same.2.1.trans h.same.2.1,
        hPS'.same.2.2.1.trans h.same.2.2.1, hPS'.same.2.2.2.1.trans h.same.2.2.2.1,
        hPS'.same.2.2.2.2.trans h.same.2.2.2.2⟩, h.solved, hput, ?_, ?_, ?_,
      hPS'.frame.wordAt hnw (o := 448) (n := 8) (by decide) (by decide) h.cntA,
      (hk .r14 (by simp [xPut])).trans h.cntB,
      by unfold TagR15; rw [hk .r15 (by simp [xPut])]; exact h.tag⟩⟩
    · exact (hrkv .rbp _ (by simp [xPut])).trans hr
    · exact (hrkv .r12 _ (by simp [xPut])).trans (E2.pageS_evalS hr hac32)
    · exact (hrkv .r13 _ (by simp [xPut])).trans (E2.low16_evalS hr)

/-- **The put** (`5549`): `xPutOk`, then from its continuations the bump (`5590`). -/
theorem putOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) : PutOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS h0 h
  refine ((xPutOk (K := K) hg hC hSp) k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS h0 h).bind ?_
  rintro st (⟨hpc, hrsi, s', hD⟩ | herr | hstop)
  rotate_left
  · exact .done _ (.inr (.inl herr))
  · exact .done _ (.inr (.inr hstop))
  have hon := hD.run.on
  have H := hon.held
  have hlt : s0.r.fp + cc < s'.mem.used := lt_used_put hD.put
  have hac : s0.r.fp + cc < 2 ^ 64 := by have := hD.op.ltC; unfold maxCells at this; omega
  have hu64 : s'.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  -- `used ≤ ac` is false.
  have hle : (usedLe .rbp).eval (c.env st.data [] [] 0) = false := by
    rw [usedLe_eval (env := c.env st.data [] [] 0) (r := .rbp)
      (mem_load (o := 736) H.mem.mem.used) hD.rbp hu64 hac]
    exact decide_eq_false (by omega)
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hb2 : (c.env st.data [] [] 0).regions[2]? = some (c.ma, memBytes) := rfl
  have hm : Match (c.env st.data [] [] 0) E4.Deref.s5262 st.data :=
    hon.handler_match (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show reg st.data .rsi = _
      rw [hrsi]
      have := eval_ptr hb2 0
      simpa using this.symm) (by simp) (by simp)
  have bump : ∀ st1 : MachineState, ∀ S ∈ [pN.S0, pN2.S0], Match (c.env st.data [] [] 0) S st1.data →
      st1.pc = Host.addrOf (k + 5590) →
      Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Host.addrOf (k + 5590) ∧ ∃ s', AtBump c s0 L m0 isXor a b cc x1 s' st'.data) ∨
        XErr c k s0 L m0 isXor a b cc st' ∨ FailStop (OpFails c s0 (arithOp isXor a b cc) ∧ c.Wide) st') st1 :=
    fun st1 S hS hm1 hpc1 ↦ .done _ (.inl ⟨hpc1, s', hD.leaf h0 hwf hS hm1⟩)
  rcases hpc with hpc | hpc
  · -- `5587`: the cell not linked.
    refine walk_then hpl pN hwf ⟨trivial, trivial, trivial⟩ hpc hm
      ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ bump st1 _ (by simp) hm1 hpc1, trivial⟩
    exact Bool.noConfusion (hle.symm.trans hc.1)
  · -- `6669`: `Mem::spread`'s `Ok`.
    have hgt : (SBool.and (.not (.cmp .ult .W64 (.load 2 736 8) (.reg .rbp)))
        (.not (.cmp .eq .W64 (.load 2 736 8) (.reg .rbp)))).eval (c.env st.data [] [] 0) = true := by
      simp only [usedLe, SBool.eval, Bool.or_eq_false_iff] at hle
      simp only [SBool.eval, hle.1, hle.2, Bool.not_false, Bool.and_self]
    refine walk_then hpl pN2 hwf ⟨trivial, trivial, trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ bump st1 _ (by simp) hm1 hpc1, fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
    exact Bool.noConfusion (hgt.symm.trans hc.1)

end

#guard_axioms xPutOk
#guard_axioms putOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
