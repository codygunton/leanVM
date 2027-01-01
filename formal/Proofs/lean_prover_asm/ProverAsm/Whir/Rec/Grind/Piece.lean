module

public import ProverAsm.Whir.Rec.Grind.Carry
public import ProverAsm.Whir.Rec.Kit.Run
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# The state between two calls, from the grind to the next cut

- `Piece`: what each return between the cuts 3209 and 3244 has; `qb` are the queries' buffers so far. `Piece.step`: in a later memory.
- `off_step`: the `ProverState` and the held blocks after a walk in the frame.
- `abort_if`, `abort_stop`, `abort_in`: the callees' contracts as `SpecOrAbort`.
- `ptr_at`, `al_cond`: a pointer into the frame, and the test of AL.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (ProverStateAt PsBufs proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

@[expose] public section

/-- **The state at a return between the two cuts.** -/
structure Piece [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (i : Nat) (level next : Whir.Level)
    (before s : LevelState) (z : List E) (σ' : RtState) (own : List (BitVec 64 × Nat)) (qb : List (BitVec 64)) (sp : Sponge) (pf : List UInt8) (m : MachineData) : Prop where
  base : SpBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ freshBufs m0 m ++ qb) i s sp pf s.ps.openings m
  carry : Carry a m0 own i level next before s z m
  value2 : (reg m .r13).toNat = eWord (oodSent s z) 2
  one : reg m .r12 = 1
  rbx : reg m .rbx = fr m0 336
  r15 : reg m .r15 = fr m0 3136

/-- The values of a template's variables. -/
def ghosts (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then b else vs.getD (j - 18) 0

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {own mid own' : List (BitVec 64 × Nat)} {qb qb' : List (BitVec 64)} {i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {sp sp' : Sponge} {pf pf' : List UInt8}
  {L : List (Nat × Nat)}

/-- **`Piece` in a later memory.** -/
theorem Piece.step (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate)
    (h : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ' own qb sp pf m) (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ'' own' m')
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hc : misses L = true) (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own')
    (hst : Stays own mid (levelBufs m0 m ++ (openedBufs a m0 i m ++ freshBufs m0 m))) (ht : SpAt own' a.ps (levelBufs m0 m ++ (openedBufs a m0 i m ++ freshBufs m0 m ++ qb')) sp' pf' s.ps.openings m')
    (hr : ∀ r ∈ [Reg64.r13, .r12, .rbx, .r15], reg m' r = reg m r) : Piece rt S σ T pool wp tb cell sc a m0 i level next before s z σ'' own' qb' sp' pf' m' := by
  obtain ⟨-, n2, n3⟩ := names_same (a := a) (i := i) hf hc
  have hrsp : rspOf m' = rspOf m := by
    obtain ⟨_, k1⟩ := h.base.kept
    obtain ⟨_, k2⟩ := hk
    rw [k1.rsp, k2.rsp]
  refine ⟨?_, h.carry.step hf hc hE h.base.kept hk h1 h2 hs hsub (hst.sub fun p hp ↦ List.mem_append_right _ hp), ?_, ?_, ?_, ?_⟩
  · rw [n2, n3]
    exact h.base.step hf hc hk hrsp hs hsub (hst.sub fun p hp ↦ List.mem_append_left _ hp) ht
  · rw [hr .r13 (by simp)]; exact h.value2
  · rw [hr .r12 (by simp)]; exact h.one
  · rw [hr .rbx (by simp)]; exact h.rbx
  · rw [hr .r15 (by simp)]; exact h.r15

/-- **After a walk that keeps each byte off the stack**: the held blocks, and the `ProverState`. -/
theorem off_step {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {f : Nat} {lines : Nat → BitVec 64 × Nat} {os : List (List UInt8)} {pb : PsBufs} (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
    (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hx : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) (hbl : ∀ b ∈ pb.blocks, b ∈ own)
    (hps : ProverStateAt m.dmem ps sp pf os pb) : OwnSame own m.dmem m'.dmem ∧ ProverStateAt m'.dmem ps sp pf os pb := by
  have h1 : OwnSame own m.dmem m'.dmem := ownSame_off hx fun b hb q hq ↦ hk.own_stk H hb hq
  exact ⟨h1, Eqs.proverState (fun i hi ↦ hx _ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, inRange_lt' hi⟩) h1 hbl hps⟩

end

/-! ## The callees' contracts -/

section
variable [Host] {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {c : Prop}

omit [Host] in
theorem abort_of [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AllocAbort st := h.elim (.of_alloc ·) fun h ↦ .of_raw h.1 h.2

theorem abort_if (h : SpecOrAllocIf c e P Q) (hc : c) : SpecOrAbort e P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right fun h ↦ abort_of (h.2 hc)

theorem abort_stop (h : ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocStop st) ⟨m, e⟩) : SpecOrAbort e P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right abort_of

theorem abort_in (h : SpecOrStopIn AllocStop e P Q) : SpecOrAbort e P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right fun h ↦ abort_of h.2

end

/-! ## Values at a leaf -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- RSP after a return. -/
theorem rsp_back {F : Nat} {a b c : BitVec 64} (h : b = a - BitVec.ofNat 64 (F + 8)) (h' : c = b + 8#64) : c = a - BitVec.ofNat 64 F := by
  rw [h', h, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
  bv_omega

omit [Kraken.Labels] in
/-- A code offset in region `0`. -/
theorem slot_at (m0 : MachineData) (F o : Nat) : rspOf m0 - BitVec.ofNat 64 (F + 8) + BitVec.ofNat 64 (o + 8) = slot m0 F o := (slot_base m0 F o 0).trans (BitVec.add_zero _)

/-- A pointer into region `0`, the frame. -/
theorem ptr_at {env : Env} {m0 : MachineData} {F n : Nat} (h : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), n)) (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = slot m0 F o := by
  show env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [Env.base_eq h, BitVec.ofInt_natCast]
  exact slot_at m0 F o

/-- AL's test. -/
theorem al_cond {env : Env} {b : Bool} (h : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))).eval env = b) {v : BitVec 8} (hv : (env.regs .rax).setWidth 8 = v) : b = decide (v ≠ 0) := by
  rw [← h, ← hv]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]
  generalize env.regs .rax = x
  by_cases h0 : x.setWidth 8 = 0
  · simp [low, ext, h0, Width.bits]
  · have h2 : ¬ x.setWidth 8 = 0#8 := h0
    simp [low, ext, h2, Width.bits]

end

end

end ProverAsm.Whir.Rec.Grind
