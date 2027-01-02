module

public import ProverAsm.Bus.X64.Flush.Prod
public import ProverAsm.Bus.X64.Flush.Entry
public import ProverAsm.Bus.X64.Flush.Reduce
public import ProverX64V3Clmul.Block
public import ProverAsm.Runtime.X64.WriteConf
public import ProverAsm.Heavy

/-!
# `vertical::Message::flush`: its writes

`flush` keeps the message's address in RDI, and each of its stores is at a constant offset of it, below 480 (`WrD`, for each
directive but the panic's). `eventually_of_directivesW` runs a block of such directives on Kraken's semantics, as
`eventually_of_directives`, under every run that may write the message.
-/

namespace ProverAsm.Bus.X64.Flush

open NativeRustcX64 NativeRustcX64.Sym Kraken.X64 ProverAsm.Runtime.X64 ProverX64V3Clmul ProverAsm.FieldLanes64.Tactic
open ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul ProverAsm.FieldLanes64.SeqE

@[expose] public section

/-- The writes of `e` are in `W`, and its final states satisfy `R`. -/
def WrOk (W : BitVec 64 → Prop) (R : MachineState → Prop) : Effects → Prop
  | .done a => R a
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, WrOk W R (cont v)
  | .require_read_access _ cont => WrOk W R (cont ())
  | .require_write_access sp cont => SpanOk W sp ∧ WrOk W R (cont ())
  | .require_exec_access _ cont => WrOk W R (cont ())
  | _ => True

/-- RDI holds the message's address. -/
abbrev AtMsg (a : BitVec 64) (st : MachineState) : Prop := st.data.regs.get64 .rdi = a

/-- The directive `d` keeps RDI, and writes only the 480 bytes there. -/
def WrD [Kraken.Labels] (d : Directive) : Prop :=
  ∀ (a : BitVec 64) (s : MachineData) (p : Std.Rco Int64), s.regs.get64 .rdi = a →
    WrOk (InRange a 480) (AtMsg a) (d.interp s p (fun m ↦ .done ⟨m, p.upper⟩) fun t m ↦ .done ⟨m, t⟩)

/-- The environment whose regions are the message's 480 bytes, and all memory, read-only. -/
def msgEnv (m : MachineData) (a : BitVec 64) : Env := { Env.ofMachine m [(a, 480), (0#64, 2 ^ 64)] (fun _ ↦ 0) 0 with roRegions := [1] }

end

public section

theorem WrOk.acc {W : BitVec 64 → Prop} {P R : MachineState → Prop} {e : Effects} (h : e.All P) (hw : WrOk W R e) :
    e.AllAcc (fun _ ↦ True) W (fun st ↦ P st ∧ R st) := by
  induction e with
  | done a => exact ⟨h, hw⟩
  | @undefined _ _ cont ih => exact fun v => ih v (h v) (hw v)
  | require_read_access sp cont ih => exact ⟨fun _ _ _ => trivial, ih () h hw⟩
  | require_write_access sp cont ih => exact ⟨hw.1, ih () h hw.2⟩
  | require_exec_access p cont ih => exact ih () h hw
  | _ => exact h.elim

theorem WrOk.read {W : BitVec 64 → Prop} {R : MachineState → Prop} {A : BitVec 64} {n : Nat} {ok : Unit → Effects} (hok : WrOk W R (ok ())) :
    WrOk W R (Kraken.require_access .require_read_access A (UInt64.ofNat n) ok) :=
  spanOk_require (R := fun _ ↦ True) (toNat_ofNat_le n) (fun _ _ ↦ trivial) Kraken.Effects.require_read_access (fun e ↦ WrOk W R e) (fun _ _ _ hk ↦ hk) hok

theorem WrOk.write {W : BitVec 64 → Prop} {R : MachineState → Prop} {A : BitVec 64} {n : Nat} (h : ∀ j < n, W (A + BitVec.ofNat 64 j))
    {ok : Unit → Effects} (hok : WrOk W R (ok ())) : WrOk W R (Kraken.require_access .require_write_access A (UInt64.ofNat n) ok) :=
  spanOk_require (toNat_ofNat_le n) h Kraken.Effects.require_write_access (fun e ↦ WrOk W R e) (fun _ _ hs hk ↦ ⟨hs, hk⟩) hok

theorem WrOk.loadAvx {W : BitVec 64 → Prop} {R : MachineState → Prop} {s : MachineData} {A : BitVec 64} {w : AvxWidth}
    {ret : w.type → MachineData → Effects} {b : Bool} (h : ∀ v, WrOk W R (ret v s)) : WrOk W R (s.loadAvx A w ret b) := by
  unfold MachineData.loadAvx
  split
  · trivial
  · refine .read ?_
    split
    · exact h _
    · trivial

theorem WrOk.load {W : BitVec 64 → Prop} {R : MachineState → Prop} {s : MachineData} {A : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} (h : ∀ v, WrOk W R (ret v s)) : WrOk W R (s.load A w ret) := by
  unfold MachineData.load
  refine .read ?_
  split
  · exact h _
  · trivial

/-- A store at the message. -/
theorem WrOk.storeAvx {R : MachineState → Prop} {s : MachineData} {a : BitVec 64} {o : Int64} {w : AvxWidth} {v : w.type} {ret : MachineData → Effects}
    {b : Bool} (ho : o.toBitVec.toNat + w.bytes ≤ 480) (h : ∀ d, WrOk (InRange a 480) R (ret { s with dmem := d })) :
    WrOk (InRange a 480) R (s.storeAvx (a + o.toBitVec) v ret b) := by
  unfold MachineData.storeAvx
  split
  · trivial
  · refine .write (fun j hj ↦ ?_) ?_
    · rw [show a + o.toBitVec + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o.toBitVec.toNat + j) by
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]]
      exact Cfg.inRange_base_add (by omega)
    · split
      · exact h _
      · trivial

theorem WrOk.fin {W : BitVec 64 → Prop} {R : MachineState → Prop} {a : MachineState} : WrOk W R (.done a) = R a := rfl

theorem WrOk.exec {W : BitVec 64 → Prop} {R : MachineState → Prop} {p : Std.Rco Int64} {c : Unit → Effects} :
    WrOk W R (.require_exec_access p c) = WrOk W R (c ()) := rfl

section
variable [Kraken.Labels]

/-- One directive of `flush`. -/
local macro "wr_d" : tactic => `(tactic| (
  intro a s p ha
  simp only [Directive.interp, Instr.interp, WrOk.exec, AvxOperation.interp, Operation.interp, Operand.interp, RegOrMem.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.set, MachineData.setAvxReg, AvxShiftCount.interp, AddrExpr.interp,
    ConstExpr.interp!, MachineData.linear, MachineData.linearAt, BitVec.toAddressSize, BitVec.signed, addr_disp', zeroExtend_64_self, take_64_self, Width.bits, BitVec.setWidth_eq, WrOk.fin, AtMsg]
  first
    | with_reducible exact ha
    | (refine WrOk.loadAvx fun v ↦ ?_; exact ha)
    | (refine WrOk.load fun v ↦ ?_; exact ha)
    | (simp only [ha]; refine WrOk.storeAvx ?_ fun d ↦ ?_; decide; exact ha)
    | (split <;> exact ha)
    | exact ha))

/-- Each directive of a block. -/
local macro "wr_all" p:ident : tactic => `(tactic| (
  simp only [$p:ident, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> wr_d))

theorem wr_l : ∀ d ∈ lProg, WrD d := by wr_all lProg

set_option maxHeartbeats 1000000 in
theorem wr_z : ∀ d ∈ zProg, WrD d := by wr_all zProg

set_option maxRecDepth 8000 in
theorem wr_s : ∀ d ∈ sProg, WrD d := by wr_all sProg

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem wr_r : ∀ d ∈ rProg, WrD d := by wr_all rProg

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem wr_h : ∀ d ∈ hProg, WrD d := by wr_all hProg

theorem wr_t : ∀ d ∈ tProg, WrD d := by wr_all tProg

end

/-- The run of such a block on the machine, under every run that may write the message. -/
theorem eventually_of_directivesW [Host] {C : WConf} {a : BitVec 64} (hW : ∀ q, InRange a 480 q → C.Wr q) :
    ∀ {ds : List Directive} {k : Nat}, ds.IsInfixAt Host.prog k → (∀ d ∈ ds, WrD d) → ∀ {s : MachineData} {Q : MachineState → Prop},
    s.regs.get64 .rdi = a →
    (Directives.interp (List.zipWith Kraken.Sized.mk ds (sizesFrom k ds.length)) s (Host.addrOf k) (fun a s' ↦ .done ⟨s', a⟩)).All Q →
    Eventually C.tr Q ⟨s, Host.addrOf k⟩
  | [], _, _, _, _, _, _, h => .done _ h
  | d :: ds, k, hk, hds, s, Q, ha, h => by
    obtain ⟨hd, hk'⟩ := hk.cons
    rw [List.length_cons, sizesFrom_succ, List.zipWith_cons_cons, Directives.interp, ← Host.addrOf_succ hd] at h
    have hl : ∀ st P, step1Env (msgEnv s a) Host.exe st P → Eventually C.tr P st := fun st P h ↦ C.lift st P (Kraken.Effects.AllAcc.mono
      (fun q _ ↦ C.rdAll q) (fun q ⟨r, b, n, hb, hr, j, hj, e⟩ ↦ hW q (by
        match r, hb, hr with
        | 0, hb, _ => cases hb; rw [e]; exact Cfg.inRange_base_add hj
        | 1, _, hr => exact absurd (List.mem_singleton_self _) hr)) h)
    refine eventually_trans _ _ _ _ (Eventually.of_imp hl (Host.eventually_of_interpE (env := msgEnv s a) hk
      (post := fun st ↦ (AtMsg a st → Eventually C.tr Q st) ∧ AtMsg a st) ?_)) fun _ h ↦ h.1 h.2
    refine Kraken.Effects.AllAcc.mono (fun q _ ↦ ⟨1, 0#64, 2 ^ 64, rfl, q.toNat, q.isLt, by simp⟩) (fun q hq ↦ ⟨0, a, 480, rfl, by simp [msgEnv], (q - a).toNat, hq, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩)
      (WrOk.acc (Directive.interp_cont d _ (P := Q) (jmp₁ := fun a s' ↦ .done ⟨s', a⟩) (fun m₁ h' ↦ ?_) (fun a m₁ h' _ ↦ .done _ h') h)
        (hds d List.mem_cons_self a s _ ha))
    exact fun hm ↦ eventually_of_directivesW hW hk' (fun d hd ↦ hds d (List.mem_cons_of_mem _ hd)) hm h'

end

end ProverAsm.Bus.X64.Flush
