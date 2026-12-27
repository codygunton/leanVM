module

public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverX64V3Clmul.Ntt.Transform.PoWindow
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoSite
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the first gathered pass's job, from the cut at 619

`passSite` is the site: the walk from 619, before `POOL` is read, to the store that opens the dispatch (648); the window
to `drain`'s call (659, the certificate in `PoWindow.lean`); the wait (660 to 678). The site holds the pool in R14, the
closing bit in RBP, and the pass's layers in R12. The walk stops at the slow paths: `POOL`'s setup (761), a taken lock
(764), a panic in progress (768), the poison byte (1502). `passSite_ok` proves what the proofs ask of a site.

`Call.PoolAt.site` proves `PoolSite` from the cut `c619`, and `Call.PoolAt.to_drain` runs it to `drain`'s entry.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def poCuts : List Nat := [648, 761, 764, 768, 1502]

sym_walk wPub := run AdditiveNttF64Transform.code jt poCuts 619 poS

/-- **The site of the first gathered pass.** -/
def passSite : PubSite where
  vtl := gatheredRunVtableLabel
  env := 216
  tasks := fun c => c.passStep / 8
  wr := [(16, 4), (0, 8)]
  start := 619
  opens := 648
  cuts := poCuts
  nR := .r13
  iR := none
  regs0 := fun c R => (R .r12).toNat = c.passG
  rv := [(.rbp, .lit 9223372036854775808), (.r12, .reg .r12)]
  regs := fun c R => R .rbp = BitVec.ofNat 64 (2 ^ 63) ∧ (R .r12).toNat = c.passG
  saved := [.rbp, .r12]
  pR := .r14
  cert := poCert
  head := poHead
  fin := poFin
  out := 18
  known := [(.rbp, 2 ^ 63)]
  after := [.r14, .r12]

/-- **The first gathered pass's job**: its environment in the frame, its vtable, `step / 8` tasks. -/
def Call.passJob [Kraken.Labels] (c : Call) : Job := passSite.job c

end

public section

/-- The cut's registers at 619: RSP the frame, R12 the pass's layers, R13 the task count. -/
theorem c619_regs : c619.S.reg .rsp = some (.ptr 0 8) ∧ c619.S.reg .r12 = some (.var 83) ∧
    c619.S.reg .r13 = some (.var 87) := by
  decide +kernel

theorem c619_it : (⟨0, 8, 8, .var 81⟩ : Write) ∈ c619.words := by
  decide +kernel

/-- `CLOSED`, as the code writes it. -/
theorem po_bit : BitVec.ofNat 64 9223372036854775808 = BitVec.ofNat 64 (2 ^ 63) := by
  decide

/-- The one register of known value in the wait. -/
theorem pass_known (r : Reg64) : passSite.known.lookup r = if r = .rbp then some (2 ^ 63) else none := by
  cases r <;> rfl

/-- The pass has at most `2 ^ 62` tasks. -/
theorem Pre.passStep_le [Kraken.Labels] {c : Call} (hp : Pre c) : c.passStep / 8 ≤ 2 ^ 62 := by
  obtain ⟨_, _, -, -, -, -, -, hN63, -⟩ := hp.args
  have hpow : c.passStep ≤ 2 ^ 63 := by
    unfold Call.passStep
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem passSite_ok [Kraken.Labels] : passSite.Ok where
  env := by decide
  vt := run_mem
  tasks := fun _ hp => hp.passStep_le
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wPub, by decide +kernel⟩
  opened := fun _ E R h0 h => by
    have h : ∀ y ∈ [(Reg64.rbp, Sym.lit 9223372036854775808), (.r12, .reg .r12)], R y.1 = y.2.eval E := h
    have h1 : R .rbp = BitVec.ofNat 64 9223372036854775808 := h _ List.mem_cons_self
    have h2 : R .r12 = E.regs .r12 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨h1.trans po_bit, ?_⟩
    rw [h2]
    exact h0
  noRd := rfl
  noWr := rfl
  check := po_check
  fixed := po_fixed
  pool := ⟨by simp [Open.callee, passSite], po_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.rbp, .r12] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by simp [Open.callee], 7, by decide, rfl, po_regs.2.1⟩
    · exact ⟨by simp [Open.callee], 12, by decide, rfl, po_regs.2.2⟩
  regs := fun _ R R' hs h => by
    have hs : ∀ r ∈ [Reg64.rbp, .r12], R' r = R r := hs
    have h2 : R' .r12 = R .r12 := hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨(hs _ List.mem_cons_self).trans h.1, ?_⟩
    rw [h2]
    exact h.2
  known := fun _ _ h r n hn => by
    rw [pass_known] at hn
    split at hn
    · rename_i hr
      cases hn
      rw [hr]
      exact h.1
    · cases hn
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := fun o ho => by
    have ho : (none : Option Nat) = some o := ho
    cases ho
  flag := by decide

/-- A byte of the frame from `88` on is in none of the site's words. -/
theorem pass_inWr {B q : BitVec 64} (hnw : NoWrap B 632) (h88 : B.toNat + 88 ≤ q.toNat) : ¬ passSite.InWr B q := by
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((16 : Nat), (4 : Nat)), (0, 8)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · have hq : InRange (B + BitVec.ofNat 64 16) 4 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 0) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **Directive 619 is a site of the pool's dispatch.** -/
theorem Call.PoolAt.site (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    ∃ σ, σ.live = c.σ.live ∧ PoolSite passSite c it c.sc.lines σ s.data := by
  obtain ⟨hN, -, hT⟩ := hA.p
  have hD : c.DAt Sc it g s.data := hN.1
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c619.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c619) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c619_regs
  have hsp : reg s.data .rsp = (c619.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ r1
  have h12 : reg s.data .r12 = g 83 := hA.m.regs .r12 _ r2
  have h13 : reg s.data .r13 = g 87 := hA.m.regs .r13 _ r3
  have hi : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat :=
    po_word (frame_word (B := c619) rfl hA c619_it (x := it) hD.addr)
  have hr : (reg s.data .r12).toNat = c.passG := by
    rw [h12]
    exact hN.2.1
  have hn : (reg s.data .r13).toNat = c.passStep / 8 := by
    rw [h13]
    exact hN.2.2.2.2.1
  refine hD.memAt.poolSite passSite_ok hp hSc hsh hs hs.vt hT (fun p h1 h2 => hA.kept.getRt h1 h2) ?_ hn hi hr
  show reg s.data .rsp = _
  rw [hsp, b0]
  rfl

/-- **From the cut at 619 to `drain`'s entry**, for some state of the runtime. -/
theorem Call.PoolAt.to_drain (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    (hbud : c.rt.budget ≤ S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 648) ∧
      ∃ σ d0, DrainEntry passSite c it k S c.sc.lines σ d0 o (c.poView passSite k S σ.thr o.data)) s := by
  obtain ⟨σ, -, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  exact (h.to_drain hk passSite_ok hp hs hs.vt hS hbud hA.pc).mono fun _ ⟨h1, h2⟩ => ⟨h1, σ, _, h2⟩

end

end

#guard_axioms passSite_ok
#guard_axioms Call.PoolAt.to_drain

end ProverX64V3Clmul.Ntt.Transform
