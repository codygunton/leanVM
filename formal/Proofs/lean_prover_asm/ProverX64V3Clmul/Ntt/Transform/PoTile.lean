module

public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverX64V3Clmul.Ntt.Transform.TpWindow
public import ProverX64V3Clmul.Ntt.Transform.TpStep
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoSite
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s transpose: its job on the pool, from the cut at 305

`tileSite` is the site: the walk from 305, before `POOL` is read, to the store that opens the dispatch (335); the window
to `drain`'s call (346, the certificate in `TpWindow.lean`); the wait (347 to 366). The site holds the pool in RBX, and
loads the closing bit in the wait. It saves `IN_TASK`'s address at `(%rsp)` and the lock's at `96(%rsp)`. The walk stops
at the slow paths (1696, 1699, 1706, 1713). `tileSite_ok` proves what the proofs ask of a site.

`Call.PoolT.site` proves `PoolSite` from the cut `c305`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def tcCuts : List Nat := [335, 1696, 1699, 1706, 1713]

sym_walk wPubT := run AdditiveNttF64Transform.code jt tcCuts 305 poS

/-- **The site of the transpose.** -/
def tileSite : PubSite where
  vtl := transposeLaneMajorVtableLabel
  env := 176
  tasks := fun c => c.tpTasks
  wr := [(0, 20), (104, 8)]
  start := 305
  opens := 335
  cuts := tcCuts
  nR := .r14
  iR := some .rbx
  regs0 := fun _ _ => True
  rv := []
  regs := fun _ _ => True
  saved := []
  pR := .rbx
  cert := tcCert
  head := tcHead
  fin := tcFin
  out := 19
  known := []
  after := [.rbx]

/-- **The transpose's job**: its environment in the frame, its vtable, a task for each tile. -/
def Call.tlmJob [Kraken.Labels] (c : Call) : Job := tileSite.job c

end

public section

/-- The cut's registers at 305: RSP the frame, RBX `IN_TASK`'s address, R14 the task count. -/
theorem c305_regs : c305.S.reg .rsp = some (.ptr 0 8) ∧ c305.S.reg .rbx = some itS ∧
    c305.S.reg .r14 = some (.var 31) := by
  decide +kernel

/-- The vtable of the transpose's job is one of `transform`'s. -/
theorem tlmVt_mem : (transposeLaneMajorVtableLabel,
    (transformVtables.lookup transposeLaneMajorVtableLabel).getD "") ∈ transformVtables := by
  decide +kernel

/-- The transpose has at most `2 ^ 62` tasks. -/
theorem Pre.tpTasks_le [Kraken.Labels] {c : Call} (hp : Pre c) : c.tpTasks ≤ 2 ^ 62 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, hsN, hN63, -⟩ := hp.pre
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tileSite_ok [Kraken.Labels] : tileSite.Ok where
  env := by decide
  vt := tlmVt_mem
  tasks := fun _ hp => hp.tpTasks_le
  wr := by decide
  slot := ⟨(0, 20), by decide, rfl, by decide⟩
  lock := ⟨_, wPubT, by decide +kernel⟩
  opened := fun _ _ _ _ _ => trivial
  noRd := rfl
  noWr := rfl
  check := tc_check
  fixed := tc_fixed
  pool := ⟨by simp [Open.callee, tileSite], tc_regs.1⟩
  saved := fun _ hr => absurd hr List.not_mem_nil
  regs := fun _ _ _ _ _ => trivial
  known := fun _ _ _ r n hn => by
    have hn : ([] : List (Reg64 × Nat)).lookup r = some n := hn
    cases hn
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel

/-- A byte of the frame from `88` on, but the lock's address at `104`, is in none of the site's words. -/
theorem tile_inWr {B q : BitVec 64} (hnw : NoWrap B 632) (h88 : B.toNat + 88 ≤ q.toNat)
    (h104 : q.toNat < B.toNat + 104 ∨ B.toNat + 112 ≤ q.toNat) : ¬ tileSite.InWr B q := by
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((0 : Nat), (20 : Nat)), (104, 8)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · have hq : InRange (B + BitVec.ofNat 64 0) 20 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 104) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **Directive 305 is a site of the pool's dispatch.** -/
theorem Call.PoolT.site (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it transposeLaneMajorVtableLabel) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    ∃ σ, PoolSite tileSite c it σ s.data := by
  obtain ⟨hN, -, hT⟩ := hA.p
  have hD : c.MemAt Sc it g s.data := hN.mem
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c305.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c305) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c305_regs
  have hsp : reg s.data .rsp = (c305.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ r1
  have hbx : reg s.data .rbx = BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel) := hA.m.regs .rbx _ r2
  have h14 : reg s.data .r14 = g 31 := hA.m.regs .r14 _ r3
  have hi : reg s.data .rbx = it := by
    rw [hbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact hN.tls.trans hD.addr
  have hn : (reg s.data .r14).toNat = c.tpTasks := by
    rw [h14]
    exact hN.tlm.tasks
  refine hD.poolSite tileSite_ok hp hSc hsh hs hv hT (fun p h1 h2 => hA.kept.getRt h1 h2) ?_ hn hi trivial
  show reg s.data .rsp = _
  rw [hsp, b0]
  rfl

end

end

#guard_axioms tileSite_ok
#guard_axioms Call.PoolT.site

end ProverX64V3Clmul.Ntt.Transform
