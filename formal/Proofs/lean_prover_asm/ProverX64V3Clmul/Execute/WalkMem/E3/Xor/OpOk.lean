module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Err
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): `OpOk 0` and `OpOk 1`

The handler (`.LBB484_548`, 3290, both ops' entry of `.LJTI484_2`) runs in two segments:

| segment | from | to |
|---|---|---|
| the entry (`xor_entry`, `err_a`, `err_b`, `err_c`) | `3290` | the body `3342` (`EntSt`, the three cells in range), the error exit, a stop |
| the body (`BodyOk`) | `3342` | `OpPost`: the back edge, the error exit, a stop |

`opOk_xorMul`: the entry, proved here, and the body's obligation make handlers `0` and `1`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (Op maxCells)

@[expose] public section

variable [Host]

/-- **The body's obligation**: from 3342, the three cells `fp + a`, `fp + b`, `fp + c` in range in
R14, R13, R8 (`xor_entry`'s leaf), the machine reaches `OpPost` of the op. -/
def BodyOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L (isXor : Bool) a b cc m (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s L (arithOp isXor a b cc) m →
    st.pc = Host.addrOf (k + 3342) → EntSt c s L m st.data →
    s.r.fp + a < maxCells → s.r.fp + b < maxCells → s.r.fp + cc < maxCells →
    reg st.data .r14 = BitVec.ofNat 64 (s.r.fp + a) →
    reg st.data .r13 = BitVec.ofNat 64 (s.r.fp + b) →
    reg st.data .r8 = BitVec.ofNat 64 (s.r.fp + cc) →
    Eventually (step1 Host.exe) (OpPost c k s L (arithOp isXor a b cc) m) st

/-- The shared handler, from `OpPre` of `arithOp isXor a b cc`. -/
theorem arith_ok {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : BodyOk K rt S)
    (hS : ExecErrorNewAllocSpec rt S) (hbaby : BabyBlocksPos) {k : Nat} (hp : Placed ExecuteMem.code k)
    {c : Ctx} {s : LS} {L : Nat} {isXor : Bool} {a b cc : Nat} {m : MachineData}
    (hK : c.K = K) (hrt : c.rt = rt) (hSS : c.S = S)
    (hpre : OpPre c s L (arithOp isXor a b cc) m) :
    Eventually (step1 Host.exe) (OpPost c k s L (arithOp isXor a b cc) m)
      ⟨m, Host.addrOf (k + 3290)⟩ := by
  subst hrt hSS
  have hf : opsFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) a b cc := by
    cases isXor <;> exact hpre.fields
  exact xor_entry hp hpre hf (fun st hpc hE hge ↦ err_a hp hS hbaby hE hpc hge)
    (fun st hpc hE ha hge ↦ err_b hp hS hbaby hE hpc ha hge)
    (fun st hpc hE ha hb hge ↦ err_c hp hS hbaby hE hpc ha hb hge)
    (fun st hpc hE ha hb hc h14 h13 h8 ↦ hB k hp c s L isXor a b cc m st hK rfl rfl hpre hpc hE
      ha hb hc h14 h13 h8)

/-- **`Xor`'s and `Mul`'s handler meets `OpOk 0` and `OpOk 1`**, from the body's obligation. -/
theorem opOk_xorMul {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : BodyOk K rt S)
    (hS : ExecErrorNewAllocSpec rt S) (hbaby : BabyBlocksPos) : OpOk K rt S 0 ∧ OpOk K rt S 1 := by
  constructor
  · intro k hp c s L op m hK hrt hSS ht hpre
    subst hK hrt hSS
    obtain ⟨a, b, cc, rfl⟩ : ∃ a b cc, op = arithOp true a b cc := by
      cases op <;> simp [opTag] at ht
      exact ⟨_, _, _, rfl⟩
    exact arith_ok hB hS hbaby hp rfl rfl rfl hpre
  · intro k hp c s L op m hK hrt hSS ht hpre
    subst hK hrt hSS
    obtain ⟨a, b, cc, rfl⟩ : ∃ a b cc, op = arithOp false a b cc := by
      cases op <;> simp [opTag] at ht
      exact ⟨_, _, _, rfl⟩
    exact arith_ok hB hS hbaby hp rfl rfl rfl hpre

end

#guard_axioms arith_ok
#guard_axioms opOk_xorMul

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
