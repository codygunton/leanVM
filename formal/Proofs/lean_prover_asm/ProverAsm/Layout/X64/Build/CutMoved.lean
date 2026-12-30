module

public import ProverAsm.Layout.X64.Build.Move
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.T.Kit
public import ProverAsm.Contract.Prove.ColdPast
public import ProverAsm.Runtime.X64.DispSite.ColdSite
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# A cut at the moved start

After `POOL`'s setup the machine is at the instruction after the test, in the state `e`. The cut's facts were stated
from the start `m0`; the theorems of a pool that is ready want them from the moved start.

- `At2.rebase`: a cut's facts from another start with the same registers and the same return address: only the memory
before is named anew.
- `cut_moved`: for a cut whose outer memory is everything (`AtT`): the cut `B` after the setup, with `A`'s regions and
words and its own registers `B.regs`
  (the callee-saved ones), from `A` at the test. `C`: the ranges of `A`'s regions that the setup changed. `hsame`: the
  other bytes of the regions keep their values, `hsome`: all are data memory after it.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

variable [Host] {k fsz : Nat} {m0 m1 : MachineData} {Out Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 →
    Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
      {rel rel' : Option (BitVec 64 → Prop)}

/-- **The same cut from another start.** -/
theorem At2.rebase (hA : At2 k m0 fsz Out H A P g st rel) (hr : m1.regs = m0.regs) (hw : word m1.dmem (rspOf m0) = word
    m0.dmem (rspOf m0))
    (hkept : KeptRel rel' m1.dmem st.data.dmem)
    (hframe : SameOutside m1.dmem st.data.dmem fun x ↦ InLim (A.envAt k g st.data) A.dirty x ∨ H g x ∨ Out' x ∨
    Unm m1 x)
    (houter : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → r ∉ A.born →
    ∀ i < n, ¬ Out' (b + BitVec.ofNat 64 i))
    (hborn : ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ i < n,
      Out' (b + BitVec.ofNat 64 i) ∨ m1.dmem.get? (b + BitVec.ofNat 64 i) = none) :
    At2 k m1 fsz Out' H A P g st rel' where
  pc := hA.pc
  fixed := by
    have hsp : rspOf m1 = rspOf m0 := by unfold rspOf; rw [hr]
    exact ⟨fun r ↦ by rw [hr]; exact hA.fixed.regs r, by rw [hsp, hw]; exact hA.fixed.ret, by
        rw [hsp]; exact hA.fixed.base⟩
  wf := hA.wf
  m := hA.m
  kept := hkept
  frame := hframe
  outer := houter
  born := hborn
  p := hA.p

/-- **A cut of the fragment after the setup, from the moved start** (`AtT`). -/
theorem cut_moved (hA : T.AtT k m0 A P g st) (hr : m1.regs = m0.regs) (hw : word m1.dmem (rspOf m0) = word m0.dmem
    (rspOf m0))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hbo : B.born = A.born) (hlb : B.labels = A.labels)
    (hal : B.aliases = A.aliases)
    (hbd : B.bounds = A.bounds) (hvr : B.vregs = []) (hwo : B.words = A.words) {C : List (Nat × Nat × Nat)}
    (hok : moveOk A C = true)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval
    (B.envAt k g st'.data))
    (hsame : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      (∀ c ∈ C, c.1 = r → ¬ (c.2.1 ≤ i ∧ i < c.2.2)) → st'.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get?
          (b + BitVec.ofNat 64 i))
    (hsome : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
    ∀ i < n, (st'.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hP : P' g st'.data) : T.AtT k m1 B P' g st' := by
  have h := hA.move (P' := P') hrs hro hbo hlb hal hbd hvr hwo hok hpc hregs hsame hsome (KeptOff.rel fun _ hn _ ↦
      absurd trivial hn)
    (fun _ hn ↦ absurd (.inr (.inr (.inl trivial))) hn) hP
  exact At2.rebase h hr hw (KeptOff.rel fun _ hn _ ↦ absurd trivial hn) (fun _ hn ↦ absurd (.inr (.inr (.inl trivial)))
      hn) h.outer fun _ _ _ _ _ _ _ ↦ .inl trivial

/-! ## The setup and the regions of a cut -/

variable {rt : Runtime} {S Si off n : Nat} {σ0 σ σ' : RtState} {tb p wp : BitVec 64} {line : BitVec 64 × Nat}
    {m e : MachineData} {q : BitVec 64}

/-- **A byte that neither the setup's call nor the setup changes**, from the test's state `d` to `e`: data memory at the
test, not the runtime's, not in the 16 bytes below the frame, off the setup's stack, `POOL` and std's statics. -/
theorem setup_same {d : MachineData} {F : BitVec 64} (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (hk : Kept d.dmem m.dmem)
    (hs : SameOutside d.dmem m.dmem (InRange (F - 16#64) 16)) (hm : (d.dmem.get? q).isSome) (ho : ¬ σ.own q)
    (h1 : ¬ InRange (F - 16#64) 16 q)
    (h2 : ¬ scratchRet m Si q) (h3 : ∀ o ∈ Obj.static (poolLabel, 16) :: spawnObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q)
    :
    e.dmem.get? q = d.dmem.get? q :=
  (su.kept.same q (hk q hm) ho h2 h3).trans (hs q h1)

/-- It is data memory after the setup, whatever its value. -/
theorem setup_some {d : MachineData} (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e) (hk : Kept d.dmem m.dmem)
    (hm : (d.dmem.get? q).isSome)
    (ho : ¬ σ.own q) : (e.dmem.get? q).isSome := su.kept.kept q (hk q hm) ho

end

#guard_axioms At2.rebase
#guard_axioms cut_moved
#guard_axioms setup_same

end ProverAsm.Layout.X64.Build
