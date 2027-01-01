module

public import ProverAsm.Layout.X64.Build.Fences
public import Elf.X64.Sym.Cfg.At2

/-!
# A walk from a cut of a function that is placed but for one directive (x86-64)
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- `walk_then` where the function is placed but for the directive `c`, to which the walk does not come. -/
theorem walk_thenB {code : List Directive} {jt : List (Nat × Nat)} {c : Nat} (hp : PlacedBut c code k) {cuts : List Nat} [F : FenceAt c code jt cuts] {env : Env} {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv)
    (hi : i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) : Eventually (step1 Host.exe) R st :=
  hp.walkFrom hi hw hwf (fun _ hl => mem_of_allOf hret hl) hpc hm fun _ hl => mem_of_allOf cont hl

/-- **A walk from a cut** (`At2.walk`) where the function is placed but for the directive `c`, to which the walk does not come. -/
theorem At2.walkB {code : List Directive} {jt : List (Nat × Nat)} {c : Nat} (hp : PlacedBut c code k) (hA : At2 k m0 fsz Out H A P g st rel)
    {cuts : List Nat} [F : FenceAt c code jt cuts] {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv)
    (hi : A.i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) : Eventually (step1 Host.exe) R st :=
  hp.walkFrom hi hw hA.wf (fun _ hl => mem_of_allOf hret hl) hA.pc hA.m fun _ hl => mem_of_allOf cont hl

end

end

end ProverAsm.Layout.X64.Build
