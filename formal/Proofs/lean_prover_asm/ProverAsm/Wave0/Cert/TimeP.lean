import ProverAsm.Wave0.Cert.FnCmd
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure03

/-! Where the time goes -/
namespace Wave0.Cert
open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
#fn 11 ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code 423584 sz11 [(".LClosure10Closure2Closure03_1" 0 424489), (".LClosure10Closure2Closure03_4" 0 424495), (".LClosure10Closure2Closure03_3" 0 424479), ("_RNvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort22panic_on_ord_violation" 1 49793)]

noncomputable def tR : Rd := win imgTree 423584 (sz11.sum)
noncomputable def lk0 : Label → Option Nat := ovL FnG.refs_11 (fun _ => none)
noncomputable def ae0' : Label → Bool := ovA FnG.refs_11 (fun _ => false)
noncomputable def xt0' : Label → Option Nat := ovX FnG.refs_11 (fun _ => none)
noncomputable def c11 : Program := ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code

noncomputable def onlyDecode : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, off => match P.decodeX64Instr tR off (423584 + off) with
    | .error _ => false
    | .ok (_, len) => force (off + len) fun o => onlyDecode n o
noncomputable def sizes1 : Nat → Nat → Program → Bool
  | n + 1, off, .label _ :: ds => sizes1 n off ds
  | n + 1, off, .instr e :: ds => match P.x64RelaxedTlsSize? tR off e ds with
    | some _ => false
    | none => match P.decodeX64Instr tR off (423584 + off) with
      | .error _ => false
      | .ok (d, len) => x64InstrMatches e d (423584 + off) (423584 + off + len) lk0 ae0' && force (off + len) fun o => sizes1 n o ds
  | _, _, _ => true
noncomputable def relaxed1 : Nat → Nat → Program → Bool
  | n + 1, off, .label _ :: ds => relaxed1 n off ds
  | n + 1, off, .instr e :: ds => match P.x64RelaxedTlsSize? tR off e ds with
    | some _ => false
    | none => callNext ds || force (off + 1) fun o => relaxed1 n o ds
  | _, _, _ => true
#kernel_true tDecode : onlyDecode 100 0
#kernel_true tRelaxed : relaxed1 100 0 c11
#kernel_true tMatch : sizes1 100 0 c11
#kernel_true tAll : (goG tR (fun off => win imgTree (423584 + off) 12) 423584 lk0 ae0' xt0' 100 0 c11).isSome
#kernel_true tKey : Nat.blt 0 (labelKey "_RNvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort22panic_on_ord_violation")
#kernel_true tKey1 : Nat.blt 0 (labelKey ".LClosure10Closure2Closure03_4")
#kernel_true tLoc : (lk0 ".LClosure10Closure2Closure03_4").isSome

open Lean Meta Elab Command Term in
run_cmd do
  let mut i := 0
  for ty in [
    ← `(∀ gL : Label → Option Nat, (goG tR (fun off => win imgTree (423584 + off) 12) 423584 (ovL FnG.refs_11 gL) ae0' xt0' 100 0 c11).isSome = true),
    ← `(∀ gA : Label → Bool, (goG tR (fun off => win imgTree (423584 + off) 12) 423584 lk0 (ovA FnG.refs_11 gA) xt0' 100 0 c11).isSome = true),
    ← `(∀ gX : Label → Option Nat, (goG tR (fun off => win imgTree (423584 + off) 12) 423584 lk0 ae0' (ovX FnG.refs_11 gX) 100 0 c11).isSome = true),
    ← `((goG tR (fun off => win imgTree (423584 + off) 12) 423584 lk0 ae0' xt0' 248 0 c11).isSome = true),
    ← `(pieceG tR (fun off => win imgTree (423584 + off) 12) 423584 lk0 ae0' xt0' c11 0 248 0 sz11.sum (List.take 247 (List.drop 0 sz11)) FnG.l_11_0 = true)] do
    let t ← liftTermElabM do
      let e ← elabType ty
      synthesizeSyntheticMVarsNoPostponing
      kernelRefl (`Wave0.Cert ++ Name.mkSimple s!"tv_{i}") (← instantiateMVars e)
    logInfo m!"kernel: variant {i} {t} ms"
    i := i + 1
end Wave0.Cert
