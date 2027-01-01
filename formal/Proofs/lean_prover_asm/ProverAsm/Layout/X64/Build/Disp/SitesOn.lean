module

public import ProverAsm.Layout.X64.Build.Disp.Sites
public import ProverAsm.Layout.X64.Build.Disp.Site3
public import ProverAsm.Layout.X64.Build.Disp.Cold
public import ProverAsm.Runtime.X64.DispSite.On
import ProverAsm.Witness.ImageSplit
import ProverAsm.Heavy

/-!
# The build's dispatches from 1856 on, in a code with another directive at the stretch's end (x86-64)

The checks of the sites D3 (to 2009), D4 and D5 (to 2656) hold whatever the directive at the end is (`d`): the checkers do not read it. The kernel evaluates them with `d` a variable.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

private theorem site3_on_pub : (fun d ↦ ((site3At 1892).on (List.set code 2010 d)).pubOk) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_opn : (fun d ↦ Open.check (site3At 1892).cert ((site3At 1892).on (List.set code 2010 d)).fins (List.set code 2010 d) ((site3At 1892).on (List.set code 2010 d)).hd 60 (site3At 1892).openI (Open.openSt (site3At 1892).pR [] (site3At 1892).cert)) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_fixed : (fun d ↦ ((site3At 1892).on (List.set code 2010 d)).fins.fixed (site3At 1892).cert) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_fin : (fun d ↦ ((site3At 1892).on (List.set code 2010 d)).finOk) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_chk : (fun d ↦ Quiet.check (site3At 1892).pR (site3At 1892).slots ((site3At 1892).on (List.set code 2010 d)).wcode (site3At 1892).out (Quiet.start (site3At 1892).kn)) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_wait : (fun d ↦ ((site3At 1892).on (List.set code 2010 d)).waitOk) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_last : (fun d ↦ Quiet.isInstr ((site3At 1892).on (List.set code 2010 d)).wcode[(site3At 1892).out - 1]?) = fun _ ↦ true := by kernel_rfl

private theorem site3_on_rel : (fun d ↦ ((site3At 1892).on (List.set code 2010 d)).relOk) = fun _ ↦ true := by kernel_rfl

theorem site3_on (d : Directive) : ((site3At 1892).on (List.set code 2010 d)).Ok :=
  site3_ok.toOk.on (congrFun site3_on_pub d) (congrFun site3_on_opn d) (congrFun site3_on_fixed d) (congrFun site3_on_fin d) (congrFun site3_on_chk d) (congrFun site3_on_wait d) (congrFun site3_on_last d) (congrFun site3_on_rel d)

private theorem site3c_on_pub : (fun d ↦ ((site3At 1895).on (List.set code 2010 d)).pubOk) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_opn : (fun d ↦ Open.check (site3At 1895).cert ((site3At 1895).on (List.set code 2010 d)).fins (List.set code 2010 d) ((site3At 1895).on (List.set code 2010 d)).hd 60 (site3At 1895).openI (Open.openSt (site3At 1895).pR [] (site3At 1895).cert)) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_fixed : (fun d ↦ ((site3At 1895).on (List.set code 2010 d)).fins.fixed (site3At 1895).cert) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_fin : (fun d ↦ ((site3At 1895).on (List.set code 2010 d)).finOk) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_chk : (fun d ↦ Quiet.check (site3At 1895).pR (site3At 1895).slots ((site3At 1895).on (List.set code 2010 d)).wcode (site3At 1895).out (Quiet.start (site3At 1895).kn)) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_wait : (fun d ↦ ((site3At 1895).on (List.set code 2010 d)).waitOk) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_last : (fun d ↦ Quiet.isInstr ((site3At 1895).on (List.set code 2010 d)).wcode[(site3At 1895).out - 1]?) = fun _ ↦ true := by kernel_rfl

private theorem site3c_on_rel : (fun d ↦ ((site3At 1895).on (List.set code 2010 d)).relOk) = fun _ ↦ true := by kernel_rfl

theorem site3c_on (d : Directive) : ((site3At 1895).on (List.set code 2010 d)).Ok :=
  site3c_ok.toOk.on (congrFun site3c_on_pub d) (congrFun site3c_on_opn d) (congrFun site3c_on_fixed d) (congrFun site3c_on_fin d) (congrFun site3c_on_chk d) (congrFun site3c_on_wait d) (congrFun site3c_on_last d) (congrFun site3c_on_rel d)

private theorem site4_on_pub : (fun d ↦ ((site4).on (List.set code 2656 d)).pubOk) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_opn : (fun d ↦ Open.check (site4).cert ((site4).on (List.set code 2656 d)).fins (List.set code 2656 d) ((site4).on (List.set code 2656 d)).hd 60 (site4).openI (Open.openSt (site4).pR [] (site4).cert)) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_fixed : (fun d ↦ ((site4).on (List.set code 2656 d)).fins.fixed (site4).cert) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_fin : (fun d ↦ ((site4).on (List.set code 2656 d)).finOk) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_chk : (fun d ↦ Quiet.check (site4).pR (site4).slots ((site4).on (List.set code 2656 d)).wcode (site4).out (Quiet.start (site4).kn)) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_wait : (fun d ↦ ((site4).on (List.set code 2656 d)).waitOk) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_last : (fun d ↦ Quiet.isInstr ((site4).on (List.set code 2656 d)).wcode[(site4).out - 1]?) = fun _ ↦ true := by kernel_rfl

private theorem site4_on_rel : (fun d ↦ ((site4).on (List.set code 2656 d)).relOk) = fun _ ↦ true := by kernel_rfl

theorem site4_on (d : Directive) : ((site4).on (List.set code 2656 d)).Ok :=
  site4_ok.toOk.on (congrFun site4_on_pub d) (congrFun site4_on_opn d) (congrFun site4_on_fixed d) (congrFun site4_on_fin d) (congrFun site4_on_chk d) (congrFun site4_on_wait d) (congrFun site4_on_last d) (congrFun site4_on_rel d)

private theorem site5_on_pub : (fun d ↦ ((site5).on (List.set code 2656 d)).pubOk) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_opn : (fun d ↦ Open.check (site5).cert ((site5).on (List.set code 2656 d)).fins (List.set code 2656 d) ((site5).on (List.set code 2656 d)).hd 60 (site5).openI (Open.openSt (site5).pR [] (site5).cert)) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_fixed : (fun d ↦ ((site5).on (List.set code 2656 d)).fins.fixed (site5).cert) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_fin : (fun d ↦ ((site5).on (List.set code 2656 d)).finOk) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_chk : (fun d ↦ Quiet.check (site5).pR (site5).slots ((site5).on (List.set code 2656 d)).wcode (site5).out (Quiet.start (site5).kn)) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_wait : (fun d ↦ ((site5).on (List.set code 2656 d)).waitOk) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_last : (fun d ↦ Quiet.isInstr ((site5).on (List.set code 2656 d)).wcode[(site5).out - 1]?) = fun _ ↦ true := by kernel_rfl

private theorem site5_on_rel : (fun d ↦ ((site5).on (List.set code 2656 d)).relOk) = fun _ ↦ true := by kernel_rfl

theorem site5_on (d : Directive) : ((site5).on (List.set code 2656 d)).Ok :=
  site5_ok.toOk.on (congrFun site5_on_pub d) (congrFun site5_on_opn d) (congrFun site5_on_fixed d) (congrFun site5_on_fin d) (congrFun site5_on_chk d) (congrFun site5_on_wait d) (congrFun site5_on_last d) (congrFun site5_on_rel d)

end

end ProverAsm.Layout.X64.Build.Disp

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site3_on
#guard_axioms ProverAsm.Layout.X64.Build.Disp.site3c_on
#guard_axioms ProverAsm.Layout.X64.Build.Disp.site4_on
#guard_axioms ProverAsm.Layout.X64.Build.Disp.site5_on
