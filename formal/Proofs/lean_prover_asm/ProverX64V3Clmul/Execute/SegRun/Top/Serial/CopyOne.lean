module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Unroll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): iteration 1's cursors

The walks of the copy from `malloc`'s return (`139`) to `287`, and its `Cps` (`C1`): `C1_ok`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- The copy's directives of its templates. -/
def C1Stops : List Nat := [180, 219, 232, 245, 259, 266, 274, 287]

/-- Before the loop of four: RAX the cursors copied (67). -/
def a1qe : Cut2 :=
  sc 219 ([(.rax, .var 67), (.r10, .var 63), (.r14, .var 64), (.r15, .var 64)] ++ a1R) a1bW

/-- Before the last cursors: RAX the cursors copied (67). -/
def a1t : Cut2 :=
  sc 245 ([(.rax, .var 67), (.r10, .var 63), (.r14, .var 64), (.r15, .var 64)] ++ a1R) a1bW

/-- After the loop by one: RAX its first cursor (81), RCX the cursors copied (77). -/
def a1e : Cut2 :=
  sc 266 ([(.rax, .var 81), (.rcx, .var 77), (.r9, .var 65), (.r10, .var 63), (.r14, .var 64),
      (.r15, .var 64)] ++ a1R) a1bW

/-- The ghosts that no step of the copy changes. -/
def C1Fx (j : Nat) : Bool := decide (j < 66)

/-- No block; the block and the streams do not overlap. -/
def C1nz : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 65) (.var 65)) (.lit 0)
def C1ov : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.bin .add .W64 (.var 63) (.bin .mul .W64 (.bin .add .W64 (.var 64)
      (.bin .mul .W64 (.var 64) (.lit 4))) (.lit 8))) (.ite (.cmp .ult .W64 (.var 65) (.bin .add .W64 (.var 63)
      (.bin .mul .W64 (.bin .add .W64 (.var 64) (.bin .mul .W64 (.var 64) (.lit 4))) (.lit 8)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .add .W64 (.var 63) (.lit 32)) (.ite (.cmp .ult .W64 (.bin .add .W64 (.var 63) (.lit 32))
      (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 64) (.lit 8)))) (.lit 1) (.lit 0)))) (.lit 0)

end

public section

sym_walk wC1m := run code jt C1Stops a1m.i a1m.S
sym_walk wC1v := run code jt C1Stops a1v.i a1v.S
sym_walk wC1qe := run code jt C1Stops a1qe.i a1qe.S
sym_walk wC1q := run code jt C1Stops a1q.i a1q.S
sym_walk wC1t := run code jt C1Stops a1t.i a1t.S
sym_walk wC1o := run code jt C1Stops a1o.i a1o.S
sym_walk wC1e := run code jt C1Stops a1e.i a1e.S
sym_walk wC1u := run code jt C1Stops a1u.i a1u.S

/-- The ghosts, templates and leaves of the copy. -/
@[expose] def C1 : Cps where
  src := 63
  cnt := 64
  b := 65
  v := ⟨70, 71, 66, 67⟩
  ve := 68
  vr := 69
  q := ⟨75, 76, 74, 73⟩
  qe := 72
  ti := 67
  o := ⟨82, 83, 78, 77⟩
  oj := 79
  oe := 80
  oi := 81
  u := ⟨86, 87, 84, 85⟩
  M := a1m
  mret := 4991
  mw := [(0, 48, 56)]
  V := a1v
  QE := a1qe
  Q := a1q
  T := a1t
  O := a1o
  E := a1e
  U := a1u
  J := a1j
  lm :=
    [⟨[(C1nz, true)], wC1m.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4991⟩,
      ⟨[(.not (.cmp .ult .W64 (.var 64) (.lit 17)), true), (C1ov, true), (.not (.cmp .ult .W64 (.var 64) (.lit 5)), true),
        (C1nz, false)], wC1m.S1, .at 180⟩,
      ⟨[(.not (.cmp .ult .W64 (.var 64) (.lit 17)), false), (C1ov, true), (.not (.cmp .ult .W64 (.var 64) (.lit 5)), true),
        (C1nz, false)], wC1m.S2, .at 219⟩,
      ⟨[(C1ov, false), (.not (.cmp .ult .W64 (.var 64) (.lit 5)), true), (C1nz, false)], wC1m.S2, .at 245⟩,
      ⟨[(.not (.cmp .ult .W64 (.var 64) (.lit 5)), false), (C1nz, false)], wC1m.S3, .at 245⟩]
  Sv0 := wC1v.S0
  Sv1 := wC1v.S1
  Sqe := wC1qe.S0
  Sq := wC1q.S0
  St0 := wC1t.S0
  St1 := wC1t.S1
  So := wC1o.S0
  Se0 := wC1e.S0
  Se1 := wC1e.S1
  Su := wC1u.S0
  Su1 := wC1u.S0
  cs := .un .trunc .W32 (.var 64)
  far := false
  stops := C1Stops

/-- **The copy's walks.** -/
theorem C1_ok : C1.Ok C1Fx where
  fsrc := rfl
  fcnt := rfl
  fb := rfl
  m0 := rfl
  mf := by decide +kernel
  off := by decide +kernel
  v2 := ⟨rfl, rfl, by decide, rfl, rfl⟩
  q2 := ⟨rfl, rfl, by decide, rfl, rfl⟩
  o2 := ⟨rfl, rfl, by decide, rfl, rfl⟩
  u2 := ⟨rfl, rfl, by decide, rfl, rfl⟩
  qe0 := ⟨rfl, rfl, rfl, rfl⟩
  t0 := ⟨rfl, rfl, rfl, rfl⟩
  e0 := ⟨rfl, rfl, rfl, rfl⟩
  j0 := ⟨rfl, rfl, rfl, rfl⟩
  hcs := .inl rfl
  wm := wC1m
  lm :=
    List.forall_mem_cons.2 ⟨.stop (by decide +kernel) (.head _),
    List.forall_mem_cons.2 ⟨.v (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
      (.of C1.σmv (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩),
    List.forall_mem_cons.2 ⟨.qe (.tail _ (.tail _ (.tail _ (.head _)))) (.inl (.tail _ (.tail _ (.head _))))
      (.of C1.σmt (by decide +kernel) fun _ ↦ rfl),
    List.forall_mem_cons.2 ⟨.t (.tail _ (.tail _ (.head _))) (.of C1.σmt (by decide +kernel) fun _ ↦ rfl),
    List.forall_mem_cons.2 ⟨.t (.tail _ (.head _)) (.of C1.σmt (by decide +kernel) fun _ ↦ rfl),
    fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩
  wv := wC1v
  wqe := wC1qe
  wq := wC1q
  wt := wC1t
  wo := wC1o
  we := wC1e
  wu := wC1u
  sv0 := by decide +kernel
  sv1 := by decide +kernel
  sq := by decide +kernel
  so := by decide +kernel
  su := by decide +kernel
  su1 := by decide +kernel
  evv := .of C1.σvv (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  evt := .of C1.σvt (by decide +kernel) fun _ ↦ rfl
  evq := .of C1.σvt (by decide +kernel) fun _ ↦ rfl
  eqe := .of C1.σqe (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  eqq := .of C1.σqq (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  eqt := .of C1.σqt (by decide +kernel) fun _ ↦ rfl
  ete := .of C1.σte (by decide +kernel) fun _ ↦ ⟨rfl, rfl⟩
  eto := .of C1.σto (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  eoo := .of C1.σoo (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  eoe := .of C1.σoe (by decide +kernel) fun _ ↦ ⟨rfl, rfl⟩
  eej := .of [] (by decide +kernel) fun _ ↦ trivial
  eeu := .of C1.σeu (by decide +kernel) fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  euu := .of C1.σuu (by decide +kernel) fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  euj := .of [] (by decide +kernel) fun _ ↦ trivial

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
