module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Unroll
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): iteration 2's cursors

The walks of the copy from `malloc`'s return (`392`) to `549`, and its `Cps` (`C2`): `C2_ok`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- The copy's directives of its templates. -/
def C2Stops : List Nat := [437, 476, 490, 503, 517, 524, 534, 549]

/-- Before the loop of four: RAX the cursors copied (113). -/
def a2qe : Cut2 :=
  sc 476 ([(.rax, .var 113), (.r13, .var 107), (.r15, .var 108)] ++ a2R) a2bW

/-- Before the last cursors: RAX the cursors copied (113). -/
def a2t : Cut2 :=
  sc 503 ([(.rax, .var 113), (.r13, .var 107), (.r15, .var 108)] ++ a2R) a2bW

/-- After the loop by one: RAX its first cursor (121), RCX the cursors copied (122). -/
def a2e : Cut2 :=
  sc 524 ([(.rax, .var 121), (.rcx, .var 122), (.r13, .var 107), (.r15, .var 108)] ++ a2R) a2bW

/-- The ghosts that no step of the copy changes. -/
def C2Fx (j : Nat) : Bool := decide (j < 110)

/-- No block; the block and the streams do not overlap. -/
def C2nz : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 109) (.var 109)) (.lit 0)
def C2ov : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.bin .add .W64 (.var 107) (.bin .mul .W64 (.bin .add .W64 (.var 108)
      (.bin .mul .W64 (.var 108) (.lit 4))) (.lit 8))) (.ite (.cmp .ult .W64 (.var 109) (.bin .add .W64 (.var 107)
      (.bin .mul .W64 (.bin .add .W64 (.var 108) (.bin .mul .W64 (.var 108) (.lit 4))) (.lit 8)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .add .W64 (.var 107) (.lit 32)) (.ite (.cmp .ult .W64 (.bin .add .W64 (.var 107) (.lit 32))
      (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 108) (.lit 8)))) (.lit 1) (.lit 0)))) (.lit 0)

end

public section

sym_walk wC2m := run code jt C2Stops a2m.i a2m.S
sym_walk wC2v := run code jt C2Stops a2v.i a2v.S
sym_walk wC2qe := run code jt C2Stops a2qe.i a2qe.S
sym_walk wC2q := run code jt C2Stops a2q.i a2q.S
sym_walk wC2t := run code jt C2Stops a2t.i a2t.S
sym_walk wC2o := run code jt C2Stops a2o.i a2o.S
sym_walk wC2e := run code jt C2Stops a2e.i a2e.S
sym_walk wC2u := run code jt C2Stops a2u.i a2u.S

/-- The ghosts, templates and leaves of the copy. -/
@[expose] def C2 : Cps where
  src := 107
  cnt := 108
  b := 109
  v := ⟨114, 115, 112, 113⟩
  ve := 110
  vr := 111
  q := ⟨119, 120, 118, 117⟩
  qe := 116
  ti := 113
  o := ⟨126, 127, 123, 122⟩
  oj := 124
  oe := 125
  oi := 121
  u := ⟨130, 131, 128, 129⟩
  M := a2m
  mret := 5000
  mw := [(0, 152, 160)]
  V := a2v
  QE := a2qe
  Q := a2q
  T := a2t
  O := a2o
  E := a2e
  U := a2u
  J := a2j
  lm :=
    [⟨[(C2nz, true)], wC2m.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 5000⟩,
      ⟨[(.cmp .ult .W64 (.var 108) (.lit 5), true), (C2nz, false)], wC2m.S1, .at 503⟩,
      ⟨[(.not (.cmp .ult .W64 (.var 108) (.lit 17)), true), (C2ov, true), (.cmp .ult .W64 (.var 108) (.lit 5), false),
        (C2nz, false)], wC2m.S2, .at 437⟩,
      ⟨[(.not (.cmp .ult .W64 (.var 108) (.lit 17)), false), (C2ov, true), (.cmp .ult .W64 (.var 108) (.lit 5), false),
        (C2nz, false)], wC2m.S3, .at 476⟩,
      ⟨[(C2ov, false), (.cmp .ult .W64 (.var 108) (.lit 5), false), (C2nz, false)], wC2m.S3, .at 503⟩]
  Sv0 := wC2v.S0
  Sv1 := wC2v.S1
  Sqe := wC2qe.S0
  Sq := wC2q.S0
  St0 := wC2t.S0
  St1 := wC2t.S1
  So := wC2o.S0
  Se0 := wC2e.S0
  Se1 := wC2e.S1
  Su := wC2u.S0
  Su1 := wC2u.S1
  cs := .var 108
  far := true
  stops := C2Stops

/-- **The copy's walks.** -/
theorem C2_ok : C2.Ok C2Fx where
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
  hcs := .inr rfl
  wm := wC2m
  lm :=
    List.forall_mem_cons.2 ⟨.stop (by decide +kernel) (.head _),
    List.forall_mem_cons.2 ⟨.t (.tail _ (.head _)) (.of C2.σmt (by decide +kernel) fun _ ↦ rfl),
    List.forall_mem_cons.2 ⟨.v (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
      (.of C2.σmv (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩),
    List.forall_mem_cons.2 ⟨.qe (.tail _ (.tail _ (.tail _ (.head _)))) (.inr (.tail _ (.tail _ (.head _))))
      (.of C2.σmt (by decide +kernel) fun _ ↦ rfl),
    List.forall_mem_cons.2 ⟨.t (.tail _ (.tail _ (.head _))) (.of C2.σmt (by decide +kernel) fun _ ↦ rfl),
    fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩
  wv := wC2v
  wqe := wC2qe
  wq := wC2q
  wt := wC2t
  wo := wC2o
  we := wC2e
  wu := wC2u
  sv0 := by decide +kernel
  sv1 := by decide +kernel
  sq := by decide +kernel
  so := by decide +kernel
  su := by decide +kernel
  su1 := by decide +kernel
  evv := .of C2.σvv (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  evt := .of C2.σvt (by decide +kernel) fun _ ↦ rfl
  evq := .of C2.σvt (by decide +kernel) fun _ ↦ rfl
  eqe := .of C2.σqe (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  eqq := .of C2.σqq (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  eqt := .of C2.σqt (by decide +kernel) fun _ ↦ rfl
  ete := .of C2.σte (by decide +kernel) fun _ ↦ ⟨rfl, rfl⟩
  eto := .of C2.σto (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  eoo := .of C2.σoo (by decide +kernel) fun _ ↦ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  eoe := .of C2.σoe (by decide +kernel) fun _ ↦ ⟨rfl, rfl⟩
  eej := .of [] (by decide +kernel) fun _ ↦ trivial
  eeu := .of C2.σeu (by decide +kernel) fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  euu := .of C2.σuu (by decide +kernel) fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  euj := .of [] (by decide +kernel) fun _ ↦ trivial

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
