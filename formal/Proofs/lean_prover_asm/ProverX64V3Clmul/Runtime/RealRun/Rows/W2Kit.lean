module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverX64V3Clmul.Runtime.RealRun.Layouts

/-!
# The checks that the open Wave 2 rows share

A premise's name is its key (`run.py premises CONSTANT`). Each helper takes the stop `e` and the key `k`.

- `libStack`: the `S` of `RtPre rt S σ m` where a row has no other value: the C library's stack in the rows' model.
- `dfK`, `rspK`, `rtPreK`, `noWrapK`, `mappedK`, `mappedOffK`, `gotApartK`, `notOwnedK`, `rcAtK`: the first conjuncts of a call's
  precondition (`df`, RSP modulo 16, `RtPre` but the runtime's invariant, `NoWrap`, `Mapped` at a register or at RSP + n, `GotApart`,
  `NotOwned`, `RcAt`).
- `proveFrameK`: `ProveFrame rt S σ m` (`TranscriptAnnounce.lean`), all conjuncts but the three about the runtime's ownership of the frame
  and of the round constants (`σ.own` has none of them by construction of `Stop.σ`).
- `ksFrameK`: `KsAt m.dmem p msg` with `p` the frame word at `ptrO` and `msg` its `lenO`-word many scalars.
- `retIsK`: the return address at RSP is the address of directive `d` of the function placed where `F` is.
- `frameMappedK`: the frame words at the offsets from RSP are mapped.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The `S` of `RtPre rt S σ m` where a row has no other value. -/
def libStackW2 : Nat := 2048

def dfK (e k : String) : Premise := atStop e k dfB fun _ ↦ "df is set"

def rspK (e k : String) (r : Nat) : Premise :=
  atStop e k (fun s ↦ decide ((s.reg .rsp).toNat % 16 = r)) fun s ↦ s!"rsp {s.reg .rsp}"

/-- `RtPre rt S σ m` but the runtime's invariant, `S := libStackW2 - extra`, `σ` as `Stop.σ`. -/
def rtPreK (e k : String) (extra : Nat := 0) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rtPreB c.rcd s (libStackW2 - extra)) s!"rsp {s.reg .rsp}, live: {s.live.isSome}",
        s!"S = {libStackW2 - extra}; {s.σText c.rcd}") }

def noWrapK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  atStop e k (fun s ↦ noWrapB (a s) n) fun s ↦ s!"address {a s}"

def mappedK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  atStop e k (fun s ↦ mappedAtB s (a s) n) fun s ↦ s!"address {a s}"

/-- `Mapped (frameAt m o) n`. -/
def mappedOffK (e k : String) (o n : Nat) : Premise :=
  mappedK e k (fun s ↦ s.reg .rsp + BitVec.ofNat 64 o) n

def gotApartK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (gotApartB (a s) n) s!"address {a s}", "") }

def notOwnedK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ (verdictOf (notOwnedB c.rcd s (a s) n) s!"address {a s}", "") }

def rcAtK (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rcAtB s) "the round constants are not at their label", "") }

/-- The frame words at the offsets from RSP are mapped. -/
def frameMappedK (e k : String) (os : List Nat) : Premise :=
  atStop e k (fun s ↦ os.all fun o ↦ mappedAtB s (s.reg .rsp + BitVec.ofNat 64 o) 8) fun s ↦ s!"rsp {s.reg .rsp}"

/-- The word at `rsp + o`, as a number. -/
def frameWordK (s : Stop) (o : Nat) : Nat := wordVal s (s.reg .rsp + BitVec.ofNat 64 o) 8

/-- `KsAt m.dmem p msg`, `p` the frame word at `ptrO`, `msg` the words there, as many as the frame word at `lenO`. -/
def ksFrameK (e k : String) (ptrO lenO : Nat) : Premise :=
  atStop e k (fun s ↦
      let p := BitVec.ofNat 64 (frameWordK s ptrO)
      ksAtB s p (ksOf s p (frameWordK s lenO))) fun s ↦
    s!"pointer {frameWordK s ptrO}, length {frameWordK s lenO}" 

/-- The return address at RSP is the address of directive `d` of the function placed where `F` is. -/
def retIsK (e k : String) (F : List Directive) (d : Nat) : Premise :=
  atHost e k
    (fun h s ↦ letI : Host := h
      match @placeOf h F with
      | some p => wordAtB s (s.reg .rsp) 8 (Host.addrOf (p + d)).toBitVec.toNat
      | none => false)
    (fun _ s ↦ s!"rsp {s.reg .rsp}")

/-- `ProveFrame rt S σ m` (`TranscriptAnnounce.lean`): RSP modulo 16, `RtPre`, the frame's 2888 bytes mapped and not wrapping and
apart from the GOT slots, the round constants in place. -/
def proveFrameK (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (decide ((s.reg .rsp).toNat % 16 = 0) && rtPreB c.rcd s libStackW2 && noWrapB (s.reg .rsp) 2888 &&
          mappedAtB s (s.reg .rsp) 2888 && gotApartB (s.reg .rsp) 2888 && rcAtB s) s!"rsp {s.reg .rsp}",
        s!"S = {libStackW2}; {s.σText c.rcd}") }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
