module

public import ProverX64V3Clmul.Ntt.Gathered.Arith
public import ProverX64V3Clmul.Ntt.Gathered.Walks
import all ProverX64V3Clmul.Ntt.Gathered.Walks

/-!
# `GatheredPass::run`'s task closure: from a transformed group to its drain

After each `run_layers` the code tests the stream flag, then divides the buffer's length: by a row's words and the row's
by a piece's (plain), or its lines by a row's (streamed), each `div` of `32` or `64` bits. The five sites (`c281`,
`c565`, `c610`, `c1178`, `c1203`) are the same code up to its registers: `Site` holds a site's walks, `Ok.site` proves
them at once, to the head of the plain drain or of the streamed one.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunClosure0

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

@[expose] public section

/-- The stream flag's test. -/
def cS : SBool := .cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 34)) (.lit 0)
/-- A word of the pass is zero. -/
def cZ (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 4 o 8) (.load 4 o 8)) (.lit 0)
/-- Two operands are below `2^32`. -/
def c32 (a : Sym) (o : Nat) : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 a (.load 4 o 8)) (.lit 32)) (.lit 0)
/-- A row's lines. -/
def lnS : Sym := .bin .shr .W64 (.load 4 144 8) (.lit 3)
/-- Two line counts are below `2^32`. -/
def cL (v : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.var v) lnS) (.lit 2305843004918726656)) (.lit 0)
/-- Fewer words are left than a chunk `b` has. -/
def cJa (b : Sym) (v : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 b (.bin .sub .W64 (.var v) (.var 91))))
    (.not (.cmp .eq .W64 b (.bin .sub .W64 (.var v) (.var 91))))
/-- A piece fits a row. -/
def cPc : SBool :=
  .or (.cmp .ult .W64 (.load 4 176 8) (.bin .sub .W64 (.load 4 144 8) (.var 93)))
    (.cmp .eq .W64 (.load 4 176 8) (.bin .sub .W64 (.load 4 144 8) (.var 93)))

/-- The registers at a division: RAX the dividend, RDX zero, `r` the divisor. -/
def divB (S : SState) (w : Width) (r : Reg64) (a b : Sym) : Bool :=
  S.reg .rax == some (match w with | .W32 => .un .trunc .W32 a | _ => a) && S.reg .rdx == some (.lit 0) &&
    S.reg r == some b

/-- The second division and the walk after it: from the state `T`, at directive `q`. -/
structure Div2 (A Bp : Cut2) (σp : List (Nat × Sym)) (T : SState) (w : Width) (rp : Reg64) (q : Nat) where
  S0 : SState
  S1 : SState
  e : Nat
  d : divB T w rp (.load 4 144 8) (.load 4 176 8) = true
  c : RunClosure0.code[q]? = some (divDir w rp)
  w : run RunClosure0.code jt cuts (q + 1) (afterDiv 92 93 T) =
    some [⟨[(cPc, true)], S0, .at Bp.i⟩, ⟨[(cPc, false)], S1, .at e⟩]
  ok : edgeB σp A Bp Bp.i S0 = true

/-- The plain drain's first division and the walks after it. -/
structure Div1 (A Bp : Cut2) (σp : List (Nat × Sym)) (tot : Nat) (T : SState) (w : Width) (rw rp : Reg64) (p : Nat)
  where
  S0 : SState
  S1 : SState
  S2 : SState
  S3 : SState
  e0 : Nat
  e1 : Nat
  q0 : Nat
  q1 : Nat
  d : divB T w rw (.var tot) (.load 4 144 8) = true
  c : RunClosure0.code[p]? = some (divDir w rw)
  w : run RunClosure0.code jt cuts (p + 1) (afterDiv 90 91 T) = some
    [⟨[(cJa (.load 4 144 8) tot, true)], S0, .at e0⟩,
      ⟨[(cZ 176, true), (cJa (.load 4 144 8) tot, false)], S1, .at e1⟩,
      ⟨[(c32 (.load 4 144 8) 176, true), (cZ 176, false), (cJa (.load 4 144 8) tot, false)], S2, .stuck q0⟩,
      ⟨[(c32 (.load 4 144 8) 176, false), (cZ 176, false), (cJa (.load 4 144 8) tot, false)], S3, .stuck q1⟩]
  d0 : Div2 A Bp σp S2 .W32 rp q0
  d1 : Div2 A Bp σp S3 .W64 rp q1

/-- The streamed drain's division and the walk after it. -/
structure DivL (A Bs : Cut2) (σs : List (Nat × Sym)) (lns : Nat) (T : SState) (w : Width) (p : Nat) where
  S0 : SState
  S1 : SState
  e : Nat
  d : divB T w .rcx (.var lns) lnS = true
  c : RunClosure0.code[p]? = some (divDir w .rcx)
  w : run RunClosure0.code jt cuts (p + 1) (afterDiv 90 91 T) = some
    [⟨[(cJa lnS lns, true)], S0, .at e⟩, ⟨[(cJa lnS lns, false)], S1, .at Bs.i⟩]
  ok : edgeB σs A Bs Bs.i S1 = true

/-- **A site**: its cut `A`, the drains' heads `Bp`, `Bs` with their ghosts, the ghosts of the buffer's length `tot`, of
its check `chk` and of its lines `lns`, the registers of a row's words and of a piece's; its walks. -/
structure Site (A Bp Bs : Cut2) (σp σs : List (Nat × Sym)) (tot chk lns : Nat) (rw rp : Reg64) where
  S0 : SState
  S1 : SState
  S2 : SState
  S3 : SState
  S4 : SState
  S5 : SState
  S6 : SState
  e0 : Nat
  e1 : Nat
  e2 : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  free : (A.rs == rsG && [90, 91, 92, 93].all (fun j ↦ stFree (some j) A.S)) = true
  w : run RunClosure0.code jt cuts A.i A.S = some
    [⟨[(cZ 144, true), (cS, true)], S0, .at e0⟩,
      ⟨[(c32 (.var tot) 144, true), (cZ 144, false), (cS, true)], S1, .stuck p0⟩,
      ⟨[(c32 (.var tot) 144, false), (cZ 144, false), (cS, true)], S2, .stuck p1⟩,
      ⟨[(.not (.cmp .eq .W64 (.var chk) (.lit 0)), true), (cS, false)], S3, .at e1⟩,
      ⟨[(.cmp .eq .W64 lnS (.lit 0), true), (.not (.cmp .eq .W64 (.var chk) (.lit 0)), false), (cS, false)], S4,
        .at e2⟩,
      ⟨[(cL lns, true), (.cmp .eq .W64 lnS (.lit 0), false), (.not (.cmp .eq .W64 (.var chk) (.lit 0)), false),
        (cS, false)], S5, .stuck p2⟩,
      ⟨[(cL lns, false), (.cmp .eq .W64 lnS (.lit 0), false), (.not (.cmp .eq .W64 (.var chk) (.lit 0)), false),
        (cS, false)], S6, .stuck p3⟩]
  da : Div1 A Bp σp tot S1 .W32 rw rp p0
  db : Div1 A Bp σp tot S2 .W64 rw rp p1
  ds : DivL A Bs σs lns S5 .W32 p2
  dt : DivL A Bs σs lns S6 .W64 p3

/-! The registers at each site's divisions. The walks' states are in `Walks`' private part (`import all`), so these are
theorems before the sites' definitions. -/

theorem w281a_d : divB w281.S1 .W32 .rsi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w281a0_d : divB w281a.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w281a1_d : divB w281a.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w281b_d : divB w281.S2 .W64 .rsi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w281b0_d : divB w281b.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w281b1_d : divB w281b.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w281s_d : divB w281.S5 .W32 .rcx (.var 36) lnS = true := by decide +kernel
theorem w281t_d : divB w281.S6 .W64 .rcx (.var 36) lnS = true := by decide +kernel

theorem w565a_d : divB w565.S1 .W32 .rsi (.var 31) (.load 4 144 8) = true := by decide +kernel
theorem w565a0_d : divB w565a.S2 .W32 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w565a1_d : divB w565a.S3 .W64 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w565b_d : divB w565.S2 .W64 .rsi (.var 31) (.load 4 144 8) = true := by decide +kernel
theorem w565b0_d : divB w565b.S2 .W32 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w565b1_d : divB w565b.S3 .W64 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w565s_d : divB w565.S5 .W32 .rcx (.var 38) lnS = true := by decide +kernel
theorem w565t_d : divB w565.S6 .W64 .rcx (.var 38) lnS = true := by decide +kernel

theorem w610a_d : divB w610.S1 .W32 .rsi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w610a0_d : divB w610a.S2 .W32 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w610a1_d : divB w610a.S3 .W64 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w610b_d : divB w610.S2 .W64 .rsi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w610b0_d : divB w610b.S2 .W32 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w610b1_d : divB w610b.S3 .W64 .r14 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w610s_d : divB w610.S5 .W32 .rcx (.var 36) lnS = true := by decide +kernel
theorem w610t_d : divB w610.S6 .W64 .rcx (.var 36) lnS = true := by decide +kernel

theorem w1178a_d : divB w1178.S1 .W32 .rdi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w1178a0_d : divB w1178a.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1178a1_d : divB w1178a.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1178b_d : divB w1178.S2 .W64 .rdi (.var 30) (.load 4 144 8) = true := by decide +kernel
theorem w1178b0_d : divB w1178b.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1178b1_d : divB w1178b.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1178s_d : divB w1178.S5 .W32 .rcx (.var 36) lnS = true := by decide +kernel
theorem w1178t_d : divB w1178.S6 .W64 .rcx (.var 36) lnS = true := by decide +kernel

theorem w1203a_d : divB w1203.S1 .W32 .r8 (.var 31) (.load 4 144 8) = true := by decide +kernel
theorem w1203a0_d : divB w1203a.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1203a1_d : divB w1203a.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1203b_d : divB w1203.S2 .W64 .r8 (.var 31) (.load 4 144 8) = true := by decide +kernel
theorem w1203b0_d : divB w1203b.S2 .W32 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1203b1_d : divB w1203b.S3 .W64 .r12 (.load 4 144 8) (.load 4 176 8) = true := by decide +kernel
theorem w1203s_d : divB w1203.S5 .W32 .rcx (.var 38) lnS = true := by decide +kernel
theorem w1203t_d : divB w1203.S6 .W64 .rcx (.var 38) lnS = true := by decide +kernel

/-- A second division: the states after it, its walk, the edge and the registers at it. -/
local macro "d2 " s0:term ", " s1:term ", " w:term ", " ok:term ", " d:term : term =>
  `({ S0 := $s0, S1 := $s1, e := _, d := $d, c := by decide +kernel, w := $w, ok := $ok })

def site281 : Site c281 c431 c364 σ281p σ281s 30 35 36 .rsi .r12 where
  S0 := _
  S1 := _
  S2 := _
  S3 := _
  S4 := _
  S5 := _
  S6 := _
  e0 := _
  e1 := _
  e2 := _
  p0 := _
  p1 := _
  p2 := _
  p3 := _
  w := w281
  free := by decide +kernel
  da := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w281a, d := w281a_d, c := by decide +kernel
          d0 := d2 _, _, w281a0, w281a0_e, w281a0_d
          d1 := d2 _, _, w281a1, w281a1_e, w281a1_d }
  db := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w281b, d := w281b_d, c := by decide +kernel
          d0 := d2 _, _, w281b0, w281b0_e, w281b0_d
          d1 := d2 _, _, w281b1, w281b1_e, w281b1_d }
  ds := { S0 := _, S1 := _, e := _, w := w281s, d := w281s_d, c := by decide +kernel, ok := w281s_e }
  dt := { S0 := _, S1 := _, e := _, w := w281t, d := w281t_d, c := by decide +kernel, ok := w281t_e }

def site565 : Site c565 c841 c730 σ565p σ565s 31 37 38 .rsi .r14 where
  S0 := _
  S1 := _
  S2 := _
  S3 := _
  S4 := _
  S5 := _
  S6 := _
  e0 := _
  e1 := _
  e2 := _
  p0 := _
  p1 := _
  p2 := _
  p3 := _
  w := w565
  free := by decide +kernel
  da := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w565a, d := w565a_d, c := by decide +kernel
          d0 := d2 _, _, w565a0, w565a0_e, w565a0_d
          d1 := d2 _, _, w565a1, w565a1_e, w565a1_d }
  db := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w565b, d := w565b_d, c := by decide +kernel
          d0 := d2 _, _, w565b0, w565b0_e, w565b0_d
          d1 := d2 _, _, w565b1, w565b1_e, w565b1_d }
  ds := { S0 := _, S1 := _, e := _, w := w565s, d := w565s_d, c := by decide +kernel, ok := w565s_e }
  dt := { S0 := _, S1 := _, e := _, w := w565t, d := w565t_d, c := by decide +kernel, ok := w565t_e }

def site610 : Site c610 c905 c776 σ610p σ610s 30 35 36 .rsi .r14 where
  S0 := _
  S1 := _
  S2 := _
  S3 := _
  S4 := _
  S5 := _
  S6 := _
  e0 := _
  e1 := _
  e2 := _
  p0 := _
  p1 := _
  p2 := _
  p3 := _
  w := w610
  free := by decide +kernel
  da := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w610a, d := w610a_d, c := by decide +kernel
          d0 := d2 _, _, w610a0, w610a0_e, w610a0_d
          d1 := d2 _, _, w610a1, w610a1_e, w610a1_d }
  db := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w610b, d := w610b_d, c := by decide +kernel
          d0 := d2 _, _, w610b0, w610b0_e, w610b0_d
          d1 := d2 _, _, w610b1, w610b1_e, w610b1_d }
  ds := { S0 := _, S1 := _, e := _, w := w610s, d := w610s_d, c := by decide +kernel, ok := w610s_e }
  dt := { S0 := _, S1 := _, e := _, w := w610t, d := w610t_d, c := by decide +kernel, ok := w610t_e }

def site1178 : Site c1178 c1427 c1319 σ1178p σ1178s 30 35 36 .rdi .r12 where
  S0 := _
  S1 := _
  S2 := _
  S3 := _
  S4 := _
  S5 := _
  S6 := _
  e0 := _
  e1 := _
  e2 := _
  p0 := _
  p1 := _
  p2 := _
  p3 := _
  w := w1178
  free := by decide +kernel
  da := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w1178a, d := w1178a_d, c := by decide +kernel
          d0 := d2 _, _, w1178a0, w1178a0_e, w1178a0_d
          d1 := d2 _, _, w1178a1, w1178a1_e, w1178a1_d }
  db := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w1178b, d := w1178b_d, c := by decide +kernel
          d0 := d2 _, _, w1178b0, w1178b0_e, w1178b0_d
          d1 := d2 _, _, w1178b1, w1178b1_e, w1178b1_d }
  ds := { S0 := _, S1 := _, e := _, w := w1178s, d := w1178s_d, c := by decide +kernel, ok := w1178s_e }
  dt := { S0 := _, S1 := _, e := _, w := w1178t, d := w1178t_d, c := by decide +kernel, ok := w1178t_e }

def site1203 : Site c1203 c1488 c1365 σ1203p σ1203s 31 37 38 .r8 .r12 where
  S0 := _
  S1 := _
  S2 := _
  S3 := _
  S4 := _
  S5 := _
  S6 := _
  e0 := _
  e1 := _
  e2 := _
  p0 := _
  p1 := _
  p2 := _
  p3 := _
  w := w1203
  free := by decide +kernel
  da := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w1203a, d := w1203a_d, c := by decide +kernel
          d0 := d2 _, _, w1203a0, w1203a0_e, w1203a0_d
          d1 := d2 _, _, w1203a1, w1203a1_e, w1203a1_d }
  db := { S0 := _, S1 := _, S2 := _, S3 := _, e0 := _, e1 := _, q0 := _, q1 := _
          w := w1203b, d := w1203b_d, c := by decide +kernel
          d0 := d2 _, _, w1203b0, w1203b0_e, w1203b0_d
          d1 := d2 _, _, w1203b1, w1203b1_e, w1203b1_d }
  ds := { S0 := _, S1 := _, e := _, w := w1203s, d := w1203s_d, c := by decide +kernel, ok := w1203s_e }
  dt := { S0 := _, S1 := _, e := _, w := w1203t, d := w1203t_d, c := by decide +kernel, ok := w1203t_e }

namespace GArgs

variable (x : GArgs)

/-- A drain's piece, in words. -/
def piece : Nat := if x.src.staged || x.stream then 8 else x.gp.numNtts

/-- The pieces' stride, in words. -/
def pstride : Nat := if x.src.staged then x.gp.numNtts else if x.stream then 8 else x.gp.numNtts

end GArgs

end

public section

/-- A branch no run takes. -/
theorem nope {b : Bool} {P : Prop} (h : b = false) (h' : b = true) : P := by rw [h] at h'; cases h'

namespace GCtx

variable [Host] {x : GCtx} (hx : x.Ok)
include hx

omit hx in
/-- A cut's facts forgotten. -/
theorem at2_true {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st) :
    At2 k x.m0 fsz x.Out NoH A (fun _ _ ↦ True) g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, trivial⟩

omit hx in
/-- The pass's words the drains read. -/
theorem ldS {env : Env} (L : x.Ld env) : env.load 4 144 8 = w64 x.width ∧ env.load 4 176 8 = w64 x.piece ∧
    env.load 4 184 8 = w64 x.pstride :=
  ⟨L.pass (144, x.width) (List.mem_of_getElem? (i := 12) rfl),
    L.pass (176, x.piece) (List.mem_of_getElem? (i := 16) rfl),
    L.pass (184, x.pstride) (List.mem_of_getElem? (i := 17) rfl)⟩

/-- **A plain drain's piece** divides a row. -/
theorem Ok.piece_dvd (hs : x.stream = false) : x.piece ∣ x.width ∧ 0 < x.piece ∧ x.piece ≤ x.width := by
  have hn := hx.nPos
  unfold GArgs.piece GArgs.width
  cases h : x.src.staged <;> simp [hs]
  exact hn

/-- **From a transformed group to its drain**, at any of the five sites. `hPp`, `hPs`: the facts at the drains' heads,
from the ghosts the edge gives, in an environment whose variables are the site's but `90` to `93`, the divisions'
results. -/
theorem Ok.site {k : Nat} (hp : Placed RunClosure0.code k) {A Bp Bs : Cut2} {σp σs : List (Nat × Sym)}
    {tot chk lns : Nat}
    {rw rp : Reg64} (W : Site A Bp Bs σp σs tot chk lns rw rp) (hv : tot < 90 ∧ lns < 90 ∧ chk < 90)
    {P Pp Ps : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len : Nat}
    (hrun : x.RunG D l len busy st.data) (h34 : g 34 = w64 (if x.stream then 1 else 0))
    (htot : g tot = w64 x.group) (hchk : x.stream = true → g chk = 0) (hlns : g lns = w64 (x.group / 8))
    (hPp : x.stream = false → ∀ (env : Env) (d : MachineData), x.Ld env → (∀ i < 90, env.vars i = g i) →
      env.vars 91 = w64 0 → env.vars 93 = w64 0 → x.Gh (gOf σp env) → x.RunG D l len busy d →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d.dmem.get? p = st.data.dmem.get? p) → Pp (gOf σp env) d)
    (hPs : x.stream = true → ∀ (env : Env) (d : MachineData), x.Ld env → (∀ i < 90, env.vars i = g i) →
      env.vars 91 = w64 0 → x.Gh (gOf σs env) → x.RunG D l len busy d →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d.dmem.get? p = st.data.dmem.get? p) → Ps (gOf σs env) d) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH Bp Pp g' s) ∨
      ∃ g', At2 k x.m0 fsz x.Out NoH Bs Ps g' s) st := by
  have hlen := hx.len_le
  have hgl := hx.group_le; have hw0 := hx.width_pos; have hwg := width_le (x := x)
  have hgw : x.width ∣ x.group := Dvd.intro_left _ rfl
  have hfree := W.free
  rw [Bool.and_eq_true, beq_iff_eq] at hfree
  obtain ⟨hAr, hfr⟩ := hfree
  have fr : ∀ j ∈ [90, 91, 92, 93], stFree (some j) A.S = true := List.all_eq_true.mp hfr
  -- the divisions' results, ghosts of the cut
  let q1 : Nat := if x.stream then x.group / 8 / (x.width / 8) else x.group / x.width
  let g' := setG (setG (setG (setG g 90 (w64 q1)) 91 (w64 0)) 92 (w64 (x.width / x.piece))) 93 (w64 0)
  have hrsn : ∀ j, 25 < j → ∀ p ∈ A.rs, p.1 ≠ j := by
    intro j hj p hp'
    rw [hAr] at hp'
    have : ∀ p ∈ rsG, p.1 ≤ 25 := by decide
    have := this p hp'
    omega
  have hA' : At2 k x.m0 fsz x.Out NoH A (fun _ _ ↦ True) g' st :=
    At2.update (At2.update (At2.update (At2.update (at2_true hA) (by decide) (hrsn _ (by decide)) (fr 90 (by simp))
      (fun _ ↦ Iff.rfl) trivial) (by decide) (hrsn _ (by decide)) (fr 91 (by simp)) (fun _ ↦ Iff.rfl) trivial)
      (by decide) (hrsn _ (by decide)) (fr 92 (by simp)) (fun _ ↦ Iff.rfl) trivial) (by decide) (hrsn _ (by decide))
      (fr 93 (by simp)) (fun _ ↦ Iff.rfl) trivial
  have g'lt : ∀ i < 90, g' i = g i := fun i hi ↦ by
    simp only [g']
    rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]
  have g90 : g' 90 = w64 q1 := rfl
  have g91 : g' 91 = w64 0 := rfl
  have g92 : g' 92 = w64 (x.width / x.piece) := rfl
  have g93 : g' 93 = w64 0 := rfl
  have hg' : x.Gh g' := hg.congr fun i hi ↦ g'lt i (by omega)
  let env := A.envAt k g' st.data
  have L : x.Ld env := hx.ld hAr hg' hrun
  obtain ⟨l144, l176, l184⟩ := ldS L
  have vt : env.vars tot = w64 x.group := (g'lt _ hv.1).trans htot
  have vl : env.vars lns = w64 (x.group / 8) := (g'lt _ hv.2.1).trans hlns
  have ln : lnS.eval env = w64 (x.width / 8) := by
    show BinOp.apply .shr .W64 (env.load 4 144 8) (w64 3) = _
    rw [l144, shr3_n (by omega)]
  have hs : cS.eval env = !x.stream := by
    show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g' 34)) (w64 0) = _
    rw [g'lt 34 (by decide), h34]
    cases x.stream <;> decide
  have hwfr := hA'.wf
  -- a state of the walks after the site's cut, at an edge to a drain
  have fin : ∀ {S : SState} {st' : MachineState}, Match env S st'.data → writesWithin S [(0, 0, 560)] = true →
      x.RunG D l len busy st'.data ∧
        ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro S st' hm hwi
    refine ⟨hx.runG_walk hA' hAr hg' hrun hm hwi (by decide), fun p hp' ↦
      hm.sameOutside_within hA'.wf hwi p fun hw ↦ ?_⟩
    exact hx.stack_rtMem (hx.scratch_ret (hx.lim_stack hAr hg' (by decide) hw)) (hx.line_rt hrun.rtIn hp').1
  -- the plain path
  have plain : x.stream = false → ∀ {T : SState} {w : Width} {p : Nat}, Div1 A Bp σp tot T w rw rp p →
      (w = .W64 ∨ w = .W32 ∧ x.group < 2 ^ 32 ∧ x.width < 2 ^ 32) → ∀ s, Match env T s.data →
      Stop.Ok env k s (.stuck p) → Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH Bp Pp g' s) ∨
        ∃ g', At2 k x.m0 fsz x.Out NoH Bs Ps g' s) s := by
    intro hstr T w p V hw s hm hpc
    obtain ⟨hpd, hp0, hple⟩ := hx.piece_dvd hstr
    have hV := V.d
    simp only [divB, Bool.and_eq_true, beq_iff_eq] at hV
    have two : ∀ {T : SState} {w : Width} {q : Nat}, Div2 A Bp σp T w rp q →
        (w = .W64 ∨ w = .W32 ∧ x.width < 2 ^ 32 ∧ x.piece < 2 ^ 32) → ∀ s, Match env T s.data →
        Stop.Ok env k s (.stuck q) → Eventually (step1 Host.exe) (fun s ↦
          (∃ g', At2 k x.m0 fsz x.Out NoH Bp Pp g' s) ∨ ∃ g', At2 k x.m0 fsz x.Out NoH Bs Ps g' s) s := by
      intro T w q U hw s hm hpc
      have hU := U.d
      simp only [divB, Bool.and_eq_true, beq_iff_eq] at hU
      have hc : cPc.eval env = true := by
        show (CmpOp.apply .ult .W64 (env.load 4 176 8) (BinOp.apply .sub .W64 (env.load 4 144 8) (g' 93)) ||
          CmpOp.apply .eq .W64 (env.load 4 176 8) (BinOp.apply .sub .W64 (env.load 4 144 8) (g' 93))) = true
        rw [g93, sub_0, l144, l176, jbe_n (by omega) (by omega)]
        exact decide_eq_true hple
      refine div_then hp hwfr hm hpc (a := x.width) (b := x.piece) hw U.c hU.1.1 hU.1.2 hU.2 (by omega) (by omega) hp0
        ?_ l176 (by rw [show env.vars 92 = g' 92 from rfl, g92])
        (by rw [show env.vars 93 = g' 93 from rfl, g93, Nat.mod_eq_zero_of_dvd hpd]) U.w ⟨trivial, trivial, trivial⟩
        ⟨fun s' ⟨hm', _, hpc'⟩ ↦ ?_, fun s' ⟨_, hc', _⟩ ↦ nope hc'.1 hc, trivial⟩
      · rcases hw with rfl | ⟨rfl, h1, -⟩
        · exact l144
        · show UnOp.apply .trunc .W32 (env.load 4 144 8) = _
          rw [l144, ProverAsm.Commit.X64.Absorb.trunc32_apply h1]
      · have hok := U.ok
        have hwi : writesWithin U.S0 [(0, 0, 560)] = true := by
          unfold Gathered.edgeB at hok
          rw [Bool.and_eq_true] at hok
          exact wi_edge hok.1
        obtain ⟨hrun', hsame⟩ := fin hm' hwi
        exact .done _ (.inl (hx.edgeB hA' hg' hrun hm' hpc' hok fun hgo hr ↦
          hPp hstr env _ L g'lt g91 g93 hgo hr hsame))
    have hja : (cJa (.load 4 144 8) tot).eval env = false := by
      show ((!CmpOp.apply .ult .W64 (env.load 4 144 8) (BinOp.apply .sub .W64 (g' tot) (g' 91))) &&
        !CmpOp.apply .eq .W64 (env.load 4 144 8) (BinOp.apply .sub .W64 (g' tot) (g' 91))) = false
      rw [g91, sub_0, show g' tot = _ from vt, l144, ja_n (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hz : (cZ 176).eval env = false := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 4 176 8) (env.load 4 176 8)) (w64 0) = false
      rw [l176, test0_n (by omega)]
      exact decide_eq_false (by omega)
    have h32 : (c32 (.load 4 144 8) 176).eval env = decide (x.width < 2 ^ 32 ∧ x.piece < 2 ^ 32) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.load 4 144 8) (env.load 4 176 8))
        (w64 32)) (w64 0) = _
      rw [l144, l176, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) (by omega)]
    refine div_then hp hwfr hm hpc (a := x.group) (b := x.width) hw V.c hV.1.1 hV.1.2 hV.2 (by omega) (by omega) hw0
      ?_ l144 (by rw [show env.vars 90 = g' 90 from rfl, g90]; simp [q1, hstr])
      (by rw [show env.vars 91 = g' 91 from rfl, g91, Nat.mod_eq_zero_of_dvd hgw]) V.w
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun s' ⟨_, hc', _⟩ ↦ nope (hja) hc'.1,
        fun s' ⟨_, hc', _⟩ ↦ nope (hz) hc'.1,
        fun s' ⟨hm', hc', hpc'⟩ ↦ two V.d0 (.inr ⟨rfl, of_decide_eq_true (h32 ▸ hc'.1)⟩) s' hm' hpc',
        fun s' ⟨hm', _, hpc'⟩ ↦ two V.d1 (.inl rfl) s' hm' hpc', trivial⟩
    rcases hw with rfl | ⟨rfl, h1, -⟩
    · exact vt
    · show UnOp.apply .trunc .W32 (g' tot) = _
      rw [show g' tot = _ from vt, ProverAsm.Commit.X64.Absorb.trunc32_apply h1]
  -- the streamed path
  have strm : x.stream = true → ∀ {T : SState} {w : Width} {p : Nat}, DivL A Bs σs lns T w p →
      (w = .W64 ∨ w = .W32 ∧ x.group / 8 < 2 ^ 32 ∧ x.width / 8 < 2 ^ 32) → ∀ s, Match env T s.data →
      Stop.Ok env k s (.stuck p) → Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH Bp Pp g' s) ∨
        ∃ g', At2 k x.m0 fsz x.Out NoH Bs Ps g' s) s := by
    intro hstr T w p V hw s hm hpc
    have h8 := hx.width8 hstr
    have hle8 := Nat.le_of_dvd hw0 h8
    have hdv : x.width / 8 ∣ x.group / 8 := Nat.div_dvd_div h8 hgw
    have hV := V.d
    simp only [divB, Bool.and_eq_true, beq_iff_eq] at hV
    have hja : (cJa lnS lns).eval env = false := by
      show ((!CmpOp.apply .ult .W64 (lnS.eval env) (BinOp.apply .sub .W64 (g' lns) (g' 91))) &&
        !CmpOp.apply .eq .W64 (lnS.eval env) (BinOp.apply .sub .W64 (g' lns) (g' 91))) = false
      rw [g91, sub_0, show g' lns = _ from vl, ln, ja_n (by omega) (by omega)]
      exact decide_eq_false (by omega)
    refine div_then hp hwfr hm hpc (a := x.group / 8) (b := x.width / 8) hw V.c hV.1.1 hV.1.2 hV.2 (by omega) (by omega)
      (by omega) ?_ ln (by rw [show env.vars 90 = g' 90 from rfl, g90]; simp [q1, hstr])
      (by rw [show env.vars 91 = g' 91 from rfl, g91, Nat.mod_eq_zero_of_dvd hdv]) V.w
      ⟨trivial, trivial, trivial⟩
      ⟨fun s' ⟨_, hc', _⟩ ↦ nope (hja) hc'.1, fun s' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    · rcases hw with rfl | ⟨rfl, h1, -⟩
      · exact vl
      · show UnOp.apply .trunc .W32 (g' lns) = _
        rw [show g' lns = _ from vl, ProverAsm.Commit.X64.Absorb.trunc32_apply h1]
    · have hok := V.ok
      have hwi : writesWithin V.S1 [(0, 0, 560)] = true := by
        unfold Gathered.edgeB at hok
        rw [Bool.and_eq_true] at hok
        exact wi_edge hok.1
      obtain ⟨hrun', hsame⟩ := fin hm' hwi
      exact .done _ (.inr (hx.edgeB hA' hg' hrun hm' hpc' hok fun hgo hr ↦ hPs hstr env _ L g'lt g91 hgo hr hsame))
  have hzw : (cZ 144).eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 4 144 8) (env.load 4 144 8)) (w64 0) = false
    rw [l144, test0_n (by omega)]
    exact decide_eq_false (by omega)
  have h32 : (c32 (.var tot) 144).eval env = decide (x.group < 2 ^ 32 ∧ x.width < 2 ^ 32) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g' tot) (env.load 4 144 8))
      (w64 32)) (w64 0) = _
    rw [l144, show g' tot = _ from vt, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (by omega) (by omega)]
  have hck : x.stream = true → (SBool.not (.cmp .eq .W64 (.var chk) (.lit 0))).eval env = false := fun h ↦ by
    show (!CmpOp.apply .eq .W64 (g' chk) (w64 0)) = false
    rw [g'lt _ hv.2.2, hchk h]
    decide
  have hln : x.stream = true → (SBool.cmp .eq .W64 lnS (.lit 0)).eval env = false := fun h ↦ by
    have := Nat.le_of_dvd hw0 (hx.width8 h)
    show CmpOp.apply .eq .W64 (lnS.eval env) (w64 0) = false
    rw [ln, eq_n (by omega) (by decide)]
    exact decide_eq_false (by omega)
  have h61 : (cL lns).eval env = true → x.group / 8 < 2 ^ 32 ∧ x.width / 8 < 2 ^ 32 := fun h ↦ by
    refine lines32 (by omega) (by omega) ?_
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 (g' lns) (lnS.eval env))
      (w64 2305843004918726656)) (w64 0) = true := h
    rwa [show g' lns = _ from vl, ln] at h'
  have sT : cS.eval env = true → x.stream = false := fun h ↦ by rw [hs] at h; simpa using h
  have sF : cS.eval env = false → x.stream = true := fun h ↦ by rw [hs] at h; simpa using h
  exact At2.walk hp hA' W.w ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ ↦ nope (hzw) hc.1,
      fun s ⟨hm, hc, hpc⟩ ↦ plain (sT hc.2.2.1) W.da (.inr ⟨rfl, of_decide_eq_true (h32 ▸ hc.1)⟩) s hm hpc,
      fun s ⟨hm, hc, hpc⟩ ↦ plain (sT hc.2.2.1) W.db (.inl rfl) s hm hpc,
      fun s ⟨_, hc, _⟩ ↦ nope (hck (sF hc.2.1)) hc.1,
      fun s ⟨_, hc, _⟩ ↦ nope (hln (sF hc.2.2.1)) hc.1,
      fun s ⟨hm, hc, hpc⟩ ↦ strm (sF hc.2.2.2.1) W.ds (.inr ⟨rfl, h61 hc.1⟩) s hm hpc,
      fun s ⟨hm, hc, hpc⟩ ↦ strm (sF hc.2.2.2.1) W.dt (.inl rfl) s hm hpc, trivial⟩

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
