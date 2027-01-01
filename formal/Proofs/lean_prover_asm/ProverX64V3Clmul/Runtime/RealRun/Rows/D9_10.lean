module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract

/-!
# C9.10 on a record: `fold_group::<N>` at its entry, for `N` = 8, 16, 32, 64

`Deployment.C9.Target.StepGroupLayouts`: four statements, one for each instance; each says that if the instance is placed, `frame N + Sm ≤ S` and `memset` meets `MemsetSpec Sm`, then `fold_group::<N>` meets `FoldGroupSpec`. The row has a stop at the entry
of each instance, the first arrival, and checks what `FoldGroupPre N S ws cs n slots start out m` says of the registers, the stack and the arguments.

The variables, and how each is read from the record:

- `k8`, `k16`, `k32`, `k64 : ℕ`: where the instance is placed on the record's host (`placeOf`).
- `S`, `Sm : ℕ`: the model's stacks: chosen, `Sm = 0` and `S = frame N`.
- `ws : List E`, `cs : List K`: ghosts: the weights of `BitFold::new` and the committed column have no value on a record; the `BitFold`'s header words and `committed`'s length are checked as they stand.
- `n`, `slots`, `start`, `out`: read from the registers and stack arguments as `FoldArgs` has them.

What the theorem claims besides (not premises; no run decides it): the call returns with `out` the fold of the slots' columns, or stops.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- The out pointer of the instance `N`: the stack argument at RSP + 8 (`N` = 8, 16, 32) or at RSP + 16 (`N` = 64). -/
def c910Out (s : Stop) (N : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + (if N = 64 then 16 else 8)) 8)

/-- The premises of the instance `N` (`c` its prefix `c1:` …) at the stop `e`; `code` its code. -/
def c910Premises (c e : String) (N : Nat) (code : List Directive) : List Premise := [
  onStop e s!"{c}:mem" [] fun _ ↦ decide (N ∈ chunkCounts),
  placedP s!"{c}:PlacedN" code,
  .notChecked s!"{c}:le" "free: S, Sm: the model's stacks (chosen: Sm = 0, S = frame N)",
  .notChecked s!"{c}:pre.DataOk" "free: rt.DataOk, a predicate of the model's runtime",
  .notChecked s!"{c}:MemsetSpec" "a contract of the C library over all states: no run decides it",
  .notChecked s!"{c}:pre.FoldGroupPre" "free: ws, cs: the weights of `BitFold::new` and the committed column have no value on a record (the checks of its register and stack conjuncts are the `+` lines)",
  onStop e s!"+ {c}: StackOk m (frame N) (S := frame N, Sm := 0)" ["rsp"] fun s ↦ stackB s (frame N),
  onStop e s!"+ {c}: m.df = false" [] dfB,
  onStop e s!"+ {c}: the BitFold at rdi: words 32, 40, 48 are nib, 24 N, N; NoWrap rdi 56" ["rdi"] fun s ↦
    let f := reg64 s "rdi"
    mappedAtB s f 56 && noWrapB f 56 && wordVal s (f + 40) 8 == 24 * N && wordVal s (f + 48) 8 == N &&
      noWrapB (BitVec.ofNat 64 (wordVal s (f + 32) 8)) (64 * (24 * N)),
  onStop e s!"+ {c}: committed at rsi: mapped, its length 8 * rdx bytes" ["rsi", "rdx"] fun s ↦ mappedAtB s (reg64 s "rsi") (8 * regNat s "rdx"),
  onStop e s!"+ {c}: out: Mapped out 1536, NoWrap, Apart out 1536 rsp 8; rsp + 24 ≤ 2 ^ 64" ["rsp"] fun s ↦
    let o := c910Out s N
    mappedAtB s o outBytes && noWrapB o outBytes && apartB o outBytes (reg64 s "rsp") 8 && decide (regNat s "rsp" + 24 ≤ 2 ^ 64),
  { name := s!"+ {c}: the mask byte 15, memset's GOT slot and its word", stops := [e]
    check := fun cx ↦ cx.at e fun s ↦ cx.onHost fun h ↦ letI : Host := h
      (verdictOf (bytesB s (Kraken.label! (maskLabel N)).toBitVec [15] && wordAtB s (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat && noWrapB (gotAddr "memset") 8)
        s!"mask at {(Kraken.label! (maskLabel N)).toBitVec.toNat}", "") }]

def rowD9_10 : Row where
  id := "C9.10"
  thm := "Deployment.C9.Target.StepGroupLayouts"
  work := ["C9.10"]
  stops := [
    { id := "e8", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup8.code), directive := some 0 },
    { id := "e16", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup16.code), directive := some 0 },
    { id := "e32", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup32.code), directive := some 0 },
    { id := "e64", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup64.code), directive := some 0 }]
  premises :=
    c910Premises "c1" "e8" 8 ProverX64V3Clmul.KeccakGkr.FoldGroup8.code ++
    c910Premises "c2" "e16" 16 ProverX64V3Clmul.KeccakGkr.FoldGroup16.code ++
    c910Premises "c3" "e32" 32 ProverX64V3Clmul.KeccakGkr.FoldGroup32.code ++
    c910Premises "c4" "e64" 64 ProverX64V3Clmul.KeccakGkr.FoldGroup64.code

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
