module

public import ProverX64V3Clmul.Execute.Links.Lay
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# `link` (x86-64): the walks' environment

`lenv F a sz st rs ro`: the environment of a machine state `st` of `link`'s body: region 0 the frame
(the 72 bytes at `F`), region 1 `self` (`sz` bytes at `a`), then the regions `rs`, those of `ro`
read-only. RSP is `F + 8` in the body.

- `Base F a sz d`: the frame and `self` data memory in `d`, not wrapping, apart.
- `lenv_wf`: the environment is well formed when `Base` holds, each further region is mapped, does
  not wrap and is apart from the frame and `self` (`Off`), and a writable one is apart from the
  other further ones.
- `match_body`: `bodyS`'s state describes a body state.
- `Exp`, `chkL`, `walk_exp`: a walk's leaves checked against the expected ones, and the walk's
  continuation given for those.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

open ProverX64V3Clmul.Pool.Fixups (vbyte)

@[expose] public section

/-- The environment of `st` in `link`'s body: the frame at `F`, `self` at `a`, then `rs`, `ro`
read-only. -/
abbrev lenv (F a : BitVec 64) (sz : Nat) (st : MachineData) (rs : List (BitVec 64 × Nat))
    (ro : List Nat) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, frameBytes) :: (a, sz) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- The frame and `self`: data memory, not wrapping, apart. -/
structure Base (F a : BitVec 64) (sz : Nat) (d : DataMem) : Prop where
  frame : Mapped d F frameBytes
  frameNw : NoWrap F frameBytes
  self : Mapped d a sz
  selfNw : NoWrap a sz
  apart : Apart F frameBytes a sz

/-- A further region: mapped, not wrapping, apart from the frame and `self`. -/
def Off (F a : BitVec 64) (sz : Nat) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F frameBytes b n ∧ Apart a sz b n

/-- What a leaf whose state passes `ok` says of the machine. -/
structure OkAt [Kraken.Labels] (env : Env) (s : Bool) (rsp : Int) (ks : List Reg64)
    (vr : List (RegMm × List Sym)) (rv : List (Reg64 × Sym)) (mem : List Write) (S : SState)
    (st : MachineData) : Prop where
  hm : Match env S st
  rsp : rspOf st = env.base 0 + BitVec.ofInt 64 rsp
  r14 : s = true → reg st .r14 = env.base 1
  ks : ∀ r ∈ ks, reg st r = env.regs r
  vr : ∀ p ∈ vr, VecOk env p.2 (st.zmms.get512 p.1)
  rv : ∀ p ∈ rv, reg st p.1 = p.2.eval env
  mem : S.mem = mem

end

public section

theorem apart_symm {a c : BitVec 64} {n k : Nat} (h : Apart a n c k) : Apart c k a n := by
  unfold Apart at *; omega

/-- **A part of a further region** is one. -/
theorem Off.sub {F a b : BitVec 64} {sz n o k : Nat} {d : DataMem} (h : Off F a sz d b n)
    (hk : o + k ≤ n) (hk0 : 0 < k) : Off F a sz d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, hF, hM⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (o + i) (by omega)
  · unfold NoWrap; omega
  · unfold Apart at *; omega
  · unfold Apart at *; omega

variable [Kraken.Labels] {F a : BitVec 64} {sz : Nat} {st : MachineData}
  {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}

omit [Kraken.Labels] in
theorem ofInt0 (b : BitVec 64) : b + BitVec.ofInt 64 0 = b := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.Links
