module

public import ProverAsm.Whir.Open.Claims.Model
public import ProverAsm.Whir.Open.Claims.Walks
public import ProverAsm.Whir.Open.Terms.Change
public import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Heavy

/-!
# The claims' loop: its state (x86-64)

- `loopTerms`, `loopWords`: the terms after `i` claims, and the words of the frame that the loop keeps. `AtClaim`: directive 2584, claim `i` is next.
- `go_word`, `go_reg`, `go_dig`, `go_byte`: a word of the frame, a register, and a word and a byte of another region at a leaf.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The terms after `i` claims. -/
def loopTerms (a : OpenArgs) (i : Nat) : Model.Whir.StackOpen.Terms := { emptyTerms a with gamma := (claimsAfter a i).1, patterns := (claimsAfter a i).2.2 }

/-- Claim `i`'s place. -/
def claimPtr (a : OpenArgs) (i : Nat) : BitVec 64 := off a.claims (56 * i)

/-- The words of the frame that the loop keeps. -/
def loopWords (a : OpenArgs) (pw : BitVec 64 × Nat) : List (Nat × Nat) :=
  [(24, 32 * a.μ), (168, (claimPtr a a.rest.length).toNat), (64, openLane a - 10), (88, 6), (152, 32 * openLane a), (56, 320)] ++ varWords a ++ (144, pw.1.toNat + 24) :: (midWords a pw).drop 2

/-- The words while claim `i` is in work. -/
def claimWords (a : OpenArgs) (pw : BitVec 64 × Nat) (i : Nat) : List (Nat × Nat) := (32, i) :: (128, (claimPtr a i).toNat) :: loopWords a pw

/-- **Directive 2584**: `i` claims are in. -/
structure AtClaim [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (loopTerms a i) (claimsAfter a i).2.1.toList (loopWords a pw) m
  r12 : reg m .r12 = BitVec.ofNat 64 i
  r14 : reg m .r14 = claimPtr a i
  r15 : reg m .r15 = a.stackVec

end

public section

theorem loop_zero (a : OpenArgs) : loopTerms a 0 = emptyTerms a := by unfold loopTerms; rw [claimsAfter_zero]; rfl

variable [Host] {m0 : MachineData} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {rs : List (BitVec 64 × Nat)} {lf : Leaf}

section
variable {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}
  {e pt pw : BitVec 64 × Nat} {ct cw np nr : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

/-- The cut's facts where the body has no other block, as the cuts have them. -/
theorem mid_of_built (h : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] Te F more m) (hp : Te.patterns.length = np) (hr : Te.rings.length = nr) :
    OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (builtBlocks m0 m np nr) more := by
  have := h.mid
  rwa [List.nil_append, hp, hr] at this

theorem built_of_mid (h : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (builtBlocks m0 m np nr) more) (hp : Te.patterns.length = np) (hr : Te.rings.length = nr)
    (ht : TermsAt m.dmem (ofr m0 5248) Te) (hl : VecEOf m.dmem (ofr m0 11864) F) : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] Te F more m :=
  ⟨by rw [List.nil_append, hp, hr]; exact h, ht, hl⟩

end

/-- Numbers compared. -/
theorem eqN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  rw [eqW]
  exact decide_eq_decide.mpr (by rw [← BitVec.toNat_inj, natW hx, natW hy])

theorem ultN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.ult.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by rw [ultW, natW hx, natW hy]

theorem word_of {d : DataMem} {p v : BitVec 64} {n : Nat} (hv : v.toNat = n) (h : WordAt d p 8 n) : WordAt d p 8 v.toNat := hv ▸ h

/-- The offset of an address in a range. -/
theorem range_ex {a : BitVec 64} {k : Nat} {q : BitVec 64} (hq : InRange a k q) : ∃ i < k, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A register at a leaf, with its value. -/
theorem go_reg (hl : lf.Holds (A.envAt k g st.data) k st') (r : Reg64) (v : Sym) {x : BitVec 64} (h : lf.S.reg r = some v) (hx : v.eval (A.envAt k g st.data) = x) : reg st'.data r = x := (hl.1.regs r v h).trans hx

/-- A word of the frame at a leaf, with its value. -/
theorem go_word (hrs : A.regions g = frameReg m0 openFrame 16 :: rs) (hl : lf.Holds (A.envAt k g st.data) k st') (o : Nat) (v : Sym) {n : Nat} (h : hasWord A lf.S 0 (o + 8) v = true)
    (hx : (v.eval (A.envAt k g st.data)).toNat = n) : OfrWord m0 o n st'.data := by
  have := tmpl_word (st := st) hrs hl h
  rwa [hx] at this

/-- A word of another region at a leaf. -/
theorem go_word' (hl : lf.Holds (A.envAt k g st.data) k st') {r o n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) (v : Sym) (h : hasWord A lf.S r o v = true) {x : BitVec 64}
    (hx : v.eval (A.envAt k g st.data) = x) : WordAt st'.data.dmem (off b o) 8 x.toNat := hx ▸ leaf_word hl.1 h hb

/-- A word of another region at a leaf, looked up through copies. -/
theorem go_dig (hl : lf.Holds (A.envAt k g st.data) k st') {r o n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) (v : Sym) (h : digWord A lf.S r o v = true) {x : BitVec 64}
    (hx : v.eval (A.envAt k g st.data) = x) : WordAt st'.data.dmem (off b o) 8 x.toNat := hx ▸ leaf_dig hl.1 h hb

/-- A byte of another region at a leaf. -/
theorem go_byte (hl : lf.Holds (A.envAt k g st.data) k st') {r o i n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) (ho : o < n) {v : Sym} (h : findWrite r o (lf.S.mem ++ lf.S.known) = some (v, i)) :
    st'.data.dmem.get? (off b o) = some (Sym.byteOf (v.eval (A.envAt k g st.data)) i) := leaf_byte hl.1 hb ho h

end

end ProverAsm.Whir.Open.Claims
