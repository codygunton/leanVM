module

public import ProverX64V3Clmul.Whir.SumStrips.Cuts
public import ProverX64V3Clmul.Whir.RunReplica.Checks
public import ProverX64V3Clmul.Whir.FnWalk.Call

/-!
# The sparse transform's second pass: what the walks' leaves pass

One check for each cut of the closure, and that it holds.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (leafAt)
open ProverX64V3Clmul.Whir.RunReplica (storesAt noCall)

public section

@[expose] section

abbrev code : List Directive := ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure3.code
def walkOf (A : Cut2) (ok : Leaf → Bool) : Bool := leafAt (run code (jumpTable code) cuts A.i A.S) ok

/-! ### The two buffers -/

/-- The bytes of a buffer. -/
def bytesS : Sym := .bin .add .W64 (.bin .mul .W64 nS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 nS (.lit 8)) (.lit 2))
def capS : SBool := .or (.cmp .ult .W64 nS (.lit 384307168202282325)) (.cmp .eq .W64 nS (.lit 384307168202282325))
def noBytes : SBool := .cmp .eq .W64 (.bin .and .W64 bytesS bytesS) (.lit 0)
def okMalloc (A B : Cut2) (j : Nat) (i : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .call l i' => l == "malloc" && i' == i && callOk L [(.rax, j)] A B lf.S && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some bytesS
  | .at _ => lf.conds.contains (capS, false) || lf.conds.contains (noBytes, true)
  | _ => false
def okE : Leaf → Bool := okMalloc cE cA 40 28
def okA2 : Leaf → Bool := okMalloc cA2 cB 41 116
def nullS (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)
def oneS : SBool := .cmp .ult .W64 nS (.lit 2)
def fewS : SBool := .cmp .ult .W64 (.bin .add .W64 nS (.lit (2 ^ 64 - 2))) (.lit 7)
/-- A buffer's first element but the last, and the elements of the loop of eight. -/
def σ0 (j : Nat) : List (Nat × Sym) := [(51, .var j), (52, .bin .and .W64 (.bin .add .W64 nS (.lit (2 ^ 64 - 1))) (.lit (2 ^ 64 - 8)))]
/-- After an allocation: `j` its result, `B` the zero loop, `C` the way to `handle_error`. -/
def okA (A B C : Cut2) (j : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (nullS j, true) && i == C.i && edge L [] A C lf.S) ||
      lf.conds.contains (nullS j, false) && ( lf.conds.contains (oneS, true) || lf.conds.contains (fewS, true) || (i == B.i && edge L (σ0 j) A B lf.S))
  | _ => false
def more8 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit (2 ^ 64 - 8)) (.var 52)) (.lit 0))
def noSeven : SBool := .cmp .eq .W64 (.bin .and .W64 cA8.sevenS cA8.sevenS) (.lit 0)
def σ8 : List (Nat × Sym) := [(51, .bin .add .W64 (.var 51) (.lit 192)), (52, .bin .add .W64 (.lit (2 ^ 64 - 8)) (.var 52))]
def σ87 : List (Nat × Sym) := [(51, .bin .add .W64 (.var 51) (.lit 192)), (52, cA8.sevenS)]
def ok8 (A B : Cut2) (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noSeven, true) || (lf.conds.contains (more8, true) && i == A.i && edge L σ8 A A lf.S [(13, 0, 192)]) ||
      (lf.conds.contains (more8, false) && i == B.i && edge L σ87 A B lf.S [(13, 0, 192)])
  | _ => false
def more7 : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 52) (.lit 1)) (.lit 0))
def σ7 : List (Nat × Sym) := [(51, .bin .add .W64 (.var 51) (.lit 24)), (52, .bin .sub .W64 (.var 52) (.lit 1))]
def ok7 (A B : Cut2) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (more7, true) && i == A.i && edge L σ7 A A lf.S [(13, 0, 24)]) ||
      (lf.conds.contains (more7, false) && i == B.i && edge L σ7 A B lf.S [(13, 0, 24)])
  | _ => false
/-- A walk to one cut. -/
def okTo (σ : List (Nat × Sym)) (A B : Cut2) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool := match lf.stop with
  | .at i => i == B.i && edge L σ A B lf.S lim
  | _ => false

/-! ### The strips -/

/-- The claim has no strip. -/
def noneS : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))
/-- The lanes of the vector registers that later code reads. -/
def σV (S : SState) : List (Nat × Sym) := vt1.flatMap fun p ↦ (List.range 4).map fun l ↦ (p.2 + l, vlaneAt ((S.vreg p.1).getD []) l)
def okC (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noneS, true) || (i == 268 && edge L (σV lf.S) cC (cV 268 vt1) lf.S)
  | _ => false
def okV (lf : Leaf) : Bool := match lf.stop with
  | .at i => i == 270 && edge L (σV lf.S) (cV 269 vt1) (cV 270 vt1) lf.S
  | _ => false
/-- **The call of `run_replica`** for the buffer `b` and the replica `r`. -/
def okRep (A B : Cut2) (b : Nat) (r : Sym) (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts1_00B7_" && i == B.i && callOk L [] A B lf.S &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 216) && lf.S.reg .rsi == some (.var b) && lf.S.reg .rdx == some nS && lf.S.reg .rcx == some r &&
      envW.all fun w ↦ (List.range 8).all fun o ↦ findWrite 0 (w.off + o) lf.S.mem == some (w.v, o) || (w.off + 8 ≤ 368 && A.words.contains w && (findWrite 0 (w.off + o) lf.S.mem).isNone)
  | _ => false
def oneRep : SBool := .cmp .ult .W64 (.var 37) (.lit 2)
def noElem : SBool := .cmp .eq .W64 nS (.lit 0)
def okF (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (oneRep, true) && i == 406 && edge L [] cF cS lf.S) || (lf.conds.contains (oneRep, false) &&
      (lf.conds.contains (noElem, true) || (i == 343 && edge L [(56, .lit 1)] cF cG lf.S)))
  | _ => false
def maskS : Sym := .bin .and .W64 (.lit 576460752303423484) nS
def okH (lf : Leaf) : Bool := match lf.stop with
  | .at i => (i == 362 && edge L [(59, .lit 0), (60, maskS), (57, .var 40), (58, .var 41)] cH cP4 lf.S) ||
      (i == 385 && edge L [(59, .lit 16), (60, nS), (57, .var 40), (58, .var 41)] cH cP1 lf.S)
  | _ => false
def lastR : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 56) (.lit 1)) (.var 37)
/-- After a replica is added: the next one, or the sum is there. -/
def repEnd (A : Cut2) (lim : List (Nat × Nat × Nat)) (i : Nat) (lf : Leaf) : Bool :=
  (lf.conds.contains (lastR, true) && i == 406 && edge L [] A cS lf.S lim) ||
    (lf.conds.contains (lastR, false) && i == 343 && edge L [(56, .bin .add .W64 (.var 56) (.lit 1))] A cG lf.S lim)
def sP (l : Nat) : Sym := .bin .xor .W64 (.load 13 (8 * l) 8) (.load 14 (8 * l) 8)
def moreP4 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit (2 ^ 64 - 4)) (.var 60)) (.lit 0))
def fullS : SBool := .cmp .eq .W64 nS maskS
def σP4 : List (Nat × Sym) := [(57, .bin .add .W64 (.var 57) (.lit 96)), (58, .bin .add .W64 (.var 58) (.lit 96)), (59, .bin .add .W64 (.var 59) (.lit 96)),
  (60, .bin .add .W64 (.lit (2 ^ 64 - 4)) (.var 60))]
def okP4 (lf : Leaf) : Bool := match lf.stop with
  | .at i => storesAt 13 0 12 sP lf.S && ((lf.conds.contains (moreP4, true) && i == 362 && edge L σP4 cP4 cP4 lf.S [(13, 0, 96)]) ||
      (lf.conds.contains (moreP4, false) && (lf.conds.contains (fullS, false) || repEnd cP4 [(13, 0, 96)] i lf)))
  | _ => false
def moreP1 : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 60) (.lit 1)) (.lit 0))
def σP1 : List (Nat × Sym) := [(57, .bin .add .W64 (.var 57) (.lit 24)), (58, .bin .add .W64 (.var 58) (.lit 24)), (59, .bin .add .W64 (.var 59) (.lit 24)),
  (60, .bin .sub .W64 (.var 60) (.lit 1))]
def okP1 (lf : Leaf) : Bool := match lf.stop with
  | .at i => storesAt 13 0 3 sP lf.S && ((lf.conds.contains (moreP1, true) && i == 385 && edge L σP1 cP1 cP1 lf.S [(13, 0, 24)]) ||
      (lf.conds.contains (moreP1, false) && repEnd cP1 [(13, 0, 24)] i lf))
  | _ => false

/-! ### The rows -/

def noStrip : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 36) (.var 36)) (.lit 0)
def narrowS : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS (.var 36)) (.lit 32)) (.lit 0)
def okS (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noStrip, true) || (lf.conds.contains (narrowS, true) && i == 424 && edge L [] cS cS32 lf.S) || (i == 418 && edge L [] cS cS64 lf.S)
  | _ => false
/-- No whole row is left of `q` elements. -/
def noRow (q : Sym) : SBool := .and (.not (.cmp .ult .W64 (.var 36) q)) (.not (.cmp .eq .W64 (.var 36) q))
def leftS : Sym := .bin .sub .W64 nS (.var 61)
def σT : List (Nat × Sym) := [(62, .lit 0), (63, .var 40), (64, leftS), (65, .lit 0), (78, .bin .add .W64 (.var 40) (.lit 32))]
def okT (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noRow leftS, true) || (i == 468 && edge L σT (cT 425) cR lf.S)
  | _ => false
def σR : List (Nat × Sym) := [(66, dstS), (67, headS), (68, .bin .sub .W64 rowS headS), (69, .bin .mul .W64 (.var 36) (.var 53))]
/-- **A call of `memcpy`** in a row: `n` the bytes. -/
def okCopy (A B : Cut2) (n : Sym) (dst src : Sym) (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == "memcpy" && i == B.i && copyOk L [] 0 384 A B lf.S && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some dst && lf.S.reg .rsi == some src &&
      lf.S.reg .rdx == some n
  | _ => false
def noLine : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 68) (.lit (2 ^ 64 - 64))) (.lit 0)
def σN : List (Nat × Sym) := [(70, .bin .add .W64 (.var 66) (.var 67)), (71, .bin .add .W64 (.var 63) (.var 67)), (72, .lit 0), (73, .bin .and .W64 (.var 68) (.lit (2 ^ 64 - 64))),
  (74, .bin .add .W64 head2S (.bin .add .W64 (.var 38) (.bin .add .W64 (dstS.tri (.bin .shl .W64 (.var 69) (.lit 3))) (.bin .mul .W64 (.var 39) (.var 65))))),
  (75, .bin .add .W64 head2S (.var 78))]
def okC2 (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noLine, true) || (i == 522 && edge L σN cC2 cN lf.S)
  | _ => false
def moreN : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 72)) (.var 73)
def σN' : List (Nat × Sym) := [(70, .bin .add .W64 (.var 70) (.lit 64)), (71, .bin .add .W64 (.var 71) (.lit 64)), (72, .bin .add .W64 (.lit 64) (.var 72))]
def okN (lf : Leaf) : Bool := match lf.stop with
  | .at i => storesAt 13 0 8 (fun l ↦ .load 14 (8 * l) 8) lf.S && ((lf.conds.contains (moreN, true) && i == 522 && edge L σN' cN cN lf.S [(13, 0, 64)]) ||
      (lf.conds.contains (moreN, false) && i == 443 && edge L [] cN cM lf.S [(13, 0, 64)]))
  | _ => false
def σM : List (Nat × Sym) := [(76, .bin .or .W64 (.var 73) (.var 67)), (77, .bin .and .W32 (.var 68) (.lit 63))]
def σR' : List (Nat × Sym) := [(62, .bin .add .W64 (.var 62) (.lit 1)), (63, .bin .add .W64 (.var 63) (.bin .mul .W64 (dstS.tri (.var 36)) (.lit 8))),
  (64, .bin .sub .W64 (.var 64) (.var 36)), (65, .bin .add .W64 (.lit 24) (.var 65)), (78, .bin .add .W64 rowS (.var 78))]
def lastC : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 53) (.lit 1)) (.var 3)
def okC4 (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (noRow (.bin .sub .W64 (.var 64) (.var 36)), true) && ((lf.conds.contains (lastC, true) && i == 534 && edge L [] cC4 cX lf.S) ||
      (lf.conds.contains (lastC, false) && i == 311 && edge L [(53, .bin .add .W64 (.var 53) (.lit 1))] cC4 cD lf.S))) ||
      (lf.conds.contains (noRow (.bin .sub .W64 (.var 64) (.var 36)), false) && i == 468 && edge L σR' cC4 cR lf.S)
  | _ => false

/-! ### The end -/

/-- **A call of `free`** for the buffer `j`. -/
def okFree (A B : Cut2) (j : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == "free" && i == B.i && callOk L [] A B lf.S && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var j)
  | .at _ => lf.conds.contains (.cmp .eq .W64 nS (.lit 0), true)
  | _ => false
def okX2 (lf : Leaf) : Bool := match lf.stop with
  | .ret a => exitOk L.F cX2.toCut lf.S a []
  | _ => false
/-- The call of `handle_error`. -/
def okErr (r : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" && i == r && lf.S.reg .rdi == some (.lit 8)
  | _ => false

end

theorem wE : walkOf (cE) okE = true := by decide +kernel
theorem wA : walkOf (cA) (okA cA cA8 cF1 40) = true := by decide +kernel
theorem wA8 : walkOf (cA8) (ok8 cA8 cA7) = true := by decide +kernel
theorem wA7 : walkOf (cA7) (ok7 cA7 cA1) = true := by decide +kernel
theorem wA1 : walkOf (cA1) (okTo [] cA1 cA2 [(13, 0, 24)]) = true := by decide +kernel
theorem wA2 : walkOf (cA2) (okA2) = true := by decide +kernel
theorem wB : walkOf (cB) (okA cB cB8 cF2 41) = true := by decide +kernel
theorem wB8 : walkOf (cB8) (ok8 cB8 cB7) = true := by decide +kernel
theorem wB7 : walkOf (cB7) (ok7 cB7 cB1) = true := by decide +kernel
theorem wB1 : walkOf (cB1) (okTo [] cB1 cC [(13, 0, 24)]) = true := by decide +kernel
theorem wC : walkOf (cC) (okC) = true := by decide +kernel
theorem wV269 : walkOf (cV 269 vt1) okV = true := by decide +kernel
theorem wV271 : walkOf (cV 271 vt1) (okTo [(53, .var 4)] (cV 271 vt1) cD []) = true := by decide +kernel
theorem wD : walkOf (cD) (okRep cD cF 40 (.lit 0)) = true := by decide +kernel
theorem wF : walkOf (cF) (okF) = true := by decide +kernel
theorem wG : walkOf (cG) (okRep cG cH 41 (.var 56)) = true := by decide +kernel
theorem wH : walkOf (cH) (okH) = true := by decide +kernel
theorem wP4 : walkOf (cP4) (okP4) = true := by decide +kernel
theorem wP1 : walkOf (cP1) (okP1) = true := by decide +kernel
theorem wS : walkOf (cS) (okS) = true := by decide +kernel
theorem wT419 : walkOf (cT 419) (okTo [] (cT 419) (cT 425) []) = true := by decide +kernel
theorem wT425 : walkOf (cT 425) (okT) = true := by decide +kernel
theorem wR : walkOf (cR) (okTo σR cR cC1 []) = true := by decide +kernel
theorem wC1 : walkOf (cC1) (okCopy cC1 cC2 (.var 67) (.var 66) (.var 63)) = true := by decide +kernel
theorem wC2 : walkOf (cC2) (okC2) = true := by decide +kernel
theorem wN : walkOf (cN) (okN) = true := by decide +kernel
theorem wM : walkOf (cM) (okTo σM cM cC3 []) = true := by decide +kernel
theorem wC3 : walkOf (cC3) (okCopy cC3 cC4 (.var 77) (.bin .add .W64 (.var 76) (.var 66)) (.bin .add .W64 (.var 76) (.var 63))) = true := by decide +kernel
theorem wC4 : walkOf (cC4) (okC4) = true := by decide +kernel
theorem wX : walkOf cX (okFree cX cX1 41) = true := by decide +kernel
theorem wX1 : walkOf cX1 (okFree cX1 cX2 40) = true := by decide +kernel
theorem wX2 : walkOf cX2 okX2 = true := by decide +kernel
theorem wF1 : walkOf cF1 (okErr 569) = true := by decide +kernel
theorem wF2 : walkOf cF2 (okTo [] cF2 cF3 []) = true := by decide +kernel
theorem wF3 : walkOf cF3 (okErr 106) = true := by decide +kernel

theorem div_rows : ∀ b : Bool, let A := if b then cS32 else cS64; code[A.i]? = some (divDir (if b then .W32 else .W64) .rsi) ∧
    edge L [] A (cT (if b then 425 else 419)) (afterDiv 60 61 A.S) = true ∧ stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧
    A.S.reg .rdx = some (.lit 0) ∧ A.S.reg .rax = some (if b then .un .trunc .W32 nS else nS) ∧ A.S.reg .rsi = some (.var 36) := by decide +kernel

end

end ProverX64V3Clmul.Whir.SumStrips
