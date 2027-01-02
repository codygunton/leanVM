module

public import ProverX64V3Clmul.Whir.ExtendTable.Checks
import all ProverX64V3Clmul.Whir.ExtendTable.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Ntt.Transpose.Contract
import ProverAsm.Heavy

/-!
# `stack_open::basis::extend_table`: the edges' checks

`σI…`: the ghosts of the next cut, from a path of the walk at `I`. `eI…`: the kernel's check that the path's state is the next cut's. `rI…`, `fI…`, `kI…`: a register, a word that the path writes, and
one that it leaves. `net…`, `out…`: the words of an element are the product's coefficients and their reductions (`Kernels.net`, `outV`, `outA`).
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.ChunkWalk (sh2 shN)
open ProverX64V3Clmul.Whir.Kernels (acEq net outV outA)

set_option Elab.async false

@[expose] public section

/-- A sum, and a number thrice. -/
def ad (a b : Sym) : Sym := .bin .add .W64 a b
def x3 (a : Sym) : Sym := ad a (.bin .mul .W64 a (.lit 2))
def e8 (a : Nat) : Sym := .bin .mul .W64 (.var a) (.lit 8)

def s1 : Sym := ad (.var 22) (.lit 1)

def σ20 : List (Nat × Sym) :=
  [(24, s1), (25, x3 (e8 22)), (26, ad (.var 4) (.bin .shl .W64 (.var 3) (.lit 5))), (27, .un .not .W64 (.var 22)), (28, .bin .sub .W64 (.lit (2 ^ 64 - 2)) (.var 22)), (30, .var 4)]

/-- The factor's bytes and limbs. -/
def σf : List (Nat × Sym) :=
  [(31, .un (.zext .W8) .W32 (.load 3 0 1)), (32, .un (.zext .W8) .W32 (.load 3 1 1)), (33, .load 3 8 8), (35, .load 3 16 8), (36, .load 3 24 8)]

/-- The elements that are to come, and the place of the first one. -/
def mS : Sym := .bin .sub .W64 (ad (.var 22) (.bin .mul .W64 (.bin .sub .W64 (.var 24) (.var 22)) (.lit 2))) (.var 24)
def zS : Sym := ad (.var 21) (.bin .shl .W64 (x3 (.var 24)) (.lit 3))
def tS : Sym := .bin .and .W32 (.un .trunc .W32 (ad (.var 24) (.var 27))) (.lit 7)
def qS : Sym := .bin .and .W64 (ad (.var 24) (.var 27)) (.lit (2 ^ 64 - 8))

def eS : Sym := .bin .sub .W64 (ad (.var 44) (.var 24)) (.lit 1)

/-- The bound of the loops over the elements. -/
def bS : Sym := .ite (.and (.not (.cmp .ult .W64 (.var 41) (.var 22))) (.not (.cmp .eq .W64 (.var 41) (.var 22)))) (.var 41) (.var 22)

def σ120 (o : Sym) : List (Nat × Sym) :=
  [(45, o), (46, x3 (e8 24)), (47, .var 24), (48, .var 22), (49, bS), (50, ad (.var 21) (.var 25)), (51, ad (.var 21) (x3 (e8 24)))]

/-- Lane `j` of a vector register. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)

noncomputable def σ143 : List (Nat × Sym) := [(60, .load 4 0 8), (61, .load 4 8 8), (62, .load 4 16 8), (63, lane w143.S2 .mm5 0), (64, lane w143.S2 .mm5 1)]
noncomputable def σ159 : List (Nat × Sym) :=
  [(65, lane w159.S0 .mm5 0), (66, lane w159.S0 .mm5 1), (67, lane w159.S0 .mm3 0), (68, lane w159.S0 .mm3 1), (69, (w159.S0.reg .r12).getD (.lit 0))]

/-- The next element. -/
def σn : List (Nat × Sym) :=
  [(45, ad (.lit 24) (.var 45)), (47, ad (.var 47) (.lit 1)), (48, ad (.var 48) (.lit 1)), (50, ad (.var 50) (.lit 24)), (51, ad (.var 51) (.lit 24))]

theorem e0a : callC 128 [] [] c0 c287 w0.S0 [] [(3, 0, 16)] [(3, 0, 20), (3, 8, 21)] = true := by decide +kernel
theorem r0a : w0.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r0b : w0.S0.reg .rdi = some (.var 5) := by decide +kernel
theorem r0c : w0.S0.reg .rsi = some (.var 22) := by decide +kernel
theorem r0d : w0.S0.reg .rdx = some (.bin .shl .W64 (.lit 1) (.var 3)) := by decide +kernel
theorem r0e : w0.S0.reg .rcx = some (.lit 8) := by decide +kernel
theorem r0f : w0.S0.reg .r8 = some (.lit 24) := by decide +kernel
theorem k0a : ∀ i < 8, findWrite 3 (0 + i) w0.S0.mem = none := by decide +kernel
theorem k0b : ∀ i < 8, findWrite 3 (8 + i) w0.S0.mem = none := by decide +kernel
/-- `do_reserve_and_handle`'s label, as the code calls it. -/
theorem l0 : ProverX64V3Clmul.Ntt.Transpose.pcsReserveSym =
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul" := by decide +kernel
theorem e0b : edgeC 128 [(40, place 22)] c0 c20 w0.S2 = true := by decide +kernel
theorem e287 : edgeC 128 [(40, place 22)] c287 c20 w287.S0 = true := by decide +kernel
theorem e20a : edgeC 128 [(41, s1)] c20 c271 w20.S0 [(3, 16, 24), (4, 0, 24)] = true := by decide +kernel
theorem e20b : edgeC 128 σ20 c20 c50 w20.S1 [(3, 16, 24), (4, 0, 24)] = true := by decide +kernel
theorem f20 : ∀ S ∈ [w20.S0, w20.S1], ∀ l < 3, ∀ t < 8, findWrite 4 (8 * l + t) S.mem = some (.lit (if l = 0 then 1 else 0), t) := by decide +kernel
theorem e50a : edgeC 128 ((41, .var 24) :: (40, zS) :: σf) c50 c116 w50.S2 = true := by decide +kernel
theorem e50b : edgeC 128 ((43, tS) :: (44, mS) :: (40, zS) :: σf) c50 c107 w50.S3 = true := by decide +kernel
theorem e50c : edgeC 128 ((42, qS) :: (43, tS) :: (44, mS) :: (40, zS) :: σf) c50 c84 w50.S4 = true := by decide +kernel
theorem e84a : edgeC 128 [(40, ad (.lit 192) (.var 40)), (42, ad (.lit (2 ^ 64 - 8)) (.var 42))] c84 c84 w84.S0 [(4, 0, 192)] = true := by decide +kernel
theorem e84b : edgeC 128 [(40, ad (.lit 192) (.var 40)), (41, eS)] c84 c116 w84.S1 [(4, 0, 192)] = true := by decide +kernel
theorem e84c : edgeC 128 [(40, ad (.lit 192) (.var 40))] c84 c107 w84.S2 [(4, 0, 192)] = true := by decide +kernel
theorem f84 : ∀ S ∈ [w84.S0, w84.S1, w84.S2], ∀ l < 24, ∀ t < 8, findWrite 4 (8 * l + t) S.mem = some (.lit 0, t) := by decide +kernel
theorem e107a : edgeC 128 [(40, ad (.lit 24) (.var 40)), (43, .bin .sub .W64 (.var 43) (.lit 1))] c107 c107 w107.S0 [(4, 0, 24)] = true := by decide +kernel
theorem e107b : edgeC 128 [(40, ad (.lit 24) (.var 40)), (41, eS)] c107 c116 w107.S1 [(4, 0, 24)] = true := by decide +kernel
theorem f107 : ∀ S ∈ [w107.S0, w107.S1, w116.S0], ∀ l < 3, ∀ t < 8, findWrite 4 (8 * l + t) S.mem = some (.lit 0, t) := by decide +kernel
theorem e116 : edgeC 128 [(41, ad (.var 41) (.lit 1))] c116 c120 w116.S0 [(4, 0, 24)] = true := by decide +kernel
theorem e120a : edgeC 128 [(48, .var 22), (49, bS)] c120 c243 w120.S1 [(3, 16, 24)] = true := by decide +kernel
theorem e120b : edgeC 128 (σ120 (.var 21)) c120 c220 w120.S2 [(3, 16, 24)] = true := by decide +kernel
theorem e120c : edgeC 128 (σ120 (ad (.lit 16) (.var 21))) c120 c143 w120.S3 [(3, 16, 24)] = true := by decide +kernel
theorem e143 : edgeC 128 σ143 c143 c159 w143.S2 = true := by decide +kernel
theorem e159 : edgeC 128 σ159 c159 c187 w159.S0 = true := by decide +kernel
theorem e187a : edgeC 128 σn c187 c143 w187.S0 [(4, 0, 24), (5, 0, 24)] = true := by decide +kernel
theorem e187b : edgeC 128 [] c187 c46 w187.S0 [(4, 0, 24), (5, 0, 24)] = true := by decide +kernel
theorem e220a : edgeC 128 σn c220 c220 w220.S2 [(4, 0, 24), (5, 0, 24)] = true := by decide +kernel
theorem e220b : edgeC 128 [] c220 c46 w220.S2 [(4, 0, 24), (5, 0, 24)] = true := by decide +kernel
theorem f220a : ∀ l < 3, ∀ t < 8, findWrite 4 (8 * l + t) w220.S2.mem = some (.lit 0, t) := by decide +kernel
theorem f220b : ∀ l < 3, ∀ t < 8, findWrite 5 (8 * l + t) w220.S2.mem = some (.load 4 (8 * l) 8, t) := by decide +kernel
theorem e243a : edgeC 128 [(48, ad (.var 48) (.lit 1))] c243 c243 w243.S1 = true := by decide +kernel
theorem e243b : edgeC 128 [] c243 c46 w243.S1 = true := by decide +kernel
theorem e46a : edgeC 128 [] c46 c271 w46.S0 = true := by decide +kernel
theorem e46b : edgeC 128 [(24, .var 41), (30, ad (.lit 32) (.var 30))] c46 c50 w46.S0 = true := by decide +kernel
theorem e271 : exitOk 128 c271.toCut w271.S0 (.var 16) [(0, 0, 128)] = true := by decide +kernel
theorem k271a : ∀ j < 3, ∀ t < 8, findWrite 3 (8 * j + t) w271.S0.mem = none := by decide +kernel

/-! ## The product -/

/-- The limbs of the element at region `4`, its ghosts, and the factor's. -/
def xL (l : Nat) : Sym := .load 4 (8 * l) 8
def xG (l : Nat) : Sym := .var (60 + l)
def pG (l : Nat) : Sym := if l = 0 then .var 33 else if l = 1 then .var 35 else .var 36

theorem net2 : acEq 3 (sv σ143 63) (net 2 Kernels.cl xL pG) = true ∧ acEq 3 (sv σ143 64) (net 2 Kernels.ch xL pG) = true := by decide +kernel
theorem net01 : ∀ l < 2, acEq 3 (sv σ159 (65 + l)) (net l Kernels.cl xG pG) = true ∧ acEq 3 (sv σ159 (67 + l)) (net l Kernels.ch xG pG) = true := by decide +kernel

/-- The third limb. -/
theorem out2 : acEq 4 (xo (.lit 0) (sv σ159 69)) (outA (shN (.var 64)) (.var 63) (.var 64) (.lit 0)) = true := by decide +kernel

/-- The product's limb `l` plus the word `x`. -/
def hiS (x : Sym) (l : Nat) : Sym := if l = 2 then xo x (.var 69) else outV (sh2 [.var 67, .var 68] l) (.var (65 + l)) (.var (67 + l)) x

theorem out5 : ∀ i < 24, (match findWrite 5 i w187.S0.mem with | some (v, t) => acEq 4 (xo (.lit 0) v) (hiS (.lit 0) (i / 8)) && t == i % 8 | none => false) = true := by decide +kernel
theorem out4 : ∀ i < 24, (match findWrite 4 i w187.S0.mem with | some (v, t) => acEq 4 v (hiS (xG (i / 8)) (i / 8)) && t == i % 8 | none => false) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.ExtendTable
