module

public import Elf.X64.Got
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Bus.X64.BodyKit.Frame
import ProverAsm.Heavy

/-!
# From the bus to the table sumcheck: the templates of the walks

Region `0` is the frame (`frameSize` bytes, at ghost 17; the code offset `o` is at `o + 8`). Ghosts start at 18. `t` is the table, a literal in the templates that index by it. The code adds the second and the third
form of a table with two copies of the same source (`addA`, `addB`): `b` says which copy a template is for.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.BodyKit (hasWord)

@[expose] public section

/-- `prove_execution`'s pinned code. -/
abbrev peCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- The jumps of the stretch: each one's directive and its target's. -/
def jt : List (Nat × Nat) := [(4858, 4864), (4863, 4868), (4876, 7891), (4882, 7896), (4890, 7907), (4907, 4935), (4934, 5274), (4942, 8009), (4944, 8009), (4946, 7552), (4960, 8018), (4968, 7547), (4985, 4910),
  (4999, 6806), (5001, 5069), (5010, 5050), (5016, 5023), (5022, 5050), (5047, 5035), (5049, 5069), (5065, 5069), (5068, 5057), (5072, 5078), (5086, 5250), (5089, 5099), (5103, 5107), (5110, 7579), (5112, 7573),
  (5127, 4910), (5141, 6806), (5143, 5210), (5152, 5191), (5158, 5165), (5164, 5191), (5188, 5176), (5190, 5210), (5206, 5210), (5209, 5198), (5213, 5221), (5228, 5262), (5231, 5241), (5245, 4908), (5249, 4908),
  (5261, 5090), (5273, 5232), (5279, 5282)]

/-- The directives where a walk stops: the cuts, and the entries of the panics, which no run reaches. -/
def cuts : List Nat := [4908, 4910, 4935, 5035, 5250, 5262, 5050, 5057, 5069, 5078, 5099, 5107, 5176, 5191, 5198, 5210, 5221, 5241, 5274, 5282, 7896, 7907, 8009, 7552, 8018, 7547, 6806, 7579, 7573]

/-- The word at offset `o` of the frame. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- Consecutive words of the frame from `o`, the ghosts from `g`. -/
abbrev fws (o g : Nat) : Nat → List Write
  | 0 => []
  | n + 1 => fw o (.var g) :: fws (o + 8) (g + 1) n

/-- Consecutive words of region `r` from `o`. -/
abbrev rws (r o g : Nat) : Nat → List Write
  | 0 => []
  | n + 1 => ⟨r, o, 8, .var g⟩ :: rws r (o + 8) (g + 1) n

/-- **A template**: directive `i`, the registers beyond RSP, the words, the regions after the frame, and the offsets of the frame that the code uses as aligned addresses. -/
abbrev tm (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ro : List Nat := []) (labels : List (Label × Nat) := []) (vregs : List (RegMm × List Sym) := [])
    (al : List (Nat) := []) (aliases : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := (17, 2896) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  labels := labels
  ro := ro
  vregs := vregs
  aliases := aliases
  bounds := al.map fun o ↦ alignFactAt 0 (o + 8) 16
  ret := ret

/-- A template with the facts `bd` besides the alignment of the frame. -/
abbrev tmB (bd : List (Sym × Nat)) (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat)) (ro : List Nat) (labels : List (Label × Nat)) (vregs : List (RegMm × List Sym)) (al : List Nat) (aliases : List (Sym × Nat × Int)) : Cut2 :=
  { tm i ret regs words rs ro labels vregs al aliases with bounds := bd ++ al.map fun o ↦ alignFactAt 0 (o + 8) 16 }

/-- A pointer to offset `o` of the frame. -/
abbrev fp (o : Nat) : Sym := .ptr 0 ((o + 8 : Nat) : Int)

/-! ## Up to the loop -/

abbrev cXi : Cut2 := tm 4854 4868 [(.rbx, .var 18)] [⟨0, 968, 1, .lit 0⟩] (al := [928])
abbrev cPow : Cut2 := tm 4868 4873 [(.rbx, .var 18)] []
abbrev cArr : Cut2 := tm 4873 4875 [(.rbx, .var 19)] [⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] [1] [(gotLabel "malloc", 1)]
abbrev cPre : Cut2 := tm 4875 7895 [(.rbx, .var 18), (.rax, .var 19)] [fw 544 (.lit 6), fw 312 (.lit 3), fw 536 (.var 20), fw 304 (.var 21), fw 568 (.lit 6), fw 560 (.var 22), fw 592 (.lit 6), fw 584 (.var 23)]

/-! ## A table: the first form -/

/-- The head of the loop: the spans in region 1, the powers in region 2. -/
abbrev cHead (t : Nat) : Cut2 := tm 4935 4959 [(.rbx, .ptr 1 0), (.rdi, .ptr 2 0), (.r13, fp 1344), (.r12, fp 848), (.r15, .lit t)]
  ([fw 144 (.var 20), fw 136 (.lit 6), fw (2008 + 8 * t) (.var 21), fw 88 (.var 22)] ++ rws 1 (16 * t) 23 2 ++ rws 2 0 25 3) [(18, 96), (19, 72)] [1, 2] (al := [848])

/-- After the first form, in the nine words at 1344. -/
abbrev cFst (t : Nat) : Cut2 := tm 4959 4983 [(.r13, fp 1344), (.r12, fp 848), (.r14, .var 19), (.r15, .lit t), (.rbx, .var 20), (.rbp, .var 21)]
  (fws 1344 30 9 ++ [fw 72 (.lit 6), fw 232 (.var 22), fw 472 (.ptr 1 24)] ++ rws 1 24 25 3) [(18, 72)] [1] (al := [848])

/-! ## The sum of a form with the next one -/

/-- Directive `i` of the first copy, or `j` of the second. -/
abbrev at2 (b : Bool) (i j : Nat) : Nat := if b then j else i

/-- The registers that the sum keeps: the table, its first column, and in the second copy the number of products. -/
abbrev keepR : Bool → List (Reg64 × Sym)
  | false => [(.r15, .var 18), (.rbp, .var 19)]
  | true => [(.r15, .var 18), (.rbp, .var 19), (.rbx, .var 20)]

/-- The register of the constant's third limb. -/
abbrev topR (b : Bool) : Reg64 := if b then .r11 else .rbx

/-- What the sum carries over the loops: the new form's capacity (30), buffer (31), number of products (35), constant (36 to 38). -/
abbrev carR (b : Bool) : List (Reg64 × Sym) := keepR b ++ [(.r14, .var 30), (.r13, .var 31), (.r12, .var 35), (topR b, .var 38)]

abbrev carV : List (RegMm × List Sym) := [(.mm3, [.var 36, .var 37])]

abbrev cSum (b : Bool) : Cut2 := tm (at2 b 4983 5125) 0 (keepR b) (fws 1344 30 9 ++ [fw 336 (.var 21), fw 328 (.var 22)])

/-- Four elements: RAX the running form's buffer (22), R13 the new one's, R9 the offset (23), of which regions 1 and 2 are the windows. -/
abbrev cQuad (b : Bool) : Cut2 := tm (at2 b 5035 5176) 0
  (carR b ++ [(.rax, .var 22), (.r9, .var 23), (.r10, .var 24), (.r8, .var 25), (.rdi, .var 26), (.rcx, .var 27), (.rdx, .var 28), (.rsi, .var 29)]) [] [(40, 96), (41, 96)] [2] (vregs := carV)
  (aliases := [(.bin .add .W64 (.var 22) (.var 23), 1, 0), (.bin .add .W64 (.var 31) (.var 23), 2, 0)])

/-- Before the elements one by one. -/
abbrev cRest (b : Bool) : Cut2 := tm (at2 b 5050 5191) 0 (carR b ++ [(.rax, .var 22), (.rcx, .var 27), (.rdx, .var 28), (.rsi, .var 29)]) [] (vregs := carV)

/-- One element: RSI at region 1, RDX after region 2, RAX and RCX the ends. -/
abbrev cOne (b : Bool) : Cut2 := tm (at2 b 5057 5198) 0 (carR b ++ [(.rax, .var 22), (.rcx, .var 27), (.rdx, .ptr 2 24), (.rsi, .ptr 1 0)]) [] [(40, 24), (41, 24)] [2] (vregs := carV)

/-- The new form's coefficients are added: their buffer is freed. -/
abbrev cFree (b : Bool) : Cut2 := tm (at2 b 5069 5210) (at2 b 5077 5219) (carR b) [⟨1, 0, 8, .label "free"⟩] [(40, 8)] [1] [(gotLabel "free", 1)] carV [1680]

/-- After `free`: the constant's limbs again in XMM3. -/
abbrev cBack (b : Bool) : Cut2 := tm (at2 b 5077 5219) 0 (keepR b ++ [(.r14, .label "free"), (.r12, .var 35), (if b then .r13 else .rbx, .var 38)]) [fw 1680 (.var 36), fw 1688 (.var 37)] (al := [1680])

/-- What both copies have at the sum of the constants: the running form's capacity (21), number of products (22 or RBX) and address (23), the new products' at 24. -/
abbrev constW : Bool → List Write
  | false => fws 368 25 3 ++ [fw 344 (.var 21), fw 352 (.var 23), fw 192 (.var 24), ⟨1, 0, 8, .label "memcpy"⟩, fw 360 (.var 22)]
  | true => fws 368 25 3 ++ [fw 344 (.var 21), fw 352 (.var 23), fw 192 (.var 24), ⟨1, 0, 8, .label "memcpy"⟩]

/-- The constant, and the copy of the products where there is room. -/
abbrev cRoom (b : Bool) : Cut2 := tm (at2 b 5078 5221) (at2 b 5099 5241) (keepR b ++ [(.r14, .label "free"), (.r12, .var 35), (topR b, .var 38)]) (constW b) [(40, 8)] [1] [(gotLabel "memcpy", 1)] carV [368]

/-- The growth of the products' buffer. -/
abbrev cGrow (b : Bool) : Cut2 := tm (at2 b 5250 5262) (at2 b 5258 5270) [(.r15, .var 18), (.rbp, .var 19), (.rbx, .var 20), (.r12, .var 35)] []

/-- The copy after the growth. -/
abbrev cGrown (b : Bool) : Cut2 := tm (at2 b 5258 5270) (at2 b 5099 5241) ((keepR false) ++ [(.r12, .var 35)])
  [fw 360 (.var 22), fw 352 (.var 23), fw 192 (.var 24), ⟨1, 0, 8, .label "memcpy"⟩, ⟨2, 0, 8, .label "free"⟩] [(40, 8), (41, 8)] [1, 2] [(gotLabel "memcpy", 1), (gotLabel "free", 2)]

/-- The products are copied: their buffer is freed. -/
abbrev cProds (b : Bool) : Cut2 := tm (at2 b 5099 5241) (at2 b 5107 5249) (keepR false ++ [(.r14, .label "free"), (.r12, .var 35), (.r13, .var 31), (.rbx, .var 22)]) [fw 112 (.var 21), fw 192 (.var 24)]

/-- The call for the third form. -/
abbrev cThd (t : Nat) : Cut2 := tm 5107 5125 [(.r13, fp 1344), (.r15, .lit t), (.rbp, .var 19), (.rbx, .var 20)] ([fw 288 (.lit 6), fw 920 (.lit 3), fw 456 (.var 22), fw 1256 (.ptr 1 48)] ++ rws 1 48 25 3) [(18, 72)] [1] (al := [848])

/-- The end of the second copy, after `free`. -/
abbrev cJmp : Cut2 := tm 5249 0 [(.r15, .var 18), (.rbp, .var 19), (.r13, .var 20)] []

/-- The walk of the store passes the label 4910. -/
def cutsS : List Nat := [4935, 5274]

/-- The input is stored in region 1. -/
abbrev cStore (t : Nat) : Cut2 := tm 4908 0 [(.r15, .lit t), (.rbp, .var 19), (.r13, .var 20)]
  (fws 320 30 9 ++ [fw 120 (.var 21), fw 80 (.ptr 1 0), fw 160 (.var 22), fw 104 (.var 23), fw 96 (.var 24), fw 464 (.var 25)]) [(18, 576)]

/-! ## The end -/

abbrev cEnd : Cut2 := tm 5274 5282 [(.r14, .var 18), (.rdi, .var 19), (.rbx, .var 20)] [fw 296 (.lit 3), ⟨1, 0, 8, .label "free"⟩] [(40, 8)] [1] [(gotLabel "free", 1)]
abbrev cCall : Cut2 := tm 5282 5290 [(.r14, .var 18), (.rbx, .var 20)] [fw 512 (.var 21), fw 520 (.var 22)]

/-! ## What the walks give -/

/-- **What a leaf gives**: where it is, conditions that hold there, registers, words of eight bytes, a vector register's lanes, and the ranges that the walk wrote. RSP is at offset `o` of region `0`. -/
structure Exp where
  stop : Stop
  o : Nat
  conds : List (SBool × Bool)
  regs : List (Reg64 × Sym)
  words : List Write
  lim : List (Nat × Nat × Nat)
  vregs : List (RegMm × List Sym)

/-- At a directive; `fl` has the ranges of the frame by code offsets, `ol` those of other regions. -/
abbrev here (i : Nat) (conds : List (SBool × Bool)) (regs : List (Reg64 × Sym)) (words : List Write) (fl : List (Nat × Nat)) (vregs : List (RegMm × List Sym) := []) (ol : List (Nat × Nat × Nat) := []) : Exp :=
  ⟨.at i, 8, conds, regs, words, fl.map (fun r ↦ (0, r.1 + 8, r.2 + 8)) ++ ol, vregs⟩

/-- At a call. -/
abbrev into (l : Label) (ret : Nat) (conds : List (SBool × Bool)) (regs : List (Reg64 × Sym)) (words : List Write) (fl : List (Nat × Nat)) : Exp :=
  ⟨.call l ret, 0, conds, regs, words, (0, 0, 8) :: fl.map (fun r ↦ (0, r.1 + 8, r.2 + 8)), []⟩

/-- The leaf has all of it. -/
def Exp.ok (A : Cut2) (lf : Leaf) (e : Exp) : Bool :=
  decide (lf.stop = e.stop) && decide (lf.S.reg .rsp = some (.ptr 0 (e.o : Int))) && writesWithin lf.S e.lim && e.conds.all (fun c ↦ decide (c ∈ lf.conds)) && e.regs.all (fun r ↦ decide (lf.S.reg r.1 = some r.2)) &&
    e.words.all (fun w ↦ Nat.beq w.n 8 && Nat.blt w.r A.rs.length && hasWord A lf.S w.r w.off w.v) && e.vregs.all (fun v ↦ decide (lf.S.vreg v.1 = some v.2)) && Nat.ble e.o 8

/-- The leaves, one by one. -/
def allOk (A : Cut2) : List Leaf → List Exp → Bool
  | [], [] => true
  | lf :: lv, e :: es => e.ok A lf && allOk A lv es
  | _, _ => false

/-- **The walk from `A` has the leaves `es`**, with the jumps `js`. -/
def walkOkJ (js : List (Nat × Nat)) (cs : List Nat) (A : Cut2) (es : List Exp) : Bool :=
  match run peCode js cs A.i A.S with
  | some lv => allOk A lv es
  | none => false

/-- The same, by default with the jumps of this stretch. -/
abbrev walkOk (cs : List Nat) (A : Cut2) (es : List Exp) (j : List (Nat × Nat) := jt) : Bool := walkOkJ j cs A es

/-- `v = 0`, as `test` has it. -/
abbrev isZ (v : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 v v) (.lit 0)
/-- `a = b`. -/
abbrev isE (a b : Sym) : SBool := .cmp .eq .W64 a b
/-- `a > b`. -/
abbrev isG (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))
abbrev ad (a b : Sym) : Sym := .bin .add .W64 a b
abbrev xo (a b : Sym) : Sym := .bin .xor .W64 a b
abbrev ml (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
/-- No capacity is this number. -/
abbrev none1 : Sym := .lit 18446744073709551615
abbrev scaledL : Label := "_RNvMs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leafNtB5_7BusForm6scaled"
abbrev handleL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"
abbrev growL : Label := "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"
abbrev proveL : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5prove"

abbrev eXi : List Exp := [into "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex" 4868 [] [(.rbx, .var 18), (.rdi, fp 928), (.rsi, fp 960)] [fw 960 (.lit 0)] [(240, 248), (272, 280), (960, 968)]]
abbrev ePow : List Exp := [into "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers" 4873 [] [(.rbx, .var 18), (.rdi, fp 296), (.rsi, fp 928), (.rdx, .lit 3)] [] []]
abbrev eArr : List Exp := [into "malloc" 4875 [] [(.rbx, .var 19), (.rdi, .lit 576)] [] []]
/-- The ranges that the code before the loop writes. -/
abbrev preW : List (Nat × Nat) := [(72, 96), (136, 144), (224, 240), (288, 296), (456, 480), (920, 928), (1256, 1264)]
abbrev ePre : List Exp := [into handleL 7895 [(isZ (.var 19), true)] [(.rdi, .lit 8)] [] preW,
  here 4935 [(isZ (.var 19), false)] [(.rbx, .var 18), (.rdi, .var 21), (.r13, fp 1344), (.r12, fp 848), (.r15, .lit 0)]
    [fw 136 (.lit 6), fw 80 (.var 19), fw 88 (.var 20), fw 72 (.lit 6), fw 920 (.lit 3), fw 232 (.var 22), fw 472 (ad (.var 21) (.lit 24)), fw 288 (.lit 6), fw 456 (.var 23), fw 1256 (ad (.var 21) (.lit 48)), fw 464 (.var 21)] preW]
/-- The address of entry `t` of an array of forms. -/
abbrev formP (g t : Nat) : Sym := if t = 0 then .var g else ad (.var g) (.lit (72 * t))
abbrev eHead (t : Nat) : List Exp := [here 8009 [(.cmp .addC .W64 (.var 23) (.var 24), true)] [] [] [], here 8009 [(isG (ad (.var 23) (.var 24)) (.var 20), true)] [] [] [],
  into scaledL 4959 [] [(.r15, .lit t), (.rbp, .var 23), (.rbx, .var 24), (.r14, .var 21), (.r13, fp 1344), (.r12, fp 848), (.rdi, fp 1344), (.rsi, formP 22 t), (.rdx, fp 848)] (fws 848 25 3) [(848, 872)]]
abbrev eFst (t : Nat) : List Exp := [here 8018 [(isE (.var 30) none1, true)] [] [] [],
  into scaledL 4983 [] [(.r15, .lit t), (.rbp, .var 21), (.r13, fp 1344), (.r12, fp 848), (.rdi, fp 1344), (.rsi, formP 22 t), (.rdx, fp 848)] (fws 848 25 3 ++ fws 320 30 9 ++ [fw 104 (.var 19), fw 160 (.var 20)])
    [(104, 112), (160, 168), (320, 392), (848, 872)]]
/-- `n - 1`, and the numbers that the code makes of it before the turns of four. -/
abbrev less1 : Sym := .bin .bzhi .W64 (ad (.var 32) (.lit 2305843009213693951)) (.lit 2305843009213693757)
abbrev fours : Sym := .bin .and .W64 (ad less1 (.lit 1)) (.lit 4611686018427387900)
abbrev bytes4 : Sym := ad (ml fours 8) (ml (ml fours 8) 2)
abbrev sumW : List (Nat × Nat) := [(112, 120), (192, 200), (816, 824), (848, 856)]
abbrev sumK : List Write := [fw 112 (.var 33), fw 192 (.var 34)]
abbrev eSum (b : Bool) : List Exp :=
  let small := here (at2 b 5050 5191) [(isZ (.var 32), false)] (carR b ++ [(.rax, .var 22), (.rcx, .var 32), (.rdx, .var 31), (.rsi, .var 22)]) sumK sumW carV
  let big := here (at2 b 5035 5176) [(.cmp .ult .W64 less1 (.lit 3), false), (isZ (.var 32), false)]
    (carR b ++ [(.rax, .var 22), (.r9, .lit 0), (.r10, fours), (.r8, fours), (.rdi, ad less1 (.lit 1)), (.rcx, .var 32), (.rdx, ad bytes4 (.var 31)), (.rsi, ad (.var 22) bytes4)]) sumK sumW carV
  [here 4910 [(isE (.var 30) none1, true)] [] [] sumW, here 6806 [(.not (isE (.var 21) (.var 32)), true)] [] [] sumW, here (at2 b 5069 5210) [(isZ (.var 32), true)] (carR b) sumK sumW carV, small, big, small, big]
/-- Each word of region 1 is added to that of region 2. -/
abbrev xors (o : Nat) : Nat → List Write
  | 0 => []
  | n + 1 => ⟨1, o, 8, xo (.load 1 o 8) (.load 2 o 8)⟩ :: xors (o + 8) n
abbrev more4 : SBool := .not (isE (ad (.lit 18446744073709551612) (.var 24)) (.lit 0))
abbrev restR (b : Bool) : List (Reg64 × Sym) := carR b ++ [(.rax, .var 22), (.rcx, .var 27), (.rdx, .var 28), (.rsi, .var 29)]
abbrev eQuad (b : Bool) : List Exp := [here (at2 b 5035 5176) [(more4, true)] (restR b ++ [(.r9, ad (.lit 96) (.var 23)), (.r10, ad (.lit 18446744073709551612) (.var 24)), (.r8, .var 25), (.rdi, .var 26)]) (xors 0 12) [] carV [(1, 0, 96)],
  here (at2 b 5069 5210) [(isE (.var 26) (.var 25), true), (more4, false)] (carR b) (xors 0 12) [] carV [(1, 0, 96)], here (at2 b 5050 5191) [(isE (.var 26) (.var 25), false), (more4, false)] (restR b) (xors 0 12) [] carV [(1, 0, 96)]]
abbrev bytesN : Sym := ad (.bin .shl .W64 (.var 27) (.lit 3)) (ml (.bin .shl .W64 (.var 27) (.lit 3)) 2)
abbrev eRest (b : Bool) : List Exp := [here (at2 b 5057 5198) [] (carR b ++ [(.rax, ad bytesN (.var 22)), (.rcx, ad (.var 31) bytesN), (.rdx, ad (.lit 24) (.var 28)), (.rsi, .var 29)]) [] [] carV]
abbrev eOne (b : Bool) : List Exp := [here (at2 b 5069 5210) [(isE (.ptr 1 24) (.var 22), true)] (carR b) (xors 0 3) [] carV [(1, 0, 24)],
  here (at2 b 5057 5198) [(.not (isE (.ptr 2 24) (.var 27)), true), (isE (.ptr 1 24) (.var 22), false)] (carR b ++ [(.rax, .var 22), (.rcx, .var 27), (.rdx, .ptr 2 48), (.rsi, .ptr 1 24)]) (xors 0 3) [] carV [(1, 0, 24)],
  here (at2 b 5069 5210) [(.not (isE (.ptr 2 24) (.var 27)), false)] (carR b) (xors 0 3) [] carV [(1, 0, 24)]]
abbrev eFree (b : Bool) : List Exp := [here (at2 b 5078 5221) [(isZ (.var 30), true)] (keepR b ++ [(.r14, .label "free"), (.r12, .var 35), (topR b, .var 38)]) [] [(1680, 1696)] carV,
  into "free" (at2 b 5077 5219) [(isZ (.var 30), false)] (keepR b ++ [(.r14, .label "free"), (.r12, .var 35), (if b then .r13 else .rbx, .var 38), (.rdi, .var 31)]) [fw 1680 (.var 36), fw 1688 (.var 37)] [(1680, 1696)]]
abbrev eBack (b : Bool) : List Exp := [here (at2 b 5078 5221) [] (keepR b ++ [(.r14, .label "free"), (.r12, .var 35), (topR b, .var 38)]) [] [] carV]
abbrev len0 : Bool → Nat
  | false => 22
  | true => 20
abbrev sums : List Write := [fw 368 (xo (.var 36) (.var 25)), fw 376 (xo (.var 37) (.var 26)), fw 384 (xo (.var 27) (.var 38))]
abbrev five (v : Sym) : Sym := ad (ml v 8) (ml (ml v 8) 4)
abbrev eRoom (b : Bool) : List Exp :=
  let full := isG (.var 35) (.bin .sub .W64 (.var 21) (.var (len0 b)))
  let rs : List (Reg64 × Sym) := [(.r15, .var 18), (.rbp, .var 19), (.r12, .var 35), (.rbx, .var (len0 b))]
  [here (at2 b 5250 5262) [(full, true)] rs sums [(368, 392)], here (at2 b 5099 5241) [(isZ (.var 35), true), (full, false)] (rs ++ [(.r14, .label "free"), (.r13, fp 1344)]) sums [(368, 392)],
    into "memcpy" (at2 b 5099 5241) [(isZ (.var 35), false), (full, false)]
      (rs ++ [(.r14, .label "free"), (.r13, fp 1344), (.rdi, ad (.var 23) (.bin .shl .W64 (ad (.var (len0 b)) (ml (.var (len0 b)) 4)) (.lit 3))), (.rsi, .var 24), (.rdx, five (.var 35))]) sums [(368, 392)]]
abbrev eGrow (b : Bool) : List Exp := [into growL (at2 b 5258 5270) [] [(.r15, .var 18), (.rbp, .var 19), (.r12, .var 35), (.rdi, fp 344), (.rsi, .var 20), (.rdx, .var 35), (.rcx, .lit 8), (.r8, .lit 40)] [] []]
abbrev eGrown (b : Bool) : List Exp := [into "memcpy" (at2 b 5099 5241) []
  [(.r15, .var 18), (.rbp, .var 19), (.r12, .var 35), (.rbx, .var 22), (.r14, .label "free"), (.r13, fp 1344), (.rdi, ad (.var 23) (.bin .shl .W64 (ad (.var 22) (ml (.var 22) 4)) (.lit 3))), (.rsi, .var 24), (.rdx, five (.var 35))] [] []]
abbrev eProds (b : Bool) : List Exp :=
  let rs : List (Reg64 × Sym) := [(.r15, .var 18), (.rbp, .var 19), (.r13, .var 31), (.rbx, ad (.var 35) (.var 22))]
  [here (at2 b 5107 4908) [(isE (.var 21) (.lit 0), true)] rs [fw 360 (ad (.var 35) (.var 22))] [(360, 368)], into "free" (at2 b 5107 5249) [(isE (.var 21) (.lit 0), false)] (rs ++ [(.rdi, .var 24)]) [fw 360 (ad (.var 35) (.var 22))] [(360, 368)]]
abbrev eThd (t : Nat) : List Exp := [into scaledL 5125 [] [(.r15, .lit t), (.rbp, .var 19), (.rbx, .var 20), (.r13, fp 1344), (.r12, fp 848), (.rdi, fp 1344), (.rsi, formP 22 t), (.rdx, fp 848)] (fws 848 25 3) [(848, 872)]]
abbrev eJmp : List Exp := [here 4908 [] [(.r15, .var 18), (.rbp, .var 19), (.r13, .var 20)] [] []]
/-- The twelve words of entry `t`: the form, the columns' slice and number, the height. -/
abbrev entryW (t : Nat) : List Write := rws 1 (96 * t) 30 9 ++ [⟨1, 96 * t + 72, 8, ad (.var 21) (.bin .shl .W64 (.var 19) (.lit 4))⟩, ⟨1, 96 * t + 80, 8, .var 22⟩, ⟨1, 96 * t + 88, 8, .var 23⟩]
abbrev eStore (t : Nat) : List Exp := [here (if t = 5 then 5274 else 4935) [] ((if t = 5 then [(.r14, .ptr 1 0)] else [(.r15, .lit (t + 1))]) ++ [(.rbx, .var 24), (.rdi, .var 25), (.r13, .var 20), (.r12, fp 848)]) (entryW t) [(1712, 1784)] []
  [(1, 96 * t, 96 * t + 96)]]
abbrev eEnd : List Exp := [into "free" 5282 [] [(.r14, .var 18), (.rbx, .var 20), (.rdi, .var 19)] [fw 1344 (.lit 6), fw 1352 (.var 18), fw 1360 (.lit 6)] [(1344, 1368)]]
abbrev eCall : List Exp := [into proveL 5290 [] [(.r14, .var 18), (.rbx, .var 20), (.rdi, fp 1712), (.rsi, .var 18), (.rdx, .var 21), (.rcx, .var 22), (.r8, fp 960)] [] []]

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
