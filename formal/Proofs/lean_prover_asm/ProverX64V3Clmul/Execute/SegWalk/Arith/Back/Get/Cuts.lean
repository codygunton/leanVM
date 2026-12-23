module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cuts

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the cuts

`get(k)` reads the cell `k` (EBX, `cmovel`: `a` if DL is `2`, else `b`) by an inlined `observe`,
then tests its word for zero; `get(c)` reads `c` (`48(%rsp)`). Each `observe` reaches its cell by
the own ranges' tests and the page, or by `Segment::over`, then decides on the cell's state: kept,
given up on (`movb $1, 264(sa)`), or an `Event::Unwritten` pushed (`grow_one` if full). The cuts,
over the frame (region 0, ghost 17) and the segment (1, ghost 20), as `ObsAB.mk`'s:

| cut | directive | | regions |
|---|---|---|---|
| `KE` | 7713 (`.LBB520_1265`) | `get(k)`'s entry | |
| `KO`, `KC` | 7725, 7730 | `k` in the first own range: its slot, its cell | slot / cell |
| `KA` | 7737 (`_1271`) | the second own range's test | |
| `KS` | 7755 | `k` in the second range: its slot | slot |
| `KR`, `KV` | 7749 (after `over`), 7760 (`_1275`) | the cell, RAX | cell |
| `KG0`, `KGS` | 7793 (`_1284`), 7798 | the event's push, its slot | / slot |
| `KZ` | 7808 (`_1287`) | the zero test of `k`'s lanes (R13, RDX, R14) | |
| `CE` | 8551 (`_1288`) | `get(c)`'s entry | |
| `CO`, `CC` | 8562, 8566 | `c` in the first own range | slot / cell |
| `CT` | 8573 (`_1292`) | the second range's test | |
| `CS` | 8589 | `c` in the second range: its slot | slot |
| `CR`, `CV` | 8583 (after `over`), 8593 (`_1296`) | the cell | cell |
| `CG0`, `CGS` | 8625 (`_1305`), 8630 | the event's push, its slot | / slot |
| `XI` | 8641 (`_1432`) | the quotient's entry | |

The ghosts: `aa`, `ab`, `ac` (56, 57, 58: the frame's `32`, `24`, `48` and `96`), `a`'s state code
(64, the byte at `64(%rsp)`), `k` (75), `k`'s lanes (80, 81, 82: R13, `144(%rsp)`, R14), `c`'s
(83, 84, 85: `160`, `168`, `472(%rsp)`); the slot (60), the cell (63), the page's pointer (71), BL
or R14B (65), the events' length (66) and pointer (69), the event's slot (61).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ObsAB (mk keepR slotR cellR hiS offS cellAl shl5 evA)

@[expose] public section

/-- A cell's page, `x >> 16` of its `u32`. -/
def pageOf (x : Sym) : Sym := .bin .shr .W32 (.un .trunc .W32 x) (.lit 16)

/-- The page table's slot `i`, as the code forms its address. -/
def slotAt (i : Sym) : Sym := mkAdd64 (mkAdd64 (.load 1 72 8) (mkBin .mul .W64 i (.lit 8))) (.lit 0)

/-- A cell's offset in its page, `32 (x % 2^16)`, from the cell's low 16 bits `lo`. -/
def offOf (lo : Sym) : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 lo) (.lit 5)

/-- The own byte of the second range (`own(2)`'s test): `setae` (past `b`) or `seta` (below `a`),
merged into `x`'s and `y`'s low bytes, or-ed. -/
abbrev own2B (x y e a b : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 x (.ite (.not (.cmp .ult .W32 e b)) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 x (.ite (.not (.cmp .ult .W32 e b)) (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite (.and (.not (.cmp .ult .W32 a e)) (.not (.cmp .eq .W32 a e)))
        (.lit 1) (.lit 0))))

/-- `k`, `cmovel`'s choice: `a` (R12D) if DL (ghost 64) is `2`, else `b` (EBP). -/
def kSel : Sym := .ite (.cmp .eq .W8 (.var 64) (.lit 2)) (ObsAB.lo32 12) (ObsAB.lo32 7)

/-- `k`'s offset in its page, from EBX (`movl %ebx, %ecx; movzwl %cx, %ecx; shll $5`). -/
def offK : Sym := offOf (.un .trunc .W32 (.var 75))

/-- The slot of the cell in the ghost `x`'s page, as the code forms its address. -/
def slotG (x : Nat) : Sym := slotAt (hiS x)

/-- `k`'s cell (region 2) from the page's pointer (ghost 71). -/
def cellKAl : List (Sym × Nat × Int) :=
  [(mkAdd64 (.var 71) offK, 2, 0), (mkAdd64 (.var 71) (mkBin .mul .W64 offK (.lit 1)), 2, 0)]

/-- The frame's words every cut keeps: the segment, `aa`, `ab` (`ObsAB.eW`); `a`'s state code
(`64(%rsp)`'s byte, DL at the entry); `ac` (`48(%rsp)`, `96(%rsp)`). -/
def eWG : List Write :=
  ObsAB.eW ++ [⟨0, 72, 1, .var 64⟩, ⟨0, 56, 8, .var 58⟩, ⟨0, 104, 8, .var 58⟩]

/-- And `k`'s lanes 1, 2 at `144(%rsp)`, `160(%rsp)`. -/
def eWK : List Write := eWG ++ [⟨0, 152, 8, .var 81⟩, ⟨0, 168, 8, .var 82⟩]

/-- And `k`'s lane 1 at `144(%rsp)` alone (`get(c)`). -/
def eWC : List Write := eWG ++ [⟨0, 152, 8, .var 81⟩]

/-- `k`'s lanes in R13, RDX, R14. -/
def kL : List (Reg64 × Sym) := [(.r13, .var 80), (.rdx, .var 81), (.r14, .var 82)]

/-- `k`'s lanes 0, 2 in R13, R14 (`get(c)`). -/
def kL2 : List (Reg64 × Sym) := [(.r13, .var 80), (.r14, .var 82)]


/-! ## `get(k)` -/

def KE : Cut2 := mk 7713 [] ((.r10, .ptr 1 0) :: (.rdx, .var 64) :: keepR) eWG

def KO : Cut2 :=
  mk 7725 slotR ((.r10, .ptr 1 0) :: (.rax, hiS 75) :: (.rbx, .var 75) :: keepR) eWG
    [(slotG 75, 2, 0)] [2]

def KC : Cut2 :=
  mk 7730 cellR ((.r10, .ptr 1 0) :: (.rax, .var 71) :: (.rcx, offK) :: (.rbx, .var 75) :: keepR)
    eWG cellKAl [] [2]

def KA : Cut2 := mk 7737 [] ((.r10, .ptr 1 0) :: (.rbx, .var 75) :: keepR) eWG (ret := 7749)

def KS : Cut2 :=
  mk 7755 slotR ((.r10, .ptr 1 0) :: (.rcx, hiS 75) :: (.rbx, .var 75) :: (.r14, .var 65) ::
    keepR) eWG [(slotG 75, 2, 0)] [2]

def KR : Cut2 :=
  mk 7749 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 75) :: (.r14, .var 65) :: keepR) eWG [] [] [2]

def KV : Cut2 :=
  mk 7760 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 75) :: (.r14, .var 65) :: keepR) eWG [] [] [2]
    (ret := 7793)

def KG0 : Cut2 :=
  mk 7793 [] ((.r14, .var 66) :: (.rbx, .var 75) :: (.r13, .var 80) :: keepR) eWK

def KGS : Cut2 :=
  mk 7798 [(61, 8)] ((.rax, .var 69) :: (.rcx, shl5 66) :: (.r14, .var 66) :: (.rbx, .var 75) ::
    (.rdi, .ptr 1 0) :: (.r13, .var 80) :: keepR) eWK [(evA 69 66, 2, 0)]

def KZ : Cut2 := mk 7808 [] ((.rdi, .ptr 1 0) :: kL ++ keepR) eWG

/-! ## `get(c)` -/

def CE : Cut2 := mk 8551 [] ((.rdi, .ptr 1 0) :: kL ++ keepR) eWG

def CO : Cut2 :=
  mk 8562 slotR ((.rdi, .ptr 1 0) :: (.rax, hiS 58) :: kL2 ++ keepR) eWC [(slotG 58, 2, 0)] [2]

def CC : Cut2 :=
  { mk 8566 cellR ((.rdi, .ptr 1 0) :: (.rax, .var 71) :: (.rcx, offS 58) :: kL2 ++ keepR) eWC
      (cellAl 71 58) [] [2] with bounds := [ObsAB.alignB] }

def CT : Cut2 := mk 8573 [] ((.rdi, .ptr 1 0) :: (.rsi, .var 58) :: kL2 ++ keepR) eWC (ret := 8583)

def CS : Cut2 :=
  mk 8589 slotR ((.rdi, .ptr 1 0) :: (.rcx, hiS 58) :: (.rbx, .var 65) :: kL2 ++ keepR) eWC
    [(slotG 58, 2, 0)] [2]

def CR : Cut2 :=
  { mk 8583 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: kL2 ++ keepR) eWC [] [] [2] with
    bounds := [ObsAB.alignB] }

def CV : Cut2 :=
  { mk 8593 cellR ((.rax, .ptr 2 0) :: (.rbx, .var 65) :: kL2 ++ keepR) eWC [] [] [2] (ret := 8625) with
    bounds := [ObsAB.alignB] }

/-- `c`'s lanes at `160`, `168`, `472(%rsp)`. -/
def eWX : List Write := eWC ++ [⟨0, 168, 8, .var 83⟩, ⟨0, 176, 8, .var 84⟩, ⟨0, 480, 8, .var 85⟩]

def CG0 : Cut2 := mk 8625 [] ((.rbx, .var 66) :: kL2 ++ keepR) eWX

def CGS : Cut2 :=
  mk 8630 [(61, 8)] ((.rax, .var 69) :: (.rcx, shl5 66) :: (.rbx, .var 66) :: (.rdx, .ptr 1 0) ::
    kL2 ++ keepR) eWX [(evA 69 66, 2, 0)]

def XI : Cut2 := mk 8641 [] (kL2 ++ keepR) eWX

/-- The bounds panic, the zero's error path. -/
def panicI : Nat := 9665
def zeroI : Nat := 10497

/-- The jumps the walks meet (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(7718, 7737), (7720, 7737), (7724, 9665), (7735, 7808), (7736, 8545), (7744, 7750), (7749, 7760),
    (7754, 9665), (7768, 7782), (7770, 7803), (7772, 8541), (7775, 7785), (7778, 7785), (7781, 7805),
    (7784, 7803), (7789, 7793), (7802, 7805), (7812, 8551), (7813, 10497), (8550, 10497),
    (8555, 8573), (8557, 8573), (8561, 9665), (8571, 8638), (8572, 8640), (8580, 8584),
    (8583, 8593), (8588, 9665), (8600, 8614), (8602, 8640), (8604, 8636), (8608, 8618),
    (8611, 8618), (8613, 8640), (8617, 8640), (8621, 8625), (8635, 8640)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
