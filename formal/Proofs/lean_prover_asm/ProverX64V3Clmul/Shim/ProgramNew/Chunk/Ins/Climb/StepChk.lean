module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# A level of the climb: the walks' checks

Each walk of a level, for every parent index `pi` and parent length `n`, is checked here by one
`decide +kernel` per family: the walk's leaves have the expected shape (`run … = some [...]`) and
each leaf passes its edge's checks (registers, words, regions, writes, the frame) and states the
memory facts the proofs read (`findWrite`). The proofs (`Step*.lean`) take a family's check for
their `pi` and `n` and read the facts off it (`*_sound`).

A leaf's checks:

- `callLeaf`: a call of `l` returning to `B`, its arguments `RDI = q + od`, `RSI = q' + os`,
  `RDX = len`, the frame's writes `lim`, `callOk2` under `σ`.
- `atLeaf`: at `B`, `edgeOk2` (by `edgeOkF`) under `σ` with new regions from `p`, the writes `lim`.
- `wordsAt S r o v n`: the leaf's writes put `v` (`n` bytes) at `o` of region `r`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The leaves' checks -/

/-- A walk of one leaf passing `P`. -/
def m1 (w : Option (List Leaf)) (P : Leaf → Bool) : Bool :=
  match w with
  | some [l] => P l
  | _ => false

/-- A walk of two leaves passing `P`. -/
def m2 (w : Option (List Leaf)) (P : Leaf → Leaf → Bool) : Bool :=
  match w with
  | some [l0, l1] => P l0 l1
  | _ => false

/-- A walk of three leaves passing `P`. -/
def m3 (w : Option (List Leaf)) (P : Leaf → Leaf → Leaf → Bool) : Bool :=
  match w with
  | some [l0, l1, l2] => P l0 l1 l2
  | _ => false

theorem m1_spec {w : Option (List Leaf)} {P : Leaf → Bool} (h : m1 w P = true) :
    ∃ l, w = some [l] ∧ P l = true := by
  unfold m1 at h; split at h
  · exact ⟨_, rfl, h⟩
  · exact absurd h Bool.false_ne_true

theorem m2_spec {w : Option (List Leaf)} {P : Leaf → Leaf → Bool} (h : m2 w P = true) :
    ∃ l0 l1, w = some [l0, l1] ∧ P l0 l1 = true := by
  unfold m2 at h; split at h
  · exact ⟨_, _, rfl, h⟩
  · exact absurd h Bool.false_ne_true

theorem m3_spec {w : Option (List Leaf)} {P : Leaf → Leaf → Leaf → Bool} (h : m3 w P = true) :
    ∃ l0 l1 l2, w = some [l0, l1, l2] ∧ P l0 l1 l2 = true := by
  unfold m3 at h; split at h
  · exact ⟨_, _, _, rfl, h⟩
  · exact absurd h Bool.false_ne_true

/-- The leaf's writes hold `v`'s `n` bytes at `o` of region `r`. -/
def wordsAt (S : SState) (r o : Nat) (v : Sym) (n : Nat) : Bool :=
  (List.range n).all fun t ↦ findWrite r (o + t) S.mem == some (v, t)

/-- The leaf's writes in region `r` (of `sz` bytes) are within the ranges `ok`: each written byte,
not each of the region's, which would search the writes `sz` times. -/
def onlyIn (S : SState) (r sz : Nat) (ok : List (Nat × Nat)) : Bool :=
  S.mem.all fun w ↦ !Nat.beq w.r r || (List.range w.n).all fun i ↦ decide (sz ≤ w.off + i) ||
    ok.any fun q ↦ decide (q.1 ≤ w.off + i ∧ w.off + i < q.2)

/-- **A call leaf** of `l` returning to `B`: `memmove(q + od, q' + os, len)`, the walk writing `lim`. -/
def callLeaf (A B : Cut2) (l : Label) (σ : List (Nat × Sym)) (p : Nat)
    (lim : List (Nat × Nat × Nat)) (q od q' os len : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .call l B.i) && decide (A.ret = B.i) &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr q od) &&
    lf.S.reg .rsi == some (.ptr q' os) && lf.S.reg .rdx == some (.lit len) &&
    writesWithin lf.S lim && callOk2 σ [] [] A B p lf.S lim [(q, od, od + len)] [] &&
    (A.dirty ++ [(0, 0, fsz)]).all (covered σ [] A B) && decide (B.rs.length ≤ p) &&
    B.aliases.isEmpty && B.bounds.isEmpty

/-- `A`'s dirty ranges and the writes `lim` lie in `B`'s dirty ranges, or in a node's region (from
`11`: the heap, which the proofs place in the function's blocks). -/
def covH (σ : List (Nat × Sym)) (A B : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (A.dirty ++ lim).all fun q ↦ covered σ [] A B q || decide (11 ≤ q.1)

/-- **A leaf at `B`**: under `σ`, new regions from `p`, the writes `lim`. -/
def atLeaf (A B : Cut2) (σ : List (Nat × Sym)) (p : Nat) (lim : List (Nat × Nat × Nat)) (lf : Leaf) :
    Bool :=
  decide (lf.stop = .at B.i) && edgeOkF 18 σ A B p lf.S lim && covH σ A B lim

/-- The ranges of stores `ws` (offset, value, bytes) in region `r`. -/
def wsLim (r : Nat) (ws : List (Nat × Sym × Nat)) : List (Nat × Nat × Nat) :=
  ws.map fun q ↦ (r, q.1, q.1 + q.2.2)

/-- The leaf stored `ws` in region `r` (of a node, 464 bytes) and wrote nothing else there. -/
def storesOk (S : SState) (r : Nat) (ws : List (Nat × Sym × Nat)) : Bool :=
  ws.all (fun q ↦ wordsAt S r q.1 q.2.1 q.2.2) && onlyIn S r 464 (ws.map fun q ↦ (q.1, q.1 + q.2.2))

/-- **A call leaf with stores**: the frame and the stores `ws` in region `rW` written, then a copy of
`len` bytes from `os` of region `rS` to `od` of region `rD`. -/
def callSt (A B : Cut2) (l : Label) (σ : List (Nat × Sym)) (p rW : Nat) (ws : List (Nat × Sym × Nat))
    (rD od rS os len : Nat) (lf : Leaf) : Bool :=
  callLeaf A B l σ p ((0, 0, fsz) :: wsLim rW ws) rD od rS os len lf && storesOk lf.S rW ws

/-- **A cut leaf with stores**: the frame and the stores `ws` in region `rW` written. -/
def atSt (A B : Cut2) (σ : List (Nat × Sym)) (p rW : Nat) (ws : List (Nat × Sym × Nat)) (lf : Leaf) :
    Bool :=
  atLeaf A B σ p ((0, 0, fsz) :: wsLim rW ws) lf && storesOk lf.S rW ws

/-- The entry's `Vec` stored at `o`: capacity, buffer, length. -/
def entWs (o : Nat) : List (Nat × Sym × Nat) :=
  [(o, .var 91, 8), (o + 8, .var 92, 8), (o + 16, .var 93, 8)]

/-- **A dead leaf** at `i`: its last condition `c` holds `b`. -/
def deadLeaf (i : Nat) (c : SBool) (b : Bool) (lf : Leaf) : Bool :=
  decide (lf.stop = .at i) && decide ((c, b) ∈ lf.conds)

/-- `RAX` (ghost `125`) at the climb, for the split's side word. -/
def σside (pi : Nat) : List (Nat × Sym) := if sgt pi then [(125, .reg .rax)] else []

/-- The `_330` panic's condition: the split's height in R14 and R11 differ. -/
def c330 : SBool := .not (.cmp .eq .W64 (.var 90) (.var 90))

/-! ## A non-full parent -/

/-- The walk from the climb. -/
def wC (pi n : Nat) : Option (List Leaf) := run code jt lcuts (Clk pi n).i (Clk pi n).S

/-- **From the climb, a non-full parent**: the keys' `memmove` (`pi < n`), or (`pi = n`) the
entry's `Vec` stored, to `KL`. -/
def okC (pi n : Nat) : Bool :=
  m2 (wC pi n) fun l0 l1 ↦ deadLeaf label_330Offset c330 true l0 &&
    if pi < n then
      callSt (Clk pi n) (K1 pi n) "memmove" [] 13 12 [] 12 (8 + 8 * (pi + 1)) 12 (8 + 8 * pi)
        (8 * (n - pi)) l1
    else atSt (Clk pi n) (KL pi n) [] 13 12 (entWs (96 + 24 * pi)) l1

/-- The walk from `K1`. -/
def wK1 (pi n : Nat) : Option (List Leaf) := run code jt lcuts (K1 pi n).i (K1 pi n).S

/-- **The values' `memmove`.** -/
def okK1 (pi n : Nat) : Bool :=
  m1 (wK1 pi n) fun l ↦ callSt (K1 pi n) (K2 pi n) "memmove" [] 13 11 [] 11 (96 + 24 * (pi + 1)) 11
    (96 + 24 * pi) (24 * (n - pi)) l

/-- The walk from `K2`. -/
def wK2 (pi n : Nat) : Option (List Leaf) := run code jt lcuts (K2 pi n).i (K2 pi n).S

/-- **The entry's `Vec` stored, the edges' `memmove`.** -/
def okK2 (pi n : Nat) : Bool :=
  m1 (wK2 pi n) fun l ↦ callSt (K2 pi n) (K3 pi n) "memmove" [] 13 11 (entWs (96 + 24 * pi)) 11
    (368 + 8 * (pi + 2)) 11 (368 + 8 * (pi + 1)) (8 * (n - pi)) l

/-- The children's ghosts: region `r0 + j` the word at edge `e0 + j` of region `rn`. -/
def σch (rn e0 : Nat) : Nat → List (Nat × Sym)
  | 0 => []
  | c + 1 => (101 + c, .load rn (368 + 8 * (e0 + c)) 8) :: σch rn e0 c

theorem σch_low (rn e0 : Nat) : ∀ c, ∀ j < 101, (σch rn e0 c).lookup j = none
  | 0, _, _ => rfl
  | c + 1, j, hj => by
    simp only [σch, List.lookup_cons]
    rw [show (j == 101 + c) = false from by simp; omega]
    exact σch_low rn e0 c j hj

theorem σch_at (rn e0 : Nat) : ∀ c, ∀ j < c,
    (σch rn e0 c).lookup (101 + j) = some (.load rn (368 + 8 * (e0 + j)) 8)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, j, hj => by
    simp only [σch, List.lookup_cons]
    by_cases hjc : j = c
    · subst hjc; simp
    · rw [show (101 + j == 101 + c) = false from by simp; omega]
      exact σch_at rn e0 c j (by omega)

/-- The walk from `K3`. -/
def wK3 (pi n : Nat) : Option (List Leaf) := run code jt lcuts (K3 pi n).i (K3 pi n).S

/-- **To `KL`**, the children regions. -/
def okK3 (pi n : Nat) : Bool :=
  m1 (wK3 pi n) fun l ↦ atSt (K3 pi n) (KL pi n) (σch 11 (pi + 2) (n - pi)) 13 11 [] l

/-- The walk from `KL`. -/
def wKL (pi n : Nat) : Option (List Leaf) := run code jt lcuts (KL pi n).i (KL pi n).S

/-- `KL → PG`: the length one more, the key's entry's `Vec`. -/
def σPG : List (Nat × Sym) :=
  [(71, .bin .add .W64 (.var 71) (.lit 1)), (85, .bin .add .W64 entS (.lit 96))]

/-- The reparented children's writes: `parent` and `parent_idx` of regions `r0 …`, from `pi0`. -/
def kidsAt (S : SState) (rx r0 pi0 count : Nat) : Bool :=
  (List.range count).all fun j ↦ wordsAt S (r0 + j) 0 (.ptr rx 0) 8 &&
    wordsAt S (r0 + j) 360 (.lit (pi0 + j)) 2 && onlyIn S (r0 + j) 368 [(0, 8), (360, 362)]

/-- The children's regions' ranges. -/
def kidsLim (r0 count : Nat) : List (Nat × Nat × Nat) :=
  (List.range count).map fun j ↦ (r0 + j, 0, 368)

/-- **The insert's end**: the key, the edge to the right half, the length; the right half's and the
children's `parent` and `parent_idx`. -/
def insEnd (S : SState) (rx rr r0 i L : Nat) : Bool :=
  wordsAt S rx (8 + 8 * i) (.var 94) 8 && wordsAt S rx (368 + 8 * (i + 1)) (.ptr rr 0) 8 &&
    wordsAt S rx 362 (.lit (L + 1)) 2 &&
    onlyIn S rx 464 [(8 + 8 * i, 16 + 8 * i), (376 + 8 * i, 384 + 8 * i), (362, 364)] &&
    kidsAt S rx rr (i + 1) 1 && kidsAt S rx r0 (i + 2) (L - i)

/-- **`KL` to the key's entry.** -/
def okKL (pi n : Nat) : Bool :=
  m1 (wKL pi n) fun l ↦ atLeaf (KL pi n) PG σPG 11
      ([(0, 0, fsz), (11, 0, 464), (12, 0, 368)] ++ kidsLim 13 (n - pi)) l &&
      insEnd l.S 11 12 13 pi n

/-- The non-full parent's checks. -/
def okNF (pi n : Nat) : Bool :=
  okC pi n && (!decide (pi < n) || okK1 pi n && okK2 pi n && okK3 pi n) && okKL pi n

/-! ## A full parent -/

/-- **From the climb, a full parent**: `malloc(464)`. -/
def okCF (pi : Nat) : Bool :=
  m2 (wC pi 11) fun l0 l1 ↦ deadLeaf label_330Offset c330 true l0 &&
    decide (l1.stop = .call "malloc" (FM pi).i) && decide ((Clk pi 11).ret = (FM pi).i) &&
    l1.S.reg .rdi == some (.lit 464) && l1.S.reg .rsp == some (.ptr 0 0) &&
    writesWithin l1.S [(0, 0, fsz)] &&
    callOk2 (σside pi) [(.rax, 96)] [] (Clk pi 11) (FM pi) 13 l1.S [(0, 0, fsz)] [] [] &&
    ((Clk pi 11).dirty ++ [(0, 0, fsz)]).all (covered (σside pi) [96] (Clk pi 11) (FM pi))

/-- `malloc`'s result is `0`. -/
def c96 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 96) (.var 96)) (.lit 0)

/-- The walk from `FM`. -/
def wFM (pi : Nat) : Option (List Leaf) := run code jt lcuts (FM pi).i (FM pi).S

/-- **`malloc` returned**: `handle_alloc_error`, or the new node. -/
def okFM (pi : Nat) : Bool :=
  m2 (wFM pi) fun l0 l1 ↦ decide (l0.stop = .at splitStop) && decide ((c96, true) ∈ l0.conds) &&
    l0.S.reg .rsp == some (.ptr 0 8) && atLeaf (FM pi) (FB pi) [] 13 [] l1 &&
    decide ((c96, false) ∈ l1.conds)

/-- The middle entry's ghosts, read from the parent at `m`. -/
def σM (m : Nat) : List (Nat × Sym) :=
  [(97, .load 11 (96 + 24 * m) 8), (98, .load 11 (104 + 24 * m) 8), (99, .load 11 (112 + 24 * m) 8),
    (100, .load 11 (8 + 8 * m) 8)]

/-- The walk from `FB`. -/
def wFB (pi : Nat) : Option (List Leaf) := run code jt lcuts (FB pi).i (FB pi).S

/-- **The new node's `parent` and length, the keys' `memcpy`.** -/
def okFB (pi : Nat) : Bool :=
  m1 (wFB pi) fun l ↦ callSt (FB pi) (F1 pi) "memcpy" (σM (smid pi)) 14 13
    [(0, .lit 0, 8), (362, .lit (10 - smid pi), 2)] 13 8 11 (8 + 8 * (smid pi + 1))
    (8 * (10 - smid pi)) l && storesOk l.S 11 []

/-- The walk from `F1`. -/
def wF1 (pi : Nat) : Option (List Leaf) := run code jt lcuts (F1 pi).i (F1 pi).S

/-- **The values' `memcpy`.** -/
def okF1 (pi : Nat) : Bool :=
  m1 (wF1 pi) fun l ↦ callSt (F1 pi) (F2 pi) "memcpy" [] 14 13 [] 13 96 11
    (96 + 24 * (smid pi + 1)) (24 * (10 - smid pi)) l && storesOk l.S 11 []

/-- The walk from `F2`. -/
def wF2 (pi : Nat) : Option (List Leaf) := run code jt lcuts (F2 pi).i (F2 pi).S

/-- **The parent's length, the edges' `memcpy`.** -/
def okF2 (pi : Nat) : Bool :=
  m1 (wF2 pi) fun l ↦ callSt (F2 pi) (F3 pi) "memcpy" [] 14 11 [(362, .lit (smid pi), 2)] 13 368 11
    (368 + 8 * (smid pi + 1)) (8 * (11 - smid pi)) l && storesOk l.S 13 []

/-- The walk from `F3`. -/
def wF3 (pi : Nat) : Option (List Leaf) := run code jt lcuts (F3 pi).i (F3 pi).S

/-- **To `FL`**, the new node's children regions. -/
def okF3 (pi : Nat) : Bool :=
  m1 (wF3 pi) fun l ↦ atSt (F3 pi) (FL pi) (σch 13 0 (11 - smid pi)) 14 13 [] l

/-- The half the cmov picks: `RAX`'s low byte `1` is not `0`. -/
def sideX : Sym := .un .trunc .W32 (.bin .merge .W8 (.var 125) (.lit 1))

/-- R12 after the cmov when the middle entry goes into the new node. -/
def sideIte : Sym :=
  .ite (.cmp .eq .W8 (.bin .and .W8 sideX sideX) (.lit 0)) (.ptr 11 0) (.ptr 13 0)

/-- The walk from `FL`. -/
def wFL (pi : Nat) : Option (List Leaf) := run code jt lcuts (FL pi).i (FL pi).S

/-- **The new node's children reparented, the half chosen**: R12 the half (for the new node, after
the cmov, `sideIte`). -/
def okFL (pi : Nat) : Bool :=
  m1 (wFL pi) fun l ↦ decide (l.stop = .at (FX pi).i) &&
      (l.S.reg .r12 == some (.ptr (sxr pi) 0) || (sgt pi && l.S.reg .r12 == some sideIte)) &&
      edgeOk2 [] (FL pi) (FX pi) 14 (l.S.setReg .r12 (some (.ptr (sxr pi) 0)))
        ([(0, 0, fsz)] ++ kidsLim 14 (11 - smid pi)) &&
      covH [] (FL pi) (FX pi) ([(0, 0, fsz)] ++ kidsLim 14 (11 - smid pi)) &&
      kidsAt l.S 13 14 0 (11 - smid pi) && onlyIn l.S 11 464 [] && onlyIn l.S 13 464 [] &&
      onlyIn l.S 12 368 []

/-- The walk from `FX`. -/
def wFX (pi : Nat) : Option (List Leaf) := run code jt lcuts (FX pi).i (FX pi).S

/-- **The half's keys' `memmove`**, or the entry's `Vec` stored, to `XL`. -/
def okFX (pi : Nat) : Bool :=
  m1 (wFX pi) fun l ↦
    if sidx pi < sxlen pi then
      callSt (FX pi) (G1 pi) "memmove" [] 14 (sxr pi) [] (sxr pi) (8 + 8 * (sidx pi + 1))
        (sxr pi) (8 + 8 * sidx pi) (8 * (sxlen pi - sidx pi)) l
    else atSt (FX pi) (XL pi) [] 14 (sxr pi) (entWs (96 + 24 * sidx pi)) l

/-- The walk from `G1`. -/
def wG1 (pi : Nat) : Option (List Leaf) := run code jt lcuts (G1 pi).i (G1 pi).S

/-- **The half's values' `memmove`.** -/
def okG1 (pi : Nat) : Bool :=
  m1 (wG1 pi) fun l ↦ callSt (G1 pi) (G2 pi) "memmove" [] 14 (sxr pi) [] (sxr pi)
    (96 + 24 * (sidx pi + 1)) (sxr pi) (96 + 24 * sidx pi) (24 * (sxlen pi - sidx pi)) l

/-- The walk from `G2`. -/
def wG2 (pi : Nat) : Option (List Leaf) := run code jt lcuts (G2 pi).i (G2 pi).S

/-- **The entry's `Vec` stored, the half's edges' `memmove`.** -/
def okG2 (pi : Nat) : Bool :=
  m1 (wG2 pi) fun l ↦ callSt (G2 pi) (G3 pi) "memmove" [] 14 (sxr pi) (entWs (96 + 24 * sidx pi))
    (sxr pi) (368 + 8 * (sidx pi + 2)) (sxr pi) (368 + 8 * (sidx pi + 1)) (8 * (sxlen pi - sidx pi)) l

/-- The walk from `G3`. -/
def wG3 (pi : Nat) : Option (List Leaf) := run code jt lcuts (G3 pi).i (G3 pi).S

/-- **To `XL`**, the half's children regions. -/
def okG3 (pi : Nat) : Bool :=
  m1 (wG3 pi) fun l ↦ atSt (G3 pi) (XL pi) (σch (sxr pi) (sidx pi + 2) (sxlen pi - sidx pi)) 14
    (sxr pi) [] l

/-- `XL → Cl`: the parent the split node, its parent the next one up, the new node the right half,
the height one more, the middle entry. -/
def σCl : List (Nat × Sym) :=
  [(88, .var 89), (89, .load 11 0 8), (95, .var 96), (90, .bin .add .W64 (.var 90) (.lit 1)),
    (91, .var 97), (92, .var 98), (93, .var 99), (94, .var 100)]

/-- `XL → NR`: the new node the right half, the height one more, the middle entry. -/
def σNR : List (Nat × Sym) :=
  [(95, .var 96), (90, .bin .add .W64 (.var 90) (.lit 1)), (91, .var 97), (92, .var 98),
    (93, .var 99), (94, .var 100)]

/-- The no-split sentinel: the middle entry's capacity `usize::MAX`. -/
def c97 : SBool := .cmp .eq .W64 (.var 97) (.lit 18446744073709551615)

/-- The parent's parent is `0`. -/
def cpar : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 11 0 8) (.load 11 0 8)) (.lit 0)

/-- The walk from `XL`. -/
def wXL (pi : Nat) : Option (List Leaf) := run code jt lcuts (XL pi).i (XL pi).S

/-- The writes at `XL`. -/
def limXL (pi : Nat) : List (Nat × Nat × Nat) :=
  [(0, 0, fsz), (11, 0, 464), (12, 0, 368), (13, 0, 464)] ++ kidsLim 14 (sxlen pi - sidx pi)

/-- **The insert's end, to the climb or a new root**; the sentinel is dead. -/
def okXL (pi : Nat) : Bool :=
  m3 (wXL pi) fun l0 l1 l2 ↦ deadLeaf label_224Offset c97 true l0 &&
      atLeaf (XL pi) Cl σCl 12 (limXL pi) l1 && decide ((cpar.not, true) ∈ l1.conds) &&
      atLeaf (XL pi) NR σNR 11 (limXL pi) l2 && decide ((cpar.not, false) ∈ l2.conds) &&
      decide (l1.S = l2.S) && insEnd l1.S (sxr pi) 12 14 (sidx pi) (sxlen pi)

/-- The full parent's checks. -/
def okF (pi : Nat) : Bool :=
  okCF pi && okFM pi && okFB pi && okF1 pi && okF2 pi && okF3 pi && okFL pi && okFX pi &&
    (!decide (sidx pi < sxlen pi) || okG1 pi && okG2 pi && okG3 pi) && okXL pi

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
